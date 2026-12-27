import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 125907840311429) (lf 57731273482279)) (node (node (lf 900812294115631236) (lf 100066027552796) (lf 900812294115631236) (lf 900812294115631236)) (lf 12953460911) (lf 5436448837) (lf 130857723101360)) (node (node (lf 5838921751) (lf 13087719478) (lf 5838921751) (lf 5838921751)) (lf 136901614297269) (lf 1531274456545771588) (lf 140203706269886)) (node (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 35738356211759) (lf 68725718556749) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 127007486189767) (lf 57731273498665)) (node (node (lf 13892968591) (lf 12214255651) (lf 13892968591) (lf 13892968591)) (lf 3557187603) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 1270064574820999186) (lf 117660629778496) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 94905178124558541550665754) (lf 1761367) (lf 3178765)) (node (node (lf 125905692565637) (lf 16644866148) (lf 125905692565637) (lf 125905692565637)) (lf 17114341567) (lf 1135028616360984732) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 12101424440460528091144) (lf 68726792233005)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125460) (lf 16040714383) (lf 17114816731)) (node (node (lf 990878240020267148) (lf 1597536) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738221977645) (lf 136903762043093) (lf 3227943)) (node (node (lf 88859811120685952352403462) (lf 139654889193596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557171377) (lf 17114587351) (lf 3244363))) (node (node (node (lf 4899020805) (lf 100065222246416) (lf 4899020805) (lf 4899020805)) (lf 11745419407) (lf 972891882211803272) (lf 13503516619794991923246)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 941365585509941392) (lf 139104127525053)) (node (node (lf 122058542629006) (lf 126457259802696) (lf 122058542629006) (lf 122058542629006)) (lf 106115557138605) (lf 14832853147) (lf 3211569)) (node (lf 57727112241189) (lf 46734412161093) (lf 59930430971941) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (lf 368675) (lf 8412670170696942895236) (lf 13208364209916567371846)) (node (node (lf 112709673787525) (lf 109961632350236) (lf 112709673787525) (lf 112709673787525)) (lf 11879686313) (lf 7315497029) (lf 1007699)) (node (node (lf 14429642899) (lf 12214599734) (lf 14429642899) (lf 14429642899)) (lf 106115288703145) (lf 1531274456545656852) (lf 3195139)) (node (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 69823216672815) (lf 105181121531399715726917660) (lf 3277117))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 127007083520135) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 13422362659) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 6375989319) (lf 16711876792)) (node (node (lf 14698127515) (lf 12885778496) (lf 14698127515) (lf 14698127515)) (lf 16845873339) (lf 1540278906820018198) (lf 3473689)) (node (node (lf 1026915284316102788) (lf 15772467302) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12819292335) (lf 53332690001999) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 114912455614661) (lf 15906676941)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 103916265447603) (lf 44535523123217) (lf 2072701)) (node (node (lf 990895282651824268) (lf 15436636262) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723839311901) (lf 136354006221012) (lf 3457321)) (node (lf 100616656707719) (lf 106115624304816) (lf 6510338129) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 109960827043856) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 876623) (lf 16040911023)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 5704933395) (lf 1139548160517701820)) (node (node (lf 532509) (lf 139651399532616) (lf 532509) (lf 532509)) (lf 139101174472877) (lf 16846119067) (lf 3391797)) (node (lf 10920940892388331929636) (lf 55530236715013) (lf 13134568226422340206628) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 10994736881380318609442) (lf 56630151028807) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 14832771277) (lf 679987)) (node (node (lf 14429905047) (lf 15772074038) (lf 14429905047) (lf 14429905047)) (lf 864792845495992488) (lf 121510599237781) (lf 3326211)) (node (node (lf 55528894275589) (lf 876640) (lf 55528894275589) (lf 55528894275589)) (lf 106115691405495) (lf 139103053717709) (lf 3309887))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 127008023044231) (lf 1007723)) (node (node (lf 1204243) (lf 15301640227) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14966989007) (lf 8389615707)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 119311441649815) (lf 3244315)) (node (node (lf 30239724216359) (lf 2031723) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 69825364418639) (lf 3375433))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 119311039013061) (lf 15906480301)) (node (node (lf 3557007381) (lf 125355600674856) (lf 3557007381) (lf 3557007381)) (lf 103915996881045) (lf 12396644407632502292496) (lf 68726792364093)) (node (node (lf 14966546575) (lf 16912449603) (lf 14966546575) (lf 14966546575)) (lf 95507501207548606221221916) (lf 6376104027) (lf 3195179)) (node (lf 127005875364007) (lf 581699) (lf 6913040483) (lf 3473749))) (node (node (node (lf 110512261111943) (lf 125353990062096) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 1794253) (lf 140203773452495)) (node (node (lf 954862087519248530) (lf 126455917625396) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107859607) (lf 14430150867) (lf 1720444884832075870)) (node (node (lf 532497) (lf 126458065109076) (lf 532497) (lf 532497)) (lf 139100905971869) (lf 68725987057755) (lf 3522869)) (node (lf 10920940892388331913224) (lf 97926681079912863791333380) (lf 125909316706469) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 56630687948871) (lf 127008761233574)) (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 13758931085) (lf 2056371)) (node (node (lf 1543675913) (lf 12885450816) (lf 1543675913) (lf 1543675913)) (lf 1116998273120764072) (lf 990910679573217428) (lf 3482023)) (node (node (lf 125905692598437) (lf 17046683744) (lf 125905692598437) (lf 125905692598437)) (lf 12953575607) (lf 1135028616763703500) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 12013707411) (lf 2031651) (lf 12013707411) (lf 12013707411)) (lf 33538661834773) (lf 16040714439) (lf 8255135803)) (node (node (lf 121506572230797) (lf 14228676692) (lf 121506572230797) (lf 121506572230797)) (lf 35738222026805) (lf 972895731106496662) (lf 3178789)) (node (node (lf 56627600613383) (lf 17046683755) (lf 56627600613383) (lf 56627600613383)) (lf 1441187619047702576) (lf 14967070935) (lf 3490121))) (node (node (node (lf 2751537159) (lf 85771570872336) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 5704687637) (lf 16644374568) (lf 5704687637) (lf 5704687637)) (lf 846776247694688404) (lf 14027432137) (lf 14020088513050138345532)) (node (node (lf 14966841487) (lf 116561655005256) (lf 14966841487) (lf 14966841487)) (lf 139101174472891) (lf 6376087579) (lf 3326251)) (node (lf 1035927981128999046) (lf 1630403) (lf 1876069) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 139647641436176) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132681342992) (lf 1925327) (lf 16040960177)) (node (node (lf 3691175955) (lf 138550545711156) (lf 3691175955) (lf 3691175955)) (lf 855785096552431766) (lf 14430134419) (lf 14093884496544365527102)) (node (node (lf 1297089473536032784) (lf 138552693194836) (lf 1297089473536032784) (lf 1297089473536032784)) (lf 9298023808194401632412) (lf 68725987057749) (lf 3473719)) (node (lf 101716705222821) (lf 117111478853765) (lf 125909249589412) (lf 3539297))))) (node (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (lf 828755251310133384) (lf 125908377182341) (lf 61029942616135)) (node (node (lf 9887797112474236461060) (lf 105563585773596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702673) (lf 6241787981) (lf 15973613744)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719529) (lf 1531274456545771540) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 51132995575837) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 113812943986823) (lf 57731273269289)) (node (node (lf 927837190414786694) (lf 12885426211) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 1695823) (lf 2040024)) (node (node (lf 1270064576834265106) (lf 12885688384) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12819341499) (lf 52232641372183) (lf 3244301)) (node (node (lf 125906229436549) (lf 138553766936676) (lf 125906229436549) (lf 125906229436549)) (lf 12819325111) (lf 1826911) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 12101532526851584983048) (lf 13429720636300764741676)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 1387137825643986964) (lf 8781650092566125265038) (lf 17114816699)) (node (node (lf 990895282651873428) (lf 15301640259) (lf 990895282651873428) (lf 990895282651873428)) (lf 35738221977629) (lf 136903762043081) (lf 3309863)) (node (lf 100617059377319) (lf 869299194305118384) (lf 17114587343) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 105562780467216) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 647245) (lf 13503584176538449985582)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036711974) (lf 1728595) (lf 139105000063196)) (node (node (lf 122058542596238) (lf 13422649416) (lf 122058542596238) (lf 122058542596238)) (lf 106115557138589) (lf 16846151899) (lf 3244337)) (node (lf 26940786663433) (lf 55530505183301) (lf 57731139018789) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 876589) (lf 8412670172895966150788) (lf 13208364209916567371814)) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 7315628109) (lf 1007667)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184565) (lf 121510599237843) (lf 3227907)) (node (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 11732417495893935570990) (lf 139103053766869) (lf 3326269))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 127008023109831) (lf 893035)) (node (node (lf 936845489248256140) (lf 14227767331) (lf 936845489248256140) (lf 936845489248256140)) (lf 12148170899) (lf 7449731143) (lf 16711876792)) (node (node (lf 120407060603027) (lf 15772155968) (lf 120407060603027) (lf 120407060603027)) (lf 12819325107) (lf 1540282755446259734) (lf 3490073)) (node (node (lf 1026919682362613892) (lf 16644882534) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200551833775) (lf 69825498701911) (lf 3227975))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 119310502125765) (lf 15906676909)) (node (node (lf 3556941843) (lf 116559507521576) (lf 3556941843) (lf 3556941843)) (lf 101716973740197) (lf 53331750395977) (lf 68727732019293)) (node (node (lf 10403111055) (lf 1925187) (lf 10403111055) (lf 10403111055)) (lf 33538661785629) (lf 136354006221000) (lf 3506473)) (node (lf 127005875314855) (lf 106115624272048) (lf 6510321745) (lf 3375445))) (node (node (node (lf 4899282953) (lf 116557896908816) (lf 4899282953) (lf 4899282953)) (lf 8781505959783715618958) (lf 12175328519692063703106) (lf 17114718415)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 6107619411) (lf 139104060407996)) (node (node (lf 794653) (lf 117661971955796) (lf 794653) (lf 794653)) (lf 139101174472861) (lf 9224371956933029675162) (lf 3424565)) (node (lf 89464347790445215167578120) (lf 55531042086981) (lf 13134550210374361710628) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460905) (lf 15906513101) (lf 1666398938913718322)) (node (node (lf 118209782145159) (lf 16644489270) (lf 118209782145159) (lf 118209782145159)) (lf 1116998273120780468) (lf 119311307415701) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 1925216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575611) (lf 121510330736797) (lf 3326271))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 7896134315035445444742) (lf 1941739)) (node (node (lf 1543675923) (lf 15435874339) (lf 1543675923) (lf 1543675923)) (lf 837769598330101906) (lf 16040730831) (lf 8389615675)) (node (node (lf 4093878293) (lf 13422362691) (lf 4093878293) (lf 4093878293)) (lf 16845856923) (lf 118211661586583) (lf 3490077)) (node (node (lf 56628003282983) (lf 2031851) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 12913153249393756520526) (lf 3408201))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 119310502109321) (lf 139104127590605)) (node (node (lf 5704491029) (lf 126455112319016) (lf 5704491029) (lf 5704491029)) (lf 846777897163571364) (lf 14027448521) (lf 1711436586065690716)) (node (node (lf 14966841499) (lf 16913031292) (lf 14966841499) (lf 14966841499)) (lf 95509714830349899919622172) (lf 6241869907) (lf 3244331)) (node (lf 127005875298439) (lf 680003) (lf 106993846205060452603936802) (lf 3490133))) (node (node (node (lf 92918464454789) (lf 126453501706256) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 1925325) (lf 140203773452463)) (node (node (lf 954862087049461892) (lf 12080472116) (lf 954862087049461892) (lf 954862087049461892)) (lf 855785096552530086) (lf 14698586323) (lf 1720444884832075838)) (node (node (lf 794641) (lf 14227955796) (lf 794641) (lf 794641)) (lf 139100905906333) (lf 68725718605909) (lf 3359031)) (node (lf 101716168335525) (lf 117111747322053) (lf 130307497435301) (lf 3440993)))) (node (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 56630687883271) (lf 130857387475110)) (node (node (lf 11745239183) (lf 139648446742556) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 15906611405) (lf 1859795)) (node (node (lf 188425) (lf 13087801408) (lf 188425) (lf 188425)) (lf 4228358203) (lf 972894631594852500) (lf 3514795)) (node (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 140200686117047) (lf 995415378645057692) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 1646665) (lf 1941613)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 13893165199) (lf 17114833147)) (node (node (lf 121506572181645) (lf 14362001475) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311931) (lf 999917878962077846) (lf 3227941)) (node (node (lf 56628540203047) (lf 17047576702) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421881) (lf 17114587355) (lf 3539273))) (node (node (node (lf 4899020807) (lf 9663963152) (lf 4899020807) (lf 4899020807)) (lf 12819243183) (lf 936859236700815496) (lf 1957999)) (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 114912724066449) (lf 139105067180253)) (node (node (lf 104463940632718) (lf 117661166649416) (lf 104463940632718) (lf 104463940632718)) (lf 103916399665309) (lf 14967087323) (lf 3457325)) (node (lf 1035927981531652230) (lf 1728707) (lf 59930162520101) (lf 3424599))) (node (node (node (lf 756683911430455428) (lf 10469269532) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751783081) (lf 1794243) (lf 15973843152)) (node (node (lf 5838659603) (lf 139650057355316) (lf 5838659603) (lf 5838659603)) (lf 855784546461073558) (lf 14698569875) (lf 140204511707358)) (node (node (lf 303139) (lf 139652204838996) (lf 303139) (lf 303139)) (lf 1564735) (lf 53332555767837) (lf 3506487)) (node (lf 101716168319113) (lf 125907571875973) (lf 1062975421309026468) (lf 3195235))))) (node (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 828759099802173576) (lf 7822338331541218279556) (lf 61029808365607)) (node (node (lf 9887797121270329483268) (lf 10469531676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 7315529805) (lf 15839396016)) (node (node (lf 47832446984199) (lf 116560447045686) (lf 47832446984199) (lf 47832446984199)) (lf 136902151184567) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 68725718556701) (lf 3178813))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 792713258540826760) (lf 548899) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691405331) (lf 5436465223) (lf 2039992)) (node (node (lf 10537361555) (lf 125357211287616) (lf 10537361555) (lf 10537361555)) (lf 12685107379) (lf 1540282755446358086) (lf 3375385)) (node (node (lf 810742502202318980) (lf 139653278580836) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866551) (lf 53332690034775) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 12101532530700077023240) (lf 13429788191944845393964)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 11363464594523139899412) (lf 1712209) (lf 16846119099)) (node (node (lf 990895282651873420) (lf 15302418532) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723839311925) (lf 136903762026697) (lf 3375401)) (node (lf 96218610196615) (lf 869299194305118384) (lf 1144036915530088654) (lf 3293515))) (node (node (node (lf 2751602697) (lf 9664225296) (lf 2751602697) (lf 2751602697)) (lf 12819226767) (lf 745549) (lf 17114718439)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711958) (lf 5839167571) (lf 139105000063164)) (node (node (lf 999903581216882830) (lf 16644636744) (lf 999903581216882830) (lf 999903581216882830)) (lf 139101174472885) (lf 14967070875) (lf 3309873)) (node (lf 57727112241161) (lf 55531042054213) (lf 59930162274341) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 483375) (lf 1630279) (lf 13208337187768711561254)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 12953460909) (lf 7315496973) (lf 811091)) (node (node (lf 12282159239) (lf 126456051843126) (lf 12282159239) (lf 12282159239)) (lf 136901614280873) (lf 119311307530437) (lf 3252619)) (node (node (lf 55528088969221) (lf 15301640288) (lf 55528088969221) (lf 55528088969221)) (lf 11732696719620923932718) (lf 121510733455517) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 118211393151111) (lf 909419)) (node (node (lf 936845489248256136) (lf 14362001443) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550856883) (lf 7449862223) (lf 2056315)) (node (node (lf 12550627475) (lf 16644571200) (lf 12550627475) (lf 12550627475)) (lf 12819325083) (lf 119311441748167) (lf 3522841)) (node (node (lf 1026919682631049348) (lf 138553901154406) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 17114325175) (lf 69825498701903) (lf 3293511))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 119311039013063) (lf 16980484301)) (node (node (lf 5704425491) (lf 117659019165736) (lf 5704425491) (lf 5704425491)) (lf 103916265447589) (lf 53331750363153) (lf 68727732019261)) (node (node (lf 14966546583) (lf 2031683) (lf 14966546583) (lf 14966546583)) (lf 68723570810925) (lf 136354006204616) (lf 3522857)) (node (lf 127004935774343) (lf 106115490054320) (lf 1585320401457348688) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 117657408552976) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 1695949) (lf 17114718383)) (node (node (lf 810733704834072708) (lf 12080382004) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107957927) (lf 5839151123) (lf 2089087)) (node (node (lf 6509797393) (lf 14227865684) (lf 6509797393) (lf 6509797393)) (lf 103915996946589) (lf 1810525) (lf 3473717)) (node (lf 10920940888539839889416) (lf 55531042021381) (lf 13134568226422339960868) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 47833655336967) (lf 130857387704518)) (node (node (lf 918828892453707908) (lf 10469859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879653521) (lf 14832738501) (lf 2056419)) (node (node (lf 963870385950048390) (lf 138550679928886) (lf 963870385950048390) (lf 963870385950048390)) (lf 1116994424628740264) (lf 121510330671253) (lf 3416479)) (node (node (lf 88255274414894044026257412) (lf 2031712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200686117051) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 8486430125394151096454) (lf 1958123)) (node (node (lf 10134659219) (lf 876579) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14027448463) (lf 8523833435)) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9224227824150620029082) (lf 999917878962176198) (lf 3211553)) (node (node (lf 30239321546759) (lf 16912449643) (lf 30239321546759) (lf 30239321546759)) (lf 4362592317) (lf 12913288357932669026382) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 119311039013001) (lf 139104127590573)) (node (node (lf 3556941829) (lf 11275165736) (lf 3556941829) (lf 3556941829)) (lf 846777897163571348) (lf 114912858284177) (lf 1711436586065690684)) (node (node (lf 12819030159) (lf 17046683715) (lf 12819030159) (lf 12819030159)) (lf 106115557187765) (lf 6241869851) (lf 3260715)) (node (lf 819750800968704134) (lf 811075) (lf 15504023779) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 16644177936) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 1695939) (lf 9372022478413690945710)) (node (node (lf 954862087519248516) (lf 15772057652) (lf 954862087519248516) (lf 954862087519248516)) (lf 855785096552530070) (lf 14295916691) (lf 1720444884831944766)) (node (node (lf 794689) (lf 15772319828) (lf 794689) (lf 794689)) (lf 7084401006900703232156) (lf 51133398294557) (lf 3408183)) (node (lf 92919941079177) (lf 125907840344261) (lf 129757741859012) (lf 3490145)))) (node (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (lf 128655344124076) (lf 98531217785703672605851654) (lf 1071983720075411622)) (node (node (lf 13892722831) (lf 11274616867) (lf 13892722831) (lf 13892722831)) (lf 3691421747) (lf 14832738445) (lf 1859763)) (node (node (lf 172041) (lf 109964048269376) (lf 172041) (lf 172041)) (lf 4094124083) (lf 990909030104334484) (lf 3547567)) (node (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 12953575599) (lf 1135028616763703452) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 10403111059) (lf 17046683683) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 16040845519) (lf 16980599003)) (node (node (lf 121508719730829) (lf 14362894422) (lf 121508719730829) (lf 121508719730829)) (lf 33539064504349) (lf 999917328870719638) (lf 3309861)) (node (node (lf 56628540137479) (lf 16913465468) (lf 56628540137479) (lf 56628540137479)) (lf 106115691421873) (lf 140202699579599) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 92368640737296) (lf 40134925950983) (lf 40134925950983)) (lf 16040468655) (lf 972888033719779464) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 139649252048936) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 14027432081) (lf 139105067180221)) (node (node (lf 122056126677134) (lf 13422559304) (lf 122056126677134) (lf 122056126677134)) (lf 139100906021045) (lf 14832853203) (lf 3457327)) (node (lf 1384489) (lf 1859779) (lf 55531981545509) (lf 3473751))) (node (node (node (lf 900812293645844612) (lf 92369446043676) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879702697) (lf 1053962173398220994) (lf 15973843120)) (node (node (lf 3691175943) (lf 105565330604086) (lf 3691175943) (lf 3691175943)) (lf 106115288719541) (lf 8043744303020015894674) (lf 140204511707326)) (node (node (lf 319523) (lf 14362083414) (lf 319523) (lf 319523)) (lf 35738356244535) (lf 68725987057741) (lf 3522871)) (node (lf 6789194545579406164104) (lf 125908377247941) (lf 129757741613220) (lf 3309923))))) (node (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (lf 828759099802157192) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 6241755205) (lf 1007715)) (node (node (lf 12282159251) (lf 117659958689846) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 12544200348022960848916) (lf 3187075)) (node (node (lf 55528357437477) (lf 16644751446) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 105180088500219139439820828) (lf 3195197))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 118210990497927) (lf 1621353597059760200)) (node (node (lf 936828446616682632) (lf 1597475) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282405043) (lf 7449747535) (lf 16711876792)) (node (node (lf 12550643867) (lf 126456722931776) (lf 12550643867) (lf 12550643867)) (lf 12685107355) (lf 1540282755446358038) (lf 3408153)) (node (node (lf 1026919682631073957) (lf 15435915366) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 17114325179) (lf 69825498701915) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 12101532530700077006856) (lf 16980484325)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 53331750412361) (lf 9372081034554964132026)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 119311374647496) (lf 3408169)) (node (lf 127005338443943) (lf 106115624304824) (lf 6510338141) (lf 3342667))) (node (node (node (lf 4899086345) (lf 13087408144) (lf 4899086345) (lf 4899086345)) (lf 16040583343) (lf 745551) (lf 16040911055)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 1396146124410372118) (lf 6107603027) (lf 139104999932092)) (node (node (lf 237585) (lf 138551887888456) (lf 237585) (lf 237585)) (lf 106115557073053) (lf 14698569883) (lf 3375413)) (node (lf 10920688686960707141640) (lf 46734143692805) (lf 13134568226422340206660) (lf 3342685)))) (node (node (node (node (lf 106662426886276) (lf 3408231) (lf 106662426886276) (lf 106662426886276)) (lf 876603) (lf 47834058006599) (lf 131407143526567)) (node (node (lf 112710479093893) (lf 10469769244) (lf 112710479093893) (lf 112710479093893)) (lf 11879686289) (lf 14027432133) (lf 811059)) (node (node (lf 14429642887) (lf 12214689846) (lf 14429642887) (lf 14429642887)) (lf 136902151184553) (lf 121510599237829) (lf 3293443)) (node (node (lf 55528894341157) (lf 15435874400) (lf 55528894341157) (lf 55528894341157)) (lf 11732696719070832541742) (lf 139103053766813) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307602444) (lf 127007486173319) (lf 876643)) (node (node (lf 936845489248239752) (lf 786467) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388627) (lf 14027448519) (lf 8523849851)) (node (node (lf 14698373275) (lf 138551351017536) (lf 14698373275) (lf 14698373275)) (lf 16845889723) (lf 122610110881991) (lf 3195163)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 69825364451415) (lf 3342663))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 119310502125705) (lf 16980484269)) (node (node (lf 46732801122323) (lf 11275075624) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 12396576851988690042896) (lf 68727731888189)) (node (node (lf 12819062927) (lf 2031811) (lf 12819062927) (lf 12819062927)) (lf 68723570810909) (lf 1794139) (lf 3162411)) (node (lf 100617059360903) (lf 565315) (lf 1859683) (lf 3424597))) (node (node (node (lf 110510650499207) (lf 9664462864) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622121) (lf 1679555) (lf 16040714415)) (node (node (lf 954848892909928580) (lf 125356405981236) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015777091751) (lf 6107586579) (lf 69827243532351)) (node (node (lf 6510092317) (lf 125358553464916) (lf 6510092317) (lf 6510092317)) (lf 139100905971885) (lf 53332555817045) (lf 3506485)) (node (lf 10920940892388331929608) (lf 97926090784102505085681668) (lf 130307497681061) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 56629748359175) (lf 130857387704486)) (node (node (lf 9731956871) (lf 16644276252) (lf 9731956871) (lf 9731956871)) (lf 12953460881) (lf 15906480325) (lf 2056403)) (node (node (lf 188437) (lf 139650191573046) (lf 188437) (lf 188437)) (lf 1116998273120780456) (lf 990910679573217476) (lf 3449251)) (node (node (lf 99517413531813) (lf 16912449632) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 139103053652125) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3539315) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 8486466154191170060422) (lf 1925347)) (node (node (lf 10403094675) (lf 1925155) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 14966972615) (lf 8523833403)) (node (node (lf 103914386186381) (lf 14227767363) (lf 103914386186381) (lf 103914386186381)) (lf 1548349) (lf 999917878962176150) (lf 3244321)) (node (node (lf 56628540153895) (lf 16913358972) (lf 56628540153895) (lf 56628540153895)) (lf 4362575921) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 91277957943850287122137102) (lf 972891882211819716) (lf 139104127393965)) (node (node (lf 5704425477) (lf 15771959336) (lf 5704425477) (lf 5704425477)) (lf 828761849185206420) (lf 14027448465) (lf 1711436586065559612)) (node (node (lf 14966841495) (lf 17047249022) (lf 14966841495) (lf 14966841495)) (lf 106115557187741) (lf 6376087635) (lf 3309867)) (node (lf 1035923583082487942) (lf 1614019) (lf 1053968771944571074) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 138548129792016) (lf 110512261111941) (lf 110512261111941)) (lf 11215841098488869093392) (lf 1794255) (lf 16040960209)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 14698602707) (lf 1720444884026638398)) (node (node (lf 6510092305) (lf 16644735060) (lf 6510092305) (lf 6510092305)) (lf 9298023808194401697964) (lf 53332555767885) (lf 3424567)) (node (lf 101716705222823) (lf 125908377215173) (lf 129757741858980) (lf 3514795)))) (node (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 118211393167559) (lf 57731273498697)) (node (node (lf 11745222791) (lf 12080021539) (lf 11745222791) (lf 11745222791)) (lf 3959857203) (lf 15906480269) (lf 1728691)) (node (node (lf 153933104447496) (lf 116561118134336) (lf 153933104447496) (lf 153933104447496)) (lf 4228341787) (lf 990910679573102740) (lf 3383707)) (node (node (lf 125906229502117) (lf 15772450916) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 1135028616763637916) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 12101532530700077023300) (lf 68726792429613)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125476) (lf 14966972559) (lf 16980598971)) (node (node (lf 846763051944411276) (lf 786499) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570860085) (lf 119311441764553) (lf 3211559)) (node (node (lf 88859811084653856798556166) (lf 17047683198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389105) (lf 14967038159) (lf 3195211))) (node (node (node (lf 2751537157) (lf 98965710602256) (lf 2751537157) (lf 2751537157)) (lf 12819226791) (lf 972891882211819656) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 34638307680295) (lf 14027399313) (lf 139105067049149)) (node (node (lf 122058542629014) (lf 125357748158536) (lf 122058542629014) (lf 122058542629014)) (lf 139100906021021) (lf 16846135515) (lf 3178801)) (node (lf 22542605918217) (lf 1613893) (lf 59930430971973) (lf 3490135))) (node (node (node (lf 900812294115631238) (lf 98966515908636) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783057) (lf 1679437) (lf 130857723101360)) (node (node (lf 5838659591) (lf 12214362166) (lf 5838659591) (lf 5838659591)) (lf 101717107974313) (lf 1744981) (lf 140204511576254)) (node (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 69823350956091) (lf 68725987057693) (lf 3359035)) (node (lf 828759099802173604) (lf 117111747289221) (lf 1892455) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14924e1c4130a49 0xbd24e2c4190b52 0x66c16d49c7854e 0x1abc37a49c981ca) (w 0x273627285269397 0x273e11c823b027d 0x274636986890a01 0xe561ca839f0439)) (q (w 0x200a4e9c6890de9 0x126404949d5908a 0x275e06c82c08127 0x16f429a49d9853a) (w 0x277642787d693b7 0x110c4efc52b0f62 0xb9a4f0c4130c46 0x204c3bd860d0d1e))) (q (q (w 0x1f743ef87190e36 0x104c31181b70a56 0x278e42787728e33 0x211442149e58e4a) (w 0x1b4c4f4c7f113cf 0xe240d882e293d7 0x1ce43a981930422 0x1c1438587070e1a)) (q (w 0x1a7430b49ed8002 0x191c017840693df 0x1af437185170a32 0x277439249f189e6) (w 0x1bd434582e493e7 0x1c5c38d88530ef6 0x149a4fac7db0fbe 0x38400749f78d22)))) (q (q (q (w 0x27e628b8519005e 0x1b8a4fdc29d05c9 0x139428149fd8d76 0x2806427884c93ff) (w 0x37c09f4a039082 0xfe428d4a05824a 0x3441604a0781d6 0x23e432388ee9413)) (q (w 0x25e4323896e9417 0xe4c1ce821c941b 0x28462e88608941f 0x23dc473854511d1) (w 0x24742a2891e9427 0x1aec3734a15925a 0x286642787ca942f 0x21143cc4a1b8fae))) (q (q (w 0x287e336826a943b 0x285a510c83f0f7d 0x213c3f74a2386ca 0x1412513c84d144b) (w 0x20bc3494a299436 0x20ec3b5482f8e3e 0x204c41687dc9457 0x28be4f18766945b)) (q (w 0xbd2518c68d0bd5 0x21143e64a33875a 0x17d251bc7f1146b 0x28943eb4a398c8e) (w 0x28ee38f8766944b 0x1da23fac7f70fe9 0x28cc47e4a1d943a 0x109429c4a3d9262))))) (q (q (q (q (w 0x290641d87ce947f 0x145a521c6890de1 0x1aec3724a4587e6 0x29261c186f4948f) (w 0x872397c83f0e5d 0x15540904a4b832e 0x2936142821c8aab 0x93e129824f05c5)) (q (w 0xf32129c3f30a3d 0x1dcc1714a4f8526 0x294e14e82c294a3 0x1b9252ac6470dd5) (w 0x1c6c3994a578d32 0x1d5c3f587c48e67 0xb5252cc21108d6 0x29760718a5b8556))) (q (q (w 0xf1252fc0e3001d 0x109c0074a618526 0x29960cb82da94c7 0x1d6610887130eb1) (w 0x17aa533c9d30a49 0xdc43734a698d1e 0x29b635f821c94d7 0x29be2c6859308f9)) (q (w 0x1da2538c2310439 0x253c0074a73908a 0x29d632686ea929f 0x1fdc3b74a778b2e) (w 0x29ee1618a798fa6 0x20b43e84a7d8a0a 0x29fe2f58505100e 0xbe2540c37105a9)))) (q (q (q (w 0xe9410e4a838386 0xb143488506874b 0x2a163fb87d2858b 0x298a543c30d0d49) (w 0xa4c1034a6387b2 0x2a2e31d86ea9513 0x2004546c84f1019 0x2a4635a86f4951f)) (q (w 0x11f2549ca8f0c19 0x1a442824a958b1e 0x1d5e3ab8210952f 0x15aa54cc1cd0409) (w 0x149a095c4fb0256 0xa9c5404a9b93a6 0x2a7614982049503 0xc2c0ea82190565))) (q (q (w 0x1dcc1734a9f861e 0x28ac4234aa18e3e 0x1b5c552c2c11547 0x2a9e068857f069e) (w 0x211a4fcca6f13f1 0x2a8c36b4a6f9076 0x297e0758a5e9553 0xb62555c57f0dad)) (q (w 0x12441bc84610046 0x3c1f9851f0b22 0x1a7c27984f508fa 0xaac2af86a0955b) (w 0xfe41f9800f08fa 0x297c556851b0a32 0x94e2c98252955b 0x2102557c4f308fa)))))) (q (q (q (q (q (w 0xe0c36b82e313c6 0xe0c1714ab18d5e 0x97c12c83c29567 0x2ade4228746956b) (w 0x15942e24ab98ed2 0x58c0ad84b70acb 0x2af61fb85f89577 0x2aba55fc6c50d41)) (q (w 0x86455689f901d2 0xc3418081d50426 0x27e62a286a90616 0xb02556c5450d45) (w 0x28844114aaf8d22 0x299a560c66108d6 0x1c5c38d88530fbe 0x16ac17187770ef6))) (q (q (w 0x20ec3ed4a678706 0x1494562c8531587 0x1a2c3488a49158f 0x1ed2533c5ab14ce) (w 0x1fce3f987b59076 0x1dda564c6bb0df5 0xb8c3bbc8531076 0x9643414acb8dea)) (q (w 0x1c2a567c1d5159b 0x43a98ad19072 0xd741b7821c95a7 0x456887c095ab) (w 0x18ec36a4ad188d6 0x27ae4f585cc95af 0xb5a4f4c9e90dad 0xa7415f4a4b9496)))) (q (q (q (w 0x2b6e41c87c095b3 0x1b5256ec6870bd1 0xa9c16b4adf866e 0x2b8e2d5852495c3) (w 0x2b963e688450f65 0x15aa573c073040d 0x872574c1290b1e 0x194c2fa4aeb8552)) (q (w 0x2bbe14e82e295db 0x2bc61af83730439 0x17aa54ac5971529 0xcb41d84af38316) (w 0x1c4257ac16302ba 0xaac06347118e26 0x140434685e68e27 0x2bde38a87cd1006))) (q (q (w 0xb541d182390439 0x2be615389c705ae 0x1a8257dc0df001d 0x15a43634afd855a) (w 0x14cc3548a9f0d42 0x5840b180bd0a62 0x277442040bd80a6 0x2bfe3fb87de8a67)) (q (w 0x37c52d4b018ef6 0x2c0e4e4800f14b7 0x272a582c2ad0439 0x210442986d7076a) (w 0x1f5c3ed871f0e2e 0x15e435784e50a4a 0x2c2635e86a0960f 0x2c2e2bd80db0a05))))) (q (q (q (q (w 0x1afc23e86570439 0x2bc437586e70d7a 0x18ec33d4b0d952a 0x2c4631d867c961f) (w 0x1b5a589c4c50d05 0x18942f54b158d5e 0xe441e34b178316 0x2c3e2628b0e9633)) (q (w 0x151c58dc44d0d05 0x2c7e58d8432963b 0xc3c590c17511c1 0x1402591c6a5061a) (w 0x2c8c0ea4b258d22 0x2472593c05304be 0x2bba594c92507ca 0x1f2c38f877306f6))) (q (q (w 0x2cb60ba88fc9657 0x81a595cb2b0742 0xc3c14286ab089e 0xd140c18921072a) (w 0x1c7c3b389d90586 0x261448382e30ee6 0x2cac281869109ca 0x12dc2bc83d90866)) (q (w 0x2c9c2e080d906f6 0x14c0d7825f03aa 0x2cae32485f4964f 0x2cbe14e8525120d) (w 0xc44598c2590791 0x2482599c2b503aa 0xd14599830f0a4a 0x1dbc59782c1066e)))) (q (q (q (w 0x1f4c38f871b0fae 0x2cbe06c85030f96 0x5d4490830f159d 0x2cbe2bc8b2f09ca) (w 0x2b3a599c3370791 0x151c2268b2f1646 0x2c9c35186a50a5e 0x184c029840d0b46)) (q (w 0x194423e4b2789fe 0xf64341867d095e 0x87459ac1f7165f 0x97c35281d5166f) (w 0x1c0431c86c10d86 0x184c0298b270df6 0x1134328867a964f 0x1a8c10e852f0a8e))) (q (q (w 0x18e436086c308fa 0xbbc38086fd096e 0x19ea59cc4ff07b2 0x1a9259dc683046e) (w 0x184c59381d11672 0x2ce629786fa964f 0x2cf6380852f0d45 0x196259fc5410d45)) (q (w 0x1a925a0c67b1676 0x18e4360821d166a 0x1a8a59ac05303aa 0x7dc3524b439636) (w 0x1bec25b84331686 0x97c0ea83a7166a 0x2cd6290805307b2 0x2d1612c81f703a9))))))) (q (q (q (q (q (q (w 0x10cc35186a51636 0xf6459a8701096e 0x19ea59ac52100a6 0x1a8c5a18237089a) (w 0x18e43618433043a 0x2d0e38086fd096e 0xbbc3524b4787b2 0x148459a81d1168e)) (q (w 0x2cda59ac61300a6 0x1bec0ea86c10d86 0x14bc12f82ef12ea 0x2cde0298b3d167e) (w 0x9645a3c6c30439 0x12dc3418b3b0df6 0x26142a28433095e 0x1a943518b3712d6))) (q (q (w 0x14c1ec8b27166a 0x5d44904b278c26 0x7dc0ea8305166b 0xc3c59a4b378d06) (w 0x2b3459b4b4983aa 0x2c041734acd895e 0x40414e852b166f 0x1a0a5a6c5ab1697)) (q (w 0x2c6c2198b4f895e 0xc140ea825916a3 0x2d425a9c05307b2 0x75412c8b5187b2) (w 0x12ec55d4b5580a6 0xf6448f85450866 0xbbc17881750d46 0x1a8c5a9805316aa)))) (q (q (q (w 0x1fdc3dc4abb8c26 0x2d5e222874b16a7 0x2d425acc1751261 0x184c0298abb03ee) (w 0x5d448f4abb8d46 0x1cb25aec30f16b7 0x97c05e472d8e3a 0x2f60ea821904c2)) (q (w 0x5d448f8b5f860a 0x2cfc297897516ba 0x184402986a31576 0x16e429b4abb8d92) (w 0x2aee5938aba96bb 0xf341e58367141d 0x18945ab81ec96c3 0x2aee55d86a496af))) (q (q (w 0xf9448384251205 0x2d8e281850909ca 0x21fa5b2c3e50a01 0x29044234b6781a6) (w 0xf7c369850916d3 0x2dae2fb85f90c76 0xf945a484251239 0x1f3c17385090202)) (q (w 0x211c38f87170ee6 0x15e402981af1082 0x2d2458886d29693 0x1abc0ba8b6b124a) (w 0x3642bc86110c26 0x140a5a4c29d0d4a 0x1f4c5b6c6d70d12 0x1dbc38b871b108e))))) (q (q (q (q (w 0xd144ec8b6f8ed6 0x72c2bc8b491262 0xc3c59180d9038e 0x2d2635281f703e6) (w 0x242c4248a8516c5 0x1abc1a28b6b0dae 0x7cc5a4891711fa 0x15e430886a5061e)) (q (w 0x2c8e59180d90396 0x1c2e386870b0001 0x2692386c71f14a1 0x29460c1818b16d6) (w 0x2dbc16082c70d16 0x140a5a4c579068a 0x211c34887170f9e 0x2d8e5b786d70582))) (q (q (w 0xa5c0f3806510f1 0x1b4c31d867d04da 0x1c5438b8747108e 0xadc28187cd0f9e) (w 0x2dc606c8b630d22 0x25a41f285f51349 0xf7c272898b084a 0x1b4c28485030c76)) (q (w 0x1c5c38d88470fa6 0x2944161876b0ede 0x1a82528c0d916e2 0x151c002852d153e) (w 0x112c24b8405060a 0x17dc2fc86a30d4a 0xb0c0c1818b134a 0x140c3e9871b0ede)))) (q (q (q (w 0xf64344868b0d5a 0x11023e9c4ff00a6 0x29425b8c50915ca 0x23745a489310fa6) (w 0x15e43088613035e 0x2aec06c8b271646 0x294618286aa8fa7 0x19ec12c844d03aa)) (q (w 0x24845a4c0530cfa 0x211c369863b15c6 0x1f3c38f87170fae 0x103434885030f96) (w 0x25fa5b9c6af0af2 0x2dd60c1818b16d6 0x13942818a1b15c5 0x1b4c31d8b4896ef))) (q (q (w 0xb0c3b58717108e 0x10945b9892116ea 0x10345bb86110c26 0x15e43578b63068a) (w 0x10cc56686aa8ed7 0x184c02983d90a8e 0x10342bc8b7709fe 0x2c8c06c87d30ed6)) (q (w 0x1f32566cabb164e 0x189428481ed156e 0xf241884ab787ca 0x2d2612f825903a2) (w 0x192c23e86c50439 0x2dce341867d0926 0x51c23e849b0be9 0x1b14018802d0052)))))) (q (q (q (q (q (w 0x8c410e81a50666 0x24ac44186a116e6 0x1a940ea830505da 0x1a945b5852d1692) (w 0x184c02983d90d46 0x7525b9c42b0c22 0xf241828b7584be 0x21a448e8297079a)) (q (w 0x24725bcc06500d6 0x7525bdc925156e 0x19ea5a4cb49060a 0x2d243524b7d89c2) (w 0x2dcc5bc8b7b1693 0xcdc15a8053035e 0x1abc5b1834f068a 0x3643e9876b0af2))) (q (q (w 0x2b3455d8b271646 0x2b3634885028ed7 0x2dce3b487cd0586 0xbd2598c25f1661) (w 0xc143524b798732 0x2dac5a4892496f7 0xd143b581830316 0x18440298b63066e)) (q (w 0xad45938b230af2 0x1f4c3578abb01b2 0x10fc262867a8ed7 0x211c369863b0bc2) (w 0x1f3c38a87170f66 0x23441f285090f9a 0x230a2f0c18316d6 0x14bc5b1834516be)))) (q (q (q (w 0x235c46686a30d4a 0x1f4c3578b770ed6 0x1844029840d01b2 0x2aec59185790d92) (w 0x15a4063476b964e 0x68c350800f0d8e 0x86c10c82cb059e 0x1b1c2b481648597)) (q (w 0x6940028a9f0d42 0x98412f82cb0622 0x75410982190436 0x2c822b4c6a50d92) (w 0x15a43e9c3050602 0x151c296852f0a62 0xf645b586a30d4a 0x15e427f861100a6))) (q (q (w 0x1dac5938abb1646 0x2ada54fc6af0876 0xc0445f88ef00d6 0x2d7e57284429693) (w 0x19f434184930cb1 0x86c5c0c25916ff 0x2d245c1c1d50426 0x14c0d78a9f0d4a)) (q (w 0x2c8c2bc86c90c26 0x2a7e3b58b271576 0x1a0c1ef84c516e1 0x269412c82cb0bf2) (w 0x14c41808ab703aa 0x1a8c35285470a5a 0x2a7c46e88fb00d6 0x14c0d7840d07b2))))) (q (q (q (q (w 0x13fc36486110c26 0x2c9c55d8b230af2 0x2d6254fc43b0ed6 0x2daa5a4c8fb0616) (w 0x15e43528b490d5e 0x23bc1858924970b 0x2e263128442970f 0x1ecc0ba8b8707ca)) (q (w 0x84c5c04b8780d6 0x267c5c0c30103aa 0x1abc2f04b8b91de 0x1f3438a8b871692) (w 0x1a945c583e50a12 0x103454f8183170a 0x1b24308861300a6 0x2c9c55d8b230af2))) (q (q (w 0x2e0445f45e18ed6 0x179a54fc6c911ae 0x7bc346826d1622 0x1f34401874b0a02) (w 0x1ecc3dc87150e36 0x1ac31284430f73 0x6bc5c583e5153e 0x1b1a401c5790d92)) (q (w 0x23d40d28471042a 0xbb418084050d42 0x17dc2fa85690062 0x1b2435786d30c76) (w 0x18ec1ef89d0953f 0x75416585f70bf2 0x210c54f88fb0602 0x15e427f86c90f9a)))) (q (q (q (w 0xf7c58984409623 0x7542b482590bf2 0x15a6029840d07b2 0x15a2589c12702bd) (w 0x1c543d9806b0fa6 0x14b429785311622 0x200c27f86a30a8e 0x2c8c3b5843b081a)) (q (w 0x184c3088b271576 0xba23e9c3d900a6 0x15a446183830232 0x2374180830b1182) (w 0x1dd43d987d3117e 0x14bc2988b110e2a 0xf6435185470a5a 0x10ec27f8611035e))) (q (q (w 0x2c8c3b588030bc2 0x14c3098b271576 0x1b5a2b4c6a5081a 0x21040ea8b31066e) (w 0x1f5c470871f060a 0x13942d58ae3160e 0x1034473842511d6 0x1786357857900a6)) (q (w 0x14c2f083011705 0x15a435286c90c26 0x2c9c55d8b230ed6 0x26ec5c088fa8fa7) (w 0x1b2430980530fa6 0x2aec591876b0d4a 0x113456747d3964e 0x14c47d89690602)))))))) (q (q (q (q (q (q (q (w 0x200e35286a30c26 0xb8a567c4ff1639 0x1dd41ef87cf164a 0x211c38a85f90e2e) (w 0x2a7c58882cb0706 0x14c4296891d1206 0x96456784250a5e 0x1784180830b03aa)) (q (w 0x1a8c35287d31006 0x15e4591876b0ad2 0xf645938abb09fe 0x18443098053035e) (w 0x13dc55f42cb8d92 0x17860358b888ad3 0x1c5e47383e511dd 0x1dae06c834516c5))) (q (q (w 0x1b4a3e7c7591055 0x131433f47d38912 0x2a7e06485089007 0x1a8255dc2a705a5) (w 0x1c743a64abf865e 0x1df638e877c8e9b 0x2724567c2ab001d 0x71c10e4b0785aa)) (q (w 0x2c761bd86f29623 0x294a591c1270289 0x1c743b84a5381b2 0xfb41f3895e8e3b) (w 0x2b4e56982108ee3 0x2aea592c63b0da5 0xc045704b27833e 0x2dce06c8b729693)))) (q (q (q (w 0x14240c183df0bf1 0x2dce06c87cd16e6 0x1a2c5b7cb6f0581 0x1dac1a280d91703) (w 0x1d4e3a982108ed7 0x140a5c1c68f05c5 0x2e1e3698b8596d2 0x210428186890da5)) (q (w 0x1a445c34b898f96 0x1a1c2f34b8b8d16 0x2e3e0358442971b 0x2c0a3e0c7c108d5) (w 0xd5410e4b0386c6 0xdb41ad821c9723 0x2c1e1868b071727 0xb6c16a819b159d))) (q (q (w 0x24ac5c98882959f 0x1a641948a4a972b 0x1a2436b4a4b8c72 0x1c543e688430a02) (w 0x1aec59c86a2972f 0x2e660ba892e9673 0x97c0ea830f1672 0x14c3528b3d05de)) (q (w 0x75435f8afc9673 0x2cec12c81f7043a 0xdac5984b9b8d06 0x24c444d8b0d173b) (w 0x27044dd817502d6 0x15aa59cc3d91672 0x1b042dd856b8252 0x10ac3098b38973f))))) (q (q (q (q (w 0x2e8632385f69673 0x2e8e3b488450e4d 0x1d1a5d2c9d50f65 0xb416a4ba793aa) (w 0x2eae011807c9753 0xb0a5d6c23905a9 0xcac0af4baf81b2 0x87435e812f0d42)) (q (w 0x19f4249864f08fa 0x14c429681f71736 0x24ac35186a50a5e 0x71c0ba805307b2) (w 0x4be30986110856 0x4bc5d8c30f0d49 0x1ede41687b6825f 0xaca5b3c0d916cd))) (q (q (w 0x22c12140c38186 0x2ed657285049767 0x2134559868b1491 0x2aea5dbc71f0ee6) (w 0x19c42e4bb98602 0xc044e34bbb80d6 0x2efe32a85f6977b 0x5925b9c84516e5)) (q (w 0x58a5e0c30b0186 0x1baa5e1c26104be 0x2e6c2488b2f0466 0x11f410e865700a6) (w 0x18e432bc6bd0d7e 0x1a941ec82ed0d42 0x74421586110c26 0x2f1e29686a2978b)))) (q (q (q (w 0x8645e04bc5978a 0x14c0ea825f04c2 0x2f260b588829783 0x1b9c54a8bcb82ea) (w 0x1a845e083110592 0x19f4326847d0d7a 0x184c1ec852f0a62 0x75412c821b0856)) (q (w 0x4bc5e286a500a6 0x4be5e386a30c22 0x2164ca350e4d 0x24ba382c7070e0a) (w 0x2f2383c17516f6 0x1a8c352852f061e 0x1bb430880530e0e 0x5d449789b71672))) (q (q (w 0x140a05ec2cb025e 0x24ba097c7150f9a 0x2ad40ea47078616 0x24bc44c83631606) (w 0x2bea54ac17502d6 0x2e4c5dc82d5005a 0x1a9255ac2a70602 0x1c1c54a4afb8602)) (q (w 0x14c1ec8afb02ea 0x2a564ee87668e0f 0x13940808a530a52 0x1d2641687489607) (w 0xc145cc4b398e52 0x103458189151783 0x2f164f985289607 0x171c4d18b730fb1)))))) (q (q (q (q (q (w 0x4045a5818b0a52 0xc14187891511b6 0x10345818175125e 0x26242728611035e) (w 0x1a9438388f9017a 0x2c0e59b85288e0f 0x14aa5b9c101053a 0x1c745d74bc781ee)) (q (w 0x1b4c5c5884b179b 0x2d1e31c8b469717 0x2f3e0bd817f175d 0x75255ac1d11569) (w 0xf7c2804b07960e 0x1c1e165870697a3 0x1a0a5e9c6bb0df9 0x13945714bd5968a))) (q (q (w 0x2f5616e8bd497af 0x2f4c47d830b1261 0x1c6c3bd82e906f6 0x4045b985290fbe) (w 0x2dd45e9471b89ca 0x1c6c490898b1762 0x1c6e35281af05ba 0x2dce4908305120d)) (q (w 0x75448b825f17a5 0x2dd63528bb1060a 0x24c447e82ef17a5 0x1c6e352871b16ea) (w 0x2c344708b0b1105 0x24ac47e81d10602 0x2c2c5ce8880961b 0xc2c18281d511be)))) (q (q (q (w 0x1c7c3e58b0d1762 0x2dcc2728bd70fae 0x184c38d86a507b2 0x5d45ea840d00a6) (w 0x1a8c2a3844d0842 0x13fc05e87070d4a 0x2d5205ec61300a6 0x10ca226c91f0a82)) (q (w 0xf644b587078a8a 0x7440ba844c8e37 0x1a8c05e8613038e 0xc9c11f8374889b) (w 0x142c37386e315e2 0x2d44351450b8d42 0xb0a586c5210e3f 0x142c0b24b559746))) (q (q (w 0x12bc25b8b9b0d2e 0x151421981658976 0xbb40ba891f1256 0x75418082f105de) (w 0x1844309805307b2 0x113435286a3017a 0x7dc586450b8a42 0x1a9430980530a16)) (q (w 0x10942a2896a8a17 0x2d4459f8b5a961b 0x2f4309805303ee 0x1a825a8c6a50d46) (w 0x151c215852d0cae 0x184430983d912ea 0x195e02981d505da 0x150438d898502c9))))) (q (q (q (q (w 0xbc417782ed0cae 0x2c345a881d50602 0x184c029844d0a16 0x1a9435180bd0c22) (w 0x113614e82e682cb 0x142e35185410e3d 0x1314506818b16ad 0x14b40358b9b0cfa)) (q (w 0x2d34586896b12b2 0x232c48288e912f6 0x86c12f8bd30a16 0xc2c1828b4503aa) (w 0x1a9435181651762 0x184c02981af081a 0x59636480bd0c22 0x14c1ec842113f1))) (q (q (w 0x1514354450b8c22 0x1474012800e8caf 0xb5c103869f0556 0x297c56781970466) (w 0x66c27a800e8e37 0x2bac52f82d70d42 0x11e4583859f0e36 0x1514219846d08ee)) (q (w 0x2b3c3548a4b0a82 0x18440e581c7061a 0x1c6e1ec805314be 0x2d3a38fc4030bf1) (w 0x14c1ec84330c26 0x292e2f9867e93f3 0x142c59f825913f1 0xd545e5421b8436)))) (q (q (q (w 0x10cc23c8ab5043a 0xb5411c85410a8a 0xc041538b490d52 0x297c38d821b03aa) (w 0x86e0b2805307b2 0x86c285c2cb12f1 0x7b210dc165017a 0x142a38dc18b0c4a)) (q (w 0x245205ec165017a 0x50a285c989169a 0x22c05549f9824a 0xb0434586d694bf) (w 0x1c543b48843156b 0x1da614780aa8e2b 0x1c6a421c4030a3d 0x4940634acf80d6))) (q (q (w 0xe845cc4aeb81c2 0x6bc28589c10e02 0xb2c35288f91782 0x184c20684b70856) (w 0x1c1a0b2c21b02ca 0x86e1ec86a3167e 0xb2e424876f1569 0x14c05e81650435)) (q (w 0x5964278744817b 0x4a40a1450b8ee6 0xd3c06d8b6e8e0f 0x2ad63be82ea8ee7) (w 0x1a4c33081810f9d 0xcfc15c84a704aa 0x1bc44e5862b0456 0x20d436986d70b9a))))))) (q (q (q (q (q (q (w 0x1fdc42087ef10a6 0x1f6c3ef884f1076 0x13945eb8b770fae 0x1a8215cc5790d5e) (w 0xae2199c3330662 0x28843f442b98b56 0xc9c1bb47cf88d6 0xdde13080a2864f)) (q (w 0x14a23ebc0f70a51 0xbae17587db9602 0xde2510c3611721 0x2c7c3514b078472) (w 0x97c59e8701096e 0x14c5a283d903aa 0x1b045978b46961b 0x28bc1604b1f8c72))) (q (q (w 0x25f45a588ec969b 0x2c7c37d85a31212 0x14c5a2840d035e 0x2f458681c7150e) (w 0x2c7c37d4b4f8c26 0x2c340e38b4f0b82 0x2c363098053168a 0x7441778b3d1685)) (q (w 0x184c02983d9161a 0xac0534b0d8d4a 0x2c344cc4b1f804a 0x125c2fb4b0d817a) (w 0x2d0e278851a967b 0x2d8a3b9c5850ee5 0x17a25a7c34f0b0a 0x19f25a8c2c30d1e)))) (q (q (q (w 0x1aa25abc6830926 0x10842a34b6f8a82 0x1ac0f74b758856 0x182434386f89723) (w 0xf1c13f8a208df3 0x16144ff4bc18796 0xa2c1ca4bd581a6 0xb4a5ebc3c7079a)) (q (w 0x8dc37286990462 0x2f6e14083ca97b3 0x140a5eec09b0159 0x20ec4294bdf8b0a) (w 0x2f8e2ea861897c3 0xf1a5f2c08b0291 0x111a5f3c3cb0466 0x29bc4024be995ca))) (q (q (w 0x7aa537c6d5100b 0x2ea45dc41eb8e9a 0x286c2814ba9854e 0x1944344beb939a) (w 0xd9c10e4bed80d6 0xa3410e4bef86ae 0x2fce14683cc97e3 0x1b5a5facb290a09)) (q (w 0x28f25c2c585170a 0x6a41694bf781ee 0x203a5fcc2150552 0x14c17b4bfb908a) (w 0x2e942214bfd80a2 0x197432f8a58974b 0x3006346860c97ff 0x14a2601c5d50c2d))))) (q (q (q (q (w 0x139420989ff1436 0x1fdc40a860c980b 0xb123efc7df0d1e 0xb1606d834f0b0a) (w 0xf2c1e6839717dd 0x8745f78b18980f 0x2c66603828d0502 0xbaa603c2811441)) (q (w 0x2fca175c5290fbe 0x2da436c47df86c2 0x28ee51d884c97e7 0x2042604c63b0dc9) (w 0x28644264be197c2 0xf341468a0e909b 0x20b44094a19878e 0x1f365fd87cc9027))) (q (q (w 0x1b620b2c1651019 0xb12402c5ed100a 0x201a162c7d10eda 0xc8c5834807905a) (w 0xf2a406c2d705aa 0xd845108a0f04b2 0xf341458a0e960f 0x26c1354bfb878e)) (q (w 0x2c1c507827f1817 0x2c1e5fd83611442 0xf341c8839717e1 0x103430c4bf1878e) (w 0xbca607c1af181b 0x30042944c1183a2 0x304e09383349803 0x17aa60ac39b05e5)))) (q (q (q (w 0x8c16d4c1787be 0x49c0a14c198042 0x307602781d49837 0x29c260fc6470dc9) (w 0x12430c4a7184b6 0xb6c1548a709843 0x1bf2611c3cd05aa 0xe545ed4c258d2a)) (q (w 0x30a634e82d2984f 0xb5a615c6650df5 0x1c440004c2d8d3a 0x1a603484468e23) (w 0xf341e583971441 0x30c6407860a985f 0x2b2619c09b02c5 0xeac1d24c35812e))) (q (q (w 0xde610c8378874b 0xbca61bc1a305ad 0x1aec1d586fd04c6 0x271c12f82f69873) (w 0x1afc10e8c3b854e 0x30fe2e8860a987b 0x110a5d6cbad05ad 0xca43504c41976a)) (q (w 0x1e763cf879c9887 0x18323cfc25905f1 0x2be2622c4130ba2 0xe6c4e34af99876) (w 0x312604e84c2988f 0x292625cb470df9 0xf2a626c0470096 0x13c1794c4f941e)))))) (q (q (q (q (q (w 0x204641d881098a3 0xd6410e839717b5 0xfd42fa483b86d2 0xd6410e4bdb8c92) (w 0x36c5ef4c5386d2 0x314c12e8bd298ab 0x31662ea861498af 0x1e7e1cb879f0795)) (q (w 0x1bca5f5c4e517d5 0x19b45a34c5b8d5e 0x1e8a62ec7010dfe 0x2b6e1f8846b15b6) (w 0x301e6178c0717e1 0x1b8c617c6950bf5 0x8741d386fe98bf 0x18cc3724c61968e))) (q (q (w 0xf1c16a8c230d32 0x8ec0d44c2386ca 0xac0494c638052 0xdde02583768127) (w 0x19d2363c6390d8d 0xf6421c46758c6a 0x10d61ec84348873 0x10ca2ebc3dd0bad)) (q (w 0xf6c27e443387b2 0x102e1eb840a89fb 0x101a202c3d70809 0xf5c204440787ae) (w 0x10de1ec84368813 0x30a32cc6330cb1 0xbf462340c38662 0x191631586448663)))) (q (q (q (w 0x702321c62b0c85 0x5f40df41c182fa 0xfc61e783f0837f 0x198a20ec3d10839) (w 0xf3c1f746638c5a 0x1986316866087df 0x64a2e9c62f0ba5 0x5ec0ca419382f6)) (q (w 0x2ea61808ba8832b 0x2f62622c61f1889 0x85c5974bd986de 0x2fde0808bf6965f) (w 0x27c25a7c0db169d 0x18b45ff49f188f6 0x27b60bd89ec97ff 0x2387c70f0001))) (q (q (w 0x1d3c10840018e12 0x1d3e3a882108e13 0x8ba108c7550421 0x1d7412b422f8eb6) (w 0x1d463bf832084af 0xc823aac7810641 0x1ef423543218f06 0x1d763df846a8eb7)) (q (w 0x11aa3bfc7c308d5 0x1f1c23547818f8a 0x1e0e3ff85d288d7 0x174a3dec7fb0ba5) (w 0x20c434945d38ffa 0x1f0e41b86928f7f 0x1a4a3e2c8350d25 0x213c3a846939066))))) (q (q (q (q (w 0x1d5642287548ea3 0x8ba3dfc8450f7d 0x20b412b422f905a 0x1cae3fb872a84af) (w 0x1d6a384c83d0e11 0x20fc3c3475b907a 0x641f80008f0f 0x1d723a7c83f0e9d)) (q (w 0x20fc3de475d907e 0x1cee41c873a8f7b 0x1e8a3a0c8390e81 0x20e43d547a39072) (w 0x1f1e41c88188f57 0x8423d2c8270f49 0x209c3bf4211904e 0x1e9e3f587a68eff))) (q (q (w 0x1c3a3d6c7eb0f59 0x1fac3c0470f8fd6 0x1e4e3ca87928f03 0x3a3c5c7950f15) (w 0xf6c007447588ea 0xf5e1eb800e87b7 0x3a3cac8a7001d 0xf7400743d987b2)) (q (w 0x11be237800e87bb 0x3a23dc47b001d 0x251400747eb918e 0x1fee49a800e8fef) (w 0x3a3fec939001d 0x254c00747ff9236 0x209e4ab800e9033 0x3a416c93d001d)))) (q (q (q (w 0x252400748319202 0x20d64a0800e9067 0x3a41bc8e5001d 0x221c007483990ce) (w 0x36006847c801f 0x11f2003c00708f9 0x6043c1400b8016 0x174e0c085d288fb)) (q (w 0x27c23c1c1810f79 0xef462b47bd88e2 0x20f60c58b50877b 0x20fe0c58a69057d) (w 0x624150829f15a5 0x6a2422c2c70582 0x275441f484f8046 0x344a7483f94e6))) (q (q (w 0x219e4d980070016 0xb92443c1cb0c31 0x231e42b88a78efa 0xb5a472c23f0dcd) (w 0x2962480c19d0556 0x17ac31582250912 0x104c478491b8bd2 0x1054385493591ce)) (q (w 0x24e6293852b09da 0x24f64d283e512d1 0x2506153819b05ad 0x17a24a2c9f51399) (w 0x1baa4a4c76d100e 0xe7c1e549538b2a 0xf2a1cfcc53077a 0xf7c28e43bd872e))))))))) (q (q (q (q (q (q (q (q (w 0xe7e1cf83c692af 0xaa44f8c02d05a5 0x96c10e8b5197f2 0x308c1e683c717b2) (w 0x308e3d083ee97f3 0x2b4627484e715a1 0x1a3416d81830bd5 0x275428485010192)) (q (w 0x2a5c1604c47946a 0x29b254bca73146a 0x29b637586e7046e 0x2b4a5b1cb8116c5) (w 0x1bfa5c0c1b30372 0xd945fc4c578d76 0xb411e81a897f3 0x1b9c34c82d305aa))) (q (q (w 0x2d4416a4c658dd6 0x9fc10e4b518552 0x3e4385428b8516 0x31a61bd83c298cf) (w 0x47a548c5a71521 0xba2635c1ef05c2 0x30fa0f1c11f03c6 0xaa46094c6d836e)) (q (w 0xf2414586bf18df 0x31ce1518ad298e3 0x31d60be817b03d1 0x6340da80cd15a5) (w 0x7c40f78c6b030e 0x16e427b8ae898d7 0x4240634ae98d7a 0x4941558c7789f2)))) (q (q (q (w 0x15bc2354c7981be 0x26cc145887498f7 0x31fe2e3850298fb 0x17940da8ad10a01) (w 0x32060f881ef031a 0x3e4641c2a505c9 0xbf40888b78990b 0x14025bcc913054e)) (q (w 0x170462b4c878ade 0x322e2b68a8a9913 0x32361cc83a1122d 0xb92647c2fd1575) (w 0xe8462b4c918d22 0x183264ac5c11927 0x3a428c4c97836e 0x1b9a64dc5951933))) (q (q (w 0x107c4ed4c9d8936 0x29162c88a4493b7 0x327e2df85b910cd 0x1c005800d0ffd) (w 0x1ac1f284469943 0x32960da82e69947 0xb9406b81b518e5 0x78e64281e305d2)) (q (w 0x26ec003800b104d 0x21c03a80ae98e7 0x30d60378c34994f 0x2ba654c3a10791) (w 0x21c03a800709aa 0x32b604580a49957 0xbf417a4caf812e 0x319e07e8c669963))))) (q (q (q (q (w 0x18ac31886d51369 0x1e163c283509967 0x3343854cb58e12 0x140c3a981b501ae) (w 0x1a2c34486b305ce 0x1b5c18d8cb4996f 0x1e3a0f1c1e3196e 0xe3618d838d0422)) (q (w 0x147424c802b080d 0x1b5a65ac0e90292 0x30d44a74cb78d66 0x16344334cb9994e) (w 0x424087894e9977 0x92412586f2997b 0xf4c1e78500997f 0x92412586f69983))) (q (q (w 0x1d6c40d86449987 0x18ac1128485198b 0x33163158cc4998f 0x1d7e13c87090ebd) (w 0x1912664c75b0f91 0xbf416a4ccb844a 0xea46054ccd854e 0x33461d68c56999f)) (q (w 0x334e1e883cf0bc1 0x317266ac62f0bd1 0xbf41cd83c506c2 0x92412382e899af) (w 0x91c13c41e383c6 0x179400081ed0ec2 0x3e407e850907da 0x8940f1811b022e)))) (q (q (q (w 0x92417141e39982 0x18f41f58af68bcb 0x336e19d8cb699b3 0x18f42408b8d0da5) (w 0x33762e08930971b 0x30fa66fc03f0c19 0x2b42670c24b048e 0x3304281850907d6)) (q (w 0x33961b28ccc99c7 0x179a66fc03d19bd 0x1ac0f64ce78ba2 0xbf41b28aba99d3) (w 0x121c24585ec99d7 0x3f407c800099db 0x33c63278a0e99df 0x33ce16c86990dcd))) (q (q (w 0x33d6318862d0de1 0xa8c3b08cef05cd 0x179a677c75f04f2 0x19943804cf78916) (w 0x33ee26f867e99f3 0x17a267ec4f10a39 0x1ac2224cff8b9e 0x340e25386f09a03)) (q (w 0x1b5266ac62b19a9 0xd42682c63f0446 0x1d841078cb30f0e 0x245a107c27919de) (w 0xa9c65847878b82 0x341e26384449963 0x111a684c03107ad 0x2b746824d0b899a)))))) (q (q (q (q (q (w 0x640f64d0d8c7e 0x3400587f69a1f 0x19943814d11800e 0x13c429f8a3e9a27) (w 0x34560ef82e6947f 0x7c268bc74903dd 0x24ac6504b399672 0x17b60c185ec9943)) (q (w 0x3466240848515ed 0x198268dc29710c1 0x16b437a4d1d904a 0x18ac31785e69a3f) (w 0x348e35b86f29a43 0x291a692c66b1591 0x34a61b78d278c9e 0x135c0ae81390155))) (q (q (w 0x43c04b800b0b7e 0x27426b80aa9a57 0x199c21584c29a5b 0x34be2df809d09ae) (w 0x34c642c859510ed 0xe8462e828d0791 0x1e0440f86429a67 0x34de41586609a6b)) (q (w 0x34e6045864f0485 0x34ee369863b0d09 0x33c61e48cf10d09 0x9be13782710ead) (w 0x34f633481d10c2d 0xe6c66b828d18b9 0x1c005882c99af 0xf1269fc985001a)))) (q (q (q (w 0xd426a0c2fd0732 0x1fcc2234351870e 0xe3e3c7838e8fe7 0x4fa3c7c3371629) (w 0x196c5874d4381ca 0x109c0898538961f 0x13641f984589a8b 0x14e42db804510ce)) (q (w 0x109c27889db0a6a 0x10345af850087e7 0xf9429b853b09c6 0x2d7e4b289770a9a) (w 0x1d3417d81af03d9 0x352642b86f49a8f 0x219a6a5c4e70a01 0x14ea6a6c5970b1e))) (q (q (w 0x31726a7ccbd193e 0xe843804d51872a 0xd8c2c98cb49aa7 0xa041ca8c4a9aab) (w 0xd8c65a4c4b851a 0x15fc4bb889709e2 0x110a6abc56d0af2 0x2e9c0f64d5987d2)) (q (w 0x356e2e881b70bd6 0x33361b180e91999 0xf226aec1b703d9 0x137c6784d5f852e) (w 0x12ac3064cf1852e 0x6dc2e8862118da 0x358e3328b569ac3 0x358a6b2c2250bd1))))) (q (q (q (q (w 0x1bc26b1c6651896 0x98c10e4d678cb6 0x1a5435f86190c2a 0x35a637586e70c9e) (w 0x35ae26984d910cd 0x13c465a8d551975 0x78c6404cbb86c6 0x279c51a8cd915ee)) (q (w 0x11d404380aa9903 0x1634695809d09ae 0x13c465a8cbb1aaa 0xa5c63c83631366) (w 0x166424880aa9977 0x4fc0a485610296 0x2d7c65e80e5010e 0xd8c4d086c91aae))) (q (q (w 0x2ba453b88668297 0xd8c697814b137a 0x283a5afccbb052e 0x52c4de83c91a72) (w 0x2d7c4d58d5b0306 0x189414b83631366 0x259465d897707ca 0x350c03e414b9342)) (q (w 0x2ac057809702a2 0x52c64f808d09ba 0xd8c0ee896500d6 0x137c65c414b852e) (w 0x31e414b814b16bf 0x225c4968b7910ea 0x261c0b5817502e6 0x146c24a84068297)))) (q (q (q (w 0x140718b798a32 0x27426b80a69977 0x355635f86e49a87 0x315c564826718c1) (w 0x19a430d4d579a52 0x35be27c853c9adb 0x61c1a3863f1009 0x35ce0058d089ae3)) (q (w 0x185a6bac007080d 0x35de33286fb0d2a 0x2f437d86950c29 0x205a6bbcd770cca) (w 0x35ee1718d798efa 0x2e4c6bec3af18b9 0x169c3c04d7f86da 0x139c6434d818b5a))) (q (q (w 0x1c363868744990f 0x26ee4dd800d18e5 0x25ea639c82f0f95 0x150428c4d838b82) (w 0x17044aa4d8589e2 0x36261b88a769b0f 0x362e2dc85bf1941 0xc046c6c1111465)) (q (w 0x12e43814d8f854e 0x2f041338a209b23 0x872583cbfb160e 0xe526c9c28d0502) (w 0x1a6c30c4d959a52 0x15e448a4d978a7a 0x27425780a69b33 0x328429a8087004a))))))) (q (q (q (q (q (q (w 0x12542c68d8b080e 0x1504074851b1b0a 0x1d346404d9b89e2 0x1eec3d9877d0e5a) (w 0x5ac2e485ad088e 0x1ac312817302ea 0x1fcc2e64c818af2 0x2aec0c18ab68fe7)) (q (w 0x2be45ca81af0192 0xa9c0888c3b05ee 0x88c4024ab79256 0x31ac3af81870c7e) (w 0x214437a83870712 0x201635787270e8e 0x6d43c583511595 0x1a442738ad108d6))) (q (q (w 0x1424280863f01ae 0xd465cb8af7098e 0xc2c5e58d9b10c5 0x1e2e0b9817516de) (w 0x279c57b81e303dd 0x1df4396874d146a 0x83a0f1c7bb0f66 0x211c0f78c6d0496)) (q (w 0x29043be874d151a 0x2b4428087d50f96 0x178426384cb082e 0x5d40b581e31946) (w 0x6340db857902e6 0x1ac3128d5b030e 0x92c67741e387ca 0x1d3454681ef18da)))) (q (q (q (w 0x83e3dd87b10efa 0x24bc0f18d8f11f9 0x33746bb8d57124e 0x246445182b51262) (w 0x78e0ba892b1252 0x1fcc51a8cd906a1 0x15e43578c81100a 0x18940b9817502d6)) (q (w 0x179a1a8c06b07ca 0x328c66287b313aa 0x18942e5856f0aee 0x6dc10747f387ca) (w 0x14043e68c6c841f 0x105c2618ad10cb6 0x328c2f084cb081a 0x6340c387f3041e))) (q (q (w 0x34bc49385d11ab6 0x3284251809d09ae 0x24bc5748d891b16 0x228c5e582b506a2) (w 0x5d443189291232 0x1ac1f2862502e6 0x15e4632892e841f 0x30ec55b8b950ada)) (q (w 0x24940ee83010222 0x23f410781e286a3 0x247448f806b06a2 0x1e2c0ba816b124a) (w 0x83e14b83cc83c7 0x78c1a8c30b0d49 0x318c09f41e38296 0x278c172478b85b2))))) (q (q (q (q (w 0x4a409f47cd8f2e 0x107c2df85348fe7 0x109c037845e883f 0x185413181d4884f) (w 0x137c22f48058c32 0x18dc2eb4ab780de 0x117c01284568baf 0x31ae071851a972b)) (q (w 0x1ba24f8c9f105a9 0x291a640c4930922 0xcdc6044c9d993a 0x33be2a186a29813) (w 0x1b1a0f1c14b03c6 0x13e41ed4d8f8abe 0x367635786f09b37 0x1bf26cfc5c70da5))) (q (q (w 0xa0c5a3821d074e 0x2340a44da1851e 0x19342c889fc9b47 0x369e0f18b349b4b) (w 0x36a6141809b0155 0x36ae33683af0df9 0xb52608c3a91821 0x2926d6c0e91726)) (q (w 0x36843414daf812e 0x318c34f82d89b43 0x145628a82d89b63 0x2c1c6d9c17310d9) (w 0x369c18581e3130a 0x19c685414b8296 0xf8c31e85e683c7 0x342e24b8406930b)))) (q (q (q (w 0x190c1f887a7103d 0x36d60de82e69b4f 0x1d5c3a9870f18ce 0x129c25286089b6f) (w 0x2b400f80aa894f 0x36e60e182f2803f 0x14226ddc5b70a69 0x182a6dec3ed01ae)) (q (w 0x1ab434387030cb6 0x2c3430b4dbf8dae 0x370e37686151b83 0x10d26e2c3450da9) (w 0x11c42ce4dc78972 0x994051459d8b42 0x2142051c15f02ba 0x4ec04a42658f7e))) (q (q (w 0x2b411a8027093a 0x191c3714027814e 0xe7a09dc6bd012b 0x20ec5f845a18736) (w 0x2fc634486d89077 0x10ca283ca850a0d 0x19946254dc9895e 0x30860238c209b97)) (q (w 0x149a6e6c6490d09 0x193c3754dcf8d12 0x98c30981d69ba3 0x26c0ad426380a6) (w 0x14dc25b84349ba7 0x375e27c85391bab 0x37663ef8395078d 0xfc26edcc2d0bf1)))))) (q (q (q (q (q (w 0x2ba3d0c7050f42 0x13cc28e4ddd8116 0x192c0cf85f69bbf 0x185405e86169bc3) (w 0x270c50d8b649bc7 0x379e2ea85f69bcb 0x2926f4c5d50be9 0x14e26f5c09b04b2)) (q (w 0x150c4644ded89e2 0x37c60e98be29bdf 0x31461538c511779 0x200a6f9cd95073d) (w 0x104c2954df58c76 0x37e602781d69bef 0x37ee1ab828b16c1 0x37f61b58595142d))) (q (q (w 0x33126ffc5d51bc5 0x3fc3884e018452 0x1f04235893901f6 0x14ac51686089c07) (w 0x381e516860c9c0b 0x145a401c65b1005 0x150c3544e0989e2 0x2fee6fd8bfa9c17)) (q (w 0x75a6fdc3e514fd 0x2f843794e0d84b2 0x383e2d189cc97c3 0x37b2593c36d164d) (w 0xf9428441138226 0x5360a681409c23 0x384e2a885570a05 0x38560be817f05c5)))) (q (q (q (w 0x293a70bc1010a51 0x17543504e198612 0x387614e82c09c37 0x387e28b802f0a31) (w 0x2462710c175127d 0x15e46604e2382ea 0x16ac1c189f49983 0xf4c1e88e169c4b)) (q (w 0x38a653c82c09c4f 0x147a715c66d0e01 0x1852716c0e707f2 0x307c4a14e2f8842) (w 0x38ce06d82c09c63 0x1baa71ac23d0349 0xf4464b4e3786d6 0x17cc28e4e3987aa))) (q (q (w 0x38ee1fb851a8be7 0x38f633585c30e01 0x1aec71fc3690dc9 0x229c3f04e418caa) (w 0x12bc64080069c87 0x20ba640c46108ba 0x1b9c1ea83d30d5a 0x1f2c38e89d9066e)) (q (w 0xf4c06c85050faa 0x36aa722c29d079e 0x1c744054e478d76 0x14dc25b85389c93) (w 0x39362a085369c97 0x393e41787670581 0x1dd2728c30b05a9 0x188c71c4e538f7e))))) (q (q (q (q (w 0x39561448b569c73 0x292272bcd77128d 0x2d4c2f04e598d5e 0xa743df4e5b902a) (w 0xf4c14e87c49cbb 0xb0a72fc6af07aa 0x14429b4e618e3a 0x10b429d4e638a6a)) (q (w 0x15047314e65821e 0xd144ec4e6789e2 0x39ae14a82009cd3 0x14f2736ca770809) (w 0x2a1c4714e6f821e 0x39ce1858e229ce3 0x16541b58a551285 0x5ac4628885162e))) (q (q (w 0x25441c18919061e 0x238c14e8e5f05ca 0x1a943be89d51ce6 0x4043f087d915fe) (w 0x24cc2a3893f15c6 0xf541e783d307a2 0x3642824e759276 0x1a9273bc3cf07a6)) (q (w 0x19946e14e739ce6 0x39ee3328dfe9cf3 0x1b9473ec2cd0bed 0x3a0635687be9cff) (w 0x2912533c1b714cd 0x14f2522c4f10a7e 0xd3c160442d885a 0x3a1626984609d07)))) (q (q (q (w 0xf22743c6970dcd 0xcdc53b4e898cf2 0x3a3634b8e629d17 0x3a3e21881cd17c5) (w 0x3862741c29d1d05 0x13d428c4e1986ca 0x35563238d549d23 0x17e2749c25b0d01)) (q (w 0x38a42824e958baa 0x1c0274bc3cf07a6 0x1b8a74cc4b10966 0x123c24985170d2e) (w 0x3a761c182e49d37 0x307a74fc345057d 0x39dc4714ea18d76 0x1a942a2830b126e))) (q (q (w 0x28d471089190d46 0x33bc49d8e270fb2 0x144c16b4e2191fe 0x3a9604680ae9d47) (w 0xc3c7114ea789ba 0x2552711c93f0d4a 0x37fc35186651cea 0x38e466989471286)) (q (w 0x1edc4098e23118a 0x23fc2908e270fba 0x250e49f8e211266 0x2542711c2c9023d) (w 0x397c3568cd31c62 0x2a1419b882f0f6e 0x39dc74b87cb0fa2 0xf541e9829d01b2)))))))) (q (q (q (q (q (q (q (w 0x334c73988e299a7 0x250c49d8b3f126e 0x3884499893f11fe 0x1aec1b88c1e99a7) (w 0x38e473d89469c4f 0x254466087cb151a 0x22144a1814b1c4e 0x24cc49f88ff02d6)) (q (w 0x38e472b49479c42 0x39dc3e58a8d1b0e 0x334c4aa894711c6 0x24ec49f8b3f126e) (w 0x23fc71089331286 0x330673b8e70928f 0x334e4a18b3f1275 0x5d448c830f0799))) (q (q (w 0x1c7447f89d9066e 0x133443282950faa 0x33043e887b70882 0xf441e78cd3126e) (w 0x231449f8e211266 0x251c4628e71128e 0x391c69581da9c63 0x35dc7228c9d15d2)) (q (w 0x361c44289510d76 0x2acc1a1834512aa 0x80418781af1232 0x27640c18337040e) (w 0x2a1c471829d14a6 0x15c0338865052a 0x1f543be871d1c62 0x231466989371982)))) (q (q (q (w 0x24cc4a1893b128e 0x24fc47f894b1c42 0x2216269868290cb 0x23fe34284b30cf9) (w 0x19f2432c8651299 0x10d429a49438cde 0x252e1fb8e08928f 0x14da4aac4f716b9)) (q (w 0x38d42fa4b5d89ee 0x330634d8c9d8bf2 0x252669c1cb0405 0xaec3df4d878d76) (w 0x38260e582f68577 0x6923a0c7410381 0x192c2fb4e218476 0x38d617f82d49c63))) (q (q (w 0x2b8617f819d15c1 0x23f271cc5130bf1 0x125c2054e458202 0xb9a5cac457172a) (w 0x343fe4e5793ee 0x25d64ba800b000e 0x2e4c637c3a718dd 0xa3c141821d168e)) (q (w 0x14dc2188d9a9cbf 0xaa41694d9b8a76 0x9ec5264e71833a 0x19a413e867c949b) (w 0x812739c6eb15e2 0x110a73ac1c704fa 0x39de622841303be 0x296274bc6650c35))))) (q (q (q (q (w 0x692754c3870712 0x17d411c8eab8062 0x1b8c34a85f71d5b 0x220a757c64714aa) (w 0x3a416b4eb186e2 0x1c42759c2a70602 0x2f4a75ac0cf01ba 0x27dc1724eb7874a)) (q (w 0x3ae64ee89e30202 0x1b8c11f83230439 0x840fe4ebb8dce 0x13dc6dd4ebd805a) (w 0x1abc1a78aaa9b77 0x3afe1a686d69557 0x3b0634a836b0dc9 0x3b0e1c185ab1535))) (q (q (w 0x3a7a762c175115d 0x14aa74fc17b02fe 0x28b62098c45145a 0x36e2763c40d0a55) (w 0x5f46744ec9872e 0xf942f54ce982f6 0x3b360c0817b1d97 0x2f8a601c1d11805)) (q (w 0x290c2934ecf884a 0x3b462f588b09487 0x33ee136865b19f5 0x379a769c64d148d) (w 0x343ca4ed58c8e 0xb9a3cac0070016 0x2cdc2934ed78202 0x3b66080852a966f)))) (q (q (q (w 0x228a76dc19f177d 0x22bc352830b02ea 0x3b7e3328bd29dbb 0x1bca70ac37b1c29) (w 0x3b8e1c18ee18eee 0x14f2772c4970809 0x3b5a381c7030d2e 0x1bc2773c17f02fa)) (q (w 0x27fa774c6af0b56 0x71c6b64eeb8af2 0x1f7c6138a209adb 0x3b7445c4c279bb2) (w 0x3b7625c84329bb3 0x22dc58c4eed8c2e 0x5ec16180d110f6 0x5fc6ec889f14e6))) (q (q (w 0x376474f889e9ddf 0x3bc477788a29de3 0x16343ca4eef94e6 0x14723cac8b70b26) (w 0xc1445c4ef387ee 0x3bc44518eef1deb 0xf7c7684eef94e6 0x5ec2a2851b1c76)) (q (w 0x2ec444e4ed18302 0x22e476888a919d2 0x40417387790e92 0x293a768c17f02fa) (w 0x2f92527c8b9061e 0x216c3338a0f0f2a 0xf2445781731bfe 0x22c445c88b304da)))))) (q (q (q (q (q (w 0x1ac312862303ce 0x22dc0be8a4f113a 0x2ab445c479582f6 0x3b443ca88a9149f) (w 0xcdc3bc887b0e92 0xafc17380c901a2 0x3bbc45081010586 0x1efc2718ef11146)) (q (w 0x6040bd817f02fa 0x29cc4558dd9113e 0x19ac442479593aa 0x22c473d88b2910b) (w 0x22745f2c6250c46 0x39ee35288af061e 0x22e473d8e9f1145 0x376444f8a4f1152))) (q (q (w 0x3bc2527c6af117a 0x2a843a24e7b94e6 0x22744508ce90202 0x2ab418783051152) (w 0x5f473d88a30d4a 0x22e45398a4f02fe 0x22a23cac8ab0f2a 0x1a8c2a288af17ca)) (q (w 0x33a455688a8949f 0x3ba44574a4f949e 0x9d4454885b19f6 0x21443a38c7519d2) (w 0x212c35786d50c76 0x227c1a28e9f0e3a 0x340c22042759bb2 0x1d6c1ef840f0b62)))) (q (q (q (w 0x190c459881b1bd2 0x1ac31286231162 0x22941048aad1152 0x122c13a863b116a) (w 0x2c5441786d50aa6 0x5fc52788bd0d5e 0x21443d987470302 0x1c744258767068a)) (q (w 0x227c3ca88b91d3e 0xc1c44e88ab1bb2 0x60677a88a31172 0x5f40c08ed71141) (w 0x1a943ca877502fe 0x28bc773417f9172 0x376444f817b14a6 0x82618386a48303))) (q (q (w 0x22ba13ac5d51cf1 0x1dbc54285030af2 0x227c06c84e5179e 0x2f420bfc17f1bb2) (w 0xcdc54545538ada 0x216e5bd88b88f2b 0x60642d81811141 0x60442dcec51145)) (q (w 0x3abc2ca887a8303 0x189408f88b101a2 0x15144548ce900d6 0x1dec3a4872b0d46) (w 0x227477381010ef2 0x227c182830f1142 0x22ec0c088ab1bb2 0x37a20bfc6a502fe))))) (q (q (q (q (w 0x5fc42d41818a1e 0x216e34b851c82ff 0x22e2452c66d18a5 0x1894766417f82fe) (w 0x22ae59f88aa916b 0x22ee7628bb11145 0x19a45f78e150791 0x9b4459887b1bfe)) (q (w 0x22c40f3862302d6 0x22a445a806b19d2 0x22dc0be8543115e 0x22ec44e817f115a) (w 0x201c3a4876713c6 0xc144508a530eda 0x227c76288a302f6 0x22ac35286a31bb2))) (q (q (w 0x2d8a0bdc17f115a 0x12cc33a417d8af2 0x10120bfc67d0d0a 0x17d42cb887b8062) (w 0x29da44ec6eb0bee 0x1b1c350489f86d6 0x228619980c30252 0x174a0bdc17b1171)) (q (w 0xf5423e45d387aa 0xf561ea878288fb 0x39323c1c30118a1 0x14fc4a548a389e2) (w 0x22ae17f89409153 0x3a6a456c2971951 0x162c3de48af8922 0x22c60048dd68f7b)))) (q (q (q (w 0x328a459c2fd180d 0x14fc1f948b58c4a 0x22de3108d5a87e7 0x20245cc2211a19) (w 0x3d203fc07f0006 0x31b2040c0f1000a 0x13d465d40f18c42 0x22ee2398d6281eb)) (q (w 0x346245ec58119b1 0x120c5c649418906 0x293e1b58c709297 0x2a2e46c807910e9) (w 0x2a8646c8071129d 0x2e3624a84990289 0x14025e7c19719d5 0x1745688eb518f6))) (q (q (w 0x10fc22184cb098e 0x11aa5e8c17b01ba 0x2bca5f2c56f0aee 0xd343af4af38ba2) (w 0x17ca603c17b067e 0x1b9c3758cf30d2e 0x17ce07483710b2a 0x19bc628c00d1ae5)) (q (w 0x101c0fc84510d06 0x87401884970352 0x8f428c851d05aa 0x1a5c34c86bf0d7a) (w 0x29ac67986eb0c72 0x31b62ca80e906e2 0x2b4a638c11111f9 0x92418d80b319be))))))) (q (q (q (q (q (q (w 0xb9c0f482c3057e 0x1df43a6871d15de 0x2b4e0bd81b7053a 0x2b4c0f48223057d) (w 0x6dc14e874d0e3a 0x95438681e895a7 0x3c40db862119c2 0x337c059870e8e1b)) (q (w 0xb0c2f582e70036 0x1d1453989d513c6 0xb74432829d0e8e 0x6dc310818b0ba2) (w 0x4c161401b82f6 0x219414e871d15a6 0x13a43e140b385ba 0x332c38783ef0d62))) (q (q (w 0x246c00b843d0912 0x2cc40585eb0bd2 0x6c0f681e90076 0x1d5c38487a71036) (w 0x18346b082dd10ca 0x1c342e881b70c42 0x3c4316818b053a 0x13bc3e147a782f6)) (q (w 0x2b443e144ef8d72 0x33143d186b307de 0xfbe0bd84890f82 0x1f0c38284e71845) (w 0x1e9c1f786b909de 0x17a421e8489044a 0x2194059880b0bd6 0x3c43168d6105ba)))) (q (q (q (w 0x18340f6803b03d2 0x5ec2e881b70c42 0xfbe23e882e8167 0x1402277c1910585) (w 0x5ec3d046b997d2 0x1e8e14786848f43 0x29e4163491b8c9e 0x15b419b850315a7)) (q (w 0x24c2611c6e30dca 0x24ac2d185ab1aae 0x31ee0808bea98eb 0xa0c4314ca391fa) (w 0x87433781730d06 0x1bac650864f09a6 0x36241b886bd0d7e 0x15b42bd888314d6))) (q (q (w 0x248c63a892b1946 0x28542a1892115f6 0x199c6f14cbb8876 0x163c4938ca11997) (w 0x1a741738a6b036e 0x33666c4829b0d32 0x199c22d8b3b109d 0x29aa427c4d316ea)) (q (w 0x7aa674c6bd0b1e 0x18840db87e100ca 0x249c4e688630306 0x404136828319e6) (w 0x1a0c0648de318ea 0x134c65d89231242 0x19bc52a89250a86 0xc0447e830d1186))))) (q (q (q (q (w 0x105c2418ad083d7 0x183445a8bf50a12 0x2a345a98a850192 0x634400880919e6) (w 0x6dc45b85e70306 0x18ec48c89290ba2 0x24943128b290dd6 0x120e0bd891d00d6)) (q (w 0x185c257842f1735 0x7ac24189271ad2 0x2954251892b0d46 0x23f418688c30cde) (w 0x87448f86a50602 0x1a5c35f8c6d0c9e 0x29ac52a86eb0d2a 0x328a0f5c3711256))) (q (q (w 0x15b4352830118ea 0x7ac4918595123e 0x120e6748d891942 0x191c60f86950bed) (w 0xb3c241814b1013 0xc3446183710192 0x2272241c9230d4a 0x307c35186950a86)) (q (w 0xdc4490814b0c8e 0x1654352830d1186 0x362465081eb1246 0x114433d4b9b99d2) (w 0x1a8c2fa889d0cde 0x307c0cf8695043a 0x22761b886471aaa 0x213c32d80f1124d)))) (q (q (q (w 0x230c36d86a30cf6 0x1a825fac4d3124a 0x320427e884f0bae 0x193c0d480050046) (w 0x24741ef8bf50dca 0x22744928b650a02 0x28d44098cd905b2 0x1f843ec87dd0efa)) (q (w 0x31d42728101139a 0x24ac2418b9b0a42 0x23f418688c306e2 0x247c2b686a50602) (w 0x32840f589230b2a 0x17aa0f5cce91b12 0x2a343db88071cee 0x13945b287cb0fa2))) (q (q (w 0x125c37544838ba2 0x227618086a8909f 0x2e6e4f189dd1cad 0x7ae49181eb1795) (w 0x104c08f89f31c2d 0x248a5fac10100d6 0x125443d4c759796 0x13b407d85289903)) (q (w 0x39242f54ca38826 0x2da45ef4cbb8586 0x336634586910dae 0xc7618d831d05c5) (w 0x9245c1cb830c15 0x104c3044cfb8496 0x47a686c5d11a07 0x1aec6894d198202)))))) (q (q (q (q (q (w 0x34464cf8d109a27 0x1fa63ae87e90b69 0x14f26abc4130a51 0x15cc2804d5b89ee) (w 0x5ec38887a108d6 0x40c15282e69ac7 0x16043e985009ae7 0x6526ebc9e7146a)) (q (w 0x3dc51641958442 0x173451289cc945b 0xc0c17c4a258af2 0xa9c71a4dd98732) (w 0xa743e683b89c2b 0x12429d47cd8706 0x16bc3784e35808a 0x1ebc20e4e4d8d6a))) (q (q (w 0x16bc2d88a588f5f 0xa7c4eb4e5782f6 0x39ee34d851c93af 0x21125ffc17b17fd) (w 0x5ec5c0484582f6 0x1c160bd87049703 0x2b42000c17b0001 0x5ec3884ad182f6)) (q (w 0x1c2e0bd870a8e23 0x1d5a387c17b0e1d 0x5ec3ac475782f6 0x1d4e0bd87528eb3) (w 0x1d3a384c17b0e11 0x5ec108474f82f6 0x24e60bd89388423 0x2962671c17b19c5)))) (q (q (q (w 0x5ec1374a5982f6 0x1d7e0bd875e84df 0x319a1c6c17b0719 0x5ec6db4c6782f6) (w 0x380e0bd8e029b6f 0x3ad274dc17b1d51 0x1314342417b82f6 0x1c3c3a181be9d3f)) (q (w 0x3ad638787569d53 0x3b164bf818b1199 0x1912766c6750cfd 0x174457985e90912) (w 0x8c433f4ed18316 0x1c3c39e4ee7847a 0x17446fd473d8326 0x1c00588349bf7))) (q (q (w 0x19ea777c993001a 0x11aa778c64d09b2 0x1a3c3054ef58e22 0x3bde3be8a8d05ce) (w 0xe24770cee115dd 0x213a77cc1bb0cbe 0x1af42cd484f892a 0xb0a77dc6e50dd6)) (q (w 0x22945e94efd8316 0x3bfe31e8a58914b 0x3c06102802303fd 0x222a781c6990dc5) (w 0x3c1e06c8f0581a2 0x3c26120823f0291 0x179a785cb110c35 0x1f8c2c34ba5974a))))) (q (q (q (q (w 0x6439e45878eb6 0xf2200cc2bf0582 0xe3a39ec23f046e 0xbfc55d438f8422) (w 0x16a42d287c09577 0xbd40e18b049e1b 0x38ca582c30705f2 0xf8477a4e338686)) (q (w 0xa7408082e49e1f 0x18cc31c86e49e23 0x17d443d85f68c73 0x3c560d7861c9e27) (w 0x7c278bc0490865 0x14c30a4f198316 0x1eac20e4f1b8c2e 0x10c47374f1d8f82))) (q (q (w 0x3c7e0db8aee9cdf 0x11cc31a829716f9 0x1aac228863308f2 0x17dc33d8eab0616) (w 0x18cc31a82170bea 0x36408f42178c6e 0x11e61ef850888e7 0x1a8210bc2171365)) (q (w 0x1cb408f4b7d8566 0x399c27889469e43 0x85e10b899e928f 0x1c34115833f0ead) (w 0x2a3415f85e90036 0x1d1c3a28a7313aa 0xa744db818b03d2 0x244431c88f5036e)))) (q (q (q (w 0x9b418283c10616 0x85c31085d10c52 0x8ac3d3401b91ae 0xa7478f82bf070e) (w 0x1d1454689e314e6 0x62c3a389d50bd2 0xbca10bc6210ba2 0x18a61538cb11bf2)) (q (w 0x7a231cc6a51365 0x6c4d9470d842e 0xafa00dc2930c72 0x62c14e81f11572) (w 0x18d46f189928c73 0x6e00d89a90c6e 0x1eba31bc1011735 0x1d6469b47af8e22))) (q (q (w 0xbec2068bc691af 0x24460c185f691eb 0x17d200dc01b1365 0x1efa4cfc5f71d56) (w 0x389429549a989da 0x324470b49b38b56 0x2f1e60b851c936f 0x305e113822b0bd1)) (q (w 0x270a4c9c1751325 0x32c64ee8a0113a6 0x31ca50eca1d0771 0xd245ef858519b2) (w 0x6dc0c5870c98e7 0xa845c0470d8c42 0x15e43b54d37853e 0x6c4c9892a9bf3)))))))))) (q (q (q (w 0x106c0828c008037 0x1ac42b986d29257 0x264e0db82e28d63 0x20aa600c06b03e1) (w 0x14c21a4f238eb2 0x120e31184829e4b 0x6c31986350cf9 0x27dc46386f68037)) (q (w 0x16ac08083831c4a 0x27dc3038aca8c67 0x18cc2d58e251366 0xb1a319c1010706) (w 0x1a3468146358306 0x214c56188111386 0x17324d9c5ab1dd2 0x27dc4634d038b56))) (q (q (w 0x40472c88c793ea 0x2da45b249f78706 0x3c9e0c582be96d3 0x1412794c04d0869) (w 0x319c3a94f2b87ca 0x3cbe19b82c09e5b 0xafa76cc5ab1db1 0x301c3af8f31853e)) (w 0x3cce15182e2980f 0x3cd62d6865d0de1 0x3cde06c83e5152d 0x352e1f285731a95))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(12,51177306242105847302383458256748167174),(13,235),(15,936845489248256133),(19,8154397711225463095432),(52,99135754491495030840434705),(63,109962438246537),(64,116560313417877),(73,108313439240333),(74,139105000005852),(81,8191282194922742087814),(89,59488956659663841706005026728650768388),(94,1121523314164293729),(97,100067639189659),(120,13208364209366676987945),(122,8412688192242479177875),(137,7969961830873688367239),(149,9224371956933029240979),(151,1878051627853299732),(157,139103590645979),(165,1026920227353051177),(166,8228238735114278961292),(178,2941225),(189,15089819494550180372486),(190,4612122914324513988628),(191,1144044063160664238),(192,8707903660213745164501),(201,10773348923201055662084),(202,10773348927599706152964),(223,10847144907794660253702),(224,10847144912193109417990),(241,12101532540045925842961),(245,1139547607808778304),(260,16711606441),(263,106115490054289),(264,1806001728584532012),(267,89767428043307229095829545),(269,1121513419029667974),(279,128452353101016640017170444),(295,1396146124410445839),(297,7969952819276588228756),(299,128452426897000134244352014),(305,131404995559591),(306,1724945734069534770),(311,14905446628855839596585),(314,140204444541157),(325,1053948428160475281),(348,314474552673922235021151223861),(349,126035018141776923609833493),(354,128150748948012475185659933),(356,2793753),(357,15790975927630359339028),(373,2109625640725028670359478737354774),(398,1396149423549374502),(400,126941712344346214680379418),(403,9298023808193998979227),(408,1148524020133961878),(409,124258908332187),(424,16711688373),(443,113260906021007),(444,9298023808193663434908),(454,38085074315869460290191404),(455,38085074311363111413989420),(458,1148546560793501868),(463,9408979016953410076856),(466,1148546560659218604),(478,869295895434625199),(490,216060880781411),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(503,124836643967869845626306610),(504,11953940561512800755716),(505,9408956488511255027847),(514,954875284611965060),(515,1026932878649892996),(516,1026937276696404100),(517,1026937276964839556),(526,12027736546106405347334),(527,972895731106570441),(531,7969961828125110313095),(534,8191322758109539254407),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(550,1396146124611698710),(565,15053020595190753755202),(567,112709740839044),(569,1261054628464869384),(570,113809252466820),(572,1531332181376016404),(573,120406322233476),(574,224307217989731),(577,255046176864326375480163336233),(595,13208337187768711651407),(631,11363649242107861958661),(638,981902380739747986),(643,15827720793143261036564),(645,2548009),(650,66801010733996155004666020),(665,3121495),(681,1531345382561980498),(682,1270066224088440850),(690,1144036915261587611),(692,1017933926738911410),(693,9224371956933029675165),(707,2150173130585465956269840052797468),(718,138553297895580),(720,9408979016953410027703),(745,222108194734179),(747,15436906723),(752,12101519016052702871593),(754,11437229051170506792998),(758,13134824933800324931652),(761,1139536614101786781),(788,569510755752662843269804572840),(793,38387896242242555199627319),(794,1387199398966370324),(795,1860038328989442086),(796,257522055762161382530610438152),(801,1639370194458083372),(802,1639378441399271468),(811,136903493492920),(812,1135037413527748780),(816,1648378493358686254),(817,1648386740299874350),(826,1144045712428351662),(841,1909593318791725106),(856,1711436585126027349),(860,257519336601526065335468851208),(867,1144052860663316666),(892,7748766872050519959116362566647870),(897,77077802650529023699435670),(898,1751936540138848260),(899,990912327162503316),(900,1751958533056086060),(901,1787965337157812228),(902,38387195256937462955900969),(903,1823994134176776196),(904,1842008532686258180),(905,7748447747163028619411),(906,15385147558008749203476),(907,8412616116498780954676),(908,31133308234815862091358230),(909,89464237222577360865640456),(910,3547445),(911,1031448573777313925),(917,3514649),(918,3547417),(919,3219739),(921,3514653),(925,3252517),(926,130305081458861),(928,14647174191377277050886),(932,3481897),(934,3547433),(935,1769972931565568044),(936,124826092160020613624643610),(937,1783483730447679532),(938,126035017979635242799349786),(939,1819512527466643500),(940,1842030525603495980),(941,14352044320389790793794),(942,14499618272979467206722),(943,32038895664264827462058000),(948,936843839980814476),(949,563000536660975669),(952,1026930671908069381),(953,562996686222671901),(955,3137847),(958,3547447),(959,14794766178158820032578),(960,14942340130748496445506),(961,1121500773102297223),(962,117268165960611931365933084),(963,1004420926618452022),(965,564557484106178380711255556244),(967,1711471770773463132),(969,3350847),(970,139102985756733),(974,3547457),(975,869295895434616982),(976,247610980104290664207699984388),(977,129756332138641),(978,3285317),(979,886396201694690895436865437737),(981,3252551),(982,3318087),(983,252563344724350999821138575364),(986,3449161),(987,3481929),(988,54669328797662391313618084282545520648),(990,1139531116745236680),(991,1878068121400131634),(992,14610298737421724516418),(993,1945622115810689074),(994,1927607717301207090),(995,3252585),(998,38385793119740276307787798),(999,12950091770787864870978),(1001,14020088513049064480837),(1003,1540314091527749702),(1005,1400667318371532822),(1007,106115221594285),(1012,311992929976338370547801489474),(1013,756685010740740136),(1017,986391683024453772),(1018,3514721),(1019,1026900988382969956),(1021,900800198816596040),(1022,954843394345042004),(1023,864771401797632064),(1025,129754184147025),(1026,8523413684433464918150),(1027,3481957),(1028,139103590383780),(1030,623979815286658158755778363540),(1032,3449191),(1033,3481959),(1036,1134987379439861884),(1043,1143994578694602878),(1046,963850593599782998),(1047,1860053722890649650),(1048,819735405523927094),(1049,1035908187637710950),(1050,80273342496864),(1051,810728206269186100),(1052,657604719426961424),(1053,1139539361538703543),(1054,881506399244266231986032812052),(1055,126034354072493372836585513),(1057,8449599696438547349637),(1058,51177427936563469212387987541813526534),(1062,3137877),(1063,139101979844796),(1069,1130524467044843668),(1074,1491011),(1075,136354073264332),(1085,954875284611965093),(1090,140201625723056),(1091,1040455772025577641),(1102,136903694672053),(1103,139101979811997),(1104,628949710622483078592865738907),(1105,1121518367436087446),(1106,9408979016953410076861),(1107,1950092727203282966),(1108,1031445275377049801),(1109,824258248953725061),(1110,140200686092433),(1111,1139529467276435661),(1112,8486475169636828758163),(1113,128655813959861),(1114,12101519022650443767849),(1115,31133566403654604560826376),(1116,114861087508177387602190381),(1117,140203236368577),(1118,15385147564608570695757),(1123,115759333124481663594061846),(1131,33551602663459632861003820),(1138,1139548160584810669),(1146,846811137941312940441556729943),(1151,15839387824),(1152,8449437547607555735699),(1160,129757741858853),(1165,139102180974737),(1173,886468435123296013547863326727),(1178,8486403092793753395252),(1180,983027757818548728225922727940),(1182,9371972920119111884869),(1184,15385052987366054699085),(1185,129756265054383),(1186,38386863152510234679238678),(1187,616563660990074482535658275016),(1188,11400574283493642354724),(1189,114861087508177387602452557),(1191,136349240836228),(1193,1139540462392541341),(1194,120411020517526),(1195,990909030103941189),(1210,981901280825409620),(1218,107599010100150317097787465),(1225,11437445230550093021225),(1231,8707894651362471149736),(1236,15385134050510213890067),(1241,314474552969101674194794111049),(1243,103374594950228149008785430),(1245,1144034165945630846),(1249,12618036868861838114889),(1250,12618036870511105556559),(1251,855785096552554646),(1252,6936804533563372576901),(1253,1720444885033271358),(1254,1540282755446382614),(1255,779213455781740692),(1256,114860497212369227316109380),(1257,1720444882952806462),(1258,3416421),(1259,1387155418501308469),(1260,1387155418501275701),(1261,9408812373322977894601),(1262,3383639),(1263,1481735960290443286),(1264,255044061059611549399232200712),(1265,3383607),(1266,2547993),(1267,3416445),(1268,1589839396126556220),(1269,37783433354953239219109968),(1270,28318010464902690997973752619012672195767316824068),(1271,130857387319462),(1272,846777897163571333),(1273,2810137),(1274,12655038443398636167190),(1275,4686035996358532931639),(1276,990895282651824275),(1277,1396149973036736534),(1278,140204713017564),(1279,1531274456680013844),(1280,3383679),(1281,3137917),(1282,846776246285262988),(1283,7969952822025367494789),(1284,1387141674136125469),(1285,1067452076055625780),(1286,1067469668241670228),(1287,128655814025388),(1288,13208364209916567396422),(1289,977380080823631924),(1290,977386677893398592),(1291,140204712886460),(1292,128655814000824),(1293,2810197),(1294,1391648023146627120),(1295,9408695258289840373902),(1296,1053948428361834670),(1297,1148557007965921461),(1298,37782510954693660796125206),(1299,3137889),(1300,1544781406935744532),(1301,3449141),(1302,45640750174646680762785830),(1303,2548021),(1304,13134550210373355077668),(1305,1148519072331612310),(1306,3416405),(1307,2892117),(1308,139103590695108),(1309,3137845),(1310,58035228545044531001163830),(1311,1040449725718405270),(1312,3449173),(1313,115465033918161135642271766),(1314,1139528917520589001),(1315,140204713017532),(1316,14093884496543291547703),(1317,8781681617762845589669),(1318,1053948428160475305),(1319,76473192036150985205457041),(1320,136903694753975),(1321,1387155418165714980),(1322,139103590645948),(1323,139104060145843),(1324,262470492037476332793191841836),(1325,846777897163399315),(1326,959370087072440467),(1327,7674638263315883761806),(1328,869299194305118377),(1329,968384434159108228),(1330,6936804533563641110676),(1331,314467903397401868480129982505),(1332,13134550210372348305444),(1333,1139548159443640477),(1334,9335106464568734785710),(1335,1607853794636169276),(1336,1053947328648847525),(1337,3416373),(1338,139102986543292),(1339,139101979771037),(1340,2793781),(1341,1535756613347213332),(1342,25692699239112873404039188),(1343,257522057164249056065618214932),(1344,9334881264245931221140),(1345,7010591510958125162646),(1346,3514709),(1347,16711590057),(1348,869295894495002760),(1349,1117003217700716560),(1350,3383655),(1351,2941285),(1352,1720444883154198590),(1353,13171443699621292458022),(1354,2810165),(1355,15384967400829514850324),(1356,8523224521153614774407),(1357,115465033918152339079282710),(1358,869295894495019144),(1359,1531305793096949828),(1360,9150490364358582894632),(1361,3121461),(1362,1715904446934171668),(1363,4612235510911798231069),(1364,1391681012522254396),(1365,14020097521897922011165),(1366,16711852233),(1367,1387154318989631508),(1368,314474552304843223513463930918),(1369,11437553318590417354790),(1370,15975159621249294188566),(1371,972888033719361671),(1372,2531625),(1373,846777347407683748),(1374,1031448573777617060),(1375,1017928977325973682),(1376,274854729019115366590001463342),(1377,3449175),(1378,3137879),(1379,1724930340168548422),(1380,140204713033950),(1381,38387896201690914952200230),(1382,1531274456545517588),(1383,10920927395334150496294),(1384,262468981064678267941168398340),(1385,1535760461839237140),(1386,1139539361270243502),(1387,1711498158918287420),(1388,1387141674270367780),(1389,2150183033198643116711202311913476),(1390,13134635782615975370788),(1391,1711471770639220844),(1392,1031424932129874068),(1393,12618144956902162448454),(1394,2793801),(1395,6789194545579271790725),(1396,139102919516317),(1397,7859258829189088985235),(1398,1139536614974398660),(1399,1396149973036736550),(1400,1139539361270186141),(1401,107598235332395619655786537),(1402,76774980764688875326193806),(1403,126034501659974905484714052),(1404,8633904989444968202388),(1405,16711606453),(1406,1126024165750956215),(1407,3514711),(1408,2810167),(1409,26297162157928486757777430),(1410,75264266203021708254060694),(1411,1053948428026290321),(1412,1139534965237235890),(1413,12544222866021097578525),(1414,1121523314164293758),(1415,7449976913),(1416,8634116660276118233255),(1417,999903583431532694),(1418,1711437685778513980),(1419,107598124629397786098835497),(1420,1053948428026306717),(1421,1071976021816303792),(1422,1720480069539807342),(1423,936857034120347781),(1424,105565196656692),(1425,990895284665163916),(1426,1711498158918287452),(1427,8449437548707872874653),(1428,8412616123095850721344),(1429,125909249663172),(1430,105565330874422),(1431,1071976571437711533),(1432,106115489980583),(1433,106115624206397),(1434,117660629868630),(1435,28412966863738020437475350),(1436,10367538570177045364744),(1437,15973613741),(1438,1031448573240713380),(1439,16711868629),(1440,9298230998519091167436),(1441,972895731307806868),(1442,833265998501306502),(1443,140204578291884),(1444,1121496924677243028),(1445,3468379737511575330854),(1446,1400652473018236948),(1447,563017029335293981),(1448,8412562077158187901096),(1449,3514697),(1450,1265540635704983572),(1451,15973589168),(1452,139650862661729),(1453,116561118240852),(1454,999919528296767638),(1455,9150490380852599603345),(1456,1053948428026249373),(1457,4612100396326377136148),(1458,12544240884268099321929),(1459,98966516178965),(1460,14056873898312282554441),(1461,567044848352607465658708041748),(1462,114860497212360430753120276),(1463,136903627808952),(1464,227806659853984634505198206984),(1465,9187442420738211446838),(1466,1040450825162973383),(1467,38386973855493776128655380),(1468,68916741670855888258367620),(1469,16711688375),(1470,75566202600093828680941714),(1471,9298230998519090905260),(1472,2150190453584585897409895756611588),(1473,886458763938104537795170590758),(1474,37783433251362199170162708),(1475,37783433354950489835978772),(1476,15200680126069894455316),(1477,309521886043754412734392074260),(1478,923346238124040346),(1479,12101532526851584983081),(1480,10920940906132697063462),(1481,1053946228801650845),(1482,71637267500358471861739718),(1483,15385147558010427047996),(1484,138551351017569),(1485,15237433991081509568534),(1486,1139516820342235293),(1487,1148538865957093533),(1488,139103590695076),(1489,2531609),(1490,267426484283635815526437519368),(1491,2924841),(1492,1121499673590669445),(1493,900812295524917382),(1494,828761849185280148),(1495,1387155418031472676),(1496,16711688361),(1497,71333560125763489279221905),(1498,1481731012152557588),(1499,15237582613718174720038),(1500,1121499673590669476),(1501,92368641007625),(1502,1121500773102297238),(1503,1139536614974136484),(1504,8633945525690106814609),(1505,122057536102550),(1506,1265559329550417942),(1507,7221082576900328431826064871538724),(1508,105563586043968),(1509,12886179937),(1510,1950105371452784676),(1511,9334921796642577686697),(1512,31060567259791251540050830394205915729809016954901),(1513,140204713033918),(1514,1531292598621872157),(1515,9408893426020166074513),(1516,1139511872942645421),(1517,125909249663177),(1518,936845491261546632),(1519,12544348966810663755796),(1520,1616862093402554430),(1521,127008962560166),(1522,123314344747336099095494722),(1523,106115624272045),(1524,12581147876616525348872),(1525,3468402264857574031380),(1526,109960826789897),(1527,1053948428361777309),(1528,14020088505352483135548),(1529,12581242475300793319484),(1530,31133049957880832020783124),(1531,58035228545031334244384791),(1532,76473192193778621632389288),(1533,1053948428026093713),(1534,896317493198864519),(1535,314470321470415540720478142508),(1536,10920940906132697063460),(1537,1071983720276615343),(1538,31133234447846165530722324),(1539,51177813401382350662789591059287801872),(1540,139104999022653),(1541,8781505959783715618961),(1542,127008760971335),(1543,127008760193063),(1544,1040432681274720431),(1545,9224227824150620029085),(1546,9408708773487305965734),(1547,13134550210374361653293),(1548,846777897163235461),(1549,990895284665163924),(1550,819750800968704151),(1551,139105000005820),(1552,127008760733831),(1553,626473226449374387265144651796),(1554,140203706310846),(1555,1148546560793444533),(1556,1022420481855627428),(1557,140204511650014),(1558,1022418282630906004),(1559,1130533264211607716),(1560,15348186522466875359270),(1561,999903582626168977),(1562,936859235224002695),(1563,8449437547608159715461),(1564,9408978989464948195503),(1565,828762948898250902),(1566,626473528607488226524638052502),(1567,13208364209916567396390),(1568,257517220870620737397615394824),(1569,1017928977191755954),(1570,13208332683068834390054),(1571,8458230325794783761826883509592132),(1572,8781650092566125265041),(1573,1148548762568237233),(1574,792725353370058887),(1575,1053948428026249388),(1576,8634058124478226407589),(1577,1139539361538744494),(1578,12544348966810663952413),(1579,140204712902846),(1580,130857387729094),(1581,1720444885033402430),(1582,140202632265900),(1583,9335115476717939490980),(1584,1148546562739519660),(1585,125355601207437),(1586,76472970796818191319736488),(1587,1787965339640979460),(1588,869298094524989503),(1589,7969952822025031950483),(1590,1139536064345972893),(1591,9408965480865357799581),(1592,968379483134885942),(1593,309521885674788004414347255828),(1594,12886179904),(1595,968371786755506323),(1596,118209647976595),(1597,3468402264857574301716),(1598,1116998822943662096),(1599,12544222871518857281556),(1600,995412079304810661),(1601,1396149973036482579),(1602,170428463505427),(1603,1531277205727518788),(1604,140204712845502),(1605,139100838273117),(1606,106115690905654),(1607,869298094457921700),(1608,1396161518378606614),(1609,140204712902849),(1610,140204712845505),(1611,108202698242201285109932073),(1612,8117540287063797440669),(1613,9335025395928627847325),(1614,8449626707038980866180),(1615,136354408882380),(1616,981897982156210240),(1617,1540287703248609299),(1618,11437229051169969717255),(1619,7674750854955835465861),(1620,140200686092464),(1621,579421832369903868308970676357),(1622,6494033123002691993736),(1623,6494033123002691944583),(1624,124826276812127629019258942),(1625,208924121587772),(1626,564567156693471051244407005341),(1627,1711436584052031547),(1628,74961075566961964667256977),(1629,257522057164172478927826354196),(1630,136353871487108),(1631,1720444884831576111),(1632,8449559153044570308740),(1633,1720444882952527919),(1634,37480722203628425615786028),(1635,37480722203630075017445425),(1636,12433582936723997425730),(1637,1121523315976560737),(1638,959372835784401053),(1639,8781474434586324025489),(1640,140204712902839),(1641,8523224525001905701000),(1642,1603340298196131876),(1643,1148539963723669685),(1644,37782326446705681365180436),(1645,1711436584052072507),(1646,1004420927289540672),(1647,13208337187768711176199),(1648,13208337187768912715823),(1649,6896281739058667973788143892611076),(1650,1139516820879220884),(1651,13134568226422474448964),(1652,139102919237789),(1653,1139516820879220900),(1654,13134550210374026240036),(1655,16711868617),(1656,9335106454123709956241),(1657,9335043396581295685780),(1658,210015244607582),(1659,107598235323386772811522116),(1660,140203236507838),(1661,886458763716739078921877053478),(1662,990910129817288852),(1663,13135104156977221902372),(1664,12101532530700077023273),(1665,12987079838376689066064),(1666,14020088513049668231213),(1667,99135754568059523376398344),(1668,108312969494662),(1669,1067478469435760772),(1670,108202919607636520111628361),(1671,89464347758918367367462917),(1672,1026940575633997924),(1673,1148557008704356542),(1674,93693780387184392930508809),(1675,15680200863405396246536),(1676,1261055728110698504),(1677,869294795519344656),(1678,1783486482179801134),(1679,14093884496543492988990),(1680,1603340298196131908),(1681,1720444884026376251),(1682,140204712902863),(1683,140204712624301),(1684,140204712566957),(1685,4746631082646245205065238886621319),(1686,113811265822860),(1687,127008023109777),(1688,8154420226473410658320),(1689,140202632290492),(1690,269902968788186869195566759980),(1691,2150190453584401461496005454520324),(1692,76471494859125663271723153),(1693,14020462341507165143132),(1694,127008761110703),(1695,981902380337037398),(1696,869298094457921712),(1697,113809185407112),(1698,7969961829224622252167),(1699,8782753830911025701930268279209992),(1700,1945624866200469566),(1701,12544348975607361216585),(1702,1139547059999326365),(1703,9150557956290641444996),(1704,1148546562739675308),(1705,140203706269889),(1706,139103590383803),(1707,12618036865013211799574),(1708,99135754586070623149162501),(1709,999919528229519510),(1710,89464348038150891455676424),(1711,106115624304785),(1712,13208332683068297371689),(1713,31058303734152935824407730688187686110136752979972),(1714,107598235323386769858469924),(1715,1720506457818873950),(1716,9335106470618196394172),(1717,136354073288905),(1718,127006881996969),(1719,999917328065020051),(1720,2535603289261842402432283144724521),(1721,1396163716931960851),(1722,70730573144651400432124101),(1723,1148554809681100897),(1724,2941239),(1725,1616826354777866278),(1726,140202632143020),(1727,9408893441963151761565),(1728,122408425186410819356295234),(1729,1004420928631717972),(1730,1121517267924459668),(1731,140204712960220),(1732,139101979713693),(1733,1004420928095387712),(1734,1148536114828992690),(1735,1144052860663341242),(1736,9408965499558397796542),(1737,128655813984433),(1738,9408979016953410085045),(1739,8523395679381877997718),(1740,9297978721614351212598),(1741,8523395679932774531204),(1742,1720444885033402462),(1743,14020088513050138386527),(1744,1148548762568360081),(1745,8117490733720443977873),(1746,140204712829133),(1747,32946918275626545650696196),(1748,114360954527884),(1749,17114808495),(1750,70730019589193056174588061),(1751,792713258406576263),(1752,68916557090809215412502669),(1753,117657408643158),(1754,11437445226701466550279),(1755,421967749342159459622661963987299036446724),(1756,7010591510958326538409),(1757,1148538315999994054),(1758,1531279404817883141),(1759,517288685845201991186849101755144972238886),(1760,9187550532427432124542),(1761,1148554810150936802),(1762,14020088513050138124341),(1763,1076486768202145926),(1764,963885232645791878),(1765,1148546563343655089),(1766,125908041703600),(1767,1540298698834763798),(1768,139102986404013),(1769,855780146803818641),(1770,569517707998579934010404946054),(1771,15385147574503101579341),(1772,869295344739205270),(1773,8449491592453157060756),(1774,7674638263315883761800),(1775,990912328840544404),(1776,125909249466541),(1777,1121527164602957921),(1778,255046176938135870873455444041),(1779,129757876101284),(1780,129757876101316),(1781,788221753742688392),(1782,972895731307823254),(1783,9187455948035270967336),(1784,1040457421293019271),(1785,9408979016953410027701),(1786,130853695758417),(1787,12618036868861838041110),(1788,563003285440045109),(1789,257522661737839327822798422036),(1790,1148557007496159389),(1791,1121527164602982497),(1792,37480722203628425615786021),(1793,56826646987983072070380302455825514500),(1794,272378244514564324466885181462),(1795,12654934865557425012774),(1796,8523224525002509721750),(1797,136903627710648),(1798,1035925232349929606),(1799,1540353673946374166),(1800,12544240884268099248148),(1801,1531276106215890964),(1802,846777347407683732),(1803,1540278906820018231),(1804,139101174407337),(1805,1126026915805282482),(1806,1387141674270367764),(1807,990910679573217413),(1808,810740302977540228),(1809,187468209094664),(1810,103670074941846170930438166),(1811,1148557008569802909),(1812,1535760461839351828),(1813,140202632265903),(1814,8117540287063193264261),(1815,1071983720075485385),(1816,125909249400996),(1817,11363577191111095369757),(1818,999917878961578119),(1819,1139540462862344349),(1820,8449626718586067517589),(1821,8449581680390569533588),(1822,17114456254),(1823,1139548160517480621),(1824,1148557008569901229),(1825,1544768760739938326),(1826,864791189852258327),(1827,17114833071),(1828,2924853),(1829,972895731106570390),(1830,1720444884026613847),(1831,36875853429412795251048468),(1832,9187347846801680384148),(1833,1400686560898859058),(1834,130855642439849),(1835,2576128491667288936085707345477676),(1836,14093884498192558989367),(1837,13245217148622695071785),(1838,15385134050509878386741),(1839,9408893419422357889169),(1840,1950087779065298964),(1841,999917878962176135),(1842,999917878962151559),(1843,1121518367436087431),(1844,11363757346092111814709),(1845,761199607497760904),(1846,76472380410940788137238660),(1847,1040453574143393927),(1848,8449455565305607004329),(1849,76473266007797407371567261),(1850,1040432680737775752),(1851,59489605699247644798192750719882567717),(1852,140204444541154),(1853,1022438075987951764),(1854,8707894651363075236021),(1855,76473782525637571384910005),(1856,1878139039900123186),(1857,11363757329598631878676),(1858,972891332455989384),(1859,139102986592444),(1860,1076490616023007420),(1861,139101979516989),(1862,1130525566757953671),(1863,1040457422433755271),(1864,990910679572709523),(1865,1071986467646464175),(1866,127008962543780),(1867,140203236311206),(1868,140201759989950),(1869,2576128490155799620174094440783916),(1870,11437553318590417354774),(1871,15839133777),(1872,140204712960188),(1873,65592084914379326806704292),(1874,7674768869354344947848),(1875,923334691171475592),(1876,252559716987521837668862312452),(1877,887308094182588581),(1878,71335072983966311997833381),(1879,1139536614571540648),(1880,9334917296341484306460),(1881,9187437916045448609949),(1882,262463237744553761983627837444),(1883,9408979019155184738476),(1884,1860038328989499447),(1885,9335178529861501706414),(1886,6789194545579406041221),(1887,14020088513049064284205),(1888,1139540463332106397),(1889,945889557857517472536567668758),(1890,8412679160296561352741),(1891,1540340480276619286),(1892,7121271975400583848105),(1893,107598235323386772274618404),(1894,76775497444674020832575662),(1895,1040457422434017446),(1896,7383678546517717019819654160678953),(1897,140204712763580),(1898,139103724937380),(1899,1396163716932059174),(1900,12618144956902162350135),(1901,1139536614974202029),(1902,1076477972109123718),(1903,140204712976574),(1904,38387896273748508990152742),(1905,11474446838077608960055),(1906,1067469673342738564),(1907,130855843766437),(1908,14093884498193632993367),(1909,12544348973408069525524),(1910,69823804974946436332699782),(1911,119860593524832),(1912,139104194502857),(1913,8449599694789079015572),(1914,262470492037476332790507159556),(1915,1072180899670766655730818007062),(1916,4686022490505305563183),(1917,9335115467371016847516),(1918,11363649242107862130708),(1919,20771398479259925572409333558976823340),(1920,828759099802173573),(1921,139104060407987),(1922,954848888547090453),(1923,116558701961237),(1924,1067474069576982676),(1925,71939720383737310022566057),(1926,119687567288493311217205314),(1927,17614096571487847391846150224063021060),(1928,1396163717401862197),(1929,8707894651364618895560),(1930,1071983720075411495),(1931,963883583378350217),(1932,89464348029142593159110664),(1933,130857387704455),(1934,2150187984958800258232302042628102),(1935,11437445230550093045801),(1936,238045743972360),(1937,1652879341253935148),(1938,1035941177416278183),(1939,11363649245956354228265),(1940,1035941177416278159),(1941,12544240880419607224340),(1942,262463237744594295481530769412),(1943,1387212592636117012),(1944,1387141674538803236),(1945,1396149973305188390),(1946,14093884496543895789647),(1947,15385039467770274086965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c27585af0a49 0x3cee384881a9e73 0x7c279ec60703d9 0x134279fc18704e2) (w 0x332625284d19992 0x13d4157810715d5 0x6341f685ea95d7 0x3d0e03584469e83)) (q (w 0x3d163a981b50e15 0x3d1e07d80ff0e21 0x3d26359833f0da9 0x1cfa7a5c3030795) (w 0x3d2a7a6c1bf0e9e 0x13946eb4f4b8732 0x3d4639f81be9e9f 0x522421c0e71085))) (q (q (w 0x1a1c3054f538056 0x24ae0de892a9eab 0x28c27abc0250809 0x1340ae4a3187ca) (w 0x3d6e06e870a9eb3 0x3d7602c80ff023d 0x3d1c388841b0a51 0xfac67b85009ebf)) (q (w 0x14942558d9c99ef 0x1f942c44f618b62 0x37c063477f8efe 0x3d9631f86d49ec7) (w 0x3ac27b3c3eb0a01 0x91c0e04eb186ca 0x2f920e0c1ed03e2 0x16408f4be59e8e)))) (q (q (q (w 0x3da602081ec80b3 0x1bc2689c3a11a25 0xe0c3794f6b8d5a 0x7b40ca81ee9edb) (w 0x5c21e8ada832b 0x10f6294811f0952 0x10f27b7c12702b5 0x141424389cd1c26)) (q (w 0x1e2221ec4e50a06 0x1912108c3530422 0x31721a9c2c70456 0x11aa3c4cd3306ce) (w 0x16bc2d886af1e9e 0x34ce76f88fa98bb 0x2f4a7b2c3471ec9 0x3bd27b8c673075e))) (q (q (w 0x1d4a7b9c3e7081e 0x1a7417d47418e82 0x30f600d8c3c9eeb 0x8727bbc1d30c31) (w 0x6c17a8391072e 0x33cc31d85ec9ef3 0x4c68745ed8dd6 0x18c4317882e9a1f)) (q (w 0x3df639f81c09ef7 0xd060c28341058d 0x7c235ac6b508d5 0xd4c41e4f7f844a) (w 0x6144f643538316 0x1524f6c18b053a 0xc6c37a4055812e 0x199462c4f818d6e))))) (q (q (q (q (w 0x1e9420783f09f07 0x16243f187e50eb6 0xdac47e43f1890e 0x6c75b47a59102) (w 0x16042b987c08fc7 0x3ade32385fc8fcb 0x9e2798c33f1e61 0x1e823b1c70b0ec6)) (q (w 0x3e162818505090e 0x1b4a7c3c36b0791 0x361c4924f898d16 0x361c47c4f8b925e) (w 0xd4e41083529f1b 0x23c47c7c3a11dbd 0xcdc31a8c5e9f23 0x3dca62fc64714aa))) (q (q (w 0x3da27b9c3e1082a 0xdc0f64f698076 0xde7b48529007a 0x182a01ec0291c41) (w 0x3886150829f1702 0x23f215bc2b7105d 0xd2c1634f6999a2 0x1bbc1f7434b830a)) (q (w 0xfbe17382e5036e 0x162667685510b11 0x185a377c4890c85 0x1bfa676c5d50cca) (w 0x1742214f938736 0x1a542fa405d882a 0x40e0818c829f2b 0xe52641cf9111c1)))) (q (q (q (w 0x6c10e43958036 0x283e00d8a0e843b 0x2d8257cc01b15f1 0x6c5bf4b618036) (w 0x2bc600d8af096ff 0x28825c9c01b1725 0x6c5f74a218036 0x2d0600d8b4097df)) (q (w 0x22ca50cc01b1431 0x6c53848b38036 0xe9600d83a494e3 0x314a627c01b189d) (w 0x6c56a4c538036 0x318600d8c6095ab 0x1a5e0c01b1781 0x6c5fc40078036))) (q (q (w 0x2f5e00d8bd697f3 0x29b2527c01b149d 0x6c1454a6d8036 0x2e00d800a8517) (w 0x33c2006c01b0019 0x6c6b44cf18036 0x312e00d8c4a9ad3 0x32aa695c01b1a55)) (q (w 0x6c6a84cab8036 0x35fe00d8d7e9aa3 0x36b26bac01b1ae9 0x6c6f94dad8036) (w 0xe7e00d839e9be7 0x364a583c01b160d 0x6c6d04d938036 0x309e00d8c269b43)))))) (q (q (q (q (q (w 0x372a6cac01b1b29 0x6c41d4dcb8036 0x168600d85a09077 0x2fea58cc01b1631) (w 0x6c75d4bfb8036 0x293600d8a4c9d77 0x397a739c01b1ce5 0x6c6284e5f8036)) (q (w 0x2c1600d8b0498a3 0x2c42785c01b1e15 0x6c4524b118036 0x2296110875e8037) (w 0x238447d8d1311e1 0x3e4611586429a27 0xbe241bc007106d 0xe043ab4f97821a))) (q (q (w 0x1e1638487848703 0x3e662548e9b0fd1 0x3e6e003800d1061 0x7441418669199d) (w 0x3e7e00688189f3b 0x29327d0c6950df5 0xe841e583c706aa 0x3e8e32d868286ab)) (q (w 0x1f7e14987df189d 0x355a1b0c3610729 0x6746ed4a1b9436 0x3e961b1889a9bb7) (w 0x1c04654866d17dd 0xe527d3c3a10526 0x2c41b4fa98c96 0x11942da4837801a)))) (q (q (q (w 0x3654530446388c6 0x343f545b586ca 0xe4452647eb800e 0xef2530c3cd078e) (w 0x29841ac8c53149a 0x29866d58c60877b 0x17a26cac3af1c55 0xebc10e4fab8ba2)) (q (w 0x3ebe06c88de9f5b 0xafa7d8c03b0a51 0x2c7cf4fb38d16 0x3644764f9f800e) (w 0x118e3f684629f6b 0x2b523f6cfb30dad 0x17442f54fb38cda 0x3ee61d787009f6f))) (q (q (w 0x3a527ddc58f1ddd 0xa240fe4fbd833a 0x11417983a5032e 0xe945c98a6483fb) (w 0x16043f44a658756 0x2927dfc5510af2 0xa2410e4fc18136 0x49c10e4fc384fa)) (q (w 0x5240a1808b1f8b 0x67455d4fc795e2 0xb6c0cb8f789f93 0xea41d1821c9f97) (w 0x3f3e0b988629f9b 0x1a0a7e8c58f1941 0x97456a4fd38cda 0x136477886e50d0a))))) (q (q (q (q (w 0x170c6504ef18c9a 0x19b43404fd58b76 0x12441ae8ad51f86 0x1aec32686e30dca) (w 0x3f660cb8aba9faf 0x1c006800b001d 0x3f7611c86ea9fb7 0x3f7e2dd85c31ddd)) (q (w 0x3dc5fb8c8d05e9 0x1fae00587ea97ef 0x8727cdc00b1f35 0x1a7444343918722) (w 0xa9c7044fe19c12 0x3f9612681be9fc7 0x265a7f3c69d05e5 0x8727f4c90919ca))) (q (q (w 0x3f345414feb866a 0xdbe1b78fed95aa 0x8727f7cfc30409 0xa145074ff18d7e) (w 0xe461cb83909fe7 0x2b021cbc63b1749 0xf9c7874ff58ae6 0x41c08688349e1f)) (q (w 0x33406b87109fef 0x14141f2843c9ff3 0x198612a86609ff7 0x275451a85d119ed) (w 0x113c1568fee99ef 0x113e0e58fe11c12 0x872114c229057d 0xee2704cfcd1626)))) (q (q (q (w 0xa4c5b04fe1997e 0x3ff662983c69fdf 0x64a7cac6471f29 0x364c1e44193844e) (w 0x16141a78bf29fff 0x2e4c70a4bf398aa 0x2e4c7e68db89c2b 0x400615382d5175a)) (q (w 0x400e0868107129d 0x1862802c20911ed 0x34c44b4eed9dda 0x4026069888ea00f) (w 0x299417981c31c29 0x2652532c2a7137e 0x3248004e1582ea 0x402e8028209200e))) (q (q (w 0x403657f81171399 0x1e12807c1751331 0xc6c12a90118456 0x272c6ce86d70da6) (w 0x2882809c6af0af2 0x2e4c7ec4ec99d92 0xbe47ecc3a91f9a 0x3944a781c92006)) (q (w 0x31ca80ad00101be 0x2eb47f64c738d5e 0x174463989bd05aa 0xa9c8018fe31356) (w 0x13944558ae11342 0xd245c24ae1912e 0x3f0c75e43498d5e 0x27c456a835d0386))))))) (q (q (q (q (q (q (w 0xd244de82a72006 0x2a0c7f54b8589ca 0x65c05b8fcd187a 0xdbc4f88abb01de) (w 0x26f415384ff170a 0x2b8427288970692 0xbda1b7d00b202a 0x3944a781c903fa)) (q (w 0x26fc1538a6501be 0x22ac80141fd86de 0x36fa455c2a71466 0x2a142d18a8d1092) (w 0x16145ef8beb0f96 0x139419b8ad5137a 0x70c0e589ab13e2 0x3bc1d682f3035e))) (q (q (w 0xa9c27f80f7016a 0x7f44558a33112e 0xa9c805836f137e 0x70c7ec82f283fb) (w 0x28921b7c2a71726 0x116c7fb84c50b56 0x7d44198dfb0ff6 0xf643fb82f30396)) (q (w 0x13940868fcd1a12 0x3fc20fac18301ee 0xf6c17986a10386 0x4347e683dd1032) (w 0x1a840e18b469157 0x209c1ee83db05e6 0x2ee40cb810d1f9a 0x39406f82a706de)))) (q (q (q (w 0x7f610481fc944b 0x203616a8ad51019 0x28ce1b189c92005 0xe42532c2a71f95) (w 0x72417b4a83832e 0x28cc53280df129e 0xa9c49683631392 0xa9c0fa88aa9467)) (q (w 0x2ee47e48a25032e 0x7d607280df06de 0x7245dc8a830ffd 0x2ef461d82f71726) (w 0x400406f80e503ea 0x7f4153900b1466 0xdbe3ef892c83eb 0x2eb451083911b71))) (q (q (w 0x3b223efc2a71ca2 0x2ea407748ab854e 0x31d43ef80b51156 0x28f2077c36f09fe) (w 0x2a1442486d70d5e 0x2b54497858517be 0x8723efc4e5066e 0x65c2eb80bb157e)) (q (w 0x2ea45dc8fc90ffe 0xb74441880d0fbe 0x72461d8bbd1fc6 0x1f7e153836f05ee) (w 0x22ac7bc81971771 0x7d41b780ef0fbe 0x401480582a703fa 0x113c78b820481df))))) (q (q (q (q (w 0x99c25c821d0512 0xbe44f788870d52 0x7d617b82ad0d3a 0x23da0fec199177d) (w 0x3be077830705fe 0x1b5c72c81332025 0x1f6457f89e710aa 0x16ac2bc8beb139a)) (q (w 0x19a430b41338d5e 0x113e711850486df 0x244c4ca81010265 0x2d1c63740ef81de) (w 0xa4443a4133843a 0x20367038e168fbf 0xf0c142827b0265 0x385449683630742))) (q (q (w 0x225a443c0ef137e 0xd5449648ab82d2 0x221c07789bf1156 0xd561f5877e81df) (w 0x219a443c66f0d01 0x38944e64a258b76 0x29ac44b4a338b56 0x2d9251ec56d0af6)) (q (w 0x24b250dc4e51436 0x5cc43a4a659c32 0x2aee53289bc9507 0x253a077c0ef1c2a) (w 0x2bfc21e4abf808e 0x1dd43bd8a350e56 0xf561ea8f5095c3 0x58a5c2c06d195d)))) (q (q (q (w 0x2efc10e4ba984b6 0x96456a8e711852 0x1b5a5efc203040e 0x1a940774b6996d2) (w 0x2f7e0ce8bde81df 0x229a101c1af0405 0x1dd417248a78d1e 0x31be79087e0987b)) (q (w 0x17e42fb802f1dc9 0xa8c1328d2298e7 0xd4447e42658d6e 0x65c10e4c7582ea) (w 0x32be16a82db0552 0xa1c5c24d239726 0x36e60b5889a970b 0x21826dfc1011465))) (q (q (w 0x5cc43c4dfb82e6 0x223c0b489229c33 0x80e0c182029c47 0x3bc738c6a511ed) (w 0x3af61d086fe81df 0xdac4704ec98b46 0x1447ac4ee590fe 0x3d4612886f29e43)) (q (w 0x3d66077830d1329 0xc247e4c1751259 0x3d667ac80ef061a 0x219a7e5c8490da5) (w 0x99c75d4fd98cd6 0x3f8e35d8c571592 0x31827f5cf5911d9 0x2bc46934c619afa)))))) (q (q (q (q (q (w 0x35f67238af09a4f 0xc3c47081751fd5 0x3be0778f5911ee 0x2bfc40988550df1) (w 0x16c432e85250fba 0x30ac4d546f98832 0xfd42fe4f598b46 0x2b5460f4feb8c92)) (q (w 0x286c7ac89cc9fdb 0x13945b287cb13ba 0x28962e18a249eb3 0x1182800c55b0b35) (w 0x272452d8d6b1542 0x283a802c1dd19d2 0x19b45bf500b8c9e 0xdba809cbef06ce))) (q (q (w 0x1afc80ac21d1622 0xec78e50178d2a 0x47c4e685290b62 0x406627287270fb2) (w 0x47a7f0c3851fc1 0x15c08f501b80b6 0x27645178f10a03b 0x407e32d861a945f)) (q (w 0x141453f82b70f95 0x408620a8ef4856f 0xb042e9892b02f5 0x3d3c4098aff0f02) (w 0x16bc5398c5d0f7e 0x1dd43bc877b0b62 0x1abc1c182e5128a 0x5ee14e834509ca)))) (q (q (q (w 0x27743958a850879 0x276421ec7670ede 0x24ae0e58eec8ba7 0x174a62ec727023d) (w 0x14cc4e645d38202 0x1b52299c5ab162a 0x279c3df82bf0bb6 0x2f8461f45db94e6)) (q (w 0x30fe2548fbe97c3 0x3792776cbfd07b1 0x6bc1734de589ca 0xb9c1018a529f7f) (w 0x3644a68ae1087a 0x15cc52c4203853a 0x9341c650238b02 0x3cee79d8642a04b))) (q (q (w 0x5ec17285db0ee9 0xa74357834509ca 0xe9c589417b8706 0x2c4e1d482fa8bb7) (w 0x3bc4968df91329 0x28dc2e65027937a 0x196c6fa4a378a06 0x16ac77486d30b9a)) (q (w 0xcdc4ec4df58d5e 0x3d2c65489132053 0x26fc3ea871d0526 0x1fc454288491bea) (w 0x140c3e58a01146a 0x26542bc84e501b2 0x168c7c989129beb 0x3e4e26c86849e97))))) (q (q (q (q (w 0x409c1498df51379 0x5640554df581de 0x24ae086892aa04f 0x5ea815c2091be9) (w 0x30fc281417b8202 0x27745428e17139a 0x4ba61fc7670ede 0x502816c7750ada)) (q (w 0x3642e9502f8252 0x4042728c3e8ba7 0x37e4484817b13b2 0x2194077834501b2) (w 0xd34812417ba056 0xb2c78882e7187f 0x1f5454285ab0efa 0x364080850317d6))) (q (q (w 0x23f4491829d0af2 0x3bc272902b02f6 0x5ec5cc899682f7 0xb2e31d8e9e82f7) (w 0x5ea74fcf010359 0xf320bdcdf51762 0x106477a4df5866e 0x103480f4ef58836)) (q (w 0x40ae04e80aca03f 0x140a818c56f1ee5 0x28d4719850506aa 0x741f8435594e6) (w 0xb0c28285030a52 0x29cc51a8aff1c66 0x139417287750ef6 0x390c4e6401d853a)))) (q (q (q (w 0x1f647d8811e87e3 0x2f92719c0ff0e4e 0x1394282850307da 0x390e5e687d497cb) (w 0x16bc1c183551879 0xd5614e84e50b62 0x3a7261ec4b310cd 0x10cc30e4fb1853a)) (q (w 0x40ce327821c8c3b 0xdf41c050358dd6 0x16bc1c1801c86fb 0xe0613d8a6c803b) (w 0x1b9c57883af0dfd 0x3f0c4a150378d76 0x23fa1afc35f15e2 0x191c1af8d551f86))) (q (q (w 0xd7e2cb858f10ce 0x40dc37186531449 0x8721afc35f0d76 0x1a7415688ff86de) (w 0x26fa4a1cfcd05f6 0x33462d185ab19a2 0x3f0e0c184950bf9 0xed43f0871d13b1)) (q (w 0x40414e89cd07e2 0x40de18183bc876b 0x2cca81cc167112d 0x89c1084b3386f6) (w 0x26fa81ec31b2077 0x3e9e2d185ab1f4e 0x5cc1bd87df0791 0x225c1b58fa707e2)))))))) (q (q (q (q (q (q (q (w 0x244c14e810102d6 0x38544968995206e 0x720bdc17b01de 0x4bc3ba401d86aa) (w 0x35b45788d68825f 0x1f7e2b68c5e86ab 0x11f281fc2091211 0x151c351447d8e22)) (q (w 0x13fc821c43b2083 0x170c7cd50458a42 0x2bc437350478b76 0x3f462cb8fd0a093) (w 0x3fce5b08ff3078d 0x3daa825c20911f9 0xcdc11386e717fe 0x1c7442a89d914a6))) (q (q (w 0x15bc2bb87e115fe 0x2fac29383870ada 0x36427285ab07e2 0x1c748144f6b853a) (w 0x149c2b687e10dce 0x40a606c84e517d6 0xdec78885c7025d 0x1aec81485a30dfe)) (q (w 0x378a097c0d909ca 0x1ab442a8d679ace 0x249c826caff0d2a 0x16ac7b585272052) (w 0x391447e812f1262 0x82443286a5061e 0x1a94187892309ca 0x40b475d504f81de)))) (q (q (q (w 0x1bfc1bd82671e22 0x2ca37dc5a30df6 0x1d9c1f6902d951a 0x174410b82c31976) (w 0x27b2828c29d0316 0xf9453e49ed8312 0x40c428250538316 0x27745428ae30a06)) (q (w 0x40c627287670ede 0x2c2a53dca7b0a05 0x57a82ac76f150a 0x10545815057941e) (w 0x13340345059836a 0x20043a6902c80d3 0x17440c585e91016 0x39041ca502d853a))) (q (q (w 0x41762e18ac8a0b7 0x12f462b505f8cd6 0x1a82830c6bb0dfa 0x156c2ae86ff0656) (w 0x1b9c32a8ca1043a 0x418e35d8a471da6 0x2012832c1eb11c1 0x314c6784edd9dba)) (q (w 0xa5c26f86830cd2 0x2732833c17310be 0x16ac0809029209a 0x3aac1468684a09b) (w 0x17542fa85f708a2 0x33c46fd50698c8e 0x5ac82687a520d7 0x5ac43f506da0ce))))) (q (q (q (q (w 0x1a94182906ca0df 0x1774468506d86a2 0x47c529850503be 0x1f14396871d146a) (w 0x1ab43f087d915fe 0xa7481489cd166e 0x177606c84e50202 0x148427f906d2081)) (q (w 0xdac14583c8a0db 0x1afc1bd889310e6 0x25140b581731ed6 0xb7408088652052) (w 0x137c34250718b56 0xf22839c6a30a8e 0x41ac2a35075941e 0x1e9429084ff0d46))) (q (q (w 0x41de836907102d6 0x41e64388bfb1121 0x3e8a83bcb7b20ed 0x217c305829709be) (w 0x1c6434788e702e6 0x22fc08081b7166e 0x4044e687dd1026 0x13941a888f111be)) (q (w 0x41dc5bd85ab1f47 0x2422836d04f20da 0x41de15a90690bba 0x41ee829868f14fd) (w 0x148427f90770a8d 0x40641f58504a0ef 0x294c3b78a73150a 0x2634080818b20fb)))) (q (q (q (w 0x139421d90691212 0x21942ff80d9056a 0x29cc0c58a52a0ff 0x3c44840c77515c2) (w 0x41f2841c0d90202 0x364272818b20a6 0x151a829c29d0202 0x13fc83b85af20fe)) (q (w 0x244452950778a42 0x244621e85d50c8e 0x41de3519077119d 0x294c39681df023d) (w 0x273421e8b370fc2 0x3642728101053a 0x41fe63789cca0fb 0x1034842c1af17c5))) (q (q (w 0x47c1f78724a10f 0x294c0c281df0eb2 0x10f41c3838905ce 0x40414e908315c2) (w 0x1f121f7c0d909ca 0x2bfc01c838907aa 0x2cdc1f885d90d5a 0x177481489cd20fe)) (q (w 0xa7408080d909ca 0x62c1f2907a87ab 0x41de5bd9076a0f7 0x41441f7c3ef20f9) (w 0x219406c8909131e 0x3648289052a0fb 0x41de83b907ca0a3 0x233a637cc6f1aad)))))) (q (q (q (q (q (w 0x2ce408f5077a0ee 0x3c3e1e78f0e9673 0x3ff283bcb7b20ed 0x23b27fec3990f3e) (w 0xdba83bd07706a2 0xc2c5fc4b319662 0x413c836907697f3 0x1dbc5428c7ea0db)) (q (w 0x4bc4d2818b14a6 0x36427281010bba 0x1c74403883c98ff 0x285a83bc7d50fa2) (w 0x2c2c281856d0f4a 0x62c611863b20ee 0x2dec48b890b0d76 0x36483684e518fe))) (q (q (w 0x6141c6507da09e 0x174c529838d8362 0x2b8421e82e705ca 0xb74080829d10ca) (w 0x156c7cd508981b2 0x3e6e35d86e71da6 0x1e92845c34b1089 0x315c8308f9b02d6)) (q (w 0x422448b8e41072a 0x41f45bd8f9b8bb2 0x404097507da0da 0x168618285a0825f) (w 0x41f446e812f1182 0x394283ed06d209e 0x1a6435d88fb06ca 0xc2c64188fa9ca3)))) (q (q (q (w 0x42362ff8c838d4a 0xc2c47d8ec91f45 0x32472882dd209e 0x1a94836907d211a) (w 0x2fe65fc88fa9ca3 0x15b4764cec917d5 0x3b227d1c6bb142e 0xdac1b2887f0af6)) (q (w 0x39445fc86bb1f46 0x40483e906d209e 0x41842ad88369ca3 0x285c720839518ae) (w 0x3b261a888fb1da6 0x3b241b5836520dd 0x394683e906d1ca2 0xd4447d85a111bd))) (q (q (w 0x394683e906d1ca2 0x31fe63f85d92111 0x17742d18c571331 0x294c1c682e69d93) (w 0x17642e9843d15c2 0x2194841837b1d92 0x41b416e8101053a 0xe3682780d91ca2)) (q (w 0x245a764c3051211 0x3b243524fa396f6 0xe36728838d20fb 0x37ce476830b1be5) (w 0xd4447d4bf997f2 0xe34728906d1be6 0xc2c18288de871b 0xa7484082e69be7))))) (q (q (q (q (w 0xe34467506d8202 0x41421c6d04f1ca2 0x16ac1f78beb0ade 0x230c63f810101b2) (w 0x3946827838d1232 0x1c744ea863b1079 0x15b43f087d90dd6 0x41462728beb0a4e)) (q (w 0x3d041f58f4706a5 0x2ebc163868f056e 0x1f543e8871d100e 0x41440c586c909ca) (w 0x328215bc0d90b56 0x140c251856d14ea 0x1ab435e82b717ca 0x16ac828891909ca))) (q (q (w 0x41dc28142b781b2 0x308c373863b0ada 0x62c06c84e5056e 0xea47ba8618856f) (w 0x220c4938af103a2 0x2f94206841901ee 0x2a1457189cd1616 0xb1c3b3876f13ba)) (q (w 0x13940c582b7066e 0x394447e89191186 0xe3406c904f0b56 0x9c09289ce856f) (w 0x114c7558d09013a 0x3bec650854708a2 0x37c424a86a30bee 0x1b6c35e86951bd2)))) (q (q (q (w 0x8ec11880ae804f 0x17dc22884531d56 0x104c48e86a30bea 0x5cc4318027124e) (w 0x15b436d8b77081a 0x36415a852109fe 0x307c15a8eaf0d2a 0x413c72888fd004f)) (q (w 0x273e1c682b7124a 0x249415a86df1d5d 0x9145788bca94eb 0x3fc0c2871d108a) (w 0x140c5f58c230faa 0x2464272856d0dc2 0x1b8619b85ab01b2 0x24944e78a751d5e))) (q (q (w 0x413c15a88c3056e 0x196c6f142b7871a 0xdcc33687e2939f 0x220c2b686e715e2) (w 0x18ec83b8b0b0a06 0x29d635d818b1846 0x3f4457883ab20c1 0x1aec3648f8b183e)) (q (w 0x2bc48314be5924a 0x17546ff86710ce6 0x1b8c7e18c229be3 0x24947b48fd50ca6) (w 0xadc49886bb14ea 0x230c2728e5111fa 0xade82780d9071a 0xcdc3f0871d058d))))))) (q (q (q (q (q (q (w 0x194e0c59051139a 0x1e5616387951079 0x41941c682b71245 0x36483642b7871a) (w 0x47c68a8a52871b 0x1efc39287670eea 0x2354487829d1ef6 0x18bc318830f060a)) (q (w 0x13943528a7581b2 0x243c1828ffc9a2b 0x23ca728c0f70202 0x24a472883511a2a) (w 0x199c30d42b7856e 0x11c205845a9a2b 0x27b41614e518006 0x1e9482a82c69ed3))) (q (q (w 0x242c0c5906b066e 0xc3c27285dd1182 0x13fc3518547060a 0x3642d586a50a42) (w 0xf561f783d48bbb 0x17641ea90691219 0x151c18783510bba 0x219429084ff0d46)) (q (w 0xf5635285ab060a 0x5cc4308d1b20e5 0x2304310890b0c8e 0x13fc1ea85ff20e2) (w 0x1a94182830f0a42 0x419c47843d5856e 0xdac67845dd8c42 0x5cc42f8b671eeb)))) (q (q (q (w 0x148427f86a30a8e 0x35cc7c24f8b86a2 0x41fc7ae81e500be 0x1cb451a85dd1f16) (w 0x27343f087d90efa 0xf5445f8df30202 0xc3c1a884e50b56 0x151c21d830510ca)) (q (w 0x1a9429084ff0d46 0x193c1ca43d5856e 0x62c6118edf0bbb 0x245c486890b0d76) (w 0xc142728c7f1f36 0x1a9418783d501b2 0x230409788dc9f0b 0x3e14310890a9f17))) (q (q (w 0xc147c58c7f1f36 0xadc352830f07aa 0x282c14b907298ff 0x5cc42f8c830c42) (w 0xc3c1ea8c7f117e 0x148427f83510d4a 0x1b9a1eac2b70d92 0x1af43734a0b8d2a)) (q (w 0x87263fcfd11942 0x96436d8c839826 0x1a0c59d82ed05de 0x199c6b4861b0cf6) (w 0x29dc63f8b7509a6 0x249c5e586a30d4a 0x148427f86a30a8e 0x2cee35282b50622))))) (q (q (q (q (w 0x246c57881d11285 0x3dc431888309be 0x2a1429381731616 0xb1c3b3876f13ba) (w 0x13940c58b3b066e 0x1a8c2a389270b56 0x230c06c852109fe 0x31fe35282b50622)) (q (w 0x2cec36fc6df0dc1 0x249446182b51d5e 0x23f2370c3d518fe 0x249c3708209209a) (w 0x178c28246e187aa 0x1f6438e8a3514a6 0x139408089cd0fc2 0x412c46145e381b2))) (q (q (w 0x31fe31085e31677 0xc4475786df004d 0x249435282b51186 0xadc2d586e118fe) (w 0x39147b5402787aa 0x2464013820911fa 0xf5483286e107aa 0x3b7c32783a4804f)) (q (w 0x824461818b1846 0x139406c812f11fa 0x2f2a36fd0650d76 0x1b7e36f89251be2) (w 0x824470812f11f9 0x2f945e5412f950e 0x230c31081eb0622 0x1a9436f8927025e)))) (q (q (q (w 0xadc1ea80271262 0x178c2d79052804f 0x4be46788651212 0x4bc43283ef1211) (w 0x2344080891087ab 0x4bc1ea88d31182 0xc3c1a888ed01b2 0x9c352830510ca)) (q (w 0x1884467412f856e 0x24241f788ec87ab 0x4bc1ea88cf10ca 0x1a94182830f06a2) (w 0x47a097c2b7004e 0x79452983d59746 0x2fe406c838d0316 0x219418789090202))) (q (q (w 0xadc01386a5060a 0x294a097c5d9025e 0x4041c6843d03c2 0xc144328ec901b2) (w 0x1a9418788cf025e 0xd4447682b7004e 0x9e0138923004e 0x17dc1b483651d55)) (q (w 0x2d84837412f8bea 0x6920f2c29303c3 0x40453a42b78472 0xd4418288f3121e) (w 0x9c49484e50d4a 0xe362ee8a46804f 0x364c1f7c6670d05 0x1af435f88671ad6)))))) (q (q (q (q (q (w 0x1776333867a887b 0x38fa36fc09f0439 0x17dc1fa8eab087a 0x1b862ea86470bea) (w 0x126c488c55b10cd 0x19cc6298a47142e 0xe5462b8bd320c2 0x227c7894a759c82)) (q (w 0x213a5d1c5d50c8e 0xc4755840506d2 0x175432385f50bee 0xfec0d185f897cb) (w 0x31fe027861897f3 0x17d40d1884f0809 0x26842ea86470bee 0x19f26f8c43b0c4a))) (q (q (w 0xda45074e3f8cb6 0x3a542a98a6c9c83 0x7e61e481f904f6 0x154e1c882af05e5) (w 0xfd462884d30d09 0x17dc2fa86bd1b26 0x3c4e52682049d93 0x307c6aa86951d91)) (q (w 0x19cc5e94ec98c8e 0x204c7a080b29ed7 0x1dd43bc89d50e92 0x3e1614e818b0ba2) (w 0x18847c5cec91341 0x3bec24886849f37 0x40e27e1c64714aa 0xab443a8335024e)))) (q (q (q (w 0xefc6c982970d7e 0x140c645883c9ffb 0x20f65398a3513aa 0xad4645cffd0629) (w 0xe641e44ffd83ba 0x77415a83151ffa 0xe644894ffd804e 0x26c41e3837b2106)) (q (w 0x9c7fe9039929a 0x412e2d589949ffb 0x1f641bd8a3503f1 0x178c4e683f11342) (w 0x244c080829d2096 0x26c40bd84e50606 0x41fc02b820283f3 0x364080904b0bc6))) (q (q (w 0x244a101c9b102f6 0x9c0fc8203077a 0xfc60b58896877b 0x178c7d3c9951f4e) (w 0x29d481b89a11226 0x23640bd83bd137e 0x9c4d589b11ffa 0x10842a48b94877b)) (q (w 0x35ac21e88670dca 0x21d221ecce9113e 0x10f444b8cf102ce 0x9c2ec852109fe) (w 0x29d60048804887b 0x10f40138f8b12c9 0xef447b89ab12ca 0x2f646a043bd804e))))) (q (q (q (q (w 0x299221ecceb0352 0x30342924a65804e 0x11ac17d85b10d3a 0xfb480c8f4701ee) (w 0x140c28285750b06 0x1dbc53989dd150a 0x26840c582c70ece 0x225c4a689b109ca)) (q (w 0x1b822bac9ab03a2 0x259418a857503ba 0x23dc62983371356 0xdac5b38a0f03ba) (w 0x31f22bac36906ca 0x283c2ba83cb02ce 0xdac44b835906d2 0x3daa2bac027077a))) (q (q (w 0x160e6298369072a 0x244c82585e30ba5 0x26c40bd894d0606 0x244c2a98aa08bc7) (w 0x178c1018f131e02 0x15d446c8b11149a 0xd9447b8583137e 0xef419b836906b2)) (q (w 0xef601389ab12ca 0x154e17d81d11905 0xe641e481dd1915 0x77447b9039062a) (w 0x22b443a4575804e 0x2654550c1730dc3 0x21d413981e89623 0x1c3c52781830eae)))) (q (q (q (w 0x32406b900705b2 0x29b2139c94d1362 0x31ec1e4856d0502 0x106c1bd838904e6) (w 0x1df4409860d05d2 0xa6c34782a3054a 0x2cdc3f087dd0e8a 0x9c27289cd1736)) (q (w 0x3e6c82581b70202 0x10f2139c575004e 0xa9c4f881dd1d92 0x9c139891305fa) (w 0x15c22c42738aea 0x60c20684d503da 0xb64306887507be 0x1a3c40981730a02))) (q (q (w 0x1f743a287cb0536 0x6dc4e68b9b166e 0x219c4ca85490202 0x401c6728ce91226) (w 0x139429084ff0192 0x291c24d856d1f36 0x30e431444599446 0x135617e82a70736)) (q (w 0x288c2b6845918f5 0x17fc0ee84d51226 0x1cf4140813288b3 0x291c80383a10792) (w 0x1f5477b87ca8c53 0x196c6a9473d8a06 0x11642d186290e7a 0x288c2b68f9b09ca))))))))) (q (q (q (q (q (q (q (q (w 0x135448981b70202 0x9cc4df85ff03ba 0x1b9a139c0270aea 0x15b43ec86011d02) (w 0xa745f589cd166e 0x116606c84e50202 0x116426ad0371225 0x412c01389b102f6)) (q (w 0x2f3c1c8417b804e 0x5ec55d88f688b3 0x9c13988d90d92 0x180608090288aeb) (w 0xc242da46299f4e 0x40dc489862911ee 0x23642ba89bf0d76 0x9c4b2802704e6))) (q (q (w 0x5ac4ca4273877a 0xdac2bac897077b 0x9ce01382730b6b 0xda419b85e3189d) (w 0x9c526836511ee 0x180426a45e386b2 0x18043148f4a8c03 0x23dc2f189bf0d76)) (q (w 0x3ffa2f1c02706ca 0x2c3fd4601941e 0xf22314c00d000e 0x64c4ec43818702) (w 0x3974479419394a6 0x293e312907a9447 0x265481887df16ed 0x3ec3118c4107be)))) (q (q (q (w 0x2f944d5841318de 0x139452789a103ba 0x36403589b1129a 0x13fc139843b11ee) (w 0x7e410147df804e 0x9c2f1817b1356 0x23dc3ef88d909aa 0x15b42f6417b804e)) (q (w 0xf9451a89d516ca 0x27342e4899483f3 0x7e43d987d9116a 0x13941f2844f0192) (w 0x26aa0fcc10100d6 0x41fc38c90071746 0x40403584ff0876 0xd940fc89a12096))) (q (q (w 0x7e6139802702f6 0x80e3118df11355 0xf14227cd551b25 0xbf41b2819f0722) (w 0xa9c4f8843d19d6 0x80c0fc891305fa 0xd9413984ff03ba 0x5ea0fcc02702f6)) (q (w 0x9c0fc88d914ca 0x7e62da8b1082f7 0x5ee0bd8027137e 0x24b2101c4211a29) (w 0x2bb2013c17b004e 0x134c1f7417b87ea 0xfbe326868484e7 0x332a21ec3110d49))))) (q (q (q (q (w 0x163c37344d58d2a 0x378c334821c8b6b 0x178e32786950d7e 0x80a2f6c175004d) (w 0x163c2a98eef05e2 0xb1c14d8343111e 0x140c3ea871d175e 0x3f34326856d0db6)) (q (w 0x108477746db8c9e 0x1b6c3738d690d7a 0x134c2ee46db8c9a 0xd0c4478a771dde) (w 0x140c3ea871d058e 0x1bac372856d0d7a 0x23b47da818b0db6 0x1394352843d0bda))) (q (q (w 0x26522eec0270766 0x17762ee86db8bda 0x1c6633286671375 0x40d22a9cfcd0aa5) (w 0x1b9c34a86bf1a7a 0x148427f85468fbf 0x29961d3821c949f 0x291c76f8f710c9e)) (q (w 0x2bb62f186e69577 0x293e4b28a4f0d45 0x17b44c645dd8bba 0x5a444745dd8bba) (w 0x19a45b2caf11623 0xa0c3414b95804e 0x21bc44784df15e2 0x17b45ca817102d2)))) (q (q (q (w 0x8cc33e4b95804e 0xa0c5ee4ba38c9e 0x293c5ca85dc979f 0x293e3338e2e8bbb) (w 0x1c744038f5f06a5 0x29ec3ea87d10542 0x29fc1f583ed0a06 0x364272818b0ba2)) (q (w 0xa7c75a43538c42 0x1c7441783410542 0x8744058801048a 0x193c35686bf0bd2) (w 0x15b437586e70c76 0x1f6471983ed06a6 0x18842e8883d14fe 0x263c49f89910316))) (q (q (w 0x9c36484e5131a 0x20f62ee85ed01b2 0xe0c3108f851e3d 0x2e560ba88ec94f7) (w 0x20f641e8bd9804e 0x201c5eec6211f55 0xb1c611876d0c76 0x19bc33d4be58316)) (q (w 0x162408d8652981b 0x7c410f83750262 0x1f9c410826f1da2 0xd4c7af8cd50e1e) (w 0x201c71982a1053e 0xfb472789dd0e92 0x1d9c3b68a73079e 0xb1c53f86ad0d7e)))))) (q (q (q (q (q (w 0x62c31085d117ca 0xcdc1d986c909ca 0x263c4c680d9004e 0x2f6441e85dd0bda) (w 0x19ac48886fe86a7 0x193c32687e3074a 0xe9635d8a470dce 0x11442c4c2310d09)) (q (w 0x17762fa899f0bee 0xcdc422824516c9 0x26442ee8695183e 0xd043518647127e) (w 0x1c742f68f5d12ba 0x139428187d50e5a 0xd4c0138eaf0ada 0xd060138b9501b2))) (q (q (w 0x16264cf85890bed 0x1b942c786951ad6 0x17da329c6470dd6 0x219a3f3c99f0462) (w 0x165c2c78d6b181a 0x2bc44cf8695012a 0x22ac323865306e6 0xd044b28353004e)) (q (w 0x1af42c786e88683 0x194e0d7901e86a7 0xd0441ec5ed119d 0x22ae0d7871a8683) (w 0x299a488c3a71f59 0x36483d4a678826 0x8725b2c4e50c4a 0x1a5435f8bd99a7a)))) (q (q (q (w 0x17dc427887a97cb 0x191c60f86950bea 0x21ee2908546909f 0x58a611c43b0d46) (w 0x41141a04c399f9a 0xc47368fc29883 0x17d42fb87e70472 0x313e32385d5133e)) (q (w 0x26fc637c0d916ed 0x191c52a8a470ada 0x104c4ca8b651342 0x36a443a4c839356) (w 0x4f42e68177098a 0x36462f413d8ada 0x2f4454b4c5f91ee 0x1f743db87d9146a))) (q (q (w 0x2f441ef8c5e97a3 0x2c2c44b8af1027a 0x277438e8a350fde 0x33444e187e10fb2) (w 0x9c4a689b109ca 0x26ac2098623132a 0x26846278c83066e 0x236427f843b16ca)) (q (w 0x4f61a08c4111ee 0xcdc09e85d31225 0x25344d88c4f1906 0x23dc46c8b651342) (w 0xd0421d8c4109fe 0x1a543568d66827b 0x18ec4a482be8683 0x3dc457845d3866e))))) (q (q (q (q (w 0xc8c1ba49498dce 0x2c4e0e88b1286eb 0x195632a8fdd177d 0xafa2edc5db0439) (w 0x28741634b65830a 0x3142b384fc943b 0xab457e8335018b 0x2bf608290588acf)) (q (w 0x28404f82690c39 0x2862db8d5a813f 0x2b4230ec62115e5 0xf3c3d04ad187a6) (w 0x251e2a089468f43 0x4ca3d7c3d10f5d 0x161466c41339726 0x2b6e1e78ada95e7))) (q (q (w 0x3dca5dfc3d11e39 0xf4477a4bd187a2 0x27e130809e9883 0x1e22130c1bb19f5) (w 0xb745fb47898742 0x317e310902c97ef 0x39da132c38704c9 0x62c0594c838c3e)) (q (w 0x322e5688d628167 0x34322f9c5f318d9 0xf942414c6d8c3e 0x2fde3768bf68907) (w 0x4f2665c36b2025 0x403c0134cd195f6 0x33967288b4499b3 0x97c12d8b1b1d2d)))) (q (q (q (w 0x3b7c2a38abb15aa 0x148427f86a30cca 0x1ac68c4abb99b2 0x2aee55d813c9637) (w 0x34a4778904714c1 0x263a675c9030d76 0x34360138cfb82ea 0x1cf42d1865b1591)) (q (w 0x6dc08084e518f6 0x15b45358b108e7b 0x9c310873d14d7 0x3fb239ec5ed0d76) (w 0x31ec2d18ac90cda 0x1cf44c68a6b0d76 0x1aec0138d0d0bda 0x334466c883d19d6))) (q (q (w 0x1cf6822813d1576 0x39fa41ec1751211 0x17b44844a6b8c8e 0x80c67282729577) (w 0x362477784d30842 0x223c101c6a519d2 0x40451984ff02d2 0xfd46284421804e)) (q (w 0x293c6f48de70d7a 0x1754352864714d6 0x1dfa210cabb0842 0x140c0b489cd0aa2) (w 0x1dec51a8cf715fe 0x188417486f90eea 0x263c4c8898d036e 0x404519838309ca))))))) (q (q (q (q (q (q (w 0x8722a8c0270d92 0x3554342867b04ba 0x191c26f891b06e2 0x5c40b4886f111e) (w 0x154401381011466 0x97655d88650842 0x9c0808a3312b9 0x1cf46688abb04ba)) (q (w 0x28cc467425d827a 0x9c57d88c10202 0x97639e813d04ba 0x151c0ba889d1211) (w 0x10ec013852109fe 0x154625786148843 0x2f444ce8be3134d 0x385c0d78505081a))) (q (q (w 0x277479582e90206 0x1c942d78a3513c6 0x2c6c5fa907f0e4e 0x1ac21083830202) (w 0x233a081c02709ca 0x974013810302ea 0x2aea081c13d0e7a 0x97608186a5060e)) (q (w 0x26641da86bb0df5 0x9c27285ed11da 0x1afc819442184ba 0x1be657886e70dd6) (w 0x1bee269866f0d05 0x1f0a39ec4050bf9 0x743be86310c5e 0x139414e83b51e22)))) (q (q (q (w 0x28cc16e88650706 0x40451988ed0202 0x108412e80270d92 0x2ca00ec103150e) (w 0x1832081ca8d0e92 0x7436d425d9882 0xed634c82fa803b 0x10867e68c331c11)) (q (w 0x1f8a3bfcd790c19 0xe9669483a51f66 0x1f8e1d281011225 0x87248dc1890585) (w 0x1a5433d8edb0cde 0x31042d78526934f 0x1dd43bd8cf715fe 0x6dc31082eb05d2))) (q (q (w 0x13fc4c68203131e 0x9c1c1899109ca 0x307c6aa89a68407 0x3bbc26982030c8e) (w 0x4041b88d8919d2 0x233c4cc80d7019a 0x80e2f689092012 0x404406868f1605)) (q (w 0x4f4668820285d7 0x13fc2909041003a 0x391c09942038db6 0x166c50b45ed9a52) (w 0x3bc45308ad50b76 0x17b47238d290d76 0x13fc290904109fe 0x2d422f6c203027a))))) (q (q (q (q (w 0x8f416d435d86ba 0xebc56a821d148e 0xc5c433835d20c2 0xdc41d28a7719d2) (w 0x4f401383b3200e 0x17b4101801d0192 0x4f400e90071c4e 0x3ee209ec5ed0406)) (q (w 0x35343358133144a 0x17543388dc28407 0x17b63bb82e886bb 0x20da36dcba915e9) (w 0x163c3278a610b86 0x35f437c8a471da6 0x745b38dab01b2 0x9a406ccd90d76))) (q (q (w 0x82400e8faf1b7e 0x747da880d027a 0xf5a406c13d150e 0x24045ef83fb00e2) (w 0x36400e43fb9bb6 0x269e40688f71203 0x285c6948fd70405 0x244c6df8371137e)) (q (w 0x9c00e82ff200e 0x269c4068995027a 0x40144e4840a8407 0x13fc803854906e2) (w 0x80c1fd85211fae 0x4f44d3880d12ca 0x244a17fc01d0192 0x3248038dbf1502)))) (q (q (q (w 0x26fc1fdc80d003a 0x2654013820305fe 0x9a17fc9a7101a 0x240447b899507f6) (w 0x401a101c203101a 0x28f47ac89a106be 0x80c4df86bb0fc6 0x4f400e890111ee)) (q (w 0x7617f880d132a 0x403209ec64d1ce5 0x123c20242038b56 0x379a1afc44905ff) (w 0x1bda1fdc5d51d5a 0x1a7432d82fb06f6 0x103407b86190c36 0x27745008ae30a4e))) (q (q (w 0x180c292440b8b56 0x39d478b8f0a8a93 0xf7210cc2190cd2 0x180e005800d000e) (w 0x154e372864f0aa5 0x23ba3f1caad12d9 0x1be2406c8bf0c4a 0x223c480c5951f3a)) (q (w 0x5c40b4896d10de 0x1e524d3c175003a 0x1e560c58a7313aa 0xecc4d3843d1225) (w 0x272635d8948934f 0x175435186470bb9 0x3abc0c085468bbb 0x247a519c6a30c8e)))))) (q (q (q (q (q (w 0x29864828a3d96f6 0x23f45e5890110c5 0x282c598490182e6 0x22043d285950df2) (w 0x24043d2c6a5060a 0x2a0600e8a6102d6 0x2aee2d185ab1a25 0x248a540c9a71501)) (q (w 0x2a043528909060a 0x165471b4a81934e 0x160e2c18a1695eb 0xe6450bc2971f0d) (w 0x5cc0b58875112e 0x2a0448989a7125a 0xf2413f8a6c934f 0x2a044d3899494db))) (q (q (w 0x1aec47289fc934f 0x21c073814891cb 0x72c18381f493fb 0x3c0411e81ac83eb) (w 0x8247e44a8183fe 0x16444334b31934e 0x96c10e4b518b16 0x2cc4104899484b7)) (q (w 0x2cb44844b31934e 0x186a598cb311753 0x29347804bd18866 0x37641799003055a) (w 0x8240e583030732 0x29345d88912949b 0x3f6a4d3c9a71662 0x23d2526c58b0b22)))) (q (q (q (w 0xdec32d861b13de 0x102c34489d30de2 0x102e50089dd0b56 0x29a247ac2390439) (w 0x29a60c884ef07d2 0x3aa2598c29f0581 0x194c5214bdf89da 0x2fd676c8b9b0ca7)) (q (w 0x253a4fcc0e113f1 0x7347354c3381c2 0x27f44fc88351883 0xb0416183370306) (w 0x21bc4478a730b2a 0x3ec40ba81690eea 0x40408f8057053a 0x27e462087fe98f7))) (q (q (w 0xb0c19b818313fa 0x2f7a620c5950582 0x3ae45cd85270712 0x40416e886513ba) (w 0x2f7c3b38c4097bf 0x248c43185ab1796 0xa740ee85ff18f6 0x3106080811f00ae)) (q (w 0x3104668cb5b12d9 0x47c02d806100ce 0x290a620c101003a 0x248c2d58ed9203e) (w 0x28041738fb1035e 0x310439289e313ba 0x31064d3829d0202 0x26644e4c5951391))))) (q (q (q (q (w 0x5a40ba888f12da 0x33966208cd9803a 0x16ec7778f2f1da5 0x5d44cc8c5720c2) (w 0x2f2c2ca894899d7 0x247c49189310d76 0x252600e8c4119ca 0x5d400e8c7b12d9)) (q (w 0x310666c89a702e2 0x3c447d8837b19d5 0x1c9c3928a7313c6 0x269c14e81011882) (w 0x27745008bf49883 0x1a8a5fac5ab0202 0x31044968c7b942a 0x35224a4c01d1292))) (q (q (w 0x283c1c04c418efa 0x27f44fc894f170a 0x225c43a836b0b2a 0x744bb816b02e6) (w 0x2fd43924381932a 0x25245d88380970b 0x2ec45ca88e08703 0x24b21c0c38111ee)) (q (w 0xc4435289499c2a 0x33661c089a705ba 0x3da2672c3591b25 0x16ac1c3852709da) (w 0xb9c0da82dd10ca 0x2fec44b44ed853a 0x26540b9816b10ea 0x269c1c082dd062a)))) (q (q (q (w 0x31047884ceb99b2 0x1b9c53686ad06f6 0x217443e836b0b2a 0x40408f806702d6) (w 0x2e142d5801d1196 0x2e147c788dc970b 0x28cc4c64b85919e 0x33d42764c418876)) (q (w 0x28cc4d24cf78b56 0x24e43a94d0d8876 0xc6c0c28189133a 0x103416082c317c6) (w 0x343462b85a30a56 0x6bc1268c4119ee 0x3bf478882e706f6 0x29cc4f189dd1402))) (q (q (w 0x2e1458d87270e4a 0x40416e88650a42 0x33644d3829d0702 0x2ab44644b8599d6) (w 0x1f8c4ae4c419196 0x25c12080a48fc7 0x27f41df87fb141e 0x2fec57a89f914da)) (q (w 0x2fb4444836b0b2a 0x222a3fdc057155a 0x1fec4ac886b1eea 0x7408f806502d6) (w 0x33dc75c4bed8202 0x29cc4f189dd1402 0x16ac5f687270e4a 0x41844ba4bed8202)))))))) (q (q (q (q (q (q (q (w 0x160c1d085970b1e 0x5ac3fd897b1116 0x164431447fb823e 0x25a42c190610b16) (w 0x156c4ba4cf7955a 0x418462b85d502f6 0x25644bd896f0b06 0x3bf4788837b19ee)) (q (w 0x1c9c3928a7313c6 0x31043f18bed0ff6 0xe0400e8101170a 0x336467589a7053a) (w 0x160e16e843c82f7 0x3ae41bd8bf51a65 0x2c6c39288ed1576 0x33641d98aad11ce))) (q (q (w 0x5ec47b88e9117e 0x269c2ff801d0702 0xe0603c902a82f7 0x1a0a3fdc0410a55) (w 0x165482449a7852e 0x71c37c88809577 0x112c6e44b858396 0x39ec341810d0a32)) (q (w 0x9f433489430d36 0xd5437c83731a7a 0x1f7e2ca81cb0fbe 0x1a5c35e8d750a39) (w 0x2c00683d697db 0x1472620c40307fa 0x1c6ba800d07b6 0x74437c4cd98016)))) (q (q (q (w 0x191c13e8a8099d7 0x165473986f9170a 0x225a189c8810626 0x32429083130fbe) (w 0x3042189c17b01a2 0x33ac37c866913de 0xc6448988970b2a 0x25dc0bd80d10626)) (q (w 0xf8c8104313803a 0x149218cc447088a 0x34721e8c3d107a6 0x14ac52189390956) (w 0x1f7e0008f7c888b 0x3c24049839114d9 0x1a5c28e836b0292 0xdac2ca8af50dce))) (q (q (w 0x744898977112e 0xc4c0bd80d10192 0x149c12a89d28127 0x23da189c4451486) (w 0x13cc2b540938126 0x3b0a1c8c5950d7a 0x215c4ca84458202 0x3ec43bd877d15fe)) (q (w 0x24c47b8101125a 0x293c7a98d0a8127 0x1a5c35e851d10ce 0x2bd452a8a0b0dce) (w 0x225c1b58595113e 0x32400e80d112ee 0x2f7a049c09302f6 0x27740808b9b0ff6))))) (q (q (q (q (w 0x24e04988f68ff7 0x274e2ca8bcb111d 0x12bc20380030435 0x193432386831cf6) (w 0x19a44f7c27d06de 0x220437c8e7306aa 0x1a8c1048545170a 0x5ec06880c913a6)) (q (w 0x24124e9c0931762 0x24c00e89d30412 0x10341ef839693a7 0x186c2e78e7b0dc6) (w 0x34f41cbc62517ca 0x263467582130cd2 0x28cc03585950df2 0xc443f188cf111e))) (q (q (w 0x148435186a50a8a 0x34404980c9003a 0xf623f1c9d302f6 0x146421483f909ea) (w 0x117e2a2845f08c2 0x1a6c27a8c2107b5 0x117c28c851f004a 0x5d4480445f8a8a)) (q (w 0xecc3d247e38fc6 0x5ec06880930fc6 0x1f8e00e896c8f4b 0xbb41788af10aa5) (w 0x2804205834103a2 0xbb62d580930d4a 0x1e9453081750fc5 0x2a6a1a0c093003a)))) (q (q (q (w 0xe0c7d88e250eee 0x280418945538b56 0x71c4f7431393ba 0x1a8c2a28e7306aa) (w 0xd562ca86f90cd2 0x35a434184af17d9 0x227c1b582810dce 0x19a41aa83111466)) (q (w 0x1a9444785950df2 0x220a3d2c6a30a8a 0x1d8a3f1cbb106aa 0x7c40d881b50446) (w 0x62c312871b057e 0x219414e887d1122 0x2bb457a422385ba 0x22223b1c59506d6))) (q (q (w 0x4740b987630446 0x1d9c3f183111466 0x1e942a98bf50e8a 0x148435186a50a8a) (w 0x35406880930192 0x40416e817b0196 0x297c507411d8682 0x16d44ba4223877e)) (q (w 0x41cc13985e30f4b 0xdac0b9886b052e 0x154c2a3891f113e 0x47444586a312da) (w 0x344049801d0a42 0x4761a0810102f6 0x13d42248f7707b5 0x146422f83f90d36)))))) (q (q (q (q (q (w 0xf7c2f042738a3e 0x1ec430d8e7b081a 0x7443348d3d11de 0x22fc519831105da) (w 0x16543b183550df2 0x1a9406488ed0a42 0x5ec35185451426 0x7408e88e90126)) (q (w 0x24e08e88ed20de 0x24c4df89c9112d 0x744bb817b01a2 0xc40128cd2823b) (w 0x24ac08688271cf6 0xc1c0fa8657020e 0x4362a28272820f 0x19a41b783971349))) (q (q (w 0x1be46758a330426 0x148408388dd00d6 0x226c2ca810d12d2 0x5ec064811d01a2) (w 0xd5418841078126 0x226c08386a50ec6 0x47406880931332 0x4172083c17b0192)) (q (w 0x2724526410d8ce2 0x3dc40868edf1d76 0x5ec08386bb01a2 0x2bc476987a4820f) (w 0x222c35d8f71021a 0x24c00e810712f6 0x20da083c17b01a2 0x16ec2e1810d8b22)))) (q (q (q (w 0x3b7c6158dab1d76 0x23ec00e88e90d76 0x432049c1070126 0x2c7c203410d8b16) (w 0x5ee2758526823b 0x6c457741f58b5e 0x25c05342738712 0x4160828ca4814f)) (q (w 0x1e5441f80c912ad 0x1afc327860085db 0xb1a1a0c6e70dd6 0xa7479343559572) (w 0xfe654687a6872f 0x1bfa224c09b143d 0x117e35d8da51faa 0xb7415a83151431))) (q (q (w 0x1e961b583f08c03 0xbca3d3c59507e1 0x1a345e347e38d3e 0x357c541490189c6) (w 0x180448983991257 0xa4c18483c48c03 0x145628a85fa92af 0x272643a806712c9)) (q (w 0x6e1b483950035 0xc94350438d871a 0x27be0b5887c93a7 0x2c10e83db13a5) (w 0x16ec2eb800d000e 0x1aec62b8edf1c7a 0x23943738ebb1c8e 0x391c6d286bb1b0e))))) (q (q (q (q (w 0x117c0b78a4c93a7 0x5be4e985951c7a 0x5bc1d383ad0565 0x2c1ee83db0d42) (w 0x417c00686bb000e 0x5be6d289d30b16 0x1a8428e80b90565 0x1aec1d78eba874f)) (q (w 0x1c746878efc88bf 0x317c5ee880b0e9a 0x6dc14e86210316 0x287e3488ae293a7) (w 0xbcc17a81af1459 0x201c31d8cfe945b 0x19a43b6867d1bc6 0xcdc62983c1057e))) (q (q (w 0x17c0594a338d4a 0x62c310881303da 0x226c4488779042e 0xa740db816b05ce) (w 0x5ac4494a618202 0x357c0b98d3094db 0x178c32786e7141e 0x135452645e38d92)) (q (w 0x28cc2f186eb0dca 0x62c0b588890c4a 0x13b475c44d5955a 0x1c9453989e313ba) (w 0x5ac44844ed8e4e 0x27bc5308a6d09aa 0xdac1a044d5853a 0x13542f1c5950683)))) (q (q (q (w 0x28ce5bd88c089ab 0x13540b58b7b1101 0x12cc00344d58bc6 0xf040d286850cfa) (w 0x17f434a8c1f06d2 0x1644351850f0bea 0x3abc32386a50b16 0x302479344d589aa)) (q (w 0x1b9a526c29d13a6 0xed414d8f030ba6 0x59438d45d385f6 0x143c2fa4165988a) (w 0x143c09d8c4094c3 0x191c6ff8de90cce 0x1a343bf413b8d46 0x18623bfcb0305ce))) (q (q (w 0x13b458d4a819f7e 0x1dfa276c1010b56 0x7aa175c2eb0d22 0x3dc1da477f86a2) (w 0x2c7e72482c695db 0x31125c2c4bd0d01 0x170c6ca4bc7836e 0x2f9626b886e97bf)) (q (w 0x18940c683e90bd5 0x2fb61d08e3c8bd7 0xbaa261c4370985 0x30260db82eb8202) (w 0xbae0db841305d5 0x3c42608c0b501d9 0xc1441d4b4d969a 0x31b41368802988b))))))) (q (q (q (q (q (w 0x1ecc40781f11a02 0xcdc36e82ed0e8e 0x1a5c209818b00d6 0x1b765aa8b1a85db) (w 0x295475786951cf9 0x200e32380950d4a 0x2d5646489d311cd 0x355a62fc0c9023d)) (q (w 0x188c1754ca58d22 0x334e026816285d7 0x299671e8bdf14c9 0x216a5efc63b17b9) (w 0x216e3ca86e30192 0x4ba675c5e320dd 0x191c04a8a550d2a 0x33de141821c825f))) (q (q (w 0xbca67fceb11dc9 0x36c40a44d0d83a6 0x19843784cb5996a 0x149c01f8bbe8cc3) (w 0x148c5404d138a4a 0x32c3884523881a 0x1eb43a14a8181aa 0x34561fb845a8f5b)) (q (w 0x11661b2845912ad 0x124e249848f0be9 0x368268ccaf51111 0x19d433e4d1d89be) (w 0x2e3e2098b8e9a53 0x2e7a698c1011f61 0x12422b4b9f89e6 0x13640034d3388c2)))) (q (q (q (w 0x106c2954d4189a6 0x2e8c1ba4d4981fe 0x100c2fd43758cd6 0x2d544af45fb8346) (w 0x1aec5264b5592c2 0x299c40b89bf0e3a 0x23644d588f7178e 0x29364ca89651342)) (q (w 0x13544618dfd13dd 0x299e46788d91186 0x263c4938dfd14d9 0x13544934ba385d6) (w 0xbac5e3c9ab131e 0x5ac68c4ba39746 0x257448e8b550c76 0x22fa533ca671746))) (q (q (w 0x299c47888e705d6 0x13541c6839e94cf 0x230c4608b55860a 0x24b25d1c8cf11b2) (w 0xc1482341f983f2 0x1bb464686ff073e 0x7e40b78da50d76 0x1684484416f94ce)) (q (w 0x299c0b789951246 0x24b43d2860082df 0x27545ef885a83f3 0x14ac4f087d907be) (w 0x1be41d485d301ee 0x5945e581af0b2a 0x17440c5806b0b56 0x135449288fd1262))))) (q (w 0x2e8c0fc84130c46 0x24220fcc16f14ce 0x7e44ca8923188a 0x5be0b78bc714ce) (w 0x257448e8b551205 0x5be533816f12ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(12,51177306242105847302383458256748167174),(13,140204712665277),(14,16979255381),(15,936845489248256133),(19,139094060081216),(27,846840451219166216171825692679),(30,98967322140813),(42,7305658333200229924999),(44,1261030437128667143),(46,99135754523020228232028167),(52,99135754568056224505733137),(63,109962438246537),(64,116560313417877),(73,139103724535895),(74,139105000005852),(79,8523413693230765957263),(80,1148538315932745878),(81,8191282194922742087814),(83,936828446482432135),(89,7261835529744121302002566739337220),(94,1121523314164293729),(97,100067639189659),(98,117661972979867),(119,6235476935654773530676),(120,13208364209366676987945),(122,8412688192242479177875),(129,8621046651157975999391358970568708),(130,11437373169107428777991),(131,1139537711398051893),(134,9335047913926496256052),(137,7969961830873688367239),(142,68916446482412814499717262),(149,9224371956933029240979),(151,1139536614571647144),(153,1148517422460141725),(157,9335174024613211054177),(158,9335092953770993459357),(165,1026920227353051177),(166,8228238735114278961292),(178,255046176679795866753950859272),(183,42041500885471844958316660288278495285),(189,1540282755714834454),(190,4612122914324513988628),(191,1144044063160664238),(192,8707903660213745164501),(201,762659319474357768217977749508),(202,6004316231099598000573751083728900),(223,10847144907794660253702),(224,6004321182859828938078344638955526),(240,7121271973751181549620),(241,12101532540045925842961),(242,7121271973750711787572),(245,1139547607808778304),(250,1540300897656692758),(254,1139536614974136489),(257,15827878425727624454165),(260,16711606441),(263,106115490054289),(264,307041168638452088749129302044),(267,89767428043307229095829545),(268,571992983282154449124866752681),(269,1121513419029667974),(270,12483674284),(273,62871263923462413162258574),(276,11363685274753373192237),(279,128452353101016640017170444),(295,1396146124410445839),(297,7969952819276588228756),(299,128452426897000134244352014),(301,105015844151468),(302,487301963811353673864738312059618219671556),(304,108210298305266000844955695),(305,131404995559591),(306,4685968444562810036279),(311,14905446628855839596585),(313,11437553313092724973609),(314,140204444541157),(325,106115355779217),(347,851279296895164548),(348,314474552673922235021151223861),(349,126035018141776923609833493),(354,128150748948012475185659933),(356,2793753),(357,11812053073),(373,463918595274367017),(374,2821385947668602954925120621918788998622781481),(383,954878033391034500),(393,8376949633909195151592244694401028),(396,29961965646353279914391515904291907012083186728964),(398,1396149423549374502),(400,126941712344346214680379418),(403,9298023808193998979227),(408,1148524020133961878),(409,124258908332187),(416,139102986444957),(420,38388006841633956350369812),(421,11363433064927097757716),(424,16711688373),(425,1139540462795194525),(426,1337602078234935316),(430,1148554809681158351),(431,954878033323925636),(432,1148524020670898357),(439,127008761045158),(442,631425892231451408154108526748),(443,113260906021007),(444,9298023808193663434908),(446,14905446628856175190060),(448,7674777890298770301073),(454,140204712665279),(455,38085074311363111413989420),(456,1139532766214004893),(458,140200686117036),(459,11363649245956488470569),(466,1148557009844887733),(467,5071162016309453935514758474547380),(474,1130507972356915350),(478,2031645),(488,188022797295683),(490,169876023050248),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(503,139102181236912),(504,16644276321),(505,9408956488511255027847),(508,1022569606016082725675769102377),(509,8707903660211597377704),(514,954875284611965060),(515,1026932878649892996),(516,1026937276696404100),(517,124830114095222515898785879),(526,12027736546106405347334),(527,972895731106570441),(528,8191178622027387027601),(531,7969961828125110313095),(534,8191322758109539254407),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(542,1121501872546807976),(546,115465033918153988346748983),(548,9408695258289840373905),(550,1396146124611698710),(551,1139536612759666865),(556,1139516820879220905),(559,140204712886463),(561,1837537923642941517),(565,15053020595190753755202),(567,112709740839044),(569,1261054628464869384),(570,113809252466820),(572,1531332181376016404),(573,120406322233476),(574,30831298194880434066735108),(577,31133566511758590756855849),(585,125909249695949),(595,13208337187768711651407),(609,4827783005190447967763901656973446),(616,262472305868950137102397882384),(630,2576128492271751832376175401181204),(631,11363649242107861958661),(638,981902380739747986),(643,15827720793143261036564),(645,2548009),(650,4787215711312250152694669966196900),(657,767592648161374726387134816306),(665,314474552489432276285918773270),(676,103367253227169749989515346),(680,1071983720075501775),(681,38386973832963681350492182),(682,1270066224088440850),(690,1144036915261587611),(691,619038331847659695132846284983),(692,1017933926738911410),(693,9224371956933029675165),(698,2031772),(705,1121501872412491831),(707,2150173130585465956269840052797468),(708,8707894651364350263464),(718,138553297895580),(730,1139548159376588957),(745,344402312947984771135591792804814739906596),(747,15436906723),(749,9408839372378203201686),(750,76473745609631424151191720),(752,12101519016052702871593),(753,139102516682909),(754,11437229051170506792998),(757,13134536697924534214661),(758,1724912745834659862),(761,139102516584605),(765,8707894651364685815941),(769,124809201172684),(782,13134545706772720951337),(788,981897982156275784),(793,38387896242242555199627319),(794,1387199398966370324),(795,1860038328989442086),(796,257522055762161382530610438152),(801,1639370194458083372),(802,1639378441399271468),(809,7748727289401961281181636551303190),(810,1139536614974521517),(811,136903493492920),(812,1135037413527748780),(816,945896811412547758550583722047),(817,1648386740299874350),(826,1144045712428351662),(841,1909593318791725106),(856,1711436585126027349),(858,123315119627687931564097602),(860,257519336601526065335468851208),(867,1144052860663316666),(877,76774980764688875527520398),(878,215423631761244701193729769492),(879,102266125279367),(880,1148554257374871568),(887,1639370194458026028),(892,139102986289309),(893,113812943798447),(897,77077802650529023699435670),(898,1751936540138848260),(899,990912327162503316),(900,1751958533056086060),(901,1787965337157812228),(902,38387195256937462955900969),(903,1823994134176776196),(904,1842008532686258180),(905,7748447747163028619411),(906,15385147558008749203476),(907,8412616116498780954676),(908,1076487319165960318),(909,89464237222577360865640456),(910,3547445),(911,1031448573777313925),(917,3514649),(918,3547417),(919,3219739),(921,3514653),(925,3252517),(926,71335072920924164893999236),(928,262474118076966323544475885574),(932,3481897),(934,3547433),(935,1769972931565568044),(936,124826092160020613624643610),(937,1783483730447679532),(938,126035017979635242799349786),(939,1819512527466643500),(940,1842030525603495980),(941,14352044320389790793794),(942,14499618272979467206722),(943,32038895664264827462058000),(945,76473745609622627521110113),(948,936843839980814476),(949,563000536660975669),(952,1026930671908069381),(953,562996686222671901),(955,3137847),(958,3547447),(959,139104932503616),(960,14942340130748496445506),(961,1121500773102297223),(962,262462633392378466706752110620),(963,1004420926618452022),(964,140202632290461),(965,564557484106178380711255556244),(967,1711471770773463132),(969,3350847),(970,1032518465439133596883513319444),(974,3547457),(975,869295895434616982),(976,30225949719762040749342724),(977,129756332138641),(979,1139547059999383649),(981,3252551),(982,2679079),(983,30830486416546749686530052),(986,3449161),(987,3481929),(988,54669328797662391313618084282545520648),(990,1139531116745236680),(991,1878068121400131634),(992,14610298737421724516418),(993,1945622115810689074),(994,1927607717301207090),(995,3252585),(998,38385793119740276307787798),(999,12950091770787864870978),(1001,14020088513049064480837),(1003,1540314091527749702),(1005,1400667318371532822),(1007,402911604467305548626650698080924291088388),(1009,950363987329343654),(1010,119688268305299409180672066),(1011,8707894651362471190696),(1012,311992929976338370547801489474),(1013,981897982156013608),(1014,114859316620739711664037924),(1017,986391683024453772),(1018,3514721),(1019,1026900988382969956),(1021,1022576859608056048777142009860),(1022,954843394345042004),(1023,864771401797632064),(1025,1139547610292125864),(1026,8523413684433464918150),(1027,3481957),(1028,139103590383780),(1030,8412526037910505988148),(1032,3449191),(1033,3481959),(1036,1134987379439861884),(1043,1143994578694602878),(1046,963850593599782998),(1047,1860053722890649650),(1048,819735405523927094),(1049,1035908187637710950),(1050,80273342496864),(1051,981897982156111924),(1052,657604719426961424),(1053,139101174431927),(1054,12214345782),(1055,126034354072493372836585513),(1057,8449599696438547423365),(1058,51177427936563469212387987541813526534),(1062,3137877),(1063,1139536614034833596),(1074,1491011),(1075,136354073264332),(1085,119311240331351),(1090,140201625723056),(1091,1062963875161702575),(1102,136903694672053),(1103,139101979811997),(1104,628949710622483078592865738907),(1105,1121518367436087446),(1106,32038895664264827462000656),(1107,1950113068638199830),(1108,1031445275377049801),(1109,89466672318906876014436360),(1110,140200686092433),(1111,1139529467276435661),(1112,8486475169636828758163),(1113,12953510069),(1114,12101519022650443767849),(1115,31133566403654604560826376),(1116,114861087508177387602190381),(1117,140203236368577),(1118,15385147564608570695757),(1123,115759333124481663594061846),(1131,33551602663459632861003820),(1138,140204712886445),(1146,103916332499109),(1151,1040455771220181158),(1152,881479806750249125659288428580),(1160,17114325164),(1165,11363433067675876753413),(1173,1116998823212187745),(1178,8486403092793753395252),(1180,983027757818548728225922727940),(1182,9371972920119111884869),(1184,15385052987366054699085),(1185,1040432130780610710),(1186,38386863152510234679238678),(1187,75264118773201901591314632),(1188,2031808),(1189,114861087508177387602452557),(1191,136349240836228),(1193,1139540462392541341),(1194,120411020517526),(1195,869299194305093801),(1210,981901280825409620),(1218,107599010100150317097787465),(1225,11437445230550093021225),(1231,8707894651362471149736),(1235,130855843930257),(1236,15385134050510213890067),(1241,314474552969101674194794111049),(1243,103374594950228149008785430),(1245,1144034165945630846),(1249,12618036868861838114889),(1250,12618036870511105556559),(1251,855785096552554646),(1252,136352864796681),(1253,1720444885033271358),(1254,1540282755446382614),(1255,1121523315975774305),(1256,114860497212369227316109380),(1257,3984960646211910934569),(1258,3416421),(1259,1387155418501308469),(1260,1387155418501275701),(1261,9408812373322977894601),(1262,3383639),(1263,1481735960290443286),(1264,255044061059611549399232200712),(1265,3383607),(1266,2547993),(1267,3416445),(1268,1589839396126556220),(1269,37783433354953239219109968),(1270,421971238626495623837783361260723659489286),(1271,92369446510632),(1272,846777897163571333),(1273,2810137),(1274,12655038443398636167190),(1275,4686035996358532931639),(1276,990909028627619987),(1277,1396149973036736534),(1278,8117526762517462917253),(1279,1531274456680013844),(1280,3383679),(1281,3137917),(1282,846776246285262988),(1283,7969952822025367494789),(1284,1387141674136125469),(1285,139103456428220),(1286,1067469668241670228),(1287,12953575596),(1288,13208364209916567396422),(1289,977380080823631924),(1290,977386677893398592),(1291,1139516821348786321),(1292,12953551032),(1293,31133566511758590756855830),(1294,19647332235247981995261972),(1295,12618144956902162350131),(1296,106115557138606),(1297,126037158072189611890327607),(1298,140204377366732),(1299,3137889),(1300,1544781406935744532),(1301,3449141),(1302,3854113441943198152676959230550089),(1303,3210116308882675916853),(1304,107598235323379625314820132),(1305,1121502421362065448),(1306,3416405),(1307,29319919527918515348176916),(1308,139103590695108),(1309,3137845),(1310,1121512867729408064),(1311,1040449725718405270),(1312,3449173),(1313,115465033918161135642271766),(1314,1139528917520589001),(1315,140204713017532),(1316,14093884496543291547703),(1317,8781681617762845589669),(1318,42041865973801004317349367297803296823),(1319,127008761307337),(1320,136903694753975),(1321,1387155418165714980),(1322,139103590645948),(1323,139104060145843),(1324,262470492037476332793191841836),(1325,846777897163399315),(1326,959370087072440467),(1327,7674638263315883761806),(1328,8707894651365222981845),(1329,968384434159108228),(1330,17114456236),(1332,881506399096678753204311326725),(1333,9335178527113125241013),(1334,126454307012705),(1335,1607853794636169276),(1336,105015844151461),(1337,3416373),(1338,8523413684433464918163),(1339,139101979771037),(1340,2793781),(1341,314467903544966811121101479977),(1342,25692699239112873404039188),(1343,257522057164249056065618214932),(1344,1842008535035191302),(1345,16644178017),(1346,3514709),(1347,16711590057),(1348,869295894495002760),(1349,1117003217700716560),(1350,3383655),(1351,2941285),(1352,1720444883154198590),(1353,13171443699621292458022),(1354,2810165),(1355,15384967400829514850324),(1356,8523224521153614774407),(1357,115465033918152339079282710),(1358,869295894495019144),(1359,1531305793096949828),(1360,1148554257374871649),(1361,3121461),(1362,1715904446934171668),(1363,4612235510911798231069),(1364,1391681012522254396),(1365,14020097521897922011165),(1366,16711852233),(1367,1387154318989631508),(1368,314474552304843223513463930918),(1369,11437553318590417354790),(1370,15975159621249294188566),(1371,972888033719361671),(1372,2531625),(1373,1139548158973821085),(1374,1031448573777617060),(1375,1116984526607818884),(1376,274854729019115366590001463342),(1377,3449175),(1378,3137879),(1379,1724930340168548422),(1380,140204713033950),(1381,38387896201690914952200230),(1382,1531274456545517588),(1383,10920927395334150496294),(1384,32039670540121858879045636),(1385,1535760461839237140),(1386,139100905971886),(1387,1711498158918287420),(1388,1387141674270367780),(1389,262473514794756239832910438404),(1390,13134635782615975370788),(1391,1711471770639220844),(1392,770030744659466993303550083092),(1393,12618144956902162448454),(1394,2793801),(1395,6789194545579271790725),(1396,139102919516317),(1397,117110270566547),(1398,1130507972356915223),(1399,1396149973036736550),(1400,139100905914525),(1401,4612068857384486019092),(1402,1139540462392582301),(1403,126034501659974905484714052),(1404,828762948898046100),(1405,16711606453),(1406,26297162171439285639913479),(1407,3514711),(1408,2810167),(1409,26297162157928486757777430),(1410,9187334333253415149718),(1411,106115221594257),(1412,1139534965237235890),(1413,12544222866021097578525),(1414,1121523314164293758),(1415,7449976913),(1416,10469769281),(1417,1040432131183337622),(1418,1711437685778513980),(1419,107598124629397786098835497),(1420,106115221610653),(1421,10330568534580795875348),(1422,1720480069539807342),(1423,1607818055877165076),(1424,105565196656692),(1425,990895284665163916),(1426,1711498158918287452),(1427,8449437548707872874653),(1428,8412616123095850721344),(1429,125909249663172),(1430,105565330874422),(1431,1071976571437711533),(1432,1387141674538803220),(1433,106114683756605),(1434,117660629868630),(1435,28412966863738020437475350),(1436,31433842382078812067364872),(1437,1121501864626929704),(1438,1031448573240713380),(1439,16711868629),(1440,1135037963283595468),(1441,972895731307806868),(1442,833265998501306502),(1443,140204578291884),(1444,1121496924677243028),(1445,3468379737511575330854),(1446,26296424243129542303432724),(1447,563017029335293981),(1448,1139547059999383758),(1449,3514697),(1451,15973589168),(1452,139650862661729),(1453,116561118240852),(1454,999919528296767638),(1455,9150490380852599603345),(1456,106115221553309),(1457,4612100396326377136148),(1458,11363464594523139973161),(1459,98966516178965),(1460,309521885785499995704404811836),(1461,567044848352607465658708041748),(1462,114860497212360430753120276),(1463,136903627808952),(1464,227806659853984634505198206984),(1465,9187442420738211446838),(1466,1040450825162973383),(1467,38386973855493776128655380),(1468,68916741670855888258367620),(1469,16711688375),(1470,75566202600093828680941714),(1471,1135037963283333292),(1472,2150190453584585897409895756611588),(1473,886458763938104537795170590758),(1474,1062972121566273712),(1475,37783433354950489835978772),(1476,15200680126069894455316),(1477,309521886043754412734392074260),(1478,923346238124040346),(1479,99135754595085519187116073),(1480,10920940906132697063462),(1481,103915996954781),(1482,12080128052),(1483,15385147558010427047996),(1484,138551351017569),(1485,15237433991081509568534),(1486,1139516820342235293),(1487,1148538865957118109),(1488,139103590695076),(1490,267426484283635815526437519368),(1491,2924841),(1492,12886392886),(1493,900812295524917382),(1494,828761849185280148),(1495,1387155418031472676),(1496,16711688361),(1497,71333560125763489279221905),(1498,1481731012152557588),(1499,15237582613718174720038),(1500,1121499673590669476),(1501,92368641007625),(1502,1121500773102297238),(1503,262474119257666047147497807878),(1504,869299194036658321),(1505,122057536102550),(1506,1265559329550417942),(1508,105563586043968),(1509,12886179937),(1510,1950105371452784676),(1511,114360954527880),(1512,71939609626716073085943942),(1513,140204713033918),(1514,1531292598621872157),(1515,1148524020469530769),(1516,1040455771220271276),(1517,125909249663177),(1518,13134568225872583925796),(1520,314473646274736963223181312038),(1521,127008962560166),(1522,114912857423888),(1523,106115624272045),(1524,12581147876616525348872),(1525,3468402264857574031380),(1526,17114456257),(1527,106115557081245),(1528,14020088505352483135548),(1529,37783433354946641343717405),(1530,15238051006223510855735),(1531,77075810226508329185181719),(1532,1031448572972146821),(1533,106115221397649),(1534,896317493198864519),(1535,314470321470415540720478142508),(1536,10920940906132697063460),(1537,1071983720276615343),(1538,31133234447846165530722324),(1539,51177813401382350662789591059287801872),(1540,3837386685926659776553),(1541,8781505959783715618961),(1542,129756332417199),(1543,127008760193063),(1544,810733704968315012),(1545,9224227824150620029085),(1546,9408708773487305965734),(1547,13134550210374361653293),(1548,846777897163235461),(1549,990895284665163924),(1550,819750800968704151),(1551,139105000005820),(1552,127008760733831),(1553,136903425450057),(1554,140203706310846),(1555,140200686059701),(1556,1022420481855627428),(1557,140204511650014),(1558,1022418282630906004),(1559,1130533264211607716),(1560,15348186522466875359270),(1561,9150544413602230616196),(1562,936859235224002695),(1563,8449437547608159715461),(1564,999899734134145166),(1565,828762948898250902),(1566,1117024113858846924),(1567,311998672742776795077575876647),(1568,1031444175731146949),(1569,1017928977191755954),(1570,139104932602039),(1571,8458230325794783761826883509592132),(1572,8781650092566125265041),(1573,140203706032305),(1574,792725353370058887),(1575,76473081517828225436647592),(1576,981897982156251301),(1577,139101174472878),(1578,12544348966810663952413),(1579,140204712902846),(1580,130857387729094),(1581,1720444885033402430),(1582,228699895136264),(1583,153941627289608),(1584,17114579116),(1585,125355601207437),(1586,76472970796818191319736488),(1587,1787965339640979460),(1588,869298094524989503),(1589,7969952822025031950483),(1590,13208364209366677250121),(1591,38386973855493776128655413),(1592,968379483134885942),(1593,8449626715836416032917),(1594,1121496374920880182),(1595,968371786755506323),(1596,118209647976595),(1597,1121501865969254464),(1598,1116998822943662096),(1599,1040455772025315463),(1600,995412079304810661),(1601,7261914757906635710466344683380773),(1602,170428463505427),(1603,1531277205727518788),(1604,140204712845502),(1605,3791296842547965798876687812898302277837701124),(1606,106115690905654),(1607,869298094457921700),(1608,1396161518378606614),(1609,140204712902849),(1610,140204712845505),(1611,108202698242201285109932073),(1612,8117540287063797440669),(1613,9335025395928627847325),(1614,8449626707038980866180),(1615,136354408882380),(1616,981897982156210240),(1617,1540287703248609299),(1618,12618036865012607639574),(1619,7674750854955835465861),(1620,140200686092464),(1621,65893984345899656180539525),(1622,6494033123002691993736),(1623,6936804533563708219540),(1624,124826276812127629019258942),(1625,208924121587772),(1626,4624934147632545862865663305162900),(1627,1711436584052031547),(1628,74961075566961964667256977),(1629,257522057164172478927826354196),(1630,136353871487108),(1631,1720444884831576111),(1632,8449559153044570308740),(1633,1720444882952527919),(1634,37480722203628425615786028),(1635,37480722203630075017445425),(1636,262472305868950136002550710288),(1637,9408866404422468894877),(1638,959372835784401053),(1639,8781474434586324025489),(1640,14228652116),(1641,999908531435126919),(1642,1603340298196131876),(1643,1148539963723669685),(1644,564567156877952006079993413780),(1645,1711436584052072507),(1646,1004420927289540672),(1647,13208337187768711176199),(1648,13208337187768912715823),(1649,6896281739058667973788143892611076),(1650,139101174472881),(1651,13134568226422474448964),(1652,139102919237789),(1653,9335011874132615503924),(1654,140203236565158),(1655,16711868617),(1656,1139521219596877969),(1657,9335043396581295685780),(1658,210015244607582),(1659,102266461061265),(1660,140203236507838),(1661,15435874369),(1662,990910129817288852),(1663,1139514613868953628),(1664,12101532530700077023273),(1665,12987079838376689066064),(1666,14020088513049668231213),(1667,99135754568059523376398344),(1668,108312969494662),(1669,1067478469435760772),(1670,8523251547150365376647),(1671,10920940888539839766533),(1672,1026940575633997924),(1673,56826647007791321735487001621160362056),(1674,8449568166842304348296),(1675,15680200863405396246536),(1677,869294795519344656),(1678,140203706097809),(1679,14093884496543492988990),(1680,1603340298196131908),(1681,6789217066326523355284),(1682,140204712902863),(1683,1148557004878749853),(1684,9372008965414174720174),(1685,547235391754325861582085693575),(1686,113811265822860),(1687,127008023109777),(1688,11437553330685716389941),(1689,972891882211803271),(1690,269902968788186869195566759980),(1691,2150190453584401461496005454520324),(1692,76471494859125663271723153),(1693,14020462341507165143132),(1694,127008761110703),(1695,981902380337037398),(1696,119860794826885),(1697,113809185407112),(1698,7969961829224622252167),(1699,8782753830911025701930268279209992),(1700,1540287703718486023),(1701,12544348975607361216585),(1702,1139547059999326365),(1703,9150557956290641444996),(1704,140202632290476),(1706,139103590383803),(1707,12618036865013211799574),(1708,99135754586070623149162501),(1710,89464348038150891455676424),(1711,106115624304785),(1712,13208332683068297371689),(1714,107598235323386769858469924),(1716,1139537714083315900),(1717,136354073288905),(1718,127006881996969),(1719,999917328065020051),(1720,2535603289261842402432283144724521),(1721,1396163716931960851),(1723,1148554809681100897),(1724,2941239),(1725,1616826354777866278),(1727,1148539963455217821),(1728,122408425186410819356295234),(1729,1004420928631717972),(1730,1121517267924459668),(1732,139101979713693),(1733,1004420928095387712),(1734,1148536114828992690),(1735,1144052860663341242),(1736,9408965499558397796542),(1737,12953534641),(1738,17114579119),(1739,8523395679381877997718),(1740,9297978721614351212598),(1741,8523395679932774531204),(1742,1720444885033402462),(1743,14020088513050138386527),(1744,140203706155153),(1745,8117490733720443977873),(1746,140204712829133),(1747,32946918275626545650696196),(1748,114360954527884),(1749,17114808495),(1750,7859141737249454276765),(1751,792713258406576263),(1753,117657408643158),(1754,11437445226701466550279),(1755,421967749342159459622661963987299036446724),(1756,139648446742625),(1757,1148538315999994054),(1758,1531279404817883141),(1760,9187550532427432124542),(1761,1148554810150936802),(1762,14020088513050138124341),(1763,1076486768202145926),(1765,140203236270257),(1766,125908041703600),(1767,1540298698834763798),(1768,139102986404013),(1769,855780146803818641),(1770,569517707998579934010404946054),(1771,15385147574503101579341),(1774,7674638263315883761800),(1775,990912328840544404),(1776,125909249466541),(1777,1121527164602957921),(1778,31133566520768538924982345),(1779,129757876101284),(1780,129757876101316),(1781,788221753742688392),(1782,972895731307823254),(1783,9187455948035270967336),(1785,1121502422502916148),(1786,106115221553213),(1787,12618036868861838041110),(1788,563003285440045109),(1789,100065222598710),(1791,1121527164602982497),(1792,37480722203628425615786021),(1793,56826646987983072070380302455825514500),(1794,272378244514564324466885181462),(1795,12654934865557425012774),(1797,136903627710648),(1798,1035925232349929606),(1799,1540353673946374166),(1800,12544240884268099248148),(1801,1531276106215890964),(1802,2031681),(1803,1540278906820018231),(1804,139647641436257),(1805,1126026915805282482),(1806,1387141674270367764),(1807,990910679573217413),(1808,3991983132392807325053001755908692344842821636),(1809,12886179936),(1810,103670074941846170930438166),(1812,1535760461839351828),(1813,140202632265903),(1814,8117540287063193264261),(1816,125909249400996),(1818,999917878961578119),(1820,8449626718586067517589),(1821,8449581680390569533588),(1822,17114456254),(1823,15839133807),(1824,139101174489277),(1825,1535774205734699044),(1826,864791189852258327),(1827,17114833071),(1828,2924853),(1829,972895731106570390),(1830,1720444884026613847),(1831,36875853429412795251048468),(1833,1400686560898859058),(1834,130855642439849),(1835,2576128491667288936085707345477676),(1836,14093884498192558989367),(1837,13245217148622695071785),(1839,1148517422661345425),(1840,1950087779065298964),(1841,999917878962176135),(1842,999917878962151559),(1843,1121518367436087431),(1844,11363757346092111814709),(1847,1040453574143393927),(1848,12349505588),(1849,9335115477817450897565),(1852,140204444541154),(1853,1022438075987951764),(1857,11363757329598631878676),(1858,972891332455989384),(1859,139102986592444),(1860,1076490616023007420),(1861,139101979516989),(1862,1130525566757953671),(1863,1040457422433755271),(1864,990910679572709523),(1865,1071986467646464175),(1866,127008962543780),(1867,140203236311206),(1868,140201759989950),(1869,2576128490155799620174094440783916),(1870,11437553318590417354774),(1871,564556275143456272935235666085),(1872,140204712960188),(1873,65592084914379326806704292),(1874,7674768869354344947848),(1875,923334691171475592),(1876,252559716987521837668862312452),(1877,887308094182588581),(1879,1139536614571540648),(1881,9187437916045448609949),(1882,262463237744553761983627837444),(1883,139103590449316),(1885,1139548159443722414),(1886,140204511576257),(1887,14020088513049064284205),(1888,1139540463332106397),(1890,8412679160296561352741),(1891,1540340480276619286),(1892,1139536613296578748),(1893,107598235323386772274618404),(1894,76775497444674020832575662),(1895,1040457422434017446),(1897,140204712763580),(1898,139103724937380),(1899,1396163716932059174),(1900,12618144956902162350135),(1902,591805162583386717836973244550),(1904,38387896273748508990152742),(1905,11474446838077608960055),(1907,130855843766437),(1908,14093884498193632993367),(1909,12544348973408069525524),(1910,7342632904285098229892),(1911,119860593524832),(1913,8449599694789079015572),(1916,4686022490505305563183),(1917,9335115467371016847516),(1918,11363649242107862130708),(1919,20771398479259925572409333558976823340),(1922,954848888547090453),(1923,116558701961237),(1926,119687567288493311217205314),(1927,262470492295739760873408970758),(1928,1396163717401862197),(1930,1071983720075411495),(1932,89464348029142593159110664),(1933,130857387704455),(1935,11437445230550093045801),(1936,122059146608775),(1937,1652879341253935148),(1938,1035941177416278183),(1939,11363649245956354228265),(1940,1035941177416278159),(1941,12544240880419607224340),(1942,262463237744594295481530769412),(1944,1387177408666705956),(1945,1396149973305188390),(1946,14093884496543895789647),(1947,15385039467770274086965),(1948,12618144960200965808201),(1949,32947139744644019507281964),(1950,732894054785826105828500078600),(1951,89464348029149190027550728),(1952,107598235323386772274356229),(1953,12101532530700077006889),(1954,17613609726801645310645872814238875652),(1955,1842020080779714564),(1956,1711436585125765173),(1958,262474118076930293647676858374),(1959,15385147574503235821645),(1960,14093884496541143916583),(1962,13208422760010325221414),(1963,954875284611965065),(1965,119989023840511190087385094),(1966,1261055727171174407),(1968,115465033918169381509677135),(1969,63475284052849770200481939),(1970,14020088513049668362285),(1971,12544240884268099321933),(1972,28320028710927873761723731219455199240286527176710),(1974,14093884496544365289527),(1975,855786744074911886),(1979,1040455772025577607),(1980,7121271975400583823510),(1981,227056332455986),(1983,89464532510089730620424200),(1984,1720444882952626235),(1985,140203236565190),(1988,1711436585126035507),(1990,9408870922864898834484),(1992,1639370194458083389),(1993,129756131041456),(1994,139105067114692),(1995,855785096552431751),(1996,17614218290707896975724614937609691180),(1999,1135026966690889852),(2000,140203706310878),(2001,1144051207502807094),(2002,9371815288088531288092),(2004,1148548212476879039),(2007,819754093932625941),(2008,11437553318590417379350),(2010,98962489647125),(2011,13134550211474074664996),(2013,9335047910078071152736),(2014,1040457421158785193),(2016,792729751416569992),(2018,95669055627419),(2019,9335043388883103547537),(2020,16644571233),(2021,1927609368179474524),(2022,12819292332),(2023,105562780737600),(2024,9335047910077265846336),(2025,140201692627119),(2026,1148540514217754688),(2028,1148554260462125260),(2029,981897982155915292),(2031,140202699489376),(2032,115464222261428487545389103),(2033,140204712902876),(2034,10847144917140509089798),(2035,1022421581367271590),(2036,7121258445356623724598),(2037,125907840344228),(2039,106115221495965),(2040,139105066664108),(2041,869298094524932253),(2042,20771439044079435217917081348699865134),(2043,100615448461408),(2044,1842018981268070406),(2045,465562775817001835550563986536251024130068),(2047,106115624304826),(2048,1004424227167240348),(2049,136351724003460),(2053,139104127295679),(2054,1932095923027615765),(2055,17046683713),(2056,269902967459890680502558244892),(2058,1040455771220181161),(2059,1139548709937578153),(2061,1261048029314711559),(2062,153940821983252),(2065,2535563671855448907461402672087084),(2066,38085074315869460290175015),(2067,8228184710612125884556),(2071,990912325082054796),(2077,307041168638452088749129244700),(2078,307041168638461097597651427356),(2079,136900539842614),(2080,136903560691912),(2081,136903560691785),(2091,999905231692316822),(2093,1148557008569901247),(2095,17114833103),(2096,140204712779966),(2098,1139547607807819828),(2103,98966516277300),(2106,106115489988780),(2108,8412584593501418913808),(2110,136902150455350),(2114,127008962560039),(2115,127008961519655),(2117,51177427936563469212387985891740778502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc4768ceb11c1 0x29341d9858282df 0x19dc37141f982de 0x27f4135801f05da) (w 0x5c4437809b0506 0x1be41d485d31fee 0x6bc0c585d10c46 0x5a4447859502ca)) (q (w 0x2634467890900d6 0x7e40b78175131e 0xbb60ba895c83f3 0x5bc5ca816f03f2) (w 0x5bc2f9857482df 0xe7e0ba8b1083f3 0x7e43bf84d58be6 0x38946e7416f82de))) (q (q (w 0x7e62d581010c66 0x5ba2c1c16b1111 0x17cc1f845a18126 0x24a2d0c9950b42) (w 0x24a26ac16f09aa 0x5bc2d084d50efe 0x1adc1c386f482df 0x1854597821c89ab)) (q (w 0x1a5436086c31a7a 0xe6c3328dcb0dfa 0x32ec3488a7e8b43 0x174e0c5862507ca) (w 0x3482300c0eb186d 0x199c62c463387ca 0x1dfe5018dc48cef 0x33523d2caaf0a05)))) (q (q (q (w 0x18840c58a11151e 0x6c47a2485b8c5a 0x21624680849407 0x3545018c6705cd) (w 0x2f82246c29d0196 0x752526c3890376 0x299e30b861500a6 0x16141608aa30db1)) (q (w 0x3fea547c34f01b6 0x13943958a8515fe 0x36c7148c54955f 0x6241f38a7c965f) (w 0xec613383b096ab 0x23aa5cac3691ba1 0x7c25d1c8e9003a 0x62c035871b048e))) (q (q (w 0x2f7e1f28ce6978f 0x267a5f0c4b90d01 0x25d262ac5f70476 0x2e7a66acd3f003a) (w 0xcec72b4b9f8b1a 0xa3c0574ce7868e 0x14c6764ceb89be 0xd345b24d199f06)) (q (w 0x68c616871e96cb 0xf641ed85349a43 0x241c00e89049aa7 0xf2c1568d929ab7) (w 0x11b42478ecc9ac7 0x2d3614e8b4c9acf 0x23326bac6590cfd 0x35dc4e04d7d8296))))) (q (q (q (q (w 0x22fc4068f429b0f 0x36c6474871711ce 0x36fe2e9868d1e55 0x37262de85b7106d) (w 0x161a6e7ce491d95 0x1f3c2d945878916 0x10fa3e7cd4b0b67 0x1c0a21fc4a70822)) (q (w 0x129e0b184bb0982 0x140a067c0cf1eb5 0xcdc5b1470389d2 0x37665518aaa9ba3) (w 0x19ac6edc4350a79 0x37c637f87010d2e 0x14aa6fec4af0869 0x3646df4e09881e))) (q (q (w 0x1d9c081876c9b7f 0x2a5470b4103853a 0x38960658eb4952b 0x2ba713c2611b6d) (w 0x38a62028499091e 0x38be088839905f5 0x1c3a719c1110841 0x146a71bc0cd01ae)) (q (w 0x1ac2394e498a82 0xb541b18fda88e7 0x4fa069c0c901a6 0x1a242944e518116) (w 0x39ae34d8de29cbb 0xbf4198804f1829 0x105c5684e6d854e 0xf9422384431282)))) (q (q (q (w 0x39d606580009283 0x276273bc06f014d 0x1fb254ac4e5152a 0x2cba3f6ca7313ce) (w 0x3c342934b2f869e 0x270273ec70b0202 0x28c42804e7f8af2 0x2a62518ca3513aa)) (q (w 0x3e944984a9980da 0x3a064cc817502d6 0x24c443c830b041d 0x3ab64cc817502e6) (w 0x37fa758c42b0ced 0x8f40bf4eb58e32 0x25a275cc2130462 0x3ab447d4ec385d6))) (q (q (w 0x26fc740c8fb1d02 0x11360db844c9d5b 0x26fa6c7cd8f0d41 0xa7436e4ecb8d46) (w 0xc1464683c48dbb 0x26bc175891716b2 0x8c411e82391bd2 0xb428981ab034a)) (q (w 0x15044c58999056a 0x3b3646e854512d2 0x3b4611e8de91d71 0x3ae46f181290e31) (w 0x143c2f883fd028e 0x69411c823b1da2 0x226c7668999056a 0x21e22f8c93102d2)))))) (q (q (q (q (q (w 0x1c0b88ed19a86 0x39ec27985f50c92 0x3b4276dc4030a3a 0x16342c9800702ee) (w 0x5a444d89991db6 0x3b342f880230052 0x350c00341779262 0x5242f8c58d0b26)) (q (w 0x8e4011817110f2 0x5dc63181a70356 0xad449881691136 0x12d405241779d9a) (w 0x1c6433e41ab815e 0x164c11e82311d72 0xad40d38db90b1a 0xbac7d144b59332))) (q (q (w 0x164c6a1ceb5135e 0x12d40b5889b0b1a 0x25a42a0898b1332 0x12d60bb88dd0a8a) (w 0x237428e84f31a85 0x15044c5854512d2 0x8e411d81489a87 0x350e4cc8d431d56)) (q (w 0xff46dcce7b1655 0x8e40a44d439a86 0x350c63181a71d6b 0x266415a816b1136) (w 0x3b2c25a81771d9a 0x35042304177937e 0x21e41878bfa896b 0x5ac0b989311136)))) (q (q (q (w 0x2fee4cc887982ea 0x39226a0c30f1fdd 0xb47244d4389e2 0x26fa724c4f10062) (w 0x25ec756817717f6 0x2fee156821c82ef 0x12dc6204ead9ef2 0x13c46cd85390ab6)) (q (w 0x12f625e85349d97 0x1ac6ae4ecd8c2a 0x31fe63f88049abb 0x3b462c9858d000d) (w 0xb1a76dc5d11975 0x31aa76fc0d1069e 0xcfc5014c6b89ea 0x3bc62548bbe9dcb))) (q (q (w 0x5221c7c24d071d 0x3b6a193c141064e 0x16e46204edb8316 0x3bde2c685189deb) (w 0x174430e81b71525 0xfa40814a938c42 0x2a4e14e8f271526 0x2fce345869117e5)) (q (w 0x3162780cec9109d 0x3e4a6e0c5d51b82 0x303c2954f038ca2 0x303e08089dd0c6e) (w 0x3dc0808b0511bd 0x24d42e8861f1c0a 0x15140b7809311e2 0x43447286a31426))))) (q (q (q (q (w 0x2f4c83085a30cb6 0x23ac27f88f918ae 0x432472c8ef167e 0x239447c845f20be) (w 0x307a472cf8d08bf 0x434830905b06ea 0x23e435d88e50b2a 0x99c10e410d88be)) (q (w 0x117e72388f886eb 0x163c6e48d25106d 0x117c75d906f0b2e 0x23e40868ba30d76) (w 0x163c41b445f91da 0x2e8c22f8c8891cb 0x2e8a086c8f9021a 0x239c47c84ff19de))) (q (q (w 0x23a455688e688bf 0x7e4470445f88be 0x165483741f9861e 0x14845d1816f1006) (w 0x24d622f843b11f2 0x24c46f81f911e1 0x23e43528935060e 0x20da086c10d11f6)) (q (w 0x7e63418b5709ae 0x23446fc4dd1b51 0x7e60fc866f106e 0x23821f7c4dd07dd) (w 0x354a49ac1751762 0x2c166cd810f0212 0x7ba5d1c00301d9 0x9b40d785e7174e)))) (q (q (q (w 0x1a0c30d863b0b9e 0x23925d3c67b1bc6 0x199c33486f90b2e 0x2e9c2628db091cb) (w 0x2e9457b840d0f66 0x3b04505863b0ada 0x203438b8de30b9e 0x213c47288e911de)) (q (w 0x4c467f843b0ec6 0x5d4470806b20de 0x24d445f845f11f2 0x387c6858af48ec7) (w 0x150427885950a2e 0x1df44088b82901b 0x41bc1b58f009023 0x4344758b3f11f2))) (q (q (w 0x269c42f48e59642 0x36c403484c5134f 0x10ec4748717117e 0x15dc6628bde95ef) (w 0x1ecc3dc89d50ade 0x3c46b0865b15ee 0x61c0db862311c6 0x10ec38b806b116e)) (q (w 0x3c647788bf11d2 0x2f7c6d884c7198d 0x27545a981ef190e 0x203c40a874d146a) (w 0x37cc0db80f1102e 0x1d8c478862311c6 0x1504474843b0e2e 0x23ac03588e511de))))))) (q (q (q (q (q (q (w 0x24d445f845f021a 0x1afc6c98b6081e3 0x27545ef863b0dca 0x83c42f80690f66) (w 0x4c44708cff01e2 0x1d8c478862320de 0x1c5c47c8935117e 0x1504474845f0876)) (q (w 0x2394477810d11d6 0x15dc56840f182ea 0x183235fcf2b0a12 0x1ee62e886231cb6) (w 0x38dc3b2817304f1 0x2a340f786bf19c2 0x1ecc3d8874d146a 0x188c47988e30f76))) (q (q (w 0x1ac45b8187031a 0x6dc3dc8411082e 0x1a5c25e88368d7f 0x402c37283530d02) (w 0x131442f82970792 0x103435f8db100d2 0x23a40db87170f72 0x33fc406889f1be6)) (q (w 0x3c4353817511c2 0x23c431188e511de 0x22fc83781310ec6 0x23e408688eb126a) (w 0x1a6476845f0876 0xdd2078cadf0791 0xc8c3428683047e 0x19ec1408674821b)))) (q (q (q (w 0xdd62d58bea86a7 0x117e2bc89e90b99 0xf2225ecc251bc5 0x332c65446bf97de) (w 0x39e46e585d50e2f 0x1ee60b9885e8ec7 0x19b435f48e189be 0xe8442f86fd052e)) (q (w 0x2d1a471c8ed02e6 0x1a0c41b866d1e06 0x1b0c3608d93110a 0xbac47388e111c6) (w 0x22fc476876311e2 0x23ac738830f1be6 0x17043c4476391ee 0x23b23b1c763110b))) (q (q (w 0x1d8e3b1887f02d6 0x1e12470c6a311ed 0x1a12471c3870712 0x2044429435386a6) (w 0x792408c6f310ae 0x2dfa0f2c8f7061e 0x23965f783670cd2 0x37fa463c8c71395)) (q (w 0x2fbc47288ef8cd2 0xa5c463837b0792 0x5cc0b5885f10fe 0x37cc08082eb11e2) (w 0x150447585ab1ce2 0x1a43b188fb0d92 0x79445f88f711c2 0xcdc6af885e91e3))))) (q (q (q (q (w 0x279c36b893582e6 0x1d8c47d86af10a2 0x1a447888e90af2 0x13344d349e991ee) (w 0x196c49a845f098a 0x1a435789e91b3a 0x23ec47b88f111d2 0x4a40b049358ec6)) (q (w 0x2fbc0fc809b134f 0x21fc3dc82971abe 0x7e649a85a302d6 0x1b4c379863b1c7d) (w 0x1c9c39289e71402 0x137441b49358d5e 0x34b40a781290446 0x53e1df8a0f0116))) (q (q (w 0x36c434d8eb916d5 0x10343db853d1b2e 0x14245b881d50fa2 0x3f40ae8f0f012e) (w 0x32408f80f701f2 0x21fc045814f027e 0x151c18286af02d6 0x168c1dd806b0876)) (q (w 0x283c1ce85ad0b4e 0xdec1df89350b92 0x37cc034857903f2 0x22fc47888e911ee) (w 0x1d8c47d88e103ca 0x17320a7c7b911e6 0x279c3fa86d30596 0x53c4e5885110aa)))) (q (q (q (w 0x1abc0fc837b077e 0x23a42bc876311f6 0x53e47b806911e2 0x79650c828117dd) (w 0x53c73841f996c2 0x41bc0f281e0829f 0x1b5c19b8d5e83c3 0xdec0b9884910be)) (q (w 0x4045f58945201a 0x23ac2d581e11be6 0x239c50985430af2 0x1d8c47d86af029e) (w 0x1a647088f700d2 0x53e2d58101118d 0x185430b80531689 0x2c6c16489fe83c3))) (q (q (w 0x1a603488ec83cb 0x113a111c4d91b99 0x4fa164c28118a6 0x158c350444f824e) (w 0x2e605a80b90a6e 0x157c76580bf0d41 0x13c405c85190a36 0x19246f440bf8baa)) (q (w 0x14f22afcc410a37 0x4440af45638222 0x3e0c68c84328ec7 0x13a450182e68f73) (w 0xe0c47148378d22 0x1a60348b2090bf 0x21fe2a084f10a69 0x124423b84af0b32)))))) (q (q (q (q (q (w 0x238666f8db4917f 0x19ac2dec5bd1591 0x198633086f491c7 0x239e2d684c70b99) (w 0xbda474c4310a71 0x3452478c2af0216 0xf62479c0710846 0x21fc73388a3016a)) (q (w 0x23a608788e891ef 0xe2a096c12d18ed 0x9547c08a59068e 0x1e4435786f51b3a) (w 0x16342b547918f02 0x23ee0048ba28ad7 0x2aa49ac58d205d 0x25c055494589ba))) (q (q (w 0xa2c5f78b2293d3 0x100c67e427f84fe 0x310432484a09427 0x387c47b8d849593) (w 0x7f256fc4f10a82 0x126420241fd8baa 0x35473a402b8056 0xc8c119825a95ef)) (q (w 0x96e26d8e768467 0xa2e14583931edd 0x49c17d837702b5 0x3444464377855a) (w 0x3c8a590c8eb09b7 0x272c3308f8104aa 0x2d1635785af1c9a 0x86423684af1ae9)))) (q (q (q (w 0x1a746d6827d1ada 0xc3432b8b6f1bc6 0x10cc25b8d9096e3 0xffc04484a0896f) (w 0x140c24387a08113 0x1a3465d47a18a0a 0x10a62148f769707 0xa9c16a82f10e25)) (q (w 0x300c13382fa8e27 0x2f6c2194ba383a2 0x186425c8ba5801a 0x13ec27c80090baa) (w 0xc8c17782d4974f 0x293c00642ef854e 0x17dc24b8405149f 0x159c4e382cd0bf2))) (q (q (w 0x13d434b80050baa 0x30627d80c109f2 0x3041778ba70c2d 0x2e92060c5d50176) (w 0x185c17d84b90216 0xcbc36280090c32 0x175415380c10d42 0x17dc24b8a4e859b)) (q (w 0x271c1678c730bf2 0xb3438980e3016a 0xccc19486c5065e 0xa9c2ea80c10d42) (w 0x7446f0821c8183 0x38c2166c0c10baa 0x2e8c17b821d059e 0xb3406082a7016a))))) (q (q (q (q (w 0x8fc16c40b58baa 0x23fc177c19f0bee 0x175406082cd016a 0x31cc61b40b5854e) (w 0x310a060c1a317f2 0x11dc16c821d09fa 0x17dc2198c730c96 0xb3600181a317f2)) (q (w 0x16ac2bc80d317d5 0x20d407b80271f3e 0x11bc416847b104e 0x271c06084750ffa) (w 0xecc1cc82fd1a1a 0x252405a82a70baa 0x74c16683d8804f 0x175430b86151806))) (q (q (w 0x34e33280b5054e 0xbc639842907ad 0x17540cf82ef0bf2 0x9a166c0b5054e) (w 0x18645fe80278602 0xbbe15385d503a6 0xbbc194cafb129d 0x302177c0d3016a)) (q (w 0x175406982ef004e 0x2cac0054027854e 0xcbc35084f31882 0x184c219805105f6) (w 0x34f46f0821d054e 0x30633380270baa 0x34e0e981a3129d 0xbbe2fc871f07ad)))) (q (q (q (w 0x74c1778afb01a5 0x175405a80c10c32 0x68c17740c1804e 0x185c30a81d307b2) (w 0x9e01380b50baa 0x3042148bf90651 0x9e05a85d5004e 0xbbc060c1a30651)) (q (w 0x3dda069c5d5016a 0x199c00342ef8862 0x17e2194c3d70802 0x8742b483290182) (w 0x186430a81d1059a 0xbbc06980b5054e 0x2f62060c5d5004e 0x17e420080070ad2))) (q (q (w 0xa9c16683d90346 0x175417780d3016a 0x9e01380c10856 0x2bca05ac4f71611) (w 0x17d2060c77301b6 0x1dcc44640d39882 0xb364b588eb1312 0x232c46d877310f9)) (q (w 0x25dc00e89868653 0x127c24c8de8865f 0xc6e18d90108853 0x13ee20e87ad1fc9) (w 0x191c6f48c811da9 0xb947f282e689fb 0xee411286d48acf 0x9546ce4613868e)))))))) (q (q (q (q (q (q (q (w 0x2b4c28242559396 0x4043ed82e88e27 0x8b4042477389ca 0x4b6158812c810b) (w 0x2a22116c0eb1a41 0x13cc2b542b1861e 0x129e2e184a68ad7 0x2e3a3d6c42b1d99)) (q (w 0x8cc08647db8c46 0x8ce1cc8762821b 0x3023b1c4b1117d 0x18ac18d40c1869e) (w 0x13ee02084fa8637 0x2ca45fc62d11ad 0x125c6b340b3853a 0x23ae3118d5c91af))) (q (q (w 0x3b6a47fc3e51461 0xf4449c49c78c42 0x866109821887a3 0x2d5249cc0e91969) (w 0xf4c41b40dd81ba 0x1e4667a879087a7 0x18c43178a23121d 0x20de06c88f88c63)) (q (w 0x288e01e8eb5064d 0x28c614e8ae105cd 0x299a527c3f50a35 0x2a2633f861704b2) (w 0x3672569cbf3165d 0xa541c045498a92 0x2d1c12c86168703 0x16bc33042598d2a)))) (q (q (q (w 0x1ad635a882b08d6 0x12821bcc21306f1 0x376a579c0910ca2 0x7a2584c0090216) (w 0xd3c50441e98bca 0x191c6178c1e8bcb 0x2c21786769413 0x96a33bc5d51656)) (q (w 0x4c65d425b811a 0x2b640f68103002e 0x174414e81b7042e 0x38474840138316) (w 0x6741af8a888207 0x379c2ea86150346 0xc1458c435f9bd2 0x3c447cc85269513))) (q (q (w 0x4044f189dd1c2e 0x15cc0db8ef096ab 0xb9c70b85270b02 0x278c4ee8503020a) (w 0x13943938725146a 0x2e3e06c829d0202 0x257c54287e519c5 0x10745f1876f0f56)) (q (w 0x1034254896114a6 0x149c0d781b703be 0x278c4ee82e71c2e 0x3d7414e84e51266) (w 0x259c5c7811f00be 0x3640808963003a 0x77c5708d728f57 0x1f2c5298efd0f42))))) (q (q (q (q (w 0x47c02f87ab0ece 0xa7406c8b8f1eba 0x404272893312c6 0x149a3d0c01d12ce) (w 0x1eae0808e171de2 0x31725d1c1751239 0x1ebc7a7805f01ae 0x184c52c4ba5977e)) (q (w 0x1f643ce89e71e9e 0x6d45d28e170fc2 0x16c42d781b1036e 0x13941c189f705d2) (w 0x35c08f4ba58202 0x184c5014ba780be 0xa94151868b05be 0x21941c182e505d2))) (q (q (w 0x28a46ab4bd985ba 0x189478c4a2989ca 0x2ff61ae87b897e7 0x2ca283c68d0a0d) (w 0x1dd45398efd01aa 0x2ce3bc88130e92 0x27cc2394c0385ce 0x1f6a4f9c4e51aae)) (q (w 0x3c3a5dac4e5176a 0x2f32617c5af0b62 0x36fc2e987d50d1e 0x21da2e9c0d90316) (w 0x181c5214bcd82e6 0x310e0458cea986f 0x26f44cb83511731 0x4040db8a3098af)))) (q (q (q (w 0x31760ba89969463 0x1c7408f81df14a5 0x273459b87e10e5a 0xa74272810101b2) (w 0x25444da8a3098ef 0x23e446d88370316 0x1dd45398a5292a3 0x6dc76b895111f2)) (q (w 0x254647c829d11b6 0x265c2d185ab1b0d 0x25444d68c77137a 0x23e662b88db11f2) (w 0x24524a8c1871ac9 0x24bc4de88f916f6 0x12f633284bc91f3 0x28c636085bb0dfd))) (q (q (w 0x24ba47ccc5d11f1 0x26f447c8c5d1762 0x264e348899298af 0x140c27384e91e1d) (w 0x8840f74c5d8a12 0x9bc5018b908443 0x127c32c4c818e1e 0x16ac12a42418482)) (q (w 0x11944a58318893f 0x341a18cc7110d6a 0x3c540f64465881e 0x18942f5818d0b9e) (w 0x252e2d589f68e23 0x26de4f189dd136d 0x1f6a643c3ff0a3d 0x215c7b64c8987be)))))) (q (q (q (q (q (w 0x33161478cf6996b 0x331e27888f716f1 0x23b24a0c43f1281 0x8c55e406980d2) (w 0x1a82476c69b1982 0x35da061c0c50186 0x192c3d140c58b82 0x11ac32186b08f47)) (q (w 0xc6c36b46b19042 0x1da6045876899bf 0x35622b2c56502b5 0x10343884ce180c6) (w 0x90a031cce100c6 0x121436947118056 0x30d2670c57d0b9a 0x3d0a61ac29709be))) (q (q (w 0x1ee2671c4cb07c2 0x15c456047b997da 0x16047fa4cf799c2 0x111a67fc20d19b6) (w 0x3f480d4d0780c2 0x343625d8f289a17 0x319219ac6c50669 0x1d340f44c6594aa)) (q (w 0x38720f4c1b10efa 0x36c7414d1581b6 0x349651080689a43 0x1f4a6a9c36500d1) (w 0x2c8470e47d3890e 0xcdc5108bef00d2 0x2c86661875e9443 0x302a661c5d51bc1)))) (q (q (q (w 0xe1c3aa4c0b8cd2 0xb6a6acc6b70546 0x25e26aecc291c72 0x9fc7e04d618af6) (w 0x15142034d6597de 0x344228cc5190a3a 0x1c1a6b3c5bf0b72 0x374c5f747078b1a)) (q (w 0x5d44924d73826e 0x361e0c182429aeb 0x142412887d314b1 0x2a1442586f31a3e) (w 0x1d9c3b7871d1402 0x12b469a42518d5e 0x212c4e586f31b8a 0x36463b3871d1402))) (q (q (w 0x32826cbc39d17dd 0x3d846894d9b8abe 0x262462b89789a27 0x36d63038ed89b63) (w 0x1d7a6dfc35100d1 0x15e42814dc980ca 0xac412f88f49b9b 0xc8c0868455153a)) (q (w 0xa4c35583cb079a 0x5cc43542b1861e 0x1156357845f0647 0x16ac166829d120d) (w 0x36c415a839908aa 0x262c517897a859b 0xb341bd83a1191a 0x137c507836706d2))))) (q (q (q (q (w 0xf3419b810d098a 0x1aac2a186570796 0x5f606c817c821b 0xcdc1ac8db10646) (w 0x364c14b8393078e 0x1aac2a18657021a 0xb9c7bd9024821b 0x404788834d06ea)) (q (w 0x13942bc829d1c3a 0x1f2c3ea871d0efa 0xf22166c0d91dd6 0x245c3368bef191a) (w 0x196c5698ee91102 0x137c34286830c76 0xb340b988611a36 0x139477587cb1402))) (q (q (w 0x1a121acc0d90766 0xa5c26f83c91f52 0x1bbc28444559b66 0x1dd44f18a351712) (w 0x1d64633882105ce 0x26040db8ef90ea6 0x262c3578b6b0baa 0x60c762818908aa)) (q (w 0x3bf45b28337067e 0x15e406c8e1d14a6 0xa7415888cd1306 0xa5c26f8d3a88ab) (w 0x5cc281886d0d12 0x1dbc38e8a851096 0x15e41ac8b7308aa 0x36418288650766)))) (q (q (q (w 0x2f4c7448a4686b3 0x262c1c6c38d0036 0x5cc678886c88ab 0x5ac446445f803a) (w 0x36c400e845f06d6 0x6dc4b8435986b2 0x16ac0808b9b17ea 0x2d947938f3a88bf)) (q (w 0x1d9c3f786d519c2 0x231c1c3845f1082 0x2fbc6d882450d5e 0xcdc0b5888b06d6) (w 0x16ac080829d12e6 0x357c191445f92d6 0x404463837b10db 0x6dc60148f58b56))) (q (q (w 0x3b244b8896f145f 0x117c47a8db1020e 0x25ac080829d056a 0x21b61d0886c88bf) (w 0x21ac5f784df1fa5 0x29cc2f281731116 0x25c40db82e70eea 0x21b41e083bb097a)) (q (w 0x117c4bd838d1b62 0x232c482829d0202 0xc14158835912d6 0xb464e410d821a) (w 0x15141fb8e3b157a 0x7c45b28c0686b3 0xeee3a6871d02e6 0x4366df8aad0219))))))) (q (q (q (q (q (q (w 0x894139831d1b91 0x2cc00981ed0c56 0x18844e9870d042e 0x4e0db829d0316) (w 0x2ce14e80b31e3d 0x43210bc5c11d79 0x192c0bf410d99de 0x5fe1df8a0f073a)) (q (w 0x357c112c17310d1 0x2d946708d34877f 0x1fbc20c84eb0daa 0x2d2c59b88410ece) (w 0x256c2d581011736 0x24cc0be8959167e 0x6dc357829d12c6 0x28640bf83be88bf))) (q (q (w 0x4c4af845f066e 0x2dec48183b312c2 0x1bb408688c91b7e 0xefc1bd8ee088bf) (w 0x37fc32d866917de 0xa743578aa71112 0x2562386cb7b1206 0x29cc4ad8a53167e)) (q (w 0x2bbc56587750b56 0xdec1df486d853a 0x1abc0c5886d077f 0xf061e088e490db) (w 0x1b24386895f10da 0x1abc55388891192 0x1a945bd8903053a 0x9445008a908e1b)))) (q (q (q (w 0x294c1a6833f0ece 0x94606c817d0af2 0x256459f814f12b5 0x9464b1893304a2) (w 0x942112c2970449 0x17640c583c1077e 0x1abc55388890d92 0x19e43f343bf853a)) (q (w 0x32147a489ec8cf3 0x379c3be89e70c76 0x1bcc0c1885710a2 0x19e41e4837b04a2) (w 0x175432d866917de 0x6d41df895f1bfe 0x222422f86a50e1a 0x24cc15a86af154e))) (q (q (w 0x2dec481829d12c6 0x94608688c91b7e 0x18a21dfc6651b81 0xe5437e8e990d82) (w 0x19f43418b570c96 0x2fbc2c1445f9896 0x59c60988888e1b 0x19e44348b470d3a)) (q (w 0xf2414b828d1b26 0x1c341d0866d056a 0x25a44af845f0cda 0x176466583c888bf) (w 0x5cc43482970742 0x94422f858312d2 0x9465d88dbf021a 0xf3422fc36b0b05))))) (q (q (q (q (w 0x18a2386c30f0526 0x164433e86850966 0x4bc16486470b16 0x23243d0895902de) (w 0x2cfc22f884e825f 0x160a22fc12f12b6 0xfbc697862915d2 0x4c4b0817310d2)) (q (w 0x25a41d9845f12be 0x4bc4ad88c9071a 0x240c12889670e1a 0x8940868dbf16f6) (w 0x2cfc466410d821a 0x2a8c75f412f9196 0x43483e422596ca 0xe3606c8bea84a3))) (q (q (w 0x1cd441a80b10001 0xa5c26f8c35194e 0x47c032886f02f2 0x2e3c4478ba71eba) (w 0x742728997165e 0x25f44b6810101b2 0x233c35185430a8a 0x2194128829d1322)) (q (w 0x4341d982b116f6 0x196086895d1b7e 0x233446082cd1195 0x376476f410d919e) (w 0xac614e8a2e84a3 0x197c0dd826104ad 0x298a127c389049e 0x4ae36085b70256)))) (q (q (q (w 0x324212bc4891b4d 0x108c22b42618efa 0x57c25f815a8847 0x122617e806888bf) (w 0x140a25fc2a11351 0x2d9c7824583a046 0x22cc034470d80d2 0x1e8666b80688e6b)) (q (w 0x3192434cccd00d1 0xbf617e845906ca 0x2660e7809904d5 0x306a1b2c78d0715) (w 0x11661408d9317de 0x21b62bc857f1115 0xf144ab8dcb1c19 0xd963a78364878b))) (q (q (w 0xb40d2830f1659 0x37a474a823d059e 0x2422459c5131212 0x241418788fd1bf2) (w 0x10ca472c0691166 0x17d440284b90896 0x84c11e800914ce 0x175401681a501e6)) (q (w 0x112c53a80f28973 0x12e474a8c73005e 0xbe45985d511ca 0x1484017830b1751) (w 0x17d45c68404805f 0xc3c0d282b7047a 0x3cc6fc80b711fa 0xb3c01680690102)))))) (q (q (q (q (q (w 0x241c2a18c731212 0x17544598905005e 0x2ec41a88c4e805f 0x13f404a40818276) (w 0x10f405bc1fd202e 0x200a040c13b0102 0x20454381fd89fa 0x150c6ad40818276)) (q (w 0x20448442b78a8a 0x1a0a040c6a3056e 0x1440b1443d83c2 0x1a46fc88fc80a3) (w 0x20448a8a871762 0x3ba225cc9051212 0x39e448b86af0efe 0x1a448a88fd0c76))) (q (q (w 0x2b0c50f82be89fb 0x3ba442b88530e3a 0x1dfc1df89168eff 0x60c0f98be3081a) (w 0x1a41a284fd0bee 0x2ec447e86a5150e 0x1a8c25c8541120e 0x378c32d8081122a)) (q (w 0x14220f9c5d51212 0x144c75a44b995ca 0x17d42fb899f18aa 0x15b42bc863b120a) (w 0x13f644086d70daa 0x1b4c262863b0b11 0x21543fa86af1a06 0x196c774885113ce)))) (q (q (q (w 0xcb410e477f922e 0x357c0a481430116 0x15b4334817310c2 0x7cc27e83370efe) (w 0x279c55588810d5e 0x378c32d8ee910a2 0x9d448b80690baa 0x1a8c352802f1212)) (q (w 0x1a941888081122a 0x123c342402f83e6 0x1f9c018840509fb 0x18ec5c5477f8bea) (w 0x3ebc5b581830efe 0x150c2a089050af2 0x245c357802f120e 0x2454351806904ea))) (q (q (w 0x7cc2ea89090102 0xbe4848b2d06a2 0x62040c33913ad 0x313a00cc2c10196) (w 0x1a0f9c0270412 0x69432482ad0ad2 0x162219cc99f043a 0x192c0d085f505fe)) (q (w 0x151c06c8b6b0672 0x34f401380690d46 0x7cc49786af123e 0x2dec2ea8e791262) (w 0x15e42ea8de30cce 0x2dec48f81f3125e 0x22c199821c8343 0x327428981490286))))) (q (q (q (q (w 0x2b5c1fd42ff93fa 0x163443182ff066e 0x5ac4f3888302e6 0x15044908ee910a2) (w 0x199c6cd84f30cb6 0x4ec49786af1bc6 0x1a8c2ea8e791262 0x8240138d3d0342)) (q (w 0xbc5bd81750baa 0x13dc17885388277 0x150c7058ecf084a 0xbc606c8eea8343) (w 0xbc448f84f306b1 0x24847748851146a 0x293c4978ca10342 0x24c4104813b0bba))) (q (q (w 0x1a473c8b7b0cce 0x378c32d802f004e 0x1a09dc1750baa 0x1a2c6e241a18802) (w 0x17dc160863b05ff 0x2a140c1871d1092 0x139428287130faa 0x25f219cc34501b2)) (q (w 0x29840f94359803a 0x191c35188030bba 0x223a0f9c0270baa 0x17542fb81691446) (w 0x31c1eb43fb9246 0x250c156833303a6 0xfea29ccd3d043a 0x100c7fb85390c96)))) (q (q (q (w 0x1754289850f0a1a 0xfee0138b7b03e6 0x5c443785f1064d 0xb40118169111e) (w 0x3a5464e864b007a 0x9c49183fb1bd2 0xfee0f985d516f6 0x212c38e8fb5058d)) (q (w 0x25b41a286af1b8a 0x60c03489231332 0x9c6f48e950c76 0x265c2ea8e7916f6) (w 0x386a29cc3fb03e6 0xce44be455d8aba 0xfec49185d512da 0x265c29c83df16f6))) (q (q (w 0xce6013806903e6 0x17dc639864b064d 0x8c45d58e288b13 0x21bc2c48eab0062) (w 0xbbc2a1802b02e2 0x223c3b5856d0672 0x14e4491896d0182 0x2dec013806907f6)) (q (w 0x1a8c0f989970baa 0xbc104813b005e 0xbe6118958804f 0x15e43578117170d) (w 0x7ce1a387588277 0x2124177c2ff0581 0xd143ea8a850e3a 0x247c2e9891c85ff))))))))) (q (q (q (q (q (q (q (q (w 0x33dc36b4339924a 0x212c774825508ca 0x1c7450087b70fea 0xafc3b3876d0ede) (w 0x174c44843478d5e 0x174c4d143fb9112 0x16260a580688a73 0x25722eec3991f2d)) (q (w 0x22262e985f199de 0x2224459cb3f12d9 0x21ba444c027131a 0x257426f88e582e2) (w 0x19fc131894291eb 0x2bc7fb82410116 0x168c6894263994e 0x17fc4a18421161a))) (q (q (w 0x1034131828f0fae 0x2644484802708b6 0x23e42c0857309ca 0xe3a131c95d003a) (w 0x1abc50e81e7045e 0x177c7a48dc504de 0x1d0c39081c10106 0x47c07d870f0e0a)) (q (w 0x212c7ae826300ae 0x277450087490e56 0x223c2c083df07da 0x1d9c3b6876f0e3a) (w 0x3043b5871310de 0xd1406c8171058e 0x25b400e88f909ca 0x7744c8893f0bfe)))) (q (q (q (w 0x62c444897d11ea 0x25745568027131a 0x173c57b8cba8107 0x1d0430c873f053e) (w 0x178402e840d0382 0x7b40d78bc70bfe 0x306312818b00d6 0x47c7ae80fb0fbd)) (q (w 0x3b4473d86188383 0x20d40438d2d0866 0x32406587df006a 0x3041ef83e90382) (w 0x3cfc13681af15d6 0x1d1c3d98c0103da 0x24fc48485ff0e4e 0x189421d818b1322))) (q (q (w 0x297a060c06b12fa 0xc9c777828f013a 0x2b2044c0870112 0x30840538943046a) (w 0x20d47fb81d3012e 0x13d4279863b0112 0x32473d851d1b8a 0xb1c2b683df0d16)) (q (w 0x279c3f6883f1e4e 0x62c15a80c114e6 0x5c443786250766 0x25b40b78997068a) (w 0x25f4484898d0ba6 0x20c21d80271112 0x3246ef408983ba 0xb1c2b683df1dde))))) (q (q (q (q (w 0x1fb441f84d709ba 0x223c060808914e6 0x5bc4cb834502d2 0x5c443785d312da) (w 0x25f4041843b0c4a 0x26340c581dd1112 0x2dec4914083804e 0x20e48480830113)) (q (w 0x20c053d03f119d 0x30657d80688107 0xfea041c9090106 0xbc4b541c1969e) (w 0x1dbc2838b16805f 0x36c16282c7100e 0x7b62c2818b069e 0x77418885d300c9))) (q (q (w 0x174c4b4422f80d2 0x98e46e89a5046b 0xa7e73c86651849 0xc3c185822f1181) (w 0xb1619c88c2845f 0x21ec48585d30b11 0x9c04189050d46 0x3234188438f8876)) (q (w 0x77448b86a5097a 0xc62219c083056a 0x12fc5008b530bd6 0x1d143a589d513ce) (w 0x186c0d7871b0e8e 0x17fc206840f082a 0xc6603586af0c4a 0x3cc40b989510ebd)))) (q (q (q (w 0x1c744ea8bc71802 0x2b8c3f087d90e9a 0x21946f185cf0632 0x242c0c58625121e) (w 0xc660418433004e 0x3cc401b8d050e81 0x2b0c5e38c010e36 0x214c3a6871d13ce)) (q (w 0x62c312885710a2 0x5d418c403780d6 0x17fc01b8ee90cb6 0x20c013890b121e) (w 0x241a01bc4330d5e 0xe3c01b8319967e 0x141e63a8068806f 0x20a01bc083006e))) (q (q (w 0x1d7c60045078a0e 0x272c42b874d178e 0x5cc4308d5f06f6 0xd141a6833f11fa) (w 0x10cc2d58347066e 0x243c43280830bfe 0x62c01b86910c4a 0x141c03580271216)) (q (w 0x230201bc38f0632 0xde01b83199762 0x2dc21a3ca8700d1 0xdc596438f8cd2) (w 0x19459640378106 0x24a01bc0370106 0x14846ad816f061a 0x1a8c15b86a5004e)))))) (q (q (q (q (q (w 0x2cb201bc037122a 0x9c041890b045e 0x241c2a089050d4a 0x2d5a01bc6a3006e) (w 0xda0fbc61b03ee 0xdd449042098412 0x15e46fc80d91262 0x3bac4268ee8856f)) (q (w 0x37e406c89311242 0xb140ba80828867 0xc1410486a30a82 0xdc57d80690d4a) (w 0x165c4ba4507804e 0x5d416245df8b1e 0x1c860ba8b72858b 0x2bec04187418126))) (q (q (w 0x2dfa3a1c0370d4a 0x2e623ebc2130506 0x1a9418285070e86 0x12f2283c083006e) (w 0x1d046d84743875a 0x20c2838aad0a86 0xdc35286a315f6 0x1a9439080828a0f)) (q (w 0x15042a182c48e43 0x82404180270e42 0x1a435283050d46 0x4ea162c03715f6) (w 0xadc2198a37161e 0x14842bc80d909ca 0x285209dc5ab0dda 0xb1409d82b782ea)))) (q (q (q (w 0x1a8c35283050a0e 0x20c01b8afb00d2 0x1d34455840a8277 0xc4a390c7bb0f62) (w 0x20ac3ff80111e8e 0x2804205866103a6 0x74e48c85ab0bfe 0x3cc40b98d050ebd)) (q (w 0x1d143b38bc71802 0x1c8423281d31082 0x220c0c5862515d6 0x1ac0ba89251252) (w 0x5ac013813b1846 0xc1428382c50d5e 0xdc57d80690d4a 0x5d446140278106))) (q (q (w 0x1a9418282090277 0x9e0138083006e 0xdc04187431261 0x1a94182802702ea) (w 0x387a013c083006e 0x10ac30d40379da2 0x37e42c440838cce 0x8266fc82cc83a7)) (q (w 0x1eba162c01d18ae 0x385c2548523054a 0x27746078f5d174e 0x14143ea87cb0e5a) (w 0xb7443285ff15c2 0x3702166c10109ca 0xf7c49e851b0e32 0x403c1a889308817))))) (q (q (q (q (w 0x16042b98b548a0f 0x1b740f28725030a 0x139416e886508e6 0x364080801d18ae) (w 0x262c162899883cb 0x141e013850700d2 0x4fa202c4051939 0x192c27b821d0666)) (q (w 0xac24b86690e32 0x226c74a85f718e6 0x294c2f283370306 0xa7428384ff13b2) (w 0x26946e085d5004e 0x3642844497846a 0x4fa390ce9507be 0x32740948bef005a))) (q (q (w 0x5ac1ef840b1136 0x3646fc85091262 0x26642bc8721007a 0x17540ee82b50cd2) (w 0x2a1411a89a51b82 0x7f2016c4970ede 0xb44e0826309fe 0x71c1b7402d83ba)) (q (w 0xb443c88dc846b 0x141c6778e811332 0x8fe11f8658805b 0x98e15580e305b1) (w 0x102e0168aad12f5 0x5ea24bcb591331 0x9ec0ff417b8b4a 0x37fc5bf4507838e)))) (q (q (q (w 0xeea32cc2130cd2 0x39f20f4c29d03d2 0x17422389010996 0x7a43dd87e11016) (w 0x62c36e80cb01aa 0x1ac16e88650c4a 0xcac19283c880bb 0x196410e86c50d42)) (q (w 0xff432587190cf2 0x26942ea8dc10bee 0x144c28688dd00ba 0x1a8c5d889c11332) (w 0x9c1a880690126 0xb44bd81771372 0xecc1ef840b12d2 0x2cfc4c54093892e))) (q (q (w 0x24e016897b0126 0x25ec049850f0d45 0x150428b4093805a 0x2bf473e432b89e2) (w 0x219402e890107c6 0x32c064829d05ba 0x202c3f086dd01aa 0x1ac0c5862503d2)) (q (w 0x2d0426b8e1880bb 0x16342c989bb0e32 0x5ac4e0889b00ba 0x1a44c5899902de) (w 0x2ec446e8351167e 0x25ec4dc80270766 0x3a544d2840b12d2 0x125c01681770126))))))) (q (q (q (q (q (q (w 0x17638e85e4805b 0x3f5201dc03b0f55 0x19946bb829516ae 0x7a67048e028127) (w 0xb40b9809310c5 0xb9c61f82c08127 0x4043bd876f1e22 0x3b4464343bb853a)) (q (w 0x2440a443e3800e 0xd1470e40918b26 0x2ec40ba80928817 0x125e0ce8d5c8127) (w 0x3db2287c5c11609 0x6bc50086170cb6 0x1abc58a8ab11082 0x1b167638be28d43))) (q (q (w 0x782062c0c50059 0x25b236ec5d50cf2 0x15643a8435986b2 0x156625688bf1582) (w 0x784533821316fd 0x21941a68ee48e33 0x1d0615f872185ba 0xd865eb83611781)) (q (w 0x21fa3a1c5cf139d 0xdba3a8c42b0b7e 0x35a437c8a0b017a 0x135c34140bd86d6) (w 0x1f7e2798ef68f5f 0x1f9a0a9c1530f15 0x2cf474a4237846e 0x1fb62dd8d768fcf)))) (q (q (q (w 0x232a41fcadd1b89 0x337a43cc8c907ca 0xe242bc86d302d6 0x2fd4463891f1082) (w 0x404357894b0b56 0x26c1d7816090f7 0x4cc5c98e50875f 0x21fe06f8125075e)) (q (w 0xebc09f808b0265 0x1df45d38bd89113 0x1f843cb88410e4a 0xe0c0808e17136e) (w 0x1c1ed48ab89ca 0x199c62086769193 0x179c403869291eb 0x68c0d08e948bcf))) (q (q (w 0x16ce25685b28343 0x2b0c17490871c2d 0x3db442b88530efa 0x1a4e01381010706) (w 0x3db4349826110ad 0x98601381010706 0x2482349c5d50fcd 0x9823f3c91f003a)) (q (w 0x6bc3b942618d5e 0x196c62c8617081a 0x39e4016838304c2 0x248c4be835918ae) (w 0x23e62ea802712da 0x299c298852f1785 0x9c16e8c590c2e 0x1a8c0348a870baa))))) (q (q (q (q (w 0x223c5c98b228c2f 0x10a428d849502d2 0x87415485691dde 0x185c6618eb10cd2) (w 0x23e449180690baa 0x146e69788e48853 0x223c6c48ce91dde 0x185e491806902d2)) (q (w 0xa8c7b280631901 0x1d143d88801054a 0x168c5db8acb1082 0x75460e80350a7a) (w 0x6bc308860f0fae 0x1abc31282dd10ca 0x22d2031c69b0706 0x1ed46a585e11992))) (q (q (w 0x21444298a35117a 0x1852152c62507ca 0x18e013861b00c6 0x1ecc51a88bd0f9d) (w 0x12b4031840d0886 0x1abc72c8f6d0cb6 0x1ac31283e50a42 0x233c0b882a510de)) (q (w 0x25744c8898d132e 0xb7443286a30a86 0x17047d04063804e 0x18c0168e790cca) (w 0x20d40cd8ae680c7 0x21bc63c82951532 0xc340b48171111e 0x248c30b806900c6)))) (q (q (q (w 0x21ba031c42912da 0xa9633281711a3a 0x215c3be8c851749 0xb744328f6d04ca) (w 0x9961c186af09ca 0x395c01a824503a9 0x1e5c67f8613177e 0x1dd44f189e71e9e)) (q (w 0x196c30d81af05d2 0x1abc16e88650bfe 0x10342d785b10706 0x99445388568853) (w 0x27dc45584291eda 0xa9401686af0706 0x315c21d8991119e 0x2a1c4be80270202))) (q (q (w 0x1a4491854706b2 0x3a5a031c0630d46 0xa7c0164265835e 0xa96013837b0706) (w 0x1df4016865b1969 0x173c1728e790e32 0x9c16e868f0d0e 0x18c4b64429854a)) (q (w 0x12b633885bc80c7 0x223c0748b9302a5 0x1a743eb8c2b02d2 0x39e4332829f0d2a) (w 0x21bc03486ed077e 0x54e031892302e2 0x49c7778cc51a59 0xb643c5859318c6)))))) (q (q (q (q (q (w 0x15ac3eb8b931272 0x3a434a869d0baa 0x185426b821a8ad7 0x223c2b5843d1e36) (w 0x1a942a282dd02d2 0x248c0b8886f00d2 0x86e3518063004e 0x27544f385eb17b1)) (q (w 0x215c428879d0efa 0x9847b6898d0852 0x27dc2d1821b0cb6 0x1a940a9802d0d5e) (w 0x248c2a2895d1322 0x9c2a0897d0202 0x1a8c03188cf0d92 0x40541928ea282a7))) (q (q (w 0x330c24b8fbd033a 0x2e4c711421b8baa 0x3a4588426180d2 0x8d41308caf064b) (w 0x1a4031830d1246 0x12bc11f867e846b 0x9f4334821908da 0xc9416a82611ada)) (q (w 0xc3410d82350d3a 0x151403486c902a6 0x1a8c03185411246 0x191c0c0880282a7) (w 0x265c352830d02de 0x25f42a2806902a6 0xd4435180630a82 0x61c600406380d2)))) (q (q (q (w 0x103c4ef846482a7 0x34140a941818b52 0x15c436b41538c4a 0x33840a9885f1d36) (w 0xb7443286250302 0x16ac46386af00d6 0x2e4c38341878202 0x37fc76e866911ea)) (q (w 0x1fbc0c389250baa 0xb45fa88410e8a 0x4c401382dd097a 0x24bc461892901d2) (w 0x10ec29085470be6 0x18c0ba80690d46 0x86c1c741879b7e 0x3a41868d230426))) (q (q (w 0x18c29085470be6 0x61c03486a30876 0xaa41998334830f 0x23d45c9821d09e6) (w 0x330c6ff8edd0cd2 0xb742a08d7d0baa 0x18c3518069004e 0x2e4c1998b8c8433)) (q (w 0x15a4758800b0cee 0x1a4661821d0552 0x1a8c2a38dff0cd2 0x86e2ea843b00c6) (w 0x2e4c10d86971825 0x10ec0c382190552 0x19a40348cc3043a 0x3d8a10dc0631bfe))))) (q (q (q (q (w 0x14b429883d90666 0x15a40d0821b100a 0x9c16e821d0552 0x3ac40348cc30baa) (w 0x1a8c0c382190a8e 0x18c6ff86690876 0x6840a5813a8343 0x61c6df806300d2)) (q (w 0x397c5ab4187868e 0x5d40b98fd510c6 0x18c0348d770cca 0x2e3459541a19b7e) (w 0xaa419685691942 0x3ac433483b11726 0x52c49085d51bfe 0x230c0f5892f029e))) (q (q (w 0xdec031806902ea 0x7ae016802705ba 0x7aa10cc00b1191 0x36fc0c383470342) (w 0x61e0318dbf1796 0xb20d0c16b1131 0x5d403141eb877e 0x61c0328a150437)) (q (w 0x52c6f742358d46 0x18c35180691afa 0x19a47f8414b830e 0x17546ff8cc314d6) (w 0x74352830d0296 0x52e11a806300d2 0x8fe6d8854312cd 0x19940b98d1d10c5)))) (q (q (q (w 0x150c490887b005a 0x52c11f821b123a 0x9c032823509fe 0x18e0c380630d46) (w 0x52e06680d71915 0x61e11f854512cd 0x18c15a810712f9 0x25740328ba28437)) (q (w 0x248211fc543046b 0x86c0ba826180ca 0x18c15a8107047e 0x5ac2f1888c8437) (w 0x151c03182b5020e 0x41c59a821b0876 0x41c4be8063056a 0x317211fc063056a))) (q (q (w 0x2dc0fe4325946a 0x8fc2a0821b0876 0x173c33381e0816f 0x305c57483c912ea) (w 0xc74108837b113e 0x2bbc068870d066e 0x278c77e839704e6 0x1d1c3a28a7313aa)) (q (w 0x1894188871b0766 0xad416e81dd00d6 0x7864b986c9053a 0x33420fec17512d9) (w 0x1a940f0812f1762 0x41c10d80b712de 0x9c11f8541056a 0x2ba44ba41e180c6)))))))) (q (q (q (q (q (q (w 0x222c2ef8e730c9a 0xb74188891f02d2 0x18c2a082b5004e 0x7840d780830d4a) (w 0x177c05e4211847e 0xcb60b5888a817b 0x6bc0418211017a 0x8fc2a0896d03c2)) (q (w 0x2e7460e853c817b 0x20c3338e6b1ace 0x227c5748d1116ea 0x150401382dd1122) (w 0x20e5d880b7047e 0x34bc0f0c17310b9 0x21f4574889f0fd6 0x86c0b580830ba6))) (q (q (w 0x2ec403180bd047e 0x8462e988ce8107 0x18c5d88083131a 0x20e05e80b70436) (w 0x3bbc05ec5970279 0x248c5888ae90a36 0xb74188816b027b 0x8fc04186a5056a)) (q (w 0x3f3a199c02700c6 0x2ba405e8ca11a5e 0xb74188823f1106 0x1a9403182b5004e) (w 0x8fc09e81750666 0x9c16e80830622 0x20e3528063056a 0x64405ecb8314f9)))) (q (q (q (w 0x1dec395811e827b 0x1b9c7dd888e8667 0x1aec19b83431da6 0xd0e2e08fe2866b) (w 0x1dbc54285090ada 0x2ec4491833513b2 0x26342e983e5119e 0x12b405b821b004e)) (q (w 0x36411f8083005a 0x20c06240b780c6 0x35da05bc0b7047e 0x25b4041802d1b06) (w 0x20e11f8541016e 0x278c77e811705cd 0x1c6c3a3874514e6 0x3bf205bc06b053a))) (q (q (w 0x279423940c587aa 0x1d4c5018c6705ce 0x86e14e82dd10ca 0x8464c6821112b9) (w 0x3d32041c0830d45 0x47c77e824d0072 0x1df4396871d13f6 0x2c0c1a6833f0fc2)) (q (w 0x3642728a950a52 0x26444c6896d0202 0x98211fc29d12fa 0xcd64be896b1bf2) (w 0x3ec21c7c5b91ddd 0x303a1d8c6af1dc6 0x27643b389e30a46 0x1eaa1dfc29d152a))))) (q (q (q (q (w 0x264453e8503090e 0x82427281051c26 0x278c06c829d18ee 0x1dbc542876713ba) (w 0x74c130410594a6 0x9c2ff810512fa 0x20c35181870a86 0x18c0c585d90876)) (q (w 0x9860328a1483a7 0x10a606a805f0189 0x74c4b6817504c1 0x74e21d86a30a8a) (w 0x2e2450a8bb10219 0x2d3436686cf068a 0x1dd44f18af70f7e 0x10742e782e50f52))) (q (q (w 0x1034254861909f6 0x21942ff85290a4e 0x150c2a2829d05ba 0x10ec04186a3030e) (w 0x9c08081af00c6 0x63c19f8f4c821b 0x1cfc57b82c31c3a 0x1c747888567049a)) (q (w 0x17fc08687e10efa 0x61c14e82dd10ca 0x18c21d80830d46 0xb96013810103a6) (w 0x1abc77487430f7d 0x2bfc46588550126 0x8fc70b82090fb2 0x150c2a2829d0bfe)))) (q (q (q (w 0x10ec04186a3030e 0x9c0e985d900c6 0xb9431887d8847f 0xb7411f8041021a) (w 0x74c03182b5004e 0x150c2a283348083 0x10ec04186a3030e 0x160401d410d80c6)) (q (w 0x140c7098631023e 0x40415a82dd01b2 0x16ac049403b946a 0x2bfc01d896d1196) (w 0x2cdc3ba877b0e56 0x40411f804105ce 0x18c14e85ff021a 0x1a8c0c38545004e))) (q (q (w 0xee0e9843b0106 0x232c049894b04c1 0xec08684e512da 0x61c2a2802703a6) (w 0xee21d80830d46 0x2b0c17381af0d89 0x3ba442b88530efa 0x37fc049865b0b56)) (q (w 0xa744b6896f1196 0x1a8c0c3854500c6 0x40401d843b0106 0x2ec44914041804e) (w 0x26342ea83bf068a 0x9c0208209119e 0x10ec04186a3030e 0x434020c03b00c6)))))) (q (q (q (q (w 0x17541ef82cc8127 0x60c4c8898d1d2a 0x17fc06c81050412 0x1a8c0c3802700c6) (w 0x24c01d843b0106 0xa2c05641d3821a 0x5cc0ba886b142a 0x2f8c4028c7f0096)) (q (w 0xb74228844b08a6 0x9c04981dd0876 0x25bc2ea888b12da 0xec351854503a6) (w 0x103472e8d9e847f 0x20144ee8c0f1096 0xb0c00187670e3a 0x18ec11e8183034a))) (q (q (w 0xb7411f8de91d2a 0x20c0c3829d056a 0x24c0ee80630876 0x25b4013810d0202) (w 0x15140e9896f0baa 0x176a11fc03b0d46 0x3b642d1802d0ce6 0x9c08681010a56)) (q (w 0x25bc4b68dff1116 0xec351854503a6 0x1c743a082e684c3 0x982145c29d0efa) (w 0xc08a8805081a 0xad416e81a5000a 0x25bc2ea81dd0a86 0x60c14587e10076)))) (q (q (q (w 0x25cc11f80cb01aa 0x434080854503a6 0x20c35181870126 0x1601380630876) (w 0x30c159855d028d 0x314440286c10012 0x37a41ae83f50896 0x85411e8239005a)) (q (w 0xa2c42b80051dd2 0xad416e8183007a 0x10ec04181870a86 0x434080809303ba) (w 0x17544458973004e 0x25bc4b68dff0cb6 0xec351854503a6 0x8fc06a80cb0192))) (q (w 0x3ba40f5400580c6 0x6bc173877d10ae 0x1474a844b17c6 0x25b44b78dff0cb6) (w 0xa74086810103a6 0x61c2a2802700c6 0xec21d80830d46 0xb)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,136904701452316),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,38387195256942410892484649),(12,6247229765882061438279230744231942),(13,140204712665277),(14,16979255381),(15,936845489248256133),(19,16711999542),(21,116561655931021),(22,139654688727166),(23,1121513969188143188),(27,7969952822025702842501),(32,1121523314297856040),(40,999908531435061383),(42,7305658333200229924999),(44,1261030437128667143),(46,1950127361685340189),(49,16711999540),(50,16711688264),(52,1474612),(63,109962438246537),(64,1387155418836852789),(65,16980582631),(66,1207024624592855044),(68,136901479366720),(72,7859236316689584070804),(74,139105000005852),(76,71938096854073946101915783),(79,8523413693230765957263),(80,1148538315932745878),(81,8191282194922742087814),(83,136895640551464),(89,3800484176835083935785),(90,1139534965237276850),(91,3726571095902254342182),(92,68312389455026564260602003),(94,257522056684557133011378012180),(95,571997517233665424539738333316),(96,16711606324),(98,30527332525343722707255304),(103,14647097636781151133702),(105,8707894651365021622478),(110,25692699261630871540932613),(119,6235476935654773530676),(120,114855074162382918097256556),(122,8412688192242479177875),(129,990910679572783251),(130,2535553766521745867969614303272996),(131,1139537711398051893),(134,136904701452374),(137,7969961830873688367239),(142,68916446482412814499717262),(149,631415919036265033522105000068),(150,118210050556051),(151,1121488671964037160),(153,1148517422460141725),(157,105564391350312),(158,257522056684557133011377881093),(165,462804790350093481308189430285437289799686),(166,8228238735114278961292),(167,4686035998007800348727),(169,940923894979776004594426290217),(178,255046176679795866753950859272),(183,9335079439123485098071),(187,139649050722388),(189,1540284404982276118),(190,563003285440004149),(191,9371981943265782390969),(192,31435650370187261385031688),(195,1135044009858662472),(201,762659319474357768217977749508),(202,6004316231099598000573751083728900),(208,138548935098465),(213,932341889620869256),(223,10847144907794660253702),(224,564561109961061304839451353129),(240,92368641204264),(241,12101532540045925842961),(242,262472305758287684308461592617),(244,56826646987983072070371293606833209348),(246,309515538334565630801816657949),(249,123617277219031559224901678),(250,1540300897656692758),(251,8781690623312900071593),(252,12953518237),(254,14227767361),(257,15827878425727624454165),(260,4612122915425703354421),(263,106115490054289),(264,8412616109902449516597),(267,140204511518913),(268,981900731069595794),(269,144293848102692641975435063323862073753604),(270,12483674284),(272,89464347776934416285474824),(273,125907840344240),(274,37783433282871452972195881),(276,11363685274753373192237),(278,1031441425005715589),(279,75262753547489111412744246),(281,999917327729746074),(282,16711745608),(283,8449626698242686558376),(288,138554371768461),(295,8620910540316525224013882622099503),(296,4686035998005518434333),(297,7969952819276588228756),(298,1720444885033271343),(299,4021840607618468773892),(300,9408970011955728621740),(301,923348435066822791),(302,487301963811353673864738312059618219671556),(305,959370086870974611),(306,140203236311079),(311,14905446628855839596585),(313,11437553313092724973609),(314,140204444541157),(319,8117436684477601554572),(325,71947000835518941093781409164471451652),(335,140204444541118),(338,136904700338239),(344,3800484172986658922518),(347,977386678765912136),(348,314474552673922235021151223861),(349,126035018141776923609833493),(354,436896998315450421),(356,139103590424753),(357,11812053073),(373,463918595274367017),(374,13422362689),(375,940927521757171778295085572116),(376,12544348973408069525557),(382,1139531664957300917),(383,12581242467601325924372),(393,8376949633909195151592244694401028),(396,1121502422301589544),(397,32945590051500394952376348),(398,1396149423549374502),(400,126941712344346214680379418),(401,116557897015380),(402,1032474032692810695355735900166),(403,623988277804270929959699251340),(404,76170148811899393718763560),(405,1121517267924459716),(406,116558702321748),(407,139104865665236),(408,1148524020133961878),(409,170975534678024),(412,68916594038346598693904425),(416,139102986444957),(417,140204712886487),(419,16711491636),(420,38388006841633956350369812),(421,11363433064927097757716),(424,16711688373),(425,9372008965414309183681),(426,1337602078234935316),(428,139102583947360),(431,71939794170730649035915445),(432,1148524020201070737),(434,32038895686787773938122796),(439,127008761045158),(442,38386973855493776128262164),(443,62266690315175158296526992),(444,1135012671898640540),(446,14905446628856175190060),(448,936862535436804241),(454,3468402264857574285334),(455,1004420928229703776),(456,1139532766214004893),(458,140200686117036),(459,11363649245956488470569),(463,1278017),(466,1148557009844887733),(467,5071162016309453935514758474547380),(471,1148539962515472529),(472,38388006954214600514904086),(474,1130507972356915350),(477,8681183309035657821827841908973588),(478,2031645),(480,76170850058410522416980125),(482,631407757716949871963026022534),(488,119998505593084561550655492),(489,51509734982558371181429147004546760708),(490,169876023050248),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(497,65894427121817113412665477),(503,139101979672721),(504,16644276321),(505,9408956488511255027847),(508,1022569606016082725675769102377),(509,68916151118271621449981980),(514,567044850123850723992247009412),(515,1026932878649892996),(516,1026937276696404100),(517,11363757335096324431892),(527,972895731106570441),(528,8191178622027387027601),(529,7969930302377963323527),(531,7969961828125110313095),(532,3726481021160122400773),(534,8191322758109539254407),(537,628938224572435297047140802613),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(543,886464203882927368394676707396),(546,115465033918153988346748983),(548,9408695258289840373905),(550,11437445226701668032534),(551,846779544820154508),(554,1139528366421950550),(556,990898032773144724),(559,113812205420694),(561,1837537923642941517),(562,99135754568063921825587208),(565,15053020595190753755202),(567,112709740839044),(569,10330559527381406916630),(570,113809252466820),(572,1531332181376016404),(573,120406322233476),(574,30831298194880434066735108),(577,31133566511758590756855849),(580,106115288719412),(582,65969227100266819955277148344132378645),(585,125909249695949),(591,14093884498192760496175),(595,1148536116372553878),(602,8043753304170949574789),(603,77078245336349749439611014),(604,1481734860644581396),(606,1148554809680838753),(607,15385134050510213914643),(609,4827783005190447967763901656973446),(616,262472305868950137102397882384),(618,1720444882952609847),(621,963856087936049173),(630,2576128492271751832376175401181204),(631,11363649242107861958661),(638,129756131008688),(643,8523265057948710543524),(645,2548009),(647,1148544913069760644),(650,4787215711312250152694669966196900),(652,616563056453364185377967079556),(665,314474552489432276285918773270),(668,76170738909512337499529257),(676,7748727257969816233773376708730962),(680,1071983720075501775),(681,38386973832963681350492182),(682,1270066224088440850),(684,37726371510164027197026087488318415784874470653996),(687,8523427206229543993549),(689,999917328870719671),(690,76775017757269409760723086),(691,767611684168060962188527058950),(698,2031772),(705,462804790350056342200316459122524237955092),(707,2211045119104011747347490360803356),(708,1026874047126208553),(718,138553297895580),(720,140203236270263),(729,274854728797776962301364633666),(730,1139548159376588957),(745,454910296507981865),(747,15436906723),(750,869295895434543239),(751,9335047913376740253780),(753,139102516682909),(754,1387177408264028189),(755,302090014420140066838627778610),(758,1724912745834659862),(760,136903626850376),(761,139102516584605),(765,8707894651364685815941),(768,8449568153646822473861),(769,124809201172684),(777,114859759342613973703311405),(782,13134545706772720951337),(788,981897982156275784),(793,13134563722822712729673),(794,1387199398966370324),(795,1860038328989442086),(796,257522055762161382530610438152),(801,1639370194458083372),(802,1639378441399271468),(809,7748727289401961281181636551303190),(810,1139536614974521517),(811,136903493492920),(812,9298280536462234869857),(816,115465919361883271307444302),(817,1648386740299874350),(826,1144045712428351662),(828,8818575115804728500392),(841,127008962617508),(848,4685796205729299732965877009014834),(856,67798335410197147198151780023988142124),(858,8276168942867201505423600160178242),(860,257519336601526065335468851208),(863,869299193499730077),(867,1144052860663316666),(877,76774980764688875527520398),(878,69823915524796592516636840),(879,102266125279367),(880,1148554257374871568),(887,1639370194458026028),(892,139102986289309),(893,113812943798447),(897,1531274456545263635),(898,1751936540138848260),(899,986405429000249492),(900,1751958533056086060),(901,1787965337157812228),(902,116560313417749),(903,1823994134176776196),(904,584371778990724007074964283556),(905,25692699239116721896062996),(906,15385147558008749203476),(907,1148543262258495645),(909,89464237222577360865640456),(910,3547445),(911,1031448573777313925),(912,2535563662182935433296210846433284),(917,3514649),(918,3547417),(919,3219739),(921,3514653),(922,12953509940),(925,3252517),(926,71335072920924164893999236),(932,3481897),(934,3547433),(935,1769972931565568044),(936,1121523315238412495),(937,1783483730447679532),(938,126035017979635242799349786),(939,1819512527466643500),(940,1842030525603495980),(941,14352044320389790793794),(942,14499618272979467206722),(943,32038895664264827462058000),(945,9298280530967294255311),(948,936843840786145422),(949,563000536660975669),(952,1026930671908069381),(953,3210116313280856645670),(955,3137847),(958,3547447),(959,584376917884755621673602187429),(960,14942340130748496445506),(961,1121500773102297223),(962,262462633392378466706752110620),(963,1004420926618452022),(964,140202632290461),(967,1711471770773463132),(968,63473212974262819592171896764212158518),(969,3350847),(970,1032518465439133596883513319444),(974,3547457),(975,869295895434616982),(976,1148539963723669556),(977,125908041441425),(978,102770058275970783923052564),(979,1139547059999383649),(982,8523413694331284504783),(983,130855776682129),(986,3449161),(987,3481929),(988,9408879935014238224577),(990,1139531116745236680),(991,1878068121400131634),(992,14610298737421724516418),(993,1945622115810689074),(994,1927607717301207090),(995,3252585),(998,38385793119740276307787798),(1001,1711436586065436741),(1005,12101528030948740333609),(1007,986407079945412756),(1009,950363987329343654),(1010,119688268305299409180672066),(1011,1139528367697559616),(1012,311992929976338370547801489474),(1013,981897982156013608),(1014,1148554809681076321),(1017,986391683024453772),(1018,3514721),(1019,1026900988382969956),(1021,1022576859608056048777142009860),(1022,954843394345042004),(1023,864771401797632064),(1025,1139547610292125864),(1026,8523413684433464918150),(1027,3481957),(1028,139103590383780),(1030,626472923923357118407934222493),(1032,314473646274736963220564008998),(1033,3481959),(1036,1134987379439861884),(1043,1143994578694602878),(1046,963850593599782998),(1047,1860053722890649650),(1048,819735405523927094),(1049,1035908187637710950),(1050,80273342496864),(1051,1135006070466060309),(1052,657604719426961424),(1053,139101174431927),(1054,12214345782),(1055,7708197100478522779962657584095268),(1057,8449599696438547423365),(1058,51177427936563469212387987541813526534),(1062,3137877),(1063,1139536614034833596),(1069,3948067158065498464297),(1071,314468808837270880602240155676),(1074,1491011),(1075,136354073264332),(1076,959372835784204340),(1078,954848891298914397),(1084,7822320299544079278120),(1087,9408839376225487184017),(1090,140202162528413),(1091,1062963875161702575),(1092,631416522355323561687093772433),(1102,136903694672053),(1103,139101979811997),(1104,628949710622483078592865738907),(1105,1121518367436087446),(1106,32038895664264827462000656),(1108,1031445275377049801),(1109,2576175536713327825010979882065961),(1110,140200686092433),(1111,1139529467276435661),(1112,8486475169636828758163),(1113,136903626850388),(1115,31133566403654604560826376),(1116,114861087508177387602190381),(1117,140203236368577),(1119,4095636594410358423596),(1123,38388006882169101574660118),(1131,9371981930071911170222),(1135,112711687086220),(1136,886458763716739102561779728391),(1137,140204712845519),(1138,9664462913),(1139,12987079838376689000521),(1140,1040450275608510599),(1141,10920936402533539455012),(1142,567040921078029975302104744073),(1143,1121523316177625185),(1144,968375087236694163),(1145,69218862422775455957721223),(1146,8818584124655801114759),(1147,9187478466036428349572),(1149,98966516703367),(1151,126034354072506568654004260),(1160,17114325164),(1165,11363433067675876753413),(1173,1116998823212187745),(1178,986405426919800972),(1184,312069150333298885165604290579347808559931111212384260),(1186,923334690366144652),(1187,75264118773201901591314632),(1188,2031808),(1189,4686035998007800373303),(1191,136349240836228),(1193,1139540462392541341),(1194,120411020517526),(1218,107599010100150317097787465),(1225,11437445242095434915881),(1235,999919526551462030),(1241,314474552969101674194794111049),(1243,15237402456538739040278),(1249,12618036868861838114889),(1250,12618036870511105556559),(1251,31133566403653505653219348),(1252,136352864796681),(1253,1720444885033271358),(1254,1540282755446382614),(1256,114860497212369227316109380),(1257,3984960646211910934569),(1258,3416421),(1260,1387155418501275701),(1261,9408812373322977894601),(1262,3383639),(1264,255044061059611549399232200712),(1265,3383607),(1267,3416445),(1268,936845489248239751),(1269,37783433354953239219109968),(1270,421971238626495623837783361260723659489286),(1271,92369446510632),(1272,846777897163571333),(1273,31133049971391630768676886),(1274,12655038443398636167190),(1275,4686035996358532931639),(1276,990909028627619987),(1277,1396149973036736534),(1278,8117526762517462917253),(1279,1531274456680013844),(1280,3383679),(1281,2150098843603716459575852614696964),(1282,846776246285262988),(1283,7969952822025367494789),(1284,1139536612960993444),(1286,1067469668241670228),(1287,12953575596),(1288,13208364209916567396422),(1289,8449599695888791535749),(1290,977386677893398592),(1291,1139516821348786321),(1292,12953551032),(1293,31133566511758590756855830),(1296,93095184186088637749444663),(1298,140204377366732),(1299,3137889),(1300,31133049971391631775154196),(1301,3449141),(1302,3854113441943198152676959230550089),(1304,17114554558),(1305,1121502421362065448),(1306,3416405),(1307,29319919527918515348176916),(1308,139103590695108),(1309,3137845),(1310,1121512867729408064),(1311,1040449725718405270),(1312,3449173),(1313,115465033918161135642271766),(1314,1139528917520589001),(1316,14093884496543291547703),(1317,8781681617762845589669),(1318,314473646274736963223181254703),(1320,136903694753975),(1321,1387155418165714980),(1322,139103590645948),(1323,139104060145843),(1324,262470492037476332793191841836),(1325,846777897163399315),(1326,959370087072440467),(1327,7674638263315883761806),(1330,17114456236),(1331,8781690634856698331304),(1332,881506399096678753204311326725),(1334,126454307012705),(1335,1607853794636169276),(1336,105015844151461),(1337,3416373),(1339,139101979771037),(1340,2793781),(1341,314467903544966811121101479977),(1343,257522057164249056065618214932),(1344,1842008535035191302),(1345,16644178017),(1346,3514709),(1348,136902151168157),(1349,1117003217700716560),(1350,3383655),(1351,37783433354946639397535773),(1352,1720444883154198590),(1353,255046176163273525740431646761),(1354,3210116313280722427957),(1355,15384967400829514850324),(1357,115465033918152339079282710),(1358,869295894495019144),(1359,1531305793096949828),(1360,1148554257374871649),(1362,1715904446934171668),(1363,4612235510911798231069),(1364,1391681012522254396),(1366,16711852233),(1367,1062184593451192378466970550292),(1368,314474552304843223513463930918),(1369,11437553318590417354790),(1370,15975159621249294188566),(1371,972888033719361671),(1372,2531625),(1373,1139548158973821085),(1374,1031448573777617060),(1375,1116984526607818884),(1376,274854729019115366590001463342),(1378,3137879),(1379,1724930340168548422),(1380,567043036956522767729437548684),(1381,38387896201690914952200230),(1382,1531274456545517588),(1383,10920927395334150496294),(1384,32039670540121858879045636),(1386,139100905971886),(1388,1387141674270367780),(1389,262473514794756239832910438404),(1391,1121518367771648213),(1392,770030744659466993303550083092),(1393,12618144956902162448454),(1396,139102919516317),(1397,117110270566547),(1398,1130507972356915223),(1399,1396149973036736550),(1400,139100905914525),(1401,8117504253867792375965),(1402,1139540462392582301),(1403,1769950940997263366),(1404,828762948898046100),(1407,3514711),(1408,2810167),(1410,1040453574210543748),(1411,106115221594257),(1412,569519521387309359252769267859),(1413,12544222866021097578525),(1416,10469769281),(1417,1040432131183337622),(1418,1711437685778513980),(1420,106115221610653),(1421,10330568534580795875348),(1422,1720480069539807342),(1423,1607818055877165076),(1424,7748194937404919084473470171840528),(1426,1711498158918287452),(1427,8449437548707872874653),(1428,8412616123095850721344),(1429,125909249663172),(1430,105565330874422),(1431,4612068869479248314397),(1432,1387141674538803220),(1433,106114683756605),(1435,28412966863738020437475350),(1436,31433842382078812067364872),(1437,1121501864626929704),(1439,16711868629),(1441,972895731307806868),(1442,63473212974266446812411151264040591404),(1443,140204578291884),(1444,1121496924677243028),(1445,3468379737511575330854),(1446,3210012724991399206932),(1448,1139547059999383758),(1449,3514697),(1451,15973589168),(1453,116561118240852),(1454,999919528296767638),(1455,9150490380852599603345),(1456,106115221553309),(1457,4612100396326377136148),(1458,11363757328498919055401),(1460,309521885785499995704404811836),(1461,567044848352607465658708041748),(1462,114860497212360430753120276),(1463,136903627808952),(1465,9187442420738211446838),(1467,38386973855493776128655380),(1468,68916741670855888258367620),(1469,16711688375),(1470,75566202600093828680941714),(1471,1135037963283333292),(1472,2150190453584585897409895756611588),(1474,1062972121566273712),(1475,37783433354950489835978772),(1478,923346238124040346),(1480,10920940906132697063462),(1481,103915996954781),(1482,139102986444973),(1483,15385147558010427047996),(1484,138551351017569),(1485,15237433991081509568534),(1487,140202431127709),(1488,139103590695076),(1494,828761849185280148),(1495,1387155418031472676),(1496,16711688361),(1497,71333560125763489279221905),(1498,31133049971391631775309844),(1499,15237582613718174720038),(1500,1121499673590669476),(1501,92368641007625),(1502,1121500773102297238),(1503,262474119257666047147497807878),(1506,1265559329550417942),(1508,105563586043968),(1509,12886179937),(1510,138548129792097),(1511,114360954527880),(1512,71939609626716073085943942),(1514,1531292598621872157),(1517,125909249663177),(1518,13134568225872583925796),(1519,107598382910852910686052425),(1520,1062963875161890992),(1521,127008962560166),(1522,114912857423888),(1523,106115624272045),(1524,12581147876616525348872),(1526,17114456257),(1527,106115557081245),(1528,14020088505352483135548),(1529,89464237222577361335427080),(1530,15238051006223510855735),(1531,77075810226508329185181719),(1532,1031448572972146821),(1533,100617327853740),(1534,9408961000908049268936),(1535,314470321470415540720478142508),(1536,10920940906132697063460),(1538,31133234447846165530722324),(1540,3837386685926659776553),(1541,8523251542751781896337),(1542,129756332417199),(1544,810733704968315012),(1546,9408708773487305965734),(1548,846777897163235461),(1551,139105000005820),(1555,140200686059701),(1556,1022420481855627428),(1557,140204511650014),(1558,1022418282630906004),(1559,2576128491667288976621953020477446),(1560,15348186522466875359270),(1561,9150544413602230616196),(1562,110513871790215),(1563,7748727257969004527485739950465046),(1564,999899734134145166),(1565,828762948898250902),(1566,1117024113858846924),(1568,1031444175731146949),(1569,905318643394551944),(1570,139104932602039),(1571,8458230325794783761826883509592132),(1572,8781650092566125265041),(1574,792725353370058887),(1577,139101174472878),(1579,138546787311701),(1580,130857387729094),(1581,1720444885033402430),(1582,841831266642862133021270769670),(1583,153941627289608),(1584,17114579116),(1587,1787965339640979460),(1588,869298094524989503),(1589,972894630655205523),(1590,13208364209366677250121),(1591,38386973855493776128655413),(1592,968379483134885942),(1593,8449626715836416032917),(1596,118209647976595),(1597,1121501865969254464),(1598,1116998822943662096),(1599,8523413684433464918167),(1601,7261914757906635710466344683380773),(1602,170428463505427),(1604,12101951378110745747497),(1605,3791296842547965798876687812898302277837701124),(1606,106115690905654),(1607,869298094457921700),(1609,140204712902849),(1610,140204712845505),(1611,108202698242201285109932073),(1612,8117540287063797440669),(1613,9335025395928627847325),(1614,8449626707038980866180),(1615,136354408882380),(1616,981897982156210240),(1617,1540287703248609299),(1618,12618036865012607639574),(1619,7674750854955835465861),(1620,140200686092464),(1621,65893984345899656180539525),(1622,6494033123002691993736),(1624,124826276812127629019258942),(1625,208924121587772),(1627,1711436584052031547),(1628,74961075566961964667256977),(1629,257522057164172478927826354196),(1630,136353871487108),(1631,1720444884831576111),(1632,8449559153044570308740),(1633,127008962420909),(1634,12483698833),(1635,616563056527164675221070872708),(1637,9408866404422468894877),(1639,8781474434586324025489),(1640,14228652116),(1641,999908531435126919),(1642,9335034403677772824780),(1644,564567156877952006079993413780),(1645,1711436584052072507),(1646,1004420927289540672),(1647,63140865403074276630440289066939695132),(1648,114860939934234693262360653),(1649,99135754568062822179741737),(1650,139101174472881),(1651,21104029996757999467943174895263260718),(1652,139102919237789),(1653,905318642589204616),(1654,140203236565158),(1655,16711868617),(1657,9335043396581295685780),(1658,210015244607582),(1660,140203236507838),(1661,15435874369),(1662,990910129817288852),(1664,12101532530700077023273),(1667,12101532530700077006853),(1668,108312969494662),(1669,1261048031529304071),(1670,126457260597391),(1671,10920940888539839766533),(1674,11363577188362450542621),(1675,15680200863405396246536),(1676,140203236565127),(1677,869294795519344656),(1679,14093884496543492988990),(1680,11363757346091440709661),(1682,106115557081140),(1683,1148557004878749853),(1684,9372008965414174720174),(1685,547235391754325861582085693575),(1686,113811265822860),(1687,127008023109777),(1688,11437553330685716389941),(1689,972891882211803271),(1690,269902968788186869195566759980),(1691,2150190453584401461496005454520324),(1692,76471494859125663271723153),(1695,981902380337037398),(1696,136902151053469),(1697,1121514519011033236),(1698,7969961829224622252167),(1699,8782753830911025701930268279209992),(1700,1540287703718486023),(1702,1139547059999326365),(1703,9150557956290641444996),(1704,140202632290476),(1705,139101174472756),(1706,139103590383803),(1707,12618036865013211799574),(1708,15385156547615750807578),(1709,1139528367697477686),(1710,69219010019235597269770404),(1711,106115624304785),(1712,9298113844446847803421),(1713,869299194036674739),(1714,66498041373283707463499912),(1717,136354073288905),(1719,999917328065020051),(1720,2535603289261842402432283144724521),(1721,58337681410420518612508813),(1722,125357211287649),(1723,1148554809681100897),(1724,2941239),(1725,1616826354777866278),(1727,1148539963455217821),(1728,122408425186410819356295234),(1730,1121517267924459668),(1731,8707709976289488240677),(1732,139101979713693),(1733,1004420928095387712),(1734,1148536114828992690),(1735,76776087722477128122843314),(1736,28226666638434625639966135747261900456676647411756),(1737,12953534641),(1738,17114579119),(1739,106115691421853),(1740,9297978721614351212598),(1742,1720444885033402462),(1744,140203706155153),(1745,8117490733720443977873),(1746,140204712829133),(1748,114360954527884),(1749,17114808495),(1750,7859141737249454276765),(1751,792713258406576263),(1752,138552828133500),(1754,846789374361613980964590379047),(1755,421967749342159459622661963987299036446724),(1756,8449599694788743430292),(1757,1148538315999994054),(1758,1531279404817883141),(1759,16711688244),(1761,1148554810150936802),(1762,14020088513050138124341),(1763,1076486768202145926),(1765,140203236270257),(1766,12544348973407935283220),(1767,93393356942914879471820836),(1768,6973432260398871388180),(1770,569517707998579934010404946054),(1771,15385147574503101579341),(1774,7674638263315883761800),(1776,125909249466541),(1777,1121527164602957921),(1778,31133566520768538924982345),(1779,129757876101284),(1780,129757876101316),(1781,788221753742688392),(1782,972895731307823254),(1784,631418941461494533986939224198),(1786,106115221553213),(1787,12618036868861838041110),(1788,563003285440045109),(1789,100065222598710),(1790,1035942826683719814),(1791,1121527164602982497),(1792,37480722203628425615786021),(1793,56826646987983072070380302455825514500),(1794,272378244514564324466885181462),(1795,12654934865557425012774),(1797,136903627710648),(1799,1540353673946374166),(1800,12544240884268099248148),(1802,2031681),(1804,139647641436257),(1806,1387141674270367764),(1807,990910679573217413),(1808,3991983132392807325053001755908692344842821636),(1810,2150098843603642681608405090615300),(1811,32704555895081730669069113375939151433695290867716),(1813,140202632265903),(1814,8117540287063193264261),(1815,968380035039117478),(1817,8191322743263783526545),(1818,999917878961578119),(1819,1824004582758588422),(1821,8449581680390569533588),(1822,17114456254),(1824,139101174489277),(1825,1535774205734699044),(1826,864791189852258327),(1827,17114833071),(1828,1121514519010779269),(1829,972895731106570390),(1831,36875853429412795251048468),(1833,1400686560898859058),(1834,130855642439849),(1835,2576128491667288936085707345477676),(1836,14093884498192558989367),(1839,1148517422661345425),(1840,1950087779065298964),(1841,999917878962176135),(1842,999917878962151559),(1844,11363757346092111814709),(1846,1148524020133961863),(1847,1040453574143393927),(1852,140204444541154),(1855,9372080965826292457557),(1858,972891332455989384),(1859,139102986592444),(1861,139101979516989),(1862,1130525566757953671),(1863,1040457422433755271),(1865,1071986467646464175),(1866,127008962543780),(1867,140203236311206),(1869,2576128490155799620174094440783916),(1870,11437553318590417354774),(1871,564556275143456272935235666085),(1872,140204712960188),(1874,7674768869354344947848),(1875,923334691171475592),(1876,252559716987521837668862312452),(1878,7121271975400315388054),(1879,1139536614571540648),(1880,127008962699471),(1881,9187437916045448609949),(1883,139103590449316),(1884,139653413183653),(1887,14020088513049064284205),(1889,76774168810668620150923305),(1890,8412679160296561352741),(1892,1139536613296578748),(1896,995412629462950021),(1897,140204712763580),(1900,12618144956902162350135),(1902,591805162583386717836973244550),(1907,130855843766437),(1908,14093884498193632993367),(1910,7342632904285098229892),(1911,119860593524832),(1913,8449599694789079015572),(1914,8449613206687674122437),(1916,4686022490505305563183),(1917,9335115467371016847516),(1918,11363649242107862130708),(1919,20771398479259925572409333558976823340),(1923,116558701961237),(1926,119687567288493311217205314),(1927,262470492295739760873408970758),(1928,1396163717401862197),(1933,130857387704455),(1935,11437445230550093045801),(1936,122059146608775),(1938,1035941177416278183),(1939,11363649245956354228265),(1941,12544240880419607224340),(1942,262463237744594295481530769412),(1944,1387177408666705956),(1945,1396149973305188390),(1946,14093884496543895789647),(1947,15385039467770274086965),(1948,12618144960200965808201),(1949,32947139744644019507281964),(1950,732894054785826105828500078600),(1951,89464348029149190027550728),(1952,107598235323386772274356229),(1953,12101532530700077006889),(1955,1842020080779714564),(1958,262474118076930293647676858374),(1960,14093884496541143916583),(1962,13208422760010325221414),(1963,954875284611965065),(1966,1261055727171174407),(1970,14020088513049668362285),(1971,12544240884268099321933),(1972,28320028710927873761723731219455199240286527176710),(1974,14093884496544365289527),(1981,227056332455986),(1983,89464532510089730620424200),(1985,140203236565190),(1988,1711436585126035507),(1992,1639370194458083389),(1994,139105067114692),(1999,1135026966690889852),(2000,140203706310878),(2010,98962489647125),(2011,13134550211474074664996),(2018,95669055627419),(2019,9335043388883103547537),(2020,16644571233),(2021,1927609368179474524),(2022,12819292332),(2023,105562780737600),(2024,9335047910077265846336),(2026,1148540514217754688),(2028,1148554260462125260),(2031,140202699489376),(2032,115464222261428487545389103),(2035,1022421581367271590),(2036,7121258445356623724598),(2037,125907840344228),(2041,869298094524932253),(2043,100615448461408),(2044,1842018981268070406),(2047,106115624304826),(2048,1004424227167240348),(2049,136351724003460),(2055,17046683713),(2062,153940821983252),(2065,2535563671855448907461402672087084),(2067,8228184710612125884556),(2077,307041168638452088749129244700),(2078,307041168638461097597651427356),(2080,136903560691912),(2081,136903560691785),(2091,999905231692316822),(2095,17114833103),(2096,140204712779966),(2098,1139547607807819828),(2106,106115489988780),(2108,8412584593501418913808),(2114,127008962560039),(2117,51177427936563469212387985891740778502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c4b681df0209 0x404020816b05ce 0x278c06885450bfe 0x17943b7872b0ece) (w 0x1a8c0c3829d000a 0x9c031843b0106 0x19448e4005821a 0x6fc0ee82108077)) (q (w 0x48c106831f15de 0x1cc439f8085026a 0x1dc463380010e46 0xf7c547863b1bd2) (w 0x2cbc284868909ce 0x3e407e896d0b0a 0x21942ff8167023e 0xd3c068800505ba))) (q (q (w 0x1ccc395876713c6 0x265c2f2876f150a 0x18c14e808302d6 0x1ac032403d804e) (w 0x2ca401c824d1d52 0x46c0b482e713f6 0x5c547863b1bd2 0x142434484e907be)) (q (w 0x21942ff8585165e 0x278c068800505ba 0x17943b78a850ece 0x25b40138063053a) (w 0x20c0b58997007a 0x1a8c2a0897c8073 0xe60b58039007b 0x13c42a08751006d)))) (q (q (q (w 0x35040418b98806f 0x259c4d185d311b6 0x18c0418979000a 0x8dc1e44041967e) (w 0x192c3bf8de6810b 0x2fbc33c83c9141e 0x18c15a86691762 0x37fc2ea8b3f000a)) (q (w 0x20c44c8b990082 0x155c1f08e9a8083 0x1bcc6e6850911ce 0x280454287f51b3a) (w 0x60c16187670ede 0x39e401686af16d6 0x37fc32d817d069a 0xa7416e88650baa))) (q (q (w 0x24742bc80d9004e 0x18c6fc8929000a 0x169c1c48efe8127 0x239c6ce86f30da6) (w 0x39e432d802d0d5e 0x9c16e88651bc6 0x3a6c63389fa8187 0x1f1431e84e70f82)) (q (w 0x219435788e70da6 0x28d43f8877d05ba 0xa742778a851092 0x1f5438e8a53031e) (w 0x4162bc80d91c22 0x4140168cdd1aed 0x280449480c30b9e 0x212451a87f10f96))))) (q (q (q (q (w 0xcfc529818f150a 0x38443ea871d13b2 0x3640028df9123a 0x249403180270af2) (w 0x1040318df90126 0x38447487fe8127 0x1401b84f116f2 0x164c650410d8a82)) (q (w 0x3a3c3ff80bf0206 0x175435487ad0622 0x15042788037021a 0x9c16e891f1106) (w 0x5d40498063056a 0x212c41f40938072 0xafc3b6871d100e 0x1ac06240bf868a))) (q (q (w 0x373419f83d2818b 0x28d44f189d916ca 0x11cc393872514e6 0x141a086c0d9053a) (w 0x84c0e3827b1d3e 0x21b46fa8b62822b 0x2d8415a870d1116 0x10459f830f0526)) (q (w 0x704194412380c6 0xcfc36b41359116 0x1bcc0a985c7117e 0x1d2442589cb1a3e) (w 0x1c740d882e11402 0x3bf405b87670eda 0x51e357829d018a 0xc845008a910241)))) (q (q (q (w 0x3cc41c387671456 0x54e357829d067e 0x347c37988b9117d 0x201c425837b04e6) (w 0x1c741e489e31402 0xe5c13687670eda 0x9ca0c3c6af0c72 0x1c843a9871b0a16)) (q (w 0x1cc40a98187069a 0x2da0a9c6250316 0x3540a9870b036a 0x51e03581470196) (w 0x21944b9896f1196 0x173c061415385ba 0x41450087f11092 0x23543e58a35150a))) (q (q (w 0x15e406c85d31c22 0x9c0be833f069a 0x390c28440c380c6 0x61e06c87710312) (w 0x2b2c51a85ad18b9 0x280c13983890eea 0x43407c80fd0436 0x30c4ce88d1030e)) (q (w 0x15e40be834d067e 0x7e41e0815301b2 0x1abc091813500ca 0xb7443285ff005a) (w 0x1040418027053a 0x30e0028b3f00c6 0x30e06183a1053d 0xe845f78085168d)))))) (q (q (q (q (q (w 0x18c15a8673042e 0x1dfc2fb40858baa 0x17540028063056a 0x2fbc5078d5e821b) (w 0x48e08686690c96 0x19a43258bef20e9 0xb7408686a50dba 0x4d603182b5004e)) (q (w 0x2cfc44581dd1bfe 0x398442541538186 0x18ec5b586d30306 0xa74016810d0d5e) (w 0x18c06c85d5004e 0x54c73c810d8af2 0x175459f804103ba 0x43446541538186))) (q (q (w 0x1040a98e791762 0x24c06185d5167e 0x1410840418072 0x2fbc7f9409380c6) (w 0x24c1878115111e 0x299a049c063056a 0x57c051839d0246 0x28e2ea802705ba)) (q (w 0x2162ea80851b85 0x30e06e847d0f85 0x3c6c215852f0145 0x138c450813518b2) (w 0x21401686af0186 0x11cc07b80f901fa 0x17fc3b7871d0e56 0xa7415a82dd10ca)))) (q (q (q (w 0x13fc0418997004e 0x1a8c46785d50bb2 0x18c0328bb1111e 0x1fcc77740858126) (w 0x101400188050856 0x31cc74a86930056 0x294c4ec8183066e 0x9c16e888f010a)) (q (w 0x18c27f8005056a 0x22cc5d880930baa 0x3d942ac8f6c810b 0x24e72c85811fc2) (w 0x3245248a3b1c39 0xdc6638b790b46 0x14013854109e2 0x28e3578063068a))) (q (q (w 0x1e64428884b0125 0x3cdc3b3871d16c6 0x28c4b680d913b2 0x17fc01686af0706) (w 0x9c14e82dd10ca 0x26344c8800512ba 0x265c0318923068a 0x14bc13240938106)) (q (w 0x1a541528c2b15de 0x3cdc3ba86a31cf2 0x2634002895d004e 0x20c4cb8063068a) (w 0x150401b850e8147 0x248c04980a312da 0x9d4049c085111e 0x1e6442586128147))))) (q (q (q (q (w 0x15cc539871d1b22 0xb7443289d90b02 0x30e1c186af068a 0x40c1888e8f07ad) (w 0x150401b8b6f0656 0x1a842b680c312da 0x248c1a280a3005a 0xad416e8991111e)) (q (w 0x20c4cb8027053a 0x17542ec808500c6 0xde01c80410126 0xdc020c17512f9) (w 0x2145d88920810b 0x1c1c47a4093806e 0x32742a38bef0a26 0x3b7400186a30cd2))) (q (q (w 0xad401382dd0126 0xe4446800500c6 0x24844be8dff0baa 0x180a042c037010a) (w 0x170c48883111caa 0x35dc25e87ed0742 0xb7473c86a50cca 0x24e03182b5004e)) (q (w 0x2332051c03712fa 0x7e41e0830f028e 0x28c01681751242 0x18c16e88650bfe) (w 0x260c0418989004e 0x256c4be8039111a 0xdc042897f000a 0x3441ea85e4806f)))) (q (q (q (w 0x20c04989968073 0x22c6968f9e810b 0x357c3838a0f0122 0x21dc14b865917de) (w 0x324068889902e6 0x24bc5d888db09da 0x36c4042802d0aa6 0x18c4cb8967136a)) (q (w 0x40429080050106 0x21c2042c027006e 0xf2413686dd17e6 0x28e0ee82b51abe) (w 0x28c1e088ef17dd 0x20c013806305ba 0x28e352806500d6 0x1d4c2468b0107a1))) (q (q (w 0x35408082dd10ca 0x374051889481bb 0x5cc0b580651636 0x28e013803700c6) (w 0x247449480dd1635 0x1d143b38b650146 0x14031829d0e4a 0x2fd40428037004e)) (q (w 0xe1c1bd85ab1296 0x21401b814f0712 0x2c042b340a3804e 0x404030805b07a2) (w 0x196c2518bd080b7 0x3ba435a8061835e 0xd420a88551696 0x1d4c1e8870b15fe))))))) (q (q (q (q (q (q (w 0xb7443285ff0eb2 0xe241c381010a42 0x1abc4208ce1029e 0x32c5fa87ef0b56) (w 0x8a436a40dd81aa 0x16c08f410d869a 0x16ac08085ff01ba 0x1d3c39f87530e4a)) (q (w 0x2fd44208767021a 0xe1c1c4829d0d5e 0x24a448e805b829e 0x235402d40dd9296) (w 0x28c06e80651762 0xdc002802700c6 0x34c4491405b810a 0x2abc467877b1762))) (q (q (w 0xb7443280d903ca 0x18c01380370202 0x122c58a40a39322 0x92c4f38ac11b8a) (w 0xec43ba85af0b62 0xd143e68d3113ee 0x40416e88651246 0x27c5f740dd8d5e)) (q (w 0x283c45083c902c2 0x1b746f3864b0a1a 0x60c4c68e950baa 0xad416e82bf072e) (w 0x18c0418027053a 0x148400286a50d46 0x16c5d888cf006e 0x199c5334115805a)))) (q (q (q (w 0x283c048839d1dde 0x263413685d50792 0x1c8438380b703ce 0x1ac16e8337057a) (w 0x35406580c9119e 0x2014025815a8123 0x22845078be318fe 0x14ac286864b081a)) (q (w 0x168c74a8de70baa 0xe5c08a8183131a 0x2bfc08f8091057e 0x1dec53987490e56) (w 0xad416e87750ef2 0x28c4b686a30106 0x233c0358039111e 0x37414e81011762))) (q (q (w 0x18c01b80851322 0xb402d85ff004e 0x1b741b786be8097 0x9b431c40918baa) (w 0x10a41e480cb0e42 0x26341e08625018a 0xb9c1bd81af0122 0xe4447804b1e22)) (q (w 0x2ec435288cf00d6 0xad416e85ff01ba 0x4040418063053a 0xb402d8991004e) (w 0x16c4ae8037010a 0x24c016c02d000a 0xe40fb8fde8073 0x14ac20686650d4a))))) (q (q (q (q (w 0xdec788877b15fe 0x30ac2d18063053e 0x9c0808e790d2a 0x313201cc02d006e) (w 0x19f425884e10482 0x7546e5868316ae 0x3a5c12f80390622 0x1dec57f852b081a)) (q (w 0x30ac1bd85a31e22 0x1a943328695053e 0xad416e8bfd1cf2 0x1484002808300c6) (w 0xdc01680270202 0x9e1868068800b 0x1ffa016c18316d5 0x152201bc109021e))) (q (q (w 0x3ab201cc9dd1402 0xc141cc879f17ce 0x331400f404b81ee 0x17602e887c80b7) (w 0x172031c36300d1 0x38443ea85c10f12 0x1762bc80d9053a 0x364c32584fd1655)) (q (w 0x1a543618d510fd6 0x17045f683a11462 0x19402e88d1042e 0x1484097835100d2) (w 0x3b4c2db87ea80bb 0x6e471801b1926 0x6c46d805d1465 0x168c3c4401b919e)))) (q (q (q (w 0x11245f7405d8a56 0xb9c1bd81af1abe 0xa5c080829d1e22 0x1a418583608107) (w 0x1df40b9885d0106 0x234c209805d0fc2 0x23340808065000a 0x28cc46789ef119e)) (q (w 0x1adc3a9401b8036 0x1df4546882f049e 0x1f543e587d118ce 0x29fc795818f0322) (w 0x23142e8861f10f2 0x36414e843b11aa 0x7e44f7405d9196 0x1edc4a08f2a8107))) (q (q (w 0x1c943948a35151a 0x21630f85d10e4e 0x111c20884cb15a1 0x15dc32240918886) (w 0x27547088bdf0af2 0x207404887b3146a 0x47c02e80fd18ce 0x63c46a88c5010a)) (q (w 0x174414e8cbb0322 0x232c06c843b10f2 0xc2c034405d8c3e 0x21740b6887c810b) (w 0x2466c9829706ae 0x24e43e816b119d 0x5bc466880d13dd 0x176446d88cf0876)))))) (q (q (q (q (q (w 0x34e450740a380ca 0x2eec0c182971abe 0xa7402e80d9017a 0xc14185822f00d2) (w 0x234c30f801b11ba 0x232c21d8879000a 0x5ac43e836b00ca 0x236c46780a30106)) (q (w 0x99c134816080bb 0x1fac33a855b0ac2 0x1a1433e84910966 0x234440186470592) (w 0x6c00288db00ba 0x20e6af81e080bb 0x3645b1833702fe 0x15e4352830b00d2))) (q (q (w 0x174467801b000a 0x6f419b80188147 0xa745a5810d1abe 0xc2c0b9806910ba) (w 0x7e40bf871d13ce 0x104c76c87e10fb2 0x2304051812f0b56 0x234c46288d116f6)) (q (w 0x23743578065000a 0x17404988cf0036 0x4bc32d89b28033 0x1b2400288d316fe) (w 0x234c30f809106ce 0x1400c85d900ca 0x6c46e88cf09fe 0x363a048c05d0126)))) (q (q (q (w 0x13c40848adf0566 0xe4c0ab814f119a 0x237446086c906f6 0x642ec85d70106) (w 0x233c182830b000a 0x20e048805d0036 0x2df2051c29703c1 0x228c2dc88b10d8e)) (q (w 0x53c46684f10a82 0x28c1e4837b0726 0xc2c46080910106 0x1b24032843b060a) (w 0x174467801b11ba 0x1400c85d90bae 0x24a041c09303f2 0x414034409183f2))) (q (q (w 0x244182830b045e 0x642e880831196 0x234c46a88cf00ba 0x6c46e8065000a) (w 0x6e79084388033 0x3a9202ec5930655 0x27c40344083852e 0xf2c67283c68123)) (q (w 0x28e6de8c668127 0x3164e58e9b0f21 0x297c05280491bf9 0x3362024cd0d0116) (w 0x33f450983ff126a 0x1a206eced1010e 0x3a4c37e40e981d2 0x170463041158cda))))) (q (q (q (q (w 0x6600c813a8247 0x1a2097cbbd00d1 0xeb451841358556 0x1f544258b6c8277) (w 0x54e1b68068828f 0xaca0abc19700d1 0xb4c0344161856a 0x5be16b806882db)) (q (w 0x1a20c3c2d500d1 0xb6403441918602 0x6c616d8068832f 0x3b20deca0500d1) (w 0xad407940ed856a 0x396072806881e7 0x1a206fc0df00d1 0x3ac03440e381c6))) (q (q (w 0x6fe167806881d7 0x1a20e0c30900d1 0xa9c034419b8336 0x74e1548068838f) (w 0x1a20efc35b00d1 0x67c034419d833a 0x68e0d18068833f 0xc420f0c2b50629)) (q (w 0xad40d241eb856a 0x6b615a81ac834b 0x1a20d3c2b5034d 0xdc403441f785a2) (w 0x86e5dc80688423 0x1a2114caf900d1 0x2d24034422f9726 0x8e61988068846f)))) (q (q (q (w 0x1a211fcc1900d1 0x2b540344241975a 0x98661d8068849b 0x1a2132cc2900d1) (w 0x326c0344267985a 0xa7e63c806884eb 0x1a2152cc4700d1 0x362403442a7991e)) (q (w 0x3d607a80688553 0x1a2155ca0700d1 0x33cc03442b39afe 0xb3e6d68068859b) (w 0x1a2168cb0700d1 0x309c03442d38f06 0xb5e593806885ab 0x330216cc2b51d5d))) (q (q (w 0x3acc03442db856a 0xb9672f806885c3 0x1a2180cce900d1 0x3fa403443098be6) (w 0xc3615a8fb48617 0x1a2099c13300d1 0xe94034431194b6 0xc7e5fc8068862b)) (q (w 0xe9a083c2b5020d 0x14540344321856a 0xcc62fd80688653 0x1a2116c22d00d1) (w 0xad46084335913a 0xc9e15a832686a3 0x1a21abcc6b00d1 0x39b4034435b94ba)))))))) (q (q (q (q (q (q (q (w 0xd8615a883686bb 0x23ea1b1cde100d1 0x1804034436d856a 0xd7e1af806886df) (w 0x1a215ac2b511d9 0x98c03443719aba 0xe4e1e2806884c7 0x1a217ec2fd00d1)) (q (w 0x21fc03443979986 0xe9e4448068874b 0x25c2034cc9900d1 0x1621dfc977000a) (w 0x16cc4e5405981fa 0xb1a1e2c6af0de6 0x5ac4be43d3830a 0x9cc79643d5911a))) (q (q (w 0x182a202c29d05ce 0x60c504441d8d1a 0x10ae47580648853 0x25fc00289810852) (w 0xecc5b9829d1dfa 0x1d2418788cd010a 0x3a844c544298ef2 0x282475c81a4887b)) (q (w 0x10f437680050022 0x2dcc14e8efd12fe 0xc3c46680850766 0x112e7ca8c1e8887) (w 0x260c19e84290809 0x144c081b71276 0x3bf44bf843d0696 0x2141d98b73053a)))) (q (q (q (w 0xcf6221830f119a 0x3b121a5c41d0a05 0x25ac52981831412 0xecc5b980850b2a) (w 0x25fa20ec36b061e 0x1bac31d89d30896 0xecc5b98085083a 0x144c0830f119a)) (q (w 0xb644bf441d86d6 0x165431d89d30853 0x36426d896b15ea 0x23341d98b73010a) (w 0x10f60028981061e 0x15b42ca850912d5 0xf7c187808505b2 0xf543ba8a35087a))) (q (q (w 0xa7421e89c712fe 0x23341d98b73010a 0x144c083df061e 0x10f44e3842885b3) (w 0x2334042829d07be 0x2dcc0028981061e 0x16544b544298766 0x2dcc0428a5307aa)) (q (w 0x1d24215443d8766 0x2dcc21e842b8eda 0x260418788cd0766 0x27b221ec429000a) (w 0x418469f4443870e 0x10f4221898b1462 0x3e407e8429092a 0xb6457782e706f6))))) (q (q (q (q (w 0x21414e893b1306 0x23341d98b73036e 0xb660028981061e 0xf5219ec3370679) (w 0xb643ba8a73083a 0x136c19e82c687ab 0x27b416c841d111a 0x3e422a8aef070e)) (q (w 0xb9c07e893b1306 0x6dc042829d07aa 0x144c0830f119a 0x27b421583b316e6) (w 0xb9c1c380f901fa 0x260c22a83d515de 0x6dc042829d1276 0xc3c46683b316e6))) (q (q (w 0x233216cc0051302 0x144c0830f0856 0x17f219ec3b316e6 0x19241368685091e) (w 0x188c0358d3f03de 0x262c51880651c7a 0xcf40c18ec50886 0xb9c1bd80f901fa)) (q (w 0x1db44f1874915de 0xa7449d89830ece 0xecc5b981b7010a 0x144c0830f119a) (w 0x19b45ab8d3e867b 0xe1c4c58a311c7a 0x9241e487531442 0x23345b2898306f6)))) (q (q (q (w 0xb644c4833d061e 0xecc5b98085053a 0x1a1c07843d584da 0x18ec325860b141e) (w 0x131434186850cb6 0x23340328623036e 0x26240028981061e 0x279c1d98b7305b2)) (q (w 0x3c63bc88130eea 0x1acc6ac85550db1 0xf243a98663066e 0x192c3058a0f0496) (w 0x10442fc85fd0b9e 0x111c68083df0dde 0x279c3db881301e2 0xf5478f87750ef2))) (q (q (w 0x319c398881d104a 0x24ec4c181830312 0x26043118b65036e 0x2334032806b000a) (w 0xcf42f280f9061e 0x21414e82d91312 0x9b42ec83b316e6 0x278c5468e2687ab)) (q (w 0x23ac161874501aa 0x24ec4c183d51e62 0x262414e833d16ca 0x194311808505b2) (w 0x144c0830f119a 0xf561d98b7301f2 0xa7419e81170585 0x107604283b316e6)))))) (q (q (q (q (q (w 0x19242a38c410bf9 0x262c5188e3d1a7e 0xdec20e81830886 0x7bc3a289e315de) (w 0x24ec4c186a307aa 0x188c21d8085036e 0x19403580051302 0x3f407c830f119a)) (q (w 0x1d121eac3b316e6 0x3b145678f3107f2 0xa745b281b712fe 0x32a40bf43f9919a) (w 0x1d7c1228bef0792 0x2d944c1897d02e6 0x7bc13685e5111a 0x188c03587790e92))) (q (q (w 0xf540db829d05ce 0xb644c4833d07f2 0x144c083b316e6 0xc3c4668065010a) (w 0x420b8d00883b 0x32c13c876101e2 0x25f4106811f02e6 0x7bc0c4826d083a)) (q (w 0x1d243db872b11d6 0xf5417387790ef6 0x194311806b07f2 0x144c081b71276) (w 0x2dcc14e833d16ca 0x233416c89890766 0xb9a000c085061e 0x35448d40f18666)))) (q (q (q (w 0x2bbc1c38404841b 0x1a9216cc189030a 0xb6447540018002 0x1d9c3b689e30e92) (w 0xcf63578aa68667 0xf561df801d1301 0xfe60e981df032d 0x7ca133c2670bf1)) (q (w 0xebc11741f38676 0x1244433433b874e 0x38b461943a78ab6 0x13c429f89da875f) (w 0x29cc4f382ee880b 0x2e6c329852a85df 0x325a20eca0113ba 0x10a654682e30d1e))) (q (q (w 0x1422215c01d18ad 0x189447f443d950a 0x21d463e8cac8887 0x28d43d2444b842a) (w 0x6147bf445394e6 0x212c5f8850288ab 0x11f63b7871d150a 0x1b5c6e2848b0c85)) (q (w 0x390450c4487868a 0xf940f640938126 0x6dc1c1881083db 0x12564038fb6891b) (w 0x125e4908001130d 0x167c301864701a5 0x12b632b857481a7 0x1dc01082b51c75))))) (q (q (q (q (w 0x2ab42ba42b587ee 0x1c4742800a897b 0x13cc16d83db17b6 0x145c42181030d36) (w 0x23ca081c4bd07ee 0x86416d83db09a6 0x108a16dc3f709ea 0x253a211c00b09a6)) (q (w 0x137c03d81fb0cae 0xf7422e8457157a 0xb6c71d80e107b2 0x40c2c9858d0846) (w 0x12d203dc3f7097a 0x40c2c6807b056a 0x11d203dc3f7097a 0x1a6c10c8423063e))) (q (q (w 0x3a41298e3b0fbe 0x40e1fb807b06ae 0x11d41ed80d30a2d 0xfdc03d835708de) (w 0x136469940d38206 0x1a6c15542198846 0x86406942ab863e 0x34e03d82ab07ee)) (q (w 0x17542b084770035 0xd5c155847b1cc6 0xfdc03d85170ab6 0x57200dc0d309e6) (w 0x6c22e80450086 0x13cc28b85610ab6 0xd5c15580d308f6 0x12b200dc3f700f6)))) (q (q (q (w 0x38ec00d8abd037e 0x1ec08180d309e6 0x192c0cf85fc8037 0x3b6461b87fa8087) (w 0x27742d581010c6e 0x24444df407b9402 0x283c49640d39296 0x151470a40d381a6)) (q (w 0x21a41f841038036 0x15144ca8103125a 0x18c495415d8036 0x40c496816b112e) (w 0x10c0ae891301a6 0x265429f898707ee 0x1ba2069c01b0a8a 0x932081cef303ee))) (q (q (w 0x2d442698c1f181a 0x17d434a869b0206 0x34c4de86471d6e 0x34e00d854507ee) (w 0x6c2a287a71329 0x2fbc14088868207 0x164c6b58867056e 0x17bc1de88970b1a)) (q (w 0x15144ca84ff0876 0xa0437d415d8036 0xfc42c6886717de 0x5745ed81bf856e) (w 0x15144ca84ff0876 0x3fac0df415d8036 0x265427f843b02ba 0x3f620aec01b0a8a))))))) (q (q (q (q (q (q (w 0xe546a886fd0ab6 0xf0c57581e0837f 0xe0414b8cb9141e 0x5cc2c6887510ce) (w 0x27ac0b584c5112e 0x6fc4df86af0b56 0x18ec3258175125a 0x3fac55e85fd0d2a)) (q (w 0x14fc4c3899507ee 0x151408189bd0ada 0x40e0ae80d30036 0xe0414b8cab0349) (w 0x219c6b5817310ea 0x21d20aec16b112e 0x8ec26081730156 0x219c0ae82311dce))) (q (q (w 0x225c2c685931ad6 0x2654069810302d6 0x10ec15b801b0a8a 0x6c2a2899509fe) (w 0x40e0708cb881a7 0x40c77984f51971 0x21d444b84df052e 0x15144ca817302d6)) (q (w 0x5d449680d30036 0x6e00d8545132a 0x290a069c1b32115 0x40e50089dd0b56) (w 0x66467801911b1 0x1e4c29381010715 0x57656086b509d6 0x27ea0dfc19f032d)))) (q (q (q (w 0x164c6d141f798d2 0x21c07281488433 0x32fc1238f54849b 0xa0614d8196848f) (w 0x65a067c0cf18b9 0x349c09142ab953e 0x1b4428442b59c8e 0x25946fb8986856f)) (q (w 0xc7e16c8a5285b7 0xe064b186331339 0x14f21cac4b30aa1 0x12543e843db997a) (w 0xfde70883e50c3e 0x278c5008f5115dd 0x39c06e44238712 0x115e2588b8481bb))) (q (q (w 0x2f7a22ec4df1dcd 0x3f438244778c3e 0x3664482449581f2 0x26f42bc83be895b) (w 0x2262259c5ff000a 0x274225ac86d1ac2 0x125a25eca3513ce 0x449044c18082)) (q (w 0xf7c21e876e8003 0x81c00c443d93b2 0x134e03181b0840f 0x62149c2930031) (w 0x35e464b419d833a 0xb946ee813289b7 0x7e444744e1979e 0x20c454987f689c7))))) (q (q (q (q (w 0x62c1aa8bf289df 0x13ce54e801886ab 0xe3a27ac0051329 0xa34121438f8b7e) (w 0x13f650083c489f7 0x5362e18ed10299 0x3132283c17510dd 0x22c41a821b14e2)) (q (w 0xe8c07280df045e 0x8a417b82611f9a 0x5d40e38995025e 0xbca10dc1710a0e) (w 0x3f3411780231bd6 0x9040c3816f010e 0x86c0ba8ff701ca 0xe7c0e381710a0e))) (q (q (w 0x49406f81428437 0x86c0c88e148287 0x9862ca85de8437 0x19ea17bccef129d) (w 0x5d43ff450b8cea 0x143e0ba88348a1b 0x3a28ac5e31031 0x145641a851502d6)) (q (w 0x145428bc50f0ffd 0x335417b86288a2b 0x11d4237881908f6 0x2ec400c42f78a2a) (w 0x143c3ff85d30a37 0xbdc4338a390fee 0x14543fe83d707ba 0x11d4237881908f6)))) (q (q (q (w 0x642c4883485ef 0x14543fe842b068e 0x16fc73242f785ee 0x143e5ea842a868f) (w 0x141a1d3c4b1074d 0x144a344b182e2 0xbc6178842a8a0f 0x157a1f1c0e707c5)) (q (w 0x1374041451588da 0xae615c842a8107 0x34e227cc4f91611 0x18ac79d452386e6) (w 0x14be32f8a4c8a5b 0x2b0205cc0bb0171 0x18ac69a40bb8c5a 0x15266cb8d728a63))) (q (q (w 0xbba123c24b048d 0x39c0a642ef868a 0xdde1d18376829b 0x2d122a8c6af1fc1) (w 0x1b2c15d446788ce 0x3bc2e88a1b08ee 0x204c3db8c830032 0x10ec2ec83810fba)) (q (w 0x1f644ea8fb71452 0x10ac30f84e51aae 0xa1400c40ef87ca 0xa1e1438018850b) (w 0x62144c2890031 0x9ec00c415782ae 0xa46148801884f7 0x6215dc3070031)))))) (q (q (q (q (q (w 0xc0c00c4307861e 0x7060e080188607 0x6214ac2950031 0x1e400c427d84fa) (w 0x1ce039801880f3 0x62036c06d0031 0x66c00c407180e2 0x70e0e180188337)) (q (w 0x620e2c1c50031 0x72c00c41cd839a 0x6660cc80188397 0x6203bc0770031) (w 0x72400c41fb83f6 0x9e01380188393 0x620ffc1ff0031 0x80400c4205840a))) (q (q (w 0x7660ee81d88033 0x75a0eac1dd03a9 0x7740d441d783ba 0x6960ee81a48353) (w 0x1fa0d3c1dd034d 0x77414c407f83ba 0xa660ee83168403 0x78203ec1dd00f9)) (q (w 0x7740f541e183ba 0x31667a80c483bb 0x28e20f5c2f7129d 0x7ac40c83dd07ae) (w 0xbde0ce85f883d7 0xc1c3fe8df90ffd 0x7ac17b86a5167e 0x11bc23a847b1dde)))) (q (q (q (w 0xbde1eb83dd129e 0xbdc0d28dbf0a19 0x17d42fc8eef047a 0x11bc1eb83dd129e) (w 0x69217bc47508f6 0x8f62fa85f9047a 0x752187c1cb0c31 0x37e441a41d584be)) (q (w 0xe0603287ff062f 0x11ee2e9894f03d6 0xf5c23d823d0fed 0xadc79b447b87ba) (w 0x28d406c83e508ee 0xb2c22342b793aa 0x81c403805708ee 0x38443d981830fa2))) (q (q (w 0x187c1f282b707ee 0x1ffc1498065060e 0x3640f58df90af2 0x1fdc41a80051066) (w 0xb2e4a7847b05ee 0xb2e1658b3f0ff9 0xbde0e5830305f1 0xbe41e181c317dd)) (q (w 0x111e18181110732 0xf2a23dc2cb129d 0x2a24418450d8606 0x1441984131db2) (w 0x8f4277455380ca 0xf2c19b8307060a 0x20e41bd82971abe 0x2bfc42a81731396))))) (q (q (q (q (w 0x16ac0b5800f0aa6 0x104c1ee83d703d6 0x20b403280051066 0x167c28c400f88f6) (w 0x1f8c23781f906a2 0xc1409d81af05f2 0x1fdc4188c8d02ca 0x146c11e806b05d6)) (q (w 0x194419800f104e 0xf5c3ff894f000a 0x20b40f586c907ba 0x20d40ba883508f6) (w 0x3c18b87fc801f 0xaec352431783d6 0x146c18b87fe88df 0x1fdc2e98380862f))) (q (q (w 0x1ff44a78317047a 0xf741eb81eb001e 0x7ae01386a4801f 0x145a11ec0270d55) (w 0xc5e4a7800f1b7e 0x35408f80150585 0xe0618184f2802b 0xf5e71b87030e1d)) (q (w 0xf764d880651251 0x1944908cef1239 0x1af41b585b488f7 0xa2413e821c89df) (w 0xffc073851c8a2f 0x1c18b451989e2 0x17f2003c00d0016 0x27a2005c64907fa)))) (q (q (q (w 0x3a4269400d84fe 0x86010807c84ff 0x2ce00983830165 0x38b2269c39b0a19) (w 0x1f7c777450d9da2 0x4aa28ec0e904a6 0x10142868dbb0b1a 0x154e07388f68257)) (q (w 0x147a2aac6a31329 0x37b21fec59307fa 0x21435345579baa 0x100e2018b428ab3) (w 0x44e7768113062d 0x156e0758e49046d 0x6b22aec2bb0d51 0x14c00c80a90476))) (q (q (w 0x137c55b8295009a 0x13c42ab40038006 0xbd412f81d6809b 0x14e157810b11e2) (w 0xafc2e8861f1b9d 0x6641a2829d131a 0xc5a054c18302ae 0x58c09281270dbe)) (q (w 0x60c404410b82be 0xb041618997066e 0x13420d6c29d0816 0x72c102423b8902) (w 0x97e19f8b30840b 0xafe29484a90a4d 0x9c4137837d1e65 0xdf60368dae84df))))))))) (q (q (q (q (q (q (q (q (w 0xe161c2865f18b5 0x972240c5450ab9 0x1b2c72782a11a6e 0x2f74281863f0ae6) (w 0x1dbc5468807150a 0xfac1f687670eda 0x18840c58a7f058e 0x97621584e50ba2)) (q (w 0x3fc20d8bc51eb9 0xfae28683168543 0x29bc31f818f0bd1 0x3522254c34d0c7e) (w 0x12bc5f044d18b56 0x3edc21f8e00895f 0x28221fc5d108ee 0x7241c04527886a))) (q (q (w 0x55c10341c980e2 0x14a60e28047043a 0x6922abcd530dc9 0x14e44bc455d8062) (w 0x26b417589148a73 0x14a629481fe8abf 0x1a44275820d1c05 0x371c29a45619386)) (q (w 0x1bfc38086971d1a 0x15a651880068acf 0x1d522b5c09d000d 0x1d3c09086b30546) (w 0x48613b87610e5e 0x9de1d085c10acd 0x159e12f852d05dd 0x17dc1ef869d0555)))) (q (q (q (w 0x74c0b642ab8bfa 0x22c14380ae82db 0x1b40878054815f 0x6fa02ac431039a) (w 0x1ce40ca41bf82a6 0x46668784950232 0x6562dd81290675 0x23f43c387891101)) (q (w 0x22c27d41cd8dda 0x33b468c81d4850f 0xcee14e8b6483ab 0x32da218c3371765) (w 0x14b43694495867e 0x1ac23285608b3f 0x10b6087842c88cb 0x3a2b0c58b000d))) (q (q (w 0x1b40398141024a 0xa547538593011a 0xc5c046837c801f 0x14f22c5c0dd000e) (w 0x62027cf25009e 0x14421a45a9833a 0x39c50940519a1a 0x16b60248562886b)) (q (w 0x2b22d9c17519b9 0xa54056cea70ad6 0x16d626b80068ad7 0x16de14a8ea7015a) (w 0xa1413d81111d59 0x16f62a7875c8b77 0x16dc0fd8523141d 0xa445748093142e))))) (q (q (q (q (w 0x4dc46f80068a47 0x26c719815b0b7e 0x44457883730752 0x16fc61c413795d2) (w 0x44426b809d0ed2 0x1c093845e8b87 0xdac574889f1ffe 0x2d94793852c8bb7)) (q (w 0xb0481e82c28bbf 0x179615d8e0a8bc3 0x4f22f4c0570b6d 0x201c21f413d87da) (w 0x2a5c3b687b3101e 0x21d21f6c3e50582 0x10fe6b58a8b0ad6 0x19bc2b5c493000d))) (q (q (w 0x17ae342867d0d2a 0x22a400385d70171 0x3b40268e4b148a 0x136278835106da) (w 0x4ac1d7825310cd 0x13c429f83f313b6 0x66438885fc8173 0xbd2076c2890c96)) (q (w 0x94e7e6821d055a 0xab6758851510cd 0xd460c58b1f0c39 0x37c434b804f0769) (w 0xeb40888e3d0dfe 0x16fc77a404f800a 0x2e842ae85f486db 0xebe32380950d2a)))) (q (q (q (w 0xed64bc834312f5 0x15046c28e1f0099 0x13a026c00509e2 0xfce0ee804f8b82) (w 0x101c0648e8b06a1 0x15046c28e1f07be 0xebc67784f10656 0x22ca195c6f90426)) (q (w 0x174c4c6440782ea 0x23922aec3af0a2b 0x135c47245ef87de 0x17bc003866f0d06) (w 0x84c2ae827d15d2 0x15b4677895d0df2 0xc9a2f7c40702ea 0x235c200828f01e6))) (q (q (w 0x13740468da90942 0x3ce2e180070c92 0x142a061ca7b0185 0x137404686491b52) (w 0xa3c3258d288803 0x10041c78e330426 0x24029450b8b86 0x142854053800a)) (q (w 0x30c0b8890910de 0x263c4c889970dda 0x25742e9898d000a 0x1a92061c6a30a86) (w 0x30c4cc850b87e6 0x30e1d986a30a86 0x1374046902705e9 0x3cc00384f9055e)))))) (q (q (q (q (q (w 0x3ce2e18111000a 0x13dc2dc85ad1c65 0x1024579825285eb 0x137404680731b52) (w 0xbd400385b701e6 0xaec00282950b86 0xecc25881110bca 0x1d9a079c6ed09fe)) (q (w 0x2424205838309fa 0x24fc4c8852101e6 0x15cc2b68997061a 0x3ce06189970b02) (w 0x47c16580f71add 0x2a400c805700e6 0x144c7895d0092 0xc34205876f0e56))) (q (q (w 0x2a403c8cea8153 0x14045837d03b6 0x11bc25889090512 0x26642e081231b2a) (w 0x17bc4cb80c301e6 0x195203cc175080e 0x193c4c686e30d2a 0x33bc4ae855d0ba6)) (q (w 0x265403c839e8153 0x15e4497407982ea 0xc1c35540c39246 0x14e42bc851481e7) (w 0xbd61d783388597 0x124c492861f07d9 0x1b8c34283370d2a 0xa746c5864d14ee)))) (q (q (q (w 0x1a9413e82bb11fa 0x220c37c821305ea 0x15bc2bb857b01b2 0x248c48f8919124e) (w 0x1b2423d80050ada 0x16fc00344078a42 0xfea204c89f09de 0x102419683fb8af6)) (q (w 0x2e542a18541075e 0x2a44b6432d8ada 0x15b4203851b065a 0x1a8c2a1854100f2) (w 0x101e061891e865b 0x16fc00384010645 0x12d437680050b72 0x102654484ac8647))) (q (q (w 0xefc191896f0166 0x2f32191c541096a 0x16e42df80070802 0x12d419185790a72) (w 0x1942a086ed000a 0x294c55c88ea8647 0xd4c24785fd0306 0x24241c785bf0c92)) (q (w 0x25b42e9898d16f6 0x1bb40028323131e 0x1504196840700ca 0x12d2191c0790d46) (w 0x1006183835383f2 0x123e4cb858509c5 0xc8c183840112da 0x1a8c2a0832d080e))))) (q (q (q (q (w 0x191c2f5432380f2 0x1cb4685432d812a 0x11dc2f3880b15a2 0x1adc003863b0946) (w 0xcdc81d8a770dd6 0x174409e83ed017a 0xcb459489250c3e 0xaec47e829d15d2)) (q (w 0x91417a86a504fa 0x36444186f90426 0x249c2b785770af6 0x248c48f89291232) (w 0x1b2423d80050ada 0x311448240bd8a42 0xbd61df896f0026 0xbd41a083fb0151))) (q (q (w 0x2f45ca851b075e 0x15b41918adf00f2 0xcca05ec6a30a86 0x1ddc79a42f5836e) (w 0x97c1618a5905b2 0x1abc77c81b7053a 0x3cd429843338676 0x1df44f388570daa)) (q (w 0xcdc56c82d90eea 0xccc06484590792 0x6dc0bf82f50676 0x17643528b7b120a) (w 0x25cc03286ed000a 0x10221f6c6af126e 0x15c41f6896f0026 0xefc4b684b50afa)))) (q (q (q (w 0xefe203856d12f2 0xf243bc826d1a2d 0x2ebc19b817f05b2 0xb04035862305b3) (w 0x26b414e81b705ea 0x15e42568361136a 0x27621b0c8650dda 0xa740db82f505b2)) (q (w 0x263c484806b0c46 0x2dec43283611322 0x19437680050d4a 0x101c03283bf0596) (w 0x101c1a9896c8597 0xd4c24742d980f2 0x101c165830705b2 0x15b41918adf017a))) (q (q (w 0x70c17c40bd80f2 0xaec6388fcd04a6 0xd341e9425385ba 0xed4195804c8597) (w 0x2e541d789a50ba6 0xd0c23d8931135e 0x15b436480050a42 0x146c498404d80f2)) (q (w 0x1e42b6804d0686 0x101c66e8ade809b 0x39fc4bd42d98ada 0xc8c44284b48647) (w 0x1e402682d9167e 0x15042aa404d817a 0x1a5c028853c85b3 0x85c2e083a1094e))))))) (q (q (q (q (q (q (w 0x1ac07880f700a3 0xa740db8cef12ba 0x144c78b7b1212 0xb644b6851b01b2) (w 0x2f402689231332 0x178c496404d80f2 0x1344ca83f100f2 0xb661ce83c8817b)) (q (w 0x15ec44b856d0681 0x24b44ca80bd12ee 0x57a05ec079009a 0x42409289f91b2e) (w 0x21c0398d648647 0x15240a0432b93fa 0xd06070812513f2 0x16dc5078c9f134d))) (q (q (w 0x25c036844b0106 0xcac65e8341062e 0x26544bb817310ea 0x225c03c892d0ada) (w 0x26544de85790afe 0x8341c38e2486a7 0x3be4565833b0666 0xa7435781b705ea)) (q (w 0xab42dc8e6e8667 0x334c2b1433b89e2 0x1374046800c86c3 0x327c1ceca83001b) (w 0xccc489839906c2 0x26c401a833b1356 0x6c4b284f1129a 0x33f2199c435197a)))) (q (q (q (w 0xc5c070832306da 0x302a199c4350666 0x6bc4fe8bef1b2e 0x26ac0b980b710ea) (w 0x116419989a10166 0x146443343b581ce 0x8cc0b181290976 0x244c1cc81110ac6)) (q (w 0x38b21dac4f1076a 0xed61da89650a7e 0x4c489839906c1 0x32f418b8e6f1356) (w 0xccc4d084f1076a 0x25dc2bf88970b8e 0x24b42be85710af2 0x1fa1dac56d00f2))) (q (q (w 0xd9c0d3803311be 0xf8c0a4853f17de 0x16fc073808f07fe 0xe7418b40338b72) (w 0xed464f803300ff 0x225c1a985c70666 0x15c42bc89770afe 0x24b405e89bd0afa)) (q (w 0x1342b6899500f2 0x327c24c83208067 0xc8c0a086990d3a 0x2bac092812d018e) (w 0x15b401980e10212 0x15fc44b8079125a 0x26f42bc897709e2 0xce0268995017a))))) (q (q (q (q (w 0x23e02b80831391 0x26f42bf8885112d 0xcc4df8995017a 0xce0268079125a) (w 0x341a026c73b0325 0x1cc0d5407987ce 0x2740b18cbd010e 0x42429e40bd8522)) (q (w 0xc0c2dd8446818f 0x32f41a08316825b 0x2a0a0a4c32b0283 0x69e2ba89950a46) (w 0x1a0d5caa91c39 0x524148c5930b1a 0x22c696837d0643 0xa4c4ca817310ea))) (q (q (w 0x1cc0aa844a8647 0x283c64f8d4f0a76 0x34b433a8b5710ea 0x5cc43a80490116) (w 0xb6450783230a9a 0x6ac19b82930792 0x15d444289bf0d5e 0x69c4de8033132a)) (q (w 0x163404b814885b3 0x327c05e8007134e 0x164c0068148817b 0x2bc08490568293) (w 0x137c65c85b90252 0x5cc43a843f1516 0x15d4149899505b2 0x2f60a480bc815f)))) (q (q (q (w 0x1cc05281550791 0x1c5828b5d010e 0x2966978293193e 0x2684378884d1c21) (w 0x126c33f85fd0cb6 0xf0c5c6814503f6 0x2c142d1815902a2 0x20c04680ab00e6)) (q (w 0x25dc2a680a509ba 0x21d469780550642 0xcdc149896502e6 0x22144df86af0356) (w 0x69c4de89950aea 0x31a02ac0af0066 0x137c65c84f70b72 0x10940b98875087e))) (q (q (w 0xa4c4ca80af00aa 0xd343a940558aea 0x2ae63380a5867e 0x1c1c0458d2d10cd) (w 0x52405e8d97141e 0x3644bb817310ea 0xa4c4ca80550192 0x164c00340558aea)) (q (w 0x14fc05c84050256 0x1540968912815f 0x1564ca8fc90aea 0x29cc51a8acd1df9) (w 0x357c1cc81e08173 0x7840fb40bd841e 0x164c00640c79226 0x37418b8361193e)))))) (q (q (q (q (q (w 0x2bac2e181110732 0x3e47b4400d89e2 0x244c063829d01fa 0x244a07cc94d1362) (w 0xcc0d58129801a 0x4ae44289bf0d5e 0xb0c5078183050d 0x244c0f0829d0786)) (q (w 0x1b4c31d800d052e 0x1abc0198a7313ce 0x4ac19b8885137e 0xbd445f8b1c825b) (w 0x78407c82730786 0x344a689b11226 0x1dd43f8885111ce 0xcdc19f834d025a))) (q (q (w 0x5cc43a82970256 0x26f444289bf0d5e 0x1542ba89650bc6 0xfaa006c033132a) (w 0x13c45758d45083e 0x143465e412b8a7e 0x4c4d58a3f083e 0x14fc278812b1226)) (q (w 0x2bc4df801b1342 0x154496800d0027 0x364ca81750aea 0xcec06e858d0281) (w 0x7ba057cd2f055a 0x279c3a484950ebe 0x3be431187750ef2 0xa7411281b7089a)))) (q (q (q (w 0x212c24a40dd8d5e 0x62c05b828b1406 0x3744d580af1342 0x26c4019829d044a) (w 0x1abc4b2806b129a 0x22144df85e3137a 0x21d40948875125a 0x32c06a8173022e)) (q (w 0x5d44ca8013125a 0x1544ca8575001a 0x24b41b580bc801b 0x139c1f085308027) (w 0x142436988e7015f 0x28d44f387f90a06 0x2de35787270e5a 0x140c28480af0da5))) (q (q (w 0x872057ca3513ce 0x4fc011812709f6 0x27a46d4802100fa 0x20c26e808d0c92) (w 0x25540034021852e 0x8a05ec5c30047 0xf0c507808b1a5a 0x3dc01080bd03c2)) (q (w 0xd3419b80b708e6 0x26fc00989bd02fa 0x5cc43a8885052e 0x25942a685d31342) (w 0x265402a894d0066 0x225c006897701b2 0x176a009c92d077a 0x24c0f083990222))))) (q (q (q (q (w 0x1a4410682568047 0x279c28185090da6 0x2de06c8a73146a 0x1f1c0f88f1f0c4d) (w 0x27b43a9875f06f6 0x3f413983c30236 0x26c448981e1018e 0x1bda05ec92d129a)) (q (w 0x79c32d875f0492 0x15c0c181a508ba 0x38bc0418feb035e 0x8cc15785a3193e) (w 0x1dd43a38851017a 0x26c401989a1016e 0x8c4de86af0876 0x2c46538885137e))) (q (q (w 0x24b414b8cb9024a 0x28a058c87509be 0x9cc3b78753150a 0x26c448980c701f2) (w 0x36405c8775129a 0x15c59081e68147 0x327c7178083035e 0x28c11982af0b46)) (q (w 0x62c05c874710a2 0xa5c65c81250162 0xcdc0b9887509be 0x26f40be833f069a) (w 0xcc44289bf0046 0x3644ca80551362 0xef444b800d12ee 0x26540ba8013125a)))) (q (q (q (w 0x12bc22b8534801b 0x295460f8d4d0d2e 0x4e1b586470592 0x142405283e70099) (w 0x1c945398a350846 0x1abc06c81ab0e4e 0xf9c25c80788047 0x14241f383d6809b)) (q (w 0x1dbc2118a850eae 0x114a02ac0d90ece 0x10445684079866e 0xf8434688e10c1a) (w 0x2a142848b0b07ce 0x34543ba880f0ede 0x20e06d829d08a6 0x239a051ca0f078d))) (q (q (w 0x28a058cf35144e 0x36da051cb61050a 0x1df438e8c850102 0x342c02a4081853a) (w 0x29205bc0d90326 0x1abc05b8ef90e76 0x91c0f740b7867e 0x14c45c340b98366)) (q (w 0xf8420b85a715a2 0x1347a18d010b9a 0x1422026c6af0162 0x6dc18f40bd97d2) (w 0x11d2063c71d0efa 0x3f462e40db868e 0x37410680aa81f3 0xa7417a8e1d1df2)))))))) (q (q (q (q (q (q (w 0x9da055c6af00d6 0xc347084111800a 0x205c1a5411b92da 0x4a606381b70faa) (w 0xb74432899d12de 0x24bc18289148257 0xcb42518fd0825b 0x342c542827d18ba)) (q (w 0x1c9c3b78af115d2 0x5ac22982c11106 0x247c42780d9066e 0x247449486a30a82) (w 0x1cf209fc29d0a36 0x1ac4369847f0c76 0x294c54281831092 0x1d640088055019e))) (q (q (w 0xd3405280b71a16 0x3640be8023067e 0x24a448c85d9123e 0x247435780b11df2) (w 0xdc1b688a28047 0xde2a084031a86 0x154c1b6805d1b15 0xcf44418023006e)) (q (w 0x249c14e813f125e 0x3d5a011c0050a36 0x66410385fd11ae 0x94c10982890c96) (w 0x8c47e82bb16de 0x248c002851b1262 0x146c49340238a36 0x135c7e84037800a)))) (q (q (q (w 0xa541f786851df6 0xcdc431863b0dd6 0x201c4ec81e308ee 0x1f543e8871d0f6e) (w 0x247c06c8b291c22 0x11ec49285410c3e 0x156290851b0d46 0x24bc18381f90341)) (q (w 0x176011803700aa 0xc1c19e81f91121 0x2de14e8925134a 0x1d8c04e811d1a85) (w 0x362c2838adf0aa6 0x3c070858a819f 0xa54067846d08e2 0x247c441817310c6))) (q (q (w 0x24a44988105067a 0x174414e8307123a 0x222a067c00d006e 0xa7419e8895020a) (w 0x384453c8d20827f 0x3c1c09f897b1136 0x4fe149806516c2 0x24a44988105123d)) (q (w 0x33c5b7813f123a 0x17405b85d100aa 0x3401b80330046 0x17628d8b3a8047) (w 0x2de31d84311105 0x8e006802300b9 0x8c02ec51b1245 0x2a1423c4023801a))))) (q (q (q (q (w 0x27640cc876f0bfa 0x213c32383370246 0x36415d88fd00aa 0x146c497891f0d4a) (w 0x17f202acb3f006e 0x192c0cc8337087a 0x218a067c0d901da 0x34844ec8477016e)) (q (w 0x1ecc38e880703c6 0xadc3ea87d10306 0x2ca430f8e1107ee 0x48c14480cf124a) (w 0x2cec48f80d9123a 0x1402a851b124e 0xcc011805d167e 0x5cc0554023801a))) (q (q (w 0x25c202ac2dd10ca 0x176002899b0ba6 0x3c43ea865d01f1 0x1ac06c80c70256) (w 0xa744ce89a512de 0x2ae0db82dd10ca 0x2ac2e980b312f5 0x5ac0b990788157)) (q (w 0x14e2059c90b060a 0x7e444540b79076 0x25ec18280b704a2 0x2cc0c585d3120a) (w 0xdac53640b380ca 0x21ca05bc005109e 0x2d8c0b983371abe 0x3640bf80b7135a)))) (q (q (q (w 0x58a05bc00512e2 0xebc13484912002 0x1a1433e836918a6 0x5fc164884f0bb6) (w 0x2cfc0028a0d12f2 0x3172076c6a50bb2 0x4a4063865d0faa 0x3f431182dd10ca)) (q (w 0x6dc14e806b01e2 0x213c03c880e818f 0x18b431789b50c16 0xdac041889a80f3) (w 0x31c4e0884f066e 0x3dc31180ed00f2 0xa74032806b01e2 0x2cfc35280b7036e))) (q (q (w 0x25cc02a897a80f3 0x18bc0578c3080ab 0x1abc234820b0c5a 0x188c16e8865018e) (w 0xf5c3b24083836e 0x115412482790312 0x5cc47581ef150a 0x1d1c3b7847d1e3e)) (q (w 0x219422989d90eea 0x3c407e862305ba 0x3b60db829d00d6 0x3b419b8d5f1c31) (w 0x1e402a808302fe 0x2dc03285d9000a 0x213a02acb3f0d4a 0x45c06e407986d6)))))) (q (q (q (w 0x25ec03c897902e6 0x15406c8f0712e6 0x2cfc032806b016e 0x188c05540558d4a) (w 0x2cfc032805500ba 0x357c6e8812c80ab 0x2204430817f00f2 0x241406c816b02e6)) (q (w 0x2cc00286a516f6 0x8c0198b3f00aa 0x174c4b64055801a 0xc340634079931a) (w 0x26644c8896d1212 0x1940028b7b131e 0x340198055167e 0x2cfc00640558046))) (q (q (w 0x2ae09b884e8107 0x367437a865f06c9 0x1fc4428804d0b92 0xcfc1a680af0f66) (w 0x24bc357817d0162 0x5cc5e588630156 0x176406c80c711fa 0xcc0418339123e)) (w 0x8c31189291232 0x1544938931123a 0x154491800d000a 0x9b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136903559659584),(1,564565947324636809682494070824),(2,2040039),(3,14631420108),(5,125908377247908),(6,16644759605),(7,64382863766695739558109224),(9,76473708707128931591397533),(10,11364455386441161293829),(12,792724804889280552),(13,15369674953),(14,16979255381),(15,936845489248256133),(16,567038502820526343225536028713),(17,968383875342835752),(19,136901613223976),(21,116561655931021),(22,567044846913747900617336332308),(23,1121513969188143188),(25,14429167669),(27,136896043286568),(28,1022576860456655824562393112658),(29,136902620020800),(30,136903492632662),(32,14362001473),(33,125907236134964),(36,69520614221783755847344273),(37,136902151168023),(38,1144032516274389045),(39,1148554808607178935),(40,9408875423717089878166),(41,9187446923794593243177),(44,1261038134985129991),(45,936850986806395013),(46,75264044941127478675939369),(48,69823362190001982730264615),(49,106115556941876),(50,16711688264),(52,8117540287063797243956),(54,79723788034088),(56,110510113611816),(57,79723788017704),(59,110510113595432),(60,8412670113514015596585),(61,124826276785102180816584708),(62,900795251014271017),(63,614084757969661772225034879073),(64,4828255632320989002025826250367399023643820036),(65,14430150709),(66,136902151184436),(68,136901479366720),(71,9150508408447664627721),(72,846777896961876020),(73,16980123832),(74,139105000005852),(76,71938096854073946101915783),(79,8523413693230765957263),(80,1148538315932745878),(81,869298094524833832),(82,14610384314609596538926),(83,136895640551464),(84,626472923628209148899432505385),(86,8043717261627418091656),(88,38387896242242555535286345),(90,1139534965237276850),(92,7748766923128263027132948168384520),(93,33551455035463848864268334),(94,257519336601517054287587475464),(95,309517654655852330344134361124),(96,16711606324),(97,1135012665455452224),(98,63473212974262819592171896764212158508),(103,4645196746265563496879338667024424),(105,419245490406791952519344049422618696253446),(109,972895730904744068),(111,86321663205428),(113,117107988783156),(114,86321663090740),(116,117108525670452),(117,117107988668468),(119,3800484190580992712726),(120,2029367048981616689160),(121,136903694753832),(122,8412688192242478899252),(129,15237582622516415488022),(131,139103723774005),(133,8191210147224778621060),(134,114859316620756203868667949),(136,9408960992660772421825),(137,534855084593230303423527796868),(138,1148555359772344495),(140,49183545462248624233640705936926629909),(141,102766516541647077797077045),(142,68916446482412814499717262),(144,312047864740300751804156605257785244309436035540074512),(145,17114521772),(151,1121500773102043188),(153,1148513574035103796),(154,12013690932),(157,17114554551),(158,31435797935118356612022277),(161,990895282651815988),(163,15938549880221713530900),(165,462804790350093481308189430285437289799686),(166,77077249207642526774820997),(167,4686035998007800348727),(169,103915459944500),(171,95118829191208),(174,2341909112827688447965376896526818049441653630890225909806),(176,837769598262722613),(178,255046176679795866753950859272),(182,846779546632224820),(183,828760198978109492),(187,139649050722388),(189,1540284404982276118),(190,563003285440004149),(192,31435650370187261385031688),(195,846777896961998900),(200,136901614297140),(202,9408825852231861542964),(203,846774597487591476),(205,90718635196456),(206,125905154768936),(207,125905692565556),(209,125905155432500),(210,774709854475821097),(212,1026915284114505769),(214,93095737151493507473907732),(216,846777896022474804),(222,846763051474583604),(223,8449410521610939695156),(224,106115287646248),(225,100617059360808),(226,96218475716648),(227,12282388532),(228,905329640255578152),(229,127005875298344),(230,9408807851571609518108),(233,12550823988),(234,9408879935012694573097),(235,1035923583015108649),(236,1035927981061619753),(238,864792845494951977),(239,103916399468596),(240,1116994424627699753),(242,262472305758287684308461592617),(244,56826646987983072070371293606833209348),(245,16710533160),(246,37782658488106155097006109),(249,15089999660526313381934),(250,1540300897656692758),(252,12953518237),(254,14227767361),(255,828759099600830504),(256,7084346957107567919145),(257,15827878425727624454165),(258,8523224525002375233576),(259,828759099466383400),(260,4612122915425703354421),(262,1387137825644027909),(263,106115490054289),(264,139100905775156),(267,140204511518913),(268,7859236316688510255249),(269,12281454644),(270,12483674284),(272,89464347776934416285474824),(273,125907840344240),(274,37783433282871452972195881),(276,828762946817654836),(278,1031441425005322292),(279,103915527053364),(282,16711745608),(283,1121496923536261172),(284,1148524020133707828),(285,262472305868950137101928120336),(286,136903693598760),(287,846777894210412596),(288,828760199582089268),(294,8117414155483543019572),(295,8620910540316525224013882622099503),(298,1720444885033271343),(300,9408970011955728621740),(301,923348435066822791),(302,17614360282429496646496306924706144276),(303,1387177408666705940),(304,1139532215585316948),(305,959370085729984564),(306,1022420481855488052),(307,8449491592452016078900),(311,1000349247404609903721594560550),(314,9335025395928627650612),(317,106114751782952),(318,11879702568),(319,7859182271294428389428),(320,846766899831668787),(324,11879686184),(328,121510330744989),(329,12953460776),(330,11879456808),(332,1116998273120780329),(335,118208037281844),(336,3800421137434477232135),(338,8458230325791942949723785084305460),(339,869298094457782324),(340,139101979516980),(341,841870561786871402707760619572),(344,3800484172986658922518),(345,1148539963455021108),(346,140204712845469),(348,38387158345452511361024053),(349,136901614297128),(351,1540278906820091926),(354,436896998315450421),(356,139103590424753),(357,11363757328498583478292),(358,9335043396580154703924),(359,7859141735599918260276),(360,106115221299252),(361,1121500773101920308),(362,140200686059572),(363,8449437548707335872564),(365,103372308125991632708026390),(368,9187437916044307701812),(370,1148515222295814196),(373,463918595274367017),(374,13422362689),(375,15385147566805177770004),(376,1531277205459083317),(379,8523265061247782141992),(382,1139531664957300788),(383,12581242467601325924372),(384,139102919041076),(385,106115288719400),(387,136902151184424),(388,139102516387892),(389,7121109813372901572660),(390,52782262820885),(391,1040455772025577512),(392,846777895552704564),(393,8376949633909195151592244694401028),(394,1148557009844887604),(395,9798992004),(396,1121502422301589544),(397,32945590051500394952376348),(398,1396149423549374502),(402,1032474032692810695355735900166),(403,623988277804234892915739033653),(404,4787215711312250152694669764755508),(405,66498779261061054354989096),(407,139104865665236),(408,8707894651364685422644),(410,136903694671924),(417,140204712886487),(420,38388006841633956350369812),(424,31133566403657354145243156),(426,250085953045702788528489005064),(427,972894630654926900),(428,139102583947360),(429,959370087072161844),(430,1148524020133584948),(431,71939794170730649035915316),(433,125909249400884),(434,32038895686787773938122796),(439,8449568153646620778548),(440,69219010019235597269631028),(442,38386973855493776128262164),(443,7600900832114504810640),(444,1135012671898640540),(448,869295344537632808),(450,14093884498193162969135),(454,3468402264857574285334),(455,122609976574048),(456,1139532766214004893),(457,631407757716949871962086228020),(458,127008761323727),(459,127008962355252),(463,1278017),(466,9408839363030676545588),(467,136354408931537),(471,9335083946569523175465),(472,38388006954214600514904086),(477,8681183309035657821827841908973588),(478,2031645),(480,76170850058410522416980125),(482,63473212974266446591045718230008610878),(488,119998505593084561550655492),(490,1139537163924963430),(492,109411205955716),(493,9150584977888808321156),(494,7181238336),(497,8043753310768690602117),(503,139101979672721),(504,16644276321),(505,631424683600815728050791948329),(508,842263300809064500),(510,8449581680390233628820),(513,8449581681490282053765),(515,1135023667215573056),(517,11363757335096324431892),(526,124830113842981351662739478),(528,8191178622027387027601),(531,7969961828125110313095),(532,8377402720568368475406257415856166),(533,8322211925),(534,999917328870793351),(537,628938224572435297047140802613),(539,1035945575462789254),(540,1035945575865442438),(545,126034243351505880654094372),(546,115465033918153988346748983),(548,9408695258289840373905),(551,846779544820154508),(553,15384998935372755279892),(554,89464532510094128935411720),(556,990898032773144724),(559,113812205420694),(561,1837537923642941517),(562,255944746921214765678304919773894848500792100573847593),(563,7748194943147759620655658113146924),(565,15053020595190753755202),(567,16711606312),(576,1121513418693992488),(577,31133566511758590756855849),(579,940944446718709452740103675948),(580,106115288719412),(582,314473646274736963220765335593),(586,1711436584052023349),(587,14362001472),(591,14093884498192760496175),(596,37783433336941040000999469),(599,129756265242800),(600,1179713),(601,1135034113918247005),(603,77078245336349749439611014),(606,15385147566806989971524),(607,15385134050510213914643),(608,1753174),(609,4827783005190447967763901656973446),(616,12618144960201368461319),(617,1148524020133920808),(618,1720444882952609847),(621,93997819861729392307134505),(624,9408776312635759067188),(630,2576128492271751832376175401181204),(633,869295894293446696),(634,1892448),(645,77078208447365201176993833),(647,186922815889437),(651,12483698728),(653,16711688232),(654,65289853500017410396913716),(659,631418941350814072843887886470),(660,56221839806623085169639464),(662,4021840609816753848364),(663,38387896246749454301323311),(664,32946918338680239438708780),(665,314474552489432276285918773270),(668,76170739305850545184874537),(676,7121294479103190245517),(680,115464222261430136812830767),(683,1139548160517480500),(684,136903694753844),(685,9187446939737511731252),(687,76170812957718852141654057),(688,1139532216055480524),(690,76775017757269409760723086),(691,69292256571961900360634815544434196500),(692,140201558638782),(693,1031448574113226958),(698,2031772),(705,462804790350056342200316459122524237955092),(707,2211045119104011747347490360803356),(708,1026874047126208553),(718,138553297895580),(719,7707625171273383367602563061235756),(720,140203236270263),(724,8449401510561984184360),(729,1004420927289540705),(730,119860794851473),(731,981871040161447976),(734,14500127188533453094978),(745,454910296507981865),(747,15436906723),(750,869295895434543239),(751,51177813408813617934255669873480155177),(752,51177793118972747380072065183894437908),(753,139102516682909),(756,981871040160661513),(758,1724912745834659862),(760,136903626850376),(777,114859759342613973703311405),(794,1387199398966370324),(801,1639370194458083372),(811,136903493492920),(816,115465919361883271307444302),(817,1648386740299874350),(860,257519336601526065335468851208),(877,76774980764688875527520398),(880,1148554257374871568),(892,139102986289309),(899,986405429000249492),(900,1751958533056086060),(901,1787965337157812228),(903,1823994134176776196),(905,25692699239116721896062996),(906,15385147558008749203476),(907,1148543262258495645),(910,3547445),(911,1031448573777313925),(917,3514649),(918,3547417),(922,12953509940),(932,3481897),(934,3547433),(937,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(941,14352044320389790793794),(943,32038895664264827462058000),(948,936843840786145422),(949,563000536660975669),(953,3210116313280856645670),(958,3547447),(960,14942340130748496445506),(962,262462633392378466706752110620),(967,1711471770773463132),(970,1032518465439133596883513319444),(974,3547457),(976,1148539963723669556),(977,125908041441425),(983,130855776682129),(986,3449161),(987,3481929),(988,9408879935014238224577),(990,1139531116745236680),(991,1878068121400131634),(998,38385793119740276307787798),(1001,1711436586065436741),(1005,12101528030948740333609),(1007,986407079945412756),(1010,119688268305299409180672066),(1011,1139528367697559616),(1012,311992929976338370547801489474),(1027,3481957),(1032,314473646274736963220564008998),(1033,3481959),(1054,12214345782),(1058,51177427936563469212387987541813526534),(1063,1139536614034833596),(1069,3948067158065498464297),(1071,314468808837270880602240155676),(1074,1491011),(1075,136354073264332),(1076,959372835784204340),(1106,32038895664264827462000656),(1109,2576175536713327825010979882065961),(1110,140200686092433),(1111,1139529467276435661),(1115,31133566403654604560826376),(1117,140203236368577),(1119,4095636594410358423596),(1123,38388006882169101574660118),(1137,140204712845519),(1139,12987079838376689000521),(1141,10920936402533539455012),(1160,17114325164),(1178,986405426919800972),(1186,923334690366144652),(1188,2031808),(1189,4686035998007800373303),(1191,136349240836228),(1193,1139540462392541341),(1218,107599010100150317097787465),(1225,11437445242095434915881),(1241,314474552969101674194794111049),(1243,15237402456538739040278),(1249,12618036868861838114889),(1250,12618036870511105556559),(1253,1720444885033271358),(1254,1540282755446382614),(1258,3416421),(1260,1387155418501275701),(1262,3383639),(1264,255044061059611549399232200712),(1265,3383607),(1267,3416445),(1273,31133049971391630768676886),(1274,12655038443398636167190),(1275,4686035996358532931639),(1279,1531274456680013844),(1280,3383679),(1281,2150098843603716459575852614696964),(1287,12953575596),(1288,13208364209916567396422),(1290,977386677893398592),(1298,140204377366732),(1302,3854113441943198152676959230550089),(1304,17114554558),(1306,3416405),(1307,29319919527918515348176916),(1309,3137845),(1310,1121512867729408064),(1312,3449173),(1316,14093884496543291547703),(1317,8781681617762845589669),(1320,136903694753975),(1322,139103590645948),(1323,139104060145843),(1327,7674638263315883761806),(1330,17114456236),(1332,881506399096678753204311326725),(1334,126454307012705),(1337,3416373),(1344,1842008535035191302),(1345,16644178017),(1346,3514709),(1350,3383655),(1352,1720444883154198590),(1354,3210116313280722427957),(1357,115465033918152339079282710),(1360,1148554257374871649),(1362,1715904446934171668),(1366,16711852233),(1367,1062184593451192378466970550292),(1368,314474552304843223513463930918),(1369,11437553318590417354790),(1370,15975159621249294188566),(1373,1139548158973821085),(1375,1116984526607818884),(1378,3137879),(1379,1724930340168548422),(1380,567043036956522767729437548684),(1381,38387896201690914952200230),(1389,262473514794756239832910438404),(1392,770030744659466993303550083092),(1393,12618144956902162448454),(1397,117110270566547),(1398,1130507972356915223),(1400,139100905914525),(1401,8117504253867792375965),(1403,1769950940997263366),(1407,3514711),(1410,1040453574210543748),(1416,10469769281),(1417,1040432131183337622),(1418,1711437685778513980),(1420,106115221610653),(1426,1711498158918287452),(1429,125909249663172),(1430,105565330874422),(1431,4612068869479248314397),(1433,106114683756605),(1435,28412966863738020437475350),(1436,31433842382078812067364872),(1437,1121501864626929704),(1439,16711868629),(1445,3468379737511575330854),(1446,3210012724991399206932),(1449,3514697),(1453,116561118240852),(1455,9150490380852599603345),(1456,106115221553309),(1457,4612100396326377136148),(1460,309521885785499995704404811836),(1463,136903627808952),(1467,38386973855493776128655380),(1468,68916741670855888258367620),(1469,16711688375),(1471,1135037963283333292),(1472,2150190453584585897409895756611588),(1475,37783433354950489835978772),(1480,10920940906132697063462),(1483,15385147558010427047996),(1485,15237433991081509568534),(1487,140202431127709),(1497,71333560125763489279221905),(1498,31133049971391631775309844),(1499,15237582613718174720038),(1503,262474119257666047147497807878),(1508,105563586043968),(1509,12886179937),(1511,114360954527880),(1517,125909249663177),(1522,114912857423888),(1526,17114456257),(1527,106115557081245),(1529,89464237222577361335427080),(1531,77075810226508329185181719),(1533,100617327853740),(1535,314470321470415540720478142508),(1536,10920940906132697063460),(1538,31133234447846165530722324),(1540,3837386685926659776553),(1546,9408708773487305965734),(1559,2576128491667288976621953020477446),(1562,110513871790215),(1566,1117024113858846924),(1568,1031444175731146949),(1569,905318643394551944),(1572,8781650092566125265041),(1577,139101174472878),(1581,1720444885033402430),(1582,841831266642862133021270769670),(1583,153941627289608),(1590,13208364209366677250121),(1591,38386973855493776128655413),(1593,8449626715836416032917),(1597,1121501865969254464),(1604,12101951378110745747497),(1605,3791296842547965798876687812898302277837701124),(1606,106115690905654),(1610,140204712845505),(1615,136354408882380),(1617,1540287703248609299),(1618,12618036865012607639574),(1619,7674750854955835465861),(1620,140200686092464),(1624,124826276812127629019258942),(1625,208924121587772),(1628,74961075566961964667256977),(1629,257522057164172478927826354196),(1630,136353871487108),(1634,12483698833),(1637,9408866404422468894877),(1639,8781474434586324025489),(1640,14228652116),(1645,1711436584052072507),(1647,63140865403074276630440289066939695132),(1648,114860939934234693262360653),(1649,99135754568062822179741737),(1651,21104029996757999467943174895263260718),(1655,16711868617),(1660,140203236507838),(1661,15435874369),(1664,12101532530700077023273),(1668,108312969494662),(1669,1261048031529304071),(1676,140203236565127),(1677,869294795519344656),(1679,14093884496543492988990),(1682,106115557081140),(1685,547235391754325861582085693575),(1686,113811265822860),(1688,11437553330685716389941),(1691,2150190453584401461496005454520324),(1699,8782753830911025701930268279209992),(1700,1540287703718486023),(1705,139101174472756),(1706,139103590383803),(1709,1139528367697477686),(1711,106115624304785),(1713,869299194036674739),(1717,136354073288905),(1720,2535603289261842402432283144724521),(1722,125357211287649),(1725,1616826354777866278),(1728,122408425186410819356295234),(1731,8707709976289488240677),(1734,1148536114828992690),(1737,12953534641),(1738,17114579119),(1742,1720444885033402462),(1744,140203706155153),(1746,140204712829133),(1748,114360954527884),(1749,17114808495),(1752,138552828133500),(1754,846789374361613980964590379047),(1755,421967749342159459622661963987299036446724),(1756,8449599694788743430292),(1759,16711688244),(1762,14020088513050138124341),(1765,140203236270257),(1771,15385147574503101579341),(1778,31133566520768538924982345),(1779,129757876101284),(1780,129757876101316),(1786,106115221553213),(1788,563003285440045109),(1789,100065222598710),(1794,272378244514564324466885181462),(1795,12654934865557425012774),(1799,1540353673946374166),(1802,2031681),(1806,1387141674270367764),(1808,3991983132392807325053001755908692344842821636),(1813,140202632265903),(1818,999917878961578119),(1822,17114456254),(1824,139101174489277),(1826,864791189852258327),(1827,17114833071),(1829,972895731106570390),(1833,1400686560898859058),(1835,2576128491667288936085707345477676),(1836,14093884498192558989367),(1844,11363757346092111814709),(1859,139102986592444),(1869,2576128490155799620174094440783916),(1870,11437553318590417354774),(1875,923334691171475592),(1887,14020088513049064284205),(1889,76774168810668620150923305),(1892,1139536613296578748),(1900,12618144956902162350135),(1908,14093884498193632993367),(1916,4686022490505305563183),(1918,11363649242107862130708),(1926,119687567288493311217205314),(1927,262470492295739760873408970758),(1928,1396163717401862197),(1939,11363649245956354228265),(1944,1387177408666705956),(1946,14093884496543895789647),(1948,12618144960200965808201),(1950,732894054785826105828500078600),(1951,89464348029149190027550728),(1952,107598235323386772274356229),(1953,12101532530700077006889),(1955,1842020080779714564),(1958,262474118076930293647676858374),(1962,13208422760010325221414),(1971,12544240884268099321933),(1974,14093884496544365289527),(1981,227056332455986),(1985,140203236565190),(1988,1711436585126035507),(1992,1639370194458083389),(2000,140203706310878),(2018,95669055627419),(2019,9335043388883103547537),(2020,16644571233),(2021,1927609368179474524),(2022,12819292332),(2023,105562780737600),(2026,1148540514217754688),(2031,140202699489376),(2035,1022421581367271590),(2037,125907840344228),(2043,100615448461408),(2044,1842018981268070406),(2049,136351724003460),(2055,17046683713),(2062,153940821983252),(2065,2535563671855448907461402672087084),(2080,136903560691912),(2081,136903560691785),(2095,17114833103),(2098,1139547607807819828),(2114,127008962560039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3402685410221 0x1b042b5868480ab 0x85c146864b0d2a 0x142055c12317da) (w 0x25ba028c0f7000a 0x14415880f101b2 0x194035829d036e 0x24140f6890a80a3)) (q (w 0x14e4028804f039a 0x325403280ab00ba 0x34026802300aa 0x34011804d0a16) (w 0x1a2432e8f6c8047 0x2a14685850318ba 0x1d9c3b78a010e56 0x144c78991035a))) (q (q (w 0x13e3b58996809b 0x25b4186804d014d 0x2cfc0ba899912ba 0x5c45f2867a809b) (w 0x165c2c780070cde 0x213c32380a915e2 0x13c4b68169111e 0x13459f817512da)) (q (w 0x93c0c78080809b 0x4f465d877d151a 0xe0c3ea87cb0fa2 0x187c1f2830d053a) (w 0x25b4484811b0ba2 0x25744c7893f1322 0x1a9415d898d1332 0x5d459f804d000a)))) (q (q (q (w 0x1460ba8022809f 0x20c02ac07912b9 0x34027804d00a2 0x26b2026c0230066) (w 0x149a027c9711bf2 0x2d40b080090212 0x193c34284910b36 0x48c15a82150512)) (q (w 0x48a004c2bb11c6 0x1a9415d8909019e 0xecc35283f312da 0x241a1405d967e) (w 0x29a004c0050d4a 0x46c3ea871d1cd2 0x265c4b6898d12ba 0x1742eb8b3f0012))) (q (q (w 0x14402e8055000a 0x1340118033167e 0x260068cef001a 0x28044e5825506c9) (w 0x540f4400d8b5e 0x1dec539872b15fe 0xaf460040238eea 0x1ac396874d023e)) (q (w 0x27743f489cc8067 0x39a454a87670832 0x2b6a026c42b068a 0x1f6408f8017057e) (w 0xbfc17785050e4e 0x15cc2c084e501b2 0x5e21d842b0ed6 0x14649685e30ae9))))) (q (q (q (q (w 0x5430284bf1b6d 0xa7417384d5021a 0x1566ce89e70d5e 0xe2c2db85bd0f19) (w 0x47c12f805700d6 0x117c04c8fc480bb 0x1da400f9003129e 0x24d203cc4d7013a)) (q (w 0xf0c43390030a92 0x1f6c181800f0656 0x1e4148851f07be 0x244c575805d0192) (w 0x196c1bd829700aa 0x36744e58f3510ea 0x21546708173093e 0x1c744f387b70fde))) (q (q (w 0x2bfc44b877d0e5a 0x1f843ec87dd13ba 0x16ac2a582db02d6 0x1abc49689b1129a) (w 0x261c4d58051137a 0x3872028c9650012 0x1c9453989b71666 0x265202ec11f0e4e)) (q (w 0x2a0a028c9bf00a2 0x1740648995001e 0x225c5cf8867011e 0x104c1758293077a) (w 0x2fb44b28009130e 0xa441f1807e80bb 0x152c0b5889715d6 0x244c09d8867132a)))) (q (q (q (w 0x26ac0288bed00ba 0x8a028c009125a 0x3d341738b3709d6 0x1fbc6708d0b021a) (w 0x107442087250ece 0x1abc14e85ff09da 0x53c1c383890b56 0x19840308d9c8047)) (q (w 0xd420a88551696 0xf44385882b15fe 0x1d9c08687530eb2 0x35406583131082) (w 0x53c1c483870046 0xa742ff86af0b56 0x1ee46e587168047 0x5ac44b8023137e))) (q (q (w 0x25944d8894d1226 0x244c38107137a 0x72c7f3830e8047 0x127c0ae405d8606) (w 0x1fe412f8ce11536 0x279c4ee8a010206 0x1c9c392872d14e6 0x103c02e806b023e)) (q (w 0x16ac35785ff081a 0x1ac181820480bb 0x1f84396811f00ae 0x21d414b805d0a56) (w 0x24b44d8894d02e6 0x16ac08389bd12ca 0x1760048987137e 0x8142ee8073062d)))))) (q (q (q (q (q (w 0x18614b83030396 0x11ac3308ac503e9 0x105457b8a811046 0x125445f4073881e) (w 0x11042e584c71d7e 0x1e4148851f07be 0x215424f8d9d0cb6 0x1ac039852b15fe)) (q (w 0x1ec43f78ce100c2 0x35414b83131082 0x5cc02e88750192 0x16ac0b5889715d6) (w 0x26c44a689bf0d5e 0x41c4de85ff12ca 0xe64004854b130e 0x168449680510046))) (q (q (w 0x2654028892d0046 0x27641498b328047 0x1dec3b781e51e22 0x25344898aaf0412) (w 0x10ac06c892d1362 0x26fa028c009130e 0x30141ba89ab0b42 0x261c21580d90af2)) (q (w 0x25dc02889950012 0x8e4b2892d0046 0xfc4028cbef0785 0xa4c18182f90386) (w 0x404489839901ee 0x244c3892d0046 0x1862f183f080bb 0x15942104073925a)))) (q (q (q (w 0x1e45f783670136 0x2a0c32d82971abe 0x261c1cc89bf1366 0x1fc433407992ca) (w 0x2fb4518829107c6 0x5ac44b8aeb00f2 0x188c004854b0732 0x1cc4de89ab12ca)) (q (w 0x40448980f700ba 0x2449689870046 0x9ac34e809e80bb 0x2fbc33481d11626) (w 0xdda039c3990792 0xa5c6c9812708be 0x5ac44b80730732 0x40448980f700ba))) (q (q (w 0x24b400489870046 0xc0c5fb405d932a 0x3c3c37f87db0d32 0x270c4e285a30b4a) (w 0x1f444df89dd0f6e 0x15e41788b770f96 0x3ec07f892d1362 0x139406c81011226)) (q (w 0x244c384130856 0x1c74069860c80e7 0x114c3ea868f101e 0xd3c2c2850f165e) (w 0x1e621584e501b2 0x25944d580731329 0x8c08089130732 0x1744bb892d130e))))) (q (q (q (q (w 0x132c06240738012 0x28dc500834d08ce 0x16ac3e5840f02fa 0x3642bc82f10572) (w 0x26fc4ca842b09ca 0xbdc2e989a10f72 0x1744bb80730bfe 0x3dc08089130732)) (q (w 0x26c44a689650046 0x8e4968009130e 0x12fc00a810d1b6d 0x210439287670efa) (w 0x3ba4081885710a2 0x196c357814f070e 0x332c1228b7f137e 0x25341e48bef06ce))) (q (q (w 0x244c080829d1362 0x26842e88009130e 0x2bfc6a44015937a 0x1d5c6db870f0ef6) (w 0x1ec4208767021a 0x1abc14e80d50196 0x53c1c383890b56 0xe840a789be80bb)) (q (w 0x178c4de801506f6 0x261c00d816b112e 0x8c4d589130012 0x268200ac92d0526) (w 0x25dc00d80150562 0x244c0808023058a 0x26544d58009130e 0x26fc1bd814e802b)))) (q (q (q (w 0x7e41e08ca90792 0x25dc00d8293137a 0x244c0b58897058a 0x1ce0048987020e) (w 0x225c03981e103f1 0x24b400a899502d6 0x1dc1c040158046 0x2bac02883170386)) (q (w 0xc0c149839907e2 0x54011892d0392 0xf0c3c789be80a3 0xbc4542884909a6) (w 0x1444bb842b0af2 0x244c382930606 0x14649680150732 0x1ce0b98b5f10e9))) (q (q (w 0x1ce03982971505 0x24b40b5889715d6 0x2ffa03bc0150046 0x1abc774854f19c2) (w 0x2fbc65489bf0b8a 0x57c0ad85a30136 0x32e4801812508be 0xa5c0b58897194e)) (q (w 0xb2c12f887509be 0x28043f8884902e6 0x1f2c51a8a850e3a 0x36421582f10faa) (w 0x26ac028807712ee 0x541cc8023129a 0x1460048987125a 0x1294242800d177d))))))) (q (q (q (q (q (q (w 0x1f2c01f833f069a 0xe340be8a37170e 0x36427282f10572 0x16ac03b89770966) (w 0x26f42d089bf0d5e 0x26c402885ff020e 0x10ec4968009130e 0x265400a82dd0046)) (q (w 0x567988b80801b 0x19f434288af1879 0x385400640238f7a 0x32c0868120801b) (w 0x2d341258a7313ce 0xe0c3e683b10eea 0xd1414e81011a62 0x3294160403f8d5e))) (q (q (w 0x1c9c3928a7313ba 0x161c36a4051823e 0x159a03bc6af162a 0xb1c24582550316) (w 0x1c541778a010596 0xd14393872514e6 0x9ec5f7407b823e 0x26fa03fcb610146)) (q (w 0x177a040c5790a66 0x1d9c3f786d519c2 0x15f411240839082 0x14ac25580bb117e) (w 0x20c4ee810302f6 0x1abc4638389070e 0x289467c4083853a 0x314a047c3a11176)))) (q (q (q (w 0x2661e383cb04f6 0x42a04fcac70de1 0xa4422c40a3941e 0x3f1a053cca917da) (w 0x40448640a98b2a 0x390410740ab800a 0x204cc3070132 0x26ba000c00d0012)) (q (w 0x5c401f40af9d86 0x263a01fc9f70b5e 0x3dec026404f809e 0x39a408088650ece) (w 0x160427282dd053a 0x2232026c76b0ae6 0x5d400040b383f2 0x2ca000c00912fa))) (q (q (w 0x31046dc40b382d6 0x4ec1d68e3d000e 0xde01b800c816b 0x24a05bc10100a1) (w 0x3443b8863060e 0x1c7431a80188127 0x3b645a587e1035e 0x26449140bb8b56)) (q (w 0x24c14a80bb132e 0x3405b805700ce 0x19e00080370826 0x242447e80991bf5) (w 0x19e033800d122a 0x24e42c8173111d 0x248a05bc30703f1 0x3404980b71f9e))))) (q (q (q (q (w 0x26444c409381a2 0x2544924099816e 0x196c3788c6d0d5a 0x204c42a837b04d6) (w 0x2bfc4fa809b035e 0x2a42ca8b4b0fba 0x24bc44185ab1db2 0x104c00680991246)) (q (w 0x24c14a80010202 0x23f2049c0d10192 0x11bc03380930a36 0x3ca01bc037001a) (w 0xf32033c91f0a8e 0xdc19b8293060e 0x1c742f04037801a 0x6ec3f089f502d6))) (q (q (w 0x4040498b4b0a56 0x23f42d58413053a 0xdc49189271252 0x342378001000a) (w 0x24e28d800c806f 0x2f2404ace471575 0x248c49789310d76 0x10ec03380370126)) (q (w 0x2e6a01bc009001a 0x16ac4ee81031b6a 0x2a60328c7a8133 0x224a01bc00d006e) (w 0x144c7816b016e 0xdec1e540bb801a 0x210465940c5969a 0x404364809900ba)))) (q (q (q (w 0x31c05b888e818f 0x2ec6fa80c501a2 0xa4c23788650002 0x11bc18c800d060e) (w 0x215402a40b7801a 0x2bfc39287670efa 0x3b6404c87e10fb2 0x16ac2098ef90202)) (q (w 0x248c493892911fa 0x43578005016e 0x156006846f10ca 0xc00c8bcf03b5) (w 0x15c0c184df052a 0x5cc08f82c310c6 0x17404c87250ece 0x120447e8e45053a))) (q (q (w 0x246448f89270036 0x247450a83dd1246 0x4002805500ca 0x218a001c037001a) (w 0x1cac0b9811f0bd2 0x24c44948b9f0776 0x135c62440198202 0x1c21b866b00ab)) (q (w 0x16dc007806d1faa 0x14004817310c6 0x24c421d8b9f001a 0x5ac44180190192) (w 0x24c49188fd0002 0x2421d846f00ce 0x2a40018037001a 0xb1459d4003801a)))))) (q (q (q (q (q (w 0xc04980011246 0x135c2614003801a 0x1c04d806d0cde 0xfbc1c886f90b6e) (w 0x168c4cb8595052a 0x14ac01f888f10de 0x10ec209816902e2 0x144c781010012)) (q (w 0x1df442b84451322 0x4698877b15fe 0x257200cc00d0006 0x25b400c8037955a) (w 0x1df457f8857088a 0xc0068d310ef6 0x403c00140198002 0x223c35d809480bb))) (q (q (w 0x5a402e8175132e 0x5d4001405d8006 0x410400c805c80cf 0x17600680090876) (w 0x340018aad05d9 0x391c13086f88127 0x24c0fe4095a0be 0x16da02ec00300ba)) (q (w 0x12c43958b9f203a 0x404205876f073e 0x1c33587ae8127 0x12c45cf8295001e) (w 0x3240688067111e 0xc000900f0126 0x64001805d03fa 0x342378003107a)))) (q (q (q (w 0x5a401f804c801f 0x13fc484804f1322 0xc2158df9003a 0x3c00680050002) (w 0x29b2001c00d08de 0x3e1ea89270bc6 0x23f46ad85e31101 0x3e0b5800f05d6)) (q (w 0x53c04182971665 0x249c48680ab10e6 0x157c0b985ab10ca 0x140008009001e) (w 0x1a0200cc003001a 0x340426285cb164a 0x1f643ee89e70f6e 0x1362e586d6807f))) (q (q (w 0x1c743db884b1a02 0x83202ec2c10eda 0xd943858cb10ece 0x17419f834d014a) (w 0x14ac348811700bb 0xfc26889c31946 0x243c68d865b0cbe 0xbac20989b311fa)) (q (w 0x157c35780190c46 0x140048173001e 0x16ac4328003001a 0x6c492400f8002) (w 0x40416282b1123e 0x19448e892711fa 0x40068005001e 0xbac484400f8006))))) (q (q (q (q (w 0x14007898e8033 0x13243f24067801a 0x28d43db89ff1a02 0x19a041c7d90fba) (w 0x3c00080030032 0x24e032892280cf 0x3e006800f00ce 0xecc0ee86a50019)) (q (w 0x3e001800f00cf 0x1c04d808d1289 0x2fb41d08a3117de 0x5cc43982971952) (w 0x249c4d7816b1126 0x296007800d000a 0x1c745a98aff08c9 0x2ae3118817102a))) (q (q (w 0x2de0038c411655 0x2fba05dc1f91101 0x22b404684dd1b52 0x5cc0b588611102) (w 0x32345f68a31000e 0x29417588fd122e 0x3e00780030002 0x640068005131e)) (q (w 0x19c0018001001e 0x774352400f8006 0xc006800f00ca 0x660068b7b001f) (w 0x140078b7b124d 0x263c0ba8067801a 0xeba052c00d000a 0x191c2ca895306e6)))) (q (q (q (w 0x640018bcb018b 0x203c08b8794818f 0x333c32d8a111c0a 0x5cc43180cf8506) (w 0x5942ca81af0df2 0x31c4928bcb0ba2 0x188c035800f0032 0x400185ab0826)) (q (w 0xcc02640c7814a 0x279c3db826d1a02 0x1f843ec87dd007e 0x6bc70340338a56) (w 0x1a3c34882fb15c6 0x197c02e404d8536 0x26cc08b80ff01f6 0x16ac20986af0c46))) (q (q (w 0xe8c662803e80bb 0x174348804d15c6 0x196c16e803301ee 0x104c35786231366) (w 0x1c7400a40338b56 0x62c2e881650952 0x218a00ac0cb0fc2 0x24a449781730066)) (q (w 0x3c06380191232 0xce05280010006 0xce01980191245 0xfe00180c5111d) (w 0x19bc00f84dd000d 0x26c2108ccf1fee 0x165437c82130506 0x6bc44784b10722)))))))) (q (q (q (q (q (q (q (w 0x3c000898d02ca 0x5a401f800300d6 0x165406786f8809b 0x17440b4888f0962) (w 0x168c4c68165035e 0x3c0b4803f009a 0x5d403584130c46 0x400180a50066)) (q (w 0x1f6c11d8d00807f 0x16c403b88470f6a 0x13620986230b5e 0x272c22a837f0a59) (w 0x21546e287d30aa2 0x2bfc3ce874d13ce 0x278429587e10fb2 0x1abc1a284130c46))) (q (q (w 0x1dc3488aa480bb 0x26e1a28f391386 0x215422a85511089 0x1e743a6871d05de) (w 0xd143f087d915fe 0xb0451d8d9c818b 0x270c04d86910cba 0x1ac07f8117018a)) (q (w 0x5a41a281750c46 0x17406a80148137 0x13404d807b0a56 0xd14357816902e2) (w 0x1ac27f803f132e 0xcc0ba84130c46 0x26440008003014a 0x560198175127e)))) (q (q (q (w 0x540328aad1239 0x32019c175001a 0x560198015006e 0x1f9a019c01b12b9) (w 0x101c637403f94a2 0x104c01f8019123e 0x3c000800d00ce 0x2400a843b0a8e)) (q (w 0x1c243e4403f82ea 0x1214267833f069a 0x5cc32f865d02fa 0x10cc3578b87146e) (w 0x10ac27280d90af2 0x241ee8927123e 0x16ac00a86ed000a 0x3401f80650002))) (q (q (w 0x20c0bc403f82ea 0x188c61780791386 0xf9c38587370826 0x27cc07d84e50542) (w 0x24a2026c0d9176a 0xf3c026405d96f6 0x28f406c8bb500ba 0x3c001800d00ce)) (q (w 0x401f83591b62 0x3404980150012 0xfc4b6404d807e 0x240174079802a) (w 0x1ee21d8015001a 0x540068005009d 0x1ec00ac04d003a 0x3144e1404f8002))))) (q (q (q (q (w 0x188c272842b185e 0xa8407d8991079e 0x36402789f3176a 0x4035807b09ca) (w 0x13e026803f0006 0x56000801500f1 0x16c432e8419013d 0x87c425848680f7)) (q (w 0x3fdc16384210e3a 0x461a280110312 0x1c4c00b81850c85 0x11ac2728adb1e8e) (w 0x15cc2c0875b1036 0x10ac06c834516c6 0x149479e8d9c802f 0x277450080390e92))) (q (q (w 0xb1c2d187670eda 0x5c02f81890022 0x5c41a4888f10de 0x16043ad881b04ba) (w 0x15cc27286af00f6 0x10ac06c834516c6 0x13c01f800f12ba 0x1e402680150006)) (q (w 0xfc4c8893f0002 0x24bc04a88828023 0x440b580191262 0x5e5648006802b) (w 0xf7c17d8af317f5 0x24940b28351035e 0x13740468da9002e 0xeb471e80070522)))) (q (q (q (w 0x24c443188830276 0x5cc02880f70032 0xc0358011001e 0xa4405a40178002) (w 0x220c49283ad1c7a 0xbca00ccb7b1262 0xb741828c8d1ac6 0x1bf457681808073)) (q (w 0x2ac636865b0cc6 0x38f4003847f1e1a 0xe4498813b075a 0x6e457b870b1046) (w 0x640b281af0366 0x5c06480d50196 0x28f4035801102d6 0x19c311800d001e))) (q (q (w 0x69200bc0010006 0x25c00584dd0ed2 0xeb471e8317000e 0x218c07380e10276) (w 0x644988883124a 0x3c001800d16f6 0x29a45c040398022 0x1d1c07d8a7313aa)) (q (w 0x6cc3af8bf31672 0x5cc01c818b02ca 0xc033862300d6 0x2e040b240398002) (w 0x32406a80cb0032 0xd3c19f834d0072 0x1ac0088015002e 0x19c006800f147a)))))) (q (q (q (q (q (w 0x3402e80010006 0x2dec48c4015801e 0x22200bc00d001e 0x340078017002a) (w 0x410a00ac00d0152 0x5e27f800d0012 0x1d422d4019802a 0xfd41478439034a)) (q (w 0x1c111825b1fd6 0x241d68e3d0276 0x340078003000a 0x3d04710403989be) (w 0x249431085d11dfa 0x137c6d080390cb6 0x201c0b982cb10c6 0x1f2c3e8871d151a))) (q (q (w 0x5ac17888830faa 0x5406c842b0006 0x24c448e891907ba 0x6403289270022) (w 0x248c000800d000a 0x56006801900ca 0x1c7479f8d371e4d 0x5d400a40198e9a)) (q (w 0x3dc6a38816807f 0x168c32d8e050c12 0x2c37f86fd0306 0x1c34a869d0b9e) (w 0xeb409d8e3d016e 0x444cc8623131a 0x3c03580a50826 0x25b401f80010006)))) (q (q (q (w 0x1eec644400b807e 0x354193801915e6 0x59431183b30192 0x66209885b00d6) (w 0x128469b863b017d 0xd541ef83e904e2 0x234148801906a2 0x5c4437888f09ba)) (q (w 0x1c6d28997068a 0x62c1d6813b1c7a 0xbc4cc885b02ca 0x5a421d800f0012) (w 0x29431184130016 0x4400a806b007e 0x24fc00680010006 0x444cc4009807e))) (q (q (w 0x400a842b1bf2 0x2600b80088017 0x802008caad12d1 0x19241188695022a) (w 0xe41118feb17b6 0x136400a83b30006 0x4ec1d68e3d000e 0x2401b4017801e)) (q (w 0xfc4b6803f001a 0x2572005c00b0033 0x42158df90012 0x1282004c019002a) (w 0x167411881a50052 0x5c1118feb07ea 0x24fc12e898d0c92 0x2426c898f1322))))) (q (q (q (q (w 0xeb409d8e3d000e 0x13fc0078003000a 0x37e41a280d9003a 0x6400a80010856) (w 0x10b2000c00d0016 0x16442b040038b7e 0x30d465383168013 0x1a005c4df052e)) (q (w 0x181c7b6400d9fd6 0x1c1c10c8006801f 0x71403685a8802b 0x26f200bc00104fa) (w 0x3ac2014019967e 0xde59f8948803b 0x19bc34083a707b5 0xcc4194819f043a))) (q (q (w 0x295c0048695095e 0xb2452a8d550aae 0x46a984f10c8e 0x2dba004c0370032) (w 0x401b8009010a 0x191c16480228013 0x6c4a4854b0036 0x7aa00cc009137a)) (q (w 0xde00c80238002 0x157a01cc5130085 0x1400d89670182 0xdc00480190982) (w 0xe7c83240098002 0x43528309010a 0x52004c0090032 0x10a200ac00100c6)))) (q (q (q (w 0x68c38f401993c6 0x38c0b740378002 0x70413f403f826a 0x400e404d8002) (w 0xfe000803e803b 0x8b41038abf03fd 0x6740e0803f0526 0x13e70a892d0002)) (q (w 0x1da400f8cbd0145 0x5464f809d09ae 0x5cc43a82970432 0x225c031899501d2) (w 0x5ac70a892d0002 0x186a00fc995130e 0x14603e8047085e 0x21d414b84d70159))) (q (q (w 0x1764a5892d02e6 0xfc1ab82591495 0xa641ca83d9096e 0x1ee468c8f8303aa) (w 0xdc028805d137e 0xb7400483970cce 0x13c17589ab0baa 0xff43ef800712ca)) (q (w 0x6c00f85210a96 0x15d44ca800101d2 0x8b402383168013 0x1cd200fc20703fe) (w 0xa4c00f40378002 0x7e000819d007e 0x4004821b1225 0x11c01b892c808f))))))) (q (q (q (q (q (q (w 0xa42004c0091226 0x13c4034829f01b6 0x5d40b4888f0002 0x760048541003a) (w 0x11e000823d0011 0x2200ec01d0081 0x2cc4be4041967e 0x240208921010a)) (q (w 0x248a00ec001003a 0x8ba020c0010ab2 0xc5c1cf84b1002e 0x9c116819d007e) (w 0x14a200bc0010012 0x411781df04fa 0x67400b8370809f 0x40048027008e))) (q (q (w 0xbac0ba8032802f 0x1467d801d002e 0x2f2200bc83d0012 0x11c18b8371009e) (w 0x9c00f803f045a 0x40048017033a 0x5cc16888728067 0xec1758927010a)) (q (w 0x24002801b0066 0xce000801d002e 0x24013801f1245 0xbac4c7401f8002) (w 0x1400d803b003e 0x5c00e80330012 0x760b580ba8037 0x6c00488fd010a)))) (q (q (q (w 0x6c4848001002e 0x6e000821b002f 0xb5c18b8fcd05a5 0x6c0b5888315d6) (w 0x6440e3836f16f6 0x6e0008009002e 0x4bc11480391f99 0x71c1b783351fee)) (q (w 0x6c00b80090322 0x1a740df40098002 0xc5a00bc00106c6 0x40318311047e) (w 0x279c59282aa8037 0x138200fc001146a 0x12f43ba40338002 0x6c0388c728073))) (q (q (w 0x7040d88265040e 0x67400480630526 0x26f200dcfc90002 0x25dc2b6857914aa) (w 0x3e4436b403f8012 0x80c7e540478da6 0x2041ba83890636 0x1abc3768101029e)) (q (w 0x188c110404f8002 0x198474d81b711d6 0x21043a68a011396 0x207c41480471096) (w 0x14603586af0f02 0x166471a824d00f9 0x132c028854f015a 0x242ec85cd098a))))) (q (q (q (q (w 0x2ad2028c00111ce 0x2f43dd8691022e 0xf840358ce30d72 0x379c0188b0480bf) (w 0x188c02f40319bd2 0x217c01889ab036e 0x1b4c36b863b0c82 0x1abc00489771362)) (q (w 0x42144d540318002 0x45c311840d05ce 0x14247a184410d22 0x1df452087b50a02) (w 0xf84018884b108e 0xc6035800912ee 0xa0202fcff918b9 0xc5c62f82e70346))) (q (q (w 0x17c01a80fd036a 0x211c3be872d1482 0x11ac40f80471096 0x169c2e480311b02) (w 0xa5c0108c9f00a2 0x1ac473817310ea 0xa7c03989650a9a 0x1764357804f130e)) (q (w 0xfc00d81311362 0x25dc4de892d00c6 0x26fa010c0010012 0x24b403180211542) (w 0x264c4d540218002 0x196c298835f1bae 0x217c5488c5b1a3e 0x1b4c36b863b0456)))) (q (q (q (w 0x4c44d885d90d5e 0x26f44968063007e 0x1fe43be800912ee 0x1fbc50087f113ce) (w 0x244c00d81750042 0x2a8200dc00110ca 0x6c4df800100c6 0x4a00dc175125a)) (q (w 0x241978ec90a9a 0x24b400d800100c6 0x15a2009c3f102ea 0x2f6c1b1891114ca) (w 0x192c5d9401b8002 0x48c17282b3033e 0x40ef816c8043 0x39401282668063))) (q (q (w 0x145c2948207062e 0x40ce829f0062 0x5d4832892e804b 0xfe00980011b7e) (w 0x3e22023c00916b5 0x2cdc1c4884119be 0x1abc2d5814f0132 0x3f3a028c0010202)) (q (w 0x402184510f46 0x4cc34a8daa80bf 0x17c00dc0010036 0x4c402889310d46) (w 0x33bc49084e51796 0x5d44938023036e 0x19400280470af2 0x10ec0328b2d0876)))))) (q (q (q (q (q (w 0x36fa023c03f0026 0x945e5405f8002 0x17c01386a90a8e 0x19e00080090026) (w 0x23ac05c82270f09 0x1d1c4078851063a 0x1ac19b801f0eea 0x43578623036e)) (q (w 0x290402c8c5c80db 0x1b5c0a388470e5a 0x1d1c01a832480b3 0x60c0d188eb062e) (w 0x4357805900da 0x7bc15188a480b3 0x1df43a682e711d6 0x1b5c10e884b048a))) (q (q (w 0x6dc035806d07f2 0x1b600086af0c46 0x1b5c67188211f21 0x279c5a98ff90da6) (w 0xc5c3a3874b006a 0x1b40c181a311d6 0x1640648117002e 0x220c058829f02e6)) (q (w 0x24a42ec816b0d5e 0x2448f86c9080e 0x417589210c46 0x16cc0108862802f) (w 0x449881731796 0x19c1758921002e 0x21940ba803b124e 0x11c02f803f000a)))) (q (q (q (w 0x4c02f8b2d0026 0x5e21584c08027 0x860378075062d 0x5ba01ac00102a5) (w 0x40c3403f8002 0x1660008084808f 0x65a033c0010911 0x40d8406d8002)) (q (w 0x1d600081bc80df 0x38a03cc00101d1 0x4075407d8002 0x20e00081c68103) (w 0x67a042c00103a5 0x410840898002 0x25600082288127 0x8da04cc001045d))) (q (q (w 0x4692409b8002 0x28e00080c0813f 0x902052c0010471 0x413a40a98002) (w 0x2b6000829e8157 0xa9a058c0010549 0x415440b38002 0x2de00080f4816b)) (q (w 0xaca05cc0010f41 0x416640bb8002 0x3060008588817f 0xb4a062c001059d) (w 0x416a40c78002 0x24600080908197 0xb92067c00105c1 0x418040d18002))))) (q (q (q (q (w 0x356000830881a7 0xc2a06cc00120c9 0x409940db8002 0x386000831081bb) (w 0xd6a071c0010629 0x41ae40e78002 0x3ae000836281d3 0xe4a076c00104c5)) (q (w 0x417e40f18002 0x3d6000886881e7 0x37a034c00100d1 0x40c840df8002) (w 0x3ee00082d081f3 0xe92031c00100c5 0x407240fd8002 0x3fe00083f881cb))) (q (q (w 0x9a021c0010085 0x40e040278002 0x416000819a8207 0x86a083c0010285) (w 0x40ab41098002 0x436000851c8217 0x462088c0010ab5 0x40ca41158002)) (q (w 0x660db80188003 0x1a4415181150b05 0xe7a08bc2e305d2 0x24677884f0126) (w 0xe7a08cc05f1246 0x17c4918027004a 0x9bc1dc40258026 0xf1442b879d0efa)))) (q (q (q (w 0x19743c0846b03e6 0x15cc1c181b70cbe 0x184c08b411b8b02 0x1e5c42087450f96) (w 0xcdc0c1801e822f 0x279c3a486d711d6 0x167a00fc7750ef2 0x279c6eb879b0c26)) (q (w 0xb208fc7470e92 0x1a6c08f88eb022a 0x642d1840d0a7a 0x1a4415180f7176e) (w 0x7c55982e9022e 0x123432f865d0236 0x25b443285d90c46 0x6dc29089910012))) (q (q (w 0xe0c002898f004a 0x248c08c89970d5e 0x17c4009899500be 0x3aa00cc013132a) (w 0x7e09185c11f42 0x1d34121826d1721 0x182c4478817006a 0x196c01585cf02d2)) (q (w 0x224325804301d6 0x25743118123003e 0x6dc00c899919de 0x2402f8923004a) (w 0x4c4ca8005131e 0x28d46eb814a8033 0x1ec20d877515c2 0xe0c35788ab05d2))))))))) (q (q (q (q (q (q (q (w 0xbac0db84e50202 0x28c4044800c803f 0x361bd801b1c7a 0x3fe44e684631915) (w 0x28d457f80d7019a 0x1dec57084190836 0x3417487730eea 0xbac4ae801f1332)) (q (w 0x5a44478023036e 0x263c4c888650bb2 0x4c4b68101000a 0x17c491400d8012) (w 0x6400b897d001a 0x4c004896d132a 0x3607283168013 0x87200ccd9501b9))) (q (q (w 0x18c023401b81fe 0x4c0048908803f 0x1a2c6bd8f548013 0x42400440139022) (w 0xae1bc81d6804b 0x2401b80251259 0xc5a004c0090146 0xc5a012c0e70122)) (q (w 0x2c2016c07d0102 0x280c5654035866e 0x336c0c6869109d2 0x28d44f384430a02) (w 0xf941c18e5910a2 0x40c27940438d5e 0x42c10e8071038a 0xc5c03c8047010a)))) (q (q (q (w 0x18c070804d020a 0x1e400f40718206 0x3606f800c803f 0x26541f8810300fd) (w 0x244a489950182 0x1fe0048d7480fb 0x2e5a040c02300f9 0x4440894035806a)) (q (w 0x103426d82e8810b 0x6dc29b853501ee 0x21c227805a8113 0x20202dc00d062e) (w 0x2c600480918182 0x1df42d188571491 0xe0c0db82e90112 0x3e402980848113))) (q (q (w 0x3dc04489090106 0xa444cb8e4b0d5e 0x13c42a080690156 0x263c4c686210ba2) (w 0x20403e80050162 0x342400d40538012 0x2f3c2308c43001a 0x150c26f8021084e)) (q (w 0x18ec01c401b815a 0x331414d867d1566 0x1a0a01cc0ff00da 0x43c04b84c50db6) (w 0xe4064800d017a 0x2da201cc0f90dda 0x1a63578ab10d22 0x168c03483370071))))) (q (q (q (q (w 0x22dc6b881830086 0x6c4ae806b07ca 0x4c32d811b0962 0x18844c8893f0d5e) (w 0xe0c4c6805312da 0x3e448481b71246 0x1f400280b1131e 0x3201cc0090102)) (q (w 0x24c74380bf0006 0x12c432d80548007 0xe0c4c686210026 0x34aa021c009036e) (w 0x27402d810f0db6 0xe3c00184b109ae 0xf9445b8183015a 0x2d44ae800700d6))) (q (q (w 0x265c0498cef01a6 0x1bb407c89090072 0x25b403e8005131e 0x2c4491898d00a6) (w 0x2e4201cc0090102 0x1a401a83b70e8e 0x46c00d895d07ca 0x264449f80130962)) (q (w 0x14c4b6898d0c42 0x2c44c781b70706 0x24040807d000a 0x3314695800c8027) (w 0xc4001806f0962 0x1ac1f288b70306 0x34c05a895d000e 0x4c4cb809319de)))) (q (q (q (w 0x25b403e8005131e 0x204058898d00a6 0x42448440038012 0x248c01c80030027) (w 0x2c4491839f0162 0xc02c81f88007 0x3ec437401b80fa 0x16400d888f02ce)) (q (w 0xe03e80b10006 0x24001809112f9 0x6e00489a08007 0x3f22018c3a90189) (w 0x9c32b40358046 0x231c16f8050804f 0x273409887d90f7e 0x101c2e88bcb09ca))) (q (q (w 0x252c03f8927123e 0x1b2400185ab0202 0x2a40d440398d5e 0x3e40188a2c80a3) (w 0x5ac47e88830106 0x249c556891d05d6 0xc2d58175124a 0x247e48005006a)) (q (w 0x6a40148da88063 0x26c02380a90132 0x11e00480f90106 0x840638c431f99) (w 0x137c02380df001a 0x23f45e5817310c6 0x24bc6f2803b0072 0x36448f8407124e)))))) (q (q (q (q (q (w 0x140188175124a 0xc2d580351f92 0x1844de40318012 0x1a7c5bc40358062) (w 0x1c400f81050a96 0x5ac44b804d00f2 0xc408180030a42 0x41c039401f8012)) (q (w 0x21c0d4403980c6 0x27469680ed14be 0x5cc43a82970016 0x1c1c6b580390522) (w 0x5ac44b807900c6 0x4e422f400b8012 0x16c08e80450a3e 0x274696805d09ae))) (q (q (w 0x21d414b80150432 0x2c2a580b702e6 0x225c03180790e0e 0x404463837b02d6) (w 0xc01885ab0a42 0x2e004801f006a 0x2c48980f507e1 0x10ac4bb400b8062)) (q (w 0x13a00ac00b0006 0x7e4bb816b0af2 0x244c0338b1907e1 0xc0058015003e) (w 0x29b2005c0310766 0x1428d82eb03f2 0xc4005806500b2 0x16400e40158006)))) (q (q (q (w 0xc40058015006e 0x265c06a839e8017 0x144407940158016 0xbac48480db14a2) (w 0x5449180650a36 0x2654002898f132e 0xba200ac00b0006 0x278c50089b7001e)) (q (w 0x3e1c180030202 0x187c4c2852f19cd 0x5a4013807712ba 0x174427f8991127e) (w 0x27dc2d785b1131a 0x3c40088410006 0x2c4918005131e 0x7600480150d5e))) (q (q (w 0x1034021810d073d 0x18844ae8c090a8a 0x27dc2d1801d05d6 0xc4918015131a) (w 0x240058005131e 0x2c49189950026 0x5600589948027 0x263c00182eb0a35)) (q (w 0x54032800b000a 0xdc48440158026 0x4e0058013002a 0x24fc8118f671cad) (w 0xc272842b1322 0x2c4c6801312da 0x394c74e40158012 0x25b421586af09ca))))) (q (q (q (q (w 0xc00581010026 0xe140dd85ec803b 0x184c00e82a3002a 0x1ec3cb88410f96) (w 0x248c00789f70706 0x263c2e880ef00ca 0x13940808995000a 0x25b421586af131a)) (q (w 0x24001800b0026 0x24240848922801f 0x3ba00ac00b001e 0x263c00a80650096) (w 0x3c4848995000a 0x4c4b6898d0006 0xfa001c0090016 0x92005c00900a2))) (q (q (w 0x1406382f30056 0x3852007c0f90106 0xc4df40138046 0x24b408180ca802b) (w 0x4e01180150026 0x760318079014d 0x7e26f80210065 0x460018011137d)) (q (w 0x76496801d07e1 0x460ba8011155a 0x460088aad1329 0x8649680670195) (w 0x3440198ea70b69 0x4411a89648047 0x38ac014814c8023 0x31400580950756)))) (q (q (q (w 0x3e404180cf00f2 0x194668400b8026 0x26fa008c01112ee 0x3040578025800a) (w 0xc48b89990876 0x1772013c0090026 0xfc04f802d039e 0x42449880670166)) (q (w 0x440bb80270106 0xbac01e40278006 0x24244ca8005131e 0xa6009801102ea) (w 0xa2015c0a301c5 0xbac49340298212 0x1402f801311fa 0x125a00ec0b1003a))) (q (q (w 0x1044c7854105d6 0x74484899509ea 0x4c01480270022 0xeb402f800e803b) (w 0xac010800b0026 0x2e0138029003a 0x2400982eb0181 0x7629080c0801f)) (q (w 0x2c4bb896d005e 0x4c00480110876 0x245c00789ae8017 0x2a007c0031332) (w 0x1274083401189fe 0x36a404c402180ea 0x8600f808d0042 0x2664004801d0025))))))) (q (q (q (q (w 0x3044ae40278006 0x22da014c0090026 0x1c02b86511b0e 0x3440458d2d0046) (w 0x43c00640078026 0x12400380010142 0x12c409180bb01a2 0x24241f28169111e)) (q (w 0x14060898d131e 0x2c2908cef0052 0x62e080090026 0x404180f91b19) (w 0x248a000c0271292 0x4c0048001003a 0x1e001900e8003 0x21bc0458075003d))) (q (q (w 0x5d40b880190176 0x1364010400d800e 0x340b88fdf10de 0x1e00381751622) (w 0x1c4a480012081 0x3f5407e40078022 0x218c26f801f0042 0x248c4988bcb02e6)) (q (w 0x1b240618483123a 0x144938925002e 0x1c00089211292 0xc00480130016) (w 0x764224809e8003 0x30d41d088ad052e 0x17fc16e817310ea 0x421d8065137e)))) (q (q (q (w 0x1944ca80030026 0x26fa002c0010876 0x4001843b00ca 0x1c04789aa800f) (w 0x421d8065000a 0x25a4012800e800b 0xe001800505ba 0x1ae403184cd0dc1)) (q (w 0x10ac27288970af2 0xf94312806b02d6 0x6c4b2899500fa 0x2c0008003000a) (w 0xe000805f0026 0x30541cd80e901e1 0x5448980670106 0x403180030002))) (q (w 0x277470780b8800b 0x3dc03e850f0f96 0x1444b8913014a 0xc000800b002a) (w 0xc02f80008007 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h44 h58 h59 h64 h79 h81 h112 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u116 116),Z1757,Z2598⟩,⟨⟨(R Z193 u76 76),Z3945,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u120 Z1217 120),(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4052,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1424,(R (R Z2138 u44 44) u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1558,Z2346,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z1797,Z2651⟩,⟨⟨(R u79 Z346 79),Z3985,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1245 57),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4069,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1470,Z2170,Z3372⟩,⟨⟨Z928,(R Z4145 u60 60),Z928,Z928⟩,(R u79 Z1589 79),(R Z2381 u112 112),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R Z1840 u44 44),Z2773⟩,⟨⟨(R u65 Z447 65),Z4018,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨⟨(R Z719 u80 80),(R Z4086 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1511,Z2252,Z3501⟩,⟨⟨Z962,Z4167,Z962,Z962⟩,Z1643,(R u79 Z2427 79),Z3665⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3902,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1167 85),(R Z1870 u116 116),(R Z2829 u56 56)⟩,⟨⟨Z492,Z4035,Z492,Z492⟩,Z1358,(R Z2059 u112 112),Z3204⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4107,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1537,(R u101 Z2311 101),Z3546⟩,⟨Z993,Z1723,Z2554,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1045 21),Z1762,(R Z2615 u59 59)⟩,⟨⟨Z286,Z3949,Z286,Z286⟩,(R u120 Z1221 120),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z551 79),(R Z4056 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1431,(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨⟨Z897,Z4131,Z897,Z897⟩,Z1571,Z2353,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z1801,Z2700⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,(R u121 Z1268 121),(R u37 Z1969 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z648 79),Z4073,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1482 85),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨⟨(R Z932 u81 81),Z4149,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u79 Z1596 79),Z2387,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),Z1845,(R u120 Z2791 120)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1315,Z2018,Z3158⟩,⟨⟨(R Z723 u80 80),Z4090,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1516,(R (R Z2272 u76 76) u112 112),Z3512⟩,⟨Z970,(R (R Z1656 u80 80) u128 128),(R u16 Z2444 16),Z3689⟩⟩,⟨⟨⟨Z160,Z3906,Z160,Z160⟩,(R u85 Z1171 85),(R u37 Z1880 37),(R u120 Z2839 120)⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4113,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,Z1541,(R u101 Z2322 101),Z3564⟩,⟨(R Z1011 u28 28),Z1728,(R Z2563 u58 58),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R u21 (R Z1059 u5 5) 21),Z1771,Z2636⟩,⟨⟨Z293,Z3953,Z293,Z293⟩,Z1225,(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z557 79),Z4060,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1441 u76 76),Z2156,Z3327⟩,⟨⟨Z903,(R Z4135 u112 112),Z903,Z903⟩,Z1580,Z2372,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z406,Z4001,Z406,Z406⟩,(R u121 Z1280 121),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,(R u85 Z1490 85),Z2205,Z3445⟩,⟨⟨Z941,(R Z4156 u60 60),Z941,Z941⟩,Z1601,Z2399,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),Z1855,(R u120 Z2795 120)⟩,⟨⟨(R u12 Z471 12),Z4026,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1331,(R Z2035 u56 56),Z3178⟩,⟨⟨(R u79 Z765 79),Z4099,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1521,(R u37 Z2278 37),Z3519⟩,⟨Z980,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3712⟩⟩,⟨⟨⟨Z177,Z3910,Z177,Z177⟩,Z1193,(R u101 Z1891 101),Z2849⟩,⟨⟨(R Z508 u76 76),Z4043,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1375,(R u121 Z2093 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4117,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1545,Z2332,Z3570⟩,⟨(R Z1015 u28 28),Z1735,Z2577,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z1782,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,Z1229,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z567 12),Z4065,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1446 u76 76),(R Z2166 u122 122),Z3335⟩,⟨⟨Z922,(R Z4140 u112 112),Z922,Z922⟩,(R u79 Z1585 79),(R Z2376 u112 112),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z440 65),(R Z4011 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1294,(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨⟨Z706,Z4082,Z706,Z706⟩,Z1501,(R Z2220 u123 123),Z3488⟩,⟨⟨Z946,Z4160,Z946,Z946⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2421 79),Z3658⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3896,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1156 85),Z1866,Z2804⟩,⟨⟨(R u12 Z475 12),(R Z4031 u60 60),(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1339 u122 122),(R u120 Z2049 120),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z770 79),Z4103,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1530,(R u37 Z2291 37),Z3525⟩,⟨(R Z986 u81 81),(R u101 (R u65 Z1698 65) 101),Z2541,Z3718⟩⟩,⟨⟨⟨Z186,Z3917,Z186,Z186⟩,(R Z1206 u56 56),(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨(R u12 Z515 12),Z4048,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1392 u123 123),(R u121 Z2106 121),(R Z3237 u59 59)⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z4122,(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,Z1550,Z2341,Z3577⟩,⟨Z1026,Z1753,(R (R Z2591 u116 116) u122 122),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u116 116),Z1758,Z2600⟩,⟨⟨(R Z269 u5 5),Z3946,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u120 Z1218 120),(R u37 Z1907 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z528,Z4053,Z528,Z528⟩,Z1425,(R (R Z2140 u44 44) u58 58),(R Z3263 u123 123)⟩,⟨⟨Z883,Z4127,Z883,Z883⟩,Z1560,Z2347,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z1798,Z2657⟩,⟨⟨(R Z349 u69 69),Z3987,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z1958,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4070 u112 112),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2188,Z3375⟩,⟨⟨Z929,Z4146,Z929,Z929⟩,(R u79 Z1591 79),Z2382,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R Z1842 u44 44),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1312 u28 28) u58 58),Z2009,(R u121 Z3144 121)⟩,⟨⟨(R Z720 u80 80),Z4087,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1512,Z2257,Z3505⟩,⟨Z967,(R Z1653 u80 80),(R u79 Z2428 79),Z3666⟩⟩,⟨⟨⟨Z157,Z3903,Z157,Z157⟩,(R u85 Z1168 85),(R u37 Z1873 37),(R Z2830 u56 56)⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R (R Z1363 u28 28) u59 59),Z2064,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4108,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1538,(R u101 Z2316 101),Z3547⟩,⟨Z995,Z1724,Z2557,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1048 21),Z1763,(R Z2616 u59 59)⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,Z1222,(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1433,Z2144,Z3321⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,(R Z1574 u15 15),Z2361,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z403 u80 80),Z3995,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1271 121),(R u37 Z1970 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z651,Z4074,Z651,Z651⟩,(R u85 Z1484 85),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨⟨(R Z933 u81 81),(R Z4151 u60 60),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1597,Z2388,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),Z1846,(R u120 Z2792 120)⟩,⟨⟨(R u12 Z462 12),Z4023,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1316,Z2022,Z3166⟩,⟨⟨(R u79 Z761 79),Z4092,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1517,(R (R Z2274 u76 76) u112 112),Z3514⟩,⟨Z971,(R (R Z1657 u80 80) u128 128),(R u16 Z2450 16),Z3707⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3907,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1180,(R u37 (R Z1888 u5 5) 37),(R u120 Z2840 120)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,(R Z1367 u59 59),(R u57 Z2076 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4114,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,Z1542,Z2325,Z3566⟩,⟨Z1012,Z1729,(R Z2565 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),Z1773,Z2639⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1226 120),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z558,(R Z4062 u60 60),Z558,Z558⟩,(R Z1443 u76 76),Z2158,Z3328⟩,⟨⟨Z906,(R Z4136 u112 112),Z906,Z906⟩,(R u79 Z1582 79),Z2373,Z3612⟩⟩,⟨⟨⟨Z87,Z3839,Z87,Z87⟩,(R u85 Z1104 85),Z1813,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1282 u81 81),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨(R u16 Z683 16),Z4079,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u85 Z1493 85),Z2211,Z3456⟩,⟨⟨Z943,(R Z4157 u60 60),Z943,Z943⟩,Z1606,(R Z2404 u15 15),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),Z1859,Z2796⟩,⟨⟨(R u12 Z472 12),Z4027,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1336 u122 122),(R u120 Z2043 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z766 79),Z4100,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1524,(R u37 Z2281 37),Z3521⟩,⟨Z982,(R u37 (R u1 Z1677 1) 37),Z2511,Z3713⟩⟩,⟨⟨⟨Z179,Z3911,Z179,Z179⟩,Z1194,(R u101 Z1892 101),Z2850⟩,⟨⟨(R Z509 u76 76),Z4044,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1389 u123 123),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4118,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,Z1546,Z2335,Z3572⟩,⟨Z1017,Z1749,Z2586,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),Z1785,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u79 Z334 79),Z3960,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1235,(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4066,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R u21 Z1449 21),(R Z2167 u122 122),Z3337⟩,⟨⟨Z923,Z4141,Z923,Z923⟩,Z1586,(R Z2377 u112 112),Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),Z1818,Z2753⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,(R u101 Z1997 101),(R u121 Z3132 121)⟩,⟨⟨Z715,Z4083,Z715,Z715⟩,Z1504,(R Z2221 u123 123),Z3491⟩,⟨⟨Z954,Z4161,Z954,Z954⟩,Z1633,(R u79 Z2424 79),Z3660⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3898,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1157 85),(R Z1867 u116 116),Z2806⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,(R Z1340 u122 122),Z2050,Z3192⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4104,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1532,(R u101 Z2304 101),Z3531⟩,⟨(R Z988 u81 81),(R u101 (R u65 Z1703 65) 101),Z2548,Z3719⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3941,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1213,(R u101 Z1898 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z516 12),Z4049,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1393 u123 123),(R u121 Z2109 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4123,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1553,Z2342,Z3578⟩,⟨Z1029,Z1754,(R Z2592 u122 122),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u116 116),Z1760,Z2607⟩,⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R u37 Z1908 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1427,(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,Z1562,Z2348,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),Z1799,Z2663⟩,⟨⟨(R Z400 u80 80),Z3989,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1251 57),(R u37 Z1959 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4071,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1478 85),(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨⟨(R Z930 u81 81),Z4147,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1592,Z2383,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R Z1843 u44 44),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1313 u58 58),Z2011,(R u121 Z3150 121)⟩,⟨⟨(R Z721 u80 80),Z4088,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1513,Z2263,Z3508⟩,⟨Z968,(R Z1654 u128 128),(R Z2429 u112 112),Z3668⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3904,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1169 85),(R u37 Z1875 37),(R u120 Z2837 120)⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2067 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u79 Z776 79),(R Z4111 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1539,(R u101 Z2317 101),Z3550⟩,⟨Z999,Z1726,Z2560,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),Z1765,(R Z2618 u59 59)⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,(R u120 Z1223 120),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z555 79),Z4058,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1435,Z2145,Z3322⟩,⟨⟨Z899,(R Z4133 u112 112),Z899,Z899⟩,(R Z1577 u15 15),Z2362,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z404 u80 80),Z3997,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1274 121),(R u37 Z1972 37),Z3105⟩,⟨⟨(R u79 Z656 79),(R Z4076 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1487 85),Z2198,Z3439⟩,⟨⟨(R Z934 u81 81),Z4152,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u79 Z1598 79),Z2390,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),Z1849,(R u120 Z2793 120)⟩,⟨⟨(R u12 Z463 12),Z4024,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1325,Z2029,Z3167⟩,⟨⟨(R u79 Z763 79),(R Z4097 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1518,(R (R Z2275 u76 76) u112 112),Z3515⟩,⟨Z972,(R (R Z1658 u80 80) u128 128),(R (R Z2456 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨Z173,Z3908,Z173,Z173⟩,Z1182,(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨⟨(R Z506 u76 76),(R Z4041 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1369,(R u57 Z2080 57),Z3211⟩,⟨⟨(R u16 Z792 16),(R Z4115 u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1543,Z2329,Z3568⟩,⟨(R Z1013 u28 28),Z1732,(R Z2567 u58 58),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),Z1774,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1227 120),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨(R Z562 u76 76),Z4063,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1444 u76 76),Z2161,Z3331⟩,⟨⟨Z908,(R (R Z4138 u60 60) u112 112),Z908,Z908⟩,Z1583,Z2374,Z3613⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,(R u85 Z1105 85),Z1814,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4005,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨⟨Z696,Z4080,Z696,Z696⟩,Z1496,(R Z2217 u123 123),Z3470⟩,⟨⟨Z944,Z4158,Z944,Z944⟩,(R u16 Z1609 16),(R Z2406 u15 15),Z3654⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,(R u21 Z1144 21),Z1862,Z2797⟩,⟨⟨(R u12 Z473 12),Z4028,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1337 u122 122),Z2044,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z767 79),Z4101,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1527,(R u37 Z2285 37),Z3522⟩,⟨(R Z983 u81 81),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3715⟩⟩,⟨⟨⟨Z180,(R Z3915 u60 60),Z180,Z180⟩,Z1199,(R u101 Z1894 101),Z2858⟩,⟨⟨(R Z511 u76 76),Z4045,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1390 u123 123),(R u121 Z2100 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4119,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1547,Z2336,Z3574⟩,⟨Z1018,Z1750,(R (R Z2588 u116 116) u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1788,(R Z2646 u123 123)⟩,⟨⟨(R u79 Z335 79),Z3981,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1239 57),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4067,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R u21 Z1452 21),(R Z2168 u122 122),Z3339⟩,⟨⟨Z924,Z4142,Z924,Z924⟩,(R u79 Z1587 79),(R Z2378 u112 112),Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),Z1822,Z2770⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z717,Z4084,Z717,Z717⟩,Z1506,(R Z2222 u123 123),Z3495⟩,⟨⟨Z956,(R Z4165 u60 60),Z956,Z956⟩,Z1634,Z2425,Z3661⟩⟩,⟨⟨⟨Z151,Z3900,Z151,Z151⟩,(R u85 Z1159 85),(R Z1868 u116 116),Z2823⟩,⟨⟨Z479,Z4033,Z479,Z479⟩,Z1341,(R u120 Z2053 120),Z3193⟩,⟨⟨(R (R u79 Z772 79) u80 80),(R Z4105 u112 112),(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1533,(R u101 Z2307 101),Z3540⟩,⟨Z989,(R u101 (R u65 Z1704 65) 101),Z2551,Z3721⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3943,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1215 120),(R u101 (R Z1904 u69 69) 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u12 Z520 12),Z4050,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1421,Z2112,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4124 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1554,Z2343,Z3579⟩,⟨Z1036,Z1755,(R (R Z2593 u116 116) u122 122),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1041 u116 116),Z1761,Z2613⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,Z1220,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z550 79),Z4055,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1429,(R Z2142 u58 58),Z3318⟩,⟨⟨Z896,(R Z4130 u60 60),Z896,Z896⟩,Z1566,Z2351,Z3599⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),Z1800,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R Z401 u80 80),Z3990,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1265 121),(R u37 Z1961 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u79 Z647 79),Z4072,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1481 85),(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨⟨(R Z931 u81 81),Z4148,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u79 Z1595 79),Z2385,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R Z1844 u44 44),(R u120 Z2790 120)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),Z2016,Z3155⟩,⟨⟨Z722,Z4089,Z722,Z722⟩,Z1515,(R (R Z2271 u76 76) u112 112),Z3509⟩,⟨Z969,(R (R Z1655 u80 80) u128 128),(R u16 Z2439 16),Z3670⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3905,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1170 85),(R u37 Z1879 37),(R u120 Z2838 120)⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2070 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4112,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,Z1540,(R u101 Z2320 101),Z3563⟩,⟨(R Z1010 u28 28),Z1727,(R Z2562 u58 58),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3786,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1057 21),Z1770,Z2633⟩,⟨⟨Z291,(R Z3952 u112 112),Z291,Z291⟩,(R u120 Z1224 120),(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z556 79),Z4059,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1438,Z2154,Z3325⟩,⟨⟨Z901,(R Z4134 u112 112),Z901,Z901⟩,(R Z1579 u15 15),Z2365,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1102,Z1810,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z405 u80 80),(R Z3999 u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1277 121),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z660 79),Z4077,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1488 85),Z2201,Z3443⟩,⟨⟨Z936,Z4153,Z936,Z936⟩,(R u79 Z1599 79),Z2394,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),Z1853,(R u120 Z2794 120)⟩,⟨⟨Z469,(R Z4025 u112 112),Z469,Z469⟩,Z1328,(R Z2034 u56 56),Z3168⟩,⟨⟨(R u79 Z764 79),(R Z4098 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1519,Z2276,Z3517⟩,⟨Z979,(R u37 (R u1 Z1666 1) 37),Z2488,Z3710⟩⟩,⟨⟨⟨Z174,(R Z3909 u112 112),Z174,Z174⟩,Z1187,(R u101 Z1890 101),(R u120 Z2842 120)⟩,⟨⟨(R Z507 u76 76),Z4042,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1372,(R u57 Z2083 57),Z3227⟩,⟨⟨(R u16 Z793 16),Z4116,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1544,Z2330,Z3569⟩,⟨(R Z1014 u28 28),Z1734,Z2574,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),Z1775,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u79 Z331 79),(R Z3958 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1228 120),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4064,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,(R Z1445 u76 76),(R Z2164 u122 122),Z3333⟩,⟨⟨Z920,(R Z4139 u112 112),Z920,Z920⟩,Z1584,Z2375,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3841,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),Z1815,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1293,(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨⟨Z705,Z4081,Z705,Z705⟩,Z1500,(R Z2219 u123 123),Z3471⟩,⟨⟨Z945,Z4159,Z945,Z945⟩,(R u16 Z1620 16),Z2420,Z3656⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1154,(R Z1865 u116 116),Z2799⟩,⟨⟨(R u12 Z474 12),Z4029,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1338 u122 122),(R u120 Z2047 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z769 79),Z4102,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1529,(R u37 Z2287 37),Z3524⟩,⟨(R Z985 u81 81),(R u101 (R u65 Z1692 65) 101),(R Z2537 u81 81),Z3716⟩⟩,⟨⟨⟨Z183,Z3916,Z183,Z183⟩,(R Z1205 u56 56),(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,(R Z1391 u123 123),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u16 Z797 16),(R Z4121 u60 60),(R u16 Z797 16),(R u16 Z797 16)⟩,Z1548,Z2340,Z3575⟩,⟨Z1020,Z1752,(R (R Z2589 u116 116) u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z1796,Z2650⟩,⟨⟨(R u79 Z343 79),Z3983,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1242 57),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4068,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u21 Z1461 21),(R Z2169 u122 122),Z3341⟩,⟨⟨Z927,Z4143,Z927,Z927⟩,Z1588,(R Z2379 u112 112),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R Z1839 u44 44),Z2771⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨⟨(R Z718 u80 80),(R Z4085 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1507,Z2251,Z3500⟩,⟨⟨Z959,(R Z4166 u60 60),Z959,Z959⟩,Z1637,(R u79 Z2426 79),Z3663⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3901,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1166 85),(R Z1869 u116 116),Z2824⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,Z1352,(R u120 Z2056 120),Z3194⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4106,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1536,(R u101 Z2310 101),Z3545⟩,⟨Z992,Z1712,Z2553,Z3722⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3944,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1216,Z1905,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u12 Z521 12),Z4051,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1422,Z2117,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1557,Z2345,Z3589⟩,⟨(R Z1037 u116 116),Z1756,Z2594,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
