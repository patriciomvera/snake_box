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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 117111747322053) (lf 1053968771944571074)) (node (node (lf 9887797121271134814221) (lf 3416479) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26941055115281) (lf 1695949) (lf 139104127393965)) (node (node (lf 954862087049461892) (lf 116559507521576) (lf 954862087049461892) (lf 954862087049461892)) (lf 855785096552530086) (lf 1712273) (lf 14020088513050138345532)) (node (node (lf 532509) (lf 17047249022) (lf 532509) (lf 532509)) (lf 139100905906333) (lf 14832853147) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 56630687899719) (lf 1062975421309026468)) (node (node (lf 113811198713999) (lf 105562780467216) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 7315496973) (lf 9372022478413690945710)) (node (node (lf 963870385950048390) (lf 125356405981236) (lf 963870385950048390) (lf 963870385950048390)) (lf 1116998273120780468) (lf 51132995624981) (lf 1720444884026638398)) (node (node (lf 88255274414894044227608610) (lf 139652204838996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 106115691405495) (lf 139103053766869) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 127008023044231) (lf 127008761233574)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 7449731143) (lf 2056419)) (node (node (lf 1286173) (lf 15772074038) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 52232641372183) (lf 3449251)) (node (node (lf 30239724216359) (lf 16644882534) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 69825364418639) (lf 3391803))) (node (node (node (lf 4899020805) (lf 3211631) (lf 4899020805) (lf 4899020805)) (lf 7449468967) (lf 119311039013063) (lf 1958123)) (node (node (lf 3557007381) (lf 12885426211) (lf 3557007381) (lf 3557007381)) (lf 846776247694688404) (lf 1513254010252525584) (lf 8523833435)) (node (node (lf 990895282651824268) (lf 13422362691) (lf 990895282651824268) (lf 990895282651824268)) (lf 95509714830349899919622172) (lf 136903762043093) (lf 3408153)) (node (lf 127004935774343) (lf 680003) (lf 14967038159) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 125907571875973) (lf 59930430971941)) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1695939) (lf 69826438291503)) (node (node (lf 3691175943) (lf 11275165736) (lf 3691175943) (lf 3691175943)) (lf 855784546461073558) (lf 5704933395) (lf 139105067049149)) (node (node (lf 319523) (lf 126457259802696) (lf 319523) (lf 319523)) (lf 9298023808194401632412) (lf 9224371956933029675162) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 56630687883271) (lf 61029942616135)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 14832738501) (lf 15973843120)) (node (node (lf 153933104447496) (lf 16644472884) (lf 153933104447496) (lf 153933104447496)) (lf 1531963) (lf 1531270608053633044) (lf 140204511576254)) (node (node (lf 125905692598437) (lf 15772336214) (lf 125905692598437) (lf 125905692598437)) (lf 12953575607) (lf 16980353237) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 16040730831) (lf 1859763)) (node (node (lf 6241624093) (lf 12885450816) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 1540282755446259734) (lf 3522821)) (node (node (lf 56627600613383) (lf 2031851) (lf 56627600613383) (lf 56627600613383)) (lf 4362575921) (lf 17114587355) (lf 3211583))) (node (node (node (lf 4899282953) (lf 3342703) (lf 4899282953) (lf 4899282953)) (lf 11879702671) (lf 7969930299079227113608) (lf 68726792429645)) (node (node (lf 5704687637) (lf 15301640227) (lf 5704687637) (lf 5704687637)) (lf 34638307680279) (lf 1712335) (lf 16980599003)) (node (node (lf 14966546575) (lf 14362001475) (lf 14966546575) (lf 14966546575)) (lf 103916399665309) (lf 14564368585) (lf 3162395)) (node (lf 819750800968704134) (lf 1728707) (lf 14967054545) (lf 3375433)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 125908377182341) (lf 13134568226422340206628)) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 47832446984199) (lf 139649252048936) (lf 47832446984199) (lf 47832446984199)) (lf 106115288719529) (lf 14430150867) (lf 139104999932092)) (node (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 68725718556749) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 127007486189767) (lf 13208364209916567371846)) (node (node (lf 792713258540826760) (lf 9664552976) (lf 792713258540826760) (lf 792713258540826760)) (lf 3557187603) (lf 14832738445) (lf 15839396016)) (node (node (lf 1270064576834265106) (lf 12214362166) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12819341499) (lf 121510330671253) (lf 3187075)) (node (node (lf 99517413499013) (lf 126459138850916) (lf 99517413499013) (lf 99517413499013)) (lf 17114341567) (lf 16980353181) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3539303) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 57729259986953) (lf 1621353597059760168)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 13893165199) (lf 2039992)) (node (node (lf 103914386137229) (lf 117660629778496) (lf 103914386137229) (lf 103914386137229)) (lf 35738221977629) (lf 122609976533143) (lf 3326217)) (node (node (lf 88858040197222780681601030) (lf 17047576702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557171377) (lf 1827031) (lf 3408193))) (node (node (node (lf 110512261111943) (lf 3506547) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 972891882211803272) (lf 16980484325)) (node (node (lf 117108525670547) (lf 16912449571) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 14027432137) (lf 16846119099)) (node (node (lf 14966841487) (lf 15435874371) (lf 14966841487) (lf 14966841487)) (lf 106115557138589) (lf 1117012018962530504) (lf 3293467)) (node (lf 26940786663461) (lf 55530505183301) (lf 14899970264) (lf 3490121)))) (node (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (lf 828759099802173576) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 918828892453707908) (lf 9663963152) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 7315529805) (lf 16040714415)) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (lf 136902151184565) (lf 14430134419) (lf 69826438225983)) (node (node (lf 55528088969221) (lf 14227955796) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956079) (lf 12839492372788972978204) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 127007083520135) (lf 127008828350631)) (node (node (lf 936845489248239752) (lf 139647641436176) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282405043) (lf 5436465223) (lf 811091)) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (lf 12819325107) (lf 990909030104334484) (lf 3293443)) (node (node (lf 810742502202318980) (lf 138553766936676) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819292335) (lf 139103053652125) (lf 3424567))) (node (node (node (lf 2751537159) (lf 3178861) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 12101532526851584983048) (lf 909419)) (node (node (lf 3556941843) (lf 139648446742556) (lf 3556941843) (lf 3556941843)) (lf 103915996881045) (lf 8781650092566125265038) (lf 2056315)) (node (node (lf 990878240020267148) (lf 15772155968) (lf 990878240020267148) (lf 990878240020267148)) (lf 33538661785629) (lf 999917878962077846) (lf 3358995)) (node (lf 96218610196615) (lf 106115624272048) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 647235) (lf 16980484269)) (node (node (lf 117110136348821) (lf 105564391079976) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 14027432081) (lf 68726792364093)) (node (node (lf 122058542629006) (lf 2031811) (lf 122058542629006) (lf 122058542629006)) (lf 139101174472861) (lf 6376087635) (lf 3244321)) (node (lf 10920688686960707141640) (lf 55531042086981) (lf 1859683) (lf 3244363))))) (node (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (lf 97318121824421) (lf 125907840344261) (lf 1876069)) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 532497) (lf 116561655005256) (lf 532497) (lf 532497)) (lf 7084401006900703232156) (lf 14967070931) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 47833655336967) (lf 129757741613220)) (node (node (lf 11745222791) (lf 9664225296) (lf 11745222791) (lf 11745222791)) (lf 12953460905) (lf 14027432133) (lf 16040960209)) (node (node (lf 188437) (lf 126455917625396) (lf 188437) (lf 188437)) (lf 1116994424628740264) (lf 51132995510293) (lf 14093884496544365527102)) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575611) (lf 121510733455517) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3506533) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 7449862223) (lf 2056403)) (node (node (lf 6241361947) (lf 16644489270) (lf 6241361947) (lf 6241361947)) (lf 9224227824150620029082) (lf 1540282755446358086) (lf 3482023)) (node (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 1576312102422495310) (lf 3440955))) (node (node (node (lf 2751602697) (lf 3244399) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 119311039013061) (lf 1925347)) (node (node (lf 5704491029) (lf 13422362659) (lf 5704491029) (lf 5704491029)) (lf 846777897163456660) (lf 14027448521) (lf 8523833403)) (node (node (lf 10403111055) (lf 13423370312) (lf 10403111055) (lf 10403111055)) (lf 106115557187765) (lf 14564384969) (lf 3473689)) (node (lf 127005875364007) (lf 811075) (lf 17114587351) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (lf 101716705222821) (lf 125908377247941) (lf 57731139018789)) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 5838659591) (lf 15771959336) (lf 5838659591) (lf 5838659591)) (lf 106115288719541) (lf 6107619411) (lf 139104127525053)) (node (node (lf 417827) (lf 13422649416) (lf 417827) (lf 417827)) (lf 9298010295745849426076) (lf 1810525) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 98531217785703672605851654) (lf 61029942616103)) (node (node (lf 5436219409) (lf 117657408552976) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 15906480325) (lf 130857723101360)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 12544200348022960848916) (lf 140203706269886)) (node (node (lf 99517145063557) (lf 16644751446) (lf 99517145063557) (lf 99517145063557)) (lf 140200686117047) (lf 14832803997) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1646665) (lf 57731273269289)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 14027448463) (lf 1728691)) (node (node (lf 85837127663780156267462668) (lf 13087801408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33539064504349) (lf 122610110882003) (lf 3547567)) (node (node (lf 30239724199943) (lf 16912449643) (lf 30239724199943) (lf 30239724199943)) (lf 1441187619047702576) (lf 1827035) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 15435874339) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 14027448465) (lf 16980598971)) (node (node (lf 12819030159) (lf 14362894422) (lf 12819030159) (lf 12819030159)) (lf 139100906021045) (lf 16711885013) (lf 3195163)) (node (lf 1035923583082487942) (lf 1859779) (lf 14832836817) (lf 3408201)))) (node (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (lf 828759099802173604) (lf 7822338331541218279556) (lf 13134550210374361710628)) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 1679437) (lf 16040911023)) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (lf 136902151184567) (lf 14698586323) (lf 139104060407996)) (node (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 51132995575837) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 113812943986823) (lf 13208364209916567371814)) (node (node (lf 936828446616682632) (lf 15771762704) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959873587) (lf 15906480269) (lf 1007715)) (node (node (lf 10537361555) (lf 13087719478) (lf 10537361555) (lf 10537361555)) (lf 12685107379) (lf 990910679573217476) (lf 3195139)) (node (node (lf 125906229502117) (lf 15301697636) (lf 125906229502117) (lf 125906229502117)) (lf 12819325111) (lf 139103053717709) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 57729259970569) (lf 1621353597059530792)) (node (node (lf 14161240211) (lf 10469859356) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 16040845519) (lf 16711876792)) (node (node (lf 121506572181645) (lf 125357211287616) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311925) (lf 999917878962176198) (lf 3195149)) (node (node (lf 88859811084653856798556166) (lf 16913465468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305118384) (lf 17114587343) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 3539315) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 647245) (lf 15906676941)) (node (node (lf 117110136283283) (lf 17046683683) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036613654) (lf 114912724066449) (lf 9372081034554964132026)) (node (node (lf 104463940632718) (lf 15436636262) (lf 104463940632718) (lf 104463940632718)) (lf 139101174472885) (lf 1794139) (lf 3326235)) (node (lf 22542605918217) (lf 55531042054213) (lf 14899970256) (lf 3539273)))) (node (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (lf 828759099802157192) (lf 1630279) (lf 129757741859012)) (node (node (lf 9731956871) (lf 92368640737296) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 6241755205) (lf 140203773452495)) (node (node (lf 14429642887) (lf 109963242962996) (lf 14429642887) (lf 14429642887)) (lf 136901614280873) (lf 14698569875) (lf 1720444884832075870)) (node (node (lf 55528894341157) (lf 15772319828) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 14832853205) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 1204243) (lf 10469269532) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 6376005711) (lf 811059)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 12819325083) (lf 990910679573102740) (lf 3326211)) (node (node (lf 1026915284316102788) (lf 139653278580836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551833775) (lf 9298154428528259072156) (lf 3473719))) (node (node (node (lf 4899020807) (lf 3244397) (lf 4899020807) (lf 4899020807)) (lf 4228259887) (lf 12101532530700077023240) (lf 876643)) (node (node (lf 5704425491) (lf 11274616867) (lf 5704425491) (lf 5704425491)) (lf 846777897163571364) (lf 1712209) (lf 8523849851)) (node (node (lf 990895282651873428) (lf 16644571200) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570810925) (lf 999917328870719638) (lf 3391763)) (node (lf 127005338443943) (lf 106115490054320) (lf 14967070935) (lf 3178821))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 745551) (lf 15906480301)) (node (node (lf 117110136283269) (lf 11274838056) (lf 117110136283269) (lf 117110136283269)) (lf 105015777091735) (lf 1712329) (lf 1711436586065690716)) (node (node (lf 122058542596238) (lf 16912449603) (lf 122058542596238) (lf 122058542596238)) (lf 103915996946589) (lf 6376087579) (lf 3178789)) (node (lf 10920940892388331929636) (lf 55531042021381) (lf 6913040483) (lf 3260747))))) (node (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (lf 11215841098488869093392) (lf 1794253) (lf 1957999)) (node (node (lf 3691175955) (lf 125355600674856) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 5839167571) (lf 139105067180253)) (node (node (lf 158333969596432) (lf 117661166649416) (lf 158333969596432) (lf 158333969596432)) (lf 9298023808194401697964) (lf 14967070875) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 56629748359175) (lf 1892455)) (node (node (lf 13892968591) (lf 13087408144) (lf 13892968591) (lf 13892968591)) (lf 11879653521) (lf 14832771277) (lf 16040960177)) (node (node (lf 188425) (lf 12080472116) (lf 188425) (lf 188425)) (lf 1116998273120780456) (lf 1531274456545771588) (lf 140204511707358)) (node (node (lf 88255274414894044026257412) (lf 126458199326806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200686117051) (lf 139103053766813) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3539301) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 8486430125394151096454) (lf 1071983720075411622)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 837769598330101906) (lf 14027448519) (lf 2056371)) (node (node (lf 4093878293) (lf 138550679928886) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 1540282755446358038) (lf 3490053)) (node (node (lf 30239321546759) (lf 139653412798566) (lf 30239321546759) (lf 30239321546759)) (lf 4362592317) (lf 1576329145188302926) (lf 3277117))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (lf 11879702695) (lf 119310502109321) (lf 2056427)) (node (node (lf 3556941829) (lf 14227767331) (lf 3556941829) (lf 3556941829)) (lf 1499191) (lf 14027448521) (lf 8255135803)) (node (node (lf 14966546583) (lf 14227767363) (lf 14966546583) (lf 14966546583)) (lf 106115557187741) (lf 16711885015) (lf 3490073)) (node (lf 127005338427527) (lf 1614019) (lf 17114587343) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 117111747289221) (lf 59930162274341)) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (lf 11879702697) (lf 1925327) (lf 13503584176538449985582)) (node (node (lf 5838921751) (lf 16644374568) (lf 5838921751) (lf 5838921751)) (lf 101717107974313) (lf 5839151123) (lf 139105000063196)) (node (node (lf 811043) (lf 16644636744) (lf 811043) (lf 811043)) (lf 9298023808193998979228) (lf 68725718605909) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3293535) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 98531217821735768159698950) (lf 57731273252903)) (node (node (lf 114908697043081) (lf 125353990062096) (lf 114908697043081) (lf 114908697043081)) (lf 3691421747) (lf 13758931085) (lf 130857723101360)) (node (node (lf 1270064574820999186) (lf 139650057355316) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 4228341787) (lf 1531274456545656852) (lf 1148555359906676926)) (node (node (lf 125906229469349) (lf 138552827412566) (lf 125906229469349) (lf 125906229469349)) (lf 12953575599) (lf 16980353229) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 57729259987013) (lf 57731139051561)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125460) (lf 14966972615) (lf 137454121795762)) (node (node (lf 86322065875085) (lf 109964048269376) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 122610110881991) (lf 3383707)) (node (node (lf 56628540203047) (lf 16913358972) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421873) (lf 14967038159) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 972888033719779464) (lf 13429720636300764741676)) (node (node (lf 46732801122309) (lf 1925155) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036711974) (lf 14027448465) (lf 17114816731)) (node (node (lf 14966513807) (lf 15301640259) (lf 14966513807) (lf 14966513807)) (lf 139100906021021) (lf 136903762026697) (lf 3244315)) (node (lf 1035927981531652230) (lf 1613893) (lf 122060556402896) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 8412634141899923931268) (lf 13134568224772871192612)) (node (node (lf 774704907479523460) (lf 3539327) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751766697) (lf 5436448837) (lf 17114718415)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (lf 136901614297257) (lf 14295916691) (lf 2089087)) (node (node (lf 29139809902597) (lf 125358553464916) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211759) (lf 68725718556701) (lf 3162411))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 127008023060679) (lf 13208337187768711561254)) (node (node (lf 936845489248256140) (lf 16644177936) (lf 936845489248256140) (lf 936845489248256140)) (lf 3691405331) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 12550643867) (lf 109963377180726) (lf 12550643867) (lf 12550643867)) (lf 12685107355) (lf 990910679573217428) (lf 3227907)) (node (node (lf 125905692565637) (lf 15772450916) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866551) (lf 121510330736797) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 12101532530700077023300) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 16644276252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 14966972559) (lf 16711876792)) (node (node (lf 121508719730829) (lf 126456722931776) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311917) (lf 999917878962176150) (lf 3244301)) (node (node (lf 88859811120685952352403462) (lf 17047683198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115624304824) (lf 1827023) (lf 3506497))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 630851) (lf 15906676909)) (node (node (lf 99516339626117) (lf 98967321215016) (lf 99516339626117) (lf 99516339626117)) (lf 11437260579116744491030) (lf 1712333) (lf 2072701)) (node (node (lf 122056126677134) (lf 1925187) (lf 122056126677134) (lf 122056126677134)) (lf 106115557073053) (lf 6376104027) (lf 3490077)) (node (lf 57727112241189) (lf 46734143692805) (lf 14899937488) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 47834058006599) (lf 129757741858980)) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (lf 12953460909) (lf 7315497029) (lf 140203773452463)) (node (node (lf 14429905047) (lf 116560312827956) (lf 14429905047) (lf 14429905047)) (lf 136902151184553) (lf 8043744303020015894674) (lf 1720444884832075838)) (node (node (lf 55528894275589) (lf 16644735060) (lf 55528894275589) (lf 55528894275589)) (lf 69823216672815) (lf 16980353243) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3391845) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 118211393151111) (lf 130857387704518)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 7449747535) (lf 679987)) (node (node (lf 14698373275) (lf 126456051843126) (lf 14698373275) (lf 14698373275)) (lf 16845889723) (lf 1761367) (lf 3350935)) (node (node (lf 1026919682631049348) (lf 15435915366) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 17114325175) (lf 1826911) (lf 3506487))) (node (node (node (lf 40134925950983) (lf 3309933) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 12101532530700077006856) (lf 1007723)) (node (node (lf 46732801122323) (lf 12080021539) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 44535523123217) (lf 8389615707)) (node (node (lf 990895282651873420) (lf 138551351017536) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570810909) (lf 14564384981) (lf 3490067)) (node (lf 100616656707719) (lf 565315) (lf 17114587355) (lf 3227973))) (node (node (node (lf 900812293645844612) (lf 3375485) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416622121) (lf 745539) (lf 139104127590605)) (node (node (lf 810733704834072708) (lf 13087604776) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 14027399313) (lf 1711436586065690684)) (node (node (lf 999903581216882830) (lf 16913031292) (lf 999903581216882830) (lf 999903581216882830)) (lf 139100905971885) (lf 14967087323) (lf 3227941)) (node (lf 10920940888539839889416) (lf 97926090784102505085681668) (lf 106993846205060452603936802) (lf 3293515))))) (node (node (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 117111478853765) (lf 55531981545509)) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (lf 11215908654132681342992) (lf 1925325) (lf 69826438291535)) (node (node (lf 5838659603) (lf 126455112319016) (lf 5838659603) (lf 5838659603)) (lf 855785096552431766) (lf 6107603027) (lf 139105067180221)) (node (node (lf 303139) (lf 125357748158536) (lf 303139) (lf 303139)) (lf 9298023808194401697948) (lf 14698569883) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 56630687948871) (lf 57731273482279)) (node (node (lf 927837190414786694) (lf 109960827043856) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460881) (lf 15906513101) (lf 15973843152)) (node (node (lf 172041) (lf 15772057652) (lf 172041) (lf 172041)) (lf 1116998273120764072) (lf 1531274456545771540) (lf 140204511707326)) (node (node (lf 99517413531813) (lf 14362173526) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 14832804045) (lf 3309875))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 8486466154191170060422) (lf 57731273498697)) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 14966989007) (lf 1859795)) (node (node (lf 6241361941) (lf 139650191573046) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 56628540153895) (lf 2031723) (lf 56628540153895) (lf 56628540153895)) (lf 4362592305) (lf 14967070935) (lf 3309885))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 972891882211819716) (lf 1941613)) (node (node (lf 5704425477) (lf 14362001443) (lf 5704425477) (lf 5704425477)) (lf 34638307680295) (lf 114912858284177) (lf 17114833147)) (node (node (lf 12819062927) (lf 14228676692) (lf 12819062927) (lf 12819062927)) (lf 139101174472891) (lf 136903762043081) (lf 3522841)) (node (lf 127005875298439) (lf 1630403) (lf 14967087321) (lf 3342663)))) (node (node (node (node (lf 106662426886276) (lf 3391829) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222793) (lf 125907840311429) (lf 13134568226422340206660)) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 1794243) (lf 17114718439)) (node (node (lf 47832446984211) (lf 138549740404776) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 6107586579) (lf 139105000063164)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 51133398294557) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 128655344124076) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 114910844559501) (lf 126453501706256) (lf 114910844559501) (lf 114910844559501)) (lf 3959857203) (lf 15906611405) (lf 15973613744)) (node (node (lf 1270064576834273307) (lf 105565330604086) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 94905178124558541550665754) (lf 121510599237829) (lf 3162371)) (node (node (lf 125905424130181) (lf 139652339056726) (lf 125905424130181) (lf 125905424130181)) (lf 140200686117039) (lf 14832738461) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3506535) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 40136939708425) (lf 1621353597059760200)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 16040714439) (lf 2040024)) (node (node (lf 103914386186381) (lf 116561118134336) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977645) (lf 119311441649815) (lf 3227913)) (node (node (lf 56628540137479) (lf 17046683755) (lf 56628540137479) (lf 56628540137479)) (lf 106115691389105) (lf 17114587351) (lf 3375425))) (node (node (node (lf 110510650499207) (lf 3391859) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 972891882211819656) (lf 13429788191944845393964)) (node (node (lf 99516339626131) (lf 2031651) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 14027432137) (lf 17114816699)) (node (node (lf 14966841495) (lf 15302418532) (lf 14966841495) (lf 14966841495)) (lf 106115557138605) (lf 16711885001) (lf 3277083)) (node (lf 1384489) (lf 46734412161093) (lf 122060556402896) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 8412670170696942895236) (lf 13134568226422339960868)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 6241787981) (lf 17114718383)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 106115288703145) (lf 14698602707) (lf 69827243532351)) (node (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956087) (lf 12839352759550854397980) (lf 3195179))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 118210990497927) (lf 13208364209366475784230)) (node (node (lf 936845489248256136) (lf 138548129792016) (lf 936845489248256136) (lf 936845489248256136)) (lf 92484965266054652776169490) (lf 1695823) (lf 1007667)) (node (node (lf 14698127515) (lf 116560447045686) (lf 14698127515) (lf 14698127515)) (lf 16845873339) (lf 972894631594852500) (lf 3252619)) (node (node (lf 125906229436549) (lf 16644866148) (lf 125906229436549) (lf 125906229436549)) (lf 17114325179) (lf 139103053717661) (lf 3408183))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 12101424440460528091144) (lf 893035)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 16040714383) (lf 16711876792)) (node (node (lf 846763051944411276) (lf 12885778496) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723839311901) (lf 972895731106496662) (lf 3293453)) (node (node (lf 100617059377319) (lf 139654889193596) (lf 100617059377319) (lf 100617059377319)) (lf 106115624304816) (lf 2089183) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 745549) (lf 16980484301)) (node (node (lf 117108525670533) (lf 100066832859176) (lf 117108525670533) (lf 117108525670533)) (lf 101717107957911) (lf 14027432081) (lf 68727732019293)) (node (node (lf 122058542629014) (lf 2031683) (lf 122058542629014) (lf 122058542629014)) (lf 139101174472877) (lf 6241869851) (lf 3211553)) (node (lf 57727112241161) (lf 55530236715013) (lf 14765719760) (lf 3195211)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3473751) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 483375) (lf 56630151028807) (lf 125909249589412)) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 7315628109) (lf 131407143362735)) (node (node (lf 118209782145159) (lf 117659824472116) (lf 118209782145159) (lf 118209782145159)) (lf 864792845495992488) (lf 1744981) (lf 1720444884831944766)) (node (node (lf 88253503491431971867082756) (lf 138552693194836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732696719620923932718) (lf 14832853149) (lf 3326251))) (node (node (node (lf 4764917767) (lf 3424613) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 127007486173319) (lf 130857387704486)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 6375989319) (lf 1666398938913718322)) (node (node (lf 981886983818403986) (lf 12214689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 52232641470535) (lf 3416479)) (node (node (lf 1368103) (lf 15772467302) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 69825364451415) (lf 3522871))) (node (node (node (lf 2751537157) (lf 3342701) (lf 2751537157) (lf 2751537157)) (lf 4228243495) (lf 119310502125765) (lf 1941739)) (node (node (lf 1946329093) (lf 12214255651) (lf 1946329093) (lf 1946329093)) (lf 828761849185206420) (lf 44535388905489) (lf 8389615675)) (node (node (lf 8117414155484147122316) (lf 139650862661696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 95507501207548606221221916) (lf 119311441764553) (lf 3375385)) (node (lf 127005875314855) (lf 581699) (lf 140202699579599) (lf 3260741))) (node (node (node (lf 9887797121270329483268) (lf 3391869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 954848892909928580) (lf 109962437656616) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015642742935) (lf 14027399313) (lf 1711436586065559612)) (node (node (lf 237585) (lf 17046683715) (lf 237585) (lf 237585)) (lf 139100905971869) (lf 14832853203) (lf 3309861)) (node (lf 10920940892388331929608) (lf 97926681079912863791333380) (lf 15504023779) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8a4ecc4210a85 0x276e07a81b106f6 0xb8a4eec2b90605 0x1c7a4efc0f50356) (w 0x14142a249e18db6 0x924125815693c7 0x1bec35a852493cb 0xe941d7822e93cf)) (q (w 0x5ec02884d8874b 0x27a6133826b0baa 0x25a4f5c8811079 0x3a416649ed895a) (w 0x154a4f8c2ad13df 0x222c40c49f38bbe 0x15244fbc7e913eb 0x27e6210864b08b2))) (q (q (w 0x1ef431a86bb05e1 0x20843a18747109a 0x192c0e38549103e 0x222c3da47438842) (w 0x27f6440887e93f7 0x57e25684a902bd 0x88c1ce81c105d9 0x1cdc3bd87990346)) (q (w 0x439787350e62 0x280613b80a693ff 0x1c92501c6c90c7d 0xc420a4a058d86) (w 0x1c3429985350ce2 0x1d7a503c5130dd2 0x1adc1774a0993ea 0x1d1c44787bd0e3e)))) (q (q (q (w 0x282e40e88210e82 0x28362ea85cb0921 0x14d2507c6bd0a89 0xbba508c70d0d86) (w 0x1b9c3864a13855a 0x285e2828526942b 0x55a50cc88b1111 0x156250dc13301de)) (q (w 0x14da50ec5cd085e 0x288607d8a1f880e 0xd44511c0e10599 0x28544964a258d7a) (w 0x19c44904a279256 0xeb41174a299256 0x17ec3184a2b8746 0x25342b6894e945b))) (q (q (w 0x1b9c3884a2f92b6 0x2064445880c9463 0x28d644087d09467 0x28c251bc87b0fed) (w 0x28cc2944a3986e6 0x1d3443686be9477 0x28f61df822e90db 0x207a51fc8770f59)) (q (w 0x1ea2520c84d10d6 0xef41834a4393f6 0x291e35c8612948b 0x203a524c3bd0605) (w 0x1d343d44a4b9102 0x28d651a87aa949b 0x293e4af8a49125d 0x204221ac4350aad))))) (q (q (q (q (w 0x17442aa4a5190ee 0x2956200853294a7 0x156252bc6e70e1d 0xe5c38f4a59886e) (w 0x1dae43d876a94b7 0x8ba52ec5770259 0x100429d4a5f852a 0x298e15183da94c3)) (q (w 0x17da3dac7b505d9 0xab41674a6589f6 0x29a6338871294cf 0x1ff23bac7470ee9) (w 0x88c23f879d105e 0x29b615e82dc94d7 0xa8c1e94a6f81e6 0x29ce0d382e294e3))) (q (q (w 0x1c4253ac3730e21 0x1e7a53bc58b068a 0x14d23cfc2230e7a 0x1aec3094a798a22) (w 0x29f61bf871094f7 0x14d253fc6eb045d 0x9041174a818b6e 0x2a1644087aa9507)) (q (w 0x1c4a4bcc979001d 0x1ec2543c5b90cee 0xb3c544c8151066 0x204a546c5291517) (w 0x14a4547c84110d6 0xb040074a918c26 0x2a560eb83069527 0x20521dac3b5045d)))) (q (q (q (w 0xc6c3684a979066 0x2a6e33387129533 0x211a54ec5d10ab1 0x19c43534a9f9116) (w 0x2a8e37485889543 0x88a552c6bd0a51 0x16c453e479d8f3a 0x2aa609b8174954f)) (q (w 0x1a9a555c4cf0d41 0x2a4c1824aad8956 0x1242549c1df0872 0x17dc266857d0952) (w 0x4e42c44aaf8bea 0xa8c1ec41398a36 0x19e414c86b09563 0x28fe51f88829567))) (q (q (w 0x21dc4414ab5859a 0x2ae651f86fe956f 0x1e3255dc39705d9 0x187a55ec7ab1102) (w 0x1bc43664abf880a 0x2b0e27884709583 0xb32562c56d0d9d 0x28dc4304ac78d7a)) (q (w 0x2072430c68b08fe 0x2b26447881d90ee 0x21dc3f64acb8a86 0x2b3610386ae8fdb) (w 0x1ee2567c6e70e49 0xbb43dcc88f10ee 0x9943574ad18e3e 0x2b5643a873495a7)))))) (q (q (q (q (q (w 0x8ba56bc0010f32 0x1fe256cc36b06fa 0x2b5623f800115aa 0x2b6e39f887f0dfd) (w 0x1fe256ec2ad0595 0xd1437e4adf90ea 0x2b8e15c82de95c3 0x2b9640788810fd5)) (q (w 0x2b9e09b85a50b11 0xbb2574c67d0c39 0xe041174aeb855a 0x65c309436d86da) (w 0x5d419d83c095db 0x1cf439d4aef82f6 0x1cf615e80d48e77 0x20f429286b90c1d))) (q (q (w 0x8ba41ec73f101e 0xb741d98af18492 0x2bce15c89dd05be 0x21f257ac2bf0d99) (w 0x20cc4104af793ea 0x29b257dc7bd15f3 0xafc1174a6d81de 0x2bfe35c852895fb)) (q (w 0x1bfa580c4db0d5d 0xe841ea4b038db6 0x2c1e23086ae960b 0xfcc4a64b098886) (w 0x19cc30d4b0b92a6 0x2c3e13283d6961b 0x150a588c34507ad 0x19ec2484b138a0a)))) (q (q (q (w 0xf9c35786a9098a 0x2c5e33d86a6962b 0x2c6635782470d4d 0x1536395854d0d9d) (w 0x1a0a2b0c5610d9d 0x1b3a58dc6a71632 0x81c0f44b07960e 0x11843534b1d84ca)) (q (w 0x8bc3678b07048e 0x133433286ef0886 0x1b42230c72b0e4e 0x1bbc1174b0785f2) (w 0x2c8657d82f0963f 0x2c8e22184c50d5d 0x1e443f8c8330fe1 0x1d9e3a58766964b))) (q (q (w 0xf6c1ec83751455 0x2ca61f98524964f 0x220a595c0e3117d 0x1bec2968b2d94a2) (w 0x187430f866707da 0x1bfc35a8526965f 0x1d1c44188151663 0x1d1e3d687b10e82)) (q (w 0x1cd639b87350001 0x149a39bc74d0f69 0x220c35e87411022 0x1d063a386ff059a) (w 0xc0a3a6c26d161d 0xc4c36847ad8752 0x204626d86a68f6b 0x1aa435784a70d05))))) (q (q (q (q (w 0x2c3e3268458902b 0x2b02599c13502ed 0x1a45874ac18a2e 0x246c1f98920961f) (w 0x3a41a98740966b 0x24ec1f98934966f 0x2cee24e86fa9673 0xc0a59ec4db0d55)) (q (w 0x14b257ec1e315fa 0xae416d4b3f81ae 0x2d0e19e86cc9683 0x1efa3c9c74b0f25) (w 0x76c11747bf8e96 0x299e0748a66968b 0x299c3a5c74b0f65 0xfd44c347b3902e))) (q (q (w 0x2b5c1114b4787f6 0x2d2633386fa95af 0x2b8a5a5c1b31681 0x1d1c1664b4d861e) (w 0x3a45a7c6b70e8f 0x23d459bcb3706a6 0x1e641114b5191f2 0x2d4e35d82ec8f33)) (q (w 0x1bec5aacb2d0a4d 0x2d66359860e96af 0x11fa5adc06908b1 0xd8c11747f98ff2) (w 0xdec1b4822e96bb 0x149435a86fe96bf 0x2d8639f880f10fe 0x8bc0f486eb15e9)))) (q (q (q (w 0x1abc58c8265040e 0x2d9609b858896c7 0x18725b3c6ed0bba 0x22043b04b698ce2) (w 0x27ac3f54b6b8f56 0x2dbe07188c896db 0xb725b8c9eb0f19 0x9403e4b73805e)) (q (w 0x2dde12482dc96eb 0x1b425bcc0e9059d 0x21ac3f74b7b863a 0x2cae0748b2a8fdf) (w 0x14a2068c0d10589 0xc3c5a042c595ca 0x1a4032889a96fb 0x2e0618789dc96ff))) (q (q (w 0x14a25c1c67f0c39 0x5ea5c2c61f07da 0x1c7a5c3c26f04da 0x292c3b04b898d6e) (w 0x1cc439780009717 0x1cc63da895c8e5f 0x203e39f880f0a4d 0x1ea25c6c30f0da1)) (q (w 0x21ac3c74b8f93ea 0x2e4650485468f1f 0xab45c9cb210a8d 0x1d2c5bc4b95821a) (w 0x2c7e3328b1e972f 0x2e660c3818b16f1 0x254a5cdc3ed0a49 0x2e760c781970c3e))))))) (q (q (q (q (q (q (w 0x1c9a5cfc1370921 0xe3c1794ba18dce 0x254418989389747 0x2e9e5b582ce974b) (w 0x1b525d4c2ad05e1 0x1af4178456d8ada 0x104430f4bab8a8e 0x65c32681fc975b)) (q (w 0x2ec6099815a975f 0x1bfa5d9c0890169 0x1eac43f82cd0d6e 0x21e43b4473f8e7e) (w 0x1eae04781608ed3 0x14ea43fc29f0169 0x1a45d74bb58822 0x145416086cc976f))) (q (q (w 0x2c3c5928bae9773 0x4cc06a4b2580d2 0xedc3964bbb81e2 0x2efe445878a977b) (w 0x1d1a5e0c13702b5 0x5d23a3c35d01d6 0x14442aa4bc3818a 0xd0419f86cc978b)) (q (w 0x11fc51b882a8683 0x2f1e19a8384946f 0x29a5dec6ef1779 0x2bec2a34bc984de) (w 0x2d7217ac2f515f7 0x9241c44b5d86de 0xe1c113838c9797 0x133458486ce870f)))) (q (q (q (w 0x7a4136854d0e56 0xe360298b1d07ce 0x2c7a584c5051729 0x2e5633286ed162a) (w 0x1c925e6ca430599 0x76c5ca8bcf8bae 0x14c31d8b1d071a 0xbe42a68460871b)) (q (w 0x14c1f3838d03c6 0x1b3a1c6c6d10c76 0x2c244d044618ade 0x1b3c2b2856b135e) (w 0x1594591454d8836 0x2a640f486cf04ca 0x11841f3854d125a 0xe340df8053128e))) (q (q (w 0xfcc592454d8c76 0x9c01680b29613 0x7e2592c4131647 0x187c0c782d1157a) (w 0x19c44eb8353164a 0x2c64353827b0552 0x2684074895f0d5e 0x26ec488899100d2)) (q (w 0x120426284d11612 0x15bc22189a11322 0xc4c36785650ad6 0x24445c6892d0da2) (w 0xe342a681df03c6 0x14c1f3841b037e 0x2e7a0fcc63b0c72 0x28340bd817709a2))))) (q (q (q (q (w 0x17442f7438d87ce 0x1c0c59685248a9b 0x1e4c0fd463987e6 0x1d1e2ca87469613) (w 0x1d02592c88b1075 0x18425cac35d0b2a 0x2f461678b9f8d76 0x2f4e35784a70d51)) (q (w 0x18c25eac06903fd 0x2d725ebc5470d72 0x2f661ec83d5051e 0x285a5edc0e31181) (w 0x1b4a5eec0e30b2a 0x90416d4bdf8aca 0x2f86123870f0d8a 0x2da5f1c29107b1))) (q (q (w 0x16542934be5813a 0x2fa643b888e97cf 0x19025f5c56b0da5 0x90c1ea4bed8bfe) (w 0x1fac22e4bef87b2 0x2b96572845c97e3 0x1bf455bcab7107d 0x2fd62e6855297e7)) (q (w 0x2dce15c8b7316f9 0x2fde28b85c70aa5 0x2fe608b85190aad 0x20625fdc11712f1) (w 0x28cc2934bfd977e 0x18c4534bff93c6 0xdd41174c0180d2 0x175c3944c0386ca)))) (q (q (q (w 0x301e14e822e980b 0x14a2604c29d07b5 0x15bc36a4c0b9616 0x16545aa86fe8dab) (w 0x30360818a4e96ab 0x89c15d81bb05b5 0x1440298304844f 0x30465b68458981f)) (q (w 0x304e343868914d5 0x11c260ac6b90c69 0x27dc22c4c1789f6 0x306e2ff863e9833) (w 0x151a60ec581027d 0x14142108a171466 0x20cc4278634983f 0x300a410c8210d76))) (q (q (w 0x30861ec83db074e 0xa441178c031609 0x2d72582cc21053a 0x208417a4c218522) (w 0xdbc60442f58a8e 0x302627785f69043 0x2cb43804c238b5a 0xfe4334852b184b)) (q (w 0x20fe43b883e8a57 0x2222613ca8f0c1d 0x199c3874889949a 0x2fa65f4884a949b) (w 0x283648c89271419 0xf541ed829d1455 0x2136435884c9853 0x112c2828b350a51)))))) (q (q (q (q (q (w 0x30b627485f49857 0x17d2617c5d10be9 0x17da618c4e90b9a 0x167c2f84c338b5e) (w 0x2efc4234c358b8e 0x185c55b8700908f 0x6fc0818304977f 0x21064358840986f)) (q (w 0xb7c16e83311795 0x2f2e13283d890d7 0xb7261cc09d04f1 0x162c06b87110d8a) (w 0x185a61dc5250a52 0xb740c786c5149a 0xe9c6034a4d85c6 0x301e1ea83db0742))) (q (q (w 0x6fc61ec41b0c81 0x31060f18300987f 0x12d260acc150a8d 0xd0a621c66707da) (w 0xeac1804c45826a 0x2f162ae8bc4988f 0x3126011802505c5 0x7a2625c13502b5)) (q (w 0x313613682ff009e 0x2692627c6710e1d 0x2062628c9970a0a 0xfcc2a38613164a) (w 0x2a0a40cc5fb0842 0x11c3204a8384ce 0xb8c15d8a82964b 0x187a629c3db05ba)))) (q (q (q (w 0x1b043934c55804e 0x31661d28be298af 0x1c9262dc6c905b5 0x1b2416f4c5d8d1e) (w 0x318625385f698bf 0x2631c4fb0d5d 0xe3c1ea473b8e76 0x2f2c1804c65868a)) (q (w 0xe9c5ae4bcb874e 0xbd2633c3db07b2 0x2740bd4c698842 0x31b604d80b698d7) (w 0xe221dac3bb0769 0x6dc16f4c6f8456 0x31ce138830098e3 0x31d637383bb0e4e))) (q (q (w 0xae44ee826d0609 0x31e6375822f18ef 0xb7a63dc5fb0c65 0x173c2aa4b7796ee) (w 0x31fe162845898fb 0x1f5a640c3370d99 0x99418347d78fb2 0x321628080b89907)) (q (w 0x1c92643c02b02c1 0x17ec31a4c898bd2 0x2b242a24c8b8842 0x2bce63b8af2991b) (w 0x1362647c3ab13b9 0x31d456c4c91813e 0x2c7c3934c938572 0x325e51583d8992b))))) (q (q (q (q (w 0x3266004800301fd 0x14a264dc04f0601 0x21dc4254c9d889e 0x21de2d485349097) (w 0xd9c11783a717c5 0x100c30d4be386ee 0x9ac58f4c9f8ce6 0xddc1b3822e9943)) (q (w 0x32960758be69947 0xe2e112822b0715 0x329e651826b1741 0xf62654c5ff0c79) (w 0x2ffa641c3a71906 0x1b6c38e4bff8a0a 0x1ca434b8b1e9957 0x2b7c3ee4cad8e56))) (q (q (w 0x32b256fc3ff08fe 0x28f63478bbd147a 0x30866338c21180d 0x1c34633c6c10c41) (w 0x8bc1db8728995f 0x197c3874cb1963e 0xf5416e8c530d8a 0xfcc4dc4c5386e6)) (q (w 0x92c0dd4cb3931e 0x135c5004cb58056 0x27b601689ec9403 0x1bca5e4c04b1791) (w 0x198435046f38cca 0x11261f384488d43 0x1802222c3e70889 0xf9c221460187d6)))) (q (q (q (w 0x14761f4851c8887 0x104a20cc3e50831 0xf9420a441387ca 0x105e1f28416882b) (w 0x111a50ec5631439 0x197c341444787ce 0x2aae3308aaa8d07 0x323a068c33f01a1)) (q (w 0x195c337433f8616 0x19b632b866c8cdf 0x7520e8c18903a1 0x6240e941d58312) (w 0xade0c582b683a7 0x10b21ffc3dd07fd 0xf7c215442d87be 0x67e0c3819e8857))) (q (q (w 0xff2346c6590d19 0x196434543fd87ba 0x17f632d85fc8d17 0x6920d1c1870345) (w 0x61c0d041a5830e 0x2dce1878b728343 0x2f82645c6471915 0xf945574be186fa)) (q (w 0x2c561148b14955f 0x2e52606c10d1819 0x16442954b9581d6 0x281e2478a068a57) (w 0x304a549c3e71525 0x9a44f44c138cb2 0x27a60c389fe84d3 0x239cc7390001)))))))) (q (q (q (q (q (q (q (w 0x1d1400f40018e66 0x7e3a4801e8e67 0x3023a2c7590181 0x1d7406047498eb6) (w 0x1d663ca82228183 0x88a3adc7970445 0x1e9c15b42238f36 0x1d763e0832e856f)) (q (w 0x11fa197c7c3065d 0x1fdc23f47958fea 0x1e6e3fd847e8f2f 0x11fa3d3c7fd08fd) (w 0x20d42fe447f8ffe 0x1f0e41c85fc8f83 0x1afa2fec8370bf9 0x21cc35f47f590de))) (q (q (w 0x1afe43886be8fef 0x1d223a2c88b0e89 0x22043ae47499102 0x1fd644087f48ebb) (w 0x1cca3b2c8330ec9 0x20cc06047339066 0x7e3ec801e8183 0x1e523acc8790eb1)) (q (w 0x21ec3a9479590f2 0x643d80008ea7 0x1e5a3adc87b0eb5 0x21d43a7479790f6) (w 0x1df643a877c8e9f 0x1f723c2c8750f09 0x21d43f247d990ea 0x1f9643a88548fbb)))) (q (q (q (w 0x1f7a3e0c8750f81 0x219440347df90ca 0x88e43282228ff7 0x1d5a3cdc8650f35) (w 0x20bc3b84757905e 0x1f8641787e08ee3 0x20b23fec82f1011 0x20bc39c47ff905e)) (q (w 0x1e9e41787a68e73 0x1dca3c0c7cd0f01 0x1f343c447738f9a 0x1d463e687508f13) (w 0x3a244c489001d 0xf9400743e987d2 0xf9e1f3800e87cb 0x3a1f5c3eb001d))) (q (q (w 0x123c00744838906 0x1f3647e800e891f 0x3a403c96f001d 0x259c007480992c6) (w 0x20be4a5800e905b 0x3a419c97d001d 0x25ac00748359302 0x20e6499800e906f)) (q (w 0x3a42ac973001d 0x229400748659232 0x3e463800e90df 0x1242006c00d0921) (w 0x2c2484007800e 0x12460c687c28017 0x1f022fec18d0bf9 0x2bf418347c1831a))))) (q (q (q (q (w 0x21c62428a068f87 0x20621e6c3cd194d 0x65c5e848198c8e 0x21d60cb861690e7) (w 0x21e60cb8a7b0595 0x14ec28a840707d1 0x2b5a43dc5a90a6a 0x654440c2b1055e)) (q (w 0x11c2445c2d1059a 0x21e2452c4fb080a 0x25e243cca8513d6 0x2724003800b001a) (w 0x23f60ef8640918f 0x225448cc7bf05dd 0x1bac14c83829267 0x19c4389870d0d62))) (q (q (w 0x19cc27a86a69297 0x2ddc1c482dc92c7 0x29aa1c4c6c50dde 0x184c32b8237093a) (w 0x108449149678c22 0x108c39a496b9236 0x25be2a285490a1a 0x25ce4dd83f31321)) (q (w 0x25f615c81ab05bd 0x174c4c0c4e90bd9 0x281e50589e293ff 0x1ca439582431941) (w 0x29ee1d883d907aa 0xebc1ec4afd8bc6 0xf621d7cca3079a 0xfb429c43cd874e)))) (q (q (q (w 0xebe1d783d497a3 0xaec647c02f05b5 0x99c1178227844e 0x314c1ed83d517c2) (w 0x329e3ed83fc9943 0x27f430886b30df5 0x141c56a4cb793d6 0x38c2964cb98a12)) (q (w 0xb8c0c786129977 0x14b429280d70d72 0xb3265eca4b13d6 0x2a965428a4b154a) (w 0x1c4c388824714fd 0x1d065a7874094ff 0x2d3e0e181c915ad 0x328265fc6e70e51))) (q (q (w 0x89c16e4ca186e6 0xa3c11742278576 0x41439a429b8536 0x330e077882c9983) (w 0x31ea05fc0bf0259 0xc407f4cc5838e 0x332615d8c44998f 0x332e1eb829b0dd6)) (q (w 0x1ba42ed851715cd 0x146408a80d495cf 0x33360778133057a 0x333e4e4829b1169) (w 0x414668c2b505dd 0xc2c08e87ac99a7 0x2a6a3d6c9430572 0xec44a34cd58b16)))))) (q (q (q (q (q (w 0x1af41774cd78752 0x336e375871099b3 0x33762f183b1197d 0x295266fc1c70c69) (w 0x176c4634ce18b66 0x344174ce38bc2 0x1172672c0070016 0xbc2673c06907e6)) (q (w 0x2c41a4ce9838a 0x2e2675c9d1000e 0x31b2676c08300ea 0xec41eb4c6d80de) (w 0x33c6185830299df 0x2962660c1091981 0x1bf44e54a598236 0x1f2a679c6570cba))) (q (q (w 0x1f2e195839f0446 0x14e4256802d0829 0x1bea67ac0f902c2 0x1b7c37f4cf78cba) (w 0x33b4636897899f3 0x45408d897898db 0x2fee08f8bfa99f7 0x33f612d825d0e39)) (q (w 0x33fe1f083dd0a49 0x195c3ca88590cdd 0xa1c3ac87a09a03 0x1e863ca8800850f) (w 0xb72400c2370cdd 0x30e2681c2b90616 0xef465f4c398772 0x341e32d86109a0b)))) (q (q (q (w 0x3426330827115b1 0xeac1e9836f1959 0x9641794d0b8616 0x195c67b4d0d84b6) (w 0x19a41fc883c99ef 0x33e61a48cf89a1f 0x19a424a8b590df5 0x3446302886c96b3)) (q (w 0x31ea689c03f0c69 0x32e268ac25d04b2 0x33fc293852d07f2 0x346626186309a2f) (w 0xbba689c03d1a25 0x1a3c3574d1b8d76 0x347e2fd860e9a3b 0x2d02690c06903f9))) (q (q (w 0x185a691c30b06e6 0xc22692c49b093e 0x19e45154d27823a 0xb8436287109a53) (w 0x197432c871a9a57 0x34be35d860e9a5b 0x1caa698c49f0c1d 0x199c3864d338d1e)) (q (w 0x34de034845a9a6b 0x3442683c6571a0d 0xae46784d118dee 0x34e601983e499e3) (w 0x201a69dc01903f9 0x34f6003800d0016 0x34fe0cc805f0401 0x10d6288855f0869))))) (q (q (q (q (w 0x1c7a6a0c1f305e1 0x25646724d43871e 0x35160c7861699cb 0x126624a84991079) (w 0x20f632b865b0c1d 0x2b3a6a3c6e30e39 0x19e452b4d498d2a 0x13b405a4d4b86fa)) (q (w 0x341f34d4d813e 0x32b414e83d69a9f 0x21743364d518762 0x21a43454d538f4e) (w 0xf5c69486b09aab 0x9f413f879c9a53 0x1a4c0f1863e9aaf 0x342c14e8cac9ab3))) (q (q (w 0x2c41b4d0b8756 0x26a64d4800d000e 0x356e18583a907a5 0x15526aec3451605) (w 0x47c2ab4bfb97f6 0x225438f4557886e 0x358628385249abf 0x1caa6b1c3a51959)) (q (w 0xe9464a4d658762 0x116264ac29d0522 0x2dc40fe4d6787ee 0x17ec0e3861316e3) (w 0xdc407c8d029ad3 0x35ae0e381fc9a07 0x125437d8ab70c1d 0xa9c1eb4d6d8cd2)))) (q (q (q (w 0xa9c27f8d289adf 0x331426086349a53 0x35c60e385fb0c92 0x190431e8271045d) (w 0x1c4433c86c10dd6 0x1a444634d738e26 0x35de27888c69aeb 0x2a1c4634d7989ca)) (q (w 0x35f6375870e9af7 0xc3c5a08b730375 0x360634986429aff 0x64c1aa866b177d) (w 0x34e60058d38977f 0x18f26c1c0070829 0x21426c2c7250d82 0xefc6564d878f7e))) (q (q (w 0x362e1bd8b5f1b13 0x33aa39bc7370f15 0x20324e8c9d1001a 0xdfc5434ceb90da) (w 0x363e08e8a489b1b 0x364614e8291045d 0xb7a6c9cd4b0749 0x1f8c2164d958d8a)) (q (w 0x156c36386408fc7 0x3e407d800e9b2f 0x366e15383da9b33 0x353a6cec3190da1) (w 0x55a6a7c42f086e 0x2d26cfc2e1196a 0x27ec1774da18526 0x14445104da38f9e))))))) (q (q (q (q (q (q (w 0x36660798d989b4b 0x190431e827103d1 0x180633186009b4f 0x36a6237802708cd) (w 0xbca6d5c41908cd 0x3cc29b4dad93f6 0x1c0e1a287029b5f 0x1c72647cc8f05b9)) (q (w 0x159c3674db19432 0x10dc08f85588acf 0x36ce28c83e8886f 0x1b4a6dac6db0e35) (w 0xae46c74db78632 0x8bc1db87269b1f 0x36e614f8293163e 0x5826ddc6951635))) (q (q (w 0x16cc50a4dbd8116 0x27405a4a158cee 0xefc3934dbf8526 0x324c6bf4dc18d2e) (w 0xee46204d7f861e 0x3e45af82dc9883 0x2c604d80b09b87 0x35fc387824d16f9)) (q (w 0x324e18786e71926 0x2f9a6bfcdb90d5d 0x107c68c4db981c6 0xfc4334860e9a33) (w 0x33fe67f89649b8b 0x279a6e3c4ab0829 0x27f4525866907f2 0xe540e682ec93cf)))) (q (q (q (w 0x33040e782f09b93 0x372e3ce87990e72 0x12f625e84b90c61 0x373605b80210169) (w 0x154a6e7c1d70601 0x39c2964dd18bb2 0x1a143194dd387f6 0x1bfc36c86b30e5a)) (q (w 0x7e60fc863e8e5b 0x1bf26eac7150c7a 0x15442214dd786a6 0x1bca2a8c051099a) (w 0x21643364dd9867a 0x8404c4ddb8eb2 0x274010c0b5016e 0x377e27185f49bbb))) (q (q (w 0x9cc0534de18baa 0x2232053c17702ea 0x54c04c4de38fea 0x2dc12280290962) (w 0x133422440998166 0x37962de8542848b 0x1c326f3c5a90a75 0x37ae3748de98ce2)) (q (w 0x301a1d7c3ab075d 0x1ad43804be397c6 0x2be4449871c9bdb 0x37c626284429bdf) (w 0x188a64ac68f1929 0x1145924df38cce 0x37d633986b0964b 0xf526fbc6790e25))))) (q (q (q (q (w 0xffa6fcc821074a 0x2e23edc72f0fb6 0x144c29c4dfb8112 0x19d40d9861c9bfb) (w 0x38062ff861c9bff 0x31ca701c5ff0c35 0x4643e64c7384ea 0x3bc3e64e058226)) (q (w 0xae464d8b809c0f 0x2cf63338b3c9937 0x152265dc3f31975 0x13c0f54e098842) (w 0x38360df83069c17 0x25bc083810b0e75 0x18c2707c7f908fe 0x384e2a48e119482))) (q (q (w 0x2c7a70aca410c69 0xed4395872918e6 0x38661f98a909c2f 0x14ca70dc5fb0c8e) (w 0x29e270ec569080a 0x36c443e4a798aba 0x27d454f8bd69b63 0x387e13281ea97af)) (q (w 0x1ac2710c5a90e25 0x2fa438e4e2389f6 0x389e61385289c4b 0x2d2a714c5bd13c5) (w 0x3d46384b4b86f6 0x159408f8a9c9c57 0x381a08fc2b9181e 0x5940ac4a9d81ea)))) (q (q (q (w 0x381e27d85f482cb 0x15e42934e2d8ac6 0x4342a345798aea 0x115c03288a29c5f) (w 0xf741ef84db0a02 0x38ce18b8a629c63 0xb3271ac5ff0d99 0x1b6c3fa4e37855a)) (q (w 0x14cc01885349c73 0x17cc26d84569c77 0xf7c18d88fb00d2 0xf7c7174e3d87ba) (w 0x2a241664e3f87c2 0x390e34b872a9c83 0x3916395827702f5 0x391e27d85630bd9))) (q (q (w 0x101e07b84070a75 0x2582724c5010be5 0x10c431e4e4b89f6 0x393e052817a9c9b) (w 0x1caa71cc2ad1c71 0x394e34a8e518ba6 0x39562fa84cb02f5 0x6e272bc0eb0599)) (q (w 0xde43894e59849a 0xf8c1ef8cde9cb7 0x397e1bc87109cbb 0x14da30cc6190a71) (w 0x17547274537880a 0x39862eb872a9c9f 0x1c3a6d5cda91b55 0x19fc3738e6386ee)))))) (q (q (q (q (q (w 0x38c67188e4a9ccb 0x208a725c6e7154d 0x2c244224e679232 0x39a63738dc09613) (w 0x2112735c4eb0be9 0x1ea41664e6d8e96 0x15945294e6f90da 0x39c618c82dc94a7)) (q (w 0x802739c7f50f6d 0xa9410c4e758f1a 0x39763258e5c9cef 0x2c3a52dc6db14b5) (w 0x1fd273cc84f0fe2 0x162c2f74e7b855a 0x162c71e4e7d89b6 0x15ac2b78cff12c2))) (q (q (w 0x38f62d3853a99ff 0x259471f80e91475 0xf842b2856b12d2 0x15943674e7f87ba) (w 0x31f608d8c7c9d03 0x3a0e2a980510aa9 0x3a1608d843d0ab1 0x852743c35313e1)) (q (w 0x46c2ad4e89854a 0x3a3627a85f69d17 0xc642de8a5b1291 0x138422b4cff99fe) (w 0x39c44a481270306 0x29f41bf87fb0d8a 0x162c2cc88c5104e 0x14a429280d701c6)))) (q (q (q (w 0x11e41ef8e7f122e 0x11f423a83dd07c2 0x1fbc40d8a4b12f6 0x14a223ace3f103e) (w 0x11e61ee83e101d2 0x228c3478e311afd 0x25d418c89490306 0xf84717881f0fde)) (q (w 0x375223ec6d107be 0x2a6447d47fb8d1e 0x245c40f884d1cba 0x38fc40d8a4b08f2) (w 0x15bc4b0856b12ca 0x25d6169861c918b 0x1052718c6d90fe9 0x30b271fc6710cee))) (q (q (w 0x157c6704c2d8baa 0x10f42ad4e5d8a22 0x39fe2728470887b 0x1c4a747c6c31d05) (w 0x174452c4c6198c2 0x11040f08bec9d23 0x3a5627785ee9d27 0x17ca74bc37102b5)) (q (w 0xdcc7194e998bae 0x3a7613586a69d37 0x14d274fc5cf0bd9 0x19c46be4ea18a2a) (w 0x3a8e2ff861e9afb 0x14a2752c5c71545 0x1b0c3864ea79c82 0x129c755c5331d53))))) (q (q (q (q (w 0x22c0ae4ead8946 0x3ac62d785ee9d5f 0xbba759c6cf12ed 0x175c2fa4eb5872e) (w 0x3ae628b8e829d6f 0x1b4423e8cff12fd 0x1fbc4bd88c512e2 0x245c57c8893103e)) (q (w 0x38bc40d8a4b08f2 0x15944b483df07c2 0x3acc2b589651262 0x1bd423a447d92ee) (w 0x25a44b2896108fa 0x3acc2b2856b0ade 0x313a23ac93112ee 0x22c05c447d8dce))) (q (q (w 0x4a2498c4f9118b 0xdfc53449719716 0x3ace27286ae99ff 0x1aba75dc6990d51) (w 0x11142a94ebd8d2a 0x3b0628b85549d7f 0x396630f8e590c35 0x19d43114ec38d8e)) (q (w 0x3b1e3738de89d8b 0x34d6307858b1a69 0x14ca764c2c90fe9 0x77c1824ecb8b52) (w 0xe3c13d83ca9d9b 0x35262e98d489d9f 0x1872768c24b0371 0xef41844ed38cea)))) (q (q (q (w 0x3b5e18682dc9dab 0x2b8e18681ad15c5 0x36ea76cc10d125d 0xbc26ddc48109d2) (w 0x344164edb941e 0x266e4cd800b000e 0x2d7c664c3b71991 0xa7c149822f163e)) (q (w 0x15542208db29dbb 0x22c0ac4db38ab2 0xaec16d4edf8b5e 0xa2452f4ee1835a) (w 0x1a4c14686a894bf 0x1162771c71306da 0x3b96645842103e6 0x3b9e24f857508fd))) (q (q (w 0x29aa774c68f0c85 0x1b3a775c39b073a 0x1bac5784eed8ad6 0x104c254870d14d2) (w 0x186c30e82710066 0x17fc5f686710c7a 0x2bc6367856f1dda 0x924777c0330371)) (q (w 0x1b0430e8ef18c36 0x3bce3388a690e1a 0x18c431a826103a1 0x139e2738c9083a3) (w 0x3bd606e80ed0e75 0x3a925e1c0c31785 0x4fa752c59d0a2e 0x283c1774ef78676))))))))) (q (q (q (q (q (q (q (q (w 0x3be64fa89fb021a 0x1c341288331045d 0x8c1084efb8e22 0x22041664efd805e) (w 0x374628b8dd09103 0x295277fc79f1aa9 0x33a40d14a558b4e 0x1e6439c877d0222)) (q (w 0x1a3c4754f018f3a 0x206628288189e07 0x10846458a410a91 0x3c1e2c58bfe9e0b) (w 0x373a784c2431df9 0x6246904f0b874e 0x2e344774d21830e 0x157e2af8da49e1b))) (q (q (w 0xc1a6d2c3f30c25 0x78c60d4f0f8772 0x3c4633386109837 0x295a789c67111d1) (w 0x19c47004f158cee 0x3c6636582de9e2f 0x104a78dcd9d11dd 0x186c2d68f1d836e)) (q (w 0x29a43388eed0c3a 0x193447588e90bfe 0xc6c46d88e30c96 0x23bc23088ef0da2) (w 0x3c8623088ee9e3f 0x19344758f1711d1 0xb4c79088e30c96 0x1b4418d88db1e3e)))) (q (q (q (w 0x60445d4f1f91de 0x2aec47986e7154e 0x6240fe878b13f6 0x236c78f81870316) (w 0x3c6c47086d10636 0x22ee4778f0d11be 0x13f42378aaf08e1 0x18c47188990ade)) (q (w 0x236c45d805700d2 0x23bc47686d10636 0x22ee08682f09133 0x2e82470cb210a89) (w 0x1ee438e48ed8d1e 0x104a78dc3971643 0x9ec59e4f1f8956 0x62c28287f4967b))) (q (q (w 0x3bb44724f21831a 0x23c436d8f211e47 0x43417887b71132 0x3c3446f8e8111ce) (w 0x1c9244cc18b0312 0x38bc36c84211e06 0x238c2828f210b7a 0x3bb42b788e513c6)) (q (w 0x1edc44c88f30d9e 0x43417887bd15f2 0x3c3446f8e8111ce 0x22ea44cc18b0312) (w 0x104a0c4c18b0312 0x76c6c048bb8ce6 0xc5c1b18ee09b03 0x208462c8b5c9e07))))) (q (q (q (q (w 0x22644774c599bf2 0x37e61d58ab09133 0x18fc786c4cf0885 0x3c9677688ee9e43) (w 0x2392793c31d0dad 0x1a5475948e59e4a 0x299c52181889d67 0x239444c88dd030e)) (q (w 0x62618a86d0830f 0x23ac792c5ff0ff5 0x62446d8d210c96 0x23745cc87af0f1e) (w 0x1ea45cc48db9132 0x238a475c89911ba 0x23cc46d8d2188c2 0x62c475886d0db6))) (q (q (w 0x237c4728505031a 0xfcc6904187830e 0x2e643d88a970a52 0x23a444c88dd01d2) (w 0x23bc4728505030e 0x236e2c58b9a830f 0x3c4a46fc3451535 0x1c342b788e307e6)) (q (w 0x1b6429385290b16 0x1ea43d8886d152e 0x62c36780e91732 0x61c4788505031a) (w 0x61e44c88dd11de 0x3c8a0c5c5b10e21 0x1b0c29c4187830e 0xa2e1458be4831b)))) (q (q (q (w 0x23ba44cc4c70bed 0x15a42fb4187830e 0x2a2429348dd89f6 0x61c74088e691c7) (w 0x1ac426486a0830f 0x140461748e58d52 0x23a6019841291cf 0x23ae33b84f50d61)) (q (w 0x2a1a478c5ad18c1 0x1bcc36648f386f2 0x1bce1a080d1026e 0x23ba5ccc4fd19d9) (w 0xf8c2fe4187830e 0x1f061f187c08bfb 0x326a1f1c3e30921 0x158c7484491861e))) (q (q (w 0x22962b488a491df 0x3ab24bec30d12f9 0x195c7734b9b894a 0x21c62d0887098c3) (w 0xe2243dc56910f5 0x16444f343898dce 0x314e18c8c5293cf 0x308264dc48d1b75)) (q (w 0x19346734c218616 0x33b624b8d6c99cf 0x3312690c6491ad1 0x16446874cc58c92) (w 0x126624b84989a1f 0x47a5acc49716b1 0xde4665411f861e 0x243403c88b49997)))))) (q (q (q (q (q (w 0x243403889789ad3 0x12a4256815c9adb 0x2bb62fd8aec9b77 0x186267fc5b119fd) (w 0x1c443898d2b0d86 0x186607c837f0b6e 0x1a6469cc00d1a71 0x105410584630d5e)) (q (w 0x8bc01984ab0376 0x93429a853905ba 0x1b0c36286eb0dd2 0x29f469587130cca) (w 0x3a462db80f906fe 0x2b5a756cec90a51 0x96c19580bd1a26 0xbc40fd82cf0596))) (q (q (w 0x1efc3c9874b15d6 0x2b5e0c381c7055a 0x2b5c0fd82350595 0x71c15687930e96) (w 0x98c39b81fa846b 0x33140e386491a2a 0x344c05e87388e6f 0xb3c30982f10036)) (q (w 0x1e2c54289eb13f6 0xb9423a82ad0f1a 0x71c32481970bf6 0x4c167401b830e) (w 0x11d4156874b046a 0x14243fb40bd85ca 0x200439c83fd0dba 0x259c00b844f093a)))) (q (q (q (w 0x2f442286130c22 0x6c0fe81fb0076 0x1e743ac87e110b2 0x18d46b882e508ea) (w 0x1cdc2fd81c70c92 0x331432c8197055a 0x143c3fb4235830e 0x32e43fb450f8dca)) (q (w 0x34043ec86df07fa 0xff60c3849d0ff2 0x1fdc3978507194d 0x8d41fe86e50a1e) (w 0x1844227849d046e 0x11d405e88450c26 0x331432c8d7105ca 0x18d40fe803b03f6))) (q (q (w 0x61c2fd81c70c92 0xcac1ce8dda817b 0x33dc37d89e1047a 0x206c57c89fd1126) (w 0xfbc1f9810d13c6 0xf8c43643fd830e 0x43c174873b0a1f 0x15144f084230842)) (q (w 0x11d44fa8a190a86 0x1bfa174c18705ca 0xfd4174887d07fa 0x3bfa174c50507e6) (w 0x1084195839d047a 0x34b437d86ff083a 0x22142a189e10e36 0x203454b89f51432))))) (q (q (q (q (w 0x61c28282e90a4a 0xff60ce82ce85d3 0x14141f98ae50a49 0x1cbe0c387da8dcb) (w 0x149c3ecca8905a1 0x1c34387858b068a 0x1f860868bfe8fb7 0x230a4b3ccb502c1)) (q (w 0x169453e4ad78b62 0x125c65c4ca78dd2 0x339c605852d084a 0x1fc454b80d70c6a) (w 0x20ec4218d2b153e 0x3484307818f0332 0x25244ab85fb038e 0x193458587130cce))) (q (q (w 0x61c4a6806912a6 0x131421f8b62884b 0x10944aa8d730c7e 0x12dc4ac86cf0ade) (w 0xc6c47c869914d2 0x253c368830f125e 0x1bac7488679045e 0x29a438986c10d86)) (q (w 0x10961bf895914fa 0x19c462786c10c39 0x33942d8842496c7 0x184a212cca71b1a) (w 0x2a7c3f788411dca 0x1414594880d1026 0x12ac3894cb58bf6 0x27ec4fa8eda99ef)))) (q (q (q (w 0x2c063428b009a03 0x10840948a091c5d 0x17da68ac10d00d2 0x149c450858b09fa) (w 0x38c40d8a4b02fe 0x381a690c5051186 0x15bc69089e30b7a 0x230c0718d15129a)) (q (w 0x141454c88f9084a 0x253c5c6892f021a 0x106c5784d219dda 0x292c4fa8c0b1c5e) (w 0x1a409487610ebe 0x2554367856f129a 0x2564282810d1a42 0x3bb44a780e3125e))) (q (q (w 0x2a6447c84251186 0x3a044a84425971a 0x12a44744425884a 0x151a690c61d15e3) (w 0x10846b8c50d020e 0xb3c73686129bb7 0x17cc27d85709cdb 0x43460f4edb8be2)) (q (w 0x1bfc5968be69dcf 0x18ca77fc6b70d7a 0x97412d8b5396a6 0x3c8e21086309e27) (w 0x4340944f298bf6 0x34f64da8d3c9e57 0x3cb633c837d0e25 0x3cbe2ce85ad1a79))))))) (q (q (q (q (q (q (w 0x1a5c1288efb1959 0x19dc69e85c9159e 0x35247978a310e1a 0x17b2797c6e7136a) (w 0x3cce27d8f318ad2 0x13ec2b485ab0bed 0x41c2138ad49e6b 0x2b560c389e30a86)) (q (w 0x20ae3cb882b0b89 0x151a4bfc97f139e 0x27dc7174f378842 0x11fc2c685249e73) (w 0x3cee0c3873b0e5e 0x3cf608782b505e1 0x292c2c88b3b0a49 0x8cc0d24f3f93fa))) (q (q (w 0x3c160818f049e83 0x17ca44cc8990be1 0xc1a7a1c4f50b5e 0x3b2a7a2c3a90622) (w 0xec46024f478aba 0x3b5e15c8ed69e93 0xf2a7a5c3550dfd 0x368e1cb82ad1b46)) (q (w 0x3d3602180470ab1 0x3d3e37085bf0e35 0x29aa7a8c7e70855 0x3d4e0c385bf0b82) (w 0x27ba7aac7d70795 0x13ac00349ef855e 0x1b1c29c4f5789ee 0x304e0c38c129eb3)))) (q (q (q (w 0x2d3a445c1871115 0x61c0004b4f830e 0x32e60c38cb88003 0x1cd239dc1870e75) (w 0x61c39c4735830e 0x1e760c3879c8e73 0x1e623cfc1870f3d 0x61c3ac4799830e)) (q (w 0x1d6e0c3875a8eb3 0x25ba111c1870445 0x61c68b496f830e 0x29ae0c38a6a9a2f) (w 0xa1a6abc1871aad 0x61c3e54287830e 0x33060c38cc08f97 0x383a6e5c1871b95))) (q (q (w 0x61c7754e0f830e 0x22060c388809dd7 0x3c0277ac1871de9 0x1e1c0e94187830e) (w 0x1ce43ce4f018e72 0x268c0cb89029eb7 0x184424e866e9ebb 0x3d7e0cb85fb15da)) (q (w 0x3d860d187390efd 0x3d8e4a38acf1289 0x1a9a70cc5fb1c31 0x11fa7b2c67709e2) (w 0x1aec3194f678e76 0x3da63df8a9f05e2 0x1a241ce8b2115d5 0x45c2aa4b21839a))))) (q (q (q (q (w 0x19c43584f6b8a32 0x33de2548cf69edb 0x84a7b7c197059d 0x1c327b8c219004a) (w 0x3844654f738d8a 0x5827bbc0e91eeb 0x183a7bcc25304a2 0x20942cb4c119822)) (q (w 0x647b045978f2a 0xf5a00cc2cb059a 0x188a123c251048e 0x8ac1c141b5836a) (w 0xc345a04f61844a 0x3df612e868a9ef7 0x3d9a72bc3511cad 0x1b241a14f7f87de))) (q (q (w 0x4341774f818d82 0x19943874f83855a 0x23a430e46658cbe 0x197c2438f858c36) (w 0x6fc31f44878cc6 0x18fc029863c9f0f 0x3e2e33186611f13 0x3e363fc87dd0855)) (q (w 0x1a2a745c4411d15 0x71c5754f8f84c2 0x3e4e609871c9f23 0x1b5c231856b090d) (w 0x18743538eef0632 0x197c33082290c36 0x3a409444878cc6 0x121e24389c89f2b)))) (q (q (q (w 0x26d27cbc7670251 0xd343ce4487890e 0x184400d8737047a 0x2a144f58a9f0596) (w 0x65c0fd878d0f16 0x249c0e382ad139a 0xf4418c89410cca 0x17ec32a827b0626)) (q (w 0x6e48584870c92 0xb2c1cd823d0469 0x27ec54282ad1f22 0x27ac308878b153e) (w 0x19242fd81970f1a 0xc047058302890f 0x199658486108cab 0xae46788e0b0601))) (q (q (w 0x242e36889c88e6f 0xa8c485801b1391 0x1b5c1898b1c8037 0x80455e82ca9217) (w 0x242a493c197055a 0x18f47c584430aca 0x198c24686610c7e 0x6e230801b137e)) (q (w 0x3d42246c10d1a01 0x1e7c6aa46638e76 0x250601884129217 0x27224dac18f0c39) (w 0x3bbc30d401b8036 0xd1417049bf8c3a 0x273628086a69393 0x2af6028804d15dd)))))) (q (q (q (q (q (w 0x22ca584c5ab0be5 0x336471748b3854a 0x15942b7844299e3 0x382e2888f469aab) (w 0x3d1e2d485111c75 0x3d463c182390eb5 0x11c2459c1831165 0xa40ad4f8b80f2)) (q (w 0x28d41e54f9982ba 0x6c4598958946b 0x165477f8cea9167 0x2d3a4acc35717ce) (w 0x2732675c2af0562 0x22cc154865f0cc2 0x6e116801b0452 0x8a621481111829))) (q (q (w 0x8b636e858d0df5 0x37a2459c3bd1809 0x1a41004c158b52 0x3e763258cb49f37) (w 0x6c32f86610d51 0x197e4fa8f368037 0x2a92330c18f05a1 0x2db422a4f9f81d2)) (q (w 0x283c4994b6d8c1e 0x43452d89339416 0x2cb45944a0b872e 0xb2a7d1c6fb1f43) (w 0x1342224fa5832e 0x3ea61f985289f4f 0x1e627d5c3a907b1 0xbc0dc4fad9982)))) (q (q (q (w 0x3ec61a282cc9f5f 0xbb27d9c2af0595 0xfcc5524fb58566 0x15742f74fb781d2) (w 0x35827dcc5ab0ba2 0x3eee1f98d618b1a 0x108428585bf0a85 0x3efe3ac88589f7b)) (q (w 0x8027e0cb4f0c69 0x13827e1c19304fe 0x44c5dd47a18f42 0x4a25ddc5150582) (w 0xfec3094fc581b6 0x170423f4fc78332 0x3f2e130879e9f93 0x1bea7e6c5630a99))) (q (q (w 0x1a422e4fcf8b22 0x3f4e27e85ee9fa3 0x3f563cc81c50e69 0x3f5e36e85750df5) (w 0x3f66083810b0e75 0x2eaa7edc31107b1 0x2eae086803b0072 0x17cc2f884fd0ae1)) (q (w 0x3f7e0cf86169fbb 0x74c7f0c75b0f05 0xe641c9879c9fc7 0x3f6e1d48fda9fcb) (w 0x222a7f3c5051e7d 0x396a7f4c2d10322 0x3dc5da4feb8b62 0x3fb60168160976b))))) (q (q (q (q (w 0x2baa7f7c5010d59 0x8a20f8c3cb03e2 0xfcc5234229839e 0x1640858128948f) (w 0x34162eb8d049fe3 0x3f6439d84290a8d 0x12c13781ea9fe7 0x3b5676a83bd02f6)) (q (w 0x23444e18e4b1389 0xfe469885249feb 0x3b562eb8ed49a63 0x17042a184c11b69) (w 0x1ae0c1806a8983 0x1e6e3cd88270b31 0x2b3a7fbc4fb08d5 0x11ec2cc4ff98d1e))) (q (q (w 0x166423d842a9ff7 0x3f640c087e71052 0x3fdc02b81290216 0x175c724447b8836) (w 0x175c1de872a8fcf 0x19ac37e4ffd8d1e 0x24bc682895e9fff 0x80412c81d4a003)) (q (w 0x16bc67241d583fa 0x16409442598b3e 0x401602081fca007 0x1bf2803c5b11db5) (w 0xe5c38e50098dbe 0x7f47a081fea017 0x5c2278ade9e83 0x15e42a38129097e)))) (q (q (q (w 0x149c294849b13c6 0x8741cf444f8a0a 0x1ce43e487c706be 0x175c76d435f8002) (w 0x24ac682892c873f 0xd4416847c79226 0x88c3e247c9832e 0x1f9c44e436186c2)) (q (w 0x2b7e00688648f8b 0x19be168823d0cdd 0x32b215bc739056d 0x22726a8cd5106ea) (w 0x3f9c23f500d9c92 0x403e2df85c10db6 0x2b7a808cf4b0cd9 0x11fa56fc0070016))) (q (q (w 0x3f643979013883a 0x40561ef810b020e 0x405e1a7819b05a1 0x3ffa035c03b00d5) (w 0xefc5d04fff86aa 0xacc3ce50198d3a 0x24b47638920a037 0xd24804501d9256)) (q (w 0xfd420e8f66a03f 0x408e1b983daa043 0x190263cc01b18f1 0x350c181502583ce) (w 0xe9c1174d438db2 0x409e00d83030742 0x1c4c69586671a89 0x4e0098d3a9a8b)))))))) (q (q (q (q (q (q (q (w 0x34ee32e865b10d9 0xb42814c78303a9 0x11fa815c191069e 0x8dc10046e18dc2) (w 0x65c3378872a05b 0xab40c889e88cdf 0x40be33f862093d3 0x1524f4c19713d1)) (q (w 0x1a3c65450318136 0x1f7c20e83fea067 0x166441288270f2a 0x16343fc43ff8936) (w 0x16c446747df8b22 0x209e2d888c8904b 0x3eca81ac5b11181 0x11cc7fd4fb3869a))) (q (q (w 0x1ff63fe84e088e7 0x149c294849b0e5d 0x40de1bc83d69ff7 0x32ba337c85f0cdd) (w 0x19c453483450cc2 0xfbc2119020a073 0x401601d9004a043 0x151c01e803703f9)) (q (w 0xac7684037a00a 0x6441ac82d0807b 0x30608780c086b3 0xbbc0e387170a1d) (w 0x16c4468450f85e2 0x15d42cc47178e22 0x12743364d259a4a 0x17fc347863e893b)))) (q (q (q (w 0x40161d587289da3 0x176211805d08b1 0x16742d68d4915bd 0x2b7e00d892d203a) (w 0x2b3a80ec6c10c35 0x43c668503b8d3a 0x24b4768892299a3 0x19fc0dc503d9242)) (q (w 0xe9600d83a4a07f 0x2aba117c01b045d 0x6c5154aaf8036 0x1f0e00d87c29457) (w 0x2c9a579c01b15e5 0x6c40a4b278036 0xdb600d836c902b 0x2d725afc01b16bd))) (q (q (w 0x6c6014b5d8036 0xe3600d838c9807 0x30a258dc01b1635 0x6c51e4c298036) (w 0x308600d8c20947b 0xed2541c01b1505 0x6c60343b58036 0x325e00d8c96980f)) (q (w 0x2b62651c01b1945 0x6c6584ad98036 0x2f6600d8bd89963 0x3282003c01b000d) (w 0x6c6654ca18036 0x29fe00d8a7e9997 0x2a14dc01b0535 0x6c006400b8036))))) (q (q (q (q (w 0x34a600d8d28801b 0x358a6b9c01b1ae5 0x6c6c54d638036 0x360e00d8d829b17) (w 0x36426e1c01b1b85 0x6c6bf4d918036 0x324e00d8c929aff 0x364a62cc01b18b1)) (q (w 0x6c64a4d938036 0x2f8e00d8be2992b 0x2c121d7c01b075d 0x6c6a74b058036) (w 0x385e00d8e169a9f 0x297a77dc01b1df5 0x6c7714a5f8036 0x3b7600d8edc9dc7))) (q (q (w 0x34e27abc01b1ead 0x6c5a24d398036 0x2d1611982868037 0x692820c2b310d9) (w 0x8f433641a58476 0x410636f9040847b 0xc1a821c00710c9 0xe543ce50458232)) (q (w 0x12fc775882aa08f 0x41261ce8f529dd7 0x412e003800d1071 0x20ca826ce49113d) (w 0x2c42a504f801a 0x297a828c007001a 0xec41ec83d506c6 0x415634286aea0a7)))) (q (q (q (w 0x1152719c3711c65 0x325a82bc4bf0976 0x3cda82cc2a31042 0x75c5ae505b9466) (w 0x410e0059042a0bb 0x6a4762505f801a 0x199c38182e09d8b 0x1c0e30f86230d92)) (q (w 0x29c61b98d9314e1 0x364e003800d0f99 0xf6c1ea83a114bd 0x328c52f83cca0c3) (w 0x390a1e6d06106ce 0x17ec3085061877e 0x41961df822ea0c7 0x742833c0e91225))) (q (q (w 0xec2a350699a26 0x1c005904ea0d7 0x6411983caa09f 0xd3c3ce40198596) (w 0x2e8c602506d868e 0x41be21185469747 0x3912838c5fb0c25 0x3a44904e45877e)) (q (w 0x41be088906ea0e7 0x8423e3c6f50f8d 0xc041da81a70532 0x2d7c53950758086) (w 0x2922539c3bb076a 0x164441550778206 0xdb451850798aea 0xa3414c822ea0f7)))))) (q (q (q (q (q (w 0x41fe09a822ea0fb 0x409a840c1ad1ef5 0x8ba841c2e3034e 0x2a9a842c3b90766) (w 0xcfc60650878d8a 0x3ace83e8eb2981b 0x2192844c1a71ef5 0x924389508b8016)) (q (w 0x40c15c8c0ca11b 0x423e1fd8734981b 0x424634782990d51 0x412a6c9c00b1b25) (w 0xe8411750938016 0x3b3436488fc8743 0x425e15c8ecca12b 0xb7284cc25f03a5))) (q (q (w 0xe3c0bd5087a10e 0x42761a1822ea137 0x427e56c90851529 0xa5451550a186fa) (w 0xd9c52f8c96a147 0xe9c1d050a586ee 0xe9e2c688608743 0x1cea7bfc3f51efd)) (q (w 0x113a853c0db01ce 0x14a2854c52907e6 0x98c34550aba14e 0x11fc0738fd8a15b) (w 0x17ec69850af8b1a 0x421a858c9eb1496 0x8ec165508786fe 0x1c747be83caa167)))) (q (q (q (w 0x42d627485f29efb 0x42de8428b33045d 0x2c9a85cccfd0795 0x328c1ea50bb8546) (w 0x42fe39a87dea17b 0x14a429280dd01da 0x108460c854281bb 0x4076338901c81db)) (q (w 0x9ac7b250c19bd2 0x150a7b2c36d11d6 0x8e40d15015a02a 0x43166c883d6a187) (w 0x32942ca835d1849 0x3b5e5af8ed6984b 0x2ddc5af90851b9d 0x25e2863c2b905ba))) (q (q (w 0x322a864c1190226 0x24a2865cf371482 0x3c8432050cd8312 0x433e07188d49e43) (w 0x29cc18081d71dad 0x3cda539c2b913aa 0x248c4b58a2d1482 0x38c46c4a418896)) (q (w 0x433c06b90c69daf 0x434e089800ea1a3 0x4346866818921a1 0x44c180905d105d) (w 0x417615c8119210a 0x1e6a785cf0b16b9 0x2d7c84450d58936 0xc1c844c3b9210a))))) (q (q (q (q (w 0x3d44bc81dd2192 0x256286bd0c701de 0x2ddc84f49598db6 0x17ec4ac89d305ba) (w 0xae486490971382 0x14144be8ae3136e 0xd5c5aa495991aa 0x41f477e4ae38db6)) (q (w 0x323c56c836b03ae 0x2b8c4e982b92192 0x2a5484e436b8a0a 0x69c062908518f2) (w 0x42846478f7b01fe 0x274c15c851f06d6 0x256428288d515c6 0xc121b5d0d121ae))) (q (q (w 0x3d44bc81dd20ea 0x275415c8a7301de 0x25f4864495986d6 0x1cb24bec2b91492) (w 0x2a5c2de8a9f110a 0x16545f38bff101a 0x14141a28ad913a6 0x75c0ef89c1191e)) (q (w 0x3fc1de8301037e 0xae428f81030186 0x25644be8a4911aa 0xae4868836b13aa) (w 0x75c844830086d7 0x2022396c2b916be 0x77c42a8e190daa 0x46484288070602)))) (q (q (q (w 0x42124acc18f0a0a 0xdaa4bec2ff1e12 0x2b64435436b8312 0x277c864486b85ba) (w 0xae48414a7386e2 0x2d560d383a0952b 0x3bc4bc81dd0609 0xdc44ef8a73152a)) (q (w 0x2562539c2b912b6 0x2df484081a70572 0x1cb607a80ef0e5a 0x7745be8b55105d) (w 0x2e0463b830516be 0x431c07780f50e5a 0xdac15c90d114e6 0x256682c895a8e5b))) (q (q (w 0xb745bb81ab20b9 0x2532539c2b9169a 0x25742ca8c1f0daa 0x75c0ef8ad912aa) (w 0x3fc5b9897d0602 0x147c4618a730186 0x25f608189590572 0x2ddc5ae83a11b9d)) (q (w 0x3c2a539c2b91ce2 0x2dcc07f4a958572 0x25f453980c3152a 0x293a4bec9590a3e) (w 0x2a5c44286ff0db6 0x2b644ae859517ce 0x8ba527c505068a 0x69c30080c91686))))))) (q (q (q (q (q (q (w 0x2dcc5be9081105e 0xb94461886b149e 0x77463b8b81212e 0x293e15c8959060a) (w 0x2a5481381a716f9 0x1cb44ac897d149e 0x433486882b906d6 0x1cb60d48b8286d7)) (q (w 0xc3618a830d1251 0x19445a436b86d6 0x136c46386e509d6 0x17d42c5859f0b5e) (w 0x15c450585bd0be2 0x25f64c6853d0a3e 0xd5c2ca8fa11605 0x30c0218120949f))) (q (q (w 0x429a539c2e3042e 0x403c57c852920de 0x14143db87bd1496 0x2d0e1598f52952b) (w 0x2d5683e8d6d0431 0x2dce0f781350196 0x12c404b80791ced 0x31e65b9815702b6)) (q (w 0x373e137826d02f1 0x39c646a90cf15c5 0x2634527897d11a9 0x60c6b4497d8a0a) (w 0x7bc5af828d0432 0x39de6dd8418949f 0x4846b6805108d6 0x2dcc0d38c790186)))) (q (q (q (w 0x13ec52789df14e6 0x180c29e851f03de 0xb746e78b5e94e7 0x48415e80c30196) (w 0x282c2de8a73009e 0x39c44a1853d12fa 0x25f61b589590a0a 0x231a539c6930c7d)) (q (w 0x3d0c2748b738b3e 0x14a263cc5f50be2 0x16f463c4dcf92e2 0x14f428f85711416) (w 0x2d7c5c38a4e9e13 0x4d40998b54949f 0x39dc7fb4b5583de 0x3bc6b68979157a))) (q (q (w 0x9cc1e082bb05ba 0x7bc5aa817502ee 0x1c54301851f13be 0x282c2de8a4f0786) (w 0x423c29442739286 0x10a43fa90a7056a 0x2d5652585050bf6 0x27040f08a6d12f1)) (q (w 0x2be43fc854716aa 0x1edc3de8d0f201e 0x277c13981bf05e6 0x16f42df85c1149e) (w 0x1414784810d1416 0x250c1cb86db08ea 0x1414738897d06d6 0x13dc463427392b2))))) (q (q (q (q (w 0x15c463c495989d6 0x25f629e851f0bae 0x3b6c7a18c9b16e5 0x8bc58f8cc8949f) (w 0x2e1e2eb8a4e96ab 0x1bd4301853d0a3e 0x231a664c27313aa 0x17dc2e985c90b5e)) (q (w 0x3c262808e7798f2 0x3c2e27e829718d9 0x235270ace151c5d 0x414c4ad50598302) (w 0x332413989d520b2 0x332628085f684e7 0x35ee37485d51af5 0x3b6a82ec5d5118d))) (q (q (w 0x274c1bf8aa71af6 0x41d61fc879a9af7 0x17ca840c5d52169 0x1a6435644a7894e) (w 0x42262d88d7aa107 0x274c29e851f20b2 0x141482d8b28a11f 0x425e74d895aa0b7)) (q (w 0x9cc847909d93a6 0x10846b4898c84e7 0x2752847c2f50306 0x270484783971cc2) (w 0x6fc00d827104da 0xdec146821b0426 0x423e0f78b5f06d2 0x84c84fc04512f1)))) (q (q (q (w 0x277c83e80ef0436 0x6b48478ee105c6 0x1d9457c844e93bf 0x3b863db87bd1496) (w 0x250c28289df20b1 0xdac4a1810d136e 0xaf466349df84e6 0xb8c62d82db0c42)) (q (w 0x2d5c37f8667068a 0x414c4ea4cc78a3e 0x2a5c4428cc70db6 0x2354867859517ce) (w 0x26dc0d685051c66 0x277e4ef895b04e6 0x256c1cb8ee105dd 0xaac36289d514ea))) (q (q (w 0xb8c16d8a3101ae 0x8ba663c5b106fe 0x3fc33f8efd04da 0xf4c36282bd0e1e) (w 0x3c0c52f82e305b6 0x331c82c895b06e6 0x6b44a184750a3e 0x8ba663c9d3136e)) (q (w 0x4346634e338cfe 0xdac4a1827313be 0x277e82c895a84e7 0x1bfa663c37306fe) (w 0x1a746ea4efd9f42 0x27d40868f369e07 0x141421084550fd2 0x29345478c3a9f43)))))) (q (q (q (q (q (w 0x9ce3688272949b 0x85a547cd2f05dd 0x1a144084217837e 0x20462108f2908aa) (w 0x11fa61dd0ab08fd 0x1aec48c4d2fa14e 0x198a829c8171233 0x27d41798e2f0082)) (q (w 0x434422883b0f7e 0x42863db82eea11f 0x2be4094806b1c5d 0x208a035c10d0eca) (w 0x421c46450ab9f2e 0x3c7a843c0d701c6 0x3c7e30f861d0062 0x431e21481cf05e9))) (q (q (w 0x1b8c1598de31a8d 0x1ac3de8cd29bc7 0x106c71750cd8e76 0xfe424f8e26a1a3) (w 0x282c54a82f2a1af 0xf6a86cc10d072e 0x3cda86dcc970492 0x246c491896b1832)) (q (w 0x85e0c78216a1bb 0x437e2cf85af0019 0x18440d873b201d 0x248c86e8f37218e) (w 0x2a54668810d0a0a 0x2a561cb8a0b1236 0x9cc870c6d11251 0x3dfc3df8cd284e7)))) (q (q (q (w 0x141479b90c71046 0x42ec45f50e3821a 0x439640d8a4b17ba 0x1492613cc270a49) (w 0x39f47d04d359a6a 0x26342b883f320b6 0x39f6086853d0a3e 0x2a44294801512e1)) (q (w 0x1d3c85390cd07f6 0x17ec2c887df08fe 0x56282810d218e 0x19a450c90411f25) (w 0x1494613880d0cd6 0x43327c9c6db0bf6 0xfec23f8751214e 0x112c00a8f9307f2))) (q (q (w 0x16fc2e085bd1cfa 0xe5c08690c7140e 0x35ec46a40158a0a 0x147c82d81810b16) (w 0x318a3a8c10d0a7a 0x35ee4638c638d32 0x1ba433b907d045e 0x2acc38887130dd6)) (q (w 0x16c482c4ab389f6 0x1d444c68ab31cfb 0x11d400a89d3198e 0x250c0f7831712b6) (w 0x56139831b06d6 0x23523a8c2610e39 0x3e4e2b8818118f2 0x281c2de853d0a3e))))) (q (q (q (q (w 0x3f7a7d0c10d072e 0x36b27efc3550df2 0x3df434587cf0396 0x38ba6d6c3970e3a) (w 0x1efc40e82f30082 0x36b47bec895111e 0x39c853908f1fbe 0x281c2e0850501b6)) (q (w 0x3f7e36d810d072e 0x4a47178bab0855 0x20343df876713ea 0x14147ef8529102e) (w 0x4341cb8a070b82 0xbcc7c7871c9fbf 0x148c03587bd1126 0x1f744338fdf07f6))) (q (q (w 0x11fc3d3874f0efa 0x141436d85910fbe 0xe5c50385bf0b82 0x331c559406b821a) (w 0x112c2c5806b13a6 0x256c4a180151f42 0x9cc0f7831b062e 0x3d4a035c36b08ea)) (q (w 0x33e47a582610cd2 0x2214179871d0df6 0x203454b87bf1432 0x1d3e36d8397102e) (w 0x1aac20d82070c85 0x32dc57c86671c5e 0x67c17987b70f7a 0x1a1434583550396)))) (q (q (q (w 0x4340f7871d1b5a 0x219c7be86db072e 0x11fc3d38781214e 0x14942938dd307f2) (w 0x170423a85050e9e 0x256c1cb8a070b7e 0xdac4a1810d062e 0x81e139831b1382)) (q (w 0x4164103908913a5 0x547d084fb00d6 0x14f418b895b0a3e 0x9cc18d836b1286) (w 0x56139831b136e 0x1ae82c897d13a9 0x147c37a8b8720b1 0x275418b895b0a7a))) (q (q (w 0x2a9c82c42078636 0x256c10389d30dce 0x81e18d89d5062e 0x81a345c137118d) (w 0x41ba00ac273002a 0x81e2828b291466 0x1d3e29290530c25 0x219e3db8d1b184d)) (q (w 0x162c29e851f1db5 0x415a4bec31b0b7a 0x3a22519c41d1e72 0x2ace0f788b51ad2) (w 0x2e1e2828a331055 0x22d2613c6431381 0x15c47848cb78306 0x2aca663c53d0896)))))))))) (q (q (q (q (q (q (w 0x1efc17981bf0306 0x346e29e839e9567 0x60c13d8d690429 0x14a26d6c1ef0796) (w 0x2752744c129002e 0x162c4be8a0b1a36 0x250c18b895b0a3e 0x112c7c9497d8636)) (q (w 0x256c2de851f0a7a 0x275268dc31b062e 0x147c68d8a0b198e 0x250c18b895b20b2) (w 0x27246d64cc78636 0xbcc17781bf0556 0x1c0a68dc7d70f7e 0x205c443852507da))) (q (q (w 0x205a381c1ad1a36 0x1c0c06b85271566 0x256c0d6810d0a0a 0x231a381c31b062e) (w 0x3d0c395859f0d2a 0xaf47854ab39db6 0xa2c5af8b5505c2 0x7bc45a8d6909fa)) (q (w 0x147c2de8ab28517 0x346e4ea838f0a7a 0x2ffc06b81830515 0x1c0c1cb89d51a36) (w 0x4344be8cc7131a 0xc5c4ad9059035a 0x4162145c31b1286 0x5414589d319fe)))) (q (q (q (w 0xdac18b831b12b6 0x108c60c401584e6 0x3064717428ba0de 0x429c23f841d0e07) (w 0x164409385050516 0x24b24bec5230b1a 0x17bc2de85d71416 0x15bc0c1889d09fa)) (q (w 0x11d44be8c199236 0xc7448a836b1226 0x162c00a82731252 0x28cc03090be998f) (w 0x3be4669812920de 0x20343df876713ea 0x14141f98c2b102e 0x331c60c8921021a))) (q (q (w 0xdac48984750b16 0x9cc494831d122a 0x8740cf4c19802a 0x1e1c179874f03a6) (w 0x1ce43df88410efe 0x2ca410388171026 0x81e28283f320b6 0x22743a7c4fd0be9)) (q (w 0x331e494856f0306 0x246a68dc56f1c0d 0x39c1038dad88c2 0x43423a8e0781b6) (w 0x24a41b5891303de 0x1841034f09802a 0x1d9c48d8cd30252 0x16f440b8cc70f7e))))) (q (q (q (q (w 0x30647848bff0a4e 0x7bc08684750a0a 0xc7448a836b1226 0x5449082731252) (w 0x30660c1900c840f 0xc7448a8cc78b7a 0x9cc00a858b1252 0x1efc3338a8e9e13)) (q (w 0x3be44118a271076 0x2a3e08689e3140e 0xdac48985231e12 0x162c00a82071242) (w 0xbbc35d90d68a47 0x15d451987bf0f36 0x30ac0c08a8f102e 0x2484086850507e6))) (q (q (w 0x11d42918dad0b16 0xc7448a836b1226 0x54494820704e6 0x4340f78e068a47) (w 0x16c47244a339252 0x16f445f889d151f 0x28cc5ff81810306 0x11d4103892b0a46)) (q (w 0x24541b58913021a 0x24841398929063a 0x1a3c5204207802a 0x1cac6d686850a0a) (w 0xe3c1cb892d0bae 0x244c0868921040e 0x24a418e891506d6 0x4342103c01504e6)))) (q (q (q (w 0x2034291cbed13ea 0x14145c38529152a 0x346481e4a338896 0x4a402d8f7f0b82) (w 0x208c40f8767109a 0x141451990211c5e 0x28ce0df8603021a 0x1f1649681830f89)) (q (w 0xbbc35d8a331416 0x25f47708cd305e6 0x16442c58603021a 0x25f64948dad0b1a) (w 0x1f12519c1831139 0x1f162c5897d072e 0x25f62de858b1831 0x2b3c520c2751df5))) (q (q (w 0x34663738b87997e 0x19fc2eb8e691961 0x25f4503892d144e 0x1f14495858b021a) (w 0x244c18e8915040e 0x24a41b5847504e6 0x1b9c602497d802a 0xe3c1cb892d144f)) (q (w 0x11d43e2892b12fa 0xc7448a836b1226 0x54494820704e6 0x20340df85228f8b) (w 0x141429290d9152a 0xd485345238896 0x199c1028b571e42 0x248c2ff8e030c3e)))))) (q (q (q (q (q (w 0xfb41f790e308fe 0x11d428286db0a46 0x24a4103831d122a 0x16fc2e0844b0f8a) (w 0xdac489810d140e 0x148e29e8273002a 0x187425181af0825 0x25f638686c10c36)) (q (w 0x2a560868cc7140d 0x331e0c085b1117d 0x244c291892b152a 0x24a418e891506d6) (w 0x25aa291c01504e6 0x38bc0df841b17da 0x20343df89f505e6 0x28ca54ac10d102e))) (q (q (w 0x384479b4a338a02 0x1c94491896b0d0a 0x112c36085f90bfe 0x1a5486f908a9c0f) (w 0x187c10581af0d5e 0x28cc60c859f0b5e 0x112c54a852507da 0x245449685050bae)) (q (w 0x2cac2eb8e07063a 0x24a4496810d0a0a 0x112c2918a950a4e 0xdac48982730a0a) (w 0x148e3e28207002a 0x22fa703c5b10be1 0x148c6d64e118302 0x32b2291c0151252)))) (q (q (q (w 0x3d6a784c3ed1d8a 0x27d4442906f1e96 0x1492785c80d152e 0x36c0738f0b1e12) (w 0xe443e284750a0a 0x246c36c85d7072a 0x24ac10386cf0ade 0x24b41c78c050dce)) (q (w 0xdac4898523072e 0x9cc494831d122a 0x3c0c6584f09802a 0x307c59789230352) (w 0x1b9c48d892b1e12 0x175c2b786c10db2 0xe5c49686cf180a 0x81c3e28523071e))) (q (q (w 0x24541b58913021a 0x541398929063a 0x81e6c48cb0802b 0x3aca139c5af16e5) (w 0x3b6c5598273076e 0x100c311436b8bae 0x174c46345238ce6 0x16f462e47c58b92)) (q (w 0x167c86f90429567 0x8bc00d8a72965f 0x417a5b9c6c10dd6 0x28aa6c4c59d0b5a) (w 0x3ace38783d50cfe 0x206440d8a4b1d59 0x17ec1f985051e6e 0x14a416486129d5b))))) (q (q (q (w 0xb2652589eb0fea 0x292c57c906f01b9 0x281c3db87bd0b82 0x3c0e156839705de) (w 0x107452d8ac91625 0x3fcc6304ac98b82 0x34444f182b10b82 0x389c40d880d033a)) (q (w 0x141416485291522 0x2c4e07485fb0db6 0x2ec7fb80771ad9 0x7bc2a38ff30836) (w 0x18346eb4d1192ee 0x1d2c4fe860d85a2 0x3c261a988231036 0x3c244f18d111f91))) (w 0x163458983ed07f6 0x14140748b370a56 0x1b6c00a835312ee 0x1627)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,10920940888539839766533),(10,6235476935654773530676),(12,3568538476257635046128936893837132156448686086),(13,1040433780048076967),(15,130868728892618215167950853),(16,62871669684270893469147278),(27,846840451219166216171825692679),(30,98967322140813),(46,99135754523020228232028167),(53,9150485849760483418177),(76,8154397711225463095432),(83,8191282194922742087814),(88,792713258406576263),(94,59488956659663841706005026728650768388),(95,1270064574820999191),(96,1062178850868946647605405974547),(104,100067639189659),(110,56494725384528362084999568864028565510),(118,257522661479593917990119702536),(143,1121514516997644423),(156,9224371956933029240979),(175,7564052382712138514580),(178,8228238735114278961292),(195,28317776298909169624835092882556359134184931999748),(196,16711606441),(197,139104999669917),(198,1130524467044843668),(207,10773132750418941878276),(208,10773348927599370633253),(209,10773348923201055662084),(210,10773389486384832880644),(218,1062975419295572101),(232,7261830578286269596025549368918022),(233,10847144907794660253702),(234,6004321182859828938078344638955526),(248,6491138615640223706682639711019045),(252,9187550532427432124542),(259,17114579116),(267,828755249295843365),(273,1806001728584532012),(275,8412562077158187901096),(276,108211478896886720403791879),(278,1711436585126027349),(279,12483674284),(282,886396201694690895436865437737),(286,1639370194458083389),(290,1035950524204638342),(291,130305081458861),(300,995408780232728640),(308,936862533826240647),(313,136354274590877),(323,32038895664264827462058000),(325,257517825333530543611818606599),(333,106115355779217),(347,163425616602537183589726994436),(354,1481731012152557588),(356,8458066893528130193255825274339381),(372,2576175541549289389421073097367607),(378,2109625640725028670359478737354774),(390,101717107875892),(407,126941712344346214680379418),(415,1148524020133961878),(416,124258908332187),(428,11363433064927097757716),(431,171513280357348424658407929239340079693828),(432,307041168638452088749129302044),(437,77078171549380051805216925),(438,139100905914525),(451,1135012671898681500),(452,77078282130749907755303060),(453,1135011022027219100),(454,918843738142515350),(463,1148554259187024084),(464,106115691372716),(466,140200686117036),(467,20771439044079435217917081348699865134),(471,1148557006153908407),(474,140200551833772),(486,1139516820946346153),(497,224307217989731),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(510,11363649242107861958661),(511,168797668292200872429664898447055129903108),(515,8117540287063193264261),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1026937276964839556),(530,1139547607808778304),(533,12027736546106405347334),(534,12027736550504854511622),(538,1040449725718405270),(539,8191327264457543311495),(542,8191322758109539254407),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(551,56831393532348857358355310152226357268),(560,2040009),(569,1567320846287626268),(570,1491011),(572,186922681524277),(573,209539237027719038281127470532651624280885877308293124),(574,140204712960188),(575,15053020595190753755202),(577,112709740839044),(579,89767428043307229095829545),(580,113809252466820),(582,1860038328989442086),(583,120406322233476),(584,1121500773102297223),(588,15385052987366054699085),(590,1639370194458026028),(595,130307027861709),(606,13208337187768711651407),(608,115465033918169381509677135),(627,8781650092015966797969),(647,562214267069036816479660004715971211501590),(654,981902380739747986),(657,125907840344228),(661,309521885785468468857410125844),(667,8449581680390569533588),(678,120960776331472),(680,122608969900183),(683,7969961829224622252167),(687,968391031363379333),(688,16711868629),(691,16711868617),(694,136903493492920),(700,1531276106215890964),(715,262471399174598936929398964252),(766,222108194734179),(768,15436906723),(774,63144577091463314462817813033094914068),(780,1139536614101786781),(796,309517654545131344502293340220),(810,69520245219352135872135336),(815,15237474523479968129046),(816,1387199398966370324),(817,252563344724350999821138575364),(818,267426484283635801780595769380),(822,1639370194458083372),(823,67797849085458154250345060816981925908),(833,1135037413527748780),(837,1117005970977038491),(838,1648386740299874350),(848,1144045712428351662),(863,1927607717301207090),(874,16711753912),(880,123315119627687931564097602),(882,257522056942897136030431387656),(889,628949710622483078592865738907),(897,257517825333530544712203034632),(907,9335178527660330237980),(918,1139536614974136489),(919,247610980104290664207699984388),(920,1135044007576961088),(921,129659803073003585993244677),(922,1787965337157812228),(923,569510755752662843269804572840),(924,1823994134176776196),(925,1842008532686258180),(926,7748447747163028619411),(927,15385147558008749203476),(928,4612100396326377136148),(929,31133308234815862091358230),(930,124824616366432827151122451),(931,562996686222671901),(932,126033542186047456325828627),(933,3547445),(934,106115489980583),(935,122060287844497),(936,14093884496541143916583),(937,3219725),(939,3318029),(940,1751958533056086060),(941,1769972931565568044),(942,126035017979635242799349786),(946,3514649),(947,3547417),(948,3186971),(949,3219739),(952,3318043),(953,3350811),(954,3514653),(958,3252517),(960,3350821),(962,3252519),(964,3350823),(967,3481897),(969,3547433),(970,14352044320389790793794),(971,14499618272979467206722),(972,1783483730447679532),(973,307041169708493860410606764060),(974,1819512527466643500),(975,1842030525603495980),(976,32039854998555396720312336),(979,14942340130748496445506),(981,8117414164280441471109),(982,1117010918041362486),(985,1535774205868941348),(986,16711688375),(988,3137847),(991,3547447),(992,218259904036963),(993,8523251547150365327510),(994,140204377366732),(995,1139509670227394612),(996,93091014645392451370721300),(997,38085074315869460290191404),(998,756685010740740136),(1003,3547457),(1004,1535760461839237140),(1005,626473226449374387265144651796),(1006,3252551),(1007,119688268305299409180672066),(1008,3468402264857574301716),(1009,14462706768234515324934),(1010,3252585),(1011,17114562705),(1014,3449161),(1015,3481929),(1016,3514697),(1018,1878068121400131634),(1019,1945622115810689074),(1020,14610298737421724516418),(1021,140204444541154),(1022,1824002384541089808),(1023,3318111),(1024,1639378441399271473),(1027,1026900988382969956),(1028,900800198816596040),(1031,1878051627853299732),(1032,7261914798103529965190195475718212),(1034,1135037963283333292),(1036,31133566489239492302766102),(1038,3449175),(1040,106115221594285),(1042,1139536064882180124),(1043,1139532215181967388),(1045,38085074455495893286748226),(1046,954843394345042004),(1047,864771401797632064),(1049,1134987379439861884),(1050,1143994578694602878),(1051,963850593599782998),(1052,819735405523927094),(1054,1603340298196131908),(1055,3449189),(1056,3481957),(1059,2941225),(1061,3449191),(1062,3481959),(1066,1035908187637710950),(1072,274854729019115366590001463342),(1074,810728206269186100),(1075,566247805244005390043479086029378488295446),(1077,475426708082689692630238068884),(1078,1860053722890649650),(1079,657604719426961424),(1080,1139531116745236680),(1081,881506399244266231986032812052),(1082,107598382910851808959569961),(1083,1139529467276443796),(1084,126034354072493372836585513),(1085,1139527817203187846),(1087,936843839980814476),(1088,51177427936563469212387987540404125700),(1092,3137845),(1093,51177427936563469212387987541813526534),(1100,14765719759),(1106,125908377215112),(1113,17114808503),(1117,8744788131814651240580),(1122,7674768869354344947848),(1123,136354073264332),(1133,1531345382561980498),(1134,14765695177),(1135,139102985756733),(1136,28412966863738020437475350),(1137,1391662868097286164),(1138,1144044063160664238),(1139,14497276049),(1140,954875284611965093),(1141,16980222128),(1142,140204712976574),(1143,14430052487),(1144,139102718107836),(1145,139101979811997),(1150,1040455772025577641),(1157,33551602663459632861003820),(1164,1950113068638199830),(1171,257522055762161382530610438152),(1176,923334691171475592),(1177,115759333124481663594061846),(1184,954875284611965077),(1189,626466878999079603339101806748),(1196,136354073288849),(1201,15973785805),(1203,68916889132195395157598356),(1205,8486403092793753395252),(1207,983027757818548728225922727940),(1208,187468209094664),(1209,9371972920119111884869),(1210,8707894651363075236021),(1212,136349240836228),(1214,626468994951359376459520606377),(1215,9371513495230343659596),(1216,122060556402895),(1229,981901280825409620),(1236,981902380337037398),(1242,129757741858853),(1247,8707894651362471149736),(1252,815249400095998013),(1254,15973843089),(1256,1144034165945630846),(1260,12618036868861838114889),(1261,828761848849604741),(1262,855785096552554646),(1263,16644571292),(1264,1720444885033271358),(1265,1540282755446382614),(1266,779213455781740692),(1267,1878069770868924493),(1268,3456788386828252150479121295447848218536230916),(1269,3416421),(1270,108313439240333),(1271,1387155418501308469),(1272,1387155418501275701),(1273,9408812373322977894598),(1274,3383639),(1275,2810185),(1276,255044061059611549399232200712),(1277,3383607),(1278,3416445),(1279,140202498261199),(1280,131401304367238),(1281,130857387319462),(1282,140203706269907),(1283,38386863152510234679238678),(1284,2810137),(1285,4686035996358532931639),(1286,122609238179892),(1287,1540282755446104086),(1288,9335115471769868869780),(1289,1396149973036736534),(1290,140204712829133),(1291,1531274456680013844),(1292,3383679),(1293,846776246285262988),(1294,118211393167510),(1295,7969952822025367224453),(1296,7969952822025367494789),(1297,1387141674136125469),(1298,1387154319325175837),(1299,17114833086),(1300,1067452076055625780),(1301,12953575596),(1302,13208364209916567396422),(1303,977386677893398592),(1304,140204712886460),(1305,114911045230644),(1306,1391648023146627120),(1307,12950091770787864870978),(1308,1148557007965921461),(1309,1544781406935744532),(1310,140203236507820),(1311,3121461),(1312,1139548160719028415),(1313,2548021),(1314,1148519072331514006),(1315,107598235323379625314820132),(1316,1148519072331612310),(1317,3416405),(1318,42040648915320094805684779207956774980),(1319,631425591512791665171691634845),(1320,3449173),(1321,136903627784342),(1322,972894631594926281),(1323,140204713017532),(1324,999917878962102407),(1325,14093884498192558989367),(1326,1270066224088440850),(1327,106115355779241),(1328,8117540287063462060180),(1329,106115490054313),(1330,14765719753),(1331,1387155418165714980),(1332,139103590645948),(1333,262470492037476332793191841836),(1334,846777897163399315),(1335,959370087072440467),(1336,9408978994412817653929),(1337,127008761045158),(1338,1139548159443738805),(1339,139104998891581),(1340,120960709206164),(1341,140202632290488),(1342,1139548159443640477),(1343,1139531664621707438),(1344,9335025395928627650708),(1345,105015844151461),(1346,3416373),(1347,139101979771037),(1348,2793781),(1349,1535756613347213332),(1350,25692699239112873404039188),(1351,139103120367761),(1352,257522057164249056065618214932),(1353,571989054014914226403918659716),(1354,6916868711836144519188162380488756),(1355,3514709),(1356,16711590057),(1357,139102986403949),(1358,6678478045741919027240),(1359,3383655),(1360,139104194699472),(1361,9335052421375286984858),(1362,15384967400829514850324),(1363,139104999612573),(1364,999919524336812174),(1365,1144045712428294318),(1366,130855844028613),(1367,118761216073925),(1368,106115624272041),(1369,140204511649887),(1370,1715904446934171668),(1371,3121509),(1372,1391681012522254396),(1373,11437553318590417354790),(1374,76774980796219570812993671),(1375,1031448573777617060),(1376,1017933926738911410),(1377,972890232944361608),(1378,16711852233),(1379,1387154318989631508),(1380,314474552120465865215484370999),(1381,1724930340168548422),(1382,1071971072939991207),(1383,140204713033950),(1384,38387896201690914952200230),(1385,130855843782823),(1386,3813571725788028250200155760373684982306095108),(1387,1139532214645030940),(1388,139100905971886),(1389,1878069772278267964),(1390,1387141674270367780),(1391,9334863218507514675252),(1392,1711471770639220844),(1393,38388006841633956350369812),(1394,12581147876616525348872),(1395,139102919516317),(1396,1139536614974398628),(1397,1396149973036736550),(1398,107598235332395619655786537),(1399,76774980764688875326193806),(1400,995412079304810661),(1401,828762948898046100),(1402,1126024165750956215),(1403,3121495),(1404,3514711),(1405,1400667318371532822),(1406,140202162528440),(1407,1531278304836354068),(1408,11812069457),(1409,1711437685778513980),(1410,106115221610653),(1411,136902016950439),(1412,122060086575261),(1413,8412616123095850721344),(1414,125909249663172),(1415,12101519016052702871593),(1416,106115624206397),(1417,22655516833573431628334001268171468308580126957590),(1418,1071976571437711533),(1419,130855844028589),(1420,15973613741),(1421,1135037963283595468),(1422,833265998501306502),(1423,140204578291884),(1424,4686022490505305563183),(1425,936857034120347781),(1426,127008760733831),(1427,106115221553309),(1428,12544240884268099321929),(1429,98966516178965),(1430,3121493),(1431,8154388734265127051316),(1432,114860497212360430753120276),(1433,999903583431532694),(1434,8412616116498780954676),(1435,563000536660975669),(1436,8412616117598292582454),(1437,14020088513049064480837),(1438,130849199235121),(1439,1531305793096949828),(1440,846777897297813668),(1441,21103644603738430964414112925221240876),(1442,32038895664264827462000656),(1443,1026930671908069381),(1444,1711498158918287452),(1445,8449437548707872874653),(1446,1121496924677243028),(1447,2150190453584585897409895756611588),(1448,58035080926042198874169384),(1449,886458763938104537795170590758),(1450,9408686253839297642653),(1451,37783433354950489835978772),(1452,114861087508177387602452557),(1453,12101532526851584983081),(1454,106115557138606),(1455,103915996954781),(1456,15385147558010427047996),(1457,139103590383780),(1458,9224371956933029675165),(1459,1148538865957093533),(1460,139103590695076),(1461,2531609),(1462,267426484283635819374929559620),(1463,900805693085909013),(1464,13171443665532405186568),(1465,1139548709937578153),(1466,900812295524917382),(1467,828761849185280148),(1468,1387155418031472676),(1469,16711688361),(1470,1121499673590669476),(1471,92368641007625),(1472,1121500773102297238),(1473,1139536614974136484),(1474,102767144293932920268800020),(1475,1148557009979424988),(1476,1720444882952634419),(1477,2793753),(1478,16711606453),(1479,2810165),(1480,1265559329550417942),(1481,26297162157928486757777430),(1482,563017029335293981),(1483,1950105371452784676),(1484,905320292661993605),(1485,1139529467276435661),(1486,68311540796629758899462181),(1487,13134568226422339821604),(1488,140204713033918),(1489,11438129881047546249238),(1490,9187442420738211446838),(1491,1265540635704983572),(1492,1396146124611698710),(1493,12618969110134265028615),(1494,1031448573777313925),(1495,89464237222577360865640456),(1496,990895282651824275),(1497,7674638263315883761806),(1498,8449599696438547423365),(1499,10920927395334150496294),(1500,1126024165952250003),(1501,117110270566547),(1502,140203706269883),(1503,2535603289261842402432283144724521),(1504,990912327162503316),(1505,122055791108238),(1506,122060220833942),(1507,9298023808193998979227),(1508,113260906021007),(1509,869295895434641583),(1510,1400652473018236948),(1511,17114808558),(1512,990909030103941189),(1513,15973589168),(1514,10920940906132697063462),(1515,124825649627337670324174870),(1516,869299194036658321),(1517,819740899793092629),(1518,1531292598621872157),(1519,16711868600),(1520,1139511872942645421),(1521,139101174431927),(1522,936845491261546632),(1523,12544348966810663755796),(1524,3137895),(1525,16711852216),(1526,127008962560166),(1527,106115624272045),(1528,15348159487672958091272),(1529,1607853794636169276),(1530,972895731106570438),(1531,120411020517574),(1532,972895730301067411),(1533,74961592143371466979074180),(1534,2810153),(1535,3468402264857574031380),(1536,109960826789897),(1537,106115557081245),(1538,17114808510),(1539,106115490054327),(1540,120960776249545),(1541,841868142865338988141386137620),(1542,631405037375569764925911334935),(1543,896317493198864519),(1544,267426484283635815526437519368),(1545,314470321470415540720478142508),(1546,139105000005845),(1547,118760746287240),(1548,999920075635433524),(1549,1071983720276615343),(1550,995397782700515474),(1551,31133234447846165530722324),(1552,12953510069),(1553,139102718107849),(1554,37783433354946641343717405),(1555,1117023562760503398),(1556,12953551032),(1557,841868142126996347231526092820),(1558,1769679),(1559,14497276112),(1560,14497276111),(1561,118761216123037),(1562,120411020517533),(1563,828762948695810071),(1564,8781474434586324025489),(1565,56494339979131811446129349467662991366),(1566,127008760971335),(1567,127008760193063),(1568,1040432681274720431),(1569,8117504253864033755205),(1570,9224227824150620029085),(1571,9408708773487305965734),(1572,846777897163235461),(1573,990895284665163924),(1574,105014636109975),(1575,139105000005820),(1576,1035945576267300947),(1577,1139547607875887252),(1578,1031448570488758405),(1579,140203706310846),(1580,140200686059701),(1581,1022420481855627428),(1582,140204511650014),(1583,1022418282630906004),(1584,15053034108739421585474),(1585,113812943798447),(1586,106115220627517),(1587,1130533264211607716),(1588,2109625640725028683870277619466262),(1589,999903582626168977),(1590,74961075566961964667256977),(1591,9298023808193663434908),(1592,8449437547608159715461),(1593,1076461478293684399),(1594,9408978989464948195503),(1595,828762948898250902),(1596,136354341781661),(1597,13208364209916567396390),(1598,1148536666665402503),(1599,257517220870620737397615394824),(1600,1017928977191755954),(1601,869295895434616982),(1602,96766755176584),(1603,8117414159882394960005),(1604,1148555359906635985),(1605,13208332683068834390054),(1606,1724930340168548374),(1607,846777897163571333),(1608,8781650092566125265041),(1609,77078356174455570743861416),(1610,140203236270257),(1611,106115221553324),(1612,116558702747783),(1613,140204645843151),(1614,102761830983071316857487369),(1615,125909249663177),(1616,9335079428127295185064),(1617,139101174472878),(1618,12544348966810663952413),(1619,139102919237789),(1620,130857387729094),(1621,1720444885033402430),(1622,140202632265900),(1623,9335115476717939490980),(1624,140202632134828),(1625,9298185943824139460677),(1626,2109625644956638050465994297081897),(1627,16644177985),(1628,262468981064678267941168398340),(1629,12544240884268099248157),(1630,8458230325794783761826883509592132),(1631,140204712902846),(1632,1787965339640979460),(1633,64079746868077093224218708),(1634,13208364209366676987945),(1635,1139532213839732788),(1636,14765719697),(1637,9334921800490868252817),(1638,118209647976595),(1639,1116998822943662096),(1640,1396163717401862163),(1641,170428463505427),(1642,139100838273117),(1643,106115690905654),(1644,1396161518378606614),(1645,139102986404027),(1646,140204712845505),(1647,108202698242201285109932073),(1648,9335025395928628043977),(1649,136354408882380),(1650,981897982156210240),(1651,12101519022650443767849),(1652,11437229051169969717255),(1653,2150190453584401461496005454520324),(1654,37783433336941040001228877),(1655,140200686092464),(1656,103374594950228149008785430),(1657,208924121587772),(1658,564567156693471051244407005341),(1659,139101979844796),(1660,1711436584052072507),(1661,136353871487108),(1662,1720444884831576111),(1663,139103590326429),(1664,15237433991081509568534),(1665,959372835784401053),(1666,17114833079),(1667,1603340298196131876),(1668,1139542110049312935),(1669,1148539963723669685),(1670,1396146124343336982),(1671,15385147564608570695757),(1673,13208337187768711176199),(1674,31133049957880832020783124),(1675,6896281739058667973788143892611076),(1676,140204712902876),(1677,16711925961),(1678,140203236393136),(1679,13134568226422474448964),(1680,71335072983983906331623621),(1681,1139516820879220900),(1682,7221399462647875081333182659067932),(1683,968378385771675814),(1684,1139521219596877969),(1685,9335043396581295685780),(1686,210015244607582),(1687,262470492295739762522475110406),(1688,881516070503235683983752314957),(1689,140203236507838),(1690,59157542458167219491669574446014414916),(1691,12101532530700077023273),(1692,981897982156251301),(1693,227056332455986),(1694,1026940575633997924),(1695,10920940921525859852293),(1696,93693780387184392930508809),(1697,945862056898437423727169757278),(1698,7221164283057729943153543209590852),(1699,1720444884026376251),(1700,17114833103),(1701,140204712566957),(1702,113811265822860),(1703,8043748802220925706372),(1704,1148539963723727005),(1705,269902968788186869195566759980),(1706,1121515618052923526),(1707,14905446628855839596585),(1708,127008761110703),(1709,869298094457921712),(1710,1711471770773463132),(1711,1945624866200469566),(1712,1531292598890307652),(1713,140202632290476),(1714,140203706269889),(1715,99135754586070623149162501),(1716,1117003217700716560),(1717,89464348038150891455676424),(1718,9150490364358582894632),(1719,106115624304785),(1720,188022327394323),(1721,1139537714083315900),(1722,1117024114731335884),(1723,1117012568382750921),(1724,136354073288905),(1725,9150566957442380726447),(1726,139103590383803),(1727,140203706155153),(1728,127006881996969),(1729,8412697195593711812805),(1730,1148548762367148230),(1731,2941239),(1732,1139532215585505332),(1733,1148539963455217821),(1734,139101979713693),(1735,1148536114828992693),(1736,12953534641),(1737,981897982156013608),(1738,1130504673687797908),(1739,8523395679381877997718),(1740,959366236432547868),(1741,106115490054289),(1742,16711688373),(1743,564557484106178380711255556244),(1744,936844939492442252),(1745,38385793119740276307787798),(1746,107598235323386772274618404),(1747,8523413684433464918150),(1748,972891882211819653),(1749,68916741666351189388239046),(1750,136901277843508),(1751,7969952822025031950483),(1752,1715941285204705342),(1753,8523395679932774531204),(1754,1720444885033402462),(1755,136903694753973),(1756,1531292598487629853),(1757,923346238124040346),(1758,8117490733720443977873),(1759,114360954527884),(1760,17114808495),(1761,7859141737249454276765),(1762,107599010100150317097787465),(1763,1067478469435760772),(1764,11437445232199360462895),(1765,421967749342159459622661963987299036446724),(1766,936845489248256133),(1767,3136315825084940058632),(1768,1148538315999994054),(1769,1531279404817883141),(1770,1148554810150936802),(1771,14020088513050138124341),(1772,1144052860663316671),(1773,1540287703248609299),(1774,62871669684272543810420881),(1775,122060287893705),(1776,14497210569),(1777,38387453497858540018556983),(1778,1540353673946349638),(1779,1139529467276329108),(1780,139105000005852),(1781,139103590645979),(1782,14020088505352483135548),(1783,1544804499364626494),(1784,963885232645791878),(1785,125907236061293),(1786,125908041703600),(1787,139102986404013),(1788,1148524020201087145),(1789,7674638263315883761800),(1790,990912328840544404),(1791,125909249466541),(1792,129757876101284),(1793,129757876101316),(1794,824251100920053800),(1795,139103120851101),(1796,12618036868861838041110),(1797,139102651064516),(1798,855785096552300583),(1799,56826646987983072070380302455825514500),(1800,98966516015156),(1801,272378244514564324466885181462),(1802,257522661627167870579594682406),(1803,9408839377876499710124),(1804,257522661737839327822798422036),(1805,31133566480230643780583444),(1806,1031445275242807497),(1807,1035925232349929606),(1808,139104060350652),(1809,15839338672),(1810,1616862093402554430),(1811,267426484283635822124312592404),(1812,1540353673946374166),(1813,8449437547608159789189),(1814,14899929289),(1815,1540278906820018231),(1816,1878139039900123186),(1817,1139541013222080686),(1818,1126026915805282482),(1819,1387141674270367764),(1820,126035202730823648683679797),(1821,990910679573217413),(1822,972894631259308180),(1823,1139541011276013700),(1824,1535760461839351828),(1825,140202632265903),(1826,140202632142998),(1827,122060556394697),(1828,14899970193),(1829,140204712566941),(1830,1071983720075485385),(1831,113812205592726),(1832,140203706147006),(1833,17114456254),(1834,999917878425141398),(1835,11363577191111095369757),(1836,8449626707038980866180),(1837,1139540462862344349),(1838,1139528917520589001),(1839,1139548159443738781),(1840,17114710206),(1841,1139548160517480621),(1842,1148557008569901229),(1843,1544768760739938326),(1844,17114833071),(1845,122060287893649),(1846,257522057164172478927826354196),(1847,36875853429412795251048468),(1848,74959156772283884069601345),(1849,1400686560898859058),(1850,15348159470078624301064),(1851,1148554258918539421),(1852,13245217148622695071785),(1853,15385134050509878386741),(1854,139104865722433),(1855,972891332455989384),(1856,2040023),(1857,999917878962176135),(1858,999917878962151559),(1859,11363757346092111814709),(1860,102769025226775806978719749),(1861,1040453574143393927),(1862,14765719757),(1863,1130525566757953671),(1864,1139536064345972893),(1865,1040457422433755271),(1866,999920078052499657),(1867,8117436686676624883860),(1868,17114562768),(1869,139101174407337),(1870,129756332171439),(1871,1148538865755807952),(1872,990910679572709523),(1873,127008962543780),(1874,139102919516314),(1875,25692699239116721896177684),(1876,139104060408019),(1877,9335115471769868869828),(1878,302088503152122026567689216022),(1879,8117490733720444027025),(1880,999917878492373149),(1881,9335178527110910673080),(1882,11437553318590417354774),(1883,17114530000),(1884,999919528296767623),(1885,129756265054383),(1886,140201692881072),(1887,569519521424225367597751271558),(1888,999919528296767638),(1889,8449559153044570308740),(1890,125907236135081),(1891,140204712960220),(1892,126035018141776923609833493),(1893,1139529467276443844),(1894,8523224525002509721750),(1895,1441256895997812796),(1896,140203236565158),(1897,125909249400996),(1898,9408875406123427233942),(1899,1144000075715485717),(1900,864791189852258327),(1901,1117014768144269524),(1902,1148517422661345425),(1903,923324245609709713),(1904,770030744659466993303550083092),(1905,9335115477817450897565),(1906,59489605699247644798192750719882567717),(1907,31133234447846165530992660),(1908,140203236311206),(1909,2150170653798176453410861407985708),(1910,2040021),(1911,887308094182588581),(1912,71335072983966311997833381),(1913,1139536614571540648),(1914,15089819494550180372486),(1915,981889732597473426),(1916,1860038328989499447),(1917,1139548159443722414),(1918,309521885785499995704404811836),(1919,37782326446705681365180436),(1920,252559716987521837668862312452),(1921,11602063187183130730328024352906250278883337609238),(1922,45640750174646680762785830),(1923,8153884266779054882836),(1924,849264650383094281227517468692),(1926,1076477972109123718),(1927,828762948495523990),(1928,13135149190774271000612),(1929,886458763716739078921877053478),(1930,140204712763580),(1931,139103724937380),(1932,950360688592978068),(1933,11474446838077608960055),(1934,69218825511269061470101669),(1935,8449626715836416032917),(1936,8523413693230765883526),(1937,108202919607636519910301769),(1938,140204444541157),(1939,136903694753961),(1940,108202919607636520111628361),(1941,1261055728110698504),(1942,139102986346669),(1943,140204712951908),(1944,999920077851197641),(1945,122060556378313),(1946,14295834781),(1947,12618036865013211799574),(1949,31058303734152935824407730688187686110136752979972),(1950,1396163716931960851),(1951,15385147574503101579341),(1952,6004316231099598000573751083728900),(1953,14899847325),(1954,869295344739205270),(1955,1139529467410686085),(1956,17114808513),(1957,14020088513049064382509),(1958,999917878961578119),(1959,1720444884026613847),(1960,10884056418588134064165),(1961,2576128491667288936085707345477676),(1962,1950094376940568624),(1963,119860794368133),(1964,1022438075987951764),(1965,262463237744553761983627837444),(1966,8412679160296561352741),(1967,7383678546517717019819654160678953),(1968,864795044384989340),(1969,8781650078267037679670),(1970,1139523419157012637),(1971,262470492037476332790507159556),(1972,1072180899670766655730818007062),(1973,999917878961954963),(1974,139103590547632),(1975,11363649242107862130708),(1976,828759099802173573),(1977,139104060407987),(1978,954848888547090453),(1979,116558701961237),(1980,1067474069576982676),(1981,846777347407683748),(1983,2150158272886700121074969509773318),(1984,1022421581635739802),(1985,1396163717401862197),(1986,8707894651364618895560),(1987,130857387704359),(1988,130857387704455),(1989,7969930299079092674705),(1990,2150187984958800258232302042628102),(1992,11437445230550093045801),(1994,1261054628464869384),(1995,238045743972360),(1996,990895282651873413),(1997,10920940906132697063460),(1998,255046176864326375480163336233),(1999,1878047778421571637),(2001,309521886043794948981476966473),(2002,11363649245956354228265),(2003,1035941177416278159),(2004,12544240880419607224340),(2005,106115221610672),(2006,262463237744594295481530769412),(2007,810742502202318997),(2008,1387212592636117012),(2009,1387177408666705956),(2010,1396149973305188390),(2011,15385039467770274086965),(2012,118211795878045),(2013,12544348975607361216585),(2014,12618144960200965808201),(2015,1643872141999194156),(2016,3991977687542609296293890848450006720660520964),(2017,89464348029149190027550728),(2018,1261054626384470024),(2019,107598235323386772274356229),(2020,1010197459362780703868869771330),(2021,15089936610131060293671),(2022,120960709165257),(2023,14020088513050138288205),(2024,12101532530700077006889),(2025,999920078052466833),(2026,17613609726801645310645872814238875652),(2027,1711436585126060123),(2028,1842020080779714564),(2029,106115154444457),(2030,9150584980637855940753),(2032,1328620168083259436),(2033,262474118076930293647676858374),(2034,14905541226988472623148),(2035,15385147574503235821645),(2036,6247244621162532862840330308976646),(2037,139104060186781),(2038,8117454704923425013893),(2039,130857722839185),(2040,1261055727171174407),(2041,1012738319093439253098075930628),(2042,8486317494716502687772),(2043,110514207752328),(2044,140204712976606),(2045,56494218272293882079899336603882012676),(2046,17114652855),(2047,14020088513049668362285),(2048,1139516267297243190),(2049,1261030437128667143),(2050,1148555358832697527),(2051,9335169516064774717597),(2052,1711436585125773371),(2053,14093884496544365289527),(2055,8458775002182810373307018299220034),(2056,7708216907519667877398570030694465),(2057,1010191111911895880212456988738),(2058,465523892247261688449806176431551201599492),(2059,11363649248705133256724),(2060,140204712976559),(2061,14905446623357811671084),(2062,139105067114692),(2063,1711436585125814331),(2064,2150158273491421285300415744196626),(2065,1139516820946329776),(2066,1040455772025577607),(2067,7121271975400583823510),(2068,7951437456570546440298380358909958),(2069,11363487112520941248532),(2070,89464532510089730620424200),(2071,9335083949869669654692),(2072,7305658333200229924999),(2073,140203236565190),(2074,1139532213973860380),(2075,1139516821348941981),(2076,93096623194273017586163732),(2077,1148557008704356527),(2079,76473302878739515617616004),(2082,855785096552431751),(2083,122105418783589787358388268),(2084,21103644603738430964414117323737587756),(2085,8043708269823003770934),(2086,999920075769561104),(2087,1135026966690889852),(2088,1035947774888738918),(2090,13960085615),(2091,12101532538946816909380),(2092,16644276289),(2093,31133566511758590756855830),(2094,136354408906956),(2095,981897982156111924),(2096,17114579119),(2097,13134568226422474448932),(2098,140200551858348),(2099,819754093932625941),(2100,7261830578286269596025549368918039),(2101,12617964804666367746055),(2102,14905446628856040955950),(2103,12617964804669790674951),(2104,13134550211474074664996),(2105,1026919677798555669),(2106,20605184120176181888823585622546989084),(2107,1148519072331612183),(2108,311998672742916423160309596226),(2109,1148557007965765789),(2110,12483698857),(2111,95669055627419),(2112,1802447),(2113,1062963875161702575),(2114,12819292332),(2115,76471937617016622064140309),(2116,76473708639572735875588220),(2118,1139540462862180517),(2120,1148547662855119017),(2121,981897982156128310),(2122,8523287575947384266902),(2123,1139547057314668608),(2124,10847144917140509089798),(2125,122055858176063),(2126,1116992224732610624),(2127,1116984526607818884),(2128,1873531533537984534),(2129,106115691323561),(2130,1139516821281898665),(2131,1842018981268070406),(2132,465562775817001835550563986536251024130068),(2133,188567720722440),(2134,1648378493358686271),(2135,20771337599840442171142088128733569045),(2136,126034354081518715711144013),(2137,11363685274753373192237),(2138,14899970255),(2139,8191178623127905345686),(2140,945882908765622169971961856047),(2141,106115221495965),(2142,1139516821349007534),(2144,139103590645956),(2145,10773348932546904498180),(2146,106115624304826),(2148,136351724003460),(2149,31133566489237843035340822),(2151,136349911523349),(2153,6752210975541687255068),(2154,307041169708493860410137002012),(2157,106115221553317),(2158,38219361806426911104218923137335738376),(2159,121509860581523),(2160,12349505588),(2162,6957344394524916403516558069637172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f64688cfc915a9 0x14ac548858d033a 0x212468980e9166e 0x25dc28282c91036) (w 0x275436d801506a6 0x16346884d138bf6 0x2cdc0858fd91e12 0x344c1fd83f901d2)) (q (w 0x25dc00a85051626 0x3e32688c9d50db6 0x278c2a385c10076 0x14143b0881b0252) (w 0x27f43068aa48077 0x14ac2c6803b150a 0x1414295c0e9166e 0x112c36d835312ee))) (q (q (w 0xafc83e8f708c1b 0x77c84a8ecd1526 0x1834081810d1286 0x26dc00a8d111382) (w 0x1414781460d93aa 0x34461cc90b89527 0xb4480b819d1102 0x1f4444688170e96)) (q (w 0x1414589852a9a27 0x1b6c00a835312ee 0x2a94689452b8896 0x16c0944b138a52) (w 0x1d84766c10b1a27 0x14141f98fb71626 0x27c45218f829e07 0x1a143214a43872e)))) (q (q (q (w 0x17042138e129e17 0x375c1f68df29e73 0x19841a989fd1f3e 0xd4c411881b0e96) (w 0xa9465b466181d2 0x3df609989789be7 0x2be43fc8f370f81 0xfbc2e085bf0fea)) (q (w 0x2a4c50387b70f7a 0x1b6c156850505de 0x1d2c00c4a93872e 0x16347bf40198fae) (w 0x205c44380dd1606 0x4440878ac90032 0xd4c28283971526 0x8a477a4019855a))) (q (q (w 0x2be43d382cd0bfa 0x403c3fa8fe7109a 0x1ef42e085bf150a 0xbbc50387b70f76) (w 0xd4c28286db072e 0x2a5c22740dd855a 0x1ea43d889f50eca 0x375a114c9f1021f)) (q (w 0xfb43338529165a 0x4a2227c61f0c3a 0x43411445fd8ec2 0xb2c30286fc8453) (w 0x181654289fd0fea 0x41e2549ce2518f5 0xe45c94b2d897e 0x395a63dc4230516))))) (q (q (q (q (w 0x1aec1664a899512 0x205c424874b20d2 0xbc2712c529154a 0x85c5334f8f837e) (w 0x25dc770810f05e2 0x3e0a10bc2ad01d2 0x16345354f938f7e 0x181c2944fa18b22)) (q (w 0x97c3e54fc994ce 0x19b27efcf8305e2 0x18143db4fbf9f7e 0xd4c28280dd05de) (w 0x3761cb82ad0db6 0x3ab482d86f70c1d 0x206c4f585fb07e6 0x104a302c5051e6e))) (q (q (w 0x13a4463500d89ea 0x40f620d9032a01f 0x22642e584f5118d 0x15c4820c5f70be2) (w 0x373465b50438896 0x37ce0b690c91be6 0xc24711867b2109 0x23f47fb86c9041e)) (q (w 0x150c4e0841b03be 0xfb478483fb15aa 0x1834295810b1626 0x164436d89770c06) (w 0x17542e588c70b1a 0x16f450589431be6 0x410c4c684fb1db6 0x147c29e8b370b16)))) (q (q (q (w 0xd4c07489d50a0a 0x80c183420f802a 0x3b1471190850416 0x26dc20185230ce6) (w 0x231c4a18df3041e 0x16f42e585d51416 0x410c4c684fb1db6 0x544ea8b370b16)) (q (w 0x1aa101c51f0a7a 0x1ae10187150896 0x147c0c0836b11a9 0x80c035898d0a7a) (w 0x3a32035c95b13a6 0x172c2ea88c704e6 0xd74720420398f2 0xab410188d5194a))) (q (q (w 0x14141518fdb1286 0x14f4225857101d2 0xd144f8420f8a3e 0x3f6c67789430a47) (w 0x83c00a452b8546 0x1fd47e489b6841f 0x206c339874b1496 0x17544f188c71046)) (q (w 0x3a428285bd0b96 0x2d5a306c10d055a 0x250c3068edb0b16 0x3a429e851f1fb6) (w 0x199c4ea86db0546 0x2a5c652460d8a0a 0xdac29588d50f62 0x1834282853d0a3e)))))) (q (q (q (q (q (w 0x1ac21b5c2a31c46 0xdac4e9452b89e2 0x1ac4e9820f131a 0x83e0c4806b802a) (w 0xd6c7c1904913c5 0x3a9c3df89f5069a 0x302c5858817101a 0x43415680e90a0a)) (q (w 0x1836368806a86d7 0x3dfc3ef87851c49 0x376c2a1810b0b82 0x7bc28284211e6e) (w 0x1e162c6801501d2 0x190455e841b1bc9 0x23f629e8a731e42 0x24f42ff844f040a))) (q (q (w 0x6449d86610f0a 0x14141a98b371e06 0x3a436d847503de 0x3e5a00cc44b002a) (w 0x278c0c2882300ca 0xe743ad8f530eee 0x27c47c1834d06b6 0xdac301810f1dc2)) (q (w 0x112c07485910b2a 0x17e40df88fc86d7 0x1efc4fa886d05e2 0x149c4aa8817101a) (w 0x3b64156836b1dce 0x112c3068019125e 0x3a436d84750a0a 0x37200cc20f002a)))) (q (q (q (w 0x15bc53240dd821a 0x374227c93506d7 0x37623a8b370b16 0x17d42fb85bd1e0d) (w 0x24bc2b784fb021a 0x3a400c80dd129a 0x66107806b002a 0x278c25f857912fd)) (q (w 0xfe44fa8a971c5e 0x3a9c3d487b1021e 0xd4c156810d13e2 0x644af894701d2) (w 0x54282820f08ea 0x24f48488a3c8033 0x1aec71386671022 0x3edc75387eb1092))) (q (q (w 0x3a4282893b1672 0x40f449e40dd8896 0x227a107cf370a8e 0x149c0c1858b0fce) (w 0x1414107881b1496 0x17e44248f22841f 0x187449e86851f3e 0x19d484886a907da)) (q (w 0x32c414c8ec50352 0x3a410781031c8a 0x3760c485d701ba 0x27c475383f3021d) (w 0x374156810d041f 0x1ac0c484750a0a 0x149a06ec01501d2 0x2a5c71789e3165a))))) (q (q (q (q (w 0x27c43d487b113ea 0xd4c06e8935021a 0x62423a87150a0a 0x175c68d801501d2) (w 0x141410740dd80d6 0x83e08682ad01d2 0x18143768c5d12a9 0x181664d895319ca)) (q (w 0x18143018ee11fbd 0xd741ad88c31e86 0x24bc156810d041e 0x3a468d80dd129a) (w 0x542eb818908ea 0x6600c871500d6 0x11aa06ec4611269 0xfb465980570836))) (q (q (w 0x14a40948e2f0a02 0x1d9457c8603116e 0x1ef477081831496 0x4341cb8f830f6e) (w 0x14144eb8189128a 0x5403580e912f6 0x18362c5880e8c0b 0x3e0c72486618f6e)) (q (w 0x14140c183c5116e 0x346c4c7820f01d2 0x175c0c4894512f6 0x5400c895d0c0a) (w 0x4dc0ac401980d6 0x8a607482288c0b 0x14a440b83c51f25 0x3a428283f3041e)))) (q (q (q (w 0x1e167b881bc8eef 0x660358b7b0031 0x3d9a035c34507b5 0x3c2a407c429084e) (w 0x163c29348fd8836 0xb3c1a781a294cb 0x41d4293434f859a 0x2a145258e570a52)) (q (w 0x151c00e83fe9627 0x395c16785290a4e 0x1ef45428a4b15f2 0xab428282ef0f6e) (w 0x2cb673389e287ff 0x1d8440d906b0251 0x1a2c0bb4c798216 0xe5c58990a08d17))) (q (q (w 0xab428285c10b7e 0x16742d688c69627 0x73c2148b929bcb 0x38961568eb49be7) (w 0x8ba722c4430c89 0x3a9e3898e678cf2 0xffa1c8c391208d 0x41ea1ffc5bf072e)) (q (w 0x1b045b44ec58b62 0x238c72b4f039bd2 0x162c2d888d501d6 0x395e1448a7e91c7) (w 0x2a1a783c67f14ad 0x15c42e588c71eca 0x16c484082031db6 0x6429e851f1e13))))))) (q (q (q (q (q (q (w 0x29cc1174f0ba0b2 0xc2436482bf1ecb 0x13d469c4f67a10a 0x252c86086e909d2) (w 0x43524a5cde91e06 0x1d2c4f84f93897e 0x278c59683c51046 0xf327cbc10d055a)) (q (w 0x256c00c8fc98622 0x1ba472f4fdb9e16 0x3f7e0bf88d49cbf 0x13bc27188c71cbe) (w 0x3f742f98571116a 0x16f429e851f0be2 0x2c461c78b109cbf 0x22d47c189f10542))) (q (q (w 0x205c0bf87bf0e96 0x162c2d8852711aa 0x397e07485051cbe 0x524195823906c1) (w 0xbc44f88a6704be 0x2cb441187bf0e96 0x43472f89e317fe 0x1bd47ed8943055a)) (q (w 0x256c00a80e90032 0x2c4c1ff41499e16 0x35ca1b0c10d0473 0x2c4e6c083ff86da) (w 0x24f2785c0e90029 0x40d48264fdb8312 0x3f7609480650302 0xfb459c858b2071)))) (q (q (q (w 0x2a1452585290a4e 0x1a4404d904a9fef 0x1abc05b88eb0b3a 0x19444f82a51c92) (w 0x115422c84db00ae 0x3f7408385411efe 0x3fdc3b087eb18f2 0x14147ed818908ea)) (q (w 0x16f478580190292 0x5422585bf0b82 0x14a40c090d49fbb 0x307c40d8a4b08f2) (w 0xd3a23cc5051e6e 0x1e1c0e886bb0bf6 0x116403087390efe 0x204c3a58a9f0fde))) (q (q (w 0x3dfc2948817101a 0xd3e0c4847483a3 0x11e4083810b03a1 0x7bc2828fdd0842) (w 0xd3c78586f5002a 0x16fc2e080190292 0x3c2c37a801506c2 0x74600c8149069e)) (q (w 0xffa23cc5b11ae5 0x60446043ff8b62 0x106c6c083ff1fbb 0x6247fb881b0a86) (w 0x3e5c22585051fb6 0x206c0c48ff687ff 0x3e5c1ff84210a86 0x54282844b03a2))))) (q (q (q (q (w 0x74678581490032 0x346a81ac18901b9 0xd847cb503d8b7a 0x1bd400a81d1206a) (w 0x640a4834f1e16 0x292c4f58d3483a3 0x3ab440d86d906c3 0x17ec1f985051e6e)) (q (w 0xb2436c8d349d5b 0x251a164ca4b13d6 0x34d67ed81891ff2 0x3c2e2ce85ad2125) (w 0x32fc34d903b1df6 0x251c7b1893d0dce 0x16f469a4f638dea 0x21243c390689fb7))) (q (q (w 0xb24083810b0e72 0xfcc2fd8ead033a 0x108407485051c32 0x3b1c6a48f0a9c33) (w 0x62449d89471d8f 0x3f6c0f7834f1c32 0x5400c814903a2 0x6242eb8946869f)) (q (w 0x3bec6024d359a6a 0x6244a386e71cd2 0x206c52585270b16 0xd3c69a84210a86) (w 0x52400a850501d2 0x52481a81d10032 0x21243338810869f 0xfcc1648e270fd6)))) (q (q (q (w 0xb32164c5050bf6 0xf147c1481194ee 0x26443bb820f1dc2 0xb9423a8e070ade) (w 0x23647cb85bd01d2 0x38ba53bc10d0302 0x14a429385791f26 0x1edc3de8a4b15f2)) (q (w 0x29dc65f838f1f06 0x3a47cb81810b7a 0x7441a782e508ea 0x6437a80150a0a) (w 0x428c1ea40198292 0x1d2c29141d1964e 0x15142c588230e22 0xd3e074850517fe))) (q (q (w 0x2e12291d0a514c5 0x299c52586c1031e 0x254c087881b0e22 0x3b9c1648f370b16) (w 0x83c1a280e90a0a 0x252476c8461129a 0x1b4418e8315125e 0x3d440e942c9802a)) (q (w 0xbc4533839b073a 0x205c3df874b1f06 0x180c1f98c0b18f6 0x83c15680e90a0a) (w 0x104a2bcc949129a 0x2ba47908a638006 0xbc40c781bf1d46 0x3b842ff8ae994ce)))))) (q (q (q (q (q (w 0x25542bc8953021e 0x14f428f84610592 0x7bc76c894901d2 0xc7418a892f055a) (w 0x3bea164c0150da2 0xe3c13a8f830cc2 0xd3c2de87250e52 0x3b64164895f0dce)) (q (w 0x1b4418e8315125e 0xb26282801501d2 0xfec2bcca9f0179 0x121c1678e6d0f52) (w 0x121e15681970bf6 0x37ca330c19513d1 0x204460f49e98222 0x2e161338a7e9023))) (q (q (w 0x37ce0cb83f31519 0x17ca545ca8b0a4d 0x55a266c4cd098a 0x162c5344e078056) (w 0x1e4c2bc4e27868a 0x65c30888451076 0x2b3a2bcc2ad0bf6 0x134c65f4f0b8bca)) (q (w 0x29327a8c6e70e4e 0x2cd465a4a4d87e6 0x28aa65ac44b1242 0x3e4e81183d517c2) (w 0x369a7edc4251229 0x181c4824f0d9e1a 0x4a4533852903e6 0x1afc3b3874b1496)))) (q (q (q (w 0x1b64411881b15f2 0xab41a789e311c2 0x181e0748505021a 0x2a427fcc29b07ad) (w 0x65c811cdf30d76 0x410e49d8b39126a 0x411e07485050c0e 0x380c30e85ad11d1)) (q (w 0x17fc824c6711de6 0x147c2b790472097 0xfe42945047858e 0x1ec45428a970076) (w 0x65c533505394ce 0x41ae3db8ee1150a 0x41d6074810d1f06 0x14140cb8df320a5))) (q (q (w 0x37ce156810d01d2 0x6443af879f0a1d 0x43c0348a670252 0xe746f989871dc2) (w 0x43415690750736 0x410c2df80e90a0a 0x412c23a80e90a0a 0xb1c28f90470ade)) (q (w 0x66c7f050438c4a 0x299c1cd839d03a6 0x1efc3a58f8305e2 0xfcc2948c7b102e) (w 0xab408680e90a0a 0x19c44da8a6698f7 0x24147f0c10f0bfe 0x15bc08688ff18f6))))) (q (q (q (q (w 0x3a4367904311ee 0x4a263dc4750c4a 0x208c533876703e6 0xab44f1810f11c2) (w 0x410e0748505021a 0x2fb2823d0ab13c5 0x1d7a829c41b037e 0x7cc3cf81290a1e)) (q (w 0xe741788a670322 0x41d4770810f0736 0x3a4282810d055a 0x65c1f990228a1f) (w 0x31ee3da8c7aa047 0x2622287c50f2085 0x121e8118935090e 0x14142a18ff71035))) (q (q (w 0x3fde49a842101d2 0x3fda821d0ab1e6d 0x3dfa7fbc4750a1e 0x3fdc83cc5c10b7e) (w 0x410c085810718fe 0x24f449a842100d2 0x141423084870a1e 0x121e23a8c7b01d2)) (q (w 0x3fe27fbc59d1b25 0x3e0c44d86eb071e 0xd1477080650e22 0x83c75690430b16) (w 0x43423088ff1dce 0x11d4243890711ee 0x121e63d80e90a0a 0x121a63dc3dd1efd)))) (q (q (q (w 0x320c85e44878f6a 0x1d345394ead8752 0x1bac7bc822f1ff3 0x62c2d88feb0d82) (w 0x35c18c8b2b06f2 0x25c4615507b8da2 0x244c48d810d00d2 0xc6465049718c06)) (q (w 0x25c630189712117 0x13c025909b05e5 0x106c5f68da7037e 0x1d7c4fd89f50a8e) (w 0x17fc82381290b7a 0x246c490810d00d2 0x25c46ce85051226 0x4348654971a0f6))) (q (q (w 0x248c489891b038e 0xdcc5269086a0f7 0x35c282907b0632 0x2cac5148fea949b) (w 0x35c5268c530dea 0x244c68a891a949b 0x25c45268d9d1246 0x2936243850508c2)) (q (w 0x121c5268d9d11e9 0x17c2243c2c90f6a 0x308c5068de11b12 0x6443e54a4d8ade) (w 0x15f484947cb8382 0x314e37387111e2a 0x24b27f5c3591115 0x11844c8507ba116)))))))) (q (q (q (q (q (q (q (w 0x32fc4dd9023210f 0x3a428286070b7a 0x299c3e582f08c0f 0x180c114810f1dc2) (w 0x11d483a838f0c0e 0x121c172810d055a 0x3d22303c2c901d2 0x1ed44a347cb8dce)) (q (w 0x181e24386070f96 0x24b283dc7cb20f5 0x181c24387cb1b3a 0xc6418989128c0f) (w 0xab483582f0a117 0x1f2c488506b821a 0xb242438607211f 0x27ac3338872890f))) (q (q (w 0x208c40d87130e96 0x14145ff85450b16 0x43c02c8fe88c0f 0xb427f4c0e9208e) (w 0x278c1a288230e96 0x21ca303c1970c0e 0x253246fc2d111be 0x1414811909188c2)) (q (w 0x121c16480e911f2 0x13f42b785f6a12b 0x1a4450894d2137 0x2ffc823858b00c6) (w 0x17d42b7894ca143 0x228409484eb00d2 0x339440b817f0ece 0x16b456b859d0a4e)))) (q (q (q (w 0xac45bc50a38b16 0x151c1f69021173a 0x292c4fa85ff0a52 0x410c3b0875f12aa) (w 0x43c85085bf0252 0x254c07489490a0a 0x2c1c0bd4b9d80d2 0x22844aa809f17da)) (q (w 0x150c0bf841b0842 0x339440685d513ea 0x16b456b859d0a4e 0x11844a685050b16) (w 0x143c49782c71de6 0x25345ce81031292 0x23e484a895308c2 0x2b5e24380e90592))) (q (q (w 0x16fc2a08f7f18fd 0x42c0838ad70b82 0x11844a68069173a 0x252447c8505212a) (w 0x2b5e24382c901d2 0xb2407490a111f1 0x428c5204b07890e 0x2c1c2de8cbf159e)) (q (w 0xb2407488f90a0a 0x121c56b895f0dce 0xb2408690008593 0x32c2164c48715ae) (w 0x32fc1df8ad91e0e 0x121c1648fda9483 0x121e074906a8593 0x1edc0948d4114cd))))) (q (q (q (q (w 0x34ec3fa875f0f52 0xc4c484893f055a 0x3a432d865d063a 0x2c1e28286d115af) (w 0x43449f83131d59 0x2c1c4924b9d8206 0xb244ab8b9d1b3a 0x2c1e34886428593)) (q (w 0x8ba5cec6c10e21 0x182c2944ce5988a 0x206c3a58a4b14ce 0x141408689e31046) (w 0x16fc6f9460b81d2 0x15bc49a4d418c16 0x11d43268d411be7 0x4a42288e2e9a83))) (q (q (w 0x205c406876713ea 0x23fc1f985291d5b 0x350447b856f021a 0x25c26a0c50501d2) (w 0x25c647a89230ade 0x24f449d856f2095 0x350423a851f0a1e 0x24140868fe09e0f)) (q (w 0x3504783890711ee 0x3674367897101d2 0x1b441898475063a 0x15bc47f49718592) (w 0x246a6a0c6490c8e 0x192c6f9850f0ade 0x189c73d4f0788ea 0x2044178881b0db2)))) (q (q (q (w 0x23fc770810f1e6e 0x15bc07482ad021a 0x350478388f511ee 0x3674367850512e2) (w 0x1b441898475063a 0x2dac09449718592 0x65c0fb8a6716d7 0x43483d80e9090e)) (q (w 0xc74367864d1be6 0xb24368831308ea 0x299a0fbc60312e2 0x434243810f03ea) (w 0x1f2c4a341f581d2 0x7dc189847503ea 0x1b4418e8971211e 0x1f2c49641f58592))) (q (q (w 0x7d64b88d9d03ea 0x3b640748ead1815 0x2a640c48915125e 0x1414301864d11f2) (w 0x109482441f7929a 0x2ba2212c5ff03de 0x14f428f8ee1021e 0x25c615680e90bfe)) (q (w 0x62448a892f1db2 0x147c21288f91532 0x15bc0fb89531292 0x10960fa82c90d9e) (w 0x3a41148e271dcd 0x2a640c48915125e 0x10944aa864b11f2 0x15bc4a681f712a6)))))) (q (q (q (q (q (w 0xb2436781f51292 0xddc1b98eee83eb 0x2b5a0fbc61b0c3a 0xc4c492893f021a) (w 0x255c28286d11b3a 0x1a4435741f583ea 0x231c6bc8d910593 0x1a9a212c6e90dd6)) (q (w 0x31146c84ad78d22 0x302e051822e95d3 0x100c77784251cc5 0x17fc338861b0c3a) (w 0x12bc2be88c69a83 0x1a746518a571462 0xe9465f8ba11ea2 0x23cc7c24e279cca))) (q (q (w 0x33da731c5ff0ce2 0xcc777841306ee 0x17fc338861b0c3a 0x186c81f861e9ccb) (w 0x3b6632689b69d5b 0x3bbe20481b70c3d 0x104a783c04f0c81 0x187430d81b719ee)) (q (w 0x19344db85ff0ce2 0x328c1eb4f7f8896 0x3f861bb8a2a9f0b 0xa2475188db14fd) (w 0xc02105c3d70416 0x1ac246dc3a10582 0x36442018d3909ca 0x34e630e861b0dd2)))) (q (q (q (w 0x34e2800ca5f0431 0x19c46278d7d0d82 0x2e8634e8ba09a73 0x26da81fc69d0c7d) (w 0x41ae32490499a72 0x3f7a83dc623136d 0xafc45a8343026a 0xf3c6c882a70dd6)) (q (w 0x149c66a8872a11f 0x21ce5428a4b13d6 0xb1c66ad08f0645 0xea41eb508f83de) (w 0x7bc1638323211e 0xea44a1508f83ea 0x271c1ea838f20ea 0x7d4847907592ee))) (q (q (w 0xe3c525820aa11f 0x278c59689b71036 0x4341568e5f0c16 0x52428283111286) (w 0x15c10b420b938e 0x43472f860b208e 0x85e4e3814901d2 0x82c10b83cd1285)) (q (w 0x2704847890d03ea 0x109455343cd83ea 0x162c76d442591e6 0x22d284ac5bd211f) (w 0x235469490a182fe 0x369a212c1f5084a 0x10944c64d298012 0x7d41e689291382))))) (q (q (q (q (w 0x6ec5f08d5a879b 0x7d484b44259a46 0x1b2461e854297c3 0x40c23f83090b82) (w 0x164c1fd803b1fb2 0x2a5c29385290b1e 0x1ea43d88a8513ea 0x14144db819705a2)) (q (w 0x78c46a8977138e 0x7bc6a0403b9382 0x27044c683230076 0x7bc4948ca3068a) (w 0xdcc1bc8b2b1456 0x5fc667403b86ee 0xddc515803b07b2 0xf341bc88d506ce))) (q (q (w 0xe945d0403b83ea 0x8a22c7cca306ee 0xc444a18e5f0c16 0x164e4e3814912ee) (w 0x3dc44a188db1ad9 0x297c2c982172002 0x275401d890d0036 0xd9c1b989290b1e)) (q (w 0x26341e6834506ee 0x335201dc1f51382 0xc8c1d483d703de 0x7d40f7892920ea) (w 0x121e0e38486879b 0x1e7445a828103f5 0xb8439c8ccb031e 0x271c06b80e7219e)))) (q (q (q (w 0xa4453f428192ee 0xa043f083d70b16 0xbcc214838f073a 0xad43df884d0c6a) (w 0x1e2c15586bb0566 0x34044708823103e 0x4340fa850513c6 0x401c8674281838e)) (q (w 0x1c64319460b8a3e 0x20343df8a9f05e6 0x423c29348db902e 0x14f428f85fb11b6) (w 0x16f40e3810d0a0a 0xa042de860b2092 0xf340fa906b0a7a 0x7bc69c84248503))) (q (q (w 0x250c18582b9191e 0xa061e681f50502 0x1cda305ce4b219d 0xc2c15c83ab18ea) (w 0x162c30587e08e6f 0x7bc39b89431472 0xa445aa460b8c4a 0x433c1d883d7048e)) (q (w 0x3da4406424794ae 0x359246dc527102e 0x16f412388db0d0a 0x162c83585050c16) (w 0x250c0e3810d1472 0x275431281ef0e6e 0xa060fa83cd0502 0x206c3138e310e21))))))) (q (q (q (q (q (q (w 0x2ffc4f188e10b16 0x3a4282810d055a 0x1cde7e489428c17 0x7d44e381490c16) (w 0x52472f87368293 0x4274494414983ea 0xa0448686f50292 0x4341a7428183ea)) (q (w 0xc5c538434f9cbe 0x7d4140898c8c17 0x181c7f442818076 0x2a5c5328ad491b7) (w 0xfe43d487b113ea 0x65c54882d107f6 0x3db251cc5050bf6 0x13f46ee4a6589f6))) (q (q (w 0x5fc65788b50cfa 0x442c583ed0372 0x2a5c7fd85270a52 0x28e44db8feb0f62) (w 0x42c0838c8307a2 0x263428288db0206 0x121c4a181ef06ee 0xd144948ca304ae)) (q (w 0x235459589c712ee 0x299246dc37306f2 0x28e632489b71b22 0x1c2438581970fb5) (w 0x36445328edb136e 0xd9c282853d0a3e 0x236c2de83731252 0xdcc1bc8b2b1472)))) (q (q (q (w 0x263401d828106ce 0x164c64b403b83ea 0xdcc4948377068a 0x164e1b381f514be) (w 0x7d4140803b121a 0xa0651590c48077 0x34003800b1011 0x28e672b83d691b7)) (q (w 0x1dec53390c313e1 0x26cc114892094cb 0x408a114c2e508ea 0x95c7f54a718c9a) (w 0x208c1a28ca30e96 0x23540858543079a 0x270421090430406 0x29c44db81ef1cca))) (q (q (w 0x1a44e389770a0a 0x112c2b8892901d2 0x7d429e851f0076 0x31fc085810720f2) (w 0x270421090430c96 0x271c225851f1cca 0x26dc03481ef12ee 0xec49480e914e2)) (q (w 0x39521e6c1f50a0a 0x82c10b4ad58baa 0x7d42c981491382 0x24a41e6890d0e6e) (w 0x162c6a2414983ea 0xfcc52589eb1652 0x136c2de85f48417 0x1fac40d8ce713c6))))) (q (q (q (q (w 0xfcc6e780d70416 0x147c22585710a0a 0x85e08680690a7a 0x1d0c8678e631381) (w 0x1a428f844b208e 0x167480743cd821a 0x16f447885f10bea 0x15c410b89b7079a)) (q (w 0xdcc29e851f0896 0xf3601d81f50292 0x164e3258f7f1381 0xf4c39bcd7d1b21) (w 0xc2c1b981b30742 0x323c21287439a46 0x250c212c30b0572 0x147c0f78593079a))) (q (q (w 0x7d40a483730076 0x24345f08148879b 0x250a0a4c1f5079a 0x389c4e084871a0a) (w 0x271c2828a71136e 0xf3649480e912ee 0x24347e4834f1285 0xd3e3738929079a)) (q (w 0x389c4e082472085 0x14140868217136e 0xd3c1b9859300d2 0xc2c1d742178a3e) (w 0x85c305890c848f 0x27541a782471286 0xee0a4803b03ea 0x1ac20a4c431160d)))) (q (q (q (w 0x40c0be4217854a 0xec0fa895a82fb 0x8bc00d903e8077 0x7d627282c88037) (w 0x1b42123c6770d61 0x10c46b9434f863e 0xebe3748705118e 0x1c421e6c5a50e21)) (q (w 0xebe33b83af1cfa 0x1a9c2d6859d1ae9 0x118427d83af0e26 0x1a444e843af8076) (w 0xd443ec45938d1e 0x182e2c588270a4e 0x1b043758d591d4d 0x182c538c71113a3))) (q (q (w 0xf0c28280e9063e 0x8ba583c91b0076 0x406433c8ba1876e 0x2c1a52bca5711da) (w 0x263448d86d1032e 0x11844db43af875e 0x3b6a5f0c3af160f 0x11ec2a18c3d8b7a)) (q (w 0xfb41fd83f90b16 0x1d9454b85290a4e 0xb443d487b113ea 0x141429e851f01d2) (w 0xec4bb86250dea 0x90c354447b832e 0xa4c5f24c758cf2 0x118423d892897cb)))))) (q (q (q (q (q (w 0x11ee5f08b07068a 0xdb4583c1811191 0x4642214be18d26 0x78c84086431ece) (w 0x2f845838ccb86da 0x2f841c08b0697c3 0x141429e80e90c16 0xebc18f803b1236)) (q (w 0x246c4c386d1032e 0xec1e1847b131a 0x11ee3488e4c875f 0x1a4c53982650d51) (w 0xc241388ad297c3 0x19ba138c22f210a 0xac43a588411fe6 0x149c54588171026))) (q (q (w 0x17ec54883f907f6 0x19240748505032e 0xac41578f5a8cdf 0x95c3a5886d2056) (w 0x184411788451076 0x199c33c86d90dd6 0x1c4c3888c7907f6 0x17ec30588731522)) (q (w 0x261c4c481970c92 0x3a42b7898b12c2 0xebc01d85050d9e 0x1924831460b9b5a) (w 0x2a2e2b7898890db 0x1ebc333884110d9 0x2b4e0cb82d10fb6 0x181a667c6990d4d)))) (q (q (q (w 0xe0c0a08d25024a 0x355c7af82010462 0x341c39c882910be 0xac4157866f1fe6) (w 0x27d43c7884118f2 0x2a141ee83fb1cde 0x1b6437587a90f5e 0x17ec56982d11522)) (q (w 0x1bd428281970c92 0x3a401d83450786 0x181c2b789868c0f 0x182c1d786cf1516) (w 0x355c33246079b5a 0xd1c1588739169e 0x1d2c168902b16f2 0x1c4c333886d108a))) (q (q (w 0xfec37a866f0b16 0x206c01b85fb1522 0xec439878d032e 0x25dc4e386490a0a) (w 0x4214706403781d2 0x3d7c400823103f6 0x65c0818fd910be 0x30f44f141fb8c92)) (q (w 0x14f428f832703f6 0xec4bb83c30dea 0x141454883f907f6 0x65c43686490bf6) (w 0x2a5c293858b1252 0x1ec44fa878f1082 0x141416887a90f5e 0x270401b8345032e))))) (q (q (q (q (w 0x181c49489b7075e 0xde303892901d2 0x270401b84871285 0x181c4e389771252) (w 0x9043584037875e 0x26fc30e846303f7 0x34842ff8e03068f 0xebe2ff8e030d9e)) (q (w 0x209a1a3c3470c35 0xec77984610302 0x7ec30e4463806e 0x1b046bc81fb937e) (w 0x19c4389870f0b4a 0x26fc120861c890f 0x35e466788c68c0f 0x1b046f485b90b4a))) (q (q (w 0x121c1c0836d137e 0xdc01d90590ce2 0x23f201bc463131a 0x118447f4463837e) (w 0xde01b890d090f 0x2db21dbc3b720c9 0x3ba426d86670836 0x99c13686af0d52)) (q (w 0x17e463a8331045e 0x16963fd868f11da 0x408a305c5b11461 0x1996282864d01d2) (w 0x1bac337cd59045d 0x60441248018d82 0x40c82148738076 0x1b1440089b104e2)))) (q (q (q (w 0x19dc69e84e90dd6 0x1c4438986e90cf2 0x1994839806910e6 0x1a4c66542718a0a) (w 0x233c12b836c9003 0x31e481581811116 0xd1440b8a4b0e96 0x200247ec96d1366)) (q (w 0x3a72400c36d0702 0x34f433b88eb09ea 0x3f6441485990ae6 0x14f440089b12086) (w 0xdb44b6844b0dea 0xfd40c088cf2102 0x23f429385290936 0x1994839806910e6))) (q (q (w 0x9c601d850504e2 0x26ea2ccc665006d 0x26cc49d8f2f0a1e 0xdc13884750b32) (w 0x106c6638d7284e3 0x2cd401d850518fe 0x27440c5450f8896 0x62e2878b2b0b62)) (q (w 0x17ec2c58a9b1821 0x62c491896b196a 0x2484326844b166a 0x2b5c6c4418b80d2) (w 0x3842287c70b0bd6 0x112c01d853d1002 0x31822ccc6cf0a1e 0x304408585c1214e))))))))) (q (q (q (q (q (q (q (q (w 0x32d42fd80ed18fe 0x1664491896b21ba 0xb9403487c70316 0x112c59a89170a0a) (w 0x9c41a789210c9a 0x3b601b803b0786 0x186c30e8cf711d1 0x62e3388c4f0d82)) (q (w 0x9c00384d70165 0x63c3118413005a 0x1ac43ed82430552 0x17ac5958f610d4e) (w 0x14142d6859d0b62 0x1b3c338803b0786 0x3bcc28f818b0e12 0x5ea2ccc44b04e3))) (q (q (w 0x90c08187c7a10a 0x1a9c358904309ae 0x17ac2f380691656 0x1b3c28285b11b12) (w 0x62c2cc8923063e 0x19c477986d1075e 0xec1e1851f01da 0x22f2076c0370896)) (q (w 0x21ce2d885998302 0x21cc53888010b31 0x21ce01d844b0a7a 0x241a47ec6471c31) (w 0x23ec17288fd10e6 0x21cc3bb88f690e7 0x23ec48488f50076 0x1ddc13889048eef)))) (q (q (q (w 0xdc22580ed11ea 0x1d2c4da82d081db 0x3ac1a88527102e 0x1b042c585b111aa) (w 0xec2828c4f14d2 0x9c633289b70ce2 0x26fa1a8c47309c1 0x16c41c08de90d82)) (q (w 0x9c433289b70ce2 0xdc0768929121a 0x192c2108fc088e7 0x65454f8e011382) (w 0x1f6c406818f0322 0x149c35d82b1055e 0x14142c588e30e12 0x19c401d8977138e))) (q (q (w 0x1c261388665136e 0x1bac1c182490c39 0xf0c3848de90d82 0x19944db86710076) (w 0x24a446a80eb04e2 0xdc076890d08e6 0x3b684287c2806f 0x38ca138c73920d9)) (q (w 0x16e438643838dd6 0x17fc4df44738cfa 0x1c261c78c048ccb 0x1dde388901906d9) (w 0xdb438883830e25 0x19fc8468b828707 0x1f6e12486208f87 0xd822bdc57b025d))))) (q (q (q (q (w 0x278c596881b0d76 0xe0a1b0c3f30a0a 0x64416543838b62 0x34c2c3851c90e7) (w 0x2a145c482cc81a7 0xf2c3e787d11432 0x2bd406983428b0f 0xfb455248e3857e)) (q (w 0x28c13b8e4491fb 0x15747a34277814a 0x27463248aec936b 0x1cba545c3e11971) (w 0xf7c331472f87ba 0x30615a80c08cc7 0x3bfa569cb5f16a9 0x2b7c4954ad78b2a))) (q (q (w 0x2bb61ef8f8c95bf 0x3032596c3df2041 0xf7c4074b558e2a 0x9de1378276901f) (w 0x3c4a174c6db05d1 0x1b146a14b6d839a 0x2e0e1d88d5096f3 0x378a2bcc6490af1)) (q (w 0x191c7724b898736 0x2f60cb80bc981b 0x3cea195c32b06bd 0x1864748435f9516) (w 0x30f63238f288c33 0x37e2060c50d0181 0xfcc7ce4c758622 0x32d65c6803698f3)))) (q (q (q (w 0x2c1a52bc37f14ad 0xec52b8cb988c2 0x32fc81d8efa94af 0x295e52b9086997f) (w 0x1d9c663c0691e55 0x25cc2948ccb902e 0x251c52b844b0a0a 0x18f4684818a99ab)) (q (w 0x27d4717841b17da 0x17fc2258cc70ebe 0x141428f894719aa 0x16946294cd594ae) (w 0x2ce47b1864d1a92 0x169622586251276 0x1a40868ab3208d 0x335479285a50dce))) (q (q (w 0x16f477c45a594ae 0x1b9c4768c5d071e 0x2ace2828fa9101a 0x2b645188f151fed) (w 0x17fc6ea869b0d3a 0x23dc4888ab3120a 0xdc65a8a570b4a 0x295e0c088d88b4b)) (q (w 0x24444a38d15210d 0x2b3a559c505138a 0x3fd2567c5bd0d0a 0x2a9c65c4c538302) (w 0x32d455986e70076 0x31e265cc0370b4a 0x290477d893b0b16 0x1b9c2eb8e69180a)))))) (q (q (q (q (q (w 0x34546294cd5927a 0xec66a85050dea 0x29062eb8a4098a7 0x22f2629cc531565) (w 0x1b9c01d8181154e 0x32d45598cb918a6 0x1e6a2d2c0370b4a 0x420446d4ab38aea)) (q (w 0x23244138ca71b1a 0xdc01d84610302 0x23041bf8478904f 0x193463f841b0302) (w 0x1a4225893b1672 0x62c1698e0088f3 0x147c36884790ce2 0x2ce463f44798896))) (q (q (w 0x33fc7ee4c538896 0x24f4210864b18a6 0xec2828b8d08f2 0x2fb44de447980d2) (w 0x14a420d8b2d1366 0xbcc6688e2f037e 0x292c4fd89f51f52 0x411c3b0875f0b7e)) (q (w 0xe5c0868cc71a2a 0xec282806908f2 0x329c8408d9288f3 0x60445e8d8d0b62) (w 0x169441384790076 0x169681a8479806e 0xec4e78a771259 0x29de7348ec4904f)))) (q (q (q (w 0x1b3c2b781811192 0x314e2d2803b104e 0x1c4438986eb1ccd 0x188a65cc36d18ff) (w 0x196c3fb4cd58826 0x3e0c11c87bf0cba 0xe5c28282ad1f2e 0x8e608682e508ea)) (q (w 0x1bd411c8a4d1235 0x2a6462985a50076 0x191c69a45a588f2 0x24ea526c03b0032) (w 0x251c49f8a4d1d8e 0x20f400c4a4d8312 0x27d44208e2f08a2 0x3ea46e7880d1026))) (q (q (w 0x314e086850507e6 0x6041a288251461 0x8a601d89bb0452 0x43c1a288110e2d) (w 0xab4107818112e2 0xb9423a810d0896 0x1bd456f803b18a6 0x314c11488270dce)) (q (w 0x234a087ca4d0076 0x209c087818114ee 0x11e42d2803b149a 0x16743489092821f) (w 0xa9472488eb0d5e 0x16f40c1889f0a02 0xc54489893d07fe 0x1b4401d80190c8e))))) (q (q (q (q (w 0x25f414686b0841f 0x85e28082168453 0x24ec3388183113e 0x1b44107803b062a) (w 0x83c0c4893e841f 0x143c771894a841f 0x114c29443ff8d9e 0x143e08685052086)) (q (w 0x1bd451483ff0315 0x2a5428789231242 0xe5c49280151242 0x1bd4107823918a6) (w 0x112c1e185050a3e 0x11e42d2810f0076 0x2f2087c4791532 0x1b52107ca9f0f1e))) (q (q (w 0x203c31a42398626 0x11e604190c887ff 0x14f428f8f0920b1 0xc22087c10f0076) (w 0x172c82e450f8d8a 0x235437a90888b4b 0xec28f853d0302 0x421463590b68e2f)) (q (w 0x1a9c3498ad89023 0x6dc20984f519ee 0x19c42ff8e010c36 0x209e6c38634904b) (w 0xb3a4a5c13702ed 0x1a641174971832a 0x203c2df854492fb 0x1edc3de90b115f2)))) (q (q (q (w 0x71c32482f505e6 0x385435d8b9285eb 0x1a6c6ea4a4d821a 0x259c6954a958bfe) (w 0x2f6a4b3c5b106fe 0x35c01b8967196a 0x199c4334adf821e 0x1c44387820b0b16)) (q (w 0xa4c44b486787e6 0x314e26d84df0d5e 0x162c0c18e49112d 0x2b643498c530dca) (w 0x17042df87f910ce 0x11d428283610b7a 0x43401d839705ca 0xacc3cc436191a6))) (q (q (w 0xbcc1778fc30382 0x2f82433c7b70f1a 0x219c1058ad90e0e 0xa2c39a83610d82) (w 0x234c467864d07e6 0x38c06d810d00d2 0x11d406b850501ce 0x2dbc01d839705ca)) (q (w 0x82e06b896708c2 0x82c145c0e31179 0x2342105c0d712ce 0x43446988cf05ea) (w 0x141407380e301b6 0x3b5c1cb828b0416 0x43c06b896715be 0x2f6a105c0370076))))))) (q (q (q (q (q (q (w 0x17ca17accff171a 0x192c634436189d6 0x20944684867838e 0x4342308b6f10ce) (w 0xe5c282851f01c6 0x33fc76b828b0076 0x82c01b810f05ea 0x331456785448417)) (q (w 0x1eec3de884d15f2 0x233c46881c71746 0x1b9c28280e3021a 0x3bec13386ae85eb) (w 0x1a3c36785e70bd2 0xbd43738c5d11da 0x2a9c1458c9317b6 0xdc1058a410dce))) (q (q (w 0x35c4b3420b821e 0x169201bc037021e 0xdc867428b89ea 0x17ca01bc20b021e) (w 0x33fc49442f58b4a 0x82c08790cf01d2 0x13ac4634037806e 0x1abc2f48c188417)) (q (w 0x248c65c828d0d26 0x16c483986cf0c8e 0x249400a803b1656 0x3a4230891b006e) (w 0x28a4114403b821e 0x180c2d8851f0dea 0x118401d8b2b0706 0x2a64087803701d2)))) (q (q (q (w 0x3a40874037806e 0x1c5a01dc0371252 0x17c201bc03b006e 0x380201dc59d0b96) (w 0x6a087c5ff1de2 0x3b8a00dd07d162a 0x8ba114c6710b62 0x23721c1cad919b6)) (q (w 0x11844ce87178b52 0x3bb44c14825806e 0x29c2469c98d10cf 0x232c2d888019002) (w 0x16a440088d49453 0x20060c08a291dda 0x237a520c0370a7a 0x237e0cb8a8513d6))) (q (q (w 0x250a412c8251481 0x20961e18825069e 0x405c168819d1101 0x2906230899c9103) (w 0x2434567ceed1201 0x17c45cd8a0c95bf 0x1dda5d1c5a90bee 0x19c41a347778dce)) (q (w 0x29aa1a3c5ff0d9e 0x3bb41d74be184fa 0x379a1d7c6711de6 0x2afc2b48ead005e) (w 0x29a260cc5ff080a 0x253a629c671021e 0x31ae49b8c698f6a 0x2a0607885151501))))) (q (q (q (q (w 0x31aa649cb9d1ff1 0xc4c5f54c6b9dda 0x209401b8c6a996b 0x33162db8e5a98d7) (w 0x1aba2c7c58f1461 0xbc29d4a318d26 0x17c266dc411175a 0x29fa611cc230b4a)) (q (w 0x9e253fc3d7051e 0x1b24651869304ee 0x9ec1d4830907ae 0x2ebc1008103037e) (w 0x237c3b0878d0252 0x26340cb80690c9a 0x14f46298717136e 0x26742d4890d1252))) (q (q (w 0x15a46114cf7806e 0x250c67b895a9847 0x2ca412c82518d6 0x58e09b81631eae) (w 0x31ae2ea809f02f5 0x33de2ce85ad1335 0x2e161ea8b8507b5 0x84c7b8824d0379)) (q (w 0x341e133822e837b 0x1b0c3748ce1118d 0x14f446e88009a13 0x6244ad899d0b52) (w 0x3bb449b4801806e 0xdc40089431a2b 0x297c7b84801904a 0x3d1418090c9057e)))) (q (q (q (w 0x6240ef83110752 0x297c5bd894294bf 0x232a400c8251002 0x28c2412c5a90b62) (w 0x297e65c82a50a02 0x33820b1c08302c5 0x32fa670c6771d52 0xb3265fc6e70bae)) (q (w 0x143478042af855e 0x2ec60788bb09a43 0x22d446a85a914bd 0x256a692c1811dda) (w 0x34966928d359dda 0x6044128a5f1195 0x194692894f1152 0x200401b810d0252))) (q (q (w 0x34e6776894e9a4b 0x27ec7128d4192b6 0x43401b8d250ebe 0xe746904d259002) (w 0x27d477c8d010a8a 0x340608682e508ea 0x2682690ccbf13a9 0x20946908eed197e)) (q (w 0xdc6a080370302 0x1dde2db87769a83 0x1692692cd251a81 0x13f42f784710802) (w 0x26744c688b50ad2 0x11844694401904a 0x349401b84011a87 0x60c09480570302)))))) (q (q (q (q (q (w 0x3502200c801021a 0x10043af89fb1c4a 0x1b3a200c801021a 0x3494200895b145e) (w 0x82c05c4401806e 0x28ac37482530d02 0x16a453f8e210e22 0x28be3df8d5e8417)) (q (w 0x82e01b820b1339 0x3c040bc812b0181 0xbc42de8a2b013a 0x1ea43d889fb1a02) (w 0xddc6518fb104ae 0x189445a82a10416 0xab40f782e508ea 0x194086812900ae))) (q (q (w 0x434094805b00c2 0x3ec451c40c196f6 0x2a144fd8f83071e 0xab406087610ebe) (w 0xdc5bd899d0b52 0x304611898c8183 0xdc5bd899d0b52 0x9e483f81788183)) (q (w 0x163a095c4c9098e 0x267406089d50b52 0x200401b840116f6 0x82e776891c8183) (w 0x30601b80c11252 0x263460c8f6f136d 0x1ef45428765198e 0xdc4ce82ad0f6e)))) (q (q (q (w 0x389469042a1921a 0xa8401b899d0b52 0xc7c368895b021a 0x1006060880105ca) (w 0xf64264c3671b21 0xa847c1838f170a 0xc8c01b899d0b52 0x100440080c105ca)) (q (w 0xdc6638ade8543 0x22645cd8d928803 0x15ac2d4803b0bee 0xebc4ca458f9202) (w 0xdc2c78eed1ede 0x3043b08a850542 0x234a1d7c801055a 0xdc40083af0802))) (q (q (w 0x30615084610182 0x2474150c56b1745 0x30449483af806e 0x10061fb8e6c8183) (w 0x77c0ed8cb91181 0x14d422f8df08b1f 0x1b1c7ac86af0232 0x356414686931ece)) (q (w 0x29c45898cb90702 0xf92400c5b703be 0x1044205800b001a 0x341f485388823) (w 0x234e00580071b06 0x6f251cc1e31971 0x163c33881bd851a 0xc842db8ee31972))))) (q (q (q (q (w 0x200446a458f9182 0x38406b853d0b1e 0x280c620458f8182 0x16dc51c8cb90d26) (w 0x163c193894311aa 0xdc4ce80c101c2 0xf7c1f085428b1f 0xf86000902887bf)) (q (w 0x3de44f683a114fd 0x1b0c29c837902c2 0xde42db8cc50e22 0xdc4a1899d11aa) (w 0x163c06080e101ae 0x2006093845c8b1f 0x2d922c7c58f1251 0x27b62db86e90a26))) (q (q (w 0x32e477181db0379 0x403c17a41bd8452 0xd143888a870dd2 0x314c4db81970596) (w 0x1edc54281bd121a 0x23544ad85b71c4a 0xdc15680e1133a 0x3041908929021a)) (q (w 0x61a0dec58f05ca 0x2e120c3c1970322 0x3fb46e3422986f2 0x1ba429c88c708f6) (w 0x29a45ce87110d86 0xde42db88f3198a 0xdc070899d11aa 0x24a40de80c101ae)))) (q (q (q (w 0x28a2165ceed037b 0x24dc01b853d1482 0x30407080370596 0x297c0c188a88643) (w 0x163e172894f063e 0x32e42c783791925 0x266a2c7c8cb104a 0x163c36843cd879a)) (q (w 0x3840de80370596 0x6f2165c3210182 0x61a0dec2cb075e 0x61e1728475055a) (w 0x2352165c1390019 0x3840de89d50eee 0x3bb401b899d0182 0xebe34d8f0a8643))) (q (q (w 0xebc1b68f150799 0x268446586e72032 0x3840de80370642 0x16cc82f40c18182) (w 0x370477d85dd0bca 0x247437388ed18ba 0x3040de892d006e 0xe740e08aea837b)) (q (w 0xf3604d80b28643 0x3e92088c11119d1 0x2f422c7c197173e 0x1dde46f887901ae) (w 0x1c4c37586790501 0x105476542818e22 0x23b651a8fa490f3 0x8d2479c2ad1f49)))))))) (q (q (q (q (q (q (w 0xc5c1e94235953e 0x1944c64a298546 0x3a6c2124a35916a 0x3f429c442586e6) (w 0x34003800b07d2 0x3dba51cc67d0822 0x21143c9874b0026 0x19240cb857910da)) (q (w 0x3c12009c1c7055a 0x15e61808303037e 0x29062db83790501 0x211e6458847175d) (w 0x104252fc52f0c35 0x29c66f490c10dd2 0x2e4c17886b9104d 0x29fe7c78640904f))) (q (q (w 0x209e52686bd104d 0x21d2526c00d01f9 0x1b0c333853907da 0x1aec788870c90eb) (w 0x16a43bb8fa50d86 0x1c423bbc19713d6 0x1ddc1a28e2110ea 0x27ac2d488df01ae)) (q (w 0x234c0038a4c8eef 0x17dc44c887109ea 0x21d62d4837911ba 0x293661e8b011a6d) (w 0x13a485a84d30d59 0x18847d7853895bf 0x328c6c890829603 0x172462e4b1386ce)))) (q (q (q (w 0x1dde5428776970b 0x6ea5cdc1c71915 0xae4691830b191e 0x17948304b9f86e6) (w 0x6641fb86129747 0x31fa5e8c64d0c27 0xec47294c199946 0x41f475d822e98a7)) (q (w 0x19c436086eb0e5a 0x324e35185f298ff 0x21c4508867711a5 0x16a471d887891a7) (w 0x209e086882690f3 0x10844134ce9838e 0x30c07e4827838e 0x3486413898c9a03))) (q (q (w 0x2f8a5e6cbcd1f05 0x2e9c6634d238626 0x3bcc3608974974f 0x19c46f486d114d2) (w 0x19dc361887892eb 0x21d443cce210e22 0x1b0c76548758b52 0x3ec71087111b8e)) (q (w 0x22644694d2585aa 0x16a469248d38b52 0x104451c8eaa9a4b 0x2c1f44a398b52) (w 0x2a045da86c308e6 0x16a42088a391d96 0x28e606b812888e7 0x2e1a1c1cf2d0705))))) (q (q (q (q (w 0x1c3433b899b0b92 0x1b9e3738d4919ee 0x2c4a540c64b104d 0x8145f64b8789d2) (w 0x351658c83b49a83 0x2e867298ba31741 0x2e8e05a824f0041 0x37a453486c103ed)) (q (w 0xb6429c41f78ce2 0xa4c11742d9995e 0x354669689ce995f 0x2bb26add0ad0e35) (w 0x357e2a18545007e 0x18d443481c30d19 0x143429f873b0c62 0x106c2a08a7e8a7f))) (q (q (w 0x191636086448c63 0x9e2235c40508d5 0x10845ad4a7f814a 0x1f6e3ed8b0096b7) (w 0x33862b485a919c1 0x2d9a6b2c10d1c49 0x11c2334d6d8a26 0x4641844d7388e2)) (q (w 0x139427880069aeb 0x359e0308d669b07 0x15225f4cbe91e45 0x1c664fa8bd70e32) (w 0x110a6c3c4d102f1 0x362631e863f00a6 0x35d200fc199003d 0x8ac1c14d7583ce)))) (q (q (q (w 0xa0c0338e749b1b 0x26dc45a81970eee 0x3706776890c80cf 0x1fac42482911499) (w 0x26dc4ad87771832 0x293632584210b52 0x32e413d86851871 0x23540df8201187a)) (q (w 0x211c033878d1092 0x29340cb87770302 0x209c77689b71286 0x16a46e0864b00d2) (w 0x19c77689c080cf 0x1dde776898c80cf 0xa84494406780ce 0x6044ad406780ce))) (q (q (w 0x3cb46908943173e 0x19c30c88d50b52 0x270448689b70c92 0x2fac69288d28543) (w 0x19e03382a10ad6 0xa86488839711ed 0x19c0de861913bd 0xdcc14048279dda)) (q (w 0x16a403381bd104e 0x39b435e8a908503 0x209e0cb864d07e6 0x20f2469c11d18d5) (w 0x1a44654483d87e6 0x2e7e08e8bc4949b 0x3f52563cac70a4d 0x128403f4c398382)))))) (q (q (q (q (w 0x12862c4800c80ff 0x39461c8cc105e1 0x2a4a690c2ad01b2 0x7a2549c39d039a) (w 0x349631f863d00a6 0x16541668a3f0e01 0x36426e7c35d01d6 0x20846148c9706c6)) (q (w 0x2a5c57c90a886c7 0x3292410c5050eca 0x17c2652c0eb1c82 0x9d41e04dd58b3a) (w 0x378e1bb8df69bbb 0x3e126f8c3770e25 0xc226fbc09d0536 0x37dc5e48a011406))) (q (q (w 0x5ec2ad804d088a 0x122c09e83a9023a 0x37542b18ea50a2e 0xdc48f413d8b8e) (w 0x1944c14a01923a 0xc4c4d540659152 0x19a09ecbe3027a 0xc4c4ce85691bd2)) (q (w 0x29d40de803717c6 0x7bc09e86e90b3a 0x3f24486403b8076 0x15ac7e489009407) (w 0xec50183130da6 0x328201dc13d006e 0x19a09ecfc90616 0x2672369c5a911ba)))) (q (q (q (w 0x6f43698a039a46 0x2e1a369cfc9027a 0x1b4c67b8c4f0ce2 0x1b4c60a86d31bd2) (w 0xf4456f84108da7 0x328c3838bcb1602 0x1b047e4803b06ee 0x1b0c2d487430d8a)) (q (w 0x1b4c50185a914d2 0x15a444c8d088e0f 0x280c2d480670472 0x1b4c383813d037a) (w 0x10d46e340679f92 0x7ac4ce8e0b1c42 0x409c182822506ee 0x240028bdf022e))) (q (q (w 0x32d44d5413d8582 0x4f6033813d1326 0x267211cc42f0aa5 0x10d6033899317be) (w 0x15744da80fd10ed 0x32d411489ab0a22 0x19c09e84350b52 0x2fe41f2413d884a)) (q (w 0x21d472e85571a9e 0x14442ae8e0b136a 0x267418989ab0076 0x19c212813d0626) (w 0x27b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,3984960646211910934569),(10,6235476935654773530676),(12,6235476935654773530689),(13,631421359645224706064170565801),(15,1072086601907026440054445768709),(16,62871669684270893469147278),(27,16979255381),(29,139102919336119),(30,98967322140813),(46,99135754523020228232028167),(50,954873081829687305),(51,1139516820878450772),(53,106115221553213),(63,9887945740058032709636),(76,8154397711225463095432),(83,8191282194922742087814),(88,792713258406576263),(94,7261835529744121302002566739337220),(95,1270064574820999191),(96,1139537711398051893),(104,100067639189659),(105,117661972979867),(110,136901412061238),(118,1040432681274671254),(135,8707903660211597377704),(136,11437373169107428777991),(143,1121514516997644423),(149,517521505343009488080813138062),(156,9224371956933029240979),(158,9335079428127227969620),(164,127007486189734),(175,7564052382712138514580),(177,5792975780109901430917),(178,8228238735114278961292),(190,999903581216817175),(195,421967749017621098016838501415330152333316),(196,16711606441),(197,1139536614034833596),(198,1130524467044843668),(207,10773132750418941878276),(208,10773348927599370633253),(209,10773348923201055662084),(210,10773389486384832880644),(218,1062975419295572101),(222,139103724535895),(232,869298094524932253),(233,10847144907794660253702),(234,6004321182859828938078344638955526),(248,6491138615640223706682639711019045),(250,127007486189744),(251,1139536614571647144),(252,9187550532427432124542),(253,8707894651364350263464),(257,16644767901),(259,17114579116),(261,136901277941812),(263,8621046651157975999391358970568708),(267,15839076497),(273,1806001728584532012),(275,8412562077158187901096),(276,1139531664957309085),(278,1711436585126027349),(279,12483674284),(282,1022569606016082725675769102377),(284,8191327264458147487945),(286,1639370194458083389),(290,1035950524204638342),(291,139102181236912),(300,995408780232728640),(308,936862533826240647),(312,2150098845719558045365482201071620),(313,136354274590877),(315,8523413693230765957263),(320,9335079439123485098071),(323,32038895664264827462058000),(325,16644825297),(333,106115355779217),(336,9371765736939972976680),(343,1387141674538803220),(347,163425616602537183589726994436),(354,1481731012152557588),(356,127007553347760),(357,75566055071188231870718099),(364,5132034006641536016460541922353333),(372,314474552378751811843661570103),(378,136354207498444),(390,101717107875892),(400,11437553313092724973609),(405,20936679731121633869407526882149187588),(407,126941712344346214680379418),(415,1148524020133961878),(416,124258908332187),(419,76473745609631424151191720),(423,1121501872546807976),(424,861707821686683709761101463568),(428,11363433064927097757716),(431,3791296842547965798876687812898302277837701124),(432,122060556329105),(433,12953518261),(437,16711909577),(438,139100905914525),(449,139102986346670),(451,1135012671898681500),(452,77078282130749907755303060),(453,1135011022027219100),(454,918843738142515350),(456,14905446628856175190060),(463,1148554259187024084),(464,106115691372716),(466,140200686117036),(467,20771439044079435217917081348699865134),(471,140204712976591),(474,140200551833772),(475,17114325164),(486,936828446482432135),(495,188022797295683),(496,402911604467305548626650698080924291088388),(497,224307217989731),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(510,11363649242107861958661),(511,487301963811353673864738312059618219671556),(512,2109620692289085414817490589089797),(515,8117540287063193264261),(520,1031444175731146949),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1026937276964839556),(530,139101174423733),(533,12027736546106405347334),(534,12027736550504854511622),(539,8191327264457543311495),(542,8191322758109539254407),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(551,1121517265708711990),(560,2040009),(561,127001042673703),(565,8449568166842304348296),(569,76473007681314534593249460),(570,1491011),(572,9150409305613543809165),(573,127008761307337),(574,140204712960188),(575,15053020595190753755202),(577,112709740839044),(579,136900472537128),(580,113809252466820),(582,1860038328989442086),(583,120406322233476),(584,1121500773102297223),(588,15385052987366054699085),(590,1639370194458026028),(592,619037123143192010986097950867),(595,130307027861709),(606,13208337187768711651407),(608,115465033918169381509677135),(612,139101174472881),(614,14765646023),(627,8781650092015966797969),(647,1130507972356915350),(654,981902380739747986),(657,139101174431913),(661,129756131041456),(667,8449581680390569533588),(671,32702504223801040661532872537432493869632418004996),(678,120960776331472),(680,122608969900183),(687,968391031363379333),(688,16711868629),(691,16711868617),(694,136903493492920),(700,3854113441943198152676959230550089),(701,1270067325613342747),(707,314465182133603519358027825172),(711,881506399244266231986502672425),(713,1076487319165960318),(715,262471399174598936929398964252),(716,92369446248488),(722,16644825292),(766,228699895136264),(768,15436906723),(770,990912325082054796),(771,8707894651362471190696),(773,140204712624285),(774,1878122546353291284),(777,107598235323386771469049861),(780,139102516584605),(792,767592648161374726387134816306),(796,309517654545131344502293340220),(802,1130534363857469606),(810,69520245219352135872135336),(815,15237474523479968129046),(816,421971238626495623837783361260723659489286),(817,30830486416546749686530052),(818,8707903660210993332392),(822,1639370194458083372),(823,1040455771220271276),(833,1135037413527748780),(837,74961592098329422049026198),(838,1648386740299874350),(848,1144045712428351662),(863,1927607717301207090),(874,16711753912),(880,123315119627687931564097602),(882,257522056942897136030431387656),(883,140204712820820),(889,628949710622483078592865738907),(897,257517825333530544712203034632),(900,17114808383),(907,16980287689),(908,1022576859681883557469633372182),(918,1139536614974136489),(919,30225949719762040749342724),(920,1135044007576961088),(921,129659803073003585993244677),(922,1787965337157812228),(923,1139536612759666865),(924,1823994134176776196),(925,1842008532686258180),(926,7748447747163028619411),(927,15385147558008749203476),(928,4612100396326377136148),(929,1139536612759625909),(930,124824616366432827151122451),(931,562996686222671901),(932,126033542186047456325828627),(933,3547445),(934,106115489980583),(935,122060287844497),(936,14093884496541143916583),(937,3219725),(939,3318029),(940,1751958533056086060),(941,1769972931565568044),(942,126035017979635242799349786),(946,3514649),(947,3547417),(948,3186971),(949,3219739),(952,3318043),(953,3350811),(954,3514653),(955,14295826504),(958,3252517),(960,3350821),(962,564556275143456272935235666085),(964,3350823),(967,3481897),(969,3547433),(970,14352044320389790793794),(971,14499618272979467206722),(972,1783483730447679532),(973,307041169708493860410606764060),(974,1819512527466643500),(975,1842030525603495980),(976,32039854998555396720312336),(979,14942340130748496445506),(981,8117414164280441471109),(982,1117010918041362486),(985,1535774205868941348),(986,16711688375),(988,3137847),(991,3547447),(992,218259904036963),(993,1139536614974521517),(994,140204377366732),(995,999899734134145166),(996,93091014645392451370721300),(997,17114833089),(998,756685010740740136),(1003,3547457),(1004,1535760461839237140),(1005,39216871107069651019518920144669016232),(1006,3252551),(1007,119688268305299409180672066),(1008,3468402264857574301716),(1009,14462706768234515324934),(1010,3252585),(1011,17114562705),(1014,3449161),(1015,3481929),(1016,3514697),(1018,1878068121400131634),(1019,1945622115810689074),(1020,14610298737421724516418),(1021,140204444541154),(1022,1824002384541089808),(1023,3318111),(1024,12101532530700077006869),(1027,1026900988382969956),(1028,900800198816596040),(1031,262474421489161483201370275844),(1032,8191178622027387027601),(1034,1135037963283333292),(1036,31133566489239492302766102),(1038,3449175),(1040,1062184593451192378466970550292),(1042,139103052660764),(1043,30528992889953937791459348),(1045,38085074455495893286748226),(1046,954843394345042004),(1047,864771401797632064),(1049,1134987379439861884),(1050,1143994578694602878),(1051,963850593599782998),(1052,819735405523927094),(1054,13134563722822712729673),(1055,3449189),(1056,3481957),(1059,255046176679795866753950859272),(1061,3449191),(1062,3481959),(1066,1035908187637710950),(1072,274854729019115366590001463342),(1074,810728206269186100),(1075,136902620119112),(1077,475426708082689692630238068884),(1078,13134568225872583925796),(1079,657604719426961424),(1080,1139531116745236680),(1081,11363464594523139973161),(1082,76472970778817537779441844),(1084,76472970796833586428838076),(1085,1139527817203187846),(1087,936843839980814476),(1088,51177428023221085793878941840464576518),(1092,3137845),(1093,51177427936563469212387987541813526534),(1100,14765719759),(1106,125908377215112),(1113,17114808503),(1117,8744788131814651240580),(1122,7674768869354344947848),(1123,136354073264332),(1129,968387732090314897),(1133,981897982156275784),(1134,14765695177),(1135,1032518465439133596883513319444),(1136,28412966863738020437475350),(1137,619038331847659695132846284983),(1138,1144044063160664238),(1139,14497276049),(1140,954875284611965093),(1141,16980222128),(1142,250083535267882063511752671273),(1143,14430052487),(1144,139102718107836),(1145,11363649245956488470569),(1150,15385471813333629181972),(1157,33551602663459632861003820),(1164,1950113068638199830),(1171,257522055762161382530610438152),(1176,923334691171475592),(1177,115759333124481663594061846),(1184,954875284611965077),(1189,999919526551462038),(1196,136354073288849),(1201,15973785805),(1203,9335079421529151479956),(1205,8486403092793753395252),(1207,983027757818548728225922727940),(1208,11363433067675876753413),(1209,9371972920119111884869),(1210,1139547610292125864),(1212,136349240836228),(1214,131405532577964),(1215,9371513495230343659596),(1216,122060556402895),(1229,981901280825409620),(1236,981902380337037398),(1242,139102651064453),(1247,8707894651362471149736),(1252,815249400095998013),(1254,15973843089),(1256,13134545706772720951337),(1260,12618036868861838114889),(1261,828761848849604741),(1262,855785096552554646),(1263,16644571292),(1264,1720444885033271358),(1265,1540282755446382614),(1266,779213455781740692),(1267,1878069770868924493),(1268,3800421137435417001991),(1269,3416421),(1270,1139532766214004893),(1271,1387155418501308469),(1272,1387155418501275701),(1273,9408812373322977894598),(1274,3383639),(1275,2810185),(1276,255044061059611549399232200712),(1277,3383607),(1278,3416445),(1279,140202498261199),(1280,1139528367697461300),(1281,1139527266910789716),(1282,140203706269907),(1283,38386863152510234679238678),(1284,2810137),(1285,4686035996358532931639),(1286,122609238179892),(1287,1540282755446104086),(1288,9335115471769868869780),(1289,1396149973036736534),(1290,140204712829133),(1291,1531274456680013844),(1292,3383679),(1293,846776246285262988),(1294,118211393167510),(1295,7969952822025367224453),(1296,7969952822025367494789),(1297,1387141674136125469),(1298,1387154319325175837),(1299,17114833086),(1300,869299194305093801),(1301,12953575596),(1302,13208364209916567396422),(1303,1400689311288639550),(1304,127007553093807),(1305,114911045230644),(1306,136352864796681),(1307,12950091770787864870978),(1308,153941627289608),(1309,1544781406935744532),(1310,140203236507820),(1311,3121461),(1312,139102516682909),(1313,38386604889075008240279605),(1314,1148519072331514006),(1315,107598235323379625314820132),(1316,1148519072331612310),(1317,3416405),(1318,127008962633926),(1319,631425591512791665171691634845),(1320,3449173),(1321,136903627784342),(1322,972894631594926281),(1323,139648446742593),(1324,999917878962102407),(1325,14093884498192558989367),(1326,1270066224088440850),(1327,8707894651365222981845),(1328,8117540287063462060180),(1329,954875284611965063),(1330,960734561463297070718536450052),(1331,1387155418165714980),(1332,139103590645948),(1333,262470492037476332793191841836),(1334,846777897163399315),(1335,959370087072440467),(1336,1139536614571811022),(1337,127008761045158),(1338,1139548159443738805),(1339,17114833053),(1340,120960709206164),(1341,140202632290488),(1342,1139548159443640477),(1343,8781582528674029494438),(1344,463918595274367017),(1345,105015844151461),(1346,3416373),(1347,139101979771037),(1348,12581062299975925776413),(1349,32039670540121858879045636),(1350,25692699239112873404039188),(1351,139103120367761),(1352,257522057164249056065618214932),(1353,314473646274736963223181254703),(1354,1148554809681158351),(1355,3514709),(1356,16711590057),(1357,139102986403949),(1358,6678478045741919027240),(1359,3383655),(1360,139104194699472),(1361,9335052421375286984858),(1362,15384967400829514850324),(1363,139104999612573),(1364,999919524336812174),(1365,1144045712428294318),(1366,130855844028613),(1367,118761216073925),(1368,106115624272041),(1369,307041169782294347504327082012),(1370,1715904446934171668),(1371,3121509),(1372,1391681012522254396),(1373,11437553318590417354790),(1374,76774980796219570812993671),(1375,1031448573777617060),(1376,1017933926738911410),(1377,972890232944361608),(1378,16711852233),(1379,102770058275970783923052564),(1380,314474552120465865215484370999),(1381,1724930340168548422),(1382,1071971072939991207),(1383,136900472635432),(1384,38387896201690914952200230),(1385,1148517422460141725),(1386,118761148891286),(1387,4612068857384486019092),(1388,139100905971886),(1389,1878069772278267964),(1390,1387141674270367780),(1392,1711471770639220844),(1393,38388006841633956350369812),(1394,12581147876616525348872),(1395,139102919516317),(1396,75564985024914070546292893),(1397,1396149973036736550),(1398,262474119257666047147497807878),(1399,76774980764688875326193806),(1400,995412079304810661),(1401,828762948898046100),(1402,1126024165750956215),(1403,3121495),(1404,3514711),(1405,1400667318371532822),(1406,140202162528440),(1407,1531278304836354068),(1409,1711437685778513980),(1410,106115221610653),(1411,109961632350273),(1412,122060086575261),(1413,8412616123095850721344),(1414,125909249663172),(1415,12101519016052702871593),(1416,106114683756605),(1417,9335115465172194959549),(1418,1071976571437711533),(1419,130855844028589),(1420,15973613741),(1421,1135037963283595468),(1422,833265998501306502),(1423,140204578291884),(1424,4686022490505305563183),(1425,936857034120347781),(1426,127008760733831),(1427,106115221553309),(1428,12544240884268099321929),(1429,98966516178965),(1430,262470492369558262365773406226),(1431,8154388734265127051316),(1432,114860497212360430753120276),(1433,999903583431532694),(1434,8412616116498780954676),(1435,563000536660975669),(1436,8412616117598292582454),(1437,14020088513049064480837),(1438,130849199235121),(1439,1531305793096949828),(1440,846777897297813668),(1441,21103644603738430964414112925221240876),(1442,32038895664264827462000656),(1443,1026930671908069381),(1444,1711498158918287452),(1445,8449437548707872874653),(1446,1121496924677243028),(1447,2150190453584585897409895756611588),(1448,58035080926042198874169384),(1449,886458763938104537795170590758),(1450,77075810226509978452623383),(1451,37783433354950489835978772),(1452,114861087508177387602452557),(1453,99135754595085519187116073),(1454,106115557138606),(1455,103915996954781),(1456,15385147558010427047996),(1457,139103590383780),(1458,9224371956933029675165),(1459,1148538865957093533),(1460,139103590695076),(1461,169876023050248),(1462,108210298305266000844955695),(1463,900805693085909013),(1464,13171443665532405186568),(1465,1139548709937578153),(1466,900812295524917382),(1467,828761849185280148),(1468,115461676867485035196833886),(1469,16711688361),(1470,1121499673590669476),(1471,92368641007625),(1472,1121500773102297238),(1473,140202632290461),(1474,140204511650011),(1476,4685968444562810036279),(1477,2793753),(1478,16711606453),(1479,2810165),(1480,1265559329550417942),(1481,26297162157928486757777430),(1482,563017029335293981),(1483,1950105371452784676),(1484,905320292661993605),(1485,108202661339699891323461673),(1486,139103456428220),(1487,122060220833975),(1488,17114456236),(1489,62871669742819887648219278),(1490,9187442420738211446838),(1491,215423631761244701193729769492),(1492,1396146124611698710),(1493,12618969110134265028615),(1494,1031448573777313925),(1495,89464237222577360865640456),(1496,990909028627619987),(1497,7674638263315883761806),(1498,8449599696438547423365),(1499,10920927395334150496294),(1500,1126024165952250003),(1501,117110270566547),(1502,140203706269883),(1503,2535603289261842402432283144724521),(1504,990912327162503316),(1505,122055791108238),(1506,122060220833942),(1507,9298023808193998979227),(1508,113260906021007),(1510,26296424243129542303432724),(1511,17114808558),(1512,13134536697924534214661),(1513,15973589168),(1514,10920940906132697063462),(1515,124825649627337670324174870),(1516,869299194036658321),(1517,819740899793092629),(1518,1531292598621872157),(1519,16711868600),(1520,17614096554156082120668583234478899241),(1522,114360954527880),(1523,12544348966810663755796),(1524,115758705980227952252215369),(1525,16711852216),(1526,127008962560166),(1527,106115624272045),(1528,15348159487672958091272),(1529,1607853794636169276),(1530,972895731106570438),(1531,120411020517574),(1533,74961592143371466979074180),(1534,2810153),(1535,3468402264857574031380),(1536,109960826789897),(1537,106115557081245),(1538,17114808510),(1539,106115490054327),(1540,120960776249545),(1541,102266125279367),(1542,7261914757906635710466344683380773),(1543,896317493198864519),(1544,267426484283635815526437519368),(1545,314470321470415540720478142508),(1547,118760746287240),(1548,139102986444974),(1549,1071983720276615343),(1550,995397782700515474),(1551,31133234447846165530722324),(1552,12953510069),(1553,1139547059932274889),(1554,37783433354946641343717405),(1555,1117023562760503398),(1556,12953551032),(1557,841868142126996347231526092820),(1558,1769679),(1559,14497276112),(1560,14497276111),(1561,118761216123037),(1562,120411020517533),(1563,828762948695810071),(1564,2150098843603716459575852614696964),(1565,56494339979131811446129349467662991366),(1566,13208364209366677250121),(1567,127008760193063),(1568,1040432681274720431),(1569,8117504253864033755205),(1570,9224227824150620029085),(1571,9408708773487305965734),(1572,846777897163235461),(1573,990895284665163924),(1574,105014636109975),(1575,139105000005820),(1576,1035945576267300947),(1577,17114456257),(1578,1031448570488758405),(1579,140203706310846),(1580,140200686059701),(1581,1022420481855627428),(1582,140204511650014),(1583,1022418282630906004),(1584,15053034108739421585474),(1585,113812943798447),(1586,106115220627517),(1587,1130533264211607716),(1588,1121512867729408064),(1589,113812205387921),(1590,74961075566961964667256977),(1591,9298023808193663434908),(1592,8449437547608159715461),(1593,1076461478293684399),(1594,140200686051497),(1595,828762948898250902),(1596,31133566511758590756855849),(1597,262470492295739760873408970758),(1598,1148536666665402503),(1599,1139548709803647145),(1600,1017928977191755954),(1601,869295895434616982),(1602,96766755176584),(1603,8117414159882394960005),(1604,1148555359906635985),(1605,13208332683068834390054),(1606,1724930340168548374),(1607,846777897163571333),(1608,8781650092566125265041),(1609,131407546138844),(1610,140203236270257),(1611,106115221553324),(1612,116558702747783),(1613,140204645843151),(1614,102761830983071316857487369),(1615,125909249663177),(1616,9335079428127295185064),(1617,139101174472878),(1618,37782068178777850683736093),(1619,139102919237789),(1620,130857387729094),(1621,1720444885033402430),(1622,140202632265900),(1623,102266461061265),(1624,140202632134828),(1625,9298185943824139460677),(1626,136903493427383),(1627,16644177985),(1628,139102986289309),(1629,12544240884268099248157),(1630,8458230325794783761826883509592132),(1631,140204712976604),(1632,1787965339640979460),(1633,64079746868077093224218708),(1634,1139540462392582301),(1635,10330568534580795875348),(1636,14765719697),(1637,12581071311573361172500),(1638,118209647976595),(1639,129756332417199),(1640,1396163717401862163),(1641,170428463505427),(1642,71335072920924164893999236),(1643,106115690905654),(1644,1396161518378606614),(1645,8449626720235536687237),(1646,140204712845505),(1647,108202698242201285109932073),(1648,139102516781257),(1649,136354408882380),(1650,75564874335436931207626909),(1651,12101519022650443767849),(1652,3837386685926659776553),(1653,2150190453584401461496005454520324),(1654,37783433336941040001228877),(1655,140200686092464),(1656,103374594950228149008785430),(1657,208924121587772),(1658,564567156693471051244407005341),(1659,1139532215988371540),(1660,1711436584052072507),(1661,136353871487108),(1662,1720444884831576111),(1663,139103590326429),(1664,810733704968315012),(1665,959372835784401053),(1666,17114833079),(1667,105015844151468),(1669,1148539963723669685),(1670,1396146124343336982),(1671,15385147564608570695757),(1672,115464222261428487545389103),(1673,1261048029314711559),(1674,136901412159542),(1675,6896281739058667973788143892611076),(1676,140204712902876),(1677,16711925961),(1678,140203236393136),(1679,13134568226422474448964),(1680,65969227100266819955277148344132378645),(1682,8781690634856698331304),(1683,968378385771675814),(1684,8523413684433464918163),(1685,9335043396581295685780),(1686,210015244607582),(1687,262470492295739762522475110406),(1688,881516070503235683983752314957),(1689,140203236507838),(1690,14295760960),(1691,12101532530700077023273),(1692,136902083248192),(1693,227056332455986),(1694,1026940575633997924),(1695,10920940921525859852293),(1696,8523427195232548364453),(1697,16710795336),(1698,1148548760823390391),(1699,1720444884026376251),(1700,17114833103),(1701,140204712566957),(1702,113811265822860),(1703,8043748802220925706372),(1704,210023767433310),(1705,269902968788186869195566759980),(1706,1121515618052923526),(1707,14905446628855839596585),(1708,127008761110703),(1709,945896811412547758550583722047),(1710,1711471770773463132),(1711,56826647007791321735487001621160362056),(1712,1531292598890307652),(1713,140202632290476),(1714,11437553330685716389941),(1715,12101532542244949114885),(1716,1117003217700716560),(1717,89464348038150891455676424),(1718,1148538865957118109),(1719,106115624304785),(1720,188022327394323),(1721,972891882211803271),(1722,1040435979809603719),(1723,1117012568382750921),(1724,136354073288905),(1725,9150566957442380726447),(1726,139103590383803),(1727,140203706155153),(1728,127006881996969),(1729,119860794826885),(1730,1148548762367148230),(1731,999912930085945498),(1732,8781690634858846077128),(1733,1148539963455217821),(1734,139102986395829),(1735,1148536114828992693),(1736,12953534641),(1737,981897982156013608),(1738,1130504673687797908),(1739,8523395679381877997718),(1740,959366236432547868),(1741,106115490054289),(1742,16711688373),(1743,564557484106178380711255556244),(1744,936844939492442252),(1745,38385793119740276307787798),(1746,107598235323386772274618404),(1747,8523413684433464918150),(1748,972891882211819653),(1749,68916741666351189388239046),(1750,136901277843508),(1751,7969952822025031950483),(1752,1715941285204705342),(1753,8523395679932774531204),(1754,1720444885033402462),(1755,136903694753973),(1756,1531292598487629853),(1757,923346238124040346),(1758,8117490733720443977873),(1759,114360954527884),(1760,14295564328),(1761,7859141737249454276765),(1762,107599010100150317097787465),(1763,1067478469435760772),(1764,11437445232199360462895),(1765,421967749342159459622661963987299036446724),(1766,936845489248256133),(1767,37783433354946639397535773),(1768,1148538315999994054),(1769,1531279404817883141),(1770,139103120875736),(1771,14020088513050138124341),(1772,1144052860663316671),(1773,1540287703248609299),(1774,9372022455321329352886),(1775,122060287893705),(1776,14497210569),(1777,139102986444973),(1778,139104865722574),(1779,1139529467276329108),(1780,139105000005852),(1781,139103590645979),(1782,14020088505352483135548),(1783,1544804499364626494),(1784,1139540462862344365),(1785,1121515616441270326),(1786,125908041703600),(1789,7674638263315883761800),(1790,990912328840544404),(1791,125909249466541),(1792,129757876101284),(1793,129757876101316),(1794,824251100920053800),(1795,6936718951975306297477),(1796,12618036868861838041110),(1797,139102651064516),(1799,56826646987983072070380302455825514500),(1800,98966516015156),(1801,272378244514564324466885181462),(1803,9408839377876499710124),(1805,31133566480230643780583444),(1806,1031445275242807497),(1807,1035925232349929606),(1808,139104060350652),(1809,15839338672),(1810,11437553318590417379350),(1812,1540353673946374166),(1813,8449437547608159789189),(1814,14899929289),(1815,1540278906820018231),(1818,1126026915805282482),(1819,1387141674270367764),(1820,126035202730823648683679797),(1821,990910679573217413),(1822,972894631259308180),(1823,1139541011276013700),(1825,140202632265903),(1827,122060556394697),(1828,14899970193),(1831,113812205592726),(1832,140203706147006),(1833,17114456254),(1836,8449626707038980866180),(1840,17114710206),(1842,626467483794048822777889587368),(1845,122060287893649),(1846,257522057164172478927826354196),(1847,36875853429412795251048468),(1848,74959156772283884069601345),(1849,1400686560898859058),(1851,1148554258918539421),(1852,13245217148622695071785),(1853,15385134050509878386741),(1855,972891332455989384),(1856,2040023),(1857,999917878962176135),(1858,999917878962151559),(1859,11363757346092111814709),(1860,102769025226775806978719749),(1861,1040453574143393927),(1862,14765719757),(1863,1130525566757953671),(1865,1040457422433755271),(1866,999920078052499657),(1867,8117436686676624883860),(1868,17114562768),(1869,139101174407337),(1871,1148538865755807952),(1872,990910679572709523),(1873,127008962543780),(1879,8117490733720444027025),(1880,999917878492373149),(1881,9335178527110910673080),(1882,11437553318590417354774),(1883,17114530000),(1884,999919528296767623),(1886,140201692881072),(1887,569519521424225367597751271558),(1888,999919528296767638),(1889,8449559153044570308740),(1892,126035018141776923609833493),(1893,1139529467276443844),(1894,1261055729318658055),(1895,1441256895997812796),(1896,140203236565158),(1897,125909249400996),(1898,9408875406123427233942),(1900,1117018058960478249),(1901,1117014768144269524),(1902,1148517422661345425),(1903,923324245609709713),(1904,770030744659466993303550083092),(1905,9335115477817450897565),(1907,31133234447846165530992660),(1908,140203236311206),(1909,2150170653798176453410861407985708),(1910,2040021),(1911,1031448572972146821),(1913,1139536614571540648),(1914,15089819494550180372486),(1915,981889732597473426),(1916,1860038328989499447),(1918,309521885785499995704404811836),(1920,252559716987521837668862312452),(1921,139103590645924),(1923,1040455772025315463),(1926,591805162583386717836973244550),(1927,828762948495523990),(1931,139103724937380),(1932,950360688592978068),(1933,11474446838077608960055),(1934,69218825511269061470101669),(1935,8449626715836416032917),(1936,8523413693230765883526),(1939,136903694753961),(1944,999920077851197641),(1945,122060556378313),(1946,14295834781),(1947,12618036865013211799574),(1948,314470019275912684101796749334),(1950,1396163716931960851),(1951,15385147574503101579341),(1952,6004316231099598000573751083728900),(1953,14899847325),(1956,17114808513),(1957,14020088513049064382509),(1958,999917878961578119),(1959,1720444884026613847),(1960,140204712779966),(1961,2576128491667288936085707345477676),(1962,1950094376940568624),(1964,1022438075987951764),(1966,8412679160296561352741),(1970,1040455771220181158),(1971,1040432130780610710),(1973,999917878961954963),(1975,11363649242107862130708),(1977,139104060407987),(1978,954848888547090453),(1979,116558701961237),(1980,1067474069576982676),(1981,846777347407683748),(1982,1116979029653635204),(1984,1022421581635739802),(1985,1396163717401862197),(1986,1139516821348941998),(1987,130857387704359),(1988,130857387704455),(1989,7969930299079092674705),(1992,11437445230550093045801),(1993,1139516821214789813),(1994,1261054628464869384),(1996,990895282651873413),(1997,10920940906132697063460),(1999,1878047778421571637),(2000,2535563671855448907461402672087084),(2001,309521886043794948981476966473),(2002,11363649245956354228265),(2003,1035941177416278159),(2004,12544240880419607224340),(2005,106115221610672),(2006,262463237744594295481530769412),(2009,1387177408666705956),(2010,1396149973305188390),(2011,15385039467770274086965),(2012,118211795878045),(2013,12544348975607361216585),(2014,12618144960200965808201),(2015,32947139744644019507281964),(2017,89464348029149190027550728),(2018,1261054626384470024),(2019,107598235323386772274356229),(2020,139101174423721),(2021,15089936610131060293671),(2022,120960709165257),(2023,14020088513050138288205),(2024,12101532530700077006889),(2025,999920078052466833),(2027,1711436585126060123),(2028,1842020080779714564),(2029,1139547607807819828),(2030,100066027642934),(2031,16644276241),(2032,139101174489277),(2033,262474118076930293647676858374),(2034,14905541226988472623148),(2035,15385147574503235821645),(2037,51177427936563469212387985891740778502),(2039,130857722839185),(2040,1261055727171174407),(2041,1012738319093439253098075930628),(2046,17114652855),(2047,14020088513049668362285),(2049,1261030437128667143),(2050,1148555358832697527),(2052,1711436585125773371),(2053,14093884496544365289527),(2054,954878033391034500),(2056,7708216907519667877398570030694465),(2057,1010191111911895880212456988738),(2058,465523892247261688449806176431551201599492),(2061,14905446623357811671084),(2062,139105067114692),(2063,1711436585125814331),(2066,1040455772025577607),(2067,7121271975400583823510),(2070,89464532510089730620424200),(2071,9335083949869669654692),(2072,7305658333200229924999),(2073,140203236565190),(2075,1139516821348941981),(2076,93096623194273017586163732),(2078,16711753823),(2080,16644800728),(2082,855785096552431751),(2083,3468379745755697676296),(2085,76473081517828225436647592),(2086,999920075769561104),(2087,1135026966690889852),(2088,1035947774888738918),(2089,127008961519655),(2090,13960085615),(2091,12101532538946816909380),(2092,16644276289),(2093,31133566511758590756855830),(2095,981897982156111924),(2096,17114579119),(2099,819754093932625941),(2100,7261830578286269596025549368918039),(2103,12617964804669790674951),(2104,13134550211474074664996),(2105,1026919677798555669),(2107,1148519072331612183),(2109,1117022463114641508),(2110,12483698857),(2112,1802447),(2114,12819292332),(2115,139654687866952),(2117,1121502422502916148),(2120,136902083149888),(2121,981897982156128310),(2122,1117010369559912541),(2124,10847144917140509089798),(2125,136903963254929),(2127,1116984526607818884),(2128,16644177949),(2131,1842018981268070406),(2133,188567720722440),(2135,20771337599840442171142088128733569045),(2136,126034354081518715711144013),(2137,11363685274753373192237),(2138,14899970255),(2139,8191178623127905345686),(2141,106115221495965),(2144,139103590645956),(2146,106115624304826),(2148,136351724003460),(2151,136349911523349),(2153,6752210975541687255068),(2157,106115221553317),(2159,121509860581523),(2160,12349505588),(2162,6957344394524916403516558069637172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca21ac31317bd 0x15744da8bfb0b9a 0xec65a89ab0a22 0x19c212813d1406) (w 0xfcc68f40679f92 0x187412589be827b 0xdc3da89aa884b 0x158c11c455780ce)) (q (w 0x16c47ef42398b9a 0xb341a28a688da7 0x3a446f89b7150a 0x14a41f690388e0f) (w 0x292c54287070d7a 0x1b4c07488df136e 0x155c21a830b1252 0x2f24287470780ce))) (q (q (w 0x17cc0bd87110996 0x40c46a85d106f2 0x1c1c3b0812902fe 0xc2c49480e90da6) (w 0x22d41d4806300ce 0x3f7a383c557086a 0x1b4c2ab84350452 0x155c21a88b50e0e)) (q (w 0x25642e885f28453 0x10d4114803b0da7 0xea446947078aae 0x10d411487071bca) (w 0x10d47e4890d0aae 0x35e47e642298aae 0x7dc4db864d131a 0x36a41f44707921a)))) (q (q (q (w 0x10bc11c84371ed6 0x8e62e6856309c6 0x192c4e087431cc9 0x1c1c6f28239131a) (w 0x8a401d80670a3e 0x155c21a8fc9121a 0x379411c898d1db2 0xec48682290e0e)) (q (w 0xee2ab84351f92 0x19e5bf8c0111fd 0x8a62b185cd1bbd 0x8e64d480371335) (w 0x10d6262800b0889 0x39aa21bc4f520bd 0x171c6ea44e38b9a 0x1d0e2e88e2c8e0f))) (q (q (w 0x111a43bc5a31ad9 0xd247a944478a9e 0xa7c05c454f86aa 0x14c76848d389fe) (w 0xd6c43948dfa066 0x6dc62f8bac90e7 0x280e07c8a7892b3 0x29e61f383e90aa5)) (q (w 0x2b7e49c8037126d 0x19541ec82bf1b21 0xeac603838b18ea 0x2dfe3428e129603) (w 0x3f0c7d2861319d5 0x17ec3c587a91076 0x3942004b878c8e 0x3cdc26186bd0a7e))))) (q (q (q (q (w 0x27d454f8bd70a92 0x65c42381c9170e 0xd4c0c4890100d2 0x17ec38a899912ca) (w 0x1b9c4cf84210c8e 0x2c145804401932a 0xb1c200894f0626 0x1952200c6e70c4a)) (q (w 0x6241de85d720c2 0x100448e82b9061e 0x1a442344018c4a 0x247418183151202) (w 0x143c5c086c5037e 0x100408183bd180a 0x175c6994401932a 0x10047fe89968a1f))) (q (q (w 0x1a142de8db48803 0x140435385f30a7f 0x199c2c581831152 0x27f450c858f1606) (w 0x1e343c58a8513d6 0x20fc2c746e786a6 0x375c44388830e96 0x22a428086b10cce)) (q (w 0x1b9c100827b0506 0x267c1a986db032e 0x253c5c6891d037a 0x1a420089a10f6a) (w 0x2cf22c7c9950c9a 0x80469b886d0d0a 0x1e3c3f78841187a 0xb443d487af153e)))) (q (q (q (w 0x1a40cb80e106ba 0x2472373c4210c9a 0x265446586e71842 0x155c4cf858f132e) (w 0x155e1898b050a7a 0x1cec3438fbd08fd 0x184c6ed8c3d07e2 0x27ac4fa8a9f13a2)) (q (w 0x17ec326878d0f16 0x9c66ed827087e3 0x33ac3a589f51f4a 0x21b41fb88451076) (w 0x10842fd864d1822 0x211c0e181c9032e 0x184c13846e780d2 0x2a7c4f58af9170e))) (q (q (w 0x1a1461e8849109e 0x140437386670d5a 0x80413d82831152 0x7240e183f11f86) (w 0x26644b28197108e 0x8062fd864d00d2 0x46408989db1059 0xae41808305210a)) (q (w 0x2d7c2808dbe84e3 0x2d345a0815107e3 0x7f4141818f1152 0x9c40df806917aa) (w 0x322c4288793061e 0xc3c3268271037e 0x9c60c088ca83fb 0x253c100891d03fa)))))) (q (q (q (q (q (w 0x26542c789970aae 0x24020fec4011342 0x359a0fec1fd0312 0x806834884f0fe2) (w 0x3ea2141c2ad1799 0x165a200c8270d72 0x28dc2e14557893e 0x12f420f84548b1f)) (q (w 0x12f62d78e9488ab 0x156a2cbc5090a4d 0x169c6044613888a 0x20fe1cd8d468dcf) (w 0x1eba200c0e90801 0x83e15687a9041e 0x38ba423c31d0da9 0x1ecc200484f971e))) (q (q (w 0x2db46e547b3832e 0x28de25285f093a3 0x280a580c59b0be1 0x13342214a038b56) (w 0x2a6e54d860e899b 0x154a59ec11d1021 0x39c39c4b878aca 0xc645ef4b8f81b6)) (q (w 0x2f360348f949797 0xc0a5f1c55d0a65 0xeac18990050d8a 0x2fee044815697f3) (w 0x14146638b8b1f51 0x301e2e68e829803 0x18f2604c5c71d05 0x1b0437686ef0036)))) (q (q (q (w 0x311a00dcc5d0d1e 0xae4185833f009e 0x305603783cc8ddf 0x213e282884f13e1) (w 0x149261ec35d1949 0x291e52589eb148e 0x239262fc43b1499 0x9061128241049a)) (q (w 0x268263aca811321 0x32964ea8c8b9dda 0x2e9a5d4c1c71751 0x10147614ba7855a) (w 0x360c2384cb58a6e 0x347e18e90ba9a13 0x348e81382bf045d 0x369a699c0691ad5))) (q (q (w 0x10ec5fa4d479e0e 0x35ae2fd8e6c97eb 0x55a6b6c5a71d19 0xb426c1c0c30196) (w 0x36ba6eac0e106ba 0xd3461c4daf8a2a 0x37de2cd8dfc9bbf 0x5826fcc4bf15d9)) (q (w 0x35aa5e3c159178e 0x1ae454d4d6b832e 0x27ac7cf8529068a 0x171c7604a9b9496) (w 0x38362d58f309bfb 0x384e28a80f30a69 0x385635b86bd1849 0x7e62ff81f91951))))) (q (q (q (q (w 0x14aa70cc5d11359 0x10bc003452b8cf6 0x30fc2a44d4f9a9e 0x123608689f5091a) (w 0x398261fc40b1c79 0x14347394e278d0a 0x8ba718c2b51e7a 0x35343504e3384ea)) (q (w 0x91e27c82469c7b 0x36cc08d811514f1 0x390600180fc9b67 0x2d4e3df884b16a5) (w 0x17ec3258e790c69 0x10de27484369c8b 0x24ac7408eed1401 0x392e2d7905e9403))) (q (q (w 0x30c47a18b2f0be1 0x239c44e4b2f8ba2 0x239e59788bf02fe 0x247428290e51c5d) (w 0x25ac36b89130ad6 0x2804423831d0312 0x1b42423ce81123e 0x2a046d64b2fa116)) (q (w 0x247c49188f5165e 0xf5a423c8471d02 0x9447194ae195c2 0x38ce19886b10d5e) (w 0x393635382910d41 0xd0272acc0307ad 0xacc61c4e5781a6 0x172472585f69cb7)))) (q (q (q (w 0x15bc68d84fb0ba6 0x1b0464486ae9c97 0x1fec3478c950d9e 0x392c48d8a811246) (w 0xc7447a908b123e 0x2e0a644c92921c2 0x32266448e4b8bc6 0x2fe272ece811251)) (q (w 0x4a448981030bae 0x247c4948069198e 0x2dec47a4bf99cba 0x205c3b38bf91cbf) (w 0x24a45008b2b17ba 0x397448f8c89117e 0x24a42b7891b123a 0x24a436789290ad6))) (q (q (w 0x322672686b097f3 0x1c7444a8b53111d 0x39365258fba96a7 0x300c1ba86931029) (w 0x24ce49989e09cc7 0x30a4732c2911805 0x11844944e67964e 0x246c1748b2e9cd3)) (q (w 0x2fe44968a011cd2 0x2c1445f42e99252 0x24a450082e90b2a 0x2c9c73283d49cd3) (w 0x244c0868a07071e 0x22fc5fc892d1cd2 0x24a450082e90b2a 0x1bd43018e629ccb))))))) (q (q (q (q (q (q (w 0x39a649488471402 0x199c73486651241 0xd141e883750dfa 0x24b44238a010db6) (w 0x1996494831d17f2 0x32a431f80530999 0x2c72654c4610bfe 0x14e31e863f00a6)) (q (w 0xf5c36086c915d1 0x1a1433283d700a6 0xe3c4fe88931b6a 0x278c503881b15f2) (w 0x3994189908b021a 0x28041748595117e 0x2fe44968929108e 0x396a174c9290416))) (q (q (w 0x28ac17782f30462 0x422c5824665871e 0x417a503c9291226 0x34c3794ae98d22) (w 0x167c5748b1a8de7 0x15040948b2b1e86 0x17cc3b387ef08b2 0x2ca426d88171026)) (q (w 0x193428285bd0dca 0x429a574c0691242 0x281c60087030846 0x16542c888bf08fe) (w 0x245c326806915d2 0x16fc50086f5124a 0x2484282891b0b82 0xba42de8d1b166a)))) (q (q (q (w 0x3bb448e8e5d123e 0x24a45fc892d108e 0x2f72503c9291cbe 0x22fc5958ae99996) (w 0x331c5c58a16917f 0x5dc20d8d469997 0x1efc4fa86651c5e 0x397e0868817101a)) (q (w 0x369c51581210719 0x396401a89e5000a 0x14941f68c7b1d46 0x35c06d80e71cbe) (w 0x2dec2ff85051996 0xe367a186d10626 0x1a8c601842502b9 0x162c65485f30d26))) (q (q (w 0x23d445f86f3071a 0x17fc5bd8b2f0626 0x246c48e8a070da2 0x16fc2e08d1b1dda) (w 0x397448f82e90b7a 0x1bd45fc892d108e 0x249448b89291402 0xe362788df485d3)) (q (w 0x1bce1488ca30e6d 0x104439bc6731c05 0x374475c8444908f 0x279608e855a917f) (w 0x186030805b0e69 0x110a503c11d02ed 0x27ca597d03311be 0x17ac36749f3940a))))) (q (q (q (q (w 0x2745d14a059252 0x13f475b4ba3851e 0x346e04884b497f3 0x17c238fcd5b0e3d) (w 0x14926adc5f5140a 0xc126e8c0e71516 0x11aa6fac2c1022e 0x3fba235c0710866)) (q (w 0x168c5b24e5d854e 0x39060048e4096cb 0x3532302c5a30c09 0xcec6834e5f8112) (w 0x1cb62ff872c8677 0x12b601684ad0825 0x17047f2849f0f4d 0x36d438e86fd0dfe))) (q (q (w 0x1d2c50c88871e9e 0x341a732c6db0f52 0x3052121c3310486 0x2f240b944f389e6) (w 0x305615f81350612 0x2332033c0670251 0x39a648f8d0781c2 0x21e20680870969)) (q (w 0x14a4293849b0e5d 0x1cbe35c8e6c881b 0x1cf2735c4392049 0x1cf615c82dd05fa) (w 0x78c60d82750611 0x3464f84429ce7 0x17fc32084cf1ceb 0x39e628d85190012)))) (q (q (q (w 0xae419882f905b9 0x11ee23d800c9cfb 0x187c30e84ab0826 0x17fc47189dd05a6) (w 0x146428a86c3000a 0x18fa741c51b019e 0x3247418e7d1cf2 0x45c73a4e798bfe)) (q (w 0x190431f8309099e 0x1b3419e86f10012 0x39d62ff82b91cf2 0x187c30e84ab08f5) (w 0x30c4ee82d71e3e 0xcf473a873d01e6 0x1b341a083370de2 0x11ee15c85ff1cf2))) (q (q (w 0x17fc0f18dff045d 0xb5c769473d88f6 0x30c7398305045e 0x17fc39e847b0572) (w 0x187412882e09ceb 0x39d47b28e798366 0xae42ff847b0e7a 0x3bbc78f8c7088f7)) (q (w 0x1474640473d836e 0x19d424582e1045e 0x3bbc30e84431e3e 0x79c1f38003036e) (w 0x17fc31f863d1836 0xf9260dc47b0572 0x187c0188f1f1cd6 0xae42ff81b31cf2)))))) (q (q (q (q (q (w 0x1a8c2f64c8188f6 0x15fc24284130c36 0xcf4366851d0b06 0x14418783090ae2) (w 0x39ac0f38641181e 0x306c23d82b90bfe 0x39d65c68978981f 0x3204117847b181e)) (q (w 0x160c2bf85ec981f 0x1a4435186cd000e 0x103c1708571066e 0x187c30e8f1f061e) (w 0x303c0db8eef0e7a 0x306c15c85ff045e 0x3bbc22145839902 0x39cc320805107ce))) (q (q (w 0x17fc2c181e30d3e 0x160e60d847b0572 0x144c2088b0d0015 0x144184833d0d9a) (w 0x8bc15c863b0886 0x160c2ff8d591bfe 0x6dc4bc463b8d22 0x2eb41f2473d83ce)) (q (w 0x2e3439e4c0f8c3e 0x18ec32081e7181e 0x18ee2c185ff08f6 0x79c1f381b7181d) (w 0x11ec2ff863f0c7a 0x3bbc73a41e78b06 0x17fc0f3863b1cd6 0x6dc73a41e788f6)))) (q (q (q (w 0x17fc23d8c0f0b07 0x1cf622090248c77 0xf942078691000d 0x303c2c1861e981f) (w 0x78c640822f1582 0x11ec15c86410c7a 0x17fc0f3873d0c76 0x1c560866e8b07)) (q (w 0xf9c0db861f081e 0x18ec23d82b91902 0x160c21d85ff0e7a 0xdc48141e783ce) (w 0x6cc817447b9202 0x1d1c0758ad68b07 0x18ee2828c3c81d7 0x24a44e9874711a9))) (q (q (w 0xdc4d5466f933a 0xdcc7c9473d933a 0x1a063408df08e8f 0x19c47018af11e2d) (w 0x2bc62c58e4895af 0x303e177909905e1 0x1cd260dcdd10a59 0x32063ef80db01ce)) (q (w 0xd541e582370df9 0x27841318db4846f 0x1f663ec852884c7 0x37462cd85a7118d) (w 0x14140868afb05e5 0x37c609a817895f7 0x1fa67bc5a919ed 0x144223407f847e))))) (q (q (q (q (w 0x111e2e88b9e847f 0x29524acc0fb12b1 0x145c6044a558ad2 0x2d962898b64973f) (w 0x38ca5adc64b16b5 0xea45034c098486 0x177e2ef89f2940f 0x242a075c35d01d5)) (q (w 0xab405e490b8cb2 0x27ce3438f38817b 0x291a699c64b1a65 0x19246b54a4787e6) (w 0xf7e1ef896e9ad7 0x4aa16cc2d90e25 0x3a454d412b8996 0x25be074892a8997))) (q (q (w 0x357a54dc4030e6d 0x1bb45c24d519aa2 0x357e70a8c3c970b 0x38ce2cf85cb0be5) (w 0x11fa656c3b51959 0x4347ec82b71a76 0x8846eb810b020e 0x3f6423f86570cba)) (q (w 0xade2eb801a8443 0x18fa556caad1635 0x39ae3608b1f04ca 0x2aa2739c4e909b1) (w 0x136221800b009a 0x21a423f85bf0e3d 0x89463746e18dc2 0x1b742ba86fe8e3f)))) (q (q (q (w 0x13d42748d3c90d3 0x268c01b89949553 0x24c33d84b498df 0x2408b86129ceb) (w 0x184e1ae8a22822f 0x313a511c4090c3d 0x13ca73cc67118ce 0x2240ae44f38116)) (q (w 0x39f61d68a2b1806 0x1512741c0f11d41 0x27d47178f831dd6 0x37e2746c10d13f6) (w 0x15142c8858d038e 0x149c08882f11c5e 0x1d7c52589fb13ea 0xab408685050ec2))) (q (q (w 0x1f7c68b411181d2 0x1ec43ee8987152e 0x2624533842b17da 0x71c0f9841b097e) (w 0xbc47178545037e 0x14144b089fb13ea 0x4a402f8ff1055a 0x262c01b898f0222)) (q (w 0x3cf225fc0e9021a 0x3dbc20681f31dc2 0x12fc3d4880d14ce 0x4447f8812900be) (w 0x25844c582ad01d2 0xdc4c7810d0a0a 0x38bc6fc8544881b 0xdc41ea44bf821a)))))))) (q (q (q (q (q (q (q (w 0x143c4c845458632 0x2532287c38f072e 0x2624177850f1b3a 0x246c08682f1038e) (w 0x2622287c98d081a 0x213c20d862d0c82 0x2a64360891b06a6 0x644c885d70e52)) (q (w 0xdc4c7898b072e 0x2ac268bc1bf071e 0x263468b894d063a 0xbc41c7850f11fe) (w 0x38ba287c10d05de 0x2ac6316862b1bde 0xab44c68a991235 0x39c2fe4d178a1e))) (q (q (w 0x2bb43318fe700be 0x3f9c11b8a6a8bfb 0x208c40d87d713fa 0x71c0e285fd1c5e) (w 0xbcc2e085bf0382 0x43428283971416 0x17c07381288bfb 0xb9c11b8c3880bf)) (q (w 0x198e15a82b30d6e 0x2f642a28b6f00cd 0xe3c4c68bd98632 0xab448d8767021a) (w 0x143e4a687bf0a1e 0x17c5ec8cd10cc9 0x262c3df87670a1e 0x103448d810d12c2)))) (q (q (q (w 0x143e4a688ff131a 0x23fc2068d9d1235 0x19a5ecc98d129a 0x1d94280815b01ae) (w 0x1ef4719859f026e 0x1a540e382f311b6 0x30143928989071e 0x175c7a188ff18ba)) (q (w 0x1a542748b18980b 0x3d0c60286ed11b6 0x175c8308d8b1962 0x103448d810d1322) (w 0x236a206c93511fe 0xef47a186ed1ca6 0x264420685d71166 0x63c30e8986881b))) (q (q (w 0x246c4a68dd50f92 0x195433d830f0626 0x1bb472987fb11b6 0xef465686c10d8a) (w 0x23fc2eb90611166 0x24d40c0850e8cf7 0x2f9c40b874b0cf6 0x264420688c916de)) (q (w 0x263401b898f0a0a 0x174451b8c2e881b 0x19ee2808da08a1f 0x26023e4c5d1151d) (w 0x13bc22248db8b9a 0x12042f68e8f0aa6 0x198c17944ef8d86 0xb9423a839705de))))) (q (q (q (q (w 0x55c12181788cc7 0xb3248dcbc30266 0x260615682ef18ca 0x386251bc5cb1601) (w 0x3bb44cf4a8f9aca 0x16f408689e31603 0x2a3c4e987bd15f2 0x12942fa4a8f9256)) (q (w 0x2e2c5e64b6f8be2 0x141451d8f369717 0x12343188e2e9477 0x14147d4448d93ea) (w 0x28ec22981288c63 0x208c3b38a9912de 0x263c4cf85051e6e 0x359415b89d688a7))) (q (q (w 0x114c41089c30f7a 0x25bc00c8461131e 0x26b40868b010a3e 0x257449589451d02) (w 0x1b4418e831b062a 0x114e4bd89cb121e 0x24ae0b08dbf16bd 0x235c27b808b0b5e)) (q (w 0x60c0c0904f116e 0x331c2e585d501ae 0xe5c5478ef90ebe 0x114c2de85d713ae) (w 0x2ca40c08ab292df 0x14144bd89cb1372 0x26c0f28aee951f 0x22dc6d38d4717da)))) (q (q (q (w 0x2be471781830836 0x7962ff83c305ca 0x133c2218a731579 0xbcc0df8bed0c7e) (w 0x14f42ff81e50f7a 0xe5c38a83c305ca 0x27ac6d241e5821a 0x30e47e181930f1a)) (q (w 0xbbc17986bb0566 0x125c54741938c9a 0x2be45948ce713c6 0x1eec3de8a4b0fde) (w 0x36c20e81930f6e 0x1934600870301ce 0x270c0f289b91966 0x43454080690a0a))) (q (q (w 0xe5c367856b133e 0x114c0f7897b1396 0x2a3a0f2c96f0896 0x339c4f1841d0932) (w 0x141408680690e06 0x292c1f9864d0c06 0x2be43dd87ef0f6e 0x2c7a24cc4530f7a)) (q (w 0x1ca439582310d3a 0x108c39c838f0722 0x39c06d89c30326 0x2a040348c010e06) (w 0x19341f98499021a 0x25bc229897b1396 0x126628281e513ae 0x270c34eca95165d)))))) (q (q (q (q (q (w 0x112c29e84531502 0x12644dc81e513ae 0x209c35d8a8c83cb 0x1cae74089ac8933) (w 0x267c230898f03ca 0x2a0439541e59dda 0x11844c7472b88a6 0x39405e472b8e56)) (q (w 0x1e3c3db8a851ede 0xbc405ec7bb109a 0x1d7c2ff848c92df 0x3a45e689b91dc2) (w 0x25ec4e582ad0f66 0xb8a246c505021a 0x15141ed82271506 0x12346ce8a00844f))) (q (q (w 0x15942b589ad133e 0x270c230898f0d9e 0x114c0f2895d0e56 0x25145c68a0083cb) (w 0x28245e643db83ca 0x2d6a246c5051e6e 0x31ea162c505058a 0x27642ba85458b82)) (q (w 0x1fa452589f5142e 0x285a395c5050fd6 0x150c40d8a4b06a2 0x15121a8c4210a0a) (w 0x34dc1a885458b7e 0x41c210864b0e56 0xb141f7848d0216 0x1b1476a435181d2)))) (q (q (q (w 0xd444eb86c59166 0xc4c4ae81830302 0x3f6440588290da2 0x123408182c507ea) (w 0x7bc4bd89cb1386 0x26b422981e5128a 0x15ac4cf80e90aca 0x413c33981fa86a3)) (q (w 0x114c0f785011c66 0xf6c1a885ff058e 0xbf4408472b931e 0x1b443488b190c7e) (w 0x1cac3d9c4eb0baa 0x60c0c088b711ae 0xd442ff81e5128a 0x25121a8c98f07b6))) (q (q (w 0x7960f283510e62 0x26e465981970931 0x14141ed80e903ca 0x15942b589ad133e) (w 0x2e5a0f2c98f08a6 0x100441388170d76 0x2bca1a8c0e9032e 0x79436743db861e)) (q (w 0x1d45578c1683cb 0x792200c4fb1b52 0x15bc5fc41e588c2 0x101e2d5840688a7) (w 0x162224cc4bd1a9d 0x387225ec1370b3e 0x7c2395c5130b36 0x274a0f8c7bf0fae))))) (q (q (q (q (w 0x7cc533473183ca 0x208c3b3874b0252 0x43407489e311c2 0x83a0f9c2ad0a0a) (w 0x1774394420f87f6 0x12c405a48278dda 0x141c2848c7a8963 0x2542414c52d0a4e)) (q (w 0x1b442b848b78302 0x40c246bc44b0a3e 0x6fc08188ab0836 0xbbc0c18b0f164a) (w 0x1efc3f788371576 0x205c40980f501de 0x1ae40c78fa91a56 0x183c30b89a50d76))) (q (q (w 0x2e741f9864d027a 0x23341bf87130cce 0xe5c1a8891f0302 0x125c283879a8c1f) (w 0x2c3c2968fa90972 0x210c3f88a9719ce 0xdfc30589af0c1e 0x24e40c088cd0b62)) (q (w 0x235c18c830f12a2 0xfcc4d38969135a 0x147c2b88351123e 0x16443d044978896) (w 0x14b47dd84b90c17 0x2a5c0c18ce7161e 0x183e1f988430fe2 0x200c30bc18309c1)))) (q (q (q (w 0x2c3c25c879b8f2e 0x1fc62c883f319ce 0x17cc4d785bd14b5 0x60c45587e70a02) (w 0x162c3f887e91432 0x269c1f9852d1f76 0x163430547f192d2 0x4040801e8c17)) (q (w 0x2d6427088030ea6 0xc3c49c8105003f 0x60401f84b911ae 0x60c7e18ce7161e) (w 0x1e4c3f788850252 0x205c4098a970ece 0x15c403483f30c9a 0x125c3078351123e))) (q (q (w 0x25a44d3851f0896 0x24e418788d6807f 0x247c2b8803f0fe2 0x125c28f844b06a2) (w 0x254418c88d6807f 0xd4448f8571007e 0x89a01fc51f0896 0x7bc4d583710632)) (q (w 0x3a448f80d70c06 0x89e4a880e3119a 0x26940df8b7120e1 0x2d7c8428c410602) (w 0x2d3416e8b77031e 0x64a24bc30f0572 0x39c06d80690246 0x1e4c7e183910f7e))))))) (q (q (q (q (q (q (w 0x269c5c7864d00d2 0x125c4d5419392d2 0xfcc32681931272 0x35c1a8891f00d2) (w 0x2f520c9c0e3119a 0x4240e282f3078e 0x64c4d584971272 0x193406b80e3119a)) (q (w 0xd4448f806907e6 0x26a20c9c7930f7e 0x16bc2cf85f50baa 0x22ac46685011992) (w 0xf1e01f81830302 0x23c44d441938326 0x259c46644979132 0x35c07480e3123e))) (q (q (w 0x125a3a9c60303de 0x1d4c01f8aa70dd2 0xd4448f837f0b62 0x36dc4d5437f935a) (w 0x1d4c01f8351123e 0xdfc46688b7135a 0x25446ce89aa807f 0xdfe1a8891f078e)) (q (w 0x37142c886b91651 0x2c3c7dd84b90f36 0x1fcc40b884519ce 0xfc1bf82270326) (w 0xfcc32689a712d2 0x94c2598682807f 0x108459a8c108327 0x3a04776891f123a)))) (q (q (q (w 0x89e22585fb0c06 0x1b0421b8d450e4d 0x94e3fd868f170a 0x391406d80e7169d) (w 0x89c162837f8cd6 0x247c129892312d6 0x193448b89251d02 0x112c3018b3500d2)) (q (w 0x7bc1a78eed123a 0x3042113c92905d2 0x249459a82c506fe 0x19342258603122e) (w 0x82c1bfc5fb00d2 0x1894494844b12d6 0xf1e2b288e68417 0x24a41058437923e))) (q (q (w 0x3f0c7dd8be08417 0x22343c98a4b17aa 0x125e034864d112a 0x29ac41087911f85) (w 0x3d3c2a090a70732 0x125c6da86e10e3a 0x18f43208685037e 0x106c36d80690c9a)) (q (w 0x3f6409444978846 0x183c40b8bd10ece 0x245c49290a71856 0x2232259c0690c06) (w 0x12cc370847f1c9a 0x245c49284970bf2 0x3e8a24bc4231246 0x882259c6690b22))))) (q (q (q (q (w 0x3eec615854701ce 0x1fa452589fd13ea 0x245c24b8b0f0fd6 0x12cc2258603166a) (w 0x150a110c6db0a0a 0x10742e08b0f13ee 0xf1c48f85050442 0x82c776891d166a)) (q (w 0xba448a8227125a 0x82e22586031252 0x1a14110c6db2015 0x190c1e3c92d044f) (w 0x22342a3841b1dd2 0xba448a8a011036 0x208c37c8f54892f 0x67c35d85470c2a))) (q (q (w 0xe546868c0f083a 0x1dfc3c3847f043a 0x2e3c85385911e02 0x14947dd80db01ce) (w 0x245c4928b351856 0x43417489150896 0xf1a0cfca011242 0x140415286af1a3a)) (q (w 0x2be44498183113a 0x244c17489151402 0x3bb40cf891c872b 0x1b6c80588950f7e) (w 0x3ba4321892d0d0a 0xe542a3906f0836 0x189417489151402 0x6fc24b89eb1496)))) (q (q (q (w 0xd3a0cfc913021a 0x33c21a7c2e903de 0x24521cac9fb13ea 0x19521e3c2e91c22) (w 0x2254805454198e6 0x2bec3df86290ea7 0x4342828ab105e6 0x429c410479b872e)) (q (w 0x1e9c42b86530846 0x1efc7f388950dc2 0x1fc636d87b70f7a 0x125c0cf8fe715d9) (w 0xbcc0df804117da 0x7bc48b841b0fe2 0x17041cb810d0a0a 0x1e6c4918a0b0b7e))) (q (q (w 0x544898a010db6 0x1061748915124a 0x1b8480582b31f95 0x3f9c449823705de) (w 0x2be43e7887d0f7e 0xe5457d88231036 0x17043cd80410a8e 0x245c36d8a0b072e)) (q (w 0x247400a85051402 0xba448a89251dda 0x24b2020c913021a 0x3a220cfc041056e) (w 0x1e643ce8735171e 0xad415982e7046e 0x73c0e686270fea 0x18da15bc9fd1496)))))) (q (q (q (q (q (w 0xbc41c786bb1c4e 0x1c2417742e785e6 0xb9c15b86b70db2 0x1d9c426819f1246) (w 0x206c40f87d70f7e 0x280448b8e2f1046 0x3bb448e80150a0a 0x4341748915124a)) (q (w 0x67e020892d1226 0xade312846112d5 0x1a3c77485e91599 0x248c00d86d10d9e) (w 0x24b40cf841b056e 0x32ba00dc1890082 0x36c48044041853e 0x1ac435786670d0a))) (q (q (w 0x60c44e85010082 0x1b6c19483490726 0x67e50082e9122a 0x2cac71987b320bd) (w 0x28342f9858b16ae 0x14142ff86670ce6 0x280436d8eed123a 0x7ec2808253125a)) (q (w 0xade2ff801b0a02 0x19cc15482c920bd 0x17fc71981fb0cea 0x10944a081608553) (w 0x32a43518e03021e 0xf1c15484f5140a 0x24842ff8d59056e 0x3bb4496819f0416)))) (q (q (q (w 0x14f41748a0104a6 0x43e225801b11ea 0x82e17481831229 0x3d0c82f829f1cbd) (w 0x2482129ce331022 0x36fc1bf86a112c6 0x1754496808b033e 0x28cc50085d7141a)) (q (w 0x25ac491820b113a 0xf1c17489150896 0x188a0cfc01b11ea 0x39cc05986a516ea) (w 0x24840418dcd1646 0x417c63c8865013e 0x162c11f81190226 0x356c2f982531e86))) (q (q (w 0x22741e38e33033e 0x3bb448e8a330416 0x6c47a82e9122a 0xd3c08789230896) (w 0x2a00dc01b11ea 0x6c6d6410f8b3e 0x2e3c3ce401b886e 0x3b0c0128abe833f)) (q (w 0x344366420b8d8e 0x22443f40d181a6 0x6d601381b4847f 0x24a2129c4ad04a9) (w 0x1140f6401b8036 0x33e42c883a68553 0x42468942b7843e 0xb9e2eb8e0c8593))))) (q (q (q (q (w 0x3e9a174c5630931 0x2c4c387434f89a2 0xe9e2e990b486ff 0x1aba1e3cb5d0035) (w 0x43144d4827509d2 0x363433b86e90522 0x16a47108a750706 0x16b44d4442586e6)) (q (w 0xdcc00d44378b3a 0x125e24d8b3a86e7 0x300c00d8e691c6d 0x264a24cc34516ba) (w 0x301c005449b807e 0x17fc6ff4627973e 0xacc1cd875c8e13 0x53c6df46e38dc6))) (q (q (w 0x3523d9c09d02f2 0x8bc40385130666 0x27c04e809b1a7a 0xcdc117433382e6) (w 0x5b404e8d3d16ca 0x5b60458089013e 0x1fc62e585d51a79 0x224199816d02f2)) (q (w 0x53c0a880830116 0x17842ed8d3c82db 0x34f420a8df68667 0x14e23f9c4eb09fa) (w 0x10c20a8807019e 0x22c3f980b71c1a 0x5d40aa81510106 0xcc41e0809d0fe2)))) (q (q (q (w 0x28ac84283b70486 0x22c044814f02da 0x2b605684d8819f 0x10c2758269016d) (w 0x2ec40a7c8070016 0x20c067809d0b56 0x2b20b6c1370116 0x131405b4047808e)) (q (w 0x9d4133804700aa 0x2c0b6817b04da 0x2ec40ad8807026e 0x33c041808b0b56) (w 0x168c5e04055813a 0x5b604587f0815b 0x16ac0ad405580aa 0x22402a822f026a))) (q (q (w 0x4ac05b4055819e 0x33e4038043009e 0x1fc42f7856b136d 0x1540a9808b015e) (w 0x10c28080b6815f 0x201c04d814d02ea 0x2bc041805501e2 0x34f202ac08b0fe2)) (q (w 0x4dc099829b019e 0x22c0bc8df102f6 0x224515816d0106 0x1bc41618c44815f) (w 0x34f41178c03100e 0x2bc04f809d0136 0x20c04580891456 0xb0c0aa8c44815f))))))))) (q (q (q (q (q (q (q (q (w 0x8bc40386f10272 0x27c04e809b1a7a 0x5b4041808b0112 0x4cc0a7822e819f) (w 0x5e46f8817b026e 0x20c0458089019e 0x13ac05b40cf82da 0x8bc6ee8267008e)) (q (w 0x10aa023c3b7210a 0x1f7485381cd1042 0x1fe423f8e2f1ea6 0x3cfc40e823705e6) (w 0x224c3eb87bf13fa 0x1c7444a888d111e 0x13ac2df84d90d0a 0x14144dc86db1416))) (q (q (w 0x40c08d89a3006e 0x8ac1948abd15de 0x25b44d984b7008e 0x421449d838f12a6) (w 0x11e01a83b71376 0x22c69e85011c65 0x5b402a8995008e 0x11e04480cf015e)) (q (w 0x1e6c54080151209 0xdc4dc86db1366 0x110c32282ca8257 0x90c6ee80b709d6) (w 0x1f46cf815506d2 0x334041808b189a 0x112c09589b11532 0x41cc0748083100e)))) (q (q (q (w 0x26ec49d8953136e 0xc6c6cf41399346 0x15bc2f7815505ba 0x41cc09c898709fa) (w 0x26dc0418807019a 0x15bc7c58904819b 0x26cc4c385fd09fa 0xdc4dc86db12da)) (q (w 0x9844854139936e 0x221444982370e3a 0x4e409588210faa 0x3e0c17782f30566) (w 0x282c2e080cd1dc2 0x268c01b89b90db6 0x4cc0ba8103022a 0x11c40380bb1786))) (q (q (w 0x10644ca896d1366 0x5b4041808b00aa 0x24ec1c780af12a6 0x33c1db89bb210a) (w 0x54c2c440478112 0x146c19e833901aa 0x59c69e822f100e 0x5ac04f809d0136)) (q (w 0x20c0b680cf008e 0x12f2023c0890116 0x5c404e822f067a 0x3e0c0868ee080ab) (w 0x33f42618fa0815f 0x28641e589e10e3a 0x336443887d0fae 0x1c74067c4c31aa5))))) (q (q (q (q (w 0x40544f140d593c2 0x294c4d18d530b82 0x2a9440e801d136e 0x375c06a888d111e) (w 0x27bc16686bd019a 0x2cdc2c8896d1366 0x1c740678dd6803b 0x1d2c50c888713c2)) (q (w 0x7416840cd8f52 0x26cc59b8591019a 0xd144a9801d92da 0x39f44dd89b90db2) (w 0x2d9c55182cb02ba 0x15cc02a823121be 0xe3c09980471a7a 0x32406b8171013e))) (q (q (w 0x3bc00d80f1132a 0x12d4232841680ab 0xcc405c822f04a2 0x13dc0ae85ef0486) (w 0x11c078805521be 0x5c404e809f0266 0x1d2c0f88adc80ab 0x15486f81588193)) (q (w 0x1560998047013e 0x33e2d787f102e9 0x90c05a84f70fe1 0x1540ba80cf02ba) (w 0x437a02ac133008e 0xeb460140cf89d6 0x56406780b481ab 0x5ac0b780c31236)))) (q (q (q (w 0x156099804700aa 0x437c04f85d502f1 0x4cc02380c302b2 0x27c86f40cf80aa) (w 0x4e6099812b82e6 0x1e9c7f281910fb1 0x13044f08d51165a 0x14144fa8a190a86)) (q (w 0x375c6218528829f 0x18940a7887d101a 0xc0c18a890503d6 0x26dc2c6893b0612) (w 0x141436d8b371416 0x268c4dd849309ee 0x26542e885d70fe2 0x56406b80f1018e))) (q (q (w 0xdb400d89b90272 0x5cc2de809d16be 0x25b44d980cf02ee 0x4cc05d8009008e) (w 0x34f205dc34500aa 0x131c0ac857d094a 0x5e40b980b50186 0x254c601809d051e)) (q (w 0x15409980470176 0x360c095815c8177 0x11c09980550176 0x4041538bc680ab) (w 0x16bc05a84171cea 0x11c3f8850109e6 0x147c02a88070136 0x12d205dc6f5058e)))))) (q (q (q (q (q (w 0x16e420b84f90cee 0xdc4d1833309e6 0x201c02380bb1372 0x10202ac51f00aa) (w 0x10c0ba80bb826a 0x13ac05a80b30fe2 0x167c2d78d3d013e 0x2d46f88040818f)) (q (w 0x34f404f84eb0fe2 0x33e023859f0b5e 0x33c12180bb02ad 0x246c05988070046) (w 0x27c02384eb016a 0x16bc3f8859f1a7a 0x6a059c047018e 0xad472d40bb8712))) (q (q (w 0x33e6ce801a818f 0xab47b7820f1ad5 0x4e608689808257 0x25ba0aac7cb135d) (w 0x3a4095416b838e 0xab405e8f908257 0xeb433a88e482db 0x398a0b8c3cf1456)) (q (w 0x1a9430341f187a2 0x99e3da8934841f 0x9a6454817f1195 0x30f418e8e671191) (w 0xdc2828bd9131e 0x15ac2b28983130a 0x219a13ac2ad0786 0x118413a8f2717b2)))) (q (q (q (w 0x261213ac3c3019e 0x118413a82b59d02 0x265a133c46104ce 0xab4060810d02d6) (w 0x2b7c4808993132a 0xab40b54275858e 0xb0e2e584bc82d7 0x336216ec5a714c1)) (q (w 0x10cc23343318f7e 0x5dc26a81728667 0xc2e185801a82e7 0xce600d8b2b1ee9) (w 0x17da19ec29d0a55 0x6a1c4c5f50afa 0x10c18343c19842 0x171c7234419808a))) (q (q (w 0xb762b482dc8867 0x6a252cd0b0035 0x300c62544bd9a06 0x387a148c2911b22) (w 0xf4e1e98a29192a 0x3c82263c0230911 0xbc10281010012 0x15ac2ff856f1e3e)) (q (w 0x133c22f8442840b 0x24692861b1b4e 0x6e40808225049a 0x402004c5ff005e) (w 0x3c7c018845f1a52 0x17fc10280091d46 0x112c6f940098ad6 0x14f400482d71e3e))))) (q (q (q (q (w 0x24e2004c56b0bfe 0xb42004c0090aca 0x37a2080cdd7147e 0x8163968b7315ae) (w 0x2b7a26acad712e9 0x1366367856b0aca 0x1a4c1178b5f1895 0x240c08ca91182)) (q (w 0x15942ff8dff0da2 0x24bc368831f0d9e 0x146e02986ae89e7 0x2d5c849859f17b5) (w 0x14ae2c58667095e 0x186c30e84a91e39 0x17ac28d86910a56 0x14142b7831f09e6))) (q (q (w 0x15ac49b85651272 0x251c36d86d10d9e 0x13644a285ff0ff6 0x424c2cf88c089e7) (w 0x199c2578691184a 0x17fc2f581fb0a36 0x4ee09d815a83f7 0x8bc84988c106ca)) (q (w 0x199c33a8673184a 0x1ac4019900c86cb 0xd9430d861d0a57 0x15bc3488693041e) (w 0x367484581fb0012 0x17fc3fd89470db6 0x159449c85050da2 0x13644a2856b126e)))) (q (q (q (w 0x422c0fd8ca90d9e 0x251c36d84f31b3a 0x25142ff86d10ff6 0x159449c850509b2) (w 0x26367856b126e 0x17043428acb1b69 0x214c3cb8ca9083a 0x19442c585910b1a)) (q (w 0x6c4978019166e 0x1fec54c8b7b128e 0x24e4282800903de 0x37cc2b58565126e) (w 0x11d42ff86030c4a 0x13644a286cf127e 0x7ee303852a8013 0x624825420f8c36))) (q (q (w 0x28fc37e436583ce 0xd4c07486db05a2 0x13664a689831322 0x375a207c40f000d) (w 0x133c6aa44f38d6e 0xd1c52f83648a57 0x17fc33886cf12ea 0x1b6c080434783ce)) (q (w 0x179c6c38a4c8203 0x230c09a8bc704b2 0x253c4a885051abe 0x134452643658036) (w 0x15f62cf8df1000e 0x16ec2c4c6f111c5 0x17fc2f3857d070e 0x2cac080457d83ce))))))) (q (q (q (q (q (q (w 0x40600d835311b2 0x6c0808e151b9d 0xe1c47186d904e2 0x42141b2857d178e) (w 0xf4017822f0aca 0x2c343338675031e 0x79c7018ea31cb2 0x17fc6ac87fb0f6a)) (q (w 0xbe2b5834703ca 0x32a201ec1fb0c39 0x4062b285eb0d46 0x190400382f90b11) (w 0x32a4266838709a6 0x79c2ff8bc70be6 0x12b436883470006 0x40433984131282))) (q (q (w 0x79c01e8675045e 0x17fc2b2856f1ab2 0x1bc42bf8e348203 0x2bd419b815683f7) (w 0x4040fd851d0b76 0x104c15f80051cae 0x19d4339822f1282 0x15bc2b284ad007a)) (q (w 0xd1c2ff8d5903ce 0x1b3c3da856b005e 0x2600481890012 0x14a2017c1fd1305) (w 0x220201ed0671672 0xd543cf41019d9a 0x7ee27982cc83cf 0x205c54b874b110a)))) (q (q (q (w 0xdc46641fd86a6 0xd444c242bf9196 0x11ec4d1899305f3 0x253c1a8894c868f) (w 0x429c809435592a6 0x23241a888ce86cb 0xa7c04f8bb2870f 0x14a65c6801a89e7)) (q (w 0x355424084e91635 0x15fe5ca83868afb 0x3d0c2d7809102c9 0x264a048c2c3000e) (w 0xbe44d1402f805e 0x16f46468db482cb 0x1b1c16180071e86 0x190434286910d82))) (q (q (w 0x14ac2be42f98c86 0x162c56d881a8a57 0xbe420d84cd0a8e 0x40c01781650a0a) (w 0xd4c17e86db0006 0x6c368831306aa 0x4740048eed171a 0x16bc2cf8006899b)) (q (w 0x133623084cc8afb 0x2408e857f005d 0x2e3400d86db1dda 0x60c0c088968b13) (w 0x230c0bf88a08b73 0x15bc20083130b72 0x100636884cd0b12 0xc0028e810241))))) (q (q (q (q (w 0xc7c1a882668243 0x482266c01b03de 0x59400d44018802 0x484187802f037a) (w 0x79436884611d02 0x100677680090802 0x3a04090831508f5 0x22f22c4ceed0da2)) (q (w 0x240c5ca850505f2 0x243678e810a56 0x6c36d80030206 0x3bb448082fd171a) (w 0x10042c481e5062a 0x244217cc1210da2 0x62417e852b1dd2 0x242c486d10d9e))) (q (q (w 0x100609082f90006 0x16264dd83511321 0x5940de852b1dd2 0x3a0423082fd005e) (w 0x3bb400486d10d9e 0x2e3400d82f90006 0x2442090c4010242 0x1a3c62b42f98b12)) (q (w 0x1b045e744018ff6 0x2c722c4c7fb0d1e 0x15443578643009e 0x17ac25045518bd2) (w 0x32c3578bd309d2 0x13e0278839163a 0x190a028c0510a55 0x23da027c551009e)))) (q (q (q (w 0x32e18e8319099a 0x7f400c86090fb1 0x419c01e831f06a6 0x141449d893f0036) (w 0x339201ec92f1672 0x3d0c2d78e7502de 0x2d7c161909309ea 0x24bc01e81811182)) (q (w 0x13c34886930196 0x1b3c230841700a2 0x1b0436486c70da2 0x24e4004893b0242) (w 0x3bb456f81e5126e 0xf418d8d46809f 0x24367846100a2 0x1b440f28eed126e))) (q (q (w 0x5bc06586d082df 0x24dc49c8adf009e 0x3a04004893b1dda 0x19046ba83ea809f) (w 0xbdc09086f500a2 0x2436782fd05f6 0x6c0de834680a3 0x79408980508243)) (q (w 0xc5474084610242 0x1465c68eed0012 0x1b420b7c35511f1 0xbe2027c04f00a2) (w 0xb3435b8d111ffa 0x1d84446874b0202 0x18c47db88170fa2 0x242447d890511fe)))))) (q (q (q (q (q (w 0x1461a980e91206 0x34f45548b170769 0x326c1a886c10e4e 0x10343fd868f170a) (w 0x2e3400d800905f2 0x34c604815c8203 0x22b400e85010112 0xe3c84281830462)) (q (w 0x162c36d835301d2 0x223200ecb370b1a 0x1fc46da8e7511fa 0x2c642f986850b7a) (w 0x2aa43f8894a81a7 0xac40a741fd89ea 0x17e46eb8e6f10fa 0x147425a8af50cce))) (q (q (w 0x5740028031066e 0x305402380551dbe 0x3d9c0f1822f026a 0x34c2de85d50fe2) (w 0x740fe85f31c66 0x3a4312896d1366 0x15fc38a850506a6 0x16442c6858b0db6)) (q (w 0x1440b28101166e 0xbc00d831302de 0x1b4418a812103ca 0x247768b8d009e) (w 0x229c34289cc800b 0x60c333866b1cca 0x262c4b084d905a2 0x1c540028351032e)))) (q (q (q (w 0xd4c02881650202 0x4840b780e903ca 0x6c7768009005e 0x1b4418a8313171a) (w 0x792002ce8108c2 0x24dc49c8adf007a 0x3bb449b80cb1d02 0x1400484611276)) (q (w 0x107400f401d8da2 0x3f0c5878ce7020e 0x22147f881830252 0x2a5c3b387930fde) (w 0x18c430788171026 0x7e03481810c9a 0x429c4058b5909c1 0x2c3c673805d083a))) (q (q (w 0x2a5c3f78841110a 0xc60c1864d1026 0x1754849808b1255 0xc4594858b0be6) (w 0x60c44f85011c66 0x230406b850508ea 0x24fc49d801f0302 0x24e456f81e508ea)) (q (w 0x2a64740892f11ee 0x24d459c801d1b3a 0x1449b800908c2 0x2a6400d40059dda) (w 0x263c0de89848013 0x1a4421d8642803b 0x232c07a8cc2803f 0x257c18e8138807b))))) (q (q (q (q (w 0x1ef43d889f106a6 0x11d408680e91042 0xdc39889cf05ca 0x15bc4c88a990036) (w 0x4a2027c9af000a 0x27d43b284bf1756 0x1ec42c8858d13f6 0x3a44f88b370f52)) (q (w 0x1cc41a98505021a 0x13c3674051806e 0x1562118d2e809f 0x25cc39b859303f1) (w 0x395c0af405d87da 0x164c1178b5f0e6e 0x32a42ff8dff0d26 0x1494587858b1376))) (q (q (w 0x22e42808e3300ba 0x2644663818301ae 0x1fbc40d8a4b0a3e 0x208c3b38a57103e) (w 0x26bc08685050a8e 0x15bc002804f1222 0x16344bf40cb8d9e 0x6947eb40d38b22)) (q (w 0x355c596877f1f36 0x39c06d8b8f089a 0x332c594852519f2 0x292c4fe878f01a6) (w 0xb9423a87610ec6 0xdc3988505139e 0x1492080c423083a 0x1764d7850500ba)))) (q (q (q (w 0x3d2c1e28c3905e5 0x1efc4428cf910d2 0x1b7402e8817152e 0x34c41885c50ae6) (w 0x17c66380db214e 0x273c17284750202 0x43416380370e62 0x10740278911000a)) (q (w 0x15bc4d789910846 0x2cb2069c6cf0196 0x1f7c292805d0ae6 0x17c66380db0e6a) (w 0x208c40d87671496 0x107421180d313c6 0x434065856f1322 0x14144e782e508ea))) (q (q (w 0x1b3c4d780370e62 0x176002804f1222 0x17602e8d9d12bd 0x6442c8858d1d19) (w 0x2f345d38ccb0ebe 0x1cc428282e508ea 0x32e074810d006e 0x4a4031874f1171)) (q (w 0x32c4c881110ade 0x43407481f30b7a 0x26bc01b8731139e 0x13c488805d0036) (w 0x104c72c404f800a 0x1594793405d8006 0x4060ed8a7281a7 0xb82027ce81009d)))))))) (q (q (q (q (q (q (w 0x322a088c2bd01e6 0xa24109404f809e 0x14bc367412183b6 0x53e1a98e368273) (w 0x1f0477a87df1051 0x11d45258e7b07c6 0x17ac654415f85ca 0x17fc00282e50a36)) (q (w 0xbca0b7c6cf0da2 0xb9423a82ef018e 0x6f634d8e50834b 0x87413e88ed0cd9) (w 0x130c3d3886110ba 0x296c38e8575093e 0x22545818cf30dfa 0x11d436d80c9110e))) (q (q (w 0x3261a982ad05ca 0x14c69282251029 0x11d41ad8dde80a7 0xe5c06441f385ca) (w 0xa044ca40c98dea 0xfcc48041f9806e 0xefc0bc41fd91fe 0x2d7c5fd421d813a)) (q (w 0x3bc099821d15a6 0xbe669f8c3885ef 0x1d7c3df805f0cc5 0xe5441187cf10fa) (w 0x14141cb810d1c5e 0xd5602f81a485f7 0x1c921dfc00707d1 0x22dc46643c58bca)))) (q (q (q (w 0x2f541a482f887c7 0x105e0c188ac85f3 0x12860c08967057d 0x17ba24dc49b1345) (w 0x130c2c744bf89ee 0xb5e16b8f1e8987 0x207417990531c5d 0x402c44a888f0f7e)) (q (w 0x1336002810d072e 0x402c26683311129 0x16bc0874331872e 0x434198410f82b6) (w 0x38c5744331800a 0x253c4a688c3099b 0x43c1f1833111f2 0x1a4c786822f1cae))) (q (q (w 0x1417286850d22 0x13c36d831b0e12 0x17fc36882d70ff6 0x22ec751410f8036) (w 0x43c00182d30c3a 0x13540f2816f1e1a 0x1417286d10636 0x2542087c5ff0036)) (q (w 0x43a169c94f006e 0x1b3c2b286cf0ade 0x1efc66985fc821f 0x11d48058b89112a) (w 0xe5c36d850505ca 0xd412b81e885af 0xadc11b8aed1ea6 0x27ec4fe8fe70f9e))))) (q (q (q (q (w 0x190c0df82f30f6e 0xb9423a86250d0a 0x16fc2e083970db6 0x246444a42578836) (w 0xbec12b900b05ae 0x1efc68b840c84af 0x43450589e31046 0x1b6c1cb8256856f)) (q (w 0x1b4418d88ff081a 0x15bc00d898b056e 0x95e002810d0d9e 0x1cd43ef80311651) (w 0x39c06d841d0846 0x19340348c010e06 0xfcc28282e508ea 0x2c6c3488d928063))) (q (q (w 0x14042f98f430b3e 0x302419d8eae856f 0x100468e8b191636 0x179c505804f0d1e) (w 0x1428082b70b7a 0x41bc1b242b78dea 0x27d47dd86311c5e 0x1d843af8a4b13ce)) (q (w 0xb5e28282e508ea 0x14143188c811651 0x3ba2198c423083a 0xe4402782f3037e) (w 0x1adc2598fff0dc2 0x2e3c3c38031181e 0x14140868625214e 0x1efc211841d0836)))) (q (q (q (w 0x22144068a19102e 0xb9423a8331152e 0xadc44d4031800a 0x114400c82b7917a) (w 0x6040188c010252 0x1b3c12b82d70306 0xada018c005021a 0x1fbc58786d10636)) (q (w 0x60c0188547103e 0x141408686cf0036 0x1412b83f30302 0x35c0c789c88063) (w 0x18c430a8cf30556 0x292c4f589fd0fea 0x197432b83f30a0a 0x16f472442b78cb6))) (q (q (w 0x278c1b2c8b10677 0x162c15b881b0306 0xc432b865d1f46 0x43437a801b04ae) (w 0x692018c505000a 0x8b4434832b0cd6 0x278c17284750b7e 0x2d6423f4257821a)) (q (w 0x221467390a704ae 0xcc44098a971082 0x206c717906f083a 0xb9423a87b70fd6) (w 0x43402f864d0a0a 0x300406d80e305ae 0x1c0c525833084af 0x23e4326806904ae)))))) (q (w 0x255c4a68b0b0012 0xb9423a85050062 0xc6367856f000a 0x261401f8a991205) (w 0x15bc00d803104af 0xdc12b40318d9e 0x15bc00d803103ca 0x318d9e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,16711999542),(3,119860593524869),(4,16711491636),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,3984960646211910934569),(10,6235476935654773530676),(12,6235476935654773530689),(13,1474612),(14,8523359642337313521736),(15,127008023109798),(16,62871669684270893469147278),(23,75264044950195159594098772),(24,616563963442881295226310926388),(27,16979255381),(29,16980123831),(30,7822234720708013490204),(31,7895661374394757357609),(32,12483698833),(35,1026907036435193956),(38,549710062575035627372895510678),(39,139654688727166),(40,262474119147017105703138943029),(41,623993719409521436011137515688),(42,17614096576441723353670966711050321941),(46,567044850123850723992247009415),(47,1261054627659563013),(48,1787969188669833225),(50,954873081829687305),(51,10331077493571463594004),(53,106115221553213),(63,1207024624592855044),(67,71334740884036637108084869),(72,75565612286253126466568325),(76,8154397711225463095432),(83,8191282194922742087814),(86,986405429000249492),(87,2150183032292206961375767593132052),(88,792713258406576263),(89,1026942221612621924),(93,77078282130749906077515828),(94,93997782959210404992401449),(95,1270064574820999191),(96,1139537711398051893),(99,262463237633895815541051154436),(100,38388006918185803495940137),(101,32039744336102602784022569),(102,28226666638434625639966135747261900456676647411756),(103,16711688244),(104,75566202618122520841584795),(105,136903627645097),(106,106115691421853),(110,136901412061238),(117,68725181423645),(118,1040432681274671254),(128,127008761045161),(135,9187519006129589321780),(136,959370086870974611),(139,569519521387309359252769267859),(143,1121514516997644423),(144,8523265057948710543524),(149,3800484189479467655209),(156,136904030462149),(157,8117553784117240504468),(158,107598382910852910686052425),(164,127007486189734),(167,11363757335096324431892),(170,1139528366421950550),(175,38091780385586974867045395513529694050093053157382),(177,5792975780109901430917),(178,68916667825264620825124905),(181,3800484172986658922518),(182,3800484176835083935785),(183,1121527164602982614),(184,9371981943265782390969),(185,113812205420694),(190,999903581216817175),(195,421967749017621098016838501415330152333316),(196,16711606441),(197,1139536614034833596),(198,1130524467044843668),(201,138554371768461),(207,262468980437398880948345544710),(208,10773348927599370633253),(209,10773348923201055662084),(210,767554863178799545422083964932),(218,1062975417751773317),(222,140203236384958),(232,869298094524932253),(233,10847144907794660253702),(234,6004321182859828938078344638955526),(242,16913473660),(243,123617277219031559224901678),(248,76170850058410522416980125),(249,2535563662182935433296210846433284),(250,127007486189744),(251,1139536614571647144),(252,9335079431974511476823),(253,940927521757171778295085572116),(254,7822320299544079278120),(256,400189345552307119624710108788479355969541),(257,16644767901),(258,9335092958719265800361),(259,17114579116),(261,567040921078029975302104744073),(263,584376917884755621673602187429),(267,15839076497),(270,1148539962515472529),(272,14093884498193632731191),(273,1806001728584532012),(275,14094388902452416487479),(276,14430101705),(278,1711436585126027349),(279,12483674284),(282,1022569606016082725675769102377),(283,114859759342613973703311405),(284,9335034403677772824780),(286,1639370194458083389),(287,936843840786145422),(288,139653413183653),(289,12819341489),(290,1035950524204638342),(291,139101979672721),(297,584371778990724007074964283556),(300,995408780232728640),(305,1720444885033271343),(307,16711688264),(308,116558702706772),(312,116558702215233),(313,136354274590877),(314,626466576546281779697438851125),(315,8523413693230765957263),(320,9335079439123485098071),(321,3210012724991399206932),(323,32038895664264827462058000),(325,16644825297),(328,990898032773144724),(333,106115355779217),(336,9371765736939972976680),(340,1035927981531652233),(343,1387141674538803220),(346,136902620135496),(351,1139528367697264668),(353,137453652033693),(354,31133049971391631775309844),(356,1261048031529304071),(357,75566055071188231870718099),(361,1139528367697559616),(364,626468994951359377009343496373),(366,117111747322004),(371,1148535016928125085),(372,8191336271656798183581),(378,136354207498444),(379,9408839376225487184017),(380,221504915304395716508399673071129500783989385578487826),(381,2576175536713327825010979882065961),(389,106115288719412),(390,101717107875892),(400,11437553313092724973609),(407,126941712344346214680379418),(409,7969930302377963323527),(412,116560313417749),(413,14765138015),(414,112713432309933),(415,1148524020133961878),(416,124258908332187),(419,626466576546281789593043517493),(423,126457260597391),(424,454910296507981865),(426,6288240255593688089911211581579286),(428,11363433064927097757716),(431,3791296842547965798876687812898302277837701124),(432,122060556329105),(433,12953518261),(434,120953460482064),(437,16711909577),(438,139100905914525),(441,139101174472756),(447,9335178530960208158913),(449,139102986346670),(451,68916151118271621449981980),(452,14698610896),(453,1135011022027219100),(454,125907840344240),(456,14905446628856175190060),(458,15237402456538739040278),(463,1148554259187024084),(464,106115691372716),(466,140200686117036),(467,17114562767),(471,140204712976591),(474,140200551833772),(475,17114325164),(479,8043730788922128744582),(480,12953509940),(482,140204511707343),(483,106115557081140),(486,936828446482432135),(489,631407757716949871963026022534),(493,1121496924677128340),(495,119998505593084561550655492),(496,402911604467305548626650698080924291088388),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(504,851279845912617100),(510,11363649242107861958661),(511,487301963811353673864738312059618219671556),(512,140204444541118),(515,972894630990553221),(519,1031444175261311109),(520,1031444175731146949),(521,954875284611965060),(522,1026932878649892996),(523,125353990062145),(524,855785096552194183),(530,9335016388728232255574),(533,12027736546106405347334),(534,12027736550504854511622),(537,120960977658057),(538,8486484173537817460935),(539,1139532216122589270),(542,8191322758109539254407),(545,963883583378350214),(546,1035941177416278150),(547,14430150839),(548,1035945575865442438),(551,1121517265708711990),(553,140204444295313),(554,886464203882927368394676707396),(560,2040009),(561,127001042673703),(565,69218862422775455957721223),(569,76473007681314534593249460),(570,1491011),(572,9150409305613543809165),(573,1139528367697362984),(574,140204712960188),(575,15053020595190753755202),(577,112709740839044),(579,136900472537128),(580,113809252466820),(582,31133049971391630768676886),(583,120406322233476),(584,1121500773102297223),(587,1711436586065436741),(588,93095184186088637749444663),(589,8412679184485817327657),(590,1639370194458026028),(592,626466576546281779147683561537),(594,1148539963723669556),(595,130307027861709),(598,116561655931021),(600,8154397742013869072526),(601,37783433323421443952320585),(606,959372835784204340),(607,999920078052499601),(608,115465033918169381509677135),(609,33551602631941034418470978),(611,932327046280978566),(612,139101174472881),(613,1032518465439133596885661024309),(614,37782141979272091363778589),(625,118761685901457),(627,8781650092015966797969),(631,75868581683011965159137485),(633,936862533557657745),(647,14497276109),(653,8781690634858443251894),(657,139101174431913),(660,16711606324),(667,8449581680390569533588),(671,1720506464261365885),(672,72241804080033096134967464),(674,2576128491667288976621953020477446),(678,120960776331472),(679,21104029996757999467943174895263260718),(683,269902968529932455462302138396),(687,968391031363379333),(688,16711868629),(691,16711868617),(694,136903493492920),(700,3854113441943198152676959230550089),(701,1270067325613342747),(702,121509860581509),(705,9335083949869669720237),(707,314465182133603519358027825172),(708,17114800359),(713,1076487319165960318),(715,1531274456545263635),(716,92369446248488),(722,16644825292),(732,10470162497),(751,9408911453064871403718),(768,15436906723),(770,986405426919800972),(773,309517049787042104611669819408),(774,1878122546353291284),(777,1387177408264028189),(779,1513254010252525633),(780,139102516584605),(787,972895731106545799),(792,12544240881519320178708),(796,309517654545131344502293340220),(797,4612077878327770497053),(810,69520245219352135872135336),(815,15237474523479968129046),(816,421971238626495623837783361260723659489286),(818,51511499814644128823867336340587823108),(822,1639370194458083372),(823,9298276022417515315250),(829,96216999379084),(832,1139531665762689197),(833,1135037413527748780),(837,74961592098329422049026198),(838,1648386740299874350),(846,9408961000908049268936),(848,1144045712428351662),(863,1927607717301207090),(866,1148544361098969238),(873,1117013668498432145),(874,16711753912),(881,15385156547615750807578),(882,257522056942897136030431387656),(883,118761551667401),(887,1148524020133961863),(889,139103590424753),(897,257517825333530544712203034632),(899,139102919524567),(900,127008962420909),(907,16980287689),(908,1022576859681883557469633372182),(911,1135012671898640540),(917,125908779966665),(918,1139537714687090857),(919,257522056610770156716539805716),(920,2064508),(921,129659803073003585993244677),(922,1787965337157812228),(923,127008962617540),(924,1823994134176776196),(925,1842008532686258180),(926,139104865665236),(927,15385147558008749203476),(928,4612100396326377136148),(929,1761481),(930,124824616366432827151122451),(931,139101174431925),(932,126033542186047456325828627),(933,3547445),(934,106115489980583),(936,14093884496541143916583),(937,15938558903915320451127),(939,3318029),(940,1751958533056086060),(941,1769972931565568044),(942,126035017979635242799349786),(946,3514649),(947,3547417),(948,3186971),(949,3219739),(952,3318043),(953,3350811),(954,3514653),(955,14295826504),(958,3252517),(960,3350821),(962,564556275143456272935235666085),(964,3350823),(967,3481897),(969,3547433),(970,14352044320389790793794),(971,14499618272979467206722),(972,1783483730447679532),(974,1819512527466643500),(975,1842030525603495980),(976,32039854998555396720312336),(979,14942340130748496445506),(981,8117414164280441471109),(982,1117010918041362486),(985,67103057689934427164221585),(986,16711688375),(988,3137847),(991,3547447),(993,1139536614974521517),(994,140204377366732),(995,999899734134145166),(996,139102650605713),(998,756685010740740136),(1003,3547457),(1004,25692699239116721896062996),(1005,39216871107069651019518920144669016232),(1006,3252551),(1007,119688268305299409180672066),(1008,3468402264857574301716),(1009,14462706768234515324934),(1010,3252585),(1011,17114562705),(1014,3449161),(1015,3481929),(1018,1878068121400131634),(1019,1945622115810689074),(1020,14610298737421724516418),(1021,140204444541154),(1022,1824002384541089808),(1023,3318111),(1024,12101532530700077006869),(1027,1026900988382969956),(1028,900800198816596040),(1031,262474421489161483201370275844),(1032,8191178622027387027601),(1034,1135037963283333292),(1036,31133566489239492302766102),(1038,3449175),(1040,1062184593451192378466970550292),(1042,139103052660764),(1043,17114554558),(1044,841831266642862133021270769670),(1045,38085074455495893286748226),(1046,954843394345042004),(1047,864771401797632064),(1049,1134987379439861884),(1050,1143994578694602878),(1051,963850593599782998),(1052,819735405523927094),(1054,13134563722822712729673),(1055,1720444884026351671),(1056,3481957),(1059,8523427206229543993549),(1061,3449191),(1062,3481959),(1063,3210116313280722427957),(1066,1035908187637710950),(1072,274854729019115366590001463342),(1077,475426708082689692630238068884),(1078,13134568225872583925796),(1079,657604719426961424),(1080,1139531116745236680),(1081,11363757328498919055401),(1082,76472970778817537779441844),(1083,140202431127709),(1084,76472970796833586428838076),(1085,1139527817203187846),(1088,51177428023221085793878941840464576518),(1092,3137845),(1093,51177427936563469212387987541813526534),(1100,14765719759),(1106,125908377215112),(1113,17114808503),(1119,631418941461512557183219908808),(1122,7674768869354344947848),(1123,136354073264332),(1129,905318642589204616),(1133,120960776331471),(1134,14765695177),(1135,140203236565127),(1140,954875284611965093),(1141,16980222128),(1143,14430052487),(1145,11363649245956488470569),(1171,257522055762161382530610438152),(1176,923334691171475592),(1177,38388006882169101574660118),(1184,954875284611965077),(1196,1031441425005715589),(1201,15973785805),(1203,9335079421529151479956),(1208,11363433067675876753413),(1209,9371972920119111884869),(1210,1139547610292125864),(1212,136349240836228),(1214,131405532577964),(1216,767615918766318001907359203348),(1229,981901280825409620),(1236,981902380337037398),(1242,139102651064453),(1247,8707894651362471149736),(1256,32704555895081730669069113375939151433695290867716),(1260,12618036868861838114889),(1261,828761848849604741),(1262,855785096552554646),(1263,16644571292),(1264,1720444885033271358),(1265,1540282755446382614),(1266,999917328870719671),(1267,1878069770868924493),(1268,3800421137435417001991),(1269,3416421),(1270,1139532766214004893),(1272,1387155418501275701),(1273,38387232159456451411697686),(1274,3383639),(1276,255044061059611549399232200712),(1277,3383607),(1278,3416445),(1279,140202498261199),(1281,118211795656861),(1283,999917327729746074),(1285,4686035996358532931639),(1287,1540282755446104086),(1288,9335115471769868869780),(1289,1396149973036736534),(1290,140204712829133),(1291,1531274456680013844),(1292,3383679),(1293,846776246285262988),(1294,118211393167510),(1295,7969952822025367224453),(1296,7969952822025367494789),(1297,1031448572972007557),(1298,1387154319325175837),(1299,17114833086),(1301,12953575596),(1302,13208364209916567396422),(1303,1400689311288639550),(1304,127007553093807),(1306,136352864796681),(1307,14698610901),(1308,153941627289608),(1309,31133049971391631775154196),(1310,140203236507820),(1311,3121461),(1312,139102516682909),(1313,38386604889075008240279605),(1314,1148519072331514006),(1315,126034354072506568654004260),(1316,1148519072331612310),(1317,3416405),(1318,127008962633926),(1319,631425591512791665171691634845),(1320,3449173),(1321,136903627784342),(1322,117112082899145),(1324,999917878962102407),(1325,14093884498192558989367),(1326,1270066224088440850),(1329,954875284611965063),(1330,960734561463297070718536450052),(1331,1387155418165714980),(1332,139103590645948),(1333,262470492037476332793191841836),(1334,846777897163399315),(1335,959370087072440467),(1336,1139536614571811022),(1337,127008761045158),(1338,1139548159443738805),(1339,17114833053),(1340,8191327264453851922564),(1341,140202632290488),(1342,1139548159443640477),(1343,8781582528674029494438),(1344,463918595274367017),(1346,3416373),(1347,139101979771037),(1348,12581062299975925776413),(1349,32039670540121858879045636),(1350,25692699239112873404039188),(1352,257522057164249056065618214932),(1353,314473646274736963223181254703),(1355,3514709),(1356,16711590057),(1357,127008962617545),(1358,6678478045741919027240),(1359,3383655),(1360,139104194699472),(1362,15384967400829514850324),(1363,139104999612573),(1365,1144045712428294318),(1366,1135037963283595461),(1370,1715904446934171668),(1371,3121509),(1372,1391681012522254396),(1373,11437553318590417354790),(1375,1031448573777617060),(1376,1017933926738911410),(1377,972890232944361608),(1378,16711852233),(1379,102770058275970783923052564),(1380,314474552120465865215484370999),(1381,1724930340168548422),(1383,136900472635432),(1384,38387896201690914952200230),(1385,1148517422460141725),(1386,118761148891286),(1387,9335092958719869878472),(1388,139100905971886),(1391,1139528367697477686),(1392,114855074162382918097256556),(1393,38388006841633956350369812),(1394,12581147876616525348872),(1395,139102919516317),(1397,1396149973036736550),(1398,262474119257666047147497807878),(1400,14899355741),(1401,828762948898046100),(1403,3121495),(1404,3514711),(1405,3210116313280856645670),(1406,140202162528440),(1407,1531278304836354068),(1409,1711437685778513980),(1410,106115221610653),(1411,109961632350273),(1412,122060086575261),(1413,8412616123095850721344),(1414,125909249663172),(1416,106114683756605),(1418,1071976571437711533),(1420,15973613741),(1421,1135037963283595468),(1422,833265998501306502),(1424,4686022490505305563183),(1427,106115221553309),(1431,9408879935014238273736),(1432,114860497212360430753120276),(1433,999903583431532694),(1435,563000536660975669),(1436,8412616117598292582454),(1438,8191322743263783526545),(1439,1531305793096949828),(1440,846777897297813668),(1441,21103644603738430964414112925221240876),(1442,32038895664264827462000656),(1443,1026930671908069381),(1444,1711498158918287452),(1445,8449437548707872874653),(1446,1121496924677243028),(1448,58035080926042198874169384),(1449,314473646274736963220564008998),(1450,77075810226509978452623383),(1453,12101528030948740333609),(1455,103915996954781),(1456,15385147558010427047996),(1457,139103590383780),(1458,1126021967331893405),(1460,139103590695076),(1461,169876023050248),(1462,108210298305266000844955695),(1463,14899937485),(1465,1139548709937578153),(1467,828761849185280148),(1468,115461676867485035196833886),(1469,16711688361),(1470,1121499673590669476),(1471,591766774650192435390859231254),(1472,1121500773102297238),(1473,140202632290461),(1474,17114652891),(1475,1121518367436062918),(1476,4685968444562810036279),(1477,12581062304373972213782),(1479,1824004582758588422),(1480,1265559329550417942),(1481,26297162157928486757777430),(1484,905320292661993605),(1485,108202661339699891323461673),(1486,139103456428220),(1487,120411020517511),(1488,17114456236),(1489,62871669760841434258440337),(1490,9187442420738211446838),(1491,26296830048980065459666964),(1492,11437445226701668032534),(1494,1031448573777313925),(1495,89464237222577360865640456),(1496,990909028627619987),(1497,7674638263315883761806),(1498,8449599696438547423365),(1499,10920927395334150496294),(1500,1126024165952250003),(1501,117110270566547),(1502,140203706269883),(1503,2535603289261842402432283144724521),(1505,122055791108238),(1506,122060220833942),(1507,623988277804270929959699251340),(1508,113260906021007),(1509,136903627645109),(1510,10330559527381406916630),(1512,13134536697924534214661),(1513,15973589168),(1514,10920940906132697063462),(1515,124825649627337670324174870),(1517,819740899793092629),(1518,1531292598621872157),(1519,16711868600),(1521,990910129817403588),(1522,114360954527880),(1524,115758705980227952252215369),(1525,16711852216),(1526,127008962560166),(1527,106115624272045),(1528,15348159487672958091272),(1529,1607853794636169276),(1530,1040450275608510671),(1531,120411020517574),(1534,2810153),(1535,3468402264857574031380),(1536,30528587061584316315541524),(1537,106115557081245),(1541,102266125279367),(1542,7261914757906635710466344683380773),(1545,314470321470415540720478142508),(1546,62266690315175158296526992),(1548,139102986444974),(1549,841831266642862133021472489478),(1550,995397782700515474),(1551,31133234447846165530722324),(1553,1139547059932274889),(1555,1117023562760503398),(1556,12953551032),(1558,1769679),(1559,14497276112),(1560,14497276111),(1561,118761216123037),(1562,120411020517533),(1563,828762948695810071),(1564,2150098843603716459575852614696964),(1565,56494339979131811446129349467662991366),(1566,4612068869479248314397),(1567,1031443076219510932),(1570,9224227824150620029085),(1571,9408708773487305965734),(1572,846777897163235461),(1575,139105000005820),(1576,1035945576267300947),(1577,17114456257),(1578,1031448570488758405),(1580,140200686059701),(1581,1022420481855627428),(1582,140204511650014),(1583,127008962699471),(1584,15053034108739421585474),(1585,113812943798447),(1587,1130533264211607716),(1588,1121512867729408064),(1589,113812205387921),(1590,74961075566961964667256977),(1591,1139536064413335652),(1592,8449437547608159715461),(1594,76774168810668620150923305),(1595,828762948898250902),(1596,31133566511758590756855849),(1597,262470492295739760873408970758),(1598,1148536666665402503),(1599,1139548709803647145),(1601,869295895434616982),(1602,96766755176584),(1603,8117414159882394960005),(1604,9372008965414309183681),(1605,139654687866964),(1607,846777897163571333),(1608,8781650092566125265041),(1609,131407546138844),(1611,106115221553324),(1612,116558702747783),(1613,140204645843151),(1614,102761830983071316857487369),(1615,125909249663177),(1616,9335079428127295185064),(1617,139101174472878),(1618,17046683732),(1619,139102919237789),(1620,9187550532427633623254),(1621,1720444885033402430),(1624,140202632134828),(1626,567041827846181653771925487748),(1627,16644177985),(1628,139102986289309),(1629,12544240884268099248157),(1630,8458230325794783761826883509592132),(1631,140204712976604),(1632,1787965339640979460),(1634,1139540462392582301),(1635,10330568534580795875348),(1636,14765719697),(1637,27808503967451400672452628),(1638,118209647976595),(1639,129756332417199),(1641,170428463505427),(1642,71335072920924164893999236),(1643,106115690905654),(1645,8449626720235536687237),(1646,140204712845505),(1647,108202698242201285109932073),(1648,139102516781257),(1649,136354408882380),(1651,12101519022650443767849),(1652,3837386685926659776553),(1653,2150190453584401461496005454520324),(1654,37783433336941040001228877),(1655,140200686092464),(1658,564567156693471051244407005341),(1659,139103053660244),(1660,1711436584052072507),(1661,136353871487108),(1662,1720444884831576111),(1663,139103590326429),(1664,810733704968315012),(1666,17114833079),(1667,963856087936049173),(1668,8043753304170949574789),(1670,1396146124343336982),(1671,15385147564608570695757),(1672,115464222261428487545389103),(1674,136901412159542),(1676,140204712902876),(1677,71334740861516989099909253),(1678,140203236393136),(1679,136902151053469),(1680,65969227100266819955277148344132378645),(1681,7121271975400315388054),(1683,968378385771675814),(1686,210015244607582),(1688,881516070503235683983752314957),(1689,10920936402533539455012),(1690,14295760960),(1691,12101532530700077023273),(1692,136902083248192),(1693,227056332455986),(1695,10920940921525859852293),(1696,8523427195232548364453),(1697,16710795336),(1698,1148548760823390391),(1700,17114833103),(1701,140204712566957),(1702,113811265822860),(1703,981902929958609095),(1707,14905446628855839596585),(1708,127008761110703),(1710,1711471770773463132),(1711,4612172453921891459101),(1712,1531292598890307652),(1713,140202632290476),(1714,11437553330685716389941),(1715,12101532542244949114885),(1716,1117003217700716560),(1717,31133566403653505653219348),(1718,14497259725),(1719,106115624304785),(1720,188022327394323),(1721,972891882211803271),(1723,1117012568382750921),(1724,136354073288905),(1725,9150566957442380726447),(1726,139103590383803),(1727,140203706155153),(1728,127006881996969),(1730,1148548762367148230),(1732,8781690634858846077128),(1733,1148539963455217821),(1735,1148536114828992693),(1736,12953534641),(1737,981897982156013608),(1738,1130504673687797908),(1739,8523395679381877997718),(1740,959366236432547868),(1741,106115490054289),(1742,16711688373),(1745,38385793119740276307787798),(1749,68916741666351189388239046),(1751,972894630655205523),(1753,1040453574210543748),(1754,1720444885033402462),(1756,1531292598487629853),(1757,923346238124040346),(1758,8117490733720443977873),(1759,114360954527884),(1760,14295564328),(1761,7859141737249454276765),(1762,107599010100150317097787465),(1763,1067478469435760772),(1764,11437445232199360462895),(1765,421967749342159459622661963987299036446724),(1766,936845489248256133),(1767,37783433354946639397535773),(1768,136354274648270),(1769,1531279404817883141),(1770,1387177408263913501),(1771,14020088513050138124341),(1772,1144052860663316671),(1773,1540287703248609299),(1776,14497210569),(1777,139102986444973),(1778,139104865722574),(1779,1139529467276329108),(1780,139105000005852),(1781,139103590645979),(1782,14020088505352483135548),(1784,999903583431532686),(1785,1121515616441270326),(1786,968375087236694163),(1789,7674638263315883761800),(1790,120411020517526),(1791,125909249466541),(1792,129757876101284),(1793,129757876101316),(1794,824251100920053800),(1795,6936718951975306297477),(1796,12618036868861838041110),(1797,139102651064516),(1798,999916229224898717),(1799,56826646987983072070380302455825514500),(1801,990910679572979859),(1803,9408839377876499710124),(1805,31133566480230643780583444),(1808,139104060350652),(1809,15839338672),(1810,11437553318590417379350),(1812,1540353673946374166),(1813,8449437547608159789189),(1814,14899929289),(1815,1540278906820018231),(1816,4501446954581060010003),(1817,14698545309),(1819,1387141674270367764),(1820,126035202730823648683679797),(1821,990910679573217413),(1822,76775608125120868756103308),(1823,1139541011276013700),(1824,98966516703367),(1825,140202632265903),(1826,31133566426180850846867494),(1827,122060556394697),(1828,14899970193),(1829,140202162528413),(1831,113812205592726),(1833,17114456254),(1834,869299193499730077),(1838,130857722978449),(1840,17114710206),(1843,12953518237),(1845,9408970011955728621740),(1846,257522057164172478927826354196),(1847,36875853429412795251048468),(1848,74959156772283884069601345),(1849,1071978770998018190),(1850,8117504253867792375965),(1851,1148554258918539421),(1852,1139536612960993444),(1853,15385134050509878386741),(1855,972891332455989384),(1856,2040023),(1857,990910679572783251),(1858,999917878962151559),(1859,11363757346092111814709),(1861,1040453574143393927),(1865,1040457422433755271),(1867,8117436686676624883860),(1868,17114562768),(1869,139101174407337),(1871,1148538865755807952),(1873,127008962543780),(1880,999917878492373149),(1881,9335178527110910673080),(1882,11437553318590417354774),(1883,17114530000),(1886,140201692881072),(1887,569519521424225367597751271558),(1889,8449559153044570308740),(1892,126035018141776923609833493),(1893,1139529467276443844),(1895,1441256895997812796),(1896,140203236565158),(1898,9408875406123427233942),(1901,1117014768144269524),(1902,1148517422661345425),(1903,923324245609709713),(1904,770030744659466993303550083092),(1905,9335115477817450897565),(1907,31133234447846165530992660),(1910,2040021),(1911,1031448572972146821),(1913,1139536614571540648),(1915,981889732597473426),(1916,1860038328989499447),(1918,309521885785499995704404811836),(1920,252559716987521837668862312452),(1921,139103590645924),(1926,591805162583386717836973244550),(1927,828762948495523990),(1932,950360688592978068),(1933,11474446838077608960055),(1935,8449626715836416032917),(1945,122060556378313),(1946,14295834781),(1947,12618036865013211799574),(1951,15385147574503101579341),(1952,6004316231099598000573751083728900),(1953,14899847325),(1956,17114808513),(1958,999917878961578119),(1960,140204712779966),(1961,2576128491667288936085707345477676),(1964,1022438075987951764),(1966,8412679160296561352741),(1975,11363649242107862130708),(1977,139104060407987),(1979,116558701961237),(1980,1067474069576982676),(1981,846777347407683748),(1982,1116979029653635204),(1984,1022421581635739802),(1985,1396163717401862197),(1986,1139516821348941998),(1987,130857387704359),(1988,130857387704455),(1992,11437445230550093045801),(1996,990895282651873413),(1999,1878047778421571637),(2004,12544240880419607224340),(2005,106115221610672),(2006,262463237744594295481530769412),(2009,1387177408666705956),(2010,1396149973305188390),(2011,15385039467770274086965),(2012,118211795878045),(2013,12544348975607361216585),(2014,12618144960200965808201),(2015,32947139744644019507281964),(2017,89464348029149190027550728),(2018,1261054626384470024),(2019,107598235323386772274356229),(2023,14020088513050138288205),(2024,12101532530700077006889),(2025,999920078052466833),(2028,1842020080779714564),(2029,1139547607807819828),(2030,100066027642934),(2031,16644276241),(2032,139101174489277),(2033,262474118076930293647676858374),(2035,15385147574503235821645),(2037,51177427936563469212387985891740778502),(2040,1261055727171174407),(2041,1012738319093439253098075930628),(2046,17114652855),(2047,14020088513049668362285),(2049,1261030437128667143),(2053,14093884496544365289527),(2056,7708216907519667877398570030694465),(2061,14905446623357811671084),(2062,139105067114692),(2063,1711436585125814331),(2070,89464532510089730620424200),(2072,7305658333200229924999),(2075,1139516821348941981),(2076,93096623194273017586163732),(2078,16711753823),(2080,16644800728),(2082,855785096552431751),(2083,3468379745755697676296),(2086,999920075769561104),(2088,1035947774888738918),(2090,13960085615),(2091,12101532538946816909380),(2092,16644276289),(2093,31133566511758590756855830),(2096,17114579119),(2103,12617964804669790674951),(2104,13134550211474074664996),(2107,1148519072331612183),(2109,1117022463114641508),(2110,12483698857),(2112,1802447),(2114,12819292332),(2115,139654687866952),(2120,136902083149888),(2122,1117010369559912541),(2125,136903963254929),(2127,1116984526607818884),(2128,16644177949),(2131,1842018981268070406),(2133,188567720722440),(2135,20771337599840442171142088128733569045),(2136,126034354081518715711144013),(2137,11363685274753373192237),(2138,14899970255),(2139,8191178623127905345686),(2144,139103590645956),(2146,106115624304826),(2148,136351724003460),(2151,136349911523349),(2153,6752210975541687255068),(2157,106115221553317),(2159,121509860581523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c2de80b31c91 0x233c2c4804f1416 0x1cc40028a4b17ba 0x58212bc9a3006e) (w 0x233c059804707e2 0x4a40c088ad01ae 0x1a412b87610306 0x268c0868009120a)) (q (w 0x15bc0188953130e 0x43c367801b000a 0x100402740319d02 0x11e002838f072e) (w 0x3f444018ced09c1 0x283c1fb875b20ae 0x70435b86bb0566 0x11c17982ef034a))) (q (q (w 0x3f0c06b84a103ca 0x1fac40d81830252 0x6c3db87610f1a 0x144c9810d1332) (w 0x1a44ca864d03de 0x2ce367856f1306 0x1efc02786850ea5 0x17e417787fb00a6)) (q (w 0x1417286bb0d66 0x22541104053808e 0x1a1434787bf009e 0x199c33586a7034a) (w 0x282a110c047000a 0x1f9c2f9804f0b7a 0x164a12bc501000a 0x16bc37d8b1b0db6)))) (q (q (q (w 0x232c71982570b16 0x14c5e882210302 0x26540f789990dea 0x4340c188a90a02) (w 0x33dc1c14053800a 0xafa110c6910d26 0x146c3608181154e 0x140402981e50442)) (q (w 0xb9436881831152 0x260c00289930036 0x27f44f586cf0ade 0x2a6448040538166) (w 0x3a04018894f00a6 0x2542018c01b021e 0x15ac01840538aca 0xc600d8d9d0d9e))) (q (q (w 0xd7a059c00b077d 0x72087c0db01ce 0xc416386f50ade 0xbc41c7817c803b) (w 0x720bec2ad15d6 0x172c026401d8aca 0x420433b8d811352 0xafc2d88ee31972)) (q (w 0x14c71281030302 0x112c2b5834716f6 0xc416380c1003a 0x40465c404d800a) (w 0x28942c58b9d057e 0x3ea4296834500a6 0x3a41f98fb716f6 0x112c2b58993068e))))) (q (q (q (q (w 0xb1c06089a3003a 0x1edc5258a850062 0x10dc65f404d809a 0x304026804f075e) (w 0x8e2026c031058e 0x32a426980539bd6 0x14c0264101809a 0x133c7c3817c80a7)) (q (w 0x135c0be422189a2 0x8845f6863d037e 0xd144f887a913f6 0x1417280d10e22) (w 0xb1c06089930bfe 0x1a7c65440d18062 0x14c06886eb045e 0x1342ff87c30202))) (q (q (w 0x19f410289be80a7 0xb1c2ff87c300a6 0x13400e844b0062 0x13400e844b15ae) (w 0x2a3200ec5650ad6 0x1d94094404d8e5e 0x178c68c40538f7a 0x3dbc09182f081a3)) (q (w 0x1e343c58a8513f6 0x40603482ad175e 0x389200ec01d0d9d 0x39ba0bec6db1e36) (w 0x144282865d0cb6 0x240a102c2ad01d2 0x2532110c901109e 0x138c4cd425784ce)))) (q (q (q (w 0x22a42b28dfd0a1e 0x294c0b242b79326 0x87c1968aeb03a6 0x1e0c03f814b0262) (w 0x330400087550eda 0x373c3338e03168e 0x1ad4281850707da 0xadc2ca8c3d0a5a)) (q (w 0x4a408181050212 0xb9423a862502fe 0x27ec1ae80e108c2 0x2a5c3ba87650f52) (w 0x740f286130f62 0x1fe0028031055a 0x97c780806904cd 0xbc45098b0b0072))) (q (q (w 0x199c70181250302 0x14241f680171b9e 0x165461e852d0d6a 0x118417284750c4a) (w 0x2a5c3d489fb01c2 0xc415686130f62 0x6044a74017800a 0x260c034890101a6)) (q (w 0x118403f80171326 0x5e776801d03ca 0x76c14487850241 0x83c30e4039844a) (w 0x17fc2308031058e 0x34e60181d080ff 0x3343e88887046d 0x16442c68a850e96)))))) (q (q (q (q (q (w 0xd4c172847513e2 0x34a066c3970db6 0x126c481831d0072 0xc400b88cd058e) (w 0x118474089851dda 0x3c34339805c802f 0x2dec01cc16f00fe 0xb9477680170bfe)) (q (w 0x118401882c7000a 0x89c02740179d02 0x1ea450c869d02de 0x744d6835313e2) (w 0x11844c98031000a 0x176740801712a2 0x3474342871d009d 0xa9428080470d5e))) (q (q (w 0x126c7d489030d6a 0x60c455805d1346 0x1ea43d88a19152e 0x144c980e913e2) (w 0x25441a98461130a 0x3a044d68031002e 0x38da00bceed003a 0x1d12023c6fd147e)) (q (w 0x61c1ef850d0af6 0x34843b88ba7032a 0xb9423a87990f3a 0x27ec17881c113ea) (w 0x184a02ec2ad021a 0x11a03fc0e116d6 0x792023c0e106ba 0x42cc37e40d3803a)))) (q (q (q (w 0x32742a3412186b6 0x1d9c40d8a970252 0x14143fb87f50d7e 0x196c776899901d2) (w 0xc4002810d055a 0x35047514125802e 0x64c04d84430da2 0x2e405b8691095a)) (q (w 0xa9428086af0d62 0x118400e890100ca 0x15c77680170a7a 0xe741ad8fe280cb) (w 0x3e0c17889f10736 0x19441087bd0f62 0x1894663812900b6 0x43415682e508ea))) (q (q (w 0x49400b8031000a 0x19202dc0d30db6 0x19601880e900d2 0x5f413d850120a9) (w 0xd4c0c18da31152 0x27ec33283d68263 0x23cc49387a904f6 0x11d44ca81f10c9a)) (q (w 0x17fc01c414b85ca 0xc4163800505ca 0x3bb400b853d08c2 0x52c0f981008073) (w 0x347c4808039132a 0x194098894f1cce 0x3a406c80e50672 0x7401882c700b6))))) (q (q (q (q (w 0x1b6c0928005021a 0x3bb400b80d3009e 0x184c439805c803b 0x347c4804039855a) (w 0x57a02dc8cb129e 0x3ea44f1906f0b82 0xe402d80e90a0a 0x184c7c18d650736)) (q (w 0x2a1452589fb13ea 0x3bb400e87610ebe 0x43401882ad0c4a 0x13c36d8125000a) (w 0x260a00ec01701a6 0x99c4a68eed00a2 0x14312801d1316 0x162400b84610062))) (q (q (w 0x5e2308982800b 0x814178862d0031 0x213c3d489fb1a76 0x434156835313e2) (w 0x424428280370e62 0x2a6400d82671a86 0x6423082b48033 0x66368831501ba)) (q (w 0x261200ec31b0035 0x2fac5ef8983006e 0x8943418e228063 0x36ac58d8aab04d6) (w 0x16a4799403989f6 0x1408186c4809f 0x19c2c587e680b7 0x208c3b3844b183e)))) (q (q (q (w 0x1084282805b0a8e 0x385a02dc005120e 0xc3c15c8b770bae 0x16c06b80e90036) (w 0xc141dc81ea80b7 0x38143e682c10606 0x320c5f78d2280bb 0x23dc08183130752)) (q (w 0x1960748ee7183e 0x226a033c0411b99 0xdc400d40d38a02 0x1ec43ac8a6481bb) (w 0x20840e681fd07ea 0xd341ad8b931476 0x884282873101d2 0x242447d890108f6))) (q (q (w 0x108408682ad0896 0xc6400d41019206 0x16a44ba8874824b 0xc64133844b0ad6) (w 0x52e6188d928263 0x241c28f8e810201 0xc4c47b8267000a 0x364a0afc3190036)) (q (w 0x15ac51b8d6d185a 0x57e0af8ace82cb 0x1654032416f8dae 0x399c1b188bd0036) (w 0x57c1338005120e 0x159423d89030e62 0x1960b2890102de 0xdc415d83a31889))))))) (q (q (q (q (q (q (w 0xfec0ce8e6c82bf 0x5be15388c482cb 0xbca0c3cc8f0035 0x73c0cf419d839a) (w 0x194486419f839a 0xf6426483d483a3 0x18141ba809683a7 0x1f20f9c485015a)) (q (w 0x2432102c0b71b9a 0x2432107c907000a 0x280c00d421f8ade 0x3e607c801a8443) (w 0x3d0c0448d4d1b25 0x41845698edd1c66 0x226c45e85010bae 0x206c52581831b72))) (q (q (w 0x23e40808e2f0036 0x14483842100ca 0x40648189010a0a 0x23da103c5e3040d) (w 0x89e081810d07b6 0x22fa12fcb810035 0x6a15ac48b0bb2 0xef441342b7857a)) (q (w 0x22c6df836c857b 0x4204719899b150e 0xb5e0a088250a02 0xc0e40b88871661) (w 0x6a189c37b0035 0x69c00d41b18362 0xb6e16d801a834f 0x6a16fc2df0035)))) (q (q (q (w 0x277400d431993b6 0xc3e187801a8637 0x6a195c36f0035 0xb8c00d42e185c2) (w 0xcb650d801a85c7 0x6a07ec2c701f9 0x3bc00d40f581ea 0x3ce079801a81df)) (q (w 0x6a16ac2d50035 0xc5c00d40fb81f6 0x6ae0d5801a862f 0x6a15cc2b90035) (w 0xda400d42bb8576 0x6b60d6801a8663 0x6a0d9c1b30035 0xb1c19341b7836e))) (q (q (w 0xc8e1638322864f 0x6e218fc2c7063d 0xb1c1c241b9858e 0xd7e1be801a8673) (w 0x6a1b4ca7d0035 0x2df400d436d9682 0xdc61638b5086df 0x6a1bdcaf30035)) (q (w 0x2d3400d437d96be 0xcfe19f801a870b 0x6a1d7cc490035 0x31dc00d43bf95b2) (w 0xf7e638801a87b7 0xe2a1f1cc5b0035 0x1eb400d438b858e 0x1006666801a87e3))))) (q (q (q (q (w 0x6a206ccbd0035 0x33d400d44179a96 0x1146510801a8887 0x6a250cd8b0035) (w 0x366400d44c99b86 0x1246248801a899f 0x6a268cc590035 0x47c00d44d39b1e)) (q (w 0x135654e801a823f 0x6a26bcb4b0035 0x29d400d44d99d2e 0x141e715801a89c7) (w 0x3b0a28dc2c71de5 0x157c00d451d858e 0x14be76e801a8a57 0x6a2a8ccff0035))) (q (q (w 0x186400d455f994e 0x15d67bd801a8ae7 0x6a2bdcb550035 0x21ac00d457f95a6) (w 0x163e536801a8b13 0x6a2c9ce9b0035 0x259c00d45c59942 0x178e777801a8bb3)) (q (w 0x21d2060c2c70181 0xb1c3ed45e5858e 0xb6616c801a8bd3 0x6a239c2c708e5) (w 0x256400d43838706 0xd8e1b1801a8bfb 0x6a303c2c71a01 0xb1c5e346099c26)))) (q (q (q (w 0x18565e5801a8c1f 0x6a30ccdaf0035 0x1bbc00d462d94de 0x1946163866e8c8b) (w 0x6a32ec7470035 0xb1c72046639bfe 0x160e2c1801a8ccb 0x82a337cd950035)) (q (w 0x3c6400d420b858e 0x446088801a8cfb 0x6a01ec03d0035 0xb1c65a43d387a6) (w 0x1096212801a858f 0x6a341c7090035 0x57c00d42f785ee 0x6e113801a82bf))) (q (q (w 0x89e4ce8005132d 0xb8234dc1092005 0x3bdc05a824b056e 0x27c0ba83cf1456) (w 0x17fc511469d98d6 0x1c7426189e08d47 0x100c25a44c38db6 0x172c4d446a58116)) (q (w 0x1ade0c882d08d6b 0x264a35fc2310349 0x2e941a289f10b52 0x62a362c1250786) (w 0x3eb209cc44b0272 0xc8615682f10642 0x3dbc4d1813904cd 0xf0c5d282ad1a0e)))))) (q (q (q (q (q (w 0x1b1418e8903024a 0x1b860c78e788273 0x1b84377cd3304cd 0x3dbc4d18005134a) (w 0x4941e18ba5055a 0x1eec3c7831d1206 0x11f623e89ae8dc3 0x4473c82410371)) (q (w 0x268c23e8715000a 0xf0c5d282ad1ede 0x4618e8903024a 0xc82384d01d189d) (w 0x25a44d3834b0dc2 0xd6400289a5038e 0xab47b789a308fa 0x240c09283c3174a))) (q (q (w 0x1c22008c011063a 0x3dbc4d186c50272 0x2e9409282ad1a0e 0x4e618e89030786) (w 0x299c0c78e791eb9 0x2e9409285b71326 0xc861bc831d0786 0x199c00987091345)) (q (w 0x2e9409283210e26 0x269418e89030786 0x268a190c379000a 0x199c009834b8a36) (w 0x341c4c98cc50b6e 0xf0c5d2812501d2 0x144d2831d1206 0x16dc29689928027)))) (q (q (q (w 0xc74092851b0b16 0x1edc525801307da 0x2a1409c851a86b3 0x35ac4d187b706b2) (w 0x2e9409282ad0026 0xfb418e89030786 0xd2a1acc005134a 0xab41f680131ad6)) (q (w 0x269418e8903024a 0x4e1e18ba5000a 0x299c09c85b71325 0xd2e1e18ba5024a) (w 0x11f63d7878f0ddd 0x240c1e18ba50696 0x4c00289a5063a 0x146e1cd86608697))) (q (q (w 0x26bc4138f511351 0x4c254834b0a36 0xbc41c781050212 0x25a44d3835915d6) (w 0x2e940e38125055a 0x269418e89030786 0xd140084013800a 0x341c09c90388023)) (q (w 0x2f454289a30642 0x2e9409282ad0f6e 0x269418e89030786 0xb4205ec013000a) (w 0xc844668d070022 0x2bac1cd86610026 0x25a44d3810502aa 0xab405e82f10212))))) (q (q (q (q (w 0xc7448181c7024a 0xf0c5d28005134a 0x414084866108fa 0x2f457582f10736) (w 0xab44b489a702aa 0xf0c5d281c7024a 0x144d2831d1206 0xc7423e89028023)) (q (w 0xf0c5d28005134a 0x1ac425186228027 0x7fc339827b017b 0x394c32580691352) (w 0x146c4d7882704ce 0x424009818f1eba 0x2bac178838f020a 0x1ea43d789fb0f1e))) (q (q (w 0x4941568969134e 0x240c1e18ba5038e 0x4e00289a5063a 0x394c34b8bd31351) (w 0x12641cd89af104e 0xe3c12d83d70f32 0xc744818873134e 0xab400889ad0026)) (q (w 0x9ec1e18ba5024a 0x2f633980bc8273 0x18cc51586b315c1 0x1ac434286670cea) (w 0x192c0e384db0d5e 0x269418e890304ce 0x2e9400889ad000a 0x21343db89fd0786)))) (q (q (q (w 0x297438041558f76 0x1a341a286df0dc6 0x28ac12e83d70f32 0x188c2fc86750c66) (w 0xfb424e841f0c3e 0x21340aa845d1a6e 0x1edc3dd89fd0fde 0x216c43181391f22)) (q (w 0x63c0ca8cc10eda 0x21cc0e38969134e 0x1a400289a50c96 0x41418e890304ce) (w 0x444d680130c26 0xf0c5d28125055a 0x274209cc27b0c06 0x1e2c07289fb153e))) (q (q (w 0x4e47d98d33059e 0x4c4398969134e 0x49400889ad055a 0xc7448182670c96) (w 0x2e940828005134a 0x48c16741398786 0xf0c5d282ad0026 0x175c5c14155824a)) (q (w 0x2bac0aa851b135e 0x4e40ff878b13f6 0x23340e38969134e 0x444d680130c26) (w 0x26943258125055a 0x240c1338069000a 0x2e940848105063a 0x8d43c541398786)))))))) (q (q (q (q (q (q (q (w 0x268c7ae8bb71f66 0x240c1568873038e 0x2f34776899282ab 0x4e417887bd0eca) (w 0x26940e3826702aa 0x2e941568013000a 0x240c00889ad0786 0xbc2008c125063a)) (q (w 0x3944b8401380a6 0x4e600886d080a7 0x55611380371349 0x65615d833105c1) (w 0x9cc61a8d770bed 0xf1a11ac2290ac6 0xd240f3425b9746 0x17242cf8e4883cf))) (q (q (w 0x2a144fe81fa859f 0xbc62888a5483f7 0x158c5e28e3b0c0d 0x3a044bc43218a22) (w 0x28746fe800c8697 0x30e17885630186 0xc84477852b0695 0x3ee2061c0c30ba2)) (q (w 0x158c29a80c309f6 0x45450e40c38a22 0x30c2d3859b001a 0x11a47a684c685e3) (w 0x287c24443218a62 0x23bc21785110642 0x13ec17880c30ac6 0x30c7408dd10b9a)))) (q (q (q (w 0x26d471f8e0a8187 0x1cc2178c0c31c42 0x19345234321806e 0x816280820486b3) (w 0x11a65428a4b158d 0x149a0c8c1912059 0x1d2c54b88871bda 0x127c336447d8f62)) (q (w 0x12661a986ff1bae 0x12764d280051355 0x74e0e98fe11851 0x2d4a251ca27135d) (w 0x26aa263c1c7072e 0x14ae4a8851b8272 0x1014298c4fb08cd 0x13ec12285f48a6b))) (q (q (w 0x8c10585368bf3 0x14d2105c40500ee 0x37422fcc0c30bf2 0x2b1429a85f90862) (w 0xb1c03888a48863 0xb1e21880030cca 0x1b1c28a8cdb01f9 0x101416385330a76)) (q (w 0x1c473f800a81fb 0x144c28e83e9193e 0x14cc5da8e830d8e 0x11aa163c0fd080a) (w 0x2cc28e83e909ca 0xcca059c4050a2a 0x25e2199c00b09ca 0x13fc03d820d0ada))))) (q (q (q (q (w 0xfac2368467157e 0x2cc29b80f107ce 0xb1c2da85a30666 0x3422059c40501fa) (w 0xb1c2d180b30416 0x14c2059c40501fa 0x1014059861907ce 0xccc2788d7281e3)) (q (w 0x178c363845081fb 0x101407e80f08417 0x2ce39580b30416 0x3c633a81b30c45) (w 0x6fc0e38ed11381 0x6fc0e38c2681fb 0xb1e66783be8417 0x12c2059c5690165))) (q (q (w 0xf1c12d828f013a 0x70e0e18fea851f 0x262199c4fb1c19 0xb8204cc09f0046) (w 0x22c6df43e78366 0x10c62da8dbc880b 0x240c28289d9090d 0x240440e890d1d02)) (q (w 0x34c35344519b82 0x14a46eb86670306 0x1b6c6da82a10d0a 0x240c19089e1121a) (w 0x34e38a8dc11202 0x34c235ce811219 0x34e2288883111e 0x34c0e8c1d111f1)))) (q (q (q (w 0x3704068847a81a7 0x16c08088f681a3 0x243423088ff0203 0x344487846b1206) (w 0x370448080d31222 0x20c07a816081a3 0x346068820e81a7 0x11165fb8b9f0889)) (q (w 0x13bc21a44518aca 0x10d636185530bda 0x23fc48081010641 0x23e2080cdc11206) (w 0x60c44d446b8b32 0x19447c85bd1c92 0x1142068c0d1121a 0x11aa228c0050916))) (q (q (w 0x8b2032c90d00ca 0xfbc63d86dd2022 0x217452589fd0a4a 0x38bc06d8b8f1036) (w 0x8b621085051dce 0xc3c24884d72109 0x3a04481822d11ee 0x180c47d8909006a)) (q (w 0x16bc2cf8d93096e 0x162c2d8890f06e2 0x370448083c301a2 0x17201ac005120e) (w 0xdc415c830f0a0e 0x3442c585b1121e 0x240401a80050786 0xa84179405d9b82)))))) (q (q (q (q (q (w 0x23dc11681cf0202 0x3cdc41187bf00ba 0x242448185050036 0x364c25b860311f6) (w 0x1448385af0b3e 0xdc4486803509aa 0x162c03285b1121e 0x24041e188ff01a2)) (q (w 0x7444868e811b82 0xd659f82e08037 0x6c10f86cf1219 0x1762b3890c8037) (w 0x177a032c5d11c8d 0x83a068cd4f0d2a 0x23fc00d89050c8e 0x17447a1814a8203))) (q (q (w 0x24342b2805d08a2 0x52e37c852c80bb 0x364c0028c9b0071 0xe42e485ec841f) (w 0x8b627d84850b3e 0x30cc00d8dc1041d 0x6c10f84fb045a 0x3704486800508f6)) (q (w 0x1843ef420f80ba 0x149422c845501b6 0x292c3f7884d0c62 0x1414190881b103e) (w 0x3fca030c4210bf6 0x12cc23f87890402 0x244436d85bf0b82 0x3cdc6b888f700b6)))) (q (q (q (w 0x10840308e2f0a86 0x242447f81fd0202 0x17ec282832111f6 0x24044868005120e) (w 0x241402e89031b82 0x7442cc820f0036 0x1d0c133873c8037 0x235202dc7170896)) (q (w 0x16a4840405d81c2 0x4062ea836080c3 0x7464c68e091355 0x4e454085230035) (w 0x260a018c05b0062 0xdc00d81fd9502 0x1cf40188011063a 0x149a018c06100b6))) (q (q (w 0x156428181031716 0x17c4262858b170e 0x3a42b285cd185e 0x19c463f837e8403) (w 0xb94740832309d2 0x6a018c03103a6 0x8065ef831d0402 0x31bc4ca89b7130e)) (q (w 0xc6030805b0062 0x144d282011311 0x393a100c03700b6 0x3acc1bb8ca31456) (w 0x83e2e6855b0d86 0x1d7c54289fb1301 0x83c0818bcd0ec2 0x3a4172801b0646))))) (q (q (q (q (w 0x1a7c58e8f84841f 0x1cb431e86411456 0x10ec10785231d26 0x26344db89c10bfe) (w 0xc411382010e7a 0xc6030805b05ca 0x292c296858b2169 0x8061f980e90f6e)) (q (w 0xe3c17681bf003d 0x8041568ca307ae 0x17341a8801b0546 0x1cf402d898d133a) (w 0x29fa00fc03100c2 0x7c34f81db075a 0x26741a8801b0546 0x16c4c6803100c2))) (q (q (w 0x5e408a813e803f 0xd9c65180a51c9e 0x173424583d7206e 0xd4400d873d0546) (w 0x26340188061133a 0x286441f411580b6 0x1ab44148685101a 0x13a485a86790b16)) (q (w 0x7340e78dcb096e 0x28ac1e782ed19a6 0x5940cd8115071e 0x27042fd86471cda) (w 0x148c4ea8201003e 0xab4172847519ba 0x3a439e85cd138e 0x26741a8801b07e6)))) (q (q (q (w 0x16c4c6803100c2 0xc745ef8138803f 0x45601b83510036 0x6447f812b1311) (w 0x2b52095c0051306 0x5b42b28103071e 0xb9400d827502d6 0xc74291416b8c06)) (q (w 0x454113816b02db 0x16c018801f0256 0x3a044c6401f80c2 0xc602d8037130a) (w 0x26345f580190261 0x184018898280c3 0x2dcc00d403180b6 0x191c326870d1382))) (q (q (w 0x231c4db8dc70d02 0x15742b0870708e6 0x1862d48e0b136a 0x456463800520a1) (w 0xde446a8e492141 0x171c22886e90e22 0xc432381150b3a 0xa8c475805b003e)) (q (w 0x4c674089b68257 0x4c4326812b0035 0x103c209412b8062 0x1bcc86086e911d6) (w 0x3a043388de50e1a 0x7c01880610256 0x3794538406180b6 0x167408a412b8e7a))))))) (q (q (q (q (q (q (w 0x6c0fb864b0b5a 0x2702095c12b16f6 0x26ac4db86470182 0xc4030812b02da) (w 0x7e44d1416b803e 0x4ac0b5801b0c9a 0x7c02d803100c2 0x260c54082268063)) (q (w 0x10442f44061806e 0x37a436086c30dd2 0x184140867114d2 0x146c00d803719ee) (w 0x390a030c01f00b6 0x4ae1d28a150f8a 0xa0c16687190f51 0x29041eb805d068a))) (q (q (w 0x108409589d51456 0x1cf44c689c11832 0xab402d810d02da 0x378c03082a30062) (w 0x30400f803719ee 0x3f7c45a40318a36 0x28ac724903700bb 0x7c6f28de30ba2)) (q (w 0xa8c191401f8062 0x3a04172801f03a6 0x20f44d9401f8062 0x129c38940319316) (w 0x164c00d40618b5a 0x7c4c982271502 0x2672095c05b1306 0x4ae00f812b0c2a)))) (q (q (q (w 0x2f0c0ba83a3027d 0x109209fcc6b0d3a 0x164c1788a690502 0x16a400f837300b6) (w 0x2fd421a412b8256 0x29e20b5c6c30b9a 0x189c003800d0ba2 0x1c4c361816b0cee)) (q (w 0x7c1b9805b09c6 0x30c46f2416b8e0e 0x5ae0b5801f0c2a 0x433a0b6c01f0b25) (w 0x156a0e9c0d70bb2 0x3d446384c519f6 0x157c03085f30d86 0x17442d883690bb2))) (q (q (w 0x18541b9817f11aa 0x3f7c00f855080c3 0x5b430a88b500c2 0x2841174061803e) (w 0x160a010c4810042 0xa6c01081b304a6 0xdcc38786c10dd6 0x31404c80fe8043)) (q (w 0x6dc67d869c8133 0xaec1a1809905c2 0x28ac1eb83d50536 0x16c401087050cfe) (w 0x122c2e684eb0be6 0x184095851f06e6 0x8602d801f0c2a 0xdcc0108de514d1))))) (q (q (q (q (w 0x1b4a010c01f0c2a 0x26630a84e30dd2 0x4a404f8103027d 0x379429688170ece) (w 0x16c42ce85e70bd6 0x74c1f980990b16 0x18401089b70b8a 0x18541b9898d00d2)) (q (w 0x5ac02d812b003e 0x1972010c16d0036 0x147c010873d024a 0x9c2010c01f0256) (w 0xdc0c188a905ae 0xe3c1cb84a280b7 0x256c2b9905880c3 0x2439e80090042))) (q (q (w 0x26669a82d28013 0x28650a87c520c1 0x60c2a4833b1169 0x27546b287bd15f2) (w 0x108446a8cb90142 0x3044e0810d0302 0x26aa050c5a91dda 0x26400480a11dda)) (q (w 0x10dc68c40a18042 0x3164d78d490bae 0x392412390810d69 0x60c19488ab20fa) (w 0x1edc6e48cd31b96 0x269c17284750996 0x1340cd85fb02ca 0x3a432382ad07e6)))) (q (q (q (w 0x14b454488cc809b 0x184026858b0b62 0x16c4c983f301d2 0x31bc39e800502aa) (w 0xab401080990142 0x16a443c40098012 0x12ac44c89a8809b 0xb544388de71422)) (q (w 0x2fac2b5804d063e 0x1362d482811356 0x126c0028a8102a9 0x84172804d0e7a) (w 0x136004801b0896 0x27ec50c875115d5 0x1b44bc405b873a 0x4f2030c01b00e6))) (q (q (w 0xc7c36840998c8e 0x2860f783c305ca 0x25d421b84e9058d 0x261207fc67116c6) (w 0x4f6026812b88c2 0x3fe0f780a101fe 0x9045508d7d12f9 0x28407f84e9058e)) (q (w 0x4f43388975086e 0x7bc01089510e2a 0x22aa050c0c5000a 0x243388183042e) (w 0x2544050801b0032 0x60446640098042 0xd1c4ba85b10033 0x14a477686cf0ade)))))) (q (q (q (q (q (w 0x24e401d89510312 0x4e44a840098012 0x31600489aa8143 0x6a07fc21b0035) (w 0x6b400d41398546 0x14bc6fd857e827b 0x26c7be413f97ca 0x9520aac17b02ee)) (q (w 0x28bc5094165853a 0xc040eb837c82d7 0x101a0b6c30d0572 0x1c7c32a41ad8ad2) (w 0x3b520e9c2b9030e 0xc3452441f78572 0x15d20fbc2b903ee 0xc040eb857f034e))) (q (q (w 0xef415c830d02da 0x1f41878c6c82db 0x398409f85410a5e 0xef415c886f0a02) (w 0x209c003416d82da 0x7e62eb8e531e86 0x5b201fc03f1309 0xef408c811303f2)) (q (w 0x32c20b6c18303ee 0xe1446a41f98bae 0x307410e41b18362 0x307c46442018456) (w 0x133c01e88d508a6 0x8040fc81b101ae 0x23342eb88d10b16 0x46408987e7001e)))) (q (q (q (w 0x40c0b685b9023a 0x3e7fe818103ee 0x20c1d7816302ad 0x55e02283cc807b) (w 0x58e04e80830cf5 0x58c86486d50409 0x27408c81d704ca 0x58e15c83b90602)) (q (w 0x195201ec0f50079 0x62436682391bb2 0x120c24483eb000a 0xf4864848f07d2) (w 0x47415c84c906fa 0x3c0b181130232 0x2fac40c802e801f 0x22b40c786d5114e))) (q (q (w 0x22bc07a83df070a 0x44c00288ab10de 0x60c45a811d0232 0x3e15c8103001e) (w 0x141470d86d5114d 0x22b40c7811f1156 0x135c454886f06de 0x3d407c80ef06fa)) (q (w 0x22bc1ed908501ae 0x22d4002825f06f6 0xf3201ec00f0306 0x204420c85a50116) (w 0x140404d823f210a 0xc642c78978823f 0xc6c1dc908506fa 0x3c01e86d1023e))))) (q (q (q (q (w 0xdec5f58c98801f 0xf6007811920b2 0x90c04280231909 0x74c38f90850b12) (w 0x58e1e182b9030e 0xae418283db03d5 0x58e002816282db 0x434a0d8cbeb057d)) (q (w 0x624002816d02c6 0x6042dc8bdf0362 0x3e007803d20b2 0x416201ec4770b85) (w 0x34a0b1c00f061e 0x5560aa88110626 0xdf4069815712f1 0x5542d2808b1b7e))) (q (q (w 0xae41848c6b04e6 0x9cc0ae41558a02 0xa7c11f8d4d02ce 0xee4842837d0112) (w 0x43240aa41578a02 0x1692069c15701a6 0x1ecc04e867b0116 0x19a0aac50106fa)) (q (w 0x31ac04f90c91be2 0x14042d782730b4a 0x4cc077815a82cf 0x5540b380d302b7) (w 0x3c18788b502ae 0x296a007c18302c6 0xbcc3df8895207a 0x55635086a681a7)))) (q (q (q (w 0x25e20abc7eb16b5 0x15ac46341639dda 0x3b2c2418489091e 0x59e41983e907ca) (w 0x123c11c8e81118d 0x59c24484831066 0x5b65bd801a82cf 0xc820c4c5e11d09)) (q (w 0x120442341b197ba 0x7de2b486e683a7 0x5ba0fcc5af097d 0x3f9c190416f89f2) (w 0x45e28c81168403 0x2a4a102c6571f7d 0x1964430420f8d12 0x86e5648320842f))) (q (q (w 0x7ea10ec0dd051d 0x37412d41fb86a6 0x8b61d98c14843f 0xc8211cc6db1a21) (w 0x14042fa4241899a 0x94e38582c6848f 0x3b22057c0e9015d 0x17ec82d80990dee)) (q (w 0x1fbc606801b002a 0x180c018881f109a 0x27ac8388a3b0896 0x191c2828f371036) (w 0x6a00ac3f30642 0xa5c00d4031852a 0x96e14c801a84ab 0x6a0d3c1a70035))))))))) (q (q (q (q (q (q (q (q (w 0xc5400d42658512 0x9d618e801a84e3 0x6a140c3110035 0xa9400d4289862e) (w 0xa36146801a851f 0x6a03cc0790035 0x1b400d407380e6 0x1c6038801a80db)) (q (w 0x6a0d5c1ab0035 0x75c00d4295861a 0x7660ec801a83af 0x6a0edc1db0035) (w 0x77c00d41e183c2 0x6a60d4801a83bf 0x6a0d7c1af0035 0x82400d407780ee))) (q (q (w 0x836106801a8413 0x6a0eec1dd0035 0x84c00d401d803a 0x846108801a8427) (w 0x6a10cc2190035 0x7bc0f4401b842a 0x7ae0f781ea83d3 0x6e20ddc1ef0375)) (q (w 0x7bc19241b983de 0x1ee0f7807a842b 0xc9a03ec1ef00f9 0x7bc191429783de) (w 0x7be0f7831e8533 0x6e214dc13d0c3d 0x93630d861f049a 0x3eda136c26d03d1)))) (q (q (q (w 0x3a41f980990296 0xc1a0a5c9eb1496 0xf62150c1df0502 0x20d2151c1390502) (w 0xe5c437880908a6 0x213c14181830842 0x20dc002885501d2 0x58c41683530696)) (q (w 0x9c4368416782ce 0x20bc0b3883904e3 0x914123416782da 0x13ec2b78467048b) (w 0x99c417818310de 0x93440383511012 0x20b44bc800502ce 0xfac1f2834b02c6))) (q (q (w 0x119c122807a82c7 0x13ec2b7801d08e2 0x140b183e50daa 0x59e61b8e4480f7) (w 0x58c54085291071 0x215429e807b1012 0x43400a4245800a 0x14a44038839048f)) (q (w 0x1ec40482450536 0x21540b183eb07ca 0x1b4203dc53d000a 0x9360b18245803a) (w 0x9345408ac51011 0x1ec416800510aa 0x20e40b1852880f7 0x20da03dc97900f6))))) (q (q (q (q (w 0x1ee4bc807b1d02 0x632126c1930d59 0xa3c642402d805a 0x6a152c083031b) (w 0x1ea163c25b0352 0x96012820d1bea 0x21412a80730171 0x8360ee807a810b)) (q (w 0xb4e5c785970e71 0x338c2ad845f0aa9 0x102467d86230806 0x144de42d58c46) (w 0x1a1c51642d7938e 0x96c146822e85e3 0x2c003807a861b 0x38b42288007801a))) (q (q (w 0x2e2b28b6f1862 0x188a006c56511b5 0x2f8a188c6730816 0x4e435843158a22) (w 0xc7624281d2862f 0xc5a18fc28f0d61 0x25218bc4f50ce6 0xae01581b9097a)) (q (w 0x5440a68f812189 0x18847ac8029012a 0x3f7a014c3a10056 0x13d425a80290126) (w 0xc5c5408943116a 0x26ac4e08569131a 0x15ac2d3840b062a 0xe2c0f540298ce6)))) (q (q (q (w 0x181c1eb86650612 0x1b247ac82a70782 0xf02015c03b0c42 0x2341d0802b0372) (w 0x13dc04384b50116 0x2a044a186730052 0x102c18a89ab062e 0x27042b4898d0b4e)) (q (w 0x22c82c40298ad6 0x256c2d3840b096a 0x19cc27b856b0052 0x15ac014895b196e) (w 0x3dc8644029863a 0x23633e85388057 0x1ea011c02300f9 0x2eb203bc07700e2))) (q (q (w 0x2b0a049c5ff035e 0xb0410640958806 0x1ea0a6ca49148a 0x5ec09981351816) (w 0x12543d0415182ee 0xabe1a682ae841b 0x9fc6ab83911f69 0x22403680b084ff)) (q (w 0x2eec408807b04aa 0xe643448caa8163 0xc765b582d0862b 0x39bc1588ceb07fd) (w 0x149c335858d0dee 0x2a7c4208a9710da 0xfec3d487af0f62 0x65c54882d107f2)))))) (q (q (q (q (q (w 0xc8428285fb0c92 0x10a45c88ff08563 0x66c30843238216 0xd6c3358bf30cd6) (w 0xc960ed8a728337 0xc9e2d6859d000d 0x186c5b488eb11d1 0x37a419b86c1061a)) (q (w 0x24da194c67114d2 0xcde4a780210076 0x3afa019c0330371 0x39aa0dcc5cf18fa) (w 0xcee3478d1d1632 0xd0e4e18a811289 0x17ca1a3c4e91d79 0x1a1a5c59b0b92))) (q (q (w 0x34745e9836189d2 0xd9e3478b850272 0xf5c356838b0d41 0x28dc618800686d3) (w 0x337a1b7c55d0a1e 0x14c7074371883e 0x14e4ec86bd0a16 0xdce51b85d5000d)) (q (w 0x17fc19243779ada 0xc2407b809086f3 0x1b0436486c702c6 0x9e413b80a50146) (w 0x2eec72a869303c6 0xde472a40918752 0x174c00340a38272 0x7dc27d834b0bea)))) (q (q (q (w 0x12bc00340a58ad2 0x158c11483890bee 0x35b41b985f481ef 0xd7c0d3836c82c7) (w 0x1df442d41e3852a 0x3c410341a38346 0x34646a4832683ef 0x68e0d184988453)) (q (w 0x394c13bc827000d 0xd2e04f800684f3 0x4f405e8347000d 0x1b7c159875c868f) (w 0x1e8c3b5875b025a 0x145c161412d850a 0x173c114435f8dda 0xdce33a8cd48453))) (q (q (w 0xde6157820503f5 0x3f4c237859f05d1 0xba62b184fd00f2 0x18741f686c90069) (w 0x34400340358c46 0x391c2b185af0b3e 0x90c10840d18b9e 0x6bc351421185fe)) (q (w 0xb6e15d82da8487 0x2e604482550171 0x784036811b2061 0xc3458a42558882) (w 0x175c5de8a3d1b0a 0x7aa17fcb850d1e 0x321c170426f84de 0xc4c1f3437b81ea))))) (q (q (q (q (w 0xe1615d8ac086ff 0x9b2025c04b04dd 0x1bea136ced111be 0x19d4711426f840a) (w 0x2e144b180068713 0xec473043a18d1e 0xe9608d843c8747 0x6a1d6c5a1000d)) (q (w 0xd2c05b43af827a 0xd2e14780b79262 0x24c405b84ed000d 0xfb473a43b3851e) (w 0x5942568622879b 0x1f1a1edc6750352 0x13b404f823f0bc2 0xd2c45a43df823a))) (q (q (w 0x1ea1a5cd791ad2 0x176c00343e59776 0x2da4019861a87cf 0xce3388de90d82) (w 0x6a1f4c43308a1 0x36fc0aa43eb835e 0x55627c808b0ce6 0x53a0d1c3f50345)) (q (w 0x22343a58e7b0a42 0x13d42a643f9912a 0x3600683e9000e 0x13d42748445118d) (w 0x157406186251f72 0x36ca061ce81133a 0x30c4e085d11c76 0x26742ae85110b16)))) (q (q (q (w 0x42d400340c39d02 0x22d21f4c5d11e86 0x6a1ffc1830f92 0xffa00dc1af18aa) (w 0x6d403e41af9d02 0x22433a809b190a 0x140459e823f053e 0x26dc06688b51286)) (q (w 0x1944c683510306 0x30c4e3858b0ba2 0x6d674081af13a6 0x2e4042806d00f5) (w 0x45e1ef8b3d022e 0xe5c2fd83f90985 0x1b6c2c8858d019a 0x17442808116847f))) (q (q (w 0x45c11f8942822f 0x25dc4e3853d1382 0x6d42c58065196e 0x3a0406181af13a6) (w 0x1c8425d860a822f 0x3e7c3f5888d08ae 0xfcc83d423f86a6 0x1aac342823f07da)) (q (w 0x349c0ae838f04a2 0x1ec20d82c10266 0x2246cb802500ae 0x2cf40ef80b9010a) (w 0x17444bb89c7023a 0xa3c28080a9131a 0x19465b811704aa 0x30c0d789d30b16))))))) (q (q (q (q (q (q (w 0x130a012c1b51d02 0x3341cb8fb7111a 0x1944c680251286 0x25dc4e3858b0a7a) (w 0x30c2c8858d06a6 0x9674081af13a6 0x30e1d38f43000d 0x173c2c580cd86be)) (q (w 0x4164740802513aa 0x392445a40259d02 0xad20d7c183022f 0x13ec27a8007170a) (w 0x1b5a0dace9f13fe 0xd6c35b41df84ea 0xf5c3d58a2a847f 0x28d212ace6703e2))) (q (q (w 0x250a0b7c05702de 0x156a01dc0210076 0x145c09b8175069e 0x16541b7899c856b) (w 0x256c01d89d311aa 0x2f2400d42c1804a 0x5c40bc86c119f6 0x2c9c09b82c3056a)) (q (w 0x3d0c46385170272 0x5e61408b048037 0x3541d3c3db1455 0x6e1b7801b0146) (w 0xfcc323814b17e1 0x29c7cc8cfa8147 0x28c4e08e8b03e2 0x2c9c09b801b136e)))) (q (q (q (w 0x28d44ce88c70a2e 0x39241b784db09d2 0x162c1608f430be6 0x256c09c803b13a6) (w 0x6e2e8844b004a 0x256c00d8e4b0581 0x162c032401b804a 0x4dc50382988147)) (q (w 0x13a446380a79cce 0xb042c58f430be6 0x256c051898d0036 0x3200dc5d1004a) (w 0x362c5801b0aca 0x38da00dc1dd0609 0xd6c3cc40259572 0xea414c40a3869a))) (q (q (w 0xc2206acd9b1ade 0xd3c4f286cb0096 0xec1b786508097 0x28a0a5c2ad12b6) (w 0x334c16483fd0e6a 0x1efc3b3874b00b6 0xfcc2968817101a 0x1b6c0748741055a)) (q (w 0x28c1d389b68147 0x1d041a28977138e 0xe3c4ce80e9131a 0x28c72589d48147) (w 0x3a43a0834507ae 0x340a5836f133a 0x256c09c803b13a6 0x250c1408faa8147))))) (q (q (q (q (w 0x28e4ad81390146 0x28c27d80f71c45 0x1ac2051c95b0272 0x199c07bc501054e) (w 0x1b6c0bf8dcf116a 0x2bf473389d511aa 0xa64156836f133a 0x256c01d89d31286)) (q (w 0x92405e414b8146 0xcd42c0822f000e 0x17cc63581770716 0xa9c2e883a901aa) (w 0x5fc08188b50a02 0xd742348761179a 0xec4e9800d0282 0x26dc074814b12b6))) (q (q (w 0x26341b7899d06a2 0x317c02540d58146 0x29c7a1817b118e 0x52c2e883a9023a) (w 0xdbc4ce8351136e 0x35446a80a3131a 0x2672025c74312b6 0x416402540a3966e)) (q (w 0x3561ff804a814f 0x250c0a781231c49 0x221c3df874b088e 0x16ac0da89d51606) (w 0x12c1a9800d0aba 0x29c06a89d30146 0xf52006c04b001a 0xc659380311456)))) (q (q (q (w 0x3fa025cae50a59 0x265a053c2130552 0x24ea06ac9b106a2 0x3a04006411d86a2) (w 0x47608e8936801b 0x26ea0a5c155000d 0x53e4c889a106a2 0x17ba0aac5bd0665)) (q (w 0xa461f417b8b4a 0x1d7c35e865e836b 0x27d441589e28553 0x3a1c42787a9084e) (w 0x256a160c32106a6 0x4041b443098076 0x28d41c7858b0a02 0x1fc14180250cce))) (q (q (w 0x2354070835d008e 0xab44e989d50db6 0x27044c68a810272 0x38da012c00d1356) (w 0x1d7c54283951622 0xbd219ac1290ec2 0x372a1a7c48109d2 0x17ec32387bf0336)) (q (w 0x5ac4db88230736 0xbd42de831703a2 0xab44e389770be6 0x263454086db1642) (w 0x364072800d1356 0x18140168b6481cb 0x13d42d288c703e6 0xcd406b80e5005b)))))) (q (q (q (q (q (w 0x2a0409c8421146a 0xd3c00689ab131a 0x5bc19a416b8b56 0x5ac28082f501ca) (w 0x2a0409c80250b56 0x344d589c10842 0x964ea89d3131a 0x1a403f82a90251)) (q (w 0x42841538fab0502 0x344c689ab01c2 0x116c26f8c1281cb 0x1fbc157823f1f7a) (w 0x1d8c54289f517ae 0x108409487610ebe 0x2dfa0b5c64b00d2 0xa44db88150bf6))) (q (q (w 0x17cc17a85f70b7a 0x192c46a85ab0842 0xb40cdc98d1382 0x35c14883d706ea) (w 0x26ac4bb88b502d6 0x274c4e0800d131a 0xb646a85ab069e 0x14046b783750335)) (q (w 0x23540bc802d054e 0x944a183a901ca 0x270418489d312b6 0x964ea800d1356) (w 0x28d40b785a51c91 0x42846e887e6805b 0x300c34b8e6081cb 0x4e407288d519de)))) (q (q (q (w 0x263400689ab1502 0x3a62072c3b118a6 0x231c6298dd109ea 0x314c0728943057a) (w 0x964ad89c1004a 0x28d433385010d61 0x11e156807f008e 0x16c15781211fc5)) (q (w 0x1d843af8a8513fa 0xcd400981290846 0x11c46a85ab005a 0x344c689ab138e) (w 0x4e436d8943055a 0x26ac06089d30c4a 0x399c46a4013801a 0x2634034829900fe))) (q (q (w 0x952016c943055a 0x231a023c1390126 0xd3c7a18e4903e6 0x64c0b0405b8b56) (w 0x74c27a81f10d62 0x11c02d85a50b96 0x38446a8e670b56 0x344d580c101ae)) (q (w 0x4c4ea40478272 0x274c016804706ce 0x4e00689ab0182 0x380431e8dd11925) (w 0x26dc20d85ff149a 0x63c0cb85470b7a 0x184c6ea86bd141e 0x344d580c113a6))))) (q (q (q (q (w 0x1d7c4fa8761150a 0xd3c015822c805b 0x16ac1538d910522 0x4a2015c00d0122) (w 0xac46a80e1005a 0x4c1d482a300d2 0x4e4c6895b004a 0x3e0c4f881391621)) (q (w 0x20843de87b10196 0x256c4e389771286 0x9600689ab01d2 0x27d4293909513c5) (w 0x2f343b0875f1496 0x141401283a90546 0x26ac009899d01d2 0x4e006898d12b6))) (q (q (w 0x364409a81730459 0x1a82012c3a9054e 0x35bc1c58bd30fce 0x374472485a5054e) (w 0x23540bf88b518d6 0x3d0c345402d8076 0x2a7c1788052808f 0x211441d874b13ea)) (q (w 0x65c64486670c22 0x35b401489b70bf6 0x16944ea849309ea 0xd3c02385bd0bae) (w 0x1084325802d0b56 0x26ac4e389771382 0x4282016c00d131a 0x10743fe405398d6)))) (q (q (q (w 0xfdc6b3878708ba 0x1e3c3f783e103aa 0x65c3268dd50f5e 0x16942498029136e) (w 0x42840548e491992 0xac46a80531ba2 0xa8c034802d0c4a 0x26344bb803b13a6)) (q (w 0xea4083810b0206 0x26ac009810d1286 0x18d2015c95b001a 0x1aec424874b0386) (w 0x6c461e8469102e 0x1414074835d0b2a 0xa2c2fb402d8642 0xb446a8273008e))) (q (q (w 0x108456a82a30c96 0x26344e389771382 0x250c1d4810b0206 0x256c4d58013021a) (w 0x340158571133a 0x5fc07b88b4808f 0xc842828d5f0cce 0x14e00689ab133a)) (q (w 0x14c46a80251ca9 0xd444db85ff1ab2 0xac4ce80470542 0x40c08689430752) (w 0x344d5898d0026 0x15a40b1401392b6 0x27d4714402b89f6 0x27c413987a91db6)))))))) (q (q (q (q (q (q (w 0xf5c72a834518c6 0x18ec46a8139021a 0x26ac015899d055a 0x11e01d89d3001a) (w 0x27542fd8e390f6d 0xe3c1d880af1f06 0xac4ce8505008e 0x250c4d589c712ee)) (q (w 0x11e01d89d3001a 0x399c542861311a9 0x11c5d482990f6e 0x256c4e0803b13a6) (w 0x250c08682ad0026 0x28aa023c00d1356 0x1a4c4638e55067a 0xa6409c86af03ea))) (q (q (w 0x18ec46a8e331cce 0x274c27d802b133a 0x250c15680470182 0x4c4ad800d1356) (w 0x15a46f08dd0808f 0xa9c850405391ba 0x274c6af86671c46 0x344d585050076)) (q (w 0x26dc1c68d7a80b7 0xf5c72a83450562 0x344d589c712ee 0x3e6430687608123) (w 0x9408190c90252 0xf4445a813500c6 0x38cc04882a71b22 0x13ec02d88d5160a)))) (q (q (q (w 0x141407483a90546 0x344d58053133a 0x24e5188e548123 0xbf47cc81490af9) (w 0x941e881352192 0x235458280931b22 0x267404889c100b6 0x11c1d484fb00a6)) (q (w 0xeca009c95b0026 0x16f40d7402580c2 0x4c006873d0b52 0x4164009404793a6) (w 0x16944f688c680a7 0xd3c14688eb00b7 0x1cf42d480531972 0x26da048c00d13a6))) (q (q (w 0x35b47b980290af2 0xd3c1dc805b0cee 0x250c0298cb90b52 0x11c04882971502) (w 0x30439e85a91382 0x4c1e189ab13a6 0x30a023c00d131a 0xce202dc5ab10ee)) (q (w 0x181405686f1049e 0x3d0c13c409196ca 0x432485b4093877a 0x4b2054c0b917ca) (w 0x2a144fe80d90242 0x5f43db828304ba 0x4346b283971b46 0x2be36d8353055a))))) (q (q (q (q (w 0x26745dd80910049 0x4c1e180d701d2 0x8ec11c879e8183 0x28643ea82af18c2) (w 0x1d94542873f03f6 0x4a418e87610ebe 0x15c42f740c386a6 0x18404f80b121be)) (q (w 0x204405c8bb3010a 0x3040618103010b 0x16fc2e080af1286 0x344d589c712ee) (w 0x5042de80470dea 0x22d4147850100a6 0x15c2058c0130306 0x140475b80c19612))) (q (q (w 0x250c15280a881b3 0x16fc05880af00ae 0x22d428080d913aa 0x344d589c70306) (w 0x5042de80470026 0x3042fa40a980a6 0x30654080c88163 0x1b6c58185570df9)) (q (w 0x183c23c88108193 0x21c03e40e18786 0x2dc04f809b118e 0x38414f8bb31ef2) (w 0x3a44ce85ab0122 0x16f437a83c301ae 0x14c0c188b50a02 0x11c05480c11286)))) (q (q (q (w 0x344d58013131a 0x4dc68d88c6810f 0x1f47bc8159004e 0x27c64282730046) (w 0x8e14f8bb30112 0x30c0818811023e 0x14040608943010e 0x17040298183116a)) (q (w 0x344d589c712ee 0x263403485bd008e 0x4c1e180a9052e 0x24606c8cb6810f) (w 0x3404389d500a6 0xa92043c5bd0026 0x2a608990c900c2 0x3edc168823b0345))) (q (q (w 0x2a144fe81fb154a 0x85c6da40b786a6 0x223411c89d90982 0x2da060c7d11036) (w 0x14142c680c101ae 0x2eec0ac899d0146 0x24c405a806102d2 0x169413984930116)) (q (w 0xa3c05480850baa 0x250c0c188b50a02 0x26ac4bb86db1416 0x11c1a9800d131a) (w 0x21602980870026 0x2754048c5d70121 0x14c009800d010a 0x98c0cb8378810b)))))) (q (q (q (q (w 0x286411f82d1093e 0x1d7c542873f03f6 0x8a051c3530ec2 0x10140f540238a02) (w 0x204407683070b4a 0x140408f8023210a 0x30e0518128816b 0x3a40ac85ab1339)) (q (w 0x8bc09a80c301ae 0x432401180831b7e 0x140405a81030232 0x250c0298183116a) (w 0x11c00689ab1416 0xf0c0428297010e 0x3404840238026 0x14c01189d50026))) (q (q (w 0x20e2e588108047 0x14c1d980b90152 0x344d58a0b1286 0x15c0438013008e) (w 0x28d4280898d00d2 0x1f1405840478046 0x11c4ea80531262 0x28d40348501051e)) (q (w 0x344c6802300ae 0x11e027873c8047 0x13e4e981550e79 0x13c2f9858b166d) (w 0x267427d8013001a 0x8c2de80530666 0x11c67085a4809f 0x1cf42db8c22808f)))) (q (q (q (w 0x14c011800d13a6 0xd2c05c8082810b 0x35a405488b509f6 0x6b41f24083916a) (w 0x9f43a58880810f 0x2de42c389b7112a 0xe3c128824918ce 0x39d40bb815d0596)) (q (w 0x31b46a684650266 0x17bc044829f11a6 0xd4c4e389771022 0x162c0518ff109f6) (w 0x47c043899d166e 0x22d41e18083052e 0x26ac50589430306 0x8c029804f001a))) (w 0x2a6042801313aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1769950938648330244),(2,2040039),(3,14631420108),(4,139104932773974),(5,16711925975),(6,1761333),(7,12281454644),(8,1121513967912951894),(9,16643522613),(10,3800484190580992712726),(11,136903425425480),(12,117658213859393),(13,6789226075723526103080),(14,136901613223976),(15,139101173375029),(16,16980123703),(17,16644636725),(18,9150566931600166232104),(20,125908645748941),(21,1745097),(22,144297005627726728850032801125157212233734),(23,75264044950195159594098772),(24,869298094524833832),(25,9335083946569523175465),(26,841870561786871402707760619572),(27,16979255381),(28,628949710770138114669680361673),(29,16980574401),(30,1576312102153994317),(31,7896107239004271452201),(32,12483698833),(35,1139547059529621705),(37,257519336601517054287587475464),(38,1139536064412196919),(39,16643776565),(40,262474119147017105703138943029),(41,16644276277),(42,17614096576441723353670966711050321941),(45,140202632454301),(46,16644276368),(47,1261054627659563013),(48,1116972981668618280),(50,14765711561),(51,936850986806395013),(53,106115221553213),(54,79723788034088),(56,110510113611816),(57,79723788017704),(59,110510717607976),(60,110510650499112),(61,9798992004),(62,900795251014271017),(63,4611924736697375571976),(65,9150490384700889432080),(66,16644014133),(67,959377233830715526),(70,66498779274586697919266868),(72,9408956487960626438209),(73,140202632208541),(74,1031443075682607240),(76,13134568225872584286281),(80,136903559659584),(81,695760690085265871499650474004),(82,17114505417),(83,69520023849412203543560232),(84,9372063004207897550868),(86,986405429000249492),(87,172884213733429152240591757023431650148368),(89,15369674953),(91,8458074326607941685391959502684180),(93,77078282130749906077515828),(94,125907840139428),(95,1270064574820999191),(96,4638727885507859653676426799706680353039589436),(98,16980295766),(99,262463237633895815541051154436),(100,63140905975320217401431811583942033436),(101,32039744336102602784022569),(102,1148539965535871133),(103,16711688244),(104,140202162593949),(105,5050817681593065409984343033823254),(106,69521647297957990096085033),(110,106115556941876),(117,68725181423645),(118,1040432681274671254),(119,86321663205428),(120,125907236134964),(121,117107988783156),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,9408956496197231910951),(127,828759099466383400),(128,14765645969),(135,462804790350093481308189430285437289799686),(136,959370085729984564),(138,119860593524838),(139,136354341814288),(142,68916593957216383788294185),(143,74960190042171187485876359),(146,136902151184436),(149,136903559659592),(152,15302582372),(156,12953460776),(157,8117553784117240504468),(158,125905154768936),(159,9408776312635759067188),(164,127007486189734),(165,76775276079247034248568977),(166,9408668240538688847912),(167,76775202215699644770852905),(168,8191210147224778621060),(171,15348154987921621418025),(173,990895282651815988),(175,1126006022265348148),(178,8707732500884695056524),(179,30575956024748320884496703448368357399),(182,16711688232),(184,9371981943265782390969),(189,1117013668364157132),(195,846777896961876020),(196,118761685901447),(197,1139536614034833596),(198,79723989368872),(200,89464532510094128935411720),(201,138554371768461),(202,842263300809064500),(206,11437445230550092996630),(207,2150190459327278751542655389589525),(208,10773348927599370633253),(210,767554863178799545422083964932),(211,95118829191208),(212,125905692565544),(213,90718635196456),(216,186922815889437),(217,125905692565556),(218,125908377247892),(219,125905155432500),(220,77077507475602247387824328),(221,1026915284114505769),(222,140203236384958),(235,100617059360808),(236,96218475716648),(237,127005338427432),(238,100616522227752),(239,136903694753832),(240,127004801294376),(241,1139511322648936488),(242,16913473660),(243,15089999660526313381934),(244,819750800901324841),(247,864792845494951977),(251,1148543813490868276),(252,999917878290653329),(253,15385147566805177770004),(254,64080447601123426092638249),(256,1878068120661958733),(257,16644767901),(258,4021840609816753848364),(259,17114521772),(260,101716033871912),(261,9150657026126594252839),(262,32039854998555396250550288),(263,38387896246749454301323311),(264,472950223541218124266982146088),(265,828759099600830504),(266,1116998273120780329),(267,33551455035463848864268334),(268,828759099600601128),(269,38386604889082705694171191),(270,8154397735417671721012),(271,7674764375102713897012),(272,118211795460148),(273,1806001728584532012),(275,14227914836),(276,17114833111),(279,12483674284),(282,136353871896733),(283,114859759342613973703311405),(284,115464222261430136812830767),(286,1639370194458083389),(287,11363757328498583478292),(288,3210116314929654210589),(289,1040457421493936168),(290,16710533160),(291,3800484190580992712759),(294,9298230995219213844621),(297,9335047911177784369204),(299,136902620020800),(300,995408780232728640),(301,11879686184),(303,1121500773102043188),(306,106114751782952),(307,16711688264),(308,116558702706772),(310,9408879935012694573097),(311,7707625171273383367602563061235756),(312,16711606312),(313,136354274590877),(314,136902151184424),(315,140201558638782),(316,17114431678),(319,1000349247404609903721594560550),(321,3210012724991399206932),(323,32038895664264827462058000),(324,106115287646248),(326,11879702568),(327,11879456808),(330,101717106917416),(331,1116998273119723561),(333,1031448572635545640),(338,707144865218076712),(344,17614360282429496646496306924706144276),(346,69521425968616433903706262),(347,12013690932),(348,12282388532),(349,12550823988),(350,17114554551),(351,1139528367697264668),(352,1405091244346639813847638549510420217811345430),(353,137453652033693),(354,31133049971391631775309844),(355,1031419433564831784),(356,1261048031529304071),(357,75566055071188231870718099),(359,140202430668945),(361,122416283436329225825599492),(362,74962108710752326002483364),(363,876646),(364,626468994951359377009343496244),(365,846779546632224820),(366,117111747322004),(367,828760198978109492),(368,846774597487591476),(369,846777896022474804),(371,1148535016928125085),(372,8191322753158381445160),(379,9408839363030676545588),(380,221504915304395716508399673071129500783989385578487826),(381,2576175536713327825010979882065961),(383,17114652712),(385,15938549880221713530900),(388,16980574272),(389,106115288719412),(390,12483698728),(391,136901614297140),(392,125908377247908),(393,103915459944500),(394,14093884498193162969135),(396,828757449729155124),(397,855785096552300596),(399,129756331909160),(400,8322211925),(401,3800421137434477232135),(402,127008761045032),(403,16980353230),(404,9335083946572208734248),(405,106115557072948),(406,846763051474583604),(407,126941712344346214680379418),(408,103916399468596),(411,139102448681024),(413,140204578758864),(415,1148524020133707828),(416,124258908332187),(417,76170812957718852141654057),(419,9408870921765118181416),(421,9150566955790159380496),(423,16644800719),(426,6288240255593688089911211581579286),(428,126034243351505880654094372),(431,140202431144093),(432,14631444684),(433,12953518132),(434,120953460482064),(437,16711909577),(438,846777897297674292),(439,1761493),(440,886396504000112932569573941289),(441,69218825511269059859349636),(443,14967046357),(445,8117414167029220417588),(446,103915527053364),(447,8449410521610939695156),(449,139102986289204),(450,1017933926738911284),(451,68916151118271621449981980),(452,125907571703981),(456,14905446628856175190060),(458,15237402456538739040278),(463,1148554259187024084),(464,140203236565198),(465,17114710209),(466,999917328870793351),(470,1139532216055480524),(471,8449401510561984184360),(473,981871040161447976),(474,140200551833772),(475,17114325164),(479,139100905914420),(480,12953509940),(482,140204511707343),(483,106115557081140),(486,8117504253866248740933),(489,631407757716949871962086228020),(497,1022420481855488052),(499,122609976590540),(500,120960910549149),(501,8449401510561984847912),(504,1117010918040322100),(512,118208037281844),(518,8458230325791942949723785084305460),(520,1031444175731146949),(521,954875284611965060),(522,1026932878649892996),(523,140204712501300),(533,12027736546106405347334),(534,12027736550504854511622),(536,7859236316688510255249),(545,564567156693471051244406808628),(548,1035945575865442438),(551,1121517265708711990),(554,886464203882927368394676707396),(560,2040009),(561,127001042673703),(570,1491011),(574,93394131737687874129592340),(575,15053020595190753755202),(582,31133049971391630768676886),(587,1711436586065436741),(589,8412679184485817327657),(590,14362132566),(592,1148539963455021108),(594,1148539963723669556),(598,116561655931021),(601,37783433323421443952320585),(609,7748194943147759566609713067475006),(611,314473646274736963220765335593),(612,7859141735599918260276),(616,140200686059572),(617,1148536114828992564),(620,8117436673482283974708),(627,8781650092015966797969),(633,936862533557657745),(643,8449437545957482864692),(660,16711606324),(661,14362001472),(671,1720506464261365885),(674,2576128491667288976621953020477446),(679,21104029996757999467943174895263260718),(680,139103590129716),(701,77075810226458299862515735),(702,121509860581509),(703,1148513574035103796),(707,314465182133603519358027825172),(722,16644825292),(753,1031448572971753524),(754,76472970778817537779441717),(766,1031441425005322292),(768,15436906723),(772,990910679572701236),(778,136903627644980),(779,1513254010252525633),(790,959370087072161844),(792,12544240881519320178708),(796,309517654545131344502293340220),(797,4612077878327770497053),(802,1148524020133584948),(817,125909249400884),(822,1639370194458083372),(823,1130504672546816052),(833,127008962355252),(845,1261038134985129991),(848,1144045712428351662),(850,584376917663376681140766351505),(863,767575114309623100191906381828),(874,16711753912),(881,15385156547615750807578),(882,257522056942897136030431387656),(897,257517825333530544712203034632),(920,2064508),(921,129659803073003585993244677),(922,1787965337157812228),(923,127008962617540),(924,1823994134176776196),(925,1842008532686258180),(926,139104865665236),(928,4612100396326377136148),(929,1761481),(932,126033542186047456325828627),(933,3547445),(934,106115489980583),(939,3318029),(946,3514649),(947,3547417),(948,3186971),(953,3350811),(955,14295826504),(958,3252517),(960,3350821),(967,3481897),(969,3547433),(970,14352044320389790793794),(971,14499618272979467206722),(972,1783483730447679532),(974,1819512527466643500),(976,32039854998555396720312336),(979,14942340130748496445506),(986,16711688375),(988,3137847),(991,3547447),(1003,3547457),(1004,25692699239116721896062996),(1006,3252551),(1007,119688268305299409180672066),(1008,3468402264857574301716),(1009,14462706768234515324934),(1010,3252585),(1011,17114562705),(1014,3449161),(1015,3481929),(1020,14610298737421724516418),(1023,3318111),(1024,12101532530700077006869),(1031,262474421489161483201370275844),(1038,3449175),(1040,1062184593451192378466970550292),(1042,139103052660764),(1044,841831266642862133021270769670),(1061,3449191),(1062,3481959),(1063,3210116313280722427957),(1085,1139527817203187846),(1092,3137845),(1093,51177427936563469212387987541813526534),(1113,17114808503),(1123,136354073264332),(1143,14430052487),(1176,923334691171475592),(1177,38388006882169101574660118),(1184,954875284611965077),(1209,9371972920119111884869),(1260,12618036868861838114889),(1263,16644571292),(1264,1720444885033271358),(1265,1540282755446382614),(1267,1878069770868924493),(1268,3800421137435417001991),(1269,3416421),(1273,38387232159456451411697686),(1274,3383639),(1276,255044061059611549399232200712),(1277,3383607),(1278,3416445),(1285,4686035996358532931639),(1290,140204712829133),(1291,1531274456680013844),(1292,3383679),(1301,12953575596),(1306,136352864796681),(1308,153941627289608),(1309,31133049971391631775154196),(1313,38386604889075008240279605),(1316,1148519072331612310),(1317,3416405),(1319,631425591512791665171691634845),(1320,3449173),(1324,999917878962102407),(1325,14093884498192558989367),(1329,954875284611965063),(1333,262470492037476332793191841836),(1339,17114833053),(1341,140202632290488),(1344,463918595274367017),(1349,32039670540121858879045636),(1355,3514709),(1357,127008962617545),(1359,3383655),(1360,139104194699472),(1366,1135037963283595461),(1370,1715904446934171668),(1371,3121509),(1373,11437553318590417354790),(1378,16711852233),(1381,1724930340168548422),(1384,38387896201690914952200230),(1391,1139528367697477686),(1393,38388006841633956350369812),(1395,139102919516317),(1398,262474119257666047147497807878),(1400,14899355741),(1403,3121495),(1404,3514711),(1405,3210116313280856645670),(1407,1531278304836354068),(1411,109961632350273),(1414,125909249663172),(1421,1135037963283595468),(1427,106115221553309),(1431,9408879935014238273736),(1433,999903583431532694),(1435,563000536660975669),(1436,8412616117598292582454),(1441,21103644603738430964414112925221240876),(1442,32038895664264827462000656),(1444,1711498158918287452),(1449,314473646274736963220564008998),(1453,12101528030948740333609),(1456,15385147558010427047996),(1457,139103590383780),(1462,108210298305266000844955695),(1474,17114652891),(1476,4685968444562810036279),(1481,26297162157928486757777430),(1484,905320292661993605),(1485,108202661339699891323461673),(1488,17114456236),(1494,1031448573777313925),(1496,990909028627619987),(1500,1126024165952250003),(1503,2535603289261842402432283144724521),(1514,10920940906132697063462),(1517,819740899793092629),(1522,114360954527880),(1524,115758705980227952252215369),(1525,16711852216),(1534,2810153),(1535,3468402264857574031380),(1536,30528587061584316315541524),(1537,106115557081245),(1549,841831266642862133021472489478),(1551,31133234447846165530722324),(1561,118761216123037),(1564,2150098843603716459575852614696964),(1565,56494339979131811446129349467662991366),(1571,9408708773487305965734),(1576,1035945576267300947),(1582,140204511650014),(1583,127008962699471),(1587,1130533264211607716),(1588,1121512867729408064),(1589,113812205387921),(1590,74961075566961964667256977),(1591,1139536064413335652),(1594,76774168810668620150923305),(1596,31133566511758590756855849),(1597,262470492295739760873408970758),(1605,139654687866964),(1608,8781650092566125265041),(1611,106115221553324),(1613,140204645843151),(1615,125909249663177),(1618,17046683732),(1621,1720444885033402430),(1624,140202632134828),(1627,16644177985),(1629,12544240884268099248157),(1635,10330568534580795875348),(1637,27808503967451400672452628),(1641,170428463505427),(1643,106115690905654),(1651,12101519022650443767849),(1652,3837386685926659776553),(1655,140200686092464),(1660,1711436584052072507),(1661,136353871487108),(1662,1720444884831576111),(1666,17114833079),(1670,1396146124343336982),(1671,15385147564608570695757),(1674,136901412159542),(1676,140204712902876),(1686,210015244607582),(1688,881516070503235683983752314957),(1689,10920936402533539455012),(1691,12101532530700077023273),(1692,136902083248192),(1693,227056332455986),(1695,10920940921525859852293),(1698,1148548760823390391),(1702,113811265822860),(1710,1711471770773463132),(1712,1531292598890307652),(1713,140202632290476),(1716,1117003217700716560),(1718,14497259725),(1719,106115624304785),(1721,972891882211803271),(1727,140203706155153),(1732,8781690634858846077128),(1736,12953534641),(1749,68916741666351189388239046),(1754,1720444885033402462),(1756,1531292598487629853),(1757,923346238124040346),(1759,114360954527884),(1762,107599010100150317097787465),(1765,421967749342159459622661963987299036446724),(1768,136354274648270),(1769,1531279404817883141),(1771,14020088513050138124341),(1773,1540287703248609299),(1776,14497210569),(1777,139102986444973),(1780,139105000005852),(1784,999903583431532686),(1785,1121515616441270326),(1792,129757876101284),(1795,6936718951975306297477),(1798,999916229224898717),(1809,15839338672),(1812,1540353673946374166),(1814,14899929289),(1815,1540278906820018231),(1816,4501446954581060010003),(1817,14698545309),(1822,76775608125120868756103308),(1828,14899970193),(1833,17114456254),(1838,130857722978449),(1843,12953518237),(1848,74959156772283884069601345),(1849,1071978770998018190),(1851,1148554258918539421),(1856,2040023),(1859,11363757346092111814709),(1861,1040453574143393927),(1880,999917878492373149),(1882,11437553318590417354774),(1895,1441256895997812796),(1901,1117014768144269524),(1903,923324245609709713),(1904,770030744659466993303550083092),(1907,31133234447846165530992660),(1910,2040021),(1916,1860038328989499447),(1918,309521885785499995704404811836),(1921,139103590645924),(1927,828762948495523990),(1935,8449626715836416032917),(1946,14295834781),(1947,12618036865013211799574),(1951,15385147574503101579341),(1952,6004316231099598000573751083728900),(1953,14899847325),(1956,17114808513),(1961,2576128491667288936085707345477676),(1979,116558701961237),(1988,130857387704455),(1996,990895282651873413),(2004,12544240880419607224340),(2013,12544348975607361216585),(2014,12618144960200965808201),(2017,89464348029149190027550728),(2018,1261054626384470024),(2019,107598235323386772274356229),(2023,14020088513050138288205),(2028,1842020080779714564),(2029,1139547607807819828),(2030,100066027642934),(2040,1261055727171174407),(2041,1012738319093439253098075930628),(2047,14020088513049668362285),(2053,14093884496544365289527),(2061,14905446623357811671084),(2063,1711436585125814331),(2080,16644800728),(2082,855785096552431751),(2083,3468379745755697676296),(2086,999920075769561104),(2091,12101532538946816909380),(2092,16644276289),(2096,17114579119),(2107,1148519072331612183),(2114,12819292332),(2115,139654687866952),(2120,136902083149888),(2125,136903963254929),(2127,1116984526607818884),(2128,16644177949),(2131,1842018981268070406),(2133,188567720722440),(2135,20771337599840442171142088128733569045),(2136,126034354081518715711144013),(2148,136351724003460),(2151,136349911523349),(2157,106115221553317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b2058c6730d49 0x65c4e087d9079a 0x169405889b70562 0x141459b858b0152) (w 0x25dc08f8087133a 0x22d427d8353138e 0x282c4a18083052e 0x60c00689ab13aa)) (q (w 0x8c0298085009e 0x222a054c0130786 0xe64411874b047e 0x9ec4ce858713c6) (w 0x44c08c8c6d010e 0x28c7f880a90206 0x25dc50589430106 0x13ec1a98053138e))) (q (q (w 0x13c00689ab0046 0x60c45a808513aa 0x162c3f040138026 0x267404985f31286) (w 0x13ec4d582e70bae 0x14c0278023001a 0x169470640138026 0x14c01184fb05ba)) (q (w 0x4c074899d01ae 0x50c2bb812e8027 0x1dbc39c850d0e92 0x300a011c2230f3a) (w 0xc6593803104ca 0x542027cacb0e35 0x298c31140539456 0xb1c0d4867503da)))) (q (q (q (w 0x21605e83728107 0x21e6c883cf1665 0x24a051c5a90e79 0xc244e940938bae) (w 0x14086893c8153 0x2d600489ac8163 0x2e6009800d0141 0x2ba061cc751389)) (q (w 0x2be50585bf0306 0x4640a6811300f5 0x34ec16040d9829a 0x3a1c08684750f52) (w 0x164428282e5055a 0x4a070cb370b1a 0x344c980e59dda 0x325c11280a681db))) (q (q (w 0x1417290db014f 0x4c4a881390022 0x1ed40068939001a 0x46009800d12a2) (w 0xa3c724853f0d5d 0x22340c188ab0a02 0x1b6c59b80b70b16 0x3405a801101d2)) (q (w 0x11f207bc0ed0026 0x1f9c358858b0cce 0x32c4455825b0a02 0x3a1c2eb818320c2) (w 0x2d4008835301d2 0x3dc00689af01da 0x9c449c40118026 0x4ac009800d0022))))) (q (q (q (q (w 0x52a008c00d0026 0x3de72481010b96 0x60c466858b1156 0x1438a80eb166e) (w 0x4424d80b50172 0x4c076851f001a 0x16ec2548b0c81d7 0xaf404987e70d82)) (q (w 0x60c45581019166 0x3ac4d786d103de 0xf0c00880090936 0x4c076851f0172) (w 0x4c006812b001a 0x4613a8e668013 0xf6205cc16d0025 0x3dda075c283071e))) (q (q (w 0x4e403580eb0022 0x24dc009800904ea 0x4c0ef856b0f6a 0x16ac1bb85f08023) (w 0x3ae3dc872280d7 0x4600980111a71 0xd341ad81cd0045 0x213c5c9881b07ea)) (q (w 0x10847738f371476 0x27a408680e90642 0x17da011c505055a 0x15bc27d8de104b2) (w 0x25544a48023129a 0x230c4ab8013000a 0xc8449782ad0c76 0x9c400880b90012)))) (q (q (q (w 0x60441240118026 0x340268eed0652 0x8e22580110026 0x1abc05cc695000d) (w 0x3d0c280828f059e 0x26840c188a90bae 0x26640c080af1196 0x4401181e501ca)) (q (w 0x5a011c0090026 0x8c057c01301ca 0x4c13880131a2a 0xc841a98a428047) (w 0x60c2de904c81db 0x3b422780b70182 0x2cdc2c585910b1a 0x3a428280130db6))) (q (q (w 0x44004832106a6 0x14205bc02308ea 0x1ec469d882101c2 0xab4743810d0f52) (w 0x14619080e90a0a 0xb3c6bf8f430171 0x227c05cc5d70a02 0x251c0c081831182)) (q (w 0x2423a80b700a2 0x4c13880230022 0x8e6f180328023 0x144aa801f1279) (w 0x8c2f2401f8026 0x24bc56f856b0b52 0x4c006801f1502 0x7e22580110012)))))) (q (q (q (q (q (w 0x265c468856b00d5 0x2c415680cb00fe 0xd0c03489bd127a 0x4c0028009003e) (w 0x13743ef40238022 0x292c3f78a171a6e 0x2764028c81b103e 0x1cd43bc81850a8a)) (q (w 0xc8c08383f5005a 0x1414074848d058a 0x108449f8eed126e 0xd0c011864b1502) (w 0x2423a8011003e 0x1b5200fc013000a 0x7c133894d03de 0x4a00fc0110026))) (q (q (w 0x1ae1e181ef0da2 0x2c3200fc011003e 0x335c7a482790d82 0x47407482c507da) (w 0x24bc4a38eed126e 0x2400980231502 0x440358011003e 0x99c0f786d0803f)) (q (w 0x7e0088013003e 0x1400f87b512a9 0xe0401940238026 0x196c5f48d2c8067) (w 0x83469b406b8cb2 0x32444187ed16b6 0x108432585bf0b82 0x6441c9820480ff)))) (q (q (q (w 0x375c24b823913c2 0x1f5c3c989fd1126 0x1524411881b15f2 0xd4c210864b13f2) (w 0x38f435440b18db6 0x89414f86750112 0x32435e8ab4816f 0x3061a98fbd13b2)) (q (w 0x224c0c882391115 0x1f5c3c9874b03f6 0xd4c411881b15f2 0xb344448db48197) (w 0x276406086bd0d0e 0x1a408581230196 0x3060c083530c96 0x61201bc037066d))) (q (q (w 0x151401689d900a2 0x1cd43bc84210c96 0x41c282832307ea 0x14607482c5091a) (w 0x142070c7b512ad 0x3a416280e107ba 0x44009802318d2 0x2401b8731003e)) (q (w 0x99c848405181ca 0x146009805101db 0x60446588250065 0xbc02880110316) (w 0x4c225801f001a 0x304058403381ca 0xd4c0c0818300fe 0xbc30180330e62))))) (q (q (q (q (w 0x344cb899912ca 0x39400f8013000a 0x1a4004844b00a2 0x3dc45740338022) (w 0x4c00280d511a2 0x141457180e50e2a 0xd4c3a0858b0306 0xcc19080e900a2)) (q (w 0x276203fc0110012 0x141419085450196 0xd9403540b18c96 0x1ac1ee80b080d7) (w 0x12341628323020e 0x1d042c5807f0c96 0x141407483530306 0x2403480330642))) (q (q (w 0x2bc019c0510022 0x262484d88ae80d7 0x60c0198013000a 0x1441a987410b16) (w 0x24035832101d2 0x229c07b898680ff 0x13a057c0051192 0x13e2e08687084e)) (q (w 0x4c158836b015d 0x60c57180330e2a 0x3a41a987410b16 0xc84028807f0022) (w 0x1fe004806b0a0a 0x2be4c5909b1161 0x1fc4b0909b1145 0x60c3a0858b015e)))) (q (q (q (w 0xd4c07480330026 0x144004806b0642 0x7c3da89488067 0x3bb463440518026) (w 0x257a035c013003e 0xb43da88c30126 0x38432584210646 0x4400980510046)) (q (w 0x242828033003e 0x4c076806b01d2 0xb604988d08047 0x3414049810104d1) (w 0x3401780331916 0x394009844b003e 0x1401689c4801b 0x604019801f0026))) (q (q (w 0x31ac0a540518046 0x140405b8e33210a 0x53c46c81831172 0xcc00f8013000a) (w 0x40c011851f0896 0x1ae0088009091a 0x1c58686c11165 0x1fe15e83bd1ca6)) (q (w 0x4403f8093070d 0x351203fc44b003e 0x1aa057ce530d2a 0x14416283ed00fe) (w 0x2400680e90302 0x2642004c0230022 0x421c009400d958a 0x2c1a008c0090066))))))) (q (q (q (q (q (q (w 0x8c004801f0126 0x2600984610022 0x1122008cde1000d 0xc02009c4671ae6) (w 0x2b9c1f4401f83ae 0x234473389548047 0x14627a83608067 0xeb2035c0ab03fd)) (q (w 0x2bc136407f8b66 0x2be59784e9037a 0x2c64c283211305 0xf9a02dc5d700b5) (w 0x1e417480950b9a 0x9ac35040798ac6 0x174c19d8c5c812b 0x130a05bc3a109d2))) (q (q (w 0x8a060c5910b1a 0x10c400340238b62 0x223465540cb815a 0x386004838481ab) (w 0x396004813d1e05 0x104427486991541 0xe0c36186e905b2 0x274c2d486711bd2)) (q (w 0x2412240e98012 0x3a677680e881ef 0x2702080c00906c5 0x6dc5d640af815e) (w 0x70480d41078012 0xb7a089c2f305de 0xeba08cc2b701e6 0x2402b8a35051e)))) (q (q (q (w 0x4761b789aa80af 0x84a08cc0090231 0x4e42fe80ff213e 0x2409e82890232) (w 0x9e44ea40ff92b6 0x9208cc38f072e 0x2407c8111015a 0x941a280c8804b)) (q (w 0x275449985c10b7e 0x147c82c818100b6 0x21f44e382e508ea 0x10841ca8183116a) (w 0x474074810d131a 0x4f418881190166 0x16ac72440258012 0x16f40c19059116a))) (q (q (w 0x270405b89d51266 0x3a41888119004a 0x2408e810d027a 0x10fc321402581fe) (w 0x7a2022c07d008a 0x3e24022863f17ca 0xdf406540459b12 0x140402286930d22)) (q (w 0x3e41728183116a 0x270429e85ff020e 0x2634012811d1502 0x1a022c0090166) (w 0x392435785850d22 0x58404b82a70a02 0x1144ad80dd09b2 0x27042ff8683020e))))) (q (q (q (q (w 0x2634012811d1502 0x3e40da85ab0166 0x87c6b740458012 0x28ac0bf88b50a02) (w 0x23540c0895b0d06 0x47454089c1008a 0x2401280b3131a 0x940148d6c804b)) (q (w 0xa600483c0804b 0x24012800f1285 0x1f6014895a808b 0x960128943008a) (w 0x96012856b0d9e 0x2433186c906fd 0x90c0f0807a808b 0x27f45a48034815b))) (q (q (w 0x4fa01ac0091496 0x8f437f40b38012 0x1b1c16a40cb8df6 0x29640c483e681d3) (w 0x2464f85e300f6 0xedc5d0827681ff 0x41e0048c9f0cc6 0x446004833105b5)) (q (w 0x33a08cc6950789 0x1a6c41440cf8012 0xc0c441876714a2 0xc8405a411d8dfe) (w 0x1bc03a807a816b 0x1d6004831280df 0xc6208fc00905bd 0x2418d41218012)))) (q (q (q (w 0x49600481248257 0xcaa096c0090615 0x24170412f8012 0x50e00482e2827f) (w 0x3e20a5c0090659 0x2407940f98012 0x3ee00480fa81e7 0xae20a6c009056d)) (q (w 0x2415d414f8012 0x55600481a082a3 0x6da0acc0090365 0x241b6415d8012) (w 0x5a6004825e82c7 0xf1a0b5c00906f9 0x24294416d8012 0x5ce004833e82df))) (q (q (w 0xf8a0bbc009077d 0x241f841798012 0x616004840082fb 0x2ea0c4c0090819) (w 0x2420b40bb8012 0x64600484428317 0x12820cbc0090949 0x24264419b8012)) (q (w 0x68e00484d08343 0x134a0c3c009030d 0x2426c41a98012 0x6be0048506835b) (w 0x3f6a0d9c0090aa1 0x247a041b58012 0x6f6004857a836f 0x178a0e0c0090afd)))))) (q (q (q (q (q (w 0x241c141c38012 0x74e004822083a3 0x18520eac0090c11 0x2431641df8012) (w 0x7ae004864483c3 0xf4a0f6c0090cdd 0x2434141ef8012 0x3be00480ee83e3)) (q (w 0xc3a0afc00902bd 0x2406e41f38012 0x7d600482f681bb 0x87207ac00901e9) (w 0x240ca41fb8012 0x8360048252832b 0x72078c00901e1 0x2409e401d8012))) (q (q (w 0x84e0048288827b 0x56a0d5c0090355 0x24007415b8012 0x8760048294801f) (w 0xd1a0d3c009034d 0x240f1421f8012 0x7de00481f683c7 0xa6a046c0090119)) (q (w 0x241bf42218012 0x8b6004837a8447 0x3fa004c009075d 0x3fe2b186c9029a) (w 0x18fc7c4874d03d1 0x1efc13f83ca829b 0x79c26188950fae 0x1a2434387a708fe)))) (q (q (q (w 0x16442c68397038e 0xd140c7803483d3 0x27f43c786ff1a66 0x9ba11cc7b70f76) (w 0x27f479f87d3046e 0x83211dc78d0f1e 0x3945b1832709d2 0x39674089d3027a)) (q (w 0x1e67408079196d 0xa1444689fd046d 0x79c0c183cb0986 0x1a1c3cb847f0f46) (w 0x79e36d83970d12 0x19b405f876910b1 0xd2480f86e3041b 0x554399423d93fa))) (q (q (w 0x60c3be83f50102 0x67c3cc8dcb0eae 0x334c175823d0f3a 0x67a040c1cd072e) (w 0x20417781290566 0xe5c30181bf00ae 0x2634012899d138e 0x107c2268c3a8103)) (q (w 0x42435d86bd0c6e 0x2041798abb16a6 0x292c4fe884b046e 0x223c44987bf0ece) (w 0x79c6558895111a 0x1b6c23a85910b1a 0x944ce8141138e 0x3941cb8079131a))))) (q (q (q (q (w 0xd2040ce810a7a 0xd636d89fd1aba 0xfbc39d880b0c2d 0x15c22c845b07ea) (w 0x6fc0e7862b0c5e 0x2634012899d08ea 0x8143ff803c80af 0xf611b86fb0f3a)) (q (w 0x220c52881231051 0x2aec08482b3007a 0x32ac343805705e6 0x1b6c3018a5b062a) (w 0x334c3f5898d138e 0x14f44ce80350f6e 0x4f40728e81004a 0x20401a888d072e))) (q (q (w 0x4f4072899d00f2 0xd202bce81004a 0x1f3c3e88a190182 0x26741cb847500ae) (w 0x4f407289c7004a 0x3a0482c8e810a7a 0xbbc106832e806b 0x15e1598349203e)) (q (w 0x38b203cc5cf0199 0x9c04140818b9e 0x418412d8085017a 0x4f4012820703ee) (w 0xd44ea85cf0102 0x45201ace810c4a 0x3804117867301c2 0x17fc0f88c5f064a)))) (q (q (q (w 0xd4040c13d1382 0x6cc82c40359d02 0x1ea041ce8113a6 0x3fc0d7408581ea) (w 0x854477818500f6 0x2f5205ec3c31d02 0xacc08e823b0792 0xbcc55d81230d7a)) (q (w 0x296a060c6db072e 0x1f3c44a8cf9007a 0x1edc4fd87bf13fa 0x1a2434381e90182) (w 0x2f44c6864b098e 0x14f423a8603038e 0x41644e386db072e 0xd40418025133a))) (q (q (w 0x174408b403d9d02 0x270462f82730306 0xf67409059007a 0x41c0ac867501d1) (w 0x1882041ce81040e 0x19d4090841302f2 0x81c0cd8f4302b2 0x20c82c85cf004a)) (q (w 0xd410a803d13aa 0xafa01ac3c31d02 0x9439881b30302 0x7600e86d4807b) (w 0x3b845258201021d 0x2bec17984290f6e 0xa3c0044083821a 0x6fc0c188b51ad2)))))))) (q (q (q (q (q (q (q (w 0x1b6c1cb86030106 0x282c2e089c70896 0x3b6a004c025133a 0x74012814904e6) (w 0x8bc0778194817b 0x2f409e81db015a 0x16f400489c103e2 0x744d590591416)) (q (w 0x3d4a004c03d08ea 0x1efc100823700ae 0x20740e687cf10fa 0x2bec1ca88231036) (w 0x1b6c1cb84211e6e 0x16fc0c08505021a 0x76c1f540579416 0x104c186822f004e))) (q (q (w 0x88478f8673032a 0x27042ff81f11c02 0x26ac4c6905900ae 0x2407b899d138e) (w 0x11d40128603027a 0x34a004c035007a 0x89c4c981c7021a 0x20a013c397133a)) (q (w 0x193c0db4083838e 0x2bb4429877b00b2 0x1e3c07387970f2a 0x1edc3dd8ee10402) (w 0x17fc32081bf05e6 0x16fc2e080831382 0x43417d8a0b0836 0x11d430189c71356)))) (q (q (q (w 0x9c22586db072e 0xd401e80250012 0x1a44648402788c2 0x14040fc817b04e6) (w 0x106c4e088b50b7a 0xbec54081831416 0x26ac2b8898d20b2 0x264a02cc99d138e)) (q (w 0x8e406040ad83fa 0x131c344868703d2 0x180c4d389850c96 0x2b40e386db08ea) (w 0x262c04140bd804a 0x2f42828a81009e 0x11d40128603015a 0x35205ec6db072e))) (q (q (w 0x39cc23f86850402 0x454665809f214e 0x39247a18e330b16 0x22bc2de85bf0a02) (w 0x108c0c18a0b11a2 0xbec10d82410836 0xb5c4d282271312 0x9c02c8005017a)) (q (w 0x941cb86db0012 0x2601a803d08ea 0x87a013d0610381 0x60c45a828f059e) (w 0x3dc4ea818111aa 0x394c139839e807b 0x16f4013409f871e 0x2be406b89e3008a))))) (q (q (q (q (w 0x27c17987bd1dc2 0x43407e818111aa 0x26744e389ab13aa 0x118401e80250c06) (w 0x275454080ae813f 0x112057c9ab131a 0x3d0c01380f11282 0x64022c5d7004a)) (q (w 0x1144644019935e 0x234205eca810302 0x89c4c48241008a 0x1400c80c3017a) (w 0x2401e809f015e 0x2623a8025006a 0x29a00cc2130201 0x20410981390c4a))) (q (q (w 0x3a04004813d12b6 0x35bc0fd8e48806b 0x54c111403d8a02 0xd3c0ac867502ca) (w 0xad41eb88c71456 0xbb408182ab010e 0x3740808e8105e6 0x231a040c5d11e86)) (q (w 0x1ec36382c3074a 0x12b4047862118ce 0xf5c515867502ca 0x34cc0ff818f04f6) (w 0x192c0e38069004a 0x61406e8e81131a 0x4fa047c5d11e86 0x40c67d8a3902ba)))) (q (q (q (w 0xf5c6c8808702a2 0x27ec3b28081071e 0x374047878b0f22 0x3a043a1898d00d2) (w 0x4042e881c70c4a 0x5fc5b68b448103 0x1e4c54f8d3303fe 0xacc6dc8817101a)) (q (w 0x1a44e382ed0d7a 0x23e4c6864b038e 0xfd4169877f036d 0x1e3c3b2852d0d36) (w 0x1edc3dd87bd1496 0x5fc143409f80d2 0x1a469981ff0466 0x20a2053c64b038e))) (q (q (w 0x36e434d86b906e2 0x1e445258a9f0eca 0xe74053878d0f16 0x165404f808f0736) (w 0x192c04088d5219e 0x271c23a8603038e 0x1d0c4c6802113a6 0x267401a800912b6)) (q (w 0xd02040ce81004a 0x3d0c2fb8dbb0a96 0x38408a84f50e6e 0x9cc0a68693045e) (w 0x317c0f885ff01ba 0x428204fce811382 0x23542e88a2b007a 0x2044e081f1013e)))))) (q (q (q (q (q (w 0x3a04004895b006a 0xa740978cee806b 0xd44ea85cf1ac6 0xd60048e8112b6) (w 0x254407b8a8101d9 0x12403d408192b6 0x16940a580531be2 0x1b040e18c9f012e)) (q (w 0x35bc6c8829d02be 0xf2029c0dd07ae 0x5fc5ff88b50b7a 0x14c46a90cf0b2a) (w 0x2674086810102e2 0x1c5422582671356 0x25e01280210e62 0x27e4d58a811319))) (q (q (w 0x20400c8097019e 0x25e00480350c4a 0x29e4aa800512b5 0x14c02ec03d00b9) (w 0x7c454d8a2b0b4a 0x29c22582671382 0x90410188d480a7 0x89c4d58571131a)) (q (w 0x14c00c80cf004a 0x2401a8097014e 0x25e14e838880a7 0xec42eb802700b9) (w 0x99c4c689d5012e 0x14ac04080191502 0x9e01a800900a6 0x99c4e080b713a9)))) (q (q (q (w 0x33c057405d8896 0x9c053805d0032 0x26004803500a6 0x6da013c0730549) (w 0xd63c0873b0392 0x217c23f858d0195 0x39c06d803480a7 0x247408942806b)) (q (w 0x46719801080bb 0x1ce4608bdb15c5 0x113c27d85af0021 0x376a040cdf3126a) (w 0x25e39d8fd92156 0x11fc0298af71f79 0xb141fa83ef012e 0x141436d804f0646))) (q (q (w 0x125c0ab409780d2 0x2ff47f940a78402 0x36c0738505006a 0x14e0538052806b) (w 0x3ef45ad810b18f5 0x220c4fa87ed0a8e 0x36c01a805310fa 0x1084034864b012e)) (q (w 0x11d402780730102 0x24f436d8505127e 0x33c4974035800a 0x250c07b803500a7) (w 0x17456f8939128a 0x2401289370c06 0x24bc0228fdc804b 0x251c4a180cf08c2))))) (q (q (q (q (w 0x3ad2004c009004a 0xd243718773017e 0x96535847f0566 0x267201ac1051f89) (w 0x1cf2022c94f03be 0x1ea02ec731016a 0x49453d407382b6 0x30cc00840818bae)) (q (w 0x25e00780088023 0x256a053c17d1355 0x5bc0048029012e 0x4dc1d940098012) (w 0x46c04d806d02ea 0x25e1e482f880db 0x26e0f0818700f5 0x1ea057c1870375))) (q (q (w 0x47a05bc0f301f6 0x2fe07d80bd8356 0x75c0ee81770135 0x53c0f19085060e) (w 0x279c261409b843a 0x442060ca4b1f76 0x2be0048151015e 0x2b42065c3450311)) (q (w 0x66435e85091872 0x27f41ac852519f2 0xe5c52d888d1496 0x256a066c6db07e6) (w 0x3bc04240d3801e 0xfec57f8fc6810b 0xc6109803081ab 0x212c7ff84550049)))) (q (q (q (w 0x223c3df89fd0fda 0x16442618895111a 0xe5c1f985fb0b1a 0x38636d8647041e) (w 0x26da065c0cb16c1 0x75c78740e58012 0x77482240e9843a 0x119429c40ed843a)) (q (w 0x1dc05b851503aa 0x744146821900e2 0x1de70381ba80e3 0x3c600481311345) (w 0x14f40728eed18dd 0x3ce00489b901e2 0x1ec6d5842f0af9 0x158c0c28eb100ca))) (q (q (w 0x19600488ef09f6 0x13c4c380830039 0x3bb44ca850500ae 0x1b6c4d9896d072e) (w 0x3c44db80051362 0x24ea02bc00901e6 0x244db805702de 0x15c067895280af)) (q (w 0x26202bc009136e 0x1ea041c6fb156e 0x21ea013c02700da 0x8c82c406d816e) (w 0x2672011c7311d02 0x256a04cc5d10016 0x8401180f1836a 0x3c4a140218e62))))))) (q (q (q (q (q (q (w 0xea079ce810047 0x8407980f103be 0x8639880c50e62 0x5ac117813b000d) (w 0x22435586930d22 0x14040c689310326 0x9a044c009051e 0x9e65b81850ba2)) (q (w 0x12e454540c5a0b2 0x3547d4845919ce 0x223c52589eb0fda 0x16342c884c3111a) (w 0xfcc03482e508ea 0x33482b811c81ab 0x2efc3c687eb012e 0x41409180d50196))) (q (q (w 0xb9423a86db0212 0xd5204bc3f3072e 0x1efc3b389fd046e 0x32e44a888d0fae) (w 0x3ad402f8fc3018d 0x1edc3b0878d05e6 0x267404b80cb0182 0xe5c4e384750db6)) (q (w 0xb941e1821500d2 0x25c0e99058812f 0x843a1898d018a 0x343c60d409780ae) (w 0x3a2c15a40c19496 0x6b47cc808519f6 0xd3c0038517026e 0x3162e88f4301ba)))) (q (q (q (w 0x7fc00081c70fc5 0x617284751a7e 0x405584f31169 0x40c04383d71456) (w 0x4a401a82c908b2 0x204c3b387930fde 0x1a4296804b102e 0x625b80dd07e6)) (q (w 0x4d40ca8e0719f5 0x3741eb8d91010e 0x339c03587a0806b 0x1e3c3f78d61038a) (w 0x1eec5258d0f0182 0x28ac11881a50f6e 0x39c0918035071e 0x12dc274800101ae))) (q (q (w 0x11d4062858b04e6 0x40403489c705ca 0xdbc4ce898d07e6 0x124c27040018ba2) (w 0x1f7428b88050b76 0x106c25c842d0ab6 0x4a416484590206 0x1d9c3f7838f011e)) (q (w 0x204c01e8e490f7e 0x32ec02588b5102e 0x2354867859502fe 0xdbc4ce83f30002) (w 0x256c00c80690ba2 0x15c3a1898d012e 0x674080210dea 0x2c4a1817d01a5))))) (q (q (q (q (w 0x2632000c0010ba2 0xc411a800b8c9a 0xd63348fce8063 0x1944c6864d004d) (w 0x74c018895b0ba2 0x62013c00100ae 0x9c4ef87430016 0x6740800100ae)) (q (w 0x60c4558501063d 0x261407080830cce 0x1b6c4d38969003a 0x2e0b7893900ae) (w 0x462b784fb0021 0xfc00c800b12a1 0x50477689930022 0x26ac24e802100ae))) (q (q (w 0x604050400b8002 0x44d5800b119a 0x134023898c8003 0x8744a1800b8e7a) (w 0x37142a740118012 0xe5443e883b0192 0x282c4f984210b7e 0x41640a08f35131a)) (q (w 0x25dc4e385fb041e 0x1b6c1cb8001021a 0x22200ec51f00ae 0xd1445a8bb100c2) (w 0x271c43e80c90306 0x50428f89d312ee 0x32aa010c0f90b56 0x28641ca82f308c6)))) (q (q (q (w 0x8482c402793f6 0x282c2e085bf004e 0x43400e80219382 0x14f400889d3072e) (w 0x250c109895b0002 0x18bc6554031843a 0x27ec50c839505e6 0x1e940c18284808f)) (q (w 0x34c42a787a70796 0x21f4406883b1ffe 0x17ec10780470f9e 0x1b6c1cb810d00ae) (w 0x282c2df85c10a0a 0x64c0c6404b8002 0x140414782090d56 0x60c20d88b50c86))) (q (q (w 0x1a1410b826115f6 0x282c2df85c11956 0x2704013887d006a 0xe5c4e389770096) (w 0x267410e8943021a 0x1b6c109895b0062 0x429e801113a6 0x18c2030c00900ae)) (q (w 0x38bc0e5842b214e 0x1efc40e82f3004a 0x18444a888d111e 0xd43fc847f0fba) (w 0x9c43e880d1ffe 0x17042df804b1382 0x267428281811416 0x4344bb89c70062)))))) (q (q (q (q (q (w 0x274c02b86db072e 0x256c000853d0022 0x9610e89430426 0x2634018cf3520b1) (w 0x84030c0570c8e 0x444e98397021a 0x84c4ad80010a7a 0x196012821d1286)) (q (w 0x1ae315862915f5 0x22547a987bf0339 0xd4035900b1712 0x17ec023887d1ffe) (w 0x15c36d8397021a 0x11e0008a0b0a0a 0x429c3d0842308ad 0xfcc3188183024e))) (q (q (w 0x11fc3f2806b8ca6 0x1fa440680350ff2 0x11c4e0802710fa 0x267450585c10b7e) (w 0x274c36d802500ca 0x256c08683970022 0x15c10e82131286 0x25dc4e380010a7a)) (q (w 0x1b40ec80708023 0x432404d402583a2 0x1344a1814f017e 0x28c39e8025131a) (w 0x96004853d0e62 0xe5c01080610039 0x4401286f5021a 0x12a00ec0230002)))) (q (q (q (w 0x1ee46864021808e 0x167c0ad402399fa 0xa3c27d834b18da 0x20043184047916a) (w 0x11c3d0898d07e6 0x141473883450306 0x1fa450585bf0b82 0x9c43e8035101a)) (q (w 0x271c4bb80211382 0x744ce810d072e 0x400880250db6 0x8c142404780ae) (w 0x43436d83cb0306 0x8e3d283970002 0x1f94011806b008d 0x3ffc3fc87a708fe))) (q (q (w 0x21f43f4880d006a 0x844e080270f9e 0xe5c50585c10b7e 0x25dc4e38057021a) (w 0x267400880250db6 0x4322010c001003a 0x2140a1812b0356 0x2f4864402381da)) (q (w 0x8c042816b01d2 0x212011c14f01da 0x4840a190c90036 0x8c84281a700ea) (w 0x39c40108943029e 0x9400e899d0a0a 0x256a008c0010022 0x642008c0110032))))) (q (q (q (q (w 0x1afc51540198d96 0x6ea00dc03d071e 0x584116813f0496 0x2a00ec00901f2) (w 0x640d0400b8012 0x23200cc00902d6 0x19c04584150376 0x894115809d1b7e)) (q (w 0x60c45a85010032 0x2479a85ab01f2 0x6ec0f682ca8033 0x56c09980751dbe) (w 0x9cc5cc8c6d01de 0x5ac05740218012 0x841498041053e 0x22d42de868509ce))) (q (q (w 0x60c505841b2016 0x16417d84fb0196 0x1b6c82c8019133a 0xe5c10a800b13a6) (w 0x271c008853d0786 0x2e0008943021a 0x16ac0c886cb0039 0x6600480dd1e6a)) (q (w 0x39740d2868501d5 0x51c38086670cd6 0x331c45a80df028a 0x3be443e875f02fe) (w 0x1b6c4a1810d138e 0x402b803b13a6 0xac4c6801911aa 0x76008800b12b6)))) (q (q (q (w 0x37446a686910499 0x22d428082a71c92 0xec00e85bd02fe 0x27c4e0801911aa) (w 0x250c005895b0056 0x24000853d0022 0x1a4c1268dbe803b 0x14041538d6f02da)) (q (w 0x741c790a10012 0x6404f88d51382 0x250c008853d0056 0x2c4ad803b0002) (w 0x8b421c80728033 0x27040a4820b04e6 0xaac0df81c70d0a 0x224c17782f30e46))) (q (q (w 0x278c4118af90f7e 0xec4e986db021a 0x374c407401d81ba 0xbcc3db8a4b2162) (w 0x192467481c71c62 0x86282810d0bf6 0x844e086911635 0x17cc7a1858b04e6)) (q (w 0x400e85bd0b7e 0x1b6c4a189c70022 0x2c4ad803b13a6 0x13ec00c899d00ae) (w 0x1dc09f401d8012 0x1246f840238012 0x21482385bd010e 0x54409a802301ae))))))))) (q (q (q (q (q (q (w 0x22d46c8829d00c6 0x3740808d6f07ae 0x108c06087b68047 0x1c0c2c581a5083a) (w 0x1a41f9904101ce 0x26342b88c010c9a 0xe3c515801d0462 0x4429e80570046)) (q (w 0x274c4a1810d138e 0x1414005895b0076 0x760008019133a 0x22d42de805f0035) (w 0x5fc5ff87bf0ece 0x433c0d88595102e 0x644ce801d11aa 0x2c4ad803b13a6))) (q (q (w 0x440008943021a 0xa4069400b938e 0x4607b800b8016 0x66004804d15bd) (w 0x2aec6e28b4314b5 0x27ac4fe8891046e 0x212442687d70f7e 0x2e6c0e3820f10a2)) (q (w 0x411389990bf6 0xe5c02b86db0c9a 0x76776800a8037 0x388a012c4610015) (w 0x4c2558aad012a 0x2c2009c0390902 0x8200cc1e50032 0x16f42df88a715e2)))) (q (q (q (w 0x26244c58a0b0306 0x4400580051306 0xe5c00080570db6 0xbec25980548043) (w 0xb5c6288c010b7e 0x2a0400d821b1416 0x4400280570042 0x9400c86db08ea)) (q (w 0x429e800b003a 0x12cc02790ae8037 0x141400a8c79058a 0x24fc49a893d1672) (w 0x6436d801b126e 0x14f402b801d004a 0x4400580050002 0x2a00cc00908ea))) (q (q (w 0x33c4aa401b958a 0x95c02980051502 0x4400580010036 0x13ec009401b8032) (w 0x2400287150ade 0x90409280328027 0x14540822712aa 0xdc00982570022)) (q (w 0x2c00c853d0036 0x2c00c80530002 0x2752000c00b02de 0x177468c400b8452) (w 0x62c5d0807f000e 0x2c4e94011942a 0x2752005c0011356 0x429e873d0022))))) (q (q (q (q (w 0x2752005c9d30016 0x416400089ab01a2 0x6e40048c9a8023 0x1bd431285110aba) (w 0x27544d580110016 0x199c04140138002 0x1a5408c86a70db2 0x1e402880070b16)) (q (w 0x173c072835f1e86 0x444c689ab0016 0x44ea8013133a 0x293c4ea4011a0b2) (w 0x23542eb80010012 0x2c37a80310302 0x400889d50a7a 0x275402d90588017))) (q (q (w 0x263400a899d0002 0x444a1810d0016 0x2ec5dc400b81ca 0xeec00f401180f6) (w 0x42009c21d029e 0x8440b14011816e 0xc0402183b5034e 0x68400881dd060a)) (q (w 0x4c10e814f017e 0x2140b581428023 0x8740d489aa8033 0x6e000800b13aa) (w 0x2c4ea821d01b1 0x1b64394401d8002 0x44ea83bd0dfe 0x29240818bff0b7a)))) (q (q (q (w 0x16541ab90cf029e 0x6c454b88850642 0xc0d5801911aa 0x267410e8013003a) (w 0x180400589d50022 0x400d83c30c4a 0xbfc4e040038012 0x3dc00089d50006)) (q (w 0x38c83b8c1e8007 0x26c446789a30b2a 0x2752005c009029e 0x84c0d140118002) (w 0x3dc008800312b6 0x13fc03780b28007 0x400689d48027 0x2672006c777014a))) (q (q (w 0x2552006c00d002e 0x5e001892f1502 0x329200cc12517d5 0x3bb482c401b8002) (w 0x264056401d80b6 0x112c00e8227126e 0x3c001801b001a 0x250c04f89c0803b)) (q (w 0xc22580170032 0x1a3c1d1895a802f 0xdbc2958017000a 0x24dc02280ac802f) (w 0x112c00d8017044e 0x5e001801d001a 0xba00cceed00f9 0x5c00c899d008a)))))) (q (q (q (q (q (w 0x24006844b003a 0x4a00bc51f001b 0x60c45a85d703ea 0x256c4c6818111aa) (w 0x326c00340138022 0x173c53b835f1e86 0x4164003c0090022 0x2444ad401992b6)) (q (w 0x4400980190896 0x1ab476787268037 0x1f445c2868f00a2 0x2d8436c86671382) (w 0x165477e863918f2 0x141400d88d506ae 0xfcc00c89ab00ba 0x444db895b0026))) (q (q (w 0x2400b8003001a 0xfa00cce810027 0x4c00c89a308c2 0x6e004800d0006) (w 0x26c45408461130d 0x2400d8013000a 0x1184009401d8006 0x86123800c803f)) (q (w 0x60c46480b9114d 0x8400f89910302 0x96000801b003a 0x1e347e183910225) (w 0x1cd43ef80c10f6e 0x39c20e84230e72 0x1a4600870301b6 0x141405a83f30c9a)))) (q (q (q (w 0x7417284750032 0x4c012810d05ae 0x7600680030036 0x9400e801f1311) (w 0x2a00ec013000a 0x7cc00f89870126 0x2d4002893b1376 0x2400e80130032)) (q (w 0x59a005c001001a 0x53c0f980150842 0xc4a3899112e6 0x960048001001a) (w 0x2c1f981230589 0x9e00680030036 0x9c49a83bd02d1 0x2c00f80250206))) (q (q (w 0x96009801b003a 0x9400a800f1269 0x6c00e800b003e 0x604016400b801a) (w 0x7400589c5127a 0x2e0008013000a 0x254c010801f1299 0x2544009800512aa)) (q (w 0x3e00480190016 0x6f436a80151299 0x2544007892f03e6 0x2c4af895312aa) (w 0x3400980050032 0xf0c004c0010012 0x99c3a189aa8017 0x2752007c0090896))))) (q (q (q (w 0x8a009c0011cee 0x3c08689d50762 0x24006844b04ce 0x22d2007c0010006) (w 0x175c00ac3b1007a 0x275400788d502fe 0x4004844b04ce 0x40ef89ae801f)) (q (w 0x5fc00a40198012 0x442e7800711aa 0x136c00940078012 0x108c39a87df0dca) (w 0x433c06d80e7083a 0x15c42828c010e06 0x1a41f980071356 0x2a44c689c70c9a))) (q (q (w 0x3c172847501ca 0x2c001800d002e 0x3c0618018800f 0x40018007000a) (w 0x600480070102 0x311c1d581eb03dd 0x444a1812d029e 0x2406e80010012)) (q (w 0x405380088007 0x27d47148196800b 0x40c00281b1101a 0xc46a894302e6) (w 0x4004800d0022 0x406780088003 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u28 28),Z1749,(R Z2537 u81 81)⟩,⟨⟨(R Z271 u5 5),Z3875,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1194,(R u101 Z1889 101),Z2799⟩,⟨⟨(R Z509 u76 76),Z4023,(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1389 u123 123),(R u120 (R u112 Z2057 112) 120),(R Z3183 u58 58)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4102,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,Z1546,(R u101 Z2311 101),Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),Z1773,(R Z2592 u122 122)⟩,⟨⟨Z336,Z3903,Z336,Z336⟩,Z1225,(R u37 Z1915 37),Z2858⟩,⟨⟨(R Z562 u76 76),Z4042,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1443 u76 76),Z2124,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1580,Z2361,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z1811,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z429,Z3945,Z429,Z429⟩,(R u121 Z1277 121),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z671,Z4060,Z671,Z671⟩,(R u85 Z1493 85),Z2188,Z3333⟩,⟨⟨Z941,(R Z4151 u60 60),Z941,Z941⟩,Z1601,Z2399,Z3591⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3820,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1142 21),Z1849,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u12 Z471 12),Z3987,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1339 u122 122),(R (R Z2035 u48 48) u56 56),(R u57 Z3117 57)⟩,⟨⟨(R Z723 u80 80),Z4079,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1524,Z2252,Z3433⟩,⟨Z972,(R u37 (R u1 Z1677 1) 37),(R u79 Z2426 79),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1754,Z2554⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,Z1213,(R u101 Z1894 101),Z2824⟩,⟨⟨(R u12 Z520 12),Z4028,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1393 u123 123),(R u57 Z2074 57),Z3194⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4107,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1550,Z2325,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),Z1785,Z2600⟩,⟨⟨Z353,Z3907,Z353,Z353⟩,Z1229,(R u101 Z1936 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4047 u60 60),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1447,(R (R Z2141 u44 44) u58 58),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z922,Z4128,Z922,Z922⟩,(R u79 Z1585 79),(R u112 Z2367 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),Z1817,Z2651⟩,⟨⟨(R u65 Z441 65),Z3949,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R u16 Z687 16),Z4065,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1504,(R (R Z2195 u44 44) u59 59),Z3338⟩,⟨⟨Z946,(R Z4157 u60 60),Z946,Z946⟩,(R u16 Z1620 16),(R u112 Z2411 112),Z3608⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3825,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1158 85),Z1866,Z2770⟩,⟨⟨(R u12 Z475 12),Z4001,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1353,(R u120 (R u112 Z2045 112) 120),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z765 79),Z4083,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1532,(R u112 Z2260 112),Z3441⟩,⟨(R Z983 u81 81),(R u101 (R u65 Z1703 65) 101),(R u112 Z2466 112),Z3652⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,Z1036,Z1758,(R Z2563 u58 58)⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,(R u120 Z1217 120),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨Z532,Z4033,Z532,Z532⟩,Z1425,(R u121 Z2093 121),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z894,Z4113,Z894,Z894⟩,Z1554,Z2346,Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z1797,(R Z2615 u59 59)⟩,⟨⟨(R Z400 u80 80),Z3912,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1245 57),(R u101 Z1940 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4051,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2161,Z3318⟩,⟨⟨Z926,Z4141,Z926,Z926⟩,(R u79 Z1589 79),(R u112 Z2371 112),Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z1828,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z1997 101),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z714,Z4069,Z714,Z714⟩,Z1512,Z2214,Z3359⟩,⟨⟨Z957,Z4161,Z957,Z957⟩,Z1643,(R u112 (R u79 Z2415 79) 112),Z3615⟩⟩,⟨⟨⟨Z177,Z3840,Z177,Z177⟩,(R u85 Z1168 85),(R Z1870 u116 116),(R u120 Z2790 120)⟩,⟨⟨Z492,Z4013,Z492,Z492⟩,(R (R Z1365 u28 28) u59 59),(R u120 Z2049 120),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z770 79),Z4089,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1538,(R Z2273 u76 76),Z3447⟩,⟨Z990,Z1724,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u116 116),Z1763,Z2586⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1221 120),(R u37 Z1908 37),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z555 79),Z4037,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1433,(R u121 Z2106 121),Z3231⟩,⟨⟨Z899,Z4118,Z899,Z899⟩,Z1562,(R Z2353 u48 48),Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),Z1801,Z2636⟩,⟨⟨(R Z405 u80 80),Z3917,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1265 121),(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z651,Z4055,Z651,Z651⟩,(R u85 Z1484 85),(R Z2168 u122 122),Z3325⟩,⟨⟨(R Z930 u81 81),Z4146,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u79 Z1596 79),Z2375,Z3575⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3810,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1130 21),(R Z1842 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z462 12),Z3960,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1331,Z2009,Z3105⟩,⟨⟨(R Z719 u80 80),Z4074,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1517,(R Z2221 u123 123),Z3401⟩,⟨Z968,(R (R Z1657 u80 80) u128 128),Z2420,Z3620⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,Z1180,(R u37 Z1878 37),(R u120 Z2794 120)⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,Z1372,(R u120 Z2053 120),Z3178⟩,⟨⟨(R (R u79 Z774 79) u80 80),(R Z4098 u60 60),(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1542,(R u37 Z2287 37),Z3471⟩,⟨(R Z1010 u28 28),Z1729,Z2488,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,Z1750,Z2541⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,Z1199,(R u101 Z1890 101),Z2804⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,(R Z1390 u123 123),Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4103,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1547,(R u101 Z2313 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1774,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u79 Z343 79),Z3904,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1226 120),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4043,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,(R Z1444 u76 76),Z2135,(R Z3237 u59 59)⟩,⟨⟨Z906,Z4125,Z906,Z906⟩,(R u79 Z1582 79),Z2362,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3782,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),Z1813,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3946,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨(R u16 Z675 16),(R Z4062 u60 60),(R u16 Z675 16),(R u16 Z675 16)⟩,Z1496,(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨⟨Z943,Z4152,Z943,Z943⟩,Z1606,(R (R Z2404 u15 15) u48 48),Z3593⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3821,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1144 21),Z1855,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u12 Z472 12),Z3993,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1340 u122 122),(R u112 Z2042 112),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z761 79),Z4080,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1527,(R u112 Z2254 112),Z3436⟩,⟨Z980,(R u37 (R u1 Z1678 1) 37),(R u79 Z2427 79),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1026,Z1755,Z2557⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,Z1214,(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨(R u12 Z521 12),Z4029,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1421,(R u57 Z2076 57),Z3204⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4108,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1551,Z2329,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z1788,Z2601⟩,⟨⟨(R u16 Z373 16),Z3908,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1235,(R u101 Z1937 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u21 Z1449 21),(R Z2142 u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z923,(R Z4130 u60 60),Z923,Z923⟩,Z1586,(R u112 Z2368 112),Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z1818,Z2657⟩,⟨⟨(R u65 Z443 65),Z3950,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z696,Z4066,Z696,Z696⟩,Z1506,Z2197,Z3339⟩,⟨⟨Z953,Z4158,Z953,Z953⟩,(R (R Z1628 u28 28) u64 64),(R u112 (R u79 Z2412 79) 112),Z3610⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,(R u85 Z1159 85),(R Z1867 u116 116),Z2771⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,Z1355,(R u112 Z2046 112),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z767 79),Z4084,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1533,(R u112 Z2261 112),Z3443⟩,⟨(R Z985 u81 81),(R u101 (R u65 Z1704 65) 101),(R u112 Z2472 112),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u116 116),Z1760,(R Z2565 u58 58)⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,(R u120 Z1218 120),Z1905,(R u120 Z2839 120)⟩,⟨⟨(R u79 Z550 79),Z4034,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1427,(R u121 Z2096 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z896,Z4114,Z896,Z896⟩,Z1557,Z2347,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z1798,(R Z2616 u59 59)⟩,⟨⟨(R Z401 u80 80),Z3913,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1248 57),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z645 79),Z4052,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1478 85),(R Z2164 u122 122),Z3319⟩,⟨⟨Z927,Z4142,Z927,Z927⟩,(R u79 Z1591 79),Z2372,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),Z1834,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u65 Z450 65),Z3955,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,(R u101 Z1998 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z715,Z4071,Z715,Z715⟩,Z1513,(R Z2217 u123 123),Z3373⟩,⟨⟨Z959,(R Z4165 u60 60),Z959,Z959⟩,(R Z1654 u128 128),(R u112 Z2416 112),Z3617⟩⟩,⟨⟨⟨Z179,Z3841,Z179,Z179⟩,(R u85 Z1169 85),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,(R (R Z1366 u28 28) u59 59),Z2050,Z3155⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4090,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1539,Z2276,Z3449⟩,⟨Z992,Z1726,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u116 116),Z1765,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u79 Z331 79),Z3900,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1222,(R u37 Z1910 37),Z2849⟩,⟨⟨(R u79 Z556 79),Z4038,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1435,(R u121 Z2109 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z901,Z4119,Z901,Z901⟩,Z1566,(R u112 Z2356 112),Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),Z1808,Z2639⟩,⟨⟨Z406,Z3941,Z406,Z406⟩,(R u121 Z1268 121),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨Z654,Z4057,Z654,Z654⟩,(R u85 Z1487 85),(R Z2169 u122 122),Z3327⟩,⟨⟨(R Z932 u81 81),Z4147,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1597,Z2380,Z3577⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3813,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1131 21),(R Z1843 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z463 12),Z3981,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1336 u122 122),Z2011,(R u57 Z3106 57)⟩,⟨⟨(R Z720 u80 80),(R Z4076 u60 60),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1518,(R Z2222 u123 123),Z3403⟩,⟨Z969,(R (R Z1658 u80 80) u128 128),(R u79 Z2421 79),Z3632⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3868,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1182,(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨Z505,Z4020,Z505,Z505⟩,Z1373,(R u120 (R u112 Z2054 112) 120),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4099,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1543,(R u37 Z2291 37),Z3488⟩,⟨(R Z1011 u28 28),Z1732,(R u57 Z2490 57),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,Z1752,Z2548⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,(R Z1205 u56 56),(R u101 Z1891 101),Z2806⟩,⟨⟨(R u12 Z515 12),Z4026,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1391 u123 123),(R u57 Z2067 57),Z3192⟩,⟨⟨(R (R u16 (R Z801 u15 15) 16) u48 48),Z4104,(R (R u16 (R Z801 u15 15) 16) u48 48),(R (R u16 (R Z801 u15 15) 16) u48 48)⟩,Z1548,(R u101 Z2317 101),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),Z1775,Z2594⟩,⟨⟨(R u79 Z346 79),Z3905,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1227 120),(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4044,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R Z1445 u76 76),(R (R Z2138 u44 44) u58 58),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z908,Z4126,Z908,Z908⟩,Z1583,Z2365,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3783,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),Z1814,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z437 65),Z3947,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1282 u81 81),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R u16 Z683 16),Z4063,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1500,(R (R Z2193 u44 44) u59 59),Z3336⟩,⟨⟨Z944,Z4153,Z944,Z944⟩,(R u16 Z1609 16),(R (R Z2406 u15 15) u48 48),Z3602⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3823,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1156 85),Z1859,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u12 Z473 12),Z3995,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1341,(R u120 Z2043 120),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z763 79),Z4081,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1529,(R u112 Z2255 112),Z3437⟩,⟨Z981,(R u101 (R u65 Z1692 65) 101),(R u79 Z2428 79),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1029,Z1756,Z2560⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,(R u120 Z1215 120),(R u101 Z1896 101),(R Z2830 u56 56)⟩,⟨⟨(R u12 Z522 12),(R Z4031 u60 60),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1422,(R u57 Z2080 57),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4111 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1552,Z2335,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),Z1791,Z2604⟩,⟨⟨Z392,Z3910,Z392,Z392⟩,(R u57 Z1239 57),(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4049,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u21 Z1461 21),(R (R Z2143 u44 44) u58 58),(R Z3263 u123 123)⟩,⟨⟨Z924,Z4131,Z924,Z924⟩,(R u79 Z1587 79),(R u112 Z2369 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z1821,Z2663⟩,⟨⟨(R u65 Z446 65),Z3951,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z702,Z4067,Z702,Z702⟩,Z1507,Z2201,Z3341⟩,⟨⟨Z954,Z4159,Z954,Z954⟩,Z1634,(R u112 Z2413 112),Z3613⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R u85 Z1166 85),(R Z1868 u116 116),(R Z2776 u56 56)⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2047 120),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z768 79),Z4087,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1536,Z2263,Z3445⟩,⟨(R Z988 u81 81),Z1712,(R (R u112 Z2482 112) u128 128),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1038 u116 116),Z1761,(R Z2566 u58 58)⟩,⟨⟨(R Z294 u69 69),Z3886,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1219,(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z551 79),Z4035,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1429,(R u121 Z2100 121),Z3211⟩,⟨⟨Z897,Z4116,Z897,Z897⟩,Z1558,Z2348,Z3517⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,(R u21 Z1078 21),Z1799,(R Z2618 u59 59)⟩,⟨⟨(R Z403 u80 80),(R Z3915 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1251 57),Z1957,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z647 79),Z4053,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1481 85),(R Z2166 u122 122),Z3321⟩,⟨⟨Z928,Z4143,Z928,Z928⟩,Z1592,Z2373,Z3572⟩⟩,⟨⟨⟨Z139,Z3795,Z139,Z139⟩,Z1128,(R Z1839 u44 44),Z2700⟩,⟨⟨Z455,(R Z3958 u60 60),Z455,Z455⟩,Z1326,(R u101 Z1999 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z717,Z4072,Z717,Z717⟩,Z1515,(R Z2219 u123 123),Z3375⟩,⟨⟨Z962,(R Z4166 u60 60),Z962,Z962⟩,(R (R Z1655 u80 80) u128 128),(R u112 (R u79 Z2417 79) 112),Z3618⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,(R u85 Z1170 85),(R u37 Z1874 37),(R u120 Z2792 120)⟩,⟨⟨Z502,Z4017,Z502,Z502⟩,(R Z1367 u59 59),(R u120 (R u112 Z2051 112) 120),Z3158⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4092,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1540,(R u37 Z2278 37),Z3456⟩,⟨Z993,Z1727,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),Z1770,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u79 Z334 79),Z3901,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1223 120),(R u37 Z1911 37),Z2850⟩,⟨⟨(R u79 Z557 79),Z4039,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1438,Z2112,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z903,(R Z4121 u60 60),Z903,Z903⟩,Z1571,(R u112 Z2358 112),Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3776,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z1809,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z408 1),Z3943,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z660 79),Z4058,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1488 85),Z2170,Z3328⟩,⟨⟨(R Z934 u81 81),Z4148,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u79 Z1598 79),Z2382,Z3578⟩⟩,⟨⟨⟨Z151,Z3816,Z151,Z151⟩,(R u21 Z1133 21),(R Z1844 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R Z1337 u122 122),Z2018,(R u57 Z3111 57)⟩,⟨⟨(R Z721 u80 80),Z4077,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1519,(R u112 Z2250 112),Z3408⟩,⟨Z970,(R u37 (R u1 Z1666 1) 37),(R u79 Z2424 79),Z3635⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3873,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1187,(R u37 Z1882 37),Z2796⟩,⟨⟨(R Z506 u76 76),Z4021,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1375,(R u112 Z2055 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z776 79),Z4100,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1544,(R u101 Z2304 101),Z3491⟩,⟨(R Z1013 u28 28),Z1734,Z2511,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1753,Z2551⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,(R Z1206 u56 56),(R u101 Z1892 101),Z2823⟩,⟨⟨(R u12 Z516 12),Z4027,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1392 u123 123),(R u57 Z2070 57),Z3193⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4106,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1549,(R u101 Z2320 101),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z1782,Z2598⟩,⟨⟨(R Z349 u69 69),Z3906,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1228 120),(R u101 Z1934 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4045,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,(R Z1446 u76 76),(R (R Z2140 u44 44) u58 58),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z920,Z4127,Z920,Z920⟩,Z1584,(R u112 Z2366 112),Z3560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z1815,Z2650⟩,⟨⟨(R u65 Z440 65),Z3948,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨(R u16 Z684 16),Z4064,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1501,(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨Z945,(R Z4156 u60 60),Z945,Z945⟩,(R u16 Z1614 16),(R u112 Z2409 112),Z3603⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,(R u85 Z1157 85),(R Z1865 u116 116),Z2753⟩,⟨⟨(R u12 Z474 12),Z3997,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1352,Z2044,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z764 79),Z4082,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1530,Z2257,Z3439⟩,⟨Z982,(R u101 (R u65 Z1698 65) 101),(R u112 Z2462 112),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3708,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1032,Z1757,(R Z2562 u58 58)⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,Z1216,(R u101 Z1898 101),(R u120 Z2837 120)⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,Z1424,(R u57 Z2083 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,Z1553,Z2336,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1796,Z2613⟩,⟨⟨Z395,Z3911,Z395,Z395⟩,(R u57 Z1242 57),(R u101 Z1939 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4050,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1470,Z2154,Z3317⟩,⟨⟨Z925,Z4132,Z925,Z925⟩,Z1588,(R u112 Z2370 112),Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3791,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),Z1822,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u65 Z447 65),Z3953,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z1996 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1511,Z2205,Z3353⟩,⟨⟨Z956,Z4160,Z956,Z956⟩,Z1637,(R u112 Z2414 112),Z3614⟩⟩,⟨⟨⟨Z174,Z3835,Z174,Z174⟩,(R u85 Z1167 85),(R Z1869 u116 116),(R Z2777 u56 56)⟩,⟨⟨Z491,(R Z4011 u60 60),Z491,Z491⟩,(R (R Z1364 u28 28) u59 59),(R u112 Z2048 112),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z769 79),Z4088,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1537,(R u112 Z2266 112),Z3446⟩,⟨Z989,Z1723,(R u112 (R Z2483 u80 80) 112),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u116 116),Z1762,(R Z2567 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,Z1431,(R u121 Z2102 121),Z3227⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1560,(R Z2351 u48 48),Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z1800,(R Z2620 u59 59)⟩,⟨⟨(R Z404 u80 80),Z3916,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1256,Z1958,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z648 79),Z4054,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1482 85),(R Z2167 u122 122),Z3322⟩,⟨⟨Z929,(R Z4145 u60 60),Z929,Z929⟩,(R u79 Z1595 79),Z2374,Z3574⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,Z1129,(R Z1840 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,Z1328,(R u101 Z2000 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z718 u80 80),Z4073,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1516,(R Z2220 u123 123),Z3378⟩,⟨⟨Z967,Z4167,Z967,Z967⟩,(R (R Z1656 u80 80) u128 128),(R u112 (R u79 Z2418 79) 112),Z3619⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,(R u85 Z1171 85),(R u37 Z1875 37),(R u120 Z2793 120)⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,Z1370,(R u112 Z2052 112),Z3166⟩,⟨⟨(R (R u79 Z773 79) u80 80),(R Z4097 u60 60),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1541,(R u37 Z2285 37),Z3470⟩,⟨Z999,Z1728,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3663⟩⟩⟩,⟨⟨⟨⟨Z61,Z3721,Z61,Z61⟩,(R u21 Z1050 21),Z1771,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u79 Z335 79),Z3902,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1224 120),(R u37 Z1913 37),Z2851⟩,⟨⟨Z558,Z4040,Z558,Z558⟩,(R Z1441 u76 76),Z2117,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z904,Z4122,Z904,Z904⟩,(R Z1577 u15 15),(R u112 Z2359 112),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3778,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),Z1810,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z417 1),Z3944,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1274 121),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z669 u69 69),Z4059,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2181,Z3331⟩,⟨⟨Z936,Z4149,Z936,Z936⟩,(R u79 Z1599 79),Z2394,Z3579⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3817,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1140 21),Z1846,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u12 Z470 12),Z3985,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1338 u122 122),Z2024,(R u57 Z3112 57)⟩,⟨⟨Z722,Z4078,Z722,Z722⟩,Z1521,Z2251,Z3432⟩,⟨Z971,(R u37 (R u1 Z1672 1) 37),Z2425,Z3637⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3874,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨(R Z507 u76 76),Z4022,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1384,(R u120 Z2056 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4101,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,Z1545,(R u101 Z2307 101),Z3495⟩,⟨(R Z1014 u28 28),Z1735,(R u121 Z2516 121),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
