import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2613013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 11342766215) (lf 14832771277) (lf 16040927409)) (node (lf 24740152582149) (lf 35737416622121) (lf 990910679573217428) (lf 140203706269886)) (node (lf 117108525670547) (lf 16845889723) (lf 123709890978005) (lf 3440961)) (node (lf 10478164998020038606868) (lf 106115557105825) (lf 1892579) (lf 3252619))) (node (node (lf 10000343173) (lf 1044931881915957384) (lf 7449731087) (lf 2056419)) (node (lf 1140973575) (lf 11879686313) (lf 999917878962077846) (lf 3178765)) (node (lf 7822230220957885309060) (lf 33538661785629) (lf 8265136760400524181660) (lf 3244363)) (node (lf 4228079639) (lf 5704818693) (lf 131407277777063) (lf 3539327))) (node (node (lf 11208302727) (lf 7315234853) (lf 6510223377) (lf 8523833403)) (node (lf 1543675923) (lf 1466515) (lf 6376104027) (lf 3440925)) (node (lf 963853893275631750) (lf 103915996946589) (lf 69825364418639) (lf 3424599)) (node (lf 123705863905425) (lf 127008023044231) (lf 893035) (lf 123155772080156))) (node (node (lf 22541666230281) (lf 3288719375) (lf 14430150867) (lf 139104127525053)) (node (lf 46732801122323) (lf 12819259543) (lf 68725718605909) (lf 3309867)) (node (lf 972865490711134344) (lf 140200686117051) (lf 1585320401457348688) (lf 3359079)) (node (lf 11611218085) (lf 12175328519692063703106) (lf 1957999) (lf 138551351017536)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 15503515783) (lf 15906480325) (lf 130857723297968)) (node (lf 9887797121271134789636) (lf 26941055115281) (lf 1761367) (lf 3195139)) (node (lf 117108525703317) (lf 1548349) (lf 121510733455517) (lf 3547567)) (node (lf 121506840682651) (lf 869299194305052832) (lf 15906414757) (lf 3375485))) (node (node (lf 11074117765) (lf 483375) (lf 16040730831) (lf 1859763)) (node (lf 96216999387271) (lf 106114751733905) (lf 119311441764505) (lf 3522833)) (node (lf 1677910023) (lf 106115557187765) (lf 53332690034775) (lf 3359055)) (node (lf 6375858199) (lf 13758931077) (lf 1044962122311188646) (lf 13087473688))) (node (node (lf 13355835527) (lf 12685025453) (lf 14027448465) (lf 17114816731)) (node (lf 12013707411) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3522847)) (node (lf 153933305790484) (lf 7084401006900703232156) (lf 123710025195735) (lf 3490139)) (node (lf 1008894837687255184) (lf 7047094343) (lf 2056427) (lf 138548935098396))) (node (node (lf 84122371432583) (lf 7449468943) (lf 14430134419) (lf 1139548160517701820)) (node (lf 29138736029701) (lf 11946737814) (lf 68725987057749) (lf 3277107)) (node (lf 3959660571) (lf 17114325179) (lf 193520556802128) (lf 3506535)) (node (lf 12148121765) (lf 1053962173398220994) (lf 69826438094895) (lf 14362001475)))) (node (node (node (node (lf 106662426886276) (lf 16644882534) (lf 106662426886276) (lf 106662426886276)) (lf 10920940888539839889416) (lf 1695823) (lf 129757943038128)) (node (lf 95118293082253) (lf 11215908654132681342992) (lf 1540282755446259734) (lf 3293443)) (node (lf 99516339626117) (lf 33539064504349) (lf 123709890928797) (lf 3375433)) (node (lf 121506840682645) (lf 581699) (lf 129757540286628) (lf 3506557))) (node (node (lf 13221798021) (lf 1532077) (lf 13893165199) (lf 2040024)) (node (lf 10035389073414974177288) (lf 1466419) (lf 136904298930389) (lf 3424537)) (node (lf 5838659591) (lf 139100906021045) (lf 69825498701911) (lf 3375445)) (node (lf 1288081174635397134) (lf 5839118407) (lf 7047274537) (lf 16644243480))) (node (node (lf 1122313) (lf 15906218149) (lf 15101206673) (lf 2072701)) (node (lf 14161207443) (lf 1387141674136010772) (lf 16846151899) (lf 3424553)) (node (lf 119307280507029) (lf 4362592315) (lf 140202833862863) (lf 3342685)) (node (lf 319523) (lf 1477237857751449668) (lf 1941709) (lf 16644374568))) (node (node (lf 92918464454789) (lf 12819226791) (lf 1531274456545771588) (lf 1720444884832075838)) (node (lf 46731190509573) (lf 4228358203) (lf 68725987057693) (lf 3506485)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 123709890896033) (lf 3309933)) (node (lf 1368103) (lf 7315529805) (lf 16040911023) (lf 2031811)))) (node (node (node (node (lf 1409392645) (lf 2031851) (lf 1409392645) (lf 1409392645)) (lf 128104447402121) (lf 5436465167) (lf 811091)) (node (lf 112710479093893) (lf 12953460911) (lf 122609976533143) (lf 3449251)) (node (lf 6641530511650192507012) (lf 68723839311925) (lf 139103053717709) (lf 3490121)) (node (lf 6936696433977169445004) (lf 1728707) (lf 13208364209916567371814) (lf 3408255))) (node (node (lf 1543626759) (lf 1417261) (lf 1712209) (lf 8523849851)) (node (lf 7674638247921714299016) (lf 1482931) (lf 1117012018962530456) (lf 3244315)) (node (lf 118207768879239) (lf 139101174472885) (lf 8523620447) (lf 3490133)) (node (lf 106113677893777) (lf 6912794631) (lf 15638257833) (lf 10469531676))) (node (node (lf 13745036271621) (lf 8707709976289488437388) (lf 6107603027) (lf 14020088513050138345532)) (node (lf 29138736029715) (lf 103366241173652) (lf 1810525) (lf 3162411)) (node (lf 720660063086346376) (lf 8523358271) (lf 1144037465621479630) (lf 3440993)) (node (lf 29139809902597) (lf 1477237857751449608) (lf 15906480301) (lf 13087801408))) (node (node (lf 756683911430455428) (lf 16040583343) (lf 1531274456545656852) (lf 140203773386943)) (node (lf 86321931657363) (lf 12819341499) (lf 68725718491165) (lf 3277117)) (node (lf 119859250946194) (lf 175926223011888) (lf 1013431976714698912) (lf 3309935)) (node (lf 56628003266567) (lf 5167947789) (lf 140203773452495) (lf 14227955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362173526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503532199) (lf 15906513101) (lf 15906709713)) (node (lf 24740957921293) (lf 26941189333009) (lf 972894631594852500) (lf 1148555359906676926)) (node (lf 117110136283283) (lf 12550824091) (lf 139103322218715) (lf 3473729)) (node (lf 10478164998020038557708) (lf 869299194305052832) (lf 15638225093) (lf 3449251))) (node (node (lf 11074084997) (lf 1044931881915941000) (lf 100949364644900102929432590) (lf 2056403)) (node (lf 3154255887) (lf 106114751766673) (lf 999917328870719638) (lf 3244301)) (node (lf 1237015) (lf 68723570810925) (lf 9298167940976811278492) (lf 3260747)) (node (lf 6375563287) (lf 11953868503918561476612) (lf 131407143297191) (lf 16644177936))) (node (node (lf 13355786375) (lf 7315365933) (lf 12396644407632502292496) (lf 17114833147)) (node (lf 1812127763) (lf 12550824083) (lf 6241869851) (lf 3490077)) (node (lf 1253401) (lf 139100905971885) (lf 6376054863) (lf 3473751)) (node (lf 123708011454617) (lf 963883583311200390) (lf 909419) (lf 126454307012636))) (node (node (lf 1677860873) (lf 7449485359) (lf 14698586323) (lf 139105000063196)) (node (lf 15944596496389) (lf 12819161239) (lf 51133398294557) (lf 3326251)) (node (lf 972865490711117960) (lf 12953575599) (lf 193520556818524) (lf 3408231)) (node (lf 99517145063557) (lf 1695949) (lf 69826438291535) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 16644833376) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 15906611405) (lf 1071986469257216176)) (node (lf 86321394720901) (lf 35737416605713) (lf 1540282755446358086) (lf 3227907)) (node (lf 99516071190661) (lf 35738222026805) (lf 139103053766813) (lf 3178821)) (node (lf 86322065875085) (lf 106115624206496) (lf 129757943185604) (lf 3391869))) (node (node (lf 13221601413) (lf 876603) (lf 14027448463) (lf 1728691)) (node (lf 113811198713999) (lf 12953460905) (lf 136904298930391) (lf 3178773)) (node (lf 5838675991) (lf 106115557187741) (lf 69825498701915) (lf 3457359)) (node (lf 1288081172219478030) (lf 14295801989) (lf 1071984270166769830) (lf 116558433779736))) (node (node (lf 11208417415) (lf 15906250925) (lf 15101206733) (lf 17114816699)) (node (lf 14161191059) (lf 1387141674136125460) (lf 14967087323) (lf 3227941)) (node (lf 1261021641035644936) (lf 9298023808194401697964) (lf 140202833862875) (lf 3178845)) (node (lf 1008911880453062808) (lf 5436399625) (lf 1941613) (lf 139648446742556))) (node (node (lf 92918464454791) (lf 11879702695) (lf 14698569875) (lf 139104060407996)) (node (lf 46730922074117) (lf 12752044182) (lf 53332555767837) (lf 3375413)) (node (lf 6107144219) (lf 17114325167) (lf 123710025212065) (lf 3539303)) (node (lf 11611185285) (lf 1679437) (lf 13503516619794991923246) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 5436465223) (lf 1007715)) (node (lf 112710479126669) (lf 106114751783081) (lf 119311441748119) (lf 3326211)) (node (lf 117108525670533) (lf 68723570860085) (lf 139103322218701) (lf 3408201)) (node (lf 121506840682637) (lf 680003) (lf 129757942939812) (lf 3539325))) (node (node (lf 1105927) (lf 1925293) (lf 16040845519) (lf 16712007896)) (node (lf 10035389090457605750792) (lf 3959857203) (lf 123709622493337) (lf 3473689)) (node (lf 10268893331) (lf 139100906021021) (lf 6510338135) (lf 3391829)) (node (lf 88521223381137) (lf 6912860231) (lf 1908967) (lf 138548666662936))) (node (node (lf 22541666164743) (lf 12684992653) (lf 1008921229322190992) (lf 1711436586065690716)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 14967070875) (lf 3457321)) (node (lf 119307817394327) (lf 69823350956091) (lf 140202699612375) (lf 3318163)) (node (lf 417827) (lf 1477224662940811272) (lf 1941677) (lf 117659824472116))) (node (node (lf 92919001325701) (lf 11745419407) (lf 1531274456545771540) (lf 1720444884831944766)) (node (lf 46732801187861) (lf 4094124059) (lf 68725718556749) (lf 3522869)) (node (lf 102265051635858) (lf 175926223028284) (lf 1013431976714764496) (lf 3211631)) (node (lf 25841275035655) (lf 5436448781) (lf 17114718415) (lf 16912449603)))) (node (node (node (node (lf 2483134469) (lf 16912449643) (lf 2483134469) (lf 2483134469)) (lf 792726454291169416) (lf 6375989319) (lf 811059)) (node (lf 112711552966797) (lf 11879702673) (lf 999917878962176198) (lf 3514795)) (node (lf 7822122132367603810436) (lf 35738221912093) (lf 121510330736797) (lf 3539273)) (node (lf 8117288054694580748428) (lf 1859779) (lf 13208337187768711561254) (lf 3441023))) (node (node (lf 4764917767) (lf 3288703013) (lf 6510223439) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 1117015867454570648) (lf 3277083)) (node (lf 14429659287) (lf 106115557073053) (lf 69825364451415) (lf 3539285)) (node (lf 123705863938193) (lf 56630687948871) (lf 2040041) (lf 13087506460))) (node (node (lf 22541666164741) (lf 1433647) (lf 5704933395) (lf 1711436585126035516)) (node (lf 46730922074131) (lf 99517749035156) (lf 53332555817045) (lf 3195179)) (node (lf 7969714099905612644488) (lf 8523341883) (lf 1144036915530088654) (lf 3490145)) (node (lf 10773132750418740527108) (lf 1477237857751433224) (lf 16980484301) (lf 126456722931776))) (node (node (lf 756688309476966532) (lf 16040452239) (lf 119311307415701) (lf 140204511707358)) (node (lf 99516071190675) (lf 12685107379) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 1286173) (lf 106115691421873) (lf 1013431976446263456) (lf 3342703)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 140203773452463) (lf 16644735060))))) (node (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 14027432077) (lf 15906513073)) (node (lf 42333143965709) (lf 35737416622097) (lf 990909030104334484) (lf 3162371)) (node (lf 86321931657349) (lf 16845856923) (lf 123709890977949) (lf 3506497)) (node (lf 88521223397525) (lf 106115624304816) (lf 15906660549) (lf 3187075))) (node (node (lf 13221568645) (lf 385069) (lf 14027448519) (lf 2056371)) (node (lf 5301739535) (lf 12953460909) (lf 123709622509781) (lf 3211535)) (node (lf 1677910035) (lf 68723570810909) (lf 9298154428528259072156) (lf 3293515)) (node (lf 4228046863) (lf 14295867589) (lf 1071984270166999238) (lf 85772107743256))) (node (node (lf 10134610055) (lf 7315234829) (lf 15101206735) (lf 16980599003)) (node (lf 10134659219) (lf 1482805) (lf 6376087635) (lf 3522845)) (node (lf 1261021641035644936) (lf 139100905971869) (lf 8523604055) (lf 3490135)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 1007723) (lf 10469859356))) (node (node (lf 2751602697) (lf 4228243471) (lf 14295916691) (lf 139105000063164)) (node (lf 29139004497941) (lf 12752142502) (lf 68725718605853) (lf 3178801)) (node (lf 1269787) (lf 17114341567) (lf 1585320401457348688) (lf 3424615)) (node (lf 12148088997) (lf 1794253) (lf 69826438291503) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 139653010145376) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 14832738445) (lf 130857723101360)) (node (lf 95117487743109) (lf 35737416572945) (lf 1540282755446358038) (lf 3252619)) (node (lf 117108257235077) (lf 35738222026781) (lf 123709890928845) (lf 3227973)) (node (lf 103914386186381) (lf 106115489988768) (lf 129757943185572) (lf 3416479))) (node (node (lf 11074183301) (lf 10994736881380318609442) (lf 14966972615) (lf 137454121795762)) (node (lf 113261375774854) (lf 11879653521) (lf 123709622509721) (lf 3375385)) (node (lf 47830433718279) (lf 139101174472891) (lf 6510338139) (lf 3178833)) (node (lf 1288081174635429910) (lf 954875284410613892) (lf 1071983720075411622) (lf 117657945423896))) (node (node (lf 13355901063) (lf 12684992677) (lf 123709085556881) (lf 16846119099)) (node (lf 10403111059) (lf 1387137825643986964) (lf 16846135515) (lf 3227943)) (node (lf 153933305790472) (lf 9298010295745849426076) (lf 123710025162959) (lf 3277149)) (node (lf 1008911880453062800) (lf 5436383241) (lf 1639370194860736556) (lf 2031651))) (node (node (lf 92919001325703) (lf 12819243183) (lf 1744981) (lf 2089087)) (node (lf 46732801155093) (lf 104465551376534) (lf 68725987057741) (lf 3391797)) (node (lf 10404369013426366930962) (lf 1144019871287689390) (lf 123710025179297) (lf 3178861)) (node (lf 12148056197) (lf 5436448837) (lf 17114718439) (lf 15435874371)))) (node (node (node (node (lf 872488965) (lf 139653412798566) (lf 872488965) (lf 872488965)) (lf 10920940892388331913224) (lf 6376005711) (lf 1007699)) (node (lf 112711552868493) (lf 11879702697) (lf 122610110881991) (lf 3350935)) (node (lf 117110136348821) (lf 35738221977645) (lf 123709890863261) (lf 3424585)) (node (lf 121508719763613) (lf 1614019) (lf 1892455) (lf 3359103))) (node (node (lf 1006706695) (lf 1532079) (lf 14966972559) (lf 16712007896)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 136903762026649) (lf 3490073)) (node (lf 118207768879251) (lf 106115557138605) (lf 69825498701903) (lf 3424597)) (node (lf 106113677893785) (lf 6912925767) (lf 15638257833) (lf 98966515908636))) (node (node (lf 1677795335) (lf 15906349229) (lf 1728595) (lf 1711436586065690684)) (node (lf 1220629) (lf 103915996881045) (lf 16846119067) (lf 3506473)) (node (lf 119307817394325) (lf 4362592303) (lf 140202699579599) (lf 3375457)) (node (lf 1351717) (lf 12101532530699875680264) (lf 16980484301) (lf 16644472884))) (node (node (lf 92919001391241) (lf 16040452263) (lf 1531270608053633044) (lf 1720444884026638398)) (node (lf 46732801122309) (lf 4228341787) (lf 51132995575837) (lf 3359035)) (node (lf 119857237680274) (lf 1441187619047702576) (lf 8302034753247350751392) (lf 3244399)) (node (lf 56628003282983) (lf 6241755205) (lf 17114718383) (lf 117661971955796)))) (node (node (node (node (lf 4630814725) (lf 16913465468) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 7449731143) (lf 679987)) (node (lf 774704907479523460) (lf 106114751766697) (lf 999917878962176150) (lf 3547567)) (node (lf 7822230220957885309074) (lf 68723839311917) (lf 139103053717661) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1613893) (lf 13208364209916567142438) (lf 3473791))) (node (node (lf 9597689991) (lf 4094042157) (lf 6510223437) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 1117015867454554264) (lf 3326235)) (node (lf 14429642899) (lf 139101174472877) (lf 6376087639) (lf 3359063)) (node (lf 123708011454621) (lf 56630687883271) (lf 1908905) (lf 116558702215196))) (node (node (lf 1677795333) (lf 3288719399) (lf 6107619411) (lf 139105067180253)) (node (lf 29139004465171) (lf 846776247694688404) (lf 68725987057755) (lf 3244331)) (node (lf 972865490711134356) (lf 8523341871) (lf 1843297) (lf 3514795)) (node (lf 99517413531813) (lf 647245) (lf 16980484269) (lf 15772155968))) (node (node (lf 1155085) (lf 8781505959783715618958) (lf 121510330671253) (lf 140204511707326)) (node (lf 117108257235091) (lf 12685107355) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 51129237069845) (lf 106115691421857) (lf 1013430876934635680) (lf 3482023)) (node (lf 11745435815) (lf 7315496973) (lf 9372022478413690945710) (lf 138552693194836))))) (node (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 14832738501) (lf 130857723298000)) (node (lf 9887797121270329483268) (lf 35737416605737) (lf 990910679573102740) (lf 3187075)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 139103053766869) (lf 3522881)) (node (lf 103914654638235) (lf 106115624304800) (lf 15637979301) (lf 3219847))) (node (node (lf 10000375941) (lf 483373) (lf 14966989007) (lf 1859795)) (node (lf 9961593105863934074886) (lf 11879686289) (lf 136903762043093) (lf 3457297)) (node (lf 47830433718291) (lf 95509714816837451367415836) (lf 1826911) (lf 3342667)) (node (lf 6375530511) (lf 117111747289221) (lf 1071984270166999206) (lf 98966247473176))) (node (node (lf 11208351879) (lf 11879686309) (lf 123709085573265) (lf 16980598971)) (node (lf 10403094675) (lf 33538661720085) (lf 6376087579) (lf 3359007)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 8523604047) (lf 3539287)) (node (lf 864779649611399312) (lf 5436399685) (lf 1958123) (lf 16644276252))) (node (node (lf 2751668233) (lf 7449600047) (lf 14698602707) (lf 139104999932092)) (node (lf 46731190542357) (lf 12752142486) (lf 53332555767885) (lf 3211569)) (node (lf 1946378259) (lf 140200686117039) (lf 193520556818512) (lf 3457383)) (node (lf 11342749829) (lf 1794255) (lf 61029808201775) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 130857454665904)) (node (lf 112709673787525) (lf 11215841098488869093392) (lf 1540278906820018198) (lf 3260675)) (node (lf 117110136316053) (lf 68723839311931) (lf 139103322218709) (lf 3342661)) (node (lf 103914654638229) (lf 565315) (lf 127558517031076) (lf 3441021))) (node (node (lf 13221666949) (lf 1433773) (lf 16040714439) (lf 2040040)) (node (lf 1187857) (lf 12953460881) (lf 136903762043033) (lf 3408153)) (node (lf 5838659603) (lf 103916399665309) (lf 53332690001999) (lf 3342673)) (node (lf 1288081174635429902) (lf 1630279) (lf 1908841) (lf 15771828248))) (node (node (lf 13356032135) (lf 11611185293) (lf 14027432081) (lf 9372081034554964132026)) (node (lf 12013723795) (lf 11363464594523139899412) (lf 14832853147) (lf 3375401)) (node (lf 153933305774088) (lf 1564735) (lf 140202833862871) (lf 3293533)) (node (lf 303139) (lf 7047094281) (lf 2072813) (lf 117659019165736))) (node (node (lf 84122371432581) (lf 16040468655) (lf 51132995510293) (lf 1720444884832075870)) (node (lf 29139004465157) (lf 1531963) (lf 53332555702301) (lf 3424565)) (node (lf 102814874558611) (lf 1581121) (lf 123709890961569) (lf 3244397)) (node (lf 810742502202318980) (lf 6241787981) (lf 16040911055) (lf 2031683)))) (node (node (node (node (lf 4630585349) (lf 2031723) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 7449747535) (lf 1007667)) (node (lf 95118293049477) (lf 106114751783057) (lf 122610110881943) (lf 3416479)) (node (lf 117110136283269) (lf 35738221977629) (lf 139103322218653) (lf 3457353)) (node (lf 103914386137229) (lf 1630403) (lf 13208364209916567371846) (lf 3383707))) (node (node (lf 1543577607) (lf 128655344124076) (lf 16040714383) (lf 2056315)) (node (lf 7674566190327676371080) (lf 11289668610479358230546) (lf 1117015867454570708) (lf 3522841)) (node (lf 10268893319) (lf 106115557138589) (lf 6510338127) (lf 3473749)) (node (lf 123705863938201) (lf 5839052807) (lf 16712016103) (lf 105563585773596))) (node (node (lf 2751537159) (lf 15906218125) (lf 5839167571) (lf 1711436586065559612)) (node (lf 15944596496403) (lf 103366241173668) (lf 9224371956933029675162) (lf 3522857)) (node (lf 119307280490633) (lf 69823350956079) (lf 1008928926708973774) (lf 3408225)) (node (lf 29140078370853) (lf 1477237857080344584) (lf 16980484269) (lf 138550545711156))) (node (node (lf 684626317392527492) (lf 12819226767) (lf 12544200348022960848916) (lf 14093884496544365527102)) (node (lf 83418980732527781374738436) (lf 94905178124558541550665754) (lf 68725718556701) (lf 3391803)) (node (lf 119859250954395) (lf 175926223028272) (lf 1013431976714764448) (lf 3285391)) (node (lf 56627600613383) (lf 7315497029) (lf 16040714415) (lf 126458065109076)))) (node (node (node (node (lf 9463472261) (lf 17047683198) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 7449862223) (lf 1666398938913718322)) (node (lf 918828892453707908) (lf 97318390276241) (lf 972895731106496662) (lf 3383707)) (node (lf 7822230220957683957892) (lf 68723839311901) (lf 139103053652125) (lf 3195211)) (node (lf 8117414157133615890572) (lf 5704884293) (lf 13208364209366475784230) (lf 3506559))) (node (node (lf 10134560903) (lf 7315267629) (lf 5436448785) (lf 8523833435)) (node (lf 7674638256168252833928) (lf 1532083) (lf 1794139) (lf 3391773)) (node (lf 14429642887) (lf 139101174472861) (lf 8523604059) (lf 3408215)) (node (lf 106113677861009) (lf 127008023109831) (lf 16712016041) (lf 117658213859356))) (node (node (lf 2751537157) (lf 4228259887) (lf 5839151123) (lf 139105067049149)) (node (lf 46731190509587) (lf 103366241058964) (lf 53332555816989) (lf 3260715)) (node (lf 972861642219094152) (lf 12953575611) (lf 1585320401457348688) (lf 3539297)) (node (lf 95119098552453) (lf 745551) (lf 15906480301) (lf 16644571200))) (node (node (lf 15944059559941) (lf 1450033) (lf 990910679573217476) (lf 140204511576254)) (node (lf 99516339626131) (lf 16845873339) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 33537050976269) (lf 106115691323553) (lf 1859683) (lf 3359091)) (node (lf 96218610196615) (lf 14027432133) (lf 16040960177) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1a410c3b50915 0xc2418b86690a3a 0x1ac43c187589047 0xb9a413c563104b) (w 0x18e433948298572 0x20b622b848c9057 0x20be126824f0331 0x20c6329861508e1)) (q (w 0xd861b08367046d 0x1242419c6150ce5 0x20d6356869f0e7a 0x20e62998837829a) (w 0xb2a41dc5330921 0x1e5c39e483d81da 0x1e2a420c711107f 0x21163ab88438f1a))) (q (q (w 0x21262b188478ca6 0x19ea425c6290b4d 0x173c331484d8c46 0x5ca428c645109f) (w 0x5e2063c185018e 0x6160cd819f05fa 0x1234429c83f0d59 0x215e30e848c90ab)) (q (w 0x198a42cc6230901 0x115c239485b8c86 0x217e3cb879490bb 0x195c33988618f12) (w 0xb2a431c6390a8a 0x187418b886581ca 0x21a6095883a90cf 0x1afa435c5cf0fad)))) (q (q (q (w 0x190c33346bf8f1a 0x1cf43cb873090db 0x21c63c686fe90df 0x21b238fc7870e3d) (w 0x1e5c3aa48738672 0x159c43bc79510eb 0x1a7c3bf861e90f3 0x1dfe3c186ee8c3f)) (q (w 0x1d5c43dc78d0e65 0x21d643a873c90fb 0x1c143adc75d0eb5 0x1bb2440c56710ff) (w 0x1e0c39a488390e2 0x19ba443c6c1110b 0x1e4432b48898c2a 0x223643e85609117))) (q (q (w 0x1bf2447c6430cc9 0xa7411b48918f2e 0x2256155838c9127 0x225e3ea810f0ff5) (w 0x199244cc5cf0cd5 0x1a6c361489b8c4a 0x1b843a987248d87 0x8da44ec22d07c2)) (q (w 0xba244fc5c70bea 0xaac1c248a18402 0x22960ee82de9147 0x1b8a453c3390ccd) (w 0x1202371c22d0d2a 0xd9417348a988c2 0x22b610082ea9157 0x8da457c3450ccd))))) (q (q (q (q (w 0x147424048b18c8e 0x22d615c82d89167 0x1bb245bc247046d 0x1fc400848b98f1a) (w 0x22ee2ea866a8fe3 0x1d7437848bd8a3e 0xb62460c739117f 0x7f417548c3868a)) (q (w 0x231e1b48236918b 0xddc3cac8910f29 0x232644183789123 0x1d82465c75d0e71) (w 0x18fc33947618f2e 0x233e2e78606919b 0x135a468c62b05d1 0x144c2b948d38c8a))) (q (q (w 0x235e30e847491ab 0x22ba370c6e10459 0x10bc2fe48af8a2e 0x236e155838a91b3) (w 0x23762eb82a10c21 0xe32461c2b91185 0x1e3a46fc1b5067e 0xb443bfc6570efe)) (q (w 0x238e278865691c3 0xe0a430c8610ca9 0x1e2a472c27104d6 0x239e1b9887190e2) (w 0x23a636887830e01 0xb2a326c64d0c59 0x1c7c3b948eb8c3a 0x1d0238fc5eb07c2)))) (q (q (q (w 0x23b63cd87418f06 0x1c52477c35906ed 0x23c63ac87158f06 0x23d62b388f387b2) (w 0x1a2a47bc6430cf5 0xc36e88f98f02 0x23f61a1823691f7 0x23f2368c7830da1)) (q (w 0x23e439048fd8662 0x157a47cc3e10006 0x211432b4847908e 0xb6a480c56911ff) (w 0x14c424549038572 0x1ccc3c68712920b 0xccc1a38236920f 0x242e43b86729213))) (q (q (w 0x24361ac85390ace 0x1d12349c6950d25 0xafc11b46958eba 0x1a7c3aa85628e8b) (w 0x1cf6245869f8e7a 0x11ca487c4e908ae 0x195a488c4eb01e6 0x21142b449138c72)) (q (w 0x24561af8386908b 0x245e2b1887f06e5 0x195a48cc5d10b15 0x220c1b9491b91ce) (w 0x17641f448838596 0xe5c3078609084a 0x247e47f8562923b 0x2486307824b0c0d)))))) (q (q (q (q (q (w 0x1952491c64b046d 0xc641bc887190e2 0x249e212860e924b 0x1c6241cc12b1071) (w 0x1a7435b47198eba 0x1ed2494c14f0d6f 0x22143c747b581ce 0x195c30a84729257)) (q (w 0x1a6c3c78739125b 0x1a6e37786f10d32 0x1a2e346868b0005 0x187434c873508e5) (w 0x1a6c32b82cb0f1e 0x11cc43789048d1b 0x9ac1c2469988ae 0x187423946ef84e2))) (q (q (w 0x209c0a74739859a 0x24be0338539104f 0x532498c5390ac5 0x119c326493380c2) (w 0x3b418c868c8c9b 0x81c3a282e6926b 0x24e606a8478926f 0x1b5a49dc2b905ad)) (q (w 0x24f610986d78d3a 0x8b234ec69d0de5 0x172c32946f391f6 0x24fe0f4893a91f7) (w 0x185c4a0c69b0595 0x24d418c80ed1287 0x1b7636e822c926b 0xf5a4a2c92b08e5)))) (q (q (q (w 0x1c841f0494780ce 0x252619482368e43 0x252e1a0832f046d 0x195a3eec7dd0f6e) (w 0x1e2c238894d8c2a 0x16324a7c6970e66 0x1e3435749518b9e 0x235c16649538dda)) (q (w 0xb624aac6ed0e66 0x1e344aa4957805a 0x256612682d892ab 0x1c5a4adc0ed0599) (w 0x3b43da47178efa 0x257648384748f6b 0x15a24afc08b033d 0x16324b0c14f104a))) (q (q (w 0x185c33949638bba 0x259e43d86ae92cb 0xa4b4c4e708e1 0x1b4a342c6870d0a) (w 0x1b4e35986878efa 0x158a4b5c12b0291 0x14c4487496d89d6 0x25be0918490921f)) (q (w 0x522491c5c91245 0x25ce239897192ce 0x11c24bac96708e5 0x1e0c3584977873a) (w 0xc1a4bcc7010d63 0x1a7c482497b857e 0x190c33e469f8a62 0x25fe02e814e92fb))))) (q (q (q (q (w 0x163a4c0c39d07a5 0x25e40a649838756 0x5324c2c06706f2 0x3a40a7498780ce) (w 0x262e04880ba9313 0x263616586170cad 0x1a5e34b86ed0f16 0x1bb635a88bf0595)) (q (w 0x159a3c5c067106d 0x121a45fc49110ea 0x1bc44c6498f8756 0x21fc2b4498d8f22) (w 0xc9407989409323 0x264e192891e9283 0x18b24cac4610939 0x122a181c3050606))) (q (q (w 0x14cc39e43058e82 0x266617e834a932f 0x25224cdc28d06f1 0x11842414949866a) (w 0x267e18f8378933b 0x19ca4a0c4f71281 0x1a324d0c54506b2 0x195a4d1c32509ee)) (q (w 0x3cc27b885d1256 0x100c30449a5864a 0x9cc05649a78c1e 0x26ae03382129353) (w 0x26b62cb86130ced 0x26be1da85450921 0x123c4d8c6190b2d 0x26d627b885c9367)))) (q (q (q (w 0x16ec31749b781ce 0x26ee25586309373 0x51a4dec6290b21 0xa641c549bf90a6) (w 0x270e27b84729383 0x27160b4816b1139 0x18ba4e3c4b10c61 0x8c41b645b78b6e)) (q (w 0x140a049c9845e 0x241c1ed49cb800e 0x27362a6849a920f 0x255e15c89571275) (w 0x19fa4e7c13d0fe1 0x127a4e8c3650a9e 0x207a4e9c4a30ada 0x21bc23949d58a8a))) (q (q (w 0xcec11b49d7905a 0xa9411b49d98656 0x2776152838c93b7 0x195a4bac975028d) (w 0x13c1744945928a 0xb43f849df809a 0xae416c893b018a 0x178c2f2889c93c3)) (q (w 0x279630c859a93c7 0x82a420c84107ad 0xba417389df04e2 0x123a4f3c13b093e) (w 0x115c1da885d10de 0xe341b189d890df 0x276448a49e98716 0x27a41528299046e))))))) (q (q (q (q (q (q (w 0x27ae14c8948922b 0x19624eec33513b9 0x1df43b349ed9256 0x11142a6857a8ecf) (w 0x1524282857693df 0x27ce05189c493e3 0x59c05080a30de5 0x2860d681b102d2)) (q (w 0x27d62f083af0b59 0xd9433e85a105c9 0x584010815c8b43 0x27e626c848693ef) (w 0x276a4fdc26b0715 0xe1c1c6835f06c6 0x27f610382e493b7 0xb924ffc35f046d))) (q (q (w 0x15bc24e4a0186ca 0x281625289949407 0x22da503c5cf0cc9 0x10c2d448b784da) (w 0x282e08784829413 0xb5a506c3611381 0x17b433d4a0f8c52 0x282e2308a0a9423)) (q (w 0x16a2349c6930005 0x1642509c5810b66 0x27ec1724a158496 0x82417449fb86c6) (w 0xe2c1b18948942f 0xbe41b64a19871a 0x122c0d181809437 0x1e343c1873f0d82)))) (q (q (q (w 0x218a360c7330e6a 0xdac463473386b2 0x231e0f682da8e6b 0xba250ec5e10cf9) (w 0x287e15c882904e2 0x286a510c647046e 0xb6a50dc829143e 0x153c24e495992b2)) (q (w 0x25764ae83d69447 0x289618f84f70e65 0xdd4383c7090e0d 0x9ac1754a278f42) (w 0x28ae39a88289453 0x15144d088ed0919 0x286c16c4a2d8c72 0x9443354a1b8572))) (q (q (w 0x28c61b28828945f 0x19f2519c3b507ad 0x12c1724a359246 0x1d963c18764946f) (w 0x27023c1c50f0901 0xcf4196823706c6 0x28ee13789229473 0x28f619e832d046d)) (q (w 0xd3251fc0f31385 0x25f21a6c22f046a 0x19f2520ca3d04de 0x16042d24a438c4a) (w 0xd8c514838a948b 0x275e22b89d69453 0xc163cd85450609 0xd6431c8a271341))))) (q (q (q (q (w 0x1b2638486c8944f 0x19c2430c8611055 0x18e44d04a478c72 0x19fc2fa89229493) (w 0xd644484a4b8d02 0x27ac4ed4a4d9492 0x18842c849eb9432 0x26a2527c6631433)) (q (w 0x172432749a9808e 0x17f62e385fc8b93 0xf0a1e2c3970789 0xe541d643c3872e) (w 0x171e2e388d8875b 0x1732327c4a91415 0x7440fd45cd8b82 0x74e0e982b683a3))) (q (q (w 0x17aa0fdc38f0745 0x73c0ed42b78b86 0x76e09589ae839f 0x268a119c2331239) (w 0x13c44c943a381e6 0x23662e189e28bd7 0xa348c6910005 0x1a3c00146898d12)) (q (w 0x1a3e36c822c8007 0x8b236cc6db0459 0x1ba40e9422d8dbe 0x1b6e37a82f683a7) (w 0xf8217bc6f705ed 0x1c8c1f046df8e3a 0x1bd639283e08dd3 0x108a1f0c72707c1)))) (q (q (q (w 0x1cac21146f78e52 0x13263a484c88847 0x1b6a363c7970d8d 0x1e5c37b46db8f2e) (w 0xbde3c682f68def 0x108a353c77d0d4d 0x1d7435a44238efa 0x13263ae84c88d6b)) (q (w 0x1aa2362c7090d89 0x1e1434746a98e12 0x1b7e3c286de8d1f 0x1b62344c7870d11) (w 0x1e0436546d98f0e 0x1b363c086cc8d97 0xa384c7810e19 0x1ddc11640038eee))) (q (q (w 0x1ba63bb86e8845b 0x1a42386c7530e9d 0x1d4c37a46918ea6 0x1af637d86bc8deb) (w 0x421ccc3990021 0xe5c0084395872a 0xe6e1cd8010872f 0x4237dc7e70021)) (q (w 0x1fac008471d8fb2 0x1c963d480108e47 0xfa2008c7bb0021 0x241f4400f801e) (w 0x3600683e88013 0x29021f4c93705d5 0x4cc38e437b86f6 0xacc3794727826e)))))) (q (q (q (q (q (w 0xb2c0ec8729856a 0x3c3f8472b85a2 0x1d2640c8009001a 0x1d3e09b81330729) (w 0x1d4e09b81330fe1 0x21ba3aec2030b51 0x3cc1928a3f0d82 0x1b0627b83b508ae)) (q (w 0x1dde2e8844b0c0d 0x1a2a3bec73505cd 0x1234248845f076e 0xae40f182da8f03) (w 0x1e16222857283c7 0xda445b47878aa2 0x212c110821f05ca 0x1e3610185ed0b72))) (q (q (w 0x2940d689f30361 0x80c2d347978362 0x1ea62de85810bda 0xe2a3ddc2491475) (w 0x28f41bd87d986ce 0x1f9e46482c886f7 0xe1c14b82a313fd 0xd8c1c547eb871a)) (q (w 0x1fac51e82971193 0xdee1bd83868fd7 0x2d248ec439017d 0x11e249bc26d04ee) (w 0x264e0a7896792ce 0x22e443d88d70595 0x199c12588b091af 0x250c346424b8cd6)))) (q (q (q (w 0x22c625386308d1b 0x1bce0fa81f70de5 0x8da4a1c6430cfd 0x23324d1c2a3052e) (w 0x188c24f48cd8a56 0x278e071814e935f 0x19ea4f9c52d0ac5 0x1e8a4ffc5e10a4e)) (q (w 0x158a505c8191346 0x14ac4668a3b90ee 0x14ac2b14a4189b6 0x27ca529c4db14a3) (w 0x4940a44a5589b6 0x20cc2394a5781b6 0x1d5c3aa887b10be 0x154c3a44a598ac6))) (q (q (w 0x25f44a1843314b7 0x297e323866694bb 0x8b6193822d0df1 0x1d22193c4df14a1) (w 0x223c333840b0a0e 0x35c34846f98c86 0x298604880b494a3 0x532531c35b0ce5)) (q (w 0x1ab2532c0530252 0x1b240d64a6790be 0x17143294a698f42 0x29b631e865694d7) (w 0x19c24e7c13f139d 0x53a537c25f04c6 0x1b7c3964a7181aa 0xe1419a8a4a8e5b))))) (q (q (q (q (w 0x186c2cd4a7386ca 0x29ae2e08a6a94eb 0x29b211ec23d0cb5 0x3ac0a74a77861e) (w 0x107c2cb4a7980b6 0x22d220dc41b14f7 0x17b43074a7d8672 0x29fe21d87208c1f)) (q (w 0x13fa540c3391275 0x1a2c3a680db01ae 0x199a541c7210dd2 0x19043394a858c4a) (w 0x11842424a8786a6 0x2a2e03383d89513 0x14d42b384170cdd 0x2a3e0188394951b))) (q (q (w 0xdca548c067029d 0x8f2549c30f06a2 0xd541bb423d847e 0x2a5e35a8148952b) (w 0x2a3254cc5ed0b55 0x4542424a9b8c26 0xd3c3394a9d88c2 0x2a860d48562953f)) (q (w 0x19c23bac775056d 0x14b41f04aa38c82 0x120c2038522954b 0x2a9e2f988f68a47) (w 0x2aa61a185d7111d 0x2aae37a87710b99 0x5323bdc77b056d 0xa1c3704aad904a)))) (q (q (q (w 0x81c2d34aaf8502 0x45445a4ab18be2 0xa945254ab3866e 0xe12539c36514e6) (w 0x23c41ed4ab586c6 0x217c33948f18ace 0xc244894ab78dfa 0x2aee31086829573)) (q (w 0xdca55ec9cf0939 0x11842514abf8e0e 0x2b0e47985689583 0x2a2255bcab706e5) (w 0x1d7c1ce86b714e2 0x2272538c56711e2 0x1c041b94a87950e 0x25e40a74ac58d62))) (q (q (w 0x2b2642f8674958f 0x2b2e1bb87950ce9 0x2b2a566c6470cd1 0xd845254acf86b2) (w 0xa641b08a3495a3 0x17843374a35854a 0x2b562f7874895a7 0x1992473c8e71225)) (q (w 0x28ec4154ad78c8e 0x23f42eb86649477 0x29e43454ad9846e 0x84a532ca6514ae) (w 0x18e448f41f383e6 0x169a56ec53915b7 0xc7c48d4adf8c42 0x21c41b9491b89e2)))))))) (q (q (q (q (q (q (q (w 0x14d429586f490e3 0x2b8e474837095c3 0x1202564cac90ea9 0x158a572c461094e) (w 0x1b4c0a64ae790fe 0x2ba635881448da7 0x2962575c4e90ac5 0x13c42b14aed89d2)) (q (w 0xa9414c823695df 0x2bce0c8811a95e3 0x20960a788250acd 0x11ca57ac2af0719) (w 0x2bde2b1887d90fa 0x1daa57cc4690731 0x21dc3374afb8d6e 0x18e43374afd8ac6))) (q (q (w 0x2c06049819e95ff 0x216a581c5f50cf9 0x2b3a582c5d50a32 0x11f416e4acf8a72) (w 0x2c1e1428a9488fb 0x2c2621d85370acd 0x165a20dc41b0acd 0x106c585c4170826)) (q (w 0x2f400f80ba8837 0x2c3e0fe82e4961b 0xf12588c5530935 0x12641e14b13885e) (w 0x18c224cc04d085a 0x11042b34b15895e 0x2f400f809e962f 0x1140564b198176)))) (q (q (q (w 0x15ac3334045886a 0xdee1b2837a9637 0x28d251cca3913b5 0x10c1e24a358bda) (w 0x28260208a08963b 0x123258fc5d10b25 0x1272590c56310ea 0x17fc4474b238276)) (q (w 0x25f42fa8a3d070a 0x14e431c85ea8bff 0xfe61fc81828bd7 0x247a592c5d70cd5) (w 0x21ec51f83250c2a 0x2c9e27485630eae 0x13c13a85a30415 0x4ec468849e9653))) (q (q (w 0x2cb621683c49657 0x16ec31a4b2f893a 0x27741b083869663 0x247c30a8b209667) (w 0x2116422865a966b 0x16324f2c9e51041 0x2f259bc5d303d2 0x14cc2b34b398872)) (q (w 0x2cf62c0858c9677 0x127a59fc83f0919 0x28dc4144b4188c2 0x185459f4a378572) (w 0x2cfe2b3890d0eaa 0x28025a1c3b50921 0x2d1610385fb1486 0x158a5a3c04b0415))))) (q (q (q (q (w 0x136431b890b9216 0xa641c24b498cca 0x20fc3b089b29697 0x1c4638883d89367) (w 0x20b25a6c50f0cd5 0x7143f54b4f8a4e 0x2d4608888c68fd7 0x2c825a9c13f1681)) (q (w 0x14a626e852908ba 0xc7411ec23d06f1 0x1304262847296ab 0x2d5e2c0862c898b) (w 0x2a5e1658a970de1 0x2d6623f802f0901 0x2a3a4b3c9670291 0xb7e16f82d9057a))) (q (q (w 0x25b2547c0e50291 0x2304165496d8a62 0x2d762fa868096b7 0x15e25afc5331641) (w 0x13dc4734b6188a2 0x2640c24b63863e 0x17cc2a886808133 0x2d9e07982ca96cb)) (q (w 0x199a5b4c33f0cd5 0x14743344b6b867e 0x2dbe19e866496db 0x15ea5b8c5dd0c86) (w 0x10b424f4b73888e 0x10b42ac4b75893a 0x101c2414b77893e 0x148c2404b798902)))) (q (q (q (w 0x2dee28684868a47 0x2df624d804d0939 0xeb25bfc461094e 0x12c24f4b81917a) (w 0x2e16225857c9707 0x18ba5c3c0630299 0x4244594b898b5e 0x2df25c5c4610952)) (q (w 0x153c2b94b8d8c46 0x2e462328480971f 0x183256bc5cf15ad 0x15244694b9384da) (w 0x2d6e5ad847491a7 0x11fc5cac6230cc5 0x15ea5cbc3ff0806 0x16fc31a4b998386))) (q (q (w 0x2e762338b7c9737 0x1c021d1c6390745 0x21e433a4b9f8e2a 0x2e8e04980be9743) (w 0xd1444c4ba5889e 0x18442148608974f 0x2eae0ea85929753 0x158a5d6c5f70c11)) (q (w 0xf1424d4baf8a66 0x43c25488a89763 0x2ece233849c9153 0x164a5dac2c105d1) (w 0x15142454bb78ba6 0x2eee321884e9773 0x18c25dec9b90fdd 0xd941754bbf896a)))))) (q (q (q (q (q (w 0x2f0e287847e9783 0xb6a5e2c20305d1 0x10c5954bc7821e 0xf942ac4b2b8082) (w 0x2f2631482e88ab3 0x2f2e0f280fb05b5 0x34a553c551154d 0x11ae235817182e2)) (q (w 0x16322cfc1f10b3d 0x7944814bcd8ba6 0x2f4618c8372979f 0x128424e83c115f1) (w 0x79415d82d695f3 0x224e149889297a7 0x1d725eac03103dd 0x18e457e4bd78b02))) (q (q (w 0x24245664bd989d2 0x3d43494acd846e 0x13a44a74bdb81c2 0x340078724929f) (w 0x234a3d7c7af0012 0x25f2469c50308ce 0xbe411b4bdd8e6a 0x2f7e333866304aa)) (q (w 0x2f86014801f0435 0x2c42394c7290595 0xc944714b1188ce 0x12b425048e38c72) (w 0x16d45eb4be38276 0x8bc11a834a97af 0x2261fe80888697 0x2f96278831f123d)))) (q (q (q (w 0x5225f3c10b118d 0xed441c4ac5958a 0xd8c5874be980ce 0x16fe2df862e97d7) (w 0x166a5f6c39d0b25 0x4ec24f4bef876a 0x2fce09f88a097e3 0x2f8a3e6c9b90f99)) (q (w 0x42c0f14bf58a9e 0x2fde1b188c483c7 0xc1c10080cd0281 0x14e452c4bf985ca) (w 0x70405e4bfb89d6 0x22242464bfd88a2 0x2ffe030814e9113 0x223a600cb2b02c1))) (q (q (w 0x18ac16d4c038baa 0x301e20483ac980b 0x302631c85310cdd 0x15a2605c4e910b9) (w 0xca45e94c0d8882 0x277450689488653 0xd9446d49dd9666 0x4dc036815891b7)) (q (w 0x2cce15f82e4941b 0x1212607c4b702b9 0x109c2be4c118c46 0x30561f784fe9827) (w 0x2a3420986151209 0x305e21c8566951b 0x57260cc8c108e5 0xc41d64c1b8276))))) (q (q (q (q (w 0x17542258610983b 0x704228857a983f 0x118425287829843 0x30962fa897c9847) (w 0x21425cbc401172d 0x14c459f48518a0e 0x4740038120967f 0x48615e8bca823b)) (q (w 0x2a025a2c36b1689 0x2c5794bcb83ba 0x139c1f04af3800a 0x38c5284c2789b6) (w 0x145c5d34a518f9a 0x7dc0298210974f 0x11cc46082d09853 0x198c33284d90612))) (q (q (w 0x1026204866a9183 0x123a615c4071839 0x30b61da845f024e 0x30be0a488531059) (w 0x270a393c10b0e4d 0x185c30e86571256 0x30c61da85969257 0x30ce2eb83430cd5)) (q (w 0x30d62a784ad1841 0x23e261bc1270919 0x20b424581270776 0xed424748f98f9a) (w 0x30ee23384a29873 0x30f625981c302c5 0x201e29c8533100d 0x15da43ac8750921)))) (q (q (q (w 0x153c2514c139826 0x112c28a8578987f 0x310e18e86569883 0x121241ec2b31079) (w 0x4ac0a64c458c4e 0x159c1f78562988f 0x2863e680a09893 0x23624e2c7cd1389)) (q (w 0x1f3439548d98f9a 0x1bce3e686f28e57 0xa342c7cd0d09 0x1f3434440038f9a) (w 0x1a4e3e686928d13 0x1a42345c7cd0d15 0x1f3437046918f9a 0x1e5e3e687968dc3))) (q (q (w 0x1b72371c7cd0dc5 0x1f3434746dd8f9a 0x1b663e686d88d1f 0x2a1a3c0c7cd0f01) (w 0x1f3444e4a878f9a 0x2abe3e68aae913b 0x2992116c7cd0459 0x1f345414a658f9a)) (q (w 0x1ca63e687289507 0x22723e6c7cd17b5 0xd641b94bdb8876 0x1ec425488049897) (w 0x129c25a87ac989b 0x8041104c4d989a 0x12bc3d54c4f80da 0x4143f844af8fea))))))) (q (q (q (q (q (q (w 0x259444147ab81f2 0x1d32628c3590a72 0x315660a8c538dd2 0x6b40d780390d25) (w 0x315e077817d01ba 0xe60d68039035d 0x305407087cd02da 0x1b7c35e874b18ae)) (q (w 0x159c624841707c2 0x1bf436385c30ac6 0x1b8260ac7050eb6 0x4c42464c578d22) (w 0x12be62684ae98b3 0x31441b98bbd1829 0x20ac46686730c82 0x305629c83590cea))) (q (q (w 0x169a628c84b05d1 0x16d62c082030b6a 0x1e8262dc3c70b35 0x2afe1ac8c15157e) (w 0x191c17481fd046d 0x91c3054c158c4a 0x14c452c4c5d84a2 0x318634983e098bf)) (q (w 0x1842631c1b90711 0x101c2044c658b9e 0x19ac32285208813 0x8c10e4c678cca) (w 0x18943314c698442 0x70c256857c98d7 0x269430b894098db 0x18ac09d82e698df)))) (q (q (q (w 0x265609d899498e3 0x13ee36f874b09f5 0x1d2e57c83c50941 0x1bc4d1808d0169) (w 0x31d60958c2e98e7 0x8d611782350691 0xada63bc1290d15 0x7f43a24c7984c6)) (q (w 0x1a0a3a2c2eb0efa 0xc5c5b34c7b8e6a 0x31f61cf8c6096cf 0x31fe3108629060d) (w 0x169a640c0430785 0x4ec1744c838b66 0x321e3178818990b 0x58a600c1391801))) (q (q (w 0x2362644c161018a 0x322e338882b0a7e 0xb92646c0ed0295 0x4ec0b04c8f8416) (w 0xb945a382e69923 0x28dc15c8c8e968f 0x30f60868c3c946f 0x1e2e2a283b50f15)) (q (w 0x1dea647c10d02c5 0xebc4b7477b8dc6 0x324e2d6896f85da 0x162a64ac02f0759) (w 0x56264bc58d17aa 0x3f40af4c99820a 0x19c6234c9b826a 0x327e2888578993b))))) (q (q (q (q (w 0x3286287846116b1 0x612651c8d10939 0x1b8a015c02b005e 0x309c652c30b062a) (w 0x217c4198820994f 0x32ae37e8ca9907e 0x32b615982b50de5 0xb22657c4e91269)) (q (w 0xc7444e4cb183b2 0x27961da89e49967 0x321a65ac12b106d 0x19c10a4c878b76) (w 0x127c58e815a996f 0x20666438818963b 0x27925c1c04f1705 0xf124f2c83f0ec2))) (q (q (w 0xb1c1bc4c87809e 0x32e618c8abe858f 0x236265dc83f1871 0x7541684cbd89ba) (w 0x208430c8c30997f 0x30243cd87410eca 0x14c42af4c098a62 0x330e07688d69983)) (q (w 0x582573cae706f1 0xe744fc4cc580d2 0x23a410a49f981aa 0x1241e248e986f2) (w 0x33260ea8590998f 0x19ba665c2b30591 0x122a666c5350bc6 0x14ee1da845d0a76)))) (q (q (q (w 0x166a3b6c68f0ed9 0x2abc1bc4ccf8de6 0x1cb6396844299a3 0x10f41ed83f50ad1) (w 0x15434486e687b7 0x2a8a669c28f00ba 0x4b43494aa386a6 0xc4c32a4cd5824e)) (q (w 0x1341e1463d8c7a 0x336615982f699af 0x1b8266dc4e70ad1 0x121a66ec35706a6) (w 0x44c4c74025804a 0x3386228860c99bf 0x32622ccc6130b31 0x3d43454c9980e6))) (q (q (w 0x8ac0e9861e99c7 0xeec53d41d38b8a 0x1a2c0e9872111f2 0x1d8441f84570006) (w 0x1ba43a684fc83a7 0xeee1ef84fc8457 0x84410a825d03a1 0x2a04016811a83a3)) (q (w 0x310c2e643df94fa 0x1716557837089fb 0x318230fc1071185 0x2882374c3a10762) (w 0x8242d4474d9032 0x18dc54f82e691f3 0xd7c1b182369443 0xba253dc81905ce)))))) (q (q (q (q (q (w 0xa0c36e4ce58572 0x75c18a82d099cf 0x298e3208a6299d3 0x28e2675c23f0429) (w 0xbc43394a399032 0x17b452242f18c82 0x20645ee4ced8b66 0x1cd640c873497bb)) (q (w 0x33be27984e10e41 0x332a144c28919cd 0xd5436e4ccb8626 0xf741dd4ce786a2) (w 0xc2465f8a4e8777 0x1ba265fc5cf1132 0x250a374c39f076e 0x4c42474cf186ca))) (q (q (w 0x75c19082d099e7 0x33d615a86928643 0x173267bc5ed0cf9 0x320a67cc65b07ee) (w 0x19fa641c5810bda 0x15c1eb4cfb86ca 0xedc6794cfd876e 0x33fe310858a99e7)) (q (w 0x34062c085b30b15 0x8da1b0c81906c1 0x20641f442379032 0x242640c890887d3) (w 0x25224a5c8191295 0x20644ec49499032 0x27a640c89e893b3 0x22da4f5c81913d5)))) (q (q (q (w 0x20644ed48b79032 0x28f640c8a3c93b7 0x28aa47ec81911f9 0x20643be4a2b9032) (w 0x1e3640c878c8efb 0x92a004c8190011 0x20644d1424b9032 0x3640c800c9347)) (q (w 0x2b62007c819001d 0x20645684ad99032 0x17fe40c85fe95a3 0x2772578c81915e1) (w 0x206451a49dd9032 0xdee40c837a946b 0x1faa48ac8191229 0x20645ef47eb9032))) (q (q (w 0x224e40c889297bf 0x31ea566c8191599 0x20646394c7b9032 0x1d1640c874498e7) (w 0x73a40cc8191829 0xd941c541cf8482 0x340e0fe8948982b 0x2f362de81e11799)) (q (w 0x34162de81e1176d 0x2322525c7351495 0x22541968a3d1126 0x8dc15f8bf89193) (w 0xc6432d4bf98e8a 0x342630b82c89a0f 0x342e18583150dc1 0x23f2684cd090cad))))) (q (q (q (q (w 0x173c2c94d0d8bea 0x1e9407987a69a1f 0x1cd458747a78f6a 0x1f7615c83410fba) (w 0x1cd40ee82a10435 0x2292688c03f05ca 0x22961b587351296 0x19fc1b5890910d9)) (q (w 0x4dc456436b8c86 0xa541508236915b 0x34560958a8e9a27 0x29ea68bc1e51275) (w 0xcfc44a4d1983ba 0x70c4644d1b837a 0x22be31288ae9a3b 0xe14149829d17f1))) (q (q (w 0x10cc2ab429d86ca 0x1d122abc94312fa 0x175c42d47458e6a 0x347e126866a97f3) (w 0x8da690c03f0435 0x13ac3e54d2386be 0x18a42dc875c8f97 0xae45e2475d978a)) (q (w 0x335420983e09a4b 0x3ac2b38a531892 0xb62529c3910a62 0xd8c69148af915e) (w 0x31f61d08c7c99ab 0x348e06d80eb0d25 0x349e47e826d0435 0x22ba694c267056d)))) (q (q (q (w 0x11142bc48af868a 0x34b651e83869a57 0x38407a868b19dd 0x122a697c47508e2) (w 0x33fa420c3b51082 0x33fe42785bd0b9e 0x346e3d98d1b0f49 0x2452698caf10711)) (q (w 0x145c1b54d33837a 0x27a414989d89a6b 0x27a60da8895912a 0x28fc27b832513d9) (w 0x1f1c07387b093db 0x34e62df87d49a6f 0xb940fe894b1169 0x229615c881f114a))) (q (q (w 0x1d4a69dc9df0b51 0x3545e741e383c6 0x294c2454d3d9a72 0x115c34a875b105a) (w 0x34fe4ac874494a7 0x19ca6a0c7531455 0x20b41a786950f3e 0x7f431c812305ca)) (q (w 0xcdc4a587e11436 0xae416c866d1186 0x256453d8a1a9a87 0x6f444a4d458572) (w 0xcdc3ee87e2912b 0x2fac4a447dd82f6 0x2fae0958a2c8fc7 0x130c6a3c3f50455))))))))) (q (q (q (q (q (q (q (q (w 0x6b423a86750842 0x1b2443d879f0362 0x1cfc34a8a2d06b2 0x48c4eb882d0e8e) (w 0x151417487ef08ae 0x8040bd82b90aba 0x51c1e684749a93 0x1cfc59f86b710f6)) (q (w 0x115c091882d0e8e 0xd1468b43cd8a62 0xbac1a78aed103a 0x35244058531079a) (w 0x4443d887f10402 0x34f45e7810701fe 0x25b4275887c879b 0xb54693487d88ae))) (q (q (w 0x804512881d1a2e 0x3ec3f8806d115a 0xd46304aed8216 0x19d400b81670842) (w 0x51c0d681b108ea 0x1adc364887b0f3e 0x138c3a3873f0d2a 0x4ac4eb882d09ea)) (q (w 0x2bb43d8854506b2 0x115c1e687c7179e 0xba201ac7ef1a7a 0x4443f882011a22) (w 0x207c15c88a501fe 0x78c69f43cd806a 0x22843f841e38572 0x78c08580fb0ea6)))) (q (q (q (w 0xef40e941e38572 0x196c0b383fd002a 0x1e440c08183091e 0x232c29e86c5107e) (w 0x25d44eb873b0e62 0x5622b84f71386 0x74e06289cb0235 0x222a1dec48908da)) (q (w 0x270c00a88cb0c26 0xc2447e881d09ee 0xb5c09587ef08ae 0x349450f81dd1022) (w 0x1ec45e783bd0e8a 0x207c1e687c703c6 0x5615c8d3d006a 0xb941368d210281))) (q (q (w 0xd615c894b03fa 0xd200ac5bf0029 0x18c201ac0ff05aa 0x42c4e5414182a2) (w 0x1409b811a82a3 0x77466a41e3818a 0x1f742a28d42877b 0x345a1e6c2b905b2)) (q (w 0xd60838489006a 0x80449d83bd0e39 0x20a450f82e91296 0xf3407f8111006a) (w 0x207a01ac0150572 0x195c0fe86391402 0x22d415c83091292 0x13dc4e188cb0f22))))) (q (q (q (q (w 0x1fc2088ca7d103a 0x11b406281e302a2 0x1f7c3e381110912 0x3354462411188ae) (w 0x24ea0a8c3351292 0x4440a8c1511a32 0x74a088c2b90fbe 0x12242368bcf0e4e)) (q (w 0x252466a8b0e83a7 0x78e15c82d912b2 0x46a1dec2b90fc5 0x3141de89570282) (w 0x44423681d303c6 0x195c3098bee8223 0x1cc446587610f22 0x23f43f084f71386))) (q (q (w 0x1f6c68b84570612 0x7c450f8d250f6e 0x4440a882b905d2 0x34f415c8015006a) (w 0x320411040159a72 0x4461828a48806b 0x169a08dc2391139 0x14143a441418be2)) (q (w 0x111c226874882a3 0x78e4b889c283a7 0x1832182c4510af9 0x34dc4b943cd8bee) (w 0x1b43f844478f62 0xff61fe89c489c7 0x13d62e785bd0b19 0x8da309c87b12ed)))) (q (q (q (w 0x23f45e98a0f12c6 0x79410f822304d6 0x16340178c068e3b 0x6ec5b047278b1e) (w 0x23dc13c8bde8f6f 0x32ec35642799286 0x1cc036839a8fb7 0x4842de871d09ea)) (q (w 0x14540a8412183ca 0x152c2a8874882a3 0x10bc68980348737 0x2f143ae82bf1096) (w 0x17e41e140358406 0x115c5f5881e8e3b 0x115c0918b5e8fbb 0x1c4c51947e189d2))) (q (q (w 0xe74111894f00a2 0x20441508d0503c2 0x1c4e2de87a90e8a 0x21f23f1c9df072d) (w 0x14cc63a487d81e6 0x22860f3821a9117 0x1732452c2c10fe1 0x1ba469745cd8eda)) (q (w 0x21ec3a0848b0762 0x4c43cc879b09c2 0x29242a28733025e 0x1fbc22b86e9945a) (w 0x1db600a881d0632 0xa842ce89231439 0x88c0f881fd05c6 0x1d9c2de81e7043e)))))) (q (q (q (q (q (w 0x20441da8c390e86 0x1cc09184570f1a 0x1ec43b6881f0ea6 0x16f462749578fbe) (w 0x32640ac80f90fe2 0x204436087c7036e 0x1e363a282a10f1a 0x3414308844b0759)) (q (w 0xb0417482190ba6 0x1e34039806d0fe2 0x543a2846d0542 0x1f7c3b6881f103a) (w 0x1db63d889571016 0x1c4a3c6ccb9103d 0x1c4e3f080150632 0x1e323f0c68b19cd))) (q (q (w 0x1f7c3b680150e26 0x1ea44084713903a 0x524356883f1872 0x5409580ed08ae) (w 0x1f7c389881d0fba 0xed43ae88108e27 0x20fc091848b075e 0x28fc27b873113ae)) (q (w 0x115c48a87c701e6 0x70c46d881f0a8a 0x27a43e3475d8f62 0x1ec431c89a50edb) (w 0x2444220888c8f53 0x6d40df87c70f46 0x207c29988db0fbb 0x1d7440584e90f52)))) (q (q (q (w 0x207400a87b108ae 0x1514617475d8e26 0x223640f87a98256 0x18c4ba495781da) (w 0x7143e387a309ee 0x255c09588db037a 0x158246dc0ed08ae 0x14cc43489750796)) (q (w 0x21ec41f87570256 0x202c27484730e62 0x54076845711b6 0x1c4e3ae8713103a) (w 0x1c4a3aecac706e5 0xed44cb47138b7e 0x6d44ec838c91b7 0x32644528bc492af))) (q (q (w 0x10641348a86914b 0x1b243cf81b10cea 0x20b41f787470d2a 0x14c422b8b3f16be) (w 0x204220cc3591482 0x123c61c83af17ae 0x149c1b589d4891f 0xdae07987c70a2e)) (q (w 0x25c64058713002a 0x25de28185130e91 0x2042214c4290e91 0x56402888a51082) (w 0x2a9c3a44841941a 0x8da452c5030a26 0xc5420c49978bae 0x1b1c0d74419957e))))) (q (q (q (q (w 0x2c1c4d2c16d0dfa 0x1a2c37086b90146 0xc541858a410d22 0x1e8c55f83590262) (w 0x21f43e387ef0366 0x303c07a80e1103e 0x33fa4e1c0d50d73 0x11cc4e5c39d09b2)) (q (w 0x283e39f887b08ea 0x25c43898457091e 0x6044438472891f 0x2f7c18b81a309b2) (w 0x34d44a1822f0f8e 0x48c29386430e8a 0x123c22b836b13aa 0xdae4058713002a))) (q (q (w 0x123e427862109e9 0x202c07987c70a2e 0x275c26c848e89eb 0x1ec43a981e709ea) (w 0x221e1ce8cfe89eb 0x25c64eb89cb08e9 0x145c0db88871081 0x115c06a80f30f8e)) (q (w 0x20b439f887b12e2 0x1ec440584f508ae 0x123c0f0881889eb 0x204240cc5cf0cc6) (w 0x1cc42f7883f1042 0x3cc22284730c0e 0x140c28987c70e92 0x173c40c84d90a2e)))) (q (q (q (w 0x13d409184570b7a 0x30645b344f59016 0x136428b87c701e6 0x541b584f49083) (w 0x34743ef436b8e26 0x1ec4389880b06d6 0x270a27ac53306d7 0x13645908c5f0246)) (q (w 0x2afc1ac83091132 0x115c244846d0cda 0xdac2ae8713002a 0x2282443c7b109ea) (w 0x7f43a9826f00e6 0xd1c484874517ba 0x142c39a855684df 0x9bc44786670bba))) (q (q (w 0x48c3a2426f8c86 0x16f421c88dd105a 0x21ec41f87570ac2 0x1f1c48884eb0e62) (w 0x1224443881f04de 0x1ec4389801508ae 0x9be27a836b0aba 0xccc4848d131759)) (q (w 0x2b5c6898ba88667 0x1d242de85cf0666 0x3192199c51f0a16 0x158421c85bd0556) (w 0x13ac43d85330eae 0x115c4f487c71222 0x1ec41b5826f0fbe 0x351a137c713002a))))))) (q (q (q (q (q (q (w 0x11d463a853d0a86 0x5244b986af10f6 0x194422b817b0256 0x9bc07687ef0e26) (w 0x149c13c436b802a 0x22e441f8b6710ae 0x1abc35684d90c86 0x1ea45478447103e)) (q (w 0x115c1b587c70256 0x9bc07681430e26 0x50411b436b802a 0x3b4445836a8283) (w 0x207a1b5c01504de 0x111e293854519e2 0x3b4389812b185e 0xdac3ef801504de))) (q (q (w 0x175c66a8384802b 0x190c14e426f8556 0x13d6137866a853b 0xe341c3826d0495) (w 0x150e5b883608a7b 0x155e19e83610bfd 0x190c33e84331285 0x242439a8c248e27)) (q (w 0x314174482d868e 0x222e4df8c38910f 0x33521c7c38f18f9 0x1bbc5a348a183d2) (w 0xc84395497185ca 0x17fe1b285fe92e7 0x199a445c12b1115 0x254c0a549bf8c8a)))) (q (q (q (w 0x272e26587489387 0x28f4447886d0816 0x250c4be87130bf6 0x1022205cb7106c2) (w 0xc45ea83ad067a 0x173c2d9858b0b1a 0x13ac3e345fb8b02 0x28e23eec7dd036a)) (q (w 0x10e446e497d8386 0x1d5c09185610e8a 0x207a3a2c87b13ae 0x100430845ff8bfe) (w 0x23762e7889918ce 0x70c40585310fb9 0x1f724eac9db08ae 0x115c0e1880b0a66))) (q (q (w 0x207c2a183868fbb 0x26e43d887dd13aa 0xe1445082d68a87 0x2b5c5038af10c4a) (w 0x150e4dc85430faa 0x1f543ee8cd51381 0x150c19e8339147a 0x1ea22a1c9b90f62)) (q (w 0x191c4bd47a981da 0x150c3d487d48fbb 0x3b463a47a99372 0x25ee3128a209143) (w 0x32fa4a9c95305a1 0x2b5c57849c189b2 0x7a466a838513ab 0x1ea450eca810672))))) (q (q (q (q (w 0x102c44588108f53 0x1f54076845700ce 0x1f442ab829c8817 0xa760a184890816) (w 0x28c41bd8af313c1 0xa74439833914fa 0x50c4dc846d103e 0x1f7a14ec7a90a86)) (q (w 0xa7614e840b9372 0x150e44785d717b9 0xb4437886b512d5 0x23bc13489a48f53) (w 0x2abc37086bb159e 0x290409886910006 0x2afc20c83150616 0x3d443e853106b2))) (q (q (w 0xc2455f400381c2 0x1aee3ca896484d3 0x1cd42f989cb0cfd 0x199c2eb85d517ba) (w 0x2eea439c643111e 0x91c2c6487d914a 0x2afc40f488b992e 0x19a24b2c82d114b)) (q (w 0x23624d2c6450a16 0x272e339866f06a6 0x3072510cab1046d 0x18842c5858d0812) (w 0x28ce2dd85cf140e 0x1cc441f85331041 0xc45c088dc94fb 0x162c2c6888b049a)))) (q (q (q (w 0x173c2d98581192e 0x207c001869891bb 0xa7444c888f09b2 0x202c2e787ef102e) (w 0x1f1a001c811076a 0x1cfc43d891112ca 0xa7422b85331042 0xc18488111016)) (q (w 0x1f543e8846d11ba 0x179461840039372 0x16cc67e88110e56 0x16442c6839d0b5e) (w 0x1c5c19082d103aa 0x1cc439b869d0ec2 0x3cc18b84730e76 0x145c40f861b0f8e))) (q (q (w 0x223c31084d91082 0x205c22b8a071132 0x1cde2e7829d0fde 0x217426285410455) (w 0x1bc441f88cb0916 0xe741cf8cbf0dd6 0x8ae2ae865108ae 0x15c34e8ce90e55)) (q (w 0x8ac23a895d0e76 0x612115c29d08ae 0x293c0f780070052 0x145c42786450b9e) (w 0x15061da8bb8830b 0x1cbc3a883bb0885 0xf443e6806507de 0x1c5c2388cfd07ae)))))) (q (q (q (q (q (w 0x150439f874310f6 0x1ec40db8185073a 0xed411580d501da 0x325c2d785b31022) (w 0x213c12d881f0c42 0x145c1a389091776 0x205c328845702f6 0xc242ae85cf0fde)) (q (w 0x1f543e880030e6e 0x16cc59e41859372 0x16c41da8cce8457 0x7643b0822b1022) (w 0x230439881d503ae 0x11cc30d82b50566 0x115c26c88410cbe 0x173c14e87ef102e))) (q (q (w 0x17c37943478e6e 0xad4159859b12ba 0x2d6c1da87630c36 0xe7440885af11ae) (w 0x934527822b0b1a 0x188432383490472 0xdbc22b8347109e 0x173c14e87ef102e)) (q (w 0x1f1c07987370612 0x1f4400181850faa 0x147c33140039372 0x14c0a641858bb6) (w 0xad617c834880a7 0xd1e2ee8d1f12c5 0x257a1a4c1d70591 0x1aec44143bb820a)))) (q (q (q (w 0x11c626981788887 0x2652269c5531875 0xae45f3451f8952 0x197e2528ca08c37) (w 0x24aa35dc4a91935 0x16e401a46eb89ee 0x1bce0df8c72806b 0x23f2397c12b16bd)) (q (w 0x191c4cb4737943e 0x24243b1c6670cd6 0x23061d685929083 0x210246ec063029d) (w 0x22343d8492b8a2e 0x1894176488d9372 0xcce1998bba92bb 0x2f5c01a842f19ad))) (q (q (w 0x283c41045b58b6a 0x115c24485b51022 0x26e440f80030a8a 0x258e416887292bf) (w 0x1f1c27587451221 0x16bc3ea845712c6 0x202c299881706d6 0x257c00189b9053a)) (q (w 0xdae4dc895f10fa 0x281c16b81e90e99 0x186c3a987370572 0x1cde4dc836b111a) (w 0x102430385f111f9 0x162c0f683ad0896 0x173c2d985810456 0x21cc6868bdc8813))))) (q (q (q (q (w 0x115c57b45f19552 0xdac2f887368c0f 0x764166436b9372 0x110e2218372859b) (w 0xa0414382f10459 0x1e7c1ac837706e6 0x3b40738a530e0a 0x205c1b586510f62)) (q (w 0xbc614e85310fa2 0x1a441ac8a630b89 0x2c84383885f0076 0xc243af87550d3e) (w 0x3c406f896d09d6 0x187c15c87c705b2 0x205c1b580d508ae 0xc14e85310fde))) (q (q (w 0x202c3e8881f05e2 0x17c400140df9372 0x350206fc9b901be 0x3c615c861b12b2) (w 0x1f52178c06f02b5 0x1ec469b80ed174e 0x17164dc80df06d6 0x17cc306826d0d01)) (q (w 0x25dc47e8551088a 0x17c62e78bbb111e 0x9fc4bb84450c19 0xc243a68371109e) (w 0x186c4ac82d90ea6 0x26b42f085cf0572 0x1a5438387670f3e 0xed441087470e86)))) (q (q (q (w 0xd6420488110b62 0x11b42f8881f0a8a 0x37c1b580d508ae 0xc4dc85c50fa2) (w 0x37e2df8003853a 0x11b424481230d71 0x3b43d8881701aa 0x1064405881f0a62)) (q (w 0x230c69b4409903e 0x106606f836b01aa 0x202c3f788170811 0x3cc3e3829d0666) (w 0xa7606f800306d6 0x1f5400181210831 0x1d4a14ec0df053a 0x206467f848f0062))) (q (q (w 0xa7407987c70a2e 0xdac07687b10006 0xcce06f87d501be 0xa741b580d5115d) (w 0x484001429d8666 0xccc1b5829d1a6e 0xffc1d6400381be 0x4861ac867481bf)) (q (w 0x19d214ec62905cd 0x18a42f082ed069e 0xebc09185a90b56 0x20fc42f8905091a) (w 0x297c11b43338a62 0xc5c55f436b91fa 0x10661ac84428813 0x123e4b5812b10a9)))))))) (q (q (q (q (q (q (q (w 0x117c09388550291 0x171641a8148824f 0x17c608084651165 0x2da235cc3650e25) (w 0xe9456a47378a3a 0x162c445860910a2 0x1fec2c085b30b9e 0xb424347458006)) (q (w 0x1d162db87448e9b 0xdda40cc9a30175 0x7640e84835955e 0x22c089819e83a3) (w 0x141c28c874890ab 0xb2c30e848e90e7 0x222e136823690fb 0x52435788b910f9))) (q (q (w 0x2236625881e90fb 0x1d163a284890b69 0x17842d5884b12dd 0x1854419866f069e) (w 0x217c41f85310666 0x6360c680b48667 0xc36186831b0dc1 0xb2a2d5c2bf05d9)) (q (w 0x18a4172488f8566 0xebc2f0834f0b5a 0x123424888891066 0xde22d6c83f10be) (w 0x8ee18a82d10476 0x324a457c32d15e1 0x1884312863715a6 0x18dc41f885f153e)))) (q (q (q (w 0x230e14682149167 0xe94006800f0729 0xe4c24549058756 0x10743ba43918722) (w 0xe4e24888890f02 0xede02a83b7106d 0x14a20ec1bd0a79 0x4b41db4053825a)) (q (w 0xede10388b2825b 0x222424682671065 0xcfc20e43938726 0xb1e1638214883b) (w 0xe4e41f885f0725 0xde41b98353155d 0x14f641688bc891b 0xb1e38386d7058d))) (q (q (w 0x2ef434286ab01ed 0x1a2c098878081ef 0x159c1938a7e8d57 0x27d424547759892) (w 0x138a419c8330cea 0xe545e144e380e6 0x34004800f0732 0x15f460988510896)) (q (w 0xfa2444c4b30a1e 0x9c451e43e999aa 0x1be2459c38b071a 0x22e443346b98d72) (w 0x39468a848f0d5e 0x1be630c848a891f 0x1e8a23ec47d0b21 0x924306495f80c6))))) (q (q (q (q (w 0x259621389638bae 0x341cc81190909 0x176c482800f0012 0x254e4a9814e8bb7) (w 0x2daa4b6c31701ca 0x188c23f496f8a3a 0x265e219860c932b 0xcb451e8af10799)) (q (w 0x2f744b288f6865b 0x152c50843cd8be6 0x1d8e51e876292cb 0x53a4d1c0c50231) (w 0x2e545e149ad81ca 0x176e28789050bb6 0x188c0c2800d0731 0x176c5e185f119be))) (q (q (w 0xdaa0c2c50f120a 0x151465a45db9866 0x10f421d83e093eb 0x294e0df8a38941f) (w 0x1bd252fc6f5155d 0x13bc2b44a7f8876 0xa041bb4a9f887a 0x230e03288c29553)) (q (w 0x1212554c3571551 0x8da563ca4f05aa 0x6fc1c5429b8536 0x26564ca866695a7) (w 0x1aae3c0812f0d55 0x278a56acc5309fd 0x16c4c449e380b6 0x20fc546856680b7)))) (q (q (q (w 0xa1c1bc4a8d90be 0x34a4337431b8636 0x1a16342870a8cdf 0x1c2e26f84ef1505) (w 0x1cd2541c35d0ce9 0x5c0fd4aed97f2 0x1a4a00bc3d907a2 0x305a579c0e901b2)) (q (w 0xffc2c54af78eb6 0xed44a344038806 0x151430a8820928f 0x268642f883f1342) (w 0xc32527c39d149d 0xdf45874b0794a2 0xdca587c62b147a 0x117c61b4b3d862e))) (q (q (w 0x23f4517836a88bf 0x29444bf869086d7 0xa3c34786e492ff 0x27d603389f48d1f) (w 0x8da517c3531139 0x192c55885a50466 0x28d433e86210c92 0x21c2325c3650bda)) (q (w 0x124c4684a518632 0x234608b88c68927 0x126a59fc9b9102d 0x205a5a3c461094a) (w 0x17bc5224b5b8956 0x29461ac8a50948b 0x200c5ad8631102d 0x2d6e47584729007)))))) (q (q (q (q (q (w 0x1c8467784e501ed 0xbb207bcbbd0d16 0x105437c4b5f8276 0x61c0b946f99616) (w 0x2eca585c0cd05fa 0x61c3334b618276 0x140c322857711a6 0xd7c302838496d3)) (q (w 0x33458581730cd6 0x6f42b988d31766 0x11440e385030aee 0x2da428185730aee) (w 0x5ce3018634819b 0x201432285030cc6 0xc2818573019a 0x2d843188804819b))) (q (q (w 0x31a066c003019a 0x118c3c184d705fa 0x15ca063c5030c8a 0x31c3fd866302e6) (w 0x140c2bb86450cce 0x13c17640c7819a 0x5ce19e8b24819b 0x1bb217eccd50711)) (q (w 0x48c17281450562 0x33ea26bc3e9040e 0x140c42746038a96 0xedc1b545038c8a) (w 0x20443a288a71502 0x2e1c41b86ad076a 0x15b4678881f00c6 0x4ac0e287a30a1e)))) (q (q (q (w 0xdae4e384470f62 0xce45a685891329 0x20da1dbc50f1502 0x1d144088063076a) (w 0xede4e387b1076e 0xeda2b6c8930709 0x1e8c095844706d6 0x28e40e289c70f62)) (q (w 0xede4dc87fa86d7 0x26ec3fd436b86d6 0x612223c36b0fea 0x129432f8abd0a9a) (w 0x140c4e3880508c2 0x6161b58a1d088e 0x2f2c1ef813d14f5 0xd7c0bb436b8572))) (q (q (w 0x11a409e82e701a6 0x15bc27a43df8582 0x274c643854d093a 0x9bc33244479192) (w 0xba41be84470c46 0x111e4648bc505ce 0x13d61be88c51479 0x13d458d8a030ccd)) (q (w 0x232422386250c56 0xafc170856c888f 0xe14183889285c3 0xc1c2ee8cd4860f) (w 0x140c44a81750cca 0x2f8412c42e185c2 0x197424d839703be 0x1d8c311856b0ade))))) (q (q (q (q (w 0xe141b18cd505c6 0x232417086471126 0x140c44a83df027e 0x10bc13e42e1888e) (w 0x126c1cb80090862 0xc1e289856b0ade 0x1abc45c82cb10d5 0xc1c635895f028e)) (q (w 0x2c3c0fe82e50562 0xc241be8381147a 0x111c091813f05c2 0xdac08e87b507be) (w 0x194444a88c90fd6 0x26ec0c2846d0a06 0x224c1c087dc85c3 0x15bc651430786fe))) (q (q (w 0x13d43128b1b0cce 0x232409f8bf30402 0x2f8413782588703 0x10bc306444783be) (w 0x15c43d784a109eb 0x19ac289856b0ade 0xf7c0ba830704de 0x614236836b023a)) (q (w 0x140c3288d1b02f6 0x111c17182e11192 0x5d4183838519aa 0xf7c1c087251192) (w 0x614236836b023a 0x19441708d1b02f6 0x16f463444478a06 0xc1c2238a3d03fa)))) (q (q (q (w 0xe0439288c902ea 0x11b41b5811d07be 0xb8468d817b030a 0x201208ec5030ca2) (w 0x4740c280030b7e 0x32b41dc8a74823b 0x25cc16582d1003a 0x22e446b87610642)) (q (w 0x135c35786ad1002 0x1f4c3da825b029e 0xce451e8cd50f7e 0x1fa4184833d067e) (w 0x15bc54241758006 0xd8c377838705ca 0x34b42b7824a85c3 0x28e2170c2e1070a))) (q (q (w 0xb8466a8b250ade 0x19c31785af02ea 0x200c08e87ad0f9e 0x20140c280030c62) (w 0x1d8a0bac1850006 0x75439c42e186c6 0x188450e85910faa 0x264c1ce85dd0cca)) (q (w 0x22e443d82e109b2 0x24ac69b814f0d5e 0x33540ba81851376 0xb860308363147a) (w 0xe3c44e828303e5 0x11641658311073e 0xc84239861d08b6 0x1acc45c887b0d0e))))))) (q (q (q (q (q (q (w 0x10440a789930d5e 0x136428b89770f8e 0x7ce07680610fde 0xb92141c39d197d) (w 0xe14312824b0dde 0xa0c46b424b8cce 0x53c35788b9030a 0xce43ea406180c2)) (q (w 0x34dc125830900c2 0x5d44dd8185083a 0x28743ea406185c2 0xc401806103e6) (w 0x5d44dd87a3030a 0x26ec08e87d10fd6 0x28742fd406182ea 0x61423685b11022))) (q (q (w 0x4743e887b100c2 0x1864be81751376 0x476212800d0789 0x31b20bac54d16e5) (w 0x152406341858896 0x92e0338aac83e7 0xa0e2fc83bf0b49 0xb8609f813d0729)) (q (w 0xc1e143831d11d1 0x9b415f889306d9 0x250a136c2eb05d2 0x13c64143218a9e) (w 0xc8c1a4436b99da 0xdb63158b788693 0x34a1c0c4dd07c1 0xf7e23482c1027a)))) (q (q (q (w 0x351220ec6ff1895 0x1682223c15302aa 0x92411b892305f6 0xd945a2838b070e) (w 0x135e5e48a0885f7 0x140e29984f1122d 0xa340328ae30429 0x15b60da89148ad7)) (q (w 0x23d22b7c2bf15e1 0x27943aa45718882 0x168659d85330b13 0x20fc4d989ff0921) (w 0x17ee4ec83868bf3 0x30e2302c5b70fed 0x1ab445c883f10ce 0x18d607281490d5e))) (q (q (w 0x127a32ec5cf0455 0x118409d851f165a 0x190c503465f8952 0x1bb60708ce28ccf) (w 0x17cc377c3c50945 0x1c9633f86810c46 0x157a39cc4250789 0x144424347ad8a6e)) (q (w 0x1ed62a78a048f5f 0x1efe2a485010aed 0x36e06d80eb0d21 0x32323e7c4a70905) (w 0x129423f47d380ce 0xef61de8d168fbb 0x1a041c587bb070d 0x91e1238a148f77))))) (q (q (q (q (w 0x28023d7c4b30f5d 0x1fa615c8a310096 0x1c8e09981370e45 0x1a223f5c10f05b1) (w 0x161c241468981b2 0x200e4218d088feb 0xb3c30b861d1289 0x10bc305469b8d36)) (q (w 0x200e45c880290cf 0x852319c5870c65 0x13b42b446d38da6 0xefc522486b887a) (w 0x1d36018874c914f 0x231605f842b0169 0x266a464c9b9103d 0x22fa469c4411322))) (q (q (w 0x1f3a474c52f0876 0x1f3e2308031005a 0x245653d82bf046d 0x127c265842d1209) (w 0x22495c46115f2 0x27324a2c51b0a12 0x14345c24973877e 0x67c267817892fb)) (q (w 0x201e403856282f3 0x26460cd8999033d 0x27020fdc3ed03f5 0xfb623a8473073a) (w 0x12024cac5491765 0x4243d749998a12 0x39c35a8a908f5f 0x20be41781ee81cf)))) (q (q (q (w 0x1bd444e8aaf1529 0x15a452a843d0876 0x1c143af8a7716aa 0x1abc35a86b71086) (w 0x13f432949c189d2 0x10f421d87210c76 0x13f6421876f09d2 0x1c1c5aa8ce706ed)) (q (w 0x2abc27e85690ebe 0x13f6274884314ee 0x1d5c2b48a55141d 0x4a4348869309fa) (w 0x299452b8a79130e 0x2b6a27ec4e91382 0x92c2b3476f8a62 0x27061d28b7a8497))) (q (q (w 0x2661f285150131 0x239a13dc27b0159 0x70418249c786b2 0x27361468a4c860b) (w 0x247a08cc0050231 0x13a430349d38a4e 0x23fe47f855e8c0f 0xe124ffc9d90711)) (q (w 0x1f644ab456f8ade 0x115c39747d9836a 0x1f564dc87d48e5f 0xc0c31684d50b91) (w 0xd7e1af85aa8607 0xa6614c8a3d13a9 0x18b2161c2c301a5 0x314064849d09a2)))))) (q (q (q (q (q (w 0x24ac067862c8193 0x3242408483099a 0x3402064c58108c2 0x322067c9050ba2) (w 0x82450940c9800e 0x2e741e244838782 0x10dc13d44cd9622 0x17402a868a84f7)) (q (w 0x33b41b583c289a3 0xee41d9838e86d7 0x2c400c814e89ab 0x14e4090405980b2) (w 0x15661f185588243 0x23da2d5c2af18c5 0x25a22e4c5f30aaa 0x16cc45348f7873e))) (q (q (w 0x19be3378672914f 0x24ae29a843b0abd 0xba24abc3c1093d 0x1cba4b4c2c1027a) (w 0xabc670472f89d2 0x96086802493ab 0x462296c52d1139 0xeac54441198016)) (q (w 0xde41aa8cb29407 0x9e2504ca9306ee 0x6ec2ba42798c86 0x284e5848720941f) (w 0x244244fc89f18f5 0x1d7c34e80f311d6 0x1a0a475c75710f6 0x31342404495892a)))) (q (q (q (w 0x1c08280988d07 0x3a43444099836e 0x104e20986f88d13 0x1bea37cc5311519) (w 0x222a37dc1370266 0x103a445c2f90492 0x1f8250ac3a7011e 0x31da50ec1250252)) (q (w 0xbe416c4a4d824a 0x3444144a758572 0x20a2065c0cb14ea 0xbfc18088b5018a) (w 0xae42c080cb0c5a 0x81c59b8236818b 0x221a065c0c50b02 0xb72068c0cb0572))) (q (q (w 0x221e0f4858d04aa 0x31406580d10282 0x231a062c2b90b02 0x221a065c1ed0e4e) (w 0xae42c081e90e4e 0x16041048d3a81a3 0x18bc3f841418572 0x32c06281410e4f)) (q (w 0x32065c2b90b02 0x18b423189051232 0xf0c02682ed0602 0x2cdc11b82b90b46) (w 0x17bc06585811562 0x163c4c183948283 0xf0e0f687268603 0x16a410485a38602))))) (q (q (q (q (w 0x32c2c080c50282 0xe5c0f683008283 0x16042d385a50412 0x32e0a080cb018a) (w 0x5062c080c50b45 0x22180c3c111f1 0xe561ca83a90bde 0x19341ca83c30b1d)) (q (w 0x169410380d1046e 0x50406282b90b52 0x81e2c080cb0602 0xea4004864d1441) (w 0x3441cb81ed0b1e 0xc040a080c50572 0x32c10383bf0b02 0xd0c16e40c58b66))) (q (q (w 0x252449f40cb83d2 0x4dc50b40d199aa 0x81e09f8a168283 0xae44ac877d1435) (w 0xd0e1b283828603 0xe564a080f30dd5 0x20121e1c9050b15 0x4622c7c7fb0006)) (q (w 0x18ac1b6847f0a36 0x169615f88b68b47 0x22722f7c28d133d 0xdcc32d825f07e2) (w 0x18b65aa8a7706f2 0x1a2a0bac1c502e9 0x1972029c9e300a6 0x19362e78d011856)))) (q (q (q (w 0x158c2b384dd17b5 0xf1424f465b9892 0x2bfa24fcbf3178a 0x1d22375c82b04ce) (w 0x1c8a393c5010a1a 0x8c437947238276 0xeee0d983ba8de7 0x180a443c5170f6d)) (q (w 0x16cc52246038c92 0x3461b180d0916f 0xe5247cc5b1128d 0x170c3bd4395864a) (w 0x23a61d888e88ef7 0x1aaa3c0c3910f01 0x2b1c33543918722 0xfbe1f78c548cd7))) (q (q (w 0x2c72281c31f0a05 0x29ac31646ab96ea 0x1ecc07687d68c5b 0x200c2e58baa8faf) (w 0x210c1ce846f1a0e 0x19244b2446f8632 0x11ae160846a9233 0x169a49fc7351665)) (q (w 0x9ae310892304d6 0xe5e1cb839917e1 0x130631d84c10cad 0x1e5652487951895) (w 0x103a4a0c43d19b5 0x251e04d85d98bb2 0x1bbe005813d0ddd 0x281a432c32510c9)))))))))) (q (q (q (q (q (q (q (w 0x25962e789599432 0x2e424c1c54f16f9 0x15343c2499f8202 0x285e1ac8ab68f0b) (w 0x18a415f8bcd046d 0xf640fd83d69437 0x27ec1058a0083f7 0x1f4a1ebc13705f6)) (q (w 0x214e22b8c3910a6 0x872342c68503f5 0xca60f283291126 0x1ab435b875f0df1) (w 0x224e4dc881c8df3 0xae4518815307ad 0x1f8a0a9c62f0c62 0xf5e15c810b01f6))) (q (q (w 0x11cc22c845b071d 0x147454e438f88f2 0x1256594849493f7 0x1242413c067104d) (w 0xe9c24344918256 0x29161ce88f89443 0x32d214dc2a70535 0x14e44854a6b8a4e)) (q (w 0x299436e4a7586b2 0x2eba540caa914f3 0x2f8a43ac53310ea 0x192a542c3bf0a9a) (w 0x13c42b44a8d8b66 0x5340948d22952b 0xf8439084d1029e 0x10ec2b34a5794ae)))) (q (q (q (w 0x25045848a56953b 0x4141784a5794aa 0xbc61d78874820b 0x2b1e12e82630b39) (w 0x13b42af83f10ca5 0x2c8c312849487e3 0x31c44558bc10946 0xb9a24ac3650276)) (q (w 0x283a2afcbf71436 0x10c46634a0f8a22 0x2f4202809e8863 0x27e1178297126e) (w 0x2f630d87231051 0x34aa14bc9dd0fa9 0x25243ea44058aa2 0x252619c87d4926f))) (q (q (w 0x92a3dfc4a50f7d 0x13ac3fe49dd8a66 0x19c420f8aaa9437 0x640444adb9056) (w 0x296a00cc24302fe 0x143451040898aaa 0x90e09c895682ff 0x24024abc2b9178d)) (q (w 0x21ec19289110c2a 0x296e27485690eae 0x16fc4f58153088d 0x111e4f587d482a7) (w 0x21824f5c4e908e5 0x14c430348618c72 0x99c01d8c5695c7 0x3d448583230626))))) (q (q (q (q (w 0x1dbc5ec8b2101c2 0x14c4571869f0c72 0x1dfa01dc4e908ae 0x267234fc32509ee) (w 0x340c19442df85be 0x1dfe2a78a4a8653 0xbaa2b7c56f12e1 0x1f52485c041007e)) (q (w 0x5e40cc497194e6 0xbec32541798676 0x29ce5c18bc085f7 0x1f52559cab30fa9) (w 0x2a413e4ad995b2 0xb040b840a9840a 0x9f61948d1682e3 0x1ef2194c35d1139))) (q (q (w 0x32f23dec4e909e2 0xc2c41e4af989da 0x2aa4685848c907b 0x158c4018756891b) (w 0x2c3e0768c0a9617 0x2942588c3a90011 0x117c0294a518c72 0x2c6e18e86e288bf)) (q (w 0xc2419c8add1125 0x27f61b189fc8673 0xde414382810cb5 0x2b9258ec5331526) (w 0x22044774b218a3a 0x4ac4ee48818a72 0x99e133877a93bb 0x2ca60018c0b1125)))) (q (q (q (w 0x56c08280690731 0x12d46028480820b 0x244a28a2082b7 0x210c382823c928b) (w 0x8f618e86af0d6a 0xc7626e863b11fd 0x1f5247fc44114b5 0x118c4cc42df85be)) (q (w 0xb6616c87d49333 0x118c5ab82d30cd1 0xe62169c6450a0e 0x10ec5d04a218012) (w 0x28860068a20965b 0x158a599c70706ed 0x21ec1c74ac99592 0x17a62f48ba0966f))) (q (q (w 0xc2c4414b458876 0x53406c84d096af 0x2da6268814c96c3 0x219607289c310c9) (w 0x1492492c6391249 0xf8c2b9857b036e 0x14444cf457387ce 0xc4da8892933f)) (q (w 0x270e14d8b0c936b 0xcb219bc3370fa9 0x241423f4b0d8892 0x7a419a82d688ff) (w 0x6e41578ba285af 0x2dae16088aa866b 0xe1e1c588af070d 0x262c05a80430e71)))))) (q (q (q (q (q (w 0x18b205ac4310122 0xd3c4a144318982 0x45608a87d48c5b 0x235236dc1690db5) (w 0x241468048af8896 0x2e4c33e48d58b9e 0x258c15a49438bea 0x26224b1c6430cfa)) (q (w 0x14bc54e498989a2 0x41e08387d48a5f 0x1f52346c3190d19 0x154c26648299052) (w 0xaf43ea44cd87ce 0x56c3198486857b 0x247a0adc7d5096a 0x23da25ac63b09ba))) (q (q (w 0x185c441463390f6 0x5fa48dc3171236 0x24b20bfc4b3021a 0x60a496c73b0f26) (w 0x2dce27b892d0d8a 0x1f521a0c3410fa9 0xb6c3ea41dd83ba 0x43e08787d485b7)) (q (w 0x47a16ec2dd0fa9 0x3fc3ea411f858a 0x3ee07d87d481ff 0x1f52081c1030fa9) (w 0x45c3ea410b8216 0xae615c87d4822f 0x1f5215dc2bb0fa9 0xcc43ea432f865e)))) (q (q (q (w 0x7960f287d48663 0x1f520f4c1e90fa9 0xb140f741ed83da 0xb5616a87d483df) (w 0x1f521a2c3450fa9 0x252c3ea493b9276 0x240e48187d49297 0x1f52518ca310fa9)) (q (w 0x23f43ea464f8c9e 0x27864f087d491fb 0x1f52515ca2b0fa9 0x231c3ea4a1f943e) (w 0xd36162834c918f 0x1f5245ac8b50fa9 0xb141a54b5196a2 0x2de65e787d48697))) (q (q (w 0x1f52454c8a90fa9 0x28dc3ea4b7b974e 0x186e30d87d4946f 0x1f5211ac2c50469) (w 0x33943ea461f8c3e 0x2e166a287d49703 0x1f523d3c2c50f4d 0x3c43ea4b919a2e)) (q (w 0x1fae3f587d481e3 0xad223ec47d0fa9 0xb143a242b5858a 0x19ae33587d48e8b) (w 0x268a2edc5db0fa9 0xb144c849a3858a 0x1fa63f487d49323 0x1f52417c2c5105d))))) (q (q (q (q (w 0x3443ea40c5818a 0x1f5e16287d681a3 0x1f522d1c2c50b45 0xef43ea43018602) (w 0x32e06587d4877b 0x1f5208cc2c50231 0x27ec3ea48d191a2 0xf5e1eb87d493f7)) (q (w 0x1f5205ec0bd0fa9 0x9f43ea495792ae 0x54e0a987d484fb 0x1f5219cc3390fa9) (w 0xb5c3ea42d385a6 0xb16162896285af 0x11d623a861d12b5 0x17ea302c6050ff5))) (q (q (w 0x75c16845fb9452 0x258e03189ac8fab 0x174430883ff0b25 0xb3607482cc87ff) (w 0x200630280031001 0xaee15d832f05b9 0x13dc2bb81bd0f8d 0x133c0bb432f89b2)) (q (w 0x1294230847e82ef 0x133e1878b1a88ff 0x1d224d6c54d0e4d 0x132e2658a298802) (w 0x14162a585050f6d 0x117a2a5c10d131d 0x1bf4380883f0d62 0xc9c6248a8688bf)))) (q (q (q (w 0x1adc37c885f0ebe 0x1be6554831b0d5a 0x2eea093c0d7024d 0x2bbc40e856309b2) (w 0x1adc37c875f103e 0x1fbc40b845f00a6 0x18545f24053824e 0x106620c881e88bf)) (q (w 0x19ea37cc6391915 0x2d324c7c6490aa6 0x31243904a878b9e 0xe00188929637) (w 0x207a5a6c13b0601 0x16cc062864b0076 0x20443f788170006 0x192e19b88b48077))) (q (q (w 0xc3d88d37161e 0xce440f4b9381aa 0x1e8a19cc0f1116a 0x58c3a98b1700de) (w 0x3cc3e381b502ba 0x302c06a8b930672 0x1cfc41f887b0eaa 0x13a425b803b1042)) (q (w 0x1224236855d0a66 0x202a01dc00308ae 0xce601d81639a66 0x1cac2f0835d0ced) (w 0x8e415287d10c12 0xfa401a85cb0b66 0x316431c812313da 0x205c244881f13ae))))))) (q (q (w 0x1cec34e80f30fde 0x28fc398885f107e 0xc19284f708ae 0x70c410881105f6) (w 0x115c51f8731107e 0xce43e3803b1016 0x1eec67d40358006 0x149c2a2881f06ca)) (w 0xec40581c3006a 0xec40581c3088e 0x6b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8322211925),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,9150346227178059522133),(11,99143871166979902219583558),(12,1207024627612819469),(18,8117540287059971874949),(21,66498963746517840032841861),(26,1116998820728332373),(28,1288081174635429895),(29,1116998816970235989),(34,122607224676495),(41,8052730660229118212312928069328921),(44,84634842762101855451463685),(45,1261037035473543173),(48,16980385985),(68,1148554259388358860),(76,1013422626637553797),(79,3914977999496187675971710406951044),(80,47522051017481406482645613344060481540),(84,8781505959783715446919),(90,69520577224711166858862737),(94,104463872999476),(98,1892404),(99,1139534415682822360),(100,8523382169133892935827),(101,1139508573870653492),(102,896320791397974151),(103,1040451374985887949),(104,12953575476),(109,14942245541958624911366),(111,116562259910788),(115,1932090972137824281),(120,1148554254690189364),(123,20771337599837721755763337266649415684),(125,84122639949876),(127,86321663205428),(129,117107988783156),(130,4381522933448164993406141788733585),(131,86321931657268),(133,84122639835188),(135,117108257234996),(136,4686035992509906731073),(138,117108525670452),(139,117107988668468),(140,702645114753835061),(141,428359293447726618612752400430),(142,1035947775090065607),(143,7822122130718134927413),(144,1720444884026662977),(147,423386195674996755),(150,51682885181447),(160,127005539639431),(168,1117016417478754461),(169,1121515617180131380),(173,9187469457733635440692),(177,136352395141216),(184,8080619746528261734547),(185,139102986444973),(186,8302007728900203356305),(187,121508518396059),(188,477901076598062978133166014604),(191,1013427027905290373),(194,8302025743298578620569),(198,467994533489602041545992814728),(231,1315111018065862660),(232,6004321182859828933574743132520453),(233,1117016417277452433),(237,1540300898461999129),(238,95119098552372),(241,37782068178760806374227988),(242,11342749748),(244,11611185204),(246,11074052148),(247,774711505958502453),(249,1139534415481471191),(253,99143871166979901547937796),(259,127008022872199),(277,15839584420),(278,307041168527758110209454997532),(281,8781695134059420057773),(282,864795044049289269),(283,12483674284),(285,11807303351597028188180),(286,1265580220942393389),(289,8523368657784918974599),(291,124257968726189),(293,3579091732647842619414),(307,4095636594410694066220),(308,851250155071479861),(309,77078282337941882249027756),(310,1144011623473922198),(311,1139541010806177961),(316,140204712902876),(317,16040190086),(318,127556302217268),(321,9408884439714182652111),(324,14610298719827592028177),(331,140200685862964),(332,16980123825),(333,12483698833),(334,15235268758),(346,7084410015748688412725),(347,1648378493358686254),(348,1466420),(349,842263300809064500),(350,12013690932),(353,7748474768760792842387),(354,631425893375221598867894272053),(355,1072087508490764745174706987016),(358,11363433067675876794373),(361,76473265994280010949894196),(362,103914923008052),(363,106114818875444),(364,103366039601204),(365,97867541938228),(366,846774597487591476),(367,65289927318511755197464628),(368,118210721669252),(376,896269658335404054),(379,126035017979635242799349786),(382,869298093988085920),(384,105563183808564),(385,9372081020809457844379),(386,1013430876934185105),(387,37782769078483210838769672),(390,14905446628856040898589),(397,1441187617906696221),(398,4612122919274396909628),(400,1148557008301646014),(403,1585336894333083677),(404,2576128490155799620174094440808492),(406,9335115465172194959549),(407,614086269754229191598857232469),(408,139100906020916),(409,124830151204883445431672919),(410,7674768878700193783944),(411,106115556941876),(416,103915459944500),(417,1148524020469465248),(418,139100905775156),(419,1139538264241963181),(420,11363757328498919055401),(421,1135012671898640437),(422,1135011021691519029),(431,106115422797974),(432,140200686117036),(437,140203236442318),(438,972894631259168916),(445,140204712665248),(448,1010196854899879905402200621122),(451,139101174481056),(455,102762605791365006471888902),(456,1788117074863382532),(457,1022576859608056048777880059908),(458,68725181423645),(459,7969961797884849471620),(460,116008275722372),(461,1148554259522642124),(465,572025877857476637),(470,116561924366468),(475,1736788),(477,8117414155484079988869),(478,12953395252),(481,8707908162163903733966),(482,126457663250566),(486,140204712779965),(491,109411675840564),(493,12987985065750416695304),(495,118207835963539),(496,15053020595190753755202),(500,127006546428054),(502,102770059001050325406097428),(503,2515281262251981731508037960089628),(504,114860939934234693262360653),(508,85837127740363342447091732),(510,2211045113662849236721301633327117),(511,127557107581092),(513,127558517137613),(514,1148541614803247264),(516,572010483352510493),(517,1572928),(521,108211478896886720404004943),(524,76775939553963615659139092),(525,108211847831768195333365839),(526,228706941935676),(529,128452427041132916653998094),(532,1117024113858846924),(536,63144820480370397701593158669165928508),(545,38386863053418398359134228),(547,12953321524),(559,4612122919273859915805),(565,986374640124461203),(567,1032512115073613660091230625813),(568,122608030015634),(570,841892317138421679822616076308),(574,584376011005927966967048994868),(575,8302025744948517314766),(577,15503908999),(582,122113314269300151913193513),(583,3468379734762661847065),(584,1540282755446259737),(585,119311441748134),(586,9408839394919600947353),(588,14966907031),(591,65289927305010853933555862),(599,1121515609998917656),(602,563003286044237884),(608,1711436584253612092),(610,1531276106215890964),(612,129661795582611912733114394),(613,1117015317967151310),(614,1148544363515281623),(615,15089999660526313381934),(616,1787965337627672585),(617,1148538315932745878),(618,32040334654437557770166290),(619,8560329672984687091847),(625,1116985626589282441),(634,1062963875161890992),(637,2150173130585465956269840052797468),(638,309517049934616048954136403993),(641,4612122915424361234461),(642,1148541614735728785),(655,122060220833945),(657,623989487689483388551901184148),(660,563003285842878486),(662,2150175607069564678944540112306220),(663,193520556761167),(669,1540300898462031959),(670,140204712763549),(672,1540300898461999186),(673,140204713033916),(677,990910679572750469),(683,140204712665277),(684,139653010940109),(687,106115624149142),(693,31434469665966105781633041),(694,12953297049),(695,1035934029919518888),(696,3837359668177185939464),(697,623989790068512244248981659801),(708,13023869747031347748902),(711,139104865665236),(716,13208422760010325221414),(719,13208620918393862373446),(720,3837386691425358970918),(721,534854479835226631924347887669),(722,105015374389413),(725,869299194304897169),(726,124830114018639879542071318),(730,15503900841),(731,2040039),(735,2039977),(738,3468379737509561810964),(739,1144045712428294318),(740,140204712845519),(742,4021867631414518071340),(748,8117504253867792375948),(749,139102986289204),(756,38386973864497126689980463),(757,572025878662783005),(759,11806479192864413949969),(760,1139529467276009619),(764,1022615550694565007523274342422),(765,869299192425848982),(766,1144045712428351662),(767,139104865493118),(769,140202833830081),(770,14227914836),(771,4612122919274128515092),(775,1148545463832150192),(777,1878109352683544658),(781,10268745780),(783,139098758258740),(790,140204712902719),(793,1878054376632369229),(794,31133049881308641494245398),(798,1711436585125765173),(805,106113409384500),(806,139103724871892),(807,968391031027605556),(813,7139717697535322645810782765695020),(814,16980435108),(815,1035946126090641542),(819,17114833084),(821,76473265944737116312862772),(823,115465919361883271307444302),(833,8117526774611486359576),(834,6652887866915944311476880993730564),(835,3481897),(836,14499438108649850052614),(837,1787965337157812228),(838,4612100396326712680468),(839,32038674262801896899411984),(840,1823994134176776196),(841,1842008532686258180),(842,3514711),(843,15385147558008749203476),(844,38386973855493776128655380),(845,37782326446705681499455508),(846,3547445),(847,11400650854581838192669),(851,3481873),(852,3547409),(853,569517707998579912017085382804),(856,3449113),(858,3514649),(859,3547417),(860,9408979024651333673148),(861,968391028141875336),(862,3350811),(863,3416349),(864,4612149937023467560989),(865,3514653),(866,3547421),(867,3383583),(868,3547423),(869,3252517),(870,3252519),(872,3449129),(873,31433842382078812268707848),(875,3547433),(876,1769972931565568044),(877,124826092160020613624643613),(878,1783483730447679532),(879,14352044320389790793794),(880,1819512527466643500),(881,1842030525603495980),(884,21104029996755581542543990939839856693),(885,1720444885033271343),(886,14647097636781151133702),(887,8486502191235264528531),(889,7121222419309793493125),(890,14942340130748496445506),(891,124825649582289029129879566),(892,7748194943147648823083879971110956),(893,954847243776589908),(899,3547457),(900,3252549),(901,168797668231353639991157475904853425307652),(902,3318109),(904,1855540226450571272),(905,140204712779966),(906,3449161),(907,3481929),(908,3514697),(910,9408915964910768808070),(911,274854729019115366590001463342),(912,14610298737421724516418),(913,84122774044758),(914,77077507502623843809411206),(915,1117016417478811854),(916,51177427936563469212387987540404125700),(918,262472305868950137102397882384),(919,563003285574426649),(921,4686035995259021303868),(922,17114325164),(923,1139540462392582301),(924,126457864577158),(926,3579091739247999860806),(928,3449175),(930,139103723774005),(932,136354073264332),(933,67103352950438941372235908),(934,990910679572848773),(935,108312164229252),(937,136349710737540),(941,3514721),(942,2398355985746165399560),(944,3383655),(945,139102986444974),(946,3449191),(947,3481959),(950,1116998821802614812),(951,4686035998008136097852),(954,980554901272097694702830632989),(955,130857454805197),(957,4095636594410358423596),(958,140199679328406),(959,140202833797292),(960,14648255077280829849604),(961,9335065929974743187604),(962,1013430876934693071),(963,1148541614803321039),(965,4685936913315352748054),(966,9372062950878026932277),(970,572025877991792700),(971,47522051017484428944849675546773340177),(979,702645110458195989),(980,3210003713942578470932),(981,1116979029519540358),(982,1585320401323032655),(983,1013427027301343385),(986,1148541614467752086),(987,1013431976714281105),(990,954848891298914397),(991,1013430327111753888),(997,9371648620262064889941),(998,15089819494550180372486),(999,1121514519010779269),(1001,10330559516385485201430),(1002,11363464594522804396052),(1003,9297843628468399939605),(1004,1148524019664003225),(1005,1265568125979082774),(1006,8302025743299115630788),(1008,262463238002884740209226858500),(1009,109413353537668),(1011,2398346974700297912356),(1012,140200685658164),(1013,959370086669557812),(1016,136349240836228),(1018,8597155632980245651604),(1024,1139537163924963430),(1025,15385147558008749203492),(1027,1585406721173233756),(1036,62871263900930670324727948),(1040,1540287703718486098),(1041,626473226892776360596723966005),(1042,3579091732646768836616),(1043,3579091739244912386068),(1044,12751913012),(1045,1720444885033271358),(1046,140204712632477),(1047,415997727293612129220444586037),(1048,114860497212369227316109380),(1049,7748727289405614060789395989651518),(1050,122113314174702019548758057),(1051,3468379737509561810952),(1052,436896997308571656),(1053,1540284404713701398),(1054,11363577191111498047513),(1055,3383639),(1056,139102986289309),(1057,3416445),(1058,4612172460519632535612),(1059,37783433354953239219109968),(1060,4612235516962065334364),(1061,1071984270166614182),(1062,140203706269907),(1063,16980590812),(1064,16980336853),(1065,31133049971380634846961686),(1066,66498779238544706290983045),(1067,1540282755446104086),(1068,1130524467246309524),(1069,140204713017564),(1070,1531274456680013844),(1071,3383679),(1072,4686036004055584063548),(1073,4686035995259021279292),(1074,37780887443024900887068680),(1075,8707908152267560771760),(1076,1540284404713701401),(1077,193522435891277),(1078,140204712886460),(1079,3800443658184345960468),(1080,4612235516959917588540),(1081,1139547059999383758),(1082,436899747228860438),(1083,3137889),(1084,210562987049040),(1085,3416405),(1086,28412966764657727445843988),(1087,2892097),(1088,572010484359241776),(1089,2398355985748044693524),(1090,3449173),(1091,1139534415682314385),(1092,1139534415078359193),(1093,12819341489),(1094,1441291535378817084),(1095,1387141674538803220),(1096,210560839303216),(1097,2064508),(1098,123708011520157),(1099,1116976830227316788),(1100,16980345020),(1101,139104060145843),(1102,262470492037476332793191841836),(1103,1148555358832640172),(1104,423386199433322521),(1105,106115624304809),(1106,9372062935482716618805),(1107,15503909071),(1108,990910129816936500),(1109,140200686010518),(1110,104464947290247),(1111,1139534415682797773),(1112,16711868629),(1113,1139516820409344160),(1114,12617678900),(1115,15503843526),(1116,3416373),(1117,139102986543292),(1118,139101979771037),(1119,3579091736498750930966),(1120,8707908154466382413956),(1121,10920940901734180749329),(1122,7637744768020833730696),(1123,97866468073524),(1124,2080894),(1125,3514709),(1126,1720444883154198590),(1127,139104194724048),(1128,117109934825524),(1129,3579082717203525869585),(1130,1139537713949221070),(1131,15384967400829514850324),(1132,314470321470415540720478142508),(1133,463924094107836498),(1134,153933305774097),(1135,1139516820409262233),(1136,37783433282875301464145940),(1137,14020097521897922011165),(1138,869298093920936096),(1139,4686035995257544884284),(1140,53332153065494),(1141,13023838211936069525533),(1142,3137879),(1143,175930383802416),(1144,3837359668177857445896),(1145,1589827848435712008),(1146,3837359668177857462280),(1147,1531277205324841037),(1148,12101528030948404568089),(1149,1711498158918287452),(1150,139100905914420),(1151,4612122914324044029969),(1152,4612235510914415722556),(1153,11007066164),(1154,119861063303365),(1155,1535784652907249672),(1156,139100905914525),(1157,12751806599),(1158,572024229395562561),(1159,4686035998007800537158),(1160,12544222866021097578525),(1161,1711437685778513980),(1162,106114550431894),(1163,3579091739246523301948),(1164,140203236532443),(1165,37782510824075525559132180),(1166,6493974569610130817105),(1167,4612235510914550038588),(1168,130857454665901),(1169,140204578291884),(1170,4686036004053637832752),(1171,1071984268556165296),(1172,238045945298952),(1173,1585336894333091919),(1174,15938549880221713530900),(1175,4685909894466367594516),(1176,193522570109020),(1177,1261030437330010129),(1178,4612100396326712680473),(1179,106115557081140),(1180,1531305793096949828),(1181,12617809972),(1182,15975348768584749072392),(1183,140200283308198),(1184,193520556744781),(1185,1148555359772344495),(1186,65894427121817113412665477),(1187,8117504253867792375965),(1188,139101174472756),(1189,103915527053364),(1190,1711436584052219964),(1191,15385147560759206117436),(1192,139103792021668),(1193,2213847999418284015624),(1194,15384967400829044949012),(1195,117108995465268),(1196,1139540461251690660),(1197,11363577184513824161817),(1198,138001461330070),(1199,136349105725449),(1200,3579082725447514095624),(1201,1261037034668236817),(1202,139101375791268),(1203,3394583752915957235732),(1204,14429765779),(1205,153937466564628),(1206,2398315440155648008200),(1207,1139548158973976733),(1208,140202632290356),(1209,8523409190731657134287),(1210,27808430166937916458303496),(1211,1139547060267884750),(1212,2629913),(1213,1720513056432185438),(1214,1013428677710028960),(1215,122414069709916001290829830),(1216,1477288985042141192),(1217,9408852906269715611783),(1218,2398346971950914674710),(1219,153934379556886),(1220,119996218070699937080950789),(1221,62870636653085369849487502),(1222,15790975927630359339028),(1223,140203706245335),(1224,5111711971772292256281481385705525),(1225,3394583752915957219336),(1226,1013430327178879126),(1227,1062972121566273712),(1228,986407079945412756),(1229,1441187618913329169),(1230,972895731307806868),(1231,1013428677709635731),(1232,1860056472005304385),(1233,5756068781163868618805),(1234,1139540462795194525),(1235,130857454641328),(1236,13825794191),(1237,10920940892388331929625),(1238,9150598493086475280597),(1239,1130522268155822230),(1240,13208364209916567248966),(1241,124825649627337670324174870),(1242,1531271707766267924),(1243,12544348967910376710169),(1244,249),(1245,16711950551),(1246,129755526881444),(1247,139102986657980),(1248,1013428677710028948),(1249,7674683292164526555269),(1250,262466865186185465618499870747),(1251,572025878327337020),(1252,139650863194285),(1253,63473212966837899587181743815665393708),(1254,4686035992508765642769),(1255,136353871487108),(1256,1148555359034204353),(1257,8227810873904600940604),(1258,1071986468787331217),(1260,106115557081245),(1261,12953551008),(1262,436896997979791385),(1263,13356122247),(1264,1116996071815430196),(1265,1261030437598470149),(1266,15237479035876493942822),(1267,69521204589670400624230553),(1268,106114214764697),(1269,12544348973407935283220),(1271,1013428677844263072),(1272,8302021240249377882269),(1273,193520556802139),(1274,572004986129817625),(1275,972865490711134341),(1276,972894623742074901),(1277,9335020892328060756020),(1278,127006546477231),(1279,7121298993149788815517),(1280,140200686010534),(1281,990910129816895621),(1282,1013431976379195542),(1283,16980590780),(1284,6490680590218210865775342848057392),(1285,1116998822943662096),(1286,761196308224704647),(1287,68010268680586249578455185),(1288,140204511650014),(1289,119696643127111072675889218),(1290,71334740884036637108084869),(1291,572024229194113084),(1292,138004548583588),(1293,9298113844446847803421),(1294,262463238002884740209696759812),(1295,11745280052),(1296,981900731069595794),(1297,9408852906269715611798),(1298,4686035992510108016669),(1299,4686035992508765798448),(1300,1117014218254196942),(1301,140199276494900),(1302,4686035992509906690070),(1303,21103644591356310488466182758950354988),(1304,140200685781044),(1305,139104932757692),(1306,140203236270257),(1307,1035932379578171444),(1308,16980123808),(1309,4686035998008270356542),(1310,139101174472878),(1312,572010485097603134),(1313,140203706007731),(1314,12101951378110745485337),(1315,1720444885033402430),(1316,1720444885033214017),(1317,17114579116),(1318,1787965337627713540),(1319,1139540462862106693),(1320,572025879401078837),(1321,139101174177937),(1322,193520556793941),(1323,106395802780203537243062297),(1324,38386973864503724162400276),(1325,4612122914325856165917),(1326,9408979024651467980990),(1327,2150158270771006118245676664365097),(1328,53199119357155448965939336),(1329,210015244501051),(1330,14647975849154721423385),(1331,3137817),(1332,1724930338490368022),(1333,1004350550357254152),(1334,1711436584052031547),(1335,1720444884831576111),(1336,4462662491399397460933783316537352),(1337,77076990962261833972629639),(1338,572024229395660865),(1339,1711436584052072507),(1340,5679337158002905117586178705793049),(1341,106114818867350),(1342,1535784104292442194),(1343,122407650382623477678571586),(1344,435607955214782193932870705013816843116569),(1345,1720444884026638383),(1346,1040455223410811033),(1347,139103322153148),(1348,990910129817288852),(1349,12101532530699875459097),(1350,17114652865),(1351,1261037034668236822),(1352,153934379556884),(1353,175930249584699),(1354,1585335794821365789),(1355,2213848007114865426452),(1356,1148545463832068262),(1357,14094897809208564785231),(1358,193520556818511),(1359,193520556679197),(1360,1585320401322893335),(1361,1720444884026400827),(1362,123314344747337198137344066),(1363,140204712927439),(1364,1441221704109383721),(1365,32947139699609123953328172),(1366,194065480204296),(1367,14905446628855839596585),(1368,127558852821167),(1369,117110941655092),(1370,106115489988783),(1371,4686022485558174400572),(1372,1711471770773463132),(1373,1148548762098712766),(1374,9150584978438899777668),(1375,572010483352567861),(1376,999917329072046230),(1377,3837359667078345834504),(1378,2398355985746165415956),(1379,13208337187766832341039),(1380,4685968444013859799102),(1381,4685968442362645954608),(1382,9335115471767049961629),(1383,572017632325673008),(1384,140202632290476),(1385,869299193499558033),(1386,2515281262251981731506388558430236),(1387,16980082875),(1388,1139548157161881652),(1389,519972560685230348484702883481329345216556),(1390,572025878663102524),(1391,1130534363924848806),(1392,122408425186410819356295234),(1393,4686035998007800537108),(1394,1121517267924459668),(1395,3579091739246523285552),(1396,1896029188494884872),(1397,1585335794821480533),(1398,140204712886463),(1399,1585335794821480477),(1400,12953534641),(1401,15089733919008555704326),(1402,106115489857681),(1403,235859270705246),(1404,2576175538225075449395465035399212),(1405,2941209),(1406,4686022494356415168604),(1407,1720444885033402462),(1408,66498484090639526938181777),(1409,140204511314095),(1410,140204712829133),(1411,2150098845719558013830939430526982),(1412,23623114831),(1413,37782510954696407897251876),(1414,9335115464621499588753),(1415,102763306790158905553362969),(1416,119860593467525),(1417,131407076188294),(1418,16711868569),(1419,193520556818449),(1420,515044718053547161499015979150),(1421,980554900497293909560847351874),(1422,58492522495126516876928229926137987113),(1423,127557107744932),(1424,9335174015816043831444),(1425,999917878962176153),(1426,139102986404013),(1427,4612122919273994035229),(1428,1531277205459083284),(1429,972895727280791687),(1430,4685968444013859692606),(1431,69521204589670402033369222),(1432,2040024),(1433,238048629997616),(1434,37782510954696409709248534),(1435,126034427818946618084982790),(1436,6493974569610265034833),(1437,193520556761168),(1438,1441187619047645213),(1439,107),(1440,972895731307823254),(1441,1540287703718486038),(1442,4685909895568429662255),(1443,1013431976379195590),(1444,626468994656067309355330682942),(1445,106115624304815),(1446,968379483269791796),(1447,1540353673946374166),(1448,97867072053300),(1449,972895731307823239),(1450,14020966716625669070893),(1451,2398355985198288879636),(1452,990910679573217413),(1453,102770058275970783923052564),(1454,140202632265903),(1455,968378385436033177),(1456,119996218070699937080983573),(1457,4686035991409254187037),(1458,140202833731774),(1459,11363577191111095369757),(1460,14647975838706609340434),(1461,140200685781139),(1462,9335178530960543547549),(1463,1139548160517480621),(1464,140204712665261),(1465,4612068857383009550348),(1466,972895731106570390),(1467,628941248031101359237451366550),(1468,11342610484),(1469,139103321694260),(1470,999917878962176135),(1471,1121518367436087431),(1472,11141300276),(1473,972895731106242695),(1474,139648044269620),(1475,153933305790481),(1476,2039913),(1477,1139528917520195737),(1478,1130525566757953671),(1479,9408852908468806017232),(1480,12617850932),(1483,1139529467276435661),(1484,8302034751047790502041),(1485,16711876777),(1487,2695489),(1488,4685968444013859700798),(1490,7563957791726800871560),(1492,129757943029936),(1496,69521425955105635693084806),(1498,11141300371),(1499,127556503576740),(1501,17114833116),(1503,16711852185),(1504,140200685912214),(1512,1441220604597878837),(1524,463924093771915289),(1526,129757942677573),(1529,118209446748295),(1530,1148541614467629209),(1531,106114617516182),(1533,4685909890619486216212),(1534,8301827550826086908040),(1535,1261030437329993745),(1536,972895727750684807),(1537,140204712763580),(1540,38388006954236044213231703),(1542,193520556802065),(1544,1130524467044843668),(1546,140200685994144),(1549,972895727750684820),(1550,116561924366501),(1551,1139538264174731440),(1552,1013431976445812881),(1553,1139534415213011092),(1555,123314344747336099095494722),(1556,89464348038143194538647559),(1558,1540287703248216083),(1560,13208364209916567371863),(1562,1148541614467260561),(1564,1540287703248683030),(1566,8301994206003068993669),(1567,9408852905719624155286),(1568,1013431975707672733),(1569,14020088513049064382509),(1570,1022438075987951764),(1571,153937466564616),(1572,193520556818509),(1573,175930383802428),(1574,119311306506264),(1576,1071984270166507670),(1581,108202698242201285848244262),(1582,1071984268623061157),(1584,262470492037476332790507159556),(1585,7121298999746992775313),(1587,76473265962750964663812252),(1589,139104060407987),(1591,562997787881807901),(1596,1648378493358686257),(1597,1148555359906676908),(1599,1022421581635739802),(1602,118209446723737),(1603,126457663250599),(1604,972865490711109768),(1607,7969952794534355206277),(1608,972895727750684808),(1610,116561924366485),(1614,153937466695705),(1615,8302034749398522790045),(1617,999917878961815702),(1618,15089914069593136472110),(1619,17614238568164229386743457245607403566),(1620,15237582618667923464254),(1621,11843381709105365966910),(1622,2150190453584401461496005454520324),(1623,4612122914324849532953),(1624,11363464594523139940357),(1626,423386198426460168),(1627,10920940892388331913241),(1628,572025878662881333),(1629,1860043276791988246),(1631,11364333881070241357844),(1632,12987079838376689066064),(1633,15384967400829514850329),(1634,7969714099905612619911),(1636,129757540286501),(1637,1387177408666705956),(1638,14093884496543895789647),(1640,122113314174702019414540329),(1641,1338760365869130634451910846971913),(1642,12953575596),(1644,126035017979635242799374362),(1646,14905541226988472623148),(1651,1783483730917580844),(1653,89464532510089730620424200),(1654,17114652870),(1655,119688268305299409180672066),(1657,188022327492615),(1658,15089733919010300411908),(1659,140204511649982),(1660,114861382656075967737856044),(1661,140204511576257),(1664,15839584452),(1666,13154754729),(1667,14020088505352482988085),(1669,14905446628856040955950),(1671,139103791775908),(1681,15089819494548301324294),(1688,869299194305134752),(1689,15101075613),(1691,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613013,get4 s2613013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204217dc1c3088d 0x22542da87c70d82 0xec40580030912 0x21745a7832e8673) (w 0x1abc356887b107e 0xc19c87d10fa6 0x122425c803b1016 0x1ec4076812b08da)) (q (w 0x16bc13e403b806a 0x34da00ac817002a 0x1adc0a580d50c96 0x3144088c390e8e) (w 0xec00a87d100ce 0x115c01a87b10256 0xecc12283fc802b 0x166c0c181810cb2))) (q (q (w 0x186435f88430ec2 0x25d435786ad0c2a 0x1f1c69b84f7028e 0xc244a48337103a) (w 0x27843d881f100ce 0x16c412d82050246 0x20a405e82e50fa2 0x3441de8811146e)) (q (w 0x543f78b3f018a 0x13ac52c40358572 0x113404a88188077 0x2b424f874900f2) (w 0x12b44ca816116ea 0x8c411784690386 0x4ec3f882c114f6 0x1eac01d87c6817b)))) (q (q (q (w 0xb9c1a7815d01aa 0x207c05e880b0a72 0x4ec3f882c11156 0x14e4079803a8297) (w 0x2b4514898a8077 0x10d44c54245845e 0x9141df84a3084e 0x1e40b88091033e)) (q (w 0x1fc4234813b02ae 0x5c43d5815882e3 0x207c01d87c70676 0x202c173834f1156) (w 0x25a4105814b017a 0x1fc41608a7b045e 0xb0453d82a50276 0x1db20a5c13b0fe2))) (q (q (w 0xb9c1a7814b0076 0x22ac40f80bd1016 0xee09d87f10582 0x3414680815513cd) (w 0x11e40bb839d07be 0x1d5c43d81730bae 0x17ac2758561103a 0x1e8c3e3844101e6)) (q (w 0x14e401d81bf036a 0x8c440f80bd1016 0x11a41608a7b1156 0x1b6a01dc13b0fe2) (w 0x2cc144835b0622 0x116c1d080a50d16 0x11e41c7861d0c2a 0x1d54354887b1222))))) (q (q (q (q (w 0x14e42b0875f0eae 0x19427580f30882 0xf641d9838e817b 0x1d642d8887b0e2a) (w 0x8242b088110eae 0x207c24a8bc10a4e 0x1fbc3e88065017a 0x1e8c22080330276)) (q (w 0x1f1c27580f3037e 0x52e0e1880b036a 0x17ac12886651039 0x9b440f837d0436) (w 0x2f044568625122a 0x2fcc5fb820109c6 0x6d440587c70296 0x52e005813b0386))) (q (q (w 0x2f043d180bd103d 0x5643e8804100d2 0x11b40bd811f141a 0x1a6019800b0fde) (w 0x6641d682570b21 0x128c2388559105e 0x2c23681570086 0x19a208fc4ad0cda)) (q (w 0x1364274881d0bba 0x56406a853914b2 0x1894314833b023e 0xbac174834f19aa) (w 0x202c09d835f0926 0x47e01d8c01095a 0x8c43d18a0b14c1 0x66651c881c82e3)))) (q (q (q (w 0x21ec1d9838f09d2 0x19458b88f50eae 0x16c406a81710882 0x8144088159122a) (w 0x47c02382090082 0x1a43e380330a72 0x52c60084ad1016 0x47e3e8813b0076)) (q (w 0x47c40f83650bf5 0x12b440580690f8e 0x4ec01d814b1802 0x202c03487c713d2) (w 0xec0a58c01095a 0x8c40bc403b8276 0x1a466a85fa80d3 0x1c3d58159003e))) (q (q (w 0x28e41a6401f800a 0x335448a82eb11ca 0x17ac60a881e80d3 0x47e19e8249103a) (w 0xd0c40e88ff1415 0x17ac0cc414b86f6 0x8c408f814b103e 0x202c00f87c700d2)) (q (w 0xec09d89f7095a 0x7ac2ee8958803f 0x1d5c43d8479073a 0x14e42f58561103a) (w 0x2072034c4eb01e6 0x1a440f8b7114b6 0x1e8c22081b50f8e 0x1a60e1880b037e)))))) (q (q (q (q (q (w 0x19f42f6855f0415 0xbac2f58625103e 0xcf41be881d05ce 0x1f1c002822f00d2) (w 0x1a60e1880b036a 0x23ca08fc67d103d 0x14e405e85610772 0x1f442d88065023e)) (q (w 0x20445fb82750c4a 0xfa448a8a7b05d6 0x1104275806919aa 0x6d440587a30f8e) (w 0xec00f81c3037e 0x2d6a00fc7ef0276 0x201201dc8b910f6 0x5640b8015003e))) (q (q (w 0x15f200fc1d719d5 0x2012034c9ef12ee 0x54c31840bd9372 0x52e1348a32823f) (w 0x1a3418c846f129d 0xc6c517415389d2 0x15ba0b8c3731552 0x13c434b41799146)) (q (w 0x1cd433e4199864a 0x11942318a20840b 0x33602680cc8413 0x9162e981e90b25) (w 0x13ea128c5331009 0xb7212bc53f0a8e 0x29340a6426983d2 0x9d629c8a6284db)))) (q (q (q (w 0x2c8a13ec0ed11b9 0x75423a4311895a 0x3b42c5858d073a 0xe7c21e83d0865f) (w 0x2d9c30e83ec8673 0x107c551433d81e6 0x16621a1caab0b9a 0xa12eca6f04ba)) (q (w 0x31bc001435b944a 0xdee4dc87d086bf 0x1adc1c7c75b14ad 0x105418c84308743) (w 0xefe49c82dc877b 0x187430a869f16cd 0xf464c688cb08ee 0x20121f6c5131175))) (q (q (w 0x22242c743fd9686 0x10c62a48748883f 0xf8c58c80ab046d 0x121c3a78300886b) (w 0x118e4ab810f0e9a 0x11be02d86910919 0x5a1a1c3431395 0x5e390872d0e12)) (q (w 0x14b223acb9106f5 0x1f2223bc65b1612 0x16a2243c7bd1436 0x20c2246c5a70e3a) (w 0x1ba2249c87b1086 0x148224ac4570632 0xdea24fc3e307ce 0x3cc1e844b78b7e))))) (q (q (q (q (w 0x151c05281ae87a3 0x13ee534867289c7 0x57c289c0431681 0x1486254810f0272) (w 0xdea111c22306f5 0x7941bd42ab8556 0x3ec15e82da83cb 0x5560aa82968a5b)) (q (w 0xb7a14bc0d11051 0xb7e08784a90a42 0x287a01ac0350ff5 0x14fe49b85218276) (w 0x2f429f82df0069 0x4d409c87f0806b 0x2f458a8034826b 0xb7e0df8cc4806b))) (q (q (w 0xdea29fc6c90141 0x56c3de455f9736 0x48c41d415b89b2 0x1f1a2ccc0351462) (w 0x207a0adc4f102b6 0x224c31c859b81e2 0x23222dac8b51292 0x20fc3ad85991262)) (q (w 0x16d432b87890f22 0x2524449815b0612 0xd41da88b5066e 0x24dc4fe811f1022) (w 0x47c40582b9116a 0x24f439d411f85f6 0x47a0adc9b500ca 0xd3c51d4599912e)))) (q (q (q (w 0x16664dc85988b6b 0x1a620aac1550c61 0x15022dfc0030f7a 0x1f044da8731107e) (w 0x43c08380d50b7e 0xbec2cc8457023e 0x20322a0c035076a 0x16fe17d811f02aa)) (q (w 0x16fc2fdca7d1651 0x115c08f80d50a82 0x17ea2a0c0350b32 0x166422b811f01aa) (w 0xbec2a0880b006a 0x1b6036837a8a83 0x150440882b90281 0x47c07d810b0fe2))) (q (q (w 0x1fdc06a8ae28217 0x122408788011126 0xbec4048035023e 0xd608585b70a82) (w 0x16dc01a81551029 0xd608f85410216 0x1bcc05f842b0159 0x1bc0df822f0546)) (q (w 0x42e28a818480df 0x47e1cb813914e5 0x171c0a0c5d30c19 0xbac66a836306fe) (w 0x2dd42ac845302c2 0x47c5be8b831682 0x4e40b081c305be 0xe5c12186bb072e))))))) (q (q (q (q (q (q (w 0x87c1bd411f8d76 0xdac51a89268273 0x5562d98ced0bda 0x155414186211421) (w 0x87e09d8a2a830b 0xde41a982870dc5 0xa8e5548ca506e6 0x15ba16fc5d716dd)) (q (w 0x1d8c1378cd513fa 0x3ec180426f82e6 0x1ebc37d40fb8266 0x4cc09b80110e9e) (w 0x26c22585d88023 0xd4e4dc87f085f7 0x16aa1bfc4c10969 0x2de41bd439786ca))) (q (q (w 0x13064db80028857 0xa265c4270995 0x2c3c0014541921e 0x166608989448adf) (w 0xcd2067c3e3019d 0xd9c5a54335889e 0xd9e1b38b028b7f 0xa2eccaeb0005)) (q (w 0x11a437745fb8c0e 0x17362e085cc8c0f 0x1ba318c0351699 0x1b04001406f800a) (w 0x170e2e1871e8c97 0x27a32dc5c11555 0x98c12e409f84ee 0x9de01a846284bb)))) (q (q (q (w 0x412015c0070055 0xc941e841058366 0xa7e14f837a87a3 0xdea150c2a106f5) (w 0x7741bd41df83be 0xa4e149837a83bb 0xdea154c2a906f5 0x16e41bd44638b7a)) (q (w 0xab6156837a8b73 0xdea14ac29506f5 0x1cc1bd407580ea 0x1c6038837a80e7) (w 0xdea035c06b06f5 0x7f41bd42198432 0x7fe0ff837a83fb 0xdea101c20306f5))) (q (q (w 0x79c1bd41e183c2 0x85e10b837a83cf 0xdea100c20106f5 0x86c1bd421d843a) (w 0x886110837a8437 0x7ba105c20d0415 0x83403c41ef841a 0x1ee106807a80f3)) (q (w 0x27ca106c5c115b5 0x80c2d4437b89ba 0x16f615582208b53 0xb922e0c36502f1) (w 0xae43f546779486 0x13462688a128cfb 0x1a66011896906a5 0x88a34fc4630c15))))) (q (q (q (q (w 0xa5411b46bb8542 0x13a468346c18542 0x8645da83528db7 0x124210cc07300da) (w 0x1062371c805076a 0x10c2374c81d0632 0x44c24244318a9a 0x28021d3c461074e)) (q (w 0x241a946ef8406 0x164a004c00f001a 0x1f72006c5d1074a 0xaac308400f88c2) (w 0x1bee1f280ce8de7 0x1ec43ef83190f51 0x2074379870981aa 0xf0c3108c450cc6))) (q (q (w 0x342e881d503ca 0x1bec40885b10896 0xf941f185af100a 0x12cc28683a5001e) (w 0x118c308400d8962 0xd8434046f38556 0x26cc40f85270bc2 0xed409581db0922)) (q (w 0x17443794361907e 0x2acc04e44918896 0x34c2379c02903de 0x6f40cb818b18fe) (w 0x16446228027013a 0x165a013ccd50de6 0x17842bf896315f6 0x18343e385911276)))) (q (q (q (w 0xa9404d824f04a6 0x1e8c225840f004e 0x1ec424883b5001a 0x3c40288110966) (w 0x1744258850d074a 0xbb41a6820a804f 0x111c4d183890232 0x16443148c45055e)) (q (w 0x26e0e280610966 0x335404d81ef088d 0x28542078093012a 0x174401381c5089a) (w 0x9e28683a50922 0xf642728413002d 0x1d8438b831f0306 0x1acc40e86bf107e))) (q (q (w 0x53c1f686af0d5a 0x15741f580d505aa 0x19c1da87ef102e 0x139420a80168137) (w 0x1c5c0c1882107b2 0x1ab435986bf107e 0x2761da814f0d5e 0x7ec38d86b71939)) (q (w 0x38c06b86930e1e 0x2074019831f013a 0x198c22a84650732 0x7bc04d8c11090a) (w 0x34236855d07d6 0x1f7c1da87ef102e 0x12cc3d88067004e 0xe9400788051022)))))) (q (q (q (q (q (w 0x5a04dc4b10a1a 0x117461883d9082e 0x1acc04e87610e2e 0x20740a7831f0d5a) (w 0x15fc622866301aa 0x1f1c04d85911432 0x103c03e8093012a 0x11b42ae83eb142a)) (q (w 0xed43f78817001a 0xe9400788051022 0x19c01387df0a1a 0x2bc25884b30f62) (w 0x743424017889a 0x30b44d5821503ee 0x19c1da87410da2 0x5a00ec71511f2))) (q (q (w 0x4ac36940178ba2 0xae408a82dd03aa 0x20742f783190f8e 0xa344cd830907da) (w 0x1e8c146801d0e02 0x342368067002e 0x204425987b10fde 0x14341d2800f100a)) (q (w 0x3625880270fbe 0x79433187091039 0x164c3108c4503aa 0xf8c2e884630786) (w 0x3c40284b307ca 0x9c258850d074a 0xf405d400d801a 0x1bec006400f817e)))) (q (q (q (w 0x93c01481ee801b 0x112c2e88591081e 0x9e07e815c802f 0xd4a014c0731879) (w 0x26e6448161026e 0xd4a013c133004d 0x20ca04ec09b1216 0xbac174834f0c52)) (q (w 0x20fc10185ad0246 0x1b41a940bf90be 0x17c0e840d78136 0x636683910002) (w 0x27dc60080f906a5 0x77c10d405f9836 0x80409f82ea81c7 0x4de03a816081f3))) (q (q (w 0x185c0d081a30ce5 0xb0a0b0c2cb0302 0x82c172416f82de 0x65e22780b88317) (w 0x2560e6829f012a 0x2d020d0c2ad0445 0x2d644d141cd965e 0x7ee1d5899c83a3)) (q (w 0x11840028b2b023d 0x88415f86c0823f 0xeac3274215990a 0x26e647809a849f) (w 0xb0e3f18b5306a5 0xb5608b87cf1205 0x2dfa1c4c8910ce1 0x2144230813f16ee))))) (q (q (q (q (w 0x17c408983528733 0x11840e643c39642 0xf8e01f8512839b 0x25a417382710415) (w 0x882138c2c1027a 0xf9617582e90b4a 0xafc17581fd046d 0x202a207c77d0e6a)) (q (w 0x16e411044139372 0x23403744178406 0x236189888e80df 0x4e2223c13316d5) (w 0x222c10e43e587ca 0x1c40d0444d85ca 0xd5c2f28a468343 0x109621284f488ab))) (q (q (w 0x109422489970945 0x12c615588de890b 0x198c47e84011285 0x13d632185d51806) (w 0xf1456084bd0941 0x4ec1e284d28943 0x12f61b280f8878b 0x10411b81dd0445)) (q (w 0x7f433b41ff83fe 0xd342df45138bea 0x165e21384a28aff 0x19922d2c123152d) (w 0x307c60e45ad9292 0x1884360858b12a2 0x173c44c884f05fe 0xf5c31842ff88c6)))) (q (q (q (w 0x16fe5928a4a87af 0x18422f8c03103dd 0x18c623185d30542 0x2ec22b9c4450ae5) (w 0x1dda327c54f1306 0x248413546638b66 0x1da135c5ed0c1e 0xea450c40218042)) (q (w 0x193a0f5c5df03d6 0x12945a38681085e 0x5021d4c54f08c2 0x27fa0a0c4450be6) (w 0x7fc10e442f837a 0x177e2598b9883ff 0xd4c09f80cd187d 0x188c312877f03d6))) (q (q (w 0x242a789d10c0e 0x181e301836516ca 0x188428683a5002d 0x183e4be8008802f) (w 0x15dc22285010011 0x12cc0e185df12fa 0x1415f818a8a03 0xe2c04e82ab15e2)) (q (w 0xa406b409d804e 0x9e25981c3004e 0x12944f787bf0c1d 0x27c408580088053) (w 0x8aa06bc1c313de 0xa7c12c410b8ba6 0x16320c5c1e10122 0xd4a14fc5dd03c2)))))))) (q (q (q (q (q (q (q (w 0xb04036c06d00e6 0x80409f8b808bbf 0x2e34589849a8c1f 0x126e33f86810c46) (w 0x22332c43b0f59 0x17540044673915e 0x1a16045891c8cef 0xd942e0851313b1)) (q (w 0x1b362e988c08a27 0x16fa19ec87b0679 0x20b400485530a16 0x62a285c5c90a7a) (w 0x77435d418b8bba 0xf5e1eb8bf483bb 0x16341ce8629077d 0x25344f543bf8b26))) (q (q (w 0x14f6274887b1086 0x328a154c2a918c5 0x2eea2c6c4ad0276 0x212c64245bf8c9a) (w 0x1b0420b45dd8406 0xb94099836900da 0x16e4101884b18a2 0x112c00443698bda)) (q (w 0x2844310826b0506 0x16a2141c9190a9e 0x12322d4c6ef0c52 0xd9417585a9009a) (w 0x13637786290406 0x17b44c781850011 0x13d44c78008830b 0x269c0c2448d8b92)))) (q (q (q (w 0x61615585ed0b72 0x1f8227ac54f0b19 0x6cc580458d99e6 0x1aee37687288b53) (w 0x188c32489730011 0x9a61a082688d83 0x2b4a1a0c86b08ed 0x2c2437a46d386ca)) (q (w 0x339a376ca551282 0x20a235dc3550d76 0xfdc2e646ef8276 0x210c67c894e87ef) (w 0x1adc53246f389d2 0x1aee0fb86ba8df7 0x19ca2abc5570b81 0x31e2a78aa7018e))) (q (q (w 0x2d9433f86490011 0x1bb437046738a9e 0x29dc1fb470986a2 0x210c27486db129e) (w 0xc4c53643f78632 0x12342fa88fc8db7 0xd4423b448d8cce 0x31040a0800888ef)) (q (w 0x1c3e15381bb0a0a 0x17b448c86630011 0x1c6e0318cd28cc7 0x9e4283c5070011) (w 0x128a38ecb050b92 0x22025cc870096 0x44c501471f8822 0x89c32d863c8e57))))) (q (q (q (q (w 0xafc64382ec844f 0x18f663d889f0be6 0x18f44ae81fd1245 0xa0e2dc82828c7b) (w 0x1cd2396c0710171 0x260c39c83a90c62 0x12942308283168e 0xea608683528507)) (q (w 0x1b4a3a6c9051511 0x30c0b6474f855e 0x1ffa061c1b1035e 0x25a4036416d8f96) (w 0x6c62dc8203042a 0x105a10ac1fd1479 0x6d41c1476d855a 0x1ea61518c268eef))) (q (q (w 0x14ac21e82a307c1 0x2364541889c8547 0x1eee1598b568f5b 0x1c0438286b1071d) (w 0xe3c11d8708871f 0x1abc45c835501da 0x2b1a384c6b70ebe 0x1adc3b2814f0796)) (q (w 0x10ec3d0879b113a 0x23645d08acb0cea 0xf2e3dd8443062a 0xc5445e871f1139) (w 0x1a7411d471f8612 0x26fc38f423b8e0e 0x210412d83090616 0x14d45a2471f957e)))) (q (q (q (w 0x7542318d0e8ecb 0x3b446b82d1073a 0xdcc37f87bd9172 0x1d7c1478b328f83) (w 0x1b9c412856700c6 0x227436c8ae10876 0x1eec3e083151a16 0x3b43f7881706b2)) (q (w 0x1e841d0879e851f 0xe3c1bb8c790cea 0xd5c07685390796 0x1de4285881f051e) (w 0x12dc40b87ef0dea 0xd5c3b284db09ce 0x12dc285881f051e 0x17721d0c4db09ce))) (q (q (w 0x178446c88110b72 0x2274570843b1742 0x205c55f83151a16 0x30a1e5c7bb0fde) (w 0x2b2c3d082610d92 0x30e11285e50f5a 0x309c130c6bd0a72 0x1fbc40b817b0bbb)) (q (w 0xf2c3dd81b11022 0x12dc285881f06b2 0x2cb2373c4db09ce 0xf2c2f286e70a6a) (w 0x2044285881f06b2 0x136c27384b70362 0x205c6528abe8797 0x2e82373c50b103e)))))) (q (q (q (q (q (w 0x1d9629a843b0bc6 0x1d9c3ce85390f59 0x8a411285e50b3a 0x1f3437381f90772) (w 0x20443b28c270796 0x142c40f83590362 0x139c25b87ef102e 0x62c56641f989b6)) (q (w 0x7e43d8418b8b9e 0x106a0fcc4b70742 0x1d7c3b587a11536 0x1d946538abe844b) (w 0x1ec40d883591022 0x205c27384db051e 0xa3e285881f0fde 0x6c440887650bb9))) (q (q (w 0x139c26d817b0f62 0xd5c11487ef102e 0x8a6285881f051e 0x19a45668621053d) (w 0x24a214fc9090b9e 0x4845d087a1079e 0x14e41c788ef04c6 0x1fbc40b822901da)) (q (w 0xa3c285881f06ae 0x100c004422983f2 0x184430486210bee 0x7e45c48228851f) (w 0x9e4582808883f3 0x329466e85e88453 0x1d443868abf062a 0x2b5427f85350876)))) (q (q (q (w 0x1a3a1d0c7ef102e 0xddc58b83150616 0x1e7c383875b06e6 0xf2e29588cd0f42) (w 0x1e8c4af844114e1 0xf2c12d818a879f 0xd6455f8309102e 0x8a440f852b079e)) (q (w 0x62e3fd8b8b0f62 0xc2c05785e50d1d 0x22041e78ba1062a 0xd6440b8539157e) (w 0x8a440f8b8b0f62 0x98c3bd441b8ff6 0x2e8418a830b0b3b 0x14e41ac8abf1102))) (q (q (w 0xe841ee843d0836 0x207c0bd86510316 0x13640fc87fb0452 0x243431b88228317) (w 0x8a440f85cf157e 0x13640fc87fb087a 0x96c1ac83ca8837 0x8a440f8817053e)) (q (w 0x62c20d83a10b5e 0x194426c8229103e 0x12dc0fc87fb02f6 0x7e6204881e8317) (w 0x1fec14fc7c70452 0x62c26c87c709d6 0x9e42a986768317 0x62a1d0c5c910b6))))) (q (q (q (q (w 0x4640e6418b896e 0x277c5a943cb9346 0x1fec62687b10cbe 0x424341441b8912) (w 0x1f1c24485dd8f62 0x1c122f4c7fb08c2 0x1cd45e8894715ee 0x154c3a64651869e)) (q (w 0x13440a746778aaa 0x1bc409286b50eb6 0xbb415882cb152e 0x40432883530402) (w 0xe9c33b80d508f6 0x205c2938089092e 0xb2e40e83190fde 0x293223dcb611589))) (q (q (w 0x1c8423d81251312 0x1c14358875b1612 0x11ee18c8bd10e02 0x128431e84110235) (w 0x257433f411b9582 0x273c560811b009e 0xd3c1aa83510e56 0x205c2ae82cb08f6)) (q (w 0x1fec26e84ed0fde 0x13c42f481430f8e 0x13640c5881d09d2 0x3341d285a2809f) (w 0x16644e78b41039a 0x13340a180890aaa 0x46c5ac8abc8237 0x205c027847b069e)))) (q (q (q (w 0x1f1c26e84ed0fde 0x207c2f487fb08c2 0x62c40e84e909e2 0x1264176404f89b2) (w 0x2a642d3884b1576 0x205c23d834f0406 0x13c2f685b90fde 0x13b426c881f0bd2)) (q (w 0x207427884e909ba 0x62c40e8cb90316 0x98444e404f896e 0xc541858765184e) (w 0x139c26d8abf06b2 0x92c02d8a1c8237 0x1d7c21d85370d6e 0xd441aa8477113a))) (q (q (w 0xac43be405b88f6 0x75c4c287e70246 0xc6402d8239050e 0x1d220c5c7ef102e) (w 0xc1a067c8a7019e 0x62c3c641cd83ae 0x1f1c23084890bba 0x73402d418b8ff6)) (q (w 0x1fe43f285b100ce 0x13740c588b10c0a 0x13c27484f109da 0x12bc59841cd89b2) (w 0x13b426e818b039a 0x136424484e909e2 0x2abc440418b809e 0x2b5427f843b0e1a))))))) (q (q (q (q (q (q (w 0x2e842ce8880839b 0x92e1ac83dd087a 0x73425f80cf1021 0x2afc18a830b0496) (w 0x207c23687ef102e 0x62c40e85270452 0x9e2130c04f09b2 0x9e60c5881d09b2)) (q (w 0x12fc067426184c2 0xc54185824b039a 0x98440f8539157e 0x11b43f788170316) (w 0x23c2125c04f1022 0x7360e683ef07ea 0x98638386b708dd 0x13ec3d08129024a))) (q (q (w 0x73431f84c3119a 0x2afc1ac830b0eca 0x207c0e6c5b100ce 0x205c26c85270452) (w 0x62c40e846d0fde 0x732165c24b009e 0x9e440f81cd8a72 0x1fbc40b804f0596)) (q (w 0x92e125846d0316 0x19c4a981d50cb9 0x5c213cc0e5062e 0x8a4382881f044a) (w 0x16c40a786b50d6e 0x20443f7881700ce 0x137c18b80e504f2 0x13c26c824b09de)))) (q (q (q (w 0xcba125c18b103a 0x21ec2c085b30b9e 0x3b454886af1172 0x207412587fb1022) (w 0x1b7213cc04f0316 0x48414087a10df6 0xc5418588d9159e 0x13c285881f157e)) (q (w 0x62c40e87ef102e 0x13ac3e384e709b6 0x92e13c824b0ff6 0x1fec40e8b8b053d) (w 0x92c3d8818b09b2 0x17841468ace84f3 0x16a42018c5d0f46 0x2afc1d681ef0612))) (q (q (w 0x173c680881f0062 0x160432e85b31776 0x136406a846d103a 0x92c3d8818b009e) (w 0x92e13c84eb0f8e 0x100c62e85e10241 0x25541d681ef0f32 0x75440f839d0062)) (q (w 0x16cc5dd85cf1a02 0x13c26c85810cba 0x9e4236818b103a 0x207a090c8110496) (w 0x1fbc40b811b0a16 0x13ac3e3818b103a 0x1f0a08dc12104f2 0x1fb426d84eb0e3e))))) (q (q (q (q (w 0xe8440a880f09ce 0x22c430285b709b2 0x46c2db818b1026 0x1c1411287a88243) (w 0x1ffa125c6b50d6e 0x9e645887fd0742 0x18844a885f10b15 0xe641e1429f909e)) (q (w 0xc1e3578a908597 0x1fcc40d81cd0f65 0x52c25382ca839b 0x19b40bd855d039a) (w 0x62c08d812104f2 0x46c58a84d9009e 0x2b945ac83ca8297 0x16dc0e6c461094e))) (q (q (w 0x191c1a3823684f3 0x16ec42782350c42 0x1ff213cc2791466 0x2c542db8279039a) (w 0x62c0a584d906de 0x173c14f414b8236 0x1364420822f0b76 0x19c125814e839b)) (q (w 0x1c2441a422f8b62 0x1d7c35a87050dda 0x1abc45c883d0d6e 0x1f5c3d98067029e) (w 0x2c540e687f31036 0x1e9c11787a4839b 0x2c5427587c50f72 0x73424383a102da)))) (q (q (q (w 0x46c090814b08da 0x13e26c804f0316 0x308c014818f150d 0x2ffc4bc899a8237) (w 0x16dc00582708243 0x52e31c8a168017 0x95a0b6c4ab0abd 0xd645288ab707f6)) (q (w 0x18e418c87ef102e 0x1fec0bd811b103a 0x62e4dc804f1016 0x193c22586c11421) (w 0x153c0c7c787171e 0x118426c818b103e 0x26e440587fb094a 0x153c141418b809e))) (q (q (w 0x293c66141cd903e 0x53c4a986af03aa 0x19c44c85cf0612 0x11b417f87b101da) (w 0xddc4bc8a90845f 0x202c26c822e8497 0x95e4dc818b009e 0x22e416882410cb5)) (q (w 0x294462585470dfe 0x1ec407687ef0832 0x13cc27083190cda 0x26e412b881d0316) (w 0x1dfc17d86728483 0x330c1b8839d069e 0xa345dd881d0632 0x9f435a87050d5e)))))) (q (q (q (q (q (w 0x95e2a787b70f46 0x7541ce8463176d 0x207418c89531986 0x1abc12b850b0efe) (w 0x1edc3d1895f04fa 0x207c2a787b101da 0x202c26c818b0482 0x10c20c5c9b9009e)) (q (w 0x1a603485770896 0x149c2a7814b103d 0x6dc034881d0632 0x119c1884069895a) (w 0x15d4222844b0e92 0x1a625681b700d2 0x1364027880b0316 0x4ec02f414b9372))) (q (q (w 0x62e4e482b480bf 0xc5c293854f0831 0x9063e387b101ca 0x207435788b90679) (w 0x12943fd84f71522 0x1ec4072804f1016 0x95e4dc814b0f8e 0x22bc0f987850011)) (q (w 0x1c040918ae883e7 0x39418b8c4b093a 0x13c40582410f62 0x1f1c27b87fb08c2) (w 0x207a138c9b90296 0x11840338271031e 0x7cc40e84f70ff6 0x9043d887c704ae)))) (q (q (q (w 0x26e4027880b0296 0x33d41f0418f89b2 0x1ba41ac85471106 0x207c138805d00aa) (w 0x139427c87fb0506 0x205c0f9881d09ee 0x1ec407283170fde 0x202c0a582410f8e)) (q (w 0x63c26c89b9009e 0x20743de841c84af 0xd3c3e04271862e 0x2074138881f0642) (w 0x95c25287fb09ee 0x1f1c3d88317031e 0x26e4027880b0296 0x7460e88480831f))) (q (q (w 0x4ec2ea8c6b05cd 0x7cc21883ed0316 0x19b412bc4ad06de 0x4de0e0813684e3) (w 0x63c0a584d904e1 0x9e602789b91016 0xe433a842101ed 0x1bf4363885f035e)) (q (w 0x2cf406e80ef02fa 0x205c29383590886 0x13e40c78143062e 0x52c3e38279103a) (w 0x1fec0c7851f1372 0x1f1c13c881d09ee 0x133201cc9b90296 0x1e1c22580091232))))) (q (q (q (q (w 0xe440f80dd971e 0x26e4405818f095a 0xa3a01cc4d9009e 0x1f52027c84f0b9e) (w 0xcfc44c40f78646 0xe426c87df0297 0x10942cb832c82fb 0x19141d5890505c2)) (q (w 0x173c14c884f197e 0x22e423084d91132 0x1f7c033814f0d5e 0x5f43e380e50072) (w 0x2ad20bec9b90f62 0xcfc137418f8526 0x13644b786250e6e 0x13a0d7c0390fbe))) (q (q (w 0xaac42784630c8a 0xac42d2404f8ec6 0x7f418482e505d6 0x1f1c0728cd5031e) (w 0x5cc3d8817d035e 0x26e43ef84d90ec6 0x136444c417d8072 0x1fec27587c7067e)) (q (w 0x26e43ef880b02fa 0x21e4666417d8072 0x10c2de41af8876 0x47434f426f8402) (w 0x11ac10183a50b8e 0x2a2418181fd0b0a 0x404160896907be 0xaac230826f06a6)))) (q (q (q (w 0x335208ec72b08c6 0x80407c821d03c2 0x10cc213869e84df 0x2a2418187490b0a) (w 0x40416083df08d6 0x128c2ac826f06a6 0x118c39589cf023a 0x15c208ec2ab08c2)) (q (w 0x1fea137c7a312be 0x1f7c26c866d023a 0x13a427887c70072 0x2ce208ec80b103a) (w 0x9bc47a81b9055e 0xf0402188110b62 0x10e1d780670092 0x160c2c2873910cd))) (q (q (w 0xc0c57880cf0e9a 0xf7c0b7846b1512 0x10c1a981010582 0x118439589cf0946) (w 0x1f1c01c87df09b2 0x19b427487fb09e2 0x202c3d8811d0a72 0x10e4dc817d103a)) (q (w 0x217c04680f70f59 0x53c35786ad1172 0x18e40d783e115e6 0x120c408426f80ce) (w 0x1fbc40b803304de 0x10cc213860a8067 0x2bc43a685830b0a 0x5bc2358a890606))))))))) (q (q (q (q (q (q (q (q (w 0xd4c08082c107be 0x118439589cf0066 0x66a019c81d0cda 0x2154045832b08e2) (w 0x1e08980070372 0x1f7c26c80330085 0x1f1c26e84ed0072 0x14e427487fb09e2)) (q (w 0x1ec40be881d023a 0x1702019c9b91016 0x61456880438676 0x22c1d380888117) (w 0x13a43fd84f10f8e 0x1364405817d103a 0xe43ef8033103e 0x614021408b9372))) (q (q (w 0x10c4e7840e8087 0x207427887c70116 0xcc40f880b02fa 0x10e4dc80390fbe) (w 0x2b0431280cd0e49 0xd944e78cfb151a 0x354412408b8e56 0x13a43fd80670e9a)) (q (w 0xf403d40cd89b2 0x1c19a80930176 0x11043d181b9055e 0x154c2aa80cd0872) (w 0x1f7c04585270112 0x1f1c3d880430072 0x1fec019881f09e2 0x202c0be881d09d2)))) (q (q (q (w 0x11fa003c9b909b2 0x1d2a019c5490a9a 0x2d6424081d10232 0x12943c2803308c2) (w 0x13643e384f70ff6 0xe43ef8061103a 0xe43ef8d33000e 0x1e00389bb000e)) (q (w 0x2d6407e811f06a5 0x1fec2308c4d0d06 0x1c0a184d90912 0x1f1a01ec0390fbe) (w 0xf427580438ada 0x202c01c87df000e 0x13dc01487fa807b 0x1c030881d0386))) (q (q (w 0x22e01e80390fbe 0x1f1c066c4ad01ad 0xe43ef803d0116 0x1e0038b15000e) (w 0xe622d845909a9 0x118c2e78ba910e5 0xe1201ec2ab009e 0x21ca027c2eb042a)) (q (w 0x33540b985d7090a 0x22e23082ab009e 0x2a2443986611619 0x7f410d802d0062) (w 0x273c03882ab147a 0xb8c07140318116 0x1c4018838519aa 0xc6155808b139e))))) (q (q (q (q (w 0x17f4306844f18cd 0xdf40b985d7093e 0x882045ccd506c6 0x7f403880d788c6) (w 0xe140278a3d139e 0xaac0e480310116 0x1cb2018c5571472 0x15541a9844f015a)) (q (w 0x1c9416082530112 0x2e2045c2e7081e 0x224022844f011e 0x9ec0cb8748808b) (w 0x1a0432482530be6 0x1c40228cfb15a2 0x15fc0e4808b139e 0x30542e084bd06ca))) (q (q (w 0x207415585eb103e 0xc63e3880b0062 0x8740e4806b0d31 0xaac10184171472) (w 0x81a022c0310b72 0x75434c82cf0562 0x1a741018417043a 0x207419288e30f26)) (q (w 0x6142dc881f008a 0x1ec43e380e50062 0xba2018c2ab1016 0x77c4e783530402) (w 0x62444d825907be 0x5cc2eb81910326 0xcfc51c838519aa 0x22022c0310556)))) (q (q (q (w 0x2582035c51b0a12 0x1c63d1895f0882 0x22e18983230db9 0xd4c04b81df04b1) (w 0xb9c0fe82c1122a 0x48c2da80f905d6 0x172c3af86b7028e 0x2b7442385670612)) (q (w 0x23e15585390c72 0x23a04bc1850a25 0x207c3d1895f0882 0x16d4154408f812e) (w 0x38e04b881f0a72 0x207c56e8309011e 0x2c2047c007012e 0x1a8c04580190146))) (q (q (w 0x257c2208b87149a 0x3a43d187ef102e 0x1adc35480e3011e 0x24c442483090ebe) (w 0x18e429c800715ba 0x11440e8097103e 0x6640587b10062 0xc62e488730451)) (q (w 0x20742b185270e39 0x1abc35b81990ebe 0x19945524045800e 0xdca047c563153e) (w 0x1d7c383823b143a 0x1740928693011e 0x1140a4814f006e 0x205c0038409103e)))))) (q (q (q (q (q (w 0x1f7c07283170fde 0x207c293862c806f 0x1c20485630f82 0x32bc40e831711d6) (w 0x1f7c3e380370ff6 0xde40587b10032 0x15a2047c51d0451 0x1c143af8563077a)) (q (w 0x1abc35a86b71086 0x98c092871a812f 0x1adc1bb8149029e 0xc54564875f0e0e) (w 0x2afc1ac85391262 0x1b72071c7ef000e 0x23bc131871b04da 0x2b243af87070d6e))) (q (q (w 0x14e449883150616 0x3a406c8abf06b2 0x1fbc40b800701c6 0x2f42071c80b0fbe) (w 0x52437f87571542 0x1fbc04b83190d2e 0x6a45b440f9800e 0x19941bd847b0e42)) (q (w 0x40604b856310d6 0xd5438d8a1d0299 0x210c5e8837916aa 0x4043af87570e0e) (w 0x25c07c80e901b2 0x207c285881d0632 0x1fbc40b800701c6 0x6401b880b0fbe)))) (q (q (q (w 0x24c440f40198f62 0x53c35b80450ebe 0x202c00c800700ce 0xde3e387b101ca) (w 0x116047892f103d 0x3dc329886b0cb5 0x1adc45c88430ebe 0x53c29585350d5e)) (q (w 0x38e31c8067104e 0x207c568833b072d 0x1c441380e30a4e 0x1fbc0038045103a) (w 0xdc00c880b0f62 0xa8c40f40458fbe 0x20742b4808f0876 0x1adc04b87050ebe))) (q (q (w 0x19c413814f0d6a 0x1143f78817000e 0xdc00c880b0f62 0x1c628e814a808b) (w 0x261c52686eb0115 0x1d7c3aa86b710be 0x3a429c893115ba 0x1b840eb880281c7)) (q (w 0xa2405980a30116 0x1b6c0948a4d0d22 0x1adc3548843130e 0x11042b4875f0eae) (w 0x22e03380d901d2 0xd9c5ae863713a5 0x1e8c2d5830913b2 0x38c40f83650116))))) (q (q (q (q (w 0x205c0038071103a 0x24c2038c7df0fde 0x1c4405408b955a 0x1d7c094826080e3) (w 0x3342059c9310116 0x1c1c34880e39526 0x4044c3875f0252 0x23c40e80970632)) (q (w 0x1c03380b3103e 0x2072047c7ef102e 0x23c03840979972 0xdc02280e901b2) (w 0xde00c880b0f62 0x259432d86531039 0x10ec4ad81d503ae 0xc242b4861d0c2a))) (q (q (w 0xec3af8473098a 0xe7c45c887b1086 0x264c35786b7073a 0x3b43f78a91104e) (w 0x202c00c800700ce 0x663d880370ff6 0x1efc39381d30af9 0xde0e284a502ea)) (q (w 0x1ec40728161151d 0x1e4c362869d0d6e 0x18e432b878910be 0x18440e8325000e) (w 0x34cc3e380190fbe 0x2752022c0190fbe 0x95400780bb04f6 0x2bd41c58cd504a6)))) (q (q (q (w 0x19ca038c451038a 0x11440f83650922 0x282022c7df0032 0x173432d835d0a8e) (w 0x19640b5807f010a 0x6040c180f7011a 0x1afc45c88430d8e 0x3940a286af0d5a)) (q (w 0xca03fc639064a 0x1fc0918a05135a 0x20743f78817000e 0x1ec4022806700c2) (w 0x6f43e380370f46 0xde00c87df0052 0xdc40f8a8d0c0d 0xc1a01bc0190fbe))) (q (q (w 0x1c192803b8076 0x643ef8061103a 0x1ec401b87fb01da 0x34cc3e34037808a) (w 0xde00c87df006e 0x7ca022c9350ff5 0x1fe252850f0066 0x9f430882ad0f45)) (q (w 0x1ef44bb86af088a 0x173c03f87fb05fe 0x23623187b10032 0x1f1c18b8007138d) (w 0x640e6808f806e 0x1c046881d008a 0xdc3e383170f62 0x145c08d82fe811b))))))) (q (q (q (q (q (q (w 0x1cac0198abc8143 0x6423084a50a22 0x284022c81d008a 0x1ec401b8019000e) (w 0x271c40f408d811a 0xee01d87fa8143 0xdc287824103e5 0x502059c019094a)) (q (w 0x1cd40e380f7854e 0xa428687270ce6 0x2074047881f01ba 0xc5c01d84a50166) (w 0x6400387c701ca 0x1ec4046803706de 0x46c11787fa8053 0x11401480190a2e))) (q (q (w 0x1ec401b80070052 0xa606483528033 0x27a01bc10d03f5 0x56410d8a3d005a) (w 0x1d44598387071a 0xa2016c2ab037e 0x313412180cf006e 0xa623084890286)) (q (w 0x197a01bc3950ff5 0x50c2448c4d023e 0x11600a87fa8077 0x6401480190076) (w 0xee3ef8019008a 0x95a046c03103f1 0x6425680c70a1e 0x1f1c046803a811f)))) (q (q (q (w 0xec20487c6811b 0x324404a840e813f 0x10ec4e240958276 0xd540c085650636) (w 0x246c361875b0dfe 0x2ce18b898d0332 0x25405980d50a45 0x207c266808907d6)) (q (w 0x149c046881d013e 0x147c5a083e30092 0x12242308c4d0cbe 0x50c3f78817000e) (w 0x4ec01d836f0f8e 0x114a024c80b0032 0x784111840100ea 0xa842318bbb0c62))) (q (q (w 0x23609d840f0b92 0x60435084c70dbd 0x110400d86c5010e 0x2c9c496843d0876) (w 0x207452d8b730d36 0x205c2078239011a 0x1fec07983170fde 0x4ec405804903f2)) (q (w 0x1c00c87c70076 0x2e430085928037 0x1e8c002804103de 0x2d7c22089a90416) (w 0xafc203840d0ac2 0x8dc52e85270996 0x1c39a8a4b040a 0x173c2e486430032))))) (q (q (q (q (w 0xeb44de40879776 0xf14269800513be 0x82a002c13b0e92 0xa7417486790096) (w 0x164416286290c4e 0x93400284070802 0x2eec3338235010e 0x7e41b785c90b9e)) (q (w 0x6c47580190276 0x1fec01d83171016 0x2072002c7c70092 0x1243fd8005072a) (w 0x62c50340058f8e 0x2dd4311862b05ce 0x31c40f827112ee 0x12b409d803b06de))) (q (q (w 0x28200dc019000a 0x6409d80070f6a 0xd640b486f88093 0x6040c18083010a) (w 0x1e4c3c486c510be 0xc5c3f780071226 0x1f1c3fd80f30f46 0x13d42b98c868097)) (q (w 0x12c40f854f17ea 0x4dc00d881d0092 0x20443e3803b062e 0x6400284ad0276) (w 0x12e0d880188093 0x202c3e381f90075 0x21401885be810b 0xa40024031800a)))) (q (q (q (w 0xc440e80370032 0x6c402440058f8e 0x271c40e40318032 0x1c3da808f103e) (w 0xec00287c7062e 0x15aa01bc0190276 0x14941a784071992 0x189c2e9849b0f46)) (q (w 0x1dfc2a78c3501ba 0x20741d1881f1446 0x265401b87fb0036 0xc5c40885b10276) (w 0x6400284ad0f8e 0x25da00dc03b0062 0x31c40f8271150a 0x6400284ad0076))) (q (q (w 0x16cc58f40318036 0xf44470839d03aa 0x26543fd874901e6 0x18e409d8037150a) (w 0x12b43e38317000e 0x6c01d8019000a 0xc42018c031103a 0x207c2f6854f109a)) (q (w 0x64002801b0062 0xdb4044851e800b 0x50c3fd81090836 0x41200dc0050032) (w 0x2272018c6ab08d2 0x18543ab85e50c66 0x2b2418a830b0eca 0xd6453a8a410ac6)))))) (q (q (q (q (q (w 0x2cda01bc539157e 0x1d5c1dc83b3058e 0xa346068ac30ebe 0x1262d880650882) (w 0x25a01bc0370ff5 0xdc00280191716 0x207c40b87ef000e 0x207201bc03b1022)) (q (w 0x14dc37b40858a16 0x196c05185e70766 0x18ec43d88f707ee 0x21143ab87550c2a) (w 0xc642208c0d1202 0x134c4628748810f 0x6cc05a8091174a 0xa8404387a300ea))) (q (q (w 0x21409d840f0472 0x204400287ef000e 0x12a43fd80370076 0x75c379408d8032) (w 0x1bfc071408f9006 0x23e18c8771011e 0xce4561837f14fd 0xee402b88430e2a)) (q (w 0x1bb434887570eb2 0x1a3407080f5011e 0x2342d880850632 0x1fbc00384a90ff6) (w 0x20440028019102e 0x6c02bc0370076 0x21c3d1401b806e 0x17c20781b30472)))) (q (q (q (w 0x1c00d80850276 0x204400280190fde 0x21e02b80370076 0x1e8c09d81b30061) (w 0x214346804901aa 0xdc02b80870036 0x6440b80070076 0x6e4058811000a)) (q (w 0x17a018c5cf1349 0x1400c84ad036e 0xde025801b8036 0xa600d80290031) (w 0x2b3458880df18b9 0x173c0188ab11a02 0xc242f0864d0cba 0x32e455f8ac9103a))) (q (q (w 0x16042d9853906b2 0x54c3ab86ec8063 0x207c2df881d011e 0x1fec40b87ef0062) (w 0x1c01488a70b66 0xdc405801b000a 0x2a140a840078076 0x1c06687df00d2)) (q (w 0x1600d80050032 0x1e0fa825d0425 0x11ca00cc90708f1 0x1ab443d87611362) (w 0x264c0a783c70d5e 0x11cc01c8a8a8037 0x1abc359887b0e2e 0x6c00cc0670032))))) (q (q (q (q (w 0xcc28680088037 0x6c0a740298a9a 0x26e4002401b80ce 0xc64af8146800b) (w 0x21f2006c00d1381 0x4b447483e115e6 0x1ab430e8cba8067 0xc644b58a97006f)) (q (w 0xe600288050256 0x257c018803710c9 0xde0728005100a 0xdc01dc2af00e1) (w 0xaac02740378f62 0x12e0aa881e8093 0x59c1f9843b18c1 0x6040c1856102d6))) (q (q (w 0xf440e832509e2 0x3940a3805500ba 0x4ac3ef88170fde 0x1440285330f62) (w 0x14740c78840809f 0x27e41e94055867e 0x257c22081470ac2 0x172c34f40578f46)) (q (w 0x2be421c83230caa 0x22fc31c82750bc2 0x305440f880715fe 0x1f1c02a881d0372) (w 0x1f7c3f782ab009e 0xed429987b10256 0x2fa43fd8005100a 0x1e7c2b787fb00ae)))) (q (q (q (w 0x21ec42187170eaa 0x20fc34a86b70d8a 0x1b8c3a3873f0e86 0x1ec40958811076a) (w 0x157425d88050a66 0x23b4337404f800a 0x1c8407487790f02 0x1d541f881470dea)) (q (w 0x23a429487890d5a 0x207c02886390666 0x16e4101804d082e 0x1f7c40b87ef0556) (w 0x165429987b10256 0x20140278745103a 0xe4c025404d800a 0x22e441f8857059a))) (q (q (w 0x1344c386af0d5a 0x1f7c3f7804f0b2a 0x201429987b10256 0x167c500404d800a) (w 0x33ec34086250bc2 0x207c30c852706ca 0x1d840ed8c3907fa 0x39401886ad107e)) (q (w 0xed469980710f8e 0x14402812b1022 0xaac026880b0f62 0xfc26b40318fbe) (w 0x1c410e802300ee 0xc42dc8203082e 0x1f7c026880b0556 0x2014095878b0047)))))))) (q (q (q (q (q (w 0xd9a018c7b1000a 0x10142178749002e 0xc440f83650c06 0x6f442987fb0a22) (w 0x207440880370f8e 0x2014095802300c2 0x202c3ef87b1000a 0x1ab44994031809a)) (q (w 0xabc15287a306c2 0x1f7c40885b10062 0x1ec400288050256 0x151402540238046) (w 0x4ac072832510fa 0x18440e8005100a 0x1ec43ef804d1016 0x1340b140238046))) (q (q (w 0x8e01187c70fbe 0x4ac072832510f9 0x18445cb84288063 0x29a01bc8510c12) (w 0x130c0d581ad04ca 0x23a443a8c4915aa 0xfe29988170fde 0xc642948c490065)) (q (w 0x1b243aa86a5007e 0x1d1c41f80630d12 0x20e409688a10b8a 0x4ac299848f10d2) (w 0x205c3f78811076a 0x8c4058005100a 0xbc454c403f8f62 0x207c019820309da)))) (q (q (q (w 0x4ac2998795096a 0x1d142dc881d0632 0x201440b87ef007e 0x1ec4011880b000a) (w 0xfe416886c8067 0x20743a28be91021 0x202c3d88005100a 0xa1c02d404b8066)) (q (w 0x27744c284b5087a 0x12c18c812b0a66 0x205c3f7880b0066 0x1ec40028023100a) (w 0x207c01f87c68067 0x1ec409585450c6a 0xcc2c7850f0046 0x201440e87451022))) (q (q (w 0x342c446404b800a 0x2e94348825b0736 0x1c1c44381bb055a 0x257c02e80d91082) (w 0x17143e3874700a2 0x123c371812d106e 0x8c40b87ef0256 0xcc2c7850f0f62)) (q (w 0x20743a28811076a 0x1360258005100a 0x12c02680671969 0x20743a28811076a) (w 0x12e3d88005100a 0x28442dc820315bd 0xe440f88110bda 0x20143e380e50f2a))))) (q (q (q (q (w 0x12c18c87b1000a 0x12e2026c5270046 0x10e44c0404f993e 0x18c42e981e10b26) (w 0x2a6202ac3b508c6 0x80c2f689190466 0xa8402a88110b72 0x311c35987171496)) (q (w 0xc643d88795103e 0x12c00288050046 0x13c2bd40558066 0x257c22881bb009f) (w 0x1ec4002804d00aa 0x2862026c5270066 0x42c4084055948a 0x25b431a805783aa))) (q (q (w 0x134525812b00ce 0x1ec43ca881f0a4e 0x1440280230632 0xe402b405b8096) (w 0x134525806712a6 0x1ec43ca881f0a4e 0x1440280230632 0x19243a440398096)) (q (w 0x2d9433f801700af 0x1e8c1468371069e 0x3b43fd85110f6e 0x1c1402d87c70072) (w 0x1e5464e881f0d6a 0x144028527009a 0x12c18c80330f62 0x1e5440240178046)))) (q (q (q (w 0x8c0258319000a 0xed467688108047 0x207c0958837075e 0x1ec400288050046) (w 0xc43e34039802e 0x5c0258005100a 0xe6c02740178f62 0x207c00b81bb174a)) (q (w 0x19c22882ad0046 0xcc01c805112be 0x94200bc7b1000a 0x147401f4023800a) (w 0x266c4bc89328063 0xe63a981588067 0x1f7a01fc0750776 0x12e002858f007a))) (q (q (w 0x215c0ec80ef059d 0xed434e883f0726 0x2c5c45f875f0eaa 0x6d43d187c70882) (w 0x5c3f78a3914a6 0x17fc00288050a62 0x12e3ef881d0096 0x1f62026c877162d)) (w 0x2794388404f8556 0x2dc3b50b62 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8052963453100932392083825153712169),(1,8322211925),(2,1761333),(3,7748766923128263027132948168384520),(4,14631420108),(5,136903627268137),(6,123709353992340),(7,7674638256168252833927),(8,8301723966934272868380),(10,1116998820728315957),(11,16644243509),(12,46691283544885818518609094795350712340),(13,2231327531125884000889916679725076),(14,8539151965798574574463154324316185),(15,89464532510094128935411720),(16,684629066641383558),(17,136345952182325),(18,8117540287059971874949),(19,1013427027099983912),(20,1013432526336352469),(21,8117549285463603519621),(22,76471679236483411763929128),(24,140204712829085),(25,2398346968101550211089),(26,12953264180),(27,76473708738662925143285936),(28,9150305720622889631876),(29,15101075601),(30,1139547059462348840),(31,5030582332148317019600296271290408),(33,136352395108380),(34,1117009268773691445),(36,1139516821348728872),(37,74957976045521641054576662),(38,210562987048977),(39,1148524018388901928),(41,8052730660229118212312928069328921),(42,812164534573992128075023065113),(43,1148555910333448396),(44,84634842762101855451463685),(45,31133308234819709442506760),(48,16980385985),(53,121510330744989),(54,84122438541352),(55,869289846107152517),(57,84121834528808),(58,84122371432488),(60,648593671881523241),(61,684622468900487209),(63,139103322169557),(68,1148554259388358860),(69,4685909894465293828104),(76,1013422626637553797),(77,972894628239057032),(78,569517707924716391022665662617),(84,8781505959783715446919),(94,1753174),(95,15238051006223309529128),(97,211029054255711108461383086262315783107970575255330844),(98,1892404),(101,1139508573870653492),(104,12953575476),(107,96768164429864),(109,14942245541958624911366),(115,1932090972137824281),(120,1148554254690189364),(123,1148541613930553489),(125,105563385126964),(127,86321663205428),(129,117107988783156),(130,534853873601235722806479700113),(131,86321931657268),(135,117108257234996),(136,4686035992509906731073),(138,117108525670452),(139,117107988668468),(144,2398346968101550194705),(147,423386195674996755),(150,51682885181447),(154,1117010915356762244),(156,1044926384022028328),(160,1148541613930578093),(168,1117016417478754461),(173,2109586026038054119168770050261009),(182,136904298913832),(184,435582533303392589543607963695422059651101),(187,121508518396059),(188,126456790761660),(191,1013427027905290373),(198,467994533489602041545992814728),(199,106115489980456),(208,1044925283235307560),(215,4686022490508124471375),(231,1315111018065862660),(238,1044930230432989224),(239,95118829854760),(240,11611185192),(241,37782068178760806374227988),(242,11073388584),(243,11074052136),(244,11611185204),(245,138002468020357),(246,11074052148),(247,774709854475821097),(253,972895731307413637),(254,11745419304),(255,70124560519167615516966952),(256,11208286248),(257,15503515688),(260,117112150016204),(261,1035923583015108649),(262,63473212974271282773939517164926517292),(267,91820295004200),(268,1049422835884302376),(269,792724804889280552),(270,1044931881714614312),(271,1148536114023440436),(273,1044931881580167208),(274,15938558894019246301263),(275,940872212109517221909569691701),(277,15839584420),(278,307041168527758110209454997532),(283,12483674284),(286,1265580220942393389),(290,127556503576628),(291,124257968726189),(293,2398355979150169415700),(295,968391028141760564),(307,4095636594410694066220),(308,801735851965055028),(309,1148555909259911376),(314,210015244525627),(315,990910679572750388),(330,11879702568),(331,12953239604),(332,16980123825),(333,12483698833),(336,11879686184),(341,12953460776),(342,11879456808),(347,1648378493358686254),(348,1466420),(349,842263300809064500),(350,12013690932),(353,7969961830872345886852),(361,76473265994280010949894196),(362,1121514519010517044),(363,106114818875444),(364,103366039601204),(365,97867541938228),(366,846774597487591476),(367,139104999710893),(379,126035017979635242799349786),(382,869298093988085920),(384,105563183808564),(386,1013430876934185105),(390,14905446628856040898589),(397,1441187617906696221),(398,4612122919274396909628),(403,1585336894333083677),(404,2576128490155799620174094440808492),(408,139100906020916),(411,106115556941876),(416,871547570499917299768749309996),(417,4259615216634682837613948167347618413067747372),(418,139100905775156),(420,11363757328498919055401),(421,1135012671898640437),(422,1135011021691519029),(425,9798992004),(429,572004987136647197),(431,47834460495901),(435,140204511338671),(436,140203235942440),(437,140203236442318),(445,193522435891291),(448,1010196854899879905402200621122),(452,4686022494354267422768),(455,11843287130214052151321),(456,1788117074863382532),(457,1022576859608056048777880059908),(461,1148554259522642124),(468,959350843269857414),(475,1736788),(477,8117414155484079988869),(479,841870561897551867150017929268),(486,140204712779965),(487,5030582340310521598297119799361561),(491,1148541614467260468),(493,12987985065750416695304),(495,118207835963539),(498,1044926383082504232),(500,127006546428054),(502,139103322087612),(503,2515281262251981731508037960089628),(504,114860939934234693262360653),(507,1032479775274921298433243725868),(508,85837127740363342447091732),(510,12618689956779578343446),(511,127557107581092),(514,1148541614803247264),(516,572010483352510493),(517,1572928),(519,140199276494888),(521,1835104),(523,127005405282344),(527,9335169517714041733273),(529,128452427041132916653998094),(533,9932537896),(538,515045625116864774940935815313),(547,140200685805715),(550,8560140528398481260584),(554,14093884498193162969135),(559,4612122919273859915805),(561,1908776),(570,12616892456),(574,584376011005927966967048994868),(579,1135023664799686749),(582,140204712845364),(585,15385147566806989971524),(586,314474552821451150513767194677),(600,1139516819134160936),(602,563003286044237884),(603,2039848),(608,1531271707766267929),(612,129661795582611912733114394),(615,15089999660526313381934),(617,1148538315932745878),(625,10552109610749409837073),(637,4686022485557972779030),(638,309517049934616048954136403993),(640,1013431976244813977),(641,4612122915424361234461),(642,1148541614735728785),(643,1139532216055480524),(656,118209245290548),(662,90170222338100),(663,193520556761167),(669,1540300898462031959),(670,15385147560759206051860),(671,71946615440029235647253068076711813124),(672,572010484829167686),(673,140204713033916),(677,990910679572750469),(687,16711876648),(693,31434469665966105781633041),(708,13023869747031347748902),(710,56826646970649492893923944309159247876),(711,139104865665236),(717,1116976830160551988),(720,3837386691425358970918),(726,1139548160517480500),(732,15638257704),(737,33551455035463848864268334),(742,490934144717930540),(748,1585320401457307733),(749,139102986289204),(751,98416559464488),(757,572025878662783005),(759,11806479192864413949969),(764,1022615550694565007523274342422),(765,436900846740611092),(775,118206560108584),(777,1878109352683544658),(781,10268745780),(783,139098758258740),(792,13960060968),(805,463918596079656989),(813,4021795574921199894572),(814,16980435108),(817,140203236532430),(819,17114833084),(821,76473265944737116312862772),(825,1148541614467678398),(830,117110606078004),(834,53198639728292135961665617),(835,3481897),(837,1787965337157812228),(841,1842008532686258180),(846,3547445),(851,3481873),(852,3547409),(856,3449113),(858,3514649),(859,3547417),(860,9408979024651333673148),(861,28135088598325862856129281189829694053922877267972),(862,3350811),(866,3547421),(868,3547423),(869,3252517),(870,8560244125484031705220),(872,3449129),(873,1148524019663970449),(875,3547433),(876,1769972931565568044),(878,1783483730447679532),(879,14352044320389790793794),(885,1720444885033271343),(887,118210251923508),(890,14942340130748496445506),(892,7748194943147648823083879971110956),(899,3547457),(901,168797668231353639991157475904853425307652),(903,9408852909565431488657),(905,140204712779966),(906,3449161),(907,3481929),(908,3514697),(912,14610298737421724516418),(913,84122774044758),(915,1117016417478811854),(916,51177427936563469212387987540404125700),(919,563003285574426649),(921,4686035995259021303868),(922,17114325164),(926,3579091739247999860806),(928,3449175),(930,139103723774005),(932,136354073264332),(935,140200685805713),(937,136349710737540),(941,3514721),(942,2398355985746165399560),(944,3383655),(945,139102986444974),(946,572013784035090494),(950,127003324907560),(951,4686035998008136097852),(954,980554901272097694702830632989),(955,7121298999746992775321),(959,140202833797292),(961,9335065929974743187604),(963,1148541614803321039),(970,572025877991792700),(971,47522051017484428944849675546773340177),(981,1116979029519540358),(983,1013427027301343385),(1005,1265568125979082774),(1009,109413353537668),(1012,140200685658164),(1016,136349240836228),(1018,8597155632980245651604),(1027,1585406721173233756),(1040,1540287703718486098),(1043,3579091739244912386068),(1044,12751913012),(1045,1720444885033271358),(1055,3383639),(1057,3416445),(1063,16980590812),(1068,1130524467246309524),(1071,3383679),(1072,4686036004055584063548),(1073,4686035995259021279292),(1077,193522435891277),(1079,3800443658184345960468),(1080,4612235516959917588540),(1081,1139547059999383758),(1085,3416405),(1087,2892097),(1088,572010484359241776),(1090,3449173),(1092,1139534415078359193),(1093,12819341489),(1097,2064508),(1100,16980345020),(1101,139104060145843),(1102,262470492037476332793191841836),(1106,9372062935482716618805),(1107,15503909071),(1108,990910129816936500),(1109,140200686010518),(1112,16711868629),(1115,15503843526),(1116,3416373),(1119,3579091736498750930966),(1121,10920940901734180749329),(1123,97866468073524),(1126,1720444883154198590),(1127,139104194724048),(1128,117109934825524),(1129,3579082717203525869585),(1130,1139537713949221070),(1133,463924094107836498),(1139,4686035995257544884284),(1140,53332153065494),(1142,3137879),(1143,175930383802416),(1146,3837359668177857462280),(1149,1711498158918287452),(1150,139100905914420),(1154,119861063303365),(1157,12751806599),(1158,572024229395562561),(1161,1711437685778513980),(1163,3579091739246523301948),(1164,140203236532443),(1167,4612235510914550038588),(1168,130857454665901),(1170,4686036004053637832752),(1173,1585336894333091919),(1174,15938549880221713530900),(1179,106115557081140),(1181,12617809972),(1183,140200283308198),(1188,139101174472756),(1189,103915527053364),(1203,3394583752915957235732),(1208,140202632290356),(1210,27808430166937916458303496),(1213,1720513056432185438),(1214,1013428677710028960),(1215,122414069709916001290829830),(1219,153934379556886),(1221,62870636653085369849487502),(1224,5111711971772292256281481385705525),(1225,3394583752915957219336),(1226,1013430327178879126),(1228,986407079945412756),(1229,1441187618913329169),(1231,1013428677709635731),(1232,1860056472005304385),(1234,1139540462795194525),(1236,13825794191),(1237,10920940892388331929625),(1239,1130522268155822230),(1244,249),(1249,7674683292164526555269),(1250,262466865186185465618499870747),(1254,4686035992508765642769),(1255,136353871487108),(1261,12953551008),(1264,1116996071815430196),(1265,1261030437598470149),(1266,15237479035876493942822),(1274,572004986129817625),(1277,9335020892328060756020),(1281,990910129816895621),(1282,1013431976379195542),(1283,16980590780),(1284,6490680590218210865775342848057392),(1287,68010268680586249578455185),(1288,140204511650014),(1291,572024229194113084),(1292,138004548583588),(1299,4686035992508765798448),(1301,140199276494900),(1302,4686035992509906690070),(1309,4686035998008270356542),(1312,572010485097603134),(1316,1720444885033214017),(1317,17114579116),(1321,139101174177937),(1327,2150158270771006118245676664365097),(1330,14647975849154721423385),(1331,3137817),(1333,1004350550357254152),(1338,572024229395660865),(1339,1711436584052072507),(1340,5679337158002905117586178705793049),(1341,106114818867350),(1344,435607955214782193932870705013816843116569),(1348,990910129817288852),(1352,153934379556884),(1353,175930249584699),(1354,1585335794821365789),(1358,193520556818511),(1359,193520556679197),(1364,1441221704109383721),(1367,14905446628855839596585),(1370,106115489988783),(1371,4686022485558174400572),(1372,1711471770773463132),(1375,572010483352567861),(1380,4685968444013859799102),(1382,9335115471767049961629),(1383,572017632325673008),(1387,16980082875),(1388,1139548157161881652),(1390,572025878663102524),(1392,122408425186410819356295234),(1395,3579091739246523285552),(1397,1585335794821480533),(1398,140204712886463),(1399,1585335794821480477),(1406,4686022494356415168604),(1407,1720444885033402462),(1411,2150098845719558013830939430526982),(1412,23623114831),(1413,37782510954696407897251876),(1418,16711868569),(1419,193520556818449),(1421,980554900497293909560847351874),(1422,58492522495126516876928229926137987113),(1432,2040024),(1434,37782510954696409709248534),(1437,193520556761168),(1439,107),(1444,626468994656067309355330682942),(1448,97867072053300),(1457,4686035991409254187037),(1458,140202833731774),(1460,14647975838706609340434),(1462,9335178530960543547549),(1464,140204712665261),(1465,4612068857383009550348),(1466,972895731106570390),(1469,139103321694260),(1472,11141300276),(1474,139648044269620),(1487,2695489),(1498,11141300371),(1501,17114833116),(1503,16711852185),(1504,140200685912214),(1526,129757942677573),(1533,4685909890619486216212),(1534,8301827550826086908040),(1540,38388006954236044213231703),(1552,1013431976445812881),(1555,123314344747336099095494722),(1556,89464348038143194538647559),(1568,1013431975707672733),(1569,14020088513049064382509),(1573,175930383802428),(1574,119311306506264),(1581,108202698242201285848244262),(1610,116561924366485),(1614,153937466695705),(1620,15237582618667923464254),(1621,11843381709105365966910),(1622,2150190453584401461496005454520324),(1624,11363464594523139940357),(1627,10920940892388331913241),(1628,572025878662881333),(1632,12987079838376689066064),(1637,1387177408666705956),(1642,12953575596),(1644,126035017979635242799374362),(1646,14905541226988472623148),(1651,1783483730917580844),(1655,119688268305299409180672066),(1659,140204511649982),(1681,15089819494548301324294),(1689,15101075613),(1691,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x201459a84f10085 0x12c0118017000a 0x2dc420740238fbe 0x2042025c81d0246) (w 0x1d541a780bf1952 0xb43d18b170092 0x14cc025881f0962 0x8c09187df103a)) (q (w 0xb60028805002e 0x69444e80810161 0x32a411383910dd6 0x1aa4421883f10be) (w 0x1d5c3aa84ed0e42 0xc743b781af0ebe 0x1d43d18441162e 0x6d4084815900a2))) (q (q (w 0x1fbc31c85eb0f8e 0x1fec2998123102e 0x20144088017002a 0x16bc2c44049800a) (w 0x13c422082230ac2 0x1b40f887a3049a 0x103c36981790f8e 0x13c1b284471782)) (q (w 0x5c4088049103e 0x1440285330246 0x2ed403640498556 0xaac02484170406) (w 0x8c09187df005a 0x16c447a402d802e 0xb7c1f44049876a 0x217c4bd80491022)))) (q (q (q (w 0x1942208b170eaa 0x1f7c40e8a530f46 0x16a025c81f0a62 0x8fc148404f8882) (w 0x1e243678655041e 0x7c403c89e5015e 0x16c402882eb1216 0x218411c865a80b7)) (q (w 0x76402d834f19aa 0x1b7c34586e50026 0x30242f185e50e42 0x16e31c85310b62) (w 0x244415804d0f45 0xcec1c1819f069e 0x16c40883e9054a 0x4240ac812f0262))) (q (q (w 0x13c43fd87c7036a 0x136426e84ed09d2 0x207c29888170fde 0x48c01687df0096) (w 0x1440280170046 0x16e2d889e4809b 0x1dcc11c82f50db1 0xadc1f4845d0992)) (q (w 0x7c402d88110b86 0x24ac1a7843d05d6 0x20ac57f86eb1982 0x1e243c8885f0eb6) (w 0x12c31c804d0cae 0x205c3f7881f0a62 0x144028123002e 0x1363ef8023005a))))) (q (q (q (q (w 0x149c4088065009d 0x7c433f8cf70f46 0x2f041b2874f0c4a 0x14402804d1156) (w 0x8c09187df002e 0x175c5a44023805a 0x63c1a78cd50ec6 0xaac298881d070a)) (q (w 0x1bc01c402d8fbe 0x2c5c08487a300ea 0x1e7c00a875b0ff6 0x1ddc1a78cd51056) (w 0xb419287c7036a 0xc243ef80170556 0x201440f85310046 0xe4c3aa402d800a))) (q (q (w 0x1942208b170092 0x48c3a987a30026 0x1fbc40e804b14a6 0xe640f85310fbe) (w 0x12e157809105f9 0x14c4474832909f5 0x2c40d2882a809b 0x1d5402686a910be)) (q (w 0x1942208b170ebe 0x59403e804b0f46 0x1fec084819d033e 0x136427484dd09da) (w 0x18e429888170fde 0x99c27d404d836a 0x2c2027c53111d2 0x13c51d86a9034a)))) (q (q (q (w 0x2c5c0248afd0ebe 0x12c3d180650882 0x6740cf816500fa 0x14c400a87fb0212) (w 0x1f1c02681b50c72 0xe41898323064a 0x8c184881f005a 0x1440280170fbe)) (q (w 0x2bf41338a3a809f 0x14c403284410092 0x14ec40840498c72 0x172c30585b30cb6) (w 0x1d043ad83f10ca6 0x1e643cd879f1086 0x2ec1a784371056 0xabc02584490706))) (q (q (w 0x1ac20880490f46 0x13402780150ff6 0xc4c19187c7036a 0xb401c8639064a) (w 0x5c3f7881f0a62 0x201401183090fbe 0x1ae42c7402d800a 0xc243ef8005103a)) (q (w 0x10a016c02d0046 0x1f7c00b802d064a 0x32ac1b940238046 0x177c1f2402d8a62) (w 0xe62dc820305d2 0x8a021c0fd0751 0xfa024c81f0812 0x147458b87a30366)))))) (q (q (q (q (q (w 0x268440e83090eaa 0x1fec0848cb9157e 0x14c401183b50a82 0x5c0028805103e) (w 0x1e8a01fc0490f8e 0x1d4c58b80730eda 0x204405f80390eaa 0x207c2988017007e)) (q (w 0x266a01fc005100a 0x8a025cb1710fe 0xa34440404d914a 0x7bc32e404f8882) (w 0x6cc1dd819f0122 0xfc40f804f0f46 0x163c084851d0612 0x8c0268319103a))) (q (q (w 0x5c02487c7000a 0x14ec47688cc807f 0x1d544038b3b07de 0x20441ac89a10eca) (w 0x13418c8003007e 0x8c40b87ef0092 0xfe0028805103e 0x126278845f0e79)) (q (w 0x21cc1e685f30a85 0x12440e804d9776 0x20441da864b0ff6 0x14cc01f801706d2) (w 0x12600288050046 0xa1c0ec883f0b19 0x2b9c5858755025e 0x117c5778503166a)))) (q (q (q (w 0x16e299831709e2 0x17638988731775 0xd3c57684d9122d 0x1fec02d881d00ba) (w 0xc5c299804906be 0x8c01f88170fde 0x1682024c005100a 0x88c10d85af03e2)) (q (w 0x8645f683d280b7 0x172c0f0805b00a2 0x122c15086150caa 0x210c41f8715081e) (w 0x1d5c3aa87590246 0xc642208b17117e 0xed40118031103a 0x14cc01f83691022))) (q (q (w 0x201400b80490f8e 0x1a1445f4051800a 0xab40ac81230ea6 0x1443d181b300ea) (w 0xda440883b50a66 0x4240028805007e 0x14600b80490f8e 0xd2467381d90721)) (q (w 0x1a7441f83730592 0xc643af87550e0e 0x22e4658839080b7 0x1bf437f8721107e) (w 0x16c58e886b0a5e 0x16e18c8533096a 0x122c41083c90001 0x1c04390883f0da2))))) (q (q (q (q (w 0x2c7459d852f0dfa 0x618c8533096a 0xa0414383b11139 0x1c1c41f83790916) (w 0x13b4000875f0eaa 0x185c30e82b3123e 0x14429984b500b6 0x1fbc018881d0632)) (q (w 0x2014011803f102e 0x602487c7000a 0x5c1b488db1021 0xc2748457007e) (w 0x1440280010ff6 0x97c14383f68063 0x176448b8ae70eae 0x14cc001831909d2))) (q (q (w 0x8c00087fb0062 0x112000c005100a 0x44058017004e 0x10c10080d68047) (w 0x1d1a013c4b302be 0x1d4c1fe80130a7e 0x9fc14580270246 0x204465486fd06ea)) (q (w 0x207c3a283590a8a 0x201440b87ef009a 0xc5c0e087a3000a 0x12cc04d81b70f8e) (w 0x1f7c00b80011016 0x118c1f240138046 0x57c02180278402 0x5c000880b0966)))) (q (q (q (w 0xa2c36487968063 0x1ccc51387a109f2 0xfe1ac8a490a8a 0xb8c5b280570cfd) (w 0x292c15081df0436 0x5fc01f881f0736 0x207401881230ea6 0x1e8c3e383170026)) (q (w 0x1fbc04d81c1036e 0x1f7c0028805102e 0x440584b30046 0x336444e4013802e) (w 0xa1414586c909c6 0x1e843cc84e509f2 0x29243998639144e 0x1202018c31906b2))) (q (q (w 0x207c207823102ee 0x5940db87c70062 0x1e0c069815d103a 0x119409982c10f46) (w 0x4c036807501fa 0x201440b87ef0966 0x5c000880b000a 0x1f7a009c0230fbe)) (q (w 0xc22b80230222 0x20441da80130ff6 0x9c3d540318072 0x192c3e381b702b2) (w 0x440580391022 0x201400987fb002e 0xa845254027800a 0x79c04c82230736))))))) (q (q (q (q (q (q (w 0x204432587c708c6 0x1d4c516881f06d2 0x440580270246 0x115c01187df002e) (w 0x201400987fb0006 0x4cc0184023800a 0x201400b802300da 0xffc3664027800a)) (q (w 0xba415082170063 0x9c40f840f0432 0x1b403981330582 0x4e00b80130046) (w 0x70c4be839b0a01 0x12543ef40238966 0x5c40b87ef002a 0x14402881f0006))) (q (q (w 0x262c00780ac802b 0x26441a582490122 0xd7c3fd4027833e 0x5c00288050966) (w 0x1bf201cc0011016 0xd6414683711342 0x7043ef87a3062e 0x5c00288050386)) (q (w 0xfe000880b0026 0x196c05285e30845 0x210c2be86550872 0x1e7426c84e509f2) (w 0x20ac43182390f32 0xd3404e834f19aa 0x1fbc28089db0a4e 0x18e419283b50072)))) (q (q (q (w 0xd7c3fd8889103a 0x204401f8005100a 0x5c000880b0f8e 0x13e41a14043903e) (w 0x1154489801f09ca 0x1c0442f88430da2 0x17bc49286fd0dfe 0x18e402187df051a)) (q (w 0x1fec444881d064a 0x5c40b87ef06be 0x1440280011016 0x207c408803f0b62) (w 0x1e8c00980650f8e 0x20741928794803f 0x20141af87fb1112 0x207c408803f000a))) (q (q (w 0x7c01d87df0f8e 0x7e00b80011016 0xfa412682550455 0x276c04d80250ea6) (w 0x202c00b80450386 0x10b445b40258002 0x202c00b85010e4e 0x543fd403f8002)) (q (w 0xe4012803f002b 0x17341ab820c804b 0x7540f78ccb0472 0x139427c854b0456) (w 0x22e4421891309b2 0x1bfc2e587fb10be 0x17bc492835f0dfa 0x1e8c01287df051a))))) (q (q (q (q (w 0xe400980170fde 0x1d1440e8639064a 0x9640f8005100a 0x9401d87950fbd) (w 0x7c3a2881d064a 0x202c0028805103e 0x11200fc7c70002 0x440580170046)) (q (w 0x3410484808047 0x7dc0fa872901aa 0x230c10981d703b2 0x12cc45c86d10f0e) (w 0xde43fd86ff0e02 0x201440b87ef06be 0x44058017000a 0xa3403285b1062e))) (q (q (w 0x7c01187df0026 0x143c2c7400d8f8e 0x17344e282f6804b 0x84c21f81f5195a) (w 0x1c54368865907aa 0x1c040ec839d1086 0x188431b82470dfe 0x8e40a083710ad6)) (q (w 0x17cc525834f0cf6 0x1c9c208855116ca 0xed418b88170fde 0xa3403285b1100a) (w 0x7c01187df0026 0x9440e84d90f8e 0x44058811001a 0x192c3fd400d800a)))) (q (q (q (w 0x14402800d0047 0x3082006c8110f8e 0x704259897d0736 0x204400687a30046) (w 0x44058017100a 0x36002801f0f8e 0x111450885b304d5 0x4405800d0aa2)) (q (w 0x44058663003e 0x2072006c00d003e 0x144028889139a 0x34cc3ef8013036e) (w 0x5c000880b001a 0x120200fc81f002a 0xac008899f020a 0x11b40db817b07ce))) (q (q (w 0x4608487af0966 0x42400889990ab5 0x5c00684b3141e 0x44058451000a) (w 0x4600f87a3002a 0x201400884d90e65 0x6dc20f881d0632 0x3469987df000a)) (q (w 0x207c00b80011016 0xf645cf83708023 0x19fc1da85b1069e 0x1d2448c86491022) (w 0x10142bc8c410872 0x75c0ec86ba802b 0x1a741b888c30426 0x20843a387070dae)))))) (q (q (q (q (q (w 0x115c1b588110b62 0x112c2be84b30ff6 0xa3400a85270736 0x201440b87ef00ca) (w 0x107c40e83190026 0x101469987df000a 0x202c00681b70022 0x24fa00ac0170002)) (q (w 0x2dc153829b1352 0x9c3d58157001e 0x141418287490126 0x101400a87a308a2) (w 0x5c0db841f1a66 0x202c0068011000a 0x184c50c400f8002 0x15ac37f81d50ba6))) (q (q (w 0xc64009828d06e2 0x1f7c0db841f103a 0x115c26c80171a66 0x1440285110ff6) (w 0x16bc33d8b65069e 0xe6c52585f31242 0x54422280110a2a 0x4405800d001e)) (q (w 0x1407b87a2800b 0x14540a8839b1496 0x202c0068011001e 0x7438040018002) (w 0x3629a81ae800b 0x22000c9b90001 0x2a7437a4009889e 0x3e54f832715c2)))) (q (q (q (w 0x4609e82c114f5 0x141a009c8a711a9 0x151c32d40158a32 0x762768380802f) (w 0x5c200fc4f907f1 0x2e12007c00f061a 0x4d45ba40238276 0x22a41278015162a)) (q (w 0x444984a908c2 0x41a28b6c802b 0x20441ac802c804b 0x19f41848001018a) (w 0x166a013c001177e 0x4013810f177e 0x143c13b4027817a 0x401384130966))) (q (q (w 0xd444980150816 0x40c1a940158002 0xae4307842b11a2 0xb4c32e40278002) (w 0x4e00085cf0026 0x11f40f48ab5046d 0x2164012402b8c42 0x2c161402d8a3a)) (q (w 0x129c2af82b905aa 0x7ea005c001103a 0x1fc4054039822e 0x1ec46268b308077) (w 0x182a01fc489002a 0x24341e784390536 0x1d2456685f70a72 0xe942c386370c8e))))) (q (q (q (q (w 0x944d2826905ba 0x147408a834513f6 0x207c2e7803f0fbe 0x4c40885b1091a) (w 0x415c80270016 0xa6c21c8434804b 0x191c1d2890d0e92 0x19a454486370c8a)) (q (w 0x4246881f0b9e 0x17940948b068087 0x2b2448b808b104e 0x13c3d1804309b2) (w 0x540e5853906b2 0x9c03387ef102e 0x207c01f87df0aba 0x1f1c0098811091a))) (q (q (w 0x2c15c80cb004a 0x2a7c00740438002 0x1d7c1128007064e 0x1d8442f86870e0a) (w 0x1ab435986b50d6e 0x1d9438540078b62 0x14e41ac8129122e 0x261c06a80430612)) (q (w 0x1f1c00389e3029e 0x4c40f8811004a 0x1fbc40b800b091a 0xfc3ef802700ce) (w 0x22c4005803b0002 0x16b444d802a801f 0x173c14c889915ae 0x3c00580011292)))) (q (q (q (w 0xa540ff87f08017 0x234447e83310206 0xae423a842b08c6 0x3e40e800103ca) (w 0x4e00081150059 0x2c1c66e8641156d 0x2aa40a7897f0dba 0x1d7c38386b70636)) (q (w 0x4b402981270eea 0x19c3f788170a62 0x94026881e804b 0x12ec2e780130f8e) (w 0x201400a87b10aba 0x3c3ef881d0016 0x204400283788027 0x18342d785b304fe))) (q (q (w 0x241422285f7119e 0xc2431186450cd6 0x173c44c884f0bb6 0x543d887ef08da) (w 0x3c3ef800b100a 0x2074009880b0a1e 0x3543fa40058002 0x188c298847d104e)) (q (w 0xdc26c881f0c42 0x226433385ad1136 0x202c4a485cf0532 0x12ec01e800100c2) (w 0x2074402800500c2 0x1600580150f62 0x2e000833115ad 0xb6a002c9b90009)))))))) (q (q (q (q (q (q (q (w 0xe2007c2bd0206 0x400740138002 0x28144ca8028801f 0x43c0114015894a) (w 0x222c48540238002 0x96100821d0272 0x4fc1a9402788c6 0x129400a8013027a)) (q (w 0xc243ca80048027 0xd43ef881f0cfa 0x43c0788023100a 0x1fc200ac0010f62) (w 0x11d400788d1004e 0x3e00082b903ca 0x133a011c539142d 0x7418786bd0186))) (q (q (w 0x29d401184ed09ba 0x205c31c853906b2 0x204431c800d0fde 0x4c4058005018a) (w 0xc7c011400d8002 0x4c4058639001a 0x1a4a006c005100a 0x69c35886a700b2)) (q (w 0x14dc00e80c10252 0xcc09087010e06 0x11044cd804b11a6 0x112405589c2803b) (w 0x454501806b032a 0x61c0c640238002 0x1ec17683df04e6 0x2a401189cf0fe2)))) (q (q (q (w 0x17d400e87a30536 0xaec16e82370612 0x50c3f78817000a 0x54009880b001e) (w 0x45415c82690e6a 0x297c504401d8002 0xf6c1bd8b091526 0x1a1c38c875b0e06)) (q (w 0xbb40f882110daa 0x740ea81ed139e 0x16c403387ef102e 0x540628811001e) (w 0x1cd400280131016 0x408a82b904d2 0xd443af8340803b 0x1d7435b823d06aa))) (q (q (w 0x8e278831f029e 0x35446889cf0601 0x207c00e87c70046 0x1fbc40b8005001a) (w 0x202c00780670572 0xdbc00a88050026 0x23444e740058002 0x143ef82d714f6)) (q (w 0x1600082b9100a 0xed400a89f5001d 0x40628811000a 0x17e438b8054801b) (w 0x4ac64e86ad0d66 0x7a42e983b50b62 0x3440f8a6b1496 0xed400a800f00ce))))) (q (q (q (q (w 0x40628811000a 0x23ec1df40059372 0x36000887b1086 0xb62007c0011051) (w 0x416e40138002 0x7600082b8802b 0x7b2011c00103d1 0x44a440298002)) (q (w 0xb6000893a8057 0x24da019c0011295 0x447e40378002 0xee00089e08073) (w 0x2b6201ec001118d 0x4116403f8002 0x11600089708087 0x2dea024c00116a1))) (q (q (w 0x430d404b8002 0x13e000861e809b 0x73a028c0011701 0x407840538002) (w 0x15e00087e880ab 0xc0202cc00101a1 0x4062405b8002 0x17e00080fe80bb)) (q (w 0x41a031c00105ad 0x419b40658002 0x1ae000824480d3 0xd2036c00103c9) (w 0x414b40358002 0x1c60008a2a80df 0x1482039c001043d 0x429640758002)))) (q (q (q (w 0x1e6000847480ef 0x3ea03dc0010855 0x40ee407d8002 0x206000860e80ff) (w 0x9a2042c0010919 0x41eb40878002 0x600086ee8117 0x18e44218ab90019)) (q (w 0x2363ed8c9c801b 0x23e44989b90b1d 0x2463e38d3703c5 0x201422b808f0286) (w 0xe40fe844c8127 0x1b400e881d08c6 0xd4a01cc4b700f2 0x9c036804d00ee))) (q (q (w 0x12dc03c806d0f62 0x1425b87fa804f 0x68c0b38b6880ef 0x10541f984c70e42) (w 0x1b1454a8aeb0302 0x2dcc49686af0eae 0x202c3e384e90a7a 0x1ec06a83090fde)) (q (w 0x2cfc01c8077004e 0x118c22681fd0066 0x18bc03c801d00da 0x20c3d1409588c6) (w 0x273c0d083590df2 0x8dc17782f905ce 0x11e41ce801f00d6 0x1e3c3cc86c5110a)))))) (q (q (q (q (q (w 0x244c0068b73125a 0x1fbc03d80d50612 0x1f1c27b805d1022 0x118c22681fd0066) (w 0x3603c801d00da 0x18c403f84510041 0x118c006881f0efe 0x1ec040809502da)) (q (w 0x1dc01381430072 0x7e397880a801b 0x74024805f06a5 0x68c410402180f6) (w 0x1b1441f818110de 0x13dc260873b0e62 0x118c01280210f8e 0x174402881108ae))) (q (q (w 0x35403c830900da 0x1dc006803900f6 0x872006c4b7004e 0x1f7c155803703fa) (w 0x1e40368463096e 0x26bc01f400d801a 0x1f425680750fc6 0x122400e804d0e46)) (q (w 0x141db400b8016 0x9600287fa8043 0x1f1c1a780d517f5 0x1d4c027800100b6) (w 0xdbc4058021009a 0x1d6c5328b1a804f 0x1c0438285e30d62 0x290429c88ef159e)))) (q (q (q (w 0x348c548403386b2 0x13ec61386b70252 0x9d41798a750f42 0xe3c1b985390c82) (w 0x10a01bc3590fde 0xa1c01b8a81000e 0xcc3b28aa906e6 0x19c3f78359071e)) (q (w 0x1744088b3f001a 0x207401387b11016 0x21440f40078042 0x1e0038027903a) (w 0x19c41848637140d 0x18342f083591896 0x9fc14687a308a2 0x1c14356885f0b9e))) (q (q (w 0x12c69b8a910d6a 0x841b7800b0f62 0x325450c4033801a 0x7541f68a07002a) (w 0xcc1b88cb70612 0x173c00e800506b2 0x1a1c02e88110b62 0x2a4435a87050d66)) (q (w 0x2c3d8804b1a6e 0x2074006802106de 0x1f1a003c027000e 0x16c1a7806516c6) (w 0xdbc02687530002 0x2992005c0070042 0x5636e86f914ce 0xc3c4388017156d))))) (q (q (q (q (w 0x18e43f78b3f002a 0x2c3d8805d1022 0x13cc00682870502 0x5e010800709c2) (w 0x3ac06d80531851 0x1acc4c984930d0e 0x54532839f0d5e 0x1b74365800d00ce)) (q (w 0x5c473830f155e 0x8459f8281050e 0x1c02e88110fde 0x56006800b0f62) (w 0x29e200bca6519dd 0x1ac400b8c4314ee 0x1c042f285e31086 0x541bb83890dfe))) (q (q (w 0x18e43f78021167e 0x1ec402e8811000e 0x16c41ac800d0016 0x2e006805d1022) (w 0x2605c84490011 0xa341ba853d0dfd 0x222c12980090f46 0x1043e3802d063e)) (q (w 0x19401184d3008e 0x1f8c028835301aa 0x403e805500e6 0x3400e804d0ea6) (w 0x2c40f802106de 0x32004c0071016 0x1c0108b3f09fa 0x202c00487b10fde)))) (q (q (q (w 0x1fbc59f84fc8013 0x1ec400680071016 0x84004834f0002 0x178427b801a8003) (w 0x1c3c3068d370f8e 0x9fc14687a308a2 0x174c2a78007167e 0x22c3d880210efe)) (q (w 0x16c4005881f0002 0x1e006805d1022 0x7406a80871a6d 0x34003824a8013) (w 0x22c3bf80090f62 0x84005881f0002 0x7c44e782ec802b 0x19cc33f89ab03d6))) (q (q (w 0x16c4359834f0d0e 0x240038a91002a 0x22c2a7877f0f62 0x84006801d0002) (w 0x2c40f805d1022 0x163c44940019372 0xeda003c001000a 0x29243cf875b0bb2)) (q (w 0x104c05e8533000a 0x35402a40098002 0x1fec3d885fb103e 0x14cc00280070012) (w 0x26e400080bd0826 0xc2403280128013 0x741ad87950f8e 0x405e80250f62))))))) (q (q (q (q (w 0x16bc146815a8017 0x9245fe80310f46 0x1f1c01680470082 0x1940f8802306a6) (w 0x144038807d01aa 0x1d4c005881f00aa 0x1c01287b1009a 0x405e836f000a)) (q (w 0x1e4dc800d0012 0x115c408812b0119 0x17400287fb100a 0x26e400680070002) (w 0x401a87de8003 0x121c56e40078f62 0x124184802b103a 0x3c09f89cf0076))) (q (q (w 0x1f7c402880b00b2 0x26000801d000a 0x6430c876918b5 0x25d42d880e712ce) (w 0x3400380671522 0x207427b805d1022 0x1f1c00087df00c2 0x273c0f880491a6e)) (q (w 0x16400782e50246 0x9400487df100a 0x50c000801d167e 0x7c0474009800e) (w 0x122400380050ff6 0x34cc049400b8012 0x2c3ef87fb0256 0x400280090912)))) (q (q (w 0x174450c4009800e 0x82c02283670112 0x164172800d00ba 0xd4c01e802f0052) (w 0x18c008806f027e 0x20143ef881f003a 0x242005c0090002 0x15c095803b00d2)) (w 0xc22b87df00de 0x243fd800b103e 0x1c0a18001000a 0x1372)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h58 h59 h64 h81 h91 h92 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z970 91),(R u101 Z1933 101),(R u120 Z2892 120)⟩,⟨Z259,Z1187,(R Z2166 u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨Z492,(R u85 Z1488 85),Z2356,Z3616⟩,⟨(R Z694 u16 16),Z1646,(R u121 (R u114 Z2516 114) 121),Z3854⟩⟩,⟨⟨(R u65 Z63 65),(R Z1040 u92 92),(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨(R u15 Z305 15),(R u120 Z1221 120),(R Z2221 u123 123),Z3372⟩,⟨Z511,Z1517,Z2377,Z3665⟩,⟨(R u15 Z736 15),(R u36 Z1727 36),Z2627,Z3886⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1083 21),(R u36 Z2029 36),(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3454⟩,⟨(R Z560 u79 79),Z1543,Z2399,Z3719⟩,⟨Z821,Z1811,(R u37 (R u21 Z2710 21) 37),Z3952⟩⟩,⟨⟨Z158,(R u21 Z1132 21),(R u121 Z2093 121),Z3204⟩,⟨Z469,(R u91 Z1379 91),Z2335,Z3524⟩,⟨(R Z616 u92 92),Z1583,(R (R Z2457 u16 16) u44 44),Z3784⟩,⟨(R u114 Z922 114),(R u37 (R Z1888 u5 5) 37),Z2806,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z982 91),(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z272 u5 5),Z1194,Z2170,Z3319⟩,⟨Z498,Z1500,Z2362,Z3620⟩,⟨Z701,(R Z1656 u128 128),(R u114 Z2586 114),Z3873⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1050 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨Z332,Z1225,Z2253,Z3399⟩,⟨(R u15 Z517 15),Z1527,Z2383,Z3680⟩,⟨(R u15 Z743 15),(R u114 Z1757 114),(R Z2644 u123 123),Z3927⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1104 85),(R u120 Z2047 120),(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),(R (R Z1310 u28 28) u58 58),Z2299,Z3467⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1547,Z2409,Z3739⟩,⟨(R Z825 u79 79),(R u36 Z1824 36),(R u101 (R u85 Z2746 85) 101),Z3959⟩⟩,⟨⟨Z172,(R u21 Z1145 21),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨Z473,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2341,Z3559⟩,⟨(R u15 Z621 15),(R u91 Z1592 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3791⟩,⟨(R u114 Z927 114),(R u101 (R Z1904 u69 69) 101),Z2826,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4151 u60 60),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1013 u28 28),Z1958,(R (R u120 Z2911 120) u128 128)⟩,⟨Z287,(R Z1206 u56 56),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨Z502,Z1506,Z2368,Z3652⟩,⟨Z710,(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2592 114) u122 122),Z3878⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1062 85),(R u101 Z1997 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨(R Z375 u16 16),Z1235,Z2261,Z3434⟩,⟨(R u15 Z530 15),Z1533,Z2388,Z3707⟩,⟨(R (R u15 Z749 15) u16 16),(R u36 Z1770 36),(R u36 Z2657 36),(R Z3937 u60 60)⟩⟩,⟨⟨Z141,(R u85 Z1109 85),(R u120 Z2057 120),Z3158⟩,⟨(R u65 Z447 65),(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3510⟩,⟨Z595,(R u15 Z1556 15),Z2416,Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1839 36) u44 44),(R u120 (R u114 Z2791 114) 120),(R Z4031 u60 60)⟩⟩,⟨⟨Z179,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨Z477,(R u21 Z1449 21),Z2345,Z3569⟩,⟨Z651,(R (R Z1627 u16 16) u28 28),Z2476,Z3816⟩,⟨Z936,(R u37 Z1908 37),(R u120 Z2839 120),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4157 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1025,(R u37 Z1962 37),(R u57 Z2926 57)⟩,⟨Z291,(R u120 Z1217 120),Z2214,Z3333⟩,⟨Z506,Z1513,Z2372,Z3658⟩,⟨Z718,(R u101 (R u65 Z1703 65) 101),(R Z2616 u59 59),Z3882⟩⟩,⟨⟨(R u1 Z99 1),Z1076,Z2011,(R u57 Z3106 57)⟩,⟨Z402,(R u121 (R u91 Z1265 91) 121),(R Z2273 u100 100),Z3445⟩,⟨Z547,Z1539,(R u15 Z2392 15),Z3713⟩,⟨Z817,(R u36 Z1775 36),(R u120 Z2680 120),Z3947⟩⟩,⟨⟨Z152,Z1128,(R u57 Z2070 57),(R Z3183 u58 58)⟩,⟨Z462,(R (R Z1337 u92 92) u122 122),Z2329,Z3517⟩,⟨(R Z612 u92 92),(R u15 Z1563 15),(R Z2432 u79 79),Z3760⟩,⟨Z897,(R (R u36 Z1843 36) u44 44),(R u120 Z2795 120),Z4066⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3257⟩,⟨Z486,(R u85 Z1475 85),Z2349,Z3602⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2485 u128 128),Z3824⟩,⟨Z955,(R u37 Z1912 37),Z2849,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z971 91),(R u101 Z1934 101),(R u120 Z2897 120)⟩,⟨Z261,Z1188,(R Z2167 u122 122),(R Z3263 u123 123)⟩,⟨Z495,(R u85 Z1490 85),Z2358,Z3617⟩,⟨(R Z697 u16 16),(R Z1653 u92 92),(R u114 Z2570 114),Z3861⟩⟩,⟨⟨(R u65 Z64 65),(R Z1041 u92 92),Z1983,(R u121 Z2940 121)⟩,⟨(R u15 Z308 15),Z1222,(R Z2222 u123 123),Z3375⟩,⟨Z512,Z1518,Z2379,Z3666⟩,⟨(R u15 Z737 15),(R Z1737 u50 50),Z2639,(R Z3915 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1085 21),(R Z2035 u56 56),(R u121 Z3132 121)⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),(R u37 Z2285 37),Z3456⟩,⟨Z565,Z1544,(R u15 Z2400 15),Z3721⟩,⟨Z822,(R Z1813 u100 100),(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1133 21),(R u121 Z2096 121),(R (R Z3205 u122 122) u128 128)⟩,⟨Z470,(R u91 Z1384 91),Z2336,Z3525⟩,⟨(R Z617 u92 92),(R u91 Z1584 91),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3786⟩,⟨Z923,(R u101 Z1889 101),Z2823,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4138 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z985 u81 81),(R u101 Z1939 101),(R u120 Z2908 120)⟩,⟨Z284,Z1196,(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨Z499,Z1501,Z2365,Z3632⟩,⟨Z702,(R (R Z1657 u92 92) u128 128),(R (R u114 Z2588 114) u122 122),Z3874⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1057 21),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨Z336,(R u120 Z1226 120),Z2255,Z3412⟩,⟨(R u15 Z519 15),Z1529,Z2385,Z3684⟩,⟨(R (R u15 Z746 15) u16 16),(R u114 Z1758 114),(R Z2645 u123 123),Z3929⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1106 85),(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨(R u65 Z441 65),(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3491⟩,⟨(R (R Z589 u28 28) u44 44),Z1548,Z2411,Z3742⟩,⟨(R Z826 u79 79),(R u36 Z1825 36),Z2753,Z3960⟩⟩,⟨⟨Z173,(R u85 Z1156 85),(R u121 Z2109 121),(R (R Z3210 u122 122) u128 128)⟩,⟨Z474,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2342,Z3563⟩,⟨(R u15 Z622 15),(R u91 Z1597 91),Z2465,Z3792⟩,⟨(R u114 Z928 114),Z1905,(R Z2829 u56 56),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R Z1014 u28 28),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨Z288,Z1213,Z2200,Z3327⟩,⟨Z503,Z1507,Z2369,Z3653⟩,⟨Z712,(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2593 114) u122 122),Z3879⟩⟩,⟨⟨Z88,(R u85 Z1064 85),(R u101 Z1998 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R Z378 u16 16),(R u57 Z1242 57),Z2262,Z3436⟩,⟨(R u91 Z541 91),Z1536,(R u15 Z2389 15),Z3708⟩,⟨Z814,(R u36 Z1771 36),(R u120 (R u114 Z2674 114) 120),Z3938⟩⟩,⟨⟨Z149,(R u85 Z1110 85),(R Z2059 u100 100),(R (R Z3179 u58 58) u64 64)⟩,⟨Z455,Z1319,(R u101 Z2317 101),Z3512⟩,⟨Z598,Z1557,Z2420,Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1840 36) u44 44),(R u120 (R u114 Z2792 114) 120),Z4040⟩⟩,⟨⟨Z181,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨Z478,(R u21 Z1455 21),Z2346,Z3570⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2482 u128 128),Z3820⟩,⟨Z942,(R u37 Z1909 37),(R u120 Z2840 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4158,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1036 u92 92),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z293,(R u120 Z1218 120),(R Z2217 u123 123),Z3337⟩,⟨Z507,Z1514,Z2373,Z3660⟩,⟨Z719,(R u101 (R u65 Z1704 65) 101),(R Z2618 u59 59),Z3883⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1077 21),(R u36 Z2016 36),(R u57 Z3111 57)⟩,⟨Z403,(R u121 Z1268 121),(R Z2274 u100 100),Z3446⟩,⟨(R u91 Z548 91),Z1540,Z2394,Z3715⟩,⟨Z818,Z1782,(R u120 (R u114 Z2684 114) 120),Z3948⟩⟩,⟨⟨Z155,Z1129,(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨Z463,(R (R Z1338 u92 92) u122 122),Z2330,Z3519⟩,⟨Z613,(R u15 Z1569 15),(R Z2434 u79 79),Z3762⟩,⟨(R Z908 u50 50),(R (R u36 Z1844 36) u44 44),(R u114 Z2796 114),Z4072⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1171 85),Z2158,(R (R Z3258 u123 123) u128 128)⟩,⟨Z488,(R u85 Z1478 85),Z2351,Z3613⟩,⟨Z671,Z1634,(R Z2486 u128 128),Z3825⟩,⟨(R Z962 u27 27),(R u37 Z1913 37),Z2850,(R Z4121 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u101 Z1935 101),(R u120 Z2901 120)⟩,⟨Z262,Z1190,(R Z2168 u122 122),Z3317⟩,⟨Z496,(R u85 Z1493 85),Z2359,Z3618⟩,⟨Z698,(R (R Z1654 u92 92) u128 128),(R u114 Z2573 114),Z3866⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨(R u15 Z309 15),(R u120 Z1223 120),Z2250,Z3384⟩,⟨(R u15 Z513 15),Z1519,Z2380,Z3668⟩,⟨(R u15 Z741 15),(R u114 Z1755 114),(R Z2641 u123 123),Z3918⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1086 21),(R u120 Z2045 120),(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),Z1288,(R u37 Z2287 37),Z3458⟩,⟨(R (R Z586 u16 16) u28 28),Z1545,(R u15 Z2401 15),Z3722⟩,⟨Z823,(R Z1814 u100 100),(R u37 (R u21 Z2720 21) 37),Z3955⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1143 21),(R u121 Z2100 121),(R (R Z3206 u122 122) u128 128)⟩,⟨Z471,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2339,Z3545⟩,⟨Z618,(R u91 Z1586 91),(R (R Z2459 u16 16) u64 64),Z3787⟩,⟨(R u114 Z924 114),(R u101 Z1891 101),Z2824,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R u101 Z1940 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z285,Z1199,(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨Z500,Z1503,Z2366,Z3635⟩,⟨Z705,(R (R Z1658 u92 92) u128 128),(R (R u114 Z2589 114) u122 122),Z3875⟩⟩,⟨⟨(R u65 Z69 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z352 u69 69) u79 79),(R u120 Z1227 120),Z2256,Z3432⟩,⟨Z521,Z1530,(R u15 Z2386 15),Z3689⟩,⟨(R (R u15 Z747 15) u16 16),(R Z1760 u100 100),(R Z2646 u123 123),Z3930⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1107 85),Z2052,(R u121 Z3150 121)⟩,⟨(R u65 Z443 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2310 101),Z3501⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1551,Z2413,Z3746⟩,⟨(R Z827 u79 79),(R u36 Z1831 36),(R (R Z2776 u50 50) u56 56),(R Z4011 u60 60)⟩⟩,⟨⟨Z175,(R u85 Z1157 85),Z2117,Z3211⟩,⟨Z475,(R (R u91 Z1393 91) u123 123),Z2343,Z3564⟩,⟨(R Z643 u5 5),(R Z1603 u79 79),Z2468,Z3810⟩,⟨(R u114 Z929 114),(R u37 Z1906 37),(R u120 Z2837 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4153,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1015 u28 28),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨Z289,(R u120 Z1215 120),Z2201,Z3328⟩,⟨Z504,Z1511,Z2370,Z3654⟩,⟨Z713,(R u101 (R u65 Z1692 65) 101),Z2594,Z3880⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1066 85),(R u101 Z1999 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z400,(R u57 Z1245 57),Z2265,Z3437⟩,⟨Z542,Z1537,Z2390,Z3710⟩,⟨Z815,(R u36 Z1773 36),(R u114 Z2677 114),Z3944⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1111 85),Z2064,(R (R Z3180 u58 58) u64 64)⟩,⟨Z459,Z1331,(R u101 Z2322 101),Z3514⟩,⟨Z604,(R u15 Z1561 15),Z2425,Z3758⟩,⟨Z883,(R u36 Z1841 36),(R u120 Z2793 120),(R Z4047 u60 60)⟩⟩,⟨⟨Z184,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z479,(R u21 Z1461 21),Z2347,Z3589⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1630 u16 16) u64 64),Z2483,Z3821⟩,⟨Z943,(R u37 Z1910 37),(R u120 Z2841 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4165 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R Z294 u69 69),Z1219,(R Z2219 u123 123),Z3339⟩,⟨Z508,Z1515,Z2374,Z3661⟩,⟨Z720,Z1712,(R Z2619 u59 59),Z3884⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1078 21),(R u36 Z2022 36),(R u57 Z3112 57)⟩,⟨Z404,(R u121 Z1271 121),(R Z2275 u100 100),Z3449⟩,⟨(R u91 Z554 91),Z1541,(R u15 Z2395 15),Z3716⟩,⟨Z819,Z1785,(R u120 (R u114 Z2686 114) 120),Z3950⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1130 21),(R u57 Z2076 57),Z3192⟩,⟨Z465,(R Z1339 u122 122),Z2332,Z3521⟩,⟨(R Z614 u92 92),(R u15 Z1573 15),Z2435,Z3763⟩,⟨Z920,(R u37 Z1873 37),(R u114 Z2797 114),Z4074⟩⟩,⟨⟨Z247,Z1180,Z2161,(R (R Z3259 u123 123) u128 128)⟩,⟨Z489,(R u85 Z1481 85),Z2353,Z3614⟩,⟨Z678,Z1635,(R Z2487 u128 128),Z3830⟩,⟨(R u91 Z967 91),(R u37 Z1915 37),Z2858,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z270 u5 5),Z1193,(R Z2169 u122 122),Z3318⟩,⟨Z497,Z1496,Z2361,Z3619⟩,⟨Z700,(R (R Z1655 u92 92) u128 128),(R u114 Z2583 114),Z3868⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨(R Z323 u5 5),(R u120 Z1224 120),Z2252,Z3395⟩,⟨Z516,Z1525,Z2382,Z3670⟩,⟨(R u15 Z742 15),Z1756,(R Z2642 u123 123),Z3923⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),Z2046,(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),Z1305,(R u37 Z2291 37),Z3460⟩,⟨(R (R Z587 u16 16) u44 44),Z1546,(R u15 Z2402 15),Z3724⟩,⟨(R Z824 u79 79),(R u36 Z1819 36),(R u101 (R u85 Z2742 85) 101),(R Z3958 u60 60)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1144 21),(R u121 Z2102 121),(R (R Z3207 u122 122) u128 128)⟩,⟨Z472,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2340,Z3546⟩,⟨(R u15 Z619 15),Z1588,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3789⟩,⟨(R u114 Z925 114),(R u101 Z1895 101),Z2825,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,Z1957,(R (R u120 Z2910 120) u128 128)⟩,⟨Z286,(R Z1205 u56 56),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨Z501,Z1504,Z2367,Z3641⟩,⟨Z709,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2591 114) u122 122),Z3876⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1060 85),(R u101 Z1996 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨Z353,(R u120 Z1228 120),Z2259,Z3433⟩,⟨(R u15 Z525 15),Z1532,Z2387,Z3696⟩,⟨(R (R u15 Z748 15) u16 16),Z1765,Z2647,Z3935⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1108 85),(R u120 Z2053 120),Z3155⟩,⟨(R u65 Z446 65),(R Z1313 u58 58),(R u101 Z2311 101),Z3508⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1553,Z2414,Z3747⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1837 36),(R u120 (R u114 Z2790 114) 120),Z4024⟩⟩,⟨⟨Z178,(R u85 Z1159 85),Z2135,(R (R Z3232 u59 59) u64 64)⟩,⟨Z476,Z1447,Z2344,Z3566⟩,⟨Z650,Z1606,Z2474,Z3813⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R u120 Z2838 120),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4156 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨Z290,Z1216,Z2203,Z3331⟩,⟨Z505,Z1512,Z2371,Z3656⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),(R Z2615 u59 59),Z3881⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2000 101),Z3105⟩,⟨Z401,(R Z1256 u27 27),(R Z2270 u100 100),Z3439⟩,⟨(R u91 Z546 91),Z1538,(R u15 Z2391 15),Z3712⟩,⟨Z816,(R u36 Z1774 36),(R u120 Z2678 120),Z3946⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1112 85),(R u57 Z2067 57),(R (R Z3181 u58 58) u64 64)⟩,⟨Z460,(R (R Z1336 u92 92) u122 122),Z2325,Z3515⟩,⟨Z606,Z1562,(R Z2430 u79 79),Z3759⟩,⟨Z894,(R (R u36 Z1842 36) u44 44),(R u120 Z2794 120),Z4048⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1169 85),(R Z2142 u58 58),(R Z3237 u59 59)⟩,⟨Z481,Z1470,Z2348,Z3591⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2484 u128 128),Z3823⟩,⟨Z946,(R u37 Z1911 37),(R u120 Z2842 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4166 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z298 u69 69),Z1220,(R Z2220 u123 123),Z3341⟩,⟨Z510,Z1516,Z2375,Z3663⟩,⟨Z723,(R u36 Z1723 36),(R Z2620 u59 59),Z3885⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1080 21),(R u36 Z2024 36),(R u57 Z3117 57)⟩,⟨Z405,(R u121 (R u91 Z1274 91) 121),Z2276,Z3452⟩,⟨(R u91 Z558 91),Z1542,(R u15 Z2398 15),Z3718⟩,⟨Z820,Z1808,(R u120 Z2691 120),Z3951⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1131 21),(R u57 Z2080 57),Z3194⟩,⟨Z466,(R (R Z1340 u92 92) u122 122),Z2333,Z3522⟩,⟨(R Z615 u92 92),(R u91 Z1580 91),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨Z921,(R u37 Z1879 37),(R u114 Z2798 114),(R Z4076 u60 60)⟩⟩,⟨⟨Z258,Z1182,(R Z2164 u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨Z491,(R u85 Z1482 85),Z2354,Z3615⟩,⟨Z688,Z1640,Z2488,Z3833⟩,⟨Z968,(R u101 Z1932 101),(R u120 Z2889 120),Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
