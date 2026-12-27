import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (lf 385069) (lf 1044945627757707400) (lf 62129789829168)) (node (lf 110511187370117) (lf 106114751783057) (lf 14698602707) (lf 9408965512754617893054)) (node (lf 47832446984211) (lf 106115288703145) (lf 1826911) (lf 3277117)) (node (lf 55528894341157) (lf 1153027620231053472) (lf 128108608413863) (lf 3342715))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 3984766962290204639244) (lf 6241755205) (lf 2056439)) (node (lf 96216999387271) (lf 3959857203) (lf 52232641470535) (lf 3260675)) (node (lf 2147688470) (lf 12819325083) (lf 140202699612375) (lf 3227975)) (node (lf 1368103) (lf 117111747322053) (lf 128108474212521) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431820814) (lf 16040845519) (lf 16577650871)) (node (lf 369322658980085779) (lf 3557179428) (lf 123709622509781) (lf 3195163)) (node (lf 14698111123) (lf 69823216705591) (lf 140752589619360) (lf 3342675)) (node (lf 127005338443943) (lf 56630687899719) (lf 15906676941) (lf 1736788))) (node (node (lf 40134925950981) (lf 62126769446959) (lf 7583899665) (lf 2089087)) (node (lf 10268876933) (lf 34088551759894) (lf 6241869907) (lf 3195179)) (node (lf 12953329817) (lf 35738356260913) (lf 130307497435301) (lf 3309923)) (node (lf 22542538801160) (lf 127007486173319) (lf 140203907735783) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 647245) (lf 9445818464107210014896)) (node (lf 110512261177481) (lf 132503030833321) (lf 1744981) (lf 141304358904033)) (node (lf 10256777044238822162438) (lf 864792845495992488) (lf 69825498701911) (lf 3277119)) (node (lf 99517413531813) (lf 55530505183301) (lf 8781695141208057757862) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 13758931085) (lf 2056419)) (node (lf 2214731785) (lf 11289668611578937106450) (lf 51682885648454) (lf 3350935)) (node (lf 88520954929301) (lf 1126004372998078618) (lf 6510338141) (lf 3195211)) (node (lf 30239321546759) (lf 117111478853765) (lf 1080992018976014504) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 131956697071716) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 6510207049) (lf 8523833403)) (node (lf 14161191059) (lf 101167217918116) (lf 123709622509721) (lf 3178789)) (node (lf 10738679956) (lf 11732696719620923932718) (lf 15504023779) (lf 3277149)) (node (lf 127005875364007) (lf 56630687883271) (lf 1080994217999302828) (lf 1884262))) (node (node (lf 40134926082057) (lf 35737416605713) (lf 12396716473472877428752) (lf 69827176546398)) (node (lf 117108257235077) (lf 7010591510958326464662) (lf 4501428942933745877018) (lf 3326251)) (node (lf 15101075617) (lf 35738289143856) (lf 1062975421309026468) (lf 3260781)) (node (lf 128104447402149) (lf 1646665) (lf 140203907735727) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1695949) (lf 1153054011597586608)) (node (lf 7379454317793297612932) (lf 132504104607913) (lf 6174711876) (lf 17248821441)) (node (lf 118207768879239) (lf 864792845361676440) (lf 12913153249393756520526) (lf 3178821)) (node (lf 125906229469349) (lf 55530236715013) (lf 132506789404901) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 647239) (lf 1859763)) (node (lf 792713258540826760) (lf 12550856883) (lf 122610110881991) (lf 3326217)) (node (lf 119307817394313) (lf 1423172670715281452) (lf 53332622934048) (lf 3342667)) (node (lf 56628540203047) (lf 125907840311429) (lf 1639371844329701452) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 139654083887216) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 7583948817) (lf 2056379)) (node (lf 14161240211) (lf 101167217803412) (lf 119311307448473) (lf 3326245)) (node (lf 1318945) (lf 106115691372719) (lf 55531981545509) (lf 3211615)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 62129856897071) (lf 100066832859176))) (node (node (lf 92918464454791) (lf 62125695639569) (lf 6107603027) (lf 141304358887647)) (node (lf 14295670933) (lf 9076653869361651826838) (lf 16846119067) (lf 3309873)) (node (lf 123708011454609) (lf 35738154827808) (lf 61029808365607) (lf 3244399)) (node (lf 128105521160357) (lf 4899512329) (lf 131407143362735) (lf 125356405981236)))) (node (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 1679437) (lf 811091)) (node (lf 13758505101) (lf 8855234388183685070992) (lf 972894631594852500) (lf 3187075)) (node (lf 819738705199775878) (lf 8254890043) (lf 140202833862875) (lf 3293509)) (node (lf 125906229436549) (lf 11953940565911115726917) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 7449731143) (lf 17114783959)) (node (lf 1204243) (lf 1482805) (lf 9076798002144061571222) (lf 3227927)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 123709958062240) (lf 3293521)) (node (lf 10847144912192706764806) (lf 1026937276964839556) (lf 132507057823949) (lf 1474612))) (node (node (lf 40134925950983) (lf 35737416622121) (lf 6510190609) (lf 17181917420)) (node (lf 117108257235091) (lf 34638307581975) (lf 1008925627905540248) (lf 3260711)) (node (lf 53330676293649) (lf 140200551833775) (lf 55531914428452) (lf 3342687)) (node (lf 22542605918217) (lf 118210990497927) (lf 69826438291503) (lf 117659019165736))) (node (node (lf 110512261111943) (lf 91882494649641645491191824) (lf 12470404365078758055954) (lf 9445881521099734106334)) (node (lf 47830433718291) (lf 101717107974297) (lf 1567305453124927572) (lf 3309875)) (node (lf 29139809902597) (lf 141300197695649) (lf 60480052543526) (lf 3252619)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 1144046262788145326) (lf 105565330604086))))) (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 483373) (lf 8560262138234951729288) (lf 132507192107241)) (node (lf 110512261111941) (lf 132504104607919) (lf 14430134419) (lf 17249067249)) (node (lf 47832446984199) (lf 106115288703129) (lf 53332690034775) (lf 3309885)) (node (lf 55528894275589) (lf 1153027619828400288) (lf 131407143297191) (lf 83572547584016))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 7315497029) (lf 2023651)) (node (lf 95667176464518) (lf 3557187603) (lf 52232641470487) (lf 3293443)) (node (lf 1677901832) (lf 16845889723) (lf 140202699579599) (lf 3293511)) (node (lf 30239724216359) (lf 125907840344261) (lf 132506789159081) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 14966972559) (lf 1144050110474928310)) (node (lf 10134659219) (lf 4026966052) (lf 119311441764553) (lf 3326235)) (node (lf 119859250946194) (lf 69823216672815) (lf 1859683) (lf 3178845)) (node (lf 100616656707719) (lf 47833655336967) (lf 15906676909) (lf 1753174))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 7584096273) (lf 69827243663423)) (node (lf 12147957909) (lf 105015777091751) (lf 8255152219) (lf 3244331)) (node (lf 15100813465) (lf 35738356260897) (lf 1062977070778040516) (lf 3342691)) (node (lf 26391030841352) (lf 127008023044231) (lf 132507192058063) (lf 139649252048936)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 745549) (lf 1085498367919587504)) (node (lf 110512261243017) (lf 106114751766673) (lf 50583239802948) (lf 141304358772929)) (node (lf 100615582834835) (lf 864792845495992472) (lf 69825498701903) (lf 3309887)) (node (lf 95119098552453) (lf 42336097181701) (lf 9076843046387410583718) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 15906480269) (lf 2056403)) (node (lf 3288604689) (lf 12282405043) (lf 51682885648406) (lf 3178761)) (node (lf 101715094462613) (lf 35738222026805) (lf 53332690051105) (lf 3244363)) (node (lf 56628540153895) (lf 125907571875973) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 139653278580836) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 7583948873) (lf 1702429936633724986)) (node (lf 10403111059) (lf 101167217918100) (lf 119311441666201) (lf 3195173)) (node (lf 10738679948) (lf 11732696719070832541742) (lf 15436906723) (lf 3293533)) (node (lf 127005338427527) (lf 12027664488512367419398) (lf 1957999) (lf 1966192))) (node (node (lf 79791760533807327459983364) (lf 62126769446957) (lf 12396716473472877395984) (lf 69827176546366)) (node (lf 117110136316053) (lf 9076653869361651925158) (lf 14967070931) (lf 3178801)) (node (lf 106113677861009) (lf 35738289143840) (lf 1062977070777794724) (lf 3309933)) (node (lf 101716705222821) (lf 4899528773) (lf 132507191861423) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 1794253) (lf 1007715)) (node (lf 1207006482650996740) (lf 132503030800529) (lf 117112149942421) (lf 141303419248833)) (node (lf 118209782161559) (lf 1531963) (lf 12913288357932669026382) (lf 3195205)) (node (lf 125905424130181) (lf 55531042086981) (lf 128108608659657) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 139652204838996) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 778319) (lf 1728691)) (node (lf 792721505079378060) (lf 12282388627) (lf 122609976631447) (lf 3326221)) (node (lf 6789122479188201341064) (lf 1423171021246464044) (lf 141302345490649) (lf 3178833)) (node (lf 56628540137479) (lf 125908377182341) (lf 1639371844329504812) (lf 131951596797976))) (node (node (lf 1122313) (lf 16040452239) (lf 6510190665) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 1499191) (lf 123709622395033) (lf 3162407)) (node (lf 35736342700049) (lf 140200686117047) (lf 59930162274341) (lf 3244383)) (node (lf 1035927981531652230) (lf 127007486189767) (lf 69826572574799) (lf 105564391079976))) (node (node (lf 110510650499207) (lf 62126769446929) (lf 5704933395) (lf 140204578824415)) (node (lf 117110136283269) (lf 9076653868811560468630) (lf 1126021967331868826) (lf 3326257)) (node (lf 1351717) (lf 106115691323553) (lf 56631493189671) (lf 3285391)) (node (lf 128104447385737) (lf 40136872591368) (lf 1144046262788341966) (lf 126455917625396)))) (node (node (node (node (lf 306264566675865605) (lf 116561655005256) (lf 306264566675865605) (lf 306264566675865605)) (lf 7315234853) (lf 630853) (lf 811059)) (node (lf 13758472325) (lf 8855301943827497320592) (lf 117112082825364) (lf 3195139)) (node (lf 963853893275631750) (lf 4228341811) (lf 123710025162959) (lf 3342661)) (node (lf 810742502202318980) (lf 11953868503918762827780) (lf 128108608430249) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 7449862223) (lf 17114783927)) (node (lf 1812127763) (lf 33538661834789) (lf 9076770979996205891734) (lf 3277079)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 1153045214564909216) (lf 3342673)) (node (lf 10847144912193109417990) (lf 1630279) (lf 132507057823917) (lf 1490998))) (node (node (lf 13745036271621) (lf 26941189333009) (lf 7583932433) (lf 2097402)) (node (lf 12147925139) (lf 34088551858214) (lf 1008925627771322520) (lf 3309863)) (node (lf 1297089471455625232) (lf 864796144299327662) (lf 59380406452260) (lf 3162467)) (node (lf 26940786663433) (lf 127007083520135) (lf 13503521126143398363182) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 14430150867) (lf 9445881521099734106302)) (node (lf 30238247673863) (lf 106115288719529) (lf 1567305453124927564) (lf 3178813)) (node (lf 55528894308389) (lf 869299194036617376) (lf 56631426072614) (lf 3187075)) (node (lf 8560118005452542083208) (lf 119310502109321) (lf 1974385) (lf 109963377180726))))) (node (node (node (node (node (lf 155655) (lf 126456051843126) (lf 155655) (lf 155655)) (lf 483375) (lf 1044953874296258696) (lf 141303419363565)) (node (lf 92919001391241) (lf 106114751766697) (lf 14698569875) (lf 17249067233)) (node (lf 10256632912558071889926) (lf 101716973658265) (lf 69825498701915) (lf 3326269)) (node (lf 10773348923201055662084) (lf 1613893) (lf 9076870068535266394310) (lf 1179664))) (node (node (node (lf 11074117765) (lf 131954818023496) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 7315628109) (lf 2023635)) (node (lf 113261375774854) (lf 3959873587) (lf 47834326425623) (lf 3318163)) (node (lf 17593863946248) (lf 12550824091) (lf 1144037465621479630) (lf 3342663)) (node (lf 25841275035655) (lf 112713432342661) (lf 1080992019110461608) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 16040714383) (lf 2056315)) (node (lf 10403094675) (lf 101716973740181) (lf 119311441764505) (lf 3178785)) (node (lf 10403094669) (lf 11732417495893935570990) (lf 6913040483) (lf 3195229)) (node (lf 127005875314855) (lf 56629748359175) (lf 130307497500845) (lf 1835104))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 12396644405983100600336) (lf 69827243532351)) (node (lf 14295441557) (lf 101717107859607) (lf 6376087635) (lf 3260715)) (node (lf 12953329809) (lf 35738356162593) (lf 1062977070778040484) (lf 3178861)) (node (lf 26391030824968) (lf 963883583378350214) (lf 132507192058031) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 745551) (lf 1153054011731837104)) (node (lf 7379382255801213173892) (lf 132504104607917) (lf 6174711890) (lf 17248952545)) (node (lf 118207768879251) (lf 833265998702641304) (lf 69825364451415) (lf 3326271)) (node (lf 125905692598437) (lf 55531042054213) (lf 9076870068535266164902) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 1062946280693858444) (lf 129756131000460) (lf 2056371)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 47834259308566) (lf 3227913)) (node (lf 119307817394325) (lf 35738221977645) (lf 6510338081) (lf 3260747)) (node (lf 56627600613383) (lf 125908377247941) (lf 62129722662989) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 7584096335) (lf 2089211)) (node (lf 14161207443) (lf 828761849185206420) (lf 123709622493385) (lf 3227941)) (node (lf 10335977612) (lf 106115691405495) (lf 1876069) (lf 3342685)) (node (lf 127005875298439) (lf 12027736546106405347334) (lf 69826572574823) (lf 2080894))) (node (node (lf 79791760605864921497911300) (lf 35737416572945) (lf 1728595) (lf 69827176415294)) (node (lf 12147925125) (lf 9076653869361651925142) (lf 14967070875) (lf 3211569)) (node (lf 123705863905425) (lf 292768064666468384) (lf 1892455) (lf 3342701)) (node (lf 97318121808009) (lf 40136939708425) (lf 140203773452495) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 1794255) (lf 1007699)) (node (lf 9731940485) (lf 132504104607889) (lf 118761551708356) (lf 1157564758318907584)) (node (lf 118209782145171) (lf 4228358203) (lf 12913288357382577635406) (lf 3227973)) (node (lf 99517413499013) (lf 46734412128261) (lf 128108608659625) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 909391) (lf 1126035161941164210)) (node (lf 792721505079378056) (lf 12550824083) (lf 9076798002144061571270) (lf 3244303)) (node (lf 7969714099905612644488) (lf 1564735) (lf 141302345490593) (lf 3211601)) (node (lf 10846928735012546469894) (lf 954875284611965060) (lf 1639370194458083372) (lf 139648178307096))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 7583932489) (lf 17114816699)) (node (lf 10268876947) (lf 34638307680279) (lf 1008925627905638600) (lf 3211559)) (node (lf 53328528744465) (lf 140200686117039) (lf 59380406698052) (lf 3293535)) (node (lf 1384489) (lf 113812943986823) (lf 69826572574767) (lf 109962437656616))) (node (node (lf 92919001325703) (lf 91880723694654925561987088) (lf 6107619411) (lf 140204578824383)) (node (lf 1237015) (lf 106115288719541) (lf 53332555817045) (lf 3162419)) (node (lf 29140078370853) (lf 141300197744817) (lf 61029808136231) (lf 3309935)) (node (lf 6789194545579406164104) (lf 119310502125705) (lf 1144046262788341934) (lf 131953475846196)))) (node (node (node (node (lf 9463472261) (lf 117661166649416) (lf 9463472261) (lf 9463472261)) (lf 4094009357) (lf 761933) (lf 679987)) (node (lf 918828891648401540) (lf 1466419) (lf 118761551593620) (lf 3227907)) (node (lf 1253401) (lf 4228341787) (lf 140202833862871) (lf 3162439)) (node (lf 1026915284316102788) (lf 11953940561512800755716) (lf 132506789388489) (lf 1245208))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 14966972615) (lf 16577781975)) (node (lf 3422740499) (lf 32988906012708) (lf 9076798002144061472918) (lf 3293463)) (node (lf 7969822190145161560200) (lf 69823350956087) (lf 140752589668512) (lf 3277139)) (node (lf 100617059377319) (lf 47834058006599) (lf 16175177933) (lf 1572928))) (node (node (lf 22541666164741) (lf 62125695688745) (lf 7584096329) (lf 2048236)) (node (lf 14295408787) (lf 34088551858198) (lf 1794139) (lf 3326247)) (node (lf 1297089473536073744) (lf 1144019871287689390) (lf 130307766132933) (lf 3195235)) (node (lf 26940786647049) (lf 127008023109831) (lf 13503584177088541343790) (lf 125355600674856))) (node (node (lf 110510650499205) (lf 97318524493969) (lf 14698586323) (lf 9445881521099733975230)) (node (lf 47830433718279) (lf 106115288719513) (lf 1567303803656110156) (lf 3195197)) (node (lf 55528088969221) (lf 1153027620231119024) (lf 60480052314150) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1044953874296258756) (lf 7584211053) (lf 116560447045686))))) (node (node (node (node (node (lf 141838207991812) (lf 131953610063926) (lf 141838207991812) (lf 141838207991812)) (lf 163831125229612) (lf 1044953874296242312) (lf 141303419347177)) (node (lf 110511187435657) (lf 97318390276241) (lf 981902380739747986) (lf 17249067201)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 53332690001999) (lf 3211583)) (node (lf 10773348927599370608644) (lf 46734412161093) (lf 9076870068535266394278) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 15906480325) (lf 2023603)) (node (lf 1187857) (lf 3691405331) (lf 52232641372183) (lf 3326211)) (node (lf 2147688456) (lf 16845856923) (lf 1843297) (lf 3162443)) (node (lf 56628003282983) (lf 125908377215173) (lf 1080992019110232232) (lf 109961363914776))) (node (node (node (lf 10134610055) (lf 126459138850916) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 1071978770998018190) (lf 8523833435)) (node (lf 12013707411) (lf 101716973625493) (lf 123709622509769) (lf 3326241)) (node (lf 10805747853) (lf 96114251527134608856891438) (lf 194620404039779) (lf 3244381)) (node (lf 127004935774343) (lf 56630687948871) (lf 15906480301) (lf 1867876))) (node (node (lf 40134926016521) (lf 62125695672361) (lf 12396716463577138528272) (lf 69826438225983)) (node (lf 99516071190661) (lf 105015642742935) (lf 8255168603) (lf 3309867)) (node (lf 15100813457) (lf 35738221944865) (lf 1044961022799544484) (lf 3195245)) (node (lf 92919941079177) (lf 1035941177416278150) (lf 140203907735759) (lf 105565196386356)))) (node (node (node (node (lf 9798992004) (lf 117660629778496) (lf 9798992004) (lf 9798992004)) (lf 12483674284) (lf 181425459019852) (lf 1153054011731804336)) (node (lf 7379454313395251101828) (lf 106114751733905) (lf 5704925252) (lf 17248952513)) (node (lf 100615582834823) (lf 864792845495894168) (lf 69825364418639) (lf 3350935)) (node (lf 99517145063557) (lf 46734143692805) (lf 9076870067985174806694) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 1695823) (lf 1859795)) (node (lf 720655664502898824) (lf 12148170899) (lf 51682885550102) (lf 3293449)) (node (lf 101715094446217) (lf 1423172670715281460) (lf 6510321697) (lf 3293515)) (node (lf 30239724199943) (lf 117111747289221) (lf 62129722662957) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 6510206993) (lf 2056411)) (node (lf 12013756563) (lf 99517749035156) (lf 123709622493337) (lf 3309861)) (node (lf 10738630796) (lf 140200686117051) (lf 59930162520101) (lf 3162463)) (node (lf 819750800968704134) (lf 12027736550504854511622) (lf 62129856897103) (lf 98967321215016))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 5839167571) (lf 69826371108926)) (node (lf 14295408773) (lf 9076626847213796245654) (lf 14698569883) (lf 3244337)) (node (lf 123708011454617) (lf 35738289045536) (lf 61029808365639) (lf 3211631)) (node (lf 101716168319113) (lf 4899528713) (lf 140203773452463) (lf 123157382692916)))) (node (node (node (node (lf 4630618117) (lf 131954281152576) (lf 4630618117) (lf 4630618117)) (lf 7315267629) (lf 14631420108) (lf 1007667)) (node (lf 11611021453) (lf 8855301943827497320616) (lf 118761551708308) (lf 3162371)) (node (lf 118209782145159) (lf 4094124083) (lf 123710025195735) (lf 3260741)) (node (lf 125906229502117) (lf 55531042021381) (lf 132506789404873) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 6375989319) (lf 17114783975)) (node (lf 792721505079361672) (lf 837769598330101906) (lf 8191327264458147414166) (lf 3211543)) (node (lf 7969822190145161576596) (lf 35738356244535) (lf 140752589668568) (lf 3260753)) (node (lf 10847144907794660253702) (lf 1026932878649892996) (lf 16175177957) (lf 1376296))) (node (node (lf 40133852209159) (lf 1450033) (lf 7584096333) (lf 17181917420)) (node (lf 99516071190675) (lf 30239992635415) (lf 1008925627905638552) (lf 3227943)) (node (lf 53330676293657) (lf 140200551866551) (lf 59380406698020) (lf 3318163)) (node (lf 26940786663461) (lf 127008023060679) (lf 69826438291535) (lf 116559507521576))) (node (node (lf 110511187370119) (lf 91882494582086001678942224) (lf 5839151123) (lf 140203773386943)) (node (lf 30238247673875) (lf 101717107974313) (lf 53332555767885) (lf 3227955)) (node (lf 55528357437477) (lf 141300197695665) (lf 60480052543558) (lf 3342703)) (node (lf 8560118009301034123428) (lf 128106595147913) (lf 1080995317645164718) (lf 139650057355316)))) (node (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 893005) (lf 67076786634802)) (node (lf 1216014781417381894) (lf 3691421747) (lf 1761367) (lf 3252619)) (node (lf 18143619768329) (lf 8254906427) (lf 140202833862863) (lf 3211591)) (node (lf 1026919682631049348) (lf 11953940565911115702276) (lf 132506789388457) (lf 92369177608216))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 16040714439) (lf 16577781943)) (node (lf 5570224147) (lf 4026966066) (lf 9076798001593970114710) (lf 3326231)) (node (lf 155037179789339) (lf 69823350956079) (lf 1153045214564909216) (lf 3293523)) (node (lf 96218610196615) (lf 56630151028807) (lf 16175177901) (lf 1638472))) (node (node (lf 40133852209157) (lf 35737416622097) (lf 6510157841) (lf 2097388)) (node (lf 117110136283283) (lf 30239925518358) (lf 6376104027) (lf 3162411)) (node (lf 10805780625) (lf 1581121) (lf 128108474179749) (lf 3228003)) (node (lf 26391030841380) (lf 118211393151111) (lf 13503584176538181550126) (lf 126455112319016))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 14295916691) (lf 9445881518900173848766)) (node (lf 47832447000599) (lf 101717107875993) (lf 1567305453124878412) (lf 3244349)) (node (lf 29140078338053) (lf 1153027620231119008) (lf 131407277777063) (lf 3309947)) (node (lf 8560118009301034107016) (lf 972888033719779464) (lf 7584210993) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2429c3c10951 0xbc242ac3c70a0e 0x105a174c2e90c4e 0x65416842f18a42) (w 0xaac176485781da 0x3b40c782d090b3 0x217623784aa90b7 0xd3e1a78355041d)) (q (w 0x2721aac6150cd9 0xa7c15f485f8852 0x218e18182ca90c3 0xb6a432c3c1095d) (w 0x61410383430346 0x1a6434f86c90dc6 0x219e00386970d3a 0x21a631386310b0d))) (q (q (w 0x19aa435c0ff0241 0x185c16e486d8b9a 0x21c630e84aa90df 0x21ce32b862b092d) (w 0x195a43ac29f05b9 0x11bc24648778c9a 0x12dc31284bc90f3 0x12f628d83d1096f)) (q (w 0x3cc43dc3a90931 0x1b663b986d890fb 0x21fe18283030fa5 0x196a440c5450aed) (w 0x125a441c64d0d0e 0x1df4394488581d6 0x1da63b98768910f 0x196a444c16f0f89)))) (q (q (q (w 0x220c3da488b8c9a 0x1a14445488d8f4a 0x207c268882a911f 0x134c267881a9123) (w 0x132c41a48919122 0x134c40e4893903e 0x1ef2449c8930992 0x18642ac489582de)) (q (w 0x202c2d08812912f 0x16843d748998fa6 0x1f4c17f87f89137 0xbf418387d0913b) (w 0xbec3d2489d913a 0x227e44e87a30f3e 0x12ea450c3d70b15 0xa7c16048a387ae))) (q (q (w 0x229e30a8668914b 0x21fc3cf83010f49 0x22ae1d084949153 0x22b640584d31021) (w 0x19b2457c3d9096d 0x1df436048b1867a 0x22ce0b087bc8d83 0x41a45ac6270595)) (q (w 0xa1410748b78d6e 0x22ee18387b69173 0xb6a45ec0131149 0x127211cc23d0472) (w 0xa441c1423d8742 0x2306215865c917f 0x1972461c33506dd 0x3ac3f448c58b56))))) (q (q (q (q (w 0x16dc32f48c79036 0x1a9635286bc9193 0x21fc3f383070f9d 0x1fdc07588328d7b) (w 0x1fd4075883090ff 0x2336322866c9197 0x103c37387570e5d 0x70c17748cf840e)) (q (w 0x234e15782ca91a3 0xa441be48d581be 0x23661ec800e91af 0x1ba610386a90dd1) (w 0xbb246dc47b092d 0x70c17448dd8c76 0x2386237848e91bf 0x83a471c61b0ab1))) (q (q (w 0x1de435c48e58ca2 0x38c07287ea8d73 0x1f3c17f87e491cf 0xc1417c87d091d3) (w 0x1aa435f48e991d2 0x23ae111820e8d7f 0x1272476c5bd0cbd 0xdba477c3a101ba)) (q (w 0x6f417448f1867a 0xd5e1ab820e91e7 0x23d616786330935 0x23de3f7816f0fcd) (w 0x204247cc5450ab1 0x196a47dc16302c2 0x58c3e245358a6a 0x23fe2d5865e91fb)))) (q (q (q (w 0x4d2457c517115d 0x1a3c1c1490182c6 0x191c33649038522 0x189431982ee920b) (w 0x242632784f2920f 0x123a485c29d05dd 0x1b9c103490d8c3a 0x243e2e6866e8dcf)) (q (w 0x2446242814109e5 0x244e2a285cd0aed 0x24562df82890c21 0x3a48bc3550955) (w 0x1f0c48cc111021a 0x247632082ee9237 0x3a48fc2ab0595 0x7f2490c10f0216))) (q (q (w 0xe0a491c5a30522 0x21c09a492582c2 0x24a619e82da924f 0x159a495c0e10279) (w 0x187415f492d874e 0x103c443876e925f 0xcfc499c5db1263 0x24de30b88b0926b)) (q (w 0x24ee28489399252 0x1e0a49ec64d0cf1 0x1de434e406780ce 0x250600386e3127f) (w 0x103c003893f0e55 0x250e14f82bc927f 0x12a24a2c7790e55 0x17042b149478a12)))))) (q (q (q (q (q (w 0x252e2e085649293 0xad44a6c6510c69 0x253e14f82da856b 0x15624a8c099015d) (w 0x1aa4353495382f6 0x1aa615780d28d4f 0x122c4aac6190aa9 0x2566158863492af)) (q (w 0x247a469c0db11a5 0xcd4466495b81b6 0x25760bd81de919b 0x247a4afc2b1041d) (w 0x11bc254496181da 0x259619e894e92c7 0xdfa4b3c64f0c69 0xe344054969869a))) (q (q (w 0x1954107496b9026 0x25be13781e292db 0x1a4b8c6150919 0xdf234ec69f0d3a) (w 0x123234fc2490486 0xe024b9c2c10c3a 0xfca4bac2490486 0xe343f8497780d2)) (q (w 0x1ba43bb49798fd2 0x25f607a812092f7 0x25fe401838d0ff5 0x26060e4895f05d9) (w 0x18d24c1c2ab0591 0x83c4c082b10646 0x70410749818392 0x261e147837a930b)))) (q (q (q (w 0xafa4a0c941040d 0x1b8c10349898c2e 0x262e30d82da8dc7 0x103a4c6c151024d) (w 0x18b4167472b8e56 0x2646137895c931f 0xada4c9c90d0581 0x2540a740cf819e)) (q (w 0x265e2e18564932b 0x1a4ccc6170cd9 0x12ba34bc6990d2e 0x3ec092469981ea) (w 0x2676326867a9337 0x8fc2ed833912f5 0xb7a4cfc6690cda 0xecc2b349a1853e))) (q (q (w 0x26960bd81e09347 0x269e04b8287016d 0x1eda4d4c3b30939 0x26924d5c7bf00d2) (w 0x14243f149a580d2 0x11ec25c49ad8fb2 0xc9c1928634935f 0x103c4438750864f)) (q (w 0x26c61368370910f 0x19a24d9c45d0f95 0x16ac30049b58baa 0xb0430d8556936f) (w 0x26ee12580a49373 0x15da4dec06903c5 0x19a24dfc4ad0c32 0x82c14b49c18b9a))))) (q (q (q (q (w 0xd724e1c24506ba 0x83a4e2c2090416 0x46a4e3c34d06a2 0x83a4e4c00b0012) (w 0x146c25a49cb8bde 0x120428b84b4939b 0x45424184ba939f 0x225c24749d18c82)) (q (w 0x147433e4897871a 0x1e3a4e9c64106a6 0x15e24eac06900c6 0x1df438949d78a8a) (w 0xb224ecc7350e27 0x276e10582ad033a 0x2776027805105dd 0x233a4efc43f0bf1))) (q (q (w 0x15ea4f0c5d70bb2 0x15242c349e38c32 0x279e12481d093cb 0x279a4f4c0430275) (w 0x12ec17782ed13ba 0x25a410749e78226 0x25a61c1828d0506 0x14fa4f5c6130aed)) (q (w 0x20449549ed8a36 0x27c607a82ee93df 0x7c09b49f38342 0x38c16849f58276) (w 0x27e631682ca93ef 0x15ea4fdc1c905d5 0x12b24fec5450782 0x172c33449ff93c6)))) (q (q (q (w 0x280e348865a9403 0xbaa502c34d041d 0x1562503c63b06a6 0x841684a09870a) (w 0x1a2c4e9401f803e 0xf044f184a88d17 0xb9c02681ce93a7 0x16dc32c42e78492)) (q (w 0x20ec1e0882493c7 0x23ae12288ea9417 0x23aa506c0450b15 0xe0c16582d1055a) (w 0x284631882c8941f 0x1a509c2470cf5 0x145c25b46a78d4e 0x285e28e84b6942b))) (q (q (w 0x15242c8863d0b15 0x286e0e682ee9433 0xb321abc35906ad 0x9341754a1d8332) (w 0x216412482ee943f 0x19441078a218556 0x18fc4fd4a238c42 0x289631f885893f7)) (q (w 0xba2513c3db0809 0x1802514c1a1066a 0x9b43cc4a2b8b9a 0x940a74a2d84de) (w 0x28c62a2857a945f 0x197a519c6450cb9 0x9c43d94a358452 0xe9c0ce4a378f06))))))) (q (q (q (q (q (q (w 0x28ee2cb84049473 0x28f602180490159 0x28fe41282710f1d 0x158a520c04d05d5) (w 0x1612521c5b90746 0xf6c51d4a458a92 0x19f42f4896c9477 0x251438a45e98cfe)) (q (w 0x15a233fc39d081e 0x283c1bf49458c52 0x94113819c92db 0x217e013885e941f) (w 0x12f2024c0491375 0xc9406744bd898e 0xc960718862819f 0x1a431c63f1301))) (q (q (w 0x1a6c00346a38d46 0x1e35080068d37 0x81a350c6df040d 0x1b9410346df8dc2) (w 0x1b8637b82a8840f 0xaa2372c6f90551 0x1c9c20742a98dea 0x1bde394840e8deb)) (q (w 0x103a37cc72d081d 0x1cc420747278e5e 0x1ca639f8478881f 0x11e2396c73d08f1) (w 0x1d7c2a344798e82 0x1cc63b185468e5f 0x151a39ec75d0a8d 0x1d6c2a3473f8ec2)))) (q (q (q (w 0x1d063c0864a8a8f 0x1b4a325c77f0c95 0x1dec38e46d38ef6 0x1d3e3bd874e8e3b) (w 0xaa2350c77b0d41 0x1dec37a42a98ef6 0x151e3bd85468deb 0x1bf2365c77d0d95)) (q (w 0x1df43a246fd8efa 0x1d6e3be87668e8b 0x1b7a34dc77d0d35 0x1df437b46df8efa) (w 0x1cf63be873c8def 0x1b32356c7790d59 0x1de436b46cd8ef2 0x1c563bc87148daf))) (q (q (w 0x1b82390c7790e41 0x1de439746e18ef2 0x1c5e3b987168e5f 0x1a39bc7730e6d) (w 0x1dcc10340078ee6 0x1be63b986f8840f 0x1c62357c7570d5d 0x1d5c39147198eae)) (q (w 0x1ce63ab87388e47 0x1d523a5c7570e95 0x1d5c35147558eae 0x1c9e3ab87268d47) (w 0x1c32394c7570e51 0x1c3c368470d8e1e 0x1b0e38786c28da3 0x1ac236ec70f0db9))))) (q (q (q (q (w 0x1c3c38246b18e1e 0x1ace38786b28e0b 0x1bca363c70f0d8d 0x19044f346f38e1e) (w 0x1d5e30d82c08e1f 0x156a3aec17b1371 0xea4007475f82f6 0x1d8624b849d08fe)) (q (w 0x1d8e15182a11281 0x1d9e16182bf02f2 0x7143b9c63f0b15 0x1dee315865a8ef3) (w 0x91414d477d892e 0x1dfe1ab88dc8537 0x1e0606c80e9001d 0x156410b8423119d))) (q (q (w 0xf043f949818aae 0x9441ad49b98fd2 0xd6e326893d0cfa 0x12bc23b83c30d39) (w 0x17343f949bb8956 0xe3441349e78fea 0x9cc1b74a479096 0x292e0c782cc9493)) (q (w 0x11fc0074a4d8556 0x29460bd82bc949f 0xdfc140828b1409 0x28f41774a058706) (w 0x2b2529c641022e 0xb22056c245049e 0x276c1568a558052 0x295e507814e93b7)))) (q (q (q (w 0x11c449f4a5985a2 0x8a42e44a5b88e6 0x297e310865a94bb 0xafa530c501097d) (w 0x8944724a63921a 0x2502472c65f0cb6 0x19f2532c1a7035a 0x172c3004a678c9a)) (q (w 0x29a643b899d0b56 0xb2c01482290339 0x197c32d862d0592 0x5cc0d081de94d7) (w 0x29b6155898305d6 0x276e15689db0595 0xa2e1458281041d 0x15e2537c0f70d39))) (q (q (w 0x29c62a285cd0356 0xd040ef81770dcd 0x2412539c34305b2 0x115c2074a758a0a) (w 0x16b42074a77889a 0x29ee53a8a7694f3 0x3dc35386a314e6 0x49c090805d00aa)) (q (w 0x29fe331861e94fb 0x2a060f182d90245 0x29da541c0db001d 0x191c3344a858d4e) (w 0x14b42ff8a8794ee 0x2a2e316865c9513 0x25c04c82cf0b92 0x2a22546c14f141e)))))) (q (q (q (q (q (w 0x12ea544c3410dd2 0x17fc3374a8f8c56 0x76c1704a918a5a 0x6ac4eb4a938246) (w 0x1c35d8108952b 0x1b7c383834a952f 0x18d254dc3151533 0x150c34082f30966)) (q (w 0x77c2ab85cb0342 0x19042d781770c02 0x49416c81e28967 0x29a631c8a68953b) (w 0x2a7e33686450cb5 0x1232550c26f06e1 0x14bc226845714b6 0x2a9602e80551547))) (q (q (w 0xbd43dd8a819502 0x2aa6145878a954f 0x2aa4536c64114d9 0x276c1bd8a811553) (w 0x7540a88155154e 0x29f43e34aa7866a 0x3dc3518a729557 0x2a74090805d00aa)) (q (w 0x2a9e5538aaa94e7 0xdec555c2f50f75 0x276c5544aad866a 0x1e2a554c1d506ee) (w 0xde45368aaf82ca 0xcd42318aa9155a 0x177a536c7c1154e 0x1a1c3e64aa78eea)))) (q (q (q (w 0x1232536ca6d1553 0x2ab6297852d06aa 0x2ac6393876b0b69 0x13d4559c4710919) (w 0x2ade07b8120956b 0x49c02e80550d4d 0x2aee53b8ab9956e 0x2af607b82a705b9)) (q (w 0x1ba419781770441 0x19bc32485d50bfa 0x123c294839d0cda 0x1c540498a5b091a) (w 0x118c22684570e56 0x1acc3828a7508ba 0x29dc093805d00aa 0x2ab41af82b914ea))) (q (q (w 0x1f343e08a6d0127 0x2a0453e432f8d0e 0x29b60a8897c8d67 0x122a197c32f0f85) (w 0x1c6c1ce8a7d89ea 0x2ae43598abb14b6 0x2a7402a805d00d2 0x1ace5408457089a)) (q (w 0x2a060a88aab06fd 0x2ab627a85050a61 0x154455fc1bb03bd 0x26d430f85cd1583) (w 0x196c2d586450c02 0x2f4294839d0cbe 0x1a74090848d091e 0x1c5402e805514b6))))) (q (q (q (q (w 0x29dc39586dd024e 0x2ab422b844d08ba 0xcd43598a811587 0x24e3e0832f0126) (w 0x1ace0ef89f30241 0x1f324f9c63914cd 0x642484a6994d2 0x7940f181a91546)) (q (w 0x29da552c52f154a 0x2a9455acab9156a 0x1eec1a987cc954b 0x29a65528a69158b) (w 0x20f2552c2f51305 0x1f040498a691116 0x187416e4093865e 0x29a60ab87bc865f))) (q (q (w 0x2a6a563c8c50c01 0x1eec1b882ab0966 0x1984563823f0f7a 0x29a43e383350c9a) (w 0x12cc1b787bc8967 0x29a455a87c314d2 0x1f32259c7c10126 0x2ad655c8a77155a)) (q (w 0x29a455a8ac30f99 0x17ec29384b30d2a 0x792049c0930f82 0x194432d44b380a6) (w 0x2b0e1038700956b 0x8ac42f4ac98666 0x19740a7849b151a 0x283c167485f81e2)))) (q (q (q (w 0x2a32565c0f1029e 0x2b363c28a8d81e2 0x7542fd815102aa 0x2b2c316885e959f) (w 0x59426189d490bf 0x754078885f092e 0x2b2e2fd812708f6 0x15542ab817d0735)) (q (w 0x260c0b986b295a3 0x1ace32082ab05ea 0x2b2e0498acf1595 0x17ec0ea847b10bd) (w 0x2b4e01683b690bf 0x18b42618427059e 0x196c32f84970936 0x19b256ac47b01e2))) (q (q (w 0x1a5456a4ad78a02 0x2b2c04985fb0a4e 0x2b6e079800e95b3 0x152c1eb897d0975) (w 0x1fe426182ab0c6a 0x2b7631c847b1016 0x2a6e54d823f158d 0x2b4a563c21f1591)) (q (w 0x126c16884c3084e 0xc3c078865d092e 0x2b4e326847b05a6 0x2a6c21382110b91) (w 0xdbc1b8865d0936 0x4745698add01e2 0x198423d85fb03aa 0x15ea54dc64d08ba)))))))) (q (q (q (q (q (q (q (w 0x2a6c56c4ad38356 0x1f0c0498acf1596 0x2a6e1ea83fe8127 0x2a42565c0f1092d) (w 0x185c16d4a899512 0x99c12e8a889523 0x1ef434383809513 0x1a1c5334acf8f9a)) (q (w 0x12441cb8aa295b3 0x2b3a551c52f01f6 0x95c5518a93066a 0x2a243e3815104de) (w 0x1c3432483449513 0x2a8e17a82ec9527 0x256c5078a53001d 0xaac17a898312c2))) (q (q (w 0x294e3de87bb0f0a 0x9c413782571512 0x24c3e181d502a2 0x7545294a898f82) (w 0x2b76137827104ae 0x9c456fc1650f09 0x2b8413787bc95c3 0x2aea56ecadd15c3)) (q (w 0x220c3e64abb955a 0x9bc3de8abb15c7 0x2a243e0809315ba 0x3ec5374a898f86) (w 0x2aee034812694df 0x19342a582af0c69 0xf5c1ec884f0232 0x11ec26184b50972)))) (q (q (q (w 0x2a2442f87c295bb 0x1c22049c09315c2 0xc541a48207840e 0x10a401383b68693) (w 0x3c40a7849b0853 0x2a26261849690bf 0x11ec4058ae181e2 0x156c02e839a95cb)) (q (w 0x187a574c1e515cf 0x18e43404aeb854a 0x8cc11a866a95db 0x2bc634787ca95df) (w 0x2bce11982350cdd 0x16cc3b686f304f2 0x55c10b841f0a5a 0x1a1c43b4af582aa))) (q (q (w 0x16ac57a87cd15ef 0x1bd257ac1570f7a 0x10cc2d987651566 0x2bd457cc531083e) (w 0x187416d4af5842e 0x165c3e481ab091a 0x25c433585cb0c1e 0x294c3478381066a)) (q (w 0x55c0a881d50f96 0x16fc57b497182aa 0x1f2c56787cd069e 0x1ef40ab815112e2) (w 0x2ae4207497182ae 0x247a55cc80714a7 0x18c0934acf85ea 0x2bf637b873495f7))))) (q (q (q (q (w 0x2bfe57e8afb08cd 0xb4416782ab061d 0x49401c81e09603 0x2acc57f4b0380aa) (w 0x2bd44ab839307d2 0x95c4b885310866 0x2bf42334ab38126 0x16cc3ad86ec95eb)) (q (w 0x85c20f8aff84f2 0x2c1e1c687be960b 0x2bcc5828b0992ae 0x2c2e296815502ae) (w 0x16ac57b8a470921 0x55c3de8b0b1612 0x1bd43b285b2948f 0x2c2e10b841f15ef))) (q (q (w 0x291c584821715f1 0x2b52523c0931566 0x2ace3e08acd0d1e 0x2032566c15502a2) (w 0xfa4566815715ca 0x5440ea8ab2959b 0x11ec42f4ad582aa 0x55c0a88ad5101a)) (q (w 0x2be610b8af695cb 0x8cc1188a9115dd 0x15142ed86689523 0x80c10989810c26) (w 0x1bdc376876f04f2 0x9e435086ea9613 0x7545668ae48dd7 0xf5c25a4acd948e)))) (q (q (q (w 0x15143e48ae58c7a 0x2c2c57a841b0aaa 0x14143e0847b0986 0x2c2e1f484330a02) (w 0x2b72586c2170b65 0x15143e087cd0c72 0x1c4c3ad8b0d15a2 0x10cc28084670e6a)) (q (w 0x2b9c0934add87d2 0x1d6c4c18b0d02e6 0x2b7439a82f50e26 0xfa4219811d08ce) (w 0x2b9e0ee812695bb 0x2c3e20d841f0ab6 0x105a56ecb0b15ba 0x2bec56e4b0b87a2))) (q (q (w 0x130c25c4add8a62 0x2c4e3e08b1188f6 0x2bec1f48b0f15e9 0x24f2587c4330a0a) (w 0x2c5e2f08b158d06 0x201c40288090c7a 0x2c6e2f0893c9633 0x1f343e58b170f91)) (q (w 0x2b442a28b190c82 0x1cd4389875b161a 0xfa4219850108ce 0x190407a8b12962f) (w 0x15140ee8b19024a 0x106c20f85550ab6 0xb7a589c501162e 0x49a58bc12503b6)))))) (q (q (q (q (q (w 0x3ec34d8b1980ba 0x2b4430d8b1701ee 0x1cd4389875b161a 0x1d4428a4ad188ce) (w 0x3dc07d8b1d8d36 0x156c30d817d162e 0x102c20d841f0aaa 0xfa42198b1315a2)) (q (w 0x3d431c8b1095a3 0x9b4092880d1032 0x2b745878ad100c6 0x14c42808a470126) (w 0x26ac0934a47959a 0x1a0c4f949ab83aa 0xc6c37086e293e7 0x2b3452389aa95a3))) (q (q (w 0x291e2ed866a9357 0x3a566c61b0af5 0xb8256ec117022a 0x1ff2587c2330462) (w 0x119a588c7fb1622 0x153c30f49d993b2 0x2c4e01d857a8a9f 0x2c7e11a823113ad)) (q (w 0x296a590c5450aad 0x2c8e24684910726 0x2c4a592c43b0aed 0x1a743774b138072) (w 0x186c5828556964f 0x49458b8b0f03ba 0x2c5e20d839a961f 0x1552594c33505b5)))) (q (q (q (w 0x1a40f04b2b8a8a 0x102c2334b2d8376 0xd4c1be4b2f881a 0x1fe434788069663) (w 0x1084212855a9667 0x2cde1a2866a966b 0x2bbc13c85db0406 0x184c38486f30eea)) (q (w 0x155c37c840f0e4e 0x2b9c59a8af91642 0x2bec28584df0a56 0xbd43de46f38a56) (w 0x48c07a88591673 0x1bac324866d066a 0x2bcc320821303ba 0x2bfe10b8afe9677))) (q (q (w 0xaac3208b3905d5 0xc74060869a967b 0x2cfe13c86eb0dda 0xe6c06084f5027d) (w 0x1c1c36087130d36 0x47c59f8203068a 0x784034805d00aa 0x19b419a8b3d0342)) (q (w 0x156c30d86130c32 0x2cec59a8aff0aae 0x1b06579809302aa 0x1c4c36e8b2d162d) (w 0x2c243b7877709ea 0x2c6433484350bb6 0x2c842ab855b0c26 0x2bcc5828ae71606))))) (q (q (q (q (w 0x11ec5444b09883a 0x1b0457d8b089513 0x24c4d58b330de6 0x3ec07b869a8de7) (w 0x9e409286ed165b 0x2cee10981dd02fa 0x1bb459681dd0245 0x9e6109817d04f2)) (q (w 0x2cb616f81db0245 0x2cb408f82d903c1 0x155c30d86130cda 0x55413c8b3515fe) (w 0x10d42ed42799522 0x2c6434e86690ee2 0x155c58180f70c26 0x2c1459d8b0f1642))) (q (q (w 0x9e457d8aff9522 0x26ac04986f30a52 0x2a7c19a8a808de7 0x24c13c86c10ff2) (w 0x9e64d5852b0de6 0x196a360caff1611 0x2a0616786f38c5a 0x24c2948afb0d81)) (q (w 0x2be213cc2791356 0x55c57346c1884a 0xce43b78a46953f 0x2c8430988cf0dee) (w 0x1b0454f8b350aae 0x26ac04984df0a16 0x291e13c826304b2 0x2bfe58686e90ed9)))) (q (q (q (w 0x2bfc360833914e9 0x2c84309899e8d83 0x155a360c6c10aae 0x19a419c861315fe) (w 0x107436084350cde 0x26ac0498a47153e 0x9e613c826304b2 0xce4360c6490cd9)) (q (w 0x1a0c3438816948f 0x20643478850960b 0x10942aa4b05960a 0x2c3e57187bc9613) (w 0xf5c2c24b2d84f2 0x2cf634187ca9677 0x126a59fc5451625 0x2a7c5964b4188f6))) (q (q (w 0x2c5c27a86f6953f 0x1c4c3ad8b0d0ab6 0x2d0e59a84670e6a 0x10025a2cb210375) (w 0x209c427859707ae 0x193432e4b4790a2 0x13f42478385168e 0x16ac586876b0e96)) (q (w 0xe1459e8b469693 0x2d2659a8b490ab6 0x156c1c2888b168d 0x28c45a4865f0b56) (w 0x10342188a97017e 0x14c03481db1686 0x9b40908b03024e 0x24c54f8b1902ae))))))) (q (q (q (q (q (q (w 0x2cb40ab82791356 0xb6c0ed812684f3 0x155c30d86e7066e 0x1a9c351876d161a) (w 0x2c6459a826304b2 0x2b9c581812101ee 0x55c4d5809304f2 0x16ac32b4279965a)) (q (w 0x142c21a86689357 0x2b8623d8ae0953f 0x49a551c2ab1545 0xb40074ae782ae) (w 0x1efc57087c0965b 0x266a5a1c12700d2 0x9e43e3499b80aa 0x2d2654f834a84f3))) (q (q (w 0x87c0ef8b031689 0x1c2436f86d902ee 0xc545644b458e0e 0x1c6a5a5c36f06e2) (w 0x2c8457481bb0dba 0x77c59a8b031576 0xdc45a58177043e 0x5f402e81e495d3)) (q (w 0x13f620e84fc966b 0x1c0c39b874b165e 0x228a5a5c3330e02 0x2d2a5a6c47b0986) (w 0x8dc0f1806900c6 0xdbc18a82b90402 0x2ba615c8ae906e2 0x4825a7c1d905bd)))) (q (q (q (w 0x2d460bb81df05b2 0x2a7403480631696 0xdbc18a82b915d2 0x2d2437b4a9d86e2) (w 0x184c58181bb0daa 0x87c0ef8b210aae 0xc545a28ac902ee 0x2ba615c84f509ee)) (q (w 0x21340e680ed001d 0x1934580865b0d06 0x3d41c282f3168e 0x2e42398121091e) (w 0x1eec34b86410556 0x14c034805502e6 0x49c0ef89d70df6 0x8fc19f82370666))) (q (q (w 0xae408e8ae90402 0xc5419a835f03aa 0x2a7459a837106de 0xcca54ec09304f2) (w 0x266c003870116a2 0xc5459a8a9d156e 0x9e415c837106de 0x2ba63208aa2953b)) (q (w 0x2c14581c88b1031 0xe04127820e968b 0xa5432885bf016a 0x1e2c557865b0cbe) (w 0x18c35988071666 0x24c3de812700a6 0x19ba557ca9d04f2 0x2d1e285843514e6))))) (q (q (q (q (w 0x266c34e8b450e56 0x5340058142968b 0x1caa5a4ca0f033a 0x83a5a5c7cd153e) (w 0x19145a54b518506 0x2ae25a5c68f0cb6 0xb4c5a58851168e 0x2adc4cd869d1106)) (q (w 0x2c6455b8b451632 0x2d0c27b84f5155e 0x2a7613c8093153a 0x19b252bca571601) (w 0x1f341c08aaf866a 0x16fc322865116a2 0x1f2c347865f0cb6 0x14ac534888302a2))) (q (q (w 0x12da54ec093153a 0x18e45884ab98a02 0x1a6c28280f71012 0x2c4607a85010dee) (w 0x2c6409380551645 0x107c4ab4b438866 0x2d0c29849578836 0x2ae61dd8ab89687)) (q (w 0x2a745a14b4581ea 0x112401e893e9687 0xfcc238847312ae 0xe3403481e30916) (w 0x2d2e285866c968f 0x276658b841b13b1 0x77c2ad8237158d 0xcfc5644ac7862a)))) (q (q (q (w 0x1d3c39b8b2f0a2a 0x5dc19986fb0e02 0x276418a8433158e 0xdc41b7812700c6) (w 0x14c42198b350572 0x2a7413c80930f7a 0x2c4409045159576 0x1d3e21984670e6a)) (q (w 0xb6c07b8a731639 0x156c30d81d905be 0x1d3c205841f0aaa 0x10cc03189d900aa) (w 0x1ace35987bb166a 0x49a3a7c6490cd5 0x145455d85310d66 0x145654e82790126))) (q (q (w 0x1452359c5bf10ed 0x276653485159686 0x25c2539c48915a9 0x1f2c3df8785052a) (w 0x25c653981550f82 0x2cd44b88b471565 0x14540a8815513b2 0x9e404981d5153a)) (q (w 0x9e6341888a8127 0x145607a81a105e5 0x176a049c0930f8d 0x1c8439549718eee) (w 0x96413186e693b3 0x2a760788b0094e7 0x161a559c33f06dd 0x1f0a563c5e50392)))))) (q (q (q (q (q (w 0xd441be40938126 0xf6408b84ba95ab 0x291c4674b118c82 0x2d0e238848a963b) (w 0xb725a3c6510cb9 0xf742c74937926e 0x2d561c883f296a7 0x176a5abc0f1159d)) (q (w 0x10e42bd4b598eea 0x2a560d58545152a 0x2b96261847b15c9 0x125a5adc3d70809) (w 0x194432c4b5d81be 0x2d860bb855a96bf 0x2d8e28585050e4d 0x2d9628585050e55))) (q (q (w 0x19ba53ec47114f9 0xa345a84b678b96 0x12fc317858a851b 0x2da614a838296a3) (w 0x21f25b5c41b0aa9 0xf5c25b487d88f6 0x2b6e06f8ada96db 0xff249bc33d126d)) (q (w 0xff25b7c4050046 0x37c24c4b718772 0x295652a82ca96e7 0xffa5bac2510bed) (w 0x3d41704b778082 0x45c25b4b79896e 0x120c0074b7b87b2 0x2dfe04c814e96fb)))) (q (q (q (w 0xb3a5c0c5bd10ed 0xb3a5c1ca0f0c66 0xbdc4014b85855e 0x2c7c1b74b878fba) (w 0x2e2e21383b69713 0x1daa5c6c03d0795 0x7e23b5c39d0e32 0x6c416d4b8f80a6)) (q (w 0x6cc16f4b918676 0x1b8c3518a6f1727 0x10c42bb4b958dce 0xa7430f4b97886a) (w 0x2e6e13483709733 0x4125cec5210969 0x6da5cfc0070d76 0xcf41b54ba18206))) (q (q (w 0x68407a82e89747 0x2e9e03b800e974b 0x2ea604080e70279 0x195a5d5c69112d9) (w 0xe342484bad8d1a 0x286e31f8a1a975f 0xfca5d8c113026d 0x1141f34bb3871a)) (q (w 0x12e425d851b176b 0x28360218a0c976f 0x12e25dcc5ab0aa9 0x3d42554bbb8226) (w 0x2efe343899c977b 0x12ea5e0c68f12d1 0x4f2483c113120e 0x28e25e1c1370082))))) (q (q (q (q (w 0x3d442e4a398752 0x1a5c388839c978b 0x2f2621c83cc978f 0x15925e5c5c30cb9) (w 0x29825e6c5bb032e 0x3840074a6188da 0x15242b24bcf81aa 0x287e1288a1e97a3)) (q (w 0x12725e9c47b0975 0x174c3344a399472 0x3e407e86a697ab 0x1cac20789bb17af) (w 0x2f66112837c9377 0x12525edc6cd0e55 0x11ec24a4bdd870a 0x13341d3849497bf))) (q (q (w 0x28e62668a3897c3 0x281246dc4c111b5 0x3b450e4a0582e2 0x2f9608b8bd297c7) (w 0x2a0a5f3c955091d 0x13942464a8381da 0x3fc2564be989be 0x22fe18088be97d7)) (q (w 0x2fb624a802b092d 0x2cb25f7c07f1255 0x2fc616882cb055e 0x126a5f9c1570241) (w 0x133c4424bf197e2 0x2fd62638536910b 0x2fde07783a90939 0x16125fcc68d0a79)))) (q (q (q (w 0x18dc2f683d387a6 0x18dc2f0867897f7 0x2bae18c8aea97fb 0x2cea5ffc51b0a71) (w 0x18f425d4c018c7a 0x3016114819a9807 0x228a603c2911249 0xc0416848a38c7a)) (q (w 0x158424d4c098322 0x12661d384989817 0x16f45b8cb6f16e1 0x21da606c611098e) (w 0x7409a4c0f8b86 0x12ea608c0e1029e 0x1492609c4b9087a 0x305625c84bb087a))) (q (q (w 0x12e260bc26d06dd 0x12da60cc4b5009e 0x16dc2b243df87be 0x307628085369837) (w 0x307e2db85bd076d 0x19f633c8b750cf9 0x2dd623d84c31155 0x125a610c1a105c1)) (q (w 0x11ec2628c2381ca 0x25b6181896c984b 0x309e16581f1059d 0x14ee348816f0a75) (w 0x1842614c3a307fd 0xe9c24e4c2b8522 0xabc24180d2985b 0x105a617c10d01ae))))))))) (q (q (q (q (q (q (q (q (w 0x125a457c4bd115e 0x16dc5af4c3188fe 0xf7e08883de96bf 0x30a44574c338a36) (w 0x22be03b811107b2 0x159a614c47f0931 0x145c4844c358a92 0x30de02981349213)) (q (w 0x3a61cc33d06d1 0x18ac32b4c3b9832 0xf5c2c64c3d892a 0xcf416e4c3f8c7a) (w 0x3062621c29f1883 0x120c4514c458902 0x18262f58608988f 0x4d2624c07707fd))) (q (q (w 0xf9c25a4c4b80ee 0x2f7e1d38bde989b 0x2922627c4810971 0x18bc2b14c5182b2) (w 0x1a2e326868a98a7 0x30162b38c050ac5 0x3646144c558c5e 0x315e03b813a9853)) (q (w 0x58c09b4c59821e 0x31760ac837098b7 0xbca62fc68d1191 0xbf45e04c618c82) (w 0x16dc341865698c7 0x7141774c658c9a 0x10c022890698cf 0x104c2924c698c82)))) (q (q (q (w 0x31ae31882ee8827 0x14e24d7c641135d 0x2f6443b4c6d8a02 0x2f6615582cc90ef) (w 0x31be0c880d70599 0x134c638c08b0275 0x31d618f836898e7 0xb2a63bc6d70375)) (q (w 0x6445ec4c7985ee 0x109c1dc4c7b85ee 0xb7a63ec3fd16de 0xf8c5be4c7f90e2) (w 0x2df631e84b70972 0xb22640c2470bf1 0x22e2641c191055a 0x18fc17548b984f6))) (q (q (w 0x321e31b8584990b 0x25625a6c63d1699 0xb40cd49598c7e 0x15ec11d81b48337) (w 0x15243bc4c898aee 0x323638083309917 0x1e72647c1590f09 0x1a3c32f4c9182ae)) (q (w 0x2d1e5a3820e9927 0x1aa623f80df0d51 0x242264ac17b0b69 0x18ac32e49098902) (w 0x3fc43882dc992f 0x31c16282b69933 0x1d8e3b182be858b 0x2e7631c84811739))))) (q (q (q (q (w 0xa7c1518019173d 0x12da64dc2bf0586 0x15a264ec1130992 0x165464545c58b8a) (w 0xb7c01e84ac9917 0x10c41e64c9f8206 0xcf428489169943 0x3296393864a9947)) (q (w 0x51e05a81470161 0x2342525c0f31495 0x130c43e48d1822e 0x230e46188dc90fb) (w 0x329e0e180cb0235 0x1dc24f2c1c913c9 0x229c2554ca98e42 0x119c39c87749957))) (q (q (w 0x10743348a9f0bb6 0x32b628481570a62 0xb32657cc690275 0x65c4cb4cb18c66) (w 0x11ec26184989967 0x2cee2a48b3a996b 0xf9265bc4270769 0x4ca65cc587087e)) (q (w 0x1de265dc10f00ea 0xac41754cb99972 0x32fe2698540997b 0x3306215822b0b91) (w 0x4dc099808b09a9 0xe7438b87009987 0x22c09a4cc58662 0x3326323861e998f)))) (q (q (q (w 0x251a665c4cd0a81 0x333654f84310c2a 0x2efa4f2c63f13c9 0x311a5dfc63b06a6) (w 0x16f43084c47821a 0x228e26588a2999f 0x303a29fc16d0a7d 0x130c5ef4c0f8d0e)) (q (w 0x30a62688c2897bf 0x23b2623c4cb188d 0xbdc5264cd18d1e 0x334e2638bfe949b) (w 0x23425f2c64117c9 0xc1463748d18c82 0x32ee17f8cba98df 0x241a3b0c4cd0ec1))) (q (q (w 0x132c45749078c82 0x28163488a04915f 0x303264ac2191929 0x188c2c64c0d8d1a) (w 0xabc63745898b12 0x2d7623f8b5c8b1b 0x22924abc41d12ad 0x6245524c6f82f6)) (q (w 0x13d427b840e99ab 0x33662a2895299af 0x197c540862b1815 0x336e0788c0b8cb6) (w 0x7ac30785eb082d 0x109c0ce85c903e2 0x126c165820f005a 0x18b4328864f0452)))))) (q (q (q (q (q (w 0x196c540865f0c56 0x19c3d3402d81e2 0x33040a7406793aa 0xb020f8c65f03d7) (w 0x1540f049d58306 0x1a1449e4cdd835a 0x337e0d582de927b 0x197a670c64f0cb5)) (q (w 0x3e42564ce3884e 0xb6a672c3c108ee 0x15e2673c315062e 0x8d4119898b9316) (w 0x33ae03a800e99d3 0x1514676c3c10aed 0x33c607f812299df 0x33ce326863b0c69))) (q (q (w 0x123267ac5bf0cbd 0x3e42554cf78c32 0x3e41e3893e99f3 0x144a67dc85d0952) (w 0x155267ec6f70ea2 0x120425f4cff8b5a 0xa9c16f4d018c72 0x8ec2ef4d038202)) (q (w 0x341e1828cc29a0b 0x4da684c213030d 0xb2a685c10d01ae 0x14243e64d0d81d6) (w 0x109c32e4d0f8f86 0x18dc4e5858e9a23 0x118c22f88249397 0x2f5630a8bd49a27)))) (q (q (q (w 0x1cb268ac4c10929 0xaac63c472d89ca 0x345e0a98b9a98f3 0xb7416d8039020d) (w 0x10402284b69a33 0x108c2d788ce9a37 0x273a68ec5590aae 0x19a24e7c63d07ae)) (q (w 0x19aa68fc6470a1a 0x1c941e6486f90de 0xe561ca848e9a43 0x348e286850f119d) (w 0x14c2692c2a1057d 0x3740074d27883a 0x174c2eb884c9a53 0x1a8c36d81b69a57))) (q (q (w 0x1be637c87489a5b 0x164c59d4d2f89fa 0x2bd413488ce9677 0x16542c342699a4e) (w 0x200a698c549038a 0x108c2d94d3382f6 0x5ec2a28cd90aae 0x18b40de82ee9a6b)) (q (w 0x34de32e8b470c42 0xa401281430299 0x1a5c355414d8016 0x4ea69cc06d0d57) (w 0x6d269dc15f010a 0x19ba69ec6e30dae 0x138c6524d3f8a1e 0x19ba652c61f1646))))) (q (q (q (q (w 0xcdc5394d418a12 0xe026a1c36b06e2 0x186c2bc4d4582ca 0x12e26a3c1ab05be) (w 0x35262418641022a 0x3a6a5c17b0581 0x840fb4d4d8106 0x8ac0a74d4f83fa)) (q (w 0x354617c8a208457 0x346e0888d1b0269 0xe024d7c113135d 0xe342474d53844a) (w 0x143c1de84a89aab 0x35660c082bc9aaf 0x249a6adc2f71305 0x140c39549278996))) (q (q (w 0x8d42ed4d5d8a0e 0x1dfc0de895e9abf 0xbe450e495f85d2 0xd5c3404a1d81ce) (w 0x358e1c3893e9ac3 0x1272633c63f18cd 0x35961d480e909a2 0xb726b3c2f71495)) (q (w 0x34c26b4c29f01fe 0x5ec0f24d6b8c7e 0x161c02885849adb 0x35c60348cf09adf) (w 0x35ce39587210799 0xbba6bac1ab13f9 0x6ac16d4d778226 0x35ee0d581e29af3)))) (q (q (q (w 0x4f26bcc29f1af1 0x16226bec13b0186 0x1a9c6904d7f8776 0xbcc1dd86989a43) (w 0x360631f858f0d33 0x360e16f861d17d5 0x66c2b14d8581fe 0x1cbc30f419b8aca)) (q (w 0x362608084aa9b0f 0x2ec2026c04d13d1 0x44c09d49e985fa 0xac062800e9763) (w 0x142407f8936818b 0x363606a800e9b17 0x363e0af8bcf0269 0x343615582f91a19))) (q (q (w 0x2faa6c8c99905b5 0x3452197c0ff065e 0x11ec5f64d1588f6 0x35661968d589b27) (w 0x282424d4d959a7a 0x365e25382e09413 0x366610c821f0aad 0x366e195832d0dd1)) (q (w 0x21c2024d9d99ae 0xa841518a649b3f 0x6ac56689289b43 0x367e2658d9e959b) (w 0x1aa45bc69b116d 0x40c4ff46ab8d56 0x55c1b749ff8792 0x24ee0d5893a9b47))))))) (q (q (q (q (q (q (w 0xb226d2c11305d1 0x14046c84da78c4e 0x36ae03481e49b53 0xcf45668d971b21) (w 0x128430f4d978356 0xf9e02883e68943 0x2c826d6c5d1119d 0xe5c67d4daf82f6)) (q (w 0x36ce35186da9b63 0x36d62d785ad119d 0x1b8a6dbc46d0919 0x1a9c23c4db994de) (w 0x36f615282da9b77 0x36fe28585d70cd1 0x3706353871b073d 0x7926e1c2a3152d))) (q (q (w 0x11a26e2c17704c6 0x3e40914afd95fa 0x5f41cb85589b8f 0x6b41e48a309b93) (w 0x17c02b8b269b97 0xce43a74b2784ee 0x10c45ea84a89b9b 0x374603481229b9f)) (q (w 0x11926e9c2a70c3d 0x6a434e4dd580c6 0x9bc1b44dd78dc6 0x376e07f885c9bb3) (w 0xda26eec41f0b69 0x1ab43714ddf84d6 0xdc01a8d829bc3 0xc7409f4d8381fe)))) (q (q (q (w 0x1b7c36a40c18182 0xce4373413f836e 0x27ac436431d867e 0x10e42074de38b9a) (w 0x379e348865e9bcb 0x341a4d4c0ef1351 0x184c2bc4de981c6 0x37b62e689c11bd7)) (q (w 0x217407180f51a0d 0x27fe0d989fe9bdf 0x37c611b823f0af1 0xaf2074c0e90271) (w 0xa7c1b4894f03ae 0xe343ab89529be7 0x132c638495382f6 0x305e0ac8c1698e3))) (q (q (w 0x7e2663c4cb198d 0x1c7c6504df5833e 0x3e407e8df78d36 0x37e6237885d0952) (w 0x37ee02a80fd0245 0xf3401b803d03c5 0x1c7c5eb84ad1bfb 0x2fa421986f7081e)) (q (w 0x29260a98a489bff 0x123c2108dff1bf1 0x2b026fcc46f091a 0x191c68f861f0baa) (w 0x1a6c37b86dd017a 0xec6fe871f0e4a 0x792560c4a91b9e 0xf242564dfd8032))))) (q (q (q (q (w 0x2d0a6ffcbd70d4e 0xc7469f4e0189be 0x380e1ce867f0e32 0x1b9418d831706d1) (w 0x381e346865a9c0b 0x2c261c98b090915 0x275c51884390bb9 0x1ddc5868b2103ae)) (q (w 0x291a2eecb1f0eda 0x1b9c704c40f0a1a 0x2c840eb89d70bae 0x1a8c3b685dd161a) (w 0x372c12c82631bfe 0x382e271861e961b 0x1a8c3a68e0509f6 0x1be427d4e0d9bfe))) (q (q (w 0x12b45f484370df3 0xae470680f910ba 0x123c1cb848d0842 0x38366e5854508de) (w 0x103c67d83c71649 0x2782592c46f1bfe 0x37fe4eb81df02ee 0x2c82707c15300d9)) (q (w 0x7745f4843715f2 0x3e46e3885d095a 0xe5c2468421161a 0x1f22586c46f091e) (w 0x2c343e44e0d9c1a 0x13ea706ce0d04de 0x12a45eb8be90e9a 0x12342478421095a)))) (q (q (q (w 0x103427d4e1188de 0xe5c1c68df89c27 0x38562b6846f091e 0x385e27d840d0799) (w 0x3f45eb87250e9a 0xeec20080530246 0x123421083851c22 0x11bc2478397071a)) (q (w 0x9bc3e585970ada 0x123a706ce0d1c2a 0x2c1e706846f160e 0xd2c30985451959) (w 0xc5419982011b32 0x32b60ab8da306e2 0x2c346ae8ca10951 0x12341c68421195a))) (q (q (w 0x1c9434e812700c6 0x1c0c34d870717ae 0x48407e80f90d46 0x11bc247839702ae) (w 0x37e442a8cd6961b 0x4845eb8b0d04de 0xe5c1c6848d02ae 0xae4583846f091e)) (q (w 0x9bc3e54b078f6e 0x10c427a872a961b 0x11bc2548d270a62 0x32b44ab8d5c995b) (w 0x37e60ab80fd0d3a 0x35cc0d58d03127d 0x10841c683971b06 0x12342478cf117d2)))))) (q (q (q (q (q (w 0x21742378beb086e 0x2c1c3db8d0381fe 0x1a443368818960f 0x383459c8a6a9c1b) (w 0x1f142a687bb111e 0x138c30f86e50636 0x2c1c15c848d09ea 0x11bc2a2885d01f2)) (q (w 0x372458486a3164a 0x3f407c846f0a8a 0x18fc5514b3990ba 0x3836441884f1012) (w 0xe346fbc3971bed 0x217407c80fd091e 0x2ce623784a91672 0x7840f282310375))) (q (q (w 0x103c363815c9c23 0x48403184370a56 0x2c9407c8dc7095a 0x2ce4583848d17d2) (w 0x15145848dc91b96 0x2f5c66b4b2588de 0x14ac28381211b8f 0x48a70ac46f091a)) (q (w 0x2f5c3538e1980aa 0x12b400283cc9c37 0x1bdc5eb8e1b0e3e 0x3d47064005881e) (w 0x10dc28784ad158a 0xe5c3de800508de 0x123c5f48421071a 0x2ce4592846f091a)))) (q (q (q (w 0x163db8d03160e 0x302583c69114d5 0x1b0c3538abd054e 0x10841cb8d83081e) (w 0x12342478cf117d2 0x21742378beb086e 0x2a4c33740c181fe 0x1b92361ccd70cd2)) (q (w 0x384430f81870406 0x26ec36a86cf09c6 0x1a8c3988069077a 0x3fc5eb8bc70d36) (w 0x108425480fd01f2 0x2c9632286688407 0x317c4284b398cba 0x1f12681c84b108a))) (q (q (w 0x340e6818e0d911e 0x15d413783650cde 0x2c640f081e502ae 0xf045e380150032) (w 0x1d143918e169c3b 0x38440ab86d50db6 0xe3c00a80191632 0x12a415c8e1d0406)) (q (w 0x3f407c80ff08de 0x123424787bd0842 0x6ea70bc85d08de 0x34240c381e30402) (w 0x1470b4e1d9c22 0xe0c34887c49c2f 0x19144e04e1f85ea 0x20042db8a03100e))))) (q (q (q (q (w 0x2ce43618e1f1006 0x95c44187cd06be 0x7940a881a70aea 0x5400c8b1903c2) (w 0x3fc1e083c7178e 0x12a442e80fd01f2 0x11bc246848f0842 0x1b6c3918ca08d87)) (q (w 0x5470fc0191c22 0xae43618203071e 0x12a442e80fd01fe 0x1b0e237848d091e) (w 0x3e410183c1178d 0x80e21084a901fa 0x1b0e00286c31c2d 0x2f5c70bc433081d))) (q (q (w 0x388e28786f49c43 0x1d0c3de826f1a06 0x640f2852b09f6 0x10847108b19002a) (w 0x1234002848f17d2 0x1d0a681c6c308de 0x220c27d87cd1c46 0x388458c8d030a56)) (q (w 0x123c21086c317d2 0x19fa681c46f091a 0x48c21b806900ba 0x2fa42108d03095a) (w 0x14237848d091e 0x5a43e240058d86 0x340e325861e8d87 0x1a8c36a86cf1c39)))) (q (q (q (w 0x220c4044e238d36 0x78468481e29c4b 0x389e56788029a13 0x2f1a714c21903c9) (w 0x19fa715c01507da 0x48c21b801507da 0x540934e2d895a 0x123470a852b1c5f)) (q (w 0x1eda70ac46f091e 0x2fa47164005800a 0x1234247842110ba 0x15d41704e2d88de) (w 0x36641984e3190de 0x5ec16182a11c67 0x15d44ae4e358fce 0xb0c1968d349c6f))) (q (q (w 0x29944c84d3582f6 0xb0c1508d35065a 0x187c71a87b902f6 0x10342718d210a8a) (w 0xe34351870309f6 0x1234247842101fa 0x12a470d876d0e9a 0x34d642e80f908de)) (q (w 0x29cc4de823706d1 0xa8415d86e70f7a 0x1d3427d84e30c3e 0x5d4351873f1c36) (w 0x1b545e383c11c22 0x3f407c8e2b0d36 0x80c07f84210952 0x11bc42e848f091a)))))))) (q (q (q (q (q (q (q (w 0x2b0c19842039a6a 0x19ba69ac2151587 0xb0c3dc4e358aea 0x2c640f287bd06ce) (w 0x123c10180150032 0xcc2101c00508de 0xb04161821f0542 0xd7c3dc875d02f6)) (q (w 0x3f407c86a30e06 0xfac5e34e3990ba 0x12a407c8e391c77 0x123c210885d01fa) (w 0xd1271cc46f091a 0xa8469a4e3d847e 0xd7c3dc82c10586 0x38fe1e388ce9a6b))) (q (q (w 0x7840f282311a69 0x38e402e848f0032 0x80e002846f0406 0x123c2108be91c41) (w 0x34d6716846f091a 0xb041518e1b1c2d 0x10845f487b902f6 0x34d4237848d091e)) (q (w 0x1b9269ac203000a 0x143dc46e58d46 0x1b542bb8e109c2f 0x8c446786df0876) (w 0xa8410a81e103ca 0x385c16082c30c36 0x108400c84a703ca 0x123c5f48cf10246)))) (q (q (q (w 0x34d4000805d091a 0x335a101c46f0406 0xe5c5eb8d358862 0x123424784a910ba) (w 0xef42074e1788de 0x3f407c8bd7178e 0x8541188ac29c37 0xb0c0f081e50542)) (q (w 0x386c00c8e218582 0x385c715812702ae 0x123424784f509ee 0x12a407c80fd0f72) (w 0x80c70a846f10ba 0x6041614005800a 0x138c6f24181865a 0x1a8c18e866d0cde))) (q (q (w 0xe5c0c08bd70407 0x379607e80f90842 0x1884472897505e5 0x25d6348865b0702) (w 0x383a002c0050f6d 0x12b40918121006e 0x3a707c6b117ae 0x53c03b8a0f170a)) (q (w 0x58c0718c11026a 0x22b6408880b115a 0x1dd45398ac10bb5 0x187c2a283cd0e46) (w 0x22c419f8b9f017a 0xec523866d1a3e 0x1f9a5c2c40d0952 0x138c3ce8b85115a))))) (q (q (q (q (w 0x217407a800508de 0xe341cb854d0842 0x1ecc3228e06970b 0x10e41e38ac10cd2) (w 0x1a5c37a8a730202 0x108427d87430e96 0x12343d684a90076 0x123c1c6839710ba)) (q (w 0x381e3d28a4708de 0xaac176863f0f91 0x1a3465f4e1585f2 0x2b061378ac09c2f) (w 0xcd419e8e150f75 0x1be421c83c71a7e 0x12a421080f50f7a 0x381c3dc885d08de))) (q (q (w 0x123c2468005170a 0x223c3da4b8588de 0x9bc2ee4e078f5a 0x2f435186a71c0a) (w 0xda22eec5450c3e 0x80411b8e058666 0x9b40ef81bb040a 0x1ac42a88e1100d6)) (q (w 0x1c9430f86fd0dba 0x34841e680bd0e3e 0x12a42eec03b0bba 0x5dc70246fd8842) (w 0xb541528a7303be 0x1c0c2a281ab0c3e 0x1bf408086a31a42 0x12a401d80f5115a)))) (q (q (q (w 0x150216ace070a9a 0x134c34286fd82c6 0xb543f789790fee 0x11bc20684e31c0e) (w 0xe5c2a6885d000a 0x143ce42d5871a 0x381621086f8915b 0x11bc703c48f091a)) (q (w 0x386e2cb83fc9c2b 0x385271cc88f0f99 0x123424782d50862 0xb5623784a9170a) (w 0x2e160e680d7001d 0x2e1265fc163197d 0x2b3c31f82ef14aa 0x29625c2c3030556))) (q (q (w 0x38561818a5981c6 0xd7c18188fb14b1 0x1416a879d0f72 0x15bc30f42d58a9a) (w 0x10342718d1f079a 0x1d1c52cc4fb11f7 0x2f438887150e3a 0xec2108bc7073a)) (q (w 0x1b5c70e4e418952 0x390e37a872b0d92 0x39162db859d0c21 0x1b7435381011c39) (w 0xfb41e0840f0da2 0xbe448f4e47877a 0xb5c6844e4981c6 0x1b7470e4e4b8c3e)))))) (q (q (q (q (q (w 0x39362a387310d92 0x2f41f683c10c3e 0xec4588b9f1c82 0x391c7204e4f8952) (w 0xec2108e4f09c6 0x11bc42e87bd0952 0x18fc71a88149c83 0xaac17482ef066a)) (q (w 0x162271ac1a105f2 0x6ac40a859316ce 0x202c71a87f905b2 0xeec07a87e71026) (w 0x2d9e0d0846f0952 0x1b840dd88fb1c7d 0x1b8636f86d50dc6 0xcf46cb8bc90cdd))) (q (q (w 0x98c53987230dc2 0x7841188b67148e 0xe3c00a801903ca 0xec2108e410006) (w 0x1b8642e846f0952 0x390a5b3ce390f89 0x2f4726861f09c6 0x138c7254bc99c46)) (q (w 0x412711c7310d9e 0x38fe36d8e358d4a 0xf3430f87230e7d 0x2d9a720c40d09c6) (w 0x39243fc46e18dc2 0x2f1c00c81e09c87 0x391e71583c10356 0x392e1c783bd127d)))) (q (q (q (w 0x11bc24686e1091d 0x1b8600282d50f3a 0x187c36885731a11 0xe7405e84e30e36) (w 0xec2108bc70cfe 0x393634883829a13 0x2322727c30302de 0x20fc4218e518d1e)) (q (w 0x9c42324e4f9c9e 0x385c3fa427183ca 0x393c3f787e911ee 0x347c37a873304e2) (w 0x7940f082570aea 0x21742108d090032 0x12a41e383c106be 0x15bc68f427188de))) (q (q (w 0x19fc05e84e30c3e 0xf1c13880151c56 0x12a401d84210782 0x3872138c85d08de) (w 0x1c4438d86d30da2 0x2f2247bce1f073a 0x11bc47b838f077a 0x210247bc03b0842)) (q (w 0x1ee45018801170a 0x1c442a3861f0c8a 0xfb4715839d017a 0x3d413888f7002a) (w 0x11bc254803b0842 0x10e469f427190ba 0xb6416b8e411ae6 0x38ac5e3801903c2))))) (q (q (q (q (w 0x108401d81011c8e 0x1a9c3518e2285af 0x38ac237838f1c96 0x108401d81011c8e) (w 0x12a413882d70a8f 0x2112138c85d08de 0x1b8413888831c72 0x123424780050f3a)) (q (w 0x80a138c2d508de 0x181c1fe42038d4e 0x149c32e865b0d2a 0x29cc2ba8dfe85ab) (w 0x19a421c87271ae6 0x198452382d50c8a 0x1e943d384f50776 0x35cc2b685a485af))) (q (q (w 0x1ed413c843107fa 0x122426b87a705ae 0xec1dd8005093e 0x149c42e846f0952) (w 0x233a16bc54d09ea 0x181e52382590862 0x1b861e381a7119d 0xcfc47bcc770dc5)) (q (w 0x1b846b984391a7e 0x291c6e2860703c6 0x5dc0f04b859c86 0xd0c1a082d90dce) (w 0x1a8c66b84391a7e 0xec5c281010d4e 0x13d442e846f0952 0x181e1318606970b)))) (q (q (q (w 0x1ac46cc8c5d00d5 0xf1c6ff8cd70dc2 0x35ca358c4f50a8a 0x1ac63588c5d8862) (w 0xec7218a470c0e 0x13d442e846f0952 0x1a9c69a4b85970a 0xec5c28c778202)) (q (w 0x2e1642e846f0952 0x162c19a863105e5 0x10e431f85971a7e 0x35cc3f987e50fea) (w 0x68437081011582 0x3d46e281e30406 0x12a401d83bb0842 0x291c30386b1148e))) (q (q (w 0x10845c287e712f2 0x217423784a90076 0xe341cb854d09ea 0x1ac672488088c0f) (w 0x193435886830cb5 0x1ac613786b10f96 0x1774325831918e9 0x390c35884310e4e)) (q (w 0x192e18c861e8bbb 0xec2108c770bb9 0x13d442e846f0952 0x1ee4303838d072e) (w 0xe14002838d05ae 0xc08242d78842 0x177666b867f0d7e 0x191433488b10872))))))) (q (q (q (q (q (q (w 0x10841c287a705aa 0x1e9427a803b0776 0x151c5e446078cc2 0x214c1c783bd07da) (w 0x151e01d842108de 0x177627a84210bb9 0x1772358c0151bf9 0x3172560c03b0862)) (q (w 0x2b045c2c1011c8e 0x108400282d70a8e 0x217423784a90076 0x58470a42d789ea) (w 0x15343ce8bc98f72 0x19fa63ac2d7000a 0x34262548c778862 0x35ca6fec16106f5))) (q (q (w 0xcd433784390aea 0x7940f082571bfa 0xc0c68480150032 0x1ee4254803b0f3a) (w 0x389415583249a13 0x12a401d8421170a 0xc9627a885d08de 0x1e7419288830fed)) (q (w 0xb5c63a85471a12 0x11bc254885d000a 0x123c13884f50842 0x243a138c46f091a) (w 0x162a16bcded1452 0x2abc1764325839a 0xbb22a3c6210c8a 0x38d45394a29938e)))) (q (q (q (w 0x31d6342865a970b 0x1e12684c64d1002 0x1b547084dfd82da 0x385601d8b9e9bff) (w 0x387642e846f0952 0xb0a12dc25b0dc5 0x266270fc175065a 0xb0416181e506c2)) (q (w 0x108410180150032 0xb0a101c48f1c3e 0x103a711c175042a 0x19bc33684390c8e) (w 0x173468f867e9c4b 0x389271ac3c1078e 0x390e12c83610dd2 0x19bc32384390df1))) (q (q (w 0x6ec0f14e478cda 0x1b5c1ce83ed0782 0xcfc18e86e30e32 0x1ef45238e431c8e) (w 0xb0415f817b02ea 0x12a401d8e1d0546 0x1234247842110ba 0xd044824e4388de)) (q (w 0x5d45e388671c96 0xa7c08088a502f6 0x108442e84a90076 0x2416237848d091e) (w 0x27047084e439c86 0x317c37188170dae 0x185c15082150462 0x7940f088111026))))) (q (q (q (q (w 0x80c45282c10586 0xc0bc8397002a 0xec246848f1c86 0x9c442e846f0952) (w 0x87c2d94e43800a 0x393e0bd875d0586 0x241645281791209 0x200c42482fd12d1)) (q (w 0x18b417e8a2892d3 0x170c32d88070c42 0x197c0b7896918be 0xc5437149698d22) (w 0x187c4da866d0e5e 0x25a471a865b0c8a 0xb0415f817b02ea 0x217407a8e1d0546))) (q (q (w 0x123c21086910952 0x6ea4dac46f091a 0x1b7c4b486d51382 0x185c15082150462) (w 0xb0416181e503c2 0x26d40bc8397002a 0x2174254803b01ea 0x25a6482846f091e)) (q (w 0x38424dac5d50cdd 0x1b0271ac3ed0782 0x5d443346c18682 0x25a44564867853e) (w 0x25a61388e43000a 0xe5c16082a31c39 0x390e237848f02f6 0x1f12433c17b10cd)))) (q (q (q (w 0x388c561496992d2 0x547104e238462 0x3886237848f02f2 0x394e3d08acf0f45) (w 0x395642a88530cfd 0x395e32483150cd9 0x78c18e823b0cdd 0x1c141f68af30662)) (q (w 0x335c6b98727119e 0xfb672b84f709ea 0x10e41de8e031989 0xafc72a8e5707da) (w 0x5e40ba8e1d0546 0x123c42e84a90076 0x123472184f709ea 0x388470e43ed88de))) (q (q (w 0xfb416082a30406 0x11bc254803b091a 0x14138890510ba 0x223c421420392d2) (w 0x5e45cf43ed90a2 0x2e140f249058076 0xb041508e15002a 0x38ea482c03b120a)) (q (w 0x25a6210817902f6 0x1b5471a8e33178d 0x108434e869b0dfe 0x12a401d848d091e) (w 0x186c161885d08de 0x79237fc2c10542 0x1bfc00a81e11c46 0x25a416082c30542)))))) (q (q (q (q (q (w 0xec246848f120a 0x1bfe42e846f0952 0x39042b7860107d9 0x15a42d585b707d6) (w 0x187c2a183850f8e 0x5ec0b9846f09c6 0xef41ce43ed84b2 0x1d0c3a486f50e2e)) (q (w 0xe7238bc42109f6 0x1b8c39787150782 0x1c5c27183ed0c3e 0x5ec210846f0656) (w 0x1c9c39f43ed82ea 0x1d261de83c10e5f 0xef43a487271a05 0xafc1f68b0e877b))) (q (q (w 0x1bfc00182a30582 0x12a401d848d091e 0x14138885d08de 0x18ec17943ed8406) (w 0x99c12e86e28dff 0x96e132825a920b 0x9962db859d0ad5 0x96c11886ab03c1)) (q (w 0x384a12dc69d0dc6 0x96c0ef49698812 0x16c4110425b94ca 0x392c39f8e0a8443) (w 0x1234247817b0842 0xf04237829f114a 0x123c2108bc68b63 0xc643a0473f891a)))) (q (q (q (w 0x5e4452474189c6 0x31bc2d8873e970b 0x4045c286a308de 0xc0c3dc45b18206) (w 0xb6c18f861e978f 0x12a42d88270998b 0xfb623783ed10ba 0xafa245c3eb0915)) (q (w 0x392c15183bd0c96 0x13dc247846f0e92 0x122c1dec46f09ea 0x11bc42e84a90076) (w 0x11bc56084a88917 0x12a442e85b110ba 0x11bc247848b08de 0x80c1f6846f091a))) (q (q (w 0x2022101c271000a 0x32821f6c7f7159e 0x1a9c12d848b8e4a 0xe3410f82a30542) (w 0x1d7416082c3072e 0x12a401d817b091e 0x80c002846f10ba 0x96e18182d08407)) (q (w 0x392a101c20304e1 0x105a138c3870786 0x1a3c40843038c9e 0x14a437c45b18d1a) (w 0x12342478be90842 0x107437c47498866 0xda2560c43309be 0x11bc3a44d03865a))))) (q (q (q (q (w 0x2b62101c2030e93 0x187a56cc63b06a6 0x2112701c1df0576 0x384e3de86870d22) (w 0x385668786870f79 0xf0e1e1805907e5 0x1f2a70ec1ab0af9 0x1c643674e218d1a)) (q (w 0x158a711c39d0d9f 0x1a344034e338c52 0x16442b14e359002 0x20640b7896c9c77) (w 0x1fdc70987b5108a 0x38ee2a48e3a92db 0x3312101c1d50405 0x14a42464cc5854a))) (q (q (w 0x86455f4e4188de 0x390e444879c957f 0xdc26c3cd870dc5 0xcec373415b82b6) (w 0x396672487ba9cab 0x1974215822b0b91 0x396e0a782790457 0x396a115c22b029d)) (q (w 0x5a445f4e5b8c9a 0x397610187b6917f 0xd3a64fc29f193d 0x397e1bf8383050a) (w 0x17a631d83570bd1 0x397a730c3010f71 0xc1c0b08e5f8d0e 0x399613d88e49cc7)))) (q (q (q (w 0xd3445c4e4d9c9a 0xd6a733c38306fe 0xbaa1adc627055a 0x83c1588329194e) (w 0x3222653c63b12be 0x168c2004e699626 0xbe417b88ac9cd7 0x39be2ca8c349cdb)) (q (w 0x39c6195832d0dcd 0x39ce2cf85b70ad5 0x172273ac5c1082d 0x53c32e80970132) (w 0x39e60af87849cef 0xcb44674e7b88c6 0x39fe44187bc9cfb 0x9e43c284630f95))) (q (q (w 0x70c1754e8182be 0x356c0c48357001e 0x18ec155895b12c2 0x341e68387da92b7) (w 0x1f12737c1911cdd 0x134c09c4e419c82 0x223c7204e838116 0x237e08788de9c83)) (q (w 0x3a1613f8289041d 0x30606080ff1c59 0xa8c15f832b1949 0x123c1cb85450d3a) (w 0x38b672f87f8994b 0x1f326adc1911ab5 0x5a47334e419c82 0x64473b4e8785f6)))))))))) (q (q (q (q (w 0x39de16582d10c5a 0x3a2673683010ff1 0x22b4441895b0ff1 0x3a2c44187e69d17) (w 0x1f9417d87e69d17 0x22b47458e899d12 0x256e4ad87a29d17 0x11bc5eb8e2f091d)) (q (w 0x1e8c736895a9c5f 0x34d24adc8ad0f42 0x256c0ab8d359c5e 0x21e4745885d0952) (w 0xdea4adce4108de 0x329a745c95f050a 0xd4c1be827b050a 0x1e943268687194f))) (q (q (w 0x33ec2454e8d8f46 0x544093801517ae 0x11bc25480fd1c96 0x2b147454e4b81f2) (w 0x123c7258e2d0f7a 0x127c746885d01ea 0x13dc27a88ad08de 0x2052716ce4110f2)) (q (w 0x22642cd839719f6 0x1e3244cc80b08de 0x14c044812702aa 0x202c725c8990806) (w 0xe1413883bb1106 0x3f407c848f0952 0x13dc716889f10ba 0x80c237887909ea)))) (q (q (w 0x127c26b88ad1c82 0x226a716c5270912 0x1e9c6b983fd194a 0x10c4470838507d6) (w 0x122424f84d7195a 0x11bc25483bb0a4e 0xef244dc4f709ea 0x324444d43bd871a)) (w 0x12a401d88ad10f2 0x256c716885d08de 0x89b9c82 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,92364815900697),(3,220453289377796),(15,101167217582213),(22,140752790921397),(36,13825794191),(38,7969822193993922060423),(51,900803498021822473),(73,8412530502476195242009),(86,7047444454062500708488),(96,47834460512281),(98,108312298430598),(103,100067639189659),(116,65289853400911829846261893),(159,30829748429675369062522886),(163,792715457765425288),(166,119859251028101),(173,87046201079882417162092560),(192,55529699713069),(205,71335183677961894102401192),(245,1080994217998942356),(248,1153053461304311956),(257,5839167529),(259,175375997321260),(272,7383074424523957625205679032926220),(277,1126031863540088980),(284,30239925592079),(286,972894631259349140),(301,869294244891926676),(306,1085493417768157348),(308,152462619176798679263589277488309508358176),(312,27204041057644087159070738),(316,2089201),(325,106115355779217),(326,132504104681649),(333,8855301951524280041616),(340,14351828127814722674706),(346,1108009767241474195),(354,837771247731761301),(362,628949105790597866204608069729),(363,55617339886213690410459230),(371,105014636109975),(372,855785096552431766),(376,1148540514956067020),(385,16846012620),(398,1819524072808636460),(402,74357498236005667501957255),(403,1108009767241474203),(407,391851654649405465),(420,4648867771589669011500),(423,140200686117036),(426,69825297276990),(427,140200551833772),(429,77380661294718541660332211),(458,46734747738117),(478,20937308557627123790198727739292688390),(481,391853304319385607),(489,74357719601440902302261449),(495,8191327264457945718919),(499,1035941177416278183),(502,9371815265544851341364),(519,224306412503116),(521,1144037465621381325),(532,125357748953229),(572,15052948535398095282194),(581,1837524727892598790),(588,8449581680390569533588),(592,4501446958981254275122),(601,75319768064036),(603,999917878962077846),(606,1013428127551529110),(638,191321265094740),(650,9076653868811559428119),(666,137454054793377),(669,1013431976446140569),(671,9445746397715736240273),(675,75866884406893704238850142),(679,4501496501875354517541),(708,1071984270166769830),(710,1031423831812808851),(728,141303418191936),(738,8449626711987856973988),(750,136129065544298844013302790117086199996422),(756,9445881516150320717996),(771,161647928790376701513041126537746420684909263003516951),(772,77380144848956864486310063),(805,441397847553171506),(830,633902378359595187678180262094),(831,30226466255621554296102916),(837,1148541614467588279),(843,213856219611140),(844,609126650398519927660924878935),(845,216055242866692),(846,218254266122244),(847,1153027619828392103),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,959366236768223379),(853,21761550277852453192908804),(854,3252489),(855,3318025),(856,37936372719621),(857,140754603090093),(860,3252503),(862,833250047998459944),(863,3350807),(864,69825297080375),(865,12953329760),(867,3350817),(869,3219749),(870,3252517),(871,2662693),(872,3350821),(873,3186983),(875,3252519),(876,3285287),(878,3350823),(879,216057927548972),(880,2089311044680134223620899460161575),(881,217707194990636),(882,17531416866987303042596868),(883,222105241501740),(884,224854020571180),(885,33852284393686771224117264),(889,2097331),(890,213861052039244),(891,216060075294796),(892,432396697558696012),(894,140752589619353),(895,9408695262138332397718),(898,3350845),(902,3350847),(903,4665489063924366747346849066451097),(905,3219781),(906,3252549),(907,247617025508246575589978841092),(908,3318085),(910,3187015),(912,3252551),(913,3318087),(915,222657145061452),(916,14942268070955837972498),(917,217709342736460),(918,14757823148216879308818),(919,3763586205431351590988),(920,224307217989731),(923,3285329),(924,3318097),(926,216060880781411),(927,30226281806193013062418436),(928,1837537925454864445),(930,3219805),(932,6376054869),(933,3318109),(935,69826370846779),(938,3318111),(939,6644211748),(941,3219821),(942,59380406329385),(943,486444289657053225),(944,1013427027636813958),(945,2213848004917117108228),(947,2213848004917117394950),(948,3285357),(949,13466573575556983988228),(953,8560329705973257527462),(956,8560329705973257527465),(957,2097363),(958,140751985614996),(959,9408668240540568223894),(960,117108257235078),(1065,463922444504809545),(1066,463924093772251215),(1067,101167217877125),(1068,9076653869361651949718),(1069,101167217844357),(1070,51682885672982),(1071,8412674679794329624736),(1072,4026982453),(1073,571996610207115187458072174742),(1074,463922444504735766),(1075,2576009637333004807194080471728132),(1076,1071984270166614182),(1077,47832447057945),(1078,572024230469492798),(1079,572017629976780822),(1080,51682885394454),(1081,1153051261476184212),(1082,34088551882774),(1083,9445881489759894175917),(1084,6174728277),(1085,7969952822025367224453),(1086,968391031363379333),(1087,9371635122109512581172),(1088,60480052568134),(1089,2089153),(1090,1013427028241064089),(1091,192970331111500),(1092,106113677860960),(1093,2097407),(1094,83571339952152),(1095,2089185),(1096,977365238222061640),(1097,977365238222078024),(1098,123705863905344),(1099,55531042054180),(1100,174368839231216295766424891032344908624258593647173638),(1101,631395363865705699680314638360),(1102,833250047998476328),(1103,833201119059836952),(1104,74357498236005668642955430),(1105,8523364151435908554902),(1106,3691421732),(1107,69826371108947),(1108,833265441161150488),(1109,972894631594926281),(1110,92369177993301),(1111,8449622213886123122823),(1112,572024229194113079),(1113,10805780544),(1114,135802035544212),(1115,3172948079714691497988),(1116,106115355779241),(1117,106115288473640),(1118,30240126607365),(1119,9445818456957498335401),(1120,16778895501),(1121,631405037375556267319692230688),(1122,2048109),(1123,7379386762146062336052),(1124,17181843685),(1125,8855126288044705611828),(1126,138001528119390),(1127,3320765255823988736044),(1128,7932928714643804070023),(1129,12349513875),(1130,117110337872019),(1131,9445818439365110988969),(1132,968384434159108228),(1133,123709488275604),(1134,9408695262688423854230),(1135,7010591510957722378375),(1136,5839167556),(1137,55529901023268),(1138,17181319342),(1139,84122639433780),(1140,833250047327371304),(1141,105015844151461),(1142,17181843661),(1143,972894631259349139),(1144,571992890495336480),(1145,7010591510958125162646),(1146,959374484917485716),(1147,30829748465705265861550086),(1148,56631627382820),(1149,54168616924539339162553746534389137414),(1150,10805780576),(1151,2097261),(1152,8302007694811517321352),(1153,1085473625417785504),(1154,1783487578738401321),(1155,65289927250955564112724121),(1156,123709756727450),(1157,9076626847212990808115),(1158,5704810547),(1159,572019281996005438),(1160,137453853434003),(1161,572019281996062790),(1162,1153054011328667817),(1163,572008835561537558),(1164,118207768879236),(1165,84122774044758),(1166,7932928714643804045462),(1167,101167352160404),(1168,100615582834820),(1169,72845197092194933510815880),(1170,1153027619828400281),(1171,64987179116064012466552977),(1172,571992890495352870),(1173,7969822190145161461893),(1174,8560320698775009566884),(1175,5570527285),(1176,201766424133708),(1177,33854018585810625662386222),(1178,2576143351784017104486727181410367),(1179,572008834085085206),(1180,572008834085085222),(1181,38387195238940657437827113),(1182,1148553160883445982),(1183,3320765255821304053764),(1184,2140029502323630850052),(1185,32989040255012),(1186,1130533264211607716),(1187,572010484829143110),(1188,1044961022799618244),(1189,1044961022799618212),(1190,1108009767241474226),(1191,34088551882790),(1192,923325894273122440),(1193,454910296507981865),(1194,59380406575172),(1195,6778691661),(1196,9224412492627606724791),(1198,454892702644117542),(1199,77076031591943567811354774),(1200,101167352160389),(1201,51682885673030),(1202,571992890495377446),(1203,1108009767845642418),(1204,191321466445903),(1205,8412616123095850721344),(1206,76772250349281104523329560),(1207,508942494772543496),(1208,15053047628335000698926),(1209,50583239565348),(1210,68009198652319889425170582),(1211,328801260268757017),(1212,8412616116498780954676),(1213,201764276387884),(1214,10133700633),(1215,8412616117598292582454),(1216,250093509938992619872183500836),(1217,101167352160420),(1218,1040433780048076967),(1219,7121298997547499782289),(1220,8254881845),(1221,495452588020785190),(1222,10804731912),(1223,138000857333908),(1224,4169419059958408093734),(1225,46733808017444),(1226,87970863521925),(1227,1044961022799356068),(1228,69825297104947),(1229,247720521641435143),(1230,1153061708850118846),(1231,314473646348514927369418973228),(1232,30240126844950),(1233,8560320698775009263749),(1234,3726571094801937383449),(1235,779215655006249096),(1236,125908578640005),(1237,17181917293),(1238,9371909852130196578344),(1239,8191327264458348617881),(1240,292766963879641105),(1241,16106922057),(1242,572019281391763503),(1243,130299712094256),(1244,8486403092793753395252),(1245,232759931426677612220204130308),(1246,328789163828887577),(1247,495452589698629654),(1248,572024230469492830),(1249,9372026958920956649640),(1250,139650863194285),(1251,106115691372716),(1252,117657945956485),(1253,77077544414117043620905126),(1254,74357239914028594649227462),(1255,8523409192380991725769),(1256,972895730301067411),(1257,463922444504735782),(1258,55528894382085),(1259,60480052568102),(1260,179776191578188),(1261,1026923531727184040),(1262,9076694401758298259591),(1263,1144046262788087982),(1264,38387490413869084560539692),(1265,140754267545829),(1266,8781695141208258961583),(1267,8855473082259450224692),(1268,65289927228437014676447380),(1269,67627347927110),(1270,9445746394417134690464),(1271,7969898764533436194949),(1272,9076626847213796245527),(1273,1148550411030552766),(1274,7969822190145161576581),(1275,101167217803417),(1276,138001058799764),(1277,8523251547150365376687),(1278,463926292795432998),(1279,56630687752199),(1280,131400163344478),(1281,16779059393),(1282,1013416031379972241),(1283,9408708773487305965734),(1284,7859258812692656046116),(1285,8855401035659521876039),(1286,9076843046387410083975),(1287,125355601207437),(1288,124806919266468),(1289,77380661420849018577494191),(1290,8302021240249378193558),(1291,9408852906269715513494),(1292,8892371100950437871782),(1293,8523224525002509566087),(1294,8449433044008532385925),(1295,9076874545743393079471),(1296,9076626847213997645974),(1297,9261094287951093137558),(1298,8523251547150365401238),(1299,8560329700475900330119),(1300,74356059178275094828253334),(1301,572019282331623472),(1302,1080943079768596521),(1303,90720447922309),(1304,56631627399206),(1305,1933435),(1306,17181286565),(1307,8855121781692070961176),(1308,68009936571616385723310228),(1309,8892371093802672259207),(1310,6494006103054195196039),(1311,8855337954475728314409),(1312,74355948497810652570771591),(1313,8892375604550803497161),(1314,9076870068535266418886),(1315,69825297129531),(1316,508942496181723153),(1317,7859141737249454235781),(1318,824258248953725061),(1319,117112149426308),(1320,454896551270432809),(1321,27203708975708466122588185),(1322,101167217918085),(1323,68915856083002069695529108),(1324,3880773413854235105074205731903232508879585286),(1325,3136320334185749331972),(1326,1080994217999302821),(1327,2097399),(1328,9076766467046702309459),(1329,46733808074805),(1330,31131979875570177766735876),(1331,1153061708849987774),(1332,105559626096665),(1333,1153046861281927336),(1334,10805764121),(1335,1787959290313760772),(1336,4685981958111746252841),(1337,1819489987478298665),(1338,69825498669118),(1339,224307956162650),(1340,15053052130835049431118),(1341,1837538474539622462),(1342,53332421550148),(1343,4685972948162437439538),(1344,140749636403348),(1345,12147925126),(1346,4169401059301444861956),(1347,15053115183429459910750),(1348,118211795820692),(1349,1933491),(1350,72543961851541599745736849),(1351,9261373529272213880982),(1352,69822679752751),(1353,123617351082568498106777646),(1354,463926292258414633),(1355,3173083187703512612868),(1356,4648863265240792809516),(1357,7969925795479465033863),(1358,7859177766045802070168),(1359,69827176439887),(1360,508942496047636512),(1361,9076667383459068944534),(1362,106115154485412),(1363,14905536726140107472942),(1364,17248559230),(1365,106115288703030),(1366,572010485097603104),(1367,105011884277854),(1368,4021840617514677665836),(1369,571992890025566240),(1370,2097339),(1371,30238717452307),(1372,972895727079120967),(1373,40134926139417),(1374,34088551653395),(1375,5963280981679716535897700746731526),(1376,6443229277),(1377,288263915149049900),(1378,106115690905654),(1379,74357830281905344559374511),(1380,274751466596843564),(1381,118761551708341),(1382,4685936903971114770473),(1383,106115154485396),(1384,19042574141505591390339090),(1385,463924642386993193),(1386,9445602261634725052591),(1387,122604070322238),(1388,140202632290487),(1389,117110136283270),(1390,118209782145156),(1391,12953329680),(1392,118211795820725),(1393,1581182),(1394,1040453574143418569),(1395,53330676228104),(1396,7932969250889076744342),(1397,441397847553171511),(1398,9408965508355497582782),(1399,69827176046639),(1400,17248559216),(1401,69825296998447),(1402,4132476039363457253392),(1403,4132561614353581309996),(1404,4132561614353581310001),(1405,22542136057873),(1406,4132503067558425493520),(1407,33853944681723146380099628),(1408,7084364968207005712532),(1409,140750374289472),(1410,141295700803648),(1411,8412728713642935492776),(1412,454917444139106381),(1413,981902929958609095),(1414,131945757810729),(1415,1032256),(1416,7969961829224622252167),(1417,56631425687559),(1418,1148553161084879070),(1419,1459212463588810756),(1420,22542136057861),(1421,9445881518900375249118),(1422,314465183056012789434441646124),(1423,56631627227183),(1424,59380540940324),(1425,3726656680789526233092),(1426,137997233012830),(1427,18610672678221916912980718385530798089),(1428,105007051849766),(1429,59380540940356),(1430,108312969494662),(1431,1513271053555138576),(1432,9445881489759491514544),(1433,1157525167309062198),(1434,454889953395154949),(1435,787368252881775604444546121774),(1436,129750895804510),(1437,9076870067985376272585),(1438,17249067120),(1439,56631627014151),(1440,118211795779732),(1441,50583642480708),(1442,972895723387936791),(1443,15839117484),(1444,68916815336214100289298580),(1445,572024229395554366),(1446,1040449725718405270),(1447,2029367050631890780169),(1448,609136625549340423124380074134),(1449,74357719596934553157623974),(1450,454903699236519941),(1451,117110941868213),(1452,14905473675745324285998),(1453,8560329700476840386696),(1454,118761551470739),(1455,140753663467707),(1456,486444289656987689),(1457,1824027674583752780),(1458,1783495277937418316),(1459,1032288),(1460,9445818439364708139153),(1461,59380406698061),(1462,8523395679932774949014),(1463,1044953874296258693),(1464,70126110225840185124921542),(1465,7969952822025031950483),(1466,118211795853513),(1467,7969898772232433492103),(1468,67103352950434537419497510),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,112710680477841),(1472,140754603090125),(1473,8412665656650008526989),(1474,30240126869509),(1475,8412548563055132721192),(1476,3800484178484821090336),(1477,1067478469435760772),(1478,12027664488512367419431),(1479,8560081976655523119113),(1480,463906499438460975),(1481,463901001544548359),(1482,2089231806845254059076751080964100),(1483,6913015887),(1484,98414478770258),(1485,292766964148076561),(1486,1148538315999994054),(1487,1992356458997280194564),(1488,727939573918184966781059522583),(1489,571992890830938144),(1490,855785096551391255),(1491,905307647540011140),(1492,65289410679069454651039877),(1493,8301904129064598503572),(1494,137455128641761),(1495,55531511914569),(1496,65289927187904618030112904),(1497,454910296508121096),(1498,1035941177416278153),(1499,4990042282926429514369593045598345),(1500,130298906689604),(1501,74357129233564152391721113),(1502,83019436843090),(1503,140203706032311),(1504,1085473625417900192),(1505,7969822190145161560199),(1506,83019436843093),(1507,106115288473652),(1508,1026926829188096052),(1509,16779092141),(1510,8892375604550803300525),(1511,10268876934),(1512,1062977070912282788),(1513,9076770979996407218326),(1514,572019281391935567),(1515,1842020078028251140),(1516,828762948898160788),(1517,161084493905996),(1518,118761551708229),(1519,125908511531209),(1520,1031448024021876937),(1521,1031425481885761669),(1522,7969961830873688367239),(1523,59380406591556),(1524,6376087637),(1525,391858252256043033),(1526,118761551708293),(1527,7969822195093433688197),(1528,7859258832489234464902),(1529,53330676228118),(1530,1153045214564901065),(1531,118761551634565),(1532,132506252460192),(1533,9408884439714182586569),(1534,9445881521099398504670),(1535,1013428677844263072),(1536,8781695141208057897161),(1537,8523368657784919343254),(1538,70126147164355531113824388),(1539,9445818439364708212889),(1540,1031430429688012948),(1541,1153047412983898260),(1542,4888635187575354709876354617753776),(1543,140203102052525),(1544,972865490711134341),(1545,9076770979996205965462),(1546,628947897160002727845331353750),(1547,436884902143926289),(1548,9076798002144061571207),(1549,1085495068914892964),(1550,140752589619295),(1551,1085497815747567748),(1552,91813382119446),(1553,118761551708313),(1554,14430150809),(1555,1049438230926401684),(1556,1031441426146336915),(1557,9445818463007429632169),(1558,1031443076219478164),(1559,968373436022988947),(1560,118761551200403),(1561,8302007728900203028615),(1562,1044962122512498852),(1563,7969714099905612644361),(1564,571992890830938160),(1565,74357129233564152391417988),(1566,1153051261476184260),(1567,8781695141207319584934),(1568,571992890495352854),(1569,571992890495377430),(1570,9076798003793396162695),(1571,1040449724912705683),(1572,7969898772232433508487),(1573,65289410570967669760229511),(1574,4990042282019735149658621567631494),(1575,9076798003793396162710),(1576,508960088569397265),(1577,1062977070777917636),(1578,70126147096801536703266948),(1579,65289410679057909309161607),(1580,65289410679070554162667655),(1581,8302007711854148894868),(1582,3763541156789486149638),(1583,16175112417),(1584,7932955736241568268438),(1585,1085473625350602905),(1586,17114734821),(1587,8523224525002509721750),(1588,65289927187904617560219783),(1589,9076820502547864535190),(1590,123709554950239),(1591,55529028624425),(1592,64987179224159200287596694),(1593,68009493773195773224362134),(1594,17114808545),(1595,30226466246612155950997508),(1596,100617462030484),(1597,1031424932129874068),(1598,71637415128356456358289606),(1599,423386197419933718),(1600,1144046262788145329),(1601,1031427131354554537),(1602,8523251547150365376678),(1603,9408911461862038323398),(1604,88859848212345678522023942),(1605,1040457421293019305),(1606,1801475039414403116),(1607,79171347292193),(1608,83569393803297),(1609,16175169729),(1610,110016271317446433922424869),(1611,1933523),(1612,423386197889835033),(1613,2545920927288229289990),(1614,8302034750497363517593),(1615,391858251249393671),(1616,1468229558448218118),(1617,4685909891719199383574),(1618,540389336100722171161594096206458909007878),(1619,5192928283520622974144461424369816),(1620,3006791),(1621,572017632124526614),(1622,14610258207224705490976),(1623,534855083523314630902685024391),(1624,950360688592978068),(1625,1044961022799421613),(1626,1031442526463664276),(1627,1067469673342738564),(1628,40878466961410820634091620507504132230),(1629,6752269527285920596103),(1630,9076653871010986516646),(1631,140752589496473),(1632,131957302001805),(1633,4543789653634645920312620712378516),(1634,441397847418920998),(1635,64987179156600257604927636),(1636,572011034853392434),(1637,1153045213960806560),(1638,69825498636367),(1639,1153054011328929968),(1640,16174915777),(1641,1013428127551529120),(1642,869295345544569001),(1643,1837521980522930254),(1644,463926291520200745),(1645,140752858030261),(1646,463893304023654407),(1647,463901001544704022),(1648,2097371),(1649,17181548741),(1650,463918595274121235),(1651,33539064520742),(1652,463901001477644326),(1653,761192459464155268),(1654,495452590436966473),(1655,495452590638293065),(1656,47832447000584),(1657,1148542163887775922),(1658,17181843629),(1659,6644531285),(1660,423386199231766547),(1661,17115717215089039464917264092310323204),(1662,4649011904371877331020),(1663,508962289807368260),(1664,9408839397120100843670),(1665,292768064196706349),(1666,13503584176538181550119),(1667,37222724842574112352763357730358165544),(1668,140199947141174),(1669,65289927187903518518485139),(1670,117110270763161),(1671,139652338819167),(1672,16778895557),(1673,131954817900561),(1674,123709488275652),(1675,292766964148019217),(1676,84023517582450822507331602),(1677,67103352950413652806238343),(1678,279804977871408416812245041188),(1679,69826371084375),(1680,30830486416546749686530052),(1681,38386900045993434027507756),(1682,4027015221),(1683,53332622811168),(1684,117107988676740),(1685,1080990362929848399),(1686,30829305680793252013326340),(1687,418884249006489676),(1688,9076870067985376010409),(1689,8412534982434108022821),(1690,240188478356786127287340965911),(1691,8707691965739202584726),(1692,21762140573662811898560516),(1693,7969822195092963901585),(1694,17531416839961858464342022),(1695,572017631654699070),(1696,572017632325853246),(1697,14905261978522136944672),(1698,1153027620231053457),(1699,495452587550908438),(1700,999917878961954963),(1701,55528894382121),(1702,905316443633033350),(1703,8560118009301034123397),(1704,9076622342514455814294),(1705,9445800424966601416864),(1706,55531042127945),(1707,572004986935435337),(1708,454899300049502253),(1709,125906363785385),(1710,1783478785128718412),(1711,13503521126143398363185),(1712,77078245480485829779841196),(1713,222854899623056136557652131844),(1714,117111478493317),(1715,7859137233649826865285),(1716,391847256133115929),(1717,1071983720276615337),(1718,454892702644117512),(1719,9076870068535266394247),(1720,391853303446970393),(1721,30830929165428868883472390),(1722,3800484190580187258921),(1723,74356870835014338048475289),(1724,463904850171043881),(1725,463901001410486280),(1726,7969822190145161552008),(1727,1071984270166507591),(1728,4827785482278566801817606686490711),(1729,391843405828792327),(1730,391851654179504153),(1731,302088200883751101919889047596),(1732,423386199232012307),(1733,4685909891719199383577),(1734,84122639843460),(1735,7969682573058617966726),(1736,572008833883758630),(1737,118761685950597),(1738,16782821947026167265237107175562993670),(1739,4685936913316963606569),(1740,55531914371117),(1741,1842007985816510510),(1742,240188478282967622498522669102),(1743,8560257634635324006545),(1744,31131795439656287464644612),(1745,436884902143983641),(1746,7932955736791659626649),(1747,135802035544228),(1748,1004372540053184550),(1749,328789163828871193),(1750,279808000370424894123485380652),(1751,486445391383273513),(1752,140213118581642789757407029574218696302598),(1753,162179173105668),(1754,34156176249234388490338350),(1755,14160724053),(1756,17531453733450004876681220),(1757,27204004159657834113449988),(1758,34088820334630),(1759,572024229798355023),(1760,30226244885681618611650564),(1761,25993897608793307228454916),(1762,454899299512557576),(1763,240188478356786131135161884676),(1764,454917444138770437),(1765,463926292795170823),(1766,69826370871355),(1767,572019281391968335),(1768,40134926082070),(1769,549493036112338963),(1770,831924723497480684487944904713),(1771,143617668984422448746939432964),(1772,508942496182009897),(1773,423386199433338905),(1774,200118431940652),(1775,508942496182009901),(1776,145689183371308),(1777,572019281995808830),(1778,1416234809803246058619917554695154723790725143),(1779,15839535297),(1780,554661822953434477520529596566),(1781,67627347927078),(1782,572019281996005414),(1783,37222724842574112684836277900165177429),(1784,56631426015279),(1785,2398355985748178935849),(1786,4706083583113257583045430704406660),(1787,252570296527433636207170568198),(1788,2048763556633712892450439201701892),(1789,47831507476487),(1790,123705863905296),(1791,118478493701241618152095750),(1792,52232909922372),(1793,302086991293754122296082374694),(1794,432396697558696005),(1795,432395047955742798),(1796,123315119465542951681663035),(1797,441403896880578610),(1798,2089056),(1799,1012661249297608006050383077380),(1800,88859811120683203371794438),(1801,141295700672576),(1802,1157542758488727616),(1803,1085491218744606873),(1804,22541666271239),(1805,8892371093802672767172),(1806,495452588557656105),(1807,35737685041193),(1808,17248821360),(1809,10810242428942808555524),(1810,15053115172981817532478),(1811,8412584591855373287478),(1812,274745968568901640),(1813,30225949715258441121996806),(1814,631395363865705699680314720310),(1815,15089828512193386323991),(1816,4685936904520669257750),(1817,1130533264413204676),(1818,1157525167309324342),(1819,33551491978487742350098473),(1820,1843326),(1821,1085497268072390852),(1822,11732629165626513375286),(1823,10883822211064196644870),(1824,69275608604757),(1825,106113677393944),(1826,1153054011127570608),(1827,38386936971016125895204926),(1828,12282405017),(1829,728001256561203434103064030267288312927095859123739663340241443561478),(1830,9445746381770670284960),(1831,13429734144349256982569),(1832,16175112385),(1833,7121127840962731999256),(1834,14905261980171605827628),(1835,69825297096763),(1836,12147957814),(1837,140203034673300),(1838,11275001941),(1839,1148524020200972448),(1840,106115288604724),(1841,140200685936793),(1842,140750441816233),(1843,9445602261634724995232),(1844,88859848212345678522023959),(1845,8892235975917911220360),(1846,833266548524900437),(1847,1040457421158785193),(1848,1819489987679658030),(1849,1085493417432391844),(1850,130307497607374),(1851,72542338393941327622602897),(1852,10805780496),(1853,88520954617953),(1854,222852783929048801469377454126),(1855,2089024),(1856,140198538322017),(1857,68009493773195772754575508),(1858,132503634845865),(1859,1153045212618481833),(1860,55919054548533414279430196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696955,get4 s2696955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c0ab8d350919 0x11bc716885d0952 0x376c3ce489b9c82 0x226e720889b12b7) (w 0x187a4afc35712bd 0x1cfc35385510e82 0x2294430848f0032 0xef61de848e8e83)) (q (w 0x34d644d8e631cb9 0x1d021dec46f0779 0x34d43de4741853e 0x1f4472487ce9a6b) (w 0x1ace34186b29bb7 0x1ee42938e811bd1 0x3d424487b7093e 0x80c44d8e4110ba))) (q (q (w 0x38b61c284009bd3 0x1fec40385a30116 0x257c35987ca9cc7 0x3d42478e6305fe) (w 0x1ace23784a90776 0x1acc3a0c1010e81 0x12a442e803b077a 0x390443c8de908de)) (q (w 0x200a359ce5d1136 0x10046b985a1194a 0x12a41dd8cad0862 0x398e237848f070a) (w 0x1e540af89a712bd 0x398c17f84010b42 0x123c1c283bb0116 0x10c46568d73194a)))) (q (q (q (w 0x34ea4afc46f0952 0x1fec26a878f05fe 0x127c244852f12be 0x13dc27a80f50a4e) (w 0x12a442e803b077a 0x226c43c8de908de 0x34d435984631cba 0xec1de87411c82)) (q (w 0x37a423784a910ba 0x20fa1dece4110f2 0x12a2359c7ef18f6 0xef470647419372) (w 0x2104645883e877b 0x257e5e78cc29137 0x335a1dec3bd0f99 0x269e0ab85311c5e))) (q (q (w 0xdba652c2ab18cd 0x1de269ac33b04c2 0x34ee2cd8c670c62 0x1e926f4c237036d) (w 0x26142c54e0d9ca6 0x201431882ad0b36 0xe5c67d8acf0596 0xb4445a8e270312)) (q (w 0x1fe245ac46f1812 0x247c3fd4c09923e 0x22d67068c09116a 0x16844028db11005) (w 0x3c03c84030b36 0x11bc3d1885b01b6 0x16ac2ab4c09870a 0x335469b854502e6))))) (q (q (q (q (w 0x32943d887af154a 0x7cc1ff4d379ab6 0x151c552865d18fa 0x122460482ab1ab6) (w 0xe1442e80f5077a 0x100c03c800e83e7 0x1fe444c896101b6 0xe1410181f30f4a)) (q (w 0x149c26b88b50f7e 0xec1dd8489093e 0x1084284885d128e 0x11bc24684f5091e) (w 0x7ce72e8e89077a 0x26ec3d28d370f45 0x3d40f98d57071e 0x123c210850910ba))) (q (q (w 0xef4237848d09ea 0x7ce3dc8e5d1d12 0x62404e862d1181 0xb440a782cb1cee) (w 0x256c0f9485b90b6 0x3a0f9c3bd0a12 0x21ac3dd48998196 0x23063488e4c916b)) (q (w 0x1f12604cacf1001 0x7cc3618d379182 0x1ef20f9c7bd1cba 0x3043d04d5b8602) (w 0x39740f98e891ab6 0x7ce4fc865a8183 0x3a1a6adc329041d 0x1a4c45f4db18d22)))) (q (q (q (w 0x39744448d36917f 0x142410180c10d7a 0x302444c7bd077a 0x149c6f74d3782c2) (w 0x341a6f7c49f0912 0x80c24f8489178a 0x222469b8def1182 0x397406082030d7a)) (q (w 0x1ee43de80c101c6 0x7f42cf819e8183 0x4435346bd83ea 0x2f162698c589113) (w 0x358a625c4d31895 0xe5434d4c59871e 0x8ec0db86d50dee 0x364432384390aea))) (q (q (w 0xcf445881010cde 0x11bc254803b0406 0x383a1cac3bd10ba 0x341e101846f072e) (w 0x1f1a69bc21306e1 0x322c3d74d6398f6 0x142437c4def8f62 0x17543354e0d8842)) (q (w 0x389e65287c89c1f 0x358e1c68d630f75 0x1f143df89211d05 0x21b2526c305149a) (w 0x3a0c41f4e2f8c26 0x1acc4004e419042 0x11bc6b1848e8d67 0x1fea6b1c0e31cba)))))) (q (q (q (q (q (w 0x39043598c7b1d06 0x3a0c4bf46b3860a 0x1acc2a68a4d1002 0xdb2359c30501ea) (w 0x17644f082691b32 0x275a134c5450cde 0xdb619f8663036a 0x187c1b6890f04d1)) (q (w 0x4142ee80bd0a8a 0x1b5c6b984f50842 0x54465684310d72 0x1acc29384f51986) (w 0x122443c848f0842 0x3d45238203093e 0x217423784a90076 0x4741de80c10e92))) (q (q (w 0x38c6b18e5d060a 0x1ec47368ca484d3 0x1cc4664436d8f46 0xe341388bd70dca) (w 0xdb447080f9071e 0x3d45238e5d0782 0x217423784a90076 0x9a41de80c10e92)) (q (w 0x17762a28b0886db 0x122a359c1911869 0x166c35988031a0e 0x11bc254803b100a) (w 0x122e3fd838510ba 0xaa456887650441 0x347c4e0856f0c3e 0xcfc1b183650c8e)))) (q (q (q (w 0x1e740938e470df2 0x6400b8e27078e 0x291c2378015072e 0x1d3452c40178842) (w 0x291c35386e50e4a 0x88623784a90076 0x6442d08a110acd 0x397400b88030ff6)) (q (w 0x9a407a846f0952 0x10841108397070a 0x1d2442e836d10f2 0x5e47083bd0182) (w 0xf1c4e086470df1 0x39cc24588070553 0x2e1c73681910f46 0x80c1108397002e))) (q (q (w 0x11bc254885d1cba 0x1d241b6838504d2 0xef406088790842 0x3e43ce401791c2) (w 0x1d24134885d002e 0x1cfc6fc8b9e802f 0x2b9c303422188de 0x122e1af8015072e)) (q (w 0xaac16a8e6d0a8d 0xd7c33087a30f4e 0x12a41dd885d01ea 0x127c29384d708de) (w 0x122c11042d58912 0x149c26b82d501f2 0x23841c28879002e 0x127c244826906da))))) (q (q (q (q (w 0x217423784a90076 0xe541de80c10e92 0x5e3dc80c10e92 0x18fc64589df1a61) (w 0x12a421889a68183 0x86c15e422188de 0xaf619a88de84d3 0x383216ac5d50c01)) (q (w 0x23841de850f0a1a 0xe560b78e6686db 0x2e7c19682a31b0d 0x1c5c19f86471936) (w 0xec210846f1c8e 0xf041c6838f148e 0x41415188fa8917 0xf1c35287230e4e))) (q (q (w 0x31cc1968823063a 0xba447e8c9b038a 0x1084723848b066a 0x3d417f811d0a4e) (w 0x122e23784a90076 0xbfc3de86910729 0x5c1de885d0916 0x38ca1cac8e10e92)) (q (w 0x122e4f1859f0b6e 0x1d2423783eb0951 0x641b182c287d7 0x3e4715873f024e) (w 0xec210846f1bca 0x1084723879d0c0f 0x25a41e646b38a4e 0xef41f586b28e2f)))) (q (q (q (w 0x217423784a9002e 0x36c43de46b38e92 0x322c6fb881291f7 0xeec3d280f9102a) (w 0x217423784a90076 0x293611b8a92934f 0xf1c6f689c1081e 0x10841de89a7121e)) (q (w 0x1d2423784a911c2 0x1b7c3838344934f 0x238435988fa94b3 0x67c0fb4395872a) (w 0xfac47046b39a9e 0xc744f0866e87d7 0x23ec1968c9a91f7 0x257a47dc4210e4e))) (q (q (w 0x391c19a88fd11be 0xbfc24f848909ea 0xec1e388fa91bf 0x291c46f88fb98ba) (w 0xec07a811d0842 0x257e3478c0691bf 0x39aa549c80b104a 0xe1454987cb0116)) (q (w 0x33aa549c3bb05fe 0x319c608813b0566 0x1354405882302c2 0xaf400744d585fe) (w 0x10e407080d50cde 0x13d40b08d731986 0x135469d88151082 0xb5c1dd82ff0912))))))) (q (q (q (q (q (q (w 0xec1f588df1526 0x127c42e80f50952 0x1d2400b83bd08de 0xbfc1ca88e10842) (w 0x13d44dd8dee857b 0x355c1dd83c11136 0xe3c1c6846f0952 0x181c72344d58842)) (q (w 0x23ea303c4210f5a 0x291c30384f50442 0x11bc254803b0842 0x392c3d2422190ba) (w 0x12a401d83bb070a 0x31f2303c85d08de 0x1ecc64985a30b6e 0x26646f8834491bf))) (q (q (w 0x64160861b0542 0x335c38688df19f6 0x181c01d8c5d078e 0xeec3e284f50f7e) (w 0x88442e846f0952 0x127c26b83bd09aa 0x108415e83950912 0x80c00b874911c2)) (q (w 0x181e16b8c5c89af 0x13d426b89a705f6 0x3d421082210f8a 0x217423784a90076) (w 0xe5415e801709aa 0x1eec1de874911c2 0x108452388fa8443 0x21e215ec03b09ea)))) (q (q (q (w 0x1d2c38b42218442 0x1f8418e82a90e46 0x58c64d8e17065a 0xef424784211c8e) (w 0xec4568005002e 0x1d2442e846f0952 0x80c1f587d50a4e 0x27d46c642a98442)) (q (w 0x22740b78bc5026e 0x1f5426982a90fa6 0x3d43e888ad07d6 0x1d24101822110ba) (w 0x612154c46f091a 0xb0415f83958432 0x9c466b82a30da2 0x11bc6ab838f071a))) (q (q (w 0x181c3f0427189ea 0x1f4c44e81611782 0x13d44708271057a 0x22b400283bd09ee) (w 0x12a401d80f50fa2 0xaa43ed874910ba 0x80c110801708de 0x3892002c46f091a)) (q (w 0x1a9c34e86e30686 0xb0472b80190432 0x40424784211936 0x4741b6896310ba) (w 0xef42378c9f053e 0x256a00bc005002e 0x1234002801706da 0x3f4351400588de))))) (q (q (q (q (w 0x4060c68996802f 0x7f2101c5e50b0d 0x278a110c27f037e 0x17344f542718d1a) (w 0xaf62e1820e8553 0x23021b6c997041d 0x28441b6438f82de 0x7ec0ff82431906)) (q (w 0x64404585a106db 0xfae0b2837a877b 0xdb2269c07f19d5 0xac65b436d8322) (w 0x83a26ac5670aca 0x6c42bc44d7845e 0x35f400745d18ba2 0x10d4300460793de))) (q (q (w 0x167c269836c8da3 0x18dc49e436d8b1a 0x98416a44d38bda 0x1c5e02b81228b1b) (w 0x244a3a4c5cb0b11 0x277400747db8782 0x74e12181d290bb 0xd222a8c551091d)) (q (w 0x32f21a4c2df046e 0x18421bac8b906ea 0x42c177487998fa 0xcd40a8837e913b) (w 0x1d261dd8748915b 0x61246fc6130cd9 0x23ee15f82c1065a 0x371a4adc6a30639)))) (q (q (q (w 0x11bc247848d072e 0x265e19b8e5492c7 0x2b0a4d3c05b024d 0x27be18a89eb8432) (w 0x2a4e17d864d194d 0x26fa573c4550df1 0x34f2584c0fd0792 0x5e44334b8784d6)) (q (w 0x2e7e12288e490cf 0xb5e25580f505ad 0x299a5e0cc0f069d 0x19ee326867b0882) (w 0x2412533c15515f5 0x241670881e50dae 0x1d725e2c3030cb5 0x283c4c74c0791fe))) (q (q (w 0x283e2f1860e931f 0x303e1d581990acd 0x16dc5af828d0c21 0x31762f78586986b) (w 0x2792639c5b71005 0x271c6424c7d848e 0xc0415581c519aa 0x30d62ce8c349907)) (q (w 0x270264dccd5138d 0x1040464c9f8c26 0x329e7328380811b 0x2182656c0ff0f75) (w 0x1aca1cac8a5072a 0xa32359c2fb037a 0x261462e4b5f96be 0x252262ec637041e)))))) (q (q (q (q (q (w 0x22a41de49498746 0x83a1dec7d30f4a 0x2b1c32f8cb78b7e 0x32f632d86290ca2) (w 0x15921e9c5e307a5 0x19720cdc19b0446 0x6843a442238c9e 0x1944563820e8e93)) (q (w 0x16445e84cc38c52 0x2c96592865a97a3 0x49a4cec5f71339 0x39c2664c06302a6) (w 0x194415e4ceb8d46 0x33ee2e08656857b 0x492683c41f1561 0x59c05a4d3180aa))) (q (q (w 0x196c15e865e9a77 0x267633d899c857b 0x36b26b1c2611ce1 0x2642164d738b9e) (w 0x26526bec5c10746 0x13b40a14d8781c2 0x34427784869b5b 0xac44ac832901a3)) (q (w 0x13be02c81e2890f 0x34024acc4c7139d 0xaac6b349cf8a42 0x2cee31e8b3a9a03) (w 0x28724d7c4c5135d 0x13046c94a1d8556 0x329617b8ca49acf 0x32fa667c68d199d)))) (q (q (q (w 0x1a347224cbf8d1a 0x2b1e31f8ac69b27 0x2bfa1e9c59707a5 0x18ec6b04217842e) (w 0x2bfe31e8b508c77 0xe3a460c3011181 0xbec733438f860e 0xdb6182836c96a3)) (q (w 0xdd21adc2ab06b5 0x364c606437586ee 0x30360d88ce886ef 0x2a4a2a3c62d0a8d) (w 0x10cc6e74a938d0e 0xfe411085c899d3 0x125c21383b707f6 0x8a40ce82ad041e))) (q (q (w 0x126c2b08bf10012 0xb2c316865d0c66 0xb2110c0f105a2 0xdc715402d99b6) (w 0xfee030893e87f3 0x32da33fc67f091d 0x24fe32d865f0ca2 0xc0a5f8c5eb0c1d)) (q (w 0x35a265bc65b11da 0x1940934cdb867a 0xbca6c9c1531ac3 0x10126e3c6210c5a) (w 0x17346904dcf80ee 0x87c3004de58ba6 0x32a665485da9bdf 0xb024bdc97b0bbd))))) (q (q (q (q (w 0x35742984df782f2 0x8a45a44df98d3a 0x338432f8a810ca2 0x263c32e4b498cb6) (w 0x1a344c7c1eb029e 0xd8c4c44b499692 0x36443a4866e9313 0xbb23a4c509128e)) (q (w 0x3a706c6230c62 0xcd43374e1787b6 0x162431885cb05e6 0x12ac1dd80f50b16) (w 0x3896284863f128e 0x258a713cc650f99 0x49c4a383f90862 0x48429880f909ee))) (q (q (w 0x1424237815711c2 0x11be55a820e87f3 0x302470c6290cb5 0xcac15f496384a2) (w 0x38ae07a8c42956b 0xd543348a9f1269 0x38ce6e2899e926b 0xb0210bc2a1042d)) (q (w 0xc741b74e418546 0x391e07c81209c8b 0x1d8a725c32d1c89 0x39360c082c30306) (w 0x1c9c65084e10951 0x358c7254ca18e46 0x138407e84aa9c97 0x3792729c7271942)))) (q (q (q (w 0xd40dd4de588ee 0x3014014849c9cab 0x164c1d3892d099a 0x3746184e5d8a92) (w 0x140456c89ac9863 0x183e2f2860e935b 0x24b46028029145d 0x398e2a48593074e)) (q (w 0xa061c0828111c9 0x1f02722ca731c89 0x7741614e65800a 0x165c65e4e6786e2) (w 0x151a736c63f1cd7 0x39b44284e738a12 0x196c3268e73104e 0x49c090806901ea))) (q (q (w 0x3d437982ec9cdb 0x9bc6d18121066a 0x2022379c63f1cda 0x39c41b7833f1116) (w 0x3e4351832b14e6 0x49c090805d1cce 0x1edc37987e51bf6 0x37e2379c35f0622)) (q (w 0x39ac3e54df988ae 0x39ae55d87bf0c7e 0x12a4542c4751509 0x251a736c44d1a42) (w 0x2a162268d21150a 0x48402e80f915c6 0x15b47358dfb024e 0x1edc37987bd1576)))))))) (q (q (q (q (q (q (q (w 0xa043cc46f38f76 0x24fc14183809cd7 0xa04466865a9ce7 0x29a457187850a12) (w 0x1bce379815502a2 0x23363fa875d1091 0x1a0c32e89b70f95 0x8fc17687cd0c5a)) (q (w 0x9641b78335063a 0x387c3518e671ce2 0x3d407c87bd0f72 0x37ec093812100ba) (w 0x1edc188863f0de6 0x14246fc8b04936f 0x2a144194df98a62 0x398c4664e779062))) (q (q (w 0x1d744254e81904a 0x2a144138e630fee 0x142b68e771d02 0x1a746ae8e6c9cc7) (w 0x2b7c73187cb084a 0x48402e80f91bf2 0x2aec5338dfb024e 0x1a1c347835f0ada)) (q (w 0x266471e8668884b 0xb0c1608e570c2e 0x2a1465080130e16 0x14c46938033089a) (w 0x391c22e81270242 0x1f3c4d687e10fc6 0xd7c3478687084a 0x1bcc2b6849f136e)))) (q (q (q (w 0x395c48244258f76 0xa84160470b8586 0x117454247cf920a 0x3e408f870b02f2) (w 0x1746f2470b8a12 0x12ac2578cab00d2 0x1f34687870b0246 0x1a1c6fd87b90f96)) (q (w 0x15b424f8a690d1e 0x10963db84250de6 0x2ce2379c1c9041d 0x1a82385c5ab0bfa) (w 0x266459c86fb047e 0x16ac2d78e570662 0x5ec3ae82c30582 0x1096212879c920b))) (q (q (w 0x233212cc2591565 0xdbc2df85c304de 0xbb4177833510c6 0x197c315862d0b56) (w 0x1ef431f88e10cb6 0x218e3db80f50622 0x233634686831089 0x399c351832b1c89)) (q (w 0x392a4d6c5b11c3e 0x1ef473387cb0d46 0x3e402e8b67135a 0x218e431812701fa) (w 0x26b61b58d6306dd 0x218c3db49b7863a 0x4843dd87b9084a 0x29a60e482bc90c7))))) (q (q (q (q (w 0x151c542c5010a79 0x5445b387c50cb6 0x135c0dd45478622 0xbbc36a89c50562) (w 0x5e40d0869b05d2 0x1f2c13781e503c6 0x15b43e286850d1a 0x151c3de863f0622)) (q (w 0x47c07c8dfb084a 0x135e3dc80f510c6 0x151e04a80ef029d 0x21c425684371a41) (w 0x1f1a559c61d0546 0xb040bd87bf1cba 0x109473287c51566 0x48c02e80691bf6))) (q (q (w 0x1edc3dc856d09ae 0x397469982c089af 0x1a402e87fb1566 0x1f943e8856d023e) (w 0x1a8a08fc0050ffa 0x1f3c3b38e7102f2 0x317c15e8807045e 0x387c2b68c071006)) (q (w 0x325215ec7d10fca 0x6ec1b4858d083e 0x1a8c3b686d5063a 0x78c0bc8bd70d36) (w 0x1a1413787cf1012 0x48c07c82bd1c6a 0x1fe46fd8e1f023e 0x135c3e887e51002)))) (q (q (q (w 0x47e2b6842510c6 0xaf62a485931259 0x196c47281c91b8d 0x10943e244d78702) (w 0x170c3ae87c68f9f 0xd34107865f0b56 0x1a4407a84d706a2 0x135e348828086a3)) (q (w 0x1f460338e5d0f29 0x135c41085c3138d 0x5ec32f87d11996 0x18c02e8ab30582) (w 0x15b41a8812300d2 0x1edc3dc8dfb0d22 0x1edc031878486a3 0xd440a88171024e))) (q (q (w 0xd4608f8e650f9e 0xdfe1bf8b9f0705 0xdfc3e7c1511169 0xd4418688010d22) (w 0x47e3ce8425023e 0x7dc6a78229033d 0x109664081f886a3 0x32e23e8c2611c99)) (q (w 0x7da3f2c1c50c7e 0xdcc4e386590452 0xbec63382e90c5a 0x39f21b9cb51038a) (w 0xd5415f8a9f067e 0x349c30e861508ea 0x218e2848e25148e 0x2e3a45ac63f1979)))))) (q (q (q (q (q (w 0x23961b8812704ae 0x5cc47281570f89 0x19ac42248e58586 0x3d4090815706c6) (w 0x172c4ef82511b8e 0x238432285870ef2 0x222c0e2863f0cb6 0xc72472c1c511ca)) (q (w 0x23943dc4ab384d6 0x1f3245ac7bd116a 0x1f140e2815710c6 0x11d449a48638d06) (w 0x14246938e250c2a 0x218c3f787f702ae 0x7142b685fb0d06 0x7e4112865c90c7))) (q (q (w 0xac41608c5d02e6 0x19340e2829d0c62 0x8a411281f891cb 0x239417983570cba) (w 0x14c32681c50c7e 0x55c090812701ea 0x64c4d142258f8a 0x8943dc48e58a92)) (q (w 0x47c45a88630d2a 0x16244348698844b 0xd5433483350b96 0x18fc2848e250c2a) (w 0x89611287bc8d33 0x371c2c3825106b9 0x18fc32d88e10ca2 0x10fc2124863838a)))) (q (q (q (w 0x21a4160877902e6 0x10960e2829d0c62 0xb0430b85ff0cd5 0x7e40b987cb0f9a) (w 0xbcc19a836f04ae 0x14c431868d084a 0x714090812701ea 0x2a1425748b58c7e)) (q (w 0x238407a87790776 0x108c691477990c6 0x266470785590aae 0x155e30b861b0576) (w 0x163469f8d1f14f1 0x2f5c34e86e30baa 0x604195855713aa 0xda2431c0fd01f2))) (q (q (w 0x1f4607e88630fa2 0x7140fc8227016d 0x35343f24227850e 0x18c41598425141a) (w 0x258c6b544258c7e 0x1724215814a8fcb 0x9141ae8b470642 0x27142a3819f03f2)) (q (w 0x1f1c3e8812300a6 0x143e083350fca 0x9163e587cd038a 0x51408d8047015d) (w 0x194419481eb0196 0xbcc113820f168e 0x37d2023c63f038a 0x2724023820904fa))))) (q (q (q (q (w 0x11e31f81c505e6 0x94c63e81470ec1 0x30421f804f07ca 0x14c0238c8b1ad6) (w 0x91417980f50246 0x1a3421287c10f0a 0x22d40a881530ef2 0x1431f81c5093e)) (q (w 0x155a023c7b9111e 0x30616182c10542 0x89408f80470f79 0x32e22e87be808f) (w 0x51e3e281458f96 0x902112ce711c99 0x27c11282610baa 0x1a7436d86b50372))) (q (q (w 0xfbc256409f8d46 0x4c02b809f08ee 0x27e3e880c10246 0x6e619f83631c99) (w 0x6046c9856d013d 0x3e400b409f8896 0xafc4ea83630242 0x48c02b81b8802f)) (q (w 0xa7417980f50242 0x27c19a831d002e 0x1f1c0c0888f0f9a 0x18fc0ea87cb0f7e) (w 0x16542cd8599038a 0x2acc1b84017823e 0x5c3dc409f86d6 0x47c2cd8599028e)))) (q (q (q (w 0xe444714017808e 0x1ef2023c18313aa 0x1943c24017802e 0x2d440a881270f7e) (w 0x89e17d8691140a 0x226c42180c11c25 0x271c1dd8d0f0422 0x21c41bd84ad066a)) (q (w 0x7d40b982c10c3a 0x14c5a88e5f06ea 0x127c090812302a2 0x3232060c2fb06be) (w 0xafc10880071cae 0xd4c4e380471a1e 0x1f1c56287c5053a 0x3f463382e90f7e))) (q (q (w 0x127c06080f501f2 0xd7c0e2863f0ada 0x16643dc822705f6 0xdca003c5950b36) (w 0x2d440a8812101ea 0x48a113c6910183 0x7f4029842513e2 0x304347868706ea)) (q (w 0x30617d81c50c7e 0x3043f786990fed 0x2a4c11381c5093e 0x47c24f8017000e) (w 0x5e00a8558800f 0x26dc04f82011ce1 0x3042268ca08183 0x97c6d1411f8a12))))))) (q (q (q (q (q (q (w 0x1e7400387ba844f 0x172c6bf832e800f 0x3fc61080ff10de 0x86418a813e848b) (w 0x33c443082371b06 0xa7c4528d6905be 0x1dec5f0425f81fe 0x22945a7825e86bb)) (q (w 0x33c43dc80ff053e 0xb0a003c0070ada 0x1f8a12fc32d1a6e 0xcb443043739106) (w 0x1e003879c86eb 0x109628483550e91 0x151e6218ba112c9 0x2822030c0610d39))) (q (q (w 0x10fc20b45578c56 0x26141d6858b0b0e 0x18ac328864f0936 0x1ad62ca85490c42) (w 0x36023a4c4cd1859 0x18a431686451402 0x2fe23bcc645155e 0xeb420b47d182ce)) (q (w 0x1fbe0e4893e8fcb 0x1a662cc81c50d31 0x37fa431c16906fd 0x3f4698489b8d36) (w 0x218e3488862916b 0xdc41b5833914e5 0x1b8c36b854691c7 0x24d622a872a8a8f)))) (q (q (q (w 0x253a4b1c4771b11 0x1a4dbc3430346 0x32ec00749f181ca 0x28060b182ff17de) (w 0x163c3f284410a71 0x4d450680450b52 0xfa431f810f039a 0x53a504c4cf093a)) (q (w 0x28245274027804e 0x58c0138a010c5e 0x127424b847f08fa 0x27c400387c5099e) (w 0x125c23f8a00804f 0x1972500c0051122 0x312c50685a90aba 0x4d400781630c7e))) (q (q (w 0x18bc315849d02c6 0x2402504c49708fe 0x240624e8a090046 0x43c0078d650f7d) (w 0x125c23f8a011202 0x1c00280271122 0x1ef2013c7c513e2 0xa6a29dc5010a76)) (q (w 0x23f409a429b938a 0x2406267807f1123 0x240400780751121 0x1c267849708fe) (w 0xd7c013830913e2 0x22440728c5a9123 0x3a448c007099e 0x11fc24e81350046))))) (q (q (q (q (w 0xc22011c4cf092e 0x157443981370d22 0x1d403b8a0d0b52 0x189424e81350046) (w 0x225426784970c5e 0x9c003889113e2 0x140447e85388047 0x39424b846d0956)) (q (w 0x8c07a8007099e 0x133c2a040238f8a 0x21ce0b180278d1a 0xb0a011c0070046) (w 0x1ba44b8489182f6 0x25c61db84949203 0x142432d8a690ef1 0x167462984988ef3))) (q (q (w 0x12524f8c5b7074e 0xa7c66f4a0188fa 0x293e63787c69413 0xdf2534c0ff1411) (w 0x18d253cc2910602 0x2c5c54a8588fa 0xb1616282b70936 0x1f92549c62913c5)) (q (w 0x122e4f1848b0c9e 0x2ff2013c16f004d 0x54409045198a32 0x5f41c8855893c7) (w 0x2d3e2d18bf09567 0x4047428609041d 0x167c2db86290ca2 0x105c2de860c8c13)))) (q (q (q (w 0xb122dec29119c2 0xd4400680c70ec2 0x2eb431a8603056e 0x105a15bc64f08fa) (w 0x190c15b82c591da 0x16f42f2824d0a96 0x24fc1068291093e 0x23435e42b78cc2)) (q (w 0x6f447985a31392 0xbec50289c70d66 0xadc046c2090522 0x9e24f8027127e) (w 0x1dc20dec88b0f69 0x292c1db42098dae 0x3ac182849d0c66 0x25c215bc4cf110a))) (q (q (w 0x1824245435197da 0x1e7c6d787ae876f 0x16f623e8c228917 0x180e0d583c11b09) (w 0x1826267816f0a81 0x1bf2321cc071091 0x3d44ba46bd899e 0x1bf6093812302a2)) (q (w 0x127c0d58a0b1b09 0x72c1f0858e8ec3 0x22b409241cb8be2 0xb4c07f8d69061a) (w 0x20244e386fc8ee3 0x170c31687f70ee2 0x2f8441380690cbe 0x1f8c3da865b0c56)))))) (q (q (q (q (q (w 0x1dc64f188c08dfb 0x290400748ad8fee 0x340451180df14be 0x196c1558c9b19aa) (w 0x1fdc40483ed0602 0x64431682c887db 0x329a180c3010cb6 0x6844ae48f382d2)) (q (w 0x25d617a8b0692e3 0x18ac1a88ce30929 0x19c0f243518cb6 0x39d461e4067945a) (w 0x33ec20b49c98fca 0x282e17d8b3093c7 0x2c841c48d9915ed 0x15140bd8cd914a2))) (q (q (w 0x134e28f84d2945b 0x1ee228fc2911415 0xb641aa4a0b805a 0x292e4e9886510a6) (w 0x28b252fc16b18c5 0x33bc30e84750bae 0x18746ca4a2d90a6 0x214c4cf4b31967e)) (q (w 0x2e9a5a8c4750c8e 0x359424b813508fe 0x301c5054b6789a2 0x373a5c5c7c70f6e) (w 0x75c4eb4b8f89a2 0x32a41e641d79642 0x251c2ba823b0872 0xd54337899905b6)))) (q (q (q (w 0x1424651833d0206 0x1b9402e8dc4973f 0x165c5074ad195a2 0x2e2e4648b8a941f) (w 0x77a5d0c2570169 0x75a5d6c1e51caa 0xa020ebca2b0b9a 0xb43fb428182d6)) (q (w 0x220c5f6c84b180e 0x1a5f7c7bd0f6e 0x118c42387950502 0x191428488491382) (w 0xa043c44bf18cb6 0x1fd44f38463000e 0xcd43348bf1180e 0x196c32285090cda))) (q (q (w 0x2e2c5f787b7005a 0x2fbe6a985c88f13 0x1fd23c4c7890f79 0x2fc613788491122) (w 0x1ec25fec88b10a1 0x347c393448b8916 0x27e1b8809f0bfe 0x27c3f0802d17e1)) (q (w 0x14241b88d27199a 0x2fc601687f4813f 0x308650588910f8d 0x2fb632d864d17d9) (w 0x2ac4467823f0c01 0x2fb65f687b6985b 0x30f64248c0717e1 0x328456486db157d))))) (q (q (q (q (w 0x251c255803b023e 0x11744e08d2f08ea 0x19b44588361187a 0x349c666865b0c8a) (w 0x1404f82590a62 0x2fb42848a470f6e 0x19b41b18c20813f 0x27c284865b0c8a)) (q (w 0x2e2c3c487b717da 0x47e5c587ca813f 0xd123c4c88b0f99 0xc7e48789c1063e) (w 0x243c6f68a4d1381 0x19144d54a4d881e 0x270430a82d69357 0x2afe2368bbc85af))) (q (q (w 0x2ef64e0861510a5 0x2fb61d384d10929 0xcd414087991a26 0x196c31586450cda) (w 0x299c56f8e6a9843 0x201c32f85c3138e 0xae4003884d14d2 0x14246108bf10f66)) (q (w 0x2e2c04f87890f6e 0x2fb4140878e9717 0x1a140c65b0c56 0xcd414087c9005a) (w 0x196c32289c10cda 0x27c5c5845d08c6 0x3212140c7890a12 0x1c3418f4b8b839a)))) (q (q (q (w 0x72c20b4bed94ee 0x6ac6f641cb801e 0xa0614087bc97e3 0x1ce43938b5108cd) (w 0xdac693831d199a 0x14241b8826304da 0x30866ee8a2a96a3 0x22c43dd87790f91)) (q (w 0x196c59286450b9a 0xa0408f87890a12 0x28aa04fc7c5013e 0x347208fc9c11356) (w 0x17342a281a71a3e 0x1de62e68d468503 0x308c24d84d10851 0x7ac0a7865d0c56))) (q (q (w 0x1c22214c0e502c2 0x3fc18f81b50db2 0x243c65583c9046e 0x26ae2e6891313ae) (w 0x8840788379131d 0x214c4d38b2e86f3 0x39c44cf87390d46 0xcfc3238157065a)) (q (w 0x11d425580f914ea 0x269e34787bc931f 0x53a592c527013e 0x2d9a42fc85f1706) (w 0x2afe2688497157e 0x38525c1c0eb0f71 0x10a43de4c23893e 0x2f5c0904c3d964a))))))))) (q (q (q (q (q (q (q (q (w 0x173c1e388809897 0x149c554809e98a7 0x2cd457c855a9553 0x2bd44dd839102fa) (w 0x26ee697853102aa 0x5ec66c84231641 0x2a3400387f5109a 0x349c0a881550f32)) (q (w 0x2c9461e87b30f6e 0x187c10b895c8847 0x5ec2a28b210aea 0x2d5c00387f5109a) (w 0x12ac11f80ff100e 0x191c53a8d1f128e 0x333421189bb08ea 0x1edc61e80050f66))) (q (q (w 0x1fca10bcb251552 0x1c38581d7120a 0x30f4554821706f2 0x149c04f87b7164a) (w 0x69c5f642178f7a 0x17345348ded1a3e 0x212c00387f1108e 0x204c3d7868706f2)) (q (w 0x2c9461e82171092 0x308c293809f0f6e 0x1ee210bc527013e 0xfa472788e710be) (w 0x1d940a8815915ea 0x1469786f50a62 0xde62fd87b7042e 0x3952211c6830f99)))) (q (q (q (w 0x37143bb81df0dba 0x22c44cf85db02ee 0x2f40be86e48e17 0x15142ba861f03be) (w 0xd941b188910e16 0x22c425584a90076 0xfbc71946e5867e 0x38dc650470b90a6)) (q (w 0xcfc5a88e7106c2 0x39643dc47998a62 0x22c4372870b0f32 0x291c3238a751a3e) (w 0x12a4255803b0846 0x149c04f837908ea 0xde62fd87b7042e 0x5dc3098545133d))) (q (q (w 0x107c20d85550ab6 0x1edc10b83790846 0xde6293809f0bf6 0x10c421a88a7128d) (w 0x27c34183790f9a 0x39411543798a4e 0x229e4738e5a8847 0x5dc5908ca1154d)) (q (w 0x180411f875d1592 0x12ac32e803b0b56 0xdbc23a83150952 0x142978d2f1542) (w 0x1d72482c45d04de 0x14453865d0b56 0x1f2c2318e790c9a 0x149c04f835f0d2a))))) (q (q (q (q (w 0xde63db821706f2 0x229e24f86831a1d 0x251e4c882371ce1 0x39e44a388e70455) (w 0x9bc2318aa106de 0x141c00287270f96 0x229c34a864d0a06 0x27c10b835f0f6e)) (q (w 0x29a61bc852d0a4e 0x229c53484570f95 0xde6293809f06f2 0x217a453cc4b081d) (w 0xfa472787a101e2 0x14c40a8815908ce 0x1bd469787330eca 0x1edc10b80051376))) (q (q (w 0x1e72233c5fb06f2 0x1c2c3e6473386f2 0x394c5ac470b8952 0x1e64568861f0a8a) (w 0x291c53a8d1f04b2 0x3fc07c870b0f9a 0xec29884e30e66 0x119c23a84a90956)) (q (w 0x17ec293809f0d06 0x347a385c7b7042e 0x291c3238a750dca 0x11d438581570f6a) (w 0xde43db821708ce 0x149c04f86830bf6 0x1a0c66687cc88cf 0x119e2338527013e)))) (q (q (q (w 0x1d7a372c0f114ad 0x1b943d0841f0836 0x119c693815102ae 0xde43db821706be) (w 0x1b9658c88a688cf 0x5cc0bd8a9d0fed 0x107c20d855a8e17 0x55c372870b0e67)) (q (w 0x142428385030f6a 0x149c04f868308ce 0xde43db821706be 0x14c23afc7cb08cf) (w 0xde43af8c91120a 0x1a5432686610f6e 0x27c10b835f08ce 0x11343e5475f8a4e))) (q (q (w 0x55c22b87b28f33 0x85c3cc875f1a4e 0x1b923afc46706f2 0x2d82372c7b302ae) (w 0x251c58b83330b5e 0x1bd439387150df6 0xc5428185071aba 0xdbc3ce8b3508ba)) (q (w 0xde4372826f1542 0x1edc10b84670a0e 0x14b4002875f0a06 0x2a743fa43338ebe) (w 0xd7c399817302f6 0xde4233833308ae 0x85e3e382170f6e 0x2d42199c1571575)))))) (q (q (q (q (q (w 0x3f40ab8ccd131e 0xde628484750956 0x37b44878237063d 0x2ce42e5860a863f) (w 0x16dc2c885490336 0x19a411f85da8337 0x26ca233c61506aa 0x39424e46e5964a)) (q (w 0x1d7e1d3873389a2 0x1c07f8b570ff5 0x10023ccc8230f4e 0xaf42c981730966) (w 0x2f741f944b3874e 0x1e8642983c108da 0x293242fc0e5157d 0x17345f888551a3e))) (q (q (w 0x24163af8826914f 0x1b944a3c75f0f7d 0x185445349bb842e 0x229e22b85091382) (w 0x12ac003846d1595 0x142445387991046 0x1f54413882509b2 0x27c3478687093e)) (q (w 0x2bc404f47998a4e 0x1c3e44a4d8a4e 0x11b465684aa94af 0x295c0788b570936) (w 0xe9c3db88a70f3a 0x1b943cc8a4d1552 0x1a1c68789bb042e 0x1ef4293809f093e)))) (q (q (q (w 0x186473484ae8dcb 0x27a3ccc8530782 0x376a453c527167a 0x1f7c458819b0572) (w 0x38a41b849bb8fc6 0x26ec3e6899f04c6 0x138c254885307de 0x142248d2f08ea)) (q (w 0x27c1af8695042e 0x1b942988d270a4e 0x15d42b78e029377 0x66c5a8882306c2) (w 0x347c72484a90fd2 0x1fec23a84e314ea 0x24146668b9f1a5e 0x14c469389bb0faa))) (q (q (w 0x229c34a8217000a 0x149c04f86e506be 0x32c24f88a71a1e 0x16220cdc2170ebe) (w 0x3842453c591039a 0x2f5c0b98b9700ba 0x99430c80fd01fe 0x209c25484af074e)) (q (w 0x112421886d30f6a 0x34bc3a1874d199a 0x996693800509fa 0x172c3d188a7001d) (w 0x22c461889a90f62 0x1e9c3da88531a3e 0x325c565474388ea 0xccc41383790fd2))))) (q (q (q (q (w 0x149c24f84d90e86 0x12a41dd84e30b6e 0x996298826508ea 0x158c1bcc6290cb9) (w 0x99426cc3a70b3a 0x1edc3e586830b6e 0x66c10b8527013e 0x378403542658dca)) (q (w 0x78c0ef80130432 0x1e9c25987b10aea 0x17400d406b8776 0x1a6c1cc821d0432) (w 0xd2c38387130dbe 0x8fc03580f901fe 0x12a42d5803b0c02 0xc5423a865d0956))) (q (q (w 0x9bc550836f1a5e 0x1a54330864d0f6e 0x17ec22e8463089a 0x142988d2704ca) (w 0x85c2a68527013e 0x6e0cd86e506be 0x14243da8abb104d 0x1f2c34185b709b2)) (q (w 0x18040d58d0480d7 0x1c343ba834b03be 0x1c9c1008219043e 0x115c18a8c2d14ee) (w 0x1ac1378aa106de 0x142428385030f6e 0x149c04f819b0036 0x6e37282170a9a)))) (q (q (q (w 0x1f22035c35510a5 0x29cc0f2817317a2 0xf041f787cd148e 0x1841f9419b8b6e) (w 0x11dc24d83850786 0x3940cd84a908da 0x112422987270e56 0x1a0c10b87b70dca)) (q (w 0x26e2030c527013e 0x5cc5e888051c92 0x1ddc36e81bb03be 0xcfc1b285db1c3e) (w 0x19b433488b1133e 0xec429840d0b6e 0x191c23a84a90956 0x6c10b80610f9a))) (q (q (w 0x27c34187b70dca 0x27c2030c7bf0a4e 0x85c03084d101ca 0x11744a340618f96) (w 0x6c648821700c2 0x6e00d852d0dca 0xaac3108a411445 0x6c183895e80c3)) (q (w 0x1f220cdc429013f 0x1f3210bc7bb0d32 0x8ec2a3421d84f2 0x259419e832d0cde) (w 0x176a132ca4710c2 0x214c6ab81b70412 0x19bc1aa81030476 0x1ef419e89371b22))))))) (q (q (q (q (q (q (w 0x17ec0cd801b03aa 0x2e7c3de4103843a 0x17ec0cd821d0206 0xe423b8e3e8207) (w 0x274c429879910ca 0x1b543a284fc860f 0xd2e429879908ea 0x1caa1ccc6830f11)) (q (w 0x185423a86d71b7e 0x85a1e1c8530f32 0x6c0ea821d060e 0xc1e0818217823a) (w 0x1cdc7388b9b165d 0x1adc35d86a50dbe 0x187c2b7899e87df 0xfbc08280bd04be))) (q (q (w 0x12ac254833f0076 0x11d43238a751a3e 0x4743de8a471a5e 0x349c2988ccd0bf6) (w 0xfbe11087b8820b 0x754002810511d2 0xc1c081819b0036 0x217c3df4103843a)) (q (w 0xc1c0818151020b 0x4120cdc9b30207 0x66c08187cb1cf6 0x39449081388207) (w 0x66e3478c2a820b 0x99204fc09f0f79 0xd543a042659496 0x389c19e8265084a)))) (q (q (q (w 0x7542cf836d013e 0x26cc1f481030036 0x101a04fc9b3042e 0xe9c268808b0b42) (w 0x40c00d87bf042f 0x167c0cd409f813e 0x232c63d41038b6e 0x1fea0cdc8070fea)) (q (w 0x39e4211426598f6 0x8744d9430788c6 0x1f2a10ec09f0a12 0x1d7c3268279060e) (w 0x127c687821d0f7e 0x17c678409f813e 0x87601e83c11a5a 0x2fca183c09f0f39))) (q (q (w 0xdb673f830701fe 0x15d42338209036d 0x7543e68cab0872 0x12bc01e84ab0036) (w 0x1c8c36d420981fe 0x2f544e081b7079a 0x185410e82090f9a 0x12bc2558237007a)) (q (w 0x75464c8c7f12c6 0xc1c07f836d0036 0x8261b6849f1a1e 0x168c49f89150d65) (w 0x40e081868f0522 0x6842b98b990dfd 0x16841d38400843b 0xdc415d8b2086db))))) (q (q (q (q (w 0x8821e6c5ff0bfa 0x2d3c65b440d85ee 0xf0c49f82910ff6 0x20243fc88071666) (w 0x1f32211cd2703aa 0x82400d81d50786 0x1ef408187be8787 0x39fc2118d270786)) (q (w 0x40e3e5801b0412 0x17343838d1f0ded 0x11343e683c3863e 0x39fc1048d270206) (w 0x40c04f8a568207 0x108e10487ba8207 0x186423a8b971a5d 0x10e613c87ca8853))) (q (q (w 0x119e25484751a5d 0x34f2259ccad060d 0xd5c6d1821104c2 0xf342bc821d066a) (w 0x34bc271861f0542 0x2241b687c70a8a 0x11340ea87bf0f0a 0x6c00284a50776)) (q (w 0x3f407a84630412 0x11346938467060e 0x14c41a581210966 0x6c0ea8209060e) (w 0x1ee40818439000a 0x3934639860a843b 0xcfc2e5837104ae 0x34bc53a8d1f131e)))) (q (q (q (w 0x201c3fd8ccd0b46 0x48407e8d271012 0x75400285310696 0x167c2db860a879b) (w 0xdc412b8e4d1042 0x347c4c7833f0b96 0x34bc07e882714ea 0x141e38d270242)) (q (w 0xcfc72644398a62 0x1f343e38a75131e 0x49c0c1801688cf 0x79c3118c6a802f) (w 0xdb42b5856303de 0x168c23385b7074e 0x3f41e680f50872 0xd2c0908d2f0776))) (q (q (w 0x349c00d81d50412 0x141e383070a62 0x27043e640fd8f96 0x12a407e8d2f09c6) (w 0x349c002842910aa 0x40c10e87b90a62 0x3f604f80070f92 0x2f5c00987571cd1)) (q (w 0x1b740908127094e 0x40c2818a768207 0x14241cc87ca8207 0x3f424f8d0f01fa) (w 0x6c0ea810283cf 0x79c18380fd0412 0x27c00387c90f72 0x326c3478a7881fb)))))) (q (q (q (q (q (w 0x5cc1c288f48207 0x19742d58b210aaa 0x168449641e78a8a 0x3f42068422843b) (w 0x55c73f40fd8036 0x1f2a1a5c30701fa 0x1ef40a882fb1206 0xc1c07e81570036)) (q (w 0x2b144c343998846 0xbec16b83cd8f36 0xe436c81b48853 0x37b46558af30e12) (w 0x1a542e6811f063e 0xe642fd84291032 0x6c0ea85270696 0x5540ab81510412))) (q (q (w 0xd2e211830701fa 0x39fc40c82fb0799 0x1f221ccc1510a12 0x6c00383990696) (w 0x5540ab8209013e 0x1034211830701fa 0x100a00dc01b0846 0x22c61483a71c2e)) (q (w 0x183a04fc8e509a2 0x1a07ec93f04fe 0x27e15e809f0322 0x1e8c3d88d750f5d) (w 0xb2104c7a70f3e 0x301c3e343078d1a 0xd2e3db87b90d1a 0x1f121ccc3c112ed)))) (q (q (q (w 0x5cc2ab43cd8036 0x79e2a28b0103ce 0xf3462f834b0799 0x29943538e088697) (w 0x27f46e28391172e 0xe4620d85451b96 0xf34346802d0695 0x220c3ed87e28697)) (q (w 0x2c0a211c7e10fba 0x10a640b88130fb6 0x212a21cc6430fe9 0x1f1a233c7f7180e) (w 0x10e423384a58fb6 0x2082214c4291106 0x10a4233c7e9180e 0x1fcc60388468853))) (q (q (w 0x10a63db834b0852 0x2ef42808e430a79 0x6c30487b30dfa 0x18243d344b39106) (w 0x222460244b38966 0x15f42a181ad081e 0xe1420d844b19da 0x347c1e0839919ca)) (q (w 0x99c10344d18b9a 0x47c18f81a70c92 0x1efa18fcded1382 0x47437e87cb09a2) (w 0x2ef2259c8830966 0x12cc3de44d18a76 0xd2c2d384290f92 0x1ef2214c7b7079a))))) (q (q (q (q (w 0xf3421484b38d22 0x108e21187d48853 0x202440381d71005 0x3fc3bc882689b3) (w 0x108c26c87610c06 0x220c53582f50412 0x18ac442865f0b56 0x8261a583cd1406)) (q (w 0x28dc19a81710701 0x1734515866b04ae 0xb1c1bf4423911a 0x2aec1c281510ace) (w 0x135a1bfc8e10732 0x19ac51f833502e2 0xdfc41385cd1456 0x302c3e587b70846))) (q (q (w 0x191444185a70412 0x18ac442865f0b56 0xd2c1e684291406 0xbd46b888048413) (w 0x1ec441187df14d6 0xf34501862b110a 0x3d44e38aa286ff 0x170c6b88123100a)) (q (w 0x208c3d8806906fe 0x18ac44282090fbe 0xf34501865f0c42 0x126a104c7bd0852) (w 0xe641c28567058e 0xbcc17c86250f4a 0x684335833505d2 0x3d440986130a86)))) (q (q (q (w 0x26fc3ed8ced0afa 0xf0470e87f90556 0x205440b880b0b9a 0x8243488e130fa6) (w 0xd2c2d3801b0852 0x222c3f14209879a 0x1f543f087dd0fb6 0x1f6c0de437f8696)) (q (w 0x119c35e87af0f66 0x21241c88bfc837b 0xe7c0bd87b88723 0x6b400c86a70e36) (w 0xe4413781e303ca 0x1a467283990836 0xdfc0de8467000a 0x6f610483cd0696))) (q (q (w 0xdfe07584cf0ef9 0x1e720dec02d0379 0x5e46e043918d7a 0x26f40f287b9035a) (w 0xe6420d87cb04de 0x1467287b700d2 0x8240de83910a9a 0xb43df834b079a)) (q (w 0x1f7448987e2805b 0x340c57b41bd8fc2 0x34ac286866715f2 0x33bc5168b210712) (w 0x2124428817b19b2 0x36846a543898fea 0x5ec5598b210b5e 0x212c3fb89910a8a)))))))) (q (q (q (q (q (q (w 0xf040de8389094a 0xd2c01686850412 0x17346e64389879a 0x25740bd8c530502) (w 0x1fa4410882704de 0xd2c1c487d5104a 0xf3401686850412 0x1a438581e48503)) (q (w 0x35d44048d0d0f6a 0x1f2c137835f1096 0xf040de82090502 0xd2c1e6802d0d0a) (w 0x86c6d587ae8713 0x200c20f8ab11a1a 0x1f6c2258a2b1a3e 0x9bc1c48d970b9a))) (q (q (w 0xd2c1e081bd0f96 0xf3401686850412 0x373437041bd8502 0x244c2bc8d1f0503) (w 0x17340eb85af0b5a 0x209441088270a8a 0x8241a581bd0faa 0x6f61e6802d0d0a)) (q (w 0x1b54515841f0ded 0xe2669e81b504d6 0x21b419c833f067a 0x15f468f86130072) (w 0x112c2e68ced137e 0xe461e087e10fc6 0x18640b68c6d10a5 0x108e2308ced0f36)))) (q (q (q (w 0x11d423b8b1307f5 0x214c43287a10c32 0x1e6c0b685390a02 0x108c2e7845508c2) (w 0x646e043fb899e 0x26f40f28455035a 0xe6667280690732 0x9bc1cc83fb0f69)) (q (w 0xfee2a6800510a2 0x2ac4363821f02b5 0x118468f841f081e 0x112c2e68a2b0732) (w 0xe441fd87cb04de 0x1534342801b000a 0xdc405481e482b7 0x1cd410f821b08ca))) (q (q (w 0x107c67486f71562 0x17341378d1f1456 0x1f5441288270153 0x1a140de854d02b6) (w 0xf341a5801b005a 0x1192016c7c90412 0x1bdc18e87351492 0x18042d785ad0e4e)) (q (w 0x1d3c18d84a082b7 0x16b437083c30c92 0x29c44eb8d1f0b5e 0x384c2e681d71226) (w 0x7920decc530a8a 0x1bdc10d87351baa 0x28ac20f8ce91562 0x1822104c5cd1a3e))))) (q (q (q (q (w 0x205c3d9831b8d22 0x204c30487ae8723 0xf0e304879c8733 0xf0c3d2837f0fcd) (w 0x1f9a1bfc399180e 0x34343a783151122 0x275c68f87f90dc2 0x16bc2d6891314e2)) (q (w 0x1e9440985cd03ae 0xe441bf86911c26 0x301c46541d78036 0xdfe00288490f66) (w 0x244c00783bb171d 0x146b2887f01b2 0x47a1c8c4cd0efa 0xe443da811f983a))) (q (q (w 0xdfc1378c07111e 0x1eba1bfc4cd0efa 0x13343be837f01ca 0x1edc1e681d70b4a) (w 0x1cca1bfc34b005a 0x34343fa8cd9070a 0x1ecc4288d97100e 0x101a1c8c1d71092)) (q (w 0x33640f2838500a6 0xa021ccc4cd02f6 0x275c68f85af0b5a 0x279c140ca2b1226) (w 0x2caa1e1c26f0fee 0x18ac1c283fb918a 0x13340758885093a 0x1ed42e682808847)))) (q (q (q (w 0xb41cc83c30846 0x9bc1e686850696 0x24845b342818f6e 0x365c07281631006) (w 0xa043d7884b1aca 0x75c1bf86850722 0x169401683cd0f6e 0x129c18f41d78696)) (q (w 0x275c08f81db0246 0x1f342e6891314e2 0xb426687b71cfe 0xd2c1e681d70f96) (w 0x6f440941db8f8e 0x6c0ed8691102e 0x6f61e687b70696 0x9bc447811f0f99))) (q (q (w 0x1f2a08fc4cd0f96 0x3c40f341db8696 0xe641e1835f023a 0x16940eb811f0d0a) (w 0x9bc1e6834b005a 0x75e3db81bd03b6 0x76c0eb80a91095 0x6c0de811f0d0a)) (q (w 0x1edc1a5802d07d2 0x1af43d240a9879a 0x12cc1ae411f9106 0xf341ae80a8837b) (w 0x1ccc3d941d7805a 0x24143da41db874e 0x231451541e787d2 0x1ed20f3c26f03ce)))))) (q (q (q (q (w 0x79c0ed428190fe 0x76e0de8be10c56 0x1f2c13782090f99 0x6f40eb868503b6) (w 0x1edc1e680a90a9a 0xb41f4834b0036 0xc6c3de402d8f92 0x23ca054c79d079a)) (q (w 0x1eea0decd69066a 0x75e0de87cd0a3e 0x95422186c30a79 0x24fc01381a10bd6) (w 0x3fc6b482df066a 0xae4148801b053e 0x24fc04687ba804f 0x9c15c811d093e))) (q (q (w 0x22fc3dc402783ae 0xf34054802d004e 0x9e3de801b0b62 0x201a046c6910379) (w 0x36c40dec7fb0fb6 0x1fd2046c08d0f9a 0x1dc40ebc7e90fb6 0x76e44180ff115a)) (q (w 0x3a0f3c69107d9 0x335450180df00c2 0xbd45678c9b1a02 0x76c0f381bd03ae) (w 0x1f1c1e68883011a 0x26ac253891280c3 0x2b8c0ea87cb0242 0x1a44266854102a2)))) (q (q (q (w 0xb41e687c700c2 0x9e3de80270152 0x39424b862b0455 0x21cc267801b11fa) (w 0x129c2bb4061879a 0x1843ce408d8c26 0x6f671c83cc8153 0x34f46da826b1455)) (q (w 0x314c4eb8d1f0792 0xcfc19c85cd1226 0xcf4718832e83af 0x185c6ca41db81fe) (w 0x275c44086690792 0x12a20f3c33f0672 0x8262ba84af1662 0x22041e481811a79))) (q (q (w 0xcfc19c866713ae 0x2cfc07c89408457 0x266448b85d91ab2 0x26644ea866f148e) (w 0x11dc6ac895a84ab 0x89218fc4ab10e2 0xf2418f80f90d46 0x76c0f382090af6)) (q (w 0x3e619f83390a8a 0x3e400081b9002d 0x3e62a281db0456 0x4820dcc7d10f09) (w 0x191415d861f0946 0x2c7c195865b1302 0x79e2a2836f06d6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,127005673848919),(11,3726683684792017559557),(13,14294982743),(15,101167217582213),(17,8523409189080039948375),(19,8486529211726335500352),(22,126458132758615),(35,55530236583941),(36,13825794191),(38,7969822193993922060423),(48,125358621007959),(51,72542928559133546862944292),(53,4685936917166730846270),(70,4538394494722785337367),(73,8412530502476195242009),(79,70126220964851972092272727),(84,125358620467224),(86,7047444454062500708488),(96,14905541230836763238432),(98,108312298430598),(101,13422698593),(103,100067639189659),(104,117661972979867),(116,65289853400911829846261893),(124,2576121065840441903684756208680985),(126,1153054011329142953),(128,1044961022799356073),(129,1085473625350774953),(130,65289853400928322722005124),(143,9445881507353622741016),(159,30829748429675369062522886),(162,16107765857),(163,16107962568),(166,119859251028101),(173,172882219972592350683258896304517604048921),(192,55529699713069),(205,594280436095844078706936430644),(220,132506252460048),(222,14295220311),(229,609136323133400058282623778948),(233,1035927981732978822),(235,2576145825246207129011924630945832),(237,4685936913316963606553),(243,2854635598530521687315932739268002515458981913),(245,1080994217998942356),(248,1153053461304311956),(249,140749837869204),(257,74357830281905344559308966),(259,175375997321260),(267,1031441426146467993),(270,8449626716386238996644),(272,14295695541),(273,1933531),(274,14905424110857367175174),(275,3578961118363446878225),(284,30239925592079),(286,972894631259349140),(290,70126220505415531538866201),(298,2576121065840700257182080060268569),(300,571992889958408224),(301,869294244891926676),(303,35737685041184),(306,69218382685811455291883574),(308,490925348289396781),(312,137455128584417),(316,2089201),(320,9371617095063800545304),(325,106115355779217),(326,132504104681649),(333,9372026958920956649616),(340,572024780225306694),(346,1108009767241474195),(347,564568667850718547932641304729),(350,1040457422299799716),(354,140753663377614),(362,572019282331172911),(363,55617339782623201728381015),(371,105014636109975),(372,855785096552431766),(376,1148540514956067020),(384,1153047411641721001),(385,16846012620),(387,132506252386485),(397,123709353894041),(398,1819524072808636460),(402,74357498236005667501957255),(403,1108009767241474203),(409,436889300391763993),(420,311980235037594166445973274646),(423,140200686117036),(424,1153046863429673160),(426,69825297276990),(427,140200551833772),(429,9445881505702946971827),(430,1153047413789466825),(438,8449568162993812086920),(441,106114147401768),(442,35737819324461),(443,596757224935094164644416766128),(444,1933539),(452,1416251144852178889406417382763994098576973830),(455,123708011520153),(458,10773348929249242054660),(475,9445863501752281243817),(478,69218419628845790044422168),(486,15034130519),(489,9076883578784056991945),(495,8191327264457945718919),(499,1035941177416278183),(501,869299194036617361),(503,14295695412),(508,4685909891720541642777),(509,137445866512452),(518,117110270763177),(519,224306412503116),(521,1144037465621381325),(530,70126220505421030774784055),(540,9445813955006265425961),(567,17181294764),(572,15052948535398095282194),(579,619039843447665090482360770743),(581,69521647099827096631287832),(588,8449581680390569533588),(601,17248821312),(603,999917878962077846),(606,1013428127551529110),(616,4564076997164695711884564700405824),(617,140203236532431),(618,70126147164364328548991125),(631,328789163828887559),(638,191321265094740),(650,9076653868811559428119),(652,77380661420846272550281435),(666,137454054793377),(669,1013428673682595904),(671,9445746397715736240273),(679,4501496501875354517541),(680,454917993894920229),(708,1071984270166769830),(710,572019282331312175),(728,141303418191936),(734,120411020501145),(738,8449626711987856973988),(744,508963389318815791),(750,463926292661289037),(756,9445881516150320717996),(771,65289410679057909309046918),(775,9445818460808339128495),(797,9408965508355497320620),(805,441397847553171506),(829,1153061708849864894),(830,633902378359595187678180262094),(831,247615211824333214722378235908),(837,1148541614467588279),(843,213856219611140),(845,216055242866692),(846,218254266122244),(847,1153027619828392103),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,959366236768223379),(853,21761550277852453192908804),(854,3252489),(855,3318025),(856,37936372719621),(858,75868618608021458725970068),(860,3252503),(862,140752589594777),(863,3350807),(864,69825297080375),(867,3350817),(869,3219749),(870,3252517),(871,2662693),(872,62129655373872),(873,3186983),(875,3252519),(876,3285287),(878,3350823),(879,216057927548972),(881,217707194990636),(883,222105241501740),(884,224854020571180),(885,33852284393686771224117264),(889,1040433780786299047),(890,213861052039244),(891,216060075294796),(892,432396697558696012),(895,9408695262138332397718),(898,3350845),(903,4665489063924366747346849066451097),(906,3252549),(907,40133852315655),(908,3318085),(910,3187015),(912,3252551),(913,3318087),(915,222657145061452),(916,14942268070955837972498),(917,217709342736460),(918,14757823148216879308818),(919,3763586205431351590988),(920,224307217989731),(924,3318097),(926,216060880781411),(927,30226281806193013062418436),(932,1031448024021803156),(933,3318109),(935,69826370846779),(938,3318111),(941,3219821),(942,59380406329385),(943,125908377215129),(945,2213848004917117108228),(947,2213848004917117394950),(948,3285357),(949,13466573575556983988228),(953,8560329705973257527462),(957,2097363),(959,9408668240540568223894),(960,117108257235078),(999,100066363367449),(1000,132506252460177),(1005,4685981958111746515017),(1010,1031444175731146949),(1015,1153054011261640871),(1067,101167217877125),(1068,9076653869361651949718),(1069,8855265917229165969556),(1070,74356280539203979342659716),(1072,4026982453),(1073,15101075640),(1074,463922444504735766),(1075,314454301432251563378183651334),(1076,1071984270166614182),(1077,47832447057945),(1078,572024230469492798),(1079,572017629976780822),(1082,34088551882774),(1083,9445881489759894175917),(1084,5192893615759873407663182630666416),(1085,7969952822025367224453),(1086,968391031363379333),(1089,2089153),(1090,1013427028241064089),(1091,192970331111500),(1093,2097407),(1095,2089185),(1097,977365238222078024),(1098,123705863905344),(1099,55531042054180),(1100,85222285688964),(1101,252556090025577527100190015492),(1102,74355727132375418844422291),(1103,833201119059836952),(1104,74357498236005668642955430),(1105,8523364151435908554902),(1106,3691421732),(1108,833265441161150488),(1109,972894631594926281),(1111,8449622213886123122823),(1112,572024229194113079),(1113,10805780544),(1114,391835709717291015),(1115,3172948079714691497988),(1116,106115355779241),(1117,106115288473640),(1118,30240126607365),(1120,1013416031178530976),(1121,631405037375556267319692230688),(1123,7379386762146062336052),(1124,17181843685),(1126,141303418437728),(1127,3320765255823988736044),(1128,7932928714643804070023),(1129,12349513875),(1130,117110337872019),(1131,9445818439365110988969),(1132,968384434159108228),(1133,123709488275604),(1134,9408695262688423854230),(1135,69825632911422),(1136,2097379),(1137,14905541204448148529184),(1138,8560329707623531487365),(1139,84122639433780),(1141,105015844151461),(1142,17181843661),(1143,972894631259349139),(1144,571992890495336480),(1147,30829748465705265861550086),(1148,56631627382820),(1149,88255274473445787856863236),(1150,10805780576),(1151,2097261),(1152,33854018585804027250196524),(1155,65289927250955564112724121),(1156,123709756727450),(1157,9076626847212990808115),(1158,5704810547),(1159,572019281996005438),(1160,137453853434003),(1161,572019281996062790),(1164,118207768879236),(1165,84122774044758),(1166,7932928714643804045462),(1167,101167352160404),(1168,100615582834820),(1169,72845197092194933510815880),(1170,1153027619828400281),(1171,64987179116064012466552977),(1172,571992890495352870),(1173,7969822190145161461893),(1175,5570527285),(1176,201766424133708),(1177,33854018585810625662386222),(1178,1783487580886122569),(1180,572008834085085222),(1181,38387195238940657437827113),(1182,1148553160883445982),(1183,17181843630),(1185,32989040255012),(1186,1130533264211607716),(1188,1044961022799618249),(1189,1044961022799618212),(1190,1108009767241474226),(1191,34088551882790),(1192,923325894273122440),(1193,454910296507981865),(1194,59380406575172),(1195,6778691661),(1196,1040455223679312073),(1198,454892702644117542),(1200,101167352160389),(1202,571992890495377446),(1203,1108009767845642418),(1204,191321466445903),(1205,8412616123095850721344),(1206,76772250349281104523329560),(1207,508942494772543496),(1208,752156666665238569),(1209,50583239565348),(1210,8412728713642868383912),(1211,328801260268757017),(1212,8412616116498780954676),(1213,38085258954455229361668140),(1214,10133700633),(1215,8412616117598292582454),(1217,101167352160420),(1218,1040433780048076967),(1220,553978492522766369),(1221,495452588020785190),(1222,10804731912),(1224,4169419059958408093734),(1225,46733808017444),(1226,87970863521925),(1227,1819489987813892140),(1228,69825297104947),(1229,247720521641435143),(1230,77380661402831324217589934),(1231,314473646348514927369418973228),(1232,30240126844950),(1233,8560320698775009263749),(1234,3726571094801937383449),(1235,17248952384),(1236,125908578640005),(1238,14905478154053499658272),(1239,999917329071923353),(1240,292766963879641105),(1241,16106922057),(1242,572019281391763503),(1243,571987392802971689),(1246,328789163828887577),(1247,495452589698629654),(1248,572024230469492830),(1249,9372026958920956649640),(1250,139650863194285),(1251,106115691372716),(1252,9445764409915222958286),(1253,77077544414117043620905126),(1254,74357239914028594649227462),(1255,1148538315932745878),(1256,972895730301067411),(1258,55528894382085),(1259,60480052568102),(1260,179776191578188),(1261,1026923531727184040),(1262,9076694401758298259591),(1263,1144046262788087982),(1264,38387490413869084560539692),(1265,1153058958930034894),(1266,8781695141208258961583),(1268,65289927228437014676447380),(1269,288263915149049893),(1270,9445746394417134690464),(1271,288265014862004261),(1273,1148550411030552766),(1274,7969822190145161576581),(1275,101167217803417),(1276,138001058799764),(1277,8523251547150365376687),(1279,56630687752199),(1280,120411020501188),(1281,16779059393),(1282,1013416031379972241),(1283,9408708773487305965734),(1284,463901001746030614),(1285,17181614132),(1286,9076843046387410083975),(1287,9445818460256972906672),(1288,124806919266468),(1289,77380661420849018577494191),(1290,8302021240249378193558),(1291,9408852906269715513494),(1292,8892371100950437871782),(1293,8523224525002509566087),(1294,1031424932129742981),(1295,9076874545743393079471),(1296,9076626847213997645974),(1298,8523251547150365401238),(1299,8560329700475900330119),(1300,74356059178275094828253334),(1301,572019282331623472),(1303,90720447922309),(1304,56631627399206),(1305,1933435),(1306,17181286565),(1308,68009936571616385723310228),(1309,8892371093802672259207),(1310,6494006103054195196039),(1313,8892375604550803497161),(1314,9076870068535266418886),(1315,69825297129531),(1316,508942496181723153),(1319,125348016988201),(1320,454896551270432809),(1321,27203708975708466122588185),(1322,101167217918085),(1324,2361467000100808409132),(1325,3136320334185749331972),(1326,1080994217999302821),(1327,1085473625350545553),(1328,9076766467046702309459),(1329,46733808074805),(1331,53329065615377),(1333,1153046861281927336),(1334,10805764121),(1335,1787959290313760772),(1337,1819489987478298665),(1338,69825498669118),(1339,224307956162650),(1341,1837538474539622462),(1342,53332421550148),(1343,4685972948162437439538),(1344,140749636403348),(1345,12147925126),(1346,9224480046622621474994),(1347,15053115183429459910750),(1348,118211795820692),(1349,1933491),(1351,9261373529272213880982),(1352,69822679752751),(1353,140753663467747),(1354,463926292258414633),(1355,3173083187703512612868),(1356,4648863265240792809516),(1357,7969925795479465033863),(1359,69827176439887),(1360,508942496047636512),(1362,106115154485412),(1365,106115288703030),(1366,572010485097603104),(1367,105011884277854),(1368,4021840617514677665836),(1370,35738087759922),(1371,30238717452307),(1372,972895727079120967),(1373,40134926139417),(1374,34088551653395),(1376,6443229277),(1377,288263915149049900),(1378,106115690905654),(1379,8892375605650314944687),(1380,274751466596843564),(1382,4685936903971114770473),(1383,106115154485396),(1385,463924642386993193),(1386,9445602261634725052591),(1387,122604070322238),(1388,140202632290487),(1389,117110136283270),(1390,118209782145156),(1391,12953329680),(1392,118211795820725),(1394,1040453574143418569),(1395,4169396557355917361225),(1396,7932969250889076744342),(1397,441397847553171511),(1398,9408965508355497582782),(1399,69827176046639),(1401,69825296998447),(1405,22542136057873),(1406,4132503067558425493520),(1407,70126220933327874010955926),(1408,7084364968207005712532),(1410,141295700803648),(1411,8412728713642935492776),(1412,495452589698260999),(1413,981902929958609095),(1414,131945757810729),(1415,1032256),(1416,7969961829224622252167),(1417,56631425687559),(1418,1148553161084879070),(1420,22542136057861),(1421,9445881518900375249118),(1422,314465183056012789434441646124),(1423,56631627227183),(1424,59380540940324),(1425,3726656680789526233092),(1427,18610672678221916912980718385530798089),(1428,105007051849766),(1429,59380540940356),(1430,108312969494662),(1435,787368252881775604444546121774),(1437,1071983720276877513),(1439,56631627014151),(1440,118211795779732),(1441,50583642480708),(1442,972895723387936791),(1443,15839117484),(1444,8412728707044791812244),(1445,572024229395554366),(1446,1040449725718405270),(1449,74357719596934553157623974),(1450,454903699236519941),(1453,8560329700476840386696),(1454,118761551470739),(1455,1153054011127505073),(1457,1824027674583752780),(1458,1783495277937418316),(1460,9445818439364708139153),(1461,59380406698061),(1462,8523395679932774949014),(1463,1044953874296258693),(1464,70126110225840185124921542),(1465,7969952822025031950483),(1466,118211795853513),(1467,7969898772232433492103),(1468,67103352950434537419497510),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,112710680477841),(1472,140754603090125),(1473,117108257234996),(1474,30240126869509),(1475,2292073234949162710815533139550214),(1476,3800484178484821090336),(1477,8523251547150365376647),(1478,12027664488512367419431),(1480,463906499438460975),(1481,463901001544548359),(1482,2089231806845254059076751080964100),(1483,6913015887),(1486,1148538315999994054),(1488,720655664502865969),(1489,571992890830938144),(1490,855785096551391255),(1491,905307647540011140),(1492,65289410679069454651039877),(1493,8301904129064598503572),(1494,88859811120687052333850660),(1495,55531511914569),(1496,65289927187904618030112904),(1497,454910296508121096),(1498,1035941177416278153),(1499,4990042282926429514369593045598345),(1500,130298906689604),(1501,74357129233564152391721113),(1502,4685981958111276752969),(1503,140203706032311),(1504,140203102052543),(1505,7969822190145161560199),(1506,17181556940),(1507,106115288473652),(1508,1026926829188096052),(1509,16779092141),(1510,8892375604550803300525),(1511,10268876934),(1512,1085497268072390820),(1513,9076770979996407218326),(1515,1842020078028251140),(1516,828762948898160788),(1517,161084493905996),(1519,125908511531209),(1520,1031448024021876937),(1521,1031425481885761669),(1522,7969961830873688367239),(1523,59380406591556),(1524,6376087637),(1525,391858252256043033),(1527,633897844408075202315341512864),(1528,4685981958111276490793),(1529,53330676228118),(1530,1153045214564901065),(1531,118761551634565),(1532,132506252460192),(1533,9408884439714182586569),(1535,1013428677844263072),(1536,8781695141208057897161),(1537,8523368657784919343254),(1539,140744266784809),(1540,8265010639265696841782),(1541,1153047412983898260),(1542,56628540219439),(1543,8560320698774204096645),(1544,972865490711134341),(1545,9076770979996205965462),(1546,628947897160002727845331353750),(1547,436884902143926289),(1548,9076798002144061571207),(1549,1085495068914892964),(1551,1085497815747567748),(1552,110016935566889366577348652),(1554,14430150809),(1555,1049438230926401684),(1559,968373436022988947),(1560,14497259667),(1561,8302007728900203028615),(1562,1153054011127570625),(1563,7969714099905612644361),(1564,571992890830938160),(1565,74357129233564152391417988),(1567,8781695141207319584934),(1568,571992890495352854),(1569,571992890495377430),(1570,9076798003793396162695),(1571,1040449724912705683),(1572,7969898772232433508487),(1574,4990042282019735149658621567631494),(1575,9076798003793396162710),(1576,508960088569397265),(1577,508963389520404559),(1578,70126147096801536703266948),(1579,65289410679057909309161607),(1580,27203967239142594794635270),(1583,16175112417),(1584,7932955736241568268438),(1585,1085473625350602905),(1586,17114734821),(1588,65289927187904617560219783),(1590,123709554950239),(1591,55529028624425),(1592,64987179224159200287596694),(1594,17114808545),(1595,30226466246612155950997508),(1596,100617462030484),(1599,423386197419933718),(1600,1144046262788145329),(1601,1040437629077069993),(1602,8523251547150365376678),(1603,9408911461862038323398),(1604,88859848212345678522023942),(1607,79171347292193),(1608,83569393803297),(1609,16175169729),(1610,110016271317446433922424869),(1614,8302034750497363517593),(1615,572019281996046430),(1618,1040432131384615062),(1623,534855083523314630902685024391),(1624,950360688592978068),(1625,1044961022799421613),(1626,1031442526463664276),(1627,17181843662),(1631,132506252288153),(1632,131957302001805),(1633,75869172064397314860966060),(1634,441397847418920998),(1635,64987179156600257604927636),(1636,35736879570961),(1637,1153045213960806560),(1639,1085495068646285488),(1640,16174915777),(1641,1013428127551529120),(1643,1837521980522930254),(1644,463926291520200745),(1645,4685864843627626668057),(1646,463893304023654407),(1648,2097371),(1649,17181548741),(1650,463918595274121235),(1651,33539064520742),(1653,19647295310230786880356356),(1654,495452590436966473),(1657,1148542163887775922),(1658,17181843629),(1659,6644531285),(1660,423386199231766547),(1662,4649011904371877331020),(1663,508962289807368260),(1667,490947341005209644),(1668,140199947141174),(1669,65289927187903518518485139),(1671,139652338819167),(1672,16778895557),(1674,123709488275652),(1675,292766964148019217),(1676,84023517582450822507331602),(1677,67103352950413652806238343),(1679,69826371084375),(1682,4027015221),(1683,53332622811168),(1684,117107988676740),(1686,30829305680793252013326340),(1690,508942495712141344),(1692,21762140573662811898560516),(1693,1013406682913554568),(1694,17531416839961858464342022),(1696,572017632325853246),(1697,14905261978522136944672),(1698,1153027620231053457),(1700,999917878961954963),(1701,55528894382121),(1704,9076622342514455814294),(1706,55531042127945),(1709,9224227818652189425818),(1711,13503521126143398363185),(1712,40134322102289),(1714,117111478493317),(1715,123709488275589),(1716,391847256133115929),(1718,454892702644117512),(1719,9076870068535266394247),(1720,391853303446970393),(1721,34156250045217882449068076),(1723,74356870835014338048475289),(1724,463904850171043881),(1725,463901001410486280),(1726,125907840344209),(1731,87971199066245),(1733,4685909891719199383577),(1734,84122639843460),(1735,7969682573058617966726),(1737,40136536694801),(1739,4685936913316963606569),(1740,55531914371117),(1741,1842007985816510510),(1742,240188478282967622498522669102),(1743,8560257634635324006545),(1744,31131795439656287464644612),(1745,436884902143983641),(1746,7932955736791659626649),(1747,135802035544228),(1748,1004372540053184550),(1749,328789163828871193),(1750,122608030015634),(1752,123708011634857),(1753,162179173105668),(1755,14160724053),(1756,17531453733450004876681220),(1757,27204004159657834113449988),(1758,34088820334630),(1761,25993897608793307228454916),(1764,454917444138770437),(1766,69826370871355),(1768,40134926082070),(1769,549493036112338963),(1771,143617668984422448746939432964),(1772,508942496182009897),(1775,508942496182009901),(1777,572019281995808830),(1779,15839535297),(1780,10847144917140509089798),(1781,67627347927078),(1782,572019281996005414),(1783,508967235126427693),(1784,56631426015279),(1785,2398355985748178935849),(1787,29140413915141),(1790,123705863905296),(1792,52232909922372),(1794,432396697558696005),(1795,432395047955742798),(1797,441403896880578610),(1798,1022421581367271574),(1799,572024230469156911),(1801,141295700672576),(1804,22541666271239),(1805,8892371093802672767172),(1806,495452588557656105),(1807,35737685041193),(1808,17248821360),(1809,10810242428942808555524),(1813,680113367083835445),(1814,1044945627757215813),(1815,572019281996046398),(1818,1157525167309324342),(1821,1085497268072390852),(1824,3557064723),(1825,106113677393944),(1828,12282405017),(1832,16175112385),(1834,10847144912193109417993),(1835,69825297096763),(1840,106115288604724),(1842,1736791),(1847,1040457421158785193),(1848,1819489987679658030),(1849,1153054008711561376),(1852,10805780496),(1855,2089024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14340f381530371 0x1a3412a85010a1e 0x17c5aa40f981f2 0x3e43468a0a8373) (w 0x9c1e681bd03aa 0x3e63e3802d0152 0x14e20f3c47719f1 0x75c3e5420982ce)) (q (w 0x2e1a0ebc1db03aa 0x1d3c1e4815b163e 0x244c3ed8d1f13ae 0x75c3e585cd18a6) (w 0x1f1c0ed81d50036 0x9c05480f9037a 0xedc1384027805a 0x56e34286bc81f3))) (q (q (w 0x17344df82d90af9 0x8ae2d880f883af 0x1efc1e081d70f95 0xb4013822b042e) (w 0xf340de879d0036 0x1fe429d82d683af 0x8ac267831b102e 0x1e7400d802d004e)) (q (w 0x6f40ea81d7113e 0x205a0ebc02d079a 0x33b43df42558636 0x9542e6866b0c26) (w 0xb4013822b042e 0xf340eb879d0036 0x1a3407c41d7837a 0x1ae636806a81f3)))) (q (q (q (w 0x234487422b867a 0x8ac41285cd10da 0x23619e8c4311fa 0x8ae4038c6d1779) (w 0x17344df8ba50af9 0xf0411582ff0f96 0x8ae3df8335099e 0x8ac3df84cf00d5)) (q (w 0x133c00d808d11fa 0x3e40eb81bd042e 0x1ae0168027079a 0x26fc2be80390711) (w 0x173468f83c10896 0x1e72046c33f0672 0x38bc676406b80d6 0x47c140896c83af))) (q (q (w 0x47e00d80051c26 0x202a115c38f102d 0x47c11584d1071e 0xf3426780f900d6) (w 0x47e0168027042e 0x644115c3051961 0x133c14087f7092e 0x75e2e681d684ab)) (q (w 0x2212138c33d0f96 0x1fa446381910456 0x23604681d68457 0x95411582710336) (w 0x1410b811f02b6 0xf3407c806b03aa 0xc02035c02d004e 0x18bc10e411f8d22))))) (q (q (q (q (w 0x1ac3ce415b97c2 0x219433389be80d7 0x66e1e080ff1ad2 0x6d436a84550ded) (w 0x15f4309866b046e 0x112c5848d1f19da 0x2c3c0cd87cb0b9a 0xf3407c81d50782)) (q (w 0x1a441ae87be8337 0x66e1e6819b0f7a 0xf343de811f0f71 0x6440ad411f8336) (w 0x9c08f806a82b7 0xa8455a411f805a 0x25e04b822c8337 0xe2c0ebc05f07e5))) (q (q (w 0x1d941b08c20842f 0x8760cd86a1057e 0x9ac19682691455 0x186c309886d043a) (w 0x17340cd83890af2 0x804683858c843b 0x347c1e3821d0457 0xcfc1c4421d8b9a)) (q (w 0x327c436850f045b 0x8742be85770c26 0x17345848d1f0336 0x7540de8cdb0f96) (w 0x9c1e680f90a9a 0x876035811f005a 0x33f43a882170d35 0x12bc23a843b0a26)))) (q (q (q (w 0x3fc4ff8beb137e 0x202210bcce50782 0x85c3dc840d1a12 0x6443dc42178036) (w 0x1d2413287e884ab 0x1ee40ad87be84cb 0x1fa20adc3cd042e 0xeec02980f106da)) (q (w 0xe2210bc9bf0246 0x129c1158ded148e 0x9a62e68d1f078e 0x21b428783390459) (w 0x15f42bb8613193e 0x347c132821704d2 0x1f2c2e6808d1612 0x75410e815b03b6))) (q (q (w 0x9c1e680f90a9a 0x1f24035811f005a 0xb66cc8ac8804f 0x8a035c33d0489) (w 0x8e1e680270036 0xb3a046c3cd060e 0x1efa07cc65d14ba 0x35c4405411f80d2)) (q (w 0x338c24d415b8fa6 0x197c114862b0b92 0x76e3488a811406 0x8c0ed830f0441) (w 0xb4c04683cd00c2 0xdcc6b8882683b7 0x31fa10bc0050502 0x320433385870342)))))) (q (q (q (q (q (w 0x2fbc12b84110c02 0x21ac19a81510702 0x85c3ce80ff048a 0x197c47086210b56) (w 0x1a444418a030f96 0xf3403082b9004e 0x1e9210bc0230b52 0x1840ed821702b6)) (q (w 0x28d4237415b811a 0x1ef45558b0683b7 0x56e1e6802302b6 0x2d2210bc26f1b55) (w 0x2c040b9806702ce 0xf3403080230f6e 0x3c40ad835f011a 0xe8407c40618046))) (q (q (w 0x125c24e862b0c66 0x28e45404067899a 0x2b6a046c68d19ea 0x23409380531476) (w 0x1a3466581510152 0x1842668023004e 0x3c4033408d879a 0xf340308023011a)) (q (w 0x3c44a8bc280c3 0xadc5ae849d075e 0x22a41e684cf01d6 0x23603081d50046) (w 0x2343d28e431181 0x18401183cd0036 0x320c3e788c08037 0x8c1e680270f7a)))) (q (q (q (w 0x3f200dc01b00c2 0x1012046c59b0d1a 0x3cc00783db00f2 0x1334046806701be) (w 0xf34013801b0b36 0x309a00dc0610046 0x1ac19e82dd053a 0x8c01380ff037a)) (q (w 0x6e054801b00c2 0x8c00d8c790f75 0x6e01180f100c2 0x18632e8561059d) (w 0x12cc00d8c0b0045 0x72c1074067879a 0x194432785c10b86 0x1524501865f0c42))) (q (q (w 0x37c07984b30f7a 0x6c1e6802300ce 0x18cc0304067804e 0x3ac442849d0c56) (w 0x2c340f2406b899e 0x5cc3db879d00d2 0x8c0358c5f1602 0x6c1e6806706be)) (q (w 0x19e3df802301e2 0x2834434824703f1 0xab40078985041e 0x182035c627055e) (w 0x644737806b0d6a 0x165447281010046 0x9c00d854900ce 0xff2030c02301e2))))) (q (q (q (q (w 0x28e406f800f07b6 0x8c0cc83cd099a 0x164c2b1809f0b86 0x152403082bd074e) (w 0x228a00dc0270036 0x131c25a40238226 0x19dc2c440278a3a 0x2fc54b406195fe)) (q (w 0x11ec26084b480cf 0x2360ac89b080d7 0x291204fc483176d 0x2dbc00740a98bc6) (w 0x3e6497848c81d7 0x375a07ec01303bd 0x1440e740ff8346 0x1f0a080c5870b0a))) (q (q (w 0x6c407415b800a 0x13043e141bd901a 0xa7c6e141cb8036 0x49c15f803300be) (w 0x6c3e0421d8242 0x49a114c7c30443 0x2f9c3f8422d8066 0x54c3c2424592f2)) (q (w 0x14602882f284cb 0x882134c69119c1 0x18845014221800a 0x2d7c14c869f05d6) (w 0x1a440cb89c706fa 0xbd45028aa50556 0x9c634882f514d6 0x3a140c3d10969)))) (q (q (q (w 0x2dd45888b0b13a2 0x11ec2608d6706a2 0x20da14cc2690d22 0xa643f687d9180e) (w 0x1a4460342998d22 0xa643eb87eb105a 0x14da138c22104e2 0x352461d42998a36)) (q (w 0x13046b389c90a36 0x9a43e1864108f6 0x88413887c10d22 0xe3459542719b62) (w 0xaee6f5866a856f 0x56c13842bd8b9a 0x146c263828085af 0xc060bd89728503))) (q (q (w 0x197c24785ab12a9 0x1f543ee8307871a 0xc7e28d853c8637 0x28ac423432f8d22) (w 0x12c412b8c810b0a 0x16a44e3853d0702 0x23b42e385410872 0x9a4425832f082e)) (q (w 0x16ac47081690c82 0x1a2c4ba831b1bce 0x1a441388db105ae 0xd2c60382448697) (w 0x25d413886910636 0x9166f385ab1b62 0x1704134c269082d 0x1a440b4831f1bce))))))) (q (q (q (q (q (q (w 0x1bcc2c7427185ae 0x9c4122431b8a92 0x47e08f8122848b 0x131c4f6427181ea) (w 0x1a440b485408697 0x9141aec4c706a3 0x18bc2c7424585ae 0x150216bc63d096a)) (q (w 0xdb60b784c90d22 0x105a1b9c51b082d 0x18e4013437f942a 0xe263108a8e804f) (w 0x29b425e438b8cae 0x13ac292438f8696 0x19ba1c8c4b70976 0x321a1ccc50b0ba6))) (q (q (w 0x1a521d7c5ed07ba 0xede32f865d0c9a 0x18ac3228ad70971 0x5452d43c18c42) (w 0x49c248848d0066 0xdc2bd43c38242 0xf1e59f8125006a 0x34a1e4c0f111b5)) (q (w 0x34e24182b3022a 0x1ffc1e6c0050ff9 0x1036002880e87db 0x1db42da41bd837a) (w 0x6c41544238dd2 0x148c1784429800a 0x1c7c66286de8873 0x119e2db8bd08887)))) (q (q (q (w 0x21ba237c8870a21 0x17042b44477867a 0x4dc6638308893b 0x128e239848c8943) (w 0x335c252c7050661 0x12a61a0874e894f 0x15da255c9d90795 0x1442257c579171a)) (q (w 0x48a258c6e90eb2 0x23fc2aa44b3806a 0x1154225846e899f 0x135e39084ae89a3) (w 0x146c60c44d98e56 0x13ae28b8c1889c7 0xf7431a84f1082d 0x11fc19345038a92))) (q (q (w 0x194c54243278d52 0x14363148d108a0f 0x143e2a28df11711 0x158a054c3dd0151) (w 0x9bc0ef45138b72 0x10fc22084b68a3f 0x15c01c81248a77 0x18f41ee89cc8a8f)) (q (w 0x15862a487728aaf 0x10022b5c47f16e5 0xb722b9c3db00e6 0x106c1cf43498692) (w 0x169e17e8cae873f 0x313a2d4c44b15cd 0xf5c70d45b98a2e 0x17261c28cd88b8f))))) (q (q (q (q (w 0x173e10a82130585 0xa601480c7001d 0x292063c0e10269 0x191c4e040a584a6) (w 0x1c7c39086f716ca 0x115c5cb84d884a7 0x135e26b86e289b3 0x2da22edc33d121d)) (q (w 0x59c2a045ff82ca 0x182626085408c07 0x16bc51582131641 0x188e1f18be48b5f) (w 0x292054c63d0151 0x15c34e40a5888a 0x19045dd462580be 0x190e19e866a8c4f))) (q (q (w 0x196a32bcb131725 0x2d7a302c65d0c0a 0x2f0433d468b8d1e 0x162a33dc6870c72) (w 0xf5c2a48593049a 0x17ce2f985f90c7a 0x136234cc081174d 0x104420944d9955a)) (q (w 0x1a7e31c8b148827 0x1a7a14ac2951a89 0x2a22f3c5e70a46 0xf8c60140a98b22) (w 0x1ad60ab8ba28d67 0x1904159811505dd 0x1af631e84b88d77 0x13ca361c0ef1a51)))) (q (q (q (w 0xdba062c495018a 0xdba18ec31d15e6 0x194c33e44f3842a 0xece1d98b408cfb) (w 0x305a370c6831701 0xcf415e46e5867a 0x1bf612885f88de7 0xea61d48add1699)) (q (w 0x304c25d83f71769 0x1c2645e812687ef 0x13e627f840b09f1 0xf6e31f83db0649) (w 0xb8c1ab86fd0b0d 0xaac31f84870596 0x94612882f289ff 0x1c2e31f81c913ca))) (q (q (w 0x105c1f28a4309fd 0x342a48773087e 0x120c23f862b0416 0xb2a242c4850192) (w 0x121a171c2ab05c6 0x120c23f862b0a92 0xb8c2428586890f 0x152431f80c9090e)) (q (w 0xaac2a4863f129a 0x65c06d82ce85c7 0xb8c15581c9041e 0x15942dd86fc890b) (w 0x18d410782c70cea 0x32438582f305de 0x10fc17182ab0186 0x152424285870ee6)))))) (q (q (q (q (q (w 0x65c16740c98c7e 0x18d44a48302858f 0x1c2c08a80cd07ca 0x10fc06482c7041e) (w 0xb8c24287730b0e 0xaac2a4863f001a 0x17e466186048193 0x161c02783e10e16)) (q (w 0xaac31f81cd0ee6 0x32400785491966 0x303c26a82ce819b 0x152406682e38332) (w 0xb8c00740cd8556 0x152431f8587039a 0x356a171c0c90556 0x19342f7835701a2))) (q (q (w 0x152465980cd19e6 0x105a066c2e30556 0x18d423e87e50a26 0xf9402782f30646) (w 0x2f3410782ab0b06 0x18fc0668549158e 0x66400740d18bc6 0x3a181c1cd05c7)) (q (w 0x73418183e19346 0x324068858b0607 0x34631f80cd0a92 0xf86007819907c1) (w 0x3242a483030b0d 0x159a181c63f019a 0x18d40cb82c70926 0xbcc4ef867506ae)))) (q (q (q (w 0x7343b9804f0e16 0x324155854907c2 0x336181863f019a 0x3441ed8c0f001d) (w 0x3242a48303019a 0x18fc1f18324819b 0xac59682ce81a3 0xb8c2b3402b801e)) (q (w 0x34406482ab0056 0x1f2a015c549019a 0x259a064c02b0b22 0xec424e40cd8902) (w 0x1e72163c199082e 0x380439542e392ee 0x1e7c3f186250cda 0xb8e1f9844b05c6))) (q (q (w 0x10cc2378ac11685 0x209c137866d1b46 0xb8c3d387d51016 0x1e32171c0b9070a) (w 0x36ac137842d0132 0xc9623087828607 0xc9423083030f0d 0x93c1db8d3b0f7e)) (q (w 0x5cc0cb88eb041e 0x191419182e30ad2 0x10642e08091066a 0xbe4630863519e6) (w 0x454241841705ea 0x334163800f0d76 0x164c15585490c7e 0x16041dd85910b2a))))) (q (q (q (q (w 0x127c1ee83e30056 0x2a0c16740918192 0xc0e35d800e85c7 0xe7a191ca1d05f2) (w 0x6410c81870d9e 0x9bc4bb83691b56 0xbd4630880d066a 0xaac15c86bb022a)) (q (w 0x1bd426e82c6864b 0xe7c22a844b0e22 0x442a4854d12ee 0x206c3d48325001e) (w 0x32419180910fae 0x164c2a683e307ba 0xac2c083bb0b2a 0x277408d82ee8123))) (q (q (w 0x46e155863f05ea 0x1bd45eb84750959 0x115422587110e36 0x25dc6d58019073e) (w 0x30c165432384de 0x203417a811b05de 0xaac31f87a90646 0xbba192c8290776)) (q (w 0xc9450e82f91242 0x18fc2a687d71036 0x16042ca85930556 0x2172177c0910056) (w 0xaac50e82f9113a 0x2440ad82ee864b 0x1eac4bb881c85df 0x1441d43b18fb2)))) (q (q (q (w 0x164404882ef1062 0x235408d40918056 0xc8c3df411b85ea 0x164c2a6879d0f6e) (w 0x24424483bb0b2a 0xac2c080c9064a 0xe409142ef8c7e 0x1b4c300823b0376)) (q (w 0xe7c2b487110b56 0x26f46d581730032 0xec41378069070a 0xbbc3ec87ab103a) (w 0x15242b6854d05a6 0x12241dd85950b26 0x160431f83250122 0x46c3de80c90056))) (q (q (w 0x18fc0158581064a 0xeb424d40c98122 0x45435485030237 0x11ec56d83b3001e) (w 0x18fc04880c907c6 0x11ec08d40918556 0x170c56783b68193 0x32420b84410636)) (q (w 0x274425f84f10982 0x164408a86a9064e 0x11ec31a80910056 0x32631f85490556) (w 0x318422086730df9 0x45c0e684bf0b1e 0x3cc1d9411b8c7e 0x3c06f80c885df)))))))) (q (q (q (q (q (q (q (w 0x11ec31a811b05de 0x164415585490c7e 0x942064c0910056 0x18fc107831b0392) (w 0x126a08dc0910556 0x11fc15582cf0abe 0x1efa0e4c0df0056 0x1ef43e5879d042e)) (q (w 0x85e16781730f6e 0xc6c1078a1f05f2 0x16542c982ab0c7e 0x946048802b0b22) (w 0x16442c982ab042d 0x20ea10bc02b0b2a 0x1712177c7d912de 0x43c10b431b832e))) (q (q (w 0x163c2fc83570dfe 0x1644155863f039a 0x83420880910056 0x15241d6831b04a2) (w 0x9bc3004251959e 0x3c50e82168647 0x3c40e48acf04a2 0x271c0cb8aa4842f)) (q (w 0x105c28386fc84a3 0xc9e00d883c864b 0x8ac36b81bb05dd 0x207441d893500d2) (w 0x19ac323801b0fb2 0xc9421785ed064e 0xb4c19a8251037a 0x1654155856d0a9a)))) (q (q (q (w 0x172c01882170b22 0x152431f81cd0b1e 0xac2c980c90122 0x165408f87b68193) (w 0xbcc07a802b0b26 0xaac31f81cd0192 0x43c50d40c98f3a 0xaac06482f9023f)) (q (w 0x3cc0cc82ce8193 0x72415580c9001e 0xbd41288b8a8193 0x94451241bb8556) (w 0x295400741bd85ea 0x2b3c0dd81bd0186 0x286a061c2ab05ea 0x47c00741bb822e))) (q (q (w 0x47e1558a1d05f2 0x6f617c891f01ae 0x726007819905c5 0x1eaa10bc2ab022e) (w 0x8ae13887a9000a 0x8ac3eb80050fb1 0x164c08f82170457 0x47e064802b0b2a)) (q (w 0x47c08a810b0455 0x32401585950b26 0x47e0ad87c08217 0x46c20b8ce30635) (w 0x136c32885330a36 0x120c4e88635097e 0x42c0de811f019a 0xac2c980910192))))) (q (q (q (q (w 0x46e31f85490556 0x7342c786fd05e5 0x47c06682c7001e 0x164404880c90216) (w 0x18fc2a482ab0056 0xc8c42842178236 0xc8c406422b9032 0x19ac3238e071062)) (q (w 0x19742d587b70456 0x172c2bf82f3066a 0x18ac293842f0556 0x146c31f84bf08da) (w 0x30c085811f042e 0x165404885910192 0x7340e440c38056 0x24406181c98b1e))) (q (q (w 0x46c31f85490556 0x136c29d81c88187 0x6f408f82170186 0x164c04880c90216) (w 0x18fc2a482ab0056 0x19dc17940c38236 0xb1c00781cd0b1e 0x42c08f80cd0a46)) (q (w 0x152415580910192 0x46e061811b0c7e 0x46c25b8c7509b5 0x6f408f80c30c9a) (w 0x164c04880c90216 0x185c494402b8056 0x16dc2ce85648123 0x3261e487b88187)))) (q (q (q (w 0x42e16e8de905bd 0x1c7c37b8471091d 0x6f60af8d868237 0xa620e4c4cd1155) (w 0x120427541cd898e 0x8ae26385c6842f 0x24fa138c68f1869 0x43c2d342c78d1e)) (q (w 0xb8e3478e72821f 0x1ee2177c4cb0941 0x2e40074305860a 0x161c12181008637) (w 0x194c28c41018c16 0x1cbc30f42438d12 0x1fec01587e88647 0x25641d18416864b))) (q (q (w 0x20b2054c22b0152 0x2adc353422b800a 0xc9e093805f00ae 0x82c10685f70c75) (w 0xeb6206880c8747 0xec62c983ab0acd 0xc5e18b831505b9 0x18f42a485931141)) (q (w 0xf26073825a8767 0xf6e31c851d1831 0x4021f0c68d0cbd 0x2f442a4863d0322) (w 0x6c41741018b22 0x19044024191800a 0x10365f4846e87cb 0x105a216c1911071)))))) (q (q (q (q (q (w 0x1c1420744758a2e 0x82c106829688ff 0x8dc11f857c890b 0x124e1cf83f2890f) (w 0x126e0a9827311e1 0x31a24ec1ab0de5 0x46c1e740c78102 0xf3e2658b6c8237)) (q (w 0x2de2250c3d71b3d 0x2172256cacd0776 0x13ae15580e701ae 0x1234238847318b1) (w 0x132c62b44f18922 0xaac48e44ff8222 0x141e010800e8a07 0x144e27f8d0b001d))) (q (q (w 0x357a28cc70919d5 0x6dc36e877714ee 0xc646738dcd1696 0x146410a8a751592) (w 0x23c45488bf301f6 0x55c35a833d157a 0x181a299c56d0a33 0x2df22afc4cb09fe)) (q (w 0x21c6c745699232 0xf5c030457f87b2 0xb62a2802c80c3 0xdbc11882350af9) (w 0x6ac2564581890e 0x3ec38b44ad867a 0x105620a867c8b07 0xa322d3ca5b091d)))) (q (q (q (w 0x16ee148868b13b6 0x15da2e2c8c914d5 0x134c16245c7886e 0x24433542438486) (w 0x2e52048c33d0356 0x138c20b44d381ee 0xf8c4e54217842e 0x17de346853689c7)) (q (w 0x100a115c01b0455 0x1acc00744038752 0xaa615489c08c0f 0xe0a305c1110d65) (w 0x148420a43838b76 0x3be077887a882b 0x3dc07d88671149 0x6ac4a78a090682))) (q (q (w 0x7360e684168b77 0x17640d88c0d0481 0x29ba11cc3430472 0x1441842418e12) (w 0x244446c463b8036 0x27aa328c6530a42 0xb7c16e8317046e 0x18e42908c4e8ce7)) (q (w 0x144e5d485128ceb 0x1c3a1eac3d507f9 0x3c1598c470906 0x132c27f8c7113ea) (w 0xbd43dc43fd8226 0x19f6002883289ff 0x16e458546a9907a 0x1904263811513a2))))) (q (q (q (q (w 0xbd408185c48d67 0xbec46b41038d1e 0x6560ca83c885eb 0x1ee21e4c073001d) (w 0x12fa081c7cb0206 0x19ac56245c59616 0x1964322860d0b96 0xd34146833505a6)) (q (w 0xa3634789c70b7e 0x5ec3db434d8f96 0xb1c3e5460d9642 0x1ad600d87c28cb3) (w 0x1e52214c4291069 0x183a367ca67180e 0x301c3ef460f8b2e 0x1b3c3ee460d8c1a))) (q (q (w 0x122c14a860d107e 0xbf4307865f0b56 0x9c432c828306fa 0x40c3df824505ea) (w 0x40e1a687cb0d1e 0x238a115c22b106d 0x302141c2591ce2 0x25fc24742f596c6)) (q (w 0xd36401897f12aa 0x122e5fb8c31001d 0x21da303cadd0c0d 0x24c3dc435386a6) (w 0x151e2a3889a8127 0x125a1e4c07d0791 0x2834513447d88fa 0x183e02084048c1b)))) (q (q (q (w 0x150232cc64708dd 0x10746b946cf82e2 0x6ac28f441d8c02 0x193c06284968a3f) (w 0x1bce3f28494818b 0x1ee237ac4c311dd 0x165c61f46f794aa 0x133626685388dfb)) (q (w 0xb0237fc3d11891 0x154630d86190aa2 0x1ee2385c6af00d9 0x38c3dc40f181e2) (w 0xabe15787b881c7 0x2d3210dc21b1455 0x6243dc470d8222 0xb2616487b88313))) (q (q (w 0x1ee2166c2cd0f71 0x21643dc470f90ae 0xb2e16587b88e23 0x1ee2167c2cf0f71) (w 0x3b43dc42d185a2 0x36e06d87b881db 0x1ee206bc0d70f71 0x39c3dc40df81be)) (q (w 0x3ce07987b881cf 0x1ee20c7c18f0f71 0xbe43dc42f785ee 0xaae15587b885f3) (w 0x1ee2156c2ad0f71 0x6643dc4197832e 0xc4615c83108333 0xc2a186c2b90619))))))) (q (q (q (q (q (q (w 0xae4184430b8572 0x67e15c819e8613 0x1ee2389c9830f71 0xae4067471792c2) (w 0x7e00f87b8819f 0x1ee2397ca210f71 0x2ba43dc47339422 0x1cde56787b88e6b)) (q (w 0x1ee23a0cadb0f71 0x2a0c3dc474395c2 0x1d2661787b88e8b 0x31523abcbe30f71) (w 0x21f43dc47618572 0x1dc65ec87b88ecb 0x1ee23b9cd0b0f71 0x35443dc47799b4e))) (q (q (w 0x1e1e72487b88efb 0x1ee23c4c91f0f71 0xd6c3dc47999812 0x1e7e65287b886b7) (w 0x1ee23d0c8c10f71 0x216c3dc47ab9756 0x7ce0f987b88f6b 0x1ee23e7c9f70f71)) (q (w 0x234c3dc43bd877a 0x1f5660787b88fa7 0x1ee2003c2b9000d 0xae4177425b84b6) (w 0xbbe5ae87b88573 0x1ee23ebc9f90f71 0x9443dc456b8ad6 0xae01587b884a3)))) (q (q (q (w 0x1ee2080c1010f71 0x13ac3dc45038a06 0xe0e1c187b889d7 0x1ee2289c5130f71) (w 0x24344ea4195832a 0x4c4c947b9872e 0x3ec70c47d9802a 0xec62a483b08fb7)) (q (w 0xa7c16f89b71b71 0x1f7e1a088668fbb 0x5d44a783410fb9 0x193434047dd82f2) (w 0x131c5ad47e18c6e 0x1f9e15682ce8fc7 0x1bce260847b0de5 0x1a023f4c5091bd9))) (q (q (w 0x17b42cd82d705ce 0x18bc31584b717f6 0xb9e1eb863d096a 0x34a22f6c2f90e21) (w 0x2fdc007468197ee 0x1fae263847b1622 0x1bd63f586f50d65 0x1f223f5c9590f91)) (q (w 0x155e23d84c70aae 0x7242ab87eb082d 0x2ddc5e9455788f6 0x72623d81c88fd7) (w 0x4642dc8b0b0975 0xdfa3f6c4c7042e 0xdfe1ec84c7097a 0xdfa10bc217001d))))) (q (q (q (q (w 0x359406c800f0222 0xc5c4f544bd8392 0x218411c88a51886 0xfec4014317853e) (w 0xc5c1fd884a8fe3 0xdfc07a86210fe2 0x11ec24a83850392 0x1bd42ab80c90c72)) (q (w 0x2fdc00784c717be 0x3743f680dd098e 0x72437a847b097a 0x37623d84c7092e) (w 0x2b4a0e4c26d11e1 0x19e218bc2db0c36 0xfee31c86530a42 0xf846b38c1f1a29))) (q (q (w 0x9143de44bd81ba 0x1f14329c7bb0aaf 0x1bd626385408cf3 0x19e619f83430cf1) (w 0x345460985b90fc9 0x24a3f2c47b0982 0x2c08c47ed8056 0x4662f98b3a8017)) (q (w 0x115452d8c5903ad 0x75e23884730896 0x11cc16f8657116d 0x6ac18b45f38c3a) (w 0xd4e3438352862f 0x4d23f8c4630f89 0x1fce03b84cb0222 0x16cc19887050ed9)))) (q (q (q (w 0x1c160d589648b67 0x101a3fac05503c9 0x38c16547f78b3a 0x8ec11f894e902f) (w 0x215615782ca90a7 0xb8401d82a7020d 0x1ae40d583171252 0xc5e19e86e31202)) (q (w 0x101a35cca5b1aa9 0x30c43b0800f00f2 0x16741d384951352 0xf561ea8416880f) (w 0x18bc1ea87d5001d 0x3c411e849908fa 0xe9c203856b0b3a 0xf560aa879081e3))) (q (q (w 0x1ad2027c04f00a1 0x2a6a028c0f10986 0x2b7439a40f180e6 0x1d9406f800e880f) (w 0x3684160447d996a 0x214c335449983b2 0x2c612b80b08ad7 0xda201ec03d1a79)) (q (w 0x95e1358601043e 0x53a135c33f1369 0x250a04ac09501da 0x5cc4c942138426) (w 0xda62b18565070a 0x158e03781110265 0x1cd62e083dd082d 0xdaa3b0c4731ba5)))))) (q (q (q (q (q (w 0x1c7c25744f389e6 0x1d3c33586df0c26 0x2bbc1188dea8e3f 0xc601884f08ecb) (w 0x19042418115097d 0x11c41c38bda8fab 0x12342488019030a 0x6bc4a7438792e6)) (q (w 0xe443a41af8686 0x106c1e14857929e 0x173426c43c38922 0x216622e85a889b3) (w 0x19143098bb90cb9 0x10c62188bb28c8b 0x131c28e86850a6d 0x216e11087c28a6f))) (q (q (w 0x47a1a5c1690695 0xd7435a485d86ba 0x72c1a8435d90ba 0x72c1b6811e8397) (w 0x72c3e043518f3a 0x2174197815a90bb 0x5c46b08784865f 0x1efc1a8832f02a2)) (q (w 0x33c066417186ba 0x15442aa40cf9212 0xcbe3df87c7071a 0x1a4432f8c5f0b56) (w 0x1f0a1a8c7c106ba 0xd4442ec01b097a 0x3384671841686a3 0x217e0b886911a2a)))) (q (q (q (w 0x2f14432c5c10f8d 0x197c2d5855502e2 0x219e24786190d22 0x197a0b8c17104d1) (w 0x5c6348817110ca 0x219a197c54d065d 0x22940b8832f0aa6 0x5c60e587c106ba)) (q (w 0x56c5e388e70f55 0x72e0b8836d02de 0x130467182ef042d 0x18ac1148d151ace) (w 0x1a443e0865b0c42 0x63c168421782e2 0x5a43d042ef9cc2 0x1a4465b417182e2))) (q (q (w 0x46c2068bf0865f 0x21243ed844b03ae 0x18642aa87af1096 0xe343e3411b891e) (w 0x220c00285270236 0x105c2e084190b56 0x196c32781cb065e 0x5c43db86910cbe)) (q (w 0x5a429e411b842e 0x1efc08d851b0d22 0x46e10b815b06ba 0xa0a0b8c3430ad5) (w 0x1dfa0e5cb190d46 0x1c4c37b818915ba 0x131c10441d78556 0x190c30a848e8413))))) (q (q (q (q (w 0x3dc07d8696842f 0x48c01a810a865f 0x1b24369832f1342 0xf5c0134035872a) (w 0x42e14f8034804f 0x1ffa1aeccdd0395 0x1b21cac11b048a 0x1eda29ec1090006)) (q (w 0x7c09e41ff83fe 0x39c3e2816f0992 0x3a2a9c7c3178e 0x13245e3816f0ee6) (w 0x154e3e185530f8a 0xee2203c251080d 0x109c1ff456b8b3a 0xb2e31882ca8c33))) (q (q (w 0x2f0a12ac2550f6d 0x1f140b784c901c6 0x5be3e18bc70aa6 0x3a12dc0e304b5) (w 0xabc1664553988e 0x44444c469781ae 0x53c2e0809c8da7 0x1f5c0cc81970cba)) (q (w 0x2f1c07181610f9e 0x1a3c1c1409d9792 0x66606b8854832f 0x2b41074383978e) (w 0x7c0ca802506f6 0x158c156800f0516 0x5ac07188170f9e 0xe0c3e18bc7013a)))) (q (q (q (w 0xca43698132803f 0x22e40f682ad0caa 0xbbc0c4834f06f6 0x2f1c071816104b6) (w 0x27646c8404804b 0x9600f80250f85 0x1884315864f1829 0x7cc32d812d0252)) (q (w 0x2f1c3478197178e 0x940b785270f86 0x2f1c07187b4804b 0x7e00f802502c2) (w 0xdf2012c1130ef9 0x2b61a7820f1426 0x2f1c00283ef0f81 0x141c09e401f803e))) (q (q (w 0x1d43db41299786 0x200c3af87fa80eb 0x4ce0fd87b6825b 0xb3a09ec9230f6d) (w 0xbf46d2416b81da 0x65618a874e82df 0x2b0c160861b1b31 0x31458541ed93d6)) (q (w 0x3161ec847b16ea 0x49c07b80fb1a71 0x98c37441f38242 0x366c1b583710672) (w 0x19e470741fb84b2 0x368c20f865884b7 0x28ac20f84228517 0xaf44eb833f06c2))))))))) (q (q (q (q (q (q (q (q (w 0x39540f242ef8b9a 0x1c5a194c17b12ba 0xbe43c4434f85ee 0xdc664887c486c3) (w 0x223c1b8437b8226 0x141e64787c48707 0x38821c1c7870705 0x68419a81db057a)) (q (w 0x1f2428187110e5e 0x47c0dd81170c82 0x1c5c1f78713001e 0x1f340edc2ab0fa6) (w 0x55c3c945638706 0x5643d646218f06 0x158c1b8415982a6 0x225c3d345638f0e))) (q (q (w 0x196e20585108cab 0x2542369c7870f39 0x334c2dc84170092 0x26f402987bf098e) (w 0xcd417981a103c6 0x19041378dd915ba 0x145c28d82c48e2f 0x1cbe3e882c58d1a)) (q (w 0x3c22585a90061 0x242410481410f7e 0xbca018c4dd0a2e 0x50c1908485147a) (w 0x53c0a580db0e8a 0x191c70340db8556 0x13c4560866d06aa 0x1a44de81230072)))) (q (q (q (w 0x105c2178cd30f7e 0xd8c01880db0132 0x1f2c56e826f0e2e 0x190406487c10e5e) (w 0x1f3411080950f86 0x32441b886d304ca 0x1e1c2b182f70f6e 0xd7c15581510706)) (q (w 0xbdc55d87b68063 0xc466987bf03b6 0xe0e0b3888f0f9a 0x13c17b89c30169) (w 0x76c007804b008a 0x24242408141097e 0x19041af82ab0a2e 0x25456e888f0f9a))) (q (q (w 0xbdc468404582ce 0x2640a780db0e8a 0x2b741c18045082e 0xd7c1558167012a) (w 0x3a022c6410bf6 0xbdc468834f0fa6 0x1452027c2ab0097 0xdbc09281e3066a)) (q (w 0x9cc02787b700c6 0xc415580450f0a 0x3743e040458c82 0xd3c56e879e809f) (w 0x25624f87ed0f6e 0x1c440d083350579 0xd3c3e68add0a06 0x1c4205ac64103ae))))) (q (q (q (q (w 0x368c37b833515ba 0x1f2405a87b704de 0x25632082ab012a 0x121c38e844d0795) (w 0xbbc0c38a990d92 0x78c009821900aa 0x24c2a689bd03be 0x2d61378da3062a)) (q (w 0x2d40d0897d18c1 0x1f245508da3066a 0xbdc3db826f0fda 0x127c02287c5012a) (w 0x216c01882ab05a6 0x25602887be808b 0x100205ac46d0b89 0x88c6be83851616))) (q (q (w 0x167405f87c1091e 0x1efc54b878500a2 0x14c02a805d00c6 0x16dc09381211576) (w 0x18e11087c30126 0x1f0c3978afb0f09 0x1edc03187c50442 0x1143e5803105a6)) (q (w 0xaac11087c30096 0x3146b3881e808b 0x11ec60c84b5001e 0x12fc172858e8097) (w 0x190428d85e307ba 0x36e34688ec80c7 0x4963ff801b07d9 0x13c20a0c9450cb9)))) (q (q (q (w 0x168c3db416790ae 0x75e00f879c830f 0x10520acc1590c41 0x132c37f41db8c72) (w 0x88e29182e683bf 0x144a172c2f909d5 0xeac3fb42e78996 0xd3e06e837685df)) (q (w 0x90a1bbc4cb0afd 0x8d43b242438d0a 0xe0e10f85b2846b 0x1eda1d5c545078d) (w 0xa1c3db4285850a 0xa2614487b6850f 0x1eda0c5c18b0f6d 0x9ec3db41898312))) (q (q (w 0xa3e14787b684f7 0x1eda148c2910f6d 0x16543db43c78b3e 0x12162d087b6882b) (w 0x1eda25fc5990f6d 0xbec3db44eb8b36 0x144e73087b685f7 0x1eda149c2930f6d)) (q (w 0x9f43db427f84fe 0x21604287b684fb 0x1eda044c0890f6d 0x1fc3db408b8116) (w 0x1ee03d87b680ff 0x1eda038c0710f6d 0x63c3db407980f2 0xbfe17f87b6831f)))))) (q (q (q (q (q (w 0x1eda17bc2f70f6d 0x7043db41bf837e 0x71e0e387b68383 0x1eda0e2c1c50f6d) (w 0x64c3db418d831a 0x20e04187b68327 0x1eda0f7c1ef0f6d 0x70c3db41e983d2)) (q (w 0xc1618287b68387 0x1eda0fbc1f70f6d 0x7f43db41f583ea 0x7e60fc87b683fb) (w 0x7420e7c1d5039d 0x7540ce41d183aa 0xc3e0ea830e833b 0x169214bc1d5052d))) (q (q (w 0x754047451583aa 0xc460ea8310811f 0xc22186c1d50619 0x9542b341d583aa) (w 0x158e14881fc8613 0x24922bfc1c50b15 0x15fa2cac2911176 0x22d40e5457f8c7e)) (q (w 0x48c00982c08b33 0x71425f81f88b37 0x7bc181459f8526 0x1fc18140218042) (w 0xbec2b141ef85fe 0x158e0c9800e8607 0x271a0acc159024d 0xbec0998c850316)))) (q (q (q (w 0x168659f84b28317 0x168e32082ff1aed 0xdf22d2c32f0ce5 0x9fc10745a98a26) (w 0xc0c2427f8512 0x1a9435081070d92 0xb04738832b065a 0xb6c16e81b3057e)) (q (w 0x70c48341b3853e 0x71417d8a068513 0xb7617d82ea85b7 0xfe05b803f0165) (w 0x10b2059c01b0f51 0x363205bc49f000e 0x5844f489f5021e 0x377a087c11305fa))) (q (q (w 0x21409d42eb865a 0x4dc6348d8c810b 0x3aa17ec1130276 0x18f42c985490c1a) (w 0xee40ef40eb87ae 0x368401c889a8b67 0x352c02381230546 0x17164d2806902f6)) (q (w 0xee01b803b0245 0x18365fb86511739 0x1aec46e835903a1 0x1dc0078c470566) (w 0x44c09c80810116 0x544493850686b3 0x2ca457645078226 0x387456985cb0c36))))) (q (q (q (q (w 0x1fc07446218356 0x13ac1eb840281d3 0x83c158818a8807 0x4cc142827b033e) (w 0x62e27581c503fa 0x378a0cfc8d90511 0x3aa142c90f1572 0x36a42564289988e)) (q (w 0x10f41f344ad8356 0x39c0c782d087cf 0x19460e281ee887b 0x1aec176824903a1) (w 0x2f3a0e8c2b3022a 0xbb609b813b00ea 0x74e0ff81d30265 0x2292342c2550ee1))) (q (q (w 0x265c6de46d38032 0x158237fc26314e6 0x152a2b0c1c5082a 0x6240ff471198ca) (w 0x10e0df8043041e 0x35220ffc3fb082d 0x7bc00789d107ce 0x4c603a807f0262)) (q (w 0x7be25f81c10405 0x35ea101c1ab1315 0x92c051426d84da 0x132429f83df05ae) (w 0x28e28d83dd088e 0x1fea125c2451009 0xf7e08d82d7848a 0x203408d82450ff9)))) (q (q (q (w 0x232447f834c87cf 0x14fe5498c1a87f7 0xae2db802b0201 0x18e428e83db1899) (w 0x10e02181f68203 0x25e0c68287012d 0xc14143c2550f9d 0x170c0c6856487b7)) (q (w 0x1d403f800e831b 0x1c5e0c4871280eb 0x26b238ec0d70f11 0x45c281474f8d46) (w 0x1c5a0e1c2f70386 0xcac430471785ee 0x123c23888588ebf 0xeda3b2c6d30922))) (q (q (w 0x2af43a747718b56 0xd6c38886348e9f 0x2e0420b85210902 0x18e432685e70d06) (w 0x1c4613c81468c6b 0x1242269c25f09a5 0x13847054773870a 0x1c46447871089c3)) (q (w 0xd1a3bec2ff1761 0x9f41074207840e 0xd1e344888a84fb 0x24aa344c1a103ed) (w 0x67c007479f82c2 0xd640cfc0d501c2 0x1eec38884cb05fe 0x1e8630c83b686b3))))))) (q (q (q (q (q (q (w 0x12dc29187ab882e 0x354070867511b2 0x157c3f88e788f5b 0x4ac3d6455f8f96) (w 0x1fc43c2412b8996 0xae448d89950f5b 0x157c169849f0256 0x1f2c38883590116)) (q (w 0x57c3d687ca8257 0x1602095c2790256 0xd6654c850f18ee 0xd64628870b1359) (w 0x11cc251848f09ea 0x115c3ec8033152e 0x66c090812704be 0xdc43e4879d0f96))) (q (q (w 0x1ef424f83e90cc2 0xd663e2812b0e22 0x197c29085bf0bd1 0x1b8434185e7082e) (w 0x388c47d45818f76 0xd662c083588b7f 0x123c27b80190b7d 0x335c5914019891a)) (q (w 0x23ec2a28657172e 0x34d442645bf853e 0x1a9c12f86e30b7e 0xcc07b8a6f0d92) (w 0x66c0938121065e 0x9e43ce81570e12 0x90409045bf8f7a 0xd642df87c48483)))) (q (q (q (w 0x1f0438885370256 0x170c04b412b82b6 0x4ae09587c0812f 0x924126843915d9) (w 0x7e46be8097041e 0x224326848504aa 0xeac1e58c8883f3 0x1bdc56e42498a8a)) (q (w 0xaac17b87170efe 0x3321acc12b0f76 0x39e417340cd86b6 0x1c443e28463060a) (w 0xe5c0f942e78256 0x4c0f9435b91f2 0x9f40fc4397824e 0x148c05a4097812e))) (q (q (w 0x544e7848f082e 0x4840f983d901ea 0x25c3f38745024e 0x1e743e382551afa) (w 0x18e41f4878506e2 0xe5c1ad401588c6 0xfa400a83710f3a 0x4ac23182e70e22)) (q (w 0x563e487c506b2 0x4ac00a86350f95 0x25e1c98cfe802b 0x223c0ad80150f79) (w 0x76c4f140158f82 0x2d6343864d0cf6 0x52095c28f07d5 0xf8c05240159106))))) (q (q (q (q (w 0x12602485870b16 0xec2052c88f028d 0x120415a800f0326 0x25240c68417041e) (w 0x7040e3854909d6 0x132c202418d8766 0x64e1eb84eb0116 0x2240ac41c18f3a)) (q (w 0x904371415980a6 0x253c19d836303b7 0x5cc0ac81330342 0x1eec43088a50432) (w 0xc2c0e084eb0336 0x18417941338326 0xdc43ce897d0c6e 0x4cc0e2857f0c62))) (q (q (w 0x1ef40c983d709d6 0x1860ad8015014a 0x2dbc241860f001d 0x131c1eb8027142e) (w 0x5405284eb0f86 0x7fa013c061000a 0x9e401340619702 0x1a1c1a980ac804f)) (q (w 0xb6c31682b10c6e 0x220c01340a585f6 0x7a4271800e804f 0x10f416582ad0312) (w 0x38c40b87d30f9e 0x17bc6b740ad860a 0xab40c4800f041e 0x1f4c3e7843d0596)))) (q (q (q (w 0xc1431b80e3102e 0x15245fd818c8267 0x2c20acc4eb0c6e 0x16ac66086010092) (w 0x30045fd85cb076e 0x56404484eb0c6e 0x3c38783568093 0x71435d81c3190a)) (q (w 0x543dd82ab05ee 0x1a0c03040b1804e 0x9c05640618bce 0x9c00a8133002a) (w 0x208422e8848815b 0x63649885de8267 0x11241938453081d 0x1ecc1c6815714fa))) (q (q (w 0x4ce09980cb104a 0x7063e287bd082a 0x1484622800b189d 0xebc4a58417076a) (w 0x18dc2a482550ace 0x1f1409987bc8017 0x136c0e082d30016 0x5401380b1015a)) (q (w 0xee40b9816a8017 0x10041c2850d0ab2 0x22402486310a86 0x2c0ac83d709d6) (w 0x3a013c027002a 0x1e12024c0790106 0x56423187c7004e 0x1f143e5800b002a)))))) (q (q (q (q (q (w 0x9e2f080608017 0x220c0ad80150016 0x13ba005c7c1111e 0x5340174015835a) (w 0x2f3c1d183a50136 0x2c2c1e888d90d32 0x19346a484b716f6 0xbe08984cb0cea)) (q (w 0x2a6420e850f1561 0xcb419584f5089a 0x9bc550836f0a62 0x35f428a840480f3) (w 0x323c1fe812f06ee 0x106403c81510a0e 0xbc2808523082e 0x1eec08986750cc2))) (q (q (w 0x1f240a384cb0016 0x10cc5f4867e805f 0x2a5c03c899108e6 0x115c70f80550932) (w 0xdc458c81270242 0xbc00287c90f3a 0x51c1f4800b0cc2 0x143e187c50f96)) (q (w 0x157c537879c805f 0x5d40bc80530dc6 0x282428f8d7b066e 0xa7c3e48b911af2) (w 0xbc1af82d303aa 0x1b8a017c00b04de 0x2c645378e1f1a6a 0x1560cd81570242)))) (q (q (q (w 0x1f2c08f802f0195 0x2b7c1c0402f8f8a 0x9340b7879d14ce 0x2b145df899d048e) (w 0x19843de87bb0d0e 0x1e631c800b005e 0x1f1a017c02f0f79 0x143e18c6f016a)) (q (w 0x143e18079005e 0xfd46a4402f8016 0x1f4039800f0faa 0x18ac1dd862080e7) (w 0x1e631c84b9096e 0xbe447802f0f89 0x172c03ec7710c01 0x1f12041cad90fc2))) (q (q (w 0xf3c3df809b88ba 0xbc3dd8113015b 0x19c447f86008163 0x57c5bf40b58b96) (w 0x311c34c87a08267 0x26c3df83d70996 0x148420b802f06be 0x2c673f80b10a46)) (q (w 0x1e12056c0ad005d 0x2b448c8463037a 0x2cec3df40ad8f8a 0xbc3e380b50136) (w 0x2b40058c6f04de 0x20a04dce7f0162 0x1eec3ce8da3066a 0x8dc4c887c68107))))) (q (q (q (q (w 0x97c05a8a991676 0x1e741b88da30336 0x198422e80830f7e 0x2c04d826f005e) (w 0x1e72017c7c51cfe 0xbc04d800b00aa 0x3dc07f402f9cfe 0x1f1202ac9bd1ba2)) (q (w 0xbe44787cb005e 0x20e2a485931291 0xbe002802f0f85 0xbe401881131185) (w 0xa9c355409b8556 0x188407a803705be 0x105a03cc1ab00f2 0x1e429185211afa))) (q (q (w 0x1e1428f8d7b0026 0xfa4137864d0f92 0x1eec08e80cb0996 0x2c231826f0136) (w 0x110c1e54013805e 0x5f42e885f3006e 0x5dc2a28a951462 0x1f1c28f8d7b0356)) (q (w 0x32c1f4826f0f92 0x1eec08e849f0026 0x2c017826f0136 0x2e743d540138f8a) (w 0xf5c2658223010e 0x7c3c2845d0f7e 0x1f14017801308c6 0x4e017801f0f7a)))) (q (q (q (w 0x34d43ce80450f75 0x172c300821f1592 0xdbc19a831515da 0x4c13783711542) (w 0xde326802f0016 0x1ebc11f802d0f61 0x16ac2e086010126 0xdbc18a835f076e)) (q (w 0x1192016caa104de 0xb43e240798da2 0xbc01b843906e2 0xb60058013093e) (w 0x2ac42da876b14f9 0x1174300844d043e 0xb60168e7e805f 0x63201bc0371cfd))) (q (q (w 0xedc2d58601047e 0xdbc298844d09ea 0x1ef420c826f06e2 0xdc28084391106) (w 0x15b4009800b0cc2 0x1ef2009c7c5005a 0x28bc167402d803e 0x1ccc26a403781da)) (q (w 0x1f2c44780128137 0x16d2009c7c102b6 0x78a056c60108ae 0xe7424740b181fa) (w 0x4c2c087c2816b 0x319404940ed800a 0x3fe08985ec81fb 0x27cc2f38b8105e1)))))))) (q (q (q (q (q (q (q (w 0x35e43e4414d8d06 0x57e0a6801282b3 0x18e458d81590015 0x4c2fd8661160a) (w 0x1a7c2e5820282b3 0x2c07e81d7102a 0x4c0ac80270026 0x19dc03040fd800a)) (q (w 0x1f0c0af801301fa 0x19dc06640fd800a 0x5345c08061082e 0x4a030c6830bce) (w 0x3dc5f940cd98ca 0x293c00541598d46 0x18e4066854b00c2 0x3b40ad835f0026))) (q (q (w 0x3f419a814c8017 0x4c00587c301da 0x4a005c7c5000a 0x143e1800b004e) (w 0x2c1a380128017 0x134c5f9400b8f82 0x4e0ab829f1722 0x4a013c9b30f89)) (q (w 0x21840ab832b0e12 0x1860328b268027 0x196038807b001d 0x2dd421c80c50969) (w 0x51c261847b0c72 0x10fc49e40718016 0x1c4260810100d6 0x1ae005847b0c72)))) (q (q (q (w 0x1ee03a879f001d 0x1ac00580dd00e1 0x1c60aa8d6080d7 0x1f2c0058ae50195) (w 0x1ae44787c500d6 0x183446c88ef1615 0x1aa062c4c317ee 0xc3c1f7406b84f2)) (q (w 0x3360188aba8197 0x1b84035851d004d 0x1ac2918521082e 0x3f631186c281db) (w 0x31411e87eb0d01 0x18e43df84c30742 0x2c2918521082e 0x1f34035c0ed00d6))) (q (q (w 0x3b61f885a6818b 0x1652080c0570892 0x25ca0a3c7bd0d1e 0x5365d7825f030a) (w 0x5320afc33d02cd 0x2d9427880010d9a 0x51c294850b08a6 0x53606281450f3a)) (q (w 0x97c393831d1639 0x59e2298aad0892 0x5ae45289eb10c1 0xcd41c688df0aa9) (w 0x232414a85ab0f5e 0x1e943c1868f1926 0x53422f8167028e 0x51e3e080c5028a))))) (q (q (q (q (w 0x114c093805f0201 0x4063df81470f82 0x51e1a188530cdd 0x1a6a080c52f0201) (w 0x346435b84910da6 0x536251829f10ae 0xe1a0b7ce571a49 0x25cc07c8baf0432)) (q (w 0x1f043df81010892 0x19a44c4866e8203 0x5f60ca8ac282ef 0x63607a8dd10f39) (w 0x335a0e0c1d1001d 0x746285852b03f6 0x13dc27a8e1f13c1 0x7440b38a4702ee))) (q (q (w 0x14b40fd840e83d3 0x11240f9c50508a6 0x7fe00a84f083f3 0x7fa101c72714e6) (w 0x114c1018a7506ca 0x11240fc8167148e 0x14bc0b341e983d2 0x5d458e41d183a2)) (q (w 0x13bc02c81a503ca 0x291c3938a7309e2 0xfc40ba81e480b3 0x29d453e899f06ca) (w 0x59c22980590c8e 0x7a40e8844903e6 0x3140a285fb0202 0x59e631878c80b3)))) (q (q (q (w 0x59a0d2c1750661 0x1ef20b3c78d02c2 0x51422f816714be 0xb0202cc0590f76) (w 0x1e920b3c2bf034a 0x2aea0d2c7af1ca2 0x254c0e881a50a5e 0x7a6199879c834b)) (q (w 0x14040c68db70971 0x2bbc0f1418d8c82 0x13c401c861513d6 0x25cc0b7848d01f2) (w 0x6343ce80691ba2 0x136c0d2844903d2 0x149c06287bb00b2 0x1663df81450202))) (q (q (w 0x5be08081d10189 0x35e442b8a5b0645 0x5ac3248341153e 0x13dc27a8b85053e) (w 0x4040628c6f136e 0x57a0b7c16f00b2 0x339a0afc0c50892 0x21840b584f10352)) (q (w 0x57c06289b70892 0x16602c810102de 0xcf46f9885719d5 0x1643df415f936e) (w 0xafc4f782c080b3 0x16442db836882df 0x38ac142418d8a92 0x5b404241a5867a)))))) (q (q (q (q (q (w 0x9ec17d8ad4810b 0x145c28d86f282db 0x7a61df851083a3 0x1d3a0f9c5d109ad) (w 0x7e619e8c4301f6 0x7fe26081d10bed 0x33846678b0b069d 0x36403a42038d1a)) (q (w 0x4e401481f481b3 0xa603a829b07c6 0xf4a051c5e30145 0x44c01183910c5e) (w 0x88e1eb863d0996 0x78a11bc4c91865 0x212a11ec1a7046a 0x91e413883312a6))) (q (q (w 0x62e17d80490315 0x15240e284150b0d 0x5b60b6893e849b 0x3c650080f1082d) (w 0x1e8a13ec6470e4d 0xa3c3c2412d825a 0x8140db8ce6851f 0x1bec34d83310daa)) (q (w 0x864339832f01ee 0x160c16089d5052b 0x215c09f429b853e 0x51c27384d08563) (w 0x8e40b542b584b6 0xb2e2e684a9053e 0x19a216dc2151bdd 0x93216fc5d30a16)))) (q (q (q (w 0x395c56142e78c7e 0xbce02c87c085e3 0x2e1443085a51149 0x1ac3e1431d853e) (w 0xcde31e83e48647 0xd0e260897d17a5 0x1a4412286cf0f15 0x7e43e643478982)) (q (w 0xc6a0fcc7bd0e12 0x17c3e48a9707c6 0x359c093812100ae 0x217c0fc83370686) (w 0xc6e42f87bc83f3 0x4fa1a1c461068d 0x24a41ba826b148e 0x14e43e685010b06))) (q (q (w 0x1eea1a3c4c1053e 0xd1c3e488db01fa 0x54401384c10636 0x218207ec02703f2) (w 0x3b2085c10b0536 0x15c02f844b08aa 0x3b607e87c1024e 0x9c1f387650215)) (q (w 0xd342d58de68217 0xc7c20b41f9848a 0x10541b480cf0b82 0x91440281f90a92) (w 0x5441f483e70d22 0x9c08587bd066e 0x25c22586b8819f 0x1d942c180350aa2))))) (q (q (q (q (w 0x2b041aa4035853e 0x298c247849106c6 0xd601a87ba8217 0x10542b0873506d1) (w 0x24442b141f98a92 0x3442b385170c9e 0x1f1c2a4841503f2 0x7e63e48385071a)) (q (w 0x149c0fc810b0f99 0x3b406787c1006a 0xd63e1802701fa 0xc74362846102b9) (w 0x9c3298abb0a4e 0x3b61ca880e819f 0x2f4a067c0cf0069 0x48c4bb80f50776))) (q (q (w 0x1a42608d15070a 0x16ac1c2814081fb 0x9ac300848f048e 0x2a5c560823b08e6) (w 0xe402a84f111ee 0x149c3e08dd10336 0x5cc4de844b07d2 0x9bc6d5817902ea)) (q (w 0x15631e80fc8073 0x3f662180f702bd 0x1f2401c80550f85 0xd60138035019e) (w 0x6d415189d711f5 0x1b3436b82410c4a 0x17c0ca86e31586 0x1734093821d00ae)))) (q (q (q (w 0xe416d821c8073 0x115432c890e8073 0x33e33c825b0896 0xe62e685270072) (w 0x49c02b805f0ec5 0x173c10d82c28217 0x6d62e6814185b6 0xe601a8039004d)) (q (w 0x185c1508a590cd5 0xb2c0fcc17d057e 0x191c0f4421b8b9a 0x173419e86431bc6) (w 0x15dc01e857883d3 0xafc1b1886c807b 0x7a401e861b0c26 0x37340bb86e70eaa))) (q (q (w 0x149c06785cd0436 0xd401385cd0282 0xa8401e40398072 0x5060be82bf0c36) (w 0x7a608d82451011 0x15f201cc0390f99 0x1d9a0d6c3c5035a 0x17340d6821b82fa)) (q (w 0x8760da8527019e 0x9bc51584551929 0x1db40848e41043a 0x65437386e90d4a) (w 0x1a409181b50ece 0x33c2e681ad0b76 0xd401387cd0a4e 0x9e11083230072))))))) (q (q (q (q (q (w 0x201a01acba10c01 0x1f2a01cc11b048a 0x30c43034027804e 0x33e260847b1ace) (w 0x4fa013c0270f39 0xbac42b82b50ebe 0x4fe14f8929067a 0x19046b38add0fc9)) (q (w 0x24fc47081ee835b 0x1f2434787c30c7a 0x14643e241ef804e 0x7be3dd81ef0f7a) (w 0x216c10ec4bd004d 0x1544267424783de 0xa6e1f3896b1026 0x6840fb82930f09))) (q (q (w 0x119c14d89291b26 0x12fc14f83e90d1a 0xc2c452817306a2 0x9c12387c906a2) (w 0xfec3fe424783de 0x91c3ff8e35097a 0x17ec1f481ef0a4e 0x3143e141ef804e)) (q (w 0x1ffc0358808848f 0x7be0f782468537 0x8406886310375 0xa4417d830303ee) (w 0x1ef4010c1c5097e 0x5cc2cf878481a3 0x15c02f8a971c82 0x1c4093812100a6)))) (q (q (q (w 0x3443e2815705a6 0x1f0c0f780270f92 0x1f0418387c681a3 0x1a3446481bb8d1a) (w 0x34410e802703df 0x1ac41c40d18f86 0x2dc068421d909e 0xad602c882e81a3)) (q (w 0x25dc0d083bb1431 0x38ec0b9838503c2 0xbae03485b708ce 0xc0e34785ff0f09) (w 0x117c1818c6f1025 0x2002181c7bb0666 0xc34181883f18de 0x2d4a181c0d1004e))) (q (q (w 0x23843f784170bca 0x1a3c6708cd1058e 0x151a163c63d1026 0x39044d280691632) (w 0xa34171430782f6 0xc1c0a887bd051b 0xb4c01382eb058e 0x242c52842c78666)) (q (w 0xc44408836706f6 0x26946b681a1051a 0xb1c55d883f02a2 0x9c31e82eb0606) (w 0x1f0c3e480d100d2 0x15417581ba851b 0x9c3e4828d0f86 0x203a02ac0b701a2))))) (q (q (q (q (w 0x2112068c81900d6 0x18420ddc83500d6 0x2baa146c3c70b6e 0xb1e55e8a751b76) (w 0x5ac0b782bf008e 0x8e42a28657053e 0x9fc3444047853e 0x22941898ce702e6)) (q (w 0xb8e14f816b057e 0x122414680470f8d 0x1f1434782910202 0x9c1f487bd0f86) (w 0x1a3c0b6404780aa 0x14fa0b6c0270f76 0x5b43de428d878e 0xd440134047808e))) (q (q (w 0x11e12387bd008e 0x15d4234865b02ed 0x189436983f3077e 0x2e5439c87550482) (w 0xcac73880130dc6 0x21844b28abd0432 0xa7c11c833d114a 0x29fc6d1416d9b26)) (q (w 0x23ec13b854513ae 0x1b7c69e86cd0dda 0xcfc6d142418dc6 0x2fc12042eb846a) (w 0x42c54b832b0546 0x97c090816d1b26 0x55c093805f00ae 0x12f40f7405785d6)))) (q (q (q (w 0x15c3e180270f8a 0x9c2fd8055008e 0x192a023c221048e 0x15e0be8ac30ade) (w 0x1bac30d8e57057d 0x1d9a02fc0151626 0x36aa02fc05f05e2 0x17a085c1750b9e)) (q (w 0x2aec03881570a5a 0x1a411e810b0246 0x1c6323851080bf 0xa846fb806700ad) (w 0xf143b381231586 0x16ec034823d0216 0x5dc038866a80af 0xd9c3aa89bd0aea))) (q (q (w 0x1d9c02b8e7106c6 0x42c55d83c5077e 0x15e02f8069047a 0x1d9c15f861b1625) (w 0x57405581e280cf 0x1c6c30f86c70ae2 0x1034237839f09ca 0xa8418c8e571bee)) (w 0x2aec0be8ac30bae 0x8f4033805f0b8a 0x1a4091810b0b76 0x1c602b89770836))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,127003794268213),(5,2089172),(9,3800466164085841895449),(10,463910897015136263),(11,3726683684792017559557),(12,16617317551517594937769367498180067365),(13,1744983),(15,12953264180),(16,8892371093252379959336),(17,8523364151435908800665),(18,9076766458802043297844),(19,131951596478517),(20,12756542094899420885523870763743354154923147069639450489389096),(21,8892402627248280756276),(22,10268180532),(23,2292184662248006083130300085698564),(24,100609676443681),(26,48362382979952464219717740),(27,97867273379892),(28,131956496408688),(29,4764934151),(30,272377942098461814094416937000),(31,792721505079361671),(33,574460400068223070638363279400),(34,100609676443673),(35,684587279091826713),(36,110510717607976),(37,609133602681357538039763304520),(38,7969822193993922060423),(39,123709488177236),(40,132506520821961),(42,684603223352713241),(43,2576143349365575092882066626650137),(44,7933054824773782773813),(47,314470623701901967925023416345),(48,2271810629665761341916591599796233),(49,4888632711090813229307391123071159),(50,80274080735272),(51,31132053703081618366078999),(53,2089175),(56,2576143349365575092878218335952921),(57,8191322753160126275721),(58,84122438541352),(60,831929862539108765278161731600),(61,65289115531148881195745320),(62,8855446067257816236080),(63,84121834528808),(65,127008962617545),(66,68010047175509187746734120),(68,110510650499112),(69,110511187370024),(70,436884902009708561),(71,7379346223155702169641),(72,4685968447310448222249),(73,8412152194057900466201),(74,132506520821832),(75,508962289807433805),(77,574473397053909693417846382644),(78,70125667499472765261512836),(79,4990042282926429514364092131991689),(81,77380144826435018595885209),(82,1148544911525994536),(84,8892371100951109099721),(86,110016419044542854359023660),(88,26391030841349),(89,83568722870296),(90,97926681120450758465617924),(91,83569729527861),(96,14905541230836763238432),(97,1085493419445919908),(98,1761406),(99,7969898751338826875013),(100,123709488275508),(101,7859177766594483224617),(102,6751837129488111837209),(103,1040455223410860215),(104,105561572687936),(105,968374535534575763),(107,84122639949876),(108,959350843269783592),(109,16175079629),(110,123709488275657),(111,117107988783156),(113,10268876852),(115,84122639835188),(116,65289853400911829846237224),(117,8523427205130166542482),(118,123709420126272),(119,972894631594893445),(120,65289853491010213759819911),(121,117107988668468),(124,50583239622709),(126,38385793097221177853812740),(127,9076766462650870865972),(128,7933054824773782511656),(129,106115153920072),(130,65289853400928322722005124),(133,328791912876417049),(135,972895729965523097),(140,76775645023141755612676297),(141,15101075511),(143,1753300),(146,14362787894),(148,65288783404191010264350866),(149,869299194036363304),(150,7859132685512864088088),(152,569517405213601089508321861672),(153,112710210715793),(158,72845197092194933309243432),(159,21103786597939537528162949489620328488),(160,2576138397604606209043434815455272),(162,16107765857),(163,572008833413980207),(166,27808467073957205939494936),(172,122407318197095717618630660),(173,1753173),(175,38385793097221177853755396),(179,11658630516849982717993),(181,288262265680338990),(183,288265014325166126),(184,572024226576769071),(187,4685968442362645880865),(190,4685968425869702971436),(192,55529699713069),(195,132506789158952),(196,95118829191208),(197,571997214338024133840788168744),(198,1085494519157923893),(199,90718635196456),(200,15435874391),(201,1040449724912705576),(202,69826370838587),(203,1085473625417711668),(204,101165338615860),(205,4362559541),(206,1026915284114505769),(207,534855084150508445652820860968),(210,534855081420070523183892455477),(214,1031448024156119223),(215,571987392802971655),(217,17115838899636491119977047892611629080),(218,572019281995669549),(220,454903699236659205),(221,123153758814294),(222,10268844165),(223,96218475716648),(224,609136020495963651068765700137),(225,968374534258720808),(226,127005875298344),(227,127004801294376),(228,4685765758937326682129),(229,314456416978594864540265103366),(230,9445746395516646293705),(231,819750800901324841),(232,1031448024693006549),(233,574473698252265853157117050920),(234,864792845494951977),(235,12952436760),(237,17531453764976303055044633),(239,7933032307332046069895),(243,51682885181459),(244,139653077803134),(245,1080994217998942356),(246,3726530566804478533678),(248,1153053461304311956),(249,18777576760563608337073105003390361644),(250,6789194543930004275240),(251,8560118009300832780328),(252,38387453344720758921084972),(253,15090008645184774283296),(254,8560118009300832550952),(255,1085493419378925781),(257,8892375602351042011312),(259,38083524784860919811653676),(260,1013431976379097233),(265,270246217769164845),(267,4685968437415044980791),(269,314470017799947949633475780614),(270,126452293746774),(272,87),(273,628946386261009647637865357465),(274,14905424110857367175174),(275,3578961118363446878225),(276,1753172),(277,15302574180),(278,17593863954439),(282,69825900978223),(283,1013428127551135879),(284,572013781216280623),(286,572013780679335944),(289,140203907670241),(290,15101075639),(291,1032278),(292,443777057683087131073410541561476171431961),(293,1035951622306185270),(294,9076870067985376010280),(296,1031430430359216180),(297,98834371735454046510235724),(298,125905154768936),(299,508967235394977837),(300,571992889958408224),(301,572024230469435439),(303,35737685041184),(306,79169199546393),(308,123708884222145),(309,572019281391788079),(310,3800322043399268081672),(312,132506520723649),(316,2089201),(317,106114751782952),(318,1824027676328443980),(319,132503634845736),(320,9076811512392852299977),(321,14905541204447678767136),(322,65289927034751441219412030),(323,1031425480005681192),(324,8523427205130166542489),(325,21103989439366432363430127152033824793),(326,1153054011127267368),(327,106114750677008),(328,132504104607784),(329,132503030603816),(330,16948955171517620454121339030194929668),(331,8855301943827497320489),(332,1153045214162247887),(333,100064014549046),(340,572019281996005446),(341,12282388532),(342,12550823988),(343,12013690932),(344,2068959301668795535373010177687591),(346,69521167682665951664021557),(347,486445391383535689),(348,4361215774716056541024262223462453),(349,572017632728301606),(350,572019281995743270),(354,132506252468439),(355,1416230726913161521475881956690836822366928900),(356,101167016476724),(357,4685981958109263224885),(358,828760198978109492),(359,97867541938228),(360,101166076821556),(362,572019282331172911),(363,1013419880273739830),(365,62129789444141),(366,74356059205296692592427048),(367,572024230469443663),(369,596757223421781020734904451112),(370,9076694401206528942132),(371,1071983720276615208),(372,855785096552431766),(373,4685936918814521679897),(374,7969822190145161576488),(375,8892362086603417518213),(377,968390481539768373),(378,314470925711986937148620578848),(379,101717106917416),(380,101717107744820),(381,106115288719400),(382,65289927187904618030112900),(383,101717107744808),(384,454914145603985449),(386,101715093651496),(388,8560320698773867495464),(389,864792845495762997),(391,864792845495762985),(392,864792843481686057),(395,1416249785051858071799064795492179242675150872),(402,8523427196324475748404),(403,1842012383460196377),(404,727939574434689301094127222825),(407,1751930493294796804),(417,68010010412647417270313014),(420,38083524775852071021019158),(421,9445746393866841956545),(424,132506252222517),(426,69825297276990),(430,2576121054958855040454845513539602),(432,100615582810164),(436,8707908163813706997813),(438,123709488111769),(441,1013432526336352460),(444,1933539),(447,8302003219252859027591),(449,4132561606656060268602),(452,1130522268155822230),(453,9445795934013035692182),(455,9445746393866841956377),(456,628947897159993720095716720790),(460,572019281593229374),(468,8523364153085176357047),(469,463926289104052231),(470,117661972824128),(473,1040457422434017446),(478,69218419628781467808890904),(480,9261238420729274294334),(481,414377900197019673),(483,132506789388328),(484,110510717673609),(486,116560447070262),(487,8523395679382079217814),(490,7895855035226115022873),(493,125904349462568),(495,123708481478728),(496,16175169761),(499,123709285892160),(502,117661972742198),(503,14295695412),(507,609136927743874817037295599753),(508,4685909891720541642777),(513,571993588077164205907767263272),(515,8449577165794013380660),(518,3542202751401538994252),(519,224306412503116),(521,139653010940109),(522,128108608659496),(529,4021840609816753848364),(530,70126220505421030774784055),(532,15034138720),(534,15436791910),(536,454910296910798856),(542,828746453001601064),(563,132506655170724),(567,3542202753600629358668),(570,1013432526134952140),(571,572017630178107414),(572,15052948535398095282194),(574,8449577176790337634356),(575,174278633439308),(578,128108474212392),(579,56629546967087),(581,118761551634566),(585,97926681115942210632744964),(589,4685981937217938071569),(590,4685981958109330333737),(592,8560329699926144655505),(593,6174711827),(594,1842007436060737580),(595,240188478282967621948766896172),(596,69826370822199),(597,27204004132632391682940934),(598,534855081420025466296696496169),(599,98531513046213137300832328),(600,237713202851810145944050450476),(601,21442154643463),(603,999917878962077846),(606,132506252402901),(607,132506789404712),(614,1013431976244879520),(618,70126147164364328548991125),(620,2576145825246096493595024995975200),(624,53882311630898),(629,128108608430120),(632,414377900197355526),(633,35738289020960),(636,191321466445908),(638,191321265094740),(639,106115288719412),(641,7932928714642998607924),(647,463926291318824992),(649,106115287646248),(650,1080992019110461481),(652,38387158345440414719606809),(655,4169428067157797052452),(665,69820151992624458739548185),(666,137454054793377),(669,1076479072627450006),(670,46196027622608640038666204618059489286),(679,4501496501875354517541),(680,55531981676597),(681,8523364146484884848772),(683,15100993600),(688,1040457421293019176),(692,8523395679932774555780),(693,72846377769395041106174084),(697,8560329692229227651207),(703,8560329705973257527336),(708,1071984270166769830),(710,572019282331312175),(716,314463066513378650913555816466),(717,238718269719232517),(720,463926289573814279),(721,7932924208294592192552),(724,9445602264932789157928),(727,572019281996062765),(728,141303418191936),(729,4624921767930179880644877101359236),(732,9076811514592278274198),(733,4685936895723972141081),(734,120411020501145),(738,30528070413127668145135641),(739,495452590437032015),(740,887265758219247657),(749,4685981958111276572727),(750,463926292661289037),(769,140752589619345),(770,16779190511),(772,1153045214095122592),(773,8523368657784918974599),(780,8744729581171271843976),(787,8191327264458147291289),(797,16107044951),(801,572024230267854903),(802,8255217732),(808,69823399006939383589814312),(810,7379382232158222712856),(811,463924641380319239),(825,2361457991252017717270),(828,69825431330863),(830,139652204838999),(834,8449437548705657290792),(837,132506520658097),(843,828752501658509364),(844,110511187443849),(845,216055242866692),(846,218254266122244),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,139652339761278),(854,3252489),(855,3318025),(856,37936372719621),(857,8302003219252859297939),(858,1753301),(861,968375087236694163),(862,8523395679932775022742),(863,3350807),(864,69825297080375),(865,14295408774),(869,3219749),(870,3252517),(872,62129655373872),(873,37936842579973),(875,3252519),(876,3285287),(878,3350823),(879,216057927548972),(881,217707194990636),(882,4685909879623900274705),(883,222105241501740),(884,224854020571180),(890,1153045214095024288),(891,101167016222772),(892,432396697558696012),(894,8892402627247341117606),(895,14905261975772955222054),(898,4685936901221664596009),(900,247727118711201797),(902,8523364153085175996551),(905,101167352021044),(906,3252549),(908,3318085),(910,828762947018973236),(911,2576138397605417973879515526840364),(912,3252551),(913,3318087),(915,222657145061452),(916,14942268070955837972498),(917,217709342736460),(918,14757823148216879308818),(919,132506252402833),(920,224307217989731),(923,106115154214964),(924,3318097),(926,216060880781411),(927,30226281806193013062418436),(928,117107988676660),(929,118211795820596),(930,10000318516),(932,968358592548855860),(933,3318109),(938,3318111),(939,1031425481684066356),(941,3219821),(942,59380406329385),(944,549493036313665555),(948,3285357),(953,13221199957),(956,135802035404852),(957,2097363),(958,65289927183388373549121576),(960,117108257235078),(963,12282175540),(964,101167351889972),(972,8265010621120264978484),(988,55531041890309),(999,101166076862516),(1001,12349235252),(1004,46732801024005),(1005,30239321432071),(1006,38385424153325907137044505),(1007,314455812589526081664652034054),(1009,8560329705424642711688),(1012,4685981958111478079526),(1017,7933005263191407755399),(1018,216195324518277127),(1035,101167016386612),(1065,61026586763311),(1067,34088551882759),(1069,214),(1070,16175079637),(1072,4026982453),(1073,15101075640),(1078,572024230469492798),(1082,34088551882774),(1084,5192893615759873407663182630666416),(1095,2089185),(1097,977365238222078024),(1106,3691421732),(1111,8449622213886123122823),(1112,572024229194113079),(1113,10805780544),(1117,106115288473640),(1124,17181843685),(1126,141303418437728),(1127,3320765255823988736044),(1132,968384434159108228),(1133,123709488275604),(1136,2097379),(1142,17181843661),(1144,571992890495336480),(1149,88255274473445787856863236),(1150,10805780576),(1155,65289927250955564112724121),(1165,84122774044758),(1172,571992890495352870),(1177,33854018585810625662386222),(1180,572008834085085222),(1181,38387195238940657437827113),(1183,17181843630),(1191,34088551882790),(1195,6778691661),(1202,571992890495377446),(1204,191321466445903),(1205,8412616123095850721344),(1208,752156666665238569),(1209,50583239565348),(1211,328801260268757017),(1213,38085258954455229361668140),(1214,10133700633),(1222,10804731912),(1227,1819489987813892140),(1228,69825297104947),(1229,247720521641435143),(1232,30240126844950),(1235,17248952384),(1239,999917329071923353),(1241,16106922057),(1243,571987392802971689),(1246,328789163828887577),(1248,572024230469492830),(1250,139650863194285),(1251,106115691372716),(1256,972895730301067411),(1258,55528894382085),(1259,60480052568102),(1263,1144046262788087982),(1269,288263915149049893),(1277,8523251547150365376687),(1284,463901001746030614),(1285,17181614132),(1287,9445818460256972906672),(1300,74356059178275094828253334),(1301,572019282331623472),(1304,56631627399206),(1305,1933435),(1315,69825297129531),(1316,508942496181723153),(1319,125348016988201),(1320,454896551270432809),(1321,27203708975708466122588185),(1324,2361467000100808409132),(1328,9076766467046702309459),(1329,46733808074805),(1331,53329065615377),(1335,1787959290313760772),(1337,1819489987478298665),(1338,69825498669118),(1339,224307956162650),(1341,1837538474539622462),(1347,15053115183429459910750),(1348,118211795820692),(1349,1933491),(1352,69822679752751),(1355,3173083187703512612868),(1356,4648863265240792809516),(1359,69827176439887),(1360,508942496047636512),(1366,572010485097603104),(1367,105011884277854),(1368,4021840617514677665836),(1371,30238717452307),(1373,40134926139417),(1374,34088551653395),(1376,6443229277),(1377,288263915149049900),(1380,274751466596843564),(1382,4685936903971114770473),(1391,12953329680),(1394,1040453574143418569),(1397,441397847553171511),(1406,4132503067558425493520),(1416,7969961829224622252167),(1417,56631425687559),(1420,22542136057861),(1425,3726656680789526233092),(1435,787368252881775604444546121774),(1437,1071983720276877513),(1441,50583642480708),(1442,972895723387936791),(1443,15839117484),(1445,572024229395554366),(1446,1040449725718405270),(1453,8560329700476840386696),(1457,1824027674583752780),(1458,1783495277937418316),(1461,59380406698061),(1464,70126110225840185124921542),(1466,118211795853513),(1470,8523395679932774531204),(1473,117108257234996),(1474,30240126869509),(1483,6913015887),(1494,88859811120687052333850660),(1495,55531511914569),(1509,16779092141),(1519,125908511531209),(1524,6376087637),(1528,4685981958111276490793),(1530,1153045214564901065),(1531,118761551634565),(1532,132506252460192),(1535,1013428677844263072),(1536,8781695141208057897161),(1539,140744266784809),(1544,972865490711134341),(1545,9076770979996205965462),(1547,436884902143926289),(1549,1085495068914892964),(1554,14430150809),(1560,14497259667),(1563,7969714099905612644361),(1564,571992890830938160),(1567,8781695141207319584934),(1568,571992890495352854),(1569,571992890495377430),(1571,1040449724912705683),(1583,16175112417),(1591,55529028624425),(1604,88859848212345678522023942),(1614,8302034750497363517593),(1631,132506252288153),(1636,35736879570961),(1640,16174915777),(1644,463926291520200745),(1648,2097371),(1651,33539064520742),(1659,6644531285),(1671,139652338819167),(1674,123709488275652),(1675,292766964148019217),(1677,67103352950413652806238343),(1682,4027015221),(1683,53332622811168),(1686,30829305680793252013326340),(1690,508942495712141344),(1692,21762140573662811898560516),(1696,572017632325853246),(1697,14905261978522136944672),(1701,55528894382121),(1711,13503521126143398363185),(1724,463904850171043881),(1733,4685909891719199383577),(1737,40136536694801),(1739,4685936913316963606569),(1741,1842007985816510510),(1742,240188478282967622498522669102),(1745,436884902143983641),(1750,122608030015634),(1753,162179173105668),(1756,17531453733450004876681220),(1764,454917444138770437),(1766,69826370871355),(1772,508942496182009897),(1777,572019281995808830),(1781,67627347927078),(1785,2398355985748178935849),(1787,29140413915141),(1790,123705863905296),(1794,432396697558696005),(1795,432395047955742798),(1798,1022421581367271574),(1799,572024230469156911),(1806,495452588557656105),(1807,35737685041193),(1814,1044945627757215813),(1824,3557064723),(1832,16175112385),(1835,69825297096763),(1842,1736791),(1848,1819489987679658030),(1852,10805780496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c23489690945 0x1d2c00a86b10d3a 0xd9c37187190e72 0x1c46c9819b1ce2) (w 0x2aec02b89770836 0x8f4033805f0b8a 0x1a4091810b0b76 0x15401385fb048e)) (q (w 0x6c1f34015808e 0x1e741108014804f 0x218410c88a4802b 0xcb41098c38808f) (w 0x4541598a2880ab 0x2cec40140578c82 0x17e3fd88050ffe 0x1e443cb8b3b0f29))) (q (q (w 0x2b0c43040678f1e 0x29dc53a8a5900e3 0x9343e340ab8dd2 0x172c085c05f0c7e) (w 0x12443948aea822b 0x1b5436d852b0e7a 0x34b40db87090da6 0x141455e894f10ae)) (q (w 0x576360834110c2 0x34940be81150f91 0x1e2055c0ab02ba 0x91441f40798846) (w 0x233c3238b36822b 0x108c300827508a2 0x5b636f87070dda 0x7be1a285110cdd)))) (q (q (q (w 0x1ffc13486910695 0x2102109c7fb1002 0x17c08a82e7048a 0x102420581ee8483) (w 0x1c412085cb02da 0x1ba436f87590e0e 0x11c439640718156 0x1cf43aa861f0a22)) (q (w 0x6dc36a86db0db2 0x10ec55e894f10ae 0xa8436083410952 0x65415f416d8c92) (w 0xa840b682410b96 0x2ac2038c0ab00e2 0x191c285860108ae 0x17540b881471522))) (q (q (w 0x1eec2b087c68157 0x2ac3e4810b13be 0x1c411786610bf6 0x10cc20f846e8157) (w 0x51e2ea8a910c02 0x104410985610229 0x9042fa85f913be 0x19e4323866f028e)) (q (w 0x8bc2ea80ab04b6 0x1c633085fb00e2 0x27540b788570529 0x2ae14f88a510c2) (w 0x4564a788571a59 0x29d20a3c6e914ed 0x1b7c3838147068a 0xcc231806c828f))))) (q (q (q (q (w 0x14b44ea8121024e 0x30020b6c72b0d5a 0x5c63fd87ff09d6 0x395c53a845702d9) (w 0x51c15082bf02de 0x542e980710156 0xafc150814682db 0x1c4055816d02fa)) (q (w 0x153c1604147802a 0xa8456182c282db 0x4820cac9d50306 0x17f42aa41ef845a) (w 0x12c42058be90736 0x1c6c15f861b1332 0x6542e986e91586 0x20d42758c3e832b))) (q (q (w 0x84c0e28245103e 0x1f12109c46f0832 0x150c0b8822d848a 0x19b410984e50c3e) (w 0x172c0ca82a10c92 0xa8452c41718ba6 0x20d20b8c17102de 0x5c43e440ed81da)) (q (w 0x51c00a80710156 0x5c61f3882a828f 0x1c4055814703f1 0xcc415f4147802a) (w 0x29d439386170e06 0x65610283991c1e 0x186c334852d002d 0x1b200bc9d50c2e)))) (q (q (q (w 0x14b4356812703de 0x129453b406d96ca 0x19a430b8647057e 0x115c102801700da) (w 0x2daa00bc5d508c6 0x10cc237406d8b5a 0x184c323866f00da 0x175400b825b0cf2)) (q (w 0x5e00a8071028e 0x40db894f0215 0x1b2c36e82c1030a 0x25ec3b787770542) (w 0x1b62e5821d0bbe 0x1bbc2da82750da1 0x6dc36a86d70eb6 0x118c085894f10ae))) (q (q (w 0x172c10e806d0812 0xa8414f820680db 0x212a036c06d02de 0x71441e88270766) (w 0x9d40564071814a 0x1b5c0aa875b0dde 0x4540db87090daa 0x3dc0b78ce701f6)) (q (w 0x5ac45288610ce6 0x1c414d829f00da 0x1aec0c5406d843a 0x2940e2883d104e) (w 0x2ac14d40a585f6 0x874036854d014a 0x1ac0f4884480db 0x8c4056410b81da)))))) (q (q (q (q (q (w 0x253c11980ac822b 0xcc43808769022a 0x1c414d885310c2 0x42c0368205043a) (w 0xd2407d829480db 0xa7c452886113aa 0x1b42a680a50536 0x1ef400a8017043a)) (q (w 0x49c0f7853c802f 0xbd4543406d8242 0x1eea038cdcd0dd2 0x118c03640a5838a) (w 0x146406086af0d4a 0xac44b240ad82ae 0x13ac3f140c1867a 0x20dc410883f022b))) (q (q (w 0x1c9a0a3c05f05ce 0x154427c845b09d2 0x2ec33386630c3e 0x42452482a3017e) (w 0x174c35286af00da 0x14c0a381ef0242 0x2ee2e587c9024e 0x19c17380891041)) (q (w 0x207a02fc05f028e 0x19e40d87fb019e 0x13ac1eb80a50b11 0x1192052c7c300ce) (w 0x17c0528551012e 0x172c2e980bb02a6 0x114413e40a58f92 0x180447d85ad02da)))) (q (q (q (w 0x9cc02d82a3017e 0x1a94357806d0212 0x1b340f781270242 0x19e57280668177) (w 0x19c40e84cd1069 0x10cc28840678f82 0x5dc280806717d2 0x30405280bb02a2)) (q (w 0x1b8c39d874d0eb2 0x1f240cd86e90dce 0x66c0ed4067815a 0xd8c158894e814b) (w 0x2960cd8861014a 0x383a033c067048d 0x9ac19f84330516 0x91c056c2610b1a))) (q (q (w 0x5e00a801700ce 0x208c21680dd105d 0x2ac0ae816a80cf 0xa540c187c68157) (w 0x5cc23380ab035e 0x2ae14f88a510c2 0x2ee40580210ff5 0x33e3dd81030f79)) (q (w 0x543e487cb0156 0x12f43e240ab802e 0x204c1a8883e828f 0x19cc07d82950f72) (w 0x5c443088a5031a 0x51e3e4829f028e 0x55640a81031009 0x8640880211001))))) (q (q (q (q (w 0x2a4148868d10f1 0x8426380dd0f7a 0x55425f80bb07ae 0x1f2c05580ed028e) (w 0x861238017002a 0x2d32054c44f119d 0x38b424740ab92fa 0x14c3ec8a97017e)) (q (w 0x1f04093812103de 0x1efc1eb84bf0156 0x14643e587c90f86 0x99409340bb82ae) (w 0x13ac3f180530112 0x51e412883b1086 0x1e443c9868d0de9 0x5cc0fb82930f1e))) (q (q (w 0xdbc0a88153114a 0x68419580c11522 0xcf44b2830b057e 0xd7c00a82d3053e) (w 0x57606e87c482ab 0x131c3f189d10091 0xf5c25f87bb0f8a 0x5543e181470f7e)) (q (w 0x2ec3e48147097e 0x2ee0108017002a 0x51e41d806b10a1 0x2adc19d82271a71) (w 0x1c2409380a503de 0x18a430240a582ae 0xa6c0e2857f0dfa 0x1ac41383d7014a)))) (q (q (q (w 0x20f2052c21d097e 0x2632052c0a504f2 0x209c3f186f500a6 0x55646687c500d6) (w 0x1f140aa82431079 0x8740a384bf014a 0x5c00a80210176 0x8608d824a802f)) (q (w 0x26840d083b30f8d 0x2ee2b087fc814b 0x1ff20a3ca0f082d 0x5ba0aac80d0206) (w 0x2ec416416d8c2e 0x5e05b80168177 0x5a05bc0150f7d 0x100c3dd4177808e))) (q (q (w 0x3d4261812300a6 0x271c16e4185969a 0x7142bf86310f7a 0x13ac31e82110f76) (w 0x1d1a0c5c7c907ae 0xe745f484fb0e2a 0x298c2e586690842 0x17c30b817f01f2)) (q (w 0xafc16181570176 0x127c3e4825f0302 0x6140c5832d1a2e 0x5c3e480b707ae) (w 0x127c1238177002a 0x10b400387c2802f 0x29ea00bc017000f 0x3dc16c87cb0d4e))))))) (q (q (q (q (q (q (w 0x8409182711082 0x1f743ed881503b2 0x2294423817901fa 0x127c411821d18de) (w 0xa7c6fb80fc8043 0x1b045618a5080bf 0x2b9407a8501014a 0x2964db829f169a)) (q (w 0x2ee1d981a10fb9 0x3dc3608a610e7d 0x20b43398ac301ea 0x22943ed82bf0176) (w 0xf5c31e801518de 0x29414f8df7136e 0x2dc00a80170042 0x127c123801700be))) (q (q (w 0x16440d4021808e 0x1eec08b86c280bf 0x129a052cb4d1512 0xb0c30b82a105be) (w 0x16ac03980348177 0x172c22283690882 0x152459d85930232 0x11fa01ac5fb00d6)) (q (w 0xa8427a833105be 0xc0404b82c30c2e 0x1f1c0bd85511a96 0x1e140b287c1006a) (w 0x1ef400a810314ce 0x301c40140358f76 0x1a441c782690106 0x1ef2039c7f91002)))) (q (q (q (w 0x29401a8073045a 0x1ce0ab80aa806b 0x1cc40083a90929 0x1ce23d80dd0986) (w 0x349c29880b509f9 0x368c30f86470cca 0x2fc6a581dd0e62 0xcc0e582a31c82)) (q (w 0x7ec58c8121024e 0x55c141874b0e32 0x2dc00b8035002a 0x7ba041c0210f92) (w 0xd5415f869d06c6 0x1444703861d08e6 0x1e40bc84090816 0x1d5436b8329175a))) (q (q (w 0x2b437386e30e72 0x25e0cd8cc904de 0x1f2c263868d0c05 0x1f0404b87c50f0a) (w 0x20c039849f1992 0x543e480b7006a 0xd60628021002e 0x2eb43fa805d1b65)) (q (w 0x5d4100826703ca 0x200c081881280e7 0xb0c10f875d0107 0x1cc3e58155031a) (w 0x387c0ba8e41014a 0x5c00a87c9016e 0x1e00380350042 0x5e16080bb12e5))))) (q (q (q (q (w 0x14240ab81e70b31 0x5ac0b782c68043 0x22940c1829f10c2 0xa7c11c85450cae) (w 0x1ce588848a806b 0xb8a04bc2710f8d 0x2c8a052c2d30616 0x1b045a58b6509ee)) (q (w 0x5bc3398a6f0c92 0x218445287b902d6 0x25c2a280350cae 0xb2c3e58187014a) (w 0xa7c11c80150f7e 0x50201ac247000e 0xf2a04bc5cd036a 0x65412984870076))) (q (q (w 0x6d404b8457089a 0xda2052c007002a 0x2b62db80ab86f2 0x33a05ac7cb0106) (w 0x91c01a8015014a 0x16ec12340358442 0x172440140a58036 0x1b0c5ef84951622)) (q (w 0x2943df84c3092e 0x11ec00a8007006a 0x202c08187fa814b 0x6c05287c2816f) (w 0x1bec18a8166814b 0x28246fb832f10c2 0x1f0205dc29f1af2 0xbc15f40fd814a)))) (q (q (q (w 0x115c093861b03ba 0x5e40bd85cd09b2 0x97422b802e822f 0x2702017c5cd02fa) (w 0xafc07c86170a56 0x5ec0bc8117005e 0x3f400bc1b5002e 0x540038035093e)) (q (w 0x2d42ce8082805f 0xa841c140838f96 0x352c3ae82c30726 0x554041817b19b2) (w 0x29405d805f005e 0xbe00a8007006a 0x5b200bc0171051 0x1fa46a089c1034e))) (q (q (w 0x5e2e680170a12 0xbe24f802f048d 0x49435480170205 0x2c05d802f075a) (w 0x1c00a8035014a 0x15145cb8248802f 0x42402d82a311f6 0x1c8c36686d700da)) (q (w 0x1b9c37186af0d4a 0x97c090812703de 0xbac017c1570336 0xd600a8013093e) (w 0x2f7c0078b111005 0x11ec2618bf71862 0xd400b406d8f7e 0x130c0394035800e)))))) (q (q (q (q (q (w 0x143c00c407388f6 0xbc15180bf1c82 0x49c3ec8033152e 0xa6c03988330242) (w 0x1ac0098035104e 0x55c0038015093e 0x1440d4019802e 0x6442d402f903a)) (q (w 0xce00586a88033 0x2a84196845700e1 0x39041ae40358b9a 0x1b600a806c80e3) (w 0x201c401859d0159 0x30c3e540738ffa 0xdbc19a8e0d0f8e 0x48409380f503ba))) (q (q (w 0x1cc0bd817302ae 0x1c40bd806d00be 0xd7c1888015006a 0x1c382815704b2) (w 0x20a202fc019002e 0x1442ce85b70156 0x207441d817b0456 0x964010803500e2)) (q (w 0x1c00a805f02ae 0x1f2010c019002e 0xcb41958a99047e 0x20ec1378aa106de) (w 0x4c00d883d04f2 0xd7c29380c50066 0x5c00c802102ae 0xf7c40f4013800e)))) (q (q (q (w 0x660ae80179016 0xa3434d87b9107d 0x16c40c382030ea2 0x1f2c13f8be90a22) (w 0x17342eb83130d82 0x5f44f580fb01ee 0x11c11c81730ce6 0x5c14f8861114a)) (q (w 0x8600c8171093e 0x184c5cb841f0819 0x19e412d82d50cde 0x33c2e68097046a) (w 0x16845184035893e 0x8401a40478076 0x9a010c01902e2 0x9e21480ed000a))) (q (q (w 0x10241ce40218042 0x1b9c52c87190e3e 0x69c6f5825a806b 0x17411e821a80a3) (w 0x1760da85cd0002 0xd60be803514c5 0xd2028c5cd00a1 0x174028817d1a4a)) (q (w 0x16ec06785cd036a 0x127c010801902e2 0x19e415d4019804e 0x7b201ac5d9034e) (w 0x5ec6a582c30542 0x6601080350032 0x127c00c810b01a1 0x175c2354019804e))))) (q (q (q (q (w 0x19bc30985c68043 0x9e19e86430e3e 0x173401081530e11 0x39c43518739004e) (w 0x218411c8abd10ae 0x127c14f833d00aa 0x175c1e540218032 0x186c01ec03d1912)) (q (w 0xc00081090b36 0x1b5437387230d4a 0x15ea000c19b0dbe 0xe01d8b130966) (w 0x23ec30d82a30d46 0x1b9c35086c90002 0x34e409140018336 0xa8c0bf8003152e))) (q (q (w 0x54c15f82c30c36 0x6000825f065a 0x1b5437387230079 0x8400040038dbe) (w 0xa000c019093e 0x127c0cd8181008e 0x8400085450032 0x600a80070026)) (q (w 0x12bc28887210ea5 0x184c3238577086e 0x176419f866b0cde 0x4c00c849f0002) (w 0x642d8007002a 0x190458880ef0381 0x20ac40084c308f6 0x2082001c56d103e)))) (q (q (q (w 0x8640d87fb035a 0x206c01085c91a29 0x643828003009e 0x28ac20f80788007) (w 0x23243e3403b84de 0x1ce401d87cb0d1a 0x66c70f87c50dce 0xee00c80351992)) (q (w 0x37240238e410d45 0x1b9c01d817b0a8a 0xd4001819b1c3e 0x56c11480038032) (w 0xd7c00083110006 0x5400380130032 0x211406e88328003 0x20f2001c06b104e))) (q (q (w 0xcc214801b111e 0x1412340078006 0x540098001000e 0x207403588268003) (w 0x4e16b880a800f 0x563ff80dd0ff9 0x91440780dd1019 0x2c3e64015802a)) (q (w 0xce53387848033 0x105a000c0010f39 0x338414c803581b6 0x154013403b8d1a) (w 0x11e00280b2807b 0x46407584830501 0x3872027c4c70c7a 0x1465f88a09168a)))))))) (q (q (q (q (q (q (q (w 0xbb4086811100f5 0x132401d405d9176 0x22c08a403b8002 0x1f0c01d87ca80bf) (w 0xa4174403b8f8a 0x1aec04285a3120e 0x1ac17f81c50226 0xd7c3dd80010992)) (q (w 0x1f0c3e4803b0bf6 0xa409f87be8053 0x401d87c900be 0x1743de40298f86) (w 0xa400084c902c6 0x1f143e180c50f86 0xee02e80008053 0x143e0801b0051))) (q (q (w 0x394000405d8052 0x4dc06c813a80bf 0x194409c406d8002 0x1e043dd82ff0226) (w 0x1f0c262847b0c16 0x91a038c01b0002 0x11ec35e40738036 0x19bc2808d0f098a)) (q (w 0xafc19580c10476 0x21d407a80551252 0xa7c2b6805d0002 0x1cc038833d0cc2) (w 0x1f0c262803a80ab 0x15602a87bc80e3 0x201dc1610075 0x15400d816100e2)))) (q (q (q (w 0x1c608f80558002 0x402039c4eb16b5 0x17400080710326 0x202ac0550ada) (w 0x1c642d805d984a 0x1f040a68d9d10c1 0x47411c803d0bae 0xa7c08083e90002)) (q (w 0x1f2442d833d093e 0x91c3dd805500e2 0xf63de885b093e 0x694418868d0a81) (w 0x441584c902c6 0x5344b48e0680f3 0x1d2c23987610c8e 0x15144ea82250d46))) (q (q (w 0x8e442b80790366 0x408e829f067a 0x127c01e802900e2 0x91c3de87bb10b6) (w 0x2014c85b093e 0x132c01d403d8572 0x203cc85b0002 0x131401dc85b0076)) (q (w 0x442d80790202 0xdb43e240798052 0x13243e2407b8002 0x216c000803b00fb) (w 0x4e2014c02900f2 0xbfc265808b033e 0x216c00080290226 0x3a409881048077))))) (q (q (q (q (w 0x15408084c500da 0x4014811305fe 0x27c03a406d90b6 0xa4089864100aa) (w 0x1f1202ac85b0002 0x1df203ac03b00da 0xa403a805511fa 0xec036885b0002)) (q (w 0x401d806d00fa 0x15ac1ff402990b6 0x236425b8413080a 0x4e403580d501c2) (w 0x17c01481d50002 0x401481d50272 0xe2c2ae85148077 0x38446c840507fe))) (q (q (w 0x754000813901aa 0x1ac01d86950052 0x154c14485b28077 0x1ac07083910826) (w 0x18f401481d50272 0x41e783d7169a 0x310c3dd403b8076 0x3d412387bd00ab)) (q (w 0x1e1201dc49f0076 0x22cc01487bb0dca 0x408680d5007a 0x20403b800f010e) (w 0x1e6a01ec0010076 0x213c14d80d104da 0x1dc0078c47007a 0xec02980870102)))) (q (q (q (w 0xa4035849f0002 0x1c14406403b8f8a 0xa415a80590ffa 0x1b9473c403d80ba) (w 0x39e202cc0290002 0x4dc02c87fb08be 0x423d860b0f02 0x16407a805480b3)) (q (w 0xf401481d50f7a 0x91c01d82f30076 0x1384702403b893e 0x128c398848f12d2) (w 0x2e140af8c6f08e6 0x30946cd882b0e9a 0x26dc382833d1be6 0x20040dd8811053e))) (q (q (w 0xf6014849f0002 0x16626284cb05e5 0xee000803d0076 0x1ac00085bd0a49) (w 0x1904089847b1826 0xf601d8001135e 0x77c1c2848f0f81 0xf6402fc46d0722)) (q (w 0x44c320806b1622 0xcb4054406d8002 0x1e140468d2700eb 0x39e203cc02904b2) (w 0x54403c807d814e 0x34c0078081026a 0x149452384dd09da 0x1ac3138c130a02)))))) (q (q (q (q (q (w 0x1b400081130c82 0x1f1a03cc03b007a 0xce417780750bba 0x118c60b808d0f96) (w 0x1f043e48785155a 0x54403e802904b2 0x120c34c800f026a 0x44c036807908da)) (q (w 0x1b601e803b0002 0x2364007805f0975 0x1ac00080d501c2 0x4089864100da) (w 0x163a02fc03d0076 0x14ec3e3826f12e2 0x88c1c882890f96 0x44c320806b0052))) (q (q (w 0x4011862f07ae 0xbcc3de803b00be 0x8e06287c5007a 0x1f1401180590001) (w 0x3d402a82468047 0x127c01481d5026e 0x401181630992 0x2ffc09984168077)) (q (w 0xf600081630992 0x82c106842b168d 0x8dc68d8dad082e 0x52401e808f001a) (w 0x1f2a006cc11029e 0xeec65f87c90552 0x3c28089d1188e 0x4d403b80c70a72)))) (q (q (q (w 0x408981630992 0xa201ec0230076 0x4d432085b9001a 0x40b184c90226) (w 0x314011803b007a 0xe2430c865c801b 0x132403b88d906fe 0xee000800f0222)) (q (w 0x1efc3c284610f95 0x1bc01ec5410d1a 0x58c26481d50276 0xa4007803b0222) (w 0x3400080d501c2 0x132401e40558046 0xa5a01ec00102c6 0x52c05081430416))) (q (q (w 0xf404c80af007e 0x4bc20b85410d1a 0x15432082fd0b72 0x58c26480290076) (w 0x3c0888023046e 0x400680d501c2 0x8e138800d8f7a 0x12dc2808bf10f75)) (q (w 0x426583d90222 0x127c12387cb0052 0xffa011c0230f92 0x5843f980e50772) (w 0x104c03b8009001a 0x132c1ec8111096e 0x8e011806b0002 0x1f7c32b85431835))))) (q (q (q (q (w 0x6ac6bc81e102e6 0x30da01dc029053e 0x3c05c803b01aa 0x1eec50480f5018e) (w 0xa4265800d02c2 0xa201dc59d0002 0xee01d87bb149e 0x1eec2e680510051)) (q (w 0x4265803b0f96 0x8c3e4849f048e 0x77c59d83b88047 0x2df41c884130882) (w 0x132c00481110e1a 0x293a004c3d70c7a 0xa400084cb0512 0x2011c0230f76))) (q (q (w 0x8e011800d06da 0x400684cb021d 0x1ec02e82f30046 0x1c473287c3001a) (w 0x3619e84ac8003 0x1adc13180b10d35 0xa9405e8107062e 0x176449482e1078a)) (q (w 0x2442eb81ab159a 0x309435a4023867a 0xee34a8a0a8053 0x16dc1e383791835) (w 0xa1201ec00104aa 0x173419e847701ea 0x14628983ee807f 0xbdc0e187410d09)))) (q (q (q (w 0x166293803a80ab 0x32401dc0010075 0x176000835f00d6 0x402c405f807a) (w 0x146000806b00a2 0x1f1402cc11b0f79 0x17c01e805100db 0x156000805480a3)) (q (w 0x17e22a84dd08dd 0x1ad402880550f75 0x156014879c80a3 0x11f426180f10065) (w 0x1efc0008b75074e 0x19c31e804a8067 0x130401f80df03a2 0x209440f801711b6))) (q (q (w 0x254019800317be 0x4028848900aa 0x11f42618b108007 0x11ec2a687a7025a) (w 0x11405b40178002 0x5c5ef87fb0bf6 0x5e00080030052 0x28ac22b82db0845)) (q (w 0x9bc6e682591542 0xc600085cd0062 0x1cdc019c0f3080d 0x5c41280311016) (w 0xc943fd881f1046 0xc5ef80070042 0x14400d84890a9a 0xd7c06540038002))))))) (q (q (q (q (q (q (w 0x32a003c00105a6 0xd7c02280178002 0x4014805100aa 0xc4d98e510f7a) (w 0x1c2d8865e8043 0x406640318b6e 0x13fc128837c8097 0x12c40885b10d16)) (q (w 0xa40ff80311002 0x14400180550042 0x1c03640318002 0x12e01080510052) (w 0x1ac01d81ad002d 0x20040198798802f 0xd0c01c40338002 0xa402580170066))) (q (q (w 0xc402880030042 0x41ed40038d6a 0x8600081d6802f 0xd82014c0010059) (w 0x1e74016c0011706 0x3c03f81d28063 0x4182879c8067 0xe63ce8001050e)) (q (w 0x190a01dc00d0f91 0xae01585cb1466 0xf2c08386bf0e49 0x175c2b782a71626) (w 0x8c566892905c2 0x8e19e81ab0122 0x16dc01585fb0f92 0xe43dd82470002)))) (q (q (q (w 0x12e00087ce8057 0xea015c02b0f85 0x1e7412384cb0512 0x1f0201cc7c30072) (w 0xe40a2403b8006 0x1e7401487bb0056 0xe62948bf08057 0x17340d58cf70af1)) (q (w 0x365c212819080a3 0x6442c88055867a 0x127c00183ed1276 0xc00580170cfa) (w 0x117401740678056 0x176c0c880550b26 0x142424f80030c76 0x19c00b83cd0cfa))) (q (q (w 0x11c001800b0056 0x7c1d640178056 0x1e740008003093e 0x20ca00bc0170056) (w 0x7e002800b1b16 0x7c3fe83f91011 0x2a7c6af401f8016 0x1bfc18c84a90356)) (q (w 0xcf4478836b14e6 0x91c015c77502ae 0x55c4cd8b1902b2 0xc00f803d0bf6) (w 0x9da017c7bb002e 0x49c0db805b0b9a 0x2d8c36b869d0de2 0x1b042548ce716ca))))) (q (q (q (q (w 0x410a84f71592 0x14c428583c2807b 0x2af454880fb007a 0xcf4478812106d6) (w 0xec123803d82ae 0x23c4137802a808f 0x147c2ef402b82ae 0x265c16d8219086a)) (q (w 0x214469a826f1b46 0x5643ba8d430056 0x2c023899b1632 0xbc3dd81570006) (w 0x7e0018017003e 0xae00f89a71191 0x49a017c0030031 0x19402083f707aa))) (q (q (w 0x12140fa84db00a6 0x149c02181bf082a 0x412a8003023a 0x2f2c107827b0e8a) (w 0x18b431982af055a 0x144c16882c90ef2 0x412a80050f7a 0x4642178a528083)) (q (w 0xc005845d0f7e 0x1f2429784f709ea 0x1f2c01c8003023e 0x2ab4193840e8073) (w 0x73c3b985728087 0x4641d985930be2 0x1443df87c91676 0xe42318785023e)))) (q (q (q (w 0xec001800b0082 0x117400b801f0056 0x2c3e6802b0f96 0xb42005c7bb0006) (w 0x5e00080030136 0x43e780e30251 0xae00082cc803f 0xb3a01cc00109fd)) (q (w 0x416840418002 0x14600080d6808f 0x39a029c00101bd 0x407940558002) (w 0x19600082aa80b7 0x2b22033c0010e25 0x4049406b8002 0x1be00086f680db))) (q (q (w 0x1d22038c0010e85 0x43ab40758002 0x1e6000878680ef 0x1d1203dc0010f11) (w 0x41de407d8002 0x20600087d280ff 0x140a041c0010191 0x417240858002)) (q (w 0x2360008196810f 0xbe2047c00107dd 0x407140918002 0x25600088168127) (w 0x95204bc0010611 0x418240998002 0x27e00085128137 0x662022c0010089)))))) (q (q (q (q (q (w 0x40c740a18002 0x29e00082f6814b 0x92054c0010311 0x434b40258002) (w 0x2b600084068157 0x16a2057c0010879 0x438e40b18002 0x2d600081c28167)) (q (w 0x3fa01bc001006d 0x22bc01940018002 0x26404d80ab090a 0x2ae00587c48067) (w 0x26404d8415002d 0x4cc23a8568802f 0x2ffc04984c9037a 0x191c26f866c816f))) (q (q (w 0x2ee62f80aa8173 0x2aa05ec003023d 0x2ec3e540bf80b2 0x68c10c806a8177) (w 0x20ba060c1e303ca 0x2ec05584c9007e 0x13c00b40c38006 0xc3d483e70186)) (q (w 0x2ac33080bb0bf6 0x131c01f87b08187 0x46c05d807f0066 0x224c01f40338156) (w 0x1fe24f87a71016 0xefc0d88455119d 0x21b46f182bd0c8e 0x1734254833d04ae)))) (q (q (q (w 0x46c03f8059018b 0x2c05d80330156 0xa7402040338f92 0x172c2c381a11252) (w 0x5c1c287a5042e 0x13c20a809709aa 0xc01985490c7a 0x26433080bb0bf6)) (q (w 0x5e06180ab0236 0x131c019c03f0f91 0x6c40628026807f 0x173419e82bd04ae) (w 0x1f2424f80bf0176 0x105c02f8938804f 0x16142c383dd0342 0x18f424f85cb0ba6))) (q (q (w 0x11dc2548db88083 0xcf42c6804104ae 0x5c00587bf00b2 0x109c1da80110b56) (w 0x13c00180990aca 0x2ec2fd80ab0cc2 0x9c2a48415012e 0x5e02787be8023)) (q (w 0x2ec2fd80ab0cc2 0x3c14e80368083 0x3d408681111882 0xde2648093026a) (w 0x37f43c284c9016d 0x2ec055802708c2 0x10601380410f3a 0x5e05d85fb002d))))) (q (q (q (q (w 0x6a45238ac109e1 0x1a44de844b0182 0xc6ec87c1002e 0xcf405586610016) (w 0x9c02080bb04de 0xbc05e80bf0022 0x1e7403c80038f76 0xea005c003008a)) (q (w 0x2c3de4005800a 0xe403b80ac8017 0xc03287c30016 0x30943ce4003800a) (w 0x165c25040058f86 0x1600287c08017 0x15d43df81b90d4d 0x2bac254807108f2))) (q (q (w 0x1f242a2806b19ce 0x85453a8a91157a 0x48407d8da306d6 0xc0ab87c7067a) (w 0xc03687bb0a66 0x143de87c30f82 0x11401840058f8a 0x29401540118f82)) (q (w 0x44002401780b6 0x3c029807a8023 0x29c00bc0b5002e 0x1b43d2402780ca) (w 0x2044407802d004e 0xc0028011101a 0x2bc050809c800b 0x61c04584cb0136)))) (q (q (q (w 0x2a2c2d5855a8023 0xe34025809502e6 0x1f1c008802b8f7e 0x463ce80030136) (w 0x96403589330951 0xdac27984530892 0x1914336402d867a 0xcf40168baf0a56)) (q (w 0x1efc00187c7071a 0x8c3c287c90016 0xcf453a8011182e 0x143ce87cb0f76) (w 0x10ec4ab86f88017 0x2e432288b10c86 0x1f12008c38d067a 0x24019400b8016))) (q (q (w 0x3c01586610996 0x26c3e380af0142 0x24c0f840098006 0x9bc1b781510bf6) (w 0x1a540048003067a 0x1400586610bf6 0x1eea004c7bb0f3a 0x2e001806d007a)) (q (w 0x13cc5488061024d 0x8e19e8abd11e2 0x14004800b0f89 0x14ac02140058f7a) (w 0x83a004c50b09ee 0x1d402383210152 0x2e057800f00a2 0x1f1a015c0790f39))))))))) (q (q (q (q (q (w 0x27140ce402d8006 0x403d805500ce 0xbe00186410122 0x1ef400280450055) (w 0x27c09e40058f86 0xa4434780b08057 0x3c05280468063 0x27c03280168067)) (q (w 0x1404f808e802f 0xce03e80328073 0x3a01cc0390f81 0x27c05480a500ae) (w 0x1b4010403b816a 0xc01c8005007b 0x12ac51840398f8a 0x2e5c0f940418bae))) (q (q (w 0x8601080048087 0xeac22c804113ad 0x54456f81a114ea 0xc4046802b066a) (w 0x27c040804907d2 0x16bc25480428057 0x151401587cb0b9a 0xae00187c707d2)) (q (w 0x1a3c6688ce1028d 0x118c14740318522 0x13ac04f81c703fa 0x1f2401887cb0066) (w 0x27c04080490056 0x2aba015c021000a 0x1e14004812b0c8a 0x1efc1c6845f0922)))) (q (q (q (w 0xac001809f0f8e 0x2600280390042 0x2d401d807d008d 0x14004809f0f76) (w 0xc01e40098f8a 0x1f0c00480050f8a 0x4012800a800b 0x6c0024001816a)) (q (w 0x2fd2002c0051cca 0x9449f40098d1a 0x2e32080050d1a 0x217441d8c250f65) (w 0x58c00f4021800a 0x14264809b0102 0x28c01a401f8f3a 0x1f2c3468ce10f92))) (q (q (w 0x1e7400284c9001a 0x1eea00fc7c3003e 0x1904000400b8016 0x604d800b100e) (w 0x5cc00786b30ca9 0x1ea406d806700de 0x29c05a800500ca 0xb400087b30f46)) (q (w 0x2c01788068003 0x43ce835f0cc2 0xa401087c3003e 0xb1400440018f3a) (w 0x20c0024009800a 0x8c39782648017 0x1400080090f7e 0xf5c06d8b708013))))) (q (q (q (q (w 0x1426380dd0b2e 0x131c00687c90006 0x722006c0050012 0x2e45a1401f82a6) (w 0xe34218895715fa 0x1f0400f87bf00d2 0x149c004800d0016 0xcf40168001000a)) (q (w 0x2402287ba8013 0x1402c80098002 0x203401387f88017 0x1f0400b87ba801b) (w 0x54455d400d801a 0x1ef434987c10c12 0x1400a8013001a 0x3600580090002))) (q (q (w 0x563de809f10c5 0x1467088ed0399 0x93c03189fa802f 0x146c2f58447102a) (w 0x23842d58417056e 0x3384476893f0ef6 0x25dc1dd806507c2 0x1fe400b801312d6)) (q (w 0x1401680150d1a 0xdcc5fc40138006 0x4c06d816919c2 0x2c00480050d1a) (w 0x1f2c3e18001001a 0x2624e80018442 0xffc45883850c89 0xf02005c3c90a02)))) (q (q (q (w 0x7ac00e865d1236 0x23f40498037029e 0x132400085fb0a4e 0xc19e80050f86) (w 0x132001c7bb0f3a 0x3c64e83890a6a 0x2cc0428055010e 0x1324320811300f6)) (q (w 0xc3e18091000a 0x22403940038f3a 0x400284c7007e 0x36000849b0f0a) (w 0x3e00085fb00b9 0x1429380110921 0x1f043df8011871a 0xc016800d001e))) (q (q (w 0x204005400d8f76 0x1426387850412 0x443e0400b87ae 0x1f2400587bf000e) (w 0xcf4004802d1492 0x474006830f0002 0x63dd835f0006 0x1f0c00080450005)) (q (w 0x1eec00280590003 0x88400080050aae 0x6400d82470003 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h40 h44 h52 h58 h59 h60 h62 h64 h79 h94 h110 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u40 Z2011 40)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R Z1867 u104 104),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z182,Z1216,(R u121 Z2102 121),Z3263⟩,⟨Z528,Z1431,Z2382,Z3602⟩,⟨Z901,(R Z1656 u94 94),Z2630,Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1102 u150 150),(R u37 Z1910 37),(R u121 Z2935 121)⟩,⟨Z332,(R u57 Z1242 57),Z2181,Z3323⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2420,Z3645⟩,⟨Z936,Z1749,Z2689,Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u151 151),(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2250,Z3443⟩,⟨(R u78 Z651 78),Z1566,(R (R Z2487 u104 104) u110 110),Z3706⟩,⟨Z969,Z1773,(R u126 Z2796 126),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z157,Z1191,(R u40 Z2030 40),Z3211⟩,⟨(R u78 Z496 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3519⟩,⟨(R u78 Z815 78),Z1608,Z2586,Z3773⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1810,Z2837,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u37 Z1873 37),Z2907⟩,⟨Z186,Z1221,Z2117,Z3298⟩,⟨(R Z538 u15 15),(R Z1442 u124 124),Z2388,Z3610⟩,⟨Z920,Z1724,Z2643,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R u40 Z371 40),(R Z1256 u17 17),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨Z592,(R Z1496 u94 94),(R u40 Z2437 40),Z3663⟩,⟨Z944,Z1753,(R Z2699 u124 124),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u40 Z2016 40),(R u57 Z3118 57)⟩,⟨(R u65 Z441 65),(R (R Z1336 u94 94) u122 122),Z2256,Z3488⟩,⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z1577 u15 15),(R u121 Z2516 121),Z3746⟩,⟨Z980,Z1785,(R Z2802 u117 117),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z161,Z1196,(R u40 Z2035 40),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z500,Z1388,(R Z2299 u173 173),Z3525⟩,⟨(R u78 Z819 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3814⟩,⟨Z1019,Z1818,Z2841,Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,Z1076,(R u101 Z1889 101),(R Z2911 u104 104)⟩,⟨Z191,Z1226,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u126 Z3306 126)⟩,⟨Z547,(R Z1446 u124 124),(R Z2404 u15 15),Z3632⟩,⟨Z924,Z1728,Z2674,Z3908⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u21 Z1130 21),(R u40 (R u37 Z1959 37) 40),(R u121 Z2943 121)⟩,⟨(R Z402 u104 104),(R u121 Z1274 121),Z2201,Z3359⟩,⟨Z609,(R (R Z1524 u14 14) u62 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z954,Z1757,(R (R Z2774 u53 53) u62 62),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u40 Z2021 40),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u65 Z450 65),(R (R Z1340 u94 94) u122 122),Z2264,Z3496⟩,⟨Z777,Z1584,Z2551,Z3752⟩,⟨(R Z985 u81 81),Z1796,Z2813,Z4018⟩⟩,⟨⟨Z173,Z1201,(R u57 Z2070 57),Z3245⟩,⟨(R u78 Z504 78),Z1392,(R u101 Z2322 101),Z3550⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2607,Z3821⟩,⟨Z1030,(R u40 Z1831 40),Z2851,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),Z1905,(R u57 Z2926 57)⟩,⟨(R u78 Z288 78),Z1231,(R Z2167 u122 122),Z3318⟩,⟨(R Z559 u79 79),(R u21 Z1456 21),Z2411,Z3639⟩,⟨Z929,(R Z1733 u33 33),Z2680,Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z3037 121)⟩,⟨Z406,Z1288,Z2219,Z3425⟩,⟨Z615,Z1557,(R (R Z2483 u104 104) u110 110),Z3694⟩,⟨(R Z960 u17 17),(R Z1763 u97 97),Z2791,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1187,(R u40 Z2026 40),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨Z489,Z1358,(R Z2274 u124 124),Z3503⟩,⟨Z797,Z1597,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩,⟨Z992,Z1800,Z2824,Z4024⟩⟩,⟨⟨Z177,Z1206,(R Z2086 u33 33),Z3258⟩,⟨Z516,Z1423,(R (R Z2352 u14 14) u62 62),Z3560⟩,⟨Z897,Z1651,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3854⟩,⟨Z1038,Z1858,(R Z2856 u117 117),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4057,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),Z1868,Z2886⟩,⟨Z183,Z1217,(R u121 Z2106 121),(R u126 Z3292 126)⟩,⟨Z532,Z1432,Z2383,Z3603⟩,⟨Z903,(R Z1658 u94 94),Z2639,Z3895⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u57 Z1245 57),Z2183,Z3325⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2425,Z3649⟩,⟨Z941,Z1750,Z2692,Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R Z3050 u124 124)⟩,⟨(R u65 Z434 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2251,Z3449⟩,⟨(R (R Z670 u69 69) u79 79),Z1571,Z2488,Z3742⟩,⟨Z970,Z1774,(R u126 Z2797 126),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1193,(R u40 Z2031 40),Z3226⟩,⟨(R u78 Z497 78),Z1372,(R u37 Z2284 37),Z3521⟩,⟨(R u78 Z816 78),Z1609,(R Z2588 u122 122),Z3774⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1811,Z2838,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u37 Z1875 37),(R Z2908 u104 104)⟩,⟨Z187,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3300⟩,⟨Z541,(R Z1443 u124 124),Z2390,Z3611⟩,⟨Z921,Z1725,Z2644,Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨(R u40 Z373 40),(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨Z594,Z1501,Z2439,Z3665⟩,⟨Z945,Z1754,Z2753,Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u40 Z2017 40),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u65 Z443 65),(R (R Z1337 u94 94) u122 122),Z2258,Z3489⟩,⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z1579 u15 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3747⟩,⟨Z981,(R Z1787 u33 33),Z2806,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z163,Z1197,(R u40 Z2036 40),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z501,Z1389,(R u101 Z2313 101),Z3545⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3816⟩,⟨Z1026,(R u40 Z1819 40),Z2842,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨(R (R Z269 u5 5) u14 14),Z1227,Z2152,Z3310⟩,⟨Z548,Z1447,(R Z2406 u15 15),Z3633⟩,⟨Z925,Z1729,Z2676,Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4123,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u40 (R u37 Z1960 37) 40),(R u121 Z2944 121)⟩,⟨(R Z403 u104 104),(R u121 Z1277 121),Z2209,Z3380⟩,⟨Z612,(R (R Z1525 u14 14) u62 62),Z2467,Z3689⟩,⟨Z956,Z1758,(R (R Z2777 u53 53) u62 62),Z3936⟩⟩,⟨⟨Z141,(R u85 Z1171 85),(R u40 Z2022 40),(R u121 Z3143 121)⟩,⟨Z455,Z1341,Z2267,Z3498⟩,⟨Z794,Z1586,Z2560,Z3753⟩,⟨(R Z988 u81 81),Z1797,Z2814,Z4019⟩⟩,⟨⟨Z174,Z1202,(R u57 Z2074 57),Z3251⟩,⟨Z505,Z1393,(R Z2325 u110 110),Z3551⟩,⟨Z883,Z1640,Z2610,Z3823⟩,⟨Z1031,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2853 u117 117),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4103,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1083 21),(R u40 (R u37 Z1906 37) 40),(R u57 Z2927 57)⟩,⟨(R u78 Z291 78),Z1232,(R (R Z2168 u110 110) u122 122),Z3319⟩,⟨(R Z560 u79 79),(R u21 Z1458 21),Z2413,Z3641⟩,⟨(R Z930 u81 81),(R Z1734 u33 33),Z2683,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u121 Z3038 121)⟩,⟨(R u1 Z417 1),Z1293,Z2220,Z3427⟩,⟨Z616,Z1558,(R Z2484 u110 110),Z3696⟩,⟨(R Z962 u17 17),Z1765,Z2792,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z152,Z1188,(R u40 Z2027 40),(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩,⟨(R u78 Z491 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2275 u124 124),Z3505⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1600 u79 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3765⟩,⟨Z995,Z1801,(R Z2829 u53 53),Z4025⟩⟩,⟨⟨Z179,Z1213,(R u121 Z2093 121),Z3259⟩,⟨Z520,Z1425,(R (R Z2353 u14 14) u62 62),Z3598⟩,⟨Z898,(R Z1653 u94 94),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3866⟩,⟨Z1039,Z1859,Z2859,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4058,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R Z1869 u104 104),Z2887⟩,⟨Z184,Z1219,(R u121 Z2109 121),(R u126 Z3293 126)⟩,⟨(R Z533 u15 15),Z1434,Z2385,Z3604⟩,⟨(R Z906 u17 17),Z1712,Z2641,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R u121 Z2937 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1248 57),Z2185,Z3326⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R Z2432 u79 79),Z3651⟩,⟨Z942,Z1751,(R Z2695 u124 124),Z3925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z3105⟩,⟨(R u65 Z437 65),Z1317,Z2253,Z3469⟩,⟨(R u78 Z702 78),(R Z1574 u15 15),(R u57 Z2490 57),Z3743⟩,⟨Z971,Z1775,Z2798,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1194,(R u40 Z2033 40),Z3227⟩,⟨(R u78 Z498 78),Z1375,(R u37 Z2287 37),Z3522⟩,⟨(R u78 Z817 78),Z1614,(R Z2589 u122 122),Z3810⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1813 u97 97),Z2839,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R Z2909 u104 104)⟩,⟨Z189,Z1223,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u126 Z3304 126)⟩,⟨Z542,(R Z1444 u124 124),Z2394,Z3612⟩,⟨Z922,Z1726,Z2645,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u94 94),(R (R Z1957 u104 104) u110 110),(R u121 Z2941 121)⟩,⟨Z400,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨Z604,Z1511,(R u40 Z2444 40),Z3666⟩,⟨Z946,Z1755,Z2765,Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u40 Z2019 40),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u65 Z447 65),(R Z1338 u122 122),Z2260,Z3491⟩,⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z1580,Z2541,Z3749⟩,⟨Z982,(R Z1788 u33 33),Z2811,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z164,Z1199,Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z502 78),Z1390,(R u101 Z2317 101),Z3546⟩,⟨Z821,(R (R Z1630 u64 64) u160 160),Z2594,Z3817⟩,⟨Z1027,Z1822,Z2849,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨(R u78 Z284 78),Z1228,(R (R Z2164 u110 110) u122 122),(R Z3315 u124 124)⟩,⟨Z554,(R u21 Z1449 21),(R Z2408 u15 15),Z3635⟩,⟨Z926,Z1730,Z2677,Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u40 (R u37 Z1961 37) 40),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z404 u104 104),(R u121 Z1280 121),Z2217,Z3385⟩,⟨Z613,Z1553,Z2471,Z3690⟩,⟨(R Z957 u17 17),(R Z1760 u97 97),(R (R Z2778 u53 53) u62 62),Z3939⟩⟩,⟨⟨Z149,Z1180,(R u40 Z2023 40),(R u121 Z3144 121)⟩,⟨(R u78 Z486 78),Z1353,(R Z2270 u124 124),Z3500⟩,⟨Z795,Z1588,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩,⟨Z989,Z1798,Z2815,Z4022⟩⟩,⟨⟨Z175,Z1203,(R u57 Z2076 57),Z3252⟩,⟨Z512,Z1421,Z2330,Z3553⟩,⟨Z894,Z1641,Z2613,Z3824⟩,⟨Z1036,Z1853,(R Z2854 u117 117),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1084 21),(R u40 (R u37 Z1907 37) 40),(R u57 Z2928 57)⟩,⟨(R Z296 u69 69),Z1235,(R (R Z2169 u110 110) u122 122),Z3321⟩,⟨Z565,(R u21 Z1461 21),Z2414,Z3642⟩,⟨(R Z932 u81 81),(R Z1735 u33 33),Z2685,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3428⟩,⟨Z617,Z1560,(R (R Z2485 u104 104) u110 110),Z3703⟩,⟨Z967,Z1770,(R u126 Z2793 126),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z155,Z1189,(R u40 Z2028 40),(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩,⟨(R u78 Z492 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3506⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1603 u79 79),Z2579,Z3767⟩,⟨Z1001,Z1808,(R Z2830 u53 53),Z4026⟩⟩,⟨⟨Z180,Z1214,(R u121 Z2096 121),Z3260⟩,⟨Z521,Z1426,(R (R Z2354 u14 14) u62 62),Z3599⟩,⟨Z899,(R Z1654 u94 94),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3868⟩,⟨Z1040,(R Z1865 u104 104),(R u40 Z2862 40),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1870 u104 104),Z2896⟩,⟨Z185,Z1220,(R Z2112 u97 97),(R u126 Z3294 126)⟩,⟨(R Z534 u15 15),Z1437,Z2387,Z3608⟩,⟨(R Z908 u17 17),Z1723,Z2642,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨Z353,(R u57 Z1251 57),Z2188,Z3327⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2435,Z3661⟩,⟨Z943,Z1752,(R Z2698 u124 124),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R Z2009 u104 104),(R u57 Z3117 57)⟩,⟨(R u65 Z440 65),Z1328,Z2254,Z3475⟩,⟨(R u78 Z708 78),Z1575,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3745⟩,⟨Z972,Z1782,(R u126 Z2799 126),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨Z160,Z1195,(R u40 Z2034 40),Z3231⟩,⟨Z499,Z1384,(R u37 Z2290 37),Z3524⟩,⟨(R u78 Z818 78),Z1620,(R Z2591 u122 122),Z3811⟩,⟨Z1018,(R Z1814 u97 97),Z2840,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4069,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2910 u104 104)⟩,⟨Z190,Z1225,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u126 Z3305 126)⟩,⟨Z546,(R Z1445 u124 124),Z2399,Z3613⟩,⟨Z923,Z1727,Z2646,Z3906⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,Z1129,Z1958,(R u121 Z2942 121)⟩,⟨(R Z401 u104 104),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357⟩,⟨Z605,(R (R Z1523 u14 14) u62 62),(R u40 Z2450 40),Z3668⟩,⟨Z953,Z1756,Z2766,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u40 Z2020 40),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z449 65),(R (R Z1339 u94 94) u122 122),Z2262,Z3495⟩,⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z1583,Z2548,Z3750⟩,⟨(R Z983 u81 81),(R Z1791 u33 33),Z2812,Z4017⟩⟩,⟨⟨Z172,Z1200,(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z503 78),Z1391,(R u101 Z2320 101),Z3547⟩,⟨Z822,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606,Z3820⟩,⟨Z1029,(R u40 Z1825 40),Z2850,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4075,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1080 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57)⟩,⟨(R u78 Z287 78),Z1230,(R (R Z2166 u110 110) u122 122),Z3317⟩,⟨Z558,(R u21 Z1452 21),Z2409,Z3637⟩,⟨Z927,Z1732,Z2679,Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z3036 121)⟩,⟨(R Z405 u104 104),(R Z1282 u81 81),Z2218,Z3424⟩,⟨Z614,Z1554,(R (R Z2482 u104 104) u110 110),Z3692⟩,⟨(R Z959 u17 17),(R Z1761 u97 97),(R u126 Z2790 126),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1182,(R u40 Z2025 40),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨Z488,Z1355,(R Z2272 u124 124),Z3501⟩,⟨Z796,Z1592,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨Z990,Z1799,Z2823,Z4023⟩⟩,⟨⟨Z176,Z1205,(R u57 Z2080 57),Z3257⟩,⟨Z515,Z1422,Z2340,Z3557⟩,⟨Z896,Z1650,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3825⟩,⟨Z1037,Z1854,(R Z2855 u117 117),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u40 (R u37 Z1908 37) 40),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z322 u5 5) u15 15),(R u57 Z1239 57),Z2170,Z3322⟩,⟨Z570,(R u21 Z1462 21),Z2416,Z3644⟩,⟨(R Z934 u81 81),(R Z1737 u33 33),Z2686,Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨(R u1 Z421 1),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2222,Z3430⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1562,(R Z2486 u104 104),Z3704⟩,⟨Z968,Z1771,(R u126 Z2794 126),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z156,Z1190,(R u40 Z2029 40),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩,⟨Z495,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3517⟩,⟨(R u78 Z814 78),Z1606,Z2583,Z3769⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1809,(R Z2832 u53 53),Z4027⟩⟩,⟨⟨Z181,Z1215,(R u121 Z2100 121),Z3262⟩,⟨Z522,Z1428,(R (R Z2355 u14 14) u62 62),Z3601⟩,⟨Z900,(R Z1655 u94 94),Z2627,Z3871⟩,⟨Z1041,(R Z1866 u104 104),(R u40 Z2869 40),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
