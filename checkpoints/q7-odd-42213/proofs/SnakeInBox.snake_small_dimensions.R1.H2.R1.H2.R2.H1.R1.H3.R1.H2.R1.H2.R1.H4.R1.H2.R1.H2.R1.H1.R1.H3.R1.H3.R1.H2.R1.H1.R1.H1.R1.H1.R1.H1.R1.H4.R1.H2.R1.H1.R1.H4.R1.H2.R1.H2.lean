import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2608741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 15503581351) (lf 1794243) (lf 8523735143)) (node (lf 92919001325703) (lf 11879702695) (lf 14430134419) (lf 68727664902236)) (node (lf 10268876947) (lf 1107989974287270038) (lf 53332555817045) (lf 3227943)) (node (lf 990895282853200012) (lf 1614019) (lf 141302345441489) (lf 117657408552976))) (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 15906480325) (lf 7449976881)) (node (lf 13758505101) (lf 3288703017) (lf 990909030104334484) (lf 69827176546398)) (node (lf 1237015) (lf 12685107355) (lf 123709890928845) (lf 3178821)) (node (lf 270361) (lf 56630687948871) (lf 129757943185572) (lf 10201423896))) (node (node (node (lf 7231862348606289805445) (lf 15772418144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 14027448463) (lf 2023651)) (node (lf 114910844559501) (lf 1482931) (lf 9076798002144061472918) (lf 17249059068)) (node (lf 1253401) (lf 139100906021045) (lf 69825498701911) (lf 3342667)) (node (lf 417827) (lf 14564253893) (lf 9076870068535266394278) (lf 15033172003))) (node (node (lf 13355835527) (lf 12685025453) (lf 123709085573265) (lf 2056315)) (node (lf 12013723795) (lf 103916265447589) (lf 8255152219) (lf 3293453)) (node (lf 7969822190145161576596) (lf 17114325167) (lf 140202833862863) (lf 3342703)) (node (lf 11342749829) (lf 647245) (lf 876643) (lf 117659019165736)))) (node (node (node (node (lf 286739) (lf 14362894422) (lf 286739) (lf 286739)) (lf 1384489) (lf 5436448837) (lf 8523735087)) (node (lf 92918464454789) (lf 12819226791) (lf 51132995510293) (lf 68726725247036)) (node (lf 14295408787) (lf 12416622761) (lf 68725987057749) (lf 3162411)) (node (lf 4228128795) (lf 1613893) (lf 9445746397716005191840) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 14227955796) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 60480388137040)) (node (lf 1140973575) (lf 401453) (lf 51682885648454) (lf 141304358887647)) (node (lf 5838675991) (lf 16845856923) (lf 15101305037) (lf 3342661)) (node (lf 794657) (lf 14430101703) (lf 1892455) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 15772467302) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 14966972559) (lf 2056403)) (node (lf 7674638256168252850316) (lf 1466515) (lf 119311441764505) (lf 3187075)) (node (lf 17593863946260) (lf 16980091061) (lf 8523620447) (lf 3178845)) (node (lf 1466531) (lf 14027366537) (lf 1908841) (lf 876579))) (node (node (lf 7305658333200028598407) (lf 15906218149) (lf 15101206673) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 828761849185206420) (lf 4501428942933745877018) (lf 3277077)) (node (lf 1269787) (lf 4228259873) (lf 1144037465621479630) (lf 3219847)) (node (lf 6641602578041397330052) (lf 745551) (lf 1925347) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 7315497029) (lf 140203773452495)) (node (lf 11342520453) (lf 16040583343) (lf 414377900465750036) (lf 139104127525053)) (node (lf 14295441557) (lf 101716906541208) (lf 12839492374438441861196) (lf 3309867)) (node (lf 6375858209) (lf 13758931077) (lf 1859683) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 876589) (lf 7449747535) (lf 1007715)) (node (lf 113811198713999) (lf 401425) (lf 423386199232135190) (lf 140203773386943)) (node (lf 10268893331) (lf 8389107771) (lf 16980353237) (lf 3260743)) (node (lf 6509830161) (lf 14430036103) (lf 495453140528414790) (lf 548899))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 6510223439) (lf 1728691)) (node (lf 1543675923) (lf 29140480991253) (lf 15101272277) (lf 3260675)) (node (lf 88520954929301) (lf 516155) (lf 69825364418639) (lf 3318163)) (node (lf 29139809902597) (lf 15638077577) (lf 860201) (lf 16912449571))) (node (node (lf 22541666164743) (lf 1433647) (lf 6107603027) (lf 16980599003)) (node (lf 46732801122323) (lf 12819308695) (lf 14832853147) (lf 3326235)) (node (lf 14698373275) (lf 4161241120) (lf 53332689952801) (lf 83572547584016)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 8389500973) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 101716705222823) (lf 14027432133) (lf 1144045712696983758)) (node (lf 11342651529) (lf 26941189333009) (lf 121510330671253) (lf 1139548160517701820)) (node (lf 12147925125) (lf 4228341811) (lf 15101305051) (lf 3309875)) (node (lf 423372451980984334) (lf 14295867589) (lf 15906709701) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 7449862223) (lf 811059)) (node (lf 44532435656713) (lf 1466419) (lf 9076798002144061571270) (lf 9445881521099197104318)) (node (lf 14429659287) (lf 8389107757) (lf 53332690034775) (lf 3195211)) (node (lf 123705863905425) (lf 127007486173319) (lf 131407277777063) (lf 14227767331))) (node (node (lf 11208302727) (lf 7315234853) (lf 6510223377) (lf 2089207)) (node (lf 10134659219) (lf 29140413874196) (lf 1008925627905638552) (lf 3178761)) (node (lf 101715094446217) (lf 1040447) (lf 123710025195735) (lf 3260781)) (node (lf 95119098552453) (lf 1044949476048404616) (lf 1908905) (lf 98967321215016))) (node (node (lf 9740061023700435124228) (lf 4228243495) (lf 14430150867) (lf 9372081034554964132026)) (node (lf 46732801122309) (lf 12819161239) (lf 14698569883) (lf 3309861)) (node (lf 12684894357) (lf 565315) (lf 436900847076114464) (lf 98965710602256)) (node (lf 11342766215) (lf 1925325) (lf 15906480301) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 14227767363) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 1925339) (lf 7449927759)) (node (lf 10268778631) (lf 12819243183) (lf 14698569875) (lf 68727664902204)) (node (lf 99516071190675) (lf 1107986675349635222) (lf 68725987057755) (lf 3260711)) (node (lf 990895282450497676) (lf 1630403) (lf 141302345441441) (lf 123154966773776))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 13758931085) (lf 7449747505)) (node (lf 13758472325) (lf 26941055115281) (lf 990910679573102740) (lf 69827176546366)) (node (lf 1677910035) (lf 16845873339) (lf 139103322218709) (lf 3227973)) (node (lf 6509830169) (lf 56630687883271) (lf 127558517031076) (lf 15771828248))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 14966972615) (lf 2023635)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 9076798001593970114710) (lf 17249059040)) (node (lf 18143619768341) (lf 16980091067) (lf 6510338135) (lf 3178833)) (node (lf 811043) (lf 13356277897) (lf 9076843046387410583718) (lf 15033720928))) (node (node (lf 11208417415) (lf 15906250925) (lf 15101206733) (lf 8523849851)) (node (lf 14161207443) (lf 101716973625493) (lf 6241869851) (lf 3244303)) (node (lf 7969822186296669536392) (lf 139650796044462) (lf 140202699612375) (lf 3252619)) (node (lf 12148121765) (lf 630851) (lf 1007723) (lf 123156577386536)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 216195324652584968) (lf 6241787981) (lf 69826438291535)) (node (lf 9731907717) (lf 11745419407) (lf 50583239802948) (lf 141304224768237)) (node (lf 117110136283283) (lf 12416622745) (lf 68725987057741) (lf 3195179)) (node (lf 6375612443) (lf 1459208065340948484) (lf 9445746397716005126304) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 15772319828) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 1695823) (lf 60480388137008)) (node (lf 9961593105863934074886) (lf 3288670225) (lf 51682885648406) (lf 141304358887615)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 16980386013) (lf 3162439)) (node (lf 2214797329) (lf 15503843527) (lf 61029808365639) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 138553901154406) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 16040714383) (lf 2056371)) (node (lf 7674638256168252850312) (lf 12550824083) (lf 15101272279) (lf 3195139)) (node (lf 13745371906056) (lf 16980091053) (lf 69825364451415) (lf 3277149)) (node (lf 1859747) (lf 15638143173) (lf 860263) (lf 1925155))) (node (node (lf 1122313) (lf 15906349229) (lf 1008921229322190992) (lf 8523833403)) (node (lf 1220629) (lf 846776247694688404) (lf 14967087323) (lf 3244315)) (node (lf 1270064576834265106) (lf 4094042145) (lf 1843297) (lf 3277179)) (node (lf 1368103) (lf 876623) (lf 2056427) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 5167947789) (lf 140203773452463)) (node (lf 92919001391241) (lf 16040452239) (lf 50583239688212) (lf 1153060609606910172)) (node (lf 99516071190661) (lf 4228358203) (lf 12839492372788973043788) (lf 3326251)) (node (lf 6375858199) (lf 1745093) (lf 13060772241828601151522) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 5436465167) (lf 1007699)) (node (lf 113261375783055) (lf 97318524493969) (lf 119311441748167) (lf 9445881521099734106334)) (node (lf 118207768879251) (lf 68723570860085) (lf 16980353229) (lf 3293511)) (node (lf 10805780625) (lf 15503777927) (lf 495453140528414758) (lf 1597475))) (node (node (node (lf 4765048839) (lf 17046683755) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 53331750412305) (lf 1126035161941164210)) (node (lf 3422724115) (lf 33538661720085) (lf 123709622493337) (lf 3293443)) (node (lf 119307280507029) (lf 8523341883) (lf 6376054863) (lf 3162467)) (node (lf 10773096719422698307588) (lf 15638143113) (lf 1908967) (lf 16912769148))) (node (node (lf 22541666164741) (lf 3288719399) (lf 5704933395) (lf 16980598971)) (node (lf 29138736029701) (lf 12416508055) (lf 14967070931) (lf 3178789)) (node (lf 119859250946194) (lf 4161142816) (lf 53332555735073) (lf 9663963152)) (node (lf 10847144907794593103878) (lf 1695949) (lf 13429788191944845393964) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 14832771277) (lf 1076488969238724782)) (node (lf 1207006484530044932) (lf 3288719401) (lf 990910679573217476) (lf 1153060608667254972)) (node (lf 14295408773) (lf 8254906427) (lf 139103053766869) (lf 3277117)) (node (lf 423372451980951566) (lf 13758931077) (lf 15906709669) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 14027448519) (lf 679987)) (node (lf 1771031555610981269512) (lf 3959857203) (lf 8191327264458147414166) (lf 9445881518900173848766)) (node (lf 14429642899) (lf 68723570810925) (lf 69825498701915) (lf 3244363)) (node (lf 1335331) (lf 127008023044231) (lf 128108608413863) (lf 14228414548))) (node (node (lf 13355786375) (lf 7315365933) (lf 12396644407632502292496) (lf 16577781975)) (node (lf 12013707411) (lf 32988905898004) (lf 1794139) (lf 3211529)) (node (lf 101715631349897) (lf 8523341883) (lf 140202833862875) (lf 3309933)) (node (lf 11611218085) (lf 1044953874094915720) (lf 1925227) (lf 11274838056))) (node (node (lf 84122371432583) (lf 3154436111) (lf 14698586323) (lf 2072701)) (node (lf 10182836929063844724740) (lf 16577257623) (lf 16846119067) (lf 3326245)) (node (lf 846764701211852940) (lf 581699) (lf 53332622835744) (lf 9664225296)) (node (lf 15503532199) (lf 1695939) (lf 139104127393965) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (lf 15503515783) (lf 1053962173398220994) (lf 7449927727)) (node (lf 11342520455) (lf 11879702671) (lf 8043744303020015894674) (lf 68727664771132)) (node (lf 117108257235091) (lf 1107989974287171734) (lf 68725718605909) (lf 3309863)) (node (lf 990895282853150860) (lf 1728707) (lf 9445746397716005191888) (lf 126453501706256))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 15906611405) (lf 7315726385)) (node (lf 13758734477) (lf 3288703017) (lf 1761367) (lf 69827176415294)) (node (lf 47830433718291) (lf 16845889723) (lf 15101305045) (lf 3260741)) (node (lf 270353) (lf 12027664488512300269574) (lf 129757540286628) (lf 138548666662936))) (node (node (node (lf 1006706695) (lf 139653010145376) (lf 1006706695) (lf 1006706695)) (lf 1532079) (lf 16040714439) (lf 2023603)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 123709622509781) (lf 17249042656)) (node (lf 13745439023113) (lf 12685058221) (lf 69825498701903) (lf 3211601)) (node (lf 1351843) (lf 14564253833) (lf 9076870068535266164902) (lf 15435874339))) (node (node (lf 13355901063) (lf 12684992677) (lf 14027432081) (lf 8389615707)) (node (lf 12013756563) (lf 846777897163571364) (lf 6376087635) (lf 3293455)) (node (lf 7969822190145161576584) (lf 4228358193) (lf 140202699579599) (lf 3162491)) (node (lf 11611185285) (lf 745549) (lf 1941739) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 7315529805) (lf 69826438291503)) (node (lf 92919001325701) (lf 16040452263) (lf 50583239802900) (lf 141304224653533)) (node (lf 10268876933) (lf 12416524441) (lf 68725718556749) (lf 3244331)) (node (lf 4228128791) (lf 14295867589) (lf 9445746397715736690848) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 5436465223) (lf 60480119504944)) (node (lf 96216999387271) (lf 401449) (lf 47834259308566) (lf 141304358756543)) (node (lf 5838659603) (lf 1548349) (lf 139103053717709) (lf 3211591)) (node (lf 53328528744465) (lf 13893165191) (lf 56631493189671) (lf 12080021539))) (node (node (node (lf 4764852231) (lf 139653412798566) (lf 4764852231) (lf 4764852231)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 1859795)) (node (lf 7674638256168252833928) (lf 1482805) (lf 123709622509721) (lf 3227907)) (node (lf 17593863946248) (lf 1135011022429913260) (lf 6376087639) (lf 3293533)) (node (lf 1351717) (lf 14564237449) (lf 7047274537) (lf 1335403))) (node (node (lf 13745036271623) (lf 15906218125) (lf 1728595) (lf 114248139091603012690067514)) (node (lf 29138736029715) (lf 846777897163456660) (lf 14832853203) (lf 3277083)) (node (lf 12550627475) (lf 34088887386144) (lf 53332690051153) (lf 3309947)) (node (lf 56628003282983) (lf 745539) (lf 1941613) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 7315628109) (lf 131407143362735)) (node (lf 10268844169) (lf 1450033) (lf 117112149942421) (lf 1153060609606910140)) (node (lf 117108257235077) (lf 4094124083) (lf 123709890978005) (lf 3227955)) (node (lf 279240770828025870) (lf 14295801989) (lf 1892579) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 6375989319) (lf 1007667)) (node (lf 113261375774854) (lf 97318390276241) (lf 119311441748119) (lf 9445881521099734106302)) (node (lf 10268893319) (lf 4094074925) (lf 9298167940976811344076) (lf 3342663)) (node (lf 15100813465) (lf 127008023109831) (lf 468430992672604198) (lf 1335363))) (node (node (node (lf 9597689991) (lf 17047576702) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 6510223437) (lf 17114783975)) (node (lf 3422740499) (lf 32988906012708) (lf 14564368537) (lf 3326211)) (node (lf 119307817394327) (lf 516143) (lf 8523604055) (lf 3309923)) (node (lf 10773132750418740527108) (lf 1044953874766020804) (lf 15638257833) (lf 17046683683))) (node (node (lf 22541666230281) (lf 4228259887) (lf 6107619411) (lf 17114816731)) (node (lf 46730922074117) (lf 12819259543) (lf 16846151899) (lf 3227941)) (node (lf 12684894363) (lf 4026925088) (lf 53332622934096) (lf 10939924496)) (node (lf 11745435815) (lf 1679555) (lf 16980484301) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 15906513101) (lf 1144045712696787118)) (node (lf 9731940485) (lf 3288719377) (lf 990910679573217428) (lf 2089087)) (node (lf 14295670933) (lf 4501284810151336230938) (lf 14832853205) (lf 3326269)) (node (lf 1318945) (lf 14295801989) (lf 15906414757) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 14966989007) (lf 67076786634802)) (node (lf 2951695242168969052172) (lf 3557187603) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (lf 14429642887) (lf 11658900734477227950124) (lf 6510338139) (lf 3260747)) (node (lf 303139) (lf 8486466157489704943750) (lf 131407143297191) (lf 14362001443))) (node (node (lf 10134610055) (lf 3984766962290204639244) (lf 15101206735) (lf 2023655)) (node (lf 14161191059) (lf 103915996995749) (lf 6376104027) (lf 3227913)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 123710025162959) (lf 3342701)) (node (lf 99517145063557) (lf 1044953874766020744) (lf 893035) (lf 13087604776))) (node (node (lf 92918464454791) (lf 7449468967) (lf 14295916691) (lf 68727731888189)) (node (lf 10182981044251920580612) (lf 855785096216887446) (lf 9224371956933029675162) (lf 3162407)) (node (lf 990879889287708812) (lf 680003) (lf 53332488618016) (lf 13087408144)) (node (lf 127004935774343) (lf 1794255) (lf 1135037413930401964) (lf 15772057652))))) (node (node (node (node (node (lf 548871) (lf 14362001475) (lf 548871) (lf 548871)) (lf 8486285992611741450374) (lf 1679437) (lf 8523735119)) (node (lf 84122371432581) (lf 16040468655) (lf 1744981) (lf 563017030879117372)) (node (lf 12147925139) (lf 1107989973884518550) (lf 53332555767885) (lf 3326247)) (node (lf 2214813719) (lf 1859779) (lf 8302034753247350751392) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 15906480269) (lf 7315529777)) (node (lf 918828891648401540) (lf 3288702993) (lf 52232641372183) (lf 69826371108926)) (node (lf 1677910023) (lf 12550824091) (lf 139103322218701) (lf 3293509)) (node (lf 6509830161) (lf 12027736546106338197510) (lf 129757942939812) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 15435915366) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 16040845519) (lf 2056419)) (node (lf 7674638247921714299016) (lf 1532083) (lf 14564384981) (lf 3162371)) (node (lf 18143619751945) (lf 139100905971885) (lf 6510338127) (lf 3244369)) (node (lf 1368227) (lf 15637995657) (lf 9076870067985174806694) (lf 15436374118))) (node (node (lf 13356032135) (lf 11611185293) (lf 123709085556881) (lf 8389615675)) (node (lf 14161240211) (lf 846777897163571348) (lf 8255168603) (lf 3178773)) (node (lf 7969822190145161560200) (lf 4228358177) (lf 1008928926708973774) (lf 3187075)) (node (lf 12148056197) (lf 876621) (lf 1958123) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 6241755205) (lf 110621361574202983892762670)) (node (lf 10268778629) (lf 12819226767) (lf 46734747664404) (lf 141304224653501)) (node (lf 12147957909) (lf 101716973658265) (lf 12839366271999406669900) (lf 3260715)) (node (lf 6375612439) (lf 1679557) (lf 9445746396616225063072) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 139652204838996) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 6376005711) (lf 59380607877168)) (node (lf 113809185431687) (lf 3288670225) (lf 51682885550102) (lf 140204578824383)) (node (lf 5838659591) (lf 4094124085) (lf 14832804045) (lf 3227975)) (node (lf 6509830169) (lf 15503909063) (lf 61029808136231) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 1712209) (lf 1859763)) (node (lf 1204243) (lf 33538661834773) (lf 14564384921) (lf 3252619)) (node (lf 17593863929864) (lf 1564735) (lf 8523604059) (lf 3342685)) (node (lf 29140078370853) (lf 15638143185) (lf 7047274537) (lf 1925283))) (node (node (lf 22541129293831) (lf 8707709976289488437388) (lf 5839167571) (lf 17114833147)) (node (lf 46730922074131) (lf 12819308711) (lf 16846135515) (lf 3293467)) (node (lf 14698111123) (lf 4161241136) (lf 53332690051105) (lf 3342715)) (node (lf 56627600613383) (lf 876635) (lf 8389501005) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 6241755149) (lf 140203773255855)) (node (lf 11342585993) (lf 3288719401) (lf 121510599237781) (lf 1153060609606779068)) (node (lf 117110136316053) (lf 4094124059) (lf 139103322218715) (lf 3277107)) (node (lf 423355958903881742) (lf 1613957) (lf 15906660517) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 7449731143) (lf 811091)) (node (lf 44533509398543) (lf 97318457409704) (lf 122610110881943) (lf 9445881521099733975230)) (node (lf 118207768879239) (lf 8389107765) (lf 1826911) (lf 3162443)) (node (lf 15100813457) (lf 118211393151111) (lf 495453140528185382) (lf 1597603))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 5436448785) (lf 17114783959)) (node (lf 5570224147) (lf 32988906012692) (lf 15101272217) (lf 3350935)) (node (lf 119307280507017) (lf 8523341871) (lf 8523604047) (lf 3178861)) (node (lf 99517413531813) (lf 972891882010476680) (lf 15638257833) (lf 17046986878))) (node (node (lf 9739988966106397196292) (lf 7449485359) (lf 5839151123) (lf 17114816699)) (node (lf 46732801155093) (lf 12013854871) (lf 14967070875) (lf 3260709)) (node (lf 10805747853) (lf 1597507) (lf 53332622934048) (lf 92368640737296)) (node (lf 127005338443943) (lf 1794253) (lf 16980484269) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 14832738501) (lf 7449976913)) (node (lf 11611021453) (lf 401455) (lf 972894631594852500) (lf 69826438225983)) (node (lf 117110136283269) (lf 12819341499) (lf 16980353243) (lf 3350935)) (node (lf 2214797329) (lf 1630279) (lf 129757943185604) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 16040730831) (lf 2056439)) (node (lf 2951695242168969052168) (lf 11289668610479358230546) (lf 9076770979996205891734) (lf 141304359002337)) (node (lf 963853893275631750) (lf 12685107381) (lf 53332690001999) (lf 3293515)) (node (lf 319523) (lf 14027382981) (lf 9076870068535266394310) (lf 14362632278))) (node (node (lf 11208351879) (lf 11879686309) (lf 14027448465) (lf 2023639)) (node (lf 10403111059) (lf 99517816152213) (lf 6241869907) (lf 3326217)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 140202833862871) (lf 3285391)) (node (lf 12148088997) (lf 1044953874766004360) (lf 909419) (lf 116559507521576))) (node (node (lf 9731907719) (lf 7449600047) (lf 14698602707) (lf 68726792364093)) (node (lf 10182981059645083369476) (lf 1107989974287270054) (lf 1810525) (lf 3211559)) (node (lf 990895282853200020) (lf 811075) (lf 141302345490653) (lf 116557896908816)) (node (lf 11745419399) (lf 1925327) (lf 1957999) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2336c5e30cd9 0xc1242cc3a10a7e 0xc0217ec2fd0c8a 0x77417643058582) (w 0x198c352485b8232 0x217e23784aa90bb 0x218634086330915 0x29a431c6330d49)) (q (w 0x150c25740a78846 0x219607b82d68847 0x219e32b85650971 0x21a6322864f0b81) (w 0xbaa435c6010d45 0x1964359486d83be 0x190c32486b290df 0x614190817290e3))) (q (q (w 0x18ec255487382fa 0x21de337869290eb 0x12f243cc46f0919 0x190c260487b8cae) (w 0x15741d484bb8976 0x21f61ca849e8983 0x4a4211487f823e 0x1c0e3af87028847)) (q (w 0x1d62440c1df0451 0x19bc34b47598ebe 0x19bc1a386969107 0x135441248858d7e) (w 0x172c316488789ae 0x135c26788309113 0x22361d880689117 0x170a447c5d90b3d)))) (q (q (q (w 0x22461d7865b03f6 0x1e42449c3af0b85 0x175c3cf879b1122 0x12fa44ac79f0f22) (w 0x18cc3504897875e 0x226e1c6849a9133 0x1a5244ec4d71089 0xec425d489f8cde)) (q (w 0x220a451c55f1143 0x17b434c48a58d7e 0x45c41748a789fe 0x1d4439f48a99002) (w 0x22ae11c83f10e22 0x7a456c1f90605 0x75c17648af8762 0x8e436b87129163))) (q (q (w 0x22ce23c849c8e27 0x1a5a45ac6590601 0xd3c1b948b78692 0x43c08887f29173) (w 0x22f6298849c9177 0x22fe185830d0fb1 0x23061ed841907b9 0x1712461c30d0fcd)) (q (w 0xd2417345c58cba 0x231e0fa82fc918b 0x12821afc35f0499 0xe0c45748c98ca2) (w 0x232e32884be915f 0x23360e281c70451 0x2282467c46f091d 0x6d40af48a18ab2))))) (q (q (q (q (w 0x234e33486a491a3 0x235632186510605 0xc0a46bc67109f9 0x18ec24748d98cb2) (w 0x1c46388823891b7 0x13f245bc52b116d 0xb620b7c48302de 0x197c18144838c6a)) (q (w 0x237e0e381c911bb 0x7a462c2c11189 0x238641081350262 0x57a471c393093d) (w 0x10742cf48e5812a 0x23a6086816691cf 0xdd2475c3930b45 0x150c25448ed855a))) (q (q (w 0x23c60d4857691df 0xdca479c1cd0419 0x23de0d488f586b2 0x1b3247cc66f0d65) (w 0x2c38688fb8ec6 0x23fe1c4859e91fb 0x167c2d182690bf9 0xd041a3824c9203)) (q (w 0x2172482c2e71207 0x23ec39d490786b2 0xba247dc3f10016 0x150425449098582) (w 0x24362a4857a9217 0x194a487c5f50b3d 0x932165c2cb0ce6 0x16821a1c3430696)))) (q (q (q (w 0xa2c05a491183be 0x1b5636b86d49227 0x194a36bc2c501d1 0xb1c32949158cea) (w 0x23fe47f848a922f 0x246636487210715 0x93248dc3f10e6e 0x14dc483491d858e)) (q (w 0x247e3318680920f 0x1a12490c6710ca5 0x73416c49238cc6 0x249e1568372924b) (w 0x1a0a494c6770499 0x11642bd492b8be2 0x24be05a80ca925b 0x2a498c44f0af9))) (q (q (w 0x169a366c6cf0d9a 0x1232367c5ed039a 0x15da499c2d90c76 0x1d40a649358a92) (w 0x24e619b8684926f 0x1a0249dc1210291 0x2474180493d8822 0x124a49fc1c70402)) (q (w 0xb04172494181d6 0xb1c19286529287 0x8040e3824d127e 0x7de0fb824c928b) (w 0x250a47ec8fd0471 0x18d416b494783c6 0x24e419b80f71293 0x8e24a6c7d91297)))))) (q (q (q (q (q (w 0xd3c35e470d8e1a 0x12343198680929f 0x1cee39d83f092a3 0xcfe1a2833f0499) (w 0x122c4a9c6330d09 0xb2e24082ca92ab 0xb624abc26505cd 0x2740c2495981ee)) (q (w 0x25762fb869892b7 0x1682486c1a31219 0xe24247495f8bee 0x258e31a86a492c3) (w 0x1b2636486c70015 0x1b1e00589190d8d 0x12ba48cc39f0845 0x17ac49449658242))) (q (q (w 0x6f40e089589253 0x25a629b857692cf 0x5324b5c3890915 0x19bc35a496d8346) (w 0x25c6094814892df 0xdc24b9c4ff0939 0x150c41d497586b2 0x71c160890492ef)) (q (w 0x25e61ce85a2920b 0x15ea4bdc0f3029d 0x18d4342497d8a86 0x8542d0497f85ae) (w 0x26061ce84a2842b 0x194a4c1c3930935 0x12f24c2c47d0592 0xc9c329498788f2)))) (q (q (q (w 0xcec34143278652 0xa2c06143298be2 0x262e190834c9313 0xdd24c6c09902cd) (w 0x79c174498f8556 0x264e30486a09323 0x26562d184210b41 0x5324cbc43b0b0d)) (q (w 0x11e424f49998342 0x26760ce83709337 0x267e2aa83590d49 0x268600d8017027d) (w 0x12b44d1c6370b61 0x269e30086a0934b 0x26a6007800d027d 0x12e24d5c6130499))) (q (q (w 0x156425c49ad8aba 0x120425f49af88fe 0x26ce32f813b1363 0x26d603280670605) (w 0x22aa4dbc4450c39 0x1702305c60b0c1a 0xa2410349b98b2a 0x194446a83011377)) (q (w 0x26fe02c8164937b 0xc0c18089b51375 0xba24ddc139097e 0x270608981670066) (w 0x16c24e1c63b0961 0x118c2c749c58c62 0x4e446f49c78a4e 0x81a4ddc9bb1393))))) (q (q (q (q (w 0xc040e38281026a 0x23c47449cb85fe 0x20e42aa8856939b 0x5940188160939f) (w 0x274e23684ac93a3 0x16fa4eac4c5130d 0x17b42d249d78bfe 0x276e34a885093b3)) (q (w 0x170a4eec601104d 0x155442f49df80b6 0x278e32782e493c3 0xba24f2c6550b85) (w 0x1b5400549e78c9e 0x27a62af84ba8dab 0x20da4f5c2630b49 0x2786090813913c2))) (q (q (w 0xd8a4f6c2050605 0xd841af49ef863e 0x27c614682fe86bf 0xb0418282890605) (w 0x27d632e830493e7 0x27be18289f313dd 0xba24fbc3b307b9 0x157c43d495792ae)) (q (w 0x27ee300862a93f3 0x27f61a785ff0d79 0xc124ffc34f05fd 0xdc0c24a0186be) (w 0x17b433086989407 0xb044f782e6940b 0x280632c8a0093df 0x1272503c2af0ee1)))) (q (q (q (w 0xe7c4eb4a098a46 0x17b4227862e93af 0x2836331899e9417 0x1aea507c6470b49) (w 0x29a35cc6b90c7e 0x17c48940a78072 0x19e62f586788d77 0xef230cc5e70c31)) (q (w 0x179c30d43bd8706 0x12161c284848c37 0x81a260c4cb0981 0x179c30e4207838e) (w 0x17f62f285fc8c3b 0x26da0f4c1c503d1 0x17742f949138bce 0x7c60df81f08be7))) (q (q (w 0xafa0f9c1bf03e5 0xde41c542bf8382 0xe961bd83a48717 0x183a1d3c37b074d) (w 0x17842c9460f8bbe 0x74e0de81d28b27 0x228a0eac1bd03a9 0x1f5c47048a38996)) (q (w 0x24fe32e893e91c3 0x182a4dbc6431379 0x19744a2460b8bbe 0x1b4e369800a928b) (w 0x2a365c6cb0015 0x1c2411c400b8da2 0x1c2638582388da3 0xafa11cc70f0471))))))) (q (q (q (q (q (q (w 0x1c5c15f470b8e2a 0xafe38c82be8e1f 0xfc238ac73707e1 0x1cf41f847178e72) (w 0x1cde39f83f08e33 0x164a1f8c74107e1 0x1d4c2c947398eaa 0x1cf63b5866c8b27)) (q (w 0x19b239fc76f0cd9 0x1d9433647418eda 0x1bf63b386fc8cdb 0x1b42395c7670e55) (w 0x1d9c38a46d18ece 0x164e3b385928e2b 0x1b2a336c7670cd9 0x1da438446cb8ed2))) (q (q (w 0x1c5e3b487168e13 0x1bd236ec7630db9 0x1d8c38046f58ec6 0x1c8e3b187228e03) (w 0x1c2a397c7630e5d 0x1d7c37b470b8ec6 0x1c963af87248def 0x2a398c75f0e61)) (q (w 0x1d7c11c400b8ebe 0x1c663af87188473 0x1b92370c7510dc1 0x1d4437746e58ea2) (w 0x1c9e3a887268ddf 0x1d32399c7510e65 0x1d44369474d8ea2 0x1cde3a887368da7)))) (q (q (q (w 0x1bc237dc71f0df5 0x1c7c38346f18e3e 0x1b7e38f86de8e0f 0x7a38ec71f0e39) (w 0xfec00f471f9032 0xe161c2801e87f7 0x7a1c0c381003d 0x205c00f47518f66)) (q (w 0xdde1bb801e8ea7 0x7a1c1c383003d 0xfd400f4387870e 0x1006200801e87eb) (w 0x7a3aac7dd003d 0x207400f475f900a 0x1d96410801e8ec7 0x7a3b3c809003d))) (q (q (w 0x1e5c00f47699022 0x1db6406801e8ed7 0x7a3b7c7f1003d 0x74202401f8efa) (w 0x1df63db8404803b 0x1012009c0130809 0x1f3c3be40198032 0x1c7e3e7871e880b)) (q (w 0x1d4a3a8c1bb0ea1 0x1ed41bb47538f9a 0xe1e0e5838686ef 0x164a39cc1c30e71) (w 0x1eac3aa45938386 0x1d7e3dd875e8eab 0x1d923b1c7d30ec5 0x1efc3b347658fae))))) (q (q (q (q (w 0x1da63e387688ecf 0x1db23b5c78f0ed5 0x1ebc3b7476d8f86 0x7e3ba801e8edf) (w 0x26ea3bac93f05f9 0x18e416c477d8cbe 0x1ece4ec86888f2f 0x128c24f84ff0c9a)) (q (w 0xaf415d88fc8f6f 0xb6c16b81d10fbb 0x4d409883808fe3 0x202632e85c2900b) (w 0x158400c480d83f6 0x9ac34b48118ab6 0x20661af88b4902f 0x207608281150ea9))) (q (q (w 0x20862a9854d0e6d 0xdca49fc6010ff1 0xe0c1ed49bb8562 0x26f60988135100a) (w 0xb04508c1dd05d1 0x23540fc83849427 0x4d40988754942b 0x4d4098876e942f)) (q (w 0x286e0fd85c09433 0x287615780750425 0x23ea50fc03b05c9 0xb5a47dc47308e2) (w 0x7bc47e48db91b6 0x19bc35b41ef83da 0x7340f5820c9443 0x234e29d88d29447)))) (q (q (q (w 0x2896228845507e1 0x1a82513c1070ebd 0x12fa514ca250cd2 0x229c3174a2b8c92) (w 0x14f42bb48a78afa 0x17fc29b86b2945b 0x17742ef862a945f 0x6fc0de820c9463)) (q (w 0x1cdc3ad85f29467 0x28d6075848e8eb7 0x28de280853b0aed 0x28b251cc6571441) (w 0x48c0a44a3b8a02 0x1ac1094a3d81de 0x29063398696947f 0x8e619e82390e35))) (q (q (w 0x219a38dc00b0dd1 0x14b444d4a438752 0x4c00c8764948b 0x22c0664a4790aa) (w 0x13fc2464a49813a 0x17b43144a4b8d32 0x293e30085b0949b 0x532528c4550af9)) (q (w 0x15f2529c071024e 0x1a0c4274a558a12 0x289252bc5dd0bc6 0x178c3404a598cca) (w 0x2976263849c94b7 0x199c3424a5f823a 0x298e32b86bc94c3 0x299613a82770d45)))))) (q (q (q (q (q (w 0x299e1be83790915 0x29a613a82770d4d 0x1d0a535c2c105d5 0xebc25c47438e2a) (w 0x131c25e4a6d8cb6 0x1c2c3864a6f88f2 0x18e42da4a718632 0x4f409d876294e7)) (q (w 0x296e2ee8a5a94eb 0x29de0df81bd041d 0x298253cc2530d11 0x1c6c07f4a7b8662) (w 0x1c6e02885b481ff 0x29f603980f5029d 0x29fe21a84390b61 0x144a38dc04f0e35))) (q (q (w 0x1c64366874b01de 0x11e452e4a818e76 0xbac325869694bb 0x178c2ef86a09507) (w 0xd4c33586a4950b 0x2a261d785be950f 0x2a2e1a7832d06e1 0x17b43494a8d8d2e)) (q (w 0x15ec21886a0951f 0xd4c1b84a918a8a 0x297e23c8a5e9527 0xe02219c4330af5) (w 0xd441b84a95807e 0x95453c4a978662 0x2a6636286b694f3 0x2a6e23c84c7112d)))) (q (q (q (w 0x11e454ec11d0941 0x2a861a786a4953f 0xdca54ac1c51529 0x19ac3514aa386aa) (w 0x2a9e00e8382954b 0x2186204840d10c1 0x2a4a47ec33911f9 0xa843884a938662)) (q (w 0xd245354aa9852e 0x1d9a556c11d1557 0x20dc00e80130032 0x2ac632386bc955f) (w 0x12fa559c10b11c5 0x2ad632f83b1027a 0x29b6263847914d9 0x215a55bc3af07b9))) (q (q (w 0x29f43664ab98a92 0x2a52529ca53147a 0x14ec39b4abb8032 0x745234abd8a8a) (w 0x183c3154a4790aa 0x2afe27f85768c1f 0xb92560c5090aed 0x170a561c1c9038a)) (q (w 0x2a9a562c4c30c9a 0x15f2553c3a90762 0x42c1c14ac7944a 0x21fe23c887e9593) (w 0x2b2e232839107bd 0xdd2566c6650d01 0x24842024acf8672 0x24861c383830392))))) (q (q (q (q (w 0x11aa565c08b1595 0xf52568c3dd1182 0xb9a569c3dd006a 0x106c34c4a1f943e) (w 0xa4430d4ad5883a 0x28e651c88f915af 0x12ea56cc4ef0cf1 0xe1256dc3b1027a)) (q (w 0x198c3504add8902 0x2b8621f861c95bf 0x200a571c29d1545 0x29fc2bd4ae594ce) (w 0x2b9e02983a494ff 0x2ba6218842d0b61 0xa9c1ba4a7f94fe 0x2bb62a3857a95d7))) (q (q (w 0x1a22577c1f505fd 0x158c25c4af18bda 0x2bd619b868295e7 0xb9a57bc12105f9) (w 0x44c0b34af9821e 0x19644b74afb811e 0x2bfe29184a295fb 0x277a4f6c65d13d9)) (q (w 0x1640b149df80b2 0x4e425e4b018606 0x4e446a84be9607 0x2c1e22c862e960b) (w 0x1a9a584c0830709 0xd642a48b0b8c02 0x2bc61968af0961b 0x332587c44f07b1)))) (q (q (q (w 0x19042d14b11813e 0x2c562a185749627 0x25f258bc59d0941 0xa444f84b198352) (w 0x2c6e08f899093e3 0x1d5258ec479097d 0xe4c2514b1f820e 0x47c08587549643)) (q (w 0x2c96223861a9647 0x1a82593c063040d 0x11e424d4b298c0e 0x1adc4f889289657) (w 0x2642596c35f0d72 0x15243f64b2f8232 0x260e26889829663 0x22ca599c4d11641))) (q (q (w 0xa0410348b3898a 0x2cde0758956966b 0x2c724a3c345128d 0x46458f4b39827a) (w 0x140c29c8576963f 0xce453c83749677 0x2cf633186a294f3 0x139626e84e50919)) (q (w 0xde41be80f7091d 0x2d062ca8652967f 0x12725a1c6630c79 0x23a25a2c49b007a) (w 0x142453348e9811a 0x2d262478802968f 0x26025a5c1a71259 0x2543bd4b4d8236)))))))) (q (q (q (q (q (q (q (w 0x2d4609084ac969f 0x16fa5a9c37d06f6 0x2d5632a86110756 0xdec4854b578b2a) (w 0x217440f4b5986fa 0x265a5adc5370abe 0x28c43949978aba 0x157422e858696bb)) (q (w 0x2d8632d8a8896bf 0x2d8e00e801306ed 0x12fa5b2c39707ad 0x9a40f44b678cb6) (w 0x1ede1c987b696d3 0x201a5b5c09902c5 0x196c44b4b6d895a 0x2dbe2988698912f))) (q (q (w 0x22da5b8c6f503a5 0xe4c2d34b738cde 0x10ec56a801296eb 0x57a56ac3df07b6) (w 0xbe0868185005e 0x2dde25e8443097d 0x127a5bcc5f50d35 0x15da5bdc49d083e)) (q (w 0xaac1b94b7d8346 0x2e062ff85b096ff 0x128a5c1c1a106e5 0x19425e4b858a42) (w 0xedc25d4b878972 0x2e26300881e876f 0x2e2e22785370b09 0x2b5e3598ad70d6d)))) (q (q (q (w 0xb5a5c6c3930b3d 0x131c5224b8f81d6 0x6b44964b9188f2 0x2e4e08888bc925b) (w 0xde41be8a3502bd 0x2e5e5a3881a972b 0xecc2ca81fd13c9 0x2e6607588e293cb)) (q (w 0x161a5cdc5251665 0xe3c1eb4b9d88c6 0x180459e4b9f88c6 0x13fc2928ae49743) (w 0x2e960d083709747 0x2c825d3c0eb119d 0x228400c4ba9822e 0x11f424e48a18982))) (q (q (w 0x205400c8b629757 0xede09b83b696c7 0x2e7c4504bad8aba 0x228604181370762) (w 0x238a5cfc26d0bf9 0x16542d14baf88fa 0x2ece2ac88d69763 0x2ed62ac855d16c5)) (q (w 0x2d0a5dbc4a9100d 0x2d925a1c37f06fa 0x23c1eb4bb9811e 0x24ae19c892a9777) (w 0xb525dec2ad0c59 0x6a41ba4bbf866e 0x2f0e24088969783 0xf725e2c5b5101d))))) (q (q (q (q (w 0x11e44714bc78756 0x2f2e21e83d69793 0x2f3609b84bb0106 0xdda5e7c08307f5) (w 0x15da5e8c081011a 0x13545d44bd38a86 0x2cae1c98b2a9753 0x2d8c4d98bcf07b5)) (q (w 0x2f3e40a87b5154e 0xddc164810101d1 0x11fc25e8ab509ee 0x2f3e09c865f179e) (w 0x1df40ed88190ad1 0xfdc1f988150f6a 0x1df609c865f097a 0x26ec103834f060d))) (q (q (w 0xc340f481b10476 0xb24240877d0616 0x1dec40585a706ee 0x118c20e83b1075e) (w 0x4e41ef83db08ca 0x8423becbcf0cbe 0xdcc1a7830703d6 0x23d25e7c2ab0362)) (q (w 0x27e440f8bd5834a 0x173c1558bcf1016 0xb242408897101e 0x20c3ed877b06ee) (w 0x1df40358099012a 0x12f23bec65f0272 0x2d8c5da8bcf88fe 0x2e225dac65f08c6)))) (q (q (q (w 0xdec2e785b10ac6 0x6c44dd4b8986fe 0x2f66565877b17af 0x197c23f8b890979) (w 0x192c56a881a9713 0xdd4183832d066e 0x1dec156834f0362 0x2e245b18acb17b2)) (q (w 0x1f6c2e785b503d6 0xdec185830d0fde 0x203c32f837f102a 0x10ec5da880b075e) (w 0x4e404783df07b6 0x2b2c08681629597 0x1df609c877d011e 0x1dea565c1171691))) (q (q (w 0x44424f4ad58366 0xdda5c4c4791693 0xb2402c85a30066 0x2ed618082fd0c9e) (w 0x19342d18b690b3d 0x64c0c7836c96d3 0x123c25684a905a6 0xde41be837b0426)) (q (w 0xaac5d788030ba2 0x23c041877b06ee 0x1f6c0358159012a 0x201c18587ef061a) (w 0x150c40541938efa 0x57c5edc1b517b3 0x12b425480eb0242 0xde41be837b091e)))))) (q (q (q (q (q (w 0x2f745a4880297bb 0x2f7e3be88070326 0x128c254852517b1 0x200c5ef8b69022a) (w 0xc2c186819317ba 0x1df4403837d06f6 0xdf41bd88ee8327 0x202c3be8bd9900e)) (q (w 0x2f7e0da816497bb 0x1df4403819316a6 0x2e8c4524b5397ba 0xdc419683371036) (w 0x19645da834f031e 0x2ed42aa881e976b 0xdec25484ad17ba 0x64c1be877d100e))) (q (q (w 0x3ac565477d96a6 0x1dea565c37906fa 0xdd43ed8bb58556 0xcb40ef819d0372) (w 0x2b2c17382e902c2 0x64c3be87ef0582 0x23c1bb419397ba 0x2d4c0c980570262)) (q (w 0x1df60fd82288327 0x592565c105175d 0x2f7609a8b538106 0x2c12580c1351601) (w 0x3ac0f58163078e 0xdf41bd848f0b6a 0x197c2e4837f06f2 0x2f862e9880f0272)))) (q (q (q (w 0x2f845c4cb891005 0x23545a44be18326 0xdfc1bd85b503d6 0xdf41bd8b51101e) (w 0x174c5f088070b92 0x26ec3bd4b518326 0xbf40ce8095069e 0x4840f5816102c6)) (q (w 0x123c25685b501d6 0x174c4078b511006 0xdfc1bc837d06f6 0x2f8440381930b92) (w 0x48409c8b6c96a3 0x2f861be837b16db 0x2d6e5a38b5b1015 0x27e45f1c359103d))) (q (q (w 0x12f45a38b5b1016 0x157c5f14be58cbe 0x2d6e5a3880b16b6 0xdec0f585bb1789) (w 0xdba2ddc5c906fe 0x2f8e1a78bc5855a 0x2d6c25d85bb060e 0xcdc5f286510cbe)) (q (w 0x2d6e4d983768b77 0x2e5404783c71142 0x18ba5f2c815036a 0xcb422c86990bda) (w 0x6740d983750ef6 0xf1c0418b5a97cf 0x19bc5f38b95011e 0xab42d88601103e))))) (q (q (q (q (w 0x2b9427f85d3101e 0x16ec40d8be51016 0x17241bf837b090e 0xc2c3f7830d0fb6) (w 0x16ee5a881931712 0x19240ce88b90d79 0x454221849f02be 0x2d6e32c8377077a)) (q (w 0x206c405852d1149 0xdcc19683370352 0xc1c5b1834f06de 0x2d2432c865108f6) (w 0xf1c5ad83ad1693 0x16c42ff85b503d6 0xdec2e4830b0fde 0x2d225adc37f101e))) (q (q (w 0x20c03483d70882 0x67445c830680d3 0x45424f815f0ca2 0x2d6c0348377011e) (w 0x7ac300881f0cb2 0x203c15685b50b62 0xdfc1bd85d31596 0xc343ed81930b92)) (q (w 0x2d442dd830b0fde 0xb4c0d8837480d3 0x1dec2c382131016 0x1ac04a83d1055a) (w 0x3ac29b8bdb02be 0x2b9424784a909fe 0x16ec40380691006 0x17241bc837d06f6)))) (q (q (q (w 0x1fbc18687db0326 0x12b2034cb510616 0x1a20c9c37d06f6 0xd7c3ba406997c2) (w 0x202a1e8c8150f6a 0x16ee2a1806909ae 0x12a2034c4cf00d1 0xdec03488070b76)) (q (w 0x197c183406986fa 0x2b96291849a8b77 0x148c5a4c6bf10ed 0x2d6e0fd830296a3) (w 0x26ca5c4c11705d1 0x2c040b18a950786 0x2c125cac1390cbe 0x2f6e32f805900b6))) (q (q (w 0x261a5f2c39300d1 0x158c5db49878cbe 0x14dc223842116c6 0xdec51086b50d26) (w 0x19bc32c806906fa 0xb1c148824c976f 0x7ec0ed830305fa 0x1a625f4c8150f6a)) (q (w 0x2d1c245881b09fe 0x18441328b630cea 0x200c1bc837d07a2 0x1a41c7859d17ca) (w 0x225c3288b948b3b 0x242c0758807099e 0xde41be837b091e 0x207c5f2880300d2))))))) (q (q (q (q (q (q (w 0x2e9c0b1459d8b3a 0xf041d783c3100e 0x2f94401806906f2 0x19742ce85bf172b) (w 0x1a43da88050b2a 0x2545da820a8b3b 0x233c075816300d6 0x8141bb89b3100e)) (q (w 0x2e5426b85c303d6 0x19745f2880306f2 0x202c03487b5100a 0x82e2ca81cd0b3a) (w 0x233c07581b502c1 0x8141bb89b3100e 0xde45ca84d70b86 0x165432e8be51006))) (q (q (w 0x167603487b5100a 0x207c2408b59100d 0x20544af83d1128a 0x8141bb8b970b2a) (w 0x2f944018b950b86 0x1a43da88050b2a 0x19742ce880b0416 0xb245e882288417)) (q (w 0x7ec2e0830317d2 0x1ed4402820b0fb6 0xe5c2ca865d00d2 0xf340ae420b80d2) (w 0x2b521e6c06902c2 0x6741a783730556 0x3ac0f583cd05fa 0x173c5f0848f0b6a)))) (q (q (q (w 0xdfc1bc837d06f6 0x2f621e8cbe51006 0x1f6c04c8163099e 0x123c0758b6d07a2) (w 0x200c1bc837d06f6 0xba22cec80f17ca 0x16724a2c1df0206 0x2640b2420b8416)) (q (w 0x28d256ac4d70b3b 0x2f94401837906fa 0x28d40da83cc946b 0x202c03487b5100a) (w 0xe5c034420b8416 0xf362ec820b8416 0x1f6c1e885d3101d 0x572105c20b079a))) (q (q (w 0x157c35943cd836a 0xdfc1bd8a4e87a3 0x18f418d836e946b 0x73c16882d30da2) (w 0x204c3d881f3041a 0xc343ed837f000e 0xc2c3f78379091e 0xdf45f288030416)) (q (w 0x17cc315431b8dfa 0x28d418d822f0c12 0xc343ed82ad07c6 0xd2c1af431b8416) (w 0x207c35f88a5176e 0x1d243a587590636 0x20543da881b0a22 0x122c27f83ed07c6))))) (q (q (q (q (w 0x200c1be83791016 0x10645b1431b97ca 0x27e44cb858708fe 0x1a426689e90abe) (w 0x201c0c6819287c7 0x122c27f881f07c6 0x2f841be8379036a 0xdbc1ba8be51006)) (q (w 0x1fbc18d83371016 0x7ca1f1c20b0616 0x1c3410683ed8e02 0xd4c51a82d11256) (w 0xf8c5a1866306ae 0x204c3d882ad06de 0x123c18687db000e 0xdf45f2880306f2))) (q (q (w 0xc2c3f7831b066e 0x17dc1af431b8416 0x206c40a8bb710ee 0xc6c24584ff168e) (w 0xde41be8be51006 0x133c0af43e38f6a 0x29c2548095100e 0x1a3c31781850ada)) (q (w 0x3ac1bd85ed0bee 0x20141568be7091e 0x13fc03487b5072e 0x1f6c1bc837d0916) (w 0x2d1c40d866f061a 0x82c18d8be51006 0xcb45e0406987c6 0xab433780690d32)))) (q (q (q (w 0x122c27f8b471036 0xdf45f288030636 0x82c18687db06f2 0x6c45a7815e80d3) (w 0xde424780eb033a 0x207c48588070272 0xc6c1be837b00d2 0x207c47a8be51006)) (q (w 0x99c0f443e380d2 0x201c26783e28dfb 0xdec034881f1216 0x1f6c156831b06fa) (w 0x1f6c2e8820b061a 0x12b2034c20b061a 0xdec403820b8252 0xc6e034879506fa))) (q (q (w 0x77c48443e3898e 0x12dc35e47598612 0x207c1a7866f060e 0x206c1568a3506e6) (w 0x17fc4058b47035e 0x16d42d884cb03d6 0xdec3ac87db0b9e 0xb0418d865f06fe)) (q (w 0x123c0758b3f0fde 0x200c1bc80690f2a 0xbaa409c37d07c6 0x5b419549978692) (w 0x79c12683770ce6 0x241455582ef03c6 0x804102881b067e 0xebc40585c3168e)))))) (q (q (q (q (q (w 0x203c2ca84cb0ba6 0xb0424780eb1026 0xf8c4018b3f0fde 0x20543da831b0cbe) (w 0x1a43ca837906fa 0xc6e19b837082db 0x1d7a1f1c08b07ad 0x20ac00c8013003a)) (q (w 0x12f41dd8adc9027 0x1d7a482c65b0976 0x5f2555c101021a 0x187256ec5290142) (w 0xb0c1724b43850e 0x197417f4b4f83be 0x2d8e23784ac96b3 0xfc25b6c6550b7d))) (q (q (w 0x2a6a5cac41509ba 0x197448b4a9b8cb6 0x2e5e01f81e8922f 0x16c42da827d03e1) (w 0x2ede2ca880c976b 0x2f4607880f90da9 0x4c00c801d0ed5 0x11fc5d94bd98f46)) (q (w 0x118c00c4bb38a2e 0xd7c57e4be188ba 0x9ac18f824c95fb 0xb5a5f2c6970d26) (w 0x11fc57947dd8fba 0xcec3424af38cae 0x26426a816697cf 0x11bc09484aa97d3)))) (q (q (q (w 0x2fb604a815c97d7 0x2240ec82b5044d 0x4e426684ba8113 0x17e62fc85a497df) (w 0x226a5dbc5d5176d 0x964344489b8a42 0xa4c225861a97e3 0xcec5f882d497e7)) (q (w 0x2fd621683a697e3 0x1eb40de81c1177d 0x1dcc04987a897ef 0x1ef25fcc2b1055a) (w 0x2dc0cc4bfb8272 0x1dcc47a835902d6 0x1c640d987410dda 0x28ec216840b0e6e))) (q (q (w 0x18f42548b190aee 0x70c00481c108de 0x150c3e487b1046a 0x1d4423e8b928013) (w 0x13540b1808f0106 0x2de3e880090f72 0x1f540b18bf911e9 0x2dc3e086bf0b06)) (q (w 0x218c25540b78fa2 0x31a2c1c55506b2 0x12320bbc0cb02ee 0x4e425f46ed966e) (w 0x284608f8a10966f 0x28ca456c13d1159 0x131c43f4a33855a 0x2fe62af8bee90ff))))) (q (q (q (q (w 0x17643d485c91465 0xc240898a1297fb 0x4d409887509427 0xb0418f82e497ff) (w 0x98450f4c018612 0xc41168c01049a 0x7e4083875103ba 0x6ec18189f3060a)) (q (w 0xc245fe82c10f96 0x77401882289803 0xd7c2c187d49807 0x15c3de822903ae) (w 0xbe46018751027a 0xc245fe87cb0376 0x1d42602c0d90242 0x301417f80630232))) (q (q (w 0xc241608c0101b2 0x1d4402b88809803 0x2ff406c82fb1806 0xcfa17dcc010612) (w 0xb0417287cb0376 0xa0c11242e58612 0xb940fa82fd1103 0xb9617d830917fa)) (q (w 0xb9217dc1290b05 0x1282172c75903be 0x14dc2554bfd8726 0x26e2601c6bd1803) (w 0x174451949b98402 0xb94602c7a91467 0x301e5e487b885cb 0x1a6244cc8990955)))) (q (q (q (w 0x1d40a74c09957e 0x303600987509817 0xba2607c811003a 0x150c42f4c118ca2) (w 0x30560f1895e9827 0x305e23c84c711c5 0x17b460cc32d0d31 0x15f4317837509fe)) (q (w 0x306e15884590362 0x1ae2544c5951511 0x269a60ec5ff0a6e 0x1a8260fc6630a82) (w 0x62610c6630a82 0x11f45594c23888e 0x309626a88e29567 0x309e09a808102b9))) (q (q (w 0x2f4a5fbc2e517ed 0xe7c5db4bd38346 0xb944b387ac9853 0x25ae27f896a9857) (w 0x1544616c3590d4d 0x1d2433687150c0e 0x123c270840f0a22 0x1f243d88235091a)) (q (w 0x70c0e0863d0ad6 0x263211acbf708de 0x1ec6186866d89ae 0x8d40758a330f52) (w 0x8d6615878d036a 0x5743e4c1211825 0x572609c099131b 0x304c3e04c2f8132))))))))) (q (q (q (q (q (q (q (q (w 0x1ac2e8820e9827 0x1ea44c681bd037e 0x29424c6c7c11826 0xc346024c138a0e) (w 0x8d4615878d131a 0x260ce8008931b 0x1eb40de81c105b1 0x26340758c3185ca)) (q (w 0x1e3411a87c10012 0x1a5a004cbf71856 0x57a11ac32d0a62 0x13545c9498d8132) (w 0x2fdc3e882350c92 0xb543c680090f72 0xb943d681bd0382 0x30ce21e858e846b))) (q (q (w 0x17d42ad87cb181d 0xd7c57e8a21088e 0x1964452887704d6 0x303e29187cb0376) (w 0x2dc5ff81551301 0x30c4075878d033a 0x243dc82350a62 0x1ee45f48bf70fa2)) (q (w 0xc3461880eb0012 0x102c28940b78f1a 0x2de05b8c0482ab 0x18cc485423585f6) (w 0x26e24c0ca91085a 0x1afc60749b98cba 0x2fdc3e880090f72 0x30325f4c2350faa)))) (q (q (q (w 0x11ec23e83b30756 0x172c3e28bfd176e 0x24645db43ab8f96 0x14dc227857a9233) (w 0x25c35e83d917ff 0x17fc1cf83930bb2 0x24643e285b30b6a 0xd7c1d58c1b0ee6)) (q (w 0x1ea432c85f50bee 0x2dbc29881af1466 0xb6416a80eb065a 0x1f543378be90f82) (w 0x7040df80b7046a 0x70c0de87cb0376 0x2fdc3e880090f72 0xf6a004c2e50f5a))) (q (q (w 0x165444840b7873e 0xe5c04783da8377 0x8d60998bc28387 0x12ec460847f1845) (w 0x1d4409b89df112e 0xebc2df81c3046a 0x1ef43e5865b0b2a 0x245fd41c38012)) (q (w 0x1d464b387b88757 0x28223e0c4cf112d 0x1e323e5c479098a 0x1ef426784c70ea2) (w 0x1d4617287ad0012 0x2daa3e8c5250939 0x1f563a883ab061a 0x22463c68c2b180d))))) (q (q (q (q (w 0x243de80eb0faa 0x29223eacc310ea2 0x1f1244bc1b708d2 0x1d442e485cf0386) (w 0x1dca0e1c7d50f52 0xeac0af82ab0366 0x1ac0df820d0ea2 0x1ea416c80eb14ee)) (q (w 0xb943d681c10faa 0xb640758891037a 0x243de81bd0382 0x6f617287ad0ea2) (w 0x1ee461884791731 0x6f40e1878d1856 0x2600487bd0ea2 0x1ce2034c0690f29))) (q (q (w 0xdfc2c941bd86fe 0x7062138b9e837f 0x2caa0e1cb3f00d1 0x135456542e5898e) (w 0x8d626782348757 0x2ce22c9c4cb16bd 0x197c45647398cbe 0x1dce0db8adc8ea3)) (q (w 0x25123c6c5dd1729 0xc346134795861e 0x6ee2ea81ba8f53 0x2b8a3d6c65f1609) (w 0x133c45047b9834a 0x1d6e2ee875a8f7b 0x2b3a3e2c6571471 0x196459647d58552)))) (q (q (q (w 0x228632a8a989123 0x21823cac2c50f29 0x3644d848618a1a 0x12fc46f8a14915b) (w 0xfc246fc9b30cbe 0x2c5a48cc5010a0e 0x1a5c34d8a830c92 0x4741a48531128b)) (q (w 0x26c600e8aba92cf 0x23e2363c0090d8d 0x4942564a338d7e 0x19643294a3988ee) (w 0x1240f84a778cde 0x2a661878af89507 0x8a255dc1250955 0x2b22565c08103f2))) (q (q (w 0xf0424e4ac9823e 0x130a564cac90942 0x122a56ec65708fe 0x122a571c3f10a0a) (w 0x23f249ec50d127a 0x123424586850056 0x1b9c07d48fd8012 0x75257cc0090d92)) (q (w 0x7040204b0584a2 0x25de2a48976962f 0x16224d5c5e71355 0x14ac34c4b2b9866) (w 0x9cc13e862c965b 0x2ca63198b2884fb 0x1d6a59cc4c515c9 0x2cfe314862d04aa)))))) (q (q (q (q (q (w 0x2baa436c2c110d9 0x19c25d4aeb8356 0x16c25d4b5f80c6 0xebc4d7405b80ae) (w 0xe541f149af8cb6 0x19a42a586a087c7 0x4a42aa8898972b 0x4a42a684aa9733)) (q (w 0x2f0e39a83a6973f 0x242a585511155 0x219615d886497d3 0x26625fbc64d0941) (w 0x102c2bb4bfb8252 0x243054c058af6 0x1fc600487f08c17 0x1b220f7c00903dd))) (q (q (w 0x2400546c98012 0x1b2e00486ca8017 0x1b5247dc00911f5 0x2436646d58012) (w 0x1b4e00486d28d9b 0x1c4a388c0090e21 0x2438647138012 0x1b4600486d08e1b)) (q (w 0x22aa384c0090e11 0x2453848ab8012 0x2aa60048aa894e3 0x294a11cc0090471) (w 0x245404a538012 0x3fe00480fe9503 0x2f423eec0090fb9 0xd645d240098012)))) (q (q (q (w 0x301e084875497a3 0x1d2a606c30d0f49 0x5560aa8c0f8e32 0x2a22611c4eb0ad1) (w 0x6a41b84a898ba6 0x1b4c3884c2786b2 0x30c605581989857 0x1702619c12f0955)) (q (w 0x16540fd8c358baa 0xdc0b98182986f 0x1b620c1c00f0076 0x30ee03c8c398d92) (w 0x30f60e986d30df1 0x30fe0d9809302c9 0x3106386870103e1 0x18f439e85410d4d))) (q (q (w 0x4c00c876c8e7b 0xfc2621c841003a 0x15845ec4c458daa 0x197c09d84bc988f) (w 0x106c1eb4c498902 0xe345bd8b450062 0x193c3228c349897 0x9b41358184986b)) (q (w 0x7de0e381f6989b 0x2232627c30b13e5 0x2d7e09b8b5f00b6 0x143a4c3c139130d) (w 0x30f2287c7150e92 0x30f616a82d70052 0x181c350842f0c51 0x9412887dc98a3))))) (q (q (q (q (w 0x5240a782db0256 0x315609386cc98a7 0x170a62bc3091285 0x7f632d81fd0776) (w 0x2be262cc4cf11c9 0x14e439d4c5b81a2 0x7d448e4c5d8a7e 0x264248ec2fd1032)) (q (w 0x1af262fc1130616 0x19745ad4c6186be 0x318e28488f096b7 0x454632c4d50945) (w 0xc245084c67872a 0x31a60fd85c69423 0x1a562f285eb0d29 0x1232635c65d186d))) (q (q (w 0x1a6c4284c6d8a12 0x31be2f284ff0a12 0x1794638c5d31719 0x31d64158c738bd2) (w 0x17a42f3865d1435 0x1c7a63cc5d518ef 0x287c173865301ba 0xe9a50fc5e90bd6)) (q (w 0x59a63dc73b0e5e 0x1c7a63ec16501b2 0x18b263fc131026a 0x11642be4c818c02) (w 0x17945c64c83835a 0x67c0a64b8d8bd2 0x321e3008b98990b 0x10343a1c74308b5)))) (q (q (q (w 0x18b45ca85410aa2 0x176c30089fb1132 0x196435a4c89902a 0x32362f385eb1917) (w 0x122c647c02b1235 0x176c2378879172a 0x2aba648c601102a 0x162c27f8c910996)) (q (w 0x113c29b842f0b1a 0x27ec31686a10bde 0x323442a86010cc6 0x173420183ff07f2) (w 0x16921fcc82b0fd2 0x32462f485e50726 0x1632649c52310ed 0x17c44554c9589a2))) (q (q (w 0xbfc5938300992f 0x2e362ec8b8c964f 0x19642b3c5670d79 0x326e32c86bc9933) (w 0x17ac23c865f0ca5 0xb6a64ec2c10bd2 0x20aa64fc91b005a 0x1b545e14b8d971a)) (q (w 0xc1c1cf89649787 0x328632e85c712cb 0x286a651cb6f10a1 0x1a4a50dc5e70bd2) (w 0x167a652c5e50bd6 0x18f25cbc5a1172e 0x1af442a4ca788ee 0x32ae62f8c7e9953))))))) (q (q (q (q (q (q (w 0xdba4dfc063137d 0x4e40b24cad86b2 0x4340808382995f 0x23d2658c1b302be) (w 0x90415b4cb38342 0x244265bc247196b 0x2ce2488c5e90bca 0x11e45a24b3988f2)) (q (w 0x31e465b4cb98a46 0x179c32e8c68996f 0x2e844ed4cbb8bd2 0x21242f285eb0d86) (w 0x1ff24edc69d196e 0x2cb454c8851066e 0x17942f581ab0f46 0x322254cc32d0c8a))) (q (q (w 0x1a9c31885b1094e 0xa542e5860110d6 0xdca253ccb71092 0xcb44ed82951532) (w 0x20dc14a84a706de 0x328a253c3590cbe 0x17942f5832d066e 0x129c32c885493b7)) (q (w 0x167c4b58698894f 0x276c428882b08de 0x17942f5832d066e 0xae417f496b8bd2) (w 0x16840e6821f05aa 0x25ac54cc36f069e 0x129c14a85e90bca 0x17a42f28a9892d7)))) (q (q (q (w 0x4cc38f4a99852a 0x1e8c2678163026e 0x13fc24980eb01ee 0x87c11081e10712) (w 0x20ac2d0859f0d32 0xcb419b89db10a2 0x17ac4b588371532 0x87e25385e90bca)) (q (w 0x179c2f5855f0d79 0x87c48887fc8443 0x17ac32b83d0843f 0x9fc45543d18bce) (w 0xcbc19a8712894f 0x2a6604a83dc92d7 0x22aa644c39707b1 0x133c54c4ca38672))) (q (q (w 0xd3c09083069533 0x30e661c8076996f 0xada65ec25706e9 0x87e1238241043e) (w 0xdca65fc209056d 0x176415b4cc1835e 0x87e10f8241048e 0x330e33285050d01)) (q (w 0x179c2f5834f1915 0x331614a83729917 0x2bda663c1ef0419 0x86c10a4af7869e) (w 0x85610f85e90bca 0x22aa10dc39307ad 0xb4c1ba421f8c0a 0x91c10a8cb49993))))) (q (q (q (q (w 0x32d63318682842b 0x1c12665c337184d 0x15042ba47058da6 0x333e0e685a4999b) (w 0xb52668c03b03d1 0x31dc4244cd38576 0x335607b88da98ef 0x169464883891056)) (q (w 0xcb41a487fd03d2 0x17942f58241165a 0x2a92648c7a30bd2 0x29246484cd786a6) (w 0x2104234819d042a 0x32463d181ab0f0e 0x33662168b290951 0x17942f583491659))) (q (q (w 0xab464888f499b7 0x141463a4c918fd2 0x1a14341841507e2 0xd5c1b386070e26) (w 0x176c543885d0d42 0x31d6331892b102a 0x20dc544c65b1511 0x1a7c1b7833117d2)) (q (w 0x18bc31685ef0c12 0xab440a85db0bce 0x33762e886631256 0x1a041b3861f1679) (w 0x113c2c584ff1246 0x198c63a853719ba 0x32541fc4c75833a 0x2e8429b844f069e)))) (q (q (q (w 0x212430089a71112 0x1fa4156819d18ea 0x214436088f50cc6 0x210434e82ad1922) (w 0x294c38643f98fd2 0x3246529873a98eb 0x325621786070c59 0x198c4d38c731091)) (q (w 0x337e205850e99bb 0x1ff2670c4690b0d 0x1c4c5124ce399b6 0x123407a891a99cb) (w 0x1a8431986690916 0x15d422a84510c3e 0x339e3d188150bb6 0x15dc27f86c31949))) (q (q (w 0x21440d7856b0d3a 0x13fc1724ce98f46 0x33b629882e499d7 0x18a43008a891091) (w 0x33a2677c5d10bce 0x339a674c3f90a92 0x3372673c5090a92 0x3376673882b0a92)) (q (w 0x21744c983131945 0x140c62888150bb6 0x337434086830a16 0x20da4c9c6630ba2) (w 0x264c2a0856d19de 0x33a43318cdd0d02 0x32321fcc7e907f2 0x1afc34a832d17c6)))))) (q (q (q (q (q (w 0x1a561fc88550fd2 0x8844c9c34f1705 0x215432c8beb106e 0x1fa415687a307f2) (w 0x32360d087a297c7 0x1af41a78cdd86e6 0x21542f385eb0cb2 0xab45f1853707f2)) (q (w 0x11dc3664ce78fd2 0x1cc038870d1806 0xd545fd8a970252 0x176c2f385eb0342) (w 0x33a632c834f102a 0x20dc677c6570441 0x2cca674c34f19d2 0x1ff4678c525023a))) (q (q (w 0x1fa4674836f13b6 0x17c41fc88550f46 0x1a544288ce71056 0x20da673c7e9055a) (w 0x1e8c32c8beb0442 0x33ce1a783f910aa 0x24ac344866519bd 0x20542ed8ce90672)) (q (w 0x18ac21883f910aa 0x1e8c6798ce70c5e 0x1a5442887e90ba2 0x2f8c4154cdf9082) (w 0xdbc19b87fd19e2 0x210434a885119be 0x326a34ac7e9055a 0x21542f385eb069e)))) (q (q (q (w 0x1a545f1c53707f2 0x199426e86808d2b 0xab434a8cdc99bf 0x13fc60c46958fd2) (w 0x6bc2bb837519bb 0x1a543d185e50bd6 0x33a60d18ac099cf 0x15dc2bd85031449)) (q (w 0x17ac2528c9899e3 0x215420183ff0bce 0xd3c34a856b07f2 0x68c675857687f3) (w 0x20ac1fc88371933 0x1e8c673885119d2 0x4ac36a43f98d2a 0x330434a4ce7824a))) (q (q (w 0x33045f183f90f46 0x1a0a1fcc6950f46 0x22aa34ac6670666 0xab41fc4be388a2) (w 0x31e442443f98fd2 0xfe4316860119e7 0x21241cf8cba99eb 0x11d44d38cbb8952)) (q (w 0x1d0a67bc3f90cd2 0x33ca3a1c8150bb6 0x1d0c679c40d13f6 0xfe40d58cf519b2) (w 0x21223a1c7a319ee 0xcd46714cf998d6 0x33ec67988aa99f7 0x1d0c1ba8cf519b2))))) (q (q (q (q (w 0xfe440a85db19ee 0x1d0e1a983571082 0x33ce2e485cb18ed 0x322a3a1c3f90e86) (w 0x1d0c42a8cf78d7e 0x180465d47439082 0x33f61fc86a710c6 0x324c67fcbeb1055)) (q (w 0x1d0c67e88550d7e 0x1d0e3d188410bca 0x33fc649c5231949 0x1d0e3a18850994b) (w 0x180467ecc371091 0x34061ac885499ff 0x340e1a7865f0442 0x2cb2679ccf307f1))) (q (q (w 0x341e1b78d05865a 0x20dc68185e50bd6 0x1d0e42888410e86 0x18c40958c410b65) (w 0x342630089a71132 0x176c2f3835319f2 0x33cc3d183f90412 0x32ea67cccf710aa)) (q (w 0x176c54388631a12 0x1e8c1fc8cf30412 0x215435f8ca49977 0xaa414f8cf91976) (w 0xc12652c8510f46 0x33dc6804cbb8612 0x179c67f86a699f3 0x1afc1e84cff87f2)))) (q (q (q (w 0x212432d8cfe87a3 0x215467c86a70c02 0x94c4554cf987a2 0x329467c883699ff) (w 0x1d0e42888410e86 0x12c23b802301fd 0x12ac0a48337194b 0x4a41ba8cf9895e)) (q (w 0x2fac40a81a117f6 0x1b32680c7a30e86 0x52402584770046 0x4a438684af0956) (w 0x20542ed8bfb152e 0xa7c15487430f46 0xdc2680cd0106d2 0x6845fd812919f2))) (q (q (w 0x1d0c40a8d0117d6 0x198c4d34cf98f46 0x179c4d38cfc9a03 0x88442a866307f2) (w 0x20dc420865f069e 0x287a110c74319f2 0x342618482c10ea2 0xdc419683370ffa)) (q (w 0x1d0c1fc87a30342 0x88467c88370cbe 0x1d0e2eb8a1a8443 0x212250dc2a906dd) (w 0x179c2e485cb16c2 0x31e41fc4b618bd2 0x31e4643884898f3 0x1d0c1fc4c798f46)))))))) (q (q (q (q (q (q (q (w 0x18b412a86288e87 0x31040f88707144a 0x16cc2d8827900a6 0x180431886690cd6) (w 0x197c3a18849134e 0x20542ed8c79106e 0x88467983f90412 0x33e61c488ce99e7)) (q (w 0x1b341cf80f507ae 0x1cec25481250256 0x1404237885f09b2 0x15ac40a85db090e) (w 0x2e3441b87a30442 0x11442278577180a 0xfe422c8787012e 0x8843d181af0af6))) (q (q (w 0xaa460c83749a17 0x1c7a60cc5e50bd6 0x131c4c28ab5168a 0x22ac51d882b08f2) (w 0x342c1aa83511832 0x15ec60284ff08a2 0x215432c81af0aee 0x17a42ed85eb19e6)) (q (w 0x21443d18221102a 0x342e36e870c99e7 0x6bc2bb8cdd06e1 0x1e8c11085e50bd6) (w 0xfe266eccf310a2 0x1e8c66e8ce9171a 0x6bc18d42218442 0x287e1968a1e8637)))) (q (q (q (w 0x21ba5c6c0f719c5 0x21be2f385eb0d7e 0x21044378c7910a9 0x31e6110853710a2) (w 0xda4287840b0c59 0x18a2287c8150bb6 0xaa45f4840b082a 0xd5c1a9850f06ea)) (q (w 0x154440a85db0d3e 0x3352287c2210a96 0x1054207862f06d6 0xa7c388454b8816) (w 0x181c64a8aa50552 0x14443a4874d0e2a 0x139440a85db0a96 0x336c3fe8b8d0442))) (q (q (w 0x152e42088510f46 0x181c67a84091155 0x33ec1b5832f0c12 0x18ec31982d70d46) (w 0x1ff42a5848d0926 0x139440a85db19b6 0x21546818b8d0442 0x21043d1885107a2)) (q (w 0x1d3632f8d088a97 0x17ac6818d0506e1 0x20dc2a588510bca 0x1c7a2a5c84118f2) (w 0x32e432f8c49170e 0x152c41584c508f2 0x88429b8c79106e 0x1d322a5c84110a2))))) (q (q (q (q (w 0x150c41b83f90692 0x2194388474d8442 0x18b455e832d053e 0x15b42838c6f1832) (w 0x88440a85db09fe 0x1a7436187a3035e 0xb447d4b8d8ad6 0x1234249893308aa)) (q (w 0x15143008b8d0afa 0x1d0c42488150bb6 0x8842a188370cbe 0x3dc0a4814f008e) (w 0x1e8c0d7874d0ffa 0x2e3614f88aa8e87 0xdcc2a38335065e 0x1af4272834f06e2))) (q (q (w 0x1ff442a865f01ee 0x150c3a68743106e 0x20542ed85e70bd6 0x6bc60982210a6e) (w 0x17942d247438f46 0x1d0c428474d8bd2 0x150c11047438a96 0x20da637c54b1833)) (q (w 0x1d0c4158c6f193a 0x8842a1883698df 0x1b0c298869298f3 0x276c1b8834f0d7a) (w 0x14dc2f285e70bd6 0x6bc2b5865f0442 0x31bc3fe8c790f46 0x21442a587431056)))) (q (q (q (w 0x3dc46788368a97 0x1ff45b0882b0712 0x21244888c730b3e 0x152c3a1c5c90b96) (w 0xfe43d185e90bca 0x2446234858a8a97 0xfe45b0c0eb0eb1 0x20dc64689710ffa)) (q (w 0x102c3174c6f8f46 0x31e61a7837098e7 0x17bc340840b0c51 0x152c2878922992b) (w 0x143c64d88548a1f 0xa7c629834f01ee 0x17ac19b837506e2 0x14dc40a85db0bce))) (q (q (w 0x152c3d188370442 0x2122287cc8d18de 0xd6417f8ba103f6 0xc24160865f06c6) (w 0x152c1fc824b048e 0xdc2629c50f0d3a 0xc241608751143e 0xd3c32b8c8d07f2)) (q (w 0x314c42a850f19de 0x2e8467e4a1f9082 0xd6c64a88aa98a7 0x20542ed869f06ba) (w 0x153c2ab854b0cc6 0x179c32f8c530442 0x198c194854b07f2 0x287c3fe850f0a96)))))) (q (q (q (q (q (w 0xd3c19b8ba48d3f 0x1ff434f885519de 0x1e8c420850f143e 0x1524110450f8a96) (w 0x3064287469f8a1e 0x306636286b2943f 0x215450f88370cae 0x14dc2f385eb0d3e)) (q (w 0x143c2b5867b0442 0xd4c38842218a96 0x1d0c110450f86ae 0xfe43d185e90bca) (w 0xfe64e2886a8443 0x197c09c83630609 0x336c428454b906e 0x91c185854b141a))) (q (q (w 0x91e34e82210496 0x8822a5c46f1279 0x16c38f469f821e 0x1d0e110816513a2) (w 0x1d323d1c1010441 0x341a3a6c03b007a 0xc343f482ad06b2 0x210411085e50bd6)) (q (w 0x135c110493d90a2 0x1e8e3d1871e943f 0x88450f89d102c2 0x314c50f8bdc98a7) (w 0xd40b34bdd8442 0x148c26981150946 0x2f744f08c7f1056 0x21044288221127a)))) (q (q (q (w 0x1e1c15888f482cf 0x59c110819d0372 0x24f650681679082 0x6d448386c10b11) (w 0x88449e8837099a 0x248c27f867b0d3a 0x210412387fd066e 0x26fc3d1416782ce)) (q (w 0x88417e89d102c2 0xf1c1e185a6848f 0x31fc508882a8787 0xf1e160822113c2) (w 0x7ac03582ad0421 0x8840b183030fd2 0x1a7c1858cab0cb2 0x1a7c3ac82210582))) (q (q (w 0x59c42a8841143e 0x1e8e0c783708d3f 0x1a6a49eca1f1081 0x179419689bf8a56) (w 0x2644ce816493a3 0x27445e287e9061a 0x14dc415885f0242 0x1afc67b886f1926)) (q (w 0x634601486f8442 0x17ac1b78375069e 0x12724cec46f0bce 0x4440bf817301ce) (w 0x67441586bd0afe 0xdd44ce834f1916 0x179c2f582ad06de 0xcdc11084030496))))) (q (q (q (q (w 0x1e1c0d283708aff 0x31fc1238c3f069e 0xc3419b81b511d2 0xd342bf87e90442) (w 0x90432c886f10a2 0x215442087fd0496 0x90649e869f02ce 0x4e462481b50e85)) (q (w 0x157c11084cd0616 0x92e19b8bc4848f 0x6740dc89bb0f0d 0x4e4624830d0e86) (w 0x1ff412587e90abe 0xd3c11084cd048e 0x20dc1e8885119de 0x21040b388550482))) (q (q (w 0x59a120c5d102cf 0x9043f48c770b96 0x23da0b3c1670b92 0x59c42a8241855a) (w 0x2c340b342478fd2 0xb041e38b5b1092 0x884123830f10aa 0xf1e31885b2848f)) (q (w 0x22aa1e8c601134e 0x29a4602857f8862 0x2c6435388d3066a 0xd6461388f70352) (w 0x150440a85db150e 0x91c3fe816710aa 0x17ac1a78566848f 0x196420183ff0bce)))) (q (q (q (w 0x59c2b58247094a 0x100e0d4892687ff 0x159e1ff81670fd2 0x31fc32987951429) (w 0x17a43e785eb1426 0x88418682470cb2 0x20aa123c5670582 0x276c19788ab1476)) (q (w 0x30142288253053e 0x6a458c837306e2 0xffc2a188150bb6 0x91e0b382470ffa) (w 0x21421ffc1a902cd 0xffc1b84567918a 0xc2c182834f0bb7 0x20dc32f82210272))) (q (q (w 0xab45e045e9848e 0x58a3a1c1670d3f 0x1c7c075808d099e 0xae416481f905ae) (w 0x1fa4186830105fa 0x197c11081390e86 0x17a43fe8247106e 0x2daa2edc5db069e)) (q (w 0x43c2b345e9899e 0x20ac1ff85770a12 0x59c1108c9d0616 0x6c462c878687ff) (w 0x159e0b38221033a 0x1ff412383ff106d 0x17ac2368a4a87ff 0x133c55a47438bca))))))) (q (q (q (q (q (q (w 0x40438f87430442 0x20ac11080eb0e9a 0x17ac2b38c088e87 0xcb412388370bca) (w 0x59c2ed833710a2 0x91c41b874307fe 0x276c19b8851065a 0x88409c83ff0bb6)) (q (w 0x24921ffc247106e 0x7e43a882230572 0x8840408215061a 0x3ac08681010e3e) (w 0x114c45542158442 0x96c31744538f72 0xd3c2a48ca88acf 0xffc29b85e70bd6))) (q (q (w 0x91c41b865f02ce 0xffc201816687ff 0x43c2f441678fd2 0x91c41b8221061e) (w 0x8542f443ff82ce 0x91c41b8221061a 0x4e41ff87fd02ce 0x59e1108247106e)) (q (w 0x12aa10ac0f90d99 0x4ac0a542218a86 0x14c108424780e2 0x10e4217862c87ff) (w 0x1dc42348b108bb7 0x17960ce879d034a 0x316a2f3c1ab1375 0x11bc42f84a900a2)))) (q (q (q (w 0x6844b845eb80d2 0x1d0e35f8a208e3f 0x9e418982570e21 0xdd410882130da6) (w 0x50c0a2812b06e6 0x51c65e81d4828b 0x122a0a3c211041a 0x18ac206878d0d8e)) (q (w 0x1be40a385af1112 0x176c1d186d30daa 0x11bc0a2885f095a 0xab451880ef01ea) (w 0x1d361d184ac828b 0xdba3c3cce70daa 0xc5615f8319062a 0x178c11b870f0c79))) (q (q (w 0x1ca41c58ae28e1f 0x12a421b8ade8f1b 0x1d2c28847cf8aa2 0xfa428847198e32) (w 0x1fa65fa84a88e97 0x1b54256807107fd 0x178438743ff99ce 0x1ff633286848e1f)) (q (w 0x140439d48158a0a 0x12a46028577085a 0xafa415c46f0af6 0x9cc0f948378632) (w 0x2462420c20f0426 0x15bc29f814919ce 0x83a424c46f091a 0x1c4256885180a6))))) (q (q (q (q (w 0x198435048558256 0x199c341486f8d32 0x4941bc86c691ef 0x1d1c22d8628924b) (w 0xe2c2ee85df0e46 0x1cc03a856f1236 0x12b40a58149086a 0x13941bc840f0252)) (q (w 0x2fac237848d091e 0x122c204857c927b 0x2c1442a499d9232 0xffe37d83ff0daa) (w 0x1bdc00581d510a9 0x652005c2310e1e 0x2ac1a88371062e 0x18f2055c2971552))) (q (q (w 0xc5418985ad0e82 0x2ac1ba8373028e 0x1b8c3698bc30df2 0x2fec529807100ea) (w 0x2c1f8850d0342 0x3bc0c983ff095a 0x155423782cd01ea 0x2fac256843509ba)) (q (w 0x2e237893d0252 0x7bc31e8a790e7d 0x51c18a83130b5a 0x2e7c055837506e6) (w 0x68452986e300ea 0x1ca4245838b07ce 0x2f0c36986f907fe 0x3d423784ad00e2)))) (q (q (q (w 0x2fec166819301de 0x10d449e800b0aaa 0x2fac2378129095a 0x83c58282108017) (w 0x51e01386c68157 0x52c21a80271235 0x9c0a74231895a 0x1234424856f062b)) (q (w 0x8c218bc46f091e 0x123c207885f09ca 0x4a4371c46f091a 0x1d063f387db0e7f) (w 0xac431748498016 0x1b6c204841100f2 0x2fec02586cb028e 0x212407780f50fb6))) (q (q (w 0x2c2378129095a 0x1b540258bfa8db7 0x10d43f387db07e2 0x1fb242ac4dd095a) (w 0x1fac1a488a505f6 0x122c27f88550a1a 0x3bc07a87e30db6 0x11bc094885f1092)) (q (w 0x26741f846db8016 0x53402586d510ab 0x1f6c36d81af0a72 0x212407780f50fce) (w 0x217c23784ad086a 0x2bd2005c00b0252 0x144236dc5dd0bc6 0x249411843ef87de)))))) (q (q (q (q (q (w 0x8c61bc82470ff6 0x178c2f082bd0c79 0x21260a586e3028e 0xde412381250d8d) (w 0x139412382311092 0x1234247840f06f2 0x8c65f5800b08de 0xe9a15fc6d3057d)) (q (w 0x10d45fd8071028a 0xffc39a8129095a 0x3dc23780ef0fde 0x516118800b17d6) (w 0x1cc53e818f0295 0x5165f5814501ea 0x1d02118c1af0af9 0x2c0a287d901ee))) (q (q (w 0x1e9435f8b728017 0xffe3c9879d0f4e 0x84a3a0c0830ec5 0x9c0168849855a) (w 0x1a409686c6924b 0x156c5ec493d80a2 0x217c492893c933b 0x1234247840f0952)) (q (w 0xc2c462493d88de 0xc2c46c49d1821e 0x23de19888f693b7 0x28c249ec00b1279) (w 0xc2c17349e1855a 0x284e0878a11865a 0x28561d081ed1155 0x103c03489251235)))) (q (q (q (w 0x10b458c4a1f8a02 0x1fec4e8884e9463 0x8142e14a4b8f42 0x1984550830095c7) (w 0xa41094aa18c7e 0xc2c3d24b058046 0x2dae16089da9623 0x17ac5b9c2ad1609)) (q (w 0x178c2f0863c8bd7 0x24f400585ea9783 0x10b421b86288bd7 0x302626b816097bb) (w 0xb6a14cc2990e19 0xfc261fc1cf066a 0x1a9c35284370cd2 0x19a421b871898a7))) (q (q (w 0x1692637c6a50d4e 0x10dc39b4c778bee 0x18d44b186a1106e 0x1c044204837950a) (w 0x2856107870d142a 0x314c216818d0af5 0x19ac18986a498ff 0x141c63f89188cd7)) (q (w 0x10246294c7f950a 0xd541b74c53831a 0x1a40e886c69917 0x84a646c051081e) (w 0x1c3455487b91872 0x14403486cd0da6 0xfa42718c309927 0xd941b58a150dca))))) (q (q (q (q (w 0x84c1398aa90556 0xaec6498027041e 0x30fc64682d905b6 0x1b96028840f00d2) (w 0x1234247840f0d8d 0x30e40d2836c942b 0x2aa4386821106aa 0x7bc03486d30d9a)) (q (w 0xf9c1f7436d80d2 0x30c632c830687df 0xa94646c29b0e19 0x327620a85f29937) (w 0x32a628685050e75 0xdb214cc2a30531 0xaec1678aa904ba 0x331a12ec0690da6))) (q (q (w 0x83a151c335065e 0x1c3414c82731872 0x334a107c0690d9a 0xd5438642998666) (w 0xf843a5436d86a2 0x18f416783748e97 0x83461c85ad034a 0xc72655c0690426)) (q (w 0x2aa41b6832f0576 0x13842718cab0542 0x138603486d30d9a 0xcd41978aa9198d) (w 0x105c20a825d05aa 0xfbc36984e10a22 0x105e034874b1786 0x73c169836d1789)))) (q (q (q (w 0x11bc1f7841709c3 0x3e4004874f0d9a 0xfbe03480d100a2 0xfc421684371779) (w 0xcdc40a850d14ae 0x14400483ef0cf6 0x1b3427043ef80d2 0x324a20bc06901a2)) (q (w 0x97416a8335065e 0x10442098bc3082e 0x3e436383e107ce 0x122c028806901a2) (w 0x66212ec46f07de 0x8321f3c27904f6 0x7be03481ef041e 0x217c237825d0951))) (q (q (w 0x9762f5893d0016 0x10241f7c4110c5d 0x13862088688882f 0xcbc1b381bf0e79) (w 0xb5c2bd87210e4a 0x216421684370716 0x1b9450f8003057a 0x140442f846f0952)) (q (w 0x14464f084890a0e 0x3e436681a91055 0x12a4028806901a2 0x1c9642f86e588de) (w 0x2f045e182d11955 0x1a439285e307d6 0x34423784a900a2 0x123c15680f910be)))))))))) (w 0x288c46f0a22 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089819494550180372486),(5,756661917842055193),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,66498889919009148279898245),(45,999917878961578119),(52,548888),(68,8560068465856640852101),(83,108313439240333),(85,88255421988844984502124548),(91,1044953873960206407),(127,25389877416323669033009156),(162,6198574430962116272153),(163,2804215883863232159750),(170,2515281262251981731508037960171586),(179,235),(182,1777731),(183,1126021967399051411),(187,7674638250120938897544),(193,8117549280517546090629),(201,5839020054),(221,15503909033),(222,27112816739),(223,26106183779),(224,16913375373),(225,5704802357),(233,1315075283132653572),(234,1315079681447600132),(244,810742502202318980),(247,144297005627654915935194551739055584886788),(248,1324083581899038726),(249,1324114368627269638),(251,8634116660276118233255),(254,8560329705974398263431),(259,1035923583082487942),(261,47834259308569),(263,144297004714924200850162245816481092780036),(266,119989023840511190087385094),(269,972894631460651144),(271,2251609940426824538008949281472556),(272,53332153090070),(280,53332488618009),(282,127008022667411),(284,37480611392548597437677612),(288,8523620393),(291,391835709247488007),(293,68723637919785),(302,50778721778979004037636137),(318,57179973738535),(332,68723436593188),(337,144297005627674728114200627095939577954308),(351,19949416080169151068422148),(357,9335160511064610136211),(370,14765711573),(381,8523538457),(382,104465954029718),(386,1107989974287294614),(394,310765968152494085),(395,262472608284899506942170570772),(397,563003283896442905),(403,1108009767241474203),(404,68727664451629),(415,1053946228801650850),(417,1139539361270186146),(431,1148546560659128482),(438,217710416355372),(443,80273342496835),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(453,178125984538628),(466,1468220762757849094),(467,1468229558850871302),(469,14295441555),(475,8191327264457945718919),(478,1035945575865442438),(481,129755728085129),(483,554003234286264358),(486,8301863579623441465480),(488,572014334193680422),(497,7969952820925654245509),(499,423364206113587226),(502,1787985130246430726),(503,468418346879590448),(504,15053020595190753755202),(506,923326993851793540),(508,4685968447862754295870),(509,932334193106534532),(511,5608377720136916172824),(512,986377388634980484),(513,6510067753),(514,119860593524899),(523,57179772592176),(529,53332152991769),(537,436900846203305999),(553,2150175605558518084890695901216785),(577,67623522172948),(578,981902380739747986),(595,2251609936497372893390938420232236),(605,999917878962077846),(608,123709488226454),(624,563000536124137532),(626,52232909922324),(647,1819524075560099884),(648,20605143545453756613344074674873901080),(677,563017029469773901),(691,468418345805676589),(703,2251609936497483573855380341899308),(705,8523538454),(713,1013430876867518624),(718,7969822195093433688214),(733,968378385436033174),(738,1071984270166769830),(749,57180980633648),(754,53199119321115103785656344),(755,4160954385),(756,7932928706945544798356),(757,50778721769967956357709865),(761,1639378441399271468),(764,1017926228882333860),(766,138554371571884),(773,314470321470415540720478142508),(775,906210193905181372407999758382),(780,139654017630414),(781,131407076245678),(782,139654017433774),(821,69825297096763),(822,8301863588420205617300),(828,1144052860663316666),(842,68726724976693),(847,6510051369),(860,1153061708313116862),(861,13825794191),(867,2804215883863232135172),(868,1751936540138848260),(869,1769950938648330244),(870,1787965337157812228),(871,127556503052325),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(877,8389484597),(878,3252489),(879,3350793),(880,3318029),(881,32039744336098752479805460),(882,2150175606767665305959457129422869),(886,55617266225363472496631890),(887,3318043),(888,3350811),(890,3252517),(891,3285285),(893,3350821),(894,810740302977540228),(896,3252519),(897,3285287),(898,1328598175166021636),(899,3350823),(900,1769972931565568044),(901,1787960941393371154),(902,1783483730447679532),(903,1801498680323637266),(904,1819512527466643500),(905,1842030525603495980),(906,14352044320389790793794),(907,14499618272979467206722),(908,307041169819187842248950251586),(909,468430992672219143),(910,3350845),(911,5838675988),(913,3252549),(915,3318085),(917,3187015),(919,3252551),(920,3285319),(921,3318087),(923,14942340130748496445506),(924,972895731307823239),(925,14610298737421724516418),(927,3911101603527679746068),(928,9297848144166145523836),(929,9408979023552627589310),(933,1567320846489067599),(934,463918595878076423),(936,968375086901174407),(937,80273342496875),(938,756685010740740136),(940,12148088980),(941,37480722203628425615786028),(943,954843394345042004),(945,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,1035908187637710950),(949,684627416702812184),(950,1008886589873487968),(951,810728206269186100),(953,1013422626436186257),(954,8634116662475946819734),(958,8560329682881567031432),(963,1012666085185398941849200246788),(966,8275532635339373413657462557917188),(970,99517144965267),(971,54429382639636),(977,52230963560471),(980,761196308224704647),(982,7969961822626411495577),(984,1013402835629580436),(985,8338811117012024787004),(987,7969952796733042827324),(988,385041),(990,1053966022292480135),(992,1040449725516685462),(994,77380661434351023514378446),(996,83019638169685),(997,1139534415213011092),(999,572025877991931983),(1000,1013428677710069908),(1002,8388976672),(1006,2150098844208105591415719610859524),(1012,98531217857769513719308294),(1016,2150098844208105591415721020260358),(1022,68725651497020),(1026,887298197302730884),(1028,1044962122311188646),(1030,1044962122311188649),(1032,9408893443614701092999),(1033,981901280825409620),(1034,68725584339004),(1035,9445872513899875238061),(1036,77077654905419305472770198),(1038,7859069664260307075112),(1040,14942340133497879494722),(1045,980480551227332701892322541600),(1051,2576098779594782961553203148513298),(1056,88859885123832280323784710),(1060,57177356402696),(1064,3837242545447534395399),(1066,8275485590897981956027835883208736),(1068,463924093772251215),(1069,846777897163497605),(1070,69827377741886),(1071,51682885672982),(1072,68725181653069),(1073,69825297276990),(1074,382838957635182617),(1075,9408812373322977894598),(1076,1071984270166614182),(1077,69827176489022),(1078,103366241099924),(1079,76473265944723366846775390),(1080,1153061708313116883),(1081,8117549265121833009292),(1082,51682885394454),(1083,1153061709319864540),(1084,50583374045204),(1085,9408839395470833500310),(1086,972894631594459269),(1087,118211795656837),(1088,70124745022643199228035236),(1089,1153061709319733436),(1090,9408979012007419617453),(1091,119307280056404),(1092,60480052396080),(1093,119307280056406),(1094,7932847631706153353351),(1095,129757540286633),(1096,633902377769191260138602070178),(1097,9076843046387410722982),(1098,8338612924540942352408),(1099,123706870472837),(1100,572017632124526614),(1101,1013428677710069965),(1102,1144033612632408160),(1103,1153061709319864508),(1104,77078319285472674971369662),(1105,1148541614467235975),(1106,1148557008301686972),(1107,626473224678572532830096982048),(1108,9371635122109512581172),(1109,262470492037476332793191841836),(1110,9076770979995400183955),(1111,968383332164452484),(1112,6936804533563641110676),(1113,1013430876867567764),(1114,1148522370933604502),(1115,1153060609606820021),(1116,12818186272),(1117,84122639433780),(1118,1139529467276443796),(1119,101715093651496),(1120,1044953874564694152),(1121,101715094102056),(1122,139100570427540),(1123,855785096015585430),(1124,990909029164671124),(1125,9076770979995400429718),(1126,1044936279962443912),(1127,47834460618772),(1128,8302007694811517321352),(1129,69825498669118),(1130,116010826121366),(1131,9335052421375286984858),(1132,1148519071995969686),(1133,382843355748802580),(1134,968375086901149846),(1135,65289927250955563173068932),(1136,1143998428126150782),(1137,118761551708308),(1138,7969714099905612644497),(1139,1044959372391325892),(1140,7969822195093433688197),(1141,127558517170340),(1142,4026867744),(1143,53332153090118),(1144,6510329948),(1145,743151116342337574),(1146,8523218976),(1147,8389492795),(1148,9445881522749001547998),(1149,262468981064678267941168398340),(1150,170161456337568176345753891790966115942406),(1151,8707908162155446968402),(1152,9298212983020935807172),(1153,9335106447525834768546),(1154,69823657410009289765077124),(1155,14966317181),(1156,101167217803412),(1157,572010484829143110),(1158,69825498578969),(1159,1139538264241840324),(1160,9445746397716004733073),(1161,139654017376430),(1162,9408947487359716966578),(1163,1126026915603955899),(1164,123314344747336099095494722),(1165,32039854985043497856811012),(1166,631420149206582900915682164886),(1167,69827377856604),(1168,5132058759699407531524040141357188),(1169,69827377725500),(1170,57179235491845),(1171,4161085472),(1172,1148555905367113890),(1173,8389607469),(1174,53332622385169),(1175,515045322516465976012119801990),(1176,114905475416096),(1177,414377898519330836),(1178,69825498677280),(1179,184665178586136593),(1180,68727664771125),(1181,83015275585556),(1183,1035926878865449012),(1184,81919790981188),(1185,103366442524836),(1186,77380587498746592842129556),(1187,12349513901),(1188,67623992074260),(1189,563000536660877337),(1190,54407860551667615931891737),(1191,9408965512754617892927),(1192,563009333223923732),(1193,68725651431484),(1194,563000536661000252),(1195,828761849185280148),(1196,382835108740366361),(1197,8117414157133011886213),(1198,1139548159443697837),(1199,1139538264241578148),(1200,108307600261140),(1201,69825297104947),(1202,74356280566222827522080855),(1203,140754468642997),(1204,122602056810528),(1205,1842030525804879918),(1206,53327991848968),(1207,9445881522749001547966),(1208,47830903496724),(1209,972894631594459229),(1210,8523317280),(1211,139652338819167),(1212,1044959372659425413),(1213,238708374114467845),(1214,53332153073696),(1215,563000534983155732),(1216,4685909891720273322016),(1217,123709823819986),(1218,1126035161941188755),(1219,999917878962200729),(1220,53199193175658590463164552),(1221,1135011022027194523),(1222,7969754636150751019156),(1223,32988100558865),(1224,828761849185075333),(1225,12818186265),(1226,127558517104804),(1227,1139510223473770644),(1228,1677901832),(1229,972895731307806868),(1230,77077323039681759478480920),(1231,8523825239),(1232,117658684162199),(1233,495453140528291910),(1234,4058752127208035762198),(1235,69827176489054),(1236,117657945956485),(1237,9408915964908889538722),(1238,74357239914028594649227462),(1239,1040455223679320279),(1240,8634058124478226407589),(1241,118761685827731),(1242,1107994922089595015),(1243,69521019982594984262156422),(1244,130857454854319),(1245,4161011729),(1246,70125667260755597067354244),(1247,1153060608667295932),(1248,65288783476258500376731781),(1249,423386198426673174),(1250,554003234286264390),(1251,9445872500154570481824),(1252,118209849352345),(1253,609136019573626444637395026073),(1254,972878685320454277),(1255,1144052858179518559),(1256,16980025497),(1257,116004315774998),(1258,9076811516241478590614),(1259,9076843046387409870919),(1260,124257968619629),(1261,9408654726992101580950),(1262,1035944471051493460),(1263,9076843046387410083975),(1264,7181500457),(1265,1022420481855627428),(1266,1148545463831830663),(1267,1022418282630906004),(1268,9408852906269715513494),(1269,1017921279804940452),(1270,1040432680938946695),(1271,9372053976120003051668),(1272,1108016912322150575),(1273,1107986675551035542),(1274,1040435979876737174),(1275,8560329700476370092167),(1276,9408852906269715611798),(1277,572016533284118576),(1278,9408965512753543241791),(1279,1107986675349635135),(1280,77077654905420954740211862),(1281,8117414159882596286597),(1282,1139531664621265005),(1283,684626311486185496),(1284,9335065929974743187604),(1285,130306154496048),(1286,8523849815),(1287,138004548583588),(1288,815249399357800509),(1289,99517748944957),(1290,25692699230087530059710468),(1291,756688860172288040),(1292,810732055700734004),(1293,4161241133),(1294,468396903651024913),(1296,9445881522749001416894),(1297,752191854459879465),(1298,15053020599039849799746),(1299,7822234720708013883476),(1300,1010197459510404199903207759938),(1301,9261373529272213880982),(1302,53332488708128),(1303,9445881521099733065823),(1304,53332153065543),(1305,9408979023553500029150),(1306,69825968529475),(1307,572010485097603104),(1308,47833453633555),(1309,53332421550112),(1310,46731391868947),(1311,617050326775963684),(1312,1153060607593251003),(1313,1148536666665402575),(1314,1139529467276443853),(1315,1144034165945630846),(1316,936845490254913669),(1317,68176901996568),(1318,130299510718544),(1319,572014334193713222),(1320,53332488593440),(1321,14647097636780345917465),(1322,563003285440167968),(1323,16912310332),(1324,123315045840711638001000514),(1325,8389484636),(1326,120960709206164),(1327,120960709206197),(1328,68725651243067),(1329,9408965508355497582782),(1330,69827176046639),(1331,6174711875),(1332,69825296998447),(1333,103366241058964),(1334,127008492937429),(1335,1108007568553975958),(1336,32038858743756181790359570),(1337,468430990793400358),(1338,1135025313731870844),(1339,1148557008368713906),(1340,68725651120160),(1341,8389361723),(1342,382828510462550021),(1343,3837386691975785865248),(1344,168797668150216573936684183442075429158916),(1345,1324083581899038729),(1346,8523702366),(1347,8523595835),(1348,15973802199),(1349,12819341344),(1350,9445872513898734149664),(1351,1153060609606778989),(1352,572024229395554336),(1353,69827377455136),(1354,108312969494662),(1355,8389091360),(1356,8560257638483614703761),(1357,127008023158934),(1358,990909030104334517),(1359,990910129817288885),(1360,9261094285200233324638),(1361,3221610528),(1362,69826370846779),(1363,70730204196258027511496836),(1364,1819512527466668073),(1365,954847243642388564),(1366,139102516584612),(1367,981902380337037398),(1368,9408947493957323702462),(1369,118761551470739),(1370,118761685926023),(1371,8560329700476840444040),(1372,1144052852139499615),(1373,423386199231766547),(1374,122408425186410819356295234),(1375,121502545199136),(1376,563003286044188704),(1377,103366442524835),(1378,609136625549340423124380074134),(1379,123314344747335549675126816),(1380,66498779337645340180627590),(1381,8560118005452407775367),(1382,68726725247067),(1383,68722698330144),(1384,70125962651884296510505096),(1385,1044953874766020741),(1386,8301863588420205617302),(1387,77380661420849021262217422),(1388,1144052860663341242),(1389,122060287959175),(1390,9408839397120100843670),(1391,69827377872990),(1392,139654017458350),(1393,9076843046387410583687),(1394,9335065929974743187652),(1395,1468220762757849127),(1396,468430992672694351),(1397,32988368936977),(1398,53331683303456),(1399,9076653869361316356265),(1400,130304812490844),(1401,1148538315999994054),(1402,68727664902197),(1403,101166210342935),(1404,19949194593122984313012228),(1405,7969822201690503454853),(1406,77380661434355422365843618),(1407,9335065929974743072916),(1408,74356907728499735010640007),(1409,9076798002144061571225),(1410,468400752277233669),(1411,486445940870610961),(1412,7785255666367503343748),(1413,69825901346878),(1414,8523669601),(1415,1044943978355556433),(1416,1135008823070654488),(1417,135805256892580),(1418,53332488675408),(1419,76171071275208273185276037),(1420,6510272592),(1421,959367887847833733),(1422,9076770979996407218326),(1423,815243901531111464),(1424,120960776315028),(1425,7859128219301800099880),(1426,131407076384942),(1427,74357424264358696855126184),(1428,69825297277007),(1429,9445746396616225054880),(1430,1139548160517742780),(1431,101167217918085),(1432,1144006670839177256),(1433,123709823819924),(1434,1035925232349929606),(1435,9076770979996205891737),(1436,1139534415213011140),(1437,563003285842878496),(1438,69827377872958),(1439,307042379040141845761037533250),(1440,1126035162276708530),(1441,139654017433777),(1442,990910679573217413),(1443,68725986992195),(1444,1148557009039925468),(1445,6510329873),(1446,120960776315013),(1447,846779546632364201),(1448,1148557009039925461),(1449,7969822190145161576583),(1450,1148545463832297679),(1451,140203303690447),(1452,1040435979876712614),(1453,1040432680939102358),(1454,66498963782546636447826053),(1455,8191327264454321750151),(1456,12148088853),(1457,47834460635158),(1458,972891882009985157),(1459,8523368657784919343254),(1460,8560239617486827618436),(1461,1148517421923115158),(1462,9408911461862038323398),(1463,1139548160517644476),(1464,1787953244006555652),(1465,57177356279813),(1466,129757943079076),(1467,9076770979996205965462),(1468,1153060607593390268),(1469,972894631594926228),(1470,53332622934041),(1471,34087612186641),(1472,1076417492459208774),(1473,4161142809),(1474,8302007727800557535380),(1475,9076798002144061571207),(1476,7859141737249454194841),(1477,9445746396616224137297),(1478,262470492037476332793191866412),(1479,81917643235378),(1480,139102651064525),(1481,1139529467276443801),(1482,69826371084375),(1483,8707908162161353261224),(1484,69826371051545),(1485,15101239444),(1486,8302034753247350726816),(1487,50033618206745),(1488,69827377815614),(1489,15101304899),(1490,4161241113),(1491,81919455436868),(1492,120960574726297),(1493,990910679572709523),(1494,8302007728900203028615),(1495,118761551200403),(1496,127558852575396),(1497,1139534415481462938),(1498,88859885128367218314510342),(1499,15503769769),(1500,972891882010124421),(1501,7969930297429825101957),(1502,60480119504937),(1503,68723033915428),(1504,7181320242),(1505,30830486412040401280090116),(1506,4161241129),(1507,8560329700476370673800),(1508,118761685950612),(1509,8228220748206714683528),(1510,65289927291495658212761735),(1511,9076798003793396162710),(1512,8523317273),(1513,53332488675353),(1514,8523218961),(1515,6510067729),(1516,981897982155882520),(1517,7969961814927749488775),(1518,59380607868999),(1519,8302007711854148894856),(1520,1053966022494265479),(1521,2150175605558518084890695901233196),(1522,633901773896631326170330546338),(1523,563017029805056045),(1524,2576128491667288936085707345477676),(1525,51682885672985),(1526,6789122479188201341073),(1527,1013431976379072665),(1528,563000534513369133),(1529,16040902799),(1530,1468229559052197894),(1531,1022438075987951764),(1532,1148541614467629209),(1533,5838675976),(1534,120960574963860),(1535,122609573044256),(1536,122601385639958),(1537,631424986976139899957829845014),(1538,53332622811168),(1539,7859069662060277170216),(1540,8301863583471933505684),(1541,184665178586120209),(1542,1135008822265348120),(1543,12876304794493026664514),(1544,950360688592978068),(1545,53332018831392),(1546,1139538264241643693),(1547,14430150804),(1548,77078319285480922248118494),(1549,1139548151658323985),(1550,1153061705090981983),(1551,572025879065796695),(1552,572025879535558743),(1553,1144037465621504206),(1554,117112082473108),(1555,8523620412),(1556,15503532103),(1557,262463237744553761983627837444),(1558,8523726942),(1559,6789163015433339715732),(1560,1148522370530853014),(1561,51682885648391),(1562,1071983716921057446),(1563,135255904018601),(1564,19948161548430509430849540),(1565,19948751844240868136501252),(1566,163426221028544491710826299398),(1567,29140078370836),(1568,32038674249289998237229062),(1569,1008926177124515936),(1570,262470492037476332790507159556),(1571,77077323039688356548247576),(1572,122060287959187),(1573,7969952822025636069509),(1574,1067474069577007252),(1575,1107985025880760470),(1576,572024230133956687),(1577,67793203913522074354191896891502108695),(1578,14647012045846229434372),(1579,103366241099940),(1580,7932820611758193541265),(1581,19949194593124084025966596),(1582,119687567288493311217205314),(1583,99517748945029),(1584,631424986976139924156146090146),(1585,68725987065941),(1586,990909029164458132),(1587,120960574496901),(1588,9076870067985174806697),(1589,15973802153),(1590,563003285440184340),(1591,21104009714348698306058638328865505342),(1592,129757876076757),(1593,486445940602413104),(1594,2150145887743171632728848044654617),(1595,1139534963693428900),(1596,12818284576),(1597,262474119257666047147430658054),(1598,7969822190145161552008),(1599,8275537584379779551982417139482647),(1600,572014334193565744),(1601,53332488167441),(1602,13745371881480),(1603,69825901289497),(1604,1044949476047913093),(1605,4026925103),(1606,14610298719827592052777),(1607,32039854985043497856811029),(1608,2150158272886700134584117446836249),(1610,563017031013433421),(1611,2535571103424878000936832075251758),(1612,968391024383344665),(1613,1783483730447704105),(1614,1639378441399410732),(1615,2150158270771006131757025436540948),(1616,589329282504707858800415850583),(1617,2535563670948496279326199804018734),(1618,215426957340347383141818867721),(1619,549493036447842323),(1620,119688268305299409180672066),(1622,8523317296),(1623,7969961814928219381896),(1624,534850247008244319655849689222),(1625,8523218969),(1626,69827377856572),(1627,1107983376008601623),(1629,1107989974085869718),(1631,97318457409577),(1632,53330475089945),(1633,68726725238869),(1634,11878776864),(1636,238717171012993045),(1637,69827377766453),(1638,572010485164728400),(1639,129757540286501),(1640,810742502202318997),(1642,382843355748802585),(1643,8523726907),(1644,572008835561693263),(1647,68726725271643),(1648,8302034753247350358161),(1650,262472608100405034161413668908),(1651,15089828501747556081668),(1652,563003286044188697),(1653,14430150749),(1654,16980304085),(1656,123315045764145496331927584),(1660,108307734503444),(1663,2150158270771006118243477641109550),(1664,69827377815646),(1669,1193512179262144556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608741,get4 s2608741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e436384090ae9 0x1444246848b01a2 0x11bc254805100d2 0x1446005825d10be) (w 0x2421684090f19 0x122c52d857501f2 0x1442888509091a 0x1a4237885f0952)) (q (w 0x9762f5825d0016 0x4bc256804b10a1 0x15341f880090a23 0x1c622f5c46f0aa6) (w 0x103c3ad862f0ada 0x123424784e5187e 0x1c9615685db13c2 0x3e42ed84171235))) (q (q (w 0x1054639473d8a9a 0x1cf4245874f8e32 0x1cf62ed846f0a9a 0x1694428c0370df9) (w 0x176c26e874e927b 0x28941f783f08e9f 0x18bc208875a87df 0x73c16983750ae2)) (q (w 0x27841f780090a22 0x11bc39282ad0bb6 0xb4c28843ef8a72 0x24642b7800906ea) (w 0x176c4f083ef0916 0x1cf42378725055a 0x11bc15689e10e4a 0xfbe12e800b00d2)))) (q (q (q (w 0x139420785530e31 0x14ac2c4456f891e 0x7240e382fe8e4b 0x31ce0358210943f) (w 0x246c21784391779 0xcdc16d8a5703a2 0x154c1f84c938cf6 0x13942868c929957)) (q (w 0x11bc034848d091e 0x177420885ea9927 0xb3c31a84890d0e 0x17aa343c06905a2) (w 0x295c2f5c50d00d2 0xb4416786870916 0xb3e649846f0cf6 0x2f2168c2d30d11))) (q (q (w 0x1dc256827b031e 0x83c42083a7041a 0xccc19d871103de 0x1b6436982d105aa) (w 0x1a436586ff0d92 0xf8420484110826 0x2439487350716 0x2f0407880f900d2)) (q (w 0x324c244846f059e 0x63e07c891a817b 0x6fc31e86671935 0x16dc1c587210e46) (w 0x12b4023804f0422 0x1a40c784350872 0x13842378bc101f2 0x2f428882d3102a))))) (q (q (q (q (w 0x324c23782cf0912 0x2f6005825d07de 0x6fe03480091955 0xab41b7819106e9) (w 0x122c2f582d303df 0x324c1678bc1017a 0x11bc1f7825d0016 0x150c0348718817b)) (q (w 0x1234247840f09ca 0x1db2107c55308de 0x2c107427b826a 0x2c525420f84ba) (w 0x246a107c20f017a 0x1c9c37c42cf8002 0xab43a742d18716 0x1d8a1f0c06913c2))) (q (q (w 0x323a1f7c131026a 0xab420b854d0aa6 0x122c03489e10827 0x14421f0c46f07c2) (w 0x34c15f8909039a 0x8dc3d08bc10616 0xf8211bc0eb00d2 0x150c107825d0016)) (q (w 0x184c519420f84ba 0x17dc0f442bf8caa 0x105e156862e87c3 0x1dd2126c1670499) (w 0x59c1a144e182ce 0xcfe0b3833e8687 0xd7a2f5c1671201 0x59c481435f82ce)))) (q (q (q (w 0x1bfe0b38a008d0f 0x4a390c1671031 0x59c00c401382ce 0x760b3801c8033) (w 0x2a9a3bac1671021 0x59c448481182ce 0x1ef60b387bc9033 0x2bf2448c16717c9)) (q (w 0x59c5f0490182ce 0x26c60b389b09207 0x7da500c16718c1 0x59c48e41f782ce) (w 0x82433d820e82cf 0x9ee098827a923b 0x2aa11bc2370ff5 0x13e256804f008e))) (q (q (w 0x13a055c06918b5 0x1ba438a86f7086a 0x407d82370dce 0x1dba027c069000a) (w 0x7b410640fb8026 0x1a4209825c846f 0x11bc104848b028a 0x8342d681bc8827)) (q (w 0x19f455481d50c7a 0x1bd40f783310672 0x12b421a8ca90e6e 0x11bc57c8c5b01a6) (w 0x13740a28069017a 0x2dcc286820904ba 0x104c26e850d009e 0x51405e825d08de)))))) (q (q (q (q (q (w 0xae4508404f8412 0x1e843fd8bc114ae 0x2f40a2846f009e 0x13e0758209123a) (w 0x51403485531235 0x143412e84e5091e 0x824237804f091a 0x13c492848e837b)) (q (w 0x284a027c1bd08de 0x1fec5e08a570572 0x514237804f0f42 0x83c104891d017a) (w 0x27c4500404f8412 0xc2c08782e8817b 0x5163ce87f70582 0x276c0a881530b11))) (q (q (w 0x20640e281c705d2 0xc2c16086bf110a 0x7be26b8724837b 0x4c00e80190ed1) (w 0x13c0058790841f 0x104e04b83d684bb 0x1e9c374c0f70919 0x6407d46f79002)) (q (w 0x71417440fb803a 0xe243d947158392 0x1ece25289768e4b 0x2216009801d0ea9) (w 0x8a248ec0eb10f1 0x3bc3c3492583c2 0x27c623787930ff2 0x102508c71b1769)))) (q (q (q (w 0xcdc3444a13813a 0x1b5402584ac9497 0x3bc673814d154f 0xb5257cc46f035e) (w 0xc2412e4afd8c6a 0x24e43c94b738616 0x6c43c54be18f4a 0x4a45538bfa97cb)) (q (w 0x2ec2553c46f01de 0x135c4c64bb18baa 0x30f4128836e931b 0xcd43884c5b85aa) (w 0x2a9c1f84c61865e 0x3ac3ac825c991f 0x285c3904c9390f2 0x1fb4484899103c6))) (q (q (w 0x21e4075804f0f56 0x3ac3ac8b730582 0x19b2649cc9310f2 0x3dc3fb4cab836a) (w 0x17543cf4cb98f3a 0x10e40e685b10b4e 0x63c2f682d5086a 0x18d43188a4b066e)) (q (w 0x299c43c8be10f26 0x324c237848b0712 0x4ac3634cbd84ba 0x3bc6478435095a) (w 0x122c0158a67197a 0x1e2647c87908de 0x2fec38686d90f72 0x1fe41d186cd0d92))))) (q (q (q (q (w 0x1e4c077839f176e 0x1a243c983390416 0x13c64784111496 0x122c0158a7b14ce) (w 0x974649887908de 0x2edc4f8878c8417 0x1e324f8c46f073e 0x3dc4f884ad19ce)) (q (w 0xfa41f284e717c2 0xac533825d0416 0x324c43c846f0916 0xf9657e86848417) (w 0x16c42d385d30fc9 0xb5421a8439039a 0x205431a8631031e 0xcdc2f684110d0a))) (q (q (w 0xe2453387d91496 0x21e4237848b1926 0x32ac3fb418f809e 0x150c43c80eb1926) (w 0x63e105818f061a 0xb54105c2d103a5 0x1044342863517e2 0xac0c78a4b066e)) (q (w 0x13c23788790916 0xb4648e8758831f 0x3dc3d28c0d1955 0x324c3ff848d01d6) (w 0x150c0c787eb1086 0x2f620c7c04f08de 0x184c30888910a4e 0x1e3c32a8a331442)))) (q (q (q (w 0x2f6221cc6bf0cde 0x196405e44e78bea 0x1bb440c40bd8cde 0x1eac3f687e30d7e) (w 0x2dcc160804f08de 0x63c29b854305a2 0x1afc0da81ee85a3 0xd0c44141ef8fc6)) (q (w 0x1afc29587af0ddb 0x6dc4dd87708f1b 0x1e3c3764883833a 0x28841b0878d01ee) (w 0x21e465c852b0d7e 0x10243ad478d8cb2 0x1de4158862d0c56 0x1e340a080690372))) (q (q (w 0x15342a9846f0916 0x93c51985ff0cf6 0x1fdc35f8a2106be 0x14dc0c786590a86) (w 0x22fc33682d10f5e 0x1e3402787d90fee 0x14dc0c782d10a86 0x1cf22a6c87901d6)) (q (w 0x1a40d987830562 0xa54116491d8282 0x1db439e85d903c2 0x24743d4815d0262) (w 0x13c3f1830d0132 0x1cf6075814100d2 0x1cf40da87b103dd 0x1e3443c80eb0a9a))))))) (q (q (q (q (q (q (w 0x19ec29b804f0a86 0x21120c7c2d1031e 0x123407589771956 0x63c3f686f7061a) (w 0x13c23784a505a2 0xb4607a8af8831f 0x1c544ab80bd0d0d 0x315a05ec2c110da)) (q (w 0x1bde1a4854d83be 0x1cf60ef85d90451 0xfc438f80f5154d 0x137428685530f1b) (w 0x150c3ce880b031e 0x2476075871e8f53 0x1e743d48843017a 0x13c3f18b730a6e))) (q (q (w 0x9ec37f40bd8a86 0x5143e181d703ba 0x13c3f180bd0282 0x58205ecb730a86) (w 0x51626b8afb142e 0x251c37f8b2f142d 0xb0402787ab04ba 0x4845b1427b96e6)) (q (w 0x27c61af8aee8f53 0xb044368345067e 0x26841814a678cb2 0x331411149a1838e) (w 0xbfc1a7835f03ae 0x268409f81f900ae 0xc0c553c2c10cb2 0x46438f876b03f2)))) (q (q (q (w 0x9ec53380eb020e 0xb045b986591342 0x22c2533c19d094a 0x22c61b0835f067e) (w 0x4fc19f80df02fd 0x32ec17f81f903ea 0xb0432c89a11162 0x2a9c0d2877082ff)) (q (w 0xd7c0eb8223056a 0x7e418182ff00ae 0x41c08c871f0ed6 0x2684533817f01d6) (w 0x19645b982c1094a 0x5fe0c784ff04f6 0x2dcc4d0c10f1955 0x276e0fc89da94cf))) (q (q (w 0x2f413d8a6702fd 0x5fe04c83cc817b 0xc5a13dc6bf0dd9 0x1b40a6431785a2) (w 0x63c26e878c8ddb 0x1fbc3c985530f1b 0x299e05e818f0a1a 0x6d402787b10fb1)) (q (w 0x2f42a187f714ce 0x76c4f58222954f 0xbf4181835f0c9e 0x1dbc1c481f90102) (w 0x404086848f1432 0xc3432c87af01d6 0x11bc5338aa713d7 0x286605e804f0fb2))))) (q (q (q (q (w 0x19bc35b836104f5 0xd844484a678d7e 0x299c3ff4aa78d6e 0x19642a187f71432) (w 0x13fc29b80bd0f5e 0xd4445540bd831e 0xdd41b8829d054e 0x4343b6429d866e)) (q (w 0x2edc41e4a198202 0x4bc256839f0746 0x1f8c405846f0012 0x1b32577c04f0a12) (w 0xb6c15e802d059e 0x2bbc167c48f05ae 0x13742378ca907e2 0x142419b880b0a1a))) (q (q (w 0x2bbe2a980bd031e 0x32e4405846f0add 0x2f4166818f0a86 0xac43a7456f95de) (w 0x150c57781b30f06 0x63c2b7814100d2 0x27c1a5818495f3 0xac42ff87831402)) (q (w 0x3ac57c874f0c52 0x1f0c27f846f091e 0x102c20a86590cde 0x14dc2a98719081e) (w 0x63c0a0806909ba 0x15bc2a18aef1086 0x1d3e1aa88aa8adf 0x1b2412c86f303a5)))) (q (q (q (w 0xb6c31a802d0d06 0x4ac0928cd505ae 0x1b8a577c04f01ee 0x2f407b81290326) (w 0xe8c5db879e95f3 0x6fc09784ad073e 0x143412e84dd08de 0x14346548337059e)) (q (w 0x154c0c784dd08de 0x6fe05e8af900d2 0x19640df8a670f49 0x13fc29b8af90f1e) (w 0xa720dfc56f031e 0x338214ec1a50a1a 0x2be63bb82cf89ae 0x2be418680eb0cd9))) (q (q (w 0x5040348553053a 0x13c29b84ff09ba 0xa7464f848e853b 0x11bc28683370aa6) (w 0x6d40a0806909ba 0x63c05e856f037e 0x1eac53387ea817b 0x123c07587b10cb2)) (q (w 0x2f42a98719081e 0x13fc29b804f08de 0x504034856b09ba 0x63c2b781bf036a) (w 0x1e9c0878758817b 0x1fb440085530f1a 0x63c286881f009e 0x3dc39f41bf817a)))))) (q (q (q (q (q (w 0x6fe05e81bf103e 0x23a404c88e102c9 0x6d414ec30d113a 0x13c3f681bf0f4e) (w 0x2f40c78509108a 0x14fc18b8918837f 0x1c64207848e862f 0x11bc462855301d6)) (q (w 0x215c40f818f09ba 0xc5c5b980bd037e 0x63c05e881f0f4e 0x6fe07b871e831f) (w 0x2f43d3818f1002 0xc5e05e87b2831f 0x40c3b281f90e79 0x2384422809902fe))) (q (q (w 0x15be02787ed061a 0x63c18b81b51089 0xc5c14e466d817a 0x13c3f6818f0cda) (w 0x48442f40bd817a 0x339c18a848e831f 0x1e9214ec46f05a2 0xb4612e87930dee)) (q (w 0xa742bd842d1231 0x12a41bd82d1035e 0x11bc478850910be 0x17641ea429d817a) (w 0x246400488cf0712 0x13642bd844f085a 0x70c2b58487094a 0x6a423784a9073e)))) (q (q (q (w 0x12a4028825d11e2 0x2f414e885f08de 0x15dc0ce8c2e853b 0x59a168c87901d6) (w 0x484168416786be 0xb450a42d190be 0xac20486c6862f 0x21e42ba848b01a2)) (q (w 0x11bc254805100d2 0x22c465d466d90be 0x1f4c3ff8659021e 0x1f6239ec8bf0fd6) (w 0xd2c4ae478d93a2 0x1ebc57cc1670f67 0x1e3433781210dee 0x13c09088bf0e7a))) (q (q (w 0x19b428484ff10be 0x1cf605e829d0282 0x5ac1f386050b65 0xb6c15d83351156) (w 0x123c01682d90f2e 0x1b3463d86f10012 0x4b4415842d144a 0x14403481a91632)) (q (w 0x140442f846f0952 0x1cf40a0866d0a0e 0xf6214ec29d017a 0x4a43c943e78bb2) (w 0x20ae094879c8e7b 0x23660e481c711b1 0x1e92415c82b10bd 0x4643b54afb8252))))) (q (q (q (q (w 0x4a44588be1820e 0xb04182830303f2 0x48446c825d0cb2 0x1e4a5f8c0bd10be) (w 0x2fc605e8bf117d6 0x1cf2647c66509d1 0x2f45f8885f16e6 0x23644a386fe97e3)) (q (w 0x276e16089da91b3 0x48402788bf11b1 0x27ac0bf48d990be 0x1fdc3ec846f117e) (w 0x13c42f812111b2 0x236605e829d17e2 0x20aa4f5c33715dd 0xdc2415c29d017a))) (q (q (w 0x30bc366819d06da 0x48407580d101f2 0xaf418b4aef866e 0x11bc16b82db091e) (w 0x59c1278aee862f 0x4843e1880b061a 0x1f8c4058337062e 0x1e0a577c051009e)) (q (w 0xdb40ce81b31376 0x34407c8c2f0d9a 0x59c127880b01d6 0x1f8c18681210f86) (w 0x19bc3d94bf1809e 0xc3409087c302ce 0x210c5f8848d09fe 0x11bc254805115de)))) (q (q (q (w 0x20ac42f804f0fc6 0x1ece05e88d9053a 0x20ae61e832f0e21 0xa543b880970bc9) (w 0xdb41b8836f034a 0x3e4366825d049e 0x17960e18337062e 0x122c52584110715)) (q (w 0x193c618441188de 0x1e7c0fd85d7101a 0xd7c2088ca90742 0x2436687290bca) (w 0xc5c3c780d101f2 0x48412e833713d6 0x1046028839f0386 0x139e2b0855b09cd))) (q (q (w 0x93c626836d1105 0x179629586bf10ee 0x17941af84e71441 0x196429586bf10ee) (w 0x3e43c787a50d9a 0x1ecc07580f701a2 0x12a420880510386 0x236405e885f08de)) (q (w 0x16cc3cf44e7853a 0xc1c2ff81eb03f6 0x19643c7835f1202 0x21dc2fb86390572) (w 0xb5c19688a48bcb 0x17943d2848d09fe 0x9743d987a50d7e 0x217c25484110242)))))))) (q (q (q (q (q (q (q (w 0x123427f829d017a 0x2fac46c846f09ce 0xb245ad4411817a 0xdc4153836c89cf) (w 0x2392153c1a506ea 0x17963bb81b509ae 0x1794394c1b51319 0x1b340758121054e)) (q (w 0xcdc18b80f101f2 0x1440a08069009e 0x18ac15885e4862f 0x17b462689010bfe) (w 0x1afc29581b510ee 0xa9a441c7ab0fd6 0x220a153c7b918c2 0xc5c090804f0e52))) (q (q (w 0x217c23784a901d6 0x23643d98411017a 0x220e00c88848e53 0x7bc2b084d7138e) (w 0x2f7438c84db0d7e 0x50403488770bda 0x123c246840f09fe 0x13c3f586bf0e52)) (q (w 0x217c23784a9062e 0xa7446c8411017a 0x1ecc20881b50f66 0x135c186816483df) (w 0x6d40f781210132 0x1ecc20880bd10be 0x2f45f587a683df 0x1424168429d83de)))) (q (q (q (w 0x167644e859c8823 0xc3c20889d110ad 0x15ba208c04f0fda 0xc3c0c7817f0226) (w 0x1044422804f0fda 0x10460f780bd053a 0x1b94186817f1089 0x50402787ed01d6)) (q (w 0x200442f8121053a 0x104605e81ef0822 0x15be2ec8b0f1631 0x11bc2478389073e) (w 0x2d6c327880c8dcb 0x104437247298bae 0x11bc254829d0132 0x7bc02787ed017a))) (q (q (w 0x21140da859c8823 0x13c3f6830d0822 0x2f442f8121053a 0x7be2aa80bd83de) (w 0x203214ec38b0915 0x932208c7690bae 0x4840bf459d8656 0x1e343f546e590be)) (q (w 0x13c005866d0a12 0x6744ba400b84ba 0xb04173832d028a 0x2c3f1810f117e) (w 0x2f4027825d03de 0x3bc07a86d48017 0x10461c38410828b 0x1a8a336c3791235))))) (q (q (q (q (w 0x1d64005478d8c12 0x10dc5858c7a8017 0x267c1ac86690d4e 0x11bc254805106f6) (w 0x123c20780bd10be 0x7bc00580eb10f2 0x122447e400b88de 0x35441b47b381a2)) (q (w 0x141463d85ab0c7a 0xd5c21b87b310f2 0x198c42e8adf0a96 0x12a4028837b150e) (w 0x35605e885f08de 0x19745db8913186d 0x1fe458687f68a97 0x1f6445f872902fe))) (q (q (w 0x12a41cf8121009e 0x2f442f848f01d6 0x16ae00581ef08de 0x16ac3d9c2fb0f25) (w 0x1fda2d5c0bd0016 0x3ac244817f05a2 0x217c090804f0fb2 0x2e542278b3e906f)) (q (w 0x1fbc26b893f07ae 0x1fda442c7290132 0x21e420788850ade 0x1ca43fc83a1106e) (w 0xe7c09088bf0132 0x12a406a838910be 0x13c3ec80bd08de 0x1ecc0f785ab0016)))) (q (q (q (w 0xb52005c00b017a 0x18841b740d584b2 0x32e4247456f8d46 0x29941b745ab859a) (w 0x20de304862a8f67 0x32a43978d01074d 0x12a40288adf086e 0x30aa442c46f0386)) (q (w 0x2f9c33580f101f2 0x9fc4428923091a 0x217c2548adf00a2 0x11bc331885d0386) (w 0x19ae0f7800b017a 0x48424780eb02fd 0xc340f7846f10be 0x7245ad87c682ff))) (q (q (w 0x6cc1538782910b 0x1b4c36686d518fe 0x3c407c8051185e 0x48424784a901d6) (w 0x2c05e846f10be 0xc340a0806903de 0x1834415417f82fe 0x1a9c62d83a7066a)) (q (w 0x1d2c4cf83590c6a 0x1b24369872d0e92 0x3c407c80510d96 0x70c42f848f0952) (w 0x2c05e804f08de 0x1b2e2b5866b03de 0x3e402886d518fd 0x217c24784a901e2)))))) (q (q (q (q (q (w 0x2c05e846f0386 0x1b2c2d5474983de 0x2c237817f0e92 0x16ae1ac8c6e82ff) (w 0x12a42b5840f06f2 0x19ac0f780bd08de 0xd9c16d46cb82fe 0x51c50a814f005a)) (q (w 0x12241bc846f024a 0x20f23a5c051081e 0x182c353482b8af6 0xcd4613460b8a1e) (w 0xde438c87370c16 0x19a44cf460b881e 0x182e1d0860a8e33 0xbf41b381fb1055))) (q (q (w 0x1a9c31a834f05ae 0x31ec21684370d42 0xde454387190c16 0x484186840f0912) (w 0x11bc42f84a900a2 0x19ac0f7800b017a 0x31ba38cc6cb02fe 0x103c1bc879d0e96)) (q (w 0x182c5188c7a8e97 0x2a1c3a585010c17 0x12a4028840f06f2 0x2c335885f08de) (w 0x7bc0bf86cb0e32 0x1c0439d417f817a 0xde4543860a8cd7 0x182e0288501081e)))) (q (q (q (w 0x3ac18681ef0dc9 0x1b2e0bf846f091a 0x1b9636686d3054d 0x12a40d980510f06) (w 0x3ac07880f9185e 0x217c43c82d10242 0x11bc00586e900d2 0x5fc0f7830d0d96)) (q (w 0x11a404b83e685a3 0xe7c1c482a70ee2 0xa9c478879c854f 0x12a402886cd0da6) (w 0x21e407880f90916 0x1ba403481ef10be 0xb44237800b02fe 0x3e437285e482ff))) (q (q (w 0x123c153c0eb01e2 0x16aa168c1210fb6 0x2f418b82d1081e 0x14412e87db0016) (w 0x7bc42f846f0952 0xb460bf804f0ad6 0x2c16882a70919 0x144090825d0fb6)) (q (w 0x5fc42f846f0952 0x74a12ec1ef009e 0x1d22153c2d704ae 0x12a405e85090c16) (w 0x9743f181ef10be 0x13c0bf800b08de 0x15d40048c5285a3 0xb44245848d0aee))))) (q (q (q (q (w 0x2c05e825d0fc6 0x11bc25480510fb6 0x7bc027817f10be 0x1a0c196854c8017) (w 0x2f63fd85e30bba 0xe7c1d18bb7108d 0x1554350417f895a 0x7be00585df0bc6)) (q (w 0x7ac0fd85b3108d 0xe9a12ec5e10bbe 0x1c0c39881f10b66 0x6f405e884e85a3) (w 0x21e438f84ff0f42 0x20fc168870f01a6 0xc0c09084ad0a86 0x178c237863d04ba))) (q (q (w 0x17842ef823307d6 0x214c32c804f0fce 0x1fec5b982c103de 0x5fa05ec5370016) (w 0x2f412e83030242 0x196402787e708de 0x2dcc16081ef10a6 0xc0a05ec00b0ff6)) (q (w 0x1f9c42f812104ba 0x2f40bfc04f0016 0x1fec32c82c116e6 0x2f600581ef10a6) (w 0x1e842a18cab107d 0x13c3f380eb01ee 0x16120dec00b017a 0x155422788530d7e)))) (q (q (q (w 0x177c2ee84d70c52 0x1c7c3d041ef8a6e 0x13fc2a1883f03de 0x1b6c42781bd10f2) (w 0x214a0dec00b017a 0x6f4350817f0cb2 0x178c31e82b90bbe 0x5fe00585e108de)) (q (w 0x5fc46181bf0f41 0x2e05e804f0016 0x13e2e189130b81 0xd7a05ecb170b4d) (w 0x196417f822304c2 0xbf4148891282ff 0x7ec3948b5b186a 0x118c1c883d6837b))) (q (q (w 0x7be0ed895e837f 0x271212ec38912a9 0x17dc12642d18c02 0x278c4af824c862f) (w 0x8b41408687169e 0x10842fe43e78452 0xbb22d5c5a30b42 0xf9a2f2c10f067e)) (q (w 0x325a1f3c1df119a 0x14a400e460b8bde 0x31f43b746cb8a32 0x10c431546e5939a) (w 0xa441a146e98c5e 0x184432a8a328e07 0x1c661ab87b28e1f 0x12a2394c29f106d))))))) (q (q (q (q (q (q (w 0x1d261ed8731873e 0x17640f083970b4d 0x7841cb8b170e97 0x20ae01688da8f67) (w 0xe0a41bc54311e1 0x17543be4879936a 0x1ece04887b28efb 0x227628685051155)) (q (w 0xdb2461ca250ae9 0x1b341b648d996e2 0x1fa63f4857491cb 0x23f61d183a11889) (w 0x21a248dc4590c59 0x26365ac82c71356 0x74a4d5c5d913c9 0x26d616b82d9066a))) (q (q (w 0x9ea4e2c2b1160d 0xd64585427b8a56 0x4ac1d189a493c7 0xafc28b889093cb) (w 0x1e3c3378a210872 0x27ae283848c8873 0x19bc35a84471441 0x24de0d6893695df)) (q (w 0x326a0d6c1ad1815 0x210642082130e02 0xf62583c32d05b5 0x11445404b0f88be) (w 0xae44ff8962962f 0x27fe13281e892c7 0x167c01b868d0309 0x2d3e1cb810d0b46)))) (q (q (q (w 0xf862cf83e10b45 0x2d6e1cb81e70b45 0x1cd25b8c5d10f21 0x11bc24687e90012) (w 0x1fa62e887e48013 0x1eaa5b9c5d10fd9 0x2644664bdd8ba2 0x2f9e30985c0919b)) (q (w 0x2ec25f5c5d10fb1 0x1f9a5f8c39703c2 0x172c0054c278ba2 0x13fc34688fe9857) (w 0x70c15e8a14986b 0x30de2e8800a942b 0x49446783150d8d 0x7dc5f346c78256))) (q (q (w 0x243a5f3c655049a 0x147c34c490f871e 0x14ac4524c3d8ce2 0x61401786fc988b) (w 0x314e30989008dfb 0xc5a62dc61b12dd 0x14cc34943178ce6 0x10343ad4c6f8bea)) (q (w 0x324e038814c98ff 0x22aa382c70503e5 0x6dc0654c978576 0x1a5c18b869a993f) (w 0x2bbc62d43178686 0x2676577899c98b7 0xc5a654c29f18c1 0x184c4dc4cab8a56))))) (q (q (q (q (w 0x1a3c1a58b969977 0xd541f6836c972f 0x87e301821e87db 0x14cc23280a10851) (w 0xb5265ec5f5071e 0xb4c1514cc7839e 0xb4e086895a8547 0x1bf404a895f014d)) (q (w 0x1212053c18502be 0xcac073c0e709f2 0x2aaa27cc2c7122e 0x132c4d746fd8222) (w 0x26be2b18adc92b7 0x317a4c3c4c9130d 0xc345654aab8582 0x2b762678b5e9597))) (q (q (w 0x26825afc5d113c1 0x6e416749a1861e 0xb3e1be88fa8373 0x27ea47dc475173d) (w 0x19645004b9f8b96 0x2b1632d8ac49403 0x2f0a61cc0691871 0xdec0a34bc386f6)) (q (w 0x317e1bd8c7a828f 0x182a458c3091161 0xdec47e460b8bba 0x87e2ef821e91fb) (w 0x10e2550c64b1541 0x10bc66c44398caa 0xa8e58282a298f7 0x10e20a3c04b028d)))) (q (q (q (w 0x71c34344398d7e 0x33561d683d899a7 0xc1a66cc55513c5 0x18aa66dc63f0c96) (w 0x11740094cdd84b6 0x74416c4ce388c6 0x275e4eb86a699df 0x13e412685d31975)) (q (w 0x57a679c35f0b2a 0xf1c4354cf5810e 0xaa414f871299ef 0x1e442e7879e99f7) (w 0x32ec3438cf299fb 0x30545b9866f17ba 0x17242e587e90b2a 0x34162e887e29a07))) (q (q (w 0xc445b882fb1a05 0x340e0058487094a 0x28c62378a311215 0x24283850118bd) (w 0x28c423784ab00a2 0x2623785411216 0x257c2cf8c3d1361 0x16541a18cf30bee)) (q (w 0x12945aa8cbb0cde 0x16544878bdd090e 0x2c2e587e90b92 0x1504542800892bf) (w 0x14dc39885c28013 0x11bc65585890402 0x19742ca800b0b92 0x3ac05349b18a56)))))) (q (q (q (q (q (w 0xf841c48805119e 0x26c429585c9169e 0x341426b8595036a 0x1a45f58b730012) (w 0x340c185895f0282 0x2c5ee85cb0fd2 0x135c0da89b1172e 0x257c5b980091a0a)) (q (w 0x2f742e4830b17d6 0x1654681814100d2 0x29e00585cb0fd2 0x26c6320864f0601) (w 0xa441cf87a909c1 0x197410089b90b86 0x1ea62ca800b0b92 0xd642aa89d70951))) (q (q (w 0x1724237865d13af 0x1fa42ca895f16e6 0xe0a4afc00b0b96 0xc340b34a318766) (w 0xc1c1a786a6969f 0x170c2e2864f0bfe 0x242c255839f0242 0x20da5cbc5410cba)) (q (w 0x29041264c3d89fe 0x156c6234a418d0e 0x317e3238696988f 0x233c5b18389016d) (w 0x2f9a05bc00b0b92 0x2d64679c64f058e 0x152a681c1fb06be 0x11bc4774d078522)))) (q (q (q (w 0x34264af8bb7073e 0x2c2e580091099 0x1b8c0d786c68013 0x103c1bc88470f3e) (w 0x172c467846f091a 0x1e72363c00b1a12 0xde4363883f0e7e 0xe7c4774379919e)) (q (w 0x1fe407b879e8d8f 0xde465c85cb1a12 0x48457c43798016 0x24337854310be) (w 0x1724466814100d2 0x13fc4af830d0016 0x1fe2371c46f091a 0x3424371873f8b96))) (q (q (w 0x340a371c3790016 0x2d8c2a58121110a 0x16a400585c90f52 0x16540f78bb7073e) (w 0x257c186800b0b92 0x1ea61a78cc48a97 0x76c0ce89b1045a 0xc340b38c2f03de)) (q (w 0x3ac00480990f92 0x23340a080690dc6 0x1cfc4af830d0b92 0x2600583790a96) (w 0x152c00485cb1079 0xc1a004c00b06f2 0xcb415c88a51a0e 0x2ec40e682db05b2))))) (q (q (q (q (w 0x233c246838909fe 0x7ec32e8c6b08de 0x2edc1cf8b630242 0x275c3d3437992be) (w 0x17241bc80f70872 0x19742ca80090016 0xe7c2a584a90a6e 0x1cf4237895f176e)) (q (w 0x2edc2a5839f16c6 0x6d456a437992be 0x135c04c80b70242 0x172c38f879f061a) (w 0x2c1bc800912be 0x1e7c0da87b0816f 0x2dc07580f70b96 0x257c00583790e7e))) (q (q (w 0x220417f40098012 0x1a3c3488a4103ea 0x168c2d38b130396 0xd1c18482c103be) (w 0x11bc4b080b78a9a 0x2c004895f0b92 0x264af800916c2 0x1cdc5fa84df0951)) (q (w 0x4ac25543798e66 0x114439b837909be 0x137e02481f28873 0x13441f0803b15fd) (w 0x16542e9839311d6 0x146c29688828a97 0x42423e88bc8d1f 0xf8401d8a028dc7)))) (q (q (q (w 0x14c42e9839311d6 0xec251473d8b2a 0x22062a08aa08f93 0x205e337881710ed) (w 0x2aa2442c1a312e1 0x26042bd48ef865e 0x1a5c196897492bf 0x22042bb84ff0d86)) (q (w 0x22062b587a70a82 0xd3c5b785f709c1 0xab41ba8373065a 0x1e643c888810cde) (w 0x129a270c1a90012 0x226423a8863086e 0x2a1c60284ab095e 0x11d445544378a82))) (q (q (w 0x18ac2ff827f1806 0x2dbc22a84510bda 0xcb4197834f114e 0x2dc4156837506e6) (w 0x1a421b87a70cde 0x1e6432e87a10f22 0x138409081a90012 0x1e443c98311187e)) (q (w 0x17b430f886e894f 0x129e44284a689c3 0x187e1b88ca906e5 0x174c475486f8a1e) (w 0xe642d248818b2a 0x73444048998bea 0x1e642a5879c9363 0x129e00484a70e3e))))))))) (q (q (q (q (q (q (q (q (w 0x171a4ebc2830499 0x143a550cae10876 0x13fc5e94ad58552 0x16540f0897895c3) (w 0x1714434896495f3 0x218c350834f0bfe 0x19742a08b970c66 0xe1c1c1880c90c7)) (q (w 0x21a66838c6a901b 0x1afc13d881718a5 0x2b541ba49658a46 0x8bc6304ad586e2) (w 0x2032437c86f15aa 0x175c57c898308fa 0x148c3c78bb70766 0x129c38f80090f32))) (q (q (w 0x7ec2ea8862972f 0x300e15d82d690c7 0x2be44d589850ed5 0x30be2eb865d0b2a) (w 0x1e6443187a70cde 0x129c5cb879d0012 0x4243b744a78e3e 0xb6c1288374972f)) (q (w 0xac41ba4c53866a 0x33160758b329953 0xe02683c523094e 0xe642028019003a) (w 0x10e44374d09873a 0x15040d78c05150a 0x6bc2a085770af6 0x34360d783708873)))) (q (q (q (w 0x343e1bd837d0951 0x324a688c04b1785 0x33241094c938256 0xdc41a98aa89993) (w 0x31841ba4aa986ea 0x1b4c61d82b10f72 0x18440b7801c9a27 0xe541c685c50822)) (q (w 0x14dc25088bd0782 0x12c25684af08da 0x7ec2eb8d130086 0x19bc29885a90412) (w 0x22f619a836c8823 0x1c41ba83730d9a 0x53420887e3055a 0x20fc40580ed01e6))) (q (q (w 0xbec68388450342 0x104609484a701d6 0x1dfc29b81b71221 0x2446025806d095e) (w 0xab41ba88bd06e5 0x2fec48886cd1a26 0x20a440181290342 0x20bc41286bf0a56)) (q (w 0x3cc17d80090822 0x2f0a208c4a701da 0xe7c4e948bd88a2 0x274e0758bfc9223) (w 0x12ac256853f1a21 0x15ec02588bc9a23 0x68c2a18423029a 0x3b407981290b52))))) (q (q (q (q (w 0x2c5a208c4a70822 0x5342bd8c050096 0x150c21188fb17a6 0x2ff245ec1290346) (w 0x175c5ab80fb08f6 0x17d45fb859e962f 0x2c5e2eb8b17071a 0x243a5abc52d01f5)) (q (w 0x148c6624d158c9a 0x104425380090fe6 0xab458288bc998b 0x1fec33d87d917d6) (w 0x129c0758b170fde 0xbec40080090fe6 0x2b842088cc50fee 0x10462088cc50fee))) (q (q (w 0x12aa45ec51b16ad 0x29343494b1788ea 0x1b2437380fc949b 0x2edc3c846c980d2) (w 0x1b2401480231082 0x34409784a9073e 0x16a44cf85830c66 0x4be2aa8a870f42)) (q (w 0x242088d070f31 0x1b26208879d0b07 0x129c4318b71025d 0x1e9c36484110012) (w 0x30bc3cc412f8822 0xe9a364c66f0012 0x1cac25584ad0a7e 0x30e436c847701a2)))) (q (q (q (w 0x834109804900ee 0x26c460d82ad160a 0x16a4364879116e2 0x160c3ce866f094e) (w 0x10440048799025e 0xc340408bde81a3 0x113c20b412f826a 0xe9e349858f0bda)) (q (w 0x161a208c11101a1 0xac43bb4583888e 0x4c42734693855a 0x14c459044e7861a) (w 0x3440048411110e 0x106421f80188823 0xe141c08ae48833 0x11ec24d46c9880a))) (q (q (w 0x18dc254472b8a36 0x169466884a09083 0x267e26a8a4490c7 0x2916269847b1725) (w 0x2b9626981b51655 0x185410183b90b8d 0x185622e85848407 0x2292595c4050709)) (q (w 0x1c3a5abc52302f2 0x300435b470f8ac2 0x24062ff89009727 0x1e4a600c29706e5) (w 0xd5c6004c2f823a 0x137e26f820c9873 0x254236873107ad 0x1cda398c99f09aa)))))) (q (q (q (q (q (w 0x1444854cc5972a 0x143c455837908ea 0x804126824f086e 0xd3c2ff87e51942) (w 0x19cc35286a1134e 0x317c394864b0cc2 0x13fc27089810d2e 0x1f6c2bb857b180a)) (q (w 0xde654387e70f56 0x3ac26a89710f4d 0x1a5c32484a10936 0x150c2bb84ff0726) (w 0x13863308a8e886f 0x3ac26a84a70fc9 0x19845fe849b134e 0x15dc27f86970c92))) (q (q (w 0x129e2a08393059a 0x25c61c984d50935 0x1d541eb83ad1105 0x319c04a87310e56) (w 0x113c1c984d50756 0x1cc62bb857b09fe 0x2bbc44184db02a9 0x114443b85f50cb2)) (q (w 0x15ec602834f09fe 0x2433d83710aee 0x150c3f387db065a 0x1cc434949818fda) (w 0xcb42a088ed06ea 0xf441a98c408e63 0xdc44f2829f0552 0x10e41ba85cb0c02)))) (q (q (q (w 0x15043f387db0fb2 0x1cc44b388ed0f22 0x6a419688ed1302 0x10e64b3873c86a7) (w 0x1fb43378c3d0d2d 0x18ac60e85768e63 0x227c34b85ed09fe 0xdcc1a784370cde)) (q (w 0xd4c39881a9055a 0x16545aa868e886f 0x172c33787e90d2e 0x10dc2e485d116e6) (w 0x15041bc443786a6 0x80c44143798352 0x290431f86711646 0x16543d58697128a))) (q (q (w 0x150425387d9157e 0x167c4408269121e 0x10e2253c3930b2a 0x172c3f484a7033a) (w 0x10dc12083790b92 0x2404315424186a6 0x1f0c43b88170bda 0x1f8c42282ad1a0a)) (q (w 0x2e7a1a9c5310482 0x32b21bcc9a709c2 0x1f8c1568353065a 0x940ea44378482) (w 0x20f42aa89a68873 0x90434b86610822 0x14c44b38353086e 0x114447d81548483))))) (q (q (q (q (w 0x30142bb857b06a7 0x1f9c3ed80090cf6 0x303c2894411835e 0x129e039897a886f) (w 0xf82270ca8510a5 0x144e1c98ba918ce 0x13542aac1110945 0xf6239ec3930e63)) (q (w 0x22042e981cd147e 0x1a3428948178726 0x1fa41c985950b3e 0x117c44148778b92) (w 0x14c42aa489f88ca 0x7a2aac39309aa 0xf5c04a808308b2 0x25c423684a9073e))) (q (q (w 0x15ec27f844f18ce 0xeac26a83930aee 0x74410649018a86 0x10443c849458b5e) (w 0x342c03b44119202 0x844106802504ae 0xe7c40b879f0b5e 0x144315827f11f6)) (q (w 0x1a6425584a90bda 0x554196831308ea 0xab45af88ed06e6 0x1144361866f0822) (w 0x343c27f844f08b2 0x19ec2bb857b180a 0x24042b582410012 0xe4c63244118a86)))) (q (q (q (w 0x10460d48410902f 0x15ac12085cb10ed 0xb7c5fe48778822 0x641c242df8ca6) (w 0x1a3416f847d08f6 0x243c2cf8b5516b6 0x165432a888101a2 0x1b0c3f483930cde)) (q (w 0x15ac12088770b96 0x10462088bdd0b92 0x135404c85d907bd 0x15d422788778726) (w 0x2406208873d09fe 0x24024b3c4ff0af9 0x117c5e349018a86 0xa601481d292f7))) (q (q (w 0x26062ec839307b1 0x11d425489e5873e 0x11443b8809702aa 0x2433d866f1836) (w 0x24043d080690822 0x15dc2bd844f180a 0x21bc3008cc4947f 0x301451f87a712be)) (q (w 0x1a416680d10f3e 0xf9a4afc9010f42 0x27c434343e78bb2 0x19641608309068e) (w 0xf9a51fc54d13e3 0xc245a58771012e 0x2404208895f0f26 0x30ea1f3c1a90a86))))))) (q (q (q (q (q (q (w 0x5240a6847701e6 0x12bc1d18d0f0956 0xe840aa495f8252 0x15dc60288fb0846) (w 0x19ec68784e10af6 0x257a270c3e70012 0xf9c20882091836 0x3294257495f8cde)) (q (w 0x343c0a681490956 0x11d43358a109483 0x26041cf84a90c6e 0x11443bc80971482) (w 0x19bc4af87fb1836 0x343c20882090012 0xf9c2bd844f180a 0x19ec1a944e189c2))) (q (q (w 0x15ec6028d0f0012 0x138442383e70aee 0xd4e2a1890101a2 0xd3c4638cd305f9) (w 0x1534184832d1a1a 0x10440048a410242 0xd4e1a982cd07ce 0x287a270c5d911d5)) (q (w 0xcb44f88d0d069e 0x1c82335c3090cb2 0x2b0c07581d71276 0xb04335886d1286) (w 0x150c1a9466b8612 0xf6a1a9c3e70346 0x2641d583931462 0x22040e28af909aa)))) (q (q (q (w 0x231e2e5879e87cf 0xef400c8d15133d 0x21dc39583db0876 0xef61c984d50132) (w 0xe12480c5c9118e 0x3ac583493b8026 0x257e3238bf70d32 0x2ff423689770955)) (q (w 0x7140e584e09303 0x14c408d8bf6933f 0x10441c981e109c2 0x19444e982d893e3) (w 0x48411049d38572 0xd7c3298c3108da 0xc1a110c66f0cb2 0x28463218649151a))) (q (q (w 0x6bc508891d17f9 0x3ac4c04a1193a6 0x1b0c50881210292 0x73410b89d30442) (w 0x14c44cf856b09c2 0xe4c05b873f035e 0x104425289010b92 0x89a4c0c3530bee)) (q (w 0x1ac0fc83070f52 0x5240a783870242 0x165c5fb80eb0212 0x2842327c6410c9e) (w 0x59c361831703ea 0x26042fb899f0ad6 0x14c432784e1039a 0x2dc39f81af13e2))))) (q (q (q (q (w 0x172425289010726 0x25da0b3c41106a6 0xe1425581f90442 0x3ac5fe846d08fa) (w 0x274c0b381210292 0x17dc32784e1039a 0x6bc29889f1133e 0x17241c980b70e7e)) (q (w 0xd4c20884a51202 0x169c0e6895e82cf 0x1cfc29881670b3e 0x17242088393016e) (w 0x77c06840b786a6 0x2dc0b3c88107ce 0x2de20883530b92 0x2e22110c0ed0545))) (q (q (w 0x4545b442a38616 0xdd405c821286a7 0x1d1412d825908b6 0x103463d87170eb6) (w 0xab45ca8b9f177a 0x148c39e40b98c02 0x104605b87e307cf 0x1e44327c91d1665)) (q (w 0x2dc3f185230822 0x2dc2aa879c8823 0x1d160d083748e2f 0x68438f822106e9) (w 0xab405b883f1016 0x1ac2278cd48443 0xe1410984171886 0x17b42fa847d08f6)))) (q (q (q (w 0x2ff40e681e70b36 0xd2408e8aad0d32 0x1b0c33782210fee 0x2dc12087c3055a) (w 0x1c5c29883930b96 0x2e2c31642218822 0xe9a1bcc60106f2 0x1344599852316ae)) (q (w 0xe9e29189830c92 0xe9c2aac5550f4d 0x13442e582ad06f2 0x1c7c11085230822) (w 0x8842918b3301d6 0x1a641328cd086f3 0x15545cf85ed0b4a 0xe9e1568393059a))) (q (q (w 0x1a622aac8a90f4d 0x642fa889913fe 0x20c48183d7075a 0x1cac6338ba90ede) (w 0x193432484d10726 0x1c5e291898308fa 0x155438b87a10171 0x2433d8069074e)) (q (w 0x192459985cb016e 0x1c7c29189830c9a 0x2ccc07583790d7e 0x2e620882210a46) (w 0x3ac1f3871f0f3d 0x88641e85231666 0x1daa05cc0b70172 0x23a43b24379823e)))))) (q (q (q (q (q (w 0x134c09781b50dc6 0x11dc55d412f861a 0xf9e0db8ce0874f 0x12943ce85d90779) (w 0x2bfa1dec0b9016e 0x134c5728a451a12 0x1b22208c5230d7e 0x291408281150032)) (q (w 0x1afc269841115ca 0x10465a885f50a46 0x104432c899d0d6d 0x19bc5a886bf0bea) (w 0x10442fb878f06be 0x4bc3d3441196a2 0x336405c83bd0822 0x260c32684e0825f))) (q (q (w 0x344c236874c877b 0x3ac07680f30942 0x684094871f17f6 0x14c441f880b0726) (w 0x2112208c0b70412 0x1f0c51f455585f6 0x155405b84110fee 0x3545cf4411816e)) (q (w 0x193a06ac2a9066a 0x4bc05c84110a46 0x23b205cc0b70442 0xc34681412f8342) (w 0x10461ce85a48443 0x15561ce88c91321 0x902208c1e70821 0x152c289c5130d1a)))) (q (q (q (w 0x16541c9859f01a2 0x152e05c85d302ce 0xe4c2cf87170a25 0x2e42e981670b2a) (w 0x2c3a289c54b059a 0xe144ef8c430766 0x1b26321847d08f6 0x1e0c364865d05bd)) (q (w 0x1e74346868b143a 0x2dc12087e31a0a 0x243c0b381cd038a 0x16542e983930b3e) (w 0x2e4440854b03ce 0xecc1ea40b78a26 0x1cac08583851206 0x148c2688b331306))) (q (q (w 0x7142a581e7016e 0x2e444083930ba6 0x16f4222861a816f 0x192466d84c3051a) (w 0x2e632c86b70d72 0x179415989890445 0x6cc008809d03ba 0x1f020b3c30f0126)) (q (w 0x132c25c42418272 0x6ec61342b38abe 0xebc2eb85c285bf 0x2b1435885c48a27) (w 0x27840dd87e68a97 0xb7e41a884705be 0x1cd43838b5f03e1 0x16c42d98053074a))))) (q (q (q (q (w 0x177c11983eb0b96 0x2cf20f8c2df0bc2 0x342459c423386b2 0xfae684849a85bf) (w 0x2bd22f0c0f70291 0xd4c24d468b8bda 0x4e418343538946 0x2ba421788408d1b)) (q (w 0x1b2635f87c48d73 0x260a0bac1750d2d 0x32a2383c47b0a2e 0x6743388697065a) (w 0x162238bc5170b12 0x1c5c3c08bb302ea 0x145c2c2867108d2 0x67465441758012))) (q (q (w 0x19c434b832d0efe 0x161423487070b12 0x194a0bac1750a2e 0xc1a383c1c90396) (w 0x243fa471780ce 0x243af472b8fe6 0xea425c474d816e 0x18562ae86148f53)) (q (w 0x1ea23e0c60119ed 0xe123d4c55d0996 0x1ea456d8c4915a6 0x197c265845d0752) (w 0xd743c647c58aba 0x210603a8c848f1b 0x204a44cc65f166d 0x171a454caaf0012)))) (q (q (q (w 0x232632d84b90c9a 0x5d2474c6571465 0x195c15949018ab2 0x18fe31f8a2a8567) (w 0x12ec25f84f30ad1 0x24762ec85a689e7 0x257e30883b516d9 0x260609e813b0701)) (q (w 0x26760a680230291 0x1d0a059c4490165 0x1b0a224c6570abe 0x1d0e34d86990cde) (w 0x7842d18035044d 0x267e04a8778806b 0x2dea4e9c33b198d 0x13fc57849e18ca2))) (q (q (w 0x15544f382ed0b4a 0xfc22aac1e7073a 0x9c16749e78a06 0x53c249848d008e) (w 0x47445942cf8292 0xb2409d80e89167 0x194425c40e98902 0xe1425c46458c8a)) (q (w 0x2a7c3af49f18706 0x17ca508c4ff0a12 0xb9a515c7130eba 0x28c6166832d1176) (w 0x199e33386650c15 0x12ba51fc33706dd 0x169a4d2c9a5145e 0xb5c0e686350d16)))))))) (q (q (q (q (q (q (w 0x2032345c33705b6 0x7ec1148acb011a 0x22aa517c4e7061a 0x2dc4124a4184ea) (w 0x333c16d4a458012 0x205c4b880eb0c9a 0x1a1434184ff0bda 0x72c2e14a858726)) (q (w 0x196c1d78a8d838e 0x158c07d4a8f8f7e 0x2dc3954a9f8aca 0x1464202472b8fea) (w 0x2aee18589c8955b 0x1c1a4e4c30d1391 0x14a45564abf88f2 0x1ebc45d82ea955b))) (q (q (w 0x7140e4832d066e 0x1e8e1a787a29587 0x23a255fc66f157d 0x22043af48e98abe) (w 0x6c2e98a8f0016 0x2b160e280170022 0x2f74466c30d1199 0x2b163e38ac50b92)) (q (w 0x2a12547c5d3151d 0x45c3b782d70c6a 0x5c008801b01d6 0x1d7c56184d50f6e) (w 0x1f4c0e285c90016 0x5c008801b0e9a 0x72c0e288ea8f6f 0x23343d54a858f6e)))) (q (q (q (w 0x2a143dd800b0b9e 0x1ede3c787b7158a 0x4400d83a91241 0x195c55f48cd802e) (w 0x1e3c55d87ae950b 0x6c00887b70ece 0xd3c1254abb802e 0x7240e3865f0d1a)) (q (w 0x5c00889c90eaa 0x17d42d249c98036 0x72c0e2838f157f 0x233423f84049587) (w 0xd8a466cac30752 0x12ec23f84050aca 0x90c56188cd097e 0x133c4e487d30492))) (q (q (w 0x71c32f868d0272 0x6c00887670392 0x14a45ce4249802e 0x3c6078821486c7) (w 0x1e3c3db82491575 0x926239848c842b 0x11ce3d7811d05d5 0x1f4c686831b065a)) (q (w 0x6c005874d0ebe 0x71400b80110392 0x7144ca47b7869e 0x23362d085fd0396) (w 0xba2287cabd0a1d 0x26560e281c9023a 0x72c0e2823d1199 0x22ac34a8472919b))))) (q (q (q (q (w 0x1a0c340832d0a16 0x1f343da81c50392 0x85429b8c9888e7 0x272432f84b89393) (w 0x1d9c23c84c70752 0x5c00d80110e9a 0x101428d82e49393 0x1d343b38b911392)) (q (w 0x272600b801b0022 0x11fc338865f0e0d 0x6c008874d0ece 0x5144f54abb802e) (w 0xe9439787350e76 0x14c56184050856 0x18c431986690b62 0x1f343da86a107a2))) (q (q (w 0x4400d80170e9a 0x2aec30085cb042a 0x1eba1e8c7d70a92 0x72407580f7132e) (w 0x141c59f4735838a 0x1cd424684e50ada 0x11b423f84050856 0x19ec3da8ac30e0e)) (q (w 0x5c00d80110ece 0x15cc18a4997842a 0x141c2158b3f0cda 0x11fc246848f080a) (w 0x1ed4561870708da 0x172c10a867b0f9a 0x443a687670cae 0xf4433780170036)))) (q (q (q (w 0x16cc57385b0862b 0x85439a8314880b 0x172c4cb85770a02 0xf440d1866f0cae) (w 0x443a68767042a 0x19b218ac0170036 0x1c1c236848f004e 0x53c280866f0cae)) (q (w 0x68c6098735059e 0x1d343b3821507a2 0x1f3400b801b0022 0x1f1a18ac3150c06) (w 0x27243dd8315151e 0x5c00d80110e9a 0xfc42818acc862b 0x2ff423688590f0e))) (q (q (w 0x17b42fe8407084a 0xe4c3df87690b4a 0x3b43af8c171102 0x6c11e80f701e6) (w 0x72c0e280170022 0x3ac3e987cd0f6a 0x1edc36286b487a3 0x186c5fe87d70c86)) (q (w 0xfcc21286610cc6 0x16942f685fd0d06 0x8f460b83930f7e 0x1f4c2b582430396) (w 0xcb446685d30b92 0x15ce0e281c905d6 0x1eec284872512a9 0x1ebc175832d0ae6)))))) (q (q (q (q (q (w 0x724075821507a2 0xc543e981cb038a 0xe244ec868087a3 0x142424684930c66) (w 0x15ca383c1cb038a 0x1f4c383875f023a 0x5c00d8011062a 0x19f416b457387a2)) (q (w 0xa6c23947078c6a 0x87c314862b08a2 0x2f4c28187070652 0x109417286950f7e) (w 0x16942f685fd080e 0xe4c3b487550b92 0x8f444084e111d6 0x1f4c3da81cb038a))) (q (q (w 0x15cc3b783d1062a 0x11ce00b801b0022 0x1d542ba8c9b0bb5 0x17242ec84510e46) (w 0xb42d3866d0716 0x123424984710712 0xccc3e681c51266 0x25442f785ed12fe)) (q (w 0x1dbc23987bb0a12 0x6c00883d10ae6 0x85418a87d3002e 0xc5629284a2805b) (w 0x30c21e8c5c91199 0x5241b88121069e 0x11ce0e381c90342 0xdd2249cbd10fad)))) (q (q (q (w 0x16922b9c2b10356 0x161c2fe84ff04ba 0x6dc265846906c6 0x124c2af8573003e) (w 0x1f0c0e581c5047a 0x4433d87bb005a 0x302a0e5c0170036 0x32dc1b9423d8356)) (q (w 0x1d5415681a10292 0xbac0758c570cbe 0x440e381c50392 0x72c19680170036) (w 0x9761568cb28397 0x31143eb8c570eaa 0x7140e587d30692 0x6c008802d0f86))) (q (q (w 0x196c28941cb802e 0x72c29288b28927 0x72e10a802d0f86 0x2654184812f0ea9) (w 0x1d7c08e82eb065a 0x7140e483d10016 0x8540e587bf0e9a 0x71600b80110036)) (q (w 0x2e9209fc13f060d 0x19640e4813f069e 0x1dbc3a687d3066e 0x6c0e38011038a) (w 0x5c25282150282 0x4fc17d87d6827f 0x31143e9413f842a 0x3dc239832d066e))))) (w 0x7143b787bb042a 0x1f0c00b801b0022 0x1c9805a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,16979255381),(5,6980034645),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,1315075283132653589),(22,1335393),(23,66498889919009148279898245),(26,8560307160485383684229),(39,76775866388575340004229286),(45,999917878961578119),(52,548888),(68,8560068465856640852101),(83,1139512421825306709),(85,1918569482702643314692),(89,122607224619151),(91,16980287575),(92,9445881505704490549398),(94,76170886807767536089759877),(104,1139537711398584407),(106,572013781082062893),(115,117661972979867),(116,118207835963539),(120,14647097636781151133702),(125,981897982156111924),(127,25389877416323669033009156),(151,4026867737),(159,1335383),(162,15089819494548301324294),(163,342312608973602825),(170,2515281262251981731508037960171586),(179,815244451555451013),(182,1777731),(183,1126021967399051411),(186,9445872500154973249752),(187,7674638250120938897544),(191,5172482445883181336213251081650312),(193,8117549280517546090629),(199,83019436843093),(201,5839020054),(214,436871705521192977),(220,1013431976714248337),(221,15503909033),(222,1144041311294529686),(223,8302007723402040770693),(224,16913375373),(225,5704802357),(226,1482915),(228,17114497187),(233,1315075283132653572),(234,1315079681447600132),(244,810742502202318980),(247,1139538264241578153),(248,876630),(249,1324114368627269638),(251,1040433780048076967),(254,8560329705974398263431),(257,9076838540037728886919),(259,1035923583082487942),(261,2804215871770080878596),(263,1035947774888738918),(266,1335320),(269,972894631460651144),(271,33551491928950896100589612),(272,77077581330108894384767129),(280,53332488618009),(281,8523849838),(282,127008022667411),(283,3837386664484639416356),(284,37480611392548597437677612),(286,22541666254865),(288,127008023134361),(291,391835709247488007),(292,50583239294995),(293,68723637919785),(294,102266259734690),(302,8523161625),(317,1148557008301310114),(318,57179973738535),(332,68723436593188),(334,11953904537664255262724),(337,959366238378950809),(339,88253540411941717050294276),(345,1148541614467727558),(351,9408979015306290380975),(357,9335160511064610136211),(359,262471096758649569834780794900),(360,572024779621326918),(361,8117414157133347430533),(367,9335065931074389057742),(370,14765711573),(381,8523538457),(382,104465954029718),(386,1107989974287294614),(394,1013428677709955220),(395,1153060607593136290),(397,563003283896442905),(403,1108009767241474203),(404,68727664451629),(415,103915996954786),(417,139100905914530),(425,574470677118448066485179187353),(431,140200551743650),(433,1013431976446238880),(438,217710416355372),(443,80273342496835),(444,64381978300462753186365464),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(453,178125984538628),(466,1468220762757849094),(467,51682885181459),(469,14295441555),(475,8191327264457945718919),(478,1013430876732989604),(481,129755728085129),(483,554003234286264358),(486,8301863579623441465480),(496,76473118397796776538341508),(497,7969952820925654245509),(498,563000534983155748),(499,1013431976714764433),(501,8117549295912521187534),(502,3911169145425986117638),(503,1134991228871409788),(504,15053020595190753755202),(506,923326993851793540),(508,4685968447862754295870),(509,932334193106534532),(511,5608377720136916172824),(512,986377388634980484),(513,6510067753),(514,98531513050719486512644174),(520,1062973771169046661),(521,7969930297429825233041),(523,59380607877161),(524,1076480171736342663),(529,53332152991769),(537,436900846203305999),(539,307041169708493863709275947074),(540,1315079681447600137),(548,1148557008301646014),(553,2150175605558518084890695901216785),(569,1148507519203876884),(577,67623522172948),(578,981902380739747986),(585,1040455773166313638),(595,238713322386694149),(605,999917878962077846),(608,123709488226454),(623,727940178934465571109608914953),(624,124259109511332),(626,52232909922324),(627,127004935659667),(633,628947897159993720095716720790),(636,619039843447665090482360778939),(647,314468810091802611547632033836),(648,3837314625581896466439),(649,9076838540038265708710),(677,631419546256445733528854118550),(678,12617949353),(682,7859141737247440674941),(691,468418345805676589),(695,572024230200721468),(697,4026736657),(703,2251609936497483573855380341899308),(705,72241619747717941724569760),(713,1013430876867518624),(718,619027450555899340452879679642),(725,1135034664614199460),(733,968378385436033174),(738,1071984270166769830),(752,382835107532316694),(754,6789217066326187851929),(755,4160954385),(756,7932928706945544798356),(757,1135034664614461636),(761,1639378441399271468),(764,1017926228882333860),(766,138554371571884),(773,37782953658532082238308398),(775,906210193905181372407999758382),(778,9445746396616225120463),(780,139654017630414),(781,131407076245678),(782,139654017433774),(783,1819512527735136288),(799,1130522268155822230),(802,999917878962077875),(807,1013430876732317721),(819,4612240021110173220910),(821,77078355868178354717065241),(822,3911115110478942609412),(828,1144052860663316666),(835,1139514621721690274),(837,1044942874078519316),(838,9076766462650535428249),(839,9335047913926496157736),(841,11275468849),(842,68726724976693),(847,6510051369),(860,3837386685927398170694),(861,13825794191),(867,109407917236306),(868,77078356088885531173904590),(869,123709890871443),(870,1787965337157812228),(871,127556503052325),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(877,8389484597),(878,3252489),(879,3350793),(880,3318029),(881,139102718173331),(882,534845714200535078296043438132),(884,59380607868976),(886,144128933447737351),(887,3318043),(888,3350811),(890,3252517),(891,16980025513),(893,3350821),(894,84122639843412),(895,9408668239440653861014),(896,3252519),(897,1139542110183596194),(898,30830043577577798159613956),(900,1769972931565568044),(901,1787960941393371154),(902,1783483730447679532),(903,1148557008704381135),(904,1819512527466643500),(905,1842030525603495980),(906,101167217795220),(907,9076694405056497369223),(908,69827176136751),(909,468430992672219143),(910,3350845),(911,5838675988),(912,9408668237791386419350),(913,3252549),(915,3318085),(916,69826236973103),(917,139102583685172),(919,3252551),(920,120960574849177),(921,3318087),(923,14942340130748496445506),(924,972895731307823239),(925,14610298737421724516418),(926,14765695129),(927,126455917649972),(928,9297848144166145523836),(929,1139540463131001020),(930,4026925081),(932,70125667413868634723508306),(933,15839076485),(934,1139490979067232343),(935,262470492037476332793527484460),(936,968375086901174407),(937,80273342496875),(938,756685010740740136),(940,12148088980),(941,37480722203628425615786028),(943,954843394345042004),(945,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,1035908187637710950),(949,684627416702812184),(950,1008886589873487968),(951,810728206269186100),(953,1013422626436186257),(954,1148541615004549255),(958,1040432680335081608),(963,1012666085185398941849200246788),(966,8523825199),(970,99517144965267),(971,54429382639636),(977,105009736286231),(980,1108009217821393103),(982,7969961822626411495577),(984,1013402835629580436),(985,138549807710341),(988,385041),(990,123709487784071),(992,572014334193418278),(994,1044958823038181538),(996,8117540287062857785477),(997,1139534415213011092),(999,572025877991931983),(1000,1013428677710069908),(1002,8388976672),(1006,2150098844208105591415719610859524),(1012,126455112343654),(1016,2150098844208105591415721020260358),(1022,68725651497020),(1026,887298197302730884),(1028,1044962122311188646),(1030,70126220694607953212260484),(1032,8043748802220791185540),(1033,981901280825409620),(1034,68725584339004),(1035,120960574496916),(1036,77380661294714143345311906),(1038,7859069664260307075112),(1040,14942340133497879494722),(1045,3136216737647807332357),(1051,6510313559),(1056,22541666271249),(1060,57177356402696),(1064,98967322140813),(1066,8275485590897981956027835883208736),(1069,846777897163497605),(1070,69827377741886),(1071,51682885672982),(1072,68725181653069),(1073,4787208281858330549579496553808040),(1074,382838957635182617),(1075,9408812373322977894598),(1076,139653480439977),(1077,69827176489022),(1078,103366241099924),(1079,1819524075560017952),(1080,1153061708313116883),(1081,8117549265121833009292),(1082,51682885394454),(1083,117111948386457),(1084,74356280539201229489848452),(1085,9408839395470833500310),(1086,972894631594459269),(1087,118211795656837),(1088,15503892644),(1089,981897982156013608),(1090,53332152623124),(1091,119307280056404),(1092,60480052396080),(1093,119307280056406),(1094,7932847631706153353351),(1095,129757540286633),(1096,77380587633858430155210914),(1097,9076843046387410722982),(1098,8338612924540942352408),(1099,123706870472837),(1100,972895731106496665),(1101,1013428677710069965),(1102,2535563671855448907461402672087084),(1103,981899629007347752),(1104,77078319285472674971369662),(1105,1148541614467235975),(1106,1148557008301686972),(1107,626473224678572532830096982048),(1108,9335034403677772824780),(1109,262470492037476332793191841836),(1110,9076770979995400183955),(1111,968383332164452484),(1112,9408699764637844127892),(1114,1148522370933604502),(1115,1153060609606820021),(1116,12818186272),(1117,84122639433780),(1118,9335047913926496256052),(1119,101715093651496),(1120,1044953874564694152),(1121,123314344747336649321168962),(1122,139100570427540),(1123,126454038601752),(1124,71939609662750368669941926),(1125,9076770979995400429718),(1127,47834460618772),(1128,8302007694811517321352),(1129,69825498669118),(1130,116010826121366),(1131,9335052421375286984858),(1132,3910993494594889752580),(1133,382843355748802580),(1134,968375086901149846),(1135,65289927250955563173068932),(1136,1143998428126150782),(1137,118761551708308),(1138,32038969473756369778688004),(1139,1044959372391325892),(1140,1148557009174143191),(1142,4026867744),(1143,14905446626656480796713),(1144,6510329948),(1145,743151116342337574),(1146,8523218976),(1147,8389492795),(1148,9445881522749001547998),(1149,6107619353),(1150,262474421489161483201370275844),(1151,8707908162155446968402),(1152,9445872500154771898583),(1153,123709689569415),(1154,69823657410009289765077124),(1155,14966317181),(1156,101167217803412),(1157,572010484829143110),(1158,69825498578969),(1159,139103792021709),(1160,116011832107030),(1161,139654017376430),(1162,9408947487359716966578),(1163,1126026915603955899),(1164,123314344747336099095494722),(1165,495453140125351953),(1166,129755526799524),(1167,69827377856604),(1168,5132058759699407531524040141357188),(1169,69827377725500),(1170,8560118005452541853829),(1171,4161085472),(1172,1148555905367113890),(1173,8389607469),(1174,53332622385169),(1175,515045322516465976012119801990),(1176,114905475416096),(1178,69825498677280),(1179,436871705521209361),(1180,68727664771125),(1181,65894242622850079749456006),(1182,8707881124070914588813),(1183,1035926878865449012),(1184,81919790981188),(1185,103366442524836),(1186,274854124593013465284138573829),(1187,12349513901),(1188,67623992074260),(1189,563000536660877337),(1190,54407860551667615931891737),(1191,9408965512754617892927),(1193,68725651431484),(1194,563000536661000252),(1195,828761849185280148),(1196,382835108740366361),(1197,127008694296791),(1198,1139548159443697837),(1199,9408884439714182652111),(1200,108307600261140),(1201,9076626837864524267571),(1202,9408979015306290307234),(1203,121502545084448),(1204,122602056810528),(1205,1842030525804879918),(1206,53327991848968),(1207,9445881522749001547966),(1208,120960574963865),(1209,972894631594459229),(1210,8523317280),(1211,139652338819167),(1212,1044959372659425413),(1213,8560329700476303057032),(1214,53332153073696),(1215,563000534983155732),(1216,968382232652865668),(1217,123709823819986),(1218,1126035161941188755),(1219,122060220833945),(1220,53199193175658590463164552),(1221,1135011022027194523),(1222,631419546256333135840313393314),(1223,32988100558865),(1224,828761849185075333),(1225,12818186265),(1228,1677901832),(1229,972895731307806868),(1230,17593863946245),(1231,810732054760554512),(1232,123707206213785),(1233,495453140528291910),(1234,5192928283521803164900275335512086),(1235,69827176489054),(1236,117657945956485),(1237,140203236073607),(1238,74357239914028594649227462),(1239,1148538315932745878),(1240,15503892517),(1241,118761685827731),(1242,10773137257317103992836),(1243,69521019982594984262156422),(1244,130857454854319),(1245,4161011729),(1246,70125667260755597067354244),(1247,1153060608667295932),(1248,65288783476258500376731781),(1249,423386198426673174),(1250,59380608016401),(1251,9445872500154570481824),(1253,609136019573626444637395026073),(1254,972878685320454277),(1255,1144052858179518559),(1256,16980025497),(1257,562979093835259945),(1258,9076811516241478590614),(1259,860289795288826018),(1261,9408654722043426816135),(1262,1035944471051493460),(1263,9076843046387410083975),(1264,972894631259168916),(1265,8523669598),(1266,959381081181716551),(1267,1010196854899879905402200621122),(1268,9408852906269715513494),(1270,1040432680938946695),(1271,9372053976120003051668),(1272,609133602681357510002217107588),(1273,1107986675551035542),(1274,1040435979876737174),(1275,8560329700476370092167),(1276,9408852906269715611798),(1277,572016533284118576),(1278,9408965512753543241791),(1279,851279296895164548),(1280,9408965508355497230498),(1281,8117414159882596286597),(1282,1139531664621265005),(1283,684626311486185496),(1284,9335065929974743187604),(1285,130306154496048),(1286,8523849815),(1287,138004548583588),(1288,4361203391989789400602839052197981),(1289,7231862348606625349765),(1290,25692699171557777468342276),(1291,756688860172288040),(1292,1008890439170834528),(1293,4161241133),(1294,468396903651024913),(1295,135252682408099),(1296,9445881522749001416894),(1297,752191854459879465),(1298,15053020599039849799746),(1299,7822234720708013883476),(1300,1010197459510404199903207759938),(1301,37480722275684918933962796),(1302,53332488708128),(1303,8560329674634894262425),(1304,6789217068524472270909),(1305,9408979023553500029150),(1306,69825968529475),(1307,572010485097603104),(1308,47833453633555),(1309,53332421550112),(1310,46731391868947),(1311,68723637919792),(1312,2150158270771006118244577152737324),(1313,1148536666665402575),(1314,139103254085719),(1315,1144034165945630846),(1316,936845490254913669),(1317,68726725247029),(1318,77380587633858424718819408),(1319,572014334193713222),(1320,53332488593440),(1321,14647097636780345917465),(1322,563003285440167968),(1323,16912310332),(1324,123315045840711638001000514),(1325,8389484636),(1326,120960709206164),(1327,120960709206197),(1328,68725651243067),(1329,9408965508355497582782),(1330,69827176046639),(1331,77078356160943125211873442),(1332,69825296998447),(1333,103366241058964),(1334,127008492937429),(1335,1108007568553975958),(1336,32038858743756181790359570),(1337,468430990793400358),(1338,1135025313731870844),(1339,1148557008368713906),(1340,68725651120160),(1341,8389361723),(1342,382828510462550021),(1343,3837386691975785865248),(1344,168797668150216573936684183442075429158916),(1345,1324083581899038729),(1346,1148557007630540963),(1347,8523595835),(1348,15973802199),(1349,12819341344),(1350,1108013067185733795),(1352,572024229395554336),(1353,69827377455136),(1354,108312969494662),(1355,8389091360),(1356,8560257638483614703761),(1357,127008023158934),(1358,990909030104334517),(1359,9408843898519966613556),(1360,628947897418293169825456177318),(1361,3221610528),(1362,69826370846779),(1363,633902378470293669816945049762),(1364,14905541226988136898592),(1365,12147957893),(1366,123709890871459),(1367,981902380337037398),(1368,9408947493957323702462),(1369,118761551470739),(1370,118761685926023),(1371,8560329700476840444040),(1372,1144052852139499615),(1374,122408425186410819356295234),(1375,1139534964297597092),(1376,563003286044188704),(1379,123314344747335549675126816),(1380,66498779337645340180627590),(1382,68726725247067),(1383,68722698330144),(1384,70125962651884296510505096),(1385,1044953874766020741),(1386,1819524075560075296),(1387,77380661420849021262217422),(1388,1144052860663341242),(1389,122060287959175),(1390,999917325045055623),(1391,69827377872990),(1392,121502545141785),(1393,9076843046387410583687),(1397,32988368936977),(1398,53331683303456),(1401,1148538315999994054),(1402,68727664902197),(1403,101166210342935),(1404,1044962121438535813),(1405,1134990677303287831),(1406,67623992074276),(1408,74356907728499735010640007),(1409,9076798002144061571225),(1410,468400752277233669),(1412,7785255666367503343748),(1413,69825901346878),(1414,8523669601),(1416,1135008823070654488),(1417,135805256892580),(1418,53332488675408),(1419,51683154124822),(1420,6510272592),(1421,959367887847833733),(1422,9076770979996407218326),(1423,815243901531111464),(1424,120960776315028),(1426,131407076384942),(1427,74357424264358696855126184),(1428,69825297277007),(1429,65894242622850078675615876),(1430,1139548160517742780),(1431,101167217918085),(1432,1144006670839177256),(1433,123709823819924),(1434,1035925232349929606),(1437,563003285842878496),(1438,69827377872958),(1439,307042379040141845761037533250),(1440,1126035162276708530),(1441,139654017433777),(1442,990910679573217413),(1443,68725986992195),(1444,1148557009039925468),(1445,6510329873),(1446,120960776315013),(1447,9408614189647384486038),(1449,7969822190145161576583),(1450,1148545463832297679),(1452,1040435979876712614),(1453,127558516908165),(1454,66498963782546636447826053),(1455,876585),(1456,12148088853),(1457,47834460635158),(1458,972891882009985157),(1459,8523368657784919343254),(1460,8560239617486827618436),(1461,1148517421923115158),(1463,1139548160517644476),(1464,92369178140696),(1465,139649252049001),(1466,129757943079076),(1467,9076770979996205965462),(1468,1153060607593390268),(1469,972894631594926228),(1470,53332622934041),(1471,34087612186641),(1472,1076417492459208774),(1473,4161142809),(1474,8302007727800557535380),(1475,9076798002144061571207),(1478,262470492037476332793191866412),(1479,81917643235378),(1481,633902378359595160180791853078),(1483,7859123705255805616180),(1484,69826371051545),(1485,15101239444),(1487,69826236964912),(1488,69827377815614),(1489,15101304899),(1491,81919455436868),(1492,120960574726297),(1493,990910679572709523),(1494,8302007728900203028615),(1495,118761551200403),(1496,127006747730084),(1498,88859885128367218314510342),(1499,15503769769),(1500,972891882010124421),(1501,7969930297429825101957),(1502,60480119504937),(1503,68723033915428),(1504,7181320242),(1505,3763487110841554223108),(1506,4161241129),(1508,118761685950612),(1509,8228220748206714683528),(1510,65289927291495658212761735),(1511,9076798003793396162710),(1512,8523317273),(1513,53332488675353),(1514,8523218961),(1515,6510067729),(1516,981897982155882520),(1517,7969961814927749488775),(1519,8302007711854148894856),(1520,815235105438089240),(1521,2150175605558518084890695901233196),(1522,1143993478645817377),(1523,631419546256495266526410383522),(1524,2576128491667288936085707345477676),(1525,98967321649204),(1526,6789122479188201341073),(1527,1013431976379072665),(1528,15503532165),(1529,16040902799),(1530,1468229559052197894),(1531,1022438075987951764),(1532,1148541614467629209),(1533,5838675976),(1534,120960574963860),(1535,122609573044256),(1536,34088014913568),(1537,32989308690452),(1538,53332622811168),(1539,7859069662060277170216),(1540,8301863583471933505684),(1542,1135008822265348120),(1544,950360688592978068),(1545,53332018831392),(1546,1139538264241643693),(1547,14430150804),(1548,77078319285480922248118494),(1549,1139548151658323985),(1551,572025879065796695),(1552,572025879535558743),(1553,1144037465621504206),(1554,117112082473108),(1556,15503532103),(1557,6912925781),(1558,8523726942),(1559,959350293513273368),(1560,1148522370530853014),(1561,51682885648391),(1562,77682819007700594703638610),(1563,5839167529),(1564,69822142816288),(1565,19948751844240868136501252),(1567,29140078370836),(1568,32038674249289998237229062),(1569,1008926177124515936),(1571,9408852910117267636248),(1572,122060287959187),(1573,7969952822025636069509),(1574,1067474069577007252),(1575,1107985025880760470),(1576,572024230133956687),(1577,29140078297108),(1578,14647012045846229434372),(1579,103366241099940),(1580,7932820611758193541265),(1581,77380661434359820144066734),(1582,119687567288493311217205314),(1584,1819512527668027438),(1585,68725987065941),(1587,120960574496901),(1588,9076870067985174806697),(1589,15973802153),(1590,563003285440184340),(1591,140754468946125),(1592,129757876076757),(1593,617050326775963686),(1594,2150145887743171632728848044654617),(1595,1139534963693428900),(1596,12818284576),(1598,7969822190145161552008),(1599,37480722203630075017445420),(1600,572014334193565744),(1601,53332488167441),(1602,13745371881480),(1603,69825901289497),(1604,1044949476047913093),(1605,4026925103),(1606,14610298719827592052777),(1607,4612109407376003186714),(1608,2150158272886700134584117446836249),(1609,391835709717291015),(1610,563017031013433421),(1611,2150158270771006118239079124811820),(1614,1639378441399410732),(1615,8301971678658546483336),(1617,2535563670948496279326199804018734),(1619,549493036447842323),(1621,1153060607928680610),(1623,7969961814928219381896),(1624,534850247008244319655849689222),(1625,8523218969),(1626,69827377856572),(1628,8264952076524132671509),(1629,140203303690415),(1630,16980222097),(1631,97318457409577),(1632,53330475089945),(1633,68726725238869),(1636,31434026881047496004640776),(1637,69827377766453),(1638,572010485164728400),(1643,8523726907),(1644,8523669591),(1646,495453137709432877),(1647,68726725271643),(1648,8302034753247350358161),(1649,123709689569413),(1650,262472608100405034161413668908),(1651,15089828501747556081668),(1652,563003286044188697),(1653,14430150749),(1654,16980304085),(1655,238718270792957957),(1656,123315045764145496331927584),(1657,77077581330112742876848290),(1658,65287897906426778783719557),(1659,4685968447862754230310),(1660,108307734503444),(1661,224857241894961),(1662,1035920283473354776),(1663,2150158270771006118243477641109550),(1664,69827377815646),(1665,77077581330115491655917730),(1668,119861063303365),(1670,53330475188249),(1672,252569087675446006927650267140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131423980eb0fa1 0x85423c802d0f86 0x72454287d3066e 0x7143b7813f0ece) (w 0x72600d8011002e 0x260a0e5c0490295 0xcdc5e843d18a2a 0x1dbc0e487d708e7)) (q (w 0x6c0088215038a 0x164c49741c5802e 0x14ac2348097036e 0xa54156801f0f56) (w 0x68465983591376 0x1d9c01687c30486 0x8540e487d7027e 0x1f4c00b801b0022))) (q (q (w 0xe0c5f74011838a 0x278c3b440178022 0x14dc09c84bf0cb6 0x6845ec84cd002e) (w 0xfd41fd83830802 0x9ea00bc011070a 0x1d942af86c9057e 0x5e00883fb002e)) (q (w 0x1334016c1a10ed5 0x1da45d08764827f 0x4fc25c865b0cae 0x1d8c00883850706) (w 0x21743b2413f802e 0x1d8c09f85370abe 0x6a46214017802e 0xfd41fd8401002e)))) (q (q (q (w 0xd643b240178022 0x2fe40164017802e 0x100400b81a91886 0x441fa83fb0706) (w 0xe0c1c282b2802f 0x2ffc1eb402d8022 0x19ac3b7413f8972 0x1bdc3b741c58bc2)) (q (w 0x114428088ab065e 0x130c29b857b0aee 0x133c3b581c50242 0x1d4c04b8c13027e) (w 0xe141c1838106ee 0x2f5c00f83710cae 0xab43aa829f0552 0xb4621801706e6))) (q (q (w 0x4420083f507f6 0x113c2638412827f 0xe0417284ff0afa 0xb462180170706) (w 0x4420083f507f6 0x2f5c00f813f0ebe 0x5c1b982ad0eaa 0xfd41fd802d1886)) (q (w 0x12fa09fc0110802 0x441c28383098e 0x4e426784be838b 0x72600883850706) (w 0x310c09f831b0ec5 0x10041fa83fb005a 0x15343aa413f8022 0xdc41b9832d055a))))) (q (q (q (q (w 0x7243b5813f0ede 0x2b1a09fc657002e 0xd441aa87131476 0xddc3a98a110faa) (w 0xfec621813f0702 0x5c016840107ea 0x90e263875f0022 0x1d8a13dc2c114ed)) (q (w 0xe1c1c2827b0486 0x25a425c42438022 0x9ec3b18a110486 0xe141c18381070e) (w 0xb46218657002e 0x4420083f507f6 0x195c26389f08487 0x17843af427b8022))) (q (q (w 0x90c3b7801704f6 0x3dc24f875e84f7 0x9ec25b814901d6 0x5c1c283810242) (w 0x9ee121876f0022 0x314c2bd8a3b19c9 0x1d4c0e2875f01ee 0xb4621801706ee)) (q (w 0x1dbc20083f507f6 0xd541a885370486 0xe141c1827b0986 0xb609f86570022) (w 0x1daa09fc6570391 0x31a2016c13f005a 0x2c2c35387690bfe 0x1d540088383070e)))) (q (q (q (w 0x310a09fc373055a 0x14dc4f885490996 0x441fa83fb0802 0x71632f802d0eca) (w 0x5c0e28359027d 0x5e32f802d0eca 0xb607780f50da5 0x170c2df828d0c39)) (q (w 0x1cec3978404827f 0x7262fe85a4838b 0x2c3af86fd11c5 0x5c55783850ba2) (w 0x4420083f507f6 0x1d7c29289828487 0x2abc1c285d10016 0x10041fa83fb002e))) (q (q (w 0x1354121427b8022 0x2abc2e8800b0ebe 0x10041fa83fb002e 0xe0424d42438022) (w 0x1744005875f070a 0xfd41fd8017155e 0x1dac57080110802 0x310c00b8aaf0486)) (q (w 0x10041fa83fb04f6 0x2b845fe42bf8022 0x1d7c13d8c43070a 0x174400b8aaf0016) (w 0xfec20082430ed6 0x5da1bbc01107ea 0x8ec12f8177816a 0x5da209c8630b4a)))))) (q (q (q (q (q (w 0x104c2fe82630476 0x7c2f583cf07a6 0xddc0758497035a 0x1d7c121876b057e) (w 0x310c3a685d10016 0xe041c3820904f6 0x100400b8aaf070a 0xb3400883f507f6)) (q (w 0x17643a685ea82ef 0x5c5578381070e 0x441fa83fb0802 0x5de0bb8755035b) (w 0x127a121c4ff1539 0x1d7c1c28381023a 0x2f4c3b5427b8016 0x2abc26884d51886))) (q (q (w 0xfd41fd8401002e 0x5dc3b7827b0022 0x5c557800b0ebe 0x4420083f507f6) (w 0x2c121875e84f7 0x2abc1c2838104f6 0xfd41fd8401002e 0x17440bb876f0022)) (q (w 0xc520bbc1ad0eaa 0x15645c341ad89a6 0x9ee31984ac8487 0xafe18481f90445) (w 0xf620bac6bf02e9 0x239c2f5431588ca 0xf621c3c3d506ef 0x10740f483cf8066)))) (q (q (q (w 0xf4e2f5859f04d2 0xfd608181130ecd 0x1d9a200c13513b5 0xf32209c131026a) (w 0x2343b343cd821e 0x4c0bb44978102 0x118c481801d096f 0x176e0d8898e8b27)) (q (w 0x19ae15581a506e9 0x1bde2308467148d 0x1f2237ec50b0af9 0x1104061403f807e) (w 0x16542f54441819a 0x2ad408487648e0f 0x305c01d84c708f2 0x110c684403b905e))) (q (q (w 0x11e448284bf09d6 0x111c25c47258cb6 0x12ea39ac65b0b7e 0x4a3a6c445088e) (w 0x26b23a9c52f0a3a 0x4a3b4c65b076a 0xfe01f85210a2a 0xdd23dac30f0bd1)) (q (w 0x15da3dbc25b04aa 0x1f2642287c792ee 0x5ea3e6c5951011 0x5ca3e8c0d901be) (w 0x1c7a0b9c18509e2 0x9e438886d301a6 0x8340398b830632 0x207c42985110426))))) (q (q (q (q (w 0xab418cc63b039a 0x24ac2e8803b1076 0x20ec41780b710ae 0x21d2278c6350076) (w 0x1c44369812b1042 0x1edc1ba837104ea 0xf9407984150342 0xcdc15e82bb05b6)) (q (w 0x13c43f681df1002 0x215c0e6881f10a6 0xec41d882f016e 0x494069814889e3) (w 0xa5c1b5870d0e16 0x34c5b9831881a7 0x200408e886d0fda 0x2bd419683390662))) (q (q (w 0x214c31a84f10d06 0x20ec41780b710ae 0x16b421140d38076 0x2114236863d07da) (w 0x1c45c18b3317fa 0x214c5b98213041a 0x47443687ed0672 0x7345df8801065a)) (q (w 0x1a0427f80b710ae 0x20ec05b885701a6 0x211214bc82f0076 0x19f441b83199736) (w 0x2efc400811d052e 0x2dc42b81cd01a6 0x1d14417803b1076 0xc660d78318852f)))) (q (q (q (w 0xdd4422867f106d 0x2dc42b83191736 0x200414b811d1076 0x215c0e680d3177e) (w 0xec41d882f016e 0xa5c15687ec852f 0x34c5df880103be 0x20bc05b8857039a)) (q (w 0x1d92069c03b1076 0x57a14bc3ab0106 0x14943e4431991c2 0x34c3d3873d09fe) (w 0xc621b5c82f0076 0x155218cc11109a6 0xc84132834d05c2 0x67442b817d030a))) (q (q (w 0x211201bc0370222 0xdc29283218352 0xc641904037816e 0xa5c41d8037033a) (w 0x20ec06987a7006e 0xde1b5882f0076 0xee0be898b0309 0x1a2a069c559179d)) (q (w 0x2c46785c90712 0xc6628e849c852f 0x6b2190c39d1425 0x94416d41ad8222) (w 0x6945bf434d84a6 0xfb61b6837286d7 0x13c628488610af9 0x4a288c133097d))))))) (q (q (q (q (q (q (w 0x7da2aac8110752 0x7bc289876f0596 0x16545f881fd0cb6 0x7de2e48beb0e7e) (w 0x13ac21e841b01f5 0xb2e06c8c1683fb 0x2d721ccc3991709 0x57a289c3f70a52)) (q (w 0xa4c05a467d821a 0xe7c46583068527 0x1c2e2d985b103d6 0x7166098a7f0389) (w 0x1cf609e813b0edd 0x23fa3a2cad30edd 0x22723e4c4c30c9a 0xeec39c47d586b6))) (q (q (w 0x1f5e02d83848e73 0x194a408c1a70af9 0x36406d84bd09ea 0x1c94070865281b7) (w 0x36c24e849f09de 0x3c2ca865b08f2 0x2d142758a6c81b7 0x1ebc06d87390ede)) (q (w 0x174c2cf40db88f2 0x3ec684849b084a 0x36e2ca847901b6 0x36c1da85d30e69) (w 0x36e263859508f2 0x22fa277ca9f10f5 0x19ec3d947258412 0x1cd607582ad0fb2)))) (q (q (q (w 0x652149c44b0525 0x235c455816906a2 0x304c2bd85370a8e 0x1fdc26d847f0a3e) (w 0x117c232846901f6 0x1cd43ff80c7089e 0x49c0228149013a 0xa543fd87ef1876)) (q (w 0x1de404b829f0552 0x28f415687d90562 0x843f987930342 0x15ec2a383f082d3) (w 0x3ec3fb84db1826 0x113c22f846508d2 0x49c04e86d5018e 0x841498169029a))) (q (q (w 0xa543fd87ef001a 0x1f641588779012e 0x1e4c0d08a3d055a 0x2c3f941698fe6) (w 0x69c4b347358fea 0x117422f87f70ef2 0x147c07d4739889e 0x2c0a39cc7390836)) (q (w 0x7dc39548538cbe 0x1fdc27f893083ef 0x218e0d1879290b3 0x214a42cc7f710b2) (w 0x2edc5f5486d899e 0x2034044846a9167 0x2fac0fd84e70442 0x17243d788b30766))))) (q (q (q (q (w 0x2aa044c73f0836 0x12a442f802b00a2 0x333443687f48157 0x13fc22780891002) (w 0x13b442c87f703fa 0x1ce420d853507fa 0x117428c80fa8113 0x226044841b0443)) (q (w 0x139e22e895b01f5 0x106c2e483930e0d 0x22639f80890e72 0x21b2383c44f1629) (w 0x7f43d7855509da 0x4e425d44ed8836 0x7f60fe84cf09da 0x1e4c27f844f0461))) (q (q (w 0x8843fb41fd83fa 0x219a0fec41b03fa 0x1c1c3fa422190e2 0x1fda276c4ff03fa) (w 0x2c3f984ed0a4a 0x22604481fd0fea 0x7f621f843b0441 0x30b2110c60107f1)) (q (w 0x164461a43f98a92 0xac33644ed8c6e 0x17fc544893e8057 0x1ac090896c8e0f) (w 0x2a643c983dd0976 0x15245be47398e56 0x122c015848c901b 0x1c2c09c88628057)))) (q (q (q (w 0x19a41a7865f038a 0x1fcc4d386a70c62 0x1cac25287fb0fde 0x22f4172470b83ee) (w 0x15b401548598e56 0x304c0e28b3f0c6e 0x7143188a910d42 0xfe43fb402b946e)) (q (w 0x194a431c72b0996 0x11fc438c9af05ee 0x184448788b381f6 0x2a242ca85d30b86) (w 0x19bc3958657075e 0x19bc32b88b29197 0xbdc26148b38e56 0xe41c248cd8ca2))) (q (q (w 0x8740fc80c70b46 0x22d41888219042e 0x81a01ccbf30d56 0x113411d81ef015e) (w 0x1f22057c66f1402 0x22441af84ff0bee 0x2bc146803918b6 0x23343298481096a)) (q (w 0x22cc22f866f0cae 0x16cc2db8637073e 0x131c3f987af03d6 0x1fdc3378c1b0ef2) (w 0x1fe40fb84cf0996 0x1cac4878a9f1196 0x282a01cc8631002 0x1af41ec859f02d2)))))) (q (q (q (q (q (w 0x5dc03582f5072e 0x4ec09e814d0ca6 0x6bc2638121096a 0x133c26587f70f26) (w 0x2a7c337865703ee 0xd7a057c72b121e 0x23542dd831103de 0x1ebc05784c30ca2)) (q (w 0x243c54f8657099e 0xe443188010e56 0x248401a87d8815f 0x18ac0728295055a) (w 0x194c27685ed09fa 0x15542d88ad70b3e 0xea41d883c10966 0x2a7c01c80af073e))) (q (q (w 0x131c3f987af121e 0x19bc395865703ee 0x218c40088cb0ff2 0x164451d81c4806b) (w 0x1fcc25287fb0fde 0x1fdc3c981af098e 0x7dc39584cf0996 0x218c40088cb0ff2)) (q (w 0x28ac0e682368073 0xc4c2f687b70b4a 0xab4476862b06e6 0xd42ec83cb0fb2) (w 0x200446587f90072 0x7dc60987fb10c6 0x1fcc2678793035e 0x1cac26587f7098e)))) (q (q (q (w 0x17dc50040358cf6 0x188c11884ff0d32 0xd3c6868cc1065a 0x1de465e8a9f0d7a) (w 0x200432b866f1836 0x1e4c01a85ff0e0e 0x1ebc26584cf0fee 0x280201ac1f70e56)) (q (w 0x1ebc2fa85f7153e 0x17fc38388010cde 0x2a2c34c40398e56 0x15f429b84ff0d7a) (w 0x25a2057c66f0af6 0xd3c3a186bd09fe 0x188c1ba8373065a 0x19bc32b8039015e))) (q (q (w 0x1c1c40088e90fee 0x1fdc0d4872b0bfe 0x17fc383880111d2 0x290c45e40398e56) (w 0xd4395847905ca 0x147c65e80fa815f 0x7dc3378c1b0ef2 0x31e01a872b1486)) (q (w 0x16c42c882f50ca5 0x13bc35e84b9073e 0xe401a8cbd153e 0x306c3bc872b0cae) (w 0x7dc46587f90cde 0x71620187d881cb 0x117c39c834f0bb2 0x2a7c07d85550d7a))))) (q (q (q (q (w 0x1de432b80350f5e 0x11fc0fb866f1836 0x1de465e872b01ca 0x3960fb866f1836) (w 0x1f5a0f7ccbd0ef1 0x2a7c2aa83d70116 0x1204245838903de 0x22428f80c708da)) (q (w 0xd439587af09fe 0x19bc60d87790fe6 0x5da063c1f7015e 0x1cac045805b1892) (w 0x19bc60d8779006a 0x1edc3ad41ef83ee 0x18ac22a8451033a 0xa1c1568bbd0196))) (q (q (w 0x176430d84db0fb2 0xf5c1ef83a90aaa 0xe401a87af0fde 0x7dc3378c1b0ef2) (w 0x7bc46580e517e6 0x7be33d872b153e 0x18dc25c839f0b61 0x5a4316421788da)) (q (w 0xe5c0f7886d089e 0x155423f816f0ede 0x39433787af0762 0x7dc01c8a9f018e) (w 0x1d0a057c0af0e56 0x7bc39c83430b32 0x2bcc07d845f0c2e 0xd43d78a9f015e)))) (q (q (q (w 0x306c3bc856b0e56 0x31c07281f70cde 0x19bc60d8779197a 0xa4465540af83ee) (w 0x1fdc47484490d7e 0x2be39587af015e 0x16542e9828d0b85 0x186430e865b075e)) (q (w 0x39604183d6818f 0x174c1c9870b0ff1 0x1de44cf8a9907ae 0xd439585491696) (w 0xd605788010072 0x18b43188571134d 0x8842d8802b06d2 0xebc42c87f90fe6))) (q (q (w 0x1fec3f7839f0752 0xe40fb872b094a 0xae33d80af1002 0x119407d86711499) (w 0x113c044877908be 0x7dc2a480351696 0x2bc36188010072 0x2cfa015c7f70056)) (q (w 0x18a429d8545082a 0xd63f782310af6 0x1a5c39b832d15a9 0x1a8427f86610cd2) (w 0x115422885490aee 0xac3c981af006a 0x1fec3f787f70d86 0x2bc400803903ee)))))))) (q (q (q (q (q (q (q (w 0xd64110402b8cf6 0xd61cf83af0ff2 0x2a94154829f0471 0x1e4c1ac8bd11966) (w 0x30b429b803517de 0xe405788010056 0x7dc33d872b0ff6 0xd62af86c88057)) (q (w 0x162201cc08f1611 0x2d9a057c58d0112 0x4ec18141698776 0x2ff20b7c65f0592) (w 0x24920f7c47d0212 0x131c55a41f78122 0x22ec24f421988f2 0x195c5bb84871a12))) (q (q (w 0x11e4264887b0ac6 0x444468421d8272 0x261c29b885c846f 0x87610e880106b2) (w 0x87417ac02b0ffd 0xda608d8b96843b 0xf2e2638bc90432 0x127224fc67515ad)) (q (w 0x11e4263821906d2 0xd54651421989fe 0x6bc54b8cc106ea 0x12763378aa686d3) (w 0xda2259c1b70b0d 0xa4430e44b5971a 0xe544c08a9a89db 0x3c086851289df)))) (q (q (q (w 0x115c04d44fd836a 0x1b8405480bf0176 0xd441b687110d9a 0x26e0d282b106aa) (w 0x1d7a054c42d0d71 0x275a05dc1350262 0x88c05fc31f04c2 0x24ac31a89d284c3)) (q (w 0x14ee49e842888af 0x1516091812711c9 0x1b422b8c12318a9 0x200a2c4c35506a2) (w 0x2b8a2ccc81b016e 0x170230cc65d0766 0xb9c177835f09da 0x19a6160865d09f2))) (q (q (w 0xb0417382f30dad 0x26e414883068d2f 0x19a2350c65d0402 0x20241838445063e) (w 0x6c16085950cba 0x120423e8649047e 0xb9a334c0e301ba 0xc7e160831f05de)) (q (w 0x27d41a082e10b55 0x192411f859509f2 0xb86071848108fa 0xb8418f86690b81) (w 0xb862ca865d01ba 0xb843298929009d 0x6c32e85950582 0x16aa18fc23f048a))))) (q (q (q (q (w 0x1a5c06c89f505c6 0x19cc1918325063e 0x8fc1708653064e 0xb8616085950cba) (w 0x1684135810705d5 0x1654100824d03c6 0xb8e170801b0582 0xc1c32986af09d9)) (q (w 0x111416080d901ba 0x165417185c11012 0x9ac17540d98cba 0x7206ec1e30b42) (w 0x20ea135c90f0ce2 0xc7e4bb8adf095e 0xc7c4228a0d1061 0x20b45b18838863f))) (q (q (w 0xefc1e08585063e 0xfdc27a8ac90bd6 0x9ac360867915b2 0x48409d80e30ca6) (w 0x3741268cbb0d42 0xe7c22285ff01b2 0xb8417188090b82 0x165432e80150036)) (q (w 0x8141fd401b8582 0x2d6c43c85c3027e 0x6c16085950cba 0xee4350861c81b3) (w 0x81440485c100ca 0x9ae2ca82c10cba 0x9ac3af80a70ecd 0x16545ad83090036)))) (q (q (q (w 0xe0a053c01101b2 0x71c10280d996b6 0x165432e85c10b7e 0x1a1c2ce41c78036) (w 0x19bc309835f01ce 0x165460a80a714ee 0x2a52053c1c70582 0x17f42f585a10c32)) (q (w 0x24a4329848507ee 0x6c16085950cba 0x18641c040e7814e 0x78c06e85a3007a) (w 0x9ae00d82c10b2a 0x165410289131011 0xfec09f41c7838e 0x165432e81c70706))) (q (q (w 0x39e13580e70036 0x168c2d0839b0bf9 0x29c2ca80e703ce 0x19406c40a784d6) (w 0x29c10086a11012 0x4400d82c10b2a 0x168c4bc8380814f 0x8141c181e701b3)) (q (w 0x6c2ca85c10b7e 0x39e32e80a70022 0x36606c81e702ed 0x78c06e84950b45) (w 0x244c357835f0ca6 0x202403286a1060e 0xb042ca80d9040a 0x197405380110036)))))) (q (q (q (q (q (w 0xeec57140a781ce 0xd042fe40d98cba 0x2a541cd82eb0b42 0xf62ca8381007a) (w 0xf42d181e7002d 0x2a34100826b049a 0x6c160865d0b86 0xebc2ca80a701b2)) (q (w 0xe6c55f401b814e 0x327a01ec1e70026 0x46402040a788ce 0x79c1cd85a481b3) (w 0x39e296869881bb 0x27b209fc1e30bf1 0x1c844f741c7827a 0x5da135c2c112ae))) (q (q (w 0x1e6a083c1070232 0x1f82170c7990012 0x31da171c7df0012 0x1ac4183431f83c6) (w 0x174c00d43238b8e 0xc960d287828037 0xc9e48982450cf1 0xd062388505191d)) (q (w 0xcdc331856f15e9 0x41408a83fa8703 0x14542908882820b 0xde608583788737) (w 0x1a2413a840d1155 0x29e453d837506e2 0x191c33b8be68777 0xf062958a66877f)))) (q (q (q (w 0x19843188b810d79 0xdbc12a868287ef 0x9fc56f44858672 0xa3c059449590ba) (w 0x13b62e587e8851f 0x104a27ac5d515f1 0x156c0ba44138272 0xde608b837882eb)) (q (w 0x226a169c1b305a5 0x132c30a44f989a2 0x167632f868c8adf 0x1442121c47f0485) (w 0x15940fe45118902 0x8de269823683fb 0x144a2d5c5dd1455 0x46c190400f801e))) (q (q (w 0x139e23184e68643 0x552135c71504d5 0x296c1dd41558816 0x31414280b48777) (w 0x17443f540b5819a 0x144e2e5884a850b 0x103c0a5814716c5 0x51e467846f091a)) (q (w 0x217c00184350cd9 0x1ffa001cb63028e 0x2d620a3c7a501ee 0x21a430c838301c2) (w 0x16545db81bd03f6 0x33e434540e18022 0x6f600585c901ee 0x6f421ac01b17d5))))) (q (q (q (q (w 0x2c2768009050a 0x2c21a84ec8b7f 0x292c36783e4886b 0x170e19b83890912) (w 0x214401d82650309 0x704626803a84cb 0xf244de815e8077 0x156c00e81768383)) (q (w 0x161c3608b550eea 0xe3c1cb81c10b1e 0x13fc132803b0b4e 0xa5c07585c30916) (w 0x135c21a82cd036a 0xa142ca85bf16e2 0x2c2e4846f09da 0x1ec401dc0090022))) (q (q (w 0x1cfc14b85128383 0x5dc1c483db0766 0x3ac080810d119e 0x2c2e489a10382) (w 0xec04c84d70012 0x6c28941c1836a 0x1c7a132c00b0012 0x243d28265028e)) (q (w 0x4843d1830684cb 0x1dac25684a90592 0x7ec32e8619073e 0x1ecc19b8595176e) (w 0x11bc14b80eb01ee 0x704132800b0b92 0x231a14bc0090076 0x9940058297037a)))) (q (q (q (w 0x30a45b141bd8382 0x103c00142658076 0x2d84467848d09ca 0x2c42f82650e7e) (w 0x4a40de803b08de 0x231c00d87928007 0x6f40e0800b04cb 0xbac1c48ba68383)) (q (w 0xcb415c88471762 0x295c5e085cb03be 0x6f40e080030ff6 0x11bc004800b0076) (w 0xee19c8aea8007 0x22620dec01106bd 0x1a120e0c383070a 0x168a14bc66509ba))) (q (q (w 0x224a1e4c5d3072e 0x103e32d85950ba6 0x83a21ac1091755 0x2dc41344dd88ce) (w 0xb7c41344e58012 0x338216fc4e51066 0x20cc16f85bf8ab2 0xb7e29581b709ca)) (q (w 0x24419852b0b7d 0x118426e45bf836e 0x157465e820e89bb 0x14ac2df84dd0b0e) (w 0x132c0048833036e 0x161a26ec0091066 0x131416f84610aba 0x137441381b70a56))))))) (q (q (q (q (q (q (w 0xb7c05b883285bf 0x20ca16fc4dd104e 0x15bc10744dd89ca 0x13962958b78841f) (w 0x139419681a512e9 0xb7c3c2866f109a 0x14ac480820f18de 0x2f54426420f89ba)) (q (w 0x1e1410782b10d7e 0x83e26e84cb05be 0xb7e218842f15bd 0x16ea218cbf70b45) (w 0xcdc1ba44e5827a 0x11640d3897c8adf 0x1fac05b87de8b7f 0x9e413f85b68bbb))) (q (q (w 0x9fe047867c84f3 0x2d322fcc5cd13f5 0xd8c2aa46158a4a 0xf4623d83d08ca7) (w 0x199600181391071 0x141c3668c5d0e91 0x494095806b004e 0xe240a4814f091a)) (q (w 0x11bc40d884f119e 0x121c0a084d90b92 0xc421800b094a 0x10b42808a80824b) (w 0x15ec42f857700a2 0x206c42784a9180a 0x3d4001884308de 0x1e1c688814c8257)))) (q (q (q (w 0x14e442a846f19ce 0x3d4077812b0a7e 0x11bc40d884f024a 0x210c0d180031086) (w 0x7dc07040ef8006 0x144c1428c0d03f6 0x386077800b0b92 0x49608981030ec5)) (q (w 0x28bc289412b8802 0x7de0ed85c90fa6 0x150c0fb818f169d 0x2c00188430fa6) (w 0xa1407080ef0f4a 0xe3c18a40e18016 0x63e047874081df 0x1654440839307a5))) (q (q (w 0x4dc099876283ef 0x58c559818e850b 0xc560a08b11022e 0x135418a8aab07dd) (w 0x44c0818878862b 0x249c3f543d38582 0x4ac2f443ef8352 0x20b407088390272)) (q (w 0xc041a783ef062a 0x20e432b81390582 0x4ae18a882d01c2 0x38441c81390f69) (w 0x237a1f7c315105a 0x133c08187630762 0x20e40898285061e 0xfbc18a882d01c2))))) (q (q (q (q (w 0x12ec1cf8220850b 0x133c5a9430f8a6e 0xb0446e43ef826e 0x3841f78838891b) (w 0x5045888315105a 0x144e019876289b3 0x2c4409c865f13dd 0x20e40a084d9024a)) (q (w 0x136618a882d01c2 0x210c0a08b110255 0x12044fc45e989b2 0x57a334c4cd0266) (w 0x63c26688a3024a 0x20e426c85e90cd2 0x4e418a882d01c2 0xc5441680e11072))) (q (q (w 0x12042898c10831f 0x49225ec4bd00b6 0x20b407088390762 0x12f40b14125862a) (w 0x157c32b89e9024a 0xc5441680e11072 0xc54332882c824b 0x4960958843024a)) (q (w 0x23d415581b30f11 0x49225ec19d10ae 0x20e40958843099a 0x1fac0c784bd01c2) (w 0xc2c18a882d050a 0x4ae51286fc824b 0x33c429f853907e2 0xa162a08494831f)))) (q (q (q (w 0x1b9218ac4591021 0x1e4c4cf84cf07de 0x17021f7c19d0346 0x174c2ca88811446) (w 0x12f60d78a54892b 0xdb21f6ca5307d9 0x7b42d944d994a6 0x67c52945138c0a)) (q (w 0x169e20e85a6833f 0x24d22e0c5471155 0x30e463a45e98352 0xec404a8cb08ccb) (w 0x14d2339c4bb0ce3 0x122a33cc3f307fa 0x2fd233ec50908de 0x1cbc0b58197009a))) (q (q (w 0x24341f8873b0de2 0x15041d384231522 0x198c2d4835b0252 0x142c28187fb0fde) (w 0x1a940a080d10ffe 0x3443ff85410cc6 0x68c2a085770282 0xfc5b4404d9002)) (q (w 0x174c2f583f309f2 0x13442ca88810726 0xc9c4c2876e807f 0x13d45db83d10c32) (w 0x175c32e859518d6 0x1fdc00187f3007e 0x1360a080d1009a 0xc9e02681bb0fe9)))))) (q (q (q (q (q (w 0x2b7c2a781911921 0x1fec3318b3d192a 0x1fcc5f587d90fde 0x187417a842b0796) (w 0x1fd419385ff0402 0x1fd42078801009a 0x1343fa8a89009a 0x139c4d98744809b)) (q (w 0x15745f743278996 0x6d405743b5876a 0x200426689070d82 0xac3ff804d0f26) (w 0x283440040af8fee 0x2bc3fa802b0ffe 0x139e28485e8815f 0x1ffc05788010fe6))) (q (q (w 0x28343ff40af8056 0x2bc10e87f50e56 0x13602687931002 0x8943be82630785) (w 0x2edc2ea8d0303b6 0x2be02687af03f6 0x175c27cc1db044d 0x1b322f4c99900d6)) (q (w 0x1de41b6806d80da 0x17a414a82b506e6 0x4840d08999133a 0x1e4c0fd87ef0ff6) (w 0x93c0578209117e 0xa5427c45e9819e 0x4a40a6837300d6 0x6841a785d70fea)))) (q (q (q (w 0x13e41d7854a89f3 0x13416485e91862 0x2bc45f879303f6 0x132057c5d70412) (w 0x98c3a544f99356 0x1dbc0ec8091044e 0x175c0fd80af09f2 0x1fd45b187f2815f)) (q (w 0x2edc0dd84f5073e 0x175c6798c310242 0x1ebc057835f03f6 0x38c5a041bb809a) (w 0x19744d581bb0ede 0x175c6798c31077e 0x1ebc057835f03f6 0x267407f40af809a))) (q (q (w 0xe7c21187f681c7 0x1cd439581f7007e 0x174c05787f50f26 0x245a01fc0af17d6) (w 0x17aa07fc24d1252 0xe4c1a9859f084a 0x1cac5f5873509aa 0xfc2ca80af0ba6)) (q (w 0x15f417983ee807f 0xf6407d844f135e 0x320c3bc808b01de 0x2d541cb840f0f26) (w 0xc9c3fb804d0b2a 0x3be1d7800d0ba6 0x16541d784cf070d 0x1fdc28480ef0ba6))))) (q (q (q (q (w 0x1ffc2e98397064e 0x1fcc006802b075e 0x1fda06dc03f01b6 0x3be29b855f18c6) (w 0x6ee2b5802b0d89 0x2e40dd84cb0fed 0x1cf402687af120a 0x1ffa06dc03f01b6)) (q (w 0x13406d802b01de 0xf2c3f940db807e 0x61201fc03f01b6 0x149404f87931176) (w 0x1de4196819d0342 0xab41b5836f06e6 0x100c3fb40db8fe6 0x318a06dc7d901b6))) (q (q (w 0x28ec54b84f10b82 0xd3c0e241bb8352 0x3ea0e2c0af007e 0xed448280d309fa) (w 0x6843c98139099a 0xc3fa855f0f5e 0xfc1a781bd01b6 0x1fdc026865d015e)) (q (w 0x249c3ec404d838a 0x134057803f069e 0x1362678672807f 0xa7c0dd40af8272) (w 0x2bc3c9836914f2 0x304c18a85470ef2 0x6a42848a3b18c6 0x1cd43f787fb0f5e)))) (q (q (q (w 0x36e01f873f090e 0x290c1b98649129d 0x31405a829517e6 0x11a4045809d1492) (w 0x26a07dc4cb036e 0xec4dd836d00da 0x68451e80fb0ef2 0x3bc3f787fb0f26)) (q (w 0x84243873f0e6a 0x4e40da827e8077 0x312456d876f0076 0x36c3fb865f0996) (w 0xfc39f873501de 0xbd201dc2f5090e 0x200449f8359167a 0x33d201dc03f0076))) (q (q (w 0x13fc4b8406d821a 0x1fcc10e87f5106e 0x38a04dc03b0f26 0x4a438f83a3074e) (w 0x36e0d784230a86 0x114429e84550969 0x864478823114f2 0x1fec54b80db0fea)) (q (w 0x1ffc0d787f30fde 0x15f2015c7f90056 0xfc01540e38776 0xae3fb809b0076) (w 0xdcc13982770b6d 0x1494015409b84f2 0xac4c1803b0fe6 0x12ba015c03b0fe6))))))))) (q (q (q (q (q (q (q (q (w 0x267447e40ef8252 0x48401c823681f7 0x11f423687af095a 0x1fcc01584790fea) (w 0x2241eb41bb8076 0x86a044cc67072a 0x2243b781c59206 0x1ebc0dd839f0072)) (q (w 0x134c015847b08fa 0x712044c03b0fe6 0x1344256839f08f6 0x11b423c87f50242) (w 0x6ee01d87f30056 0x6ec0e2c6150edd 0x1fcc01584d108fa 0x15c0e241bb8076))) (q (q (w 0xac23e84d10376 0x26da0ddc03b0fe6 0x3600680910622 0x21402c831111a9) (w 0xfc3d7800d0ede 0xec3f9802b08fa 0x86a006c1bb0112 0x190c3d7831110f2)) (q (w 0x3426880890ca2 0x11ec23e876f1206 0x6ee01d87f30056 0x6ec09489e50959) (w 0x11f4236876f1206 0x11e43fa879308f6 0xec3f980890056 0x1fcc2688615001a)))) (q (q (q (w 0x13fc398400d8076 0x1fbc06d88370f26 0x343fb83930fe6 0x1fcc01584790fea) (w 0x3601f87f90076 0x142c2ba840d0d01 0x4a41d380fa8057 0xee2a181a30846)) (q (w 0x7da01fc0a10191 0x17ec3a140898ba6 0x3ee29284b281b7 0x194a0ddc3fd093d) (w 0x104c18241c58996 0x94c2bf41d99556 0x234c5438c050af6 0xdcc4ba83f914d2))) (q (q (w 0x2aba0fbc3590352 0x9aa10cc55b0ac2 0xdd210dc6430616 0x13bc1ed421d835e) (w 0x6e00d800c8463 0x269a0b4c16902ed 0xb04151423785a2 0x20e4070882c84c7)) (q (w 0x46c084817684f3 0xa8e08d887c8213 0x2982168c5411581 0x3940bb42f38666) (w 0x3962678235075e 0x9fc0af808302ed 0x195c2b18bce85eb 0x12c01d8bc2864f))))) (q (q (q (q (w 0x108c2bd8c05085a 0x26740a685431676 0x13b400543538346 0xe5615e8ca6870f) (w 0x19e033805907ad 0x5da1dac09d0169 0x1e6a1ddc13d0276 0x20ba1dfc7990006)) (q (w 0x1efa1e5c83b0006 0x204a1f7c7bb0006 0xbf21fccaaf0006 0x1552201c05900ae) (w 0x132c09d89b301a6 0x130400c44238cbe 0x197c265813d0486 0xe6626883988487))) (q (q (w 0x10b64198003104d 0x22aa0b9c17302f5 0x1e920bdc35b06ba 0x15542614125824a) (w 0xfee01883fa893f 0x20c225acc05086d 0xcbc43244d3948a 0x30e46308aa889e3)) (q (w 0x13e62e1895489eb 0x21ba2a5c63515e9 0x10d40bb457f957a 0x119c2c745b7969a) (w 0x170e2a582d68b83 0x4a0b4c3bb02d1 0x6122ebc5290a32 0x46451345e9867e)))) (q (q (q (w 0x18d643088aa8c3b 0x57c036807b0709 0x1ee29c8b1680db 0xf6c2e2841907b9) (w 0xcdc27c897e87bb 0x11845ec44f98a12 0x7400b88a88a73 0x149c29180130032)) (q (w 0xc6623d8318802f 0xe0a2e2c9df13ed 0x2b4a2ebc5d70d96 0x240c49d467399c6) (w 0xf6a231c46308ba 0x2caa341c3b313be 0x18c1ee468d8026 0x6425b406380ae))) (q (q (w 0x14a4365851907bb 0xf7600e83dc896f 0x12ca2e0c1b70b81 0x159447c44b388ce) (w 0x6434646978c22 0x147c29983dc8d1b 0x146c29683dc8d43 0x14b62ad83dc8a37)) (q (w 0x18ac317840b043d 0x1aae29284348d4b 0x260c1ef847d08c5 0x1702357c39307a2) (w 0x150c3f145c18a52 0x219c22288f88d63 0x266a35cc6570aca 0x444612439d873a)))))) (q (q (q (q (q (w 0xe9c09483528d93 0x1474521888286a7 0x1b2e23c84c70a5e 0x22aa367c5651105) (w 0xd740c482df0682 0x15dc2ba802b04b6 0x198c48f885d0d0a 0xae2a48a870a12)) (q (w 0x2f320c4c39b1665 0x15240fb42df8752 0xd0607b82ce83ef 0x177208dc11b180d) (w 0x150c1a946d78016 0x1b862e587e486a7 0x26c389812b1155 0x1f6c2a3853d0dc2))) (q (q (w 0x6843f28a970fce 0x17b42ca8c708137 0x312c45687548257 0x220a370c47916f6) (w 0x1d5437080311796 0x12e44cd88ad156a 0x305a370c4c708f2 0x12e427586e10932)) (q (w 0x197c17284c708f2 0x47400644998752 0x32370c33709d7 0xb14006410f821e) (w 0x314c64b82d6858b 0x1b961b8837504ea 0x17a2378c5030aed 0x2e3c4f0411d823a)))) (q (q (q (w 0x299431645e98572 0x2dc41446098c12 0x94457e46fd909e 0xcd43db837515ea) (w 0xd161a2800c84a3 0x320ebc1d70019 0xc1400642e985d2 0xb9e173800c860b)) (q (w 0x3208bc1170019 0xbb400642eb85d6 0x1c1e42d800c85db 0x3208cc1190019) (w 0x42c00641038206 0x44e089800c8217 0x3208fc11f0019 0xc2400641dd83ba))) (q (q (w 0xc2e185800c8613 0x32160c2c10019 0xb0c00642dd85ba 0x77e0ef800c8587) (w 0x320f1c1e30019 0xb3418841e783ce 0x7a616681e88623 0x321a4c3490019)) (q (w 0x23140064347868e 0x1c564a1800c8e17 0x32395c2cd1299 0x255c006433f867e) (w 0x1a1e343800c8e6b 0x3237fc6ff0019 0x2704006473993e6 0x1cfe4c8800c8e7b))))) (q (q (q (q (w 0x323a0ca6b0019 0x297c0064745916e 0x1d2e5d4800c8e93 0x323adcb1f0019) (w 0x2cbc006475f928e 0x1dbe1668b688ec7 0x323bcc87f0019 0x242400647598eb2)) (q (w 0x1e163ca800c8efb 0x323c3cc570019 0x2aac0064793989e 0x1e8e4e8800c8f2b) (w 0x323d7cb6b0019 0xb3465c47b193de 0x1ed65f0800c8f67 0x322a6c54d0019))) (q (q (w 0x179400647b79162 0xf8616683e08bcb 0x323e4cb5b0019 0x59c00644118822) (w 0x1f4e518800c82cf 0x32068c2cd01a1 0xb344ff43cd879a 0x1006200800c8faf)) (q (w 0x51a15fc2bf0019 0x9ac0064147859a 0x36606c800c84d7 0x3206ec0dd0019) (w 0xf4006413f827e 0x14ee166853a807b 0x321bcc3790019 0x2c6c0064107820e)))) (q (q (q (w 0xc7e18f800c8fb3 0x222246c48d0019 0xf4c0064089859a 0x7660ec800c859b) (w 0x32131c2630019 0xfd40064125824a 0x86e10d800c87a7 0x321fac61d0019)) (q (w 0x18ec4ac400d823a 0x4760138025091e 0xf841e4c5950791 0xf865d885950ba6) (w 0x5ee2ab854f02f5 0x3e607c882b05b5 0xf72214c38f0851 0x33ba28ec51d0a5e))) (q (q (w 0x299467f461d81e6 0x31443158cdf0626 0x325456f8b3d196a 0x160c2e347e98cc6) (w 0x80c10283b91542 0x1302101c64d0c86 0xee6224803505e2 0xbb22c1c45d0b25)) (q (w 0x132c55b4593839a 0xa0414580ca8b8f 0xfaa140c33f036e 0x3921f5c4c508f2) (w 0x1af2072c3af1776 0x12ec30888c905f2 0xebc32d84b90c92 0x11e42638a428c23))))))) (q (q (q (q (q (q (w 0x1fce18583048fdf 0x193408a87d70b49 0x1daa08ac49b0946 0x13020e0c2150382) (w 0x148428a801d0596 0x16c1fd401d85ca 0x11e41c988e307ae 0xf742c185550aba)) (q (w 0x148428a84cb0022 0x155200ec01d05ca 0xbb202dc5170a4e 0x1cea165c1130e4a) (w 0x3cc0a186cd180a 0x38600480e08287 0x86a1fdc0c71511 0x1d7210dc8530272))) (q (q (w 0x14c441c449b8e3a 0x2a4445544a3866e 0xcdc4df88388a2b 0x2a5c10f4527865a) (w 0x1c963ca84128e3b 0x17f23aec2c105cd 0x79c3b346918d22 0xeac61286431602)) (q (w 0x45c13182dd09aa 0xb9a131c1170eba 0xb7619682c1021e 0x6743aec10f02b9) (w 0xd3c16088b48ecf 0x1d9c4ba83711076 0x125e3c2849705ba 0x125c09a83d30ef9)))) (q (q (q (w 0x31cc1e6449783be 0x20c41a782fd03d6 0xf3615585db06de 0x5740e6806b1091) (w 0x1e0408781b30efa 0x6c41985cf079a 0xb7424b87e10e4a 0x1694136804085bb)) (q (w 0xcdc491426d83ca 0xf363f087ed0dae 0xb544258639149d 0x17f42d281cd07ca) (w 0x3542d54497816e 0x18e45cf8357081a 0x2f144918bbd19ae 0x20cc30085b1055a))) (q (q (w 0x149442140d5892e 0x128c05b890b066e 0x72206ac4ff01aa 0x35441d8037016e) (w 0x11b427f8487079a 0x205c1f9839f0b92 0xe0c326826d1402 0x11141d68443020a)) (q (w 0xe4c1eb83df0ba6 0x11e41d5803910ee 0x35600884d50c92 0x79c208869105d5) (w 0xe0c40b826d01aa 0x19441f983ad020a 0xe426a83d70c9a 0x3561c983ab0022))))) (q (q (q (q (w 0x11ec06a852f0d19 0x3561c987310756 0x210a009c43b0025 0x41641c87890b7e) (w 0x169445581cd0531 0x17c42f786050a7a 0x18bc31685790bda 0x1f8441982af034e)) (q (w 0x296c0a080690b7e 0x69c58a8780834f 0x169460c8036834f 0x18bc31685ed0c02) (w 0x1f8c41e8783055e 0x2242e48105034e 0x117c21d843d0bd6 0x106c346842b087e))) (q (q (w 0x190c1c9848709fe 0x113c23c864d0c92 0x11ec00880d508c6 0x2261c987310756) (w 0xf6c20e843b0d19 0x13541c985d9111e 0x4401c847b0c9a 0x4a082c0d50756)) (q (w 0x19341ed876f121e 0x107408a80e68027 0x11ec324868d0a36 0x14c408a869881cf) (w 0xabc31741158c92 0x17b405b87e10f02 0x1724073845f022a 0x13541c980890026)))) (q (q (q (w 0x354227803908f2 0x4141d5847b0022 0x21141568c808027 0x2f92044c7e3107a) (w 0x113c044857d199a 0xc2c131408989fe 0xc7c50040898112 0x174c04486b30d8a)) (q (w 0x10ec21e83db0b92 0x106c346843f08be 0x118c08280130e96 0x11ec23c803901aa) (w 0x4432186490c9a 0x1b2426a83ab0726 0x22629184d28027 0x35623e847b0d19))) (q (q (w 0xf6402c8057060d 0x416032871681cf 0x2ac208ac3b307b1 0x41407341a78c82) (w 0x1de4085817681cf 0x11e42638ab5182e 0xee47d803a8393 0x180c1d089a30951)) (q (w 0x13441f342638a7e 0xabe07085dc84db 0x3ec2b08a0d0fd9 0x118400e87e1055e) (w 0x15cc3708b2081f7 0x161a18fc2af0f22 0x158418f81b50b06 0x1ddc2928a0d0fda)))))) (q (q (q (q (q (w 0x743f082af01f6 0x1c7c3c840fb87fa 0x3ec0c480eb036a 0x30c21c1c01d0fc2) (w 0x45c50b80670bd2 0xe343c88c67103a 0x1ab42ad83dd0e3e 0xe6c1c1858f0b0e)) (q (w 0x3ec0c486e101d6 0x19e00e87e1055e 0x4ac29b8d010fc9 0x1fb43608cb50b0a) (w 0x1b841cd80b700ce 0x1f8415780fb0312 0x44418f4067803a 0x62403384690eee))) (q (q (w 0x743f080fb0736 0x11442bd406789a2 0x19c3f181af0a7e 0x53402586d481f7) (w 0xfc409484af133a 0xe9c2bb8c050a06 0x6bc15787db0fce 0x150c07d80670fc6)) (q (w 0x1fb207dc0670fc6 0x1f6c3f3872103ee 0x19c3f181170e6a 0x1e4445f82c10f56) (w 0x1e5450b412b81f6 0x3ee07d87910256 0x1bc454b827517c5 0x9442b78371180a)))) (q (q (q (w 0x150c19b81a91632 0xabc3ed87e70257 0x3ee07d80670fc6 0x15942b18b7b1105) (w 0x11e42648111130e 0x238a0c4c0fb0fc2 0x131c23c8b870236 0x33c208dc0fb0fc2)) (q (w 0x2a5c389811b0a6e 0xc6c1ba827504a2 0xcdc0c48791035e 0x1f6c3f387ed0cae) (w 0x3ec3f080670fc6 0x95454985148237 0x1c641ba850b0a06 0xcdc4918af5035e))) (q (q (w 0x19c3f1811b0cc6 0x2a1a0c4c7e70fb6 0x11e44b942558a92 0x6243c884c90222) (w 0x198c49c80fb0fc2 0x1b2c3a4411b8236 0x1f6c3f381f70fda 0x1f8c08d80fb0fc2)) (q (w 0x1264347406780ce 0x19c3f580fb0fc2 0x19e07d87e105ca 0x310207dc5830b09) (w 0xcbc601411b80a6 0x18ac12d836e8313 0x1f9c0fb42af8552 0xc9c367431f8fb6))))) (q (q (q (q (w 0x4e426787ab009a 0x11643f58777197a 0x6a42bb857b0a12 0xe1c3f089e30fda) (w 0x13603387df0b52 0xd243a081e70775 0x4840a485e101d6 0x1e440d780670fbe)) (q (w 0xc443ad87408707 0xb2453b88b50b2e 0x12042fb87ed037a 0x3660f380d8871b) (w 0x22c1cdc5710bc2 0x1f6c0108397013a 0xeae0d780670fbe 0x123a1c6c38d0ea9))) (q (q (w 0x1594013849f08da 0x26bc0a7888300f2 0x1eac02183b1028a 0x195c03387df0fb6) (w 0x3dc37240278dbe 0xe321d6c32d0692 0x9c1d687430756 0x289439d8cbd0706)) (q (w 0x1ddc28084510fd6 0x304c2bb857b1582 0x1343c881af125a 0x1f6c3f383870fc2) (w 0x1fb42d480670fbe 0x1272026c56b13c6 0xb8c35f86570abe 0x6e21c3c0670f56)))) (q (q (q (w 0x6d41b143ab8abe 0x1d021d9c55f099a 0xf363aa875b03ce 0x15bc1968c4915b6) (w 0x1ddc34981ab0ae6 0x1ff20d5c7910966 0x6aa1f9c8ab113a 0x1fac2af83b30996)) (q (w 0x1fb402687e3070e 0x132c2c343b393c6 0x15cc3bb81b70abe 0xff62b9877708d2) (w 0x132c1218c490799 0x157c1fe832d066e 0x1c721e6c3870fd6 0x1f6c2c184db034a))) (q (q (w 0x222431785f10bde 0x161c3bb8693089e 0x1e4426681b50756 0x16a427683b3079a) (w 0x1fb42af83870fd6 0xe1e02687e313c6 0x1f8c1c380030fc1 0x13603387df009a)) (q (w 0xe1e0338ce90fbd 0x13e433e80ab18d9 0x11bc00187e3070e 0x19c3ef87e101c2) (w 0x11fc0b888d68157 0x1aa42fb8883049a 0x243c361874316aa 0x1eac1a183170b2a)))))))) (q (q (q (q (q (q (w 0x2ac2078a89051a 0xc5e02687e50ba6 0xf543aa838f0845 0x132c2c186730b8a) (w 0x174c2ca87ab12b6 0x11aa1d5c3af0cb6 0x227c21f80330b4e 0xece1cb8ad307b6)) (q (w 0x1d5434184190b89 0x174c2ca89b30766 0xeac1d78a890cb6 0xe1c18b87ea8767) (w 0x1f8c1d984cf0f22 0x1f942e980ab0756 0x19d44384317809a 0xc5c23f81f70fda))) (q (q (w 0x103c1d783ab0fc6 0x16542e980ab0cb6 0x1f6c3f3804d0fca 0x152448a87ec809b) (w 0x14dc23f84c305ee 0xebc207865b0b2a 0x2cc2055c3ab0fc6 0x1654487888312be)) (q (w 0x2ac1d587e30ba6 0x1cac00d42f7809a 0x1e4417b87eb0a12 0x1f8c05583b3099e) (w 0x19c3ef804d0756 0xbde26688528157 0xf1a18bc0eb05cd 0x9f6300860904fa)))) (q (q (q (w 0x1f521c3c5570099 0x2e842f883870f1a 0x1f6c3f386010fd2 0x2ac3f280670fbe) (w 0x155c1f843878cc6 0xd7438983b38a9e 0x180464a8ba10626 0x1a1412d87db0fce)) (q (w 0x1341c3891f0cc6 0x10121c3c0ab0fca 0x1a8c38486310e5a 0x9cc1e343d5954a) (w 0x31fc394427394ca 0xd6415783d504fa 0xe1c2a785570c02 0x129402687db0fce))) (q (q (w 0x13b213ec0ab0fca 0xdca13ec27d0156 0x1f8c0d8888913fa 0x227c2c187770d26) (w 0x14ec01e41b1889e 0x13f40d5403d8bea 0x2b5c01e87eb0d8a 0xe5c32683a90aaa)) (q (w 0x192423f87ab0362 0x1f9413e87ed0cae 0xf602685370156 0x22c3c88c850eed) (w 0xf5c090806b011e 0xe5c0d8803d0976 0x1fb432b804d0a6e 0x1f9413e847f0c92))))) (q (q (q (q (w 0x2b6c1c2403d8156 0x14dc3d58481007a 0x26c3f1403d809a 0x1ddc57587eb079a) (w 0x284c19683490146 0x1ac0f387410082 0x5240a680eb01ee 0x9f43f6804d0342)) (q (w 0x2ac03387df0f22 0xe5c25c839f0242 0x2e1c43d8c490eaa 0x195c0268537007a) (w 0xf4429827d0fda 0x1cea01ec04d0a6e 0x22c04e85470736 0x19bc2768c1b0eee))) (q (q (w 0x12f428085070fd6 0x1fb43ed87e70afa 0x6bc05580670fbe 0x132c3f1879104fa) (w 0x84026803d099e 0x27406c409b872e 0x304c3bb83410116 0x19c3ef87e7062a)) (q (w 0x15b421781af072e 0x132c3f187910136 0x26e026803d099e 0x17d41c180270719) (w 0xeb427686991836 0x141c48c87eb0cde 0x1f6c3f3857d097a 0x2ac03387df0fda)))) (q (q (q (w 0x133c3c8827d035e 0x1f8c026809b0a7a 0x16d2013c03d0996 0x18dc02580490b96) (w 0x19b42b8848b029a 0x1cec16780f5028a 0x15b422a804987e2 0x1f6c3f3853d004e)) (q (w 0x132c3f181af009a 0x19c3ef84cf0f22 0x9e05587e5007a 0xf426585470fc5) (w 0x1ac2013c027009a 0x9c3f0804d0006 0xbaa013c0670fbe 0xeec05c403d83ce))) (q (q (w 0x4ec261404d837a 0x280204dc65f0902 0x1a143f686610c2e 0xcb419f83451246) (w 0x31243aa81e70e82 0x13fc3c8872b0f56 0x2ae03387df004e 0x19141db803d0ea9)) (q (w 0x133c2aa88830a22 0x147c29983490cae 0x9c03387ab05c6 0x14dc47840b9821e) (w 0x1e4206cc02709fe 0x11641a08777015e 0x10bc3d587e71826 0x9c27f857d0aee)))))) (q (q (q (q (q (w 0x19c3ef80d90352 0x304c29e8048815f 0x1f6c3f380b90f22 0x13fc2bb857d085e) (w 0x1f9403387df004e 0x4fc02640498036 0x191c212841f01ba 0x1b140dd8ad70a6a)) (q (w 0x13633c801b0cb2 0x13205cc94105d5 0x3640d480af0092 0xc7c3f6856b004e) (w 0x20dc3f0404980ce 0x12601384ff0092 0x1f8c03380030fbd 0x1804119404d8092))) (q (q (w 0x1343f083ab0fca 0x1faa057c0490fc6 0x1f8c01380af0a56 0x1d6c05540af8092) (w 0x157c56d8027096e 0x1fb41dc87eb0996 0x1343f083ab015e 0x220a055c0490fc6)) (q (w 0x1f8c01385290a32 0x108c3aa40af8092 0x1eac29487630486 0x1f8402487e3004e) (w 0x2ae05582c1009a 0x1f7c295872b0fd5 0x1f8c01384ff00ce 0x19e05587910092)))) (q (q (q (w 0x13040998bb90ea9 0x1464057855508ba 0x132c03387bd0a52 0x1243f1804d0fc2) (w 0xbaa013c7ab004e 0x1c0c34d404981d6 0x14ac35f88e90892 0x1afc0ba80fa809b)) (q (w 0x5a033c4cb0abe 0x1b4c27a40178a2e 0xcdc47640ab894e 0xde43ac40af8f4a) (w 0x196416082ff03f2 0x19643db82fe81b3 0x98417f40dd8582 0xd7c02b81d70f0e))) (q (q (w 0x1e3c32c80d90606 0x2fa206cc1f90582 0x340464a8cd706ae 0x198c49586011742) (w 0x4ce00d879e81f7 0x1e84034826501f6 0xb8209fc7a50f4e 0x4fe252813f016e)) (q (w 0x1e7c2fc8a0510d5 0xd2415683590036 0xab410641458a56 0x1c540e6848d03d6) (w 0x194c25d41ab8b9a 0x8ce63580268363 0x2cf430083810265 0x92c44a4133869e))))) (q (q (w 0x6c2ca85a90016 0x9c0ed84e08487 0x165412187990496 0x1e9c1af834f0036) (w 0xef2121c78f0266 0x4ac0ed879d0a4a 0x1e84034824b004e 0x1e9c3c7835f069e)) (w 0x4ae00587990266 0x1d6418480d906f1 0x1b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15100207189),(4,16979255381),(5,6980034645),(6,66498779175495411220709428),(7,1013422626838839429),(8,163),(9,1745049),(11,139103322218702),(12,119860593524871),(13,1892404),(14,15101255893),(15,657604719426961424),(19,1376296),(20,1315075283132653589),(21,4686036002956273950786),(22,14942245541958624911366),(23,66498889919009148279898245),(26,9408979014756534509774),(27,139649050722388),(28,950348592085876873),(29,3911173667720197144601),(30,846774596413726772),(31,7674768869354546274446),(36,846774597486805013),(38,9408979018055069393058),(39,76775866388575340004229286),(45,9335065932723656384674),(49,70126220915314025257164935),(51,1148557008301686999),(52,548888),(54,4381522934052738583677898633396369),(61,53332421566486),(68,1139532216122646624),(77,122060220711059),(83,8301958167859664371848),(84,468430991934496847),(85,2576128482901322207637952708886534),(87,9297843589432784191512),(89,122607224619151),(90,62871743399174749788635270),(91,16980287575),(92,56826081301418733940015156),(93,954847243776589908),(94,76170886807767536089759877),(95,105016045478050),(99,139654017507534),(104,1139537709519003701),(105,9076811514592278274198),(106,117112150016204),(108,9408798837231434760216),(109,9335061428573602021549),(110,77075810163451342366081076),(112,8322211925),(113,309514329667076999896671682592),(114,8523368657784785109145),(115,74357498132406382861107335),(116,118207835963539),(119,51682885550105),(120,14647097636781151133702),(124,46733271146501),(125,38388006936221645703667778),(127,77077544414123639885365410),(129,84122639949876),(130,1107994922492248199),(131,10000318516),(132,14295408774),(133,117107988783156),(135,10268876852),(137,84122639835188),(138,8560329696077518274695),(139,117108257234996),(140,10000310324),(141,32039153918680209994088487),(142,3136185197056112009221),(143,117107988668468),(146,138546787024920),(149,57731816259804084660772888),(151,4026867737),(153,860271100235325464),(159,1143997874074714136),(161,1182071540700742911100902374766373612128714758),(162,76472859810075430437068824),(163,9297843628468399939605),(170,307041169708493863709477290050),(179,761192459397013556),(180,8523368657784918917252),(182,1777731),(183,118209849376915),(185,6936813529216345849996),(186,1148557008301678808),(187,9798992004),(189,38387305910391853193617452),(191,5172482445883181336213251081650312),(193,8117549280517546090629),(196,3959857172),(199,123315045764145495862165536),(201,5839020054),(207,14647097636780345860113),(211,1148548762098712766),(213,64986699608802834652758057),(214,123709353918617),(216,557140121105163047489051558038),(220,1013431976714248337),(221,9445881518899636977883),(222,17114325164),(223,8302007723402040770693),(224,7969961794035753451544),(225,5704802357),(226,68010268689594547740885152),(227,1040449723772059783),(228,14430150708),(229,175654130839355399),(233,1315075283132653572),(234,1315079681447600132),(235,95119098552372),(236,9076653869359637905460),(238,92919806599220),(239,11342749748),(241,11611185204),(243,11074052148),(244,774711505958502453),(247,14765695123),(248,876630),(249,1324114368627269638),(251,69826102698050),(254,9445881502405955821775),(257,5152304035635869026978460383576199),(259,1035923583082487942),(261,2804215871770080878596),(263,139103657795686),(266,1335320),(267,609133602681357481412095959123),(268,9408852910117939150934),(269,8191327264454321799220),(270,53330340872217),(271,33551491928950896100589612),(272,572014334193483838),(280,574474001664461023261721116808),(281,15973802024),(282,127008022667411),(283,572014334193680454),(284,37480611392548597437677612),(286,22541666254865),(288,127008023134361),(289,8523256033153913782296),(291,391835709247488007),(292,50583239294995),(293,68723637919785),(294,102266259734690),(296,68723033874464),(298,8523620411),(302,8523161625),(305,468430992605634639),(306,83569930567704),(309,1107986673470439476),(310,1013431976714739857),(313,4685968447862754123823),(316,138552828133500),(317,67625804152854),(319,972865490711134341),(320,557135888794662534491845754932),(322,572025878663061551),(327,122608365469839),(329,16040190086),(331,68725852823612),(332,68723436593188),(334,11953904537664255262724),(337,118761551708293),(339,88253540411941717050294276),(345,1148541614467727558),(351,6494015112451869171764),(352,1466420),(353,12550823988),(354,12013690932),(357,6936736970222039244852),(358,74356280539192432792870964),(359,262471096758649569834780794900),(360,4686035998007800537120),(361,990895282383364229),(366,963871485595402292),(367,7969961827575019020423),(370,14765711573),(371,846777896961998900),(372,828760198978109492),(373,846774597487591476),(374,846777896022474804),(377,68725651234869),(378,7969714099905612644498),(379,1013431976379170969),(381,8523538457),(382,104465954029718),(386,1107989974287040564),(388,12416524340),(389,12416393268),(391,534855082268683801521621295166),(392,101716101103669),(395,846777896961212437),(396,120411020501140),(397,563003283896442905),(400,959356890315292805),(401,5172623585254309380679531505172630),(402,123154966773793),(403,1148538315999994006),(404,68727664451629),(415,103915527094324),(417,139100905914530),(418,12684992564),(419,139100905906228),(420,16980090932),(422,29140346839060),(425,563008234047856665),(431,140200551743650),(433,1013431976446238880),(436,2535563673064559194522267037335577),(437,4161085457),(438,217710416355372),(443,1135034664614502596),(444,959348643239198744),(450,950348591616016516),(453,178125984538628),(458,549493036447866899),(460,123709353992340),(462,972895731307413637),(466,1468220762757849094),(467,51682885181459),(473,15053115179580162408514),(474,62871743399174749520183429),(477,14429642884),(479,1013427578130858008),(480,9408979023552627589282),(481,129755728085129),(483,554003234286264358),(484,15503491205),(485,1144038014773264510),(487,8560226107788530851973),(488,15101288661),(489,7895895596213285339188),(490,21103725760616665366321801553984733228),(494,14631420108),(496,1139537712472424501),(497,7969952820925654245509),(498,563000534983155748),(499,1013431976714764433),(501,8302025744948517314766),(502,262468980437353843852358975513),(503,123709421158563),(504,15053020595190753755202),(505,20771337580030681127386425495774412844),(506,954845043612090420),(507,631423777164660360175984369734),(508,8302016735550037934284),(509,139653480636622),(511,5608377720136916172824),(512,1148510823980785716),(513,104465953792135),(519,15503909030),(521,84122774044758),(523,59380607877161),(532,1062970472298815628),(534,1035951623716372582),(536,8560280159230396498068),(537,436900846203305999),(538,120960776315027),(539,307041169708493863709275947074),(540,1315079681447600137),(544,7637744768020833730696),(548,1148557008301646014),(553,2150175605558518084890695901216785),(555,68723033874473),(569,69827377405977),(577,67623522172948),(578,68727664525357),(582,968375086095712308),(585,1040455773166313638),(586,74357719596927398881656873),(589,2990397),(590,77380661434359819607441570),(595,238713322386694149),(602,20605184110272963916698432820180697120),(603,15101305038),(605,999917878962077846),(606,563003285440167961),(608,123709488226454),(617,139103255052384),(620,262468980437421397846769532953),(622,139103657705574),(623,727940178934465571109608914953),(626,968378385436033159),(627,69827377766485),(629,14295408692),(631,1040449725718372514),(632,46733204037657),(633,628947897159993720095716720790),(634,14905541226987667136544),(636,1044903839536947253),(638,123708816695429),(647,314468810091802611547632033836),(649,468430992672415785),(654,14832804046),(659,77379960331966627763953717),(662,1148541615004565708),(668,68010121075103510949928984),(674,32038969473756370248589316),(677,68726724927539),(678,12617850932),(682,981902929958592674),(691,468418345805676589),(695,68723033899040),(696,1787965337627713540),(697,4026736657),(703,314468810091802611547631951904),(705,15101280465),(708,213862125658156),(713,846777894947946533),(716,68175560081475),(718,968378385436033177),(725,4575283464424686731308),(731,120960776315014),(733,968378385436033174),(736,1153045214162165905),(737,563009331076177940),(738,74357498236005668710121607),(739,8560329705424642769032),(747,8302030241950000758918),(752,382835107532316694),(754,6789185535631103828020),(755,4160954385),(757,1135034664614461636),(761,1639378441399271468),(764,572016533216559145),(773,37782953658532082238308398),(775,906210193905181372407999758382),(776,9408879931166081867983),(778,123709555384453),(780,127558852821127),(781,131407076245678),(782,238718270792998917),(783,1819512527735136288),(794,20771337592412197324946041076980236332),(799,1130522268155822230),(807,1013430876732317721),(818,2576128488644199542721149546004505),(819,4612240021110173220910),(820,1148541614467260563),(821,4026867729),(824,65289927255447067098792081),(825,8560302679978654875781),(835,1139514621251829812),(837,1044942874078519316),(842,68726724976693),(843,77380661434359820211380431),(847,6510051369),(848,16980353230),(850,2190757759855823119718147621781548),(853,123709555384467),(855,70125999563392341004009608),(860,77380661434343326463181007),(861,13825794191),(867,109407917236306),(870,1787965337157812228),(872,1751958533056086060),(873,1823994134176776196),(877,8389484597),(878,3252489),(881,139102718173331),(884,59380607868976),(886,144128933447737351),(887,3318043),(888,563003286044237856),(890,3252517),(891,9371959419221404950654),(893,3350821),(894,68176902283348),(895,9408668234492180348980),(896,3252519),(898,30830043577577798159613956),(899,846777896357896244),(901,139100570157108),(902,1783483730447679532),(903,1148557008704381135),(904,1819512527466643500),(905,1842030525603495980),(906,103366442385460),(908,69827176136751),(909,468430992672219143),(911,5838675988),(912,9408668237791386419350),(913,3252549),(914,84122773667892),(915,3318085),(919,3252551),(921,3318087),(923,14942340130748496445506),(924,1107986675148177460),(925,14610298737421724516418),(926,65288783462737805420044340),(927,828760197904244788),(928,103365100077108),(929,1139540463131001020),(930,1153060609606819892),(934,1076479072627450006),(935,262470492037476332793527484460),(936,968375086901174407),(937,121510330744965),(940,11342610484),(942,6789122479188201242676),(943,12349448244),(946,1143994578694602878),(948,8523409190731657134287),(949,684627416702812184),(950,1008886589873487968),(953,1013422626436186257),(954,1148541615004549255),(958,101166076821556),(966,8523825199),(969,1107981725869457460),(970,10268745780),(971,54429382639636),(977,16979796020),(980,1108009217821393103),(982,7969961822626411495577),(983,1148509174713466932),(984,9372053976117922660404),(985,8264825944947502260245),(986,684629065969598488),(987,9408699758040304484404),(988,385041),(992,572014334193418278),(994,1044958823038181538),(995,1144031959606591520),(996,127558516514868),(997,1139534415213011092),(998,127558852591782),(999,572025877991931983),(1000,846764701010518156),(1001,6789203543977064112180),(1004,959367887646138420),(1006,2150098844208105591415719610859524),(1015,140202162692303),(1016,2150098844208105591415721020260358),(1017,1107989972206665780),(1026,887298197302730884),(1030,69825498677273),(1034,68725584339004),(1036,77380661294714143345311906),(1040,14942340133497879494722),(1051,6510313559),(1056,22541666271249),(1070,69827377741886),(1081,8117549265121833009292),(1082,51682885394454),(1088,15503892644),(1090,53332152623124),(1091,119307280056404),(1092,60480052396080),(1093,119307280056406),(1094,7932847631706153353351),(1099,123706870472837),(1104,77078319285472674971369662),(1105,1148541614467235975),(1106,1148557008301686972),(1107,626473224678572532830096982048),(1109,262470492037476332793191841836),(1111,968383332164452484),(1114,1148522370933604502),(1116,12818186272),(1119,101715093651496),(1120,1044953874564694152),(1121,123314344747336649321168962),(1123,126454038601752),(1132,3910993494594889752580),(1133,382843355748802580),(1137,118761551708308),(1140,1148557009174143191),(1142,4026867744),(1143,14905446626656480796713),(1145,743151116342337574),(1146,8523218976),(1147,8389492795),(1149,6107619353),(1158,69825498578969),(1160,116011832107030),(1165,495453140125351953),(1166,129755526799524),(1169,69827377725500),(1172,1148555905367113890),(1173,8389607469),(1179,436871705521209361),(1186,274854124593013465284138573829),(1188,67623992074260),(1189,563000536660877337),(1193,68725651431484),(1196,382835108740366361),(1197,127008694296791),(1198,1139548159443697837),(1200,108307600261140),(1201,9076626837864524267571),(1202,9408979015306290307234),(1205,1842030525804879918),(1207,9445881522749001547966),(1210,8523317280),(1212,1044959372659425413),(1213,8560329700476303057032),(1215,563000534983155732),(1219,122060220833945),(1220,53199193175658590463164552),(1222,631419546256333135840313393314),(1225,12818186265),(1230,17593863946245),(1234,5192928283521803164900275335512086),(1235,69827176489054),(1236,117657945956485),(1240,15503892517),(1241,118761685827731),(1242,10773137257317103992836),(1249,423386198426673174),(1250,59380608016401),(1251,9445872500154570481824),(1253,609136019573626444637395026073),(1254,972878685320454277),(1255,1144052858179518559),(1258,9076811516241478590614),(1262,1035944471051493460),(1265,8523669598),(1267,1010196854899879905402200621122),(1268,9408852906269715513494),(1276,9408852906269715611798),(1280,9408965508355497230498),(1281,8117414159882596286597),(1283,684626311486185496),(1284,9335065929974743187604),(1286,8523849815),(1287,138004548583588),(1290,25692699171557777468342276),(1292,1008890439170834528),(1293,4161241133),(1294,468396903651024913),(1295,135252682408099),(1296,9445881522749001416894),(1298,15053020599039849799746),(1300,1010197459510404199903207759938),(1302,53332488708128),(1305,9408979023553500029150),(1306,69825968529475),(1308,47833453633555),(1309,53332421550112),(1310,46731391868947),(1311,68723637919792),(1312,2150158270771006118244577152737324),(1313,1148536666665402575),(1314,139103254085719),(1317,68726725247029),(1320,53332488593440),(1321,14647097636780345917465),(1324,123315045840711638001000514),(1326,120960709206164),(1329,9408965508355497582782),(1335,1108007568553975958),(1336,32038858743756181790359570),(1337,468430990793400358),(1338,1135025313731870844),(1341,8389361723),(1342,382828510462550021),(1345,1324083581899038729),(1347,8523595835),(1348,15973802199),(1355,8389091360),(1357,127008023158934),(1361,3221610528),(1366,123709890871459),(1370,118761685926023),(1372,1144052852139499615),(1376,563003286044188704),(1382,68726725247067),(1383,68722698330144),(1384,70125962651884296510505096),(1385,1044953874766020741),(1389,122060287959175),(1390,999917325045055623),(1397,32988368936977),(1398,53331683303456),(1401,1148538315999994054),(1402,68727664902197),(1403,101166210342935),(1405,1134990677303287831),(1410,468400752277233669),(1413,69825901346878),(1414,8523669601),(1417,135805256892580),(1420,6510272592),(1422,9076770979996407218326),(1426,131407076384942),(1427,74357424264358696855126184),(1428,69825297277007),(1430,1139548160517742780),(1433,123709823819924),(1434,1035925232349929606),(1441,139654017433777),(1443,68725986992195),(1444,1148557009039925468),(1446,120960776315013),(1450,1148545463832297679),(1455,876585),(1458,972891882009985157),(1463,1139548160517644476),(1464,92369178140696),(1466,129757943079076),(1467,9076770979996205965462),(1481,633902378359595160180791853078),(1484,69826371051545),(1485,15101239444),(1488,69827377815614),(1489,15101304899),(1494,8302007728900203028615),(1495,118761551200403),(1498,88859885128367218314510342),(1502,60480119504937),(1503,68723033915428),(1505,3763487110841554223108),(1506,4161241129),(1511,9076798003793396162710),(1512,8523317273),(1514,8523218961),(1515,6510067729),(1516,981897982155882520),(1517,7969961814927749488775),(1519,8302007711854148894856),(1526,6789122479188201341073),(1527,1013431976379072665),(1531,1022438075987951764),(1532,1148541614467629209),(1533,5838675976),(1534,120960574963860),(1536,34088014913568),(1537,32989308690452),(1538,53332622811168),(1540,8301863583471933505684),(1545,53332018831392),(1547,14430150804),(1549,1139548151658323985),(1551,572025879065796695),(1552,572025879535558743),(1553,1144037465621504206),(1557,6912925781),(1559,959350293513273368),(1560,1148522370530853014),(1561,51682885648391),(1563,5839167529),(1564,69822142816288),(1565,19948751844240868136501252),(1567,29140078370836),(1568,32038674249289998237229062),(1569,1008926177124515936),(1571,9408852910117267636248),(1572,122060287959187),(1577,29140078297108),(1580,7932820611758193541265),(1584,1819512527668027438),(1587,120960574496901),(1590,563003285440184340),(1591,140754468946125),(1596,12818284576),(1598,7969822190145161552008),(1603,69825901289497),(1604,1044949476047913093),(1605,4026925103),(1606,14610298719827592052777),(1608,2150158272886700134584117446836249),(1609,391835709717291015),(1610,563017031013433421),(1614,1639378441399410732),(1623,7969961814928219381896),(1625,8523218969),(1629,140203303690415),(1630,16980222097),(1631,97318457409577),(1632,53330475089945),(1633,68726725238869),(1636,31434026881047496004640776),(1637,69827377766453),(1638,572010485164728400),(1643,8523726907),(1644,8523669591),(1646,495453137709432877),(1653,14430150749),(1654,16980304085),(1659,4685968447862754230310),(1661,224857241894961),(1662,1035920283473354776),(1664,69827377815646),(1670,53330475188249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608741 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f141968c2f0e81 0x4ac0f180d9004e 0x4cc3d3835f069e 0x36600587990f1e) (w 0x157c095c4cb07cd 0x2894215879d096e 0xa7c3b887131156 0x87c31586290562)) (q (w 0x9a130c7a100d2 0x105c196827d8a9a 0x143420486891496 0xabe47b8cc304c2) (w 0x2ef401381db1239 0x93c10f85ed0712 0x228c08342e180d2 0x6a417582f10f3a))) (q (q (w 0xb040f1875f067e 0x3643cd8a3f06e6 0x1e9c1b0878f06be 0x300a171c34f0266) (w 0xbc61988a7b0912 0xcb417083e907e5 0x27c137834505e2 0x189c013877103b6)) (q (w 0xa5415682b1053e 0xabc2f685ef05c6 0x3643cd87a100d2 0xd7c12782430f3e) (w 0xabe09987a70f1e 0xf1c07880530b61 0x1a144bf870d0c62 0x4aa170c33714f6)))) (q (q (q (w 0x1e742af82e109fe 0xa7c31081a90ee2 0xcdc51f83710562 0xb863cc87a100d2) (w 0x19fc10f84710921 0x9c5e28bbd0662 0xcfc175830901d6 0xb8416081e30ebe)) (q (w 0x1e64127878f00d2 0x19fc05c421f8bde 0xdbc16081e3067e 0x1e6c10f8627147e) (w 0xd7c121879f01b2 0x4cc3d383610f1e 0x2e63cc82af069e 0xb040f180490921))) (q (q (w 0x1a245258633065a 0x330c130850d0d02 0x1e6415780b911ee 0x90c3cf80d90f36) (w 0x1e9c3c7835f049e 0xcfc3a040498266 0x2e63c781e309d6 0xdc40d4801d0f39)) (q (w 0xd3c02480b9066e 0x4cc3d3835f06c2 0x12606c879b0f1e 0x1e641df84f90f39) (w 0x7ec0ed84931102 0x9944638b710b2a 0x1e9c1af80490b92 0x246a024c78f0266))))) (q (q (q (q (w 0x20ea05cc771140e 0xaca06cc82f0012 0x243c04133875e 0x77c01341e38efe) (w 0x87e18582dc83bf 0xf5a116c22d004d 0xba2121c421083a 0xcaa130c103058a)) (q (w 0x192c17342af8586 0xb862a188248587 0x9a040c081004d 0x230462142298452) (w 0xb9e20685aa85c7 0xcfa178c4df0425 0xb0450f82ff03ea 0x134430a43038612))) (q (q (w 0x29c29c8280862b 0x8440e6806b0e82 0x280433a82ad041a 0xa060f58027042a) (w 0x15845ec8467007d 0xa2c67e82810ab6 0x2cd4103823b051a 0x12432c82c1060e)) (q (w 0x13ec35e403f8f6a 0x186c00c87750302 0x3142308467096e 0x60602f8059013e) (w 0x29c06584610031 0x9341578171056e 0x7fc19f81811252 0x124183805900be)))) (q (q (q (w 0x85432c82c1007e 0xc642c081ba807f 0x32c3ba84610032 0x13ec500405f814e) (w 0x21cc3ba823b050e 0x304233800d02fa 0x362758525002a 0x113450086750031)) (q (w 0x2843ba82b7050e 0x17c00680c5013e 0x1e62006c65909d6 0x15c3cd800d0006) (w 0x85409e805d00ca 0xffc0d28771007e 0x6740d4879d0d3a 0x27c3e88172801b))) (q (q (w 0x280202bc23f068a 0x119c5ec86750ab6 0x30c062828708c2 0x17610a80c3056e) (w 0xc3cc84d10d55 0x17e3b5813b0f36 0x1e7202ec05d013a 0x1e7402e808b00be)) (q (w 0x2c45ec405d80ae 0x280402fc6751252 0x3e4d4800f0abe 0x1dcc02f8c471401) (w 0xa4c007876b01be 0x343da805700ba 0x1e7410a819d007e 0x1dc40d4869d07fe)))))) (q (q (q (q (q (w 0x37c157400d834a 0x1c1c161824d0ed6 0xc1418181f500ae 0x19643da87b701ba) (w 0x75c15f400f8612 0x1f417f835f056a 0x34184800f03f2 0x67416081a50ee2)) (q (w 0x1792006c2150cb2 0x3e185823b03ae 0x1bfc098816702ed 0x10041858215001e) (w 0xbe4181400f801a 0x234165815d02fe 0x674160811303ba 0x7a01fc30b0cb2))) (q (q (w 0xc2c135401f834a 0x7c09881030cb2 0x8540078401007e 0x6b405d400f801a) (w 0x1c94006401f900a 0xc3ca801e807f 0x7e0068215007e 0x272c17f8989164d)) (q (w 0x27402b808706be 0x7c3c1876d021e 0x196416081350262 0x3c0d2830b042a) (w 0x7e0ce81a9001a 0x1ebc10380590eb9 0xc2c007801f0f26 0x68432c819d001a)))) (q (q (q (w 0x6a40d0879c801b 0x3600d800c801f 0x7e3c080030efd 0x43c185819d1811) (w 0x4d43ca8176807f 0x1cf40bb40578262 0x4c40ab830b0582 0xfe0ce803f026a)) (q (w 0x67401f805702b9 0x1db201fc30b021e 0x6a419240578352 0x4c43ca805680b3) (w 0x2fb202bc03f026a 0xfc02b8059021e 0x1daa01fc19d0616 0xc1409d813d0e7e))) (q (q (w 0xb0438581250092 0x3409f879b0cbe 0x6aa02bc1a1007e 0x1e7c39c8027067e) (w 0x1ed40e3813d0ea2 0x8543cd865f00ae 0x3416081a1027e 0x5140924057807e)) (q (w 0x9c00d879f1742 0x1e9c00783590612 0x68401f8057001a 0x22ac2ff8cdc801b) (w 0x15dc29b853d0d7a 0xfe2be845108aa 0x15e2b1856507b9 0x25ac4558a2515d9))))) (q (q (q (q (w 0x1a6202ec1a9066a 0x1d64013405f941e 0x1f6070859880cb 0xfd2043c0e10df9) (w 0x157c10c409d89d6 0x2c616880e0814f 0xb7a060c6550d2d 0x2ab42eb40cb899e)) (q (w 0x37e292826c81bb 0x38209fc5650c21 0x173428941459582 0x57618582cc82af) (w 0x3920b3c30b03b1 0xcdc3e940e5899e 0x5ce267867082e3 0x9ca0bec0110d5d))) (q (q (w 0xcdc2e1417f84ee 0x6ae33187188303 0x472036c1b300d9 0xad401340f581ea) (w 0x6b60eb8026823b 0x9a0ddc5d5004d 0x24c01341c78bb2 0x25e04b80268127)) (q (w 0x9a04cc099004d 0x214013408d811a 0x75e0ee8026810b 0x9a0ecc30d004d) (w 0x7d401341dd8612 0x7ee0fd802683eb 0x9a0edc1db004d 0x24401341e183c2)))) (q (q (q (w 0x7e60fc80268123 0x9a10ac225004d 0x8ac01342198446 0x9e11380268447) (w 0x7a2103c209040d 0x82418841e98412 0x8962818a2c8413 0x168c2cf826903d1)) (q (w 0x8ae2a58bbe844f 0x15f4217829701c5 0x8fe31d8a1481c7 0x8a2134c0990445) (w 0x5da136c1d90132 0x16f45f7427383f2 0x9de32e88a10d7a 0xb601682490da5))) (q (q (w 0x9260fa828305f9 0x2f2140c1f90f59 0x1d0a05ec1e1072e 0xc421842838bea) (w 0x208438840318066 0x33402a80c8850f 0x59409a817680ab 0x2fdc2d240c998fa)) (q (w 0x1e9405b8798819b 0x129406884dc8517 0x32404081768527 0xa6401482d6852f) (w 0x5da014c3330576 0xcd450d42af8202 0x5845ed82ae856b 0x5da0b0c13902ca))))))) (q (q (q (q (q (q (w 0x31c21f85c515a6 0x196c54485d30b2a 0xaf416c40c7875e 0x1440a5416581da) (w 0x1d4c5a640518096 0x22d41b082068297 0x5dc11a82c902de 0x58c04780990106)) (q (w 0x17d402f408f8272 0x15941cb86a11886 0x19bc06786bd0eda 0x318403788430da6) (w 0xdd43c1832d066e 0x1ac0af819d0366 0x9c414681cd03a2 0xbbc103820d0422))) (q (q (w 0x195c41f880b03d6 0x17441568139064e 0x210a02fc08f03b2 0xcb419b81830d42) (w 0xe4405183750082 0x1db4621819d02b6 0x19441648a4305ea 0xc9c12283610b3a)) (q (w 0x23c0ec82ad0272 0x1a8406d404180be 0xb1c521824d1886 0xd3c421859d0ca2) (w 0xdd41b9832d066e 0x1be09c83270f86 0x4e40ce8c5900b1 0x193419184ba80b3)))) (q (q (q (w 0x195c12083af0ca2 0x10403740a38272 0x23c0ec82ad0146 0xd0c3a1404180b2) (w 0x1ad407286c50836 0x310c2dc83910486 0x192401c806d15a2 0xebc09f82010eda)) (q (w 0xbbc02f82350482 0xc9c32b87c30082 0x1d0a020c08f0272 0xdd4362832d0d42) (w 0x814177861b0d6a 0xa3c446405f83fe 0x310c121805f09ca 0x1924328806d0aca))) (q (q (w 0x2ad41d8808315b6 0xab402c8041002a 0x4e4193808f03b2 0xb8a00ac6570f86) (w 0x20f41d7813f15e6 0x17242e885cb0132 0x16647985a48083 0x7ac0fc82ad071e)) (q (w 0x195c25f864d0082 0x12ec2b280190486 0xec40418137064e 0x7a411d80b28083) (w 0xe3c1eb85a508ca 0x195c25f864d0486 0xc9c25d85650032 0x4dc041888d0762))))) (q (q (q (q (w 0x3dc60b882480bf 0xcb4175406d81d6 0x7844bc406f839a 0x8c2059c1bb0b2a) (w 0xa02067c1bb075e 0xc3c58540db915e 0x56e18587b081cb 0x5bc1808289040d)) (q (w 0x9320b7c2c90276 0xd7c16382fd03ea 0x4c41241ff8e42 0x8c60ef877c8403) (w 0x12942698a0d1085 0xc2c08782308483 0x341aa8c01048b 0xcdc14f8c8a849b))) (q (q (w 0x12942698843049a 0x9c60058200849b 0x300a100cc370401 0x29cc16a42898666) (w 0xa1c0c68874851f 0xa645df8a3f0ade 0xa1e11585f10bde 0xabe0fd81bb0f99)) (q (w 0x8ac143862504e1 0x210c126883f1016 0x8b2115c4a509a6 0x24c14a81d9038e) (w 0x8ac0e682b10f06 0x4845c9424d8402 0x24ac0ff86610c66 0x2362127c659049e)))) (q (q (q (w 0x4d4098876d0042 0x2c9435a4271907e 0x8ec32581fb0d6e 0x9c40ff88b505fa) (w 0xd3c32c81d9049e 0x804115824d147e 0x210c12088450f86 0x80625284d30d8a)) (q (w 0x5c4476422b848a 0x8ee006830b0582 0x210c100822b186e 0x852100c4a509a6) (w 0x5da115c2ff017e 0x120456e803916ca 0x5760ae821a8073 0x30410dc0170939))) (q (q (w 0x3062af80110cae 0x112c35c81fd0071 0x132c2af88e9002e 0xe6008806700b6) (w 0x9ba02dc5610a59 0x27e0ed809f023a 0x76e2fb81db0b41 0x236040808d02ed)) (q (w 0x99c22086bb0185 0x24c08e822d0446 0x30e0d687148127 0x40e098810304d5) (w 0xb0445f873d052d 0x1ebc0898272823b 0x22fc32c810304d6 0x1514369861e8227)))))) (q (q (q (q (q (w 0x7e409e848c8263 0xd1c06141fd83ba 0x80441840c383ba 0x90667d83f08403) (w 0x16aa122c2530acd 0x54408e424d882a 0x8c4089810302a6 0x2f7a081c1d90cb2)) (q (w 0x23426681d90272 0x76465741138cd2 0x14ac21f858a823b 0x157c35f803511d2) (w 0x54645f82dc806b 0x19603281fd020d 0x6740a9cc790601 0x4e417b811d0ca2))) (q (q (w 0x19a404684cd03b2 0x2692046c6570abe 0x47632c866f0252 0x40408680db02ed) (w 0x4426781d9011e 0x36e2288aec811f 0xd4402e824106e9 0x36c39b861f06aa)) (q (w 0x17651d81c31826 0x23c25281f1001e 0x15142f38c3a8483 0x314c51e80f5008e) (w 0x70c007814f0292 0x7c412087b30f3a 0x1c32120c08f094a 0x49c2b88c3b0f72)))) (q (q (q (w 0x13c40e180f5147a 0x53c0a480f718a6 0x99e0d0824f81ee 0x90201cc6bf0071) (w 0x14ac03341138226 0xe5c075868a80cf 0x5dc0e38091017a 0x9be3d28adb1892)) (q (w 0x9c625281f104cd 0x236c28682590415 0x252c0c080f905b6 0x9ba105c0f7066e) (w 0x19c265855f04e2 0x20b2089c2410226 0x49c03c4241866e 0x53c16d8149004a))) (q (q (w 0x2a0c025828e84b3 0x1b4c2b8814d03a6 0x1c0412c80ed01e6 0xdb438886dd0dea) (w 0xaa40e9c27506a2 0x172c686821d0ae6 0x20a40d78803104e 0x9be3cb8bb484b3)) (q (w 0x1c043978025074a 0x9c6093836d0a8a 0x941d2870104dd 0xa7c61d87330e1a) (w 0x9c46608bd70c3e 0x53c0a48123024e 0x6bc06d832f066a 0x14f40b5426f8b96))))) (q (q (q (q (w 0x534022819b032a 0x187c37786d3024e 0x15b427181968337 0x11464e862f0d4a) (w 0xfc3668757029a 0xd541b685890a8a 0x6bc2e5834f06ca 0x9bc07680f30336)) (q (w 0x19bc12c8335065e 0x209c32b84a50cf6 0x65e41481af1006 0x9440cdc57303a5) (w 0x20b419b831b0ade 0x6bc4018829032e 0x209c2e5808f0f32 0x1b32047c113104a))) (q (q (w 0xdb40e985450dda 0xe4120808c832f 0xdd414a88968073 0x2b6c62481770342) (w 0x157c2b9877f0996 0x44c04780390f32 0xcdc033882c8073 0xe604781130072)) (q (w 0x20d402ec1a900b9 0x2c046c83100cf 0x137427c884a811f 0x23c2e485cb107a) (w 0x51428480e2811f 0x82c3ce411381c2 0x51626982011086 0x322047c039011d)))) (q (q (q (w 0x6d404c81d9139a 0x99c3cd40c989ae 0xc0e9c8350192 0x1ea047c039011e) (w 0x24c0aa81ff0242 0x6cc0ec8b19106e 0x440e388031052 0x306c3bf882704c6)) (q (w 0x27a049c82d0cde 0x24c412409f8bee 0xdc40548a408127 0x9442b786f1152e) (w 0xb840d48b19180a 0xcdc41288031052 0xe441188270126 0x102c01d4093811e))) (q (q (w 0x1e64054cb19106e 0x209c41488250126 0x24e01c808f1046 0x2bac1b641558192) (w 0x1b4c3dc8c6106e2 0x26740768c3b0d9a 0x684094871f17f6 0x200c414811d0746)) (q (w 0x3b40cb411d8d7e 0x9442b7899d06e2 0xcdc0d081290e3e 0x47441688031052) (w 0x5543cc88271046 0xe60498039011e 0xe2049c1c70179 0xe604788270b96)))))))) (q (q (q (q (q (q (q (w 0x1a1c18b406580ca 0xbfc09081f50292 0x196406181bd0e42 0xbb2047c1dd0582) (w 0x206419680eb035a 0x114429b80e3059e 0x1b1428484bd1582 0x5443cd808f04f2)) (q (w 0xb040ee800d1826 0x201c41a87bf0072 0x23e032800b1062 0x157c32b815d17f1) (w 0x186c0d340bd8022 0x157c0e387c90f8a 0x77417f81f50022 0x8b2061c2c10cae))) (q (q (w 0x71c13e80c3017e 0x75c04881dd0022 0x157c0fe8c4902ee 0x19fc35240c38996) (w 0x18d431740e38a0a 0xbaa08eccc30dd2 0x30c0474155867e 0x7d419f40c38072)) (q (w 0x71c0ef827d0456 0x57632c81dd0582 0x19bc3a2419787de 0x23c0618196834f) (w 0x1ac116408f8072 0x3ac1ba814f052a 0x77c13e8231065a 0x254c63640c383ba)))) (q (q (q (w 0x1a408941978a12 0x30c3ce879b065a 0xe4006810304fa 0x30e032808f0b92) (w 0x19406185cb0859 0x1eec0ae4065811e 0x1e9201cc0650072 0x30ac41840658346)) (q (w 0x301401d408f907a 0x20a417081a30077 0x38403340c3904a 0x40e100879c80cf) (w 0x103a060c6bf0181 0x57601c811383f6 0xe40dd84f900cd 0x2632033c15d028a))) (q (q (w 0x9b4111825f037a 0x7ec0dd809903b2 0x12040318384828b 0xebc09989e90ce6) (w 0xe2031c4cb12b6 0x74a0a2c011028a 0x4401c81bb00c6 0x18a033c0670006)) (q (w 0x6c01c40638376 0x86a033c067035b 0xa4a0e9c55f0d7e 0x57441185a9028a) (w 0x1c4a0ebc03900ce 0x94414f86fb0052 0xcdc0d7821d031e 0xa40a287988053))))) (q (q (q (q (w 0x57441181d704f2 0x19c41288031052 0xa400880628053 0x18ec5df40298072) (w 0x12c01384ad039a 0x1ac61d82950376 0x2fec4ce80ed06ea 0x200c094871f0342)) (q (w 0xe40fd83370ae6 0xa441181d7105a 0x9e03381450f32 0x6b2014c55b07f1) (w 0x23bc1b84027804e 0x7c402e406386e6 0x17a0a2c00900cf 0x5450c810d0082))) (q (q (w 0x3c1f64041899e 0x1ecc0aecc3f00bf 0x202c15680410f3a 0x240f88027028a) (w 0x51402e8830828b 0x19a004c00903e2 0x178c02e4067894a 0x9e428483370d0a)) (q (w 0x3a0a2c00900ce 0xab4047856f0082 0x9c00481451086 0x26c1e28c488013) (w 0x106045807f02ee 0x4445784fd0aa9 0x157c5fc82f708fe 0x81a03fc0090cd2)))) (q (q (q (w 0x41435e8c31051a 0x18ac2f6804c8117 0x157c32b8a330bfe 0x68461f83ec809b) (w 0x1343d28147020b 0x70c2e78011055a 0x2400181f1004e 0x12dc095404d80fe)) (q (w 0x4743b8860b0856 0x5161a883550342 0x205447682ad0cd6 0x157c19b84570496) (w 0x70c01385cf009a 0x1fc004800303e2 0x92c107884a809b 0x1924328808b069e))) (q (q (w 0x195c5fc82f70272 0x83c004407f8abe 0xcdc097418f809a 0x1e7c0c7884b025f) (w 0x134013800900fe 0x2f142f68526809b 0x28842ff834f0c56 0x1fe35f82ad1466)) (q (w 0x17fc31585ed1691 0x5c35f82ad12de 0x173c32c807f0ac2 0x149a0c7c027085a) (w 0xd3c1af8bc50bf6 0x1afc03f80a7031e 0x9c21685cf0022 0x12dc0dc418f8cb2)))))) (q (q (q (q (q (w 0x7c08e860b0856 0x201c335835506a2 0xc15685cf106a 0x6b6013842d102a) (w 0x119c05085ed0851 0xd541a8801f023a 0x158405384b70cd6 0xcdc22b824b035a)) (q (w 0x20d4403818f04f2 0xc156842d0b9e 0x63e013804d0012 0x20d440381a107d9) (w 0x63c3cd80f7187e 0x1340048003055a 0x10ac3054009804e 0x6e427f84b71496))) (q (q (w 0xd541a8866b003e 0x183a026c24b066e 0x25ac2d587610dd2 0xcbc19a82ad0ba2) (w 0x28c1028a18831f 0x2402e888b002a 0x1f7200ac4a503e2 0xab40ae40a381e2)) (q (w 0x12940f880270386 0x5403387b30f3a 0x314c1b68062802b 0x49c03986cd0da6) (w 0x68c0a4814f0246 0x19e1d78bf880c7 0x22078c2770b39 0x22033c01500ce)))) (q (q (q (w 0x412060c0150182 0x51c4278105855a 0x9c06087a51036 0x20540a240c180ce) (w 0x28fc476866b0386 0xcdc15685d108ae 0x9c00a855f0db6 0x23400ac0c100ce)) (q (w 0x2d22033c027186e 0x174403f80a70bea 0x1c3c0138017186e 0x28405a40178caa) (w 0x11a40268095014e 0x182c051842b0086 0xd441b6801f023a 0x28fc335881506aa))) (q (q (w 0x174407c8457036a 0xcdc1568835100e 0x19c004801704f2 0x2600a8027186e) (w 0x1e6c00bc0f70209 0x30dc40388350012 0x22d2004c015004e 0xc2c00681391172)) (q (w 0x9c00ac2ad0582 0xd5411c401f8012 0x298c2ff862b04b6 0x23b41b9834f0626) (w 0x1362e882ad001e 0x96c2f9849b0679 0x2d7c00f804c80cf 0x1363378009004e))))) (q (q (q (q (w 0x2224315840d00cd 0xd3c1898a630bfe 0xab42e888ed06e6 0x15dc27f828280cf) (w 0x116a03fc8ed065a 0x96c3a38a1d0dd2 0x17c529824504ae 0x23b4156880b0f3a)) (q (w 0x101c03f85d1001e 0x13429b8057001e 0x3e0138b5f003e 0x304c06d8a3b1921) (w 0x13203fc1a3009b 0xfa046c84f1036 0xdcc1a7831306aa 0x1e94032808c807f))) (q (q (w 0x9c00f800f1086 0x28ec1aa860a801f 0x10bc35b86610d02 0x15dc2be834f0a6e) (w 0x2d1c156865706e6 0x1b140d4850914f6 0x236007867b004e 0xab4476833900bd)) (q (w 0x543ce883f1016 0x280c1754015801a 0x2400a405f8232 0x3e046800f004e) (w 0x561b9833906d9 0xab40d08a5311da 0x28e265800e811b 0x192433a81c50565)))) (q (q (q (w 0x68403340b58abe 0x30601381251096 0x4662af83270361 0x85c39185ef0539) (w 0xd542ff836d023a 0x298c010833901c6 0xeec4768373152e 0x1a43cf800d0092)) (q (w 0xab425281f10cae 0x2e8c1f340e38ba2 0x38c04688410ef6 0x48425281f10abe) (w 0x2d4060811901c7 0x2400880350146 0x7c007855f004e 0x69a01ac0090036))) (q (q (w 0x192404540a38d7e 0x157c32b89f913d2 0x1ea425b81828117 0x192433a867705d6) (w 0xdd4196808b01c6 0x12416082ad0cae 0x41c34e856b07fe 0x132c6248adb02ee)) (q (w 0xcc0aa40b58abe 0xf7453181bf0c26 0x4cc4ad813f0c92 0x41c0bb80b5075e) (w 0xb0456d80491892 0x24008869d07fe 0x7c2af856b004e 0x3c2658035033a))))))) (q (q (q (q (q (q (w 0x287412b836c803f 0x1e244768373033e 0xfdc31e40339036 0xdec1be837f101e) (w 0x28f4046835514e2 0xd3c2e888ed0672 0xab4019819d06e6 0x157c32b81b70146)) (q (w 0x12940f885d1033a 0x3c00f80350012 0x6fc1dd4033804e 0xf74090814d00d6) (w 0xebc4ad813f0976 0xd40ce855f0066 0x3e007801f0996 0x59a00ac01506e9))) (q (q (w 0x1e6a00fc34f0cb2 0xab41b9801f009a 0x20d40068831100e 0x3c0048027186e) (w 0xf4c2c9820c803f 0xc1417f813503d6 0x9e2019c2c10616 0xcc3cd808d0146)) (q (w 0x23b41b9832d069e 0xab441a88070ba2 0x9c61b800d0cb2 0x26007801f0012) (w 0x1632007c4390419 0x5d44e38583014e 0x1a7c412401f8d7e 0x15a019c0270012)))) (q (q (q (w 0x1dfc2ff8a63197a 0xab42e889c50c56 0xd633780270012 0xcd401f83550499) (w 0x17441568367065e 0x20a41a78035007f 0x20b433786571006 0xdca01ac009004e)) (q (w 0x9c15680350352 0xce00488250066 0x332401ac0710d99 0x3304031836d01da) (w 0x87419a81af094e 0x32f402b8066809b 0x6c3bf88270cde 0x1744019800d1836))) (q (q (w 0x20b43378027104a 0x27401e40338012 0xf6160813d0776 0x30c40f5800f0421) (w 0xd3c2c486f3007a 0xcdc19c82c106e6 0x174441488ed065a 0x6a40138009055a)) (q (w 0x3e00488250066 0x74a019c50b14a1 0x15e32b88e90e9a 0x92c1a780f10115) (w 0x19243288057105a 0x133405e813905ee 0x264a02bc55f0022 0x20b2033c449055a))))) (q (q (q (q (w 0x15c3cc8067025e 0x19e0048027001e 0x1dfc4f480dd07cd 0x1d426588a30982) (w 0x157c2dd81eb0422 0xdcc196834f007a 0x19c160800d11da 0x174402b8799055a)) (q (w 0x3e0048027001e 0x18aa01ec01b104d 0x4b401f86d3128a 0x1c440c78c330952) (w 0xcbc1aa847500f6 0x23b41b98437066a 0x2c640d4845108aa 0x20b433782ad106e))) (q (q (w 0x174440188290d3a 0x208c01385430cb2 0xfe0048825001e 0xfc15681a90add) (w 0xfe0048027104a 0x1e8a02bc2ad0099 0x19e004882d007e 0xd5411280db1155)) (q (w 0xdcc01983390662 0x200c414800d11da 0x2401f82ad104a 0x208a033c067004e) (w 0x19c3cc800f0186 0x2401f803d0012 0x31bc2b08028807b 0x1afc00780110782)))) (q (q (q (w 0x20b432c866f007a 0x74407e40298012 0xa1c37382d708ee 0xd542c488750956) (w 0xcdc2b7818d0322 0x5da01ec24b08ae 0x135c13f85d30c32 0x20a401e403f8b2a)) (q (w 0x2400788231006 0x15ba01ec0270052 0xab401e80290342 0x8ec014403d804e) (w 0x19e0138009007a 0x1e6203ac60b0c55 0x1d2033c00900ce 0x83417885530b5e))) (q (q (w 0x1b340ea83a71472 0xd544ce86f50e02 0x174409488fb002a 0xce415683731926) (w 0x3400ac8ed0662 0x208c01488031052 0x240338027001e 0x199c3154009807a)) (q (w 0x16b41d085af072a 0x1423b81f30962 0xb5c02989c2800b 0x1fc2007c0fd0d9a) (w 0x3a013c001160a 0x23b2002c701000a 0x3e22b8339001a 0xa6125800d06e5)))))) (q (q (q (q (q (w 0xf624785070715 0x662029c1390fe5 0x2b3a033c5470866 0x48c09840758542) (w 0xc82045cc530292 0x52c1dd408d83c2 0x131c3f7865714de 0x36c1b4409d8012)) (q (w 0x28e11282ad0066 0x53407681270285 0xb9205ac1a3029e 0x15942b183dd0a5e) (w 0x1d9204ec009013a 0x1cea05ec65f02de 0xd606d80b5006a 0x20f205ac1b318b1))) (q (q (w 0xd2c04f40c1841e 0x30e4d980c6813f 0x192459640c7875e 0x15642ae83ea81bb) (w 0x130406983dc81c7 0x24404940f18996 0x3f600883428127 0x1552083c0110d0d)) (q (w 0x444b241198022 0x2fe00880be823b 0x3fa091c01109dd 0x440b940ff8022) (w 0x49e00888ae824b 0x8aa067c011019d 0x13345d640118022 0x5a419680dc825b)))) (q (q (q (w 0x376266810106de 0x1574071852107b9 0x4c609284be81c7 0xf72099c07b1185) (w 0x2140bb413f88be 0x6ac3f840918122 0x5161298cdc8287 0x200a0a3c4dd1095)) (q (w 0x62c18e414b8386 0xccc15d8a8706b6 0x46c2d941558cc6 0x2524194415d8b62) (w 0x27441941678676 0x27441c4169909a 0x308441f416f90ae 0x27442241738bbe))) (q (q (w 0x27440f41839062 0x2914421418b900e 0x66603481f6831f 0x8cc060c0c11095) (w 0x524023814e833f 0x654022814c808f 0x14c452e40458ae2 0x69e41d882f032b)) (q (w 0x16ac2bf8a290c51 0x67a0d6ccd70e26 0x9424141b18bfe 0x53c1ac85710d46) (w 0x1c340d881a10292 0x5aa0d8c1f70312 0x67a022c0450a9e 0x114353419f83ee))))) (q (q (q (q (w 0x6842ff8cd706b2 0x1c4438686ef0da6 0x3b40cf85ff19ae 0x6f2022c1b101e6) (w 0x6ec2ca804f03b6 0xae411983070522 0x484045802505b2 0x7ec0a4814f008e)) (q (w 0x5bc0d081690cba 0x7bc0bb404f808a 0x1b4c02180b38166 0xd44686419f8e22) (w 0x474418819f065e 0x69c004809d0a62 0x3ac07b80f301da 0x1140b4816f009e))) (q (q (w 0xa7c0d08aa2808b 0x200a022c1f1008a 0x26cc0e18091019e 0x203c0b68807075e) (w 0x33e0fb80c0809f 0x5b62ca86190165 0x1472022c04f0089 0x6ec2ca816d16aa)) (q (w 0x215c252827902db 0x1294149814705f6 0x6544134045808a 0x3020cac0eb01ee) (w 0x6541a68335043a 0x65602281131096 0x20c20cfc33517a1 0x2410e811d823a)))) (q (q (q (w 0x67c41d83350552 0x6540a3804501a2 0xbec0b68856808b 0x51c022883904f2) (w 0x33ac4064045832a 0xf606b803c832b 0x12940f8880f019d 0x35e232813e819f)) (q (w 0x5dc1cb83cf0791 0x186421f84470136 0x165454485d307f6 0x33e06783af013a) (w 0xf8209fc1a10cc9 0x2742438123006e 0x48c00b882e8247 0x11406781690316))) (q (q (w 0x5e25281f1013a 0x59403980710e09 0xa942e88213041a 0xf8a038c1cf045e) (w 0x24dc4868789089e 0x131c0908a751086 0x5bc1d78a9b003a 0xd740334073894a)) (q (w 0x1bac386873b02d6 0x294c12a8a3b180a 0x27455c8065147a 0x20b40b7884f1036) (w 0x30a033c4a500e6 0x27403388430996 0x5c022884b075e 0x5c022881b00e2))))))))) (q (q (q (q (q (q (q (q (w 0x13c461f813e802f 0x201c41a81f680cf 0x68430e808a80e3 0x1e0406f853712c6) (w 0x814021865d047a 0x14ac268843502ee 0x1ce4038835062a 0x2ac06a819d0405)) (q (w 0x3ac0768a090732 0x10d40bb804300e6 0x14ac34e84d1062a 0x19a039c807106a) (w 0x20c4039882301ee 0x201c022820900e2 0x5c0a380d1106a 0x20d4403804c80e3))) (q (q (w 0x2408e85d1055a 0x11403880d11076 0x20e2026c017028e 0x36c25a4071910a) (w 0x206c03287c711f6 0x150441c80e1109e 0x13434e80171072 0x181c30e8bc280e7)) (q (w 0x2e6407783a710ea 0x1a7412389cf0252 0x13400b8839008a 0x2ac0758b9a8157) (w 0x20e413c8073031e 0xd2039c017009a 0x19447d8543180a 0x11403880f301da)))) (q (q (q (w 0x13441c884f1036 0x16c06f4035802e 0x210407587890732 0xd40c781290e3e) (w 0x20e413c807310ae 0x5e0228017009a 0x7da01ac08703e1 0xd40ca80458296)) (q (w 0x33b4127882e809b 0x6bc04e8035009a 0x2dc40381f680b7 0x11601a805b008a) (w 0x30c2038c0871069 0x25740bb81bd03f2 0xb6c15c832d03de 0x22c010802505b2))) (q (q (w 0x5240a780470242 0x20ec3378531035e 0x35c0734021816e 0x6f40bb865108f6) (w 0x7bc04f808d17fa 0x196429881c70726 0x1e0401080eb012e 0x2dc41d866f1836)) (q (w 0x362010c0710b96 0x201c01040258012 0x16c0228025016e 0x11540d64021802e) (w 0x18044768889066a 0x6bc61c85cf055a 0x1f44034035806a 0x8400b804d006a))))) (q (q (q (q (w 0xa8c55a80bc806b 0x18a022c479098e 0x7c4022882f01ee 0x1162d484a5013a) (w 0x173c022807100ad 0x11403e818a808b 0x5c0108209006a 0x8fc15389588043)) (q (w 0x28f436986f901ee 0x3dc0a7804701ea 0x7b41ae8cf6806b 0x1f02022c5cf0c1a) (w 0x6240008c4106b2 0x72c2da400183e2 0xaf436980510e36 0x1bcc00089b50c72))) (q (q (w 0x6240f887110da2 0x41a68cb28003 0xf52026c4a50003 0x27744f18557066a) (w 0x1b43e5835917a2 0x7c42d4804d01d6 0x13600b8021094a 0x2028c17f1965)) (q (w 0x1294028804d01ee 0x71c0be404d802e 0x1344371809109a2 0xbec26988230a56) (w 0x3dc028800080af 0x13426980570006 0xd2000c0170042 0x172c000404d8342)))) (q (q (q (w 0x744014001802e 0x1f40e1880b100e 0x14412e800080a3 0x7441740018042) (w 0xe6202bc09d108a 0x160c2c280a702f2 0x22940ba86bf003e 0x2dc04484d11076)) (q (w 0x7e02b802509a6 0x41400f80510099 0x7c07b80e103e2 0x601080510002) (w 0x11e455a8109182d 0x4416801f898e 0x213c032803a8043 0x8441c85410077))) (q (q (w 0xd2010c0170002 0x440d802100ca 0xb401e86d2806b 0x29f427a80470e4e) (w 0x3dc01a81af0bc2 0x4427881b0042 0x7464388388043 0x8400b882d1086)) (q (w 0x206c02640218002 0x206c01080f700ce 0xea010c001109e 0x4010816f0a86) (w 0x14943274017802e 0x215c00480171086 0x6000802102de 0xca401982251155)))))) (q (q (q (q (q (w 0x95406d878d03e2 0x4331804f0346 0x5c0b98352802f 0x2200bc0010ad6) (w 0x5a4089883b02da 0x244174017802e 0xb636d83528043 0x2dd200bc0170002)) (q (w 0xd60e685ed038e 0x332c0c585cb0335 0xc6c36d821d04a2 0x5c0008337035e) (w 0xee28589e6802f 0x5e000802d002d 0xca451a817b134d 0x18042e58ba1192a))) (q (q (w 0xddc073402d8cc6 0x7bc5fb865102ee 0x2bd201ec3930942 0x12bc13d85530c16) (w 0x1b6403c80070096 0x9441b8829f0b12 0x4a447d80230ade 0x2fec0d08a970e3e)) (q (w 0x419b85730db6 0x8e5cd8020800f 0x8c023c4730001 0x20c2011c0f701d6) (w 0x1c00b802300da 0x12e31c815c8047 0x7600e816d1075 0x60416b86210095)))) (q (q (q (w 0xdc40b3829f06a2 0x740b485cb06ea 0x760f883370342 0x59c07c854506e1) (w 0x20bc0d083370292 0x62c0c1801d0012 0x1c011804703e2 0x332003c001002e)) (q (w 0x1a5427f81cd0bda 0x50a00bc2f30532 0x2ca43e7401d866e 0x4bc00040238aa2) (w 0x1da41fd4001800e 0x160c2e380910902 0x132c04e81bb12b6 0x1dc2003c0010f36))) (q (q (w 0x14dc08d812b0f72 0xad44f182210f82 0x1e94295835919ae 0x1e7c4638601005a) (w 0x2743d387a1000e 0x1e6a003c0010f36 0x1e7a023c0010226 0x1e742a4804713c6)) (q (w 0x1e6c04e87a7000e 0x2ebc04840078002 0x1a2c2c180eb07be 0xefc268839307a2) (w 0x4001828b094a 0x43ce81c7000e 0x2cc0428114808f 0x167c2f58377084a))))) (q (q (q (q (w 0x6ec33d85950726 0x1e6401587a68097 0x1e84034804b0012 0xf92015c0470002) (w 0xf427f8a4b006a 0xcdc34580eb0126 0x71c32c80490cf6 0x11c60f87a70726)) (q (w 0xac3cf8c2b0f32 0xa2a015c001000e 0x1c015803581c2 0xb43cf40078002) (w 0x2743d387a1018e 0xad42d5402b8002 0x2ef466b840d06b2 0x1e7c30080450bf2))) (q (q (w 0x174401582ad018e 0x1e9c3ce84cb000e 0x1da015c001013a 0x149410885b70086) (w 0x9c36c86e7000a 0x6941aa858906da 0x92c19b818d0322 0x1e8403480af055a)) (q (w 0x13442e880b70006 0xd422b879d077e 0x1c000802b0f36 0x1046448176800b) (w 0x81422380b90136 0x103c1fd85ff087e 0x141d785d31512 0x1c2e88001013a)))) (q (q (q (w 0x9c586879e804f 0x1e6c04e87a7000a 0x188c66640278002 0x1c4c2ff803b092a) (w 0x1a401182851842 0xa6422b80050f42 0x174461b87991362 0x40138035000e)) (q (w 0xf6423686c68047 0x794212803101fe 0x17ac2cf822706ee 0x16541c988811976) (w 0x197401187a70ba6 0x30dc3cc867b000a 0x40138035000e 0xa2407580168047))) (q (q (w 0x30dc3cc8393006a 0x5e0008007004e 0x4cc23a818709d1 0x150c2bb87131156) (w 0x22ac01d8acc8057 0x18a414d84550e26 0x115c3d080690c56 0x174400b800504c6)) (q (w 0x40038027006a 0x1a0452c8574805b 0xb430287130076 0x98c22b87a100d2) (w 0x1744011879f002e 0x150c0008007006a 0xaa016c005004e 0x17bc38986670076))))))) (q (q (q (q (q (q (w 0x7b42c880588057 0x17b4015829b02ae 0x98c1c98017005a 0x1e8403480230f3e) (w 0x115c61b8799000a 0x401380350ba2 0x160098001800e 0x8cc2228b4304d1)) (q (w 0x415781d903f6 0x1e00280090376 0x5e00081410331 0x30ac4264023906a) (w 0x1c0028039105e 0x9a015ca0d004f 0x9e0158071002e 0x9e401380c909a5))) (q (q (w 0x9e00080050056 0xecc0aa84850e25 0x504034835912ea 0xae19b86630002) (w 0x20ea016c0c91061 0x8c41d403189ce 0x1c0028039004e 0x1e0008027005a)) (q (w 0x10541ac802b10b9 0x198c19b8af51246 0x70409382808047 0x58c0a08101021a) (w 0x4e40ec84cf0132 0x2003c001000e 0x3a40934027899e 0x15a461184f718ce)))) (q (q (q (w 0x7c400b402b930e 0x2584065402d894a 0x2864279846d104a 0x49409880eb0222) (w 0xd641b58783016a 0x409c865f013a 0xaa016c02d000e 0x197c23c8b1d16ee)) (q (w 0xae04e80010272 0x1a42bd8c0508a5 0xd60d480010282 0x2f3c39b84070231) (w 0xd429b85470976 0xd4419a8c611476 0xaac1b9837506aa 0xac41780b50f16))) (q (q (w 0x197c003814100d2 0x6a40f880010272 0xae04e8845094a 0x4088805d105d) (w 0x129404e884503e2 0x9e013802d0056 0xe7c3608237041d 0x163c29b89b3046a)) (q (w 0x160c1b185290382 0x504078808304fe 0x13340af80d3013a 0x197c0008139036a) (w 0x7a41e1402b804e 0xbd405284271366 0x57c32f800701e2 0x40da84cd0272))))) (q (q (q (q (w 0x5bc295802f030a 0x133409c832d066e 0xb62528001036a 0x1c05a866b0f15) (w 0x409c802d013a 0x1702015c0270056 0xdac3c4802d8d82 0x6404e800706b2)) (q (w 0x133409b865f01a6 0x372017c001025a 0xd6407280c10bea 0x504034801d0ad6) (w 0x34c00c82ad187e 0x4b426681370cbe 0x10c07584a503e2 0x4080810d02ee))) (q (q (w 0x7c400e802f000e 0x1c0a08069187e 0x9c02180eb094a 0xac080810d02ee) (w 0x19ac003401d8002 0xbc016878a805f 0x7404e816f066e 0x197c0698019094a)) (q (w 0x9c09684cd026e 0xac080810d02ee 0x90c596402d8002 0xbc19681270c7e) (w 0x4dc32f80d30032 0x5dc000812d099a 0x32fc2fd8b2c805f 0x184056863f01fa)))) (q (q (q (w 0x1bdc05080c500aa 0x64016802f0f16 0x197c0b080d302b2 0x133404e8007003a) (w 0x4dc013812d036a 0xac080810d02ee 0x174400340198002 0x34c07140198032)) (q (w 0x640028822803b 0x80400b8024804f 0x20e40138487106a 0x137200bc0010032) (w 0x14dc08089e3007e 0x135c0dc809502be 0x40da8019004a 0xb4c209802b8a56))) (q (q (w 0x2f545e281e3065a 0xab4012800106b2 0x9c243852b000e 0x5e00c8839002e) (w 0x1400480311045 0x6400b80010402 0xf2c0d58022804b 0x9419b80050012)) (q (w 0x5e00b8019106a 0x2441781f70401 0x640a080691052 0x400b800b000a) (w 0x245ea882e8047 0xab400b800b000a 0x25ec1da4025800e 0x137409a80bb0ba6)))))) (q (q (q (q (q (w 0x11a404a8cd90056 0x20bc0da802503c6 0x1441680190012 0x15ac00b800b110e) (w 0x20bc50680010046 0x5c00580050012 0x56a000c0070ba2 0xd245b740058272)) (q (w 0x72441c40078002 0x2a40a340178002 0x1e9400b84a50036 0x660008013109e) (w 0xf5a011c01315f5 0x3ac03588e31222 0x160c0118149029a 0x341c983d109a2))) (q (q (w 0x1e9400c8843002e 0x4200bc0010026 0x77c1c981c71626 0x413e81dd0582) (w 0xdc457b81488023 0x41c0fa80108033 0x8e000801704fa 0x17e422a81450b55)) (q (w 0x335c5de8c3911da 0x4300800d055a 0x8c2e8801b028e 0x5da012c001003e) (w 0xbac0f3859b01ce 0x14c427581ef000e 0x113c00083930582 0x3304196834f114e)))) (q (q (q (w 0x17440d782ad11da 0x2dc41d86590cde 0x2dc3cd8023004a 0x1e00f8013002e) (w 0x22400084eb1665 0x2dc00f80071062 0x47c1ce4007802e 0x40a8879a802f)) (q (w 0xb1408582e8803f 0x5e00080168047 0x2752011c0010045 0x4200ec4c5003a) (w 0x8c41bc801183f2 0x1e6a012c00103ba 0x1e72013c001043e 0x1a418587a703ee))) (q (q (w 0x4013809d03e2 0x197c08b80048057 0x4f43b540058002 0x124182802d8276) (w 0x197c01587d9000a 0x9c04e80070582 0xb400e402b8002 0x131400b865f000a)) (q (w 0x16013809d0056 0x5e00084eb1735 0x13ac476806f0419 0x30c40f5800d055a) (w 0x1c02482c1004a 0xcc43a7401d8002 0x3c1b988ed0066 0x94034800d055a))))) (q (q (q (q (w 0x1ec00087a1000e 0x98c3d3801d0242 0x4c3cf8265183e 0x40c00080070036) (w 0x1600b8005094a 0x85411480bf0805 0x4e00081f903ba 0x1f64011801102ed)) (q (w 0x40ef82c103ba 0x3c019850e8023 0x20cc0068ba11a02 0x5c60b8831100e) (w 0x13ac0f8801b000e 0x28c418400f8002 0x62c00b8c17001a 0x7c40088007001e))) (q (q (w 0x3e002800109d6 0x30c409081930029 0x73401b820d03d6 0xa4196834f05d6) (w 0x2d7c17d82ad11da 0x441608487001a 0x13ac003800f000a 0x1600885d10002)) (q (w 0x1e52003c0010581 0x4135400f8002 0x56000801a8023 0x43a00bc0010615) (w 0x40ef401b8002 0x36000800c803b 0x982011c00103b9 0x413e40258002)))) (q (q (q (w 0xae00082308053 0x17a016c00103f9 0x4029402f8002 0xc6004883a8003) (w 0xf2a019c0090f4d 0x4840a940358012 0xa419680070292 0x34011802b01d6)) (q (w 0x3c0128176806f 0xcc012c023003a 0x40c2e480b10026 0x7400280030016) (w 0x1e9a001c01f0052 0x14004803712ea 0x197c0068029065a 0x862005c02d004a))) (q (q (w 0x9405d80810492 0x8c00e8005001e 0x643cc401383ea 0xcb407e81f50026) (w 0x8c01580eb0052 0x3ea009c005001a 0x200c41480210b96 0x54413800b1046)) (q (w 0x4e0028013105a 0x5241b881f515ed 0x38413c802701fa 0x3ac014832d000a) (w 0x2c00680230056 0x65c04740198026 0x3ac014832d002a 0x6400580230056)))))))) (q (q (q (q (w 0x2f4401a40198026 0xa419680050006 0x64009800b001a 0x17e40a282e68007) (w 0x23b461c8cd71112 0xc2e682ad001a 0x1441380210c02 0x5c463c400b802a)) (q (w 0x3400380170002 0x1e62005c00b0cbe 0xc010800b04ba 0x3447a400b800a) (w 0x1fa009c003055a 0xc252818b03e2 0x6dc01783ba802b 0x14ac0f5878b0b76))) (q (q (w 0x1c12b820d143a 0xdcc1a78375065a 0xab42e880050012 0x60c26c8003001a) (w 0xd3c0008033002a 0x140b7818b06e6 0x12940f8865f001a 0x4c00182ad0016)) (q (w 0x104c00d80108003 0x129432f800f002e 0x2a5c6468372800f 0xcc03a84d914a6) (w 0x14009818b000e 0x12940f8800d0006 0xc2000c00b0002 0x140098021186e)))) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h56 h58 h59 h60 h64 h78 h91 h100 h114 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z980 91),(R u101 Z1898 101),(R u56 Z2811 56)⟩,⟨Z175,(R u85 Z1156 85),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),(R u91 Z1390 91),Z2330,Z3501⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1692 65) 101),Z2478,Z3908⟩⟩,⟨⟨⟨Z35,Z4102,Z35,Z35⟩,Z1027,(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨(R u78 Z288 78),(R u32 Z1193 32),(R Z2168 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1481 85),Z2366,Z3632⟩,⟨(R u32 (R u15 Z783 15) 32),Z1782,(R (R u114 Z2589 114) u122 122),Z3934⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨Z395,(R u121 (R u91 Z1265 91) 121),Z2221,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z565,Z1533,Z2388,Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1846 100),Z2642,Z3999⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1104 85),Z2046,Z3105⟩,⟨(R u65 Z446 65),Z1325,(R u37 Z2284 37),Z3378⟩,⟨Z614,(R u91 Z1597 91),Z2416,Z3825⟩,⟨(R u114 Z925 114),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,Z989,(R u37 Z1906 37),(R u56 Z2815 56)⟩,⟨Z179,(R u85 Z1166 85),Z2135,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u91 Z1422 91),Z2341,Z3517⟩,⟨(R u15 Z727 15),Z1712,Z2484,Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,Z1957,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u15 Z305 15),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u15 Z519 15),(R u85 Z1493 85),(R u78 Z2370 78),Z3641⟩,⟨(R u32 (R u15 Z787 15) 32),(R u100 Z1796 100),Z2594,Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨Z403,(R u121 (R u91 Z1277 91) 121),Z2253,Z3318⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u15 Z2392 15),Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1857 100),Z2647,Z4005⟩⟩,⟨⟨Z139,(R u85 Z1109 85),(R u100 Z2055 100),(R u57 Z3117 57)⟩,⟨Z455,(R Z1338 u122 122),(R Z2299 u173 173),Z3417⟩,⟨Z618,(R u32 Z1614 32),(R Z2432 u79 79),Z3868⟩,⟨Z930,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),Z2849⟩,⟨(R u100 Z183 100),(R u85 Z1170 85),(R (R Z2142 u58 58) u170 170),Z3204⟩,⟨(R u78 Z498 78),(R (R Z1446 u96 96) u124 124),(R Z2353 u14 14),Z3524⟩,⟨(R u15 Z734 15),(R u100 Z1751 100),Z2488,Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1048 21),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨Z336,(R u56 (R u32 Z1202 32) 56),(R (R Z2196 u59 59) u171 171),Z3257⟩,⟨(R u91 Z541 91),(R u32 Z1504 32),(R u78 Z2374 78),Z3647⟩,⟨(R u32 Z797 32),(R u100 Z1800 100),(R (R Z2615 u59 59) u179 179),Z3989⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u56 Z2019 56),(R u121 Z2944 121)⟩,⟨(R u1 Z408 1),Z1296,(R u100 Z2260 100),Z3323⟩,⟨Z592,(R u32 (R u15 Z1556 15) 32),Z2399,Z3756⟩,⟨Z897,(R u100 Z1863 100),(R u60 (R u56 Z2665 56) 60),Z4013⟩⟩,⟨⟨Z149,Z1129,(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨Z469,(R u91 Z1373 91),(R u101 Z2311 101),Z3449⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2444,Z3895⟩,⟨(R Z957 u27 27),(R u37 (R Z1888 u5 5) 37),(R u56 Z2768 56),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1020,(R u101 Z1932 101),(R Z2853 u120 120)⟩,⟨(R u100 Z187 100),Z1188,Z2161,(R Z3209 u122 122)⟩,⟨(R u78 Z502 78),(R u21 Z1458 21),(R u78 Z2359 78),Z3560⟩,⟨(R (R u15 Z748 15) u143 143),(R u114 Z1755 114),(R u114 Z2579 114),Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨Z371,Z1235,Z2217,Z3261⟩,⟨(R u91 Z548 91),(R u32 Z1515 32),Z2383,Z3663⟩,⟨Z821,Z1810,Z2627,Z3995⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1083 21),(R u56 Z2031 56),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2272 u124 124),Z3351⟩,⟨Z605,(R u32 (R u15 Z1563 15) 32),Z2409,Z3814⟩,⟨Z921,(R u100 Z1867 100),(R u114 (R u100 Z2689 100) 114),Z4017⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1140 21),(R u121 Z2093 121),Z3155⟩,⟨Z479,(R u91 Z1384 91),(R u101 Z2320 101),Z3495⟩,⟨(R u78 Z709 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2459 u64 64) u176 176),Z3901⟩,⟨(R u91 Z970 91),(R u101 Z1892 101),(R u114 Z2798 114),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4081,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,(R u101 Z1901 101),(R u56 Z2812 56)⟩,⟨(R u100 Z176 100),(R u85 Z1157 85),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z488,(R u91 Z1391 91),Z2332,Z3503⟩,⟨(R u78 Z722 78),(R u101 (R u65 Z1698 65) 101),Z2480,Z3909⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,(R u101 Z1938 101),(R u56 Z2869 56)⟩,⟨(R u78 Z291 78),Z1194,(R Z2169 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z513 15),(R u85 Z1482 85),Z2367,Z3635⟩,⟨(R u15 Z784 15),Z1785,(R (R u114 Z2591 114) u122 122),Z3935⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u85 Z1065 85),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨Z400,(R u121 Z1268 121),Z2222,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z566,(R u78 Z1536 78),(R u15 Z2389 15),Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1848 100),Z2644,Z4000⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1106 85),(R u100 Z2048 100),(R u57 Z3106 57)⟩,⟨(R u65 Z447 65),Z1328,(R u37 Z2285 37),Z3385⟩,⟨Z615,(R (R Z1603 u79 79) u96 96),Z2420,Z3854⟩,⟨(R u114 Z927 114),(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1907 37),Z2823⟩,⟨(R u100 Z180 100),(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3186⟩,⟨Z495,(R u91 Z1423 91),Z2343,Z3519⟩,⟨(R u15 Z728 15),(R (R Z1735 u36 36) u50 50),Z2485,Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1040,Z1958,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R Z323 u5 5),(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨Z521,Z1496,(R u78 Z2371 78),Z3642⟩,⟨(R u32 Z794 32),(R u100 Z1797 100),Z2606,Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨Z404,(R u121 Z1280 121),(R u100 Z2254 100),Z3319⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2394,Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1858 100),(R u60 (R u56 Z2652 56) 60),Z4006⟩⟩,⟨⟨Z141,(R u85 Z1111 85),(R Z2061 u120 120),(R u57 Z3118 57)⟩,⟨Z459,(R Z1339 u122 122),(R u101 Z2304 101),Z3445⟩,⟨(R (R Z643 u5 5) u14 14),(R u32 Z1620 32),Z2435,Z3870⟩,⟨Z936,(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1912 37),Z2850⟩,⟨Z184,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨Z499,(R u21 Z1449 21),(R Z2354 u14 14),Z3525⟩,⟨(R u15 Z743 15),(R u114 (R u100 Z1752 100) 114),(R Z2511 u50 50),Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u37 Z1962 37),(R u57 Z2924 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1214,Z2198,Z3258⟩,⟨Z542,Z1507,(R u78 Z2375 78),Z3649⟩,⟨(R u78 Z814 78),(R u100 Z1801 100),(R (R Z2616 u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),Z2020,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z414 1),Z1305,Z2262,Z3325⟩,⟨Z595,(R u32 Z1557 32),(R u15 Z2400 15),Z3765⟩,⟨(R Z906 u50 50),(R u100 Z1864 100),(R u114 (R u100 Z2676 100) 114),Z4014⟩⟩,⟨⟨Z155,(R u21 Z1130 21),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨Z473,(R u91 Z1375 91),(R u101 Z2313 101),Z3488⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2450,Z3898⟩,⟨(R Z962 u27 27),(R u101 Z1889 101),(R Z2778 u50 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u101 Z1933 101),(R Z2855 u120 120)⟩,⟨(R (R Z272 u5 5) u14 14),(R u56 Z1189 56),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨(R u78 Z503 78),(R u21 Z1462 21),Z2361,Z3602⟩,⟨(R (R u15 Z749 15) u143 143),(R u114 Z1757 114),(R u114 Z2580 114),Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R Z374 u136 136),(R u57 Z1242 57),Z2218,Z3262⟩,⟨(R u91 Z554 91),Z1518,Z2385,Z3665⟩,⟨Z830,Z1811,Z2630,Z3996⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1085 21),(R Z2033 u36 36),(R u121 Z3039 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3352⟩,⟨Z608,(R u15 Z1569 15),Z2411,Z3816⟩,⟨(R u114 Z922 114),(R u100 Z1868 100),Z2700,Z4020⟩⟩,⟨⟨Z172,(R u21 Z1141 21),(R u121 Z2096 121),Z3158⟩,⟨(R Z480 u14 14),(R u91 Z1387 91),(R u101 Z2322 101),Z3496⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u91 Z971 91),(R u101 Z1894 101),Z2799,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z982 91),(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56)⟩,⟨(R u100 Z177 100),(R u85 Z1158 85),Z2112,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z489,(R u91 Z1392 91),Z2335,Z3505⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1703 65) 101),Z2482,Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1037,(R u101 Z1939 101),(R u56 Z2872 56)⟩,⟨(R u78 Z293 78),(R u56 Z1195 56),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z516,(R u85 Z1488 85),(R u78 Z2368 78),Z3637⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1787 u36 36),(R (R u114 Z2592 114) u122 122),Z3938⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4140,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨Z401,(R u121 Z1271 121),Z2250,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z567,(R u78 Z1543 78),Z2390,Z3690⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1853 100),Z2645,Z4003⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1107 85),(R u100 Z2050 100),(R u57 Z3111 57)⟩,⟨(R u65 Z449 65),(R Z1336 u122 122),(R u37 Z2287 37),Z3388⟩,⟨Z616,(R u32 Z1608 32),Z2425,Z3865⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),Z2824⟩,⟨Z181,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3198⟩,⟨(R u78 Z496 78),(R u91 Z1428 91),Z2346,Z3521⟩,⟨(R u15 Z730 15),(R u100 Z1749 100),Z2486,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u37 Z1959 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z332,(R u56 (R u32 Z1200 32) 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u15 Z525 15),Z1500,Z2372,Z3644⟩,⟨Z795,(R u100 Z1798 100),Z2610,Z3983⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,(R u121 Z2942 121)⟩,⟨Z405,Z1288,Z2256,Z3321⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R u15 Z2395 15),Z3747⟩,⟨Z883,(R u100 Z1859 100),(R u56 Z2654 56),Z4007⟩⟩,⟨⟨Z146,(R u85 Z1112 85),Z2064,Z3129⟩,⟨Z462,(R Z1340 u122 122),(R u101 Z2307 101),Z3446⟩,⟨(R u78 Z650 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2437,Z3871⟩,⟨Z943,(R u37 Z1882 37),Z2753,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u37 Z1913 37),Z2851⟩,⟨(R u100 Z185 100),Z1182,Z2152,(R Z3206 u122 122)⟩,⟨Z500,(R u21 Z1452 21),Z2356,Z3557⟩,⟨(R (R u15 Z745 15) u143 143),(R u100 Z1753 100),(R u121 (R u114 Z2516 114) 121),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1220,Z2200,Z3259⟩,⟨(R u91 Z546 91),(R u32 Z1511 32),Z2376,Z3651⟩,⟨(R u78 Z816 78),Z1808,(R (R Z2618 u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4161,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u56 Z2025 56),(R u121 Z3036 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2264 100),Z3327⟩,⟨Z598,(R u32 (R u15 Z1561 15) 32),(R u15 Z2401 15),Z3773⟩,⟨(R Z908 u50 50),(R u100 Z1865 100),(R u114 Z2677 114),Z4015⟩⟩,⟨⟨Z158,(R u21 Z1131 21),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨Z474,(R u91 Z1379 91),(R u101 Z2316 101),Z3491⟩,⟨(R u78 Z700 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨(R u91 Z967 91),(R u101 Z1890 101),(R u114 Z2796 114),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u101 Z1934 101),(R Z2856 u120 120)⟩,⟨(R u78 Z284 78),(R u32 Z1190 32),(R Z2166 u122 122),Z3211⟩,⟨(R u78 Z504 78),(R Z1470 u157 157),(R u78 Z2362 78),Z3604⟩,⟨Z777,(R u114 Z1758 114),(R u114 Z2586 114),Z3931⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z377 u136 136),(R u57 Z1245 57),Z2219,Z3263⟩,⟨(R u91 Z558 91),(R Z1525 u14 14),(R u15 Z2386 15),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,Z2639,Z3997⟩⟩,⟨⟨(R u65 Z125 65),(R Z1102 u150 150),(R u100 Z2042 100),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u65 Z441 65),Z1319,(R u37 Z2278 37),Z3353⟩,⟨Z612,(R u15 Z1573 15),Z2413,Z3817⟩,⟨Z923,(R u100 Z1869 100),(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩,⟨⟨Z173,(R u21 Z1142 21),(R u121 Z2100 121),Z3168⟩,⟨(R Z481 u14 14),(R u91 Z1388 91),Z2325,Z3498⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨Z972,(R u101 Z1895 101),(R Z2803 u120 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,Z985,Z1905,(R u56 Z2814 56)⟩,⟨Z178,(R u85 Z1159 85),Z2117,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z491 78),(R u91 Z1393 91),Z2340,Z3506⟩,⟨(R u15 Z725 15),(R u101 (R u65 Z1704 65) 101),Z2483,Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1941 101),(R u56 Z2875 56)⟩,⟨(R Z296 u69 69),(R u32 Z1196 32),Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z517 15),(R u85 Z1490 85),Z2369,Z3639⟩,⟨(R u15 Z786 15),(R Z1788 u36 36),(R (R u114 Z2593 114) u122 122),Z3939⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨Z402,(R u121 (R u91 Z1274 91) 121),(R u100 Z2251 100),Z3317⟩,⟨Z576,Z1544,(R u15 Z2391 15),Z3691⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),Z2646,Z4004⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1108 85),Z2052,(R u57 Z3112 57)⟩,⟨(R u65 Z450 65),(R Z1337 u122 122),(R u37 Z2290 37),Z3412⟩,⟨Z617,(R u32 Z1609 32),(R Z2430 u79 79),Z3866⟩,⟨(R u114 Z929 114),(R u37 Z1876 37),(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),Z2832⟩,⟨(R u100 Z182 100),(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3199⟩,⟨(R u78 Z497 78),Z1434,(R Z2351 u14 14),Z3522⟩,⟨(R u15 Z731 15),(R u114 (R u100 Z1750 100) 114),Z2487,Z3921⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z333,(R u56 Z1201 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3252⟩,⟨(R u15 Z530 15),(R u32 Z1501 32),(R u78 Z2373 78),Z3645⟩,⟨(R u32 Z796 32),(R u100 Z1799 100),Z2613,Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2011,(R u121 Z2943 121)⟩,⟨Z406,Z1294,(R u100 Z2258 100),Z3322⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R u15 Z2398 15),Z3749⟩,⟨Z894,(R u100 Z1861 100),(R u60 Z2656 60),Z4008⟩⟩,⟨⟨Z147,Z1128,(R u57 Z2067 57),(R u121 Z3132 121)⟩,⟨Z463,(R u91 Z1372 91),(R u101 Z2310 101),Z3447⟩,⟨(R u78 Z651 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2439,Z3872⟩,⟨Z946,(R u37 Z1885 37),(R u56 Z2767 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R u37 Z1914 37),Z2852⟩,⟨(R u100 Z186 100),(R u32 Z1187 32),Z2156,(R Z3207 u122 122)⟩,⟨Z501,(R u21 Z1455 21),Z2358,Z3559⟩,⟨(R (R u15 Z746 15) u143 143),(R u114 (R u100 Z1754 100) 114),(R u114 Z2574 114),Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z363,(R (R Z1230 u96 96) u120 120),Z2203,Z3260⟩,⟨Z547,(R u32 Z1513 32),Z2382,Z3661⟩,⟨(R u78 Z818 78),Z1809,(R (R Z2619 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u56 Z2027 56),(R u121 Z3037 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2267 100),Z3328⟩,⟨Z600,(R u32 Z1562 32),(R u15 Z2402 15),Z3810⟩,⟨Z920,(R u100 Z1866 100),(R u100 Z2683 100),Z4016⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1133 21),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨Z475,(R u91 Z1381 91),(R u101 Z2317 101),Z3493⟩,⟨(R u78 Z708 78),Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨Z969,(R u101 Z1891 101),(R u114 Z2797 114),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u101 Z1936 101),(R u56 Z2862 56)⟩,⟨(R u78 Z287 78),(R u56 (R u32 Z1191 32) 56),(R Z2167 u122 122),Z3231⟩,⟨Z505,(R u85 Z1475 85),(R u78 Z2365 78),Z3613⟩,⟨(R u15 Z782 15),Z1765,(R (R u114 Z2588 114) u122 122),Z3933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨(R Z378 u136 136),(R Z1256 u27 27),Z2220,Z3293⟩,⟨(R Z560 u79 79),(R u78 Z1532 78),Z2387,Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1845 100),Z2641,Z3998⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),(R u100 Z2044 100),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z443 65),Z1322,(R u37 Z2281 37),Z3359⟩,⟨Z613,(R u91 Z1592 91),Z2414,Z3823⟩,⟨(R u114 Z924 114),(R u100 Z1870 100),(R u37 (R u21 Z2716 21) 37),Z4023⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1144 21),(R u121 Z2102 121),Z3178⟩,⟨(R Z484 u14 14),(R u91 Z1389 91),Z2329,Z3500⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1678 1) 37),Z2464,Z3907⟩,⟨(R u91 Z979 91),(R u101 Z1896 101),Z2806,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
