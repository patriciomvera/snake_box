import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2737339 : Store4 := (node (node (node (node (node (lf 57349) (lf 7583703085) (lf 15906717868) (lf 704579)) (node (lf 7674638256168252833928) (lf 1548349) (lf 140754603065566) (lf 7674638256168252833928)) (node (lf 15100813465) (lf 1925327) (lf 3162443) (lf 15100813465)) (node (lf 128104984289447) (lf 15101321423) (lf 10201464856) (lf 128104984289447))) (node (node (lf 4765048839) (lf 1482805) (lf 1076488969238724782) (lf 16912449622)) (node (lf 47832446984211) (lf 1135011022429913260) (lf 3227907) (lf 47832446984211)) (node (lf 29139809902597) (lf 14027448463) (lf 3211615) (lf 29139809902597)) (node (lf 1433763) (lf 140752589668512) (lf 1335396) (lf 1433763))) (node (node (lf 9739988966106397196292) (lf 30239925518358) (lf 17181909224) (lf 17046683748)) (node (lf 17593863946248) (lf 1144019321196298414) (lf 3277077) (lf 17593863946248)) (node (lf 56628540153895) (lf 12396716465226540220432) (lf 3277179) (lf 56628540153895)) (node (lf 11611185293) (lf 60480052543526) (lf 123156577386536) (lf 11611185293))) (node (node (lf 9731956871) (lf 136901614182553) (lf 68727664902204) (lf 16912449648)) (node (lf 14966546575) (lf 12027736546106338197510) (lf 3244331) (lf 14966546575)) (node (lf 127005875298439) (lf 68725987057741) (lf 9664593936) (lf 127005875298439)) (node (lf 11879702671) (lf 909419) (lf 15772057652) (lf 11879702671)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 62129856897071) (lf 1925187)) (node (lf 3422740499) (lf 4094074925) (lf 140203706269886) (lf 3422740499)) (node (lf 15100813457) (lf 7315628109) (lf 3293515) (lf 15100813457)) (node (lf 128105521225897) (lf 1843297) (lf 11274616867) (lf 128105521225897))) (node (node (lf 13355786375) (lf 32988906012692) (lf 62129856716849) (lf 15033262176)) (node (lf 10268893319) (lf 4228309039) (lf 3318163) (lf 10268893319)) (node (lf 55528894341157) (lf 16040845519) (lf 3342691) (lf 55528894341157)) (node (lf 1053944579064430754) (lf 6913040483) (lf 1925283) (lf 1053944579064430754))) (node (node (lf 9731907719) (lf 104465954168982) (lf 140754200363192) (lf 136354877866086)) (node (lf 101165808427158) (lf 4094042145) (lf 3293463) (lf 101165808427158)) (node (lf 88858040197222780681601030) (lf 15101206673) (lf 9663963152) (lf 88858040197222780681601030)) (node (lf 1433647) (lf 130857454854342) (lf 15771959336) (lf 1433647))) (node (node (lf 927837190414786694) (lf 1116994424628641944) (lf 140754468831420) (lf 139654889193596)) (node (lf 999903581619568790) (lf 127007486173319) (lf 3211569) (lf 999903581619568790)) (node (lf 1384489) (lf 1567320846489067596) (lf 10200834072) (lf 1384489)) (node (lf 16040452263) (lf 1958123) (lf 139650057355316) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 97318457409704) (lf 69826438291503) (lf 17046683715)) (node (lf 1243006692703223812) (lf 11658900734477227950124) (lf 141304224751841) (lf 1243006692703223812)) (node (lf 319523) (lf 7449747535) (lf 3244369) (lf 319523)) (node (lf 8560118009301034123400) (lf 53332555735073) (lf 12214255651) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 12617973941) (lf 62129789599792) (lf 138553498501216)) (node (lf 100065759912070) (lf 11732696719070832541742) (lf 3211529) (lf 100065759912070)) (node (lf 99517413531813) (lf 62128917192783) (lf 3211631) (lf 99517413531813)) (node (lf 7315267629) (lf 59380406698020) (lf 16912449571) (lf 7315267629))) (node (node (lf 92919001391241) (lf 101717107974297) (lf 8523833435) (lf 1925232)) (node (lf 155037179535378) (lf 4161142816) (lf 3309861) (lf 155037179535378)) (node (lf 96218610196615) (lf 5839044630) (lf 100065222246416) (lf 96218610196615)) (node (lf 4228243495) (lf 130857387475110) (lf 139649252048936) (lf 4228243495))) (node (node (lf 2951695242168969052168) (lf 4094124059) (lf 2089087) (lf 2951695242168969052168)) (node (lf 2214797329) (lf 15637995657) (lf 3211583) (lf 2214797329)) (node (lf 26940786647049) (lf 53332690001999) (lf 100065759117336) (lf 26940786647049)) (node (lf 1450033) (lf 62129722662957) (lf 12214632502) (lf 1450033)))) (node (node (node (lf 4764803079) (lf 3557187603) (lf 140203773452463) (lf 876630)) (node (lf 47830433718291) (lf 12685058221) (lf 141304157634784) (lf 47830433718291)) (node (lf 1368227) (lf 6375989263) (lf 3178845) (lf 1368227)) (node (lf 876603) (lf 53332488618016) (lf 1335382) (lf 876603))) (node (node (lf 22541666164743) (lf 1499191) (lf 811059) (lf 1925220)) (node (lf 18143619768329) (lf 12819292335) (lf 3326217) (lf 18143619768329)) (node (lf 1368103) (lf 53331750395921) (lf 3342703) (lf 1368103)) (node (lf 11879686309) (lf 61029808365639) (lf 98967321215016) (lf 11879686309))) (node (node (lf 1207006484530044932) (lf 136901614297241) (lf 68727732019293) (lf 16913358972)) (node (lf 103364831690892) (lf 1630279) (lf 3227943) (lf 103364831690892)) (node (lf 127004935774343) (lf 8255168603) (lf 9664495632) (lf 127004935774343)) (node (lf 7449600047) (lf 16712016041) (lf 123157382692916) (lf 7449600047))) (node (node (lf 6493974569610265067656) (lf 4501284810151336230938) (lf 69827176546398) (lf 6493974569610265067656)) (node (lf 1319065) (lf 745549) (lf 3211591) (lf 1319065)) (node (lf 26391030824968) (lf 69825364418639) (lf 10201366552) (lf 26391030824968)) (node (lf 7583703087) (lf 68726792429613) (lf 12214730806) (lf 7583703087))))) (node (node (node (node (lf 155653) (lf 3288670225) (lf 1957999) (lf 15033172035)) (node (lf 1543675923) (lf 4094124085) (lf 140754603065534) (lf 1543675923)) (node (lf 15100813457) (lf 1917134) (lf 3195211) (lf 15100813457)) (node (lf 101716705222821) (lf 17114603743) (lf 136349643374616) (lf 101716705222821))) (node (node (lf 9597689991) (lf 33538661834789) (lf 1144045712696787118) (lf 17046683734)) (node (lf 47832446984199) (lf 1564735) (lf 3252619) (lf 47832446984199)) (node (lf 55528894308389) (lf 14966972615) (lf 3244383) (lf 55528894308389)) (node (lf 1925295) (lf 1153045214564843680) (lf 15436374118) (lf 1925295))) (node (node (lf 9740061023700435124228) (lf 34088551759894) (lf 140754200363192) (lf 15435915366)) (node (lf 17593863929864) (lf 4228358193) (lf 3293461) (lf 17593863929864)) (node (lf 56627600613383) (lf 15101206735) (lf 3309947) (lf 56627600613383)) (node (lf 15906218149) (lf 56631426072614) (lf 11275108392) (lf 15906218149))) (node (node (lf 11745239183) (lf 833265998702641304) (lf 68727664771132) (lf 17046683760)) (node (lf 14966841499) (lf 15503843527) (lf 3260715) (lf 14966841499)) (node (lf 6715398561535624495238) (lf 1567305453124927564) (lf 136349106503696) (lf 6715398561535624495238)) (node (lf 16040468655) (lf 876643) (lf 12080513076) (lf 16040468655)))) (node (node (node (lf 1327238) (lf 91882494582086001678942224) (lf 69826572574799) (lf 917571)) (node (lf 225194276496244755) (lf 8389107765) (lf 141304359002361) (lf 225194276496244755)) (node (lf 123705863905425) (lf 1695823) (lf 3342667) (lf 123705863905425)) (node (lf 8560118009301034123428) (lf 53332690051153) (lf 11275624488) (lf 8560118009301034123428))) (node (node (lf 11208351879) (lf 29140413874196) (lf 62129722499121) (lf 15772418144)) (node (lf 12282175639) (lf 8523341879) (lf 3326211) (lf 12282175639)) (node (lf 55528894275589) (lf 16040714383) (lf 3178861) (lf 55528894275589)) (node (lf 1417261) (lf 106993846205060452603936802) (lf 917539) (lf 1417261))) (node (node (lf 92919001325703) (lf 101167352037526) (lf 8523849851) (lf 138553901154406)) (node (lf 101165338640520) (lf 4161241136) (lf 3244315) (lf 101165338640520)) (node (lf 88859811084653856798556166) (lf 52232641372183) (lf 10939924496) (lf 88859811084653856798556166)) (node (lf 3288719399) (lf 130857454854310) (lf 11275206696) (lf 3288719399))) (node (node (lf 1187857) (lf 1116994424494424216) (lf 17181941948) (lf 1187857)) (node (lf 999903581619568782) (lf 1712327) (lf 3227955) (lf 999903581619568782)) (node (lf 26940786663461) (lf 1826911) (lf 10939990040) (lf 26940786663461)) (node (lf 16040583343) (lf 1941613) (lf 12214362166) (lf 16040583343)))) (node (node (node (lf 1105927) (lf 97318457409680) (lf 110620845065368920025317422) (lf 15033172054)) (node (lf 1243022085866012676) (lf 12685107381) (lf 141304291885304) (lf 1243022085866012676)) (node (lf 417827) (lf 6375989319) (lf 3260753) (lf 417827)) (node (lf 8560118009301034107016) (lf 53332622934096) (lf 12215148598) (lf 8560118009301034107016))) (node (node (lf 7305658333200028598407) (lf 12349513892) (lf 62129655382064) (lf 139653010145376)) (node (lf 1253401) (lf 12819325111) (lf 3227913) (lf 1253401)) (node (lf 94569275629730) (lf 53331750412305) (lf 3244399) (lf 94569275629730)) (node (lf 4094009381) (lf 6778798116) (lf 16912769148) (lf 4094009381))) (node (node (lf 10268844169) (lf 136901614297269) (lf 8523833403) (lf 16643981419)) (node (lf 1532059) (lf 4026925088) (lf 3326245) (lf 1532059)) (node (lf 127005338443943) (lf 51682885550102) (lf 9664225296) (lf 127005338443943)) (node (lf 3154436111) (lf 16712016103) (lf 100067638165556) (lf 3154436111))) (node (node (lf 97316510998665) (lf 8254890043) (lf 69827243663423) (lf 97316510998665)) (node (lf 53328528744465) (lf 127557309087880) (lf 3277119) (lf 53328528744465)) (node (lf 26391030841380) (lf 69825498701911) (lf 10201096216) (lf 26391030841380)) (node (lf 3288719401) (lf 68727060930637) (lf 126456051843126) (lf 3288719401)))) (node (node (node (lf 1543626759) (lf 3959873587) (lf 131407143362735) (lf 1925206)) (node (lf 30238247673863) (lf 139100905971885) (lf 3162371) (lf 30238247673863)) (node (lf 1351717) (lf 14027448519) (lf 3277149) (lf 1351717)) (node (lf 10994736881380318609442) (lf 141302345375905) (lf 15033172003) (lf 10994736881380318609442))) (node (node (lf 13745036271621) (lf 34638307581975) (lf 8188084274) (lf 917604)) (node (lf 18143619751945) (lf 140200551833775) (lf 3293453) (lf 18143619751945)) (node (lf 30239724216359) (lf 62127843418129) (lf 3252619) (lf 30239724216359)) (node (lf 12685025453) (lf 56631493189671) (lf 100066832859176) (lf 12685025453))) (node (node (lf 11611021453) (lf 101716973658265) (lf 68727732019261) (lf 17046683755)) (node (lf 12617777292) (lf 56630687948871) (lf 3309863) (lf 12617777292)) (node (lf 100617059360903) (lf 6376087579) (lf 126453501706256) (lf 100617059360903)) (node (lf 4058562945784431820814) (lf 136355080093864) (lf 12080414772) (lf 4058562945784431820814))) (node (node (lf 7674566190327676371080) (lf 12819341499) (lf 69827176546366) (lf 7674566190327676371080)) (node (lf 1319057) (lf 745551) (lf 3227975) (lf 1319057)) (node (lf 97318121824421) (lf 12913153249393756520526) (lf 126454038577176) (lf 97318121824421)) (node (lf 3288703017) (lf 110016382146554406048989228) (lf 136351656640566) (lf 3288703017))))) (node (node (node (node (lf 155655) (lf 7583703081) (lf 69826572574823) (lf 819267)) (node (lf 3422724115) (lf 8389107771) (lf 140754602934462) (lf 3422724115)) (node (lf 10805780625) (lf 6241787981) (lf 3244363) (lf 10805780625)) (node (lf 128104984289445) (lf 17114587343) (lf 138548666662936) (lf 128104984289445))) (node (node (lf 10134560903) (lf 33538661720085) (lf 62129856946257) (lf 15033204832)) (node (lf 10256632912558071889926) (lf 4228341815) (lf 3260675) (lf 10256632912558071889926)) (node (lf 55528088969221) (lf 16040714439) (lf 3277151) (lf 55528088969221)) (node (lf 1532067) (lf 1153045214564843680) (lf 1925155) (lf 1532067))) (node (node (lf 84122371432583) (lf 855785096552431766) (lf 17181909176) (lf 15772467302)) (node (lf 828750302635278472) (lf 4228358177) (lf 3211543) (lf 828750302635278472)) (node (lf 56628540203047) (lf 14027448465) (lf 3342715) (lf 56628540203047)) (node (lf 15906349229) (lf 60480052314150) (lf 126455112319016) (lf 15906349229))) (node (node (lf 13892722831) (lf 1116994424628740264) (lf 68726725247036) (lf 138555109113976)) (node (lf 855771900466610318) (lf 13893165191) (lf 3309867) (lf 855771900466610318)) (node (lf 8486285992611741450374) (lf 1567320846489067610) (lf 138548129792016) (lf 8486285992611741450374)) (node (lf 12819226791) (lf 1007723) (lf 136351522422836) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 97318524493969) (lf 69826572574767) (lf 16643981379)) (node (lf 29138736029715) (lf 8389107757) (lf 141304359002337) (lf 29138736029715)) (node (lf 1335331) (lf 5436465223) (lf 3178833) (lf 1335331)) (node (lf 8560081976655523119240) (lf 53332690051105) (lf 12080021539) (lf 8560081976655523119240))) (node (node (lf 11208417415) (lf 32988905898004) (lf 62129789829200) (lf 15033303136)) (node (lf 100615582834823) (lf 8523341871) (lf 3350935) (lf 100615582834823)) (node (lf 88255274378863047984037892) (lf 8781650092566125265038) (lf 3309933) (lf 88255274378863047984037892)) (node (lf 3288703013) (lf 59930162520101) (lf 1335408) (lf 3288703013))) (node (node (lf 10268778631) (lf 104465886920854) (lf 8389615707) (lf 139653412798566)) (node (lf 828750302635278472) (lf 4161241120) (lf 3178789) (lf 828750302635278472)) (node (lf 88859811120685952352403462) (lf 6308945990) (lf 92368640737296) (lf 88859811120685952352403462)) (node (lf 4228259887) (lf 1071984270166769830) (lf 136350717116456) (lf 4228259887))) (node (node (lf 44532435656713) (lf 4228358203) (lf 16980476092) (lf 44532435656713)) (node (lf 999903581619536014) (lf 1908935) (lf 3178813) (lf 999903581619536014)) (node (lf 22542605918217) (lf 53332690034775) (lf 92369177608216) (lf 22542605918217)) (node (lf 16040452239) (lf 68727060930661) (lf 12214517814) (lf 16040452239)))) (node (node (node (lf 1543577607) (lf 3691421747) (lf 110621361574202983892762670) (lf 819286)) (node (lf 1237015) (lf 139100906021045) (lf 141304291885280) (lf 1237015)) (node (lf 811043) (lf 7449731143) (lf 3293521) (lf 811043)) (node (lf 385069) (lf 53332622934048) (lf 1335363) (lf 385069))) (node (node (lf 1122313) (lf 12617949348) (lf 1007715) (lf 15435874404)) (node (lf 18143619768341) (lf 140200551866551) (lf 3260681) (lf 18143619768341)) (node (lf 98967322140834) (lf 62127843434513) (lf 3285391) (lf 98967322140834)) (node (lf 7315234853) (lf 7248584740) (lf 17046683683) (lf 7315234853))) (node (node (lf 11342585993) (lf 101717107875993) (lf 114248139091603012690067514) (lf 16644923512)) (node (lf 12684845197) (lf 581699) (lf 3162407) (lf 12684845197)) (node (lf 100616656707719) (lf 6376104027) (lf 9664380944) (lf 100616656707719)) (node (lf 7449468967) (lf 136904835915945) (lf 12080144436) (lf 7449468967))) (node (node (lf 114908697043081) (lf 4228341811) (lf 69827243532351) (lf 114908697043081)) (node (lf 6509830169) (lf 647245) (lf 3350935) (lf 6509830169)) (node (lf 22542538801160) (lf 69825498701903) (lf 10201251864) (lf 22542538801160)) (node (lf 62125695688745) (lf 68727060930605) (lf 12214689846) (lf 62125695688745)))) (node (node (node (lf 2617434119) (lf 3691405331) (lf 140203773255855) (lf 917590)) (node (lf 47830433718279) (lf 16980091061) (lf 3187075) (lf 47830433718279)) (node (lf 29140078370853) (lf 14966989007) (lf 3293533) (lf 29140078370853)) (node (lf 1417379) (lf 140752589668560) (lf 15033720928) (lf 1417379))) (node (node (lf 22541666164741) (lf 34088551858214) (lf 2039929) (lf 16643981412)) (node (lf 17593863946260) (lf 17114325175) (lf 3211535) (lf 17593863946260)) (node (lf 56628003282983) (lf 62128917192721) (lf 3187075) (lf 56628003282983)) (node (lf 15906250925) (lf 61029808136231) (lf 11274838056) (lf 15906250925))) (node (node (lf 11543904397) (lf 136901614280873) (lf 68727731888189) (lf 17047576702)) (node (lf 12819062935) (lf 56630687883271) (lf 3326247) (lf 12819062935)) (node (lf 127005875364007) (lf 549490837760466970) (lf 9664552976) (lf 127005875364007)) (node (lf 11879702695) (lf 1925227) (lf 126455917625396) (lf 11879702695))) (node (node (lf 7674638256168252850316) (lf 12819325083) (lf 69827176415294) (lf 7674638256168252850316)) (node (lf 1843361) (lf 745539) (lf 3293511) (lf 1843361)) (node (lf 101716705222823) (lf 12913288357932669026382) (lf 10201423896) (lf 101716705222823)) (node (lf 62125695672361) (lf 110016824881924623630434348) (lf 138550679928886) (lf 62125695672361))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695639569) (lf 62129856897103) (lf 15435874371)) (node (lf 1812127763) (lf 68723570860085) (lf 1153061708313116862) (lf 1812127763)) (node (lf 15100813465) (lf 7315529805) (lf 3260747) (lf 15100813465)) (node (lf 128105521160357) (lf 139653010940110) (lf 139648178307096) (lf 128105521160357))) (node (node (lf 11208302727) (lf 32988906012708) (lf 62129856946225) (lf 126458870415456)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 3293443) (lf 10256777044238822162438)) (node (lf 29140078338053) (lf 13893165199) (lf 3318163) (lf 29140078338053)) (node (lf 1925307) (lf 140752589553824) (lf 1335403) (lf 1925307))) (node (node (lf 92918464454791) (lf 104465954168998) (lf 16712007864) (lf 15435956326)) (node (lf 87971199107208) (lf 4228259873) (lf 3277079) (lf 87971199107208)) (node (lf 56628540137479) (lf 123709085573265) (lf 83572547584016) (lf 56628540137479)) (node (lf 15906218125) (lf 128108608413863) (lf 11275165736) (lf 15906218125))) (node (node (lf 11745222791) (lf 1116994424628740248) (lf 17181941996) (lf 139654620758136)) (node (lf 999887088542466190) (lf 15503777927) (lf 3326251) (lf 999887088542466190)) (node (lf 8486322024707295297670) (lf 1567320846287716428) (lf 139647641436176) (lf 8486322024707295297670)) (node (lf 11745419407) (lf 1941739) (lf 138550545711156) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 69826438291535) (lf 16912449603)) (node (lf 29138736029701) (lf 68723570810925) (lf 141304358969569) (lf 29138736029701)) (node (lf 303139) (lf 6376005711) (lf 3211601) (lf 303139)) (node (lf 8560118005452542083208) (lf 53332689952801) (lf 12080930868) (lf 8560118005452542083208))) (node (node (lf 13355901063) (lf 103366442524836) (lf 62129789829168) (lf 136354475212896)) (node (lf 12282159239) (lf 69823216672815) (lf 3178761) (lf 12282159239)) (node (lf 88255274414894044026257412) (lf 1712209) (lf 3342701) (lf 88255274414894044026257412)) (node (lf 4094042157) (lf 7248584802) (lf 16644333688) (lf 4094042157))) (node (node (lf 11342520455) (lf 101717107974313) (lf 8389615675) (lf 917611)) (node (lf 101165808427144) (lf 34088887386144) (lf 3227941) (lf 101165808427144)) (node (lf 100617059377319) (lf 6308945942) (lf 98965710602256) (lf 100617059377319)) (node (lf 7449485359) (lf 127558852591782) (lf 138549740404776) (lf 7449485359))) (node (node (lf 1771031555610981269512) (lf 4094124083) (lf 140754468831420) (lf 1771031555610981269512)) (node (lf 1318945) (lf 1630345) (lf 3277117) (lf 1318945)) (node (lf 26940786663433) (lf 69825498701915) (lf 98966247473176) (lf 26940786663433)) (node (lf 8781505959783715618958) (lf 62129722662989) (lf 123157516910646) (lf 8781505959783715618958)))) (node (node (node (lf 2617319431) (lf 3959857203) (lf 140203773452495) (lf 15435874390)) (node (lf 30238247673875) (lf 16980091067) (lf 141304291852512) (lf 30238247673875)) (node (lf 1351843) (lf 7449862223) (lf 3342673) (lf 1351843)) (node (lf 483373) (lf 53332622835744) (lf 704547) (lf 483373))) (node (node (lf 13745036271623) (lf 103366442524836) (lf 1007667) (lf 876644)) (node (lf 13745439023113) (lf 17114325179) (lf 3293449) (lf 13745439023113)) (node (lf 98967590576290) (lf 62128917192781) (lf 3309935) (lf 98967590576290)) (node (lf 7315365933) (lf 1892455) (lf 17046986878) (lf 7315365933))) (node (node (lf 11342651529) (lf 136901614297257) (lf 2072701) (lf 16912449643)) (node (lf 12617777306) (lf 811075) (lf 3211559) (lf 12617777306)) (node (lf 127005875314855) (lf 8255152219) (lf 123154966773776) (lf 127005875314855)) (node (lf 4228243471) (lf 15638257833) (lf 12080300084) (lf 4228243471))) (node (node (lf 114910844559501) (lf 8254906427) (lf 69826438225983) (lf 114910844559501)) (node (lf 6509830161) (lf 630851) (lf 3162439) (lf 6509830161)) (node (lf 26391030841352) (lf 69825364451415) (lf 123155503644696) (lf 26391030841352)) (node (lf 3288719377) (lf 68726792429645) (lf 15772074038) (lf 3288719377)))) (node (node (node (lf 4764917767) (lf 92484965266054652776169490) (lf 1144045712696983758) (lf 16643981398)) (node (lf 47832447000599) (lf 16980091053) (lf 3195139) (lf 47832447000599)) (node (lf 55528357437477) (lf 16040730831) (lf 3342685) (lf 55528357437477)) (node (lf 1925293) (lf 123709957996704) (lf 819235) (lf 1925293))) (node (node (lf 22541666230281) (lf 34088551858198) (lf 141303956185273) (lf 16912449636)) (node (lf 13745371906056) (lf 17114325167) (lf 3178773) (lf 13745371906056)) (node (lf 30239321546759) (lf 12396644407632502292496) (lf 3219847) (lf 30239321546759)) (node (lf 12684992677) (lf 60480052543558) (lf 11274993704) (lf 12684992677))) (node (node (lf 1216014783430647814) (lf 136901614280857) (lf 68727664902236) (lf 16643981424)) (node (lf 14966546583) (lf 12027664488512300269574) (lf 3195179) (lf 14966546583)) (node (lf 127005338427527) (lf 68725987057755) (lf 15771762704) (lf 127005338427527)) (node (lf 12819243183) (lf 893035) (lf 12080472116) (lf 12819243183))) (node (node (lf 7674638256168252850312) (lf 104466222637210) (lf 69826371108926) (lf 7674638256168252850312)) (node (lf 10805780625) (lf 12175328519692063703106) (lf 3342663) (lf 10805780625)) (node (lf 97318121824393) (lf 140202833862863) (lf 15771828248) (lf 97318121824393)) (node (lf 3288702993) (lf 110016824868412175078228012) (lf 139650191573046) (lf 3288702993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3222ac3e508a9 0x11b2335c2db06e2 0x112c23e466d8502 0x3b4017832c8cdf) (w 0x19c60ef81e30702 0x66c157813b0479 0x128c26684e1025a 0x1c24d84a1093a)) (q (w 0x19ce202847a899b 0xc0a33ac437047d 0x85411f46778702 0x19ee054800a8cf3) (w 0xefa33ec1010199 0x14fc281467f8752 0x96c12f85cc8d03 0x1a1624584408d07))) (q (q (w 0x922343c3d90891 0x9842f24689857a 0x6a2341c6830b72 0x1a2e08b81310c72) (w 0x11aa346c2ab08f9 0x74c11e468f891a 0x85411541d383ae 0x1a4e1f5846c8d23)) (q (w 0x17e0eb831900bd 0x13220ebc3d9088d 0x149c28443198952 0x12a60cd82ff09ca) (w 0x139a264c2a30491 0xeca273c19b095a 0xa7423546958872 0x1a6607c80c68d2f)))) (q (q (q (w 0x1a6e2dc82550ba5 0x1a6c12d82510b75 0x1a762d7800a8d37 0x91234fc29d0461) (w 0xad40d446a1829e 0x1a8e2458442856b 0x1a9608b8119031d 0x11f2353c3eb08dd)) (q (w 0x13940cd46a988a2 0x1aae202847e89cb 0x1ab61eb81590321 0x2a357c5990cf5) (w 0x48c11646b1815a 0x1ad61f684648d67 0x31a35bc2150451 0x81416846b980a6))) (q (q (w 0x1af622584628d77 0x1afe2b782530ae1 0x1afc12c825f0ba5 0x1b0615582d08d7f) (w 0x89a361c2ab0479 0xc8c1c346c58246 0xb8c18146c781da 0x82407b82d28d93)) (q (w 0x1b362bf86c88d97 0x14c2367c3730699 0x1b4620982ff0d02 0x1a32369c11b02e5) (w 0xdcc361868d886e 0x1b5e10a823c8dab 0x1c270853b0941 0x1b6e14d81a88db3))))) (q (q (q (q (w 0x1b6a36ec12302e5 0xa2c2304295852a 0x1b7e1f684328db7 0x8f2370c215044d) (w 0x10d41d846e38586 0x1b9e10284328dcb 0xa5e14b829f0351 0xb02374c1230765)) (q (w 0x9f607680e704fa 0x6a2255c4ad0955 0x8cc11882b3037e 0xaac36b44ad8492) (w 0x17c41f685f88dd7 0x1bbe14582cc8ddb 0xa2c16946f181ea 0x90237ac0f50de7))) (q (q (w 0xfd423046f7842a 0x154e07d85528df3 0xe5a37dc2050de5 0x128400346fd867a) (w 0x34c07444a18946 0x128e01f80c081d3 0x2f237fc4e70a71 0x1b640cd4701812a)) (q (w 0x1386270819a8db3 0xeba381c4390479 0x141417f4705886a 0xa6414981a88a0b) (w 0x198c24586608527 0x1c1e10286dc8533 0xe5a384c1bf0461 0x94c117470b81ea)))) (q (q (q (w 0x1c3e12982488e1b 0x1a388c43708f9 0xd4224dc49d0936 0x26c060449d813e) (w 0x1c561e384408e27 0x76420982a70dfd 0x30a37fc47908fa 0x186c3644717811e)) (q (w 0x1c6e07d80da8e33 0x1c6616c86cf0e31 0x1c6438ec65d0d91 0x111a38cc7150916) (w 0x1c860b1871f84a6 0x1c8e1e3825d088d 0x1c84392c1a30d91 0xf1c01881190e46))) (q (q (w 0x1c8e15e84888e43 0x1bca393c61b0605 0x3b407d85510412 0xb32394c5f90bfa) (w 0x824169472b8546 0x1cac05887288e5b 0xc8c2fe828b01ea 0x17dc1818031064e)) (q (w 0x1c9a191c7190d9a 0xc8c17182d9093a 0x81416943238d9a 0x1c6432c86c8864f) (w 0x16fc1b985d08e33 0x175c24e85d28e53 0x178418143238646 0x1b3416c83228e5f)))))) (q (q (q (q (q (w 0x1c8439743238e42 0x814328472185c6 0x1b242e482d30e5f 0x1b3439080f50516) (w 0xf1c223832304ae 0x96422343238e32 0x1b3619183c70d93 0x111c130872502c5)) (q (w 0xc8c1e380310232 0x98422443238d9a 0x11261f6845e878f 0x1182366c0f901d9) (w 0xb4a38cc3f5051e 0x2541a847218406 0xbfc34085208e4b 0x1cc602b80ce8d03))) (q (q (w 0x97c223473384c2 0x1cde20684788e6b 0xc0a39cc3eb085d 0x1c74247873b8c56) (w 0x1c5617183230e2a 0x1c7612c80ab0491 0x8ac39ec4390761 0x1d06031807e8e7f)) (q (w 0x36a3a1c40508f1 0x10640d4474580b6 0x1d261c184848e8f 0x108a3a5c3a90781) (w 0x10442544325864a 0xf4c223474d881e 0x1d4601380cc8e9f 0x11e23a9c4050e95)))) (q (q (q (w 0x178433b47558896 0x1d5e1f684608cef 0x8c23acc2a30cdd 0x18c0f7475b8502) (w 0x1d7e0ae82468ebb 0xf3a13fc0d304fd 0x10143aa47618052 0x12ae25580068ec7)) (q (w 0x92a3b2c44b08bd 0x18c076476782c2 0x1dae030807e8ed3 0x91a15ac2bb0569) (w 0x7a615d848303d2 0x1db612481e50495 0xb3a384c7090465 0xa8c122476f840a))) (q (q (w 0x101421747718272 0x1dd620184888ee7 0x1dde10282030ac1 0xf0a3bcc2b50491) (w 0x1db4256477b8752 0x1df6032832c895b 0x19820f4c1e90529 0x91a3bfc565040e)) (q (w 0x45c1194781805a 0x1e1605580c88f07 0x10023c3c44b08f5 0x119a3c4c4670e12) (w 0x1e263c4878b87ce 0x4ca3c6c0ab0d11 0x107a0e0c1170382 0xfa4210441f87d2))))) (q (q (q (q (w 0x58e08c81628843 0x5920b3c11902cd 0xfa421141658232 0x10061f384008847) (w 0x4d2099c1170265 0x45c09b4135822e 0x1e36128878c826f 0xffa192c3e90649)) (q (w 0xf7c1fe43ff87be 0xfee1ef83fa87fb 0x5320a4c1110291 0x4440a5414d8222) (w 0x87e089821e8297 0xb8216fc2d505bd 0xf8420a42e185aa 0x104e1f08412882b))) (q (q (w 0x4b21d5c3e30755 0x43c097412d821e 0x1ab602786ac825f 0x75a3c7c2530461) (w 0xf843a6479184ae 0x7860f086708e9b 0x1a266c10f0999 0x127c00344a7894e)) (q (w 0x1e2528006893f 0x66a252c4df0335 0x13ac10f419b89c6 0x137e28082fe843f) (w 0xbfa271c50305fd 0x142417f44eb8a0e 0xbfe28582fe8a03 0x11521d5c5290755)))) (q (q (q (w 0x151422a45038a82 0x11562a184548a0f 0x13da26ac53d09a9 0x14f426f44f78a7a) (w 0x127e29f849e89bf 0x138a252c53f0949 0x14ec25944e38a7e 0x133e29d84ce8967)) (q (w 0x13ea26cc53b09b1 0x14ec10f44fb8a76 0x12d629a84b4843f 0x1a284c5350a25) (w 0x14d40cd40078a6a 0x13ae29a84ea8337 0x12ea25bc527096d 0x149c26144bb8a4e))) (q (q (w 0x13f629384fc8987 0x1472285c5270a29 0x149c25345138a4e 0x14062938500894f) (w 0x1372269c4f509a5 0x13d425c44dd89ea 0x13d62d483028973 0x2a28ac5a90015)) (q (w 0x169c005451d821a 0x14a62ca800a8a4f 0x2a1d5c1150755 0x168400545358b16) (w 0x14f62d9800a8a77 0x2a29fc5b70015 0x166400545418b5a 0x15162c9800a8a87))))))) (q (q (q (q (q (q (w 0x2a338c5a30015 0x167400547938ad6 0x1e5e2c7800a8f2b 0x8aa2a5c54b0015) (w 0x48c39f47998872 0x1e6e09183b48e7f 0x1e760918695044d 0x1e7e10c82170db1)) (q (w 0x1e8611682290242 0x1e8e11987090265 0xf3a32ac6550605 0x71423547a582ae) (w 0x1ea623384010f4f 0x1ab40c781b9026d 0x17720dcc15907ae 0xb42356c5e3080a))) (q (q (w 0x55400547ab8412 0x55c1e547ad8496 0x1ec601f81788f5f 0x3d437d47b3840e) (w 0x1d5c21b86c48f6b 0x1ee614082d28f6f 0xe623ddc1c101b5 0x70c20047bd866e)) (q (w 0x1f0609c81728f7f 0xf023e1c0970941 0x1f161d484050282 0xbfa354c36f0d51) (w 0xbfa3e3c331066e 0x114423c47c987de 0x70411a47cb8f8e 0xfbc21647cd81b6)))) (q (q (q (w 0x1f460a0874a8f9f 0x10ba3e9c6930865 0x5ca3eac3df07c2 0x10523ebc111021e) (w 0x14b41ff47d98a6e 0x87411f47db8a02 0x5e23efc0970fbb 0x66c27747e1806a)) (q (w 0x14641b344ef8522 0x1a4c21747e389be 0x1f3407d85548fcb 0x1f9e0b487d3067a) (w 0x1fa61d48405077d 0x8f23f3c29d0fcd 0x4fc12047eb886e 0x1fbe32e83028fdb))) (q (q (w 0x1e23b5c0490ed5 0x19023f8c06100b6 0xec42cf47f38762 0x1f0a3fac10f022a) (w 0x8143f3409b8136 0x1f9e1f683ae8f87 0x1fde16b86050c1e 0xf7c1f284610cad)) (q (w 0x1fee22587568ff3 0xbfc2188317072d 0x117a3fec7d50f8e 0x9b433747ff87ca) (w 0xb42400c41509ce 0xed408f880103b2 0x138c29883af0752 0xd7c1c8838b0ffa))))) (q (q (q (q (w 0xcdc382875708be 0xfb4219842f0662 0x118a3fec7d50fae 0x8143fe4801889e) (w 0x1f0c3fb86150c42 0x7340e7847a8f87 0x137c29583fc8ffb 0x1ff2295c1b107be)) (q (w 0x1fae0e681cb0fd6 0xd04401c4df0a19 0x126c25f8092900b 0x1d7615c875c900f) (w 0xec2404c2bd0909 0x87c270480b87c6 0x72c121480d84ea 0xf7c3ff480f839a))) (q (q (w 0x20460d784648fff 0x117a409c2851001 0x10ea40ac3f70e0a 0x3d41ca43ad875a) (w 0x206600f83c2902f 0x206e0e781cb0e95 0xefa40ec3a90761 0x206240fc313062e)) (q (w 0xea41d74819803a 0x208e09283b49043 0x209617d82f90681 0x11e2413c3090769) (w 0x11f2414c3e507c2 0x1f42415c2a708a6 0xea440c482d8806 0x20c61f58466905f)))) (q (q (q (w 0xdd41cb831108f1 0x202e1ef880a9067 0xeb241ac2a70599 0x1c14230445988b2) (w 0x20de04188068e0b 0x2042389c0390e25 0x126424248118362 0x49401e81789073)) (q (w 0x5b60b68240824b 0x11f241dc13902ed 0xf8c1d7483d86ea 0x114c23d483f87be) (w 0x34606882789083 0x9e6280852d07f5 0x20d2296c5390825 0x7ec2724835850a))) (q (q (w 0xa7411a484383e6 0x211e15682d0908b 0xac23e1c7c30c39 0xa94166484989e6) (w 0x20ac254484b850a 0x1a36346823e909b 0x117a427c3a90765 0xaac3374851860e)) (q (w 0x215608f83b490a7 0x215e1ba836f0a01 0x21661ba836f0a09 0xe6242dc48b08d1) (w 0x120432e485d8672 0x46c3d9485f87d2 0x218e328830290c3 0xb4a432c44d08bd)))))) (q (q (q (q (q (w 0xaac3464867851a 0x21a60a081728d1b 0x1d7a353c2810d4d 0xa4c118486b8572) (w 0x21be18f842290db 0x21c62e1824f0be1 0xe5a439c81b05a1 0x8416f481f903e)) (q (w 0x21de01a818c90eb 0x21e615481450479 0x129c04d81470481 0xefa0a3c4e509c2) (w 0x207e40f8311061a 0xb4a43dc2d7075d 0x53c123487d83fe 0xf2438a83ca90ff))) (q (q (w 0xe041a183a48e2b 0x22062488444874b 0x1c12441c3ed085d 0x9c3b0488587da) (w 0x92c01380ca8ec3 0x22261458884910f 0x10ca35ac28b0d69 0xcf41cc488b867a)) (q (w 0x32401280ce911b 0x22461f68764911f 0xc8e1e483230795 0x1c3a449c0af0a69) (w 0xb40b2470f8f02 0x22561d487e68f03 0xd7c44bc36d0729 0xa3440882d29133)))) (q (q (q (w 0x226e16a849c9023 0x2f244ec28b0f6d 0x12742b9489f81ea 0x228e081839e9143) (w 0x229620b82e30791 0xe7a453c2d50d9d 0x5ec1e548a9865e 0x22b616b86e89157)) (q (w 0x121a457c0570195 0x1c9406348b18706 0x75a459c0f905aa 0xe1424248b584c2) (w 0x3fc02880c4916f 0x22ee1e984409173 0x89a45ec8a70c05 0x7c40c648bf8516))) (q (q (w 0x230e09c88c18236 0x1102462c20305a1 0x116c1d748c7891e 0x2326155867288b7) (w 0xd32465c0fd0741 0x112c46448cd85aa 0x233e04f823e9193 0x15ca468c37310a5)) (q (w 0x22ce2f5889b1166 0xb54459804d1141 0x17ae30085eb0a52 0x31a450c0f30df9) (w 0x134459c0f90152 0x61c11a45298a52 0x13406341878462 0x23561c0839e91a7))))) (q (q (q (q (w 0x1be246bc2ab0595 0x3f41cf46f9851a 0x236e155823e91b3 0x237e04f88dd842a) (w 0x238616b82d5077d 0x2382471c3d5088d 0x81421848e1880a 0x1b560a086d491cb)) (q (w 0x322473c2e70791 0x2b444348e98202 0x23ae15e824c910f 0x1112476c2a30595) (w 0x123423348ef8916 0x23ce0ab824a91e3 0x23d615181f10595 0x33247bc36b073d))) (q (q (w 0x13640a648f980ae 0x23f6127823091f7 0xf0c47fc13911d5 0x9fe15b827e9203) (w 0x90415280830db1 0xbfa481c23d10f2 0x522482c30906aa 0x241e1df83c303aa)) (q (w 0x11b23bec3450ef9 0x15fc1814909852e 0x48c14583fe9217 0x243e1a18302921b) (w 0x6a2488c09f069d 0x11ac23381c504f6 0x244e0558244838b 0x4b23cfc79f0451)))) (q (q (q (w 0x129c26780a30fda 0x11923f6c4e509c2 0xcac2104915836a 0x2454113432b83da) (w 0x841a84915851e 0xb8248bc0a30482 0x1b0c2da4919861a 0x24761f683b09237)) (q (w 0x16ac3ebc2050fad 0x1476057851c923f 0x1a7a48fc91f0b11 0xae41224921849e) (w 0x10ea492c14f1247 0x44c14a85b10896 0x43608a85a5021a 0x53c15c851d0489))) (q (q (w 0x4361278231021a 0x4342da851d0d11 0xdac1a7410d849e 0x247a2d2c4890a3b) (w 0xfc061410d821a 0x44c08882408b6b 0x1e24246891a924f 0x4342c881130222)) (q (w 0x1e2412d891e8f13 0x165e04f85968f13 0x15a408981110482 0x44608685910f12) (w 0xb4c3c4c3eb0cd9 0x82419e80f70866 0x249c04a88b89237 0x246c2a487d70b12)))))))) (q (q (q (q (q (q (q (w 0x166c2d5810d0b22 0x165c2b441118222 0x164449381110a93 0x96c2a44111821a) (w 0x249c3eb85890222 0x43608685910b56 0x43c2d5891d0b3d 0x4342d88111822a)) (q (w 0x112c1b98478821b 0x152612d88b8822b 0x111a2b4c2d90e49 0x71c200458984ae) (w 0x1646140846a838f 0x31a2cbc20d0e81 0xc141b3459b80ae 0x16ae1b988168b3f))) (q (q (w 0x71e06d81c708d9 0xc3436747d781fa 0x22e61828432902f 0xa0423683eb0fe9) (w 0x16c40878113044e 0x436086858d0222 0x15ca087c0f505a5 0xb5c1d541118a52)) (q (w 0xeae129870e8227 0x2412294c89b0221 0xf7c3ed457387be 0x16c607888c48b1b) (w 0x219a387c1b31219 0x13c0dc47db8402 0x1fd618288148373 0x20562e680550ac5)))) (q (q (q (w 0x1ba244dc1230d21 0x206436c46e98752 0x89c0e6826d0106 0x1b5c12081730456) (w 0x1b660868141042a 0x1b640b981af044d 0x8aa36cc141042a 0x17ac10a86d9001a)) (q (w 0xea40a081750472 0x1b663e883e10246 0x5d23e8c12b0455 0x12020a1c1430072) (w 0x95c2214905891a 0x243612984448887 0xd4248ec349074d 0x1c0c1e0491f8132))) (q (q (w 0x2fa381c1cf039a 0x18e41814927813e 0x24ae04c834e9253 0x24b6271852106f9) (w 0x24be050821d0481 0x2072498c1d50829 0x1064244493387da 0xfb43728756926b)) (q (w 0xf441f487468dcb 0xebc0da83fc8e8f 0x75421843fd8766 0x3c443e49378396) (w 0x11441bb84789273 0x24f633a847a9277 0x12a227fc4ff05c1 0x24fe086837706f2))))) (q (q (q (q (w 0xe524a0c48d1011 0x1bfa4a1c397060a 0x4343a646ff821a 0x1e8608687a08e9b) (w 0x1a24dc10d0935 0x43424f4007821a 0x12ae08684aa893f 0x129a250c10d0941)) (q (w 0x43427244a7821a 0x139e08684e689cb 0x1292270c10d09c1 0x4340cd44a5821a) (w 0x2136086884c8337 0x2032254c10d0951 0x434421480d821a 0x13be08684ee9087))) (q (q (w 0x20da403c10d100d 0x43404d4837821a 0x51e08681468137 0x1e7a481c10d1205) (w 0x4343f6479f821a 0x129c26d814a821b 0x167c275851a8fdb 0x146e25384e489d7)) (q (w 0x251625384db0291 0x20140ffc1ff0951 0x185409185be928f 0x252e09185f09293) (w 0x10c4a6c49b095d 0x4b425384d0929f 0x138426c814889a3 0x254e1bc847e92a3)))) (q (q (q (w 0x210a4aac4ab05fd 0x255e16682d3054a 0x12a24acc1230455 0x1194227844d07ee) (w 0x14641b1495b88c6 0x44268451989be 0x10b2268c2270452 0x25762058479061e)) (q (w 0x1e7a4afc2250769 0x8b404e800f035a 0x21224b0c0bd0186 0x4a411348498336) (w 0x2596127822e92c7 0x259e1b8836d0a09 0x19ca4b4c1cf0825 0x854467496b8896))) (q (q (w 0x25b60ab83d0919f 0x312234c3e708d1 0xd410a823f012a 0xfa40c288aa92df) (w 0x22ae1f488e6830b 0xb82473c0cd0afd 0x8f24b8c50509f6 0x19624b9c2150282)) (q (w 0x2b428a446988d2 0x25de202888292eb 0xcfa4bcc14102ed 0xde418388039006) (w 0xd3c218893b06e6 0x18241ee84050ee6 0xe8e19783a292f7 0x12a24bec43106d6)))))) (q (q (q (q (q (w 0x50437b497f87ea 0x5941234981813e 0x26160a086dc9307 0x1e0612387810491) (w 0x5da4c1c3ab1305 0xcf42184987807e 0x262e1f686389313 0x13fa4c6c2d90799)) (q (w 0x8dc2f044ff8956 0x26462368658931f 0x55c16c849d0bed 0xfa430d83cb0792) (w 0x2656050834e9327 0x1b36016802b0d99 0x1d424cbc02d02c5 0xf5c1084751805a))) (q (q (w 0x84a4ccc1a3033e 0x8424cdc2f30692 0x1c8a4cec1a3033e 0x1a324cfc3e906d6) (w 0x8ca4d0c373013e 0xa2c23449a384a2 0xdcc30d44698502 0x1ebe1f487ae934b)) (q (w 0x8da11ec7110479 0xa8c16582378502 0x5f40f883e90912 0x235a4d3c99d02f6) (w 0x5ec4d3865d046e 0x5ee4ce81f102fa 0xf2a11bc25b0e61 0x26420bdc3e902f6)))) (q (q (q (w 0xb2c14089918516 0x26a60f889a787ce 0xa8c15584890cb9 0x26a42f049ab87d2) (w 0x26420bdc9ab02f6 0x263c4c8c28107ce 0xb2c1408189030a 0x26ac0f8899d02f6)) (q (w 0x17dc4cc87ae82f7 0x25b20bdc99d02f6 0x254065418587d2 0xdac4c9857f069e) (w 0x5ec0be817f0c36 0x26641e5899d1332 0x2ac33e417b87d2 0xa244b1418980ae))) (q (q (w 0x25ea4b1c9510cfb 0x11fc21a83bf0696 0x7c432884050ce6 0x244a4b6c17b0c8a) (w 0x7c44bd491384aa 0x8d24bdc17b0c8a 0x60e14082310306 0x140c1be838d12b5)) (q (w 0xd3c21d82db06b2 0x66c1d4860906a2 0xd661ee84a50a42 0xd64051823b1205) (w 0x8a415281290256 0xf7416582d3044e 0x85443c81f10c12 0x25421acc17b0c8a))))) (q (q (q (q (w 0x1dcc04e874b07e2 0x3c4328897b080a 0x244c2bf899105a6 0xa9c15582ad0bee) (w 0x19140b481f107ba 0x1222481c2a302f6 0x240c32e895b8706 0x25b24bdc3e90546)) (q (w 0x123432e821300d6 0xa04145865908de 0x68c0cf897b0596 0x15fa035c1f107ce) (w 0xd6407a85f71226 0xa8c481899105a6 0x186c035862b1352 0x1452035c1f10c72))) (q (q (w 0x157c2a483598152 0x240e0f882d301ee 0x18ac481810f0afd 0xfa424481f10706) (w 0x7c4476806b0bc2 0x17dc127824691db 0x23b432e88f511ae 0x60c03585e103e2)) (q (w 0xec2035c06b0bc2 0xb2a0c1c1b3036e 0xa2427348ed8516 0x3d416848f58506) (w 0x25b614e85e09207 0xd424a6c94d0081 0x8424bdc2dd0146 0x1ae0d1819f00d6)))) (q (q (q (w 0xb4a4c7c2bd0905 0x133c27049998cda 0x26b6151895a9353 0x22c61f482a31161) (w 0x239a4d7c3830901 0x90a473c0ef01ea 0x5fc0b249b18282 0xb644cd417f804e)) (q (w 0x5fc09c819f0ef6 0x191403581810346 0x266e4ce863902f6 0x10ea4d9c4e70a71) (w 0xb3c13ac27704ea 0x1f4c1aa82810952 0x18241ee8399072e 0x1d2c204831503e2))) (q (q (w 0xfbc1f882f3065e 0x5fc3f38659075e 0x18ac3bd82d90346 0x1ac09c81811336) (w 0x267431c83a90ca2 0x59a0c0c17b0c8a 0x3d4016857f0156 0x266c315818111ce)) (q (w 0x5f40d1817b02fe 0x12a2035c06b133a 0x894169417b8812 0xf2c455816282fb) (w 0x5fe091881c82c7 0x58e0d183e902c5 0x178431c83ed02fd 0x81448141818b92))))))) (q (q (q (q (q (q (w 0x239e1f489ae9157 0x11fa4cdc44b08c1 0x1b242fb899d8556 0xfa41918645080a) (w 0x197430d83730ca2 0x1104248862b0916 0x26761b9899c935f 0x17842e48991064d)) (q (w 0x26742fb825304ae 0xfa41918645080a 0x3d4245865d0ca2 0x124431589af0afe) (w 0x26be30d84470882 0x19424dac8530bed 0x111c130825f0302 0x19641f483230c8a))) (q (q (w 0x23242fb4181935e 0x1fec32e49b78c8a 0x1cd42f0828b091e 0x19640c0862b0ca2) (w 0x60631c8441135e 0x10ca39ac20510d1 0x226415484e70f8e 0x81414682851156)) (q (w 0x17dc2e487c3064e 0x18241ee825304ba 0x123c31580f5088e 0x19441f681810afe) (w 0x21a64d786590882 0x27c46782a30b49 0x169630d85f707d2 0x17843da85c904ae)))) (q (q (q (w 0x111c4d7865910d2 0x1104247862b0ca2 0x60631c81810afe 0x25da3a6c35f0e99) (w 0x58c2e48645040a 0x26bc32c825304ba 0x19440c0865d088e 0x1784145875682c7)) (q (w 0x60432e844b02c6 0x18e432889af0cb2 0x157a0c0c3d302c7 0xf642e4486980a2) (w 0x1e3c2f048ab82c6 0x33a3c7c2810516 0x3bc07b855f00a6 0x122c44a8658935f))) (q (q (w 0xf4c32286390ca2 0x1e024dcc163088a 0x267416885f70546 0x8140b481a301ea) (w 0x191432884051156 0x5923c0c16307a6 0x17dc05582450d9a 0xa043b782a30556)) (q (w 0x1e042bf89af08da 0x26e432e8495070e 0xc040d1861b088a 0xe24455816907ce) (w 0x11160b183d30ca2 0x1b361f883ef0951 0x220432c86fb0bc1 0xa8c15585f71306))))) (q (q (q (q (w 0xf4c4dc865d05a2 0x194410281630346 0x22ac0b484450c56 0x1dbe24788e68df7) (w 0x18e4328878f0ead 0x220432c844b136a 0x1114315876f0cba 0xdac45486de8f03)) (q (w 0x81444086590f02 0x1bec07788ab0ca2 0x111631c84450c56 0x178236fc76f0c55) (w 0x197412b825d0b4a 0x1aec2e445a5888a 0xa8c07a86510b4a 0x58c21f865d0906))) (q (q (w 0x197436f844507d2 0x81423482ca8b4b 0x98412f85c90bc2 0xa8c32885a50afe) (w 0x10fc1f4865d0906 0x1e2a2d2c163088a 0x1b7e0b18445087e 0x58c1ea8257136d)) (q (w 0x196432885a5088a 0x1bcc2f046fb8dbe 0x191446485f704a6 0x1bec2e482050302) (w 0x111432886df0cb2 0xdac1d0476f8b4a 0x43c315844b0e86 0x17dc12985e108d2)))) (q (q (q (w 0x604322843f1192 0x196437d85c9040a 0x11142d286510dbe 0x15fc3b780ef02c6) (w 0x194410282ca8303 0x17242f082ab08d2 0x964130825f0bee 0x111421f85a50302)) (q (w 0x2340a3416382c6 0x13821d0c08f0303 0x23c3e844458136 0x1696030851488d3) (w 0xd3a36fc217044d 0x7ec0bc46fb812a 0x169403f476f823e 0x11b2035c06b006a))) (q (q (w 0x1e3e2f08781853a 0x25b2455c2a71081 0x11f4162846d0f3a 0x103420584a908a2) (w 0x10cc21883f107de 0x81430483e707ba 0x139a473c6511056 0x1dbc0bb847903aa)) (q (w 0x145c271806b08a2 0x18241ee833f0a1e 0x157c315834901de 0xd32035c82b01e2) (w 0x1e6c3c74517861a 0x239c28b806b07de 0x186c328820507ce 0xd2431c88f70afe)))))) (q (q (q (q (q (w 0x3c42af80ef0b92 0x1e02035c62b0afe 0xf9c236478187ce 0x81403582d30502) (w 0x19ba035c6510b92 0x10343fa84a906aa 0x257422f8285058a 0xfb43ab842f0866)) (q (w 0x112c37c860907ba 0x1e3e32882050c72 0x1e6e202897d0e85 0xe9a3c7c78f0b91) (w 0x19441f68433065e 0x22404280bc91cf 0x10ea044c3dd101a 0x239c044879b0226))) (q (q (w 0xaac15684e701fa 0xb4c16888350516 0x124c22586f90f1e 0xf74102806b0cb2) (w 0x17242bf862b08e2 0x1462035c1630ca2 0x262c328408986aa 0x1e6e18285188f1f)) (q (w 0x1782473c349073d 0x4fc250496d8f02 0x125c3c5497d89c2 0x19640b1838908e2) (w 0xa34254478b80d6 0x19bc39b826d1307 0xd7c4ae860907ba 0x1e3c22f846106c2)))) (q (q (q (w 0x1e2c4d2844b0ca2 0xf9c478406b80d6 0x1ac3c5c65d0e6f 0x26be15e895a8f1f) (w 0x256e15183e912b5 0x19724dac1330469 0x18ac035895b92b6 0x17840cf89b4936f)) (q (w 0x26dc16582810516 0x814315878f0cb2 0x12223c7c6510b92 0xd5422f49b58546) (w 0x3d44cc49b7889a 0x26663c7857f07ce 0xfa44dcc4990905 0x1e3c1c4806b0cba))) (q (q (w 0x1ae4cc82a302c6 0xe541cb835f0f8d 0x26404e84aa9333 0x15fc03589029377) (w 0xa1c230406b8f1e 0xd84254478f889e 0x1724102806a937b 0xf5c3d7406b8ca2)) (q (w 0x10144dfc6450f5f 0x270603586510862 0x61632282d90309 0x11443a189c3869a) (w 0x200a4e2c06b0ca2 0x26fa401c60907ba 0x200c4e3c3070ee6 0x194407889c10a2e))))) (q (q (q (q (w 0x17dc2bf89c500d6 0xfbc31c48038556 0x10c40db840b0952 0x194430483dd0866) (w 0x2726144896c9383 0x145c4e489c70951 0x271440182d31382 0x1ac328860907ba)) (q (w 0xaac2fb82a7055a 0x197424688b09007 0x270a401c62b1006 0x244423f85f7080a) (w 0x22c62bf806b0ca2 0x200c45888f10cb9 0x200e32c862b07ce 0x186a237c28108dd))) (q (q (w 0x25441e048039006 0x1d0c1a78435013a 0xa9c458c9bf080a 0x1ac0b4865107ba) (w 0x22c24dfc2390afe 0x5a432883dd1056 0x15fc03589110bee 0x194410081f90f16)) (q (w 0x93c124478b8cb2 0x27060d784a89163 0x18ac401878b0c35 0x17dc37c89be8f17) (w 0x1944429844b055a 0x200e315878b12b6 0x17dc4adc3e9135d 0x200c33789110cba)))) (q (q (q (w 0x186c2bf878b0c56 0x200e1eb89928f17 0x264e14682010595 0x26be2bf880300d5) (w 0x137407a87c7072d 0xf0404e81d10292 0x1d0c2028435069e 0xf744e289af0c8a)) (q (w 0x8e403581690c12 0x26be328878b0afe 0x26fe21881b10859 0x18e24d7c9af0c35) (w 0xa04169842b1042 0x3d41cb83e708da 0x19143c586510afe 0x19642bf806b1006))) (q (q (w 0x270e488857e8857 0xfa432e82a31371 0x115c3c5838902c6 0x263a4d7c9af0856) (w 0x12644c7c65d07d2 0x26bc33784570712 0x10ae0b1842b0f16 0x186c21589c30bed)) (q (w 0x1e2e1f489048857 0x3bc16388a90861 0x26be215836b0ca2 0x12844dcc0130015) (w 0x16a44b0808f011a 0x11b4140860907ba 0x804270896d07ce 0xab415389af05a6))))))))) (q (q (q (q (q (q (q (q (w 0x15fc32883dd08ee 0x10ac1b5878b0cba 0x25861f3846d0502 0x346229821701a1) (w 0x13824d7c5a91371 0x26bc25084cb01a2 0x18241ee808f011a 0x11b4140842b06ee)) (q (w 0x15fc3c085e107ce 0x19cc401864481a3 0x17840688229086e 0xb2c10081f90f02) (w 0x1974236828112c2 0x1ac32883e70f16 0x18ac32c842b06d6 0xaac16640d18afe))) (q (q (w 0x346068861a8997 0x1e2e1b9899f0cb9 0x10a401c0190939 0x267e4b389618966) (w 0x233a3c0c7810cb1 0x1e2c32e85f7136a 0xdac1f4861b06e6 0x1e042f0857f0856)) (q (w 0xf7449640d181a2 0x46c37249af8c12 0x23f411982810c72 0x1944068806b049e) (w 0x1b9625284d68c73 0x1034010814b0436 0x25ac3c38243047e 0x112c15586f9093a)))) (q (q (q (w 0x344035816907ba 0x12724dac57f0ca2 0x22e423249c38626 0x27161f982c5058e) (w 0xfb4140868b0469 0x11341aa89b708c6 0x10ac03581a70346 0x22e2345c65101a2)) (q (w 0x19d4230845f0592 0x1a2c4d783f3138a 0x27c21589b51386 0x194406886390bee) (w 0x262c4db468b8afe 0x22e632880d10856 0x262e4d7831306a1 0x10a4d7c7df100d))) (q (q (w 0x129425a828d1272 0xbd41be85210a4a 0x26bc15282a91316 0x30400688031172) (w 0x17dc04f89b5017a 0x5a430483dd0c72 0x3442bf842b00d6 0x1ae30d85e10d16)) (q (w 0x1af423083f30a31 0x1974225837906ee 0x10ac30483dd12b6 0xa2c328861b0c56) (w 0x233a17ac06b01a2 0xdac17a85f71356 0x1ac2bf861b0856 0x117c182842c80d7))))) (q (q (q (q (w 0x1b940a542f587e6 0x12d617a84a886fb 0x148603589a50855 0xfa41518499090d) (w 0x3441c4845706d6 0x1ac0b185210cba 0x1be425a45258856 0x1d1c32283bd028a)) (q (w 0x90c16c821b0272 0x149424e8675047e 0xdb43c585f7013e 0x69c2d4819f06e2) (w 0x1ac215860907ba 0x197432880d10afe 0x1392035c61b0a42 0x322068c2ad054e))) (q (q (w 0x922215c06b04a2 0x12d603580ab04a2 0x1ac05581010855 0x28c00784a08857) (w 0x1486497817302ee 0x31c011805300d1 0x9f403583010346 0xd6403581010346)) (q (w 0x214c035836b08e2 0xd663c0842b0bee 0x1524062804b00d1 0x1ac12d83010346) (w 0x1452025c1a304fa 0x1ac055806b11a6 0x316080806a80d3 0x31a13ec4530ce5)))) (q (q (q (w 0x1ac46b820910d2 0x854155823f012a 0x178432880c51322 0x1332215c62b06b2) (w 0x272414181210246 0x8144b788d702f2 0x28421585c904ca 0x854155823f0146)) (q (w 0x194406280690bee 0x1784035860907ba 0x19640b1862b06b2 0x17406d40698c36) (w 0x1ac0cf80c7008a 0x1ac08080ab0a2a 0x67c0d384570542 0x10ae315806906b2))) (q (q (w 0x214c23d83170111 0xc2421585f70556 0x112c14584610d7a 0x178430483dd00d2) (w 0x22ca034c62b06b2 0x36c02e8515008a 0x52202ec06b033e 0x25d4035408989ba)) (q (w 0xd4397817686b3 0x90a215c5c90272 0x10ac12545158272 0x9444ba806b0196) (w 0x22bc035452580d6 0x1ac128852512ea 0x1d1c17883ca8a4b 0x157c10189790c8a)))))) (q (q (q (q (q (w 0x16a41f4819f00a6 0x10ac01a806b034e 0x31c2e485250bee 0xf2a178c0c500d6) (w 0xbb61f483d105da 0x19140a089ad0485 0x265c04a83e905da 0x17dc0d185c905e2)) (q (w 0x18ac034865d0a4a 0x18ac03580c5046e 0xa84062805c8347 0x18ac0d3819f0e6e) (w 0x1760d180690cba 0x1962034c1ad044d 0xf9c42988d708de 0x67e15184b4818b))) (q (q (w 0x1a7c151866f0cb1 0x3142fb8251096a 0xe240358205092e 0xdcc0b1805d0cba) (w 0x1724328805d0cba 0x19440cf86aa818b 0xdcc1ac88f30c8a 0x31412d805d0cba)) (q (w 0x7fc2af419f80d6 0x3fc18a894305a2 0x12c0ea86cf01de 0x25411e847f0d52) (w 0x67c2fb868d0556 0x1ac30483dd1056 0xdcc1808389070e 0x12e062805d0cba)))) (q (q (q (w 0x17407b85a50abd 0x3fe23782d2818b 0x314076419f87ce 0x102c4de40c5833e) (w 0x45435e835f0e32 0x31432c844b0516 0x125c4d382a3055a 0xe1c30483dd040a)) (q (w 0x12c2f083010712 0x19741b981631056 0x31632885c900ba 0x1aa0cfc06b0156) (w 0x25406241a381f2 0x68c0cf85f70d1a 0x31602e865d06e6 0x1d0c0cfc4350781))) (q (q (w 0x4e432281a7880a 0x1741b989130f5e 0x61436741ff80d6 0xdcc0ff82a30d56) (w 0x89a0c2c65100ba 0x129424f8289024e 0x7541de814b09ae 0x284051847f0d9e)) (q (w 0x85434686eb0556 0xdcc415860907ba 0x6142fb412780ba 0x19740628169024e) (w 0x157a025c04b0bc2 0x174035891b0d72 0x126403581a30156 0xe240258471131e))))) (q (q (q (q (w 0x316328816300ba 0x120a093c35f0951 0x35a0c2c04b07d2 0xa04077885f01c6) (w 0x61415182cb05a2 0xe243288499040a 0x1740b1804b08e2 0x1761b684a88097)) (q (w 0x172412d80f90e61 0x1784035896d0096 0x58e1b0885c8097 0x3142fb823b069d) (w 0x126c25f8090830b 0x24bc1a780a30123 0x1ac0598609030a 0x85411482270022))) (q (q (w 0x61602580c50bee 0x8fc05180a10121 0x2cc30481850347 0x8a4113801100d6) (w 0x12c06285f7042a 0x26aa0c2c04b1322 0x3142fb818506d6 0x1ac05986090346)) (q (w 0x85411482270022 0x264402580c50bee 0x7641e0404b8096 0x5ac113406b83a2) (w 0x31610a82cb0dae 0x23120b5c13f094d 0x12c30d418581ee 0x140408f84e48097)))) (q (q (q (w 0xe404e80be8347 0x64010817683ff 0xc3c21842ed85c2 0x3c43d542f1862e) (w 0xd661c189408603 0x12ac1eec2dd06a1 0x79c0b243e79376 0xaf40b2c0ed0056)) (q (w 0x192a0f3c0fd11d6 0xd5c21d43e98d2e 0x79e1c181e68857 0xd34237c3150ea9) (w 0x40c1d3449b86f2 0x12fe14e87cc896b 0x532292c3f908c1 0x5d60ba81790396))) (q (q (w 0x193a0e5c44f08c1 0xeec21d4549885a 0x24f41de82428abf 0x17641ac85e88aff) (w 0x8b22d2c5d30bce 0x14922d4c2890252 0xd642b84525851a 0x178610281788b93)) (q (w 0x72a097c12f02e5 0x8143ea45f7850a 0xb6c09e84a88c13 0x18ae47d84e08c37) (w 0x18e60d387710d55 0x5e2322c161079d 0x10ea328c00d0022 0x10b232cc3e507c6))))))) (q (q (q (q (q (q (w 0x8b218ac30d062a 0x11fa32ec11d0512 0x4742664675881a 0xca266c123042a) (w 0x9b423e468b80c2 0x7d4270445388a6 0xa1c36f41f583fa 0xd5c139850683fb)) (q (w 0x9de13b843a84e7 0x91a283c48d0c59 0x106448246b98232 0x1b9605087dc8dbf) (w 0x6a2397c14105c1 0x12c25641a98096 0xa5e0258296895b 0xad2149c04b0525))) (q (q (w 0x12c14a42b58096 0x7a602581e8852b 0xc0a39bc04b0ef1 0x12c43643038096) (w 0x71602581c48e8f 0x24223b8c04b121d 0x2bc122404b8096 0x1e0615484e48ef3)) (q (w 0x12fa2e4c5c90b0d 0xa740e3478b81fa 0x1f361a187ee8f5f 0x245a3eac2d906a1) (w 0xafc0d447dd842a 0x206640c890690bb 0x89a42fc28b08c9 0xa242724869886e)))) (q (q (q (w 0xd0c27a486d8506 0x11b402d84009167 0xafc49a48b981b6 0x121e2018486918b) (w 0xb32479c771073d 0xfb41da48fb850a 0x21fe15a887e920b 0x6a2484c0370181)) (q (w 0x36c06b805b01a6 0x2316462890f852e 0x244e2e783590b75 0xace15c82b30351) (w 0xca49ac3a9120d 0x164a033c15100ce 0x1b5a0a8c1190496 0x24c620a89310552))) (q (q (w 0x250615481f905a1 0x1b944adc1d10295 0xf5c3d2496d925e 0x5543bc496f8ce2) (w 0x262e057879492eb 0xacc4c7c9750f25 0x11ea4c8c56b0e12 0x4c41594997881a)) (q (w 0xb2a4b2c29512ca 0x1c64068847b084e 0x1c66225828b08c2 0x3a615980e90351) (w 0x10ba4d2c7fd0595 0x1d2c2bd49a7881a 0x14124d5c13902ae 0x1a72282c14909b2))))) (q (q (q (q (w 0xc941e549ad815e 0x26d604e84a6935f 0x6a24dec48b08d5 0x27c05e427f84fe) (w 0x27161c086549387 0x269a3f8c0470fe1 0x83c3f849c78ffa 0xdc416d83528fe3)) (q (w 0x272e06a80ea9393 0x10ba4bfc3f312fd 0x6324e6c4330622 0xb2c07881f1102a) (w 0x195240ac169059a 0xe1432a49cf86fe 0x269615689a493a3 0xd324e9c1f9134d))) (q (q (w 0x100c1e649d585b2 0x27664dd82fe93af 0x276e076832b0911 0x15124eec2ad12a1) (w 0x2a429f49df8152 0x278e07b834093c3 0x64c0c781dd02cd 0x14f6057853c82cf)) (q (w 0x1cb24f2c0f31119 0x27a62b189e781e2 0x232a4f5c2b90499 0xaf438e49ed8706) (w 0x1a1e13086868e3b 0x255616e82db12a9 0x275a4f7c3250f49 0x3dc3d549d785b2)))) (q (q (q (w 0x27ce032807e93e3 0x8a411582890259 0x26a64d4812c93eb 0x1e024fbc2091115) (w 0xafc2414781854a 0x3dc37e49f98832 0xf7604e83dc93f7 0x11aa4fec20112a1)) (q (w 0x48426649ff852e 0x1f563ea83c8899b 0x18e61a780950c71 0x16d2251c0f30945) (w 0x13640fa45b581e6 0x1cfa0bac17502f2 0x1a920fac22d0d4e 0x26bc1e746a580ae))) (q (q (w 0xade15b885c935f 0x2022210c4210905 0x1943f7485d86d6 0x100402d81bd00f2) (w 0x92203cc46d01f6 0xccc1cb4a018566 0xfc07880c29407 0x281e253886c940b)) (q (w 0x1e12504c13b0e0d 0xe4060478584b2 0x11ac4fc82969417 0x2836084807e93f3) (w 0x27aa210c8b70841 0x11dc218415d82ba 0x283e0fc886c93d7 0x89a0bdc40702f5)))))) (q (q (q (q (q (w 0x11741394a11823a 0x117605589de84e7 0x25320c4c2550311 0xb5427f494d8222) (w 0x9fe149827e89ff 0x25c2256c7830959 0x93c4c8497185aa 0x223607b888c9323)) (q (w 0x1b324bfc3df12fd 0xb544aa46cd87be 0x5ee1f0817a92ab 0x25b2381c1450e05) (w 0xb5430d496d800a 0xc3e18785168c37 0x1fc228bc8290dfd 0x124445d46ff81f6))) (q (q (w 0x121436f81c48fe3 0x277e08083a48dbf 0x108a509c1190529 0x19c17983cd0642) (w 0x19e17381590066 0x13fa190c04d05e5 0x3a250ac40b080a 0x1df2074c2b30ed2)) (q (w 0x8ba3b4c385082e 0x105250bc2950262 0x4841154a199366 0x1c1c0b5886c9437) (w 0x106c38a416b9412 0xa5411847158fde 0x23561a188d48fdf 0x282636782d9079d)))) (q (q (q (w 0x13fa50ec0af0a7d 0xa0c2684a1f86f2 0x13f41704a21832e 0x289605487969447) (w 0x7d2513c0570b01 0x18f42f281f58246 0x159a514c4410b9a 0x2814140803500f2)) (q (w 0x3d432086b30186 0x28ae10c822a80f3 0xa2442180d11205 0xd9c1ca4a2d8506) (w 0x144c25382f705fa 0x30c5168039007a 0x48c51586b31052 0xbf61b980f508ae))) (q (q (w 0x240c253865d01a1 0xd9e01e80391456 0x2f2516c0d105a1 0x129c5164a2f8132) (w 0xe401e8367023a 0xd9e07a8a2f040a 0x30a516c2891459 0x18dc31d836786ce)) (q (w 0x3d403c82fd0c0a 0x9340b0853480f3 0x28c648182a31126 0x1742519c09d0179) (w 0x129c3e887290e22 0x28c40fc82c310da 0x28bc2e585c70b7a 0x1e7a518c0f51466))))) (q (q (q (q (w 0x1e7e2d4822d0256 0x28cc51882cd055a 0x17442e385bd01ea 0x13f448c834c9463) (w 0x28b65078a2c9233 0x2464519c09d069d 0x1e451885c2946b 0xfac39f40798916)) (q (w 0x18f4336c6b30cda 0x1e603c85cd1463 0x3440a6811f02e5 0x129c26d8903055a) (w 0x177c1db8039007a 0x17a42f182050baa 0x122c07a8a2f0186 0x1e42f285b90bb6))) (q (q (w 0x1fc431240799452 0x1102336c66d0c7a 0x17342e08a298922 0x179451485d8945f) (w 0x1e603c8a2f0cda 0x1732336c3d31461 0x1792336c66d07a6 0x1e603c866d07a6)) (q (w 0x5e4336c0170299 0x28be25284d70e0e 0xa0c14482d1055a 0x28c610281230d66) (w 0x19b625284d70cd9 0xa0451889bd0b0d 0x28ba518c57d0d66 0xa24162847f081a)))) (q (q (q (w 0xedc1b986b30506 0x27e2517c2050246 0x28bc2c389f98916 0x15f42b583b71462) (w 0x28bc5148576945f 0xa240e8866c945f 0x81435982d10506 0x16041e98a2e8cdb)) (q (w 0x160c2b7856d0af2 0xf4c351407980f2 0x22042f782fd0bfe 0x17c42e9857104c6) (w 0x1e603c85fb0b76 0x1a2a17ec347073d 0xb9c05786a38092 0x5c411646b382c2))) (q (q (w 0x30c2c88a2f85a6 0x92251bc5e31463 0x2f41518a39812a 0x28de51b82051206) (w 0x28c651b8a310ba5 0x1e9e50087a708cd 0x162c2dd80bd012a 0x1e421e826b1462)) (q (w 0x9ac1244a3181ea 0x4641254249887a 0x28ee15e8496946f 0x28c41c48a3d8492) (w 0x1e421e80bd012a 0x178c39f863a9463 0x205e40b8396947f 0xb440e886dd0be1)))))))) (q (q (q (q (q (q (q (w 0x28bc141886d1086 0x129c2e985f50b76 0x2f401e80991483 0x17ac2dd81ff0186) (w 0x85c1154a319462 0xb9c351417582ea 0x3d451846a382c2 0x81426482d09463)) (q (w 0x36a521c56d0b02 0x151c522c05b053e 0x290c07780f71402 0xdcc1a74a438ad6) (w 0x29260578792948f 0x15c421e826b1486 0x12d2518c0791462 0x12d631985670692))) (q (q (w 0x11ac14084c90599 0x132621e826b012a 0x290e2b386a30015 0x28dc52182bd0491) (w 0xcfa124c43d04d6 0x129c18782f785ee 0x20a451686e70a16 0x28fe23683eb147e)) (q (w 0x1584521c0fd11cd 0x129c17b88e49497 0xb4406884770a16 0xde452582050c12) (w 0x19745178a3f06d6 0x10f41248471092e 0x9241408a2e8493 0x26404a803f007a)))) (q (q (q (w 0x92626480c3013a 0x3441668a0f05a1 0x1e641d985c285ef 0x172c17b84a7001e) (w 0x280448981ab0ba2 0x9242de85c70b82 0x26451884570186 0x9ac04a8a37013a)) (q (w 0x178a124c079087a 0x129c06882d1040a 0x28040d580c3007a 0x16e42ef85d50b4a) (w 0x26404e8a370492 0x9ac5188457012a 0x29020d5c079087a 0x6ac2f585bb007a))) (q (q (w 0x30c05e80150132 0x9ac51b87a68357 0x10f451e4249887a 0x28043a285608993) (w 0x4e41254745946e 0x1d1410281770f4f 0x3bc0788a01053e 0x2e421e826b146e)) (q (w 0x244e03c80950356 0x8641a78a1f06a1 0x12d423582810452 0x9244c583b706b2) (w 0xf401f81ff1462 0x92603c8913017e 0xe7a25aca371401 0xd2403d80d901c2))))) (q (q (q (q (w 0x1e9c38340d980b6 0x38406c855881c3 0x12d401f80350e8a 0x9ac26484b5053e) (w 0xe7a06cc0ef087a 0xfc2a583490a3a 0xd4418984fe853f 0xa7a25ac219069e)) (q (w 0x92406c898b015e 0x2fc0d580ef1462 0xe7a06cc0791226 0x17642a783490cee) (w 0x244c05f803f01b2 0x3660d580ef1462 0x224c2c58a451401 0x9ac06c80f10a9a))) (q (q (w 0x6ac0778079087a 0x12d44a5822a81b3 0x16ec1db80b9007a 0x7d42f840b98ba6) (w 0x1c3a0fac5bb0ba6 0xb2c4e98937060e 0x14bc26b80d1029a 0x4844dd849f094e)) (q (w 0x8140ba85ff02ee 0x2640fa85f9091a 0x7fc32e80b9017e 0x16ec2e985f50bde) (w 0x28c40d580d90bd6 0x19407640b9876e 0x1fa090c38101b3 0x53603280ed063a)))) (q (q (q (w 0x5d60da81ad0865 0x15e2070c0e10af1 0x3842b741ab8246 0x9ac2c08a490ada) (w 0x1e405c8571087a 0x2e61ea844280f3 0x932070c25711c5 0x11ac0ab80951476)) (q (w 0x1e407080f5017a 0x1c04395824c83eb 0xa7e0ef81a88493 0xa0407a81570491) (w 0x18ba0fac07903ea 0x7d603c81f501c2 0x1e7a124c3d50881 0xb8c181444383f2))) (q (q (w 0x154264c2f3096b 0xe5c37e832f0aa2 0x2304116451d8bf2 0x3d41ea851c8cbb) (w 0x92424585ff06e6 0x1e40fa85fb0bde 0x2e624880b883eb 0x926437831b07a1)) (q (w 0xa8c15981bf1029 0xa042d78157049a 0x19de057800a8a3b 0x1f5c05c85af0a3a) (w 0xf5451440b987ae 0x7d405c85fb0a3b 0x7c443b40b980f2 0x5720fac2d30186)))))) (q (q (q (q (q (w 0x3d42ce82971316 0xa04116811b03ea 0x3420fac15708d6 0xb3451a87018402) (w 0xedc1b9839705a6 0xe14181470f81ea 0x1c3c2f488090e57 0x17642f1846b0502)) (q (w 0x23aa0fac1f50bbe 0x2f404a870f82ae 0x262c387474581ea 0x7d421e84970e8a) (w 0x1d7205cc0790172 0xa5c20c81f5841a 0x3c3cc83b28e8b 0x1f5e4f783ca8f4f))) (q (q (w 0x202621c82230765 0x274c4a9893b0f91 0x26ec25084e1081a 0x16a414188090fa2) (w 0xb2a3e4c09d0132 0x110e04e87c90886 0x5760ab815d0fad 0x1f260ab81a10fad)) (q (w 0x5763e4867702b9 0x2bc3cb47c986b2 0x205600c84fe8faf 0x2e605c87c900f1) (w 0x26d23e4c86d0f3d 0x1f4416280bd0132 0x1c0416948778452 0xf5c05c4701859a)))) (q (q (q (w 0x235418140b980f2 0x8644cb8a069183 0x8b411582c5086e 0x2f407788c09227) (w 0x1e7c404887692a7 0x17e422182ad01a2 0x16a404e85f50bd6 0xe0c36f44438be2)) (q (w 0x65443646df891a 0x129c0cac2f70e02 0x1b7c22185fe85ef 0x110e2e989530b26) (w 0x253a0fbc1f71205 0x17ac2f8891b0f4e 0x27404c81690bf2 0x17bc07a80bd0186))) (q (q (w 0x1e405c85d30886 0x2bc02780668173 0x15c42b5800b07ae 0x1e405c85c908e2) (w 0x11e023868a80cf 0x110e0ab83d71411 0xb2614082c90fa5 0x22e22e4c2170451)) (q (w 0x3bc07b85470e8a 0x161c2b881570ad6 0x1e9e07d88b88e8b 0x197416948098502) (w 0x246c2a380551012 0xf5c2b8858102ae 0x15dc2b884430e8a 0x2e42b7807900ce))))) (q (q (q (q (w 0x100c4c6849c80cf 0x27c28a809f127a 0x227c36f85d880f3 0x17a405cc58f013e) (w 0xaac1eb80788887 0xd41eb818e80f3 0x46c12089270272 0x110c04f82150d22)) (q (w 0x10f411c826700f2 0x1964252407980ce 0x6cc136814b09ae 0x249c35b81d11006) (w 0x85434888cf0482 0x1a440b6814b813e 0x1a320b6c09f042a 0x17642f4834911ee))) (q (q (w 0x2f4077889f0172 0x16e401f854f013e 0xedc03c892702da 0x1004025407980ce) (w 0x19a025c20f041a 0x1b7c33340b991be 0x6ce28e816d8b5e 0x18bc2ce89f90c65)) (q (w 0xb4a221c09f113e 0x1456144822d035a 0x1e405c81b30885 0x227c2ec40b980ce) (w 0x17941ea8a290367 0x1e4033809f0172 0x27c46e816c8173 0x5b444f862e82db)))) (q (q (q (w 0x8e4131874f013e 0x5b603c80b900ce 0x8e413188810365 0x5b403c85e5013e) (w 0xdf203cc0670172 0x11b41f5858113a6 0x1bac05180a1099a 0xedc347858711ba)) (q (w 0xa042be82390bd6 0x125a05cc2890506 0x12c0c9416d88e2 0xf5c48d854700aa) (w 0x6ce2bb856b0b02 0x110e2b6889b0af1 0x46c35b80b90366 0x19c11c82670d22))) (q (q (w 0x1fb205cc0790ade 0x841a941b38fa2 0x98a266c0a30482 0x8e44408a2907aa) (w 0x28c0ea81b28a3b 0xedc46e86eb0dca 0xaac10a82390bd6 0xaac1b9847f0af2)) (q (w 0x15bc221857702d2 0x1e403380b90a3a 0x8542c882288367 0x6cc2c3848b0ade) (w 0x19e03c80b900ce 0xbda03cc20302f1 0x23404780bb0072 0x2ee07a82cc8173))))))) (q (q (q (q (q (q (w 0x23c04e80b505ed 0xf5c0ae41b3811a 0xb9c3d2415d88e2 0x2a0eac3d70016) (w 0x164c13381b98372 0x894165415d82ba 0x81405c82a302f2 0x16542d3858b0d72)) (q (w 0x13fc392824a85ef 0x110e1db801302c2 0xbde00582f70a81 0xbdc181830b0885) (w 0x9ac033808d011e 0x2e44a5817885ef 0x17d42fc85bb040a 0xbde03382f70bd6))) (q (q (w 0x2c0b080af0495 0x5760ae82f68497 0x155c4c586a30f29 0x110e2c781d485ef) (w 0x92a28ec09d1415 0x174c2c7844304d6 0x163c0dc415d82ba 0x194409f88068cbb)) (q (w 0x16e410282430dca 0x17ac04f85e30cba 0x99c46f82ab0472 0x5760ae823900ce) (w 0x436091811d0219 0xf5451485890bdd 0x6cc2fc411d948e 0x47407085eb0bea)))) (q (q (q (w 0x5e2070c15d00ce 0x4c27f411d82fa 0xedc1bc83510f2a 0xd3c047808d0fe2) (w 0x180c0d9806682fb 0x1fc4316817d0c52 0x2a0bec15d00ce 0xf4c504811902c2)) (q (w 0x13261e984c88367 0xf3c3b081190015 0xbbe1e984c905de 0x6cc264c2630e9d) (w 0x3860be80e102ba 0x38607089a102f9 0xc8c0bec31f0605 0x1fc42ec83d305de))) (q (q (w 0xbac322800a8367 0x572175c3d305de 0x210a070c0e10366 0x57616982cd054e) (w 0x92a0d9c3590b6d 0x432125c48d0b6e 0x43611c85eb042a 0x1ea218fc48d0f51)) (q (w 0x16dc0ea826b0496 0x75618f80e10bfe 0x92e2f780f105ed 0xd6623681d90e71) (w 0xc04169828110da 0x1916253894f0412 0x155c1b580fb1189 0x167400c803706a6))))) (q (q (q (q (w 0x180c0b486448cbb 0xfc17b46458c52 0x23c32e86450b82 0x92c06085ef011a) (w 0x19c07081d50c66 0xbde43682d28497 0x170412282051075 0x2dc15e870f04d6)) (q (w 0x17bc319824b012a 0x75603380e103aa 0x19042e8816b0f39 0x17ac2db865b0372) (w 0x7ba0b5c31f0472 0x106403185c1041a 0x155c113890f021a 0x18a407780f1058a))) (q (q (w 0xaa415282a30b3a 0x27c1208139119e 0x21b44ab410d842a 0x30440184a70fda) (w 0x233c12082a9021a 0x99c0b586290c66 0x8e404f82150bd6 0x23404783b703aa)) (q (w 0x1ea2086c06701c2 0x38408686630a0e 0x5ae24b87a8821b 0x164416941b98712) (w 0x6e408641d5840a 0x18c15f81ee8497 0x243c20c8153041a 0x19dc387464581f6)))) (q (q (q (w 0x23ac2b4896e8cbb 0xedc0ab865d0012 0xd441b888148ad3 0xedc32ec0c1069e) (w 0x25407a808f011a 0x4342b4826b0d12 0x4722b4c24b00ce 0x3d432e4677840a)) (q (w 0xe5a346c3b70cbb 0xcf44f8807100be 0x12f42a885f90412 0x2d40a8849f0c8a) (w 0x25404f809d016e 0x17ac046808f0d1a 0x19dc2dd405f84ce 0x197404f80b70bf2))) (q (q (w 0x17c046808f01ea 0x92c033810d076e 0x16dc175405f8ad2 0x21ba086c0e100be) (w 0xf5417787d50e2a 0x17fc02f84c9013e 0x22ea086c0e1021a 0x17c086824b8916)) (q (w 0x4363eb870e80bf 0x1a2225ec4030e45 0x17a4086826b0fae 0x153a086c05f01c2) (w 0x1b7c2ec86451236 0x153a264c5e30b1e 0xb4c14084a30f4e 0x27c26485b9040a)))))) (q (q (q (q (q (w 0x178c07a810d0ba6 0x17a42c786df0bb2 0x17a2086c05f01c2 0x38402f810d0496) (w 0x8140fc87ec80bf 0x237446b86eb0146 0x3861bb834e8147 0x43618180fd11a9)) (q (w 0x242125c05f0aee 0x4411340918222 0x6e412540918122 0x92e07d890e8373) (w 0x11fc09c89d70d9d 0x132615583730d86 0x1322175c56b05d5 0xf4c1758571042a))) (q (q (w 0x6e43f885770ade 0x1b5a0dcc05f0b0e 0x1b7a175c2af0276 0x13260dc805f0ad6) (w 0x15a648d86450a8d 0xd3c1a8837105c1 0x2534257808309ee 0x5cc0bc80170082)) (q (w 0x10648d82050ca2 0x15a2041c56d0356 0xedc04185810ad6 0x13242bb81b900ce) (w 0x17e02f85810ade 0x19e29a81230a75 0x1532041c329073d 0x14d20d5c2050412)))) (q (q (q (w 0x234a033c0670bc2 0x31c01a8067020e 0x234c0054067820e 0x19c2d681070373) (w 0x5ac02f81890156 0xb4407788d280cf 0x93434d82a3040a 0x8e43cb8161110e)) (q (w 0x2ac033805f0bc6 0x18403d406780be 0x17c080859a80f7 0x17c474806704ca) (w 0x151446e853e82d7 0x17c03380a9012a 0x17c0b58a2502d6 0x89c00880a282d7))) (q (q (w 0x237405082150d6e 0x4441db84970b22 0x17bc319862d0166 0x19c02f816b0bb2) (w 0x28639e86c480cf 0x1ada051c4e70a59 0x332048c2150122 0x71a066c0ab0fc2)) (q (w 0x984471416b8502 0x132610a86c484cb 0x3b227bc19b0a05 0xe1e031814d070e) (w 0x1b12281c09f0945 0x14b610a817f0d4e 0x1704312817f0c4d 0x200c253417f8bb2))))) (q (q (q (q (w 0xa94272808d011e 0x19f405e80c10552 0x15a610a809f119e 0x106c0af82e907a1) (w 0xd0e1a1839c82bf 0xb4220dc3851251 0xfac050459183e6 0x48c23584670502)) (q (w 0x119e33d81b88143 0x119c2b645e181f2 0x19ee01e876e8cbb 0x3bc07a84670af1) (w 0xab42c8468d8b42 0x19762c5865c8b23 0x10a4347c93b0a01 0x197234dc2d30e02))) (q (q (w 0xc0a32ec0f501de 0x163c23346a382be 0x1b0e2db85e08d4f 0x1dca380c1d91091) (w 0x8043c0470f9062 0x119a38ac2d3059a 0x246c2a6858b020a 0x1dac29a47258b96)) (q (w 0x56c345473981f6 0x6f429a82110092 0x7c4169828108da 0x25404f85bb0e72) (w 0xcbc1a6834f05b2 0x276a0dec0f5072e 0x15a42dd82bd1126 0x3ec3d785b900be)))) (q (q (q (w 0x15b407a81bd06d6 0x172c48d854d0e4a 0x16f42e185c7092e 0x6f61c487a9087a) (w 0x2072392c8270fc5 0x1bec0dc46938d26 0x1b1610b86c48373 0x1c5a39cc03d1375)) (q (w 0xb6c33f4745807a 0x1ebc02f4761880e 0x1e56140879c8edf 0x196a3d2c58f0bc1) (w 0x1ebc3d247a79052 0x1f5e304864e8fab 0x48c39f83bd0081 0x106102842f0e0e))) (q (q (w 0x47c40e89190fb1 0x10bc0ec804109de 0xd3c236801f07d6 0xb44140826d069a) (w 0x81422b8391064e 0x1f540b5879c8083 0x1b123eac1bd01f2 0x1c1c49b86cd10da)) (q (w 0x16b42f046c58dce 0x1f861f786e68fb3 0x1fc638381d110d9 0xd020b5c0f902d5) (w 0x14344dd83990946 0xd0626f82ff0fc6 0x14361ca89e30725 0x208a3d8c2030f61)))))))))) (q (q (q (w 0xd061a081250a56 0x14ae1cc83070769 0x17c14086930c8d 0x1a4e11081230f3a) (w 0x93408d87770f81 0xa743d7823501f6 0x17e415e86930bc6 0x16041a78095013e)) (q (w 0x10f424b81bd0faa 0x13fa349c3890f52 0xfac00f80991042 0x494236834d069e) (w 0xe5c19380410502 0x91a020c205072a 0x1b6409c8571057a 0x15bc135857b0e0e))) (q (q (w 0x3bc07a87af00be 0x1f5c3ea86930082 0x10f424b8471037a 0x17a020c3890f52) (w 0x158432380fb097e 0xc3418883330cfe 0xc362c080f5072e 0x3bc07a876f0af5)) (q (w 0xc341988761072e 0xcce19b87e0861b 0x1063ea830d0081 0x182c2c080f50681) (w 0xfc442a430d8fae 0x140427687f10522 0x9b41b6837109be 0x523)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(32,76470756741625148468871255),(35,7305671852795540676743),(37,1139508023846518929),(46,17614238573116594006839822205619388460),(47,1139537711398584407),(51,76776124715049962888233047),(52,270245118056210477),(53,56631426015279),(60,22542404427784),(61,7674566190327542120583),(65,1076484019960012960),(68,15089679871965743341574),(72,2213857015963320467462),(77,14647012062339038109700),(80,1153060599606190121),(81,277332120402588641210264829996),(92,2576145826151610068502152822824969),(93,53330475188249),(98,279256165937225769),(102,55617339931263975972741156),(104,1819524075560099884),(108,8191286718314249896081),(112,69825095983126),(116,67102135271651103980306577),(127,1153060608665845792),(134,225),(135,53330340872217),(136,548888),(137,224307217989731),(138,572025879535558743),(142,1955571067137462280200),(144,8301967182756507205777),(146,454889953395154949),(147,20771337609745775615891122542405337132),(150,10773348923201055662084),(151,722987208006830026910370938884),(153,11544101029),(154,12080971941),(155,12081004709),(161,463893304023654407),(163,144296838723706290810476723457673614475268),(164,10846928735012546469894),(165,30830818381368988665061396),(166,62568921720526574835605640),(168,101166009729078),(174,14905541226988136898592),(175,127007485976711),(177,563003284902903825),(178,69521425837986203972141206),(179,574473698252265855907775185030),(181,16979796029),(182,141303889002623),(186,62127776047141),(189,279808000370424893023302664236),(190,1958097),(191,8486511179190246408288),(192,1182079702824601934320332160512943456423944196),(193,55531914371117),(194,53330475032593),(195,128105722585257),(196,123707340431513),(202,14905541230839514701856),(205,1806001728584532012),(207,67627347927078),(209,17614319690372888063741565640026431525),(211,572019281996005414),(212,102266259734690),(213,92368641335345),(217,1139534413065117822),(220,729671110832668759),(222,9334809172561395114024),(224,11275640973),(226,1153060605646979234),(227,16980082848),(229,68726724984891),(233,30239925592079),(234,1153060600411398176),(235,16711614633),(240,68009752131199995640807559),(243,9408875429213506961558),(244,633902378470018916152197423266),(250,8781474434036165558417),(251,436883251869720593),(254,68723436593188),(255,391835709247488007),(271,14646976032994075500562),(283,99517145022617),(286,572008833883758630),(292,9371986435871232868518),(293,139099899183249),(306,136904701190297),(313,1837537925454864445),(314,6577184827),(315,53880298102834),(316,2271899778577775274351287710793772),(318,572019281995743291),(319,1148517422460141730),(328,1382800027553066606669886932570419252280401961),(329,103915996954786),(330,1139514621721690274),(331,139100905914530),(332,1157562001888608368),(335,860289795288826018),(345,105015642783906),(346,1148522920622260386),(347,140200551743650),(356,1139472833500913697),(367,1468220762757849094),(368,1468229558850871302),(373,571987392802971689),(374,12027736546106338050089),(375,16711999696),(376,62128782958640),(378,563017031214809165),(379,14905446622258098716704),(382,1013431975841890449),(383,15053020595190753755202),(384,62126567923729),(385,206),(390,25257847216033352148249076668658450473),(391,5839134799),(394,62129655373895),(396,3318039),(399,17114833121),(400,1044949476048052359),(401,1121527164670107745),(402,139654017376430),(403,62126433837088),(405,16040902799),(409,508962289740259369),(417,140752589668559),(428,9334899240153613991983),(435,172882219891452806027369281111040375070740),(446,262474118076930293647676858374),(451,5152286693895594611872493982589064),(464,144296838723706290810587421937615168020501),(465,1153045214564450385),(466,140752589545632),(469,1121500773102297223),(470,549499084701319205),(483,1153058409375146137),(494,56630687506439),(499,123616465476724470424158212),(500,1153047960591761510),(509,13429734148748914294828),(510,13429788193593777471564),(511,13429788191944442740780),(512,1941676),(521,13503521126143398363182),(522,13503584176538181550126),(525,17114587236),(527,139654017630414),(528,1153061707775983790),(529,139654017433774),(533,53882311630898),(545,1040432131317506100),(546,2150098843603716468584700197396484),(548,563017031214735452),(553,69825297096763),(554,14905536733288342437946),(556,4612176966318350024741),(557,563017580165218365),(558,10268893238),(563,10872946841),(564,454892702778204165),(567,572025878461669447),(579,1153061707239112815),(589,69827377684559),(590,47833453879321),(591,1769950938648330244),(592,1787965337157812228),(593,436871705521209361),(594,1769972931565568044),(595,1823994134176776196),(596,262470492037476332793191841836),(597,1842008532686258180),(598,101167352160406),(601,3252489),(602,1892551),(603,3318025),(604,3350793),(605,3318029),(606,140202632208495),(607,139100368994464),(609,3318037),(612,454896551404675113),(613,69823015346208),(614,423386197420032007),(615,3252517),(616,2028404386586195586886435954900998),(617,3350821),(618,3186983),(620,3252519),(622,3350823),(624,1783483730447679532),(625,14499618272979467206722),(626,1819512527466643500),(627,1842030525603495980),(629,307041169708493862060008505410),(631,37480611392548597437677612),(634,1687715),(635,311998371138700355953962106924),(637,3252551),(638,3318087),(640,14942340130748496445506),(641,3579060193706555678737),(642,17614096554156082120619037040904036358),(643,1157565308946219104),(644,3285329),(645,3318097),(646,101553901355202208690978892),(649,3318109),(650,29140078297108),(651,38387896282777701094899756),(652,32040076413534073967444034),(653,262463237744553761983627837444),(654,391835709717291015),(656,982950687764386498554651525143),(658,68727664844845),(659,1097835),(660,5839020087),(661,3726679202635886919712),(662,77380586971763854862098473),(666,11275386920),(669,1097828),(670,138550747259004),(671,17046749310),(672,1097840),(673,1097814),(674,12214911030),(676,60480388161616),(677,9664774160),(681,10805075984),(687,549495784153169959),(692,262473816915476624306270896153),(697,15053034108739421585474),(703,4685936904520669257750),(708,136904768413865),(710,307042076661112988414421516332),(712,69822142816288),(715,7674633757517434462344),(717,92919471218838),(719,1567320846287716433),(722,6641395388264651079732),(724,55528894341140),(725,572010485164728345),(728,34087612129297),(730,436871705521192977),(740,32989308690452),(752,1327257),(757,1491011),(763,8389492795),(772,7584178217),(781,17614360255194815450199064448174727207),(789,262474118076966323544475885574),(796,55617339782623201728381015),(802,9408979015302531793041),(808,26391030702085),(810,16644685944),(812,876594),(814,92365486620705),(821,56631359103055),(822,153825244188264195403621432399191617994761),(823,69827377741886),(824,15436136550),(825,572024230469492798),(826,572019281391763503),(827,4169202873980745326600),(828,34088551882774),(829,454888304127713285),(830,55528894382125),(831,60480052568134),(832,12950091770787864870978),(833,833250051756556328),(834,140204713124072),(835,140754199847065),(836,140200082071702),(837,7305658333200229924999),(838,6711681057),(839,1002769819274691912755181092930),(840,30240126828564),(842,6778413092),(843,17181941941),(844,10268885128),(845,21103786607840337574906942082263777312),(846,16644096120),(847,16980050101),(848,7010591510958125162646),(849,15503581319),(850,1044936279962443929),(851,98966785171508),(852,69825498669118),(853,572019281996005438),(854,1035926878865449012),(855,10268893270),(856,100616186830999),(857,127005875118215),(858,563012082607030325),(859,32989040254996),(860,104465954168995),(861,62126568054816),(862,69827377725500),(863,1121498015665127448),(864,69822679744544),(865,17046904958),(866,67128305961897281246620314372120420393),(867,76775054583194764662980750),(868,136904768413849),(869,62128917020689),(870,279807395833728110513388732462),(871,69825498636358),(872,2271904730338006202848682145497134),(873,90712930852902),(874,4685936918815998140457),(875,34088551882790),(877,68727664902197),(878,454892702644117542),(879,1148557008704381090),(880,32989040255012),(881,274749817195208742),(882,47832917008403),(883,62129655382057),(884,56631627259945),(885,69822679785510),(886,100063947628598),(887,68723637919776),(888,563003283896442905),(889,68723033899040),(890,563003283292422169),(891,30240126844950),(892,68727664943149),(893,10134208599),(894,508960090515308561),(895,95119098388615),(896,38085258972461381534007340),(897,56628540219439),(898,68726725320764),(899,508962286787174438),(900,12349513901),(901,53332622835737),(902,1121499673590669476),(903,9445872446271587672112),(904,69825297104947),(905,247720521641435143),(906,14905478176593353826336),(907,238708374114467845),(908,14905541237437054664757),(909,12617654412),(910,140204444147865),(911,136904768413877),(912,32988100558865),(913,140203706269879),(914,307041170003655282986045685796),(915,1687638),(916,1144006670839177256),(917,2089183),(918,62126433763345),(919,98530332310453589293457414),(920,101166412464281),(921,136900540367001),(922,508963386433019940),(923,9408668240540165488790),(924,123615875086324775648419849),(925,15034073184),(926,59380406312996),(927,486444288650321940),(928,7674638264415596716168),(929,572024230469492830),(930,238713322386694149),(931,101167217885346),(932,140754602959038),(933,60480052568102),(934,21104030009139818081447655068085469228),(935,16711999672),(936,828754151395762311),(937,572019281996062758),(938,69827377872990),(939,563017031214735420),(940,105011884302430),(941,12349513789),(942,8781474434586324025489),(943,1040435979876753583),(944,508963389520404559),(945,572025879736934494),(946,69827377856604),(947,1040432681274491015),(948,1148544912465641617),(949,936845490254913671),(950,101167352111254),(952,1843409),(953,572019282331623472),(954,140202632265839),(956,855785096552431751),(957,56631627399206),(958,1071978770998018193),(959,1134986279256465449),(960,1819512527802261548),(961,12349513891),(962,136901479891097),(963,69827377872958),(964,16979435581),(965,139103321890984),(966,140200014946457),(967,68726724976693),(968,16711606441),(969,10201645080),(970,103910627254313),(971,12080693300),(972,54429382639636),(973,32040076413534074168787010),(974,55529364168745),(975,262473816140686350512724017158),(976,2150098844208105591415721020260358),(977,12349513896),(978,12080848948),(979,17046528094),(980,2097405),(981,62126567981073),(982,828762948092838038),(983,16980025504),(984,22542404493329),(985,508929300297359377),(986,4612194978515151822873),(987,4612194980714644938793),(988,12683968544),(989,103365368651936),(990,508960090381459488),(991,1941669),(993,99512312578089),(994,4685981958111746252841),(995,123314603042287727034376258),(996,1000287592003346619396503273478),(997,8275537589216073184804686313168962),(998,139653077934206),(999,508967237811044429),(1000,454892702778163205),(1001,1139514067401703472),(1002,76470756885751331929464919),(1003,876585),(1004,1253488),(1005,68727060406304),(1006,47832447229959),(1007,34088551653395),(1009,37480611536681379444654146),(1010,1139514067401949232),(1011,68727060865122),(1012,572019281996062790),(1013,69822679752751),(1014,252559716987521837668862312452),(1015,1139511872942620834),(1017,1143983581833216036),(1018,68726255394893),(1019,16912359491),(1020,16912310332),(1021,572025879736918076),(1022,69827176046639),(1023,8389484636),(1024,68725651243067),(1025,391843405828792327),(1026,277330608654923736974124138512),(1027,2435204416456364179460),(1029,7181475876),(1030,262462330902642123870004674578),(1031,30239858483222),(1032,68725651120160),(1033,8389361723),(1035,4685909895568966672416),(1036,88859848212345678522023959),(1037,56631627227183),(1038,59380540940324),(1039,463924644199129120),(1040,7248601189),(1042,1513271053555212304),(1043,55531578957860),(1044,8523702366),(1045,8523595835),(1046,1076416942568824873),(1047,56631627014151),(1049,572024229395554336),(1050,69827377455136),(1051,2435204417556077133828),(1052,9408974521052444737726),(1054,572024229395554366),(1055,876645),(1056,69826370846779),(1057,1819512527466668073),(1058,16980025508),(1059,69822209974304),(1060,38085074311363111413989420),(1061,68723436609568),(1062,2576128491365168170659189658861612),(1063,6913040420),(1064,563017029805285453),(1065,69827377741879),(1067,122408425186410819356295234),(1068,119688342092277903713206338),(1069,1148557009912430780),(1070,140754602614879),(1071,68726725247029),(1072,743156063674769425),(1073,1687664),(1074,68726725247067),(1075,68722698330144),(1076,67623992074276),(1077,127005942538415),(1078,1819512527668027438),(1080,833265443577184296),(1081,463926291117498400),(1082,1468220762757849127),(1083,8214625979663433999105997542727700),(1084,56628540227631),(1085,7248584771),(1086,32988368994321),(1087,77075810226506685622853794),(1088,139104932864184),(1089,563012083211083824),(1090,68727060865084),(1092,68727060865077),(1093,508966138030718993),(1094,62128917282833),(1095,101165808427143),(1096,572025879736918108),(1097,100616589467688),(1098,68727060881509),(1099,436899747497435168),(1100,563003285842878496),(1101,454893802491289620),(1102,563012082606710825),(1103,53327991848980),(1104,508960090515251217),(1105,123709957996689),(1106,140203303690447),(1107,69825498636355),(1108,123709957603409),(1109,8523726907),(1110,55529833930793),(1111,101166412406934),(1112,855784546662424726),(1113,15101206691),(1114,16711491737),(1115,140754602811582),(1116,139100838690961),(1117,17181909223),(1118,123153825849411),(1119,68723033915428),(1120,1843360),(1121,8560050433308336906277),(1123,140204444549345),(1124,572025879736934455),(1125,17181712606),(1126,6308945987),(1127,391847256133115929),(1128,572025878663061559),(1129,87971199107207),(1130,15101190304),(1131,69823015346224),(1132,15101313232),(1133,69822679760918),(1134,69822679785494),(1135,572004985123282969),(1136,69826572509251),(1138,62129789599785),(1139,123709957603473),(1141,140200014823574),(1142,68723637919792),(1143,140204713124024),(1144,140204713017569),(1145,15101313184),(1146,1842030525804879918),(1148,828755250907390102),(1149,68723637968928),(1150,103366375415977),(1151,140200014692391),(1152,9408663718793965224006),(1153,53330475089945),(1154,68727060865060),(1155,88859848212345678522023942),(1156,144128933447737351),(1157,13825671192),(1158,140754199961781),(1160,51682885427225),(1161,21103786607833989681147122324424671236),(1162,563000534513369133),(1163,47832447205383),(1165,139095805009937),(1166,140752589160593),(1167,47833453633555),(1168,139100503318697),(1169,828762948495523990),(1170,828762948495548566),(1171,391843405828882440),(1172,1687652),(1173,51682885181459),(1174,311992929976338370547801489474),(1175,47832447107091),(1176,110621361574200783258705973),(1177,563012082741321764),(1178,88859848225856477404135430),(1179,62127776063527),(1180,32988368936977),(1181,69826371084375),(1182,572017629976780822),(1183,2576128491667288936085707345477676),(1184,62126098341920),(1185,53332622811168),(1186,163424407381515613988601249796),(1187,18611342099260499994968268333337944110),(1188,92364748529701),(1190,885524789128048197636),(1191,19948751844240868136501252),(1192,262460819745340580137078677510),(1194,262474421489161483201370275844),(1196,454892702778335252),(1197,10847144917140509089798),(1198,572024230469533775),(1199,486444289187291157),(1200,14646894947307175854084),(1201,17614319611137471145937248689284505606),(1202,76471605571119701638324386),(1203,119687567288493311217205314),(1204,13503521126143398363185),(1205,572025879736934462),(1206,10847144930335655264275),(1208,32040297760945562395926534),(1209,463904850171043881),(1210,855785096552456327),(1211,4686036006804967432240),(1212,463901001410486280),(1213,56630687752199),(1214,17613609726801645310645872814238875652),(1215,309519165997544756919495245870),(1216,3800421122591875735577),(1217,2535563670948496279326199804018734),(1218,3800484172986658979881),(1219,216195324652494865),(1220,508967237542346769),(1221,123157584470112),(1223,7010591510957722370072),(1224,824258248953757720),(1225,68727060545581),(1226,51682885427219),(1227,572024230469156911),(1228,1010196855158174857030877593632),(1229,69827377856572),(1230,572017632325853239),(1231,144295842390971137499199861702962712723460),(1232,572010484828921881),(1233,100617461989529),(1234,69827176136751),(1235,572019282331172911),(1236,262473513614020486333089488900),(1237,55314591999050906608640024),(1238,136351724003448),(1239,1144041864204501158),(1240,463904850170945558),(1241,1652879341253935148),(1243,68726725271643),(1244,1327111),(1245,15089828501747556081668),(1246,140204713124028),(1247,62129789599789),(1248,2150158270771006118243477641109550),(1249,391843406298685460),(1250,136354543165560),(1251,572024230469533743),(1252,463924093772226582),(1253,8191210156570828718221),(1254,62129655373872),(1255,1148554259522642040),(1256,140204377366648),(1257,69826572550191),(1258,13355434071),(1260,2150158273491163044391430960373764),(1261,9408875427564709216406),(1262,2576128481994812368921111155761158),(1263,140752589545625),(1264,139648245620862),(1266,508960090381033489),(1267,62126433706001),(1268,9150233644884560412697),(1269,4685981953712290521136),(1270,17181958369),(1272,62128917037073),(1273,7674777876553801015432),(1274,88255274419400942389723140),(1275,62129655521297),(1277,62128917299217),(1278,2292174746032384111998074867736582),(1279,140754468323490),(1281,436900846203306001),(1282,22541666254865),(1283,262463237855265752722788368388),(1284,8560329672983143260247),(1286,8301971678658546483336),(1288,270245118056177705),(1289,1139514621721690279),(1290,38387564236863727164506116),(1291,76471347307691622092054690),(1292,311994441502579288907440308268),(1293,238718270792957957),(1294,139650258886782),(1296,247607957310054215329660420102),(1297,1824013929413140486),(1298,98966315393076),(1299,92917927378968),(1301,29139474219027),(1302,122106193763037304974647328),(1305,51682885181447),(1307,101167352012950),(1308,104465954168855),(1313,15101313169),(1315,69825498636310),(1316,100615515725848),(1317,123709957210128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737339,get4 s2737339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b42ea85530f5d 0xc9c14882d08683 0xc3448d8341040a 0x6f43eb83710faa) (w 0xa4622b804106da 0x1b1426fc7af0add 0xa4407780f5071e 0xc3448d83410a02)) (q (w 0x6f43eb87d508ae 0x106020836d06e2 0x46c09188450bc5 0xa44413852a8523) (w 0x104199858101ea 0x205a020c1bd0faa 0x4140e3429186e6 0x176c14484a4861b))) (q (q (w 0x3ec15887af09e2 0x11c431b834f013e 0x1ebc2ed433384da 0xdb4280886d01f6) (w 0x76418685790666 0x11b419883eb085e 0xc9c16882810fa6 0x156410286050c6e)) (q (w 0x6f4346863b1236 0xe243d4843d092e 0x1a341cc430d8082 0xc3419b86e70612) (w 0x1060de80410c76 0x6f623c81d90825 0x92c03f81e30ef9 0x3041a8803505b2)))) (q (q (q (w 0x292186c34500ca 0xd1418140a58432 0xd060b083cc8667 0x1392209c4051275) (w 0xa9425384d1107e 0xb3400881cd035a 0x85435b822705a6 0x21b443e882489a3)) (q (w 0x131c18c84a50a12 0x164c23344c5898a 0x95405588f8898f 0x5ac26844c7898e) (w 0x1040b48215099a 0x5ae4ca80b30222 0x6e4398825b0b1d 0x5ae020816b01f2))) (q (q (w 0x289c12a86b10195 0x6e605985ad0bf2 0x32c12a81050aa1 0xd3c04a8057018e) (w 0x5ac1cb81b9067a 0x1bec06340cb8082 0x32c077804100ae 0xf7c1f085488197)) (q (w 0x127c26e896c820b 0x1f7449885310a72 0x1c941d7812b0752 0x119a0b5c7e30612) (w 0x3e4216816b0b42 0x4143ec87e30612 0x444020816908ae 0xdb41b883730166))))) (q (q (q (q (w 0x1c52082c3990196 0x119a0b5c50110da 0x3e44a0816b0b4e 0x2cc08887d9066e) (w 0x32c1b68371020a 0xa943668432820b 0x31a0dcc2c70552 0x1a340dc823f012a)) (q (w 0x854059811100ae 0x4141c787d901de 0x32c1b683710082 0x1cc412d86a68197) (w 0x32e065804101f2 0x10406580f9098d 0x10b418487e28197 0x23c04684aa820b))) (q (q (w 0x9562cb824a8373 0xee41dd86e3085d 0x1604139834d0876 0xa2423684e707d6) (w 0xe5426882810506 0x17ac0208169132a 0x21e44bd857d08e2 0x17c11c82150af6)) (q (w 0x27ca139c0cb0442 0x3ec02a84c7868a 0x10cc48d81f10a8e 0x1f8c184890b0b02) (w 0x13362be84570732 0x13342c0833702d5 0x21e4139837106da 0x17ac020857d0af6)))) (q (q (q (w 0x88402f82150472 0x157c1a8416b8196 0x129c1a7836d08aa 0xaa415288030fda) (w 0x304120808f011a 0x5ac04f889f119e 0x17ac020816908ae 0x5ae10a823908e2)) (q (w 0x4e404a89d50d15 0xb1436b834f0f26 0x1044ca80550122 0x15ec4bd80f70a8e) (w 0x88402f816b01ea 0x10740f742738196 0xa8c485820d00c6 0x24bc372824b0272))) (q (q (w 0xe3c2c082c90122 0x15ec2a3897b04e6 0x5ac07a80f70ad6 0x32c020822100be) (w 0x5ae07d87ae8123 0x15bc2c0891b0a8e 0x201a139c0910196 0x3411c85eb132a)) (q (w 0x1c9408d82348593 0xa7431d864f08ae 0xb4c1dd818288ab 0xce44a389710952) (w 0x3ec2b084550732 0x178c14e863b038e 0xd440e882a50c9e 0x17ac403892f0fbe)))))) (q (q (q (q (q (w 0xb241b68371001a 0x27c44f80c11006 0x115611c809104e6 0x153c07d830d0605) (w 0x4141cc44cd8b1e 0x1f1c1de89be820b 0x13542ae896d094a 0x12c425784b901f6)) (q (w 0x133414e8043038e 0x1f7c1a881d1054a 0x115448d8807125e 0x34164836b06da) (w 0x27c44f80c11006 0x17ac020816904e6 0x137a139c0910472 0x24413980ef01ea))) (q (q (w 0x13f426d40918196 0x17c0b6869684e7 0x11fc1a683bd0af6 0x161c1b982ab047a) (w 0x32c0488389087a 0x21b403482d2847b 0xaa425387ed028e 0x233c04682411442)) (q (w 0x8e42f582150ad2 0x1a5a034c09f01ea 0x1a42f482c9892e 0x30432d8803001a) (w 0x3d404f889f1342 0xe2421e8091047a 0x932034c04102d2 0x88c40e40918272)))) (q (q (q (w 0x88e214842505a6 0x10ec11189ab11d5 0xd3c04a85790752 0x160419884eb06ae) (w 0x15f4088804108ae 0x17c2bd80690ae2 0xe5c4a180cb0442 0x29421d423d872a)) (q (w 0xab41dc801f098a 0x1aa449d834f069a 0xe5c08884eb06ae 0x20ac40b8943072a) (w 0x654202868e803f 0x8f42c38817003e 0x88402f857b1286 0x15f4088806908ae))) (q (q (w 0x21fc14a401f8196 0x1fba052c24f0536 0x93c4c7423d8d42 0x15c44908040884b) (w 0x32c00f856f00d2 0x24dc0448572803f 0xb42044c399085a 0x13740a481f903a2)) (q (w 0x15e2044c0890f8e 0x5a416e80890e96 0xdb41b8857d0222 0xf1400e808888ab) (w 0x17c2bd845506a2 0x15f4088804102d2 0x1c8c201836d06e2 0x1a42b8836b0b02))))) (q (q (q (q (w 0x32c00f83730b0e 0x32c2b880411322 0xe14485401f80d2 0x15c437d82bd13b6) (w 0x17c00f80ef00d2 0xb1c38740898196 0x161c2c084970d56 0x10f402f857b0112)) (q (w 0x226065801f0712 0x161c15e8a4913b5 0x17c044836b06e6 0x15c400f80ef1242) (w 0x7e03480cb0082 0x17e2044c08f129d 0xe14431445580d2 0xaf43a584030912))) (q (q (w 0x25415e80910c76 0x95222ac455069e 0x1542c9825581f6 0xcbc03480410aa2) (w 0x11a257c3971236 0x88c21d404782aa 0x14ea0aac3a90e96 0x2440aa8559008e)) (q (w 0xb6415e84eb06ae 0xcc448d804108ae 0x250c466834d012a 0xe5c1ca834f095e) (w 0xf8c47f83c0808f 0x254257804707c2 0x276a023c455069e 0x246c2a780fb0e56)))) (q (q (q (w 0xd3c15e80950bc6 0x17c03480470ba6 0x4ac1d940478196 0x12ac29783fc8123) (w 0x26431d83a90122 0x23344a1834f013a 0x9520aac457003e 0x16dc2b3822380aa)) (q (w 0xcf427583570e86 0x10422b866b02aa 0xe5c1978943119a 0x20920aac7a7072a) (w 0x203428881831272 0x1c3a12ac43b043e 0x1a6c35584970586 0x5542f482910bc6))) (q (q (w 0xe2421e80470f4e 0x11e4a18397119a 0x191c19e82230ab5 0x168c1cb832f0082) (w 0x11e065805f008e 0x26ec00787991031 0x55605e80c30696 0xb0e1b683710fc5)) (q (w 0xff61b683710209 0xf9a0aac4dd02a9 0x5560aa808f011a 0x5541b687c707f9) (w 0xc24410863a88ab 0x12be02384570586 0x15820aac15505fd 0x55419c85ad0446))))))) (q (q (q (q (q (q (w 0x5a42578399065e 0xdb41b880690082 0x193c305801f008e 0x208439185f082ab) (w 0xdac1cc82c30612 0x11c0aa84550806 0x1040b48069003e 0x140417b422388ae)) (q (w 0x88c17bc3370852 0x5a422b84550812 0xdb41b880690082 0x88e0aa801f008e) (w 0x86406080890179 0xefc32c834b05ba 0x246c11183e107c6 0x7c023804102d2))) (q (q (w 0x53c3ae408982aa 0xc2441086408447 0x196c22b83990586 0x115420482f706e6) (w 0x5a422b80890cb6 0xdc41b980690082 0x55400f804706da 0xaf43ba83be8113)) (q (w 0xb542f582d70c22 0x3ec025807e82ab 0xff4025c32f00aa 0xcac2f1891b0a9e) (w 0x163c15e84890806 0x2242e985e90bbe 0x1a4020845702aa 0xdcc1b580cb00be)))) (q (q (q (w 0x12c0824089808e 0xcac323891b0ab6 0x193415e84890806 0x17cc32186070b46) (w 0xdcc1b8836d0112 0x115c02f804706d6 0x11e03480cb0082 0x2542fc82bd1161)) (q (w 0x1040348047069e 0x246c0b585508097 0x12e02380690096 0x1db40a88a170e6d) (w 0xd3c04a804b049e 0x12e0208069008e 0xab41dc82550be1 0xd5c354893b069a))) (q (q (w 0x17fc148882b09d6 0xe544a1839700d2 0x12c3d3834f0132 0x7c22b80470442) (w 0x1a8450982448113 0x93c14080bb0546 0x41624b846a8197 0x5461c4843d0196)) (q (w 0xa44202893b09d5 0x2540a885ff0112 0xe5c1ca8943069e 0x10422b804b0f4e) (w 0x12e023801f00d2 0xeba044c29d008d 0x5461d4846d07d6 0x22603485f10112))))) (q (q (q (q (w 0x29405d82a30d71 0x22447e824f0502 0x22600f8041008e 0x17fc50e80cb11f9) (w 0x10402583730112 0x12e023801f00d2 0x2334453836b02a9 0x19142a8404b8096)) (q (w 0x12c2f985f91236 0x12e03480410b26 0xb22034c00f0769 0x11c1c4843d0096) (w 0x3d402080471242 0x22ac30d401f803e 0xb4c03681788083 0x143c0db81b5067e))) (q (q (w 0xc1c18784e30b1a 0x81449d877311ca 0xfa42ee4047880a 0x115c326848d0142) (w 0x1b6489866c8097 0x1782044c78b0bb9 0xc0419f40a18b16 0x140427180d10a1e)) (q (w 0x10bc21883f107de 0x6ac08188c0814b 0x1744202893b014a 0x16f42e18761063e) (w 0x7c2e085cb0b8e 0x2352065c0a10ada 0x10e403541558206 0xfac3ca846c82d7)))) (q (q (q (w 0x18942ec817f04ab 0x54614e815082ff 0x7c065862502fe 0xfc41f7804082ff) (w 0x1dcc3f4874b1276 0x1f5c10285e90d5a 0x18ec37480ca8083 0xb0c3c585e28587)) (q (w 0x54402042c382fe 0x5fc3d4848d0dd2 0x1902020c0cb0586 0xb0c0208605008e) (w 0x115c3eb87a9091a 0x1060bf80cb003e 0xc0a023c0af0499 0x2c3b8832105ca))) (q (q (w 0x2e403640cb8b46 0x48c38381790072 0x224102812511be 0x18d402580cb0af6) (w 0x181c2e2843d07b6 0x10431386470c86 0x86424f4041803e 0x11d40a4843b09ae)) (q (w 0xfbc282404b80d6 0x1782036c42d126e 0x2e600f80898b3a 0x24f2065c01f0aee) (w 0x2542cd417f8696 0xb0e08086c311ba 0x5fe3f4817f0d55 0x40411b42c9880a)))))) (q (q (q (q (q (w 0xbde15585e905ab 0x3bc08587ab0acd 0x42e33185e9046e 0xb542f186ad02fd) (w 0xc7c16182f70216 0xefa085c0cb0082 0x11ec23f84350696 0x190420282ab127a)) (q (w 0x32c085831f0c76 0x5fe18f85868217 0xfac41042378556 0xb242c342c391e2) (w 0x15e42c082370586 0x17fa085c0cb0216 0x32c020831f0312 0x5fe065817f0216))) (q (q (w 0xecc4a881ad0ee5 0x1d2c49d82dd0d9a 0x17d420287e90ec2 0x62411bc3a90bf2) (w 0xb260b482a7055a 0xb741b588a900d9 0x1d84080874b1276 0x17d420287e90d56)) (q (w 0x5a416481890bf2 0xb240c485f08593 0xecc094856e8313 0xa9c156842512a2) (w 0x15c42be81690546 0xb3c3c487728593 0x3bc08185470412 0xb24355836b073e)))) (q (q (q (w 0x24ec16e806d065e 0x5a43f487610e96 0x10141d4857d0222 0x1b34100877280db) (w 0x1d2c49d82dd12a2 0xa9c20287e90ec2 0x1b42c042c9855a 0x42c0bf81890af2)) (q (w 0x1b606581110082 0x27c155857f0939 0xb7421b89628197 0xa9c3a5867f08f2) (w 0xef41a6410b855a 0x254404785a882ff 0x1d2c33f82dd0096 0xab415383a908ee))) (q (q (w 0x93c4c5823c8313 0x26428d423d8b3a 0xd3c208867d105e 0x11a423f882b0e22) (w 0xae44b242cf8e22 0x164a11ec59d047a 0x4a41d941b38366 0xd3c04c84a701a2)) (q (w 0x42c0bf83c305ba 0x2441d480cb1052 0x5fe41482ce8217 0x1e04046808f094d) (w 0x854162867d0452 0x2512167c97b0ad2 0xb563a5867f05ba 0x1c27982750561))))) (q (q (q (q (w 0x27416e8352800f 0x18cc1c2873a84eb 0xc8625e82d485ef 0x1ac319860305ee) (w 0x24ac04885ef0752 0x180c31482cf0752 0x864046887685ef 0xcac04882d48657)) (q (w 0x19fc16e814909b6 0x5261d4806b0e96 0x100c244836b05ed 0x18a430182cf0292) (w 0x17620a4c2a30c66 0x5a40a482f782a2 0x233c17b4149803e 0x88c14b42f7803e))) (q (q (w 0xb340f880ef1172 0x129c201886d0596 0x180c0b4892b05aa 0xc042ab859d0c52) (w 0xc82111c5ef0c5a 0x13da190c5ef0c06 0x10ec114827106b6 0x864046808b0cfa)) (q (w 0x88c1b583210132 0x18a41d4816908ae 0x22e1d480910c66 0x9d416a836b0979) (w 0x5a404580050002 0x22e2f786330c06 0x7e420482970fc9 0xbdc2ce808b0392)))) (q (q (q (w 0x1762045c01f0c5a 0xbdc2f7808b047a 0x196a045c01f0292 0x1b404582cf063e) (w 0x17a20a4c5290082 0x22c0a4831f02a2 0x1a0a4c06d0082 0xcac3e440078752)) (q (w 0xea40358007011a 0xc7c4dc80910cb6 0x22c0a481b30752 0x23c2003c06d0082) (w 0x246308887b07d6 0x7c22b81510b49 0x22c0488149000e 0xb52003c06d0082))) (q (q (w 0x234047875d0806 0xa5c3cf814f041a 0x10020a4c1690502 0x546236853f0dfe) (w 0x54414b81c90291 0x16dc32d80911372 0xc042b388cf0bfe 0x104045831f0cc6)) (q (w 0x159a048c00700da 0xb0c33183011486 0x17a20a8c91106d6 0x54418f85ff1242) (w 0x10404580070122 0xc7c320400780da 0x1e00f80070c4a 0x155c40d814908d5)))))))) (q (q (q (q (q (q (q (w 0x24ec18082dd014a 0x101416487610fd2 0x167431684970bde 0x7c21e86030c52) (w 0x22e065847102d2 0x32c32781890215 0x4ac02540918752 0x1d2c405882905ba)) (q (w 0x24420282c90fd2 0x182a025c3a90196 0x3c42b0409191c2 0x193c1408149059a) (w 0x42e0e385f90b5a 0x71c2b081f5052d 0x4e400b80c101e2 0xb7416a877b0806))) (q (q (w 0x42c0028001013a 0x42e2fc85ad02d2 0x206c16880f11495 0x52407e810a8293) (w 0x5fc1b5808b0196 0x22e04881690096 0x19f4052881b12a1 0x210416e843707ca)) (q (w 0x10143f486730e96 0x5fc1bc83770116 0x32c0b4801f0096 0x25d4005404b8122) (w 0x22e2d685e3049e 0x177c12789750a4d 0xab411b808b0592 0x32c0b482a3054e)))) (q (q (q (w 0x24842f1408b8122 0x206c4fe410b8bf2 0x210416e83e5014a 0x1fa4339893b0e96) (w 0x22c08584050ec2 0x32c0b4801f0096 0xc3420f404b8122 0x69c3ae836b0696)) (q (w 0x8244a88559078a 0x11c416981f10402 0x32c2f886370b42 0xab4153863b080a) (w 0x1f419489ca8117 0x1d74031832f083e 0xb1c2ac8431041a 0xa5c0a7808b01e2))) (q (q (w 0x168423881690502 0x18ec20280cb0be2 0x189407e81c70546 0x10403680070096) (w 0x239c2ac407d803e 0x1f4355830106d6 0xf7400f862501fa 0x1c020804b0c76)) (q (w 0x168c2f0400780da 0x43431340418af6 0x1e003801f0097 0x3ec08d87b10aad) (w 0x15dc02f84bf108a 0x7c00385c10172 0x1c05c805e80db 0x136c18a8a2280fb))))) (q (q (q (q (w 0x34403896d093a 0xfac4e180c11006 0x1ebc283846d01de 0x180c00383b70c66) (w 0x1a5c14e822102d2 0x1a7c12d8577013e 0x1b403e89210bde 0x1f434b816d003e)) (q (w 0xc7c033406d887a 0x1b4003801f087a 0x11b43df8234803f 0x2c351829480cf) (w 0x584023406d80ce 0x1b408b8844808f 0x19a003c01f000e 0x1efc42d401f853a))) (q (q (w 0x177a033c1e90e1a 0x4ec4be406d8db6 0x22e0cf847a80fb 0x36060800d0179) (w 0x219a052c2dd0939 0x204c27040b983f6 0x14c2a540cb9022 0x2842067c0cf111e)) (q (w 0xd7c17f410b851e 0xdcc2d589430277 0x13c4158844b1066 0x52607a84e7094a) (w 0x30400b80190785 0x203c1684151905e 0x86c00b851a82db 0x8fc121800d0182)))) (q (q (q (w 0xffa00bc7df02da 0x1f3a0bfc4e70a5e 0x11344bf4189866e 0x1f0c2df419f889e) (w 0x71e00385d68367 0x47c40e81b102e5 0x726155847a823f 0x62c0b380510425)) (q (w 0x46408b8009033a 0x22742d040518342 0x1e0a0f4c5ad0317 0x117451b41f584be) (w 0x84e004854504b2 0x142111c9730a69 0xedc028c26107b2 0x88c2d782130472))) (q (q (w 0x7d43cb82130556 0x1e5a109c5af0012 0x242d781f512e6 0x8de24584208447) (w 0x16ca11ec36108bd 0x88c15182370316 0x14fc1db85ad0342 0x16bc0fa87970426)) (q (w 0x162a0c5c0090ad6 0xedc11c818b00a2 0x1512028c5af0ad6 0x84c29f80510e3a) (w 0x1462b580090b5e 0x62e13083d50d49 0x22ec1e9848b135d 0x7a42d981a10232)))))) (q (q (q (q (q (w 0x1442d1818b0a6a 0x15ac2d781f50f2e 0x8d42c740518012 0x45c0c5c2810516) (w 0x7d6184851883d3 0x24f2109c68106f5 0x81444142238556 0x14ec442854084e3)) (q (w 0x150a0f4c00903d2 0x7a42d98295800e 0x1a72028c0510012 0xefa0f4c009052a) (w 0x16ca14ac3c110ea 0x8d2158c1e9110a 0x45c2c782b10502 0xed411287048563))) (q (q (w 0x7a42d983ed0562 0xb0e1af88648563 0x522158c2b10b41 0x220c142828d03b2) (w 0x81419389c305a2 0x1cfc2c787c301ea 0x1442d385950a6a 0x16cc15885a107da)) (q (w 0x150a0a4c00903d2 0x1a44fb894f0132 0x3d405e80c3002a 0x16841f680510b2a) (w 0x240f485b30562 0x1512034c14902d2 0x111c2db82531342 0x52603480090d0a)))) (q (q (q (w 0x152a0f4c05f0b31 0x7c4104818d00aa 0xac608c81170012 0xc9c2c583d905a6) (w 0x16cc0c580f500d2 0x8dc2db418b822e 0xb1e0d082a30556 0x8142c583d90561)) (q (w 0x5242cc42b180d2 0x2cc03483d303d2 0x1a416389028293 0x7a60c581490562) (w 0x13d2158c2b11205 0xd407d807f00ca 0xe5c060854b065e 0x8442cc837313f6))) (q (q (w 0x8dc12b80950b6e 0xac415186b9049a 0x62c0a481e90a8a 0x464004819d01ea) (w 0x1a602880690342 0xf2c1e788c70649 0x1a42ce81a10232 0x1e0c2c7414987a6)) (q (w 0x22cc1c1839c8317 0x5043a985b7091e 0x97412985350a8a 0x19c4034859d0316) (w 0x52611080090292 0x11020d0c28b0ff5 0x16dc24781e987b2 0x162c034859d0342))))) (q (q (q (q (w 0x16cc0a48797113a 0x123c4f641498012 0x5260a485a08343 0x524108c4910f51) (w 0x13d20a4c0690b3a 0x279c2a5810911aa 0x14408b82350502 0x45e034859d0012)) (q (w 0xa8c07e812109e9 0x242a280b1119e 0xbf427a41218166 0x42406b824d01be) (w 0x279c2a581210232 0x6940ce82a10516 0x1e5c02880690b3a 0x1a7400385b3022e))) (q (q (w 0x48415e80090292 0x14414589e70a96 0x45c3cb80070b66 0x167400481490d3a) (w 0xddc519410980d2 0x23c0468363094e 0x124c48e41198a26 0x152c2ce81038206)) (q (w 0xa2c034810913ce 0x1e5c00385b300a2 0x240a4869d022e 0x10ca004c0090a86) (w 0x2a034c33d040e 0x99402f41098012 0x4864db834c822f 0x201a0a4c08d093d)))) (q (q (q (w 0x8e42f586e5119e 0xea40358872833b 0x8de3b883a6834b 0x3dc3904265891e) (w 0xac612f82308543 0xac4163c1bf0265 0x97c4f088ae8563 0x75a158c5e90562)) (q (w 0x199c2f482c984ba 0xb561b08398859f 0x7043d9871b0acd 0x161c33185d10236) (w 0x199c16782c70562 0xb1e07787ba8563 0x1b8209ac2210269 0x28743d642cf8516))) (q (q (w 0x19a216ec5b704ae 0x17fc370828b08da 0x4dc0e181bf05ba 0xac409a82210236) (w 0x7b421141358cce 0x6dc0d882d2826f 0x23c143807c8387 0x1a44370810b011a)) (q (w 0xcfa0f6c2150482 0x10bc21883f312ce 0x13ec29b8511082a 0x5bc18982ed09fa) (w 0x24bc0e883510282 0x27c403819d1256 0x8140bc803d0072 0x27c0f686630f66))))))) (q (q (q (q (q (q (w 0x184408d80070cd2 0x5be09a86230cb6 0x2f409981bf058d 0x188c0b4809f02de) (w 0x118421a87f282df 0x25b404941bf8236 0x256c0008803124e 0x1e0425284c309ae)) (q (w 0x8fc15482a50482 0x46c3f941ed813e 0xfb433142418872 0x1c33486410563) (w 0xbde09a82dd8c46 0x6fc40e828d03d9 0xb3c320865b05ee 0x4d431180070cd2))) (q (q (w 0x9020b7c16f0236 0x19a4320816f0562 0x5be09a8623000e 0x82a0f6c11b0d29) (w 0x129c274809d1212 0xb340e684e5094a 0xa04163420b85a6 0x2122120c2cb05a2)) (q (w 0x81433142b183a2 0x7b60f68640858f 0x196c0b982b10481 0xa1447e85d10236) (w 0x5bc2ff8281051a 0x46c0f688bf0bd2 0x4d431180070cd2 0x1d1c50e89248483)))) (q (q (q (w 0x9040df42b1849e 0x4d431180070cd2 0xac20dfc13505ba 0xb1c2e842418b6e) (w 0x22fc2f48241037e 0x1c334811b03da 0x5bc2ff81350c46 0xd403c85d0826b)) (q (w 0x46c029856700ae 0x3e44f080c680a7 0x14e09a858700a6 0x1a2a03cc43508b5) (w 0x184363838703ba 0x41c447800a818f 0x5be44085b3026b 0x179a0dfc36b10a5))) (q (q (w 0x234c3cb41dd8422 0x1ea20f6ca25020e 0xac62f382418916 0x3d42f181d50bcd) (w 0xb1e057810883ab 0x18417980fb0d8d 0xcbc2a787970092 0x178c2b7870b13f6)) (q (w 0xdcc16882a30bb2 0xb1c0ea843f0bae 0x15bc0ee85d901ea 0x81415885e904c6) (w 0x1863d285b90bc6 0x69a0eac2ab0d55 0xb1c12241a786e6 0x69c09c86ab0546))))) (q (q (q (q (w 0x1d3c2ee81d50ba6 0x176415885e906e6 0x175c2f380611102 0x1ab44ce40618bc6) (w 0x175c08b81dd0bb2 0x179c03087910ba6 0x174a030c2b10bd2 0x86c03e41178556)) (q (w 0x86e07a839883bb 0x115c03081c70bc9 0x6f60de847c8563 0x1d540ec84531305) (w 0x2ea163c44b08fa 0x6bc16842dd8556 0xbf60d7801685ef 0x12140e281eb0901))) (q (q (w 0xc3615885e6838b 0x162045c4050115 0x166038806f0676 0x1be2e782610b09) (w 0xa7a038c08f0291 0x42a0a4c27b0376 0x1a42085c6f9086e 0x6ee38b808f001e)) (q (w 0xa7e1b482f906c9 0x16b218ac0070c1d 0x4242a040098012 0x7e410088488643) (w 0xcae20b8302864b 0x1b4219cc0ad0ecd 0x73c213831706aa 0x1fe4165847d08f6)))) (q (q (q (w 0x112c36d830908ae 0x1a620e7c28b0d7a 0x1360558321009a 0x256a18bc01906a1) (w 0x179a139c2e104e6 0xd5e2ed85e30fce 0x90c00680210339 0x67604f849d1386)) (q (w 0xd6e4b487eb1365 0xd9633781d90ea9 0x5fa033c48b00cd 0x84139417f87be) (w 0x28e1f080a284e7 0x28aa074c0fb01d1 0xaa40b64369811a 0x32e3ff80ca82db))) (q (q (w 0xbca163c829058d 0xf7c036438780ae 0xece146893880db 0x15ea15ac0090569) (w 0x9b411f43b5916a 0x124c1d2426f84de 0x17fc3f485f0874b 0xe9e07e83a68773)) (q (w 0x173a1e1c31308dd 0x75c2e743c5800e 0x97446f85e68797 0x1bc12b85fd0c42) (w 0x19a21e5c5cf0796 0xbba1e5c3cb0342 0x261432583cf8ee2 0x97c2fe85e70c7e)))))) (q (q (q (q (q (w 0x1984102816f04b2 0x26c4325416f8796 0x16141e5809f079e 0xf5631082ab02de) (w 0x50412182a30e91 0x19a424788bb0c96 0x161404f83cb07aa 0x12b20b7c62102de)) (q (w 0x14f42fe43d584a6 0x1ba431f43dd82de 0xf541e585e707c7 0x192c0b785fd07ba) (w 0x3cc2b2416f879e 0x65c152801681e7 0x5418b40178332 0x5360a683028333))) (q (q (w 0xc5e07c85b308cd 0xe2408289a10c41 0xb741408471087a 0x12a44bf823c820b) (w 0x1e1c142883d06b6 0x17ac1db81050896 0xaac35487eb0472 0xb7407a86c1035e)) (q (w 0x4144d08616820b 0x6be17282f2820b 0x8f605e87390185 0xdb417f87c705a9) (w 0x266a16ac99906e2 0xd92179c3f90306 0xb9c1a0435b86e6 0x176c44184030d5a)))) (q (q (q (w 0x16e42f182050f2e 0x17a415885e70f22 0x1be2158c5e5118e 0xe4422443418896) (w 0x76416882cb00f2 0xb0c2808537082a 0x8141f685d50bbe 0xe4618687f50622)) (q (w 0xfb4224807908c9 0x7640d183b080f3 0x1d5c1658435089a 0x81444183110396) (w 0x68e1f686e70fea 0x76419f80ef0f55 0xdfc2528511073e 0xbb418184f909f6))) (q (q (w 0xa34142832f0242 0x1e40d185190bb2 0x220c18884710722 0x175c37387f5040a) (w 0x17542ef830d07da 0xd7c1d385d880f3 0x269c19787f50952 0x17dc4ae88910dce)) (q (w 0x17a4249844b0682 0x17542ef843d00f2 0x81418683ed08ae 0xf4c158826280f3) (w 0x17740b481ed0e9e 0x22ea090c0790bca 0x17740908457092a 0x48618680790bca))))) (q (q (q (q (w 0x68e1e9832b0645 0x4840d181a10bb1 0x225403c85e50bba 0xb0c3e34079861a) (w 0x1e42ed412187da 0x240a0e5c5e30347 0x139c16a42b183f2 0xac407a88fb1326)) (q (w 0xb2e2ef85d500c2 0x1404f80930179 0x7e40cd84c10002 0x647d899305a2) (w 0x8240fc896109c1 0x3406088fb05a2 0x27c0e585df0002 0xb34030828d0ba6))) (q (q (w 0x17a40df88e68003 0x3bc078854f0342 0x174c16585d90002 0x19bc2f4400180c2) (w 0x161b580610342 0x43c886bb0b71 0x3c4473854e8003 0x2002c0050002)) (q (w 0x7b42b7800501de 0x231c08b85e88003 0x600083d90f22 0x178c00081a30b71) (w 0x1f6c27340018bae 0x1e442e982cb0552 0x72c2dc83ed0bee 0x3d403085e305aa)))) (q (q (q (w 0x17642eb85df0baa 0x178a000c5db0002 0x22d42dc400580f2 0x6000856f0396) (w 0x266a030c651106d 0x7d44cd40798386 0x142dc40938d7a 0x10ea002c5db0886)) (q (w 0xea41ab4085810a 0x71c00285dd0bb6 0xe4a002c0010bca 0x16e208bc36110a2) (w 0xc2c181419b8396 0x174c488856e8347 0x67c21d41cb800a 0xef41dd81d1085a))) (q (q (w 0x25b4497821d123e 0x3426d8199100e 0x14040ce80c1017a 0x177c1b0838d0716) (w 0x68c0cd81690baa 0x142e9856f013e 0x42f281c70bce 0x67e2ec81cb06da)) (q (w 0x67c2ec821b0add 0x12e40cc8042838f 0xe3c3e380c1001a 0xdb40cf89e5038e) (w 0x5a42ea85df0396 0x17642b7809f0336 0x1e942f180050ba6 0x67e3b8819b8bae))))))))) (q (q (q (q (q (q (q (q (w 0x67c0cd838311b1 0xdac465419f8bd2 0x115c15584930cde 0x66c00285d3061a) (w 0x6000819f08e2 0x1c9a002c313077d 0x25c0a3419b86fe 0x67e054853a828f)) (q (w 0x394032c0651251 0x71e057853a81cb 0x67c0e5c9a10af1 0x106c32081c70be2) (w 0x3ec072806501d6 0xe0449440e581aa 0x1894072861483db 0x3ec03280eb03da))) (q (q (w 0x1140e5406581aa 0x2c494831d00fe 0x16840f686250c2a 0x239c312400b80c6) (w 0x67c2bc82810176 0x1904031800b01ce 0x52413d85f10582 0x19415182b3056e)) (q (w 0x16c07d85a101aa 0x11603a832c8017 0x1961a381e100fd 0x10740f780770659) (w 0x19431289a10c82 0xbc01685790be2 0x3740cf81c7004a 0x3ec031853b0606)))) (q (q (q (w 0xa60148044804b 0xa4019831b00fd 0x3b40f281eb03be 0x35c29d8303004a) (w 0x1854031800b01f6 0x1cc01381ee804b 0x18c07180df018e 0xca40f6841b01ae)) (q (w 0x9407d800b1252 0x34c06b40258a76 0x16c2d080250352 0x772005c0fb0016) (w 0x1c0c0ed4025843a 0xabc0e98411028a 0xa6003865e804f 0x1982016c2871001))) (q (q (w 0x6d4116402f800e 0x19618b8584808b 0x185a039c9430fc5 0x1c3094075800e) (w 0x1fe003861480ef 0x572063c3610e99 0x129c069c59110da 0x35e21b86da81ab)) (q (w 0xb5206ec16f0c61 0x215c0ca40df9376 0x39600485e081c7 0x8a2073c28d09cd) (w 0xaec3af40d781ae 0x3b625582d481d7 0x15940a2c6b30211 0x57611e82d48293))))) (q (q (q (q (w 0x18820cfc7c30001 0x3c437941a9913a 0x7e00f8000838f 0xd3a0e5c28b0d6d) (w 0xaa415841d386da 0x8e42f582d509ce 0x11920edc84b01ea 0x77e1b081dd87e6)) (q (w 0x78615582a91431 0x17ac11f80250485 0x1edc31240258472 0xb8c3b441e58516) (w 0x7b63d1800083d7 0x1b9a0fac88f0a69 0x1782090c3ed0242 0x712028c57900a2))) (q (q (w 0x5f41e441c58916 0x5f625a82ef07a6 0x1cf20d9c1b30c25 0x1144109421b87e2) (w 0x8b614980008427 0x71a11fc40b12fd 0x97400041c78412 0x9ee3b185fe84bb)) (q (w 0xf640df85890bf1 0x6fe0b781a10cc6 0x75c12b827b0be5 0x6840df836b02fa) (w 0xb2400041d782de 0xac1a48a0c84f7 0x7c4104818d0ace 0xc140bd4293809e)))) (q (q (q (w 0x1134149842f0866 0x42436d84650bee 0x1934499811b0252 0x17ac0be83ed10a6) (w 0x5ee14583d90472 0x6fc0eb827b0c82 0xa4e0d0836b02de 0x5ec14988c90c69)) (q (w 0xdac0d0817d04f6 0x5ee0eb81bf02de 0x5ee0bd849103d1 0x1e440dfc8c90be1) (w 0x75e0be83b5112a 0x12441e383431215 0x5ec1c481d701ba 0x40439941d787b2))) (q (q (w 0xe1a080c1d70b02 0x59c3a880310736 0x5f43648053031e 0x1a1c02b826107b2) (w 0xc60d081010b0e 0x225406e84910739 0x198c0be864d0712 0x6840bd86410f9a)) (q (w 0x18d40df863a80af 0x59e46f861c8203 0x59c46488df0c2d 0x25dc461893282cf) (w 0x59c2fc85f30ea6 0x13c16480010202 0x15c018817d0642 0x232a02bc3d90f22)))))) (q (q (q (q (q (w 0xe2402b80dd0922 0x1dc40d7405782f6 0x4a440e41018606 0x9bc277416787e2) (w 0x63e118800082f7 0x224206cc38501b1 0x1e406841bf8a32 0x75e18582de80f3)) (q (w 0x421e86830f45 0x9be00985348463 0x172a13dc35f0729 0xa4e2e785c3110a) (w 0x12a43c082b10b95 0x94c18585bb0a02 0x171c2de87a30606 0xa14146836106be))) (q (q (w 0xa2c118856d0002 0x7d2118c5cf0526 0xeac29a41f58d06 0xa2c34180ce8527) (w 0x10f42e581dd111a 0x1f6c2e540cf81f2 0xdb428086ef0f02 0x171c2de8395019e)) (q (w 0x1e142dd830b0b7e 0x33e21e80f903ea 0x8c42e586b50b85 0x1c2415941dd8b9e) (w 0x7d62c582530526 0x1f6c0fa81db0b75 0x15b40ee80010b8e 0x8c432e8303019e)))) (q (q (q (w 0x33e2e585bf0b9e 0x76e20687fd0861 0x195a0eec9eb05a1 0x6b443441f5800e) (w 0xa240e182d30db6 0x4c609880008463 0x212fc25f0001 0x8cc000422f845e)) (q (w 0x94e12980008467 0x211ac2350001 0x93c000425b84b6 0x9461288000849f) (w 0x98a135c22104d5 0x88413342638442 0xa4e14e800084cf 0x214dc29b0001))) (q (q (w 0x12b4000429d8e1a 0xac63c68000855f 0x2160c7090001 0x21c400042c98e8e) (w 0xb8e47e80008597 0x2176c6970001 0x9fc00042ef9162 0xc3634f800084ff)) (q (w 0x20c3c1870001 0x1d6c00043118f5e 0x19e0338000862f 0x17a18dc90d0001) (w 0x884036405f8442 0x8864d1800080db 0x218ec71f0001 0x101414a40018366))))) (q (q (q (q (w 0x2bc2a141b38752 0xca63d985548647 0x6fa195c08f1435 0x112c1f6895d136e) (w 0x9b43fe89c0837f 0x266c4ae842f136e 0x112c17a87550f0e 0x92404183d0865f)) (q (w 0x20e0af816105d2 0x123c485837f0685 0x8440b7415f8b06 0x5bc18f866482df) (w 0x273c52189e88493 0x105c40e864885d3 0xf440c383da867f 0xcb4011802b0202))) (q (q (w 0x8d4172811b067e 0xa2c08487710606 0x273c0af82e90502 0x92432f863d07da) (w 0xa1407340238342 0x39e09489328057 0xaac16688dd02f5 0x23c3e8861482bf)) (q (w 0x7c40c882610aea 0xf642c485ed042a 0x5ec027854282f7 0x188c3e2861c82f7) (w 0x16fc2f68001118e 0x5f430b825d063a 0x2072000c615088e 0x185c4a481a904aa)))) (q (q (q (w 0x185400085bf02fa 0xc241fd40018c3a 0x64641984a8830f 0x187a0d0c4050c39) (w 0x252406641a9916a 0x9640d480f90b7e 0x81430e40cd8c3e 0x3360d485bf019a)) (q (w 0x5f430b89850c29 0x81430f80cd0bda 0x3360d485bf0c3a 0x3220d4c0f90f09) (w 0x33412f80f90d5e 0xfb44d440cd8c3e 0x118c48a8465089e 0x1e3c09181868493))) (q (q (w 0x16120c3c19703fa 0x45c16340f381e6 0xe5c0b1896684ab 0xa2c06b42598942) (w 0x8f428e81b8858f 0x9d400680ec847b 0x19e129806681db 0xe0c13ac0fd11e5)) (q (w 0x16fc003883885d3 0xc7615e82e90b9a 0x172a196c96b0b95 0x25fc197433f880a) (w 0x1d5449d83790b96 0xab41e285bd0b8e 0xf14196833f054e 0x1e603c82cc865b))))))) (q (q (q (q (q (q (w 0xcbe23880fd0749 0x8d408d89050b85 0x3c44f386f30502 0x23ca19fc3c50ada) (w 0x172c0d5833f020e 0x153419785d106fe 0x16fc003843d02aa 0x1be436841558606)) (q (w 0xcb4415835f0952 0x16f42e383c30b56 0xdcc08b835b022a 0xf1422581550b82) (w 0x6ae0aa85c10d9e 0xdc41cb83310b95 0xcb60aa85c101ea 0x27c2dd872b0639))) (q (q (w 0x30400c84aa865f 0xbfc1978353001a 0x24ac1ca894306be 0xf1421e85bd0b8e) (w 0x17040d580f50ba2 0xc7200cc32d02aa 0x642e8836b087a 0x10a18ec5bb0356)) (q (w 0x1e0425484b702c6 0xd844cf433f81ea 0x67419f83b31022 0x9bc18e801702da) (w 0x16f42e3800d0182 0xdb419680f5078a 0xcbc0aa85c10032 0x5e21e81ab0ba2)))) (q (q (q (w 0x5e00b80a10ad9 0x64200cc02b10f9 0xd841af81b1106a 0x1b6c07a89a505a6) (w 0x556225828b0d7a 0x16fa0c8c36f04f5 0x26842b64017802e 0x17442df85bb0142)) (q (w 0x9d42e080cf038a 0x2862c580170b9a 0xccc074805b00f5 0x27ec2a6804901f6) (w 0x172c08487291126 0x170406781c50142 0x5c2e6858b04ea 0x5f40ea85c48143))) (q (q (w 0x5c2e680a106d6 0x9042e840e98b76 0x5c2e680e90357 0x11fc45589dc81d3) (w 0x6ac2028167034e 0x16fc2e381090026 0x2841b5817d0b8a 0x173407482390b86)) (q (w 0x94c18641a7802e 0x5c2e680e9034e 0x173424883a681d3 0x3a42e08771002e) (w 0xe0c05040e98b96 0x5c2e680cf0b82 0x1d8c2e540cf81d2 0x5f42e280cf0ba2))))) (q (q (q (q (w 0x3a42e780a106d6 0x10ba00bc0170b9a 0xa241008227036a 0x33e01089508143) (w 0x19d2074c2830b91 0x6b437041a7855a 0x6c617b82cc8357 0x129421a84f90529)) (q (w 0x19e20dac84108f6 0xdf400ec6d7003a 0x89e00e87ec83ab 0x198206ac74501a9) (w 0x9be2c0862d0dea 0xbd445582ad127d 0x1be4202896b0ec6 0x3f42bb42f58896))) (q (q (w 0x70400b80db0242 0xa04015823505c6 0x15e41f687fb13a6 0x16042c3857d0222) (w 0x36e2ba80070b0a 0x11c423181218516 0x11c409041c18896 0xc241c685188243)) (q (w 0xd5409082cd1336 0x19bc3c3840f0382 0x486151857d0222 0x11c408881cf01b5) (w 0x161a090c2a30242 0x1872090c121057a 0xaac0be86170116 0x50e0a180d48117)))) (q (q (q (w 0x4e416882a3048d 0x67c07a82050dba 0x15d430e80170c2a 0x3fa0e0c43d019a) (w 0x252421f881d07d6 0x5c10280010c2a 0x10f4066857501ea 0x94c0be86170c3a)) (q (w 0x84430940018382 0xe0c0e240018002 0x50404586230b32 0x17b400b817d0c2e) (w 0x14b40cf40ff8002 0x22c311848b0c2a 0x5c0be86170282 0x3fc30980010bda))) (q (q (w 0x22e24581e90003 0x3fe000825d0619 0x57c360817b0135 0xa2437584e10272) (w 0x85401384cb0506 0x185c300861908ae 0x15c30980f502fa 0x3fc21e80cd0aea)) (q (w 0x9e000808b0c46 0xe05380030085 0x401387910bd9 0xac3fe88468003) (w 0x64428082ff00f2 0x9e22580f702c6 0x5a02bc193002d 0x1112018c0310f6e)))))) (q (q (q (q (q (w 0x139a03cc2a9054a 0xb3416982a703f6 0x84a045c59111ea 0x185a04dc903060e) (w 0x53c11640cd82fa 0x3fe12786b9048e 0x292415e80d91215 0x3bc07b82b10a8e)) (q (w 0xbbc0b2824c8273 0x3bc1c182bd1492 0x4e615881390aee 0x57e0f3824f0d11) (w 0x155c15e80d90e75 0x3d407880ef02be 0xe0c479415f8272 0x3d40af898b02cb))) (q (q (w 0x9c209cc0ef0272 0x11c190415f8e02 0x322023c139057a 0x2ae12880ab01de) (w 0x63c15c80ff03d9 0x155a07fc18b0592 0x15da09cc54701ea 0xc820bdc0f101ee)) (q (w 0x2416440af815e 0x94c06d85828317 0x2ae02380ab01fe 0x7c07f82530205) (w 0x3bc1d140db808e 0x1b9c1f685588207 0x159418183810206 0x7c24980db0ac2)))) (q (q (q (w 0x93c00b8253008e 0x36e05580f101fe 0xfb4081c2ed0c61 0x11c24b862d0c4a) (w 0x2ac07a80db04a6 0x6fc337419381fe 0x40c3fd87f5058a 0x8140c984330c4a)) (q (w 0x93c00b84970c5a 0x11c31986290c06 0x3d407f825301b6 0x1c2f640478156) (w 0x20cc0c8884c8157 0x3fe128833881b7 0x1b2081c17b0271 0xf8450c406d87ca))) (q (q (w 0x5ee14583168273 0x7820c8c3df04f1 0x103411f419387c2 0x70622589a4837f) (w 0x5a0a8c3a902a1 0x83c00b41c584c2 0x4c60988016839f 0x5a0f0c3d9002d)) (q (w 0x95c00b41e787ae 0x7b6106801683d3 0x5a02ac055002d 0x93c00b404f809e) (w 0x53e0a7801683f7 0x5a0a9c153002d 0x55c00b415982b2 0x83612d801682af))))) (q (q (q (q (w 0x5a107c25d002d 0x5a40994017831a 0x6360b482688267 0x98a108c16904d5) (w 0xbf4166416982d2 0x9440c7421385a2 0x8fe28e80d4845b 0x128442181870195)) (q (w 0x14bc3d0808d094e 0xa2c11e851d0e8a 0x2fc007822a830f 0x76c25440bf811e) (w 0x112c1b083750716 0x12741dd86f683b7 0x1c2c2424d813e 0x4b6008812c849f))) (q (q (w 0x95e31288850c59 0xc82056c0ad0641 0x90406e40a98152 0x9760f0844684b7) (w 0x5641e64261838a 0x7a412e415985ce 0x98e182892c83d3 0xd3a134c2870b91)) (q (w 0xc9a135c3510626 0x5ee023825102f6 0x8ba13cc8850c49 0xac60fd829b0262) (w 0x26220a3c515028d 0xfdc42f42b98412 0x8a40b58848858b 0x28e405e416b84d2)))) (q (q (q (w 0x22604485768593 0x3ec02d81cf0101 0xa940e181928103 0x27dc15c839705e2) (w 0x3dc104833d13e2 0x9a41f6812c8327 0x134c27385f703fa 0x43c16a823103f2)) (q (w 0x1282096c28b01ea 0x7ba0e1c4d912da 0x54c15f806303da 0x6640e140638832) (w 0x212c060800d09c2 0x27c07883b31282 0x73e1b087bc8387 0x25e4497800f1299))) (q (q (w 0x8140a0897b0e6a 0x3dc19e825883df 0x25e40f7892f001e 0x8140a0897b0e6a) (w 0x744138812e801f 0x134c015865103b2 0x43c16a815d051a 0x4be102890301ea)) (q (w 0x27342328263069d 0x1be41fa844d0dce 0x14820aec205051a 0x194449341ef8476) (w 0xbc4170423b807a 0x4fc03e8995123e 0x13f415282050282 0x4fe04f815d0f02)))))))) (q (q (q (q (q (q (w 0x24bc0bb8199094d 0x27c0ae8781027e 0x8ec01282050476 0x9604f820502ba) (w 0x42c1468047064d 0x4fe15e85fc8217 0x280a0aec1f3030d 0x7bc0e9850106e2)) (q (w 0xa14154878109c2 0x80c150818502c6 0x5720c2c0f70172 0x51c44f415d8462) (w 0xa0c07a821510f2 0x51e07a81bb0d6e 0x61e0cb81910f1d 0x64621e818d0619))) (q (q (w 0xaac062801d140d 0x9842b8401d85d6 0x8040088180818b 0x21e437081cb054a) (w 0x85414586f105a6 0x1be037825c8023 0xa5a0c0c3370951 0x2415941978012)) (q (w 0x966004827e83df 0x27fa131c0090dbd 0x2412542718012 0x19e00480668497) (w 0x4d213fc009056d 0xc241d740098012 0x104c33341358fc6 0x183409a42978c3e)))) (q (q (q (w 0x1fa2150c3a90ca6 0xa5c15042b385b6 0x18f430f86670566 0x4d62098134852f) (w 0x199402f82970c91 0xea409a42978c3e 0xa2c3fd863c826b 0xa5e32f82970cce)) (q (w 0xdac1b982750c5d 0x183428080d108fe 0xacc20281670ca6 0x9d630f86670c7a) (w 0x158c1a489c51145 0x62431789e70543 0x277215bc63d0b06 0x20741e082d10246))) (q (q (w 0x59c1d480f10412 0x42400982a1080a 0xa0c46f81890c5e 0x194c13a83ef056e) (w 0x199c202863d0b06 0x199430f805f0c92 0x17c32484130cbe 0x187c333865f0cca)) (q (w 0x112c224863c82cf 0x59c32f82970cce 0x2f404680ec82cf 0x2541a5890081db) (w 0x7ac32a42758752 0xa2c32f86cb0ac6 0x187c0b3805f0cca 0xa861848820852f))))) (q (q (q (q (w 0xa8415bc1d30fc5 0x1f1c1cc42a1813e 0x6e607a889f0372 0x29431e82a1112e) (w 0x19244e486530c1a 0x3d42fd809f052e 0x4430f85830cbe 0x18342fd82970c92)) (q (w 0x160c07a865f0ca6 0xa5e14b86488573 0x23c04689550cfd 0x18f430f8653017a) (w 0xdb439184030312 0x197c07a863d06d6 0x272415b42bf8c3e 0x250c15bc0f5072a))) (q (q (w 0x3d4329860d057e 0x36432a42bf8c3e 0x197c450856301f6 0xafc15e8275012a) (w 0x3b213ac63d0c3e 0x187c329860d10ba 0x126409580df01ea 0x18f413a84571266)) (q (w 0xe2432f86530c1a 0xae414b80f50c3e 0x59a06fc1670b06 0x37e06f862f05d2) (w 0x37a0b3c1571411 0x5a40f040df81ca 0x784342806e82d3 0x23bc0b4868480df)))) (q (q (q (w 0x18d43fd864c82d3 0x17c4464864084eb 0x60008620852f 0x1a1404f88dd0c99) (w 0x5f40f081e90be6 0xae4130857a8573 0x9c215cc17d0c96 0x114428042bd83da)) (q (w 0xacc09a8394857f 0x26841b985f50be2 0xada09ac0f50bd6 0xa840dc836d05f2) (w 0x27c4e486410373 0x7a42f5865b0bfe 0x78434281e9026a 0x17ba09ac1090026))) (q (q (w 0x1a1409a863311be 0x37c0f481e10002 0x4c0dc863e826b 0x272432b85eb0212) (w 0x3740f485fd013e 0x37c00082b9026a 0x4d60e2844681bb 0x4d42c384051339)) (q (w 0x1bc0f081e9018a 0x22406f80010572 0x28b43ce406f81ba 0x314120864c818b) (w 0x8140bc803d094e 0x42400986430c0e 0x18d407a812306d2 0x1ba4320403d82fa)))))) (q (q (q (q (q (w 0x3143dc89bc818b 0xf407a8205148e 0xd9c05b811c81bb 0x20a4453820501ea) (w 0x23aa05bc0c506e6 0x122c0b4827102b6 0x37404a8109016e 0x1bc06f8001007a)) (q (w 0xf8c325403d8166 0x1bc01e80df02fa 0x189c3748624807b 0x1bc01e80df02fa) (w 0x37c0be8040807b 0x3943748578816f 0xf601e806f016e 0x1ea2037c0730729))) (q (q (w 0x19844d080738532 0x3160f485f8816f 0xf4000862d016e 0xda40a140b781be) (w 0x193c305863b0246 0x1cc07a817d0c8e 0xf431680df0cc2 0x1b542fc4073816e)) (q (w 0x1ea414c82610352 0x18b433080730b02 0x40be803d0c8e 0x5bc06f403d81be) (w 0x13c190403d807a 0xc0c1a281ae809f 0x2de145871480e7 0x17b206ec0f50021)))) (q (q (q (w 0x5f430c86170022 0x462f580f501be 0xc0c1858501016d 0x17ac32185f31132) (w 0x47614580f503be 0x140405b88950be1 0xa2c07a81df0bd6 0x276205bc37106da)) (q (w 0x24cc33580ed0256 0x2dc13d80dd0be2 0x440ef811d00da 0x5f407a81e90bd6) (w 0x9e401e828b01be 0x12a2008c03d0516 0xb1205bc2150cfa 0xc0c18580b706c2))) (q (q (w 0x233c44c884b0552 0x7a42fc863b01ea 0x182c327861d0c5a 0x4601e80df0022) (w 0x79400887b50079 0x18ea05bc03d0022 0xf414580dd8f3a 0x422008c011016e)) (q (w 0x37c0f0805500e6 0x40c396854680e7 0xa2c0f0813500e6 0x2de01e80df0022) (w 0x142076c361024d 0x4405b803d113a 0x18ec3ce826080a3 0x4402885810516))))) (q (q (q (w 0x33a008c03d01be 0x22028c2ad054e 0x1cc2b340b7838a 0x5f413a88c9038e) (w 0x440f088c70516 0x142039c03d01be 0xee44b5875301ce 0x17cc2fa85f10bfe)) (q (w 0x7840f488c700e6 0x37c008803d02fa 0x124005807a80a3 0x3f40e385590692) (w 0x42401e8051113a 0x99414b400b8022 0x18d42bc81070352 0x5f4005828b0062))) (q (q (w 0x2e00880df007a 0x17e42c088df0cc5 0x7840f480b7118e 0x2c30e828b01ba) (w 0x2e01e80df0022 0x11e2008c1c10f41 0x192a018c40b06ea 0x25c00e403d80ea)) (q (w 0x33c1e0401d91ba 0x53c1234051877e 0x7e4213805080e7 0xfd421c816b11da) (w 0x758452 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711123030),(1,5639163528149804608873601035214854),(2,495452590437032015),(3,16979533911),(4,15101001881),(5,983093),(6,17593863946245),(7,20771479608898944900295786090948010008),(8,21104029996749233759523193965762478086),(11,8560081975006121230376),(12,123617277219021112790482961),(14,314468808947924322346483261444),(15,2072628),(17,140202833281144),(18,20937876514619370411920396013548150809),(19,38388006936217795735076881),(20,139104864829527),(21,1842040974185308206),(22,68725651234869),(23,68177842012247),(24,572024230469443663),(30,126452159684710),(32,15435874328),(34,490925348289355796),(35,12281348129),(37,15435874400),(38,1499289),(39,1122344),(40,2231327530823467925406092865404968),(41,17047003262),(42,9731907624),(43,8560118009300698333224),(44,5435965562736259462538561948024836),(46,17614238573116594006839822205619388460),(47,1139537709519003701),(48,19949194701220370821849094),(49,1148544910317723688),(50,16912449560),(51,1148557009911996468),(52,508966138030661649),(53,56631426015279),(54,8389484597),(55,307041169856085833995996643360),(56,14499438108649850052614),(57,855785096552505384),(58,1405117107468446212731637057549269929600286740),(59,139103254290528),(60,262463237929061735117839589380),(61,7674566190327542120583),(62,2150098843603716459575852614696964),(63,16979533924),(64,936843839980765224),(65,76775312954714734300758151),(66,67076786135059),(68,15033171992),(69,15090008667724762652704),(72,8523669571),(73,314474552821491685659997913148),(77,1416264757144101284433610294067160748562710553),(80,508967234589573165),(81,33854018585804027250196524),(82,463918594066161671),(84,1253527),(85,139100435718198),(86,12282175639),(87,1499287),(92,68722496970784),(93,53330475188249),(95,238718269719232517),(98,136896714293288),(99,2576175538225075449395465035399212),(101,1783494178089844768),(102,16710942806),(104,1819524075560099884),(105,14905541226987667136544),(106,2576128482901322207637952708886534),(107,563009331076177940),(108,9408771827179080302737),(109,172884214057987323003660170750971936604192),(112,69825095983126),(113,2576145826152753955805151369797664),(114,153),(116,3959857172),(117,1148544910922014895),(118,2535563673064669874981211199619116),(121,9297843639466133823521),(127,1040432129505288244),(128,127558449430663),(130,38387859362267956112711705),(132,1097841),(133,824227458869207081),(134,225),(135,53330340872217),(136,548888),(137,224307217989731),(138,572025879535558743),(139,563017030140936269),(140,67294743390343628106073905321132367893),(143,463926289976598566),(144,7047480478460130828312),(146,454889953395154949),(150,2535581006945450578922961417601049),(151,2535581006945450578922961350500377),(152,95118829191208),(153,11544076329),(155,139654017433743),(156,38085258954455229361668140),(157,1010196854899879905402200621122),(159,1148556456263385142),(162,127005875118193),(163,262474421747321313095049224212),(164,9298199445277172965392),(165,30830818381368988665061396),(166,7010555469515044561032),(167,100617059360808),(168,463926289104052231),(169,127005338427432),(170,38388006936217794929664025),(171,127005875298344),(172,1071984270166253608),(174,20771459326484504401495639322886668313),(175,20937876514619370596279745961473179689),(177,563003284902903825),(178,17114603680),(179,70126220757639103253241896),(182,30239724142614),(186,62127776047141),(189,6752197450447744041001),(190,2040039),(191,37480722248663321169739820),(192,18777495616067495222860172621615841324),(193,55531914371117),(194,309517049934625056152720056337),(195,2535578529251724983796537707946037),(196,508967237811183693),(197,12349456436),(198,1116994424628510761),(199,12617973812),(200,9334872240000218857513),(201,508962839495893009),(202,14905541230839514701856),(203,16980091054),(204,5838544903),(205,140202833862742),(206,391847256132943897),(207,53332085735465),(208,69826438291542),(209,79),(210,56631627210784),(211,69826572435503),(213,270246217769164845),(216,4161118240),(217,98532140280550389485060174),(218,2576138398512739563921089086472236),(221,247727118711201797),(222,110621398517234025747955790),(223,314474553079813667132507963450),(225,20771479608898642299811419318967803921),(228,69827176546359),(229,68723168157716),(231,563012082338471968),(233,53332421566486),(234,17614339903451804111510816558892253223),(235,1468287283748200454),(237,172884213875445636570832106997983241257004),(238,4685981953712290398240),(243,15638257704),(244,16711606312),(245,140203236384913),(246,97318524297256),(247,12819292332),(250,68177841971287),(251,436883251869720593),(253,101717106917416),(254,68723436593188),(255,391835709247488007),(261,1248986025297982615599645584302426789517606916),(262,101715093651496),(263,136901613223976),(264,1116994422614433833),(265,32038969469258818404950038),(269,508962286652989476),(271,14646976032994075500562),(272,100616321048628),(273,69826370789398),(275,16948995738812707946740435164724346884),(278,103366375186484),(279,103366442385460),(280,68723033874464),(281,12349374516),(282,12617809972),(283,17181712544),(285,3209981193195998093317),(286,123615875086331373792002073),(287,2576128489248662430008816125026322),(288,17114833145),(292,170159960956072910758540519196124294455300),(293,16979968145),(294,3800475183379724541977),(295,684615321202122776),(296,101717107744820),(297,136901614297140),(298,2576175541549400078894363407040573),(299,123153691705404),(300,140199410892852),(301,140204443664480),(302,16711614504),(303,136901614051380),(305,140204712976609),(307,1116994424628510773),(308,68723436593172),(309,5839118358),(311,9298167903036545343536),(313,3763487110844574400551),(315,53880298102834),(318,572019281995743291),(319,17114325164),(328,572010484829118496),(329,16980090932),(330,12027772588649064611918),(333,139100905906228),(334,1121499673590530100),(335,191323345518685),(343,101167351906356),(344,1139511322648936488),(346,140200551833772),(350,1153060604707217448),(351,122408425262976959683067970),(352,12349448244),(353,68726725288027),(355,68726724927508),(356,7010591510948527415316),(357,833220910269235240),(359,68723168157732),(362,1010196855158174857030407831584),(366,572010483016982553),(367,1468220762757849094),(368,1468229558850871302),(372,2089185),(376,62128782958640),(377,572025878931587117),(378,38388006967747942606889026),(384,62126567923729),(385,206),(390,16980049972),(391,5839134799),(392,16979853364),(394,68177841807427),(396,3318039),(397,140754199961652),(399,17114833121),(400,134),(401,12282159190),(402,38085332759437676372213809),(403,62126433837088),(404,5313171247267995484185),(405,238718270792998917),(409,1712273),(428,9334899240153613991983),(429,572025878663061551),(434,69827377741871),(436,29139474259987),(464,144296838723706290810587421937615168020501),(470,549499084701319205),(499,123616465476724470424158212),(521,572019281995980887),(533,53882311630898),(556,4612176966318350024741),(579,1153061707239112815),(589,69827377684559),(590,47833453879321),(591,1769950938648330244),(592,1787965337157812228),(593,436871705521209361),(594,1769972931565568044),(595,1823994134176776196),(596,262470492037476332793191841836),(601,3252489),(603,3318025),(604,3350793),(605,3318029),(611,932341890627543176),(612,454896551404675113),(615,3252517),(624,1783483730447679532),(626,1819512527466643500),(627,1842030525603495980),(631,37480611392548597437677612),(637,3252551),(638,3318087),(640,14942340130748496445506),(641,3579060193706555678737),(645,3318097),(646,101553901355202208690978892),(649,3318109),(650,29140078297108),(651,38387896282777701094899756),(654,391835709717291015),(658,68727664844845),(660,5839020087),(670,138550747259004),(697,15053034108739421585474),(712,69822142816288),(719,1567320846287716433),(724,55528894341140),(725,572010485164728345),(728,34087612129297),(730,436871705521192977),(757,1491011),(763,8389492795),(772,7584178217),(789,262474118076966323544475885574),(796,55617339782623201728381015),(808,26391030702085),(812,876594),(823,69827377741886),(827,4169202873980745326600),(829,454888304127713285),(830,55528894382125),(852,69825498669118),(857,127005875118215),(862,69827377725500),(863,1121498015665127448),(865,17046904958),(870,279807395833728110513388732462),(873,90712930852902),(875,34088551882790),(877,68727664902197),(880,32989040255012),(884,56631627259945),(885,69822679785510),(886,100063947628598),(888,563003283896442905),(891,30240126844950),(892,68727664943149),(894,508960090515308561),(905,247720521641435143),(906,14905478176593353826336),(908,14905541237437054664757),(917,2089183),(919,98530332310453589293457414),(928,7674638264415596716168),(930,238713322386694149),(938,69827377872990),(939,563017031214735420),(940,105011884302430),(942,8781474434586324025489),(945,572025879736934494),(946,69827377856604),(949,936845490254913671),(952,1843409),(956,855785096552431751),(958,1071978770998018193),(959,1134986279256465449),(963,69827377872958),(967,68726724976693),(973,32040076413534074168787010),(980,2097405),(981,62126567981073),(986,4612194978515151822873),(988,12683968544),(995,123314603042287727034376258),(997,8275537589216073184804686313168962),(1007,34088551653395),(1011,68727060865122),(1014,252559716987521837668862312452),(1019,16912359491),(1021,572025879736918076),(1025,391843405828792327),(1026,277330608654923736974124138512),(1027,2435204416456364179460),(1030,262462330902642123870004674578),(1032,68725651120160),(1038,59380540940324),(1039,463924644199129120),(1040,7248601189),(1044,8523702366),(1045,8523595835),(1046,1076416942568824873),(1049,572024229395554336),(1050,69827377455136),(1051,2435204417556077133828),(1060,38085074311363111413989420),(1061,68723436609568),(1063,6913040420),(1068,119688342092277903713206338),(1072,743156063674769425),(1077,127005942538415),(1078,1819512527668027438),(1084,56628540227631),(1089,563012083211083824),(1090,68727060865084),(1092,68727060865077),(1093,508966138030718993),(1096,572025879736918108),(1098,68727060881509),(1100,563003285842878496),(1101,454893802491289620),(1102,563012082606710825),(1103,53327991848980),(1104,508960090515251217),(1106,140203303690447),(1107,69825498636355),(1109,8523726907),(1115,140754602811582),(1118,123153825849411),(1124,572025879736934455),(1127,391847256133115929),(1128,572025878663061559),(1130,15101190304),(1131,69823015346224),(1133,69822679760918),(1135,572004985123282969),(1143,140204713124024),(1153,53330475089945),(1155,88859848212345678522023942),(1160,51682885427225),(1163,47832447205383),(1165,139095805009937),(1167,47833453633555),(1169,828762948495523990),(1173,51682885181459),(1175,47832447107091),(1178,88859848225856477404135430),(1180,32988368936977),(1181,69826371084375),(1184,62126098341920),(1185,53332622811168),(1196,454892702778335252),(1198,572024230469533775),(1199,486444289187291157),(1216,3800421122591875735577),(1219,216195324652494865),(1221,123157584470112),(1225,68727060545581),(1227,572024230469156911),(1229,69827377856572),(1232,572010484828921881),(1238,136351724003448),(1246,140204713124028),(1251,572024230469533743),(1252,463924093772226582),(1254,62129655373872),(1256,140204377366648),(1257,69826572550191),(1263,140752589545625),(1266,508960090381033489),(1267,62126433706001),(1274,88255274419400942389723140),(1275,62129655521297),(1282,22541666254865),(1283,262463237855265752722788368388),(1290,38387564236863727164506116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1de204bc0070cd1 0x59c2fe40b782c2 0x33e005803d1342 0x37629988590379) (w 0x37e1f081150c51 0x61a073c2150741 0x1e3c016835f08b2 0x18c2081c21703fa)) (q (w 0x2ac2fe4115800e 0xa3c02280d68157 0xa240d588d6808b 0x47611386d681af) (w 0x8aa091c0150185 0x48c05e4127875a 0x1bf419e81dc8247 0x48c001412b8412))) (q (q (w 0x1f1a001c0bd0186 0x1f2c216413588a2 0x22ac273817f01c6 0x17f412585508287) (w 0x1d720a9c15702a6 0x18842aa824b057a 0x100c01e81530bda 0x11e409a839682a7)) (q (w 0x22ac0c484e701c6 0x125c095861502a6 0x10f41c480f5020a 0x1baa071c00b08e2) (w 0x1402095c2ab03aa 0x10cc14f833b06ba 0x21c23b8473024e 0x29c10483010432)))) (q (q (q (w 0x102c18c84b70006 0x21e30a8123017a 0x4d62aa86b30641 0x3c607881538bda) (w 0xafa043c04b010e 0x27d41f78127066a 0xec10c842f0862 0x12dc00180a70412)) (q (w 0x48c06180bd0632 0x4ac04380f1099e 0x139c27284e10a3e 0xe071804b01d2) (w 0x16201dc2ab0239 0x82401b80c10036 0x65425d84a702a6 0x23401d80e30096))) (q (q (w 0x12c0788003011e 0x23c046803b01c6 0x18c12540038006 0x6e311891b0aaa) (w 0x188c01bc2630c25 0x6e31086170036 0x26c4cb40038006 0x69c156843105e2)) (q (w 0x6c0fc89d3081a 0x180430c861d0006 0x56409b80328007 0x235429e804f05ce) (w 0x2ac0ab832101fa 0x11c4067811511be 0x6e005803d03ce 0x79c019c8a50605))))) (q (q (q (q (w 0x16617481148077 0xf400d803b0cd1 0xe0058003000e 0x17c001867d0c29) (w 0x6e0058215007a 0x17b414489390269 0xf4001801b00be 0x86c33e401b8016)) (q (w 0x6c31f86610252 0xcac00e40038006 0x6e11c85eb042a 0x11d41cb859f0729) (w 0x44c481843b08a2 0x8641b4895902e2 0x2f4061801501aa 0x3d406985130116))) (q (q (w 0x7644d8614802b 0x17c30c801b0005 0x187200dc00b007a 0x23425380390cee) (w 0x3d400a80d30e8a 0x155200ac6010c32 0xe61908a050d66 0x35418180ef0105)) (q (w 0xc840098039011a 0x184c300861908e2 0xc00d85ed002a 0x56005803d00be) (w 0x1c4c4a08a07064d 0x98c30980f50c3a 0x180400e808f011a 0x6e02f86230c32)))) (q (q (q (w 0x30c01f81450aa9 0x514194401d81ea 0x3d4193801d044a 0x6c2f6861d006e) (w 0xc00a805f0c46 0x8fa00ac00b007a 0x6e1b980f51256 0x2dc2b282a30b61)) (q (w 0x84405583210d66 0xf4001843d11be 0x7600580150c42 0x15ca01bc4c90c7d) (w 0x2794445823d06e2 0x1594079877f1142 0xc00a86210c1e 0x234144807c8073))) (q (q (w 0x227c01b86f7054a 0x195c307809f119e 0xe201bc0f50e8a 0x188401b80ab028a) (w 0x2c001803d002a 0x19a402c80150cc2 0x2c00a8621003a 0x560fa86188007)) (q (w 0x17ac144828301cd 0x7610a88790472 0x1b840d682a501cd 0x51c00e82d3059a) (w 0x21e411c85eb01ea 0x7b43a0401d842a 0x15407d824b0666 0xe648d8555006f)))))) (q (q (q (q (q (w 0x1c30e800b000e 0x6cc0a1403f8016 0x10c414483370662 0x13f41028405064e) (w 0x164400d861d01a6 0x6e005801501ea 0x6c02cc3150c01 0x6e01f80030016)) (q (w 0xa2414183591091 0x81419382d10502 0x5400e80070c3a 0xfc00d800b01ea) (w 0x10d4002401b8006 0x18640e481b508fe 0x103c16f40058556 0x139427e8051120e))) (q (q (w 0x213a01fc4a509ae 0x13ec2914051844a 0xefc189829506f6 0x11ec23f843508a2) (w 0xfa02fc411055a 0x684002403f8b52 0xfa002c8df01ae 0x24d201fc3a901d2)) (q (w 0x135c27c830303ae 0x4c30a803f00e2 0x2c00280150642 0x17a002c00b000e) (w 0x6c0058005000e 0x16400540058006 0x1ba403f800a8027 0x160018013000a)))) (q (q (q (w 0x12343b8819b0739 0x2c03b80070c46 0x1982002c01b000a 0x3d4148806f0826) (w 0x18841b986570c1e 0x8da009c003000a 0x5621e80fd0926 0x4c005863108e2)) (q (w 0x3ec0a64013800a 0x240c18081f10aca 0x195c334813f1092 0x2f404a851501d2) (w 0x69431f401b81ea 0x13c07a801b007f 0x6e3308657003a 0x2ec272821704ed))) (q (q (w 0xea40a88051094e 0x195c07a860f0c7e 0x43a028c08d011e 0x14202cc2890402) (w 0x198407a8059007e 0xc00280130036 0xfe17486308037 0x1400986690036)) (q (w 0x1463b583208037 0x195c43683270cc1 0x43c112817280b3 0x129c02c813d03e6) (w 0x14743a282c9011a 0x10f409f80f50422 0x26042fe86690c1e 0x4c31080030036))))) (q (q (q (q (w 0x19a401f80050016 0x1d92001c0050026 0x19bc35481bf03b6 0x229c30040058f0e) (w 0x4e001806d02aa 0xa1c22787570c29 0x6ec03c80c08037 0x6b402b80350de2)) (q (w 0x99c087811b03e2 0x2c21e8239059e 0x15e07a80030516 0x43c05d801b0649) (w 0x15c001828b0c3a 0x180430c861703ce 0x4b4105401b8026 0x14a40dd82a5011a))) (q (q (w 0x1b4378828b0296 0x191a02bc0f50462 0x1660368607025a 0x17fc0ab804f002d) (w 0x1640f3803303ce 0x15c42481fd0236 0x43c11881cd03e2 0xa2c07a86f100da)) (q (w 0x4e00180130036 0x5e036860102a9 0xea41f6881f0205 0xb43c783610c2a) (w 0x73400b88490c02 0x1b40878231003a 0xc14580f50de2 0x37c0aa401b8026)))) (q (q (q (w 0x4ea02bc389114e 0xc3c1cb405986c2 0xf9c02c405f86e2 0x3d402f808d011e) (w 0xb5c21d405f80da 0x9a4016844f00be 0x740e68849042e 0x1bc4036810f0462)) (q (w 0x6c02b828b01ea 0x2212009c0030026 0x6e32083ed12be 0x3841a6809d05c1) (w 0xd8c00ec2fb06ee 0x1c641f984fd0a26 0x1b414586bd1336 0x189c01d8632805b))) (q (q (w 0xbd2016c02d021a 0x6a01dc06d0122 0x3a403a401b85d2 0x17e036828b058e) (w 0xec02f801b04ad 0x1fb200dc28b005a 0xaa42948215122e 0x10ac203879a805b)) (q (w 0x93407380a102ea 0x2fc124808d005a 0x72c15282a90dee 0xb3c29488cf013e) (w 0x1b4145801b042a 0xb6086862c8037 0xba4331401b8036 0xc009801a8077))))))) (q (q (q (q (q (q (w 0x4c08686128037 0x115c00a40138036 0x56001800b08e2 0x81416980ef046d) (w 0x10f4145861d0926 0x4c005847108ae 0x5c309401b8006 0x4200bc0030036)) (q (w 0x460ff80450516 0x2d4070849b0125 0x1b6c184811901a6 0x6e225828b0d7a) (w 0x6a008c0df0021 0x22f406f801100ae 0x4c0018017002a 0x184c3da861c8023))) (q (q (w 0x560098003021a 0xea00bc2e90c81 0x227400b401b8022 0x6c00180110026) (w 0x9bc07a815c8023 0xc22b860b0c5a 0x1b400880150026 0x1ed431240158006)) (q (w 0x4c00a8011113a 0xccc02840038006 0x4e00185748023 0x93c2c088890af1) (w 0xe00580130006 0x161a005c8950af1 0x394001401385d2 0xc149846c8007)))) (q (q (q (w 0x41413e84ee802b 0x5e00182ab05ba 0x285200dc03f0cd1 0x12743ef82430042) (w 0x8ec04f82ab0446 0x8e40c84021840a 0xac38a403f8006 0x196413582d50a02)) (q (w 0x344018807043a 0x227c4a081cf0182 0x74c11c85eb01ea 0x1cba022c003013e) (w 0x1284497891f04d6 0x27c11c85eb09f6 0x86010802480a3 0x9602c802b05a5))) (q (q (w 0x128a015c8d1049d 0xc10385b500c2 0x126024832080af 0xb943be81e304b1) (w 0x12403d830300b6 0x8ca024c00301f6 0xc0c7405b8006 0x186001823480bf)) (q (w 0xa4a036c003045d 0xc14d40718006 0x1e6001829c80eb 0x1afa03dc003055d) (w 0xc160407d8006 0x21e001821e8107 0x13ba045c0031019 0xc403408d8006))))) (q (q (q (q (w 0x2460018836811f 0x62a049c003033d 0xc16540958006 0x27600182588137) (w 0x19a050c0030621 0xc18d40678006 0x7e001801e814f 0xc3205ac0030441)) (q (w 0xc12840b78006 0x2fe00182528177 0x83a061c00304bd 0xc10640cf8006) (w 0x35600180fe81a7 0x7ea023c003008d 0xc09840d78006 0x38e001822c81c3))) (q (q (w 0xac2073c00302f5 0xc09740e98006 0x2a605480c88007 0x2a2064c0cd0c3d) (w 0x65c02f40a981f2 0x3a40f78245029e 0x17dc002405f81ae 0x412002c3ed1326)) (q (w 0x6c44a080171192 0x3363d48064802f 0xaac30a8619000a 0x3a407a801681d3) (w 0x17b430f86190556 0x18742f58471092e 0xab407640178c26 0x224437c88350062)))) (q (q (q (w 0x17c310844b000a 0x184c02380930646 0x5c30c86010c2a 0xc8c03d40058c3a) (w 0x232406440178bda 0x187400b8001087a 0x184c0498005019e 0x34c01585828003)) (q (w 0x1c2c180010152 0x2002c00100ca 0x2684002801791a2 0x1c03240058002) (w 0x17ec056805e8057 0x4032802b0b06 0x142c286402b800a 0xbcc08b80d1018e))) (q (q (w 0x1d5415383e1081e 0x112c1b983a90cde 0x1ee088863b0063 0x191c2fc80d50641) (w 0x35c0908246818f 0x31c2bd857102ae 0x1d64122407b80f6 0x2540698373029e)) (q (w 0x17ec2c180d3015a 0x14000802b00f6 0x35c0a789228057 0x14f4056c09500f7) (w 0x31e05580d7000e 0x19942fd89ad00bd 0x160008005018e 0xe5c013835f1009)))))) (q (q (q (q (q (w 0x22f406f88330b56 0x41b980f5022e 0x9e002802b0896 0x9c06780b700c9) (w 0x17e4d080008057 0xae00089a10055 0x33c05b81e90bf9 0xae00b80270056)) (q (w 0x9e01580c5004d 0xae03280290001 0xd341de811f0115 0xdcc354893b0856) (w 0x3d4037408b8752 0x28c33d84a080df 0x114449d808b01ba 0xa442d5894300de))) (q (q (w 0x164428e892b1056 0xdcc31f86570c1e 0xac4d0802901ea 0x145a014c0270002) (w 0x17c401885250346 0x2344088844b06e6 0xd6c05c80da8057 0xc61b9844b022e)) (q (w 0x37c01880470055 0xae01381110002 0x37c018408b8052 0xe52018c001117a) (w 0x3d401840a380b2 0x9e01480270116 0x16c014c0830265 0x20e00f80648063)))) (q (q (q (w 0xac045c01f0cc1 0xa9c27380a28057 0x1494181830b0cde 0x112c2f585f10bea) (w 0xdcc07a836511a2 0x28c24a80a68147 0xac000845708e2 0x160a013c08b004e)) (q (w 0x2ac2fd402b849e 0xbe017865e8117 0x11c424b805f0199 0x18f403f863e8147) (w 0x2d405d802880ff 0x104c00e40298056 0xa4424f806f09f2 0x183c28e81251256))) (q (q (w 0xdcc102882900fe 0x11c00280290f52 0x22c2388027092e 0x5c002c0010146) (w 0x1fec1618254803b 0x112c1b9802992ba 0x18d2037c3ed0222 0x26c31c809510d6)) (q (w 0xa204dc3730be2 0x112c22b83730fee 0x7404d802987da 0x26e00280270002) (w 0x28e2bc80e70be1 0x18dc001406f80de 0x7403780290c0a 0x1401380010136))))) (q (q (q (q (w 0x7602f8082800b 0x7c24a80a70bf9 0x760028471003a 0x1d8c2f94017802e) (w 0x5c0be8373014e 0x742388457092a 0x160008027000a 0x18b200bc01f0c95)) (q (w 0x7c318401d800a 0x262c056401f800a 0x10ea013c00501ae 0x21405e4029810e) (w 0x2241d480290132 0x112c292859109c2 0x11c41a86290c4a 0xa600080050bde))) (q (q (w 0x27c389800d00a1 0x1f9c21c88da80a3 0x740008089013e 0x17e00f80050c4a) (w 0x46c0b9851d0c55 0xa408585f7008e 0x17bc0138061040a 0x1fec4e3828100be)) (q (w 0x112c31480010112 0x189400f801d07da 0x2bc03d4001800a 0x4340004005812a) (w 0x1606b80048003 0x2a2004c0c30011 0x7e2bc801d81a6 0x18ec02282e90c49)))) (q (q (q (w 0x190430a807f003e 0x15d200fc0010be2 0x2da013c0b701a6 0x194013802b01a6) (w 0x1dc01c861c804f 0x43108623063e 0x198436688208053 0x69440f8213054a)) (q (w 0x1c1d480f503a6 0x1c00d809f03ea 0x17ac014808b0002 0x187c00dc027003e) (w 0x158c1f589f6804f 0x19940178037002a 0x18ba00ac01b004e 0x19943338015063e))) (q (q (w 0x28200ac0010036 0x1f9c30e401b81f6 0x9e00f80150752 0x12a2014c2a903ed) (w 0x661af80590032 0x641ca881100b9 0x212c0d2881f02c6 0x742c040198752)) (q (w 0x7c00a83a90fce 0x6607b80188057 0x12e425980590195 0x87432c80190086) (w 0x694060800d011e 0xea407a881f113e 0x17ac01680a5013e 0x17e200cc3a90fce)))))))) (q (q (q (q (q (q (w 0xac00c83a90fce 0x56013801f002a 0x6606b82bb00e5 0x252002c0050029) (w 0x188a00ac01901ae 0x14c02d40198002 0x7e000858701a6 0x43431980450cc5)) (q (w 0x7c00080070cd2 0x6600085ff0032 0x79c02781010641 0x20404e401f8af6) (w 0x9e02a833300c6 0xae01381930a8d 0x15ea00fc01f0111 0x7a01bc005003a))) (q (q (w 0xdc00e85810056 0x742b8401f800a 0x23200ec019003e 0x279c1f681b7054a) (w 0xa430e89f70f56 0x186407a80270aaa 0x7e00286170c2a 0xa602781010211)) (q (w 0x7c30981e70c3a 0x185c00c85ed003a 0x114323401f800a 0x9ca015c03d0096) (w 0x23c48f892f04d6 0x304006819d0332 0x3604f80f5113e 0x18a40e180270aad)))) (q (q (q (w 0xb401485eb022a 0x17ac01581e7001a 0x27dc0138550801b 0x17e437680290bde) (w 0x342f9808b03ce 0x7400c801f000a 0x40198666801b 0x14006864903ce)) (q (w 0x400a864c801b 0x14c1408060802b 0x91c1518047059a 0x1400a80d702ae) (w 0x16a00cc001001a 0x91c00c82b501c2 0x35c002801502ae 0x33c12e4005801a))) (q (q (w 0x46c0364005800a 0xfb4442881d0502 0x560008662801b 0x1b4a00cc0e50b01) (w 0x76424806103a2 0x138200fc10702c9 0x212c0b680510172 0x14049809f01ea)) (q (w 0x141018986804f 0x80c32880908053 0xae00285b50946 0x17e430e8027005d) (w 0x6421e862d0c9e 0x440248320804f 0xc0c07d8385005b 0x50401485610666))))) (q (q (q (q (w 0x197c2fc817d0c8e 0x1401380150032 0xa04142801c802b 0x440f8890305a6) (w 0x1474015856101f6 0x193c01780f50172 0x5411c80930c16 0x40028019087a)) (q (w 0xc400240118c5a 0x4432f8019817e 0x46000803b002a 0x402980b50b0d) (w 0x43618586802b 0x24c0228096803b 0x140008011003a 0x161c0618030803b))) (q (q (w 0xc0a013c0050002 0x2444201836b0efa 0x12742b382d90782 0x50401380930052) (w 0x199c0be864d0752 0x190431985ff003a 0x15d200ec001000a 0x7ac181402781ca)) (q (w 0x61402080e50a8e 0x18240038065001e 0x9c00280890bd6 0x22540f585f2801f) (w 0x1bb403485510606 0x1c032800f0be2 0x740088089004e 0xb94084400f800a)))) (q (q (q (w 0x9e18183850efa 0x15e41f689f70a8d 0x5041e08403004e 0xa600285790752) (w 0x120c13f80751379 0xa4032882d0916 0x15e42c1817d0af6 0xa6002808901ca)) (q (w 0x23bc2f9800d00c9 0x17c42fd807d02fa 0x74008800f0052 0xa8c45b8302801b) (w 0x81401f89030932 0x3e00280b3087a 0x3c30980210229 0x3e00286090bd6))) (q (q (w 0x17bc05580030bd9 0x142f58609001e 0x63405b8664801f 0x2c2010c0050166) (w 0xe1406c84c70092 0xa607d83330606 0xb4415180b30aca 0x90400280f5040a)) (q (w 0x5044c38177006a 0x5f400b8005040a 0x121c1e040178042 0x24441d482a306d6) (w 0x3d4102814105a2 0x1202010c0050126 0x19244e88303082e 0x3c31e84990042)))))) (q (q (q (q (q (w 0xe62010c01108ae 0x157401280b90302 0xa2012c005040a 0x81416882a30166) (w 0xd4012800501ea 0xb444c381770552 0x17ac10281411392 0x27c07a88991096)) (q (w 0x24a012c0050126 0xb2014c0050a06 0xa42ad80fb0666 0x840be80250e56) (w 0x4400e800f002e 0x1342ba4017801a 0x38c0054021800e 0x8403282d30502))) (q (q (w 0x140238011040a 0x38c07581968017 0xf400385750176 0x76409c402180ca) (w 0xfb4142842f139a 0x28c19380b905a2 0x44102800b0042 0x3400a80470472)) (q (w 0x160a005c0050002 0x34005804d0032 0xc0c24989de8017 0x10f42c38623000e) (w 0x4a006c0010016 0x2c0068001003e 0x161c0048666801b 0x7c01140098002)))) (q (q (q (w 0x26005800d0012 0x184432d8003012d 0x2e00280010126 0x2c33387b900f1) (w 0x14c319801d01ea 0x40048011040a 0x24c309400b800a 0x60c424400d800a)) (q (w 0x413683a9034a 0xf402b81488027 0x10f403f81150026 0x182410282d10472) (w 0x3c023851d064e 0x3400387f70016 0x4e00280090022 0xc085815f0c49))) (q (q (w 0xb4413686090472 0x340238327040a 0x1fdc0098001000a 0x44007800d000e) (w 0x17f2001c00b0012 0x199400c8631002e 0x90404540078006 0x360058007002e)) (q (w 0xc006825b0c5d 0x21842b1400d8016 0x14038801b00c2 0xc003800d00ce) (w 0x1e00480110016 0x9b4146806b1091 0x17cc1d4832705a2 0x17d42f885fb02fa))))) (q (q (q (w 0x2410280f5002e 0x400880070006 0x261c2ab400d800a 0x5041e08403004e) (w 0x17bc0be86270752 0x81400686250c5e 0x44001800b0012 0x7644414009800a)) (q (w 0xb44136828d1092 0x814329863d064e 0x8e400880070006 0x640008005008e) (w 0x10d0012 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h108 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u105 := (R (R (R (R u106 (R Z2166 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2169 u74 74) 106) u108 108) u110 110) u122 122)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u41 := (R u105 Z2064 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737339 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1197 32),(R (R (R Z2802 u102 102) u114 114) u120 120),(R Z4083 u107 107)⟩,⟨Z405,Z1500,(R (R Z3258 u123 123) u125 125),Z405⟩,⟨(R u79 Z810 79),(R u101 Z1896 101),Z3661,(R u79 Z810 79)⟩,⟨Z1022,(R u79 Z2417 79),(R Z3936 u120 120),Z1022⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R Z2855 u120 120),(R Z4131 u107 107)⟩,⟨Z528,(R Z1548 u96 96),Z3321,Z528⟩,⟨Z897,(R u101 Z1988 101),Z3752,Z897⟩,⟨(R u85 Z1065 85),(R (R Z2484 u108 108) u110 110),(R Z4002 u114 114),(R u85 Z1065 85)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4147 u114 114)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1601 u96 96),Z3417,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z945,(R Z2034 u36 36),Z3870,Z945⟩,⟨(R u85 Z1108 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4025,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1440,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4163 u120 120)⟩,⟨(R u79 Z765 79),(R Z1788 u36 36),Z3521,(R u79 Z765 79)⟩,⟨Z982,Z2343,(R Z3914 u120 120),Z982⟩,⟨(R u85 Z1158 85),(R u37 (R u21 Z2716 21) 37),Z4045,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),Z2813,Z4092⟩,⟨(R u1 Z420 1),(R u32 Z1511 32),(R (R Z3263 u123 123) u125 125),(R u1 Z420 1)⟩,⟨(R u78 Z818 78),(R u37 Z1913 37),Z3668,(R u78 Z818 78)⟩,⟨Z1033,Z2435,Z3981,Z1033⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2869,Z4135⟩,⟨(R u79 Z543 79),(R u32 Z1558 32),Z3326,(R u79 Z543 79)⟩,⟨Z901,(R u101 Z1998 101),Z3774,Z901⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2490 57),Z4008,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1390 u89 89) u123 123),(R (R Z3104 u108 108) u122 122),Z4151⟩,⟨(R (R Z614 u74 74) u108 108),(R u32 Z1620 32),Z3428,(R (R Z614 u74 74) u108 108)⟩,⟨Z957,(R u100 Z2055 100),Z3898,Z957⟩,⟨Z1129,(R (R Z2641 u113 113) u123 123),Z4029,Z1129⟩⟩,⟨⟨(R Z349 u69 69),(R Z1445 u96 96),(R (R Z3206 u122 122) u125 125),Z4167⟩,⟨(R u79 Z773 79),Z1810,Z3546,(R u79 Z773 79)⟩,⟨Z989,(R (R Z2355 u14 14) u42 42),Z3920,Z989⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2742 85) 101),Z4049,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1230 u96 96) u120 120),Z2824,Z4101⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1525 u14 14),Z3302,(R (R Z481 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),Z3691,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1040,Z2450,Z3985,Z1040⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4139⟩,⟨(R (R Z562 u73 73) u107 107),(R Z1579 u15 15),Z3352,(R (R Z562 u73 73) u107 107)⟩,⟨Z920,Z2019,Z3820,Z920⟩,⟨(R u21 Z1080 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4013,(R u21 Z1080 21)⟩⟩,⟨⟨Z184,Z1423,(R u57 Z3117 57),(R Z4155 u120 120)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3495,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z968,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3902,Z968⟩,⟨(R u21 Z1140 21),(R (R Z2646 u113 113) u123 123),Z4033,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z378 u136 136),(R u21 Z1455 21),Z3211,(R Z378 u136 136)⟩,⟨(R u32 Z794 32),(R u100 Z1854 100),Z3608,(R u32 Z794 32)⟩,⟨Z1001,Z2387,Z3924,Z1001⟩,⟨Z1182,Z2766,(R Z4057 u114 114),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2850,(R Z4127 u107 107)⟩,⟨Z516,(R u78 Z1543 78),(R (R Z3316 u96 96) u120 120),Z516⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1973 37),Z3742,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1057 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3998 u107 107),(R u21 Z1057 21)⟩⟩,⟨⟨Z149,Z1341,(R u57 Z2927 57),(R Z4143 u114 114)⟩,⟨Z570,(R u79 Z1596 79),Z3359,Z570⟩,⟨Z936,Z2026,Z3825,Z936⟩,⟨(R u85 Z1103 85),Z2606,Z4017,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1430,Z3166,Z4159⟩,⟨(R (R u78 Z721 78) u110 110),Z1765,Z3501,(R (R u78 Z721 78) u110 110)⟩,⟨Z972,(R u37 Z2290 37),(R Z3910 u114 114),Z972⟩,⟨(R u21 Z1144 21),(R u100 Z2693 100),Z4041,(R u21 Z1144 21)⟩⟩,⟨⟨Z400,(R Z1470 u157 157),(R (R (R Z3232 u59 59) u64 64) u191 191),Z400⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1875 37),Z3644,(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2399,(R Z3932 u114 114),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1191 32),Z2771,(R Z4061 u120 120),(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1199 32),Z2806,Z4085⟩,⟨(R u1 Z408 1),(R u32 Z1501 32),(R (R Z3259 u123 123) u125 125),(R u1 Z408 1)⟩,⟨(R u79 Z812 79),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u109 109),Z3663,(R u79 Z812 79)⟩,⟨Z1026,(R u79 Z2418 79),Z3937,Z1026⟩⟩,⟨⟨(R u65 Z115 65),Z1293,(R Z2856 u120 120),(R Z4132 u107 107)⟩,⟨Z532,Z1553,Z3322,Z532⟩,⟨Z898,(R u101 Z1995 101),Z3753,Z898⟩,⟨(R u85 Z1068 85),(R Z2485 u110 110),Z4004,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z3100 u122 122) u123 123),Z4148⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1608 32),Z3418,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z946,(R u100 Z2042 100),Z3871,Z946⟩,⟨(R u85 Z1109 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4026 u114 114),(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1441 u96 96),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4164 u120 120)⟩,⟨(R u79 Z766 79),(R u100 Z1797 100),Z3522,(R u79 Z766 79)⟩,⟨Z983,(R (R Z2351 u14 14) u42 42),Z3915,Z983⟩,⟨(R u85 Z1159 85),(R u37 (R u21 Z2719 21) 37),(R Z4046 u120 120),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1205,Z2814,(R Z4095 u120 120)⟩,⟨(R (R Z429 u41 41) u137 137),(R u32 Z1513 32),Z3291,(R (R Z429 u41 41) u137 137)⟩,⟨Z821,Z1958,Z3670,Z821⟩,⟨Z1037,Z2437,Z3982,Z1037⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2875,Z4136⟩,⟨(R u79 Z544 79),(R u32 Z1560 32),Z3327,(R u79 Z544 79)⟩,⟨Z903,(R u101 Z2000 101),Z3810,Z903⟩,⟨Z1076,Z2511,(R Z4009 u120 120),Z1076⟩⟩,⟨⟨Z175,(R (R Z1391 u89 89) u123 123),(R u57 Z3106 57),Z4152⟩,⟨(R (R Z615 u74 74) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3445,(R (R Z615 u74 74) u108 108)⟩,⟨Z959,Z2188,Z3899,Z959⟩,⟨(R u21 Z1130 21),(R (R Z2642 u113 113) u123 123),(R Z4030 u120 120),(R u21 Z1130 21)⟩⟩,⟨⟨Z353,(R Z1446 u96 96),(R (R (R Z3207 u110 110) u122 122) u125 125),Z353⟩,⟨(R u79 Z774 79),(R u100 (R u98 Z1845 98) 100),Z3557,(R u79 Z774 79)⟩,⟨Z990,Z2382,Z3921,Z990⟩,⟨(R u85 Z1170 85),Z2753,Z4051,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1232 u96 96) u120 120),Z2829,(R Z4124 u107 107)⟩,⟨(R (R Z484 u14 14) u42 42),(R u78 Z1532 78),(R (R Z3312 u96 96) u120 120),(R (R Z484 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1969 37),Z3692,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1041,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3986,Z1041⟩⟩,⟨⟨Z139,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4140⟩,⟨Z565,(R u79 Z1591 79),Z3353,Z565⟩,⟨(R (R Z932 u66 66) u114 114),Z2020,Z3821,(R (R Z932 u66 66) u114 114)⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2565 u34 34) u52 52) u58 58) u178 178),Z4014,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z185 100),Z1424,(R u57 Z3118 57),Z4156⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3496,(R u79 (R u78 Z647 78) 79)⟩,⟨Z969,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3904,Z969⟩,⟨(R u21 Z1141 21),(R u100 Z2681 100),Z4034,(R u21 Z1141 21)⟩⟩,⟨⟨Z391,(R u21 Z1456 21),Z3226,Z391⟩,⟨Z795,(R (R u100 Z1869 100) u108 108),Z3610,Z795⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2388,Z3926,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1187 32),Z2767,Z4058,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u57 Z1248 57),Z2851,(R Z4128 u107 107)⟩,⟨Z520,Z1544,Z3317,Z520⟩,⟨Z883,(R u101 Z1985 101),Z3746,Z883⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2481,Z3999,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z152,Z1358,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z4144 u114 114) u120 120)⟩,⟨Z576,Z1597,Z3378,Z576⟩,⟨Z941,Z2027,Z3854,Z941⟩,⟨(R u85 Z1104 85),Z2610,Z4018,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1434,Z3167,Z4160⟩,⟨(R (R u78 (R Z723 u74 74) 78) u110 110),Z1782,Z3505,(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨Z979,(R u37 Z2291 37),Z3911,Z979⟩,⟨(R Z1154 u151 151),(R (R Z2695 u114 114) u120 120),(R Z4042 u114 114),(R Z1154 u151 151)⟩⟩,⟨⟨Z401,(R u85 Z1475 85),(R (R (R Z3233 u59 59) u64 64) u191 191),Z401⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1879 37),Z3645,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1016,(R Z2404 u15 15),Z3933,Z1016⟩,⟨(R u32 Z1193 32),Z2776,Z4062,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1200 32),Z2811,(R Z4087 u114 114)⟩,⟨(R u1 Z414 1),(R u32 Z1504 32),(R (R Z3260 u123 123) u125 125),(R u1 Z414 1)⟩,⟨(R u78 Z814 78),(R u37 Z1907 37),Z3665,(R u78 Z814 78)⟩,⟨Z1028,(R u79 Z2428 79),Z3938,Z1028⟩⟩,⟨⟨(R u65 Z116 65),Z1305,Z2862,(R Z4133 u114 114)⟩,⟨(R Z533 u15 15),(R u32 Z1554 32),Z3323,(R Z533 u15 15)⟩,⟨Z899,(R u101 Z1996 101),Z3754,Z899⟩,⟨(R u85 Z1069 85),(R Z2486 u108 108),Z4006,(R u85 Z1069 85)⟩⟩,⟨⟨Z172,(R Z1388 u89 89),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4149⟩,⟨(R Z612 u74 74),(R u32 Z1609 32),Z3424,(R Z612 u74 74)⟩,⟨Z954,(R u100 Z2044 100),Z3872,Z954⟩,⟨(R u85 Z1111 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4027,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1442 u96 96),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4165⟩,⟨(R u79 Z771 79),(R u100 Z1798 100),Z3524,(R u79 Z771 79)⟩,⟨Z985,(R (R Z2352 u14 14) u42 42),Z3916,Z985⟩,⟨(R u85 Z1166 85),(R u37 (R u21 Z2720 21) 37),Z4047,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1214,Z2815,Z4097⟩,⟨Z462,(R u32 Z1515 32),Z3293,Z462⟩,⟨Z830,(R u37 Z1959 37),Z3689,Z830⟩,⟨Z1038,Z2439,Z3983,Z1038⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4137 u120 120)⟩,⟨Z546,(R u32 Z1562 32),Z3328,Z546⟩,⟨Z906,Z2009,Z3816,Z906⟩,⟨(R u21 Z1077 21),Z2548,(R Z4010 u120 120),(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1393 u89 89) u123 123),(R u57 Z3111 57),Z4153⟩,⟨(R Z616 u108 108),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3488,(R Z616 u108 108)⟩,⟨Z962,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3900,Z962⟩,⟨(R u21 Z1131 21),(R Z2643 u113 113),Z4031,(R u21 Z1131 21)⟩⟩,⟨⟨Z371,(R u21 Z1449 21),(R (R (R Z3209 u110 110) u122 122) u125 125),Z371⟩,⟨(R u79 Z775 79),(R u100 (R u98 Z1847 98) 100),Z3598,(R u79 Z775 79)⟩,⟨Z992,Z2383,Z3922,Z992⟩,⟨(R u85 Z1171 85),Z2764,(R Z4055 u107 107),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2832,(R (R Z4125 u107 107) u114 114)⟩,⟨Z512,Z1533,(R (R Z3314 u96 96) u120 120),Z512⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1970 37),Z3694,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1044 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3991,(R u21 Z1044 21)⟩⟩,⟨⟨Z141,(R (R (R Z1339 u74 74) u89 89) u122 122),(R u57 Z2923 57),(R Z4141 u114 114)⟩,⟨Z566,Z1592,Z3355,Z566⟩,⟨(R (R Z933 u66 66) u114 114),Z2021,Z3823,(R (R Z933 u66 66) u114 114)⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),Z4015,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1428,Z3129,Z4157⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1672 1) 37),Z3498,(R u78 Z705 78)⟩,⟨Z970,(R u37 Z2278 37),(R Z3908 u107 107),Z970⟩,⟨(R u21 Z1142 21),Z2682,Z4036,(R u21 Z1142 21)⟩⟩,⟨⟨Z392,(R u21 Z1458 21),Z3227,Z392⟩,⟨(R u32 Z796 32),(R u37 Z1873 37),Z3613,(R u32 Z796 32)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2390,(R Z3930 u107 107),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1189,Z2768,Z4059,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u57 Z1251 57),Z2852,(R (R Z4129 u107 107) u120 120)⟩,⟨Z521,(R u78 Z1545 78),Z3318,Z521⟩,⟨Z894,(R u101 Z1986 101),Z3747,Z894⟩,⟨(R u85 Z1061 85),(R (R Z2482 u108 108) u110 110),Z4000,(R u85 Z1061 85)⟩⟩,⟨⟨Z155,(R (R (R Z1363 u28 28) u59 59) u155 155),Z3052,(R Z4145 u114 114)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1598 79),Z3384,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z943,Z2031,Z3866,Z943⟩,⟨(R u85 Z1106 85),Z2613,Z4020,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1435,Z3168,Z4161⟩,⟨(R u79 Z762 79),Z1785,Z3506,(R u79 Z762 79)⟩,⟨Z980,(R (R Z2299 u41 41) u173 173),Z3912,Z980⟩,⟨(R u85 Z1156 85),Z2700,Z4043,(R u85 Z1156 85)⟩⟩,⟨⟨Z403,(R u85 Z1487 85),(R (R (R Z3234 u59 59) u64 64) u191 191),Z403⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1882 37),Z3649,(R u79 (R u78 Z807 78) 79)⟩,⟨Z1020,(R Z2406 u15 15),Z3934,Z1020⟩,⟨Z1195,Z2777,Z4063,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1201,Z2812,Z4089⟩,⟨(R u1 Z417 1),Z1507,(R Z3261 u125 125),(R u1 Z417 1)⟩,⟨(R u78 Z816 78),(R u37 Z1908 37),Z3666,(R u78 Z816 78)⟩,⟨Z1030,(R (R Z2429 u107 107) u109 109),Z3939,Z1030⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2863,Z4134⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),Z3325,(R Z538 u15 15)⟩,⟨Z900,(R u101 Z1997 101),Z3756,Z900⟩,⟨(R u85 Z1073 85),(R (R Z2487 u108 108) u110 110),Z4007,(R u85 Z1073 85)⟩⟩,⟨⟨Z173,(R (R Z1389 u89 89) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4150 u120 120)⟩,⟨(R (R Z613 u74 74) u108 108),(R u32 Z1614 32),Z3427,(R (R Z613 u74 74) u108 108)⟩,⟨Z956,Z2046,Z3895,Z956⟩,⟨(R u85 Z1112 85),Z2630,Z4028,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1443 u96 96),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4166⟩,⟨(R u79 Z772 79),(R u100 Z1801 100),Z3525,(R u79 Z772 79)⟩,⟨Z988,(R (R Z2354 u14 14) u42 42),Z3917,Z988⟩,⟨(R u85 Z1167 85),(R u101 (R u85 Z2736 85) 101),Z4048,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,Z2823,Z4099⟩,⟨Z473,Z1518,Z3296,Z473⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),Z3690,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1039,Z2444,Z3984,Z1039⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1336 u89 89) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4138⟩,⟨(R u79 Z555 79),Z1571,Z3351,(R u79 Z555 79)⟩,⟨Z908,Z2011,Z3817,Z908⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2562 u34 34) u52 52) u58 58) u178 178),Z4012,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1422,(R u57 Z3112 57),(R Z4154 u120 120)⟩,⟨(R (R Z617 u74 74) u108 108),(R (R (R u32 Z1630 32) u64 64) u160 160),Z3491,(R (R Z617 u74 74) u108 108)⟩,⟨Z967,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3901,Z967⟩,⟨(R u21 Z1133 21),(R (R Z2644 u113 113) u123 123),Z4032,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z374 u136 136),(R u21 Z1452 21),(R (R Z3210 u110 110) u122 122),(R Z374 u136 136)⟩,⟨Z777,(R u100 (R u98 Z1848 98) 100),Z3602,Z777⟩,⟨Z995,Z2385,Z3923,Z995⟩,⟨Z1180,Z2765,Z4056,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2849,(R Z4126 u107 107)⟩,⟨Z515,(R u78 Z1536 78),(R (R Z3315 u96 96) u120 120),Z515⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),Z3696,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1046 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3997 u107 107),(R u21 Z1046 21)⟩⟩,⟨⟨Z146,(R (R Z1340 u74 74) u122 122),(R u57 Z2925 57),(R Z4142 u114 114)⟩,⟨Z567,(R u79 Z1595 79),Z3357,Z567⟩,⟨(R (R Z934 u66 66) u114 114),Z2025,Z3824,(R (R Z934 u66 66) u114 114)⟩,⟨(R u21 Z1085 21),Z2594,Z4016,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1429,Z3158,Z4158⟩,⟨(R (R u78 (R Z720 u74 74) 78) u110 110),(R u37 (R u1 Z1678 1) 37),Z3500,(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨Z971,(R u37 Z2284 37),Z3909,Z971⟩,⟨(R u21 Z1143 21),(R u100 Z2683 100),(R Z4040 u107 107),(R u21 Z1143 21)⟩⟩,⟨⟨Z395,(R u21 Z1462 21),Z3231,Z395⟩,⟨(R u32 Z797 32),(R u37 Z1874 37),Z3642,(R u32 Z797 32)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2394,Z3931,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1190 32),Z2770,Z4060,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1256,(R Z2853 u120 120),(R Z4130 u107 107)⟩,⟨Z522,(R u78 Z1546 78),Z3319,Z522⟩,⟨Z896,(R u101 Z1987 101),Z3749,Z896⟩,⟨(R u85 Z1064 85),(R (R Z2483 u108 108) u110 110),(R Z4001 u114 114),(R u85 Z1064 85)⟩⟩,⟨⟨Z158,(R (R (R Z1364 u28 28) u59 59) u155 155),Z3096,(R Z4146 u114 114)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1599 79),Z3412,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z944,(R Z2033 u36 36),Z3868,Z944⟩,⟨(R u85 Z1107 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4024 u107 107),(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1436,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4162 u120 120)⟩,⟨(R u79 Z763 79),(R Z1787 u36 36),Z3519,(R u79 Z763 79)⟩,⟨Z981,Z2332,Z3913,Z981⟩,⟨(R u85 Z1157 85),(R u37 (R u21 Z2710 21) 37),Z4044,(R u85 Z1157 85)⟩⟩,⟨⟨Z404,(R (R Z1496 u89 89) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191),Z404⟩,⟨(R u79 Z808 79),(R u37 (R Z1888 u5 5) 37),Z3651,(R u79 Z808 79)⟩,⟨Z1021,Z2416,Z3935,Z1021⟩,⟨(R u32 Z1196 32),Z2778,Z4064,(R u32 Z1196 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
