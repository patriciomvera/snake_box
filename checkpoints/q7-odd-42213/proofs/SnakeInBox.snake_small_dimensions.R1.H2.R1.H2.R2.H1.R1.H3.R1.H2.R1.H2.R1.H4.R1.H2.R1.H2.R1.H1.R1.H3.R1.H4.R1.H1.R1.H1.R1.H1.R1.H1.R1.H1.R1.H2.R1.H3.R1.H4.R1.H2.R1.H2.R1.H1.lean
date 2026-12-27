import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2733141 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819308711) (lf 9445746397716005191888) (lf 3178861)) (node (lf 1543675923) (lf 140200686117051) (lf 16980484325) (lf 1543675923)) (node (lf 15101075617) (lf 7315529805) (lf 1153058410315186392) (lf 15101075617)) (node (lf 15906218149) (lf 15034163414) (lf 3293443) (lf 15906218149))) (node (node (lf 13221601413) (lf 106115288703145) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 5838659591) (lf 35738356162593) (lf 16040911023) (lf 5838659591)) (node (lf 125906229502117) (lf 7449731143) (lf 16846119099) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 3326241) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 1548349) (lf 131407143297191) (lf 139650862661696)) (node (lf 155037179535378) (lf 6778560517) (lf 1153052362061512880) (lf 155037179535378)) (node (lf 15503581351) (lf 6510223377) (lf 69827176546366) (lf 15503581351)) (node (lf 11879686313) (lf 69825498701903) (lf 3178801) (lf 11879686313))) (node (node (lf 9731940485) (lf 12953559221) (lf 8121032745) (lf 9731940485)) (node (lf 999887088542466190) (lf 5436399625) (lf 1859795) (lf 999887088542466190)) (node (lf 163831125229612) (lf 1761367) (lf 17249067201) (lf 163831125229612)) (node (lf 1466515) (lf 14967070935) (lf 3244363) (lf 1466515)))) (node (node (node (lf 1204357) (lf 855785096216887446) (lf 9445746396616225063072) (lf 3162479)) (node (lf 14161191059) (lf 12953575599) (lf 16980484269) (lf 14161191059)) (node (lf 55528357437477) (lf 6241755149) (lf 1153058409375531192) (lf 55528357437477)) (node (lf 4228259887) (lf 6241869907) (lf 3178765) (lf 4228259887))) (node (node (lf 2617319431) (lf 4228358203) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 14429642899) (lf 35738289045536) (lf 131407143362735) (lf 14429642899)) (node (lf 1026915284316102788) (lf 4058707078566841466894) (lf 68727664902236) (lf 1026915284316102788)) (node (lf 35737416605737) (lf 139103322218715) (lf 3309861) (lf 35737416605737))) (node (node (lf 73735) (lf 35738221977645) (lf 9076870068535266164902) (lf 1884262)) (node (lf 10403094669) (lf 1630279) (lf 1007667) (lf 10403094669)) (node (lf 26940786647049) (lf 14027448465) (lf 9445881521099734106302) (lf 26940786647049)) (node (lf 106114751733905) (lf 12913288357932669026382) (lf 3326257) (lf 106114751733905))) (node (node (lf 11745239183) (lf 16980123837) (lf 15638257833) (lf 11745239183)) (node (lf 1318945) (lf 57179973910536) (lf 17114800375) (lf 1318945)) (node (lf 1417261) (lf 51682885648406) (lf 17249050849) (lf 1417261)) (node (lf 32988906012708) (lf 17114587351) (lf 3178833) (lf 32988906012708)))) (node (node (node (lf 4630585349) (lf 1107989974287171734) (lf 1876069) (lf 3309935)) (node (lf 1220629) (lf 17114325179) (lf 139104127393965) (lf 1220629)) (node (lf 55528894341157) (lf 14832738501) (lf 8389615675) (lf 55528894341157)) (node (lf 7449600047) (lf 6376087579) (lf 3277077) (lf 7449600047))) (node (node (lf 4764917767) (lf 12819341499) (lf 56631493189671) (lf 1474612)) (node (lf 14429642887) (lf 7121298999747529801888) (lf 16040960177) (lf 14429642887)) (node (lf 56627600613383) (lf 16040714439) (lf 1153060609606910172) (lf 56627600613383)) (node (lf 11215841098488869093392) (lf 15101305037) (lf 3309863) (lf 11215841098488869093392))) (node (node (lf 2751602697) (lf 11658900736126696767532) (lf 7047274597) (lf 123159664394326)) (node (lf 990895282853200020) (lf 5839052807) (lf 67076786634802) (lf 990895282853200020)) (node (lf 468400752277356552) (lf 15101206673) (lf 9408965512754617893054) (lf 468400752277356552)) (node (lf 1466419) (lf 15101321435) (lf 3277119) (lf 1466419))) (node (node (lf 927837190414786694) (lf 16980091053) (lf 136904835899561) (lf 927837190414786694)) (node (lf 53330676293649) (lf 181425459019852) (lf 17114783975) (lf 53330676293649)) (node (lf 4094009381) (lf 122610110881991) (lf 17249018049) (lf 4094009381)) (node (lf 103916265447589) (lf 53332690051105) (lf 3178845) (lf 103916265447589)))) (node (node (node (lf 10000343173) (lf 16711622837) (lf 486445941139456068) (lf 3219847)) (node (lf 12147925139) (lf 2089151) (lf 1648378493358686254) (lf 12147925139)) (node (lf 125905692598437) (lf 5436465223) (lf 16980599003) (lf 125905692598437)) (node (lf 11745419407) (lf 14967070875) (lf 3277079) (lf 11745419407))) (node (node (lf 13355786375) (lf 16845889723) (lf 468430992672604198) (lf 123158187999296)) (node (lf 2147663892) (lf 9445602264933327044768) (lf 1153052362330144976) (lf 2147663892)) (node (lf 11745435815) (lf 1712209) (lf 1153060608667254972) (lf 11745435815)) (node (lf 106114751783057) (lf 53332690034775) (lf 3244331) (lf 106114751783057))) (node (node (lf 92918464454791) (lf 12685107381) (lf 7047274537) (lf 139653010145376)) (node (lf 14966595735) (lf 127008023109831) (lf 2023603) (lf 14966595735)) (node (lf 8560118005452542083208) (lf 1522266157846519826) (lf 141304359002305) (lf 8560118005452542083208)) (node (lf 1482931) (lf 140202833862863) (lf 3293509) (lf 1482931))) (node (node (lf 7674566190327676371080) (lf 69823350956079) (lf 68726792429645) (lf 7674566190327676371080)) (node (lf 1843361) (lf 14631420108) (lf 2023655) (lf 1843361)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 3195139) (lf 12685025453)) (node (lf 828761849185206420) (lf 53332622835744) (lf 3244383) (lf 828761849185206420))))) (node (node (node (node (lf 155653) (lf 12819308695) (lf 9445746397716005191840) (lf 3195245)) (node (lf 5570207763) (lf 12953575599) (lf 15906676941) (lf 5570207763)) (node (lf 123708011454609) (lf 6241755205) (lf 1153058410315186360) (lf 123708011454609)) (node (lf 15906349229) (lf 16644776150) (lf 3318163) (lf 15906349229))) (node (node (lf 11074183301) (lf 136902151184565) (lf 1062977070778040484) (lf 105564391079976)) (node (lf 1252047976952643590) (lf 35738221944865) (lf 17114718415) (lf 1252047976952643590)) (node (lf 125905692565637) (lf 5302181903) (lf 1144052860663316666) (lf 125905692565637)) (node (lf 1450033) (lf 68725987057741) (lf 3178789) (lf 1450033))) (node (node (lf 13356032135) (lf 35738222026805) (lf 9076870068535266394310) (lf 1753174)) (node (lf 1269907) (lf 1459221259950268420) (lf 1153051262549885104) (lf 1269907)) (node (lf 15503515783) (lf 12396644407632502292496) (lf 69827176415294) (lf 15503515783)) (node (lf 106114751766673) (lf 69825364451415) (lf 3211569) (lf 106114751766673))) (node (node (lf 11611021453) (lf 139101174472885) (lf 15638257893) (lf 11611021453)) (node (lf 999903581619568790) (lf 57179973926980) (lf 1859763) (lf 999903581619568790)) (node (lf 1433773) (lf 52232641470535) (lf 141304358772929) (lf 1433773)) (node (lf 1482805) (lf 17114587355) (lf 3260747) (lf 1482805)))) (node (node (node (lf 1204359) (lf 1107989974287270054) (lf 6913040483) (lf 3211631)) (node (lf 14161207443) (lf 140200686117039) (lf 15906480301) (lf 14161207443)) (node (lf 29139809902597) (lf 14027432133) (lf 2056315) (lf 29139809902597)) (node (lf 7449485359) (lf 8255152219) (lf 3178773) (lf 7449485359))) (node (node (lf 4764803079) (lf 8254890043) (lf 1892455) (lf 136350717116456)) (node (lf 1237127) (lf 35738154827808) (lf 1144045712428351662) (lf 1237127)) (node (lf 1368103) (lf 14027448519) (lf 68727664902204) (lf 1368103)) (node (lf 26941055115281) (lf 15101305051) (lf 3162407) (lf 26941055115281))) (node (node (lf 2751537159) (lf 68723839311925) (lf 9076870067985174806694) (lf 2031736)) (node (lf 12684845197) (lf 5839118407) (lf 811091) (lf 12684845197)) (node (lf 468400752277372964) (lf 15101206733) (lf 9445881521099733975230) (lf 468400752277372964)) (node (lf 12953460905) (lf 12913288357382577635406) (lf 3227955) (lf 12953460905))) (node (node (lf 13892722831) (lf 12685058221) (lf 136904835915945) (lf 13892722831)) (node (lf 4362346513) (lf 647245) (lf 16712130791) (lf 4362346513)) (node (lf 3288703013) (lf 47834259308566) (lf 17249050817) (lf 3288703013)) (node (lf 32988906012692) (lf 17114587343) (lf 3293521) (lf 32988906012692)))) (node (node (node (lf 2483200005) (lf 1107989973884518550) (lf 59930162520101) (lf 3342703)) (node (lf 3556941843) (lf 17114325179) (lf 1957999) (lf 3556941843)) (node (lf 55528894275589) (lf 15906480325) (lf 8523833435) (lf 55528894275589)) (node (lf 11879702695) (lf 14832853203) (lf 3293461) (lf 11879702695))) (node (node (lf 4765048839) (lf 12685107355) (lf 61029808136231) (lf 123157382692916)) (node (lf 2214780949) (lf 9445602264933595545776) (lf 17248936113) (lf 2214780949)) (node (lf 56628003266567) (lf 13893165199) (lf 1153060609606910140) (lf 56628003266567)) (node (lf 11215908654132681342992) (lf 16980386013) (lf 3326247) (lf 11215908654132681342992))) (node (node (lf 139273) (lf 106115557187765) (lf 57731273498665) (lf 125359358771296)) (node (lf 990895282853200012) (lf 6912794631) (lf 2056439) (lf 990895282853200012)) (node (lf 101716168319113) (lf 1008921229322190992) (lf 141304359002361) (lf 101716168319113)) (node (lf 3959857203) (lf 123710025162959) (lf 3350935) (lf 3959857203))) (node (node (lf 44533509529617) (lf 9298023808194401697964) (lf 16712016041) (lf 44533509529617)) (node (lf 1297089473536073744) (lf 1695949) (lf 17114783959) (lf 1297089473536073744)) (node (lf 7315234853) (lf 119311441649815) (lf 17248821441) (lf 7315234853)) (node (lf 101716973625493) (lf 53332689952801) (lf 3195229) (lf 101716973625493)))) (node (node (node (lf 11074084997) (lf 12953526441) (lf 486445941139456036) (lf 105562780467216)) (node (lf 12147925125) (lf 17114325167) (lf 1648386740299874350) (lf 12147925125)) (node (lf 99517145063557) (lf 6376005711) (lf 16980598971) (lf 99517145063557)) (node (lf 16040452263) (lf 14698569883) (lf 3293463) (lf 16040452263))) (node (node (lf 11208351879) (lf 12550824091) (lf 495453140528185382) (lf 125357211287616)) (node (lf 1476558856) (lf 9445602263833815416992) (lf 1153052362330144944) (lf 1476558856)) (node (lf 11342766215) (lf 6510223439) (lf 2089087) (lf 11342766215)) (node (lf 12953460911) (lf 69825498701915) (lf 3260715) (lf 12953460911))) (node (node (lf 92918464454789) (lf 139100906021045) (lf 8121032805) (lf 138553901154406)) (node (lf 10403111055) (lf 127008023044231) (lf 2056419) (lf 10403111055)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 17249067257) (lf 8560118009301034123400)) (node (lf 12550840499) (lf 15101321423) (lf 3342661) (lf 12550840499))) (node (node (lf 7674638256168252850316) (lf 1432179870104240174) (lf 68726792429613) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 1679437) (lf 2023639) (lf 15100813457)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 3227907) (lf 15906250925)) (node (lf 846776247694688404) (lf 53332488618016) (lf 3293535) (lf 846776247694688404))))) (node (node (node (node (lf 141838207991812) (lf 12416508055) (lf 9445746397716005126304) (lf 3309933)) (node (lf 5570224147) (lf 1581247) (lf 15906676909) (lf 5570224147)) (node (lf 1351717) (lf 7315497029) (lf 1153058410315055288) (lf 1351717)) (node (lf 1433647) (lf 16644833497) (lf 3326211) (lf 1433647))) (node (node (lf 13221666949) (lf 1116998273120764072) (lf 1044961022799544484) (lf 1376296)) (node (lf 1237139) (lf 35738289143856) (lf 17114718383) (lf 1237139)) (node (lf 125906229436549) (lf 7449862223) (lf 2072701) (lf 125906229436549)) (node (lf 35737416622121) (lf 1567305453124927564) (lf 3195173) (lf 35737416622121))) (node (node (lf 1122313) (lf 68723839311931) (lf 9076870068535266394278) (lf 1835104)) (node (lf 1532059) (lf 125907840311429) (lf 1007715) (lf 1532059)) (node (lf 1035923583082487942) (lf 15101206735) (lf 69826371108926) (lf 1035923583082487942)) (node (lf 12953460909) (lf 69825364418639) (lf 3244337) (lf 12953460909))) (node (node (lf 13758505101) (lf 12953559213) (lf 136904835916005) (lf 13758505101)) (node (lf 999903581619568782) (lf 57179302821896) (lf 1728691) (lf 999903581619568782)) (node (lf 1532077) (lf 52232641372183) (lf 17249050873) (lf 1532077)) (node (lf 29140480991253) (lf 140202699579599) (lf 3293515) (lf 29140480991253)))) (node (node (node (lf 9798992004) (lf 1107989974287270038) (lf 194620404039779) (lf 3244399)) (node (lf 14161240211) (lf 17114341567) (lf 139104127590573) (lf 14161240211)) (node (lf 55528894308389) (lf 14832771277) (lf 8523849851) (lf 55528894308389)) (node (lf 4228243495) (lf 6376087635) (lf 3195157) (lf 4228243495))) (node (node (lf 1543626759) (lf 4228341811) (lf 61029808365639) (lf 139649252048936)) (node (lf 14429642887) (lf 106115691421857) (lf 17248936173) (lf 14429642887)) (node (lf 25841275035655) (lf 14966989007) (lf 68727664771132) (lf 25841275035655)) (node (lf 35737416605713) (lf 16980353243) (lf 3211559) (lf 35737416605713))) (node (node (lf 2751537157) (lf 68723839311917) (lf 1908841) (lf 2064508)) (node (lf 846764701211852940) (lf 6912860231) (lf 811059) (lf 846764701211852940)) (node (lf 468396903785332744) (lf 123709085556881) (lf 9445881521099197104318) (lf 468396903785332744)) (node (lf 11879653521) (lf 123710025195735) (lf 3277117) (lf 11879653521))) (node (node (lf 11745222791) (lf 139100905971885) (lf 16712016101) (lf 11745222791)) (node (lf 6509830161) (lf 745549) (lf 16712130775) (lf 6509830161)) (node (lf 4094042157) (lf 51682885550102) (lf 141304224555201) (lf 4094042157)) (node (lf 29140413874196) (lf 1843297) (lf 3162451) (lf 29140413874196)))) (node (node (node (lf 4630683653) (lf 12953526453) (lf 55531981545509) (lf 3252619)) (node (lf 3556941829) (lf 1564847) (lf 69826438291535) (lf 3556941829)) (node (lf 10773348923201055662084) (lf 13758931085) (lf 8523833403) (lf 10773348923201055662084)) (node (lf 12819243183) (lf 14967070931) (lf 3162391) (lf 12819243183))) (node (node (lf 10134560903) (lf 16845873339) (lf 495453140528414790) (lf 139650057355316)) (node (lf 1543675913) (lf 9445602264933595545760) (lf 16040730801) (lf 1543675913)) (node (lf 1324083581899038726) (lf 16040845519) (lf 1153060609606779068) (lf 1324083581899038726)) (node (lf 106114751783081) (lf 16980353229) (lf 3162411) (lf 106114751783081))) (node (node (lf 2751602697) (lf 12953559227) (lf 8121032807) (lf 126458870415456)) (node (lf 990895282853150860) (lf 56630687948871) (lf 2023651) (lf 990895282853150860)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 17249067261) (lf 8560118009301034123428)) (node (lf 3557187603) (lf 140202833862871) (lf 3178821) (lf 3557187603))) (node (node (lf 2951623176328392572936) (lf 1564735) (lf 1117020816129425576) (lf 2951623176328392572936)) (node (lf 1319057) (lf 1794253) (lf 2089207) (lf 1319057)) (node (lf 7315365933) (lf 9076798002144061571270) (lf 3162371) (lf 7315365933)) (node (lf 846777897163571364) (lf 53332622934096) (lf 3293533) (lf 846777897163571364)))) (node (node (node (lf 13221568645) (lf 16711688377) (lf 468429893160960036) (lf 1179664)) (node (lf 1237015) (lf 1581121) (lf 17114718439) (lf 1237015)) (node (lf 125906229469349) (lf 7449747535) (lf 17114816731) (lf 125906229469349)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3326231) (lf 16040583343))) (node (node (lf 13355835527) (lf 16845856923) (lf 128108608413863) (lf 126456722931776)) (node (lf 2147663880) (lf 1613893) (lf 1071986469257216176) (lf 2147663880)) (node (lf 15503532199) (lf 53331750412305) (lf 69827243663423) (lf 15503532199)) (node (lf 11879702673) (lf 53332690001999) (lf 3309867) (lf 11879702673))) (node (node (lf 92368171745412) (lf 16980091067) (lf 66527500738601) (lf 139653412798566)) (node (lf 12819062927) (lf 117661570228358) (lf 2056403) (lf 12819062927)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 141304358969569) (lf 8560118009301034107016)) (node (lf 12148170899) (lf 17114603743) (lf 3162443) (lf 12148170899))) (node (node (lf 7674638256168252850312) (lf 12953575611) (lf 1639370194458083372) (lf 7674638256168252850312)) (node (lf 15101075617) (lf 5436448837) (lf 2039929) (lf 15101075617)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 3252619) (lf 12684992677)) (node (lf 846777897163456660) (lf 123710025212121) (lf 3318163) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 16577454247) (lf 9445746397715736690848) (lf 3342701)) (node (lf 10134659219) (lf 17114341567) (lf 16980484301) (lf 10134659219)) (node (lf 29140078370853) (lf 7315628109) (lf 1121531562716496056) (lf 29140078370853)) (node (lf 3288719399) (lf 6376104027) (lf 3350935) (lf 3288719399))) (node (node (lf 13221798021) (lf 1531963) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 14429642899) (lf 35738289143840) (lf 140203773452463) (lf 14429642899)) (node (lf 810742502202318980) (lf 7449731087) (lf 68727732019293) (lf 810742502202318980)) (node (lf 26941189333009) (lf 1567320846287716428) (lf 3227941) (lf 26941189333009))) (node (node (lf 2751537159) (lf 68723570860085) (lf 9076843046387410583718) (lf 1867876)) (node (lf 1794203) (lf 13691822212) (lf 1007699) (lf 1794203)) (node (lf 1384489) (lf 123709085573265) (lf 9445881521099734106334) (lf 1384489)) (node (lf 11879686289) (lf 12913153249393756520526) (lf 3309873) (lf 11879686289))) (node (node (lf 9731956871) (lf 139101174472877) (lf 16712016103) (lf 9731956871)) (node (lf 999903581619536014) (lf 57179973926920) (lf 1126035161941164210) (lf 999903581619536014)) (node (lf 12483674284) (lf 51682885648454) (lf 141304224751809) (lf 12483674284)) (node (lf 33538661720085) (lf 14967038159) (lf 3342667) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 1107986675349635222) (lf 15504023779) (lf 3285391)) (node (lf 7748434236364146507923) (lf 1564859) (lf 130307497500845) (lf 7748434236364146507923)) (node (lf 55528088969221) (lf 15906513101) (lf 8389615707) (lf 55528088969221)) (node (lf 7449468967) (lf 8255168603) (lf 3227925) (lf 7449468967))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 61029808365607) (lf 105565196386356)) (node (lf 1761431) (lf 106115691323553) (lf 16040960209) (lf 1761431)) (node (lf 56628003282983) (lf 14966972615) (lf 68726725247036) (lf 56628003282983)) (node (lf 35737416572945) (lf 139103322218701) (lf 3227943) (lf 35737416572945))) (node (node (lf 73733) (lf 68723570810925) (lf 66527500755045) (lf 2080894)) (node (lf 990879889287708812) (lf 6912925767) (lf 679987) (lf 990879889287708812)) (node (lf 468400752277372936) (lf 14027432081) (lf 9445881518900173848766) (lf 468400752277372936)) (node (lf 12953460881) (lf 140202833862875) (lf 3211583) (lf 12953460881))) (node (node (lf 13892968591) (lf 16980091061) (lf 15638241449) (lf 13892968591)) (node (lf 6510092321) (lf 745551) (lf 2040055) (lf 6510092321)) (node (lf 7315267629) (lf 119311441748167) (lf 17249018081) (lf 7315267629)) (node (lf 32988905898004) (lf 53332690051153) (lf 3277139) (lf 32988905898004)))) (node (node (node (lf 4630814725) (lf 12416622761) (lf 59930162274341) (lf 3187075)) (node (lf 1243022085866012676) (lf 17114325167) (lf 69826438291503) (lf 1243022085866012676)) (node (lf 99517413531813) (lf 15906480269) (lf 17114833147) (lf 99517413531813)) (node (lf 12819226791) (lf 16846151899) (lf 3227927) (lf 12819226791))) (node (node (lf 11208302727) (lf 12819325083) (lf 495453140528414758) (lf 1572928)) (node (lf 2214764553) (lf 9445602264933595480224) (lf 17248886961) (lf 2214764553)) (node (lf 1324114368627269638) (lf 14966972559) (lf 1139548160517701820) (lf 1324114368627269638)) (node (lf 11879702697) (lf 1826911) (lf 3195179) (lf 11879702697))) (node (node (lf 335881) (lf 139101174472891) (lf 66527500754985) (lf 136354475212896)) (node (lf 10805797015) (lf 56630687883271) (lf 2023635) (lf 10805797015)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 141304359002337) (lf 8560081976655523119240)) (node (lf 1378133375302656018) (lf 15101321431) (lf 3227973) (lf 1378133375302656018))) (node (node (lf 6493974569610265067656) (lf 69823350956091) (lf 1941613) (lf 6493974569610265067656)) (node (lf 1581217) (lf 1794255) (lf 16577781975) (lf 1581217)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 3187075) (lf 11879686309)) (node (lf 846777897163571348) (lf 53332622934048) (lf 3211615) (lf 846777897163571348)))) (node (node (node (lf 11074117765) (lf 16711622825) (lf 486445941139210276) (lf 123154966773776)) (node (lf 5838659603) (lf 35738356260897) (lf 16040911055) (lf 5838659603)) (node (lf 99517413499013) (lf 6375989319) (lf 17114816699) (lf 99517413499013)) (node (lf 16040452239) (lf 1810525) (lf 3195163) (lf 16040452239))) (node (node (lf 11208417415) (lf 9224227824150620029082) (lf 127008828350631) (lf 138551351017536)) (node (lf 2147647496) (lf 6778626117) (lf 1153052362329948336) (lf 2147647496)) (node (lf 11745419399) (lf 6510223437) (lf 69827176546398) (lf 11745419399)) (node (lf 106114751766697) (lf 69825498701911) (lf 3326251) (lf 106114751766697))) (node (node (lf 1207006484530044932) (lf 106115557138605) (lf 7047258153) (lf 139654889193596)) (node (lf 855771900466610318) (lf 126457663250566) (lf 2056371) (lf 855771900466610318)) (node (lf 483373) (lf 119861130453138) (lf 17249067233) (lf 483373)) (node (lf 1532083) (lf 140202699612375) (lf 3195211) (lf 1532083))) (node (node (lf 7674638256168252833928) (lf 12953575611) (lf 1639378441399271468) (lf 7674638256168252833928)) (node (lf 12953329809) (lf 6241787981) (lf 141303956054201) (lf 12953329809)) (node (lf 11611185293) (lf 136904298930391) (lf 3260675) (lf 11611185293)) (node (lf 12416606375) (lf 123709890961569) (lf 3162467) (lf 12416606375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x842330c2cf06cd 0x7f2104c20909b2 0x84604d811f04d6 0x150a331c1d90419) (w 0xa2c0b346658a1a 0x131c2a142818502 0x199e167836c8517 0x19a626c84e30889)) (q (w 0xbe2335c0530179 0xda2336c3db07a2 0x145c298466f899e 0x19ce27983788ce3) (w 0x19d606180990199 0xdde1bb84d706f5 0x191a1bdc5530ce1 0x14c22a9c64d0902))) (q (q (w 0xa240b3467789a6 0x102c21a427f84fe 0x145c2ac85348513 0x19ee30c85de8cf3) (w 0x82233ec29b02cd 0xa64106467f8532 0x1a0e320868189ea 0xd9c342c4c70a7d)) (q (w 0x167e30c859e8d0f 0x13640fb46898bee 0x1a360df81668d17 0x166a347c4810a71) (w 0x17f42f245838b06 0x166e0b082f10b7a 0x7da348c4ed0a09 0xc9c343469383ba)))) (q (q (q (w 0x90429a43238646 0x161c2df4327873e 0x13d410645bf82c2 0x1a56266841c8d0f) (w 0x165a34bc26f0a69 0x161c2ce45978c2a 0x1a660bb81668b3b 0xed434dc4870a71)) (q (w 0x1a761df83f8876b 0x7da34fc4f90891 0x4e410446a184de 0xa4614881668d47) (w 0x150a352c4770a71 0x14641ce46a78a26 0x16f62de81608d53 0x1a82355c4fb041d))) (q (q (w 0x143429646a183b2 0x139a357c24b0d5b 0x132429646b18a42 0x1ad626781ea8d67) (w 0x182a35bc3bf06cd 0x1ae624c82f10cf6 0x145c2a346bb84f2 0x16e430a857a8d7b)) (q (w 0x9b40b346bf800a 0x11dc29546c184b6 0x1b16262841a8d87 0xe72363c1d903f1) (w 0x59a1d6c0c7075a 0x161212ec25d04e2 0x77404745858b0e 0x162430b85dc8b0f))))) (q (q (q (q (w 0x14a202fc05f05e2 0x5f40b3458988ee 0x198c0fc81f7051e 0x26400646c983b2) (w 0x1b360ef84e68d97 0x1a82349c0990d25 0x77c0b346cf8132 0x1b4e04d86a08da3)) (q (w 0xfda36ac1a30555 0x120c21046d781de 0xcac24582f88db3 0x12e236dc4c10976) (w 0x140225cc4c102f6 0x1f21b8c54f06e2 0x8041b846dd81ea 0x1b7e28f816686e3))) (q (q (w 0x130425c85470326 0xdc416e832b065e 0x10f402184eb0a06 0x92c155432b8882) (w 0x68c36184ba865f 0x18c412580ef065e 0x1434220843d0432 0xdc410e863686e3)) (q (w 0x9fa1b8c32b0c9e 0x1b8615d82b904ca 0x95415a46e381ee 0x532372c16704fe) (w 0xdc428146e788be 0xfea1b8c43d09d6 0x143429446e98672 0x15f42bd80048dd7)))) (q (q (q (w 0x15f610e85028af7 0xb92376c2850419 0x38a377c05708be 0xc2c16346f1818a) (w 0x108c25e86f3804e 0x1ac61ad86b08deb 0x184a37ac6f50841 0xc1429446f78b7e)) (q (w 0x1bee368820c8df3 0x7640fa46fd8282 0x1c0602b814e8dff 0x1bfa35fc6bf02c1) (w 0x13240f547038242 0x16e62dc81608e0b 0xb92383c4c50831 0x1784178470980ae))) (q (q (w 0x1c2e12981668bc3 0x1c36135825902cd 0x64c0b3851b0d99 0x108a25cc4c10972) (w 0x5f40fb470f8902 0x1c4e10c86fe8e23 0x108a38ac2190cc5 0x5e429c4717891a)) (q (w 0x124425c830d0db6 0x146428d82f902ce 0x12462b28502861b 0x12e62bb85750009) (w 0x1b2a2bac4eb0af9 0x1c3438981f70046 0x15de0a081d90432 0xdb22bec3bf0a85)))))) (q (q (q (q (q (w 0xa642a84719813a 0x1c7606382f88e37 0x152238fc1df047d 0xe0428047218a2e) (w 0x126413b86f68e47 0x1bde29f85430322 0x139a392c3ed0701 0xe0416c836f061a)) (q (w 0x10fc220843d07da 0x140c280814103fe 0x1b9a186c43d09d6 0x1594186436f821a) (w 0x1b9e02b80bc861b 0x2fa2bbc0430aed 0xdbc3234727812a 0x92c36146f58dea))) (q (q (w 0x14342b886370d87 0x1bd2394c55b0c9e 0x3bc12587290daa 0x4ac02b85710c6e) (w 0x18c421f8441087a 0xc3432683710aee 0xdc609e8624861b 0x18c03d430d861a)) (q (w 0x10fe35981ea887b 0xfe22bbc1c700f5 0x15c05f46b38682 0x1bd602b836e8dab) (w 0x189e31383bf0c59 0x23a394c3550d6d 0xa4c2a8472b8186 0x1cbe09e86228e5b)))) (q (q (q (w 0x139a398c5650c99 0xaaa11dc23d0476 0x19ec2fb423d835e 0xf2e1e5867b85e2) (w 0x1cb2119c23304e5 0x97c38542738a3e 0x1cb610c85028e17 0x193a399c10503dd)) (q (w 0xccc38e432b8656 0x1c7633680e701c6 0xcac186856f0cb1 0x106a195c32b0ab6) (w 0x12ea39ac1ed099a 0x10d2187c4c1061e 0x140a260c36b0996 0xdfc348473788da))) (q (q (w 0x137c0bb81f48d23 0xae20bdc17b0a66 0x15bc28147398376 0x111a39dc4eb08ce) (w 0x1cf62758465081e 0xdd239fc06301a9 0x152a3a0c35b079a 0x1d0e27d828707aa)) (q (w 0x95612a826502cd 0x7d23a2c3dd0a95 0x1d1e0b281db0252 0x1d260208043041d) (w 0x1d2e24a84970b35 0x11123a6c4cb0871 0x6ec372474f881e 0x1b8637086e5838a))))) (q (q (q (q (w 0x9fa3a8c1bb0e15 0x1d4e15a82bb038a 0x1d561a283d3080d 0x112a3abc3b10811) (w 0x9fa3acc4930592 0x70e15a82bb0386 0x82a3adc0690341 0x31411f475d8282)) (q (w 0x13d4143820a8ebf 0x6400d81fc8ec3 0x1d0e2b187428033 0xdaa3b1c4810a65) (w 0x65434c4765859e 0xe601c84468d33 0x7dc0fe81db0d31 0x12742a347678576))) (q (q (w 0x16162c280048ed3 0x103c23184f7088d 0x1db601b820e8ed7 0xaec15c82830e15) (w 0x1dc603480e68edf 0x7e2148c2970521 0x65c1074297824a 0x10da0cbc1d90cc6)) (q (w 0x13e433147738816 0x1c4638881f88eeb 0x39a3bbc23509cd 0x1de614a82090332) (w 0xb3c3bdc40b0871 0x1b260cb86c88efb 0x1dfe14384f50cc5 0x1da3c0c6df0a91)))) (q (q (q (w 0x1ce201dc0370076 0x99c12b81670506 0x99c12b81668e73 0x1e1620784428f07) (w 0x1b7a3c3c50d0a81 0x1e262a7854b094a 0x13c424e82730cfa 0x1dbc3a887528cfb)) (q (w 0x109e26d84268ea3 0x1b7c0b382930a95 0x98c3b382b48edf 0x1534269854e8ecf) (w 0x153e27787148a9b 0x1dfa38ac4ef0e59 0x11443be472d842a 0x5ee136817a8efb))) (q (q (w 0x1c7237ec4f90df9 0xf14191471d81f2 0x16062c080048647 0x122bcc5790009) (w 0x16d40b040058afe 0x16d62db81608aff 0x75a0b0c5bb02c1 0x177417841d78b96)) (q (w 0x16ee2ef82f08b6f 0xbc22e5c5e305e1 0x179c17845dd8bca 0x177e2f7835885e3) (w 0x10321acc5ed06b1 0x185c2ca440d8bfe 0x16ae30b85aa8b2b 0x15fa2f1c6170c11))))))) (q (q (q (q (q (q (w 0x185c2db457f8c2e 0xd6630b83588b6f 0x1632206c6170819 0x18642d2458d8c32) (w 0x179630c85f28b4b 0x15e22f3c6190c05 0x18642da45798c32 0x16ee30c85ba8b6b)) (q (w 0x169a2c7c6150b1d 0x18542d745a78c2a 0x175e30a85d68b5f 0x120ebc61503ad) (w 0x183c0b040058c1e 0x172e30785ca82c3 0x17622c9c5fd0b25 0x17f42f545d98bfa))) (q (q (w 0x17b62fe85f48bd7 0x16022f7c5fd0bf5 0x17f42ee45818bfa 0x16ce2e985b28bbb) (w 0x17222d0c5d30b41 0x1bf410445c98ba6 0x17ce08687348ba7 0x17d60ea81d30d7d)) (q (w 0x17ee0f781eb0216 0x7e4388801b0251 0x17fe27c84468bfb 0xa443434603827a) (w 0x5bc182859a8c13 0x15ea307c41b083a 0xdb41ab861585a2 0x46c0fc461786d2)))) (q (q (q (w 0x116c323461983b2 0xa0e14182b88d0f 0x6e60e187830372 0x76c0e1c02303e9) (w 0x5ec0ca81670e8e 0x5ee3b382bb056a 0x1bf609781310d7d 0x5ea39ac5170a95)) (q (w 0x604094417b84c6 0x137c0fa81f70046 0x1a9a3a3c5390a6a 0x14f426846a78776) (w 0x1d9e0ed875e8a7b 0x14641f0835b0759 0xd74053808e875b 0x23e04c80c303ba))) (q (q (w 0x28c0eec0050b31 0x85405786ec87c3 0x1342376c4fb03b2 0x85437f4415882a) (w 0x24408281fa8eff 0x3d430d478b83b2 0x1e3e10a82b08f1b 0x1e3a3c8c6ed0c75)) (q (w 0x14442964793850a 0x29c056800c8f2b 0x6240c58540814f 0x6240c58544815b) (w 0x1e6604880be8f2f 0x5323cdc1d903f5 0x1e7602380bd005e 0x6cc23f85e70b85))))) (q (q (q (q (w 0x1e7e0b783010bcf 0x1e862db860108fd 0x1e8e07786ed0c6d 0x17023d2c16f0f41) (w 0x17a22bfc1b30afe 0x5bc23f45e98b6e 0x12e42c580968f4f 0x50414a875a8f53)) (q (w 0x1eae2aa86bc8eb7 0x15543d6c2990e69 0x1ec600a80be8f5f 0x1e74051859d05e1) (w 0x17040c281b28b3b 0x1b023d9c5b702ce 0x9dc2cd47b58282 0x96c3d981a5054e))) (q (q (w 0x5ac3cd824104da 0x244040859d020a 0x15c19f80bf017a 0x1bba12dc3bb0636) (w 0x28c3ce8031082e 0x5bc23f86010b2a 0x15c05e80bf0102 0x28c16081dc88ff)) (q (w 0x2fc040879d083e 0x16e20eec057017a 0x19720ebc22d03ae 0x66c360465d8f6a) (w 0xc420a86ee8f67 0x90415381d707c2 0x774082810f0f36 0x6a41e5838d071e)))) (q (q (q (w 0x20423f8637034a 0xcfc05f80bd0122 0x96c18d81e300ae 0xfec1fb86ed0682) (w 0x12642a041dd8f46 0xacc12f878884b7 0xe3e2b08215050e 0xbc20eec1dd0c99)) (q (w 0x5b423c81b30b92 0xeec1e08529015a 0x1e3a20ac50d0d5a 0x3a431b828504c2) (w 0x1e3e0d1847f81de 0x2b420a82450b35 0xfec18d86ad02da 0x143429484790776))) (q (q (w 0x28c0008096882b 0x172c2c585990003 0x2fc05e80810b6e 0xc6c0f1841500a2) (w 0x14a423c83bb07f6 0x102c26844158a1a 0x5b429745998932 0x1e523dac47b0f47)) (q (w 0x20400047b7848a 0x1ee602b80bf017a 0x170c2e0858d0b2a 0x1bba2cac7b50366) (w 0x43c20b83e10062 0x2fc05e814d0102 0xf2c287852900ae 0x14a21e5c3fb0636)))))) (q (q (q (q (q (w 0x1bbe23c82fd0e0e 0x78c2ca81870795 0xf2e3c783fb0dde 0x1ee22cac5d90b8d) (w 0x1edc2de85930b06 0x1ed40f183cb034a 0x104c26843cb8f1e 0x10541a083ca8827)) (q (w 0x7760ee878f07f6 0x68c0ee847f07ed 0xf2e018843883bb 0x10560c581870ee5) (w 0x7f22c9c40b0835 0x10d22e3c2150e16 0x1ec2383c31f064a 0xbc1e547b1809a))) (q (q (w 0x13cc1f4854a8797 0x18fc32085170532 0x1ee61f4865e8f6b 0x4dc3ddc0570299) (w 0x18fc36081fa8f7b 0x1bfa2e3c1d90b8e 0x171a3dfc21504c6 0x25a2e3c0bf0122)) (q (w 0x2040d985c30b1a 0x171c05e80bf030a 0x4140b58149021e 0xc1c3d0418583c6) (w 0x1636307841b02be 0x183e1818307083d 0x57c3d0c27b0a81 0x184405681b30932)))) (q (q (q (w 0x177426285d10b92 0x164c20d85cb05e2 0xfc40c2860f0f4a 0x17a0c2c3c1070e) (w 0xf8401680750612 0x1672016c081021e 0x2fc040802d0c1e 0x61402881ab017a)) (q (w 0xfc41f783870782 0xe240418358805b 0xbac17783a680bf 0x17c268840b0932) (w 0x59a03ac5e30176 0x3409f803b00c6 0x9bc047879b0136 0x84c10a863f0c36))) (q (q (w 0x8b403a809d0cc6 0x17942a1853f04ea 0x170c2e082270a2a 0x5ac0a481b30afe) (w 0x76427d81a3020a 0x5bc2f340758f2e 0x13ec05782128107 0x1eea0c2c1d9027f)) (q (w 0x9d40c281ab8256 0x20c20d84c50a86 0x3a407680750c1e 0xc742cc40758f2e) (w 0x17c2a1853f03ae 0x170428a80810bc6 0x6cc2bf80bd017e 0x1e5c0f1816b0292))))) (q (q (q (q (w 0x184c2d987bc8107 0x131429f831d0932 0x20c3ce85930836 0x20e1fc87970f3e) (w 0x85431f826f0f35 0x27427d85c7032e 0x14405f8091017a 0x150c262858c830b)) (q (w 0x4ac10982750d4e 0x2740c28105029a 0x20c028833d017a 0xb43cb807507f2) (w 0xb60ee84fb03b2 0x1d60fd84df0a69 0xb9a041c3070f49 0x2fc04083e10062))) (q (q (w 0x3bc0a4810f017a 0x182c12d418587de 0x13142cd85bb04ee 0x614307841b0b26) (w 0x7741c383c10106 0x61601681a9034a 0x1e9c113c5bf0c0d 0x5842c88096845b)) (q (w 0x1e6c12082a704ee 0x2f405f80910102 0x78c0828149021e 0x96e07781a9034a) (w 0x8b404182770d4d 0x164c26286f68107 0x106a041c0830836 0x14fc13b84c5045a)))) (q (q (q (w 0xbfc041831d0a8a 0x7740c283f904b6 0xb40d481a501de 0x9dc28a8542805b) (w 0x15542b586408107 0x18fc2b0865e830b 0x1bb43da422d830a 0xc1c20c425b845a)) (q (w 0xbbe24e854c85d7 0xc2632f865b0f72 0xf2a12dc02d04b5 0xa6418443598816) (w 0x155432e43098cbe 0x9d427d81d90426 0x19343cd8241054e 0x24404e83e106b2))) (q (q (w 0x2fc08781050102 0x16360778149017a 0x84c32e87b30e41 0x1d412082a704ea) (w 0xd6427d830903b2 0xe7c2c6809d07c2 0x204048810f020a 0x3bc0a480bd017e)) (q (w 0xb612d802d03ba 0x16b43d38593026d 0x2042c285790c0e 0x1e7402b814d017e) (w 0x3bc0d286e70c1e 0x18042d5813680eb 0x107c20e87a70816 0x1d402687b1029a)))))))) (q (q (q (q (q (q (q (w 0x774016879d0c1e 0xb612d81a501de 0x28a03ac05705cd 0x102c09b85b10b06) (w 0x1ea43d880a3883a 0x14fa12dc0bf0102 0xc261e083f9063a 0x160e23d816d0a55)) (q (w 0x104a2c6c277054d 0xcec17344138a4e 0x162c01885b70a4f 0x2fc04080970f52) (w 0xe8c0f1878f017a 0x25e08781490742 0x320a4c0810f51 0x28c0a6458b804e))) (q (q (w 0xe001804d0f62 0xc051c1490da9 0x1b9c077879d03c6 0xb404b81a501de) (w 0x78c051400383ba 0x6cc2d785c48147 0x61c205816f026e 0x1ec40a6841d083e)) (q (w 0x532051c0a3009a 0x28c02881a704b6 0x11fc3ce86e703c6 0x1b142c140a38346) (w 0xc051425b88f6 0x191c0ee802d012e 0xb6009814c8007 0x54204bc16f0f45)))) (q (q (q (w 0x1b52051c10f009a 0xbc0a441dd8122 0x15c0a780bd017e 0x107e00181e30146) (w 0x15c05f878b02a1 0x160e077863688ff 0x54408282610efd 0x107c001858300ae)) (q (w 0x164613a8542883f 0x15022ccc60d0931 0xd2403d459d8a2a 0x90423f45ab80d6) (w 0x18ec00180ef0556 0x71415b4003883e 0x158414680f70f12 0x1774302847c88ff))) (q (q (w 0x171630984988b83 0x107c001829d0f21 0x1632001c64308c2 0x6a42de441f848a) (w 0x9e4154458d834a 0x12840a084448b8f 0xe3c0e287888ba3 0xe3e2b084f5050e)) (q (w 0x1542001c0030c95 0x17c41d345e389b6 0x20c2cd43a78b6e 0x6ec14087808bcb) (w 0xb922f3c561038a 0xc04294460f8582 0x186e249853e8c23 0x1ea31dc2c906ed))))) (q (q (q (q (w 0x146c299463f80c2 0x2bc3cc86c88c83 0x197624485328cb7 0x15c27682190cb5) (w 0x136c221465b8006 0xa6c3c4465f8a8e 0xf041dd85dc8d8b 0xf041dd85e08bbb)) (q (w 0x1e0619d83f88eff 0x1a023c5c3e90c9d 0x6ec0b3478f815e 0x138422341bb838a) (w 0x15c42c144e186fa 0x1d423c8c65b0006 0x1e442c1822301d2 0x1ea001c0030cb6))) (q (q (w 0x70c0fb4223837a 0x196e286853e8387 0x1ea3c8c1d90f1d 0x1d7203dc1bd00d2) (w 0xc321475d852a 0x1e5e02480bc8007 0x10623ccc24d0555 0xfe220cc2bf08f2)) (q (w 0x176430244798e0e 0x1e7602281568f37 0x1e7e18e83190869 0x182c24d447988f2) (w 0x6b60d682aa8f47 0x11123d2c3df06e9 0x13a429d84430656 0x1e9e125852a8657)))) (q (q (q (w 0x1a5a359c0ed0d65 0x1c8234bc3b30ad2 0x120429847b189ea 0x1ce639c87528f67) (w 0x179e278849d0bcd 0x1c8201cc0370071 0x15ac39c47538ab2 0x14262ad85088e73)) (q (w 0x19823dac4670a0d 0x824095874d8e9a 0x1ee63338275013a 0x1eee16784550cca) (w 0x1ef624281210845 0x140a3e0c4eb0a05 0x11123e1c4eb08ce 0x108a186c443061a))) (q (q (w 0x103c21047c5881e 0x64c03b47c788ca 0x4ac3be47c980d2 0x1f360a1873c8f97) (w 0x5123e7c5650e6d 0x119428147d1807e 0x2842c247d389d6 0xbc430b87d5813e)) (q (w 0xc8c19447d78bc2 0x120433b87ce8647 0x19de0c981448653 0x1c0a081c1030371) (w 0x26c14b41b984d6 0x1f661dc83f68e07 0x25c15547db8742 0x103c2734097849a)))))) (q (q (q (q (q (w 0x1f7e2b784008fbb 0x14d23f0c4a50a99 0x13c43b447e384d2 0x128c1ec854c8ed3) (w 0x1f9e23082e48fcb 0x14e23f4c181024d 0xf742a647eb84d2 0x128c1f5854c8fdb)) (q (w 0x1fbe02980be87d7 0x14023f8c4eb0a01 0x1fc23f9c4eb08ce 0x1041bc47f188ca) (w 0x15bc280437586ea 0x1022280c4ed06fe 0x3e420147f58696 0xcae24e832a8fef))) (q (q (w 0x19023fcc1f10845 0xf3435446418902 0x1fee1ad83748d53 0x7a21cec3ab0739) (w 0x19403f47fd8496 0x51c23a407f869e 0x10943f4842088eb 0x1ffe2b4868e8fd3)) (q (w 0x145c24085550a61 0x200e0c7849a9003 0x83a38dc4f50e35 0x13d43d74805827a) (w 0x201e23384908f5f 0x49a404c5af026d 0x1214211480b82fe 0x13d414c8212901b)))) (q (q (q (w 0x204612582a6901f 0x1b7c38682930ecd 0x71c0de829382ce 0x1a360da868c837b) (w 0x97425081b70975 0x13e410547678a72 0xc1c1c382f09027 0x1b3627c86cc902b)) (q (w 0x112624e84f10891 0x5f440bc027024d 0x136c211817d8842 0x1594240868f0a62) (w 0x10e40c781349033 0x15ac29c481b886a 0xd6c354481d84d2 0xa443d846a98752))) (q (q (w 0x60c11881668f63 0x205240fc5350a62 0x7ac29580130b0a 0x7aa40ac1e90a5a) (w 0xd6c3d245f58bea 0x93c29647a589e6 0xb6419b837c9043 0x5cc297407180e2)) (q (w 0x1b9a411c24f03d2 0xe7c356482581de 0x20a614a8208904f 0x5043a7482b8272) (w 0x1d7627c875c8e9f 0x1c5a342c68506d1 0x13c439047178242 0xc141714721893a))))) (q (q (q (q (w 0x172e2e585de905b 0xb1a417c55b0a05 0xefc29f48318626 0xcc416e48338a1a) (w 0xe43018445106b 0x13bc10f85068c07 0x1a9612086a4906f 0x1b5a196c32d0811)) (q (w 0x131c35b4409877e 0x1d3a36bc3090632 0x1d64342474f89f2 0x82c04e84e306da) (w 0x1d661df84f90412 0xcaa41cc0ef0555 0x9c163432b88ce 0x20f613483b49077))) (q (q (w 0x20f2390c5550e41 0x85c30c483d8ad6 0x1dee227877a8c33 0xd623b9c44f0ee5) (w 0x13ac1864359889e 0x1f7627587dc861b 0x164a194c5650651 0x8543a8483f889e)) (q (w 0x40e2b681029083 0x96a038c4f700e1 0x11a43b3425b82d6 0x206623688188ecf) (w 0x7b2377c2ff0ddd 0x11c0a648438226 0x155c35e48458262 0x13bc10f85028d7b)))) (q (q (q (w 0x21261898538908f 0x20ea425c0570175 0x27c1b5484d8622 0x211a427c2cf06ae) (w 0xe0c201484788e6 0x1eb627a87ac90a3 0x102c429c2cf0869 0x215e04f836890ab)) (q (w 0xf262dd85f70791 0xdf2196c32d0805 0x1012201c4f307aa 0x177a2fbc34b0762) (w 0x3ac0d645df871a 0x144c1e1853e835b 0xf0c1e2859a90b3 0xd341a382f890b7))) (q (q (w 0xfe417f83f6868f 0x217e238883690bb 0x1832430c565108d 0xc8416884990af6) (w 0x12f2168c6610d6e 0x16bc09a48638956 0x161417841358b72 0x212618888488b5f)) (q (w 0x552432c10d03d9 0x14c2433c15b0036 0x17c41d2486989be 0xb2c1b345f18b6e) (w 0x85c37f486b878a 0xef41dc85e090db 0x182409c86d08773 0x13e440246098412))))))) (q (q (q (q (q (q (w 0x201623184448da3 0x1f4610587d10419 0x1712437c4f10a91 0xb2438c45c58b7e) (w 0x13e422587198426 0x21ce01282c690e3 0x205e21188170841 0xaa23a9c4f10ea5)) (q (w 0xa2c330487581de 0x74c0ea86fc90ef 0x1d36167874c90f3 0x54243dc4d903e9) (w 0x10c16f487d80ae 0x2206286852a90ff 0x16c640d85810b61 0x214a441c10d03d1))) (q (q (w 0x1982442c6610996 0xb0420e4887899e 0x543d4410f821e 0x1eee1df87ba883b) (w 0x7a22d7c0930b5d 0x125429f488983a6 0x96c35f488b8782 0xd541e1836684b7)) (q (w 0x6a40a8488d859e 0x17a41a1488f8212 0xba418183fa8bd3 0xbac1fd4891867e) (w 0x170a175c33f057e 0x6c402780490af2 0x225613b859c9127 0x14a628783870a51)))) (q (q (q (w 0x225e28882470a55 0x204244cc04105b9 0x9dc2de481181de 0xecc3f5489b84f2) (w 0x131421b47eb8ada 0x6340c88436913b 0x7600e82c6886f 0x2ea395c1e10e55)) (q (w 0x54244fc0470142 0x155c39a48a1802e 0x161416b836a8aaf 0xe2c26848a38faa) (w 0x1c8614c87208717 0x4da452c47b0a55 0x4de0a68151030e 0x4042b683b310a1))) (q (q (w 0x1446288852a914f 0x1732340c6810c69 0xada0b0c25102c2 0x9943c4425184d2) (w 0x15643d6426588fe 0x92408881ee88ff 0x173624087ea8223 0x14423c4c24d1149)) (q (w 0x20242dc4511848a 0x229611584d09013 0x111a450c0111141 0x164410648a98286) (w 0xb2455c4d30a16 0x16b409b400f801e 0x4de0b78150805b 0x22b628a82290a85))))) (q (q (q (q (w 0x202a444c2471111 0xc1423e480b803e 0x103c24e8804860b 0xa1c2a5480589e2) (w 0x118c21048af89ea 0x15cc3a848b1881e 0x22ce05582088ea3 0x22d60c7818d0f0d)) (q (w 0x204a3c6c0f70f19 0x46440648b78532 0x9f434648b988de 0xa0a13ec2bb056a) (w 0x9f412b87830d1a 0xa0e14d87e084af 0x59c0ef80d7047d 0xf2c40d40d78c12))) (q (q (w 0xad626481e88537 0xaee12182490b79 0x182614488030ef5 0x21b2346c2490b35) (w 0xa3c0b3477b823a 0x102c40d4803852a 0x86c08082569037 0x6d40df80d690db)) (q (w 0x206a06bc2870566 0x122433841b58b5a 0x16b609d88b2837f 0x32338c56d10d9) (w 0xaaa40dc0a50156 0x64424c486d82d6 0x22ee0b981e88933 0x15a445ec3450809)))) (q (q (q (w 0x15ce2b986e0917f 0x1b8640186f102cd 0x15ca378c0ad0549 0x5c408a457381f2) (w 0xb8a460c1ed03d6 0x6ec15b42ff85fe 0x230e2b78846856f 0x11123e0c46b0f81)) (q (w 0xf6c45f48c58942 0x23262468166918f 0x108a188c311058d 0x9441848cb9062) (w 0xbe2012c4250846 0x1dba418c3ab0762 0xebc17c46c58d8a 0x9e4378476f8752))) (q (q (w 0x2336061800c8de3 0x141a2fcc57b0bf1 0x89c23e447188e2 0x233e1a582c6844f) (w 0x1fda468c2950425 0x87c3e048d387ba 0x23562b486568f83 0x7ac0f682490229)) (q (w 0x236616e844a91af 0x14e446dc48902cd 0x2316462816691bb 0x200c10984e303be) (w 0x5c40b048df89f2 0x145c06b41718452 0xb9a06bc21b04ae 0xc9c0f548e18682)))))) (q (q (q (q (q (w 0x1de07a8076864f 0xc3213ec0f704f9 0x43420d48e38c36 0xcd439a48e58816) (w 0x1cea39ac5170a92 0x1a942f948e7843a 0x1d7c0b346a583de 0x129e253875291d3)) (q (w 0x1c7e062851b0e3d 0x1e0c1338281094d 0x84c0a088e88503 0x19040dd44a789f2) (w 0x1906090827f0566 0x2372253c803094d 0x14d426d851b0ba2 0x1a7c44c88de8ea7))) (q (q (w 0x97407c8141118e 0x12ee0c984ba91bb 0x164a472c45311c9 0x12943d8459388a6) (w 0x12ea3d8c25d04e2 0x7540f6419b8336 0x108c0bb84c28977 0x5dc21148e9902e)) (q (w 0x13bc3914177902e 0x14fc13b874a8e47 0x17440b348eb8a86 0x23be26d851b11db) (w 0x97413884a111b9 0x108c424883a8943 0x15943b184db0842 0x1f1241dc46d0902)))) (q (q (q (w 0x142c47147c588c6 0x200c2e9484989b6 0xcf619e83f88ba7 0x237602880eb017d) (w 0x2f2464c51b1191 0x3bc36a4047808e 0x14d4464853891c7 0x50446848c984ba)) (q (w 0x23c608381e891a3 0xd7a468c4f911a1 0x8fc046c08d0736 0x53a11fc1df0d9a) (w 0x67c46c404b8096 0x1742036c06f00da 0x13dc270406f89f2 0x95e10d8256833f))) (q (q (w 0x1b21cdc5550f61 0x137c455406d8332 0x99614682648333 0x215206bc55901ad) (w 0x158413244e188a2 0x13de275880684cb 0x1d1a2acc7490f99 0x236a2e8c26f0766)) (q (w 0x97429a85390a36 0x1d1e07587ee8a37 0x1ec626984df0425 0x1b8640187710dc1) (w 0x10123b8c10b03d9 0xa7c38247cd81f2 0x103c0be87c48e0b 0x84c13a854482fb))))) (q (q (q (q (w 0x111c34f84e30926 0x1adc1b482c9013a 0x130a403c3bf09f2 0x1ba615581a30dd2) (w 0x129e2998489094d 0x1aea42ac7230c95 0x1aee145853f0612 0x21561f6836110a9)) (q (w 0x21542b288e30c55 0xecc25087528c57 0x12861b084f90c8a 0x18ac250856511a9) (w 0x1a9608686a48c57 0x18ae31584670c95 0x4440f781130be9 0x1d4e05083688223))) (q (q (w 0x1ffa42ac89b054d 0x5f6231848102fa 0x119c31b85670ae9 0x11fc31345678c56) (w 0xa0433c447f876e 0x73e0e782508aeb 0x192a036c06d0341 0x1c8432741a18ace)) (q (w 0x6661df819884a3 0xfdc31683b70f59 0x60c29845678812 0x6fc31681990a6a) (w 0x2742e98567073e 0xa7411286d50172 0x1f5a0dfc1a109fa 0x13c19d82e10e52)))) (q (q (q (w 0xfe41cf85750c5a 0x11fc05f83f710ba 0x6fc1b086d50c46 0xa140e7861c837f) (w 0x3b40748583039f 0x102412841bf837e 0x1632170c39f0c6e 0xa9c43a85810486)) (q (w 0x137c0cc86830d02 0x160442a419984ea 0x15540f5862f0c6a 0x122429b824108ff) (w 0x13e410681d109be 0x13242be453182d2 0x904153847f045a 0x9d40cc84890a6e))) (q (q (w 0xb842e981690a62 0x13444f81bf0a4a 0x2e404e809f017e 0x18940d084fd044a) (w 0x84a0ccc1bf0ad6 0x15ac2c142e183a2 0xb820ccc199037e 0x1e0c0f5827f0282)) (q (w 0x6fe27c824104ce 0x17ca133c1a50b8d 0x191c23b82e188ba 0xecc13888c90a72) (w 0x89432285d302c6 0x15a4322447f89fa 0x2740cc847f0a63 0x97223fc6310342))))))))) (q (q (q (q (q (q (q (q (w 0x11fc42545678eba 0x36c1a3807888ff 0x15d606780db818e 0x39a23fc47f0c49) (w 0x191a1edc3db00d6 0x1fac23b82e102fa 0x191431286310766 0x5f623f81a10332)) (q (w 0x5520cac19502cd 0xabc13f85330302 0x86c368820909be 0x1a320c0c257027a) (w 0xa2c0f5830904f2 0x217426784c706aa 0x6661df88070106 0xedc0e8832707ed))) (q (q (w 0x193c28b87ad101e 0x3bc05c809d0332 0x68631886450c6e 0xaac05f81a30f39) (w 0x68609e81a0855f 0x191412880ef0331 0x1ccc1574199827a 0x131c1aa86ba855f)) (q (w 0x3bc1df885d100e 0x15540cc86330c6a 0x5f40d0813d0856 0x1a7c33487188333) (w 0xa2c29f82750926 0x13e41df8807098e 0x18e409e818505c3 0x6160be81a10332)))) (q (q (q (w 0x14d4463851905f1 0x6661d980f9076a 0x4f415782410ad2 0xbe41e888508343) (w 0x180c26d881e855f 0x9d415281a302ae 0x4f427c821311a2 0x101425a869e864f)) (q (w 0x1141db82c902ae 0x133c05d866f06d6 0x55c04e832682af 0x7ac0f781d1020a) (w 0xecc1b081990482 0x6840748569027a 0x6140be86370c62 0x1d9c24382ae82af))) (q (q (w 0x61607c876f0ad2 0x36e03080f901b5 0x44c42182c10d29 0x5f423481568227) (w 0x2740df818082af 0x15ac12b80e90172 0x35e14080d68303 0x60431982e10c69)) (q (w 0x11a406b8671027a 0xb8206bc17d02ae 0x7aa0abc13d08d2 0x138c409417d83a6) (w 0xb2424982750896 0xda41b686850516 0x21b40f7418189f2 0x186c43841998492))))) (q (q (q (q (w 0x164426d84df0a16 0x6bc0a841a18a16 0xa060a0851a837f 0x3e41b088c70309) (w 0xed44348566830b 0x89446382af090e 0x19141d980f9030a 0x9c42e9418586c2)) (q (w 0x6840c08535013a 0x68607782a68303 0x8941df82810301 0x3bc1fb839f02ae) (w 0x6060c283bf0c6e 0x1a1430b83210b31 0x14c40c0418586da 0x1a9c13c82d08303))) (q (q (w 0xcec3eb835510b2 0xfe442e8281877e 0x6041df863701de 0x60606b8093012a) (w 0xcb2016c5790059 0xe6418b82f90706 0x1fac45380d101aa 0xabe13483b30202)) (q (w 0xb4213ec21b04f9 0x132c29f85430322 0x43422e841b098a 0xefc29284770aa6) (w 0x3a407681ce8583 0xb0440e839f07ee 0x19141df827d0c4a 0x2441b08269055e)))) (q (q (q (w 0x60406b8093012a 0x2dc17440d78c96 0x9f62ea82c2839f 0x35e0c0856b01ad) (w 0x11a0c0c2fd05c9 0x2843cb40478142 0xda40c8828a855f 0x18c20c2c1850d0a)) (q (w 0x97425340d781ae 0x21240a081ff040a 0x119c2b284f705c2 0x119c25083bf01ae) (w 0x163206bc0d70aca 0xa2e15582a704ee 0x942160c39b0769 0xd541b440d781ae))) (q (q (w 0xa543d842518786 0xc9e033807885a3 0xcb626b84e50415 0x5421b4c4cb06cd) (w 0xaca1b5c10d08be 0x1da2110c1cb0442 0x117c0874399879e 0x101614683ea8737)) (q (w 0x1a3c40c84db0ff1 0x11b424087b30652 0x13bc10e85048653 0x112e1db836c8837) (w 0x6fa23fc49309c1 0x102c23c405580aa 0x11e6026888e837f 0x1f52250c2cf0e11)))))) (q (q (q (q (q (w 0x13439344a7809a 0xefc36b83f8809b 0x126624c853e896b 0xdb2263c12f0935) (w 0x198416784cb0536 0x10e430984c68537 0xd5c1b18585086a 0x16ec0c787a286c7)) (q (w 0x1ba2263c4e10efa 0x13863b1839f0482 0xb9c17180110585 0x25404985848023) (w 0x1416393858089ef 0x145c24084e11001 0x145e42e83a689c3 0x2ac109452587ee))) (q (q (w 0x14ce027860e8a63 0xb5e05082d706d9 0x16c21abc35710ad 0x14c22b3c2cf109e) (w 0x43c14045318286 0xa060f180d6821f 0x1bc22186db02cd 0x21bc26d851d0a3e)) (q (w 0xa1c2b0849d0bce 0x15f604283e08a3f 0x8f221ac4570869 0x127c3c240f181e2) (w 0x160e16f837c847b 0xda22c8c38506ed 0x59a1b4c79f0636 0x11cc41b4599838e)))) (q (q (q (w 0x142623985088b63 0x127c1b9874905b9 0xdce2228447041e 0x171e26984d90ebd) (w 0x21422e9c3a90fed 0xea427e80f9075a 0x10e02182128be7 0x18721e7c3cf115d)) (q (w 0xf442f9460380a6 0x14641d487e28be7 0x11dc3f543a98ada 0x5ea307c10d107e) (w 0x1ce20bdc257042a 0x1924307864b043a 0x35c12b86250c8e 0x15b42e6817b0c62))) (q (q (w 0x15b4320417b81fa 0x174410a87bf04c6 0x9fa12bc56d042a 0x82426f82ad0cba) (w 0x5340958739041e 0x434325845d015e 0x18c427d869100a2 0x190c30e86250c8e)) (q (w 0x40c12b817b0ada 0xbe41e988be80a3 0x1fac08080d5062e 0x15b4352809104d2) (w 0x542081c64708ba 0x43402b836f030e 0x192c1d9810284c7 0x87432186250c62))))) (q (q (q (q (w 0xea40bd825700a2 0x205a028c6710b9a 0x1af2081c42302fe 0xf342e9417b89e6) (w 0x95e0d4879882ff 0x1edc2dc42ad81de 0xf542ab4317812e 0x93c47843a989e6)) (q (w 0x15b61d082f08aaf 0x2f4014802b0871 0x1194212402986b2 0x173604a81ec86b3) (w 0x1d9419284cf06c6 0x1df409884c106da 0x14ec4238625021a 0x157416784510816))) (q (q (w 0xa0c3e843638c8e 0x864423829907ba 0x13bc1b1863103b2 0x1ec2141c42b0aba) (w 0x27414c87450f96 0x157432384ef0506 0xa641ee82ee8507 0xa0e14186490aba)) (q (w 0x156c1b084670e45 0x87c28443638c92 0xdb61b083810c4a 0x2743d8847f0a91) (w 0x106c31b80ef017a 0x15c3be812b0532 0xe041b1855b06da 0x191c27782830c8a)))) (q (q (q (w 0x102c087428386c2 0x27c22883f9067e 0x3bc1df8057017a 0x43e141864f0c8e) (w 0x18921b1c5710835 0xd8c31b85b1021e 0x43e1b083ed0702 0xab434e833b0ded)) (q (w 0x19341df80ef0a1a 0xab632481e301ae 0x1ed21b6c46b106d 0x13bc15686310432) (w 0x1924327836d0c4a 0xab61b083ed0702 0x43c15683630c6d 0xa0c1b083ed0702))) (q (q (w 0xab610c873a821f 0x18741a886c30985 0x4340a881a3035e 0x1934233856f0a1a) (w 0x18dc156863101ae 0x15c141864f11ce 0x191c22f810f0c8a 0x191410e857281af)) (q (w 0x11fc25f4283821e 0x18741a888e508ee 0x15bc0a881a3035e 0x54622f8057021a) (w 0x2ac05282110019 0x764105820f1006 0x68e10c84ef0f96 0x2fc04e80910d91))))))) (q (q (q (q (q (q (w 0x68c31842ad817a 0x1924141863702a2 0x43c322864701ae 0x43c461864481af) (w 0x218a06bc0d70c4a 0x1fca087c2f30616 0x11b43f441518ade 0x164c0b7814a8347)) (q (w 0x12043e241098212 0xd541c383668507 0xbfe18182fe85e7 0xf1a1b1c3070be1) (w 0xf540bd436d8cf6 0xc7e18f859a82f7 0x153426e84a30b05 0x204220dc4f30a96))) (q (q (w 0x2bc407445184ea 0xd541e1875288d7 0x25404983a50b02 0x2bc37043a58bda) (w 0xd5429483668787 0xdd61e6837488ff 0x854396803f0ec1 0x24c2bc43cd83b2)) (q (w 0x13c02485668a13 0xcfc1d183fa8a93 0x128622c84a08abb 0x13bc10e85710e6d) (w 0x15e623686d88acf 0xcd6198833506ed 0x16c6024802f0179 0x5d60ba816f0555)))) (q (q (q (w 0x21f20d4c1a910f9 0x8cc06a45d188c2 0xbf416140cf819e 0x174e1a287de8467) (w 0x7ba1acc40f06b1 0x1ea2f6c16d02d6 0x1fd417c434f869e 0x3e40bf87550ede)) (q (w 0x23411d417f86fe 0x1b8c07b86e4811b 0x1fec16f460f8ae2 0x1242bd46178f4a) (w 0x12b429a461b809e 0x13cc3d545358a6e 0x150a1f2c4a307ca 0xc8417144998932))) (q (q (w 0xb8e1e0833b0a7e 0x12aa190c0f50785 0xcee25e84c30ac2 0x13ec0f080a9041d) (w 0x18fc03d85988787 0x3b433544ab80c2 0xbbe2b082ee897b 0x102c20a80290d7d)) (q (w 0x8418a82c6882b 0xc5604a85088043 0x65218cc31906d1 0x8ca0bcc23102f2) (w 0x5cc20b83050f36 0x2bc3684195802e 0x7dc102858686d3 0x674109420583b2))))) (q (q (q (q (w 0x67627c81410e9e 0x2c20788350bfd 0x8040fb450986ba 0x1092100c1d90462) (w 0x8fc3ba81f11196 0xd7426e8009081e 0x1424222408b8116 0x13e4044808b0402)) (q (w 0x2a416e4089881e 0x17fc22282130662 0x22427382390016 0x22e27c840f03b2) (w 0x21c3ba81f30049 0x8d411c808b040a 0x13e404484e70476 0x59a044c1d9081e))) (q (q (w 0x22420781410f7a 0x59c0f9880c8117 0x764043819d041e 0x13e4207808b0112) (w 0x108c0c181fa810f 0x21c46281838242 0x103c27c80890116 0x9414b408783b2)) (q (w 0xd7c3bb4089824a 0x121417b81fb02ce 0x49421182dd004a 0xc44210408b800e) (w 0x1b0424088ef0a6a 0x17fc2228041033a 0x1c5c0ec84f90286 0x7c6043800d081e)))) (q (q (q (w 0x193c32188330c89 0x12a416e85fe83e7 0x7ec36081410e9e 0x7c40038125004a) (w 0x7cc32681d9081e 0x50c045800c800f 0x13e422284430e9e 0x22e04381d9081e)) (q (w 0x940c141f1893a 0x60e0ec840f0242 0x108425684af0801 0xe541c982f5058e) (w 0x1c11c84e706be 0x10410c82130706 0x13e40a185ff0e92 0x124c04381d9081e))) (q (q (w 0x59c043800d0116 0x10020a1c18303e2 0x139c17c83950726 0x8d424f84ad095e) (w 0xb140fd80070706 0x109421180250432 0x7c40a181250112 0x76420784f902ce)) (q (w 0x1e0c1808b0926 0x12a40ce88990bfd 0x76420780070282 0x15c3f340078116) (w 0x13e416d88a8804b 0xb1424f82f88113 0x494006408b801a 0x59c358808b084a)))))) (q (q (q (q (q (w 0x111c22181410306 0x22404381d909f2 0x23b2045c40f000e 0x109416282f90d62) (w 0x13e40c1800d024a 0x103c044808703b2 0x118c003808b05b2 0x21e27c8530800f)) (q (w 0x62c19283870d71 0xc1c15285430a82 0x92c356850d0f4e 0x624180859a8117) (w 0x1edc15582a70a5e 0x21341414097812e 0x20b2092c4811162 0x50e17f86eb0602))) (q (q (w 0x60e33281910cb5 0x10120cec0c501c9 0x3ec1ed41f18ac2 0x80628e83ce83e7) (w 0xdd2102c4630479 0x13d428f423186b6 0x8ee07a86e08473 0x422087c313021d)) (q (w 0x24c25d410988a6 0x8fe27c8372847b 0xa216ec0570a91 0x113c20a4029889e) (w 0xeac1e887cc85eb 0x157c28e839885ff 0xc4612681ac8603 0x14b2189c4f50d89)))) (q (q (q (w 0x160a198c50f070e 0x2e27d800b0152 0x2a610a827f0415 0x88a13fc46d0a01) (w 0xf4c2e9422386a2 0xdd645f82f886e7 0xc6e18e831b0cb5 0x138c0ef88b902cd)) (q (w 0x6340c8843a863b 0xb9c11982e48323 0x31e063839c872b 0x152a11fc13d047d) (w 0x21da1ccc51d07c6 0xe7616783bf0f72 0x2fa1e7c1d90d55 0x60a1e9c0b9094e))) (q (q (w 0xa3417743db877e 0x186c0c082e68803 0x126c305860d0b76 0xafc37782e88303) (w 0xb2e165852685d3 0x32202c0f90ead 0xabc2c2441590ce 0xef61de8780884b)) (q (w 0x15da03ac46100e9 0xd8c440444380c6 0x118c11c44478d5a 0x8062b1820088c7) (w 0x126e0b386df0d99 0x11061be84410aa1 0x10ea04bc09707f5 0x64415481870316))))) (q (q (q (q (w 0xe8c30883f48877 0xade2b582b687eb 0x18c21ecc3d91179 0xc0c37c44a78e16) (w 0x3e00787a88607 0x3d407280cb00f5 0x12c40bb44a980d2 0x31e1e880c682ef)) (q (w 0xcf21e8c2470f29 0x37a19ec2f10772 0x18c219bc0e3066e 0xf541894215842a) (w 0xee642086308627 0xd601b80350411 0x18c21c7c38f0c61 0x173c13d44af8dda))) (q (q (w 0x22040b981ee84f7 0x179c33b4173849e 0xada110c2b30442 0x9a414280f70e3e) (w 0x9ee2da827a8567 0x49419444b18cca 0xca601388ce824b 0xa2a25dc0950b5d)) (q (w 0x1604145c2670576 0x87c18e823e89cf 0x8fe207846500de 0x1c31881d10ff9) (w 0x13ac2ac431d820a 0x294228820c8a13 0x9c18e8509001a 0x12b427f84210846)))) (q (q (q (w 0x1194207830d09d6 0x130a18ec0070c62 0x8fc0bb84230de6 0x1194207830d000e) (w 0xbe4358838088a3 0x1144242848302ce 0x127c03783ed09d6 0xc74232840f061a)) (q (w 0x13fe28687a688a3 0x11443e384770c9e 0x1c318840f0656 0xe401e807688a3) (w 0x40c2c5830b06a6 0x121421084230986 0x77c0ff81670e7a 0xc743e9845103c2))) (q (q (w 0x127c03783ed09d6 0x103c186823f02ee 0xe6326800708ca 0x1f741bc83970a45) (w 0x29c2c581e106ba 0x193c41986430112 0x108c40b802702ca 0x217c3f884ad0842)) (q (w 0x13ac195864d0072 0x103c1868493000e 0x2184092403988ca 0xe601c803d8aca) (w 0x217a03bc5670c6d 0xe403b40a7847e 0x18e427f86588073 0xccc10240778c62)))))))) (q (q (q (q (q (q (q (w 0xff41d5819d05f2 0x3e4067410387fe 0x59c03b88030206 0x11dc242880b0046) (w 0x1f1c1ac81a30af2 0xcac2b3800709d6 0x1934207846500de 0xca44744023807a)) (q (w 0x1c06740778846 0x21cc010803d01f2 0x15bc03b84850906 0xf62078465000e) (w 0x33e29083930fb9 0xd7c36682350199 0x23401e83ff019e 0x21cc16381df0012))) (q (q (w 0x1dc242848302ce 0x13ac1bf856f0042 0x103c232806f000e 0x262b380230c8a) (w 0xe400481510c89 0x24c2124009814e 0x9342df4021812a 0x8601083d28047)) (q (w 0x1b2a01cc0030c61 0x35c321403d8136 0x1914280800900ef 0x9e4088408d88ce) (w 0x2042053c24b054e 0x25404985811136 0x1e2407782af014e 0xdbc2d8802c814f)))) (q (q (q (w 0x24c04a805708be 0x43402b80cf817e 0x3bc323862501af 0x234004842b0c6e) (w 0x18c43e1821d0f82 0xa2a081c4670e2a 0x2f447180810a0a 0x15c31880ef055e)) (q (w 0x127c16c869e824b 0x40c2b8863682a3 0x119c1c0883682cb 0x10520bbc08d07da) (w 0x119c18680890966 0x87c1e18103011a 0x33a0cec36909c6 0x191c02b80ef021a))) (q (q (w 0x2421580030c62 0xe312808d02ca 0x87c09e819d02ed 0x1cc408140038006) (w 0x2340ab8002819f 0x14340538628827b 0x5940048125027a 0x23400181e3019e)) (q (w 0x141c392808c8013 0xd8423384eb0432 0x193c00486310006 0xe9a001c1030ab6) (w 0x18c2004c3f9070e 0x16dc13e408d8e1a 0x93c45d852a814f 0x40e2768740819f))))) (q (q (q (q (w 0x183a092c2610c61 0x142c2c4413d843a 0x18c20abc547097e 0x18fc02e41658386) (w 0xfa4362405d80fa 0x676125843e82ef 0x185a0d1c54f0c61 0xfda0e1c2f707be)) (q (w 0x213c30d41ff8742 0x876288859a840b 0xe6211ac55b07d5 0x5ac15a423f8532) (w 0x9240ba82ab0f4e 0x19403d825c849b 0x231c17f82f9076a 0xecc07d83510ad2))) (q (q (w 0xf4033843c81f7 0x9ae135863084c3 0x18c208fc11f0c61 0x7d43184117822e) (w 0x7e60fc863083eb 0x18c2108c2110c61 0x7dc318427d8cc6 0x86610c863083ef)) (q (w 0x18c2129c2530c61 0x7ec318425f84be 0x7f60fe863083f7 0x18c2157c6750c61) (w 0x264318409b8136 0x46e08d86308133 0x18c210bc2170c61 0x76c31841d983b2)))) (q (q (q (w 0x96612c863083b7 0x18c208ec11d0c61 0x78c11241218242 0x49e0f18126844b) (w 0x18c20f1c26f0c61 0x1a84318426d84da 0xad637f863084df 0x18c2163c7130c61)) (q (w 0x1b4c31842d98d92 0xc2e396863085ff 0x18c200cc0190c61 0x65c318430d8e22) (w 0xa5e14b8630832f 0x18c2047c08f0c61 0x1e4c318431d8bfa 0xcae3c886308653))) (q (q (w 0x18c20dcc1b90c61 0x1b1c31843338e06 0x6f60de863086a7 0x18c21acc87b0c61) (w 0x1dd4318435f8d2e 0xa4e149863086d3 0x18c21b7c6930c61 0x1a2c31843878ef6)) (q (w 0xe5e36786308727 0x18c2156c2ad0c61 0xf3431843b58ea2 0x1e0038630879b) (w 0x18c2054c0a90c61 0x186431843cf879e 0xf601e863087a7 0x18c2110c2210c61)))))) (q (q (q (q (q (w 0xc324426184c2 0x41c0f743df8c96 0xff604a877087d7 0xa4e046873f0525) (w 0xd8a011c2450045 0x91635688810662 0x9921b1c0f90bed 0x17821ffc64f0f16)) (q (w 0x254059857b10ba 0x1460288636882b 0x1932212c64d0c8a 0xace13c86370566) (w 0x7e2215c0070071 0xd4402e443d89b2 0x4de083813680bb 0xa2c22c88450b01))) (q (q (w 0x15c05f80950126 0x1146183847c8517 0x181c125852d0f4e 0x41c133841f0b7e) (w 0xa2e28680ef0516 0x1142232c3090b35 0x57c4448897021a 0xf8e1f182f888a3)) (q (w 0x10a07ec0fd0769 0x13542f140418082 0xed62af87e48087 0x47e135811f03f5) (w 0x1192233c12103f5 0xe8c1d0816f083e 0x1e9c07786f10556 0x5be286824b0d5a)))) (q (q (q (w 0x352232c3bb03fd 0xb7a06ac0610136 0x13b41bf81030462 0x2b40c3889c8207) (w 0xc17b8102830f 0x8c624b87868207 0xbde2b481e30a71 0x1a6a025c4610095)) (q (w 0x3ec30e43af875e 0x5de279817681f7 0x3223ec04d09cd 0x20ac046836f02ca) (w 0x124e10b85ad03b2 0x124c40d809b07a5 0x12541e2832287a7 0xe1c312431b8636))) (q (q (w 0x55e1cf81568647 0xf821adc35b018d 0x211423e43878062 0x5760ae86248927) (w 0x18920e5c1cb0c49 0x11c4312411d823a 0x11ce239862488e3 0x16720acc1590c49)) (q (w 0x19c46642298452 0x1712071c0e701c6 0xe6417c449f864a 0x157c1ccc3b506c6) (w 0x12b627a829907ba 0x1912259c0ef0c8a 0x13bc16c44c381de 0x7c2ba861c85b3))))) (q (q (q (q (w 0x29400680eb0036 0x52a00fc0e90156 0x4ac22b86650542 0x1de41048625076e) (w 0x7a0a5c0e90d46 0x414401814b104e 0xc343268241011a 0x7641378393087a)) (q (w 0x12cc32784f90c92 0x3241a68326803f 0xdc0f980df05f2 0x135c26980c7040e) (w 0xd1c13040c980ce 0xa3c13583590d32 0x187406482091006 0x26c40d803d01d6))) (q (q (w 0x134c26b80c7003e 0x1db4193401f81d2 0x18c157800d0156 0x3260ec821104d6) (w 0x18400c80db0199 0x6403d808c8033 0x29401e800d00c2 0x324401827d0156)) (q (w 0xde01b83268193 0x3a430e83510191 0x187a00fc0eb003e 0x7c26140c981de) (w 0xb1c34c803a803f 0x2640468063001a 0x65c401828f0136 0x13bc0d182d9041e)))) (q (q (q (w 0x3a407781d90cae 0xee07580c9003e 0x23400d87c90415 0x7dc0fc80611006) (w 0x206c277809b061a 0x32401d80ef0cae 0x7c07481d901d6 0x4e40c9805c8077)) (q (w 0x1e202ec0690156 0x26c14b8061063a 0x31c40d834707a6 0x174105832d09a6) (w 0x1760ec829500d2 0x23440d809b0031 0x66074803b00ba 0x3404d829700ed))) (q (q (w 0x188405780ab014a 0x7c0ec801901d6 0x7e075861c8033 0xd43368065064d) (w 0x19c22188030476 0x19417c405d86a2 0x135c0a280c700f6 0x8240f983d309a6)) (q (w 0x1741a8827d06d2 0x8441b7800c80c3 0x18414a8803011a 0xec00c801f00ba) (w 0x121c17c401981d2 0xbdc4638519003f 0xee1d980e906be 0x38c11d826b01a9))))))) (q (q (q (q (q (q (w 0x35401b800c80bb 0x19b4032807b011a 0x84c0f9883100ba 0x34a01bc35103b2) (w 0x110c2d580dd1062 0x200c0468063038e 0x59a02ec351052a 0x110c2e3806500f6)) (q (w 0x38c03380370cda 0xd4406a800d1036 0x194336403780ba 0x17625480690446) (w 0xdc061809901a1 0x2ac0f982f8806f 0x234401805c80c3 0x38202ec35104d6))) (q (q (w 0x32031c0e50406 0x30c06280610956 0x1ac22180631006 0xa7c33283b705f2) (w 0x1934327850d0a5a 0xdc1cf83ab0762 0x6401d835100ba 0x3ac30e84b301d2)) (q (w 0xeba00cc0ef0c8a 0xf1412240378ad2 0x17619881fe8077 0x18618484650bc9) (w 0xf62031c4f5047d 0x29439540658abe 0x1e627981c280cf 0x2a203dc45f04c5)))) (q (q (q (w 0xd7400540a983b2 0x30e2af83128017 0x1822063c18b030d 0x13c422040c9889e) (w 0x34628686f0819b 0xc6a069c0f50525 0x116c17440d585aa 0xa6205802881b7)) (q (w 0x189206ec1c10c49 0x72431240e1822e 0x396237862481c7 0x189208bc4690c49) (w 0x86c3124145843e 0x61e0e686248297 0x18920c5c1b70c49 0x164312405b80b6))) (q (q (w 0x46e08d862480b3 0x18920c9c2170c49 0x46431241398272 0x54e0a986248233) (w 0x189209dc13b0c49 0x56c312415582aa 0x4a60a3812882b7 0x892093c147024d)) (q (w 0x4dc4404147828e 0x72c0ad41b7849e 0x2224017825a82b7 0x43437a807b06d6) (w 0x4e412a41c180ae 0x2bc14282090562 0x52c15c41c38296 0x20ba0e3c2850396))))) (q (q (q (q (w 0x114418b41c989d2 0x24c2c0857b0b1a 0x11c02686070bf6 0xcf20e6c24b0042) (w 0x170c18b81b10746 0x24c18a857b0b0a 0x92c02e8111012a 0x7ce408818901de)) (q (w 0x3241aa88a30c25 0x32642782cf098e 0x158415680e90771 0x320fbc4f5042a) (w 0x6e00d81530786 0x70a0a9c14b02b5 0x26c08f40e381c6 0x1254144409b89be))) (q (q (w 0x3740c58166823f 0x62e2aa82c082b7 0x190a0ffc37f06e5 0x176c1ca420387ae) (w 0x84e1408648840f 0x22240f580130229 0x16942da824703a6 0x21e4017802c8027)) (q (w 0x219408980bb03aa 0xb637a8057021a 0xae01580310175 0x59a018c35d00cd) (w 0xbf42f441138272 0x86e08e8352842f 0x7220bec24702f9 0x9e411841c988e6)))) (q (q (q (w 0x196c21b831e843f 0x102c3a585410512 0xefc16b42238a1a 0xf34110820a844b) (w 0x82e143821503b2 0x97c25381390151 0x8860c582f88153 0x1642118c4a504b9)) (q (w 0x9c093423b85be 0xb9c18c80c8804f 0xb3c16e84190a66 0x109a093c40b08aa) (w 0x48e2478123058a 0x100a080c1010bed 0x48c00680b10082 0x30c245833b08ea))) (q (q (w 0x1f8400584dd09be 0xd2c27a83d50e86 0x80414383b505f2 0x12fc24184748017) (w 0x129c0dd84a5061e 0x13d410582530152 0x48e0a585728153 0x133c1aa83fd0fad)) (q (w 0x464211420b8cc2 0x38415a423f891a 0x4ec05883ce848b 0x9b412240b18326) (w 0x39427042458326 0x64c19542538aaa 0x97e1c4838a84b7 0xbac26382f30fb1)))))) (q (q (q (q (q (w 0x94c1de86470816 0x94e22a82cf0a76 0x1f6c26385c10439 0x9342ae83bd0876) (w 0x88210ec455059e 0x238203cc07907ca 0x14c1db809d0c76 0x4a110c6b3097a)) (q (w 0x6c42e185bb037e 0xcbc126805d0312 0x96c077824b1022 0x1e4326855d0442) (w 0x115407784fd070a 0xfbc00840138c92 0x8c2eb8885012e 0x131c17885e10302))) (q (q (w 0x193421d855d0fb6 0xb3c4278253077a 0x115407780130c86 0x191431b853b0c92) (w 0x4e1d6801e8023 0xf94244876f0a71 0x8dc354401f8abe 0x7c25282f902ce)) (q (w 0xea40bd83e5006e 0x8e03582f8803f 0x19201bc51d06b5 0xbe41a284a302ae) (w 0x157c07c8363006e 0x5dc06e84f307aa 0xeac1a282f8806f 0x3e41b188d3080e)))) (q (q (q (w 0x1761c183dd0abe 0x7e0bd8231003d 0x157c00f80370c99 0x63c09a401f8022) (w 0x13f400f805c806f 0x14ec1ff40118022 0x15840a586e2803f 0x11aa008c0110396)) (q (w 0x45c24e83710cd2 0x76c0fa405d8022 0x1e6278865e80cb 0x7640c98371116d) (w 0x10c050844a812f 0xa9c126827503e6 0x3bc326832f0496 0x111414086470592))) (q (q (w 0xdc431b88050892 0x127432284f10472 0x1743218011022e 0x1e40ad86da80bb) (w 0x13c41ee82730cfa 0x157c1808117093a 0x4404b801100ba 0x12e098804a8023)) (q (w 0x1042a883350475 0x19cc1bb84dd09ca 0x1394066404189e6 0x1e3c05784df0cfe) (w 0x1e6135846680bb 0xe2005c1c50015 0xa44272881100f2 0x274020837904ea))))) (q (q (q (q (w 0x1b5437383850122 0x1934279836109fa 0x191407780110f5e 0x732020c53b0f16) (w 0x20e412b8079834a 0x1934321824b01de 0x4402086450f5e 0x213c20e86d4812f)) (q (w 0x27625980470942 0x1043218649012e 0x62c1f140978022 0x19342aa84f50e6a) (w 0x3bc10e40cd8532 0x25c06686490a76 0x27402086450c86 0x4402086430c92))) (q (q (w 0x9d40a3805c8083 0x92c14e84fd054e 0x4402087210c9a 0x190c215864501de) (w 0x17600886450082 0x1e61268079065d 0x104390864d00ba 0x25e32280ef0022)) (q (w 0x1bc0a084b700d9 0x19c006809b0936 0x153402184dd007a 0x76414c871b010e) (w 0x13c402e8361012e 0x42021c041093a 0xfa432180ef00f2 0x191402087210c9a)))) (q (q (q (w 0x10ac008405d8086 0x237405187a880cf 0x6f43ad406d835e 0xd5c036861d01a6) (w 0xa64043803d008e 0x191c1fb839f00ce 0x17400381d90032 0x19140088043076e)) (q (w 0xe62020c041093a 0x10427a855f0532 0x44230804107ba 0x10400f86368083) (w 0xb2c105401f89ea 0x115c13283b700ae 0x4402086370c92 0xc2a021c2fb0c86))) (q (q (w 0x10c1c783b901b2 0x7c0f8806305f2 0x18dc322856109ea 0x100431b401f8082) (w 0x10e00f83e90082 0x4ac02b86f503ed 0xedc26d84df10e2 0x118c177886f0c8e)) (q (w 0x12740218643050e 0x10431b8561003e 0x2c061401f8022 0xedc080400b8ac2) (w 0xb3c03a83190416 0xd2c054800b0c86 0x8041da82f905f6 0x13f43248457050e)))))))))) (q (q (q (q (q (w 0x7c00886370ac2 0xa343f6400b8082 0x7c005849d0ac2 0x224a005c0410c6e) (w 0xfc1be401180a6 0x186c172401f90fe 0x2600483fa807f 0x1060af85c1112d)) (q (w 0x1b72011c02300f9 0x180c0358349030e 0xbec44882f9008a 0x10e32683a7075a) (w 0x18dc3c681cb0385 0x2c327816f0442 0x3d403f802280a7 0x3404880308047))) (q (q (w 0x11402c805b017e 0x18740c380238046 0xeb41fd83390682 0xeec029864d0086) (w 0x13f41c2864f0782 0x8a018c00b07da 0x193c0b7864d075a 0x61c1fc83390016)) (q (w 0x18dc07f81c28047 0x1acc30e81870046 0x38c30e40238062 0x3a407780ed0c6e) (w 0x1c142a240238046 0x6c0aa40318a7e 0x2bc11f88de8037 0xdc4207816f0c9a)))) (q (q (q (w 0x54a021c00b0c9e 0x18dc0a581cb0036 0x103c1b880890086 0x113434384550c92) (w 0x8a40b0401b8046 0x32c1a782f88047 0x1a419080df07ce 0x2bc12e8271052a)) (q (w 0x10d2021c3ad01ea 0x222c24a82cd098a 0xbe40628336808b 0x9a41d6883d056e) (w 0x220c113405381ee 0x5c40f640598aae 0xb0c171405d83d6 0x181408585c10bb2))) (q (q (w 0x91c22888891106 0x14340af81d3112e 0x44a031c3a10746 0x834104816903be) (w 0xf94009837a80cf 0x11cc0a284908027 0x1ae325806989da 0x192c32781450391)) (q (w 0x59c0b488ea80db 0x83410481df0272 0x1be286881104ea 0xa9c13a80671135) (w 0x514057806f0bba 0xe841d1824b09da 0x192c03683df01de 0x1b640186fa80cf))))) (q (q (w 0x19e03580670c99 0x106c26e801f0f61 0xa6405782350a96 0x7e2ad84ed0006) (w 0x124a035c64f0f16 0x43405f806f8126 0x116402b806b0516 0x3bc033864b07be)) (q (w 0x1c3c013842080d7 0x1204013c7b309b6 0x1934009864e80f3 0x1164077806e8027) (w 0x4e1cf8013021a 0x191c2a9846d004d 0x1cc428d81630026 0x9c39f0c9a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,84030527453283572114432018),(1,2040039),(2,220453289377796),(3,15504023604),(4,4575229423429523963936),(5,2089081),(7,31433989956032501188280326),(8,1807988108998335414281),(9,41376582393910554814988749089167187989),(12,4362502177),(13,968340446848131112),(14,13691822217),(15,140204444467415),(16,1842020079907446816),(17,38387970060725903742582828),(18,66525151658025),(20,544992186538917895),(21,4764893191),(22,3837377660033962418196),(24,38387453479834795056046100),(26,104465953792135),(27,4095438417333848432646),(28,1026874047126208553),(29,4686035997458581610556),(30,10000318516),(31,1787986231368908818),(32,37782621617138756137476149),(33,139102650867857),(34,4686017986908496977961),(35,47831507533831),(37,544992182982221831),(38,29139809861637),(40,16980385856),(41,1139528916178288790),(42,468410098126192657),(44,2535571094356827459098052686889001),(45,79723788017704),(46,37479061875050856176795668),(47,1751951388109856789),(48,21104030036372685446239567487525290016),(49,314474552747709214612779343913),(50,846779546632224820),(51,64984190459764303940984872),(52,139104932782120),(53,64984375030790033368424501),(54,1107986675081248918),(56,571993285661066193087746924678),(58,66525822763049),(59,16711975126),(60,633901773232526021517373775913),(61,55528894357545),(63,923334691372802184),(65,69825297129531),(69,4686036000755103023157),(70,12685000756),(71,14429610036),(76,10000425012),(83,3689754181594427990020),(86,69827176046639),(88,118206560108584),(99,572014334193311791),(100,311997463706443362387637141508),(103,563017027187785773),(104,572025876515356719),(106,572025879065714767),(107,459422690886098976),(109,563016480653418504),(110,11879686184),(112,95118829191208),(114,15638241320),(120,436884902009708561),(125,16980385808),(126,123708011642932),(129,136904298946775),(132,463926289976598566),(135,76775349870719781284741294),(136,30527775292244086690578438),(139,15638257704),(140,125905692565544),(141,90718635196456),(142,125905154768936),(143,4685941425715100115014),(144,125905692565556),(145,15101075496),(146,12953559092),(147,4649142523055594840151),(148,1026915284114505769),(154,2140029502325107515398),(155,4021858611570007154696),(156,11745419304),(157,11208286248),(158,2040001),(159,118210252128422),(161,572025879132741702),(162,16711622696),(163,1116998273119723561),(164,234199826416320516),(165,12953526312),(168,1044962121573064870),(170,8560118009300832780328),(172,8560118003803140194344),(174,8560118009300698333224),(176,4575080794195117850668),(178,846777896961876020),(183,572025878662881333),(185,572025875709927444),(186,59927746158624),(188,12819341489),(190,68723436593172),(191,1153060609539711191),(192,311994441428738269417878962194),(193,69827377741871),(194,4685932413567103057924),(200,468430990793498671),(201,12415565864),(202,59928820097061),(203,1107986675148177460),(204,292763115857379348),(205,1153051262549614759),(206,563000535318700052),(207,70126220933327874010955926),(208,53330676531260),(209,136901949571124),(212,468410098394669092),(213,91816200577060),(214,35738154803217),(218,118478567708927282362253318),(219,38388006927186405009727496),(220,125906430828596),(221,12953534641),(224,309516445619136065294435500036),(227,140750441676840),(229,12953460776),(231,468418346275315733),(235,2324523968508660645906),(236,1466420),(237,12550823988),(238,9999556640),(241,16980090932),(252,828760198978109492),(253,846774597487591476),(254,846777896022474804),(255,1121520017039089871),(257,15101321302),(258,218259971039241),(259,15053011593488519725060),(260,104465954029718),(261,31133308234818612279812137),(264,101166680678452),(265,139095066730549),(266,12953526324),(267,3542180230654153236496),(268,16711622708),(269,1031425479670136872),(271,572025879065534511),(273,2576175536109455283082613892792364),(274,572013784035155975),(275,4021840609816753848364),(278,141295700901952),(281,1459221260285812740),(286,3557064723),(290,139099831173160),(294,562985691106353184),(296,69825095983126),(298,12953559214),(299,562985690569449504),(300,12685107252),(303,53882311630898),(307,571992889958408224),(309,12684992564),(317,288265014660677676),(318,1107989974287040564),(319,136904567431383),(321,139103724937380),(333,10847153946333620658216),(342,1107986666892820488),(345,69827310379055),(349,1819489987679658030),(360,138000454697110),(366,468430992672743433),(368,8560329672983143260247),(376,224306412503116),(377,51133398310982),(378,2454426608217461897916756739112964),(383,139100570034228),(385,68727664648261),(386,1639370194458026028),(392,68723839180817),(394,216057591799814),(396,468430991934496847),(400,122060220498065),(401,125906698272808),(404,869298093987987508),(409,1031425481684066356),(427,6308945939),(428,1112492474402897972),(433,140752589668557),(437,454892702644117512),(438,3542202753600629358668),(440,15503515688),(442,76472860125378542785101984),(451,387348602160300036),(457,1112492474402766900),(458,11953958589105315053572),(459,139100570148916),(461,55531914207237),(462,6788973833459308699735),(466,1002769818758124531896023425045),(470,16980336855),(478,53332153065504),(484,4649011904371877331020),(485,468430992672219143),(488,68725651234869),(493,572025878663061551),(495,983142),(496,387322213545590788),(501,270245117720600596),(506,563017030140936269),(510,29140413915141),(514,1153045214162190541),(516,572010485164728385),(518,213861857525859),(521,37782953708079925550268453),(522,1967626491485306554722645574828038),(527,572025876515348512),(530,8322285632),(543,563000534983155732),(547,4686035997458245992508),(552,13429792686745225437225),(568,9187586560124268249128),(569,16712015912),(572,3837377666631099293701),(574,38385793088207380925267974),(575,563009333156831302),(585,2576123542324171673458086076743698),(588,13503588686185123004494),(591,4095636603756207259692),(592,56630687858729),(598,2089185),(599,14429986868),(600,38388006882156456922431532),(602,572010484829118496),(604,213856219611140),(605,3320765255823652986886),(608,4058752127208035762198),(635,224853684822022),(651,37480279499793302372859936),(653,140754468700334),(658,4575229431126910681120),(660,68726725271643),(665,57181383213061),(670,4685972948162437439538),(681,15905816676),(686,68725986926624),(691,16711983297),(694,15053106167432971141196),(697,15101075640),(701,218254266122244),(702,387355199229968388),(703,2361444477154332344336),(704,222652312633348),(711,3252501),(713,486445391383175204),(714,2662705),(715,3252503),(717,3320765255823988736044),(719,3219739),(720,3350817),(723,3252517),(729,3350823),(730,216057927548972),(732,217707194990636),(734,222105241501740),(738,4095636594410358423596),(740,3350833),(741,3320801288470640820242),(742,29140413874181),(744,66523675041828),(748,3318085),(750,1824027674583752780),(751,1801492083522560018),(752,217709342736460),(756,3542180230654153293840),(757,3318097),(758,29140346839060),(759,3318111),(760,432396697558696012),(761,1153060607929049209),(762,18135842856281024290144260),(764,192965498683396),(765,18135842856281025699545094),(778,1787976885586771972),(781,26642366473),(813,69827377872990),(816,56631157776466),(818,69827377741886),(819,56631157776406),(836,2875675),(850,633901772789241148365995319316),(851,69825498669118),(854,69827377725500),(855,572025878327337013),(858,45633759518740),(859,572010484829143110),(860,4095636601008770613294),(874,2751725588),(883,2751725590),(890,55528894308390),(894,31131979875570177766735876),(896,57177826205734),(899,468430992672809039),(910,1013422079700615318),(919,1040437078246555688),(931,4362240017),(933,38387490413869084560539692),(934,468430992404308006),(940,69822476674246443893792855),(946,56630687973398),(949,1040457422433992870),(951,139103322218702),(953,544996034964398118),(958,56631627538470),(959,1783495277937418316),(963,69827377872958),(976,96114288681857373589422126),(979,563017030878896181),(980,234198726703366148),(985,1153060609606852828),(989,55615273738284145050394711),(994,129757876101284),(999,1139547611433050296),(1002,224855966539780),(1015,2147647505),(1025,1564844),(1028,3763397025106856566790),(1034,2535603286540910613948541442342918),(1037,1237124),(1040,563017029805056045),(1041,563000534513369133),(1042,53330676359190),(1044,101166815166614),(1049,572025879535558743),(1053,139104932896956),(1055,544994935452770340),(1058,468430988847120391),(1063,6912925715),(1065,495453140528414807),(1068,69826371084375),(1069,38386900045993434027507756),(1070,53332622811168),(1077,69824827506767),(1082,53330676531248),(1083,572013783833829438),(1084,31131795439656287464644612),(1086,57177826205732),(1088,69827377856572),(1089,454896551270432809),(1090,495453140528382039),(1091,56631157776435),(1092,68723436593188),(1093,572024229798355023),(1094,69825901322327),(1095,3837377666631099293704),(1096,468427692728123400),(1098,69826370871355),(1099,68726724976693),(1101,1819524072808636460),(1102,554003234286264358),(1104,468412297619251205),(1105,15089900570890291265540),(1106,441397847553171506),(1110,69825297096763),(1112,129757876101316),(1113,104465954029703),(1114,69827377356839),(1120,88255274419400942389723140),(1131,722987208486467894123423760388),(1135,1044962118687047830),(1137,53330676359188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733141,get4 s2733141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe7c32685650d49 0x114c035864b0026 0xb42009c3df00ce 0x11b43d9819b015e) (w 0x159428d86470aa6 0xe7c035864b0c9a 0x11b403c40138026 0xfa400f40278aca)) (q (w 0xbe41a58404803f 0xdfc0ff856f0206 0x192c009839f0c8a 0x3e41b183748027) (w 0x1fba033c56907ae 0x4f431b406b81da 0x4e410440138026 0x514057880300da))) (q (q (w 0x93c1f5406f89da 0xb3416984ba80f3 0x21e00b82c280fb 0x1732009c0130c95) (w 0x83a043c2c3010e 0x15fc0a740898276 0xa1405780528123 0x25e1eb832080a7)) (q (w 0x26e09780c7029d 0x7204ec14508e1 0x4640ae8429021e 0x1bc0b180dd090a) (w 0x760018473028a 0x20ea037c13d0c95 0x1bc31b40438086 0x28e357864c80df)))) (q (q (q (w 0x90407880430c39 0x193a00ec01d1076 0x191400e80438146 0x1a4021401d84fe) (w 0x191c08684928087 0x116407788e30126 0x10c00e80030c92 0x193c325806f0026)) (q (w 0x15940bf8644803b 0x192c00e864f0146 0x192c00f806f0026 0x7607980208027) (w 0x7e07b82550561 0xe0403b84ef0139 0x1a600986428087 0x11cc27781450a05))) (q (q (w 0x159c03b409d8c96 0x15bc00980428147 0x9a04ec64b013a 0x28423e402784e2) (w 0x1982054c6e7013e 0x30e12580b30d6a 0x27403780ef0151 0x28c31b40c580d2)) (q (w 0x9a051c0130c96 0x27441d864b0766 0x1914325801300ee 0x30c3334013818a) (w 0x193412580a90076 0x192c00186490026 0x27403480a3018a 0x4e3ea82068007))))) (q (q (q (q (w 0x3bc02b8825009a 0x1bc1ef8459059e 0x220a013c069013a 0x160415d888f10f2) (w 0x8f40978131012a 0x9c086877d0daa 0x116403780ef00ae 0x9e03483df013a)) (q (w 0x193a01dc18f0871 0x1914001804d895a 0xcc1ca4003804e 0xce0a185dc804f) (w 0x1a6169804905cd 0x17642c080270299 0xf4429685bd03ce 0x17d2013c00308c2))) (q (q (w 0x1be05f8049009e 0xb92028c0510c99 0x27605385e10c2a 0x1e1a009c0b50025) (w 0x28e13d8665093e 0x79c0f2812d1029 0x2b41e285d1029e 0x15c00184610306)) (q (w 0x1812054c50d0126 0x225c2288307074a 0x25402b80270146 0x9e054850d0126) (w 0x36c444885b0309 0x6dc013810d0382 0x15c00184610152 0x1e1a013c093012a)))) (q (q (q (w 0x5cc3a5859b0322 0x115406a888d0286 0x2a6001817d059e 0x133c1e888230445) (w 0x81445185f1013a 0x2a42f082f1012a 0x115406a888d0286 0x276001884f059e)) (q (w 0xc322801b0c85 0xecc1d680668037 0x30e005864e816b 0xe1c17240c58006) (w 0x17cc03340cb817a 0x544001876f0ad2 0x1924326811706e2 0x1932033c6430036))) (q (q (w 0x19e03380cd8426 0x9409582c90ed5 0x22c408282bd029a 0x15c23084810506) (w 0x3bc029863681a7 0xc069864701ae 0x190c32480670c8a 0x43402a80fa80a7)) (q (w 0x118406980510c8e 0x192402986430006 0x14e066864d00ce 0x220202ac5cb0825) (w 0x1262033c24f08f6 0x28a066c60d0efe 0x6dc086807b1112 0x1ee001846100ae)))))) (q (q (q (q (q (w 0x143405688b5029d 0x28c03183d0815b 0x15c05681b702de 0x1f12031c00308c2) (w 0x222444b810508ee 0x6dc03d80a30ca6 0xc2308057015a 0x162069c0630caa)) (q (w 0x9d4106830703a2 0x9dc3d381470d5a 0x34c14e824b0116 0x2b428684fd015e) (w 0x13e4001846100ae 0x194402980630caa 0x166029801b00c6 0x164031c1230c6d))) (q (q (w 0x3402d807e81ab 0x78416d871d00e2 0x39c0b180dd09ca 0x3e446f813f033e) (w 0x80c08b8371015e 0x16e04582750c92 0x116c088802b05c9 0x89c0ea84170c36)) (q (w 0x5cc0f581ef0b72 0x14343d3830701a2 0xae001824b0d5a 0x14c06a805b0c85) (w 0x17c268405980b2 0xf442288601081a 0x1ec05181d302fa 0x15c05681b70a1a)))) (q (q (q (w 0x164029800308c2 0xdac15080d680b7 0x1ab41838277044e 0x16c12587a70116) (w 0x118402b81b7015a 0xc029850d00b2 0x5cc0be80a280b3 0x19143ac864880b7)) (q (w 0x52c142801f0272 0x45c170401f8396 0x17e31e86390e5e 0x7e0318059003e) (w 0x15c056802700b5 0x34c1f6800308c2 0x7e02c8053003e 0x111a013c16f0c89))) (q (q (w 0x2cc267825110d6 0xe9444d824d019e 0xc1c04582770056 0x14343d3824b0d5a) (w 0x16400f802707da 0xc005864f00a6 0x7e091801a8017 0x160433282d30065)) (q (w 0x9e22a85bd04f6 0xcfc2ae8303039d 0x6441dd807c8067 0xcc24b87870cb6) (w 0x14e00184550a1a 0xf441d080550081 0x1060e98889112e 0x1f42f080a7007d))))) (q (q (q (q (w 0x222c03388210742 0x14340198093012a 0x104013800308aa 0x24c04a888b00a6) (w 0xc22a850d0066 0x7e00f8636804f 0x102c3b9853d10e9 0x169c2e188d70362)) (q (w 0xc2dc85b5026a 0x31c13c88748067 0x7540428032807f 0x1d1c03783e10486) (w 0x13c02481990172 0x115401f80ef017e 0x3ec32240338006 0xcc3a3803f8c9a))) (q (q (w 0x1932019c01f0016 0xa41ca404181f6 0x17642c0861b05a6 0xfb400d40538b72) (w 0x166169839480ab 0xbd402dc5d90b02 0xacc13b889b0022 0x4622a82a70556)) (q (w 0x145411783910181 0x167c2da81d30106 0x18e15281b10b86 0xe5415f811f0685) (w 0x1604169806905ca 0x18a033c5d90bd6 0x19c44d82a5018e 0x115400880eb016e)))) (q (q (q (w 0x1a604980950006 0x14e22a80530b79 0x14c06382b30551 0xf1a037c00308aa) (w 0x227438381330bf2 0x15142a084c50a26 0xa7c03382bb092e 0x90c03780eb016e)) (q (w 0x254001845500d2 0x1ba02ac0550126 0x10400d40698486 0xcc02a8249035a) (w 0xaa019c00b003e 0x107c029402b82fa 0x19c44d4041843e 0x10407580b700c6))) (q (q (w 0x254125821f08aa 0xc0b7802b0126 0x6c04b861c8057 0xac0b483110c86) (w 0x314005801f0066 0x133c0c6805c8037 0xefc35b874d10ee 0xc16780a908aa)) (q (w 0x105200fc0a9084a 0x8944428667092a 0x22344278455077e 0x274212402b8006) (w 0x145a00fc01f0056 0xefc0778409077a 0x22340548747007e 0x1a40084033803e))))))) (q (q (q (q (q (q (w 0x4c3b240118006 0x5ac0f4883f099e 0x4412481750556 0xac04e8095109e) (w 0x4600182cf08aa 0xb9417383c5042d 0x3ac05980b70cce 0x7c019802b0022)) (q (w 0xc1678455111a 0x102c2d488c08023 0x13c16e8581099a 0x115405c80bf0142) (w 0x18da00fc003109e 0x221a015c22d038e 0xce21f81eb07e2 0x5c1f9888703d9))) (q (q (w 0x115402782e505ce 0xe5200bc2cf0006 0x16a425c85d90092 0xbc01b40418b46) (w 0x133c42984390eca 0x115408a81ed099a 0x1041278003059e 0x5f40938033002e)) (q (w 0xb3c42784550056 0x7c07480110006 0x191200bc01f01de 0x5e0088017009a) (w 0xd54192803b0301 0x199c3b284c10996 0xc42782cf08aa 0x4c18a81b4803f)))) (q (q (q (w 0x5c04a801f0142 0xc22a82cf0022 0x582008c00b0036 0x7bc0e980c70bda) (w 0x115408583fd10fa 0x5e00186d501de 0x8c0b0842d1149 0x2140f581070037)) (q (w 0x5c1f081d5047a 0x115402b809b0176 0xb4c00186d501de 0x53c2198786802f) (w 0x5f403c857f04f6 0x115402b809b002e 0xc36a80ef00d6 0x133445681ea802f))) (q (q (w 0x115402583cb0afe 0x22b40b0402b8006 0x21f2015c02b0bf6 0x12c2017c1070bda) (w 0x1d41f9802b02fa 0x1b5403580ef002e 0x15c04d802f0176 0xf1a00bc00308aa)) (q (w 0x15f400d402b8a26 0x2ec0b081d307fa 0x26c01782d30bf6 0x6e001845500ae) (w 0x10cc018802b0a81 0xa7c15185ef0e02 0xb342fd801b0576 0x26c01786d505a6))))) (q (q (q (q (w 0x5c001845500ae 0x7ac26683ca8037 0x1cc0a7402b8bf6 0x13442d0842f01e6) (w 0xdb4119838d0bb6 0x74c11588ad07fa 0x1b540118161092a 0x26c0158017005a)) (q (w 0x115402b80bb005e 0x6c012807505fa 0x22841ca40238006 0x8c15d82a30bb2) (w 0xb436a801b004a 0x2ec017809b0056 0x6e001845500ae 0xf1c17682270a51))) (q (q (w 0x150c2a085ef092a 0x91c28685bd04f6 0x5c015801b0496 0x15c05d809b005a) (w 0x30c0018455005e 0x5e008800b0006 0xa404385950365 0xf8406583410096)) (q (w 0x14c44881d30012 0x115402b809b0dce 0x242004c003008a 0x177c268401b8dfa) (w 0x53c21984310a7e 0xc5400285c30366 0x6c28a81d305a6 0x15c04a80930136)))) (q (q (q (w 0x12a002c00308aa 0x176c25c85c90366 0x22b444183950baa 0x74c002807507e6) (w 0x9c00480ed0036 0x15c04d8093012a 0x16a002c00308aa 0x115437e85bd0dea)) (q (w 0x24c04a80570006 0x1600284248013 0x181425c85d900b1 0xf4444184510c02) (w 0x240e98005048e 0x15c04d8093012a 0x1e82002c00308aa 0x173c26483950866))) (q (q (w 0x13dc18a81e90bb6 0x21140a6859302da 0x57c083813710fa 0x15c04d8095000a) (w 0x302002c00308aa 0x12541c883c70d12 0x145444a81a1045e 0x90c0e9808304ee)) (q (w 0x2408381a88037 0x115404d80050036 0x30c04980570006 0x4400580170006) (w 0x19140758050800b 0xbc404e85e90042 0xbf4105888d077e 0x115403a83190942)))))) (q (q (q (q (q (w 0x72004c003059e 0x5f411385a1034e 0xc140ca860710fa 0xbc17e842508fe) (w 0x1d1c0ce803e802f 0xb41e482f3002e 0x82c36a802f07e6 0x1d418c84a105fa)) (q (w 0xc00482cf08aa 0x2540648012802f 0xbf4004801f002e 0xb3c25080750632) (w 0x2c22a8011000a 0x200c09f40038006 0x261d1856c800b 0x4a005c4550739))) (q (q (w 0x1b5416780bd002a 0x3a008c0570942 0x115414d400f8006 0x241d085b30d72) (w 0xfd41fb83bd07b6 0x2628683bf1066 0x5540ac81790069 0x4e001813b0326)) (q (w 0x2042c785970001 0x99c20f80bd0b72 0x15c00c86d504ae 0x85407e40018006) (w 0x96403240158006 0xc13540178006 0x7600181f88037 0x9f200fc0030421)))) (q (q (q (w 0xc10a40218006 0x9600181fa8047 0x762013c00303f9 0xc0ed40298006) (w 0xb600181208057 0x68a017c00303c5 0xc17f40318006 0xd6001808c8067)) (q (w 0x12ba01bc003032d 0xc047403b8006 0x10600181d6807f 0x492022c0030651) (w 0xc3d440498006 0x13600181488097 0x59201cc0030071 0xc0dc404f8006))) (q (q (w 0x14e001833280a3 0xe4a02ac00306b1 0xc1cb40598006 0x17600182ac80b7) (w 0xf2003c003000d 0xc04c403d8006 0x196001821880c7 0x46a033c0030239)) (q (w 0xc00c40698006 0x1ae00181928033 0xc8a037c00301c1 0xc10d40718006) (w 0x1d6001824480e7 0x192a001c0030161 0x18c00640798186 0x1ac039802900a6))))) (q (q (q (q (w 0x1c403380e50026 0xa40ee80248027 0x6ac00240258026 0x115c0148105005a) (w 0x1600386490026 0x64002802f0049 0x1943e740058c9a 0x193427d80050c96)) (q (w 0x1e41b08000800b 0x172002c013000a 0x19402b84fb0032 0x200a002c0050026) (w 0x96032803100a2 0x42002c0050c85 0x1044324864b08ae 0x4c00280070032))) (q (q (w 0x294029800c800b 0x19401480250156 0x190a002c0050023 0x4e00286370076) (w 0x1912002c0050c6d 0x1401185730016 0x4c003864900f2 0x4a2002c0110c96)) (q (w 0xf40134007809e 0x9d4153806f0482 0xc01b820d00da 0xa4057803900d6) (w 0x2e00284fb0032 0x190a008c0690039 0x2e31b86450016 0x140158007002d)))) (q (q (q (w 0x3400f8802800f 0xa4057803f041a 0xe001806b09f6 0x3602d80330019) (w 0x2e321803b0015 0x4e03581391051 0x5e035813b1165 0x193403a8803001a)) (q (w 0x3bc004400d80d6 0x1ac3dd40098016 0x34004800b00be 0xd8402140098c96) (w 0x102004c0090016 0x97c1b384330212 0xefc1aa86a710b2 0x11e42bd400d8816))) (q (q (w 0x216400680cd0b8a 0x12d442e85250a26 0x11c1ab840904ce 0x18dc22e808301de) (w 0x241df86470c96 0x182006c0050016 0x14341fa83db04ae 0x18dc077800b077e)) (q (w 0x172005c009001a 0x3bc277806500ae 0x2631b800b0012 0x72c0dd81c5000d) (w 0x8c02480f7008a 0x1432340078012 0x1e00386448013 0x2e00380b50c99)))))))) (q (q (q (w 0x600580010005 0x190c000803b0c6d 0x84034881a8003 0x5c01e8059004e) (w 0x4c008881a8007 0x5c001803d006a 0x22401e40038052 0x7c02a80271036)) (q (w 0xc401806f0036 0x12a001c06b0052 0x102c36a884f0736 0x40048019008e) (w 0x20241b280828017 0x27c026800f0a66 0x1b5402b80bd111e 0x117400c8267008e))) (q (q (w 0xc00580010012 0x2400a86368013 0xd8403b864b000e 0x193c000c0050002) (w 0x1dc1b08038800f 0xc00280790c8a 0x12b400340018002 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733141 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1372 91),Z2482,Z3810⟩,⟨(R u1 Z408 1),Z1583,(R u120 Z2790 120),(R u1 Z408 1)⟩,⟨(R u78 Z819 78),(R u37 Z1908 37),(R Z3099 u122 122),(R u78 Z819 78)⟩,⟨(R u85 Z1109 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3325,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1431,(R Z2588 u122 122),Z3915⟩,⟨(R u12 Z521 12),Z1614,(R u120 Z2839 120),(R u12 Z521 12)⟩,⟨Z927,(R u37 Z1970 37),(R u121 Z3150 121),Z927⟩,⟨Z1180,Z2332,Z3475,Z1180⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2639,Z4078⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1728 36),(R u120 Z2910 120),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z980 91),(R u36 Z2029 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u91 Z980 91)⟩,⟨(R u120 Z1221 120),Z2390,Z3545,(R u120 Z1221 120)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1538 78),(R u36 Z2667 36),(R u78 Z284 78)⟩,⟨(R u79 Z772 79),(R u36 Z1825 36),(R u121 Z2942 121),(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,(R u120 Z3299 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u79 Z2421 79),Z3665,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1388 91),Z2487,Z3818⟩,⟨(R u65 Z441 65),(R u79 Z1587 79),(R u120 Z2794 120),(R u65 Z441 65)⟩,⟨Z896,(R u37 Z1914 37),(R Z3104 u122 122),Z896⟩,⟨(R u21 Z1131 21),(R u37 Z2281 37),Z3372,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),(R Z2593 u122 122),Z4026⟩,⟨(R u91 Z554 91),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2851,(R u91 Z554 91)⟩,⟨(R Z932 u81 81),(R Z1983 u167 167),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z932 u81 81)⟩,⟨Z1193,Z2358,Z3495,Z1193⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1511,Z2645,(R (R Z4117 u42 42) u106 106)⟩,⟨(R u78 Z702 78),Z1765,(R u57 Z2925 57),(R u78 Z702 78)⟩,⟨Z1001,(R u120 Z2047 120),Z3259,Z1001⟩,⟨Z1225,(R Z2406 u15 15),Z3551,Z1225⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1542 78),(R u120 Z2680 120),(R u79 Z334 79)⟩,⟨Z777,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3026 121),Z777⟩,⟨Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3304 120),Z1076⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3689,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1392 91),Z2541,Z3824⟩,⟨Z459,(R u91 Z1592 91),Z2799,Z459⟩,⟨Z901,(R u101 Z1936 101),(R u57 Z3112 57),Z901⟩,⟨(R u21 Z1144 21),(R u37 Z2291 37),Z3417,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),Z2610,(R (R Z4039 u42 42) u106 106)⟩,⟨(R u91 Z558 91),Z1653,(R u120 Z2889 120),(R u91 Z558 91)⟩,⟨Z946,(R u101 Z1996 101),(R Z3205 u122 122),Z946⟩,⟨(R Z1205 u56 56),(R u78 Z2370 78),Z3505,(R Z1205 u56 56)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1524 u14 14),(R u36 Z2650 36),Z4124⟩,⟨(R u78 Z720 78),(R u36 Z1774 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z720 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2057 120),Z3263,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1235,(R u79 Z2412 79),Z3610,Z1235⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1546 78),Z2688,(R Z349 u69 69)⟩,⟨Z797,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3036 121),Z797⟩,⟨(R u21 Z1081 21),Z2201,(R u120 Z3308 120),(R u21 Z1081 21)⟩,⟨Z1325,Z2439,Z3742,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1424 91),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨(R u78 Z491 78),(R u91 (R u79 Z1598 79) 91),(R (R Z2829 u53 53) u56 56),(R u78 Z491 78)⟩,⟨Z922,(R u37 Z1959 37),(R u121 Z3137 121),Z922⟩,⟨(R u85 Z1167 85),(R u101 Z2317 101),Z3427,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),(R (R Z2618 u59 59) u179 179),Z4070⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1657,(R u120 Z2906 120),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),Z2011,(R Z3210 u122 122),(R u91 Z967 91)⟩,⟨Z1216,Z2383,Z3521,Z1216⟩⟩,⟨⟨Z173,(R u78 Z1532 78),(R u36 Z2657 36),Z4140⟩,⟨(R u79 Z757 79),Z1808,(R u121 Z2938 121),(R u79 Z757 79)⟩,⟨Z1039,(R (R Z2086 u33 33) u42 42),Z3294,Z1039⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2416,Z3639,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z401,Z1562,Z2770,Z401⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 (R u91 Z3040 91) 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1104 85),Z2219,Z3319,(R u85 Z1104 85)⟩,⟨(R Z1338 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1373 91),Z2484,Z3811⟩,⟨(R u1 Z415 1),(R u91 Z1584 91),(R u120 Z2791 120),(R u1 Z415 1)⟩,⟨Z823,(R u37 Z1910 37),(R Z3100 u122 122),Z823⟩,⟨(R u85 Z1111 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3326,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1433,(R Z2589 u122 122),Z4019⟩,⟨(R (R Z538 u15 15) u27 27),Z1620,(R u120 Z2840 120),(R (R Z538 u15 15) u27 27)⟩,⟨Z928,(R u37 Z1971 37),(R Z3155 u117 117),Z928⟩,⟨Z1182,Z2343,Z3488,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1501,Z2641,(R (R Z4114 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1737 u33 33) u42 42),(R u120 Z2911 120),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u91 Z982 91),(R Z2035 u56 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u91 Z982 91)⟩,⟨Z1222,Z2394,Z3546,Z1222⟩⟩,⟨⟨(R u78 Z287 78),Z1539,(R u120 Z2674 120),(R u78 Z287 78)⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2943 121),(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),Z2181,Z3300,(R u85 Z1060 85)⟩,⟨Z1288,(R u79 Z2424 79),Z3666,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1389 91),(R u57 Z2490 57),Z3820⟩,⟨(R u65 Z447 65),Z1588,(R u120 Z2795 120),(R u65 Z447 65)⟩,⟨Z897,(R u101 Z1932 101),Z3105,Z897⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),Z3412,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z2594,Z4031⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2858 u117 117),(R u91 (R u79 Z555 79) 91)⟩,⟨Z936,(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z936⟩,⟨Z1194,(R u78 Z2359 78),Z3498,Z1194⟩⟩,⟨⟨(R u36 Z151 36),Z1513,Z2646,(R (R Z4121 u42 42) u106 106)⟩,⟨(R u78 Z705 78),(R u36 Z1770 36),(R u57 Z2926 57),(R u78 Z705 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2051 120),Z3260,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R Z2408 u15 15),Z3557,(R u120 Z1226 120)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1543 78),Z2682,(R u79 Z335 79)⟩,⟨(R u12 Z794 12),(R u37 Z1873 37),(R u121 Z3027 121),(R u12 Z794 12)⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3305 120),(R u21 Z1077 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3694,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1393 91),Z2548,Z3825⟩,⟨(R u12 Z462 12),(R u79 Z1595 79),Z2806,(R u12 Z462 12)⟩,⟨Z903,(R u101 Z1937 101),(R u57 Z3117 57),Z903⟩,⟨(R u85 Z1156 85),(R u101 Z2307 101),Z3418,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),Z2613,Z4041⟩,⟨(R u12 Z566 12),Z1654,(R u120 Z2894 120),(R u12 Z566 12)⟩,⟨Z955,(R u101 Z1997 101),(R Z3206 u122 122),Z955⟩,⟨(R Z1206 u56 56),(R u78 Z2371 78),Z3506,(R Z1206 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1527,Z2651,Z4133⟩,⟨(R u78 Z721 78),(R u36 Z1775 36),(R u121 Z2935 121),(R u78 Z721 78)⟩,⟨Z1029,(R Z2059 u100 100),Z3291,Z1029⟩,⟨(R u57 Z1242 57),Z2413,Z3613,(R u57 Z1242 57)⟩⟩,⟨⟨Z373,Z1548,(R u120 Z2691 120),Z373⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1889 101),(R u121 Z3037 121),(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),Z2205,(R u120 Z3310 120),(R u21 Z1083 21)⟩,⟨Z1328,Z2444,Z3743,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1425 91),(R (R Z2563 u58 58) u178 178),Z3903⟩,⟨(R u78 Z502 78),(R u79 Z1599 79),(R (R Z2830 u53 53) u56 56),(R u78 Z502 78)⟩,⟨Z923,(R u37 Z1960 37),(R u121 Z3138 121),Z923⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),Z3428,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1490 85),(R (R Z2619 u59 59) u179 179),Z4071⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1658,(R u120 Z2907 120),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R u36 Z2016 36),Z3211,(R u91 Z970 91)⟩,⟨(R u120 Z1217 120),Z2385,Z3522,(R u120 Z1217 120)⟩⟩,⟨⟨Z179,Z1533,(R u36 Z2661 36),Z4152⟩,⟨(R u79 Z761 79),Z1811,(R u121 Z2939 121),(R u79 Z761 79)⟩,⟨Z1040,(R u121 Z2102 121),(R u120 Z3295 120),Z1040⟩,⟨(R u121 Z1268 121),(R u79 Z2417 79),Z3641,(R u121 Z1268 121)⟩⟩,⟨⟨Z403,(R (R Z1574 u15 15) u27 27),Z2771,Z403⟩,⟨(R u79 Z812 79),Z1905,(R u121 (R u91 Z3041 91) 121),(R u79 Z812 79)⟩,⟨(R u85 Z1106 85),Z2221,Z3321,(R u85 Z1106 85)⟩,⟨(R Z1339 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1375 91),Z2485,Z3816⟩,⟨(R u1 Z421 1),(R u91 (R u79 Z1585 79) 91),(R u120 Z2792 120),(R u1 Z421 1)⟩,⟨Z883,(R u37 Z1911 37),(R Z3101 u122 122),Z883⟩,⟨Z1129,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3327,Z1129⟩⟩,⟨⟨(R u65 Z70 65),(R Z1446 u76 76),(R Z2591 u122 122),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2841 120),(R u91 (R u79 Z550 79) 91)⟩,⟨Z929,(R u37 Z1972 37),Z3158,Z929⟩,⟨Z1187,(R (R Z2351 u14 14) u42 42),Z3489,Z1187⟩⟩,⟨⟨Z141,Z1504,Z2642,(R (R Z4115 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1757,(R u57 Z2923 57),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z985 u81 81),(R u120 Z2045 120),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z985 u81 81)⟩,⟨(R u120 Z1223 120),Z2399,Z3547,(R u120 Z1223 120)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1540 78),Z2675,(R u78 Z288 78)⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2944 121),(R u79 Z774 79)⟩,⟨(R u85 Z1062 85),Z2188,(R u120 Z3301 120),(R u85 Z1062 85)⟩,⟨Z1296,Z2425,Z3668,Z1296⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1390 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3821⟩,⟨(R u65 Z450 65),(R u79 Z1589 79),Z2797,(R u65 Z450 65)⟩,⟨Z898,(R u101 Z1933 101),(R u57 Z3106 57),Z898⟩,⟨(R u21 Z1140 21),(R u37 Z2287 37),Z3413,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1458 21),Z2606,Z4033⟩,⟨(R u79 Z556 79),Z1635,(R u120 Z2887 120),(R u79 Z556 79)⟩,⟨Z942,(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z942⟩,⟨Z1196,(R u78 Z2365 78),Z3500,Z1196⟩⟩,⟨⟨(R u12 Z155 12),Z1515,Z2647,(R (R Z4122 u42 42) u106 106)⟩,⟨(R u78 Z718 78),(R u36 Z1771 36),(R u57 Z2927 57),(R u78 Z718 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2052,Z3261,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2409,Z3602,(R u120 Z1227 120)⟩⟩,⟨⟨(R u79 Z343 79),Z1544,(R u120 Z2684 120),(R u79 Z343 79)⟩,⟨(R u12 Z795 12),(R u37 Z1875 37),(R u121 Z3028 121),(R u12 Z795 12)⟩,⟨(R u21 Z1078 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3306,(R u21 Z1078 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3697,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1421 91),Z2551,Z3854⟩,⟨(R u12 Z473 12),(R u91 (R u79 Z1596 79) 91),Z2823,(R u12 Z473 12)⟩,⟨(R Z906 u17 17),(R u101 Z1938 101),(R u57 Z3118 57),(R Z906 u17 17)⟩,⟨(R u85 Z1157 85),(R u101 Z2313 101),Z3422,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1482 85),(R (R Z2615 u59 59) u179 179),Z4049⟩,⟨(R u12 Z567 12),Z1655,(R u120 Z2895 120),(R u12 Z567 12)⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1998 101),(R Z3207 u122 122),(R (R Z957 u17 17) u27 27)⟩,⟨Z1213,(R u78 Z2375 78),Z3517,Z1213⟩⟩,⟨⟨(R u36 Z160 36),(R u78 Z1529 78),(R u36 Z2655 36),Z4134⟩,⟨(R u78 Z723 78),Z1782,(R u121 Z2936 121),(R u78 Z723 78)⟩,⟨Z1037,(R u57 Z2076 57),(R u120 Z3292 120),Z1037⟩,⟨(R u57 Z1245 57),Z2414,Z3632,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z375 u136 136),Z1553,(R Z2697 u100 100),(R Z375 u136 136)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1085 21),Z2217,Z3317,(R u21 Z1085 21)⟩,⟨(R Z1336 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1427 91),(R (R Z2565 u58 58) u178 178),(R (R Z3907 u42 42) u106 106)⟩,⟨Z512,Z1606,(R u120 Z2837 120),Z512⟩,⟨Z924,(R u37 Z1961 37),(R u121 Z3143 121),Z924⟩,⟨(R u85 Z1170 85),Z2325,Z3430,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1493 85),Z2630,Z4072⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,(R u120 Z2908 120),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),Z2020,Z3226,(R u91 Z971 91)⟩,⟨(R u120 Z1218 120),Z2387,Z3524,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u78 Z1536 78),Z2662,Z4153⟩,⟨(R u79 Z764 79),(R (R Z1813 u97 97) u100 100),(R u121 Z2940 121),(R u79 Z764 79)⟩,⟨Z1041,(R u121 Z2106 121),Z3296,Z1041⟩,⟨(R u121 Z1271 121),(R u79 Z2418 79),Z3661,(R u121 Z1271 121)⟩⟩,⟨⟨Z404,(R u91 Z1580 91),(R (R Z2776 u53 53) u56 56),Z404⟩,⟨(R u79 Z813 79),(R u37 Z1906 37),Z3052,(R u79 Z813 79)⟩,⟨(R u85 Z1107 85),Z2222,Z3322,(R u85 Z1107 85)⟩,⟨(R Z1340 u122 122),Z2462,Z3756,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1385 91),Z2486,Z3817⟩,⟨(R u65 Z434 65),(R u91 Z1586 91),(R u120 Z2793 120),(R u65 Z434 65)⟩,⟨Z894,(R u37 Z1913 37),(R Z3102 u122 122),Z894⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3328,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1447,(R Z2592 u122 122),Z4024⟩,⟨(R u79 Z551 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2850,(R u79 Z551 79)⟩,⟨(R Z930 u81 81),(R u37 Z1974 37),Z3166,(R Z930 u81 81)⟩,⟨Z1188,(R (R Z2354 u14 14) u42 42),Z3491,Z1188⟩⟩,⟨⟨(R u12 Z149 12),Z1507,Z2644,(R (R Z4116 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u57 Z2924 57),(R u79 (R u78 Z648 78) 79)⟩,⟨Z989,Z2046,Z3258,Z989⟩,⟨(R u120 Z1224 120),(R Z2404 u15 15),Z3550,(R u120 Z1224 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1541,(R u120 Z2678 120),(R u79 Z331 79)⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R u121 Z2945 121) u122 122),(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3303,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1305,(R u79 Z2426 79),Z3670,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1391 91),(R u121 Z2516 121),Z3823⟩,⟨Z455,(R u91 (R u79 Z1591 79) 91),Z2798,Z455⟩,⟨Z899,(R u101 Z1934 101),(R u57 Z3111 57),Z899⟩,⟨(R u21 Z1142 21),(R u37 Z2290 37),Z3415,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),Z2607,Z4035⟩,⟨(R u91 (R u79 Z557 79) 91),Z1640,(R u120 Z2888 120),(R u91 (R u79 Z557 79) 91)⟩,⟨Z943,(R u101 Z1995 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z943⟩,⟨Z1199,Z2369,Z3501,Z1199⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1518,Z2649,(R (R Z4123 u42 42) u106 106)⟩,⟨(R u78 Z719 78),(R u36 Z1773 36),(R u57 Z2928 57),(R u78 Z719 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2053 120),Z3262,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2411,Z3608,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1545 78),(R u120 Z2686 120),(R u79 Z346 79)⟩,⟨(R u12 Z796 12),(R u37 Z1879 37),(R u121 (R u91 Z3029 91) 121),(R u12 Z796 12)⟩,⟨(R u21 Z1080 21),Z2198,(R u120 Z3307 120),(R u21 Z1080 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z3703,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1422 91),Z2560,Z3866⟩,⟨(R (R Z484 u14 14) u42 42),(R u91 Z1597 91),Z2824,(R (R Z484 u14 14) u42 42)⟩,⟨Z920,(R u101 Z1941 101),(R u121 Z3132 121),Z920⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3425,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),(R (R Z2616 u59 59) u179 179),(R (R Z4068 u42 42) u106 106)⟩,⟨(R u12 Z576 12),Z1656,(R u120 Z2903 120),(R u12 Z576 12)⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1999 101),(R Z3209 u122 122),(R (R Z962 u17 17) u27 27)⟩,⟨(R u120 Z1215 120),Z2382,Z3519,(R u120 Z1215 120)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1530,Z2656,Z4138⟩,⟨(R u79 Z751 79),Z1785,(R u121 Z2937 121),(R u79 Z751 79)⟩,⟨Z1038,(R u57 Z2080 57),Z3293,Z1038⟩,⟨(R (R Z1256 u17 17) u27 27),(R u79 Z2415 79),Z3635,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z400,Z1557,Z2753,Z400⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1895 101),(R u121 Z3039 121),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1103 85),Z2218,Z3318,(R u85 Z1103 85)⟩,⟨(R Z1337 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1429 91),(R (R Z2567 u58 58) u178 178),Z3909⟩,⟨(R u12 Z516 12),Z1609,(R u120 Z2838 120),(R u12 Z516 12)⟩,⟨Z926,(R u37 Z1969 37),(R u121 Z3144 121),Z926⟩,⟨(R u85 Z1171 85),Z2329,Z3443,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1496,Z2636,Z4077⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1724 36),(R u120 Z2909 120),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z979 91),(R u36 Z2022 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 Z979 91)⟩,⟨Z1219,Z2388,Z3525,Z1219⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1537,(R u36 Z2663 36),Z4167⟩,⟨(R u79 Z771 79),(R (R Z1814 u97 97) u100 100),(R u121 Z2941 121),(R u79 Z771 79)⟩,⟨(R u21 Z1046 21),(R (R Z2112 u97 97) u106 106),(R u120 Z3298 120),(R u21 Z1046 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2420,Z3663,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z405,(R u79 Z1582 79),(R (R Z2777 u53 53) u56 56),Z405⟩,⟨(R u78 Z817 78),(R u37 Z1907 37),Z3097,(R u78 Z817 78)⟩,⟨(R u85 Z1108 85),Z2255,Z3323,(R u85 Z1108 85)⟩,⟨(R u91 Z1369 91),Z2474,Z3765,(R u91 Z1369 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
