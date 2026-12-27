import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (lf 57349) (lf 846777897163571364) (lf 14967038159) (lf 3490133)) (node (lf 7674638256168252850316) (lf 15369543813) (lf 66527500738601) (lf 3506557)) (node (lf 999903581216882830) (lf 14966989007) (lf 25233924200) (lf 999903581216882830)) (node (lf 3288703013) (lf 15101272277) (lf 3424537) (lf 3288703013))) (node (node (lf 11074117765) (lf 8254890043) (lf 1859683) (lf 3440993)) (node (lf 1946329093) (lf 127007486173319) (lf 7315693613) (lf 1277980)) (node (lf 99517413531813) (lf 14027448465) (lf 16980598971) (lf 99517413531813)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3424553) (lf 4228259887))) (node (node (lf 1122313) (lf 68723570810925) (lf 128108474179749) (lf 3506535)) (node (lf 954848892909928580) (lf 647245) (lf 16040706222) (lf 1736788)) (node (lf 56627600613383) (lf 14698602707) (lf 1139548160517701820) (lf 56627600613383)) (node (lf 401455) (lf 105180088500219139439820828) (lf 3408183) (lf 401455))) (node (node (lf 112709673787525) (lf 175926021685296) (lf 135805726941383) (lf 3506547)) (node (lf 1286173) (lf 14832771277) (lf 2056439) (lf 138553901154406)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3449251) (lf 10920940892388331929608)) (node (lf 417811) (lf 121510330736797) (lf 3211591) (lf 417811)))) (node (node (node (lf 1204359) (lf 846777897163456660) (lf 193520556818524) (lf 3473751)) (node (lf 10109185075051814354963) (lf 1630279) (lf 128108608659625) (lf 117657408552976)) (node (lf 123705863938193) (lf 16040845519) (lf 136905775325369) (lf 123705863938193)) (node (lf 7315234853) (lf 1794139) (lf 3293467) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 15436906723) (lf 3539297)) (node (lf 5704425477) (lf 15637995717) (lf 68726792429613) (lf 138549740404776)) (node (lf 125905424130181) (lf 123709085556881) (lf 1711436586065690716) (lf 125905424130181)) (node (lf 4228243471) (lf 53332555816989) (lf 3162411) (lf 4228243471))) (node (node (lf 2751537157) (lf 139100906021021) (lf 1044961022799544484) (lf 3260783)) (node (lf 18790645768) (lf 1695949) (lf 1657385143260479568) (lf 136353804124246)) (node (lf 96218610196615) (lf 1744981) (lf 17249042656) (lf 96218610196615)) (node (lf 3288670225) (lf 139103322218715) (lf 3350935) (lf 3288670225))) (node (node (lf 9731956871) (lf 21475328048) (lf 9076843046387410583718) (lf 3424633)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 2056419) (lf 8117414157133615939732)) (node (lf 101716168319113) (lf 188022797295686) (lf 3178761) (lf 101716168319113)) (node (lf 33538661834773) (lf 9298167940976811278492) (lf 3162443) (lf 33538661834773)))) (node (node (node (lf 2483101701) (lf 20804157478) (lf 141302345490641) (lf 3277149)) (node (lf 14161191059) (lf 1468229558850871302) (lf 16712016101) (lf 1179664)) (node (lf 55528357437477) (lf 6510223439) (lf 1153058410315186360) (lf 55528357437477)) (node (lf 15906250925) (lf 6376087635) (lf 3227941) (lf 15906250925))) (node (node (lf 4765048839) (lf 68723570860085) (lf 57731139018789) (lf 3424613)) (node (lf 99516339626131) (lf 14027366537) (lf 130307430383788) (lf 138550545711156)) (node (lf 1026915284316102788) (lf 5839167571) (lf 141304224768237) (lf 1026915284316102788)) (node (lf 12819226791) (lf 68725987057749) (lf 3326251) (lf 12819226791))) (node (node (lf 9731907719) (lf 139100905906333) (lf 57731273252903) (lf 3375473)) (node (lf 18790645768) (lf 1679437) (lf 1657384043480219696) (lf 126458870415456)) (node (lf 95668787273862) (lf 12544200348022960848916) (lf 3195139) (lf 95668787273862)) (node (lf 97318524493969) (lf 139103053766813) (lf 3473729) (lf 97318524493969))) (node (node (lf 13892706439) (lf 55531042021381) (lf 7047274597) (lf 3539321)) (node (lf 10805797015) (lf 1695823) (lf 1859763) (lf 10805797015)) (node (lf 8560118009301034123400) (lf 9076770979996205891734) (lf 3293453) (lf 8560118009301034123400)) (node (lf 1387137825643986964) (lf 1576312652513886286) (lf 3293515) (lf 1387137825643986964)))) (node (node (node (lf 4630814725) (lf 12416614568) (lf 8302034753247350751392) (lf 3318163)) (node (lf 1220629) (lf 15503909063) (lf 1117020816129425576) (lf 125354795368476)) (node (lf 55528894275589) (lf 5436448785) (lf 2056315) (lf 55528894275589)) (node (lf 15906349229) (lf 14967070931) (lf 3227943) (lf 15906349229))) (node (node (lf 11208417415) (lf 8389107765) (lf 13134568224772871192612) (lf 3359079)) (node (lf 117108525670533) (lf 1044949476048404616) (lf 7449927727) (lf 125358553464916)) (node (lf 3154452519) (lf 5839151123) (lf 141304224522429) (lf 3154452519)) (node (lf 16040452239) (lf 68725987057693) (lf 3473717) (lf 16040452239))) (node (node (lf 11342585993) (lf 516155) (lf 13208364209916567371814) (lf 3482023)) (node (lf 14698127515) (lf 6241755205) (lf 811091) (lf 126459138850916)) (node (lf 26940786647049) (lf 990910679573217428) (lf 3293443) (lf 26940786647049)) (node (lf 434227) (lf 139103322218701) (lf 3178821) (lf 434227))) (node (node (lf 10035389090457605750796) (lf 15369609413) (lf 7047274537) (lf 3391869)) (node (lf 999887088542466190) (lf 6375989319) (lf 16712130775) (lf 999887088542466190)) (node (lf 163831125229612) (lf 136903762043093) (lf 3490067) (lf 163831125229612)) (node (lf 103916265447589) (lf 123710025162959) (lf 3375445) (lf 103916265447589))))) (node (node (node (node (lf 155653) (lf 846777897163571348) (lf 1008928926708973774) (lf 3539285)) (node (lf 7674638256168252850312) (lf 125908377247941) (lf 8121032745) (lf 3539325)) (node (lf 10805813393) (lf 16040730831) (lf 3080313) (lf 10805813393)) (node (lf 4094042157) (lf 136904298930389) (lf 3473689) (lf 4094042157))) (node (node (lf 11074183301) (lf 4228341787) (lf 6913040483) (lf 3473761)) (node (lf 3557007381) (lf 127008023044231) (lf 8389501005) (lf 98967321215016)) (node (lf 125905692598437) (lf 123709085573265) (lf 16846119099) (lf 125905692598437)) (node (lf 7449485359) (lf 1810525) (lf 3457321) (lf 7449485359))) (node (node (lf 1140924423) (lf 68723570810909) (lf 130307497435301) (lf 3539303)) (node (lf 14429642899) (lf 745549) (lf 7449976881) (lf 123159664394326)) (node (lf 6912598055) (lf 14430134419) (lf 1153060608667254972) (lf 6912598055)) (node (lf 3288703017) (lf 105181121531399715726917660) (lf 3473719) (lf 3288703017))) (node (node (lf 95118293082253) (lf 21475344444) (lf 9076870068535266394310) (lf 3252619)) (node (lf 51131384569877) (lf 15906513101) (lf 2023651) (lf 1884262)) (node (lf 10920940892388331913224) (lf 1540282755446358086) (lf 3514795) (lf 10920940892388331913224)) (node (lf 12550840499) (lf 139103053717661) (lf 3227975) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 4228276263) (lf 193520556818512) (lf 3490135)) (node (lf 10134659219) (lf 56630687948871) (lf 16712016103) (lf 123154966773776)) (node (lf 123156108116112) (lf 16040714383) (lf 141303956185273) (lf 123156108116112)) (node (lf 7315365933) (lf 6376104027) (lf 3326235) (lf 7315365933))) (node (node (lf 1105927) (lf 4094124085) (lf 1876069) (lf 3342691)) (node (lf 5704687637) (lf 13356277897) (lf 13429788191944442740780) (lf 1376296)) (node (lf 125906229502117) (lf 15101206673) (lf 1711436586065690684) (lf 125906229502117)) (node (lf 7449600047) (lf 68725718605909) (lf 3195179) (lf 7449600047))) (node (node (lf 2751602697) (lf 103915996946589) (lf 1062975421309026468) (lf 3285391)) (node (lf 2293780) (lf 1794253) (lf 1657385143260479536) (lf 138552827412566)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 17249009888) (lf 127005338443943)) (node (lf 401449) (lf 123709890977949) (lf 3375425) (lf 401449))) (node (node (lf 113809185431687) (lf 1613893) (lf 9076870068535266164902) (lf 3449251)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 2056403) (lf 8117414157133615939724)) (node (lf 128105521160357) (lf 9076798002144061571270) (lf 3211529) (lf 128105521160357)) (node (lf 29140480991253) (lf 1826911) (lf 3195211) (lf 29140480991253)))) (node (node (node (lf 4630585349) (lf 20804255782) (lf 141302345490593) (lf 3211615)) (node (lf 10403111059) (lf 14430101703) (lf 136904835899561) (lf 92369446043676)) (node (lf 55528894308389) (lf 5436465169) (lf 1153058410315055288) (lf 55528894308389)) (node (lf 12684992677) (lf 8255168603) (lf 3309861) (lf 12684992677))) (node (node (lf 10134560903) (lf 68723570860061) (lf 13134568226422340206660) (lf 3457381)) (node (lf 117108525670547) (lf 14564237449) (lf 138554371571884) (lf 1474612)) (node (lf 1026919682362613892) (lf 6107603027) (lf 141304224768221) (lf 1026919682362613892)) (node (lf 11745419407) (lf 53332555767837) (lf 3375413) (lf 11745419407))) (node (node (lf 11342520455) (lf 851282596235411612) (lf 56631493189671) (lf 3408241)) (node (lf 50029725442067) (lf 5436448837) (lf 1007715) (lf 136354475212896)) (node (lf 126455515504774) (lf 1531274456545656852) (lf 3227907) (lf 126455515504774)) (node (lf 97318390276241) (lf 123709890928845) (lf 3506497) (lf 97318390276241))) (node (node (lf 927837190414786694) (lf 1459212463857246212) (lf 66527500755045) (lf 3187075)) (node (lf 14966595735) (lf 5436465223) (lf 1728691) (lf 14966595735)) (node (lf 8560118009301034107016) (lf 9076798002144061472918) (lf 3293455) (lf 8560118009301034107016)) (node (lf 1387141674136010772) (lf 1576312102422495310) (lf 3342667) (lf 1387141674136010772)))) (node (node (node (lf 10000343173) (lf 16644513972) (lf 9445746397716005191840) (lf 3342687)) (node (lf 1946329107) (lf 14430036103) (lf 1941613) (lf 126454307012636)) (node (lf 10773132750418941878276) (lf 6510223377) (lf 8389615707) (lf 10773132750418941878276)) (node (lf 15906218125) (lf 16846151899) (lf 3309863) (lf 15906218125))) (node (node (lf 13355901063) (lf 4094009373) (lf 13134568226422339960868) (lf 3408231)) (node (lf 117110136348821) (lf 1044953874094915720) (lf 1648378493358686254) (lf 126458065109076)) (node (lf 56628003282983) (lf 14430150867) (lf 1153060609606910172) (lf 56628003282983)) (node (lf 1450033) (lf 68725718556749) (lf 3506485) (lf 1450033))) (node (node (lf 756683911430455428) (lf 516143) (lf 13208337187768711561254) (lf 3539313)) (node (lf 120407060603027) (lf 5167947789) (lf 811059) (lf 136354743648356)) (node (lf 10920688686960707141640) (lf 972894631594852500) (lf 3326211) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 123709890863261) (lf 3227973) (lf 3959857203))) (node (node (lf 10035389090457605734408) (lf 13758931077) (lf 66527500754985) (lf 3416479)) (node (lf 999903581619568790) (lf 7449731143) (lf 16577781975) (lf 999903581619568790)) (node (lf 1433773) (lf 15101272279) (lf 3277077) (lf 1433773)) (node (lf 103916265447573) (lf 15101321431) (lf 3391829) (lf 103916265447573))))) (node (node (node (node (lf 141838207991812) (lf 828761849185206420) (lf 1843297) (lf 3359063)) (node (lf 7674638256168252833928) (lf 125908377182341) (lf 136904835916005) (lf 3383707)) (node (lf 15100813469) (lf 14966972615) (lf 25233924200) (lf 15100813469)) (node (lf 7315267629) (lf 16711885013) (lf 3490073) (lf 7315267629))) (node (node (lf 13221666949) (lf 8254906427) (lf 194620404039779) (lf 3490145)) (node (lf 5704491029) (lf 1035945575865442438) (lf 8389500973) (lf 123156577386536)) (node (lf 99517145063557) (lf 15101206733) (lf 138555311210682) (lf 99517145063557)) (node (lf 4228243495) (lf 53332555817045) (lf 3506473) (lf 4228243495))) (node (node (lf 2751537159) (lf 103916399665309) (lf 1062977070778040516) (lf 3309933)) (node (lf 14429642887) (lf 745551) (lf 7449747505) (lf 125358687682646)) (node (lf 6912532487) (lf 14698569875) (lf 141304224751841) (lf 6912532487)) (node (lf 3288702993) (lf 105181121517887267174711324) (lf 3506487) (lf 3288702993))) (node (node (lf 112710479126669) (lf 175926021685296) (lf 9076870068535266394278) (lf 3375481)) (node (lf 10478164980977407000588) (lf 14832738501) (lf 2023635) (lf 2031736)) (node (lf 101716168335497) (lf 188022797295698) (lf 3547567) (lf 101716168335497)) (node (lf 12148170899) (lf 139103053652125) (lf 3293511) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 170428463464486) (lf 193520556802128) (lf 3539287)) (node (lf 10403094675) (lf 56630687883271) (lf 136904835915945) (lf 125353990062096)) (node (lf 1351717) (lf 8781650092566125265038) (lf 141303956054201) (lf 1351717)) (node (lf 11879686309) (lf 6241869907) (lf 3522845) (lf 11879686309))) (node (node (lf 2617319431) (lf 4094124061) (lf 59930162520133) (lf 3375461)) (node (lf 46732801187861) (lf 15638077639) (lf 139104127590605) (lf 123157382692916)) (node (lf 125906229436549) (lf 1008921229322190992) (lf 1711436586065559612) (lf 125906229436549)) (node (lf 11879702695) (lf 51133398294557) (lf 3244331) (lf 11879702695))) (node (node (lf 9740061023700435124228) (lf 139100905971885) (lf 1062977070777794724) (lf 3309935)) (node (lf 18790645768) (lf 1794255) (lf 1657385143260282928) (lf 1753174)) (node (lf 127004935774343) (lf 1531274456545771540) (lf 3162371) (lf 127004935774343)) (node (lf 3288670225) (lf 139103053766869) (lf 3408193) (lf 3288670225))) (node (node (lf 13892722831) (lf 55531042086981) (lf 9076870067985174806694) (lf 3473785)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 2056371) (lf 8117414155484147122316)) (node (lf 8560081976655523119240) (lf 8191327264458147414166) (lf 3227913) (lf 8560081976655523119240)) (node (lf 1387141674136125476) (lf 53332690034775) (lf 3244363) (lf 1387141674136125476)))) (node (node (node (lf 2483200005) (lf 170428463464486) (lf 141302345474257) (lf 3277151)) (node (lf 14161240211) (lf 15503843527) (lf 15638241449) (lf 117658213859356)) (node (lf 55528088969221) (lf 6510223437) (lf 1121531562716496056) (lf 55528088969221)) (node (lf 11611185293) (lf 14967087323) (lf 3326245) (lf 11611185293))) (node (node (lf 11208302727) (lf 4094074925) (lf 13134568226422340206628) (lf 3506533)) (node (lf 117110136283283) (lf 1044953874766020804) (lf 1957999) (lf 117661971955796)) (node (lf 1026919682631049348) (lf 5704933395) (lf 141304224768189) (lf 1026919682631049348)) (node (lf 16040452263) (lf 68725987057741) (lf 3391797) (lf 16040452263))) (node (node (lf 9731907717) (lf 1135011022429847708) (lf 61029808136231) (lf 3441009)) (node (lf 1270064576834273307) (lf 6241787981) (lf 1007699) (lf 138553498501216)) (node (lf 1384489) (lf 121510330671253) (lf 3252619) (lf 1384489)) (node (lf 97318457409680) (lf 139103322218709) (lf 3522881) (lf 97318457409680))) (node (node (lf 1187857) (lf 1459221259950268420) (lf 57731273498665) (lf 3219847)) (node (lf 14966513807) (lf 6376005711) (lf 1126035161941164210) (lf 14966513807)) (node (lf 385069) (lf 9076798001593970114710) (lf 3522833) (lf 385069)) (node (lf 101716973740197) (lf 123710025195735) (lf 3244369) (lf 101716973740197)))) (node (node (node (lf 11074084997) (lf 16644513960) (lf 9445746397715736690848) (lf 3375457)) (node (lf 3556941843) (lf 15503777927) (lf 8389501029) (lf 136349911810076)) (node (lf 10773348923201055662084) (lf 12396644407632502292496) (lf 8389615675) (lf 10773348923201055662084)) (node (lf 1433647) (lf 14967070875) (lf 3375401) (lf 1433647))) (node (node (lf 13356032135) (lf 8389107757) (lf 125909316706469) (lf 3424615)) (node (lf 117110136283269) (lf 1044953874766020744) (lf 131407143362735) (lf 136353669906516)) (node (lf 2751782919) (lf 14698586323) (lf 1153060609606910140) (lf 2751782919)) (node (lf 3288719401) (lf 51132995575837) (lf 3522869) (lf 3288719401))) (node (node (lf 9887797121270329483268) (lf 12819316910) (lf 128108608413863) (lf 3359091)) (node (lf 14698111123) (lf 7315628109) (lf 679987) (lf 138553766936676)) (node (lf 10920940892388331929636) (lf 990909030104334484) (lf 3350935) (lf 10920940892388331929636)) (node (lf 3557187603) (lf 139103322218653) (lf 3293509) (lf 3557187603))) (node (node (lf 6493974569610265067656) (lf 15369674949) (lf 8121032805) (lf 3441021)) (node (lf 999903581619568782) (lf 7449862223) (lf 2039929) (lf 999903581619568782)) (node (lf 1532079) (lf 136904298930391) (lf 3375385) (lf 1532079)) (node (lf 101716973625493) (lf 15101321423) (lf 3424597) (lf 101716973625493))))) (node (node (node (node (lf 1204357) (lf 846776247694688404) (lf 53332690051153) (lf 3408215)) (node (lf 3422724115) (lf 1026937276964839556) (lf 15638257893) (lf 116557896908816)) (node (lf 15100813457) (lf 16040714439) (lf 25233924200) (lf 15100813457)) (node (lf 4094009381) (lf 16711950553) (lf 3522841) (lf 4094009381))) (node (node (lf 13221798021) (lf 12819325083) (lf 15504023779) (lf 3514795)) (node (lf 3556941829) (lf 14027382981) (lf 68726792429645) (lf 125355600674856)) (node (lf 125906229469349) (lf 14027432081) (lf 2072701) (lf 125906229469349)) (node (lf 7449468967) (lf 68725987057755) (lf 3522857) (lf 7449468967))) (node (node (lf 1140924421) (lf 139100906021045) (lf 1062977070778040484) (lf 3211631)) (node (lf 117657878806662) (lf 181425459019852) (lf 7315529777) (lf 126458199326806)) (node (lf 10847144907794660253702) (lf 981902380739747986) (lf 17249042680) (lf 10847144907794660253702)) (node (lf 401453) (lf 123709890978005) (lf 3522871) (lf 401453))) (node (node (lf 1216014783430647814) (lf 21475344432) (lf 8781695141208057757862) (lf 3408249)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 2023603) (lf 2064508)) (node (lf 101716705222821) (lf 188022327492678) (lf 3383707) (lf 101716705222821)) (node (lf 1482805) (lf 8265136760400524181660) (lf 3342663) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 20804255794) (lf 141302345490653) (lf 3178845)) (node (lf 12013707411) (lf 1468220762757849094) (lf 15638257833) (lf 138548129792016)) (node (lf 29140078370853) (lf 1712209) (lf 1153058410315186392) (lf 29140078370853)) (node (lf 12685025453) (lf 8255152219) (lf 3178789) (lf 12685025453))) (node (node (lf 4764803079) (lf 8389107771) (lf 59930430971973) (lf 3391845)) (node (lf 83418980840616371454885892) (lf 14027382921) (lf 139104127590573) (lf 126455917625396)) (node (lf 810742502202318980) (lf 1728595) (lf 1711436585126035516) (lf 810742502202318980)) (node (lf 16040468655) (lf 53332555767885) (lf 3309867) (lf 16040468655))) (node (node (lf 92918464454791) (lf 139100905971869) (lf 1892455) (lf 3342703)) (node (lf 2293768) (lf 14631420108) (lf 1657385142991847472) (lf 125359358771296)) (node (lf 127005338427527) (lf 1531270608053633044) (lf 3187075) (lf 127005338427527)) (node (lf 401425) (lf 121510733455517) (lf 3440961) (lf 401425))) (node (node (lf 11745222791) (lf 46734412128261) (lf 1908841) (lf 3506553)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 1859795) (lf 8117414157133615890572)) (node (lf 8560118005452542083208) (lf 9076798002144061571222) (lf 3326217) (lf 8560118005452542083208)) (node (lf 1387141674136125460) (lf 53332690001999) (lf 3260747) (lf 1387141674136125460)))) (node (node (node (lf 4630683653) (lf 136901614280873) (lf 9445746397716005191888) (lf 3293535)) (node (lf 7748434236364146507923) (lf 13893165191) (lf 16712016041) (lf 123155772080156)) (node (lf 55528894341157) (lf 53331750395921) (lf 1153058409375531192) (lf 55528894341157)) (node (lf 15906218149) (lf 16846135515) (lf 3211559) (lf 15906218149))) (node (node (lf 13355786375) (lf 4094074909) (lf 13134550210374361710628) (lf 3539301)) (node (lf 99516339626117) (lf 972891882010476680) (lf 7449927759) (lf 123159530176596)) (node (lf 1368103) (lf 6107619411) (lf 141304224653533) (lf 1368103)) (node (lf 16040583343) (lf 53332555702301) (lf 3424565) (lf 16040583343))) (node (node (lf 11342520453) (lf 1564735) (lf 13208364209916567371846) (lf 3457393)) (node (lf 10537361555) (lf 7315529805) (lf 1007667) (lf 1835104)) (node (lf 26940786663433) (lf 990910679573217476) (lf 3260675) (lf 26940786663433)) (node (lf 1466419) (lf 123709890928797) (lf 3547567) (lf 1466419))) (node (node (lf 44533509398537) (lf 14295867589) (lf 8121032807) (lf 3375485)) (node (lf 855771900466610318) (lf 7449747535) (lf 16712130791) (lf 855771900466610318)) (node (lf 483373) (lf 14564384981) (lf 3358995) (lf 483373)) (node (lf 103915996995749) (lf 15101321435) (lf 3342673) (lf 103915996995749)))) (node (node (node (lf 13221568645) (lf 4228358203) (lf 9445746396616225063072) (lf 3408225)) (node (lf 5704425491) (lf 127008023109831) (lf 7315693645) (lf 138548935098396)) (node (lf 10773348927599370608644) (lf 15101206735) (lf 16980599003) (lf 10773348927599370608644)) (node (lf 3288719399) (lf 14698569883) (lf 3408169) (lf 3288719399))) (node (node (lf 7305658333200028598407) (lf 8389107741) (lf 130307766132933) (lf 3457383)) (node (lf 810733704834072708) (lf 1044953874766004360) (lf 16040902862) (lf 138552693194836)) (node (lf 6912548903) (lf 14295916691) (lf 1153060609606779068) (lf 6912548903)) (node (lf 3288719377) (lf 68725718556701) (lf 3359031) (lf 3288719377))) (node (node (lf 86321394720901) (lf 4228358193) (lf 127008828350631) (lf 3391859)) (node (lf 14698373275) (lf 14027432133) (lf 1666398938913718322) (lf 1867876)) (node (lf 10920940888539839889416) (lf 990910679573102740) (lf 3416479) (lf 10920940888539839889416)) (node (lf 483379) (lf 139103053717709) (lf 3342661) (lf 483379))) (node (node (lf 7674566190327676371080) (lf 14295801989) (lf 7047258153) (lf 3473789)) (node (lf 999903581619536014) (lf 14027448519) (lf 25233924200) (lf 999903581619536014)) (node (lf 12483674284) (lf 16711885015) (lf 3408153) (lf 12483674284)) (node (lf 103915996881045) (lf 14967070935) (lf 3473749) (lf 103915996881045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e14583ef06c5 0x1604310c66b0c41 0x2dc09282088dd3 0x1bb619883648dd7) (w 0x1bbe29484d50695 0x18ba378c48f0571 0x1bd632986f38cf6 0x1bde0ec80ab03dd)) (q (w 0x16fa37cc6850c09 0x1bf62be86fb8d0a 0x1bfe0ec80cb041e 0x19ec33c47018156) (w 0x12382c61f0e07 0x1ca383c0450092 0x1be42be40738372 0x1c2e26e83648e13))) (q (q (w 0x94386c0b30015 0xd62387c35706b2 0x1c4e29d871189d6 0xdca38ac1d9041d) (w 0xa4c1b6c36d09ca 0x294064437387f2 0x1c6613f835a8e2f 0x28c0f7471b817a)) (q (w 0x137438fc2370e3b 0x1c8e10b85148e43 0x145a392c42308ad 0x19ec2e64727892e) (w 0x1cae33a85ea8e53 0x137a396c6850c39 0x16da32ec5670cba 0x11dc267472f8cd6)))) (q (q (q (w 0x1cce14d803e8e63 0x1cd631f86590c11 0x187c39bc67b0bf5 0x1cb639686048e73) (w 0x189239dc29908d1 0x1ca42da473d8c4e 0x1d0614c83708e7f 0xd5a3a1c66b0bf9)) (q (w 0xa6c1b6474584ee 0x1d260a6803e8e8f 0x80a3a5c6fb0b95 0x9dc1af474d89ce) (w 0x1d460ec81f08e9f 0x17c23a9c4f90d99 0x5e416385af0c32 0x1d5e0f282028eab))) (q (q (w 0x14523acc0b50015 0xa6c005475b892e 0x5e42ae85b08ebb 0x16d433d86668b63) (w 0x1d443b0c5030ebf 0x1d9626d84368ec7 0x5fa3b3c24f0a7d 0xf8c1ac47698a42)) (q (w 0xf3c1f082ce8ed7 0xaec16f82bc8edb 0x1dc633d85b48edf 0x17fa3b9c6270b75) (w 0x10323bac6330cb2 0xa6c1b847778e72 0x1dee39f82688ef3 0xd723bbc77706a5))))) (q (q (q (q (w 0x18023bec20709e6 0x85c288477f8c4e 0x1e0e24d85428f03 0x1e162e7866b0cd1) (w 0x1e2613387878a02 0xd3c3c5c7370ccd 0x18e23c6c3310a06 0x147c1d0478f8d0a)) (q (w 0x16be2d781788f23 0x1e4e247814d02e1 0x13fa3cac3dd0ecd 0x1d2c13147978f16) (w 0x159c2df82108e97 0x1cbe397867c8f33 0x19f23cdc76d0e1d 0x1cbc296479d8cd6))) (q (q (w 0x1d6605e87588f3f 0x81a3d0c49d0a5d 0xb8412a82bf003a 0x2c13b835f07be) (w 0x13cc19e833f059e 0x7941cb84f4803b 0x9fc13b800b059e 0x1d6400e835b06b2)) (q (w 0x9dc05c835e803b 0xcfc167800b07c2 0x1d3a3d1c79b067a 0xcf416787a587c2) (w 0x1ea639f81ee8f4f 0x19e23d5c1cb04d1 0xb9c25947298e52 0xc141ce84028f5b)))) (q (q (q (w 0xd623d7c0ff01ee 0x11223d8c4f50a66 0x148c27a47b384fa 0x1e6c05d87a68a47) (w 0x5440bd817d003a 0x761c28515042e 0x154a3cdc3a306ad 0x142d687a78cc6)) (q (w 0x11240cb84b28f6b 0x9340bf47b7888a 0x1eee33585a08f73 0x91c3dc47bd8caa) (w 0x143d385ec848f 0x7640f647a7858e 0x1efe33185ec8f73 0xe823e0c4d30869))) (q (q (w 0x11123e1c0d907a2 0x76410647c5895a 0x924128817e8f8f 0x94608984368493) (w 0x3fc07c822704b9 0x3fe2ae855a81f3 0x5cc22481910f59 0x89e10b8127088e)) (q (w 0x18bc1a584d90865 0x182a2adc55f0bf6 0x18be2e2855d8c4e 0x2c3abc0b10ead) (w 0x44c0ae47ad8dd6 0x187420447c988fe 0x3ba3e5c6050ace 0x147c27a47cd816e)))))) (q (q (q (q (q (w 0x10321ccc4030732 0x8e437b44038e0a 0x1f3e11c81ee8e0b 0x7bc39fc73f04c5) (w 0x159c2df82128fa3 0x1f561c2850e8fa7 0x8e413487290a55 0x1f6631782108faf)) (q (w 0x14aa3edc1d906d2 0x15942c347dd894a 0x72c24e87d68b0f 0x1f8618d840a8fbf) (w 0xd323a1c7430cf9 0x19f4300852d09aa 0x16dc2dd85610ac6 0xec411c86f70b6f))) (q (q (w 0x154c00247e38156 0x17f41a647e58aaa 0x7bc33e84dd0ac2 0x158611c85b70a5a) (w 0x15822fec04b019d 0x18842d045618156 0x169e2b285a68b43 0x1d422e3c5650b8d)) (q (w 0x15942de46218156 0x19f63da81788b7b 0x2ac26b85b703dd 0x5e22b0c5610472) (w 0x1d0c1a645b78b5a 0x135429447438a52 0x1ed62fc8677069a 0x1d0e26b84dd0e85)))) (q (q (q (w 0xb1a3f3c4d30865 0x9140bf45ed8bda 0x1ca429747e98496 0xd2c26a852c8fd7) (w 0x1fb62af85fb0cf2 0x188c32bc6590cad 0x15fa311c40d09a2 0x1f223f7c5b50cf6)) (q (w 0x1bcc2cf47c98396 0x13442b2865a8fe3 0x64c10145658baa 0x80429a84f48fe7) (w 0x1fd60eb82068a6b 0x1fde2aa85530e0d 0x33a3fcc4af088d 0x15fa37ec2130dfa))) (q (q (w 0x153400247fb8e6e 0x85c3d6454d8a9e 0x157c2fd834c8a9f 0x159c2be80ce8bf7) (w 0xa243d6c3670c0a 0x1ff614c86cb0662 0x16b40bc818704d1 0x78438385530aaa)) (q (w 0x172c2e2821103be 0x181430585670ac6 0xa240a8819d06ce 0x564198803d026e) (w 0x173413441598d52 0x1a7c1d9834c8fff 0x80410287e90132 0x17e42e2821103ae))))) (q (q (q (q (w 0x181430585670ac6 0x5640a5821706ce 0x4dc144810d0ffa 0x56614c86cb0662) (w 0x52c13481cb0d51 0x80c34f82290fd2 0x1ff60658099014a 0x5743db847f0db9)) (q (w 0x20c0e182a7064e 0x1a7c2d6810302f2 0x1a3c2a980a50aaa 0x1c1c0d981ad0196) (w 0x1aa40a8825b0096 0x77c0f087fd042e 0x1714109821103ae 0x158c2be859d0b96))) (q (q (w 0xd9c302860b0ace 0x117401e81370512 0x1eb4020833108be 0x1b2c198828902b2) (w 0x1be42d941598532 0x168e32c85a28aab 0x1c241b3468f8b06 0xa243d6c3310196)) (q (w 0x56435887fd8156 0xd9a0acc2990d96 0x20060ec87d98fb2 0x14a4296818b0ea9) (w 0xb4c26b81df04b6 0x84410983ef07da 0x17141a58409081a 0x158c2fc861d0cee)))) (q (q (q (w 0xd9c302860b0ace 0x4dc14483310762 0x1fee3fd80ca9007 0xd1427a4805869a) (w 0x20262028548900f 0xa640ac88030d99 0x200e11f852c82b3 0x173c2c0c66b0b01)) (q (w 0x99c406c0cb1017 0x1ff63fe86cc901f 0x31a408c0990195 0x40c07e87af01ae) (w 0x12c0eb86910732 0x15f42e280cf0422 0x181430585670ac6 0xa24355829506ce))) (q (q (w 0x5440d981b1080a 0x4dc350824f0a9e 0x1ff4359845f007a 0xcc427b829902b2) (w 0x5661988804818f 0xa2406380a50f59 0x6c63e985ca818f 0x1b0414c80c70d99)) (q (w 0x6ce1e682ce818f 0xe661ad835905ca 0xd5c0d9c3df0365 0xe64045800b004a) (w 0xa7c1bc833b06de 0x3ba1ccc03d09ee 0xa64366454f8206 0x158e09b82890fb6))))))) (q (q (q (q (q (q (w 0x1a841f183850e1d 0x16fc2b385b30e42 0x1b344008211065e 0x7642b183eb0732) (w 0x31c01e81370512 0xa5400e43998d66 0xf422f845d09ee 0x117e1c28514803b)) (q (w 0xe66063801d0731 0x158e1b384dd0421 0x158a142c2850891 0x2a302c5bf0c0a) (w 0x13cc19f8207004e 0x1c3e3ac835906be 0x1c86134880b019d 0x172c2b3c5670c09))) (q (q (w 0x8e429547af84d2 0x1f6e05380d08fa7 0x14b21ccc3991011 0x19e43fec1ef09ae) (w 0x7ba2afc55f0b6a 0x16d606585850ee6 0x19e61b4872d0815 0x117427b83990fa9)) (q (w 0x16ec3fe40c7818e 0x18d421d43998d02 0x1a142ce46818c4e 0x1cfe39f81ec8ee7) (w 0x184a3fec4c704d1 0x1cae1f982c70e56 0x189431385d304d1 0x18bc1b34625881a)))) (q (q (q (w 0x99a10ac2150c5f 0xe1c28741b18362 0x31c36b84f71003 0x1e8c350480b88ba) (w 0x7bc37b80a30d82 0x8442df86850b66 0xf409b8295070e 0x1b5c2a286e70472)) (q (w 0x16fe0ec880b018e 0xa6436683310fb1 0x7435947a38512 0x159c33b401d8b7e) (w 0x135c14c852b0d9a 0x4dc00e86c10f46 0x1514373849d0512 0x204e40580c70dae))) (q (q (w 0x1b340b085670b39 0x1e8c0f082990e0e 0xf5c38745678512 0x198c2a985670d82) (w 0x8fc0bc86a10b5a 0x204c114822f047a 0x1514373813708fe 0x72c01e8151033a)) (q (w 0x13dc28a82170d56 0x1b5c2df86b308ba 0x1b322b3c80b018e 0x72c14482990f5e) (w 0x334054811e8e1f 0x1c1c2be859d02b6 0x1f6430281e10d0a 0x154c14c86cd0662))))) (q (q (q (q (w 0x16b433986630b1e 0x8bc11e81790b52 0x159c00e86c10e1e 0x544355819d0396) (w 0xa2409b8515042e 0x202c2a286e7007a 0x31c36b85bf0d66 0x1b5c1c384f708ba)) (q (w 0x169c0ae401d818e 0x1176406826882b7 0x10d22a9c23f04d1 0x14522b3c1f109b6) (w 0xefc1a645ad86f2 0x18161c185128b7f 0x13dc242842708d1 0x18c63ce86308e0f))) (q (q (w 0xdaa387c3f906d5 0xdc23d1c34107ea 0x124428a47af8686 0x203639a83669017) (w 0x116a183c3070981 0x122c28a481389b2 0x195240bc387102b 0x116431e84cb0cd6)) (q (w 0x189c320845a8c7b 0xd9c10a860b09b6 0xf64192841e842b 0x182e3ba843287b3) (w 0x18fa225c1ff0895 0xfec20e463f8cb2 0xfd41e5841a8cab 0x18e63b986388cd7)))) (q (q (q (w 0x18023b9c49d0a55 0x196431946018d02 0x4dc14484688c67 0x14b43ce86688cb3) (w 0xd9a340c4ff0cd3 0x1be433247759026 0x204e27f83650f3b 0x9ac21b48198662)) (q (w 0x13fc3c5834c9037 0x1aec19886c68f17 0x207e01b8468903b 0x812410c4f10401) (w 0x3fc002482389e2 0x20960e6869081ff 0x116212ac17d04a9 0x1e5c2df48278846))) (q (q (w 0x20a614e82bc8f2f 0x17523f9c7f30409 0x108c22d45d58bae 0x20b6036830c9057) (w 0x99a417c3d506b1 0x176a418c5030f0a 0x1efe13a82c70f7e 0x8601081950261)) (q (w 0xdca039c30b00e5 0x13e42d6437386f6 0x1e4e02987928b5b 0x1240bc4f7102d) (w 0x154400245598ab2 0x162ab80048aa3 0x2222abc5770111 0x16a40bc40898af2)))))) (q (q (q (q (q (w 0x5e62d581788aef 0xb1a2bcc5e9058d 0x17bc16345a98bd6 0x17a62f882c68b57) (w 0x1092163c5f3058d 0x197c26f44258c56 0x137e33084de8bd7 0x17aa2abc6850aad)) (q (w 0x189c2c245eb8cf6 0x22631380888b0b 0x15d22c6c5d70b19 0x19cc2bb45758bae) (w 0x15e633985788aef 0x5e22a8c6750aa1 0x19d42d441798cea 0x15b6331856c8b53))) (q (q (w 0x16622c8c6630b21 0x198c2ed45998cc6 0x176e33185e28baf 0x122f1c64b0c91) (w 0x192c2d540058c96 0x15c630c85708b57 0x16222b9c6190ae5 0x18642ee45898c32)) (q (w 0x179630c85e48bbb 0x15622f7c6190c2d 0x18642f445598c32 0x16562e485948bd3) (w 0x15ba2c5c5c90b15 0x124c113456f8b92 0x159e0898566844f 0x10ea2e4c78704d1)))) (q (q (q (w 0x1d940f6443b8226 0x9fc00545f18226 0xd641af85f3867e 0x1bcc2f8461787aa) (w 0x1bcc21a45f18ee2 0x9a426985cd0c33 0x11fc089849d0fbe 0x18ae2af85cc8c4f)) (q (w 0x192625881990a7d 0xd641af82e709d6 0x7ba325c3d50e26 0x794102465f8ebe) (w 0x1e141314661824e 0x19ce11b85c88cc7 0x1e22331c6630a01 0x11f436f4675839e))) (q (q (w 0x1a1623e86dc8cf7 0x140a324c6490a75 0x1ef4268475f8f0a 0x734025831b02c6) (w 0x1dee3bd81ec8ecb 0x189a3c2c26b06b9 0x9a2313c1cb0472 0x8c10047878452)) (q (w 0x1ef62ec82728f13 0x10d42198579022a 0xec41da83110fbf 0x14bc26884d30a36) (w 0x1bcc38186570ee6 0x11fc13485cd0ba2 0x3ba419c1cb093a 0x134c29448358042))))) (q (q (q (q (w 0x20de3798703086a 0xcd619a83330f4d 0x99c26581ab0b61 0x146c2ea8657058e) (w 0x1dda2ffc6030bfe 0x188a3bbc3b3014a 0x1d5241cc49f062a 0xccc08881a5043e)) (q (w 0x58c0b0826904ce 0x1cdc2d185cf069a 0x3442bf85830b02 0x20f60cb84b09077) (w 0x13b4077853d07ca 0x20fe10482030042 0x1972420c0450669 0x11419a834d0bfe))) (q (q (w 0x1ed43a1883b0092 0x17fe24e81cb08fe 0x150c29f81910ed1 0x4ec0a0867c8e87) (w 0x58c02080848277 0x1da60aa810d0042 0x1ed61888315058d 0x81c25884ed0a81)) (q (w 0x3bc010806300ca 0x210e05080d09077 0x872422c13f104d 0x77c33e484782aa) (w 0xffc1a087c29093 0x161c32d47c38a3e 0xd0c06180969097 0x213605880d703ca)))) (q (q (q (w 0x32a427c587019d 0x12442048518b0e 0xecc05280d1069a 0x17a432284aa9083) (w 0x191604f80ca8957 0x33c024804501fd 0x78410748538c8a 0x120c23f86da90ab)) (q (w 0x13441d187828db7 0x40c41f4857881a 0xd3434886a10132 0x214c3da83a50666) (w 0x152c0aa821d1082 0xc54188831b080a 0x1cf432b854b10ae 0x19bc33685870e6e))) (q (q (w 0x101428386710cce 0x58a41fc6c10db6 0x20e242cc10d0082 0x20fc3724839875e) (w 0xf8c05d883a907f 0x15ea42dc6a10d22 0x3140054005800a 0x139c0f2836f0af7)) (q (w 0x1da40c6813090bb 0x10241f5885d040e 0xd641ad83a304fe 0x19c42d3833b02aa) (w 0x6361bb866f0e7a 0x10cc21a811504e5 0x34c04d80e48ed3 0x15c42ac83a900ba)))))))) (q (q (q (q (q (q (q (w 0x16bc02480450f6a 0x96c427823b0b62 0x1754133826904b2 0x17618a831b0b1a) (w 0x216c34881030d41 0x141c338815500ba 0xddc1ac405d8636 0x152c02e885681a7)) (q (w 0x195c337873d080a 0x20fc36d85070cda 0x39604d80ca80bb 0x96c42787f70b6d) (w 0x163609f845a8ae3 0xa5c15b47f78846 0xf8c05d8358907f 0xf7e1ef874490af))) (q (q (w 0x100442dc3ff059d 0x17602e86e490bb 0x103242fc09b0ab1 0x20e41d988410622) (w 0x8a436d85c89083 0x21202ec6e500ba 0x1032430c05f00aa 0x10d436f4863862a)) (q (w 0x1d1e062874690cb 0x103202ec1cb00b9 0x16c43da48678762 0x14a4206851b0442) (w 0xec441b42218a5e 0xbf42054869893a 0x21ae3da82c7099e 0x1f7e269851b0fbd)))) (q (q (q (w 0x132c13381ab0441 0x1c0c434849d0222 0x19142b848698762 0x9a4133822f047a) (w 0x19c42c385d50dce 0xe9c43545718a0e 0xc540d585b10442 0x1344265822f047a)) (q (w 0x1ae424e826904ce 0x17540e585710d7e 0x19bc39e87030ce2 0x141c333866d0cae) (w 0x1a622b8c6db00ba 0xe8c1dc83590176 0x1ae606287788c8b 0x108c25d81ab04cd))) (q (q (w 0x16a42ec86470ed2 0x1f7c29483a70af2 0x13442658311062a 0x1c0c37985d5093a) (w 0x19b432b86710cce 0x40c0c646478a0e 0x19c42ea82690452 0x103418d868d061e)) (q (w 0x2ec283866f0e7a 0x1474296418d8d32 0x200a119c2330d1b 0x195c2d8886b0a36) (w 0x103425283150cda 0x1c0c119866f0e7a 0x164a34cc5070cce 0x11408f87698ab2))))) (q (q (q (q (w 0x4e40ae81610092 0x1a640c6477981ca 0x1cf433387030442 0xd2432385070cde) (w 0x129411e852e8443 0x6343bc82208d33 0x161c2d387030d32 0x72c37386470ce2)) (q (w 0x141c33385710692 0x19140f386db00ba 0x72c373864706ee 0x1742b883490676) (w 0x21a4323418d8db6 0x63436286cb0396 0x19b42ea873d0cae 0x141c33886670cde))) (q (q (w 0x82202ec05d0db6 0x30c2bd418d843a 0x17602e86e4843b 0x161c110c045019d) (w 0x13ec14c836a8ae3 0x191642b86a08af7 0x191e19d837706dd 0x1a660d0819f0425)) (q (w 0x156a3bcc1830a5d 0x1a323efc4a704da 0x1f9c294468d845e 0x200e25382d30fcf) (w 0x209a002c005015d 0x342057c1a3033e 0x19b20cfc0490152 0x141421a81a38c66)))) (q (q (q (w 0xbf422b48278846 0x177c139486985f2 0x21b62c3867090d7 0x9ca437c505019e) (w 0x108c219487185a6 0x27c04d83c490e7 0x17b42d587e50c22 0x81c276853e90eb)) (q (w 0x21e616e843290ef 0x118a436c86d0a0d 0x6143bc487b8532 0x45402481628ef3) (w 0xcec1bb874090fb 0x22062c280ca90ff 0x632441c5a302c1 0xb5c2ad4835906a))) (q (q (w 0xb941f4455b85a6 0xb5c377488586b6 0x176c2f6488785a6 0x19f611e867c9113) (w 0x16ba445c6e9019d 0xfca446c1bd0386 0x1f7c2bf88530c36 0x223e20682f50e56)) (q (w 0x98a448c3330695 0xdb2449c5810b9e 0x58244ac21d10ba 0x1fc40af46398c72) (w 0x1fc6211813f086e 0x14a444bc6310865 0x180244cc4a705a6 0x81c1a5849b021a)))))) (q (q (q (q (q (w 0x13ac279832f0a7a 0x211417d845a8a7b 0x180609f842308ea 0x15ee1bb833b0af5) (w 0x180422d85e7051d 0x18742c3878f10a6 0x15c409f84230c52 0xa6415e48538c52)) (q (w 0x22762e386429137 0xd6244fc38b07e5 0x116a450c33b06f2 0x11d4211813f0c72) (w 0x1a3e34780ce8c73 0x222c20548a382c2 0x22961d884089117 0x1022453c3170819))) (q (q (w 0x30410248a98772 0xdd427784689157 0x22be14982ce915b 0x22c62e586fb041d) (w 0xafa459c33b0e35 0x14a245ac32704f6 0x1fac13448b78a36 0x22e611e84a50fd7)) (q (w 0xdaa3f5c23f0fd5 0x22ba45dc2930802 0x191c1b8839d04ee 0x2d4061809706b6) (w 0xaf204bc33b03ca 0xc8415e439d80a2 0xf9445ec2cf0526 0x93c02a80b71076)))) (q (q (q (w 0x1dbc14382ba9077 0x1cdc39e8840917f 0x190c31d86410b0e 0x30c005464188fe) (w 0x2a460c3711083 0x13e41bf80971166 0x230627c88c0812f 0xdfc19d86b9012d)) (q (w 0x6d40a8409789f2 0x20ea0a8c46908c6 0x1a8434881030f86 0x22d602a88b49077) (w 0x20ee0aa883b0015 0x202441d884d0d41 0x1dba41dc50b06fe 0x100434882cf00a2))) (q (q (w 0x31435c836d0682 0x230e1bf84f90536 0x230600583431181 0xc3c13587770d81) (w 0x230402a82bd0576 0x190422d477786fe 0x72c23f8423027e 0x1b04320c6df0dc6)) (q (w 0x1a443bb82890532 0x142c04b88c31076 0x16c45f477780ba 0xaf400f82b480b7) (w 0x230614382b49077 0x1022461c5cb04cd 0x1b8c1d8847510a6 0x18e437148c58dce))))) (q (q (q (q (w 0x4fc44146398dbe 0x54406786e30b06 0x222c1f5836b09de 0x20ec187815508fe) (w 0x222a02dc15500b6 0xfac441c04b0636 0x1d402d80c506da 0x16e36f81c90096)) (q (w 0x16c14482990c71 0x1ddc02580970392 0x1741bf84f90a16 0x1d604b805c80b7) (w 0x14ba3bbc0b506b5 0x1ce41a648c78452 0x1e2410147398812 0xf940cb85408f13))) (q (q (w 0x80c10080c10262 0x93c09888aa9193 0x17ea126c8c9049a 0x17ee2e683b3014a) (w 0xaa415682ef059d 0x14cc28f85310042 0x30c27a853506e2 0x22ec35c800b03ca)) (q (w 0xaa6202854902aa 0x3141b68401059d 0xd04126800b0536 0xaa427584f30686) (w 0x10142a4842902aa 0x154030807e849b 0x220c2058691061e 0x1b0437182cf10a6)))) (q (q (q (w 0xfac1ff80f301ea 0x18645d836b06e2 0x17c16783e501dd 0x1f0c12780b70206) (w 0x190402586a10d22 0x184144805f8c72 0x72c12686c11176 0x122c03a84050a92)) (q (w 0x13e402d851508de 0x1a82030c05d06fe 0x8a412782690bf6 0x184279832f0f12) (w 0x1524245824d0d82 0x16c28a8075080a 0x72c02e837f09f2 0x15c42ac405b8dbe))) (q (q (w 0x16bc04f80a90d06 0x8bc25c85ff0a52 0x223c31e82c50a36 0x108c24e83b1047a) (w 0x1b9c4198853027e 0x1b0446288390dc6 0x11bc24580970396 0xdfc27c805b0a1e)) (q (w 0x191a030c6df00ba 0x216c19d86b91082 0xcec1ef88b31176 0x30c02f800a80eb) (w 0x1ae41b5836f0512 0x1a8204bc6c11176 0x3ce1d183b30ece 0x14f4324824f07cd))))))) (q (q (q (q (q (q (w 0x13ac135827b004a 0xa24149805e81eb 0x1a4402a80f5056e 0x3cc206830f0636) (w 0x13ac1a183410016 0x1b043718853012e 0x72c23784050dbe 0x122c03080750e8e)) (q (w 0xdfc27c805b0a1e 0x1f34005405f80ba 0x213403281030d72 0x3cc35084eb049e) (w 0xb3c34883a30766 0x100442988830812 0x1b8c02f83eb07fe 0x1d423786df0d82))) (q (q (w 0x16c287848b00c2 0x16e02e84f906fe 0x1b3202ec3430015 0xc0c260405b80b6) (w 0x186057826680bf 0xa3a03ac8690815 0x1dfc1a540978062 0x10cc26a80f38c6a)) (q (w 0x3d616984a71132 0x1cdc253826d0ddd 0x50c106424d8e06 0x514108420d84b6) (w 0xaa62d7827b8ab2 0x1d417b82f308ad 0xb160e2826880eb 0xd4a0e2c1c50b91)))) (q (q (q (w 0x1a021a9c2710152 0x7423243e789aa 0x19ba299c4630a63 0x9f409845358e7a) (w 0x107618f841c8a7b 0x151428945fb87fa 0xc1618282a48bff 0xd7a31cc3310f15)) (q (w 0x10fc324464187aa 0x1a0624d844c8c8f 0x14ba377c035103d 0x1e2611c849d112e) (w 0x1f36204872d06c9 0x1342353c47d0d4d 0xc6c311481f8636 0x11040984839839e))) (q (q (w 0x18c42974131804e 0x14f613f853c8c63 0x9d2429c8230891 0x14ba2ecc54d0bb2) (w 0x13dc28844038806 0x118c063846490b7 0x21a633284fe818f 0x220e24284270889)) (q (w 0xd7a447c33b06e1 0x22661c288978a7a 0xad239ac73508b5 0xd5a455c37f0532) (w 0xdfc28a48c58676 0xdfc40a48c98922 0x233613e83569197 0xe0444b48cf8702))))) (q (q (q (q (w 0xd3a468c205112f 0x11c421a460b8c16 0xcdc3e648d38846 0x235e1d383ed11ab) (w 0x1de611e877904d1 0x83c42a81431091 0xe441a648498426 0x1e7428148d98716)) (q (w 0x1bec33248db86ce 0x764107850311bb 0x238621384f491bf 0x16ea471c1d903dd) (w 0x28c2da48e59102 0x941ac48e7846e 0x29406548e986ae 0x1be443448eb8b0e))) (q (q (w 0x2e413f835e90d3 0x14040d1843291db 0x23be19584188347 0x7ba478c27d06b5) (w 0x65c09740ad815a 0x1d0627d874091e7 0xd9a47ac44306b9 0xa6415d486990d2)) (q (w 0x23e61f1854091ef 0x1132460c83b1181 0x28c32f48fb84fa 0x197e0ec8503046e) (w 0x1e520adc15b0c6d 0x16f431b47958a8a 0x23fe149837091fb 0x240627c837906dd)))) (q (q (q (w 0x122c481c4f70a1d 0x241e1c1882e920b 0x24261ac82e506b5 0x5b2442c88506b1) (w 0x22c4131490b8376 0x243e248850e921b 0x145a26fc55d09bd 0xec1b74911870e)) (q (w 0x13e435c403b86d6 0x12c2489c3790676 0xde401d44b185ce 0xb3a01dc4f90676) (w 0xdc41b683010682 0x13e41bf82bd0ede 0xdd2180c0350072 0xc042344375818a))) (q (q (w 0x1dbe02f82bc8603 0x105a48ac1050835 0x10fc287491787fa 0x10fe389864109ca) (w 0x1c4e19d837707bd 0x1d1a48cc4eb0a7d 0xdec3a3491b8802 0xc9420c491d87f6)) (q (w 0x24863378502923f 0xd62491c27d06bd 0x1d7c1344925867e 0x66e0cd84b28ebf) (w 0x1122493c33f11e1 0x21443064929884e 0x24b61fe84189257 0x1c7a3c8c3f50f21)))))) (q (q (q (q (q (w 0x8f43ee471f83b2 0x24be11f87aa8fbb 0x1452498c1990965 0x8e42974933891a) (w 0x3ee12b80fa926b 0x152249bc1e70431 0xc040a849398a4e 0xc06245829909f2)) (q (w 0x161c408493b884e 0x231249ec5030ce2 0xd041b748c584fa 0x11244798444927f) (w 0x8e413148f389de 0x20ec17382869283 0x2ac0654943856a 0x251e3858210928b))) (q (q (w 0xdb41b782a300b9 0x1a43a4405d89f6 0x6bc26042a38546 0x49c0f182008e93) (w 0x236e19888da9293 0x252e16e838b058d 0x143a43fc4fb10fd 0x12740d1494d8706)) (q (w 0x20b6190882c8347 0x1e423f6c3b10fd9 0xb3a1a0c3c90682 0x253e18f8791864a) (w 0x13bc275844b0a81 0x1bec385820e8897 0xf4c3a249518df2 0x84401883668e8b)))) (q (q (q (w 0x19c433285c70df2 0x25563cc859c92a7 0xd62436c86d0195 0x224c0654957870a) (w 0x2036406845a9127 0x2482459c3771165 0x256606589218b0a 0x842068c04b01a1)) (q (w 0x23c246ec50511ba 0xa8a4adc33b06ee 0x109c43d404f809e 0x21ee37d88c28547) (w 0x842461c4f71195 0xa7423448cb8b8e 0x17343d5495d829a 0x2586241850092bf))) (q (q (w 0x1e0a4b1c2e30889 0xebc43147838452 0x1d863b081ec92cb 0xf8c069c33b01a5) (w 0x66e176819a92cf 0x2312176c33b1201 0x11cc41548c586ee 0x31e27b80c69057)) (q (w 0x13a470c4f711c1 0xe0430b404f818a 0x185e2398826818b 0x68a126c3bb0499) (w 0x11d43f841a388fa 0x209e0e388b88fe3 0x234207ac3bb01e9 0x138c23547f38fe6))))) (q (q (q (q (w 0x11d4422446788ce 0x156e16a855a88d7 0x221a401c2d51005 0x22c3d748458776) (w 0x221e08987628f5f 0x3ae17282e901d5 0xb961d283af058d 0x217a128c42304a1)) (q (w 0x13ac47a485f8142 0x22e629f854310ee 0x234605d824f07c6 0x13ac0cb84b106b9) (w 0x93c3b388770a86 0x232a47ac3e30176 0x2552465c13f03b2 0x10d2480c13f03b2))) (q (q (w 0x130e46586370986 0x4fc23a890102ba 0x232e23581130846 0x11d40ae84c308d5) (w 0x16da235c423027e 0x41407744c38942 0xf443b340ef8042 0x1be44a343d18a3e)) (q (w 0xce41b349018df6 0x7c447e843692ab 0x32c38486ec92d3 0x25ae0d7805e8e13) (w 0x25b61f6833706c9 0x14d627f85350819 0x16a44b7c61307e1 0xb1c1d5834a92e3)))) (q (q (q (w 0x8424b9c0ff0bb2 0x5c33e497583c2 0x1cdc1a6834b0a5a 0x69c25d467d8e06) (w 0x25de0c0811e834f 0x234a3e0c7c10ee5 0x19a428146318c62 0x25e611e852c8cd3)) (q (w 0xdb2130c8b104c1 0x172458c033006e 0x1e00383fb0186 0x17627d82990f45) (w 0x14ea3d1c5e70521 0xd724bdc649095e 0xb54204497d89de 0x166c0a3497f8816))) (q (q (w 0x16ac308459b8ab2 0xa8e24382a29303 0x15a24c1c0ab0fa1 0x4724c2c04d0a9a) (w 0xdf42ff47698ed2 0xfb41d287388bff 0x261e27b86e28e73 0x98c13482591119)) (q (w 0x15e430783c09313 0x7bc00a87688783 0xfb42f6460f83da 0x8dc056476987de) (w 0x17b42ed8290815b 0x232627c88c89317 0x24424c6c4a50ea9 0x1e3c46549118922))))))))) (q (q (q (q (q (q (q (q (w 0x56c21a48cb8b3a 0x263e025816082b7 0x7523d1c0ff0f45 0x2a0eac2bd0656) (w 0x1d7a012c025011a 0x75c10049918452 0x26561c385149327 0x46a40dc81b06b9)) (q (w 0x62c21a4997802a 0x8d42d84999830e 0xa343ba499b8456 0x26760c385c88eeb) (w 0x267e08d85910b6d 0x268628d83ab0a51 0x4fc109487190e2 0x8024d1c6710b8e))) (q (q (w 0x12e43aa49a589ce 0x1d2e3a58714934f 0x26a609f81cb0361 0xd2a4d5c49f0c45) (w 0x127c3aa49ad8662 0x27415449af8942 0x46a4d9c0a71363 0xeac44849b58b26)) (q (w 0x504146882a936f 0xa8e27d82a28283 0x26e62db813d0fc9 0x14a24ddc1cb09a1) (w 0x1ed24dec51b0716 0x26fe204840b074e 0x1e324e0c7b50815 0xbc3f249c384d6)))) (q (q (q (w 0xbc0168562938b 0x155c11180d48ac7 0x5e42cb422383c2 0x271e16a84d08aaf) (w 0x51a4e4c2c50099 0x6040f645578aae 0x27361f687549397 0x1dd2453c3b5114d)) (q (w 0x6ac22c4775828a 0x62c26849cf834a 0x274e02280cc93a3 0x2756017803102c1) (w 0xbd426749d78522 0x214433842fd85fa 0x5744ce811e93b3 0x252c2ec834a933b))) (q (q (w 0x115439884cb05ae 0x156407f8593133a 0x1bb41b382fd051a 0x1cdc33885a70662) (w 0x2a433286f90cce 0x19b432b81cb013e 0xa341b347318a0a 0xe2c448494b81fe)) (q (w 0x22462ef82c704ea 0x21e613688790695 0xf0a4cec28d11b5 0xd9a1e1c5ab0c22) (w 0x19a22d5c0ff13aa 0x14d2308c3ab0a36 0xf7441a455b8ab6 0x19a627e8105049e))))) (q (q (q (q (w 0x1e9a41ac02f019d 0x262c4eac13f12ea 0x236416c82710ac6 0x171c1a6834f019a) (w 0x199c39b86710b0e 0x1bb4198836705f2 0x276e28286650df2 0x130c2db81110c2d)) (q (w 0x268c3f2825904b6 0x506332878f0282 0x2a4261c2f90f45 0x27c0a08221013e) (w 0x19c42c389db0152 0x1be4376833106ce 0x21220a0c5050cca 0x19f44bc884984b6))) (q (q (w 0x197433481df0d52 0x1da41c583930d4a 0x252c43c87e5058e 0x1bcc2158423051a) (w 0xcc41b382f90e06 0x27c05480990dda 0x1be406580a50d26 0x161c33387370cca)) (q (w 0x50428286710b8e 0xcc426183668cd3 0x32c04f80a90dda 0x19c42c386650df2) (w 0x33a261c6690a0a 0x1be426186698ac6 0x19c433285c70b0e 0x12c0b144c38a0a)))) (q (q (q (w 0xd9c018815e8d27 0x72c0b1415f808a 0x147429546a58032 0x3fc4bb815e9347) (w 0xfc20afc5950b56 0x20641b382f90716 0x2a404f815f0c36 0x169c33286f910da)) (q (w 0x79c26185050ce2 0x27c0af82e50662 0x19c42d3886d0152 0xd9c17c81e70986) (w 0xcc428286650df2 0xb0c44845959032 0x20641b382f907e2 0x2a404f815f0c36))) (q (q (w 0x169c33286f910da 0x1cdc0f384c30ce2 0x16ae19885050cce 0x16ac20682d304e9) (w 0x57c2ef866f0e7a 0x1be443680a9013e 0x130c33885a70cca 0x1cdc2ca834b03ce)) (q (w 0x130e19885050cce 0x17622cac2d90bb1 0x4c3df45ab8026 0x22461b380cd05f2) (w 0xd3c16c86ed11b2 0x25ba4bbc331069a 0x1aaa4b7c2f90aa2 0x4ec3e444c38986)))))) (q (q (q (q (q (w 0x276c37c88908277 0x236433885870cca 0xcc41a6834f05b2 0x206428286670e6e) (w 0x11439882908f93 0x5040af85e7019e 0x2ac04f836705f2 0x161c2d386650df2)) (q (w 0x206419885050ce2 0x1a941a741418f92 0x199c39b83310152 0x12428286710b4e) (w 0x2ac43641418282 0x57e0a084c30d46 0x1322261c22f1345 0x17b22f3c2f305f6))) (q (q (w 0xd3a2f6c3bb0756 0x19a2cac34d0b2a 0x135c29440678352 0xf0c16e89c68353) (w 0xa42294c2fd0716 0x38c1314291827e 0x1a8e0ef865c81c7 0x47e0ae8189023d)) (q (w 0x16ba28ec51d0d45 0xb8c32446a384b6 0x1a96144836685c7 0x1cc635980ab0f15) (w 0x81a3c5c1d912a5 0x1134278849b118e 0xb0c1f847c98892 0x1a6441848918582)))) (q (q (q (w 0x1de42d7469984b6 0xd9a34cc6990d1a 0x27c06780ff005e 0x125442948c78662) (w 0x135c0f64853824e 0x231c16982c692a7 0x1be433885870a6a 0x1cdc1a580170cca)) (q (w 0x18e419884ff0cce 0x1e8a4e3c3ef07da 0x1a342b1867d1092 0xcc41b3870312f2) (w 0x26642d7467d819e 0x19d40e7825b0b92 0x108c026865d03be 0x15642d587a30ad2))) (q (q (w 0x171c06785630a9a 0x199c37986710b0e 0x13fc33286f906ce 0x15a642485b68a9b) (w 0x10b422985b10849 0x21544ba85eb04b6 0x17bc34c4087810e 0xb0c160870307e2)) (q (w 0x1be417c83668583 0x109619884ff0cca 0x25e41b380870cf9 0x10944b88393137a) (w 0x19c42c385c7138e 0xd2c00b86650df2 0x1a3431c83310e6e 0x21e27f86670e06))))) (q (q (q (q (w 0x10b610384f10891 0x17544e382c1010d 0x13fc33386710b8e 0xb062448928810f) (w 0x5c4b883930a99 0x271c33387370696 0xd9c17c8639013e 0x13fc33286f90282)) (q (w 0xa344b744538662 0x125422484270dc2 0xb0c13686dd024e 0x1aa404f836708a6) (w 0xd2c1358017010e 0x199c33287370df2 0x50419884ff0c72 0x8d42d74141938e))) (q (q (w 0x2ac35844538456 0x1cdc1a680870913 0xcc40a084ff0cce 0x50630d8890810f) (w 0x13422a6c9530a59 0x12840e382c5063a 0x1f940ef85691332 0x108c4ce85f70bd6)) (q (w 0x171c2ea83311296 0x1be433386f30ce2 0x141433686570cca 0x1bc402b800a8943) (w 0x12843d186e30056 0x253c08280e901ae 0xbe44b883890726 0xd9c12783dd0512)))) (q (q (q (w 0x57c04386d70d42 0x2641a986650df2 0x9ac1a6809f014a 0x199c39b834b04da) (w 0x3a64e383310a0a 0x49c12784950859 0x29413586df0d42 0x1cdc1a6834b0132)) (q (w 0xcc407485050cce 0x5ba043c15f010e 0x21c39840e98292 0x70425d40878662) (w 0x35c005415f8992 0x161c05488c6885b 0x13fc33286f90ce2 0x21b404383ef05ca))) (q (q (w 0x132619888688943 0xe2c212c42512e1 0x14a22b4c0870776 0x186c2f1894b02be) (w 0xb5416e83f10c2a 0x2a404f838b0786 0x1cdc37c8657069e 0x199c332866d05b2)) (q (w 0x132417c85050786 0x21c1c583310ad2 0x57c1de842482bf 0x21e25080870716) (w 0xb020afc22f0cc5 0xeec4b843bd824e 0x9921e1c38b0762 0x45c0f640af815e))))))) (q (q (q (q (q (q (w 0x21c40c4265846a 0x69c12d87c6810f 0xecc35041a78976 0x12860e08830884b) (w 0x6940a344c984b6 0x27c05480fe8a53 0x1cdc21188788ad3 0x61c08e45e38de6)) (q (w 0x265208ec1f103de 0xe1c39345ef892e 0x11340cd80288bef 0x185605286a08053) (w 0xd9c4de82f907e1 0x18b431986f90cfe 0xcc43fd834e87e3 0x198e04386e48c73))) (q (q (w 0x25da2dfc7fb0b7d 0x171439b85850aba 0xeb44b8467d8b82 0x1a66257817e875b) (w 0x252441087f902fd 0x5bc0b981ad048e 0xb1c3ba80fe8d53 0xa1c15f436386c6)) (q (w 0x1ac645f82c905fe 0x10da36ec5d50cb5 0x12d423240f381e6 0x1aa609386a88e63) (w 0x3ca3e3c0310f45 0xb1c2f680f384da 0x27c05485690fca 0x1fe605286388bdb)))) (q (q (q (w 0xeb23fdc4f71265 0x1c243d688050516 0x51410a43ad8662 0x186c1f84215851a) (w 0x18b437c86ed1296 0x2a4102810d11a6 0x12741988099013e 0x2c02980e887e3)) (q (w 0x8143f480b1016e 0xf0a074c4e7134a 0xd9c376834d0516 0x18b431a86f90efe) (w 0x1a84074810d11a6 0xfc4305826d075a 0xcc421186e7093a 0x17bc2738405092e))) (q (q (w 0x1b8c36f85f70a8a 0x1bc2074c663102e 0x1d2402f82c9050e 0x1e4c14e8467035e) (w 0x5fa0d7c053029a 0x80c10481e30242 0x171442a42878fd2 0x1c221e1c0ff1102)) (q (w 0x96410a43f187d6 0x129c3b487550fca 0xd8a254c3ef0952 0x19dc07a86f90f1e) (w 0xec4198852f0806 0x43407940f58846 0x8bc11e82090eaa 0x235c25480f50452))))) (q (q (q (q (w 0xcc41d887cd07de 0x26d42f640f38846 0x5d412d82150ab2 0x27c04c842301e6) (w 0x1f341f788d70152 0x1e02079c3310762 0x3cc4c384970a92 0x198c07486d702aa)) (q (w 0x51439a40f38dbe 0x19e207ac94b051a 0x5d61f783110516 0x2012079c0f30dcd) (w 0xd8e37382158762 0x3a436b833101e6 0x35e06b80fc81e7 0x1da2254c497035d))) (q (q (w 0xb9441c87cd093e 0x1b8c0e881750d22 0x12a40b885690fca 0x2c0a4802b00a6) (w 0x93c3758757050e 0x29404f80a90d42 0x1b7c19883490132 0x88c1e14287892e)) (q (w 0x1d5c005802b0fca 0x1da42c5824f0dd6 0xebc13882e50d42 0x1ce41f7857d0766) (w 0x1c2406588050c72 0xcc436f86d7050e 0x3a633180e901e6 0x3ce22382791261)))) (q (q (q (w 0x17bc27189a50892 0x89a111c127092e 0x49c42988230566 0x1162113c4970a2a) (w 0x2632143c4b90286 0x139c11343c38946 0x264a113c127040a 0x4dc0a482110fd2)) (q (w 0x2dc005805302de 0x19f42df86970162 0xd8c04c83310daa 0x49c21584970662) (w 0x198c11380990446 0x15142fb422381d2 0xd8e330800a844f 0x12a600580b10d41))) (q (q (w 0x1f3444983eb01f5 0x23404582010452 0xecc060810b03ca 0xcc41a484a901c2) (w 0x1b5c1b180c18132 0x14c02b8059044e 0x3a409382230d52 0xb3a074c663092e)) (q (w 0x1aca07dc3cb07b6 0x108c07a40e981d2 0x88e2b180cc81eb 0x3a607482170cc5) (w 0xd8e1a5826b0f91 0x1aca254c1c104cd 0x1be435240e981d2 0x16fe1ee89148b17)))))) (q (q (q (q (q (w 0xeb22f6c6190afd 0x79c10d43ad84da 0xafc17f82a48437 0x1c2c0f742ff8576) (w 0x17de27184488bdf 0x1f1a305c1371215 0xd9c376821105f2 0x6b40a946198662)) (q (w 0x186e09b821082a7 0x18b61dd83ab0ea9 0x103231ac4930a29 0xa2c3d346618636) (w 0xc6c2674663851a 0x165400c834e8cf3 0x1a963b8873703e2 0x1c2236ac1cf04cd))) (q (q (w 0x73c40f46f18156 0x1a8e12c86a28e6b 0x2b43a4c7ef1289 0x8d437b40ad83b2) (w 0x96412d87710b62 0x1c04402857f05ca 0x1e061d988048e03 0xfbc05587010195)) (q (w 0x9ac16047018662 0xe1c2df42c1821a 0x2b435086f107d6 0x1bc638086f0815b) (w 0x2b637880ad0dad 0x7c42d9878f08d5 0x1c060ec81131196 0x118c09b82890fb1)))) (q (q (q (w 0xc2c07c446588ca 0x200207cc4bd0612 0x1d24310430b8916 0x159a3a4c6df0226) (w 0x20022b3c1f30f06 0x4b422447838922 0xe423447938502 0x1a9e24186a68f8f)) (q (w 0x1b3a3e4c4830d55 0x18fc235447d88fa 0x11ae08985c30b46 0x1bb22e1c0230265) (w 0x1d8a31fc5030f3a 0x1f12160c78d0582 0xe1c36b479d84f2 0xc2e27b830a8f8b))) (q (q (w 0x1aaa3f4c31f122d 0x148434c47498e92 0x114c29f8543033a 0xebc2f4845d0452) (w 0x1ce40e581590746 0x67638483ef0662 0x67410c89110dad 0x1bc436b419d8e92)) (q (w 0x1aac055819d0a8a 0xb8c29d419d8d66 0x148625b89a685c7 0xf94193806505dd) (w 0x7b2177c4ad04f2 0xe7c1a3410f821e 0xdec02e4095812a 0xd1e27c85fe80bb))))) (q (q (q (q (w 0x22b2128c47504a1 0x784044439f89f6 0xcd619a89728113 0x1d5a1f2c60113a9) (w 0x65c25845ff849e 0x1504279835d0886 0x8241f1820309da 0x145a258c24f0176)) (q (w 0x13941ab82e70c8e 0x13841ea853b0706 0x23d2276c5450c0a 0xbc2d5460591a2) (w 0x22619c80888b57 0x168c3b485db13ad 0x18e41f7858304da 0x72c38480cb0f5a))) (q (q (w 0x1514185426d88fe 0x191c13686d68c8f 0x18e2136c44f0dbe 0x25d44c587a304de) (w 0x1c1c0a881370056 0xfb42be82890df6 0x1c2406587ad07de 0x13dc22786470dae)) (q (w 0x1aac1368427090a 0xa3413883e484db 0x18e42f186fb0f1e 0xfb42bf857d0f5a) (w 0x11d419887090196 0x253c1f8841684df 0x1fe2138c3dd07a2 0x151413886a1075a)))) (q (q (q (w 0x1b7c13786d70f8a 0x584024859484df 0x1cdc37d85a312ea 0x15fc2be8583051a) (w 0x11e40e580cb0f5a 0x9bc215813f0662 0x67413686e30d56 0x9be37886b284db)) (q (w 0x1b5a056c0ad0d65 0x1514056426f84de 0x1bac00540ad84de 0x1e04350824f0bfe) (w 0x89c36b898b0056 0x304102426f842e 0x75c02c805300ae 0x1b7c10886a9024e))) (q (q (w 0x2594137847108a2 0xbe41f686fb0c52 0x1eb4384857d0b0e 0x79c07483310196) (w 0x2b410b82270dae 0x1b7a056c26d092e 0x13a42a040c18922 0x62e0c584ca844f)) (q (w 0x116a056c0ad0dc9 0x11e40ae426d913a 0x96c11d875484df 0x24ac1b2427184b2) (w 0xf463cc857c875b 0x18640b0820b04cd 0x1bec37c85a30ba6 0x33c2be85830b0a)))))))) (q (q (q (q (q (q (q (w 0x1ed44d582c687cb 0x1141f243f185ca 0x1f6207ac56901ea 0x47a1f2c80d09b6) (w 0x164c31486230b4e 0x15644b28315075e 0x47e1f2828d0cc6 0x2702228c87b041d)) (q (w 0x1f3437c83a50c3a 0xfc22c9c33106ca 0x3d42c983ef07da 0x27c054833108fe) (w 0x15c42b440f58396 0xcc41b285930c1a 0xd9c396896487e3 0xcc42b487a3058e))) (q (q (w 0x15f22b8c09f0152 0xac11081510b16 0x1b8c4c384270ae2 0xfc41f683ef0662) (w 0x11e408f45718d56 0xfc41f68571027e 0x72c07a86df0182 0xcc4054809f0d56)) (q (w 0x2b40ce86d703ce 0x3bc43b40f58dca 0x18542a283dd049e 0x67407a80ad0132) (w 0x1e54270878281df 0x12f4299411f8a8a 0x47c30a43f1859e 0x3bc0ce80f5015a)))) (q (q (q (w 0x160433440ef8dca 0x172c2e786fb0df2 0x2b405586b281eb 0x67623886e2823f) (w 0x2c09381af0dbe 0x17fc07486eb0412 0x2641a48615049e 0x47c10b81e7015a)) (q (w 0x2b6077849701de 0x16c2074c0a50d35 0x1b92077c1c70382 0xc7c49640ad815a) (w 0x6be3e48086823f 0x11cc3714533815a 0x158c3d145718dbe 0x18fc1b380cf07de))) (q (q (w 0x171c198809f0152 0x199437c86710b0e 0x11cc2ec458b8a06 0x1034017858b05a6) (w 0x21c04f8367019e 0x199437c86710b0e 0xd2c00b866f0e7a 0x140c3338737069a)) (q (w 0x256405640178662 0x164e33d80868b17 0x11dc3574595815a 0x5dc115860e8bb3) (w 0x1654160853282ef 0xb0635980ab015a 0x215413a85dd0d45 0x1a9400c823505b2))))) (q (q (q (q (w 0x1e343b188e3069a 0x1cdc33885bd0b8e 0x140c0ec878b0cce 0xb042ec80ab0662) (w 0x2b42ca842b010e 0x2b44e183bc84eb 0xb06299859504ea 0x75c103824f0c29)) (q (w 0x113c04f80a90c32 0x171c33286f9024e 0x9d404c85030ce2 0x2b416085330b2a) (w 0x93c3fa86188583 0x11dc074809f0152 0x1be433885c7024e 0x162c04c85030cca))) (q (q (w 0x21c299859504ea 0x159a074c0ad0582 0x9d608987710de6 0x774160c8e503e1) (w 0xeb619c83ac83bb 0x1922299c5451299 0xcfc3b545678a3e 0x1ba4065458b8166)) (q (w 0x178e011835e8b2b 0x17fe21384870f65 0x6260c4818109a1 0x183e27b848d0a65) (w 0x1e8a31cc96b08cd 0x8ec2d7463f805e 0x4c21b4699845a 0x1aa619582be8d4b)))) (q (q (q (w 0x87c2ab46e984fa 0x238c0d28563030e 0x1be438a8211019a 0x19942e385870b7a) (w 0x7643b185030ce2 0x1b0430786e48aaf 0x604134460f81d2 0x1332375c23503e6)) (q (w 0x1ed40d3825f135e 0xcdc1f781ef023a 0x4018836706d2 0x193c2c88599028e) (w 0x76410885b10b6e 0x1bac38a825b04b2 0x195c2e9860f0dae 0x16143b886fb0df2))) (q (q (w 0x32c2bf857d0b06 0x1acc0aa8959089e 0x476245845e8003 0x1b94360814789ee) (w 0x3a44ac80010432 0x13dc24587d48003 0x13361c08922834f 0xb3a2c8c1cf0ebd)) (q (w 0xa742f945998506 0xe1415e82bf06b2 0x1bbc00545f38916 0x7c277833f0c1f) (w 0xe142f9835906be 0x47200fc4f70916 0x17ce27b811d8432 0x15642cd84531311)))))) (q (q (q (q (q (w 0x84412d80cf0ac6 0x29c22781d90e2a 0x171c2ea8001013a 0x199437c86710b0e) (w 0x166a327c6e50a06 0xfbc31f46eb8ac6 0x17a31fc36506ce 0xcf413b846507e2)) (q (w 0x1dac1af832f09de 0x13dc2468385003e 0x13dc08e81d907c6 0x28c35080990c9e) (w 0x607486c10002 0xce41b2411d8d66 0x11960e5867287e3 0xb3a03fc06900fd))) (q (q (w 0x1e1216fc2df0606 0xcf41ab464f8132 0x238a384c3cd0ce7 0x2372396c0cb0fde) (w 0x11ee0ec847b027e 0x15f43b886f90bdd 0x5c22f7c0cb0afe 0x193c21d473980b2)) (q (w 0xcbc26c881a8877 0x1d2604c886c8c9f 0x239a2f7c0a30bdd 0x1364136475783b2) (w 0x11a2136c7d90422 0xe1439344d98c36 0xf9426e826c8c37 0xf96275835684db)))) (q (q (q (w 0x1562393c8fd03e5 0x16bc04e80a70ac6 0x21b4067825b04b2 0x171c0ec871504ca) (w 0x1be433885bd0b0e 0x9b2132c5050cca 0xa842364505827e 0x2fa0a7c4bd029e)) (q (w 0x10fc48342a18116 0xc3221fc38307aa 0x1a644c4430d80e2 0x1d8e1db840c88db) (w 0x6f612d81bd04cd 0x1a642e4446d88da 0x26432788128f03 0x1bcc20483a304ea))) (q (q (w 0x13fc337873d0cce 0x1e0227fc1130902 0x28443a464f911a 0x1bcc21d82748143) (w 0x10ee2f486a284eb 0x1e0613481cb0d55 0x1a9c28386710baa 0x17a434c47858452)) (q (w 0x1acc30286a10752 0x132c36f81ab09fe 0xe8c18885430936 0x1cf4204840b12fe) (w 0x172433686570cde 0x19c42ea81cb04ce 0x181435044ff8a0e 0x9d42f486b30c9e))))) (q (q (q (q (w 0x132c36f83150356 0x14fc24d84eb1376 0x10ea13ac1cb0a86 0x10ee1f783ed062a) (w 0x12ac3aa81ab0995 0x1a8411d843a8357 0x9d41d183e3081a 0x87c27f83ef07da)) (q (w 0x199c0e585c904ce 0x19bc39e86710baa 0x1a9c283866d0cae 0x14fa13ac7850d56) (w 0x53c16743e587ca 0x72c24185c8829f 0x12ae11486ab0877 0xfbc1f683150355))) (q (q (w 0x6ae1d18409081a 0x1acc0d588111171 0x10ac29384650476 0x99c21d821f0b0e) (w 0x195c0e586710baa 0x141c337873d0cda 0x1acc23d86e28357 0x6ac3508605023a)) (q (w 0x1f2425582750d56 0x71c35141ab8dae 0x1d8a13ac26904c6 0x13f42a54465862a) (w 0x12ae20281ab8356 0x210a1e2c9810789 0xa2c39244ff8092 0x70c134464f896e)))) (q (q (q (w 0xc8416741c38476 0xea42044725864e 0x1a6413a478587da 0x10241d487b48f17) (w 0x96c25447958816 0x1a6613a86990953 0xb43f247998bd2 0x1f6614484d88f8b)) (q (w 0x3fa3f7c4650f31 0x21d23fac0a7013a 0x25fc1b482f30752 0x1d8a179c40b0812) (w 0x1341798769062e 0x26c3f285510ad6 0x1e143f742f3801e 0x1e8c05385568ec7))) (q (q (w 0xc601882fb08aa 0xaa422989cb0b91 0x5dc12d85590b36 0x99438a809d0422) (w 0x152c302417783b2 0x1a840bb86b305f7 0x33c2b1800f05e6 0x16f437c873d0196)) (q (w 0x199433785c70b0e 0x13f429385070ce2 0x5de2558155080a 0xbce3ed81190d49) (w 0x10cc086826b0ef9 0x108c2a0849b0c2e 0x115624a87b288a7 0x33a352c47702ed))))))) (q (q (q (q (q (q (w 0x161c37c82110dd6 0x19c4332825b0b8e 0x140c46f80a7013a 0x1abc2abc1d90aae) (w 0x12ac0aa811d08ee 0x19ec0bb46af82ee 0x17fc35286e282ef 0x1abc2558177024e)) (q (w 0x17fc093811c82ef 0x434275881a8957 0x108c27e818d08a6 0x253c15f418d9022) (w 0x58c13580410e12 0x1a961c0811304a2 0x1abe15f80370569 0x161c2ea87870319))) (q (q (w 0x141c33386f30ce2 0x169c1ea86a50d66 0x141c33386f30ce2 0x6ac23b84fd0932) (w 0x63636f86ab0396 0x12d414b83fd0619 0x12b400584cb059e 0x1acc22580bd0936)) (q (w 0x195c0e5894f08f6 0x1c2419f85070cda 0x63413e88cf099a 0x1aac0d583d50702) (w 0x1a8a0c6c6e308ee 0xa341b441ab84f6 0x32c42f878a84f7 0x93c05d8452861b)))) (q (q (q (w 0x1dd418643fd87c6 0x114e0bb86d68897 0x1a82132c57104c9 0x1754359844b07fa) (w 0x199c37986710b0e 0x141c332878f0df2 0x112c1c0864487fb 0x9941fe84eb0d66)) (q (w 0x1be433885870baa 0x1e3c21189cf08a6 0x9962b885070cca 0x1a84084c10911dd) (w 0x19d418683810d22 0x254410983eb0286 0x161c2e385d50eea 0x19943c786f90ce2))) (q (q (w 0x114c132850707aa 0x1332132c6df0ae2 0xc41b343fd8132 0x11140e3849b0996) (w 0xd744be81ab065e 0x21b404c809d014e 0x1c54108827d092a 0x1be433885c703b2)) (q (w 0x141c33686570cca 0x55432f869707c6 0x2ec4be403182ee 0xa1c186869707c6) (w 0x1dd413e84550842 0x1be433885870baa 0x49c28386650f1e 0x11dc0bb80310d5a))))) (q (q (q (q (w 0xf541fe886c8063 0x11dc0c682650062 0x19a418640318dc6 0x9960e68692831b) (w 0xc32197c11d0061 0x175406784c90ac6 0x1be433885870b8e 0x1a5a1aec5010cca)) (q (w 0x13f4197835d05f6 0x5de0bb847d02ee 0x13bc272848f12b9 0x150441e820685f7) (w 0x3140a7824686bb 0x13bc19e827706ba 0x190427284eb09e6 0x20441c083d5105e))) (q (q (w 0xc428386710b0e 0x3120a7c177065e 0x24f41c0882f05f6 0xc40bb814f0d4e) (w 0x253c14e82b4818b 0x225c38480b50016 0x4b422983d50702 0x111425584af065e)) (q (w 0x109c2ff827d090e 0x1e62018c031018a 0xb9c1ae40c58ba6 0xd7c27584f311f2) (w 0x12c4127850d10ae 0x1ffa0a7c3e30176 0x232402d41778be2 0xbee245846285cf)))) (q (q (q (w 0x1062197c1391371 0x14ba1aec3f7078e 0xff62e6849d0e06 0x112e24e847f0995) (w 0xab417187930015 0x233c1714453923a 0x94a22ac3c90a3e 0x138c29f897b08a6)) (q (w 0x37406f893f06da 0x147c165834101e2 0xf2420b841b020a 0x1af419e845488a7) (w 0x3a422986c888f7 0x114e1e4841708f6 0xf2417187530f05 0x1154360447b8a3e))) (q (q (w 0x2b4171878309ca 0x105c28f845308f6 0x264429f40ad8792 0x3a40188687039e) (w 0x2a229c3c90a3e 0x24fc2fb8455825a 0x24741b682a7055a 0xab62c88688854f)) (q (w 0x2b422982e3054e 0x3741148417020e 0x41406f825301e2 0x14fc29d81990836) (w 0xab206fc51f0792 0x14fc11480df0682 0x41c05684530a3e 0x972056c3c90836)))))) (q (q (q (q (q (w 0xa4c1b540df836e 0x1072078c3f906f6 0x2b20dbc37b07f2 0x3c06540ad87ea) (w 0xa34136400f819e 0x1dc2054253828a 0x25442be861d019e 0x3c3e280ce80ef)) (q (w 0x171c2c388550426 0xfbc16388a70c52 0x6fc2db85b100ee 0x98c133823d045e) (w 0xb43d3407791ae 0xfbc00780cf114e 0x160439e88550426 0x173c2e986fb12a2))) (q (q (w 0x1de46b80770b96 0x6fe3bc868d0b6d 0x150a12ec6a304c1 0x121423142618a96) (w 0x43a149c4f7084e 0xe9c163410f8482 0xb4017845a854f 0x1214224402d819e)) (q (w 0xab60ec87d0805f 0x1d820acc3bf02b1 0xf6c48f42e38472 0x116404b84568683) (w 0xed42d8886a812f 0xf6e1d388b68793 0x1e5a20ec55506cd 0x9a21f3c3bf07ce)))) (q (q (q (w 0x8f43514453839e 0x156222cc27508af 0x130222dc09f0152 0x118e2348463036a) (w 0x54223dc37906b5 0x12443db447d8916 0x12ae3a4835a8933 0xd5a23ec4f708f9)) (q (w 0x161c18644af870a 0x258c3db450d8baa 0x2ba29fc2b50a77 0x19c42ea8423139e) (w 0x12057c6650f1e 0x1822a1c8550e2a 0x1fa030c423139e 0x107437b407f80a2))) (q (q (w 0x2164226441d8662 0x127436f827d057e 0x1c0c3dd852f0936 0x11e43d585cd0b9e) (w 0x155635583870396 0x155406083fd0f55 0xb3c11f82950dc6 0xf1c1e986a1129e)) (q (w 0xff635583a307ae 0x8fc29787290f55 0x122c14a88c08aab 0x1dc4381854c8b23) (w 0xc8c19482ce8a9b 0xca61d886e68647 0xfbc13845f181d2 0x7841d6845d08a2))))) (q (q (w 0xfbc4a342718136 0x174c43e8799065e 0x8ec37d86f90b46 0x15f42c18585045a) (w 0x11fc0e580cb08ba 0xcf416f80c6845b 0xd641af801f09de 0xedc138822d0132)) (q (w 0x53c0e586a10752 0x1b7c1d181a70916 0xc437283850d56 0x8b62f886c10dce) (w 0x9c61c1843f0c95 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398051893),(2,25389360799403214108672004),(3,1040455223477985427),(7,2293765),(11,544988887400505429),(14,136904701436071),(15,9187519001181854236820),(16,125355601207437),(18,108312298430598),(20,623991905946860888497117528197),(22,13209129821853220356103),(23,9187519006130528878756),(24,139102516093015),(29,1121518367436087431),(39,1040449722765156487),(45,1026920227353051177),(46,127008694296791),(47,16040730798),(48,13209309965838315200559),(51,1216014784571498502),(57,131401304367238),(58,108211847831768195333365839),(59,563003285574238225),(63,936836693155217543),(67,66527433515093),(68,1932092070642745363),(74,117661972979867),(75,886463599641382996314285588558),(80,307037240588845604125337100294),(86,9445872500154771898583),(87,13909313462569875767343),(96,16712015972),(98,1927590123772936221),(99,9187550532977523703905),(104,153934379515921),(105,120960709206164),(107,8191210140627708829838),(111,16040583354),(113,1441203012210237461),(114,18790719507),(116,16979255381),(117,7564052382712339865754),(119,27448000561),(120,1108009217821393103),(121,76170886956420411942215844),(122,21542658055),(124,1076487318427402390),(125,123709890871453),(127,224851335888900),(132,8302034753247350333585),(135,11363757328498919055401),(142,139103724535895),(143,1013430876934627488),(152,1049447026616762533),(157,6003848288856504240121924827627524),(160,224306815295565),(163,136904701550776),(167,77682819084262887344480413),(168,74357498236005667501834374),(169,126455716831366),(172,562997787881611284),(173,267426484283635801780595769380),(175,563016480854622267),(186,56631359103055),(187,31435797858561011438977065),(188,216057927548972),(196,1657381842846064677),(197,13577299091387939422253),(198,103374964889527790502002717),(205,16913375373),(206,15435898981),(207,153937332477957),(209,563016480653590596),(211,140754200355029),(212,1711436585126035507),(213,93695551333167212475334660),(215,92367097618517),(216,4161142822),(217,139103053717710),(219,1153045214095073440),(222,21475221545),(223,14611532850166615474222),(225,175924880678941),(226,544992733543374865),(234,574472188275655020331473928328),(238,29139474219027),(262,170431214927919),(266,563003285440184340),(269,16644513845),(270,14429642884),(272,18790817799),(273,12618969216239284682759),(275,1139540463332327612),(278,571997213600041748462840815703),(281,1711436584052023325),(291,139100905971886),(292,139100905914525),(294,1878069770868924493),(296,13134545706772720951337),(297,57181517570055),(298,1135011021691650204),(302,1819487238162350124),(304,9335169523762027266236),(306,1333122667058069521),(310,468430991934406694),(311,10920936388788704559140),(312,9445872513349314060436),(314,27114602556),(317,1540287703718486023),(322,8560320698775009263749),(323,1612345848116297775),(328,12027628455864977121286),(329,1121527164602982598),(336,810733704968315012),(337,130857387729111),(339,15053106167432971141196),(340,767553956336838364962102591492),(342,34088887427092),(352,29140413874196),(354,175925887344657),(355,224306412503116),(367,131406270963909),(369,563016477431971876),(370,1837521980522930254),(371,75263565199724204981403689),(374,1121518367436087446),(375,1139536613564719249),(377,107604728590813167058591749),(381,9187586565073077551302),(382,1657381843852976176),(383,70126184012817578937352326),(384,1121523315976626344),(386,1035950524204638342),(387,16040648878),(389,140754200355041),(390,1441305815473692678),(401,123709689569425),(404,138544975421525),(407,2140020493476518051844),(410,6896328780477671077391603794493444),(416,8302034751047588905117),(419,1139547610023649464),(425,1531279404817883141),(430,8302021240249244057760),(433,517285694615733382684052593837633083973714),(438,999917878962077846),(441,123709488226454),(442,9076798001593970114695),(460,15790975927630359339028),(462,8560262142083242008711),(463,70126220933327874010955926),(478,1040457421158785193),(480,29017651170518961356374044),(481,4612176960270029504558),(482,37480131907821365579317276),(484,2535541388934704836591511570579460),(488,18858000422),(492,9445872500154570481824),(493,1711436585126076507),(495,1139529467276443853),(498,77380587498748243787415740),(499,37783396443444093938540564),(504,188022797295635),(510,75263934301256464416964733),(513,4612172460519632535612),(526,391859901523525685),(530,85768417288277),(534,86322065752196),(541,8120664105),(549,13577366648683569217577),(553,21475328017),(554,1031423831544316038),(555,222109737934909),(556,222122824671295),(557,222656809050118),(558,4026925076),(559,1121531562716471480),(561,9076843046387410649286),(562,193520556679197),(563,1071984270166769830),(565,1400676115739484201),(566,222122823983133),(573,9187446939739324186772),(574,9187519004479382159494),(580,1135006070466060309),(588,9298280535366078922948),(592,8120680495),(596,2621487),(597,7969952822025031458920),(599,1121517267790217412),(600,1139527816062607517),(609,208915598770235),(612,991279),(614,1031448024491663508),(620,93700827863180148450312242),(623,1544801748974714930),(630,1139547610023633080),(639,153934379589637),(642,468430991934406697),(646,238047354658822),(654,1860055372158091323),(656,4095641104608263618604),(657,9076816018191502762162),(660,10847144917140509089798),(664,75264709141079201391853767),(665,9335174032859749687509),(666,544992736026787920),(669,9298203974172413665476),(670,959375034069352613),(671,76170886956420413217358020),(673,93694850352376715713495044),(678,15385147558008749203492),(679,8117414155483744444556),(680,216055242866692),(681,175930249445405),(682,563009333223563293),(683,544991635843751976),(684,222652312633348),(685,1032478566607428176024844279885),(686,3514711),(687,15385147558008749203476),(688,68725651447861),(689,1540401502701559815),(690,1445714860993806384),(691,9445872501804106473676),(692,224855832305670),(694,3252489),(695,3350793),(696,126459139006569),(697,3318031),(698,3547409),(699,213858904293420),(700,213861052039244),(701,127008492937429),(704,3449113),(706,3514649),(707,3547417),(708,3318043),(709,1139529467276009619),(710,13208337187768711561257),(712,616563963442890313427863593164),(713,125352446451797),(714,2891796),(716,1031444175731146949),(717,30829305680793252013326340),(720,2892073),(721,3481897),(723,3547433),(724,216060075294796),(725,3689691127350883926025),(726,1121523864994226360),(727,222105241501740),(728,224854020571180),(730,32988906012692),(731,217707194990636),(734,3547445),(735,9445872500154973225117),(737,1026919682362613909),(739,3547447),(740,66527433293872),(746,3547457),(747,3252549),(748,1035926878462746676),(749,3252551),(750,3318085),(753,8117540287062857785477),(754,3318087),(755,1657384043480211527),(756,222657145061452),(757,1878068121400131634),(758,10367556615365907464228),(759,423386197755600925),(760,53332555784277),(761,1121523315103924392),(763,1112516666678870180),(765,1153045214162182304),(766,18790817809),(767,127008962683044),(768,1612345298226110505),(770,1153060607123431581),(773,8560050448707338248231),(775,74357498236005664011919492),(776,563016479982395452),(778,10469679125),(779,544994935452770340),(780,846844682385747892728970231812),(781,1153058408100200617),(784,169330495365156),(785,3984965147614998298672),(786,436899746759016496),(787,68726255165481),(789,11843372695856515293204),(790,37782363340203724858834988),(791,170979897262150),(792,37782916823603376103587876),(793,3481957),(794,9187586560124268249257),(796,8560329696627408642214),(798,33249445004553216239992870),(799,846781818058660489623374995460),(803,139104932913377),(804,9445872513899271258316),(807,13208337187768913027151),(810,9445746394417134698656),(811,3481969),(812,9076843046387409543207),(814,1860053722890649650),(816,193520556802065),(817,31133160660864922755940356),(820,1540401515654209543),(821,77379554476576516559077533),(825,990912329042010308),(828,13577299091390355341329),(829,15301812329),(830,1400674465532780564),(832,1044961020786016365),(834,1135032458745421929),(838,208915598639163),(839,2433032),(844,27114602525),(849,27112497196),(852,8560302678877800636552),(855,1044953874766004359),(856,70126110225840185325715588),(860,1108004270019068039),(874,21475344401),(877,136354743525417),(878,3023169),(884,70126147159862928817135752),(886,188022797295701),(887,9076843046387410083975),(888,53332153114677),(889,3416421),(890,3023205),(891,169330495422517),(892,3383639),(893,3383607),(894,4161060872),(895,4161183764),(896,463926290513469460),(897,3416445),(898,169333179981877),(899,1121523316177813670),(900,1139531116745236676),(901,188022797295667),(902,959353042293014660),(903,74357239914028594649227462),(904,1130524467246309524),(905,139102651064525),(907,153937332379656),(908,972894631594459269),(909,972894631594729605),(910,1387141674136125469),(911,20669964317),(912,4026925064),(913,9187586561773535666345),(914,14631444625),(915,1607818055877165076),(917,427891448395448396),(918,4026966036),(919,3121461),(920,9076843046387410321519),(921,7932847631706153353351),(922,1657384043480358929),(923,3416405),(924,8560118009301034123409),(925,9076843046387410722982),(926,3514721),(927,279256165802983460),(928,1040450275608510614),(929,9445872497403912134830),(930,1013428677710069965),(931,122060287959175),(933,4161241141),(934,1112492474403037332),(935,990910679573176468),(936,169328347742228),(937,16712130646),(938,3320765255823988736044),(939,434205),(940,117110136283270),(941,1121531561642492073),(942,118210855846020),(943,8120664112),(945,12987949033104435953693),(946,3984965147611575386129),(947,9445872513898734067869),(948,1783478785128718412),(949,9335025395928627650708),(950,121510330744989),(951,8818588621107260407944),(952,3416373),(953,1711436586065633340),(954,13209409045030117236743),(955,7969952822025031950483),(956,1711543788650594349),(957,270245118056202276),(959,3514709),(960,21476212796),(961,1153058410315161825),(964,37782769240641937905057845),(966,544983389372448788),(967,3383655),(968,123709689569486),(969,1044961022799421573),(970,1837662168523980829),(972,1441201364016922653),(973,972894631594852445),(974,1139538264443338957),(975,1391681012522254396),(976,1711436584656273468),(977,3763487110841554223108),(978,972894631258988692),(979,3320765255821304053764),(980,1445688469291941908),(981,21475328041),(982,47834460635156),(983,9076770979995400183955),(984,5213205740155634508889185093828756),(985,1044961022799683748),(986,224306882363473),(987,9298203974172413624516),(988,169328817643556),(989,3449129),(990,1747442840008957956),(991,3689754181594427990020),(992,940942028867007175288410308644),(993,139102919516317),(995,74357498236005667501695111),(996,11275280489),(997,188572754493532),(998,436900847076171858),(999,1387177408264028180),(1000,279256165802983444),(1001,1711436586065690677),(1002,1153058410315186389),(1003,563017030878797872),(1004,93700827863180148449271858),(1006,208915598884909),(1007,126035128849273411609469005),(1008,193520556818449),(1009,68725986992181),(1010,218254266122244),(1011,940942028867007175288410570820),(1012,1153045214430691535),(1013,563009333223620637),(1014,15385147560759206117436),(1015,12987949033104637280285),(1016,3800484180132679155720),(1017,557139516457641665558668968084),(1018,224853684822022),(1019,13208337187768912887849),(1020,47834460618781),(1021,1121523315305283753),(1022,175929175973948),(1025,114861087508177387602452557),(1026,50583239802900),(1027,9224480046622621188243),(1028,17249042529),(1029,1121531562515169464),(1030,31435871780660140451610662),(1031,4161142804),(1034,1121531562649387192),(1035,136904701649080),(1038,1035945576267300947),(1039,13577290084191100600337),(1040,1022420481855627428),(1041,1022418282630906004),(1042,9664077865),(1043,8389361709),(1044,8560329700476370092167),(1045,13208413748962578186278),(1046,1071978770998018193),(1048,8120680496),(1049,563005485268566057),(1050,18791063559),(1051,126035128867289459990429732),(1052,486445940870971409),(1053,1044953874766020741),(1055,7969930302377627287687),(1056,118207634522244),(1058,14021056788617746849869),(1059,16644513833),(1061,3023129),(1062,118209647976595),(1063,3547144),(1064,3547156),(1066,20804255763),(1069,1153058409375654072),(1070,14967038156),(1071,222653050953734),(1072,7674638256169058181253),(1073,193520556802125),(1074,13135108660576849248292),(1075,1585335794821406800),(1078,8121024532),(1079,8121024520),(1080,940932357460450251106844975108),(1081,13134568226422474448964),(1083,77380587498732848476881044),(1087,127008023158934),(1089,1121526065091354820),(1090,623989487689483388551901184148),(1091,544991083806138388),(1092,179776191578188),(1093,53332622835720),(1094,222105241526313),(1095,9076770979996407218326),(1098,972895730703843460),(1100,75263749797764388233715860),(1101,8560329700476840444040),(1103,1576312102623821902),(1104,1121517267924459668),(1105,468400752277372936),(1106,1585335794821480533),(1107,1585335794821341201),(1108,1585335794821480477),(1109,9187523510828929777860),(1111,119861197504711),(1112,999917878961578119),(1113,118211795656837),(1114,1044953874564259973),(1117,1108004270019068111),(1118,70125741290960360200872072),(1121,136904701567160),(1122,125908847091925),(1124,136904567349432),(1126,1031445275444158674),(1127,1031448024491663570),(1129,1603340847884836900),(1130,436900847076204631),(1131,68725987041367),(1132,1531276106215890964),(1133,66526292648006),(1136,9224493560170953719986),(1137,169328817643540),(1140,990910679573217413),(1141,29058834461),(1142,990910679572783237),(1144,1031443076219551892),(1145,70126147096801536703266948),(1147,8560329700476840345736),(1148,9335178530960543547549),(1149,1062977070777933988),(1151,9076770979996205965462),(1152,227055460081702),(1153,1153058409375654104),(1154,140754200355032),(1155,9335174021313602404500),(1156,972894631594926228),(1158,4161241138),(1159,1153058410315161816),(1161,136903627808903),(1164,1153060607593439420),(1165,118761685901447),(1166,15101255815),(1168,2302073),(1170,990910679572709523),(1171,1031443076219043987),(1175,175930249388061),(1176,138554371571901),(1178,1711436585126035509),(1179,12416516149),(1180,17248813181),(1181,1121523316177952936),(1183,9076798003793396162710),(1184,175930249560117),(1185,71637415128356456358346950),(1186,18791178293),(1190,9445854497302006997205),(1191,15101280465),(1192,227055460081726),(1194,188022327394323),(1195,1121517267790217364),(1197,125908511531156),(1199,27917778985),(1200,25233924137),(1202,193520556744781),(1203,1139528917520195732),(1204,257522057164172478927826354196),(1206,188022998655063),(1208,432397797070323788),(1210,20804059155),(1214,1022438075987951764),(1217,382840057213919282),(1218,1475820599486753849348),(1219,16712130662),(1220,222122824138793),(1221,3763541157889266212870),(1223,10920940892388331929617),(1227,10773132750418941878293),(1229,224854221955118),(1231,17531343052985563626119172),(1232,1711436585126027349),(1233,1711436585125773371),(1234,1112492474403037348),(1236,6912720937),(1238,1531274456680013892),(1240,6287802010311490584249486452891652),(1241,767553956336851877960142389269),(1243,1531292598890307652),(1245,1657384043480219689),(1246,1711436585126060123),(1247,1837662170403053662),(1250,1787968085936906244),(1252,792361416460549914280184561668),(1254,240189082819664412155060797484),(1255,13208337187768711503919),(1256,13577272056596035665965),(1257,153934379515911),(1259,807226369962101599172454383657),(1260,3088404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc1c280ab0d81 0x18cc33f87a0875b 0x1b9c2388423086e 0x8a41d1853904d6) (w 0x13943a6835906b6 0x1b8c24b85150a2e 0x10fe36f82170ff6 0x32a0cec7fb0339)) (q (w 0x1146211849d0bda 0x161c2e986290ec5 0x1b5c0ba80cb0b0a 0x1d4c22886e709da) (w 0x1fec371810d0eb6 0x26405d86a1033a 0x1b7c10b810d087e 0x1acc3608385024e))) (q (q (w 0x7e40a3419d8dca 0x4c41ad443f8dca 0x1146289851709ca 0x1fcc29e83fd056d) (w 0x99402086910656 0x72c2e787bb02c6 0x13b437384790f56 0x996355810d0706)) (q (w 0x14f41af85390a91 0x7e40ff81f704ca 0x1b8c1c282290326 0x11420fbc6e5087e) (w 0x7e40ff81f7070a 0x58a0fbc6e50326 0xed420641638d1e 0x100401d800a83ff)))) (q (q (q (w 0xe5c4428599109a 0x10f428784f50f62 0x4ac096835b0262 0x1d4c02d88a10676) (w 0x4c620286ab0d9a 0x99a132c0410579 0xc542e685e908b2 0x127431188370622)) (q (w 0x1a442a786a0872f 0xe5c3b2823f0746 0x1b7c010849d1066 0x8635581cb021a) (w 0x11bc010842b0181 0x1b9c46b88090a1e 0xe5e0fa81fd0262 0x1aac23c88f10041))) (q (q (w 0x235c1cb898709ca 0x7d40fe81310dce 0x226429b84448043 0x69c095827d084e) (w 0xfbc3cc43978916 0x18a4204846507da 0x10f62c285870ba6 0x1cf420484650ed1)) (q (w 0x217c3f2846d0ba6 0x12421e80cb0136 0x11fc3508163008a 0xe5c36f814f045a) (w 0x1aac08681a70396 0x1fbc002422d8a4e 0x17444ba83ed0196 0x1bec48085850e7a))))) (q (q (q (q (w 0x1242ce85a50b46 0x5d4129816302ba 0xe5e09f84790396 0x4c4010822d0dc6) (w 0x1aac08681f503fa 0x8636086b3070a 0x1b041cb81470dc5 0x1b32098c6ab0dca)) (q (w 0x1aac086813105ce 0x1acc0ce81f70042 0x56a010c6c10dca 0x1b8c098c13f0846) (w 0x11bc0608817093a 0x8fc2e887aa828f 0x51a116c6a10b46 0x1aac27686e70396))) (q (q (w 0x1b9c24e8130828f 0xc2c37182710396 0x51c0fe850b0182 0x51e355810d08de) (w 0x1b7c3f8894f04c9 0x1b9c13583c707fa 0x241c1ad835911e2 0x99635584e5130e)) (q (w 0xf5c173c5550d41 0xcf44a7430b8746 0xc2c1cbc359003e 0x11fc24e81310dc6) (w 0xff415a430b8396 0x1b7c266827d082a 0x14cc4a686e70616 0x1aac08681fd04ca)))) (q (q (q (w 0x72c116815c84cb 0x1d3409f84790176 0x13b428a86e7130e 0x51c355810d04ca) (w 0x7dc01086d7070a 0x1b0437286b3033a 0x9c22081328043 0x57613e8132828f)) (q (w 0x7cc3b885cd0f01 0x1a840518237021a 0x8e42a6895e833b 0x4340ce83e30dce) (w 0x5720cec3a30d56 0xd7a0aec35711d2 0x51e0a384910b86 0x23ca0fbc0270bc5))) (q (q (w 0x4cc0ae814704fa 0x1b940f3819d03ee 0x9ba099c6e5070a 0x8e439f41478396) (w 0x67604c82c082bb 0x32c007809d0355 0x17042bf86830ef2 0x1ee42a685bd0b9a)) (q (w 0x1dac373823902ba 0xd641d181d9021a 0x11c44b4415d89ca 0x28c47886df0846) (w 0xd6c135815d0d42 0x6740ec84e5021a 0x261c0ec861b0a12 0x125c3ea40a3821a)))))) (q (q (q (q (q (w 0x1ba409a40a38146 0xe820aec6d70706 0x1464005833d01ba 0x1a420a84110646) (w 0x1b7c03e80850ee6 0x41c0ae8123032a 0x173434184530d22 0x59c3dc87710b7a)) (q (w 0x79c086816b02d2 0x1b5c2a286e70472 0x135c3b9407d8146 0x18cc2de867f03da) (w 0x48e24e88d30c6e 0x4dc0dd87390d21 0x1734108826908a6 0x1ee42d987710df6))) (q (q (w 0x48c36f849303b2 0x1b5c1c187fb0dc6 0x1a0c49a415d8472 0x1b7c1d185bd093a) (w 0x1f409481f70f72 0x1514373823902ba 0x28c08686d70706 0x32c4d886e280fb)) (q (w 0x16cc37d81e7023a 0x5760ec85bb0b0a 0x9ca0b3c33b08f5 0x131c20587690bae) (w 0x234c0b5c437093e 0x474371842308e2 0x9c01181670d9a 0x18cc0f3810d001a)))) (q (q (q (w 0x15242dd873d0b72 0x4cc051807d080a 0x3636086e50042 0x11c446982f302d5) (w 0x79c08e86e30846 0x1cf42c285b90c66 0x1e6c20641678b76 0x234c21b84c704d6)) (q (w 0x16e4319842308e2 0x1e520b5c5bb0e7a 0x16c435082ed07d6 0x2c12c858b0186) (w 0x1cf40b586e3009e 0xde40e381c10b76 0x340b386cd0676 0x9a413184530d22))) (q (q (w 0x15243b885cd021a 0x4cc051807d080a 0x3636086e50042 0x7dc2c586b90015) (w 0xf8c1bc833b09f2 0x273c179815c809f 0x1b8c133842308e2 0x13c366811d02ce)) (q (w 0x8dc11582350d42 0x79c0868549001a 0x4cc03e84050146 0x8436f86c10dca) (w 0x16e431985b30f1e 0x1dc42e685bb0b0a 0x1a841d6876a801b 0x8e411b80990dce))))) (q (q (q (q (w 0x79c0ec87b903e2 0x23e4350404f821a 0x1ee411c82370dce 0x65c0c9804f09d6) (w 0x13e0f3810d026a 0x1a841d683e306bd 0x7c411c82370dce 0x8c0f381d90f72)) (q (w 0x434006804f004e 0x3636086e50042 0x15440d5856b1391 0x3c04e85630b36) (w 0x8e10880cb019e 0x1bec37c85850b9a 0x1ee42d985bb0ee2 0x874366874b04b6))) (q (q (w 0x764011404f83b2 0x16142d986f90df6 0x98c13481a10b76 0x8e3dc87710b9a) (w 0x16641ab82e1057d 0x5a420083ff059e 0xde419d85ad05da 0x43402780230d9a)) (q (w 0x34094849302aa 0x1b9436080210266 0x13e0ce83588047 0x23e4221819d06bd) (w 0x764086804f09d6 0x1b9c350838507c6 0x8c1148239046e 0x1b0401086e5001a)))) (q (q (q (w 0x2644ec8503001b 0x542010c6c112b6 0xa7c38740238f8e 0x15c4280404f89f6) (w 0x10dc37986670e82 0x1d0437185710846 0x9ac36f833b021a 0x841bb8027043a)) (q (w 0x25a2013c00d0d82 0xcec255407d8846 0x3401080270cf6 0x8636083770d82) (w 0xcba013c33f0eed 0x43c04e80a70462 0x16f410887510f72 0x262a051c1d90b8e))) (q (q (w 0x1da418e410f85f2 0x12ec26584cf0946 0x17942ed864d0bea 0x4fc0ab82f913ae) (w 0xce44ba81a506ce 0x114002854307e2 0x171c264850d0092 0x195c33286f90b4e)) (q (w 0x88443785fd0cda 0x28c28186710b0e 0xc437385030ce2 0x3401086cd0d82) (w 0x1f24006886d021a 0x2192051c00d02aa 0x14ac35984d3024e 0xb8a099c10d0f72))))))) (q (q (q (q (q (q (w 0x19a4294413583b2 0x96410881790b2e 0x12820a8c20f04b6 0x8f42f487550d46) (w 0x14ac21c89bd05b2 0x199c38186f30352 0x4d435981270dbe 0x135c05186ab021a)) (q (w 0xd9c17c81df09b6 0x199437c870b09ba 0x1b0401886e70a06 0x55e00680210d9a) (w 0x4d435981270cf5 0x1b3436080310dce 0x1aac086800d0042 0x127436f415d8146))) (q (q (w 0x1b9c09a86b3024e 0x3401086cd0062 0x1b0405186ab021a 0x185c11e815082cf) (w 0x161c2e381670266 0x1c0c37986710b7a 0x140c33286f90cce 0x4d435981270dbe)) (q (w 0x1b3436080310dce 0x1aac086800d0042 0x55a099c15d0146 0x49c36f8133093a) (w 0x28c35581350d66 0x1b0401886e7021a 0x3600680210d9a 0xba010c11300f9)))) (q (q (q (w 0xffc2cc402f884e 0x28e1e7835880fb 0x4ce19f80b506b1 0x109c4c385310525) (w 0xb2416683e882a3 0xb24181859082af 0xda20aec2fb08c6 0x59e37c89010cb2)) (q (w 0x15520b5c3fb0835 0x11c44394179877e 0x7344c74193893a 0xdbc1cd84f4832b) (w 0x1032047c08b011e 0x2484067419d8b2a 0x6a6158835e834b 0x23c413e84ef0931))) (q (q (w 0x108c0d141ab870a 0x7b6020884e8383 0x109c24381b508d1 0x12fc26084fb0532) (w 0xbb4045800a83ef 0x941d0403b8076 0x1a4040402586ae 0x23a401d88a080d3)) (q (w 0x39a01dc33b06f2 0xd0c3d783710126 0x11a4155802e8103 0x109c248816502d2) (w 0xc9c03f409389ee 0x39e009827280ff 0x81a0b4c3450a45 0x66609584470332))))) (q (q (q (q (w 0x8b622a82850015 0x2c605880b70015 0x5f6183817d0a49 0x14bc0d082d70ea9) (w 0x1de4346826904c6 0x19c42e385628343 0x1f92118c6650df2 0x542132c4ff0442)) (q (w 0x18bc1094151890a 0x113c0a8426f8662 0xa161c0874482a3 0x82138c54504e1) (w 0x2740ee402188ea 0x4c623a813083bb 0x5720acc0a502b1 0x11cc016415d89ee))) (q (q (w 0xa4e23b86e0805b 0x161c06685ab11b5 0x1cdc1a682d90ce2 0x1e3419885030cce) (w 0xc17c87be8583 0x1be446d82c10dda 0x1862001c5030cca 0x2a404f819903ae)) (q (w 0x9e44ec84b30132 0x11bc09383bd088e 0x199437c86710b8e 0x1a14149842708ee) (w 0x2762149c08701d2 0x3a428182930912 0xb6421880028527 0x158430881f30f1a)))) (q (q (q (w 0x16f404382390156 0x6bc14985030ce2 0x27c41a87a283e7 0x19c42c389d90152) (w 0x199437c86ed05f2 0xb0646d844f0a06 0xbe41dd83ab12e1 0x11bc198809906c6)) (q (w 0x199c3818737010e 0x199437c86ed11b6 0xa164c1270a06 0x1e341a688d905b2) (w 0x1bb416085d90592 0x1cdc1988087080a 0x140c33286f90cce 0x10ac0f981af0526))) (q (q (w 0x118440340038b26 0xb120d7c29d0016 0x5ec12a41f3847a 0x146c1c5852c82f7) (w 0x12f402f82b484ab 0x17e24580c7052a 0x1c72063c1810869 0xa0422442438486)) (q (w 0x121c39d4293890e 0x1fa160c4fb084e 0x2cc492407f80ca 0xd9c0878364858b) (w 0xb2610b87fa821f 0x22344c4845704cd 0x175411080cb08b6 0xc435d42cd8b0e)))))) (q (q (q (q (q (w 0x4140b542d781d2 0x5ae1be854507ba 0x842171c04b1145 0xf2c1d042ed88d6) (w 0xf1c46740d981b2 0x27c31f42f3867a 0xcc40cf80cb019e 0xc1e146880c85f7)) (q (w 0x18c2185c2970579 0x80c1028229021a 0x1ed40ff4203893a 0x26fc1f783ed058e) (w 0xc762bc87bc83ff 0xe72191c6f50865 0x122c4554327853a 0x1d542ee8870865f))) (q (q (w 0x24321a2c2d30b5e 0x16ba0efc22f03be 0xee4312436388b6 0xec44d64371847e) (w 0x6860d0840c8717 0x1fa1cec25b0aed 0x2e438c407f8206 0xbb609f82ec875b)) (q (w 0xbb21dec0ab0e01 0x247400542ed83b2 0x3661fb80d88797 0x19c21f4c3d30e9d) (w 0x1b021f8c50311d6 0xfa21fec6cd0006 0x6c00543e98702 0xb5e16b86c68037)))) (q (q (q (w 0x23da0b4c169059d 0xdf4056443186fe 0x135c3e944378a8a 0xda63e58368887b) (w 0x10fe47682c50015 0xe1405d83d7072d 0xdb42778022872f 0x8e14f83f9009e)) (q (w 0x1aca14fc05b0431 0x8f42d844418c4e 0x7be21e81ee8887 0x228221ec0ff03fd) (w 0xa640ae445187c6 0x1aca22ac48b06fe 0x189c365405b80b6 0x1bcc38187c088af))) (q (q (w 0x1d6410c4459893a 0x3a42a44461806e 0x85c246885b070e 0xe1c36b86f10d66) (w 0x88c087446b8d9a 0xeac37d86f90b0a 0x15842d985bb0776 0x8e419880ab0dee)) (q (w 0x1acc22780e90dce 0x11ac391810f8d9a 0x2052111c4f7091a 0x254470446b89ee) (w 0xbac350817d01da 0x14fc0cd81790596 0x7d40fc81fd0f6e 0xd24441802f0936))))) (q (q (q (q (w 0x1aac36680e90dce 0x109c235848b0446 0x7843d1402f82a2 0x67c1b382f90fb2) (w 0x161c37c816713a6 0x19f41a786030bf2 0x1dba04ac331089e 0x1c1c23e81b5006a)) (q (w 0x41407e40ed884e 0xe6c1d881b90dae 0x6bc06f834b02fe 0x5a406d87370332) (w 0x2c167860703ca 0xa2414e829506ce 0x1a8404a809901da 0xbc13582790ff2))) (q (q (w 0x10ac21381510f26 0x3a4373833109ee 0x122c36682230d56 0x2560e5844a805f) (w 0x1b9c2f8868d0599 0x181c381860d01d2 0x25400e873081b7 0x13dc304865702ba)) (q (w 0x1b3407486e70692 0x1b7c24582230d56 0xd9c144815c803b 0x1b341988349003a) (w 0x26844b8401d8916 0x194c06fc703049a 0x152424e8095080a 0x1aac07486e7096a)))) (q (q (q (w 0x1b3419883650446 0xcc406f836481db 0x37e07486e7093a 0x84c4eb85e50d45) (w 0x44406f85c10b3e 0x11fc0e5840502b6 0x3a43738549093a 0x4dc198836505f2)) (q (w 0xd9417c80ed08ce 0x88c3558331089e 0x37e144848b0d9a 0x179c4d0888913ad) (w 0x195c24e847f0396 0x18242d38703049a 0x113c06f860d0c0e 0x88c35580e90dce))) (q (q (w 0x1b7c24589030d9a 0x37e017801d0842 0xd1412d813904dd 0x130c219811105ee) (w 0x11fc04a84351376 0x1c0c32b819f093a 0x181c30485870de6 0x108406f83670c1a)) (q (w 0xcc401786df003a 0x1aac36680e90dce 0x36c36b401d8446 0x741988367070e) (w 0xbe36682230d56 0x1de443388450ea9 0x1c0c314825b04b2 0x4f407a86fd0e6e)))))))) (q (q (q (q (q (q (q (w 0x1e8c31f857f0b0e 0xbe4054809f05f6 0x1f3440288d701b6 0x113c1c386d70be2) (w 0x1aac07486e70662 0x7401786cd0446 0x7643e7401d821e 0xc3c4a18540805f)) (q (w 0x102420582290746 0x161c3b886290dee 0xdac1f589450afe 0x115427484ef0a92) (w 0xa64245834909ee 0xdfc16486b3080a 0x741bf8905003a 0x14c003800a812b))) (q (q (w 0x1744a7883b057a 0xdfc24580950dae 0x1a8204ac01d0532 0xcc00581790102) (w 0x20ec15e849d05d2 0x104437382cf065e 0x191c011840f0826 0x1aac36f848b00ba)) (q (w 0x13bc1b58741120a 0x13dc1bf80950602 0x1aaa011c01d0532 0x230c01186d7053e) (w 0x8e00e8361012a 0xb04049814b0edd 0x8c0a8880b1276 0x74245837f0532)))) (q (q (q (w 0x9fc10e401d89ee 0x1b0443f848b0862 0xe541674023803a 0x1ebc18483591212) (w 0x15c0b2800b08ce 0xcec14c802300a6 0x13dc245845f0af6 0x8e00e86c1070a)) (q (w 0xe541e3810b01f9 0x42c07b4081879e 0xb141d082a107ee 0xcfc06e808112ae) (w 0xb3c18481008103 0xb1413b82a1011a 0x23619f835706b2 0x73c1eb87eb0d41))) (q (q (w 0x2341d18549093a 0x119c27480730102 0x342ff86df08d2 0x15c029800b02ca) (w 0x164348874b04ae 0x1b3408e86e70472 0xe1416486b30046 0x1b04245845f034e)) (q (w 0xe62039c4f7003a 0x2641d180c90b0a 0x1cc155835b095e 0x14c02b800b067e) (w 0x47437382390082 0xb2435980230d9a 0x1ce00e86c1070a 0x152414283c7059d))))) (q (q (q (q (w 0x1b3408e81a7052a 0xcfc1c282c90046 0x1522040c01d0d82 0x24e15e808d882a) (w 0x1b3408e81a70102 0xe14164848b0046 0x206039801d0d82 0x2c13f808d057d)) (q (w 0x69c0408093053a 0xb2401186cd023a 0x74360848b070a 0x253c2a4408180e6) (w 0x2c13f8673057e 0x1b3408e81a7053a 0x122c1c282c90046 0x204039801d0d82))) (q (q (w 0x53431c816c811b 0xaf415d827f0016 0xe14245800d011a 0x236039801d0d82) (w 0x1734108860b04d1 0x90c2d987710df6 0x20404682c50d42 0x474373823900e6)) (q (w 0x1acc0ec80230d9a 0x122c1c2800d0592 0x862011c01d0d82 0x72439040738266) (w 0xe5c17340818096 0x1b7c0d38549093a 0x8c355800d0bfe 0xe8c00e86c10dce)))) (q (q (q (w 0xe1401180730a72 0x69c27b848b08be 0x1b9c220801d0d82 0x8c35580730a72) (w 0xe1400685ff0dbe 0x69c27b848b08be 0x81a039c01d0d82 0x17ca046c1e5016a)) (q (w 0x34039808d0046 0x2a039c01d0d82 0x25a202ac05500a2 0x26ea046c1d90226) (w 0x150424d80cb1096 0x26404686b303f6 0x13a421083cd06b2 0x118c19e854908fe))) (q (q (w 0xc84392832b04d6 0xa7419382bb061e 0x122c22f81a7070a 0x342ff86df09ee) (w 0x8c355801d0d82 0xcac3848548811b 0x2c13f82bf0e4a 0xe140d3848b011a)) (q (w 0x236039801d0d82 0x24e1af80bd0431 0x105418783710dad 0x1a8416787090dce) (w 0x2c049876d05c2 0xafc15d829d052a 0x25635586910392 0xc0c233813705c5)))))) (q (q (q (q (q (w 0x17fc36f832d08fe 0x9dc35581c9001a 0x9fc005829d057a 0x13dc22f8023012a) (w 0xe142458073034e 0x234348801d0d82 0x108419189ba817b 0x1b9c231847f093a)) (q (w 0xc3c05e8647063e 0x9fc005829d057a 0x117c046809504d6 0x69c1c284f70916) (w 0x1b0400685ff0dbe 0x1cc01186ab003a 0x1054339894e811b 0x13bc3074095870a))) (q (q (w 0x122c22f84af0126 0x6a049c38509ee 0x13bc233835b006a 0xb84196805f0606) (w 0xac404a86d70126 0x122c1c281a7055e 0x23402a801d0d82 0x20201ac02300e6)) (q (w 0x86402fc2070452 0xad4230835b09e6 0x13dc245845f001a 0x1aac00e86c1070a) (w 0x23402a86910046 0x17a040c03500e6 0x864355800d06aa 0x1bbc278845f0046)))) (q (q (q (w 0x15434884f70916 0x1b04040827f0016 0x17e0468073003a 0x11fc36b849b103d) (w 0x154c37386470a82 0x160c2c286570ba6 0x7ec05d80c90d42 0x13a402f801f0132)) (q (w 0x9fc00586ef0432 0x1a440e480350102 0x1cc046804100aa 0x17fc36f80230d56) (w 0x3427b848b08be 0x1f9a00ec01d0d82 0x7e24e86f30e06 0x8e19d837906ad))) (q (q (w 0xaf201ac25903bd 0x10615d846705be 0x11442c580b90015 0x1ce19e80a280bf) (w 0xcb2040c6ef1051 0xad415d82e100a2 0xcc01c8040811b 0x10611f86948073)) (q (w 0x24e1f683a911a9 0x172c2be80e30195 0x28e0de85ae812b 0x1f4205ec45b0195) (w 0x1f8c35a40db8456 0x1e4420f40dd8d86 0x238a06fc0fb01b2 0x1aca071c52b0e5e))))) (q (q (q (q (w 0xb5429040ed842e 0x1e2207bc4cb09a2 0xdba07ec42308e2 0x16fa080c3430186) (w 0x1514287410b8a8a 0x47609f8146821f 0x23b209bc2590739 0x941ac413987c6)) (q (w 0x3c209ec51f079a 0x159a078c4f90676 0x19220a3c3cd0596 0x217c2d7414b919a) (w 0xc7c17982ce82a3 0x5141b1415b864a 0x21041b6415d8286 0x2ee05d86b282cb))) (q (q (w 0x100a0b3c2030d65 0x1aca0b4c3150946 0xc5c201416d83ca 0x92c359417d894e) (w 0x48609086b28333 0x1aca0cdc2010d65 0x81c359419f840a 0x6be10486b2834f)) (q (w 0x1aca05fc1e7017d 0x2d435940b7816e 0x6d60fd86b2816b 0x1aca0dcc1fd0d65) (w 0x78c3594125824a 0x72612286b2837b 0x1aca093c1270d65 0x4b4359412b8256)))) (q (q (q (w 0x4be0f3812e825b 0x1aca0efc24f0d65 0x91c35941e18ece 0x79641086b283c7) (w 0x1aca0fac8230d65 0x1c6c35941f9909a 0x7f643b86b283f7 0x1aca100c8b30d65)) (q (w 0x1d6435942038c0a 0x81e4d286b2840b 0x1aca104c4b10d65 0x79c00042118f26) (w 0x79e0f382a08003 0x1aca0a7c14f0d65 0x9c35941338266 0x85e11686b2804f))) (q (q (w 0x1aea058c0b10d65 0xa4a10cc6bd003a 0x3a43634223884e 0x173422942198432) (w 0x90e31587aa845b 0x268431687df0ea9 0x226a122c49d0e06 0x7240d3424786f6)) (q (w 0x41406b424b837a 0x93e0fc83ca81af 0x81410b84ef11e1 0x9c15a82bf006e) (w 0x7d60fa8448806f 0x48a102c22f0885 0x5a208bc241022e 0x1c0c0f74169876a))))))) (q (q (q (q (q (q (w 0x23b438641ef8ee2 0x90619d8284842f 0x79c1b98025059d 0xcec1bd84e111d2) (w 0x70437340258482 0xfd4012893e8383 0x4cc0458373059e 0x26120837b0012)) (q (w 0xcec1bd88e90015 0xf2a004c009123a 0x24059837b11da 0x2619d837b06b2) (w 0x1b7a012c28f0b19 0x30c1b9408b8382 0x241e983c7059e 0xadc458801a8187))) (q (q (w 0xcec13e88f10037 0x6e1aa801a8267 0x9ac099808b0dc9 0x6c371833b06b6) (w 0x22bc07883f9009e 0xcec1bd82cf129e 0x241e983c707aa 0x61406340098186)) (q (w 0x8cc00c899e8037 0x12743818837003e 0x13e07486e6803f 0x264045c4e7033d) (w 0x31e13580fc8187 0xb3a078c321107d 0x2cc49340fd867a 0x3c602880f08267)))) (q (q (q (w 0x2a0c2c2390485 0x7064ad8201016a 0x992119c8510cb5 0x1fd2072c58101ca) (w 0x9060ff80cb0442 0x69a121c94f0831 0x253c20b412b8256 0x13e42a2878284cb)) (q (w 0xfe038803e850b 0xd3416980a90f7d 0x161c4a240718696 0x5660ac804e8527) (w 0x2b40db83d9059d 0x3a436640ad86f6 0x1f8c36042958d82 0x1374402429f8dce))) (q (q (w 0xaae05585b48543 0x682157c99b0f69 0x199c38186710baa 0x1aaa0d0c66f0e7a) (w 0x49c355417382e6 0xac61c5804e824f 0x18b215bc6350d55 0x5bc35542c18516)) (q (w 0xb1628d85e882df 0x9621186010049 0xcec389813d115d 0x2941f3413d8536) (w 0xb2613589b6814b 0x193a10cc2d70431 0x53c10142cb88e2 0x80e1bc805e829f))))) (q (q (q (q (w 0xc1a047c091011d 0x8e40f74091828a 0x9760ec825c83df 0x1aaa016c4230059) (w 0x48435541d383a6 0xb5624986aa8243 0x1aaa16fc4970d55 0x123c35542e7892a)) (q (w 0x7460e886aa85d3 0x1aaa02cc0590d55 0x494355405380a6 0x5260a486aa824b) (w 0x1aaa0a6c14d0d55 0x15c35541298252 0x3b607686aa80af 0x4ba0b8c1710d55))) (q (q (w 0x55449b412f82aa 0x11240cb812e82ab 0xb4c331412f888a 0x18a4158836710ce) (w 0x27c05486030c1a 0xcc401a8215059a 0x9540d042b191ae 0x103417a86670e06)) (q (w 0x6fa0d0c66f0e7a 0x440f842558fca 0x9d2008c0a7019a 0xa0401440cd8f52) (w 0x20ec00540298252 0x109c0fb83030102 0xa6427d82a3090e 0x9402281608103)))) (q (q (q (w 0x9142f2859f0c76 0x8b434540258d46 0x162406a8088808b 0x1a8c2dd81190552) (w 0x1704112851b04b6 0x38c156802f0246 0x45c11c81ef03b2 0x22600e86d1093a)) (q (w 0x1db42af80f10089 0x14ec27783570746 0x124413e86af0472 0x2cc00580890d9e) (w 0x38404c80bb0172 0x119a022c5270da6 0x223a044c29d029a 0x3da019c29b0066))) (q (q (w 0x15544d1851b0222 0x11e424e877308b2 0x195c2e687030396 0x2ce11f87ab0ba2) (w 0x2e616f80ed0a29 0x202c01b84e30a75 0x4ba06ac27d0922 0x54c0b740e189de)) (q (w 0xbe41b240e382e6 0x10bc297412986ce 0x54e16f845e825f 0x124413e80e1095d) (w 0x1ebc04788ae81c3 0x1ae438988a10016 0x7421483850676 0x6440cb817283df)))))) (q (q (q (q (q (w 0x3be07782c68323 0xb3a0cbc18313a1 0x1a4041806500d6 0x1a60e7867880cb) (w 0x292014c2e70051 0x27c12a406b847e 0x20e030802d06a6 0x11dc3ba84c90619)) (q (w 0x5bc01e80e2814b 0x66e0de819a807b 0x7c602980570015 0x40c03181d30109) (w 0x2160a6800a80c7 0x74e005875d06e9 0x218a095c1990255 0xee40d04199876a))) (q (q (w 0x19bc39e823f1152 0x6a410b81e68343 0xad401c805705c2 0xddc14c887f0576) (w 0x1094360403984ee 0x36e0ed80da8353 0x1a636a86dd00d1 0x22bc45a842d01d5)) (q (w 0x1c9415f82bd0536 0x1a42075c0590206 0x14843e180eb00d2 0x8d437182df06fe) (w 0x76406d89830452 0x133a034c01d0156 0x266c29087b50466 0x96412d823504be)))) (q (q (q (w 0x764155801d0dc6 0x203a034c0690156 0x36c1d783a501de 0x266c06640db8156) (w 0x1a437240cd8bd2 0xb92034c3af074a 0x7641d783a5019a 0x8a4086877a819b)) (q (w 0x12b4113879c81d7 0x1f441788229059e 0x2ac0ec83a301b6 0x73c075854081b7) (w 0x9e434884e9089a 0xb3c17784ad0f3a 0x36c12d80cd05e2 0x2ac23886df0f86))) (q (q (w 0x11bc1d186e303b2 0x1b0403486e5003a 0xde4489805e80d3 0x225202fc6e500d2) (w 0x1c4c474885d027a 0xecc35e833b06ee 0x1a602f83a30d3a 0x23a066c05f0351)) (q (w 0x2314047c2cf0852 0x79c05f88ff0e26 0xde445088e90676 0x7427c80cd0676) (w 0x17e1d1805f00d2 0x13e416f85490fa9 0x26c2066c40500d3 0xbc12c81c7002a))))) (q (q (q (q (w 0x2504134820d0f72 0x8e42ea85c70b7a 0xb54288401583b2 0x3341d886c0805f) (w 0x17c373805f0dca 0x44c393825080bf 0x1f6200807c819b 0x8d411585a70275)) (q (w 0x72c12881770c6e 0x7437140db88f2 0x1b0209dc6e501d7 0x1b941d180991142) (w 0x1b7c0ec8020827b 0x1b04011826b118a 0x1b9402f813d0746 0x232436f40218276))) (q (q (w 0x17c01083bd02aa 0x1b3a010c13b0dca 0x23140f7405f80fa 0xde419d88e909f2) (w 0x1adc0aa834680fb 0x2436b407d80fa 0xdf416f810e8277 0x1f427c813b0d6e)) (q (w 0x17a03ec0210746 0x9ac11c86d1019a 0x8c01d801d07f6 0x1a202fc8a10132) (w 0x1b9c01d805f07f6 0x841d1807d0d82 0x13e41bf890e8077 0x1f601086d680bf)))) (q (q (q (w 0xcac34840cd82d6 0x1bdc3b885cd08a6 0x8e41fd81050832 0x334373807d06fa) (w 0x23a01dc3a30076 0x2fc47f88c504ee 0xde445088e903ce 0x13e400e833b0046)) (q (w 0x99203ec6c10047 0x10dc2a2837d07f6 0x23e36b83a30dce 0x1f404783bf0d41) (w 0x8601d80210746 0xfec08287c30485 0x8601086e48077 0x1f637083b10d75))) (q (q (w 0x238a047c3290d81 0xccc40240bf8f3e 0x102420683110e56 0x18a2066c0ab12ca) (w 0xa2066c0cd0526 0x364167402980ae 0xdec1ee803a8277 0x4f62a386548077)) (q (w 0x8a066c0cd0d81 0x1ae445d82030366 0x1b9419d837f09f2 0x1b5c0108361019a) (w 0x1a414f86d68047 0x1aa2011c6e50046 0xd44348826b00b2 0x1dfc2e684d508a6))))))))) (q (q (q (q (q (q (q (q (w 0x2ac2dd8771017e 0x1b9c11c86c10dee 0x840118009021e 0x1b9416f837f09f2) (w 0x8e335894e8043 0x232437182ed0dbd 0x1b94010801d02aa 0x1aec3f186e08043)) (q (w 0x1cd404e898480d3 0x194c0658011019e 0x18dc37985870b7a 0x76416e82d910e6) (w 0x137c4b640bf85da 0x2fc1e2838f071a 0x108c129804f03b2 0x96c15740bf8eae))) (q (q (w 0x76437f85b5033a 0x18a44c2884e819b 0x1ed424f840d1072 0x29c04e87f5058e) (w 0x8dc2f740cd819a 0x102c3fe88d2821f 0x187406581eb03d2 0x17542c386f30bd6)) (q (w 0x25b430686070df2 0x108c1e2838f071a 0x42087c10f02ea 0x18a433185870b7a) (w 0x102426e83370672 0x4608783690f9a 0x1bb2087c56504d1 0x16cc14586f912e2)))) (q (q (q (w 0x13c11c8705083a 0xfe14b803e82d7 0x138427283df0295 0x1d5c350414b8faa) (w 0x5560aa84ec82ef 0x52a0e3c0210d99 0x3c4167414b85be 0x9243a140f18e12)) (q (w 0x13bc25741db83a2 0x420f3c27d0892 0x2fc06683ed0586 0x5d40f386df08e2) (w 0xac16f804f001a 0x1b5c1c283e3087e 0x4637280210d9a 0xafc25784ef0a75))) (q (q (w 0x1b9a05fc38504fa 0x1b940bb80eb0022 0x39c16880f08023 0x3fc06d85df04d6) (w 0x58c02580490d22 0x72c36f811303ba 0x10fc070802b08f2 0xf8c02783850272)) (q (w 0x84366817701d6 0x382008c0110dca 0x44373402b91da 0x13c14a86be8023) (w 0x4401080498d9a 0x15141ee814a8023 0x4437381550706 0x8402486e502ee))))) (q (q (q (q (w 0xbfc14b876c8023 0x4cc0f880bf0576 0xe1416f801d04fa 0xb3c190830a817f) (w 0x3d43fa40cd80fe 0x36e11c872d04ea 0x29c04e827b0879 0x54396860d0c52)) (q (w 0xa1c1e4409d8472 0x130c49a81190326 0x45c31b86430d06 0x108c238849d0246) (w 0x8436386c5002a 0x5611c86e5003a 0x5a42f480db058d 0x2741f783ed0472))) (q (q (w 0x2fc00a86e3013b 0x5dc372801d0042 0x1b5c00883490a4e 0x6ac04c8184802b) (w 0x1b1401583a307c2 0x1b94010838508ae 0x29e008852702ee 0x174c2c0873d0481)) (q (w 0x29c11c87ab0b9e 0x6aa053c0150022 0x1b3c01583e1008a 0x1b0c1c285270c4e) (w 0x4400a80a70042 0x31a00ac6e502ee 0x33421f82ff0746 0x5dc00e802100b2)))) (q (q (q (w 0x1b941c282df0022 0xc6418982c4808b 0x73c08787d704ba 0xd7402240a78472) (w 0x41405386910656 0x1b7c238849d022e 0x2fc1c1801d0dc6 0x5dc00a80210a4e)) (q (w 0x1b7a022c0110dca 0x44022802b0c4e 0x541eb86e50706 0x1a4368401582ee) (w 0x74293809d0057 0x4400a802101ba 0xeec0b540458dca 0x1a02034c5610756))) (q (q (w 0x1a435b409d8502 0x8406e802b008a 0x5429386e5003a 0x139406f40218022) (w 0xe1c3c185fb09c2 0x101403480ea8057 0x5437281c70d82 0xad2008c0110042)) (q (w 0xb3c13c807f060a 0x1a44195810907ee 0x41408f86df0182 0x62a00ac387003a) (w 0xb5c37040218306 0x1a7c0188694808b 0x1fe01886e680d3 0x1b02053c1d91365)))))) (q (q (q (q (q (w 0x2fe36686a112ce 0x2fa060c86d0021 0x1c7c06080990156 0x4428386710b7a) (w 0x1c0f840bf8dce 0xdec02e894f048e 0xe4167405d85d2 0xe62bd840107fe)) (q (w 0xe42c389450d81 0x4437185030ce2 0xe636680bf08de 0xe601c85570021) (w 0x21fc1bb83ad0439 0x87407c40bf8676 0x121c111810308c6 0x1b7c34884270546))) (q (q (w 0x188444380d1021a 0x1a8405f86c10156 0x19c42c385bd0eae 0x1b8c27d82990a06) (w 0x1b3201cc0110072 0x4401c80450002 0x8ac05340018dce 0xe60ec820d046a)) (q (w 0x1ee40c08259014d 0x32c01c875f04c6 0x8342de85870baa 0x140c33885c703b2) (w 0x600080398022 0x2184005805100c9 0x6ec0f68172808b 0x86c3af810d0ce2)))) (q (q (q (w 0x4427e81350a06 0x1b8c17480010472 0x19617388fa80a3 0xa9a01cc03900a1) (w 0x1c0404051876a 0x1c4407e813a800f 0xf5c1c083e9023e 0x8e421d4081820a)) (q (w 0x601c80010022 0x592008c7250089 0x9fc45784011236 0x34c1ad83cd0366) (w 0x1a01cc33b06ee 0x1c4c01c400786f6 0xa6c02982ba8073 0x9f40e0837705ce))) (q (q (w 0xc436640458002 0x6ca053c6e7008a 0x23140e083771236 0xc32055c0010dce) (w 0x884133869504b6 0x13f442381cb0412 0x141c33885870baa 0x29c00080310906)) (q (w 0xada053c0ab0dce 0xaea055c00101da 0x70414d84910066 0x427c837904fa) (w 0x29e05386e48067 0x6742c283b70189 0x17dc0a940bf8196 0xb54076812704fa))))) (q (q (q (q (w 0x73417140c18002 0x1a4423c82e2818b 0xdc3848725104a 0x41c2827d0922) (w 0x7437180c1027e 0x4076802e818f 0x29c06386e6805f 0x31e0f28446814f)) (q (w 0xbcc1c0894f006d 0x346000827d05ce 0x67a022c0450d99 0x9d2069c16d016a) (w 0x4a40ff85e9040a 0x3c2b180050672 0x32c2648199034a 0x161c2e385d50342))) (q (q (w 0x25b4337873d0ce2 0x428186650df2 0x25f41f084b2800b 0x29c29380bb0256) (w 0x1206dc00109e2 0x37602280a70692 0x1b4406d80a50d2d 0xb9c03285ff0f66)) (q (w 0x114000812704fa 0x161c33286f90f1e 0x37428186710baa 0x16bc0f98984808b) (w 0x34402240658ab2 0x406940458dca 0x2ec00681ae814b 0xd242e486a10452)))) (q (q (q (w 0x19c42ea85530906 0x405381cb12c2 0x1b5c05d808081a3 0x342069c0010d42) (w 0xa42022c045108e 0xce44ba89550252 0x1b92068c5db0fca 0xce0198045808a)) (q (w 0x17dc22382831261 0xb54055820709c6 0x29c293812701da 0x155206dc001008a) (w 0xe8c34a844d0936 0x23c425780bb0372 0x35401b853b09de 0x29c293827d0922))) (q (q (w 0xcc06d8001008a 0x112019c045070a 0x56c01b40c18182 0x4022827d0922) (w 0x67206dc6d101ab 0x23c425780990746 0xdc187853b09de 0x29c293827d0922)) (q (w 0x3da06ec001008a 0x19443d58409047a 0x4fc48085cb0c3a 0x26a412d83c30396) (w 0xa2404640df82ea 0x141405d800b02ae 0x11e447881fb095e 0x354013853b09de))))))) (q (q (q (q (q (q (w 0x149c13e8491006e 0xcc0008045014e 0x9e02283850182 0x7401380dd01b5) (w 0x9e0228385008a 0x5cc0c78191018d 0x5a019c001024e 0x5e36080e9011e)) (q (w 0x2dc167840103a5 0x24640fe84e1095a 0x1f0c0ef81e104c2 0x1b0201bc00103f2) (w 0xdc0474045804e 0x10142a580270746 0x5fc0e88010806f 0x18c08183890496))) (q (q (w 0x1a44395809903e2 0x198418783110196 0x7e401b8409081a 0x1b341f889650d42) (w 0x1cf43388587024e 0x402285030cde 0xbdc08e84ba806f 0x1a8c0108197030e)) (q (w 0x132424181cb1062 0x88405e864d1312 0x161c2d38657006e 0x140c338866d0baa) (w 0x5e0138017008a 0x2f434687790145 0x17542c387030442 0xf42010c6290c3e)))) (q (q (q (w 0x1b9201bc0cb0542 0x7240cd4017802e 0x2c40fa40638002 0x409380530566) (w 0x1cac32d82fc80a7 0x12c0ca888b0b4e 0x15445e408d8396 0xc6c046408f85de)) (q (w 0x1f0c0fc808f0d22 0xd8423c813f0dce 0x3b41bf84910002 0x1141d783a51192) (w 0x23601381a90002 0x28e33085a10329 0x43e181f9011d 0x23c30a8036811f))) (q (q (w 0x23405186e70d22 0x4fc022837f0922 0x446480ed08f2 0x1b8c02f84051272) (w 0x30c10a4037803a 0x1b9c2a48331005e 0x101401382950d9a 0xbe00080ed024e)) (q (w 0xcc0b781ad02fd 0x49c031805302e6 0xbc02240338002 0x1b9a017c017006e) (w 0x14e14a86cd0562 0x11202fc04f0d99 0xdc013802f00a6 0xcc055402f802e))))) (q (q (q (q (w 0xce000849101da 0xb34433860300e1 0xfbc34d80330042 0x1f340ac8035130e) (w 0x207402f807d11ae 0xbc35d82190d8e 0x74013842b006e 0x40d34017802e)) (q (w 0xbe00081ae8043 0x2d2019c0010175 0x40da40378002 0x14e000816c808b) (w 0x6f2031c0010235 0x409640718002 0x23600081de80fb 0x7e2047c00103c5))) (q (q (w 0x402d40a38002 0x29e000820080b7 0x84205ac001040d 0x40a740bb8002) (w 0x3060008166817b 0x2da058c0010161 0x400f40b78002 0x30e000824e803f)) (q (w 0x3b2045c0010115 0x409340c78002 0x36e000812481ab 0x2e206ec0010241) (w 0x44cb40b98002 0x2d407985f68003 0x50419a40e189c6 0x2a404f85690dda)))) (q (q (q (w 0xa2c14687370aba 0x9bc2e085c50cfa 0x2012073c13f0426 0x3a60a1815d0c5a) (w 0x113427889310041 0x2c403e82810176 0x2aa058c0c30682 0x2aa05dc4f906fa)) (q (w 0xb9c06a80c701c2 0x185406540ab870e 0x161c373803b01ab 0xa2070c5030ce2) (w 0x1ac35080c3016e 0x1b8c23b80e10a4e 0x11c0644029800e 0x1f742d7815d0ab2))) (q (q (w 0x1604107885509ae 0x50c0a286fb0e06 0x6c42e585cd0b9e 0x11e01a81cf04ce) (w 0x9c36080290dc9 0xa636680170dae 0x1eb2001c0030dad 0x13c0ae80e90516)) (q (w 0xc4c16340c38662 0x43c1dd83ab0ad2 0x8f4252882708ba 0xb0440240c9839e) (w 0x1a8c061845b04da 0xcc402782530192 0x1b92061c25904b6 0x1b0400b80290006)))))) (q (q (q (q (q (w 0x5c36b4003804e 0x2ec14a80aa8053 0xe01380030052 0x1a4419581070279) (w 0x1b8c2d3813f032a 0x1c1bd86710a4e 0x1b04241850101c2 0x9c00b86d70006)) (q (w 0xff437240078dca 0x9c00b86d7000e 0x247424880b0800f 0x4141fd837d0216) (w 0x272055c029000e 0x1b9c005817900fa 0x1b04142891d0922 0xdf41fd8101004e))) (q (q (w 0xa4001800709f2 0x35a03ec0ab0d42 0x103c07d805500da 0xcac0158015057a) (w 0x39c348810504ae 0x72c0ac82e30d42 0x14141c384910512 0x1b8c373813f08f2)) (q (w 0x10ac36682950d82 0x1c00e8017004e 0xe014800300fa 0x29c1bb87470015) (w 0xe4389803710ba 0x561d7855a800f 0x1ec03c804300cd 0x40c3e18010802f)))) (q (q (q (w 0xdfc05c40118146 0x7440b8402789f2 0x88400780d08053 0xde01980808057) (w 0xe62bb858f00c5 0xf9413b87e9059d 0x9c42a28045028e 0x11600186de8087)) (q (w 0x1fc37380070d99 0xd4c04f855080ab 0x18e2d483a50196 0x1a441d181db0021) (w 0x20c2008c7e10812 0x197429a820b098a 0xfcc1c98391113e 0xa3c415854b0022))) (q (q (w 0x18c2f08613012e 0x5401680750d42 0x161c21186d707e2 0x1e3c33387370ce2) (w 0x1404337873d0cca 0x124070804508e6 0x15437386c1009e 0xc5405f40118dca)) (q (w 0x5634c879910be 0xc72016c25902bd 0x6641ed80cf0026 0x1c0c1a4849d0346) (w 0x1d433885870cce 0x1cf421186650f1e 0x4e23985010cde 0x17541d880830195))))) (q (q (q (q (w 0x1c0c39b86710b0e 0x1404332878f0cce 0x4c360404988e6 0x4e02280110092) (w 0xcc1af826b0325 0x9ca024c38107ae 0x234c00f82d90032 0x1a8c2ee849d0326)) (q (w 0x154c13180af0036 0x2402486a10082 0x19c42ea84230692 0x11cc28086670de6) (w 0x151c0118654803f 0x1ac1bd86a1020a 0x149c00f86c10d9a 0x1b5c02284730022))) (q (q (w 0x96413140138026 0x4c372401f845e 0x1d5410281c48027 0x2732011c3a700a2) (w 0x229c01184090ef2 0x108c016806100ea 0x199c38186710baa 0x19bc39e86650f1e)) (q (w 0x6fa011c4730a02 0x1342b7856d00a2 0x184437800f0046 0x161c2ea842300ea) (w 0x1e3c33387030ce2 0x1404337873d0cca 0xf02011c47304a6 0x624297851b1006)))) (q (q (q (w 0x130c01c823d0fba 0xb2c1438019093a 0x108c24e81a311a6 0xb400d81508033) (w 0x8fc2a980cb015e 0x19c42c385d50846 0x11cc28086670de6 0x11cc04380188037)) (q (w 0x1bcc12980230036 0x19943c786670e06 0x11cc280866d0cae 0x4600980450022) (w 0x181c381812f0fd9 0x108c146809106ce 0x10e2009c3b10662 0x1bcc000801705b6))) (q (q (w 0x18a430f819d0aea 0x163c25388a7062e 0x4dc3aa80510ae6 0x8f412f82050d46) (w 0x44372400184b6 0x4c0be87a68023 0x235c21180770002 0x85404f80a9006a)) (q (w 0xcc41d887cd07de 0x4e06180468003 0x1e36680070d81 0x22401f806f0981) (w 0x2c0f8814d0e66 0xba41f886a10146 0x4437186cd043a 0x75c27884d8802f)))))))) (q (q (q (q (q (q (w 0x1a8404680b70042 0x13ec174829907e2 0x1b8c003801701b6 0x19c42e386cd0022) (w 0x87443f40078a06 0x1b3400886e3014e 0x28c042839e802f 0xfc445286a107d6)) (q (w 0xba402e82990dae 0x1b3400886e3043a 0x5c360866f0e7a 0xae4164872a8033) (w 0x2294433830f05ea 0xba402e82990dae 0x1b3400886e300ae 0x1b02008c24d0032))) (q (q (w 0x443734017802e 0x1cf43338737000e 0x5c36f85030cde 0xc2c940078006) (w 0xdc00286d68023 0xc437380110d42 0x26c1188064802f 0x7c06784c9001e)) (q (w 0xc437380170196 0x140c33885870baa 0x1b9400380110d82 0x3e4a88094800f) (w 0x171c2c386f90319 0x46314861d0baa 0x117400bc0f50141 0x16c407787990476)))) (q (q (q (w 0x4420587950622 0x24c007825b04b2 0x5c05f400f876e 0x3c20383ef0f32) (w 0x2542007c093076e 0x102430e801104b6 0x66013805e802f 0x5fc00581490051)) (q (w 0x1c402980dd01b6 0x5240c7817e8017 0xbc071816f02e6 0x7406080710016) (w 0x524047400b818e 0x7c4071816f016a 0x29400e82df02a6 0x6e00386e7018e))) (q (q (w 0xcc0c7817b03a9 0x2d401e81730a92 0x54c0f885170116 0x29400e838505be) (w 0x6c2938007018e 0x64006c6c1001a 0x1640054019800e 0x440286910132)) (q (w 0x9c16f86cd0662 0x1b7c00c800d0762 0xc003801d0dc6 0xa9406d86b08003) (w 0x36406682bd01c6 0x138427280590656 0x4c05c86a10d22 0x1b34238838702b2))))) (q (q (q (q (w 0xd2400e86e30dae 0x1140138019001a 0x1c063800105be 0x1e06280018006) (w 0x402d800500fd 0x3942e740058006 0x5c00a84650ed2 0x1a8400780930022)) (q (w 0x94c0ba86e7017a 0x26a412d86df08fe 0x402d801d0dc6 0x20b4167400b8006) (w 0x1cc3d284b507d6 0x1a8431e80df0066 0x2c059849d11ae 0x141412c86910512))) (q (q (w 0x4fc02d89a9000e 0x741c286e30846 0x1b5c23f80050dca 0xc00081cb0dbe) (w 0x11e400e86d8800b 0xc00086db08fe 0x16dc01586cc800f 0x172413384a9043e)) (q (w 0x1be401b80690386 0x19942ea85c70b0e 0x400485010ce2 0x40e580070dca) (w 0xf5402184ec8013 0xc1c080090dce 0x10140694009800a 0x19c42ea892f0017)))) (q (q (q (w 0x24372800112c2 0x2cc005400d800a 0xc00086df0dc6 0x24002800d003a) (w 0x16c36b40058d82 0x21c00080030013 0x1437286df0902 0x352005c0030002)) (q (w 0x120428386710b0e 0xc00280010dbe 0x6dc07d841a801b 0xdec01d8547001f) (w 0x34005810507f6 0x1b7c24080870d9a 0xc00080050dca 0x5844e287f68017))) (q (q (w 0x17042cf863b12ea 0x44408a82450b6e 0x18f425c84b70262 0x1c24e8423027e) (w 0x19da003c0050002 0x108c00384c30a3a 0x424e81cb0662 0xd840044007800a)) (q (w 0x3a004c0030002 0x1c5a006c37d020a 0x12c0ca85a50b0a 0x1b9c05681070d22) (w 0x4fc36f84750166 0x4002801d0dc6 0x2400686a10006 0xd4012400d8016)))))) (q (q (w 0x12dc09881111352 0x72c24e863d0972 0x423a813f0846 0x342a286e7000a) (w 0x1b8c00486df06c2 0xfec001800b003a 0x1c36680018012 0x14022800100be)) (w 0x5801d0dc6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h63 h64 h79 h91 h100 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1336 u122 122),(R u79 Z2426 79),Z3713⟩,⟨Z403,(R u100 Z1754 100),Z2662,Z3878⟩,⟨(R u79 Z776 79),(R u101 Z1986 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u79 Z776 79)⟩,⟨(R u21 Z1077 21),(R u100 Z2260 100),Z3434,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1456 21),Z2488,Z3760⟩,⟨(R u12 Z470 12),Z1810,(R u56 Z2766 56),(R (R Z3960 u63 63) u127 127)⟩,⟨Z920,(R u100 Z2044 100),(R u121 Z3138 121),Z920⟩,⟨(R u21 Z1131 21),Z2325,Z3510,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1518,Z2583,Z3791⟩,⟨(R Z507 u76 76),(R u37 Z1873 37),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z4123 u63 63) u127 127)⟩,⟨Z946,(R u121 Z2102 121),(R Z3209 u122 122),Z946⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2351,Z3574,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z286,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2637,Z3840⟩,⟨Z671,(R u101 Z1933 101),(R u121 Z2935 121),Z4152⟩,⟨(R Z1014 u28 28),Z2170,Z3333,(R Z1014 u28 28)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2373,Z3644,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1340 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3721⟩,⟨(R Z429 u11 11),Z1765,Z2677,Z3908⟩,⟨Z818,(R u101 Z1998 101),Z3088,Z818⟩,⟨(R u21 Z1083 21),Z2276,Z3447,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,Z1500,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3764⟩,⟨(R u12 Z474 12),(R u100 Z1847 100),Z2771,Z4032⟩,⟨Z925,Z2052,(R (R Z3179 u58 58) u64 64),Z925⟩,⟨(R u21 Z1143 21),Z2333,Z3517,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1536,(R Z2591 u122 122),Z3822⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64),Z4130⟩,⟨Z968,Z2117,(R (R (R Z3314 u96 96) u120 120) u127 127),Z968⟩,⟨(R u32 Z1199 32),Z2358,Z3613,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z331 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2644,Z3860⟩,⟨Z720,(R u101 Z1938 101),(R u121 Z2939 121),Z720⟩,⟨Z1029,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3351,Z1029⟩,⟨Z1294,Z2379,Z3661,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2469,Z3746⟩,⟨(R u65 Z441 65),(R (R Z1788 u33 33) u36 36),(R u100 Z2687 100),(R (R Z3917 u63 63) u127 127)⟩,⟨Z896,(R u56 Z2019 56),(R Z3100 u122 122),Z896⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3491,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1507,Z2557,Z3778⟩,⟨Z491,(R u100 Z1857 100),(R (R Z2802 u117 117) u120 120),Z4048⟩,⟨(R Z932 u81 81),(R u57 Z2067 57),Z3186,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),Z2341,Z3525,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1546,Z2604,Z3826⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1905,(R (R u56 Z2885 56) u64 64),Z4134⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2142 u58 58),Z3319,(R (R Z983 u81 81) u91 91)⟩,⟨Z1214,Z2365,Z3617,Z1214⟩⟩,⟨⟨(R u79 Z344 79),Z1732,(R u56 Z2648 56),Z3864⟩,⟨(R u79 Z751 79),Z1958,(R u121 Z2943 121),(R u79 Z751 79)⟩,⟨Z1040,Z2220,Z3378,Z1040⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2406 u15 15) u63 63),Z3668,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2483,Z3756⟩,⟨Z459,(R u100 Z1799 100),(R Z2695 u120 120),Z3953⟩,⟨Z903,(R u56 Z2027 56),Z3105,Z903⟩,⟨(R u85 Z1111 85),(R u101 Z2313 101),Z3501,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1513 32),(R Z2566 u58 58),Z3784⟩,⟨Z503,(R u100 Z1867 100),(R u56 Z2813 56),Z4116⟩,⟨(R u27 Z941 27),(R u57 Z2080 57),Z3200,(R u27 Z941 27)⟩,⟨(R u85 Z1171 85),Z2345,Z3568,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 (R u27 Z1554 27) 32),(R Z2616 u59 59),Z3830⟩,⟨(R u79 Z648 79),(R u37 Z1910 37),(R u57 Z2926 57),Z4141⟩,⟨Z1001,(R Z2166 u122 122),Z3325,Z1001⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2369,Z3632,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z377 u16 16),(R u100 Z1750 100),(R u56 Z2654 56),Z3874⟩,⟨(R u79 Z772 79),(R u37 Z1969 37),(R u121 Z3028 121),(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2252,Z3408,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1325,Z2413,Z3707,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1337 u122 122),(R Z2429 u127 127),Z3715⟩,⟨Z404,Z1755,(R u56 Z2665 56),Z3879⟩,⟨(R u79 Z805 79),(R u101 Z1987 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u79 Z805 79)⟩,⟨(R u21 Z1078 21),Z2261,Z3436,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1461 21),(R u57 Z2490 57),Z3761⟩,⟨(R u12 Z471 12),Z1811,(R u56 Z2767 56),Z4017⟩,⟨Z922,Z2046,(R u121 Z3150 121),Z922⟩,⟨(R u21 Z1133 21),Z2329,Z3512,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1519,Z2586,Z3792⟩,⟨(R u79 Z551 79),(R u37 Z1875 37),(R u56 Z2863 56),Z4124⟩,⟨(R u27 Z954 27),(R u121 Z2106 121),(R Z3210 u122 122),(R u27 Z954 27)⟩,⟨(R u32 Z1193 32),Z2353,Z3577,(R u32 Z1193 32)⟩⟩,⟨⟨Z287,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2641,Z3854⟩,⟨Z690,(R u101 Z1934 101),(R u121 Z2936 121),(R (R Z4153 u63 63) u127 127)⟩,⟨(R Z1015 u28 28),(R (R Z2191 u44 44) u59 59),Z3337,(R Z1015 u28 28)⟩,⟨(R u121 Z1268 121),Z2374,Z3645,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u27 Z1352 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3722⟩,⟨(R u65 Z434 65),Z1782,(R u100 Z2681 100),Z3909⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z2000 101),Z3096,(R (R Z829 u76 76) u96 96)⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3449,(R u21 Z1085 21)⟩⟩,⟨⟨Z88,(R u32 Z1501 32),Z2541,Z3774⟩,⟨(R u12 Z475 12),(R u100 Z1848 100),(R Z2778 u53 53),(R (R Z4033 u63 63) u127 127)⟩,⟨Z927,(R u100 Z2055 100),(R (R Z3180 u58 58) u64 64),Z927⟩,⟨(R u21 Z1144 21),Z2335,Z3519,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1543,(R Z2592 u122 122),Z3823⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u101 Z1891 101),(R (R u56 Z2881 56) u64 64),Z4131⟩,⟨Z969,(R (R Z2138 u44 44) u58 58),(R (R (R Z3315 u96 96) u120 120) u127 127),Z969⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2359,Z3614,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z333,Z1712,Z2645,Z3861⟩,⟨Z721,(R u101 Z1939 101),(R u121 Z2940 121),Z721⟩,⟨Z1030,Z2217,Z3352,Z1030⟩,⟨Z1296,Z2382,Z3663,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2471,Z3752⟩,⟨(R u65 Z443 65),(R u100 Z1796 100),Z2688,Z3943⟩,⟨Z898,(R u56 Z2021 56),(R Z3101 u122 122),Z898⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3495,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1510,(R Z2562 u58 58),Z3780⟩,⟨Z492,(R u100 Z1859 100),(R (R Z2803 u117 117) u120 120),(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z933 u81 81),(R u57 Z2070 57),Z3187,(R Z933 u81 81)⟩,⟨(R u85 Z1167 85),Z2342,Z3563,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1547 u96 96),Z2610,Z3827⟩,⟨Z625,(R u37 Z1906 37),(R u57 Z2923 57),Z4138⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2143 u44 44) u58 58),Z3321,(R (R Z988 u81 81) u91 91)⟩,⟨Z1220,Z2366,Z3618,Z1220⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1734 u33 33) u36 36),Z2649,Z3866⟩,⟨(R u79 Z757 79),(R u37 Z1959 37),(R u121 Z2944 121),(R u79 Z757 79)⟩,⟨Z1041,Z2221,Z3388,Z1041⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2408 u15 15) u63 63),Z3670,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2484,Z3757⟩,⟨(R u12 Z460 12),(R u100 Z1800 100),Z2753,Z3954⟩,⟨(R Z904 u17 17),(R u56 Z2031 56),(R u57 Z3111 57),(R Z904 u17 17)⟩,⟨(R u85 Z1112 85),(R u101 Z2316 101),Z3505,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1514 32),(R Z2567 u58 58),Z3786⟩,⟨Z504,(R u100 Z1868 100),(R (R Z2832 u53 53) u63 63),Z4117⟩,⟨Z943,(R u121 Z2093 121),(R Z3205 u122 122),Z943⟩,⟨Z1182,Z2346,Z3569,Z1182⟩⟩,⟨⟨(R Z188 u76 76),(R u32 (R u27 Z1558 27) 32),(R Z2618 u59 59),Z3832⟩,⟨Z651,(R u37 Z1912 37),(R u57 Z2927 57),Z4145⟩,⟨(R Z1010 u28 28),(R Z2167 u122 122),Z3327,(R Z1010 u28 28)⟩,⟨(R u57 Z1242 57),Z2370,Z3635,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z379 u16 16),(R u100 Z1751 100),Z2656,Z3875⟩,⟨(R u79 Z773 79),(R u37 Z1970 37),(R u121 Z3039 121),(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2254 100),Z3417,(R u85 Z1060 85)⟩,⟨Z1326,(R u79 Z2415 79),Z3708,Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1338 u122 122),Z2435,Z3716⟩,⟨Z405,Z1758,Z2675,Z3881⟩,⟨(R u79 Z807 79),(R u101 Z1995 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u79 Z807 79)⟩,⟨(R u21 Z1080 21),(R u100 Z2263 100),Z3437,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1462 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3762⟩,⟨(R u12 Z472 12),(R Z1817 u97 97),(R u56 Z2768 56),Z4025⟩,⟨Z923,(R u100 Z2048 100),(R (R Z3155 u117 117) u127 127),Z923⟩,⟨(R u21 Z1140 21),Z2330,Z3514,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1532,(R Z2588 u122 122),Z3816⟩,⟨(R u79 Z556 79),(R u37 Z1879 37),(R u56 Z2869 56),Z4125⟩,⟨(R u27 Z956 27),(R u121 Z2109 121),Z3302,(R u27 Z956 27)⟩,⟨(R u32 Z1196 32),Z2354,Z3578,(R u32 Z1196 32)⟩⟩,⟨⟨Z288,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2642,Z3858⟩,⟨(R Z693 u16 16),(R u101 Z1936 101),(R u121 Z2937 121),(R (R Z4166 u63 63) u127 127)⟩,⟨Z1023,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3339,Z1023⟩,⟨(R u121 Z1271 121),Z2375,Z3649,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3724⟩,⟨(R u65 Z437 65),Z1785,Z2682,Z3910⟩,⟨Z883,Z2009,Z3097,Z883⟩,⟨(R u85 Z1103 85),(R u37 Z2281 37),Z3458,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1503 32),Z2547,Z3775⟩,⟨Z478,(R u100 Z1850 100),Z2796,Z4041⟩,⟨Z929,(R Z2061 u120 120),(R (R Z3181 u58 58) u64 64),Z929⟩,⟨(R u85 Z1156 85),Z2336,Z3521,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1544,(R Z2593 u122 122),Z3824⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64),(R (R Z4132 u63 63) u127 127)⟩,⟨Z972,(R (R Z2140 u44 44) u58 58),Z3317,Z972⟩,⟨(R u56 Z1201 56),Z2361,Z3615,(R u56 Z1201 56)⟩⟩,⟨⟨(R u79 Z335 79),Z1729,Z2646,Z3862⟩,⟨Z722,(R u101 Z1941 101),(R u121 Z2941 121),Z722⟩,⟨Z1038,Z2218,Z3353,Z1038⟩,⟨(R (R Z1310 u28 28) u58 58),Z2383,Z3665,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2475,Z3754⟩,⟨(R u65 Z450 65),(R u100 Z1797 100),(R u100 Z2689 100),Z3951⟩,⟨Z899,(R u56 Z2025 56),(R Z3102 u122 122),Z899⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3496,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1511 32),(R Z2563 u58 58),Z3782⟩,⟨Z495,(R u100 Z1865 100),Z2806,Z4114⟩,⟨(R Z934 u81 81),(R u57 Z2074 57),Z3188,(R Z934 u81 81)⟩,⟨(R u85 Z1168 85),Z2343,Z3564,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1550 u96 96),Z2613,Z3828⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1907 37),(R u57 Z2924 57),Z4139⟩,⟨Z989,Z2161,Z3322,Z989⟩,⟨(R (R Z1232 u96 96) u120 120),Z2367,Z3619,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z353,(R (R Z1735 u33 33) u36 36),Z2651,Z3868⟩,⟨(R u79 Z768 79),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122),(R u79 Z768 79)⟩,⟨(R u21 Z1044 21),Z2222,Z3399,(R u21 Z1044 21)⟩,⟨Z1316,Z2409,Z3691,Z1316⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2486,Z3758⟩,⟨(R u12 Z462 12),(R u100 Z1801 100),(R u56 Z2764 56),Z3958⟩,⟨(R Z906 u17 17),(R Z2033 u36 36),(R u57 Z3112 57),(R Z906 u17 17)⟩,⟨Z1129,(R u101 Z2317 101),Z3508,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1515 32),Z2577,Z3787⟩,⟨Z505,(R u100 Z1869 100),Z2851,Z4121⟩,⟨(R u27 Z944 27),(R u121 Z2096 121),(R Z3206 u122 122),(R u27 Z944 27)⟩,⟨(R u32 Z1187 32),Z2347,Z3570,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2630,Z3833⟩,⟨(R u79 Z657 79),(R u37 Z1913 37),(R u57 Z2928 57),Z4146⟩,⟨(R Z1011 u28 28),(R Z2168 u122 122),Z3328,(R Z1011 u28 28)⟩,⟨(R u57 Z1245 57),Z2371,Z3639,(R u57 Z1245 57)⟩⟩,⟨⟨Z400,(R u100 Z1752 100),(R u56 Z2658 56),Z3876⟩,⟨(R u79 Z774 79),(R u37 Z1972 37),Z3052,(R u79 Z774 79)⟩,⟨(R u85 Z1066 85),Z2255,Z3432,(R u85 Z1066 85)⟩,⟨Z1328,(R u79 Z2417 79),Z3710,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),Z2437,Z3718⟩,⟨(R u1 Z414 1),(R Z1763 u97 97),(R u100 Z2676 100),Z3907⟩,⟨(R u79 Z812 79),(R u101 Z1996 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),(R u100 Z2266 100),Z3439,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),(R u121 Z2516 121),Z3763⟩,⟨(R u12 Z473 12),(R u100 Z1845 100),Z2770,Z4026⟩,⟨Z924,(R u100 Z2050 100),Z3158,Z924⟩,⟨(R u21 Z1142 21),Z2332,Z3515,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1533,(R Z2589 u122 122),Z3820⟩,⟨(R (R Z562 u76 76) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2875 56),Z4126⟩,⟨(R Z959 u17 17),(R Z2112 u97 97),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z959 u17 17)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2356,Z3579,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2643,Z3859⟩,⟨Z719,(R u101 Z1937 101),(R u121 Z2938 121),(R (R Z4167 u63 63) u127 127)⟩,⟨Z1026,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3341,Z1026⟩,⟨Z1288,Z2377,Z3651,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2464,Z3742⟩,⟨(R u65 Z440 65),(R (R Z1787 u33 33) u36 36),(R u100 Z2683 100),Z3916⟩,⟨Z894,Z2011,(R Z3099 u122 122),Z894⟩,⟨(R u85 Z1104 85),(R u37 Z2284 37),Z3488,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),Z2553,Z3776⟩,⟨Z484,(R u100 Z1851 100),Z2797,Z4043⟩,⟨(R Z930 u81 81),Z2064,(R (R Z3184 u58 58) u64 64),(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),Z2340,Z3524,(R u85 Z1159 85)⟩⟩,⟨⟨Z173,Z1545,Z2594,Z3825⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u56 Z2884 56) u64 64),Z4133⟩,⟨Z981,(R (R Z2141 u44 44) u58 58),Z3318,Z981⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2362,Z3616,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1730,Z2647,Z3863⟩,⟨Z723,Z1957,(R u121 Z2942 121),Z723⟩,⟨Z1039,Z2219,Z3359,Z1039⟩,⟨(R (R Z1311 u28 28) u58 58),Z2387,Z3666,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1435,Z2482,Z3755⟩,⟨Z455,(R u100 Z1798 100),(R u100 Z2693 100),Z3952⟩,⟨Z901,Z2026,(R Z3104 u122 122),Z901⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3500,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1512 32),(R Z2565 u58 58),Z3783⟩,⟨Z502,(R u100 Z1866 100),(R u56 Z2812 56),Z4115⟩,⟨Z936,(R u57 Z2076 57),Z3198,Z936⟩,⟨(R u85 Z1170 85),Z2344,Z3566,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1553,(R Z2615 u59 59),Z3829⟩,⟨(R u79 Z645 79),(R u37 Z1908 37),(R u57 Z2925 57),(R (R Z4140 u63 63) u127 127)⟩,⟨Z995,(R Z2164 u122 122),Z3323,Z995⟩,⟨Z1235,Z2368,Z3620,Z1235⟩⟩,⟨⟨Z372,(R u100 Z1749 100),(R u56 Z2652 56),Z3873⟩,⟨(R u79 Z771 79),(R u37 Z1961 37),(R u121 Z3027 121),(R u79 Z771 79)⟩,⟨(R u21 Z1046 21),(R u100 Z2251 100),Z3401,(R u21 Z1046 21)⟩,⟨Z1319,(R u79 Z2412 79),Z3696,Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1449 21),Z2487,Z3759⟩,⟨(R u12 Z463 12),Z1808,(R u56 Z2765 56),Z3959⟩,⟨(R Z908 u17 17),(R u100 Z2042 100),(R u121 Z3137 121),(R Z908 u17 17)⟩,⟨(R u21 Z1130 21),(R u101 Z2320 101),Z3509,(R u21 Z1130 21)⟩⟩,⟨⟨Z139,(R u32 Z1516 32),Z2579,Z3789⟩,⟨(R Z506 u76 76),(R u100 Z1870 100),(R (R (R Z2853 u117 117) u120 120) u127 127),Z4122⟩,⟨(R u27 Z945 27),(R u121 Z2100 121),(R Z3207 u122 122),(R u27 Z945 27)⟩,⟨(R u32 Z1190 32),Z2348,Z3572,(R u32 Z1190 32)⟩⟩,⟨⟨Z284,(R u32 Z1608 32),Z2636,Z3835⟩,⟨(R u79 Z660 79),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4147 u63 63) u127 127)⟩,⟨(R Z1013 u28 28),(R Z2169 u122 122),Z3331,(R Z1013 u28 28)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2372,Z3641,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z401,(R u100 Z1753 100),(R u56 Z2660 56),Z3877⟩,⟨(R u79 Z775 79),(R u101 Z1985 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2257 100),Z3433,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1331,(R u79 Z2421 79),Z3712,Z1331⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
