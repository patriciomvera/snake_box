import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2651003 : Store4 := (node (node (node (node (node (lf 57349) (lf 17181409456) (lf 9335178535360133824700) (lf 57349)) (node (lf 2951695233922430500872) (lf 16040714383) (lf 15436218384) (lf 2951695233922430500872)) (node (lf 1818766) (lf 123709890978005) (lf 17046683715) (lf 1818766)) (node (lf 11879686313) (lf 139104127590605) (lf 11879686313) (lf 11879686313))) (node (node (lf 2483101701) (lf 15369674949) (lf 3162371) (lf 2483101701)) (node (lf 29138736029701) (lf 14295916691) (lf 12080021539) (lf 29138736029701)) (node (lf 125905424130181) (lf 69825498701911) (lf 15772418144) (lf 125905424130181)) (node (lf 101716973625493) (lf 679987) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 4764917767) (lf 114362498449544) (lf 3195173) (lf 4764917767)) (node (lf 14295408773) (lf 51682885648454) (lf 1925283) (lf 14295408773)) (node (lf 792726454291169416) (lf 1843297) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1515689) (lf 1728691) (lf 1515689) (lf 1515689))) (node (node (lf 10268778629) (lf 15906480325) (lf 3260747) (lf 10268778629)) (node (lf 972878684850651272) (lf 14564368537) (lf 116560312827956) (lf 972878684850651272)) (node (lf 15906250925) (lf 1099008066820014244) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021045) (lf 8523833435) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 286739) (lf 581699) (lf 69827176546366) (lf 286739)) (node (lf 936845489248256140) (lf 15101206735) (lf 11275534360) (lf 936845489248256140)) (node (lf 303139) (lf 123709890928845) (lf 15302557780) (lf 303139)) (node (lf 3959857203) (lf 1957999) (lf 3959857203) (lf 3959857203))) (node (node (lf 4630814725) (lf 125908377182341) (lf 3252619) (lf 4630814725)) (node (lf 10182981044251920580612) (lf 1744981) (lf 1597603) (lf 10182981044251920580612)) (node (lf 6641602578041397330052) (lf 15101321435) (lf 1867883) (lf 6641602578041397330052)) (node (lf 9002857885867424759956) (lf 2007267) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13356032135) (lf 745539) (lf 3178813) (lf 13356032135)) (node (lf 1252013892092182534) (lf 9076798002144061571270) (lf 12080971828) (lf 1252013892092182534)) (node (lf 368675) (lf 53332622835744) (lf 368675) (lf 368675)) (node (lf 12416622745) (lf 16980549813) (lf 12416622745) (lf 12416622745))) (node (node (lf 9731940485) (lf 1695823) (lf 3293533) (lf 9731940485)) (node (lf 1269907) (lf 6376087635) (lf 139650057355316) (lf 1269907)) (node (lf 15906218125) (lf 1108012517094375590) (lf 15906218125) (lf 15906218125)) (node (lf 1548461) (lf 17114816731) (lf 1548461) (lf 1548461)))) (node (node (node (lf 1335429) (lf 1728707) (lf 1153061709118619870) (lf 1335429)) (node (lf 3025491222364862709779) (lf 15101206673) (lf 117657945423896) (lf 3025491222364862709779)) (node (lf 1368227) (lf 16980386013) (lf 123159664394326) (lf 1368227)) (node (lf 1532083) (lf 131407143362735) (lf 1532083) (lf 1532083))) (node (node (lf 13221601413) (lf 15503909063) (lf 3350935) (lf 13221601413)) (node (lf 14295408787) (lf 50583239688212) (lf 14362632278) (lf 14295408787)) (node (lf 11342766215) (lf 17114603743) (lf 16913318012) (lf 11342766215)) (node (lf 135252279705766) (lf 2023651) (lf 135252279705766) (lf 135252279705766))) (node (node (lf 13745036271621) (lf 1794253) (lf 3211583) (lf 13745036271621)) (node (lf 17593863946260) (lf 1108007568621101254) (lf 14362673238) (lf 17593863946260)) (node (lf 1417379) (lf 1153045214564942032) (lf 1417379) (lf 1417379)) (node (lf 1126003273486450842) (lf 17114783975) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 918828891648401540) (lf 6375989319) (lf 3342687) (lf 918828891648401540)) (node (lf 12684845197) (lf 53332555817045) (lf 14362894422) (lf 12684845197)) (node (lf 4228243471) (lf 909419) (lf 4228243471) (lf 4228243471)) (node (lf 139100905971885) (lf 68726792364093) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1335443) (lf 1459208065340948484) (lf 17249067261) (lf 1335443)) (node (lf 1220629) (lf 6107619411) (lf 138548666662936) (lf 1220629)) (node (lf 1315075282931302404) (lf 9298167940976811344076) (lf 139652339056726) (lf 1315075282931302404)) (node (lf 32988906012692) (lf 909421) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 7231862348606289805445) (lf 127008023044231) (lf 3277079) (lf 7231862348606289805445)) (node (lf 14295441557) (lf 9002984002601856041108) (lf 1867939) (lf 14295441557)) (node (lf 127005338427527) (lf 140202699579599) (lf 127005338427527) (lf 127005338427527)) (node (lf 16510238886) (lf 2056403) (lf 16510238886) (lf 16510238886))) (node (node (lf 11342520455) (lf 5436448837) (lf 3227975) (lf 11342520455)) (node (lf 101715094446217) (lf 15101272279) (lf 1376363) (lf 101715094446217)) (node (lf 1053944579064430754) (lf 1099008066820260036) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1423205656064114732) (lf 2023655) (lf 1423205656064114732) (lf 1423205656064114732))) (node (node (lf 13892722831) (lf 16040714439) (lf 3219847) (lf 13892722831)) (node (lf 120958896783500) (lf 68725987057749) (lf 1884227) (lf 120958896783500)) (node (lf 16040452263) (lf 1925347) (lf 16040452263) (lf 16040452263)) (node (lf 17248526513) (lf 141304224653501) (lf 17248526513) (lf 17248526513))))) (node (node (node (node (lf 155653) (lf 17181376688) (lf 9445872510601273245884) (lf 155653)) (node (lf 97316511015053) (lf 6510223439) (lf 138548129792016) (lf 97316511015053)) (node (lf 53328528744465) (lf 15101305051) (lf 17047249022) (lf 53328528744465)) (node (lf 11879686289) (lf 139104127590573) (lf 11879686289) (lf 11879686289))) (node (node (lf 4630585349) (lf 14295801989) (lf 3187075) (lf 4630585349)) (node (lf 46730922074117) (lf 14698602707) (lf 12080930868) (lf 46730922074117)) (node (lf 125906229502117) (lf 12913153249393756520526) (lf 138553498501216) (lf 125906229502117)) (node (lf 103915996881045) (lf 67076786634802) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 11208302727) (lf 118760544960648) (lf 3309861) (lf 11208302727)) (node (lf 14295670933) (lf 51682885648406) (lf 16912449571) (lf 14295670933)) (node (lf 828755251310133384) (lf 53332690051153) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1515673) (lf 9224480056518695862450) (lf 1515673) (lf 1515673))) (node (node (lf 11342520453) (lf 13758931085) (lf 3293515) (lf 11342520453)) (node (lf 118759605084296) (lf 15101272217) (lf 123157382692916) (lf 118759605084296)) (node (lf 11611185293) (lf 131407143297191) (lf 11611185293) (lf 11611185293)) (node (lf 16980091067) (lf 17114833147) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 548883) (lf 680003) (lf 69827176415294) (lf 548883)) (node (lf 936845489248256136) (lf 14027448465) (lf 10201096216) (lf 936845489248256136)) (node (lf 417827) (lf 139103322218709) (lf 15436775508) (lf 417827)) (node (lf 3557187603) (lf 8523735119) (lf 3557187603) (lf 3557187603))) (node (node (lf 11074084997) (lf 1630279) (lf 3260675) (lf 11074084997)) (node (lf 10268876947) (lf 50583239802948) (lf 14227767331) (lf 10268876947)) (node (lf 8412490009117514285188) (lf 123710025162959) (lf 17047519358) (lf 8412490009117514285188)) (node (lf 9002857884217955877012) (lf 2007251) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 891803995215036551) (lf 12175328519692063703106) (lf 3244349) (lf 891803995215036551)) (node (lf 1252047976952643590) (lf 999917878962176198) (lf 1376323) (lf 1252047976952643590)) (node (lf 385059) (lf 53332488618016) (lf 385059) (lf 385059)) (node (lf 12416524441) (lf 16443547861) (lf 12416524441) (lf 12416524441))) (node (node (lf 11611021453) (lf 5436465223) (lf 3211615) (lf 11611021453)) (node (lf 1532059) (lf 14698569883) (lf 14227767363) (lf 1532059)) (node (lf 1433647) (lf 1108016365720617126) (lf 1433647) (lf 1433647)) (node (lf 16980091053) (lf 17114816699) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 1597573) (lf 1859779) (lf 1153061709118554334) (lf 1597573)) (node (lf 10403094675) (lf 1728595) (lf 123155503644696) (lf 10403094675)) (node (lf 1466531) (lf 139103053717709) (lf 15302574166) (lf 1466531)) (node (lf 1466515) (lf 1144045712696983758) (lf 1466515) (lf 1466515))) (node (node (lf 11074183301) (lf 14430036103) (lf 3227925) (lf 11074183301)) (node (lf 117110136283283) (lf 9003002018649834406084) (lf 15033172003) (lf 117110136283283)) (node (lf 15503532199) (lf 140202699612375) (lf 17047535742) (lf 15503532199)) (node (lf 16510288050) (lf 2023635) (lf 16510288050) (lf 16510288050))) (node (node (lf 92918464454791) (lf 1695939) (lf 3178821) (lf 92918464454791)) (node (lf 13745371906056) (lf 1108007568553951430) (lf 15033761888) (lf 13745371906056)) (node (lf 1532077) (lf 1153045214564909264) (lf 1532077) (lf 1532077)) (node (lf 1548349) (lf 17114783959) (lf 1548349) (lf 1548349))) (node (node (lf 1171471) (lf 7449731143) (lf 3285391) (lf 1171471)) (node (lf 14832328845) (lf 68725987057755) (lf 15033172035) (lf 14832328845)) (node (lf 11879702695) (lf 1007723) (lf 11879702695) (lf 11879702695)) (node (lf 16980091061) (lf 68727664902236) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 1597587) (lf 14295867589) (lf 17249067233) (lf 1597587)) (node (lf 29138736029715) (lf 5839151123) (lf 139648178307096) (lf 29138736029715)) (node (lf 99517413531813) (lf 1826911) (lf 15302656096) (lf 99517413531813)) (node (lf 29140413874196) (lf 60480387940400) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 1105927) (lf 14564253893) (lf 3326231) (lf 1105927)) (node (lf 117108257235077) (lf 9003002017000365523092) (lf 1884195) (lf 117108257235077)) (node (lf 15503515783) (lf 14967038159) (lf 15503515783) (lf 15503515783)) (node (lf 1515701) (lf 2056371) (lf 1515701) (lf 1515701))) (node (node (lf 92918464454789) (lf 6241787981) (lf 3342663) (lf 92918464454789)) (node (lf 101165338624136) (lf 123709622509721) (lf 1925288) (lf 101165338624136)) (node (lf 4094009381) (lf 1099008066820260004) (lf 4094009381) (lf 4094009381)) (node (lf 12685107381) (lf 2023639) (lf 12685107381) (lf 12685107381))) (node (node (lf 13892706439) (lf 13893165199) (lf 11275468816) (lf 13892706439)) (node (lf 120958896734348) (lf 68725987057741) (lf 1884355) (lf 120958896734348)) (node (lf 16040452239) (lf 2056427) (lf 16040452239) (lf 16040452239)) (node (lf 17248493745) (lf 9445872513900345131228) (lf 17248493745) (lf 17248493745))))) (node (node (node (node (lf 286725) (lf 1597507) (lf 2089087) (lf 286725)) (node (lf 792713258540826760) (lf 6510223437) (lf 10200834072) (lf 792713258540826760)) (node (lf 158336117121040) (lf 139103053766869) (lf 117661971955796) (lf 158336117121040)) (node (lf 11879653521) (lf 1067481769849749676) (lf 11879653521) (lf 11879653521))) (node (node (lf 1409392645) (lf 15369543813) (lf 3195139) (lf 1409392645)) (node (lf 46732801155093) (lf 14430134419) (lf 1597475) (lf 46732801155093)) (node (lf 125905692565637) (lf 12913288357932669026382) (lf 139653010145376) (lf 125905692565637)) (node (lf 6936804533563976614036) (lf 2023669) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 13355786375) (lf 118761216065672) (lf 3195179) (lf 13355786375)) (node (lf 47830433718291) (lf 47834259308566) (lf 17046683683) (lf 47830433718291)) (node (lf 828759099802173576) (lf 53332690051105) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12416524441) (lf 16980549861) (lf 12416524441) (lf 12416524441))) (node (node (lf 11342585993) (lf 15906480269) (lf 3342667) (lf 11342585993)) (node (lf 972878684850651272) (lf 1008925627905638552) (lf 15302295604) (lf 972878684850651272)) (node (lf 15906218149) (lf 1108016365720846534) (lf 15906218149) (lf 15906218149)) (node (lf 1548469) (lf 16980599003) (lf 1548469) (lf 1548469)))) (node (node (node (lf 9518817198302440767492) (lf 1614019) (lf 141304358887647) (lf 9518817198302440767492)) (node (lf 936845489248239752) (lf 15101206733) (lf 13087473688) (lf 936845489248239752)) (node (lf 811043) (lf 15101305045) (lf 14227955796) (lf 811043)) (node (lf 1482931) (lf 8523735087) (lf 1482931) (lf 1482931))) (node (node (lf 13221568645) (lf 1468216364241534982) (lf 3293443) (lf 13221568645)) (node (lf 117108257235091) (lf 50583239802900) (lf 14228414548) (lf 117108257235091)) (node (lf 8412526040113556504708) (lf 15101321431) (lf 1884267) (lf 8412526040113556504708)) (node (lf 9002857885867424645268) (lf 2007219) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 1122313) (lf 1695949) (lf 3309885) (lf 1122313)) (node (lf 1253401) (lf 1108007568621101266) (lf 1597608) (lf 1253401)) (node (lf 483363) (lf 1013431976714764496) (lf 483363) (lf 483363)) (node (lf 12550824091) (lf 16443547829) (lf 12550824091) (lf 12550824091))) (node (node (lf 13758505101) (lf 6376005711) (lf 3244383) (lf 13758505101)) (node (lf 1794203) (lf 9224371956933029675162) (lf 14228676692) (lf 1794203)) (node (lf 4228259887) (lf 9076870067985174806694) (lf 4228259887) (lf 4228259887)) (node (lf 2072765) (lf 9372081034554964132026) (lf 2072765) (lf 2072765)))) (node (node (node (lf 1335431) (lf 1613893) (lf 1153061708850118878) (lf 1335431)) (node (lf 14161240211) (lf 5839167571) (lf 15302066200) (lf 14161240211)) (node (lf 1859747) (lf 14832804045) (lf 15436791894) (lf 1859747)) (node (lf 1482805) (lf 1076488969238724782) (lf 1482805) (lf 1482805))) (node (node (lf 13221666949) (lf 15503777927) (lf 3211543) (lf 13221666949)) (node (lf 10268876933) (lf 8117540287063797563540) (lf 15033720928) (lf 10268876933)) (node (lf 127004935774343) (lf 14967070935) (lf 16912449643) (lf 127004935774343)) (node (lf 135252279705766) (lf 2023603) (lf 135252279705766) (lf 135252279705766))) (node (node (lf 9731907719) (lf 1794255) (lf 3227973) (lf 9731907719)) (node (lf 17593863946248) (lf 123709622509781) (lf 1867944) (lf 17593863946248)) (node (lf 1433763) (lf 15504023779) (lf 1433763) (lf 1433763)) (node (lf 68723570860085) (lf 2089207) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 9731956871) (lf 14966989007) (lf 3252619) (lf 9731956871)) (node (lf 120956615032972) (lf 68725718605909) (lf 15033983072) (lf 120956615032972)) (node (lf 16040468655) (lf 1941739) (lf 16040468655) (lf 16040468655)) (node (lf 16980091053) (lf 68727664902204) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 873787397950718084) (lf 15369609413) (lf 17249050849) (lf 873787397950718084)) (node (lf 46730922074131) (lf 14430150867) (lf 1376291) (lf 46730922074131)) (node (lf 99517145063557) (lf 53332690034775) (lf 15436873824) (lf 99517145063557)) (node (lf 32988905898004) (lf 1007699) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 1543577607) (lf 14564237449) (lf 3244321) (lf 1543577607)) (node (lf 117110136316053) (lf 9003002018649834291348) (lf 1884323) (lf 117110136316053)) (node (lf 8486285992611741450374) (lf 17114587351) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12416622761) (lf 1859795) (lf 12416622761) (lf 12416622761))) (node (node (lf 9731907717) (lf 6241755205) (lf 3195211) (lf 9731907717)) (node (lf 118757524668552) (lf 14564384921) (lf 16912810108) (lf 118757524668552)) (node (lf 7315234853) (lf 1062975421309026468) (lf 7315234853) (lf 7315234853)) (node (lf 1548475) (lf 2056315) (lf 1548475) (lf 1548475))) (node (node (lf 927837190414786694) (lf 16040845519) (lf 98965710602256) (lf 927837190414786694)) (node (lf 1261710) (lf 68725718556749) (lf 1925187) (lf 1261710)) (node (lf 11879702697) (lf 1941613) (lf 11879702697) (lf 11879702697)) (node (lf 12617973936) (lf 9445872513900345000124) (lf 12617973936) (lf 12617973936))))) (node (node (node (node (lf 548871) (lf 565315) (lf 69827176546398) (lf 548871)) (node (lf 936828446616682632) (lf 6510223377) (lf 10939990040) (lf 936828446616682632)) (node (lf 1335331) (lf 14832853205) (lf 123159530176596) (lf 1335331)) (node (lf 1466419) (lf 1135037413930401964) (lf 1466419) (lf 1466419))) (node (node (lf 2483134469) (lf 125907840311429) (lf 3227907) (lf 2483134469)) (node (lf 46732801122309) (lf 8043744303020015894674) (lf 1335363) (lf 46732801122309)) (node (lf 125906229436549) (lf 123710025195735) (lf 1884388) (lf 125906229436549)) (node (lf 9002857885867424759972) (lf 2056437) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 11208351879) (lf 647235) (lf 3309867) (lf 11208351879)) (node (lf 47830433718279) (lf 51682885550102) (lf 17046986878) (lf 47830433718279)) (node (lf 828759099802157192) (lf 53332622934048) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12416622761) (lf 16980549845) (lf 12416622761) (lf 12416622761))) (node (node (lf 11342651529) (lf 8707854109071898083468) (lf 3277149) (lf 11342651529)) (node (lf 1269787) (lf 6376104027) (lf 15436513332) (lf 1269787)) (node (lf 15906349229) (lf 1108016365720846502) (lf 15906349229) (lf 15906349229)) (node (lf 16980091061) (lf 16980598971) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 1106053) (lf 1630403) (lf 1153061709118619886) (lf 1106053)) (node (lf 5570224147) (lf 14027432081) (lf 116558433779736) (lf 5570224147)) (node (lf 1351843) (lf 15101305037) (lf 139652204838996) (lf 1351843)) (node (lf 12148170899) (lf 140203773452463) (lf 12148170899) (lf 12148170899))) (node (node (lf 11074117765) (lf 14430101703) (lf 3326211) (lf 11074117765)) (node (lf 12147925139) (lf 46734747664404) (lf 14362001443) (lf 12147925139)) (node (lf 11745435815) (lf 15101321423) (lf 1925350) (lf 11745435815)) (node (lf 12349489318) (lf 2056439) (lf 12349489318) (lf 12349489318))) (node (node (lf 13745036271623) (lf 1679555) (lf 3162431) (lf 13745036271623)) (node (lf 18143619768341) (lf 1108004270019068102) (lf 14228455508) (lf 18143619768341)) (node (lf 10994736881380318609442) (lf 1153045214564942040) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 16845856923) (lf 16443416757) (lf 16845856923) (lf 16845856923))) (node (node (lf 13758472325) (lf 7449747535) (lf 3318163) (lf 13758472325)) (node (lf 14832328853) (lf 1810525) (lf 14362001475) (lf 14832328853)) (node (lf 7449485359) (lf 893035) (lf 7449485359) (lf 7449485359)) (node (lf 12685058221) (lf 2072701) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 1597575) (lf 46734412128261) (lf 1148555360443678942) (lf 1597575)) (node (lf 945853788618653843) (lf 5704933395) (lf 15436283928) (lf 945853788618653843)) (node (lf 1351717) (lf 16980353237) (lf 14362173526) (lf 1351717)) (node (lf 32988906012708) (lf 1144045712696787118) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13221798021) (lf 127007486173319) (lf 3227927) (lf 13221798021)) (node (lf 12147957909) (lf 9003002018649834406036) (lf 1867811) (lf 12147957909)) (node (lf 15503581351) (lf 17114587355) (lf 17046683755) (lf 15503581351)) (node (lf 16510288038) (lf 2056419) (lf 16510288038) (lf 16510288038))) (node (node (lf 10268778631) (lf 1053962173398220994) (lf 3293509) (lf 10268778631)) (node (lf 17593863929864) (lf 14564384981) (lf 1884328) (lf 17593863929864)) (node (lf 1532079) (lf 130307497435301) (lf 1532079) (lf 1532079)) (node (lf 68723570810925) (lf 16577781975) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 11745239183) (lf 16040730831) (lf 3187075) (lf 11745239183)) (node (lf 120958896783508) (lf 53332555767885) (lf 1867843) (lf 120958896783508)) (node (lf 11745419407) (lf 1958123) (lf 11745419407) (lf 11745419407)) (node (lf 174826577149998) (lf 141304224653533) (lf 174826577149998) (lf 174826577149998)))) (node (node (node (lf 1089541) (lf 13758931077) (lf 141304291885280) (lf 1089541)) (node (lf 46732801122323) (lf 14698586323) (lf 1376419) (lf 46732801122323)) (node (lf 125906229469349) (lf 53332690001999) (lf 15033262176) (lf 125906229469349)) (node (lf 103916265447589) (lf 1007667) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 4764803079) (lf 118761216065732) (lf 3178789) (lf 4764803079)) (node (lf 12147925125) (lf 1761367) (lf 1925155) (lf 12147925125)) (node (lf 97318121824421) (lf 17114587343) (lf 97318121824421) (lf 97318121824421)) (node (lf 12416622745) (lf 1859763) (lf 12416622745) (lf 12416622745))) (node (node (lf 92919001325701) (lf 15906513101) (lf 3244363) (lf 92919001325701)) (node (lf 118759605084308) (lf 15101272277) (lf 17047027838) (lf 118759605084308)) (node (lf 12685025453) (lf 1099004218327990436) (lf 12685025453) (lf 12685025453)) (node (lf 16980091067) (lf 8523849851) (lf 16980091067) (lf 16980091067))) (node (node (lf 2951623176328392572936) (lf 14966972559) (lf 117657408552976) (lf 2951623176328392572936)) (node (lf 1818778) (lf 12839492372788973043788) (lf 16912449603) (lf 1818778)) (node (lf 11879702673) (lf 8389501005) (lf 11879702673) (lf 11879702673)) (node (lf 17181409464) (lf 9445872513899808129212) (lf 17181409464) (lf 17181409464))))))
set_option maxRecDepth 65536 in
private def p2651003 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be0d783b5036d 0x6960d283ad0359 0xb0a0d6c18d0365 0xe7420541b7852a) (w 0x98e13180708817 0xffe20183a707fd 0xd761ae83a906c1 0xd9a1b0c17b00f9)) (q (w 0xad21dac3b5077e 0xada15ac2bd0756 0xf1c1fd82bd8772 0x100e14a82ac87f7) (w 0xb4229cc3d30599 0xff2165c2cb0766 0xb02168c3e30832 0x11e422e453b852a))) (q (q (w 0xcc420d834e88bb 0xb8c17085068a7b 0x150609981ae8a7f 0x12222a1c3d50365) (w 0x6ca2a2c1c30382 0x8c4167454787b6 0x152e1ef84068a93 0xaca2a6c39d080d)) (q (w 0xf7c204454f8436 0x154e11982ca8aa3 0x5622aac4350191 0x86c15a45578302) (w 0xf241e384e08ab3 0x111c23784628ab7 0x6a2223c14f0496 0x15760598463831e)))) (q (q (q (w 0x157e1e481e707f9 0xaba2b0c131035d 0xf9c0ac4563852a 0x159e23a84368acb) (w 0xc5c2b4c3c7056d 0x10dc23a846c8ad7 0x10ee218843a886f 0x25a236c233059d)) (q (w 0x2c40c9856d81d2 0x15c60c9801c8adf 0x6ba2b9c1f30351 0x6342b94575825e) (w 0x50a2b9c3c70186 0x6d22bbc10f0222 0x6d22bcc3b30782 0x15c40da457b87aa))) (q (q (w 0x15c609983d9046a 0xb0a2bec3310201 0xf6c0da457f8816 0x15622c0c1110226) (w 0x2d40724583862a 0x1616110835e81cb 0xd641af8165070d 0x7840f881588b0f)) (q (w 0x16261dd841683e3 0xb022c5c47508bd 0xe041ac458d8642 0x78c0fa81588b1f) (w 0x7d6218842e83c7 0xf0a217c18f012d 0x2bc23144318322 0x16460c8815888c7))))) (q (q (q (q (w 0x5622c9c3df07e5 0xa1c1a443eb87d6 0x10a4213800c8b2b 0x66c1d082ac884f) (w 0x4dc2c881b28853 0x6340d345918222 0x3e607580f88b2f 0xfca2ccc0eb02b1)) (q (w 0x92a2cdc2ad073a 0x76c0ac445f88be 0xeec0d541db83de 0xcdc07682ec83df) (w 0x2940cd433787d2 0x16761c1835a87d3 0x108621184210019 0x14ea211c0e901fd))) (q (q (w 0xdec1f5453b8642 0x42408583e887d7 0x8a6114835e8b3f 0x137a2d0c0e901ed) (w 0xf0a2d1c4d10642 0x15ba2d2c2a10326 0xc5c15b456f8542 0x16a614e82cc8b4f)) (q (w 0x7360e781cd0785 0x73e125845d08d5 0xd320bbc17700f9 0x9841ad445d865a) (w 0x7740ac446b86be 0x57e10181ff02be 0xc9e15183270591 0x16ae1ed82a5059d)))) (q (q (q (w 0x7a60ee81e902b1 0xe5a2d6c3310821 0xd541b345af84f2 0x16ce03080e48b63) (w 0x16a22dac1370361 0xe241b242d585aa 0x16de07580f68b53 0x322dcc04506d1)) (q (w 0x1d404541f583ea 0x16d61ec85b48117 0xb022ddc3d90359 0x5cc0d745bd8456) (w 0x16fe01780fa82e7 0xada2e0c3d50359 0x8ac2d445c38616 0x5ce0b982028b53))) (q (q (w 0x864125858b08a9 0x104c1d7841488ab 0xbc0b1812a8827 0xd861408360882b) (w 0x5da131c03104c5 0x43c20a4047808e 0xdee1bd83ec82ef 0xe521c9c3770725)) (q (w 0x844153439586ee 0x4f6088813c854f 0xe121cbc377072d 0xdd41c3438586ea) (w 0x4ae087812a86eb 0x4b2094c10f0251 0x6ec2e0412d821e 0xfb61bb85ae870f)))))) (q (q (q (q (q (w 0x8b210cc2070431 0x42408c422d8412 0x10561e585848233 0x8a22c2c3c50b39) (w 0xf642c842298796 0x15c610785708b17 0x32216c42d0019 0x10ac0064425884a)) (q (w 0x53e222814e801b 0x92a215c4610495 0x11dc227424b88ca 0x110623c8440888b) (w 0x53a212c4790849 0x11d4219414f88f2 0x113e23a84588867 0x10aa006c4730019))) (q (q (w 0x11bc22b442b88e6 0x1166237846888af 0x72216c46f0859 0x84400e425384a6) (w 0x836106801c8423 0x72230c4a50039 0x83c00e4205840a 0x84e109801c841f)) (q (w 0x72127c24f0039 0x13b400e4465899a 0x11be281801c88d3 0x72239c4f10039) (w 0x123400e447589f6 0x7627a801c88ef 0x95a00dc01b04ad 0x4c12b44798952)))) (q (q (q (w 0x5e00b82568027 0x118212bc4c108f1 0x129c1024461820e 0x84e08a8212840b) (w 0x11a2232c49f08c9 0x131c2374469895a 0x11ce258847288df 0x11da23ac4bd08e9)) (q (w 0x12d400e4477890e 0x11e62c581ae803b 0xad415082230421 0x12361e3830b056e) (w 0x4cc252c3d906d1 0xe140b383fc8953 0xadc15a82610772 0xfee18583fb078e))) (q (q (w 0x12b62bc81310421 0xe12258c13306cd 0x5842b244c182ca 0x10420b0c3ff07fa) (w 0x5fc0ac44cd87c6 0xa1412541838306 0x10e406542858506 0x6ec0d9400d801a)) (q (w 0x13b61ed8439831a 0x1332278c099055d 0x13d620c833d07a6 0x100227dc2d7056d) (w 0xc4c2a74503862e 0x1a402e808c8a9f 0x162e20c84cc8acb 0xab2045c0550115))))) (q (q (q (q (w 0xb5c166459185de 0xf6c19e859d853a 0xfce1b983f28b5f 0x5b60b6816f0811) (w 0x5be10582070555 0xb222e0c18d0355 0x6a22e2c3d70462 0xfca2e3c18d0376)) (q (w 0x27417f43f386de 0x117c215842708ce 0x119e0f985c08857 0x17060d583bb07f9) (w 0xdc61b98371080d 0xd921b9c3c90b81 0xdc10645c18462 0x172e09b81b88b93))) (q (q (w 0x152614e82d70a91 0x83a2e4c10f0b91 0x30c23345cd8036 0x171e06185c688cf) (w 0x171a236c3db08d9 0x17122e3c3cf03ca 0x9122e2c2d7053a 0xedc1b245cf8462)) (q (w 0x44c08781a68ba3 0x8bc11985cc8ba7 0x1714206836a8b9b 0xb411f436b8462) (w 0xa94108402d848a 0x103613b8396848b 0x1192095c2210255 0xc2c15a45c580ae)))) (q (q (q (w 0x57e0b9815e8bab 0x4f22dcc0430b71 0x126024817906c6 0xb3a09ec07701f9) (w 0x15c10842cf8af2 0xa1e143834a86c7 0x862095c2230255 0x402229c42108a6)) (q (w 0xf542c5407d80fa 0x175e05784648b17 0xb42095c12b0569 0xab22ecc1ed062e) (w 0x88415945db814a 0xb7c09545dd85be 0x175e05f85d68257 0xb9e17382e90559))) (q (q (w 0x81c10580a5055d 0x177e1ef83a285d3 0x17861598035056d 0xad20b7c2f902dd) (w 0x16322f1c0c10446 0x37a2f2c20b0412 0x88415c45e785c2 0x59409445e98796)) (q (w 0x17b60f683fe8bd7 0x140a1abc3570575 0xd5420a4503878e 0xd76110835c8bdf) (w 0x8022e1c3c70b85 0x9841c245f18306 0xb5c1e3854e8be7 0x40c2ca454f853a))))))) (q (q (q (q (q (q (w 0xf1c05c85a68beb 0xcee19d85528b4f 0x26415780b909d5 0x2f411082b48bef) (w 0x17e615082b6817b 0xd7a2fdc2a10bd1 0xcbc1a645fd86aa 0x18061e385d88bff)) (q (w 0x9d613a82770825 0x2f2219c4330895 0xa8c16640bd85c2 0x1840e180e48547) (w 0xf2c05c82b881cb 0xd641e284fe8573 0x17ac1ac444b82de 0x17ae1d583bd06be))) (q (q (w 0x15c10281930ada 0x6fc0e280d900c2 0xabc04c80dc81b3 0x13aa102c2070416) (w 0xae606c82050572 0xae42f580bb01b9 0x71406c820509d6 0x17dc06f40d9837e)) (q (w 0x36606c820b040e 0x112a0dfc0ad0bf5 0xb74277420582ca 0xc9421b80c88573) (w 0x9240058007048e 0x82c10482c50582 0xb6c2778405019a 0x1662003c0d909e6)))) (q (q (q (w 0x105c07f8205071e 0x13fc1e283e306be 0x129c17084eb02de 0x3641aa83d909fa) (w 0x362003c31b000e 0x1c160400b85ba 0x82c104800b09de 0x3642f282b8800f)) (q (w 0x13ca003c0070a02 0x1e06c800705c6 0x13e2005c3d5082d 0x6d2003c4f7000e) (w 0x11416740c98266 0x13da021c3db0086 0x36a022c0070442 0x1c06cc0df047a))) (q (q (w 0x13ac103820b09e2 0x6e2003c1c3008a 0x8e4122404587aa 0x5be1eb82cb059a) (w 0x155a102c175072d 0xf640d8423d82fa 0x91e14a82c4848b 0x10c2124c3d70a91)) (q (w 0xdc09442b987b2 0xb3e1aa84a8806f 0xb6e144828d002d 0x11c192c1c3035d) (w 0x5ec14083948863 0x16cc055846082f7 0x2fc230439581be 0x10de0de8572817f))))) (q (q (q (q (w 0x6d409880af017d 0x76a05fc1bd031a 0x69c225c4bf020e 0x6f40c680bf074a) (w 0x11820d3c1bd0aea 0x6bc0e881310126 0x68c08d857502b2 0x2fc1d781a70066)) (q (w 0x6f40c684bf020e 0x130c14a85de817f 0x42c1e783c90956 0x15d4225411b821a) (w 0x6f40c6811b0352 0x150c26240bf817e 0x2fe0de818d017e 0x2fc25783db0359))) (q (q (w 0x4dc2d840bf837a 0x2fe05f849c8237 0x11820d1c54d0585 0x69e00980170036) (w 0x17a20d6c1230b09 0x17021d7c29d05ae 0xee4169444b86aa 0xa541d14417882e)) (q (w 0x100a253c10d0216 0x19c06d440385f2 0x10461e8841089e7 0x13de1e582210575) (w 0x13dc1aa83150b0d 0x12ec25b83cb0442 0xda227ec3ef097e 0x4842308135046a)))) (q (q (q (w 0xa8425d84b7082a 0x66a09ac3b3077a 0x42c09a84fd0132 0x127405f84a10212) (w 0x6440d841358956 0x12ec11e813308c3 0xf5425f8107093a 0x129c1ef84c503fa)) (q (w 0x42c0cb81d30386 0x4d405f84a10212 0x13f62cf8484894f 0x2fc2508135094e) (w 0x2fc2cf84a0826b 0x14060e181fe894f 0x99613281690709 0x12140e184f30939))) (q (q (w 0x42c0cd4549894e 0x153605f84a10212 0x15262a485578132 0x169a2b6c3b90575) (w 0x2a22b9c3b905c2 0x2400281d90866 0x152409a814d0292 0xa641f083a2800b)) (q (w 0xbfa004c10d0216 0x140cb40a984b6 0x1284084810b0a9a 0x17c41314005817e) (w 0x3ac1dc81690576 0x3ec07b83fd07fe 0x41c2a6809903da 0xc2c20e83c7097e)))))) (q (q (q (q (q (w 0x4d426185490956 0x11140fb840a821b 0x76406784490586 0xc842a68197068e) (w 0x424085810d0966 0x4d40a6814b0292 0xbfe00280bf0942 0xd2406781f70afd)) (q (w 0x113422284590152 0x52c0a481d90892 0xc842a48135029a 0x42c2a68009032e) (w 0x1405f84a10212 0xf6408d400585fe 0x1408684b28013 0x142ec84c4800b))) (q (q (w 0x130c2a484ab078e 0x70c06f4005826a 0x43625f81a68153 0xc5c08dc59f0955) (w 0x13ea09ac0bf0942 0x57a0a4c29d078e 0x13f40e184bf020e 0x12da0a5c0bf0942)) (q (w 0x12ac14e82d70bd2 0x26400284af0296 0x1284084810b0336 0x46c2424109817e) (w 0x1425782dd05ae 0xe5205fc0bf0942 0x12bc05f80e30086 0xada021c1c1000a)))) (q (q (q (w 0x107c25b830d0796 0x12ac14e8405017e 0x26400284af094e 0x10c24281090a9a) (w 0x42c09a85688217 0x12ac14e854d0132 0x12bc0218485094e 0x382021c0bf000a)) (q (w 0x12b4070c05f0aae 0xa9405f8107038a 0x1212085c005095e 0xa74255810b094e) (w 0x422085c005095e 0x1425783d306d6 0x12ac02184c50266 0x93a084c4bb094e))) (q (q (w 0x4340c9813101c2 0xccc19c8543035e 0x42424281c50a72 0x1425781070216) (w 0x127402184c5017e 0x1e003848a800b 0xb840df404385d2 0x3861e585dc817f)) (q (w 0x92a083c2df0919 0xd5a084c2f105ee 0xff41ff83730772 0x42e06181f3062e) (w 0xee40b285f30575 0x7cc2af837307fe 0x4361e383170186 0xffc08dc26501f5))))) (q (q (q (q (w 0x52e0028452826b 0x5361f184190821 0xc9a0afc1c1035d 0x8b20cbc3d70462) (w 0x96c1a341a788b6 0x1421041bf8692 0x7ce002842483b3 0x109a0fac00503e9)) (q (w 0x14216424f800a 0x53e002814e84b7 0x111a006c0050019 0x142154265800a) (w 0x7160e28498800b 0xba628985ef0a29 0x7217fc3550961 0x148400d8013002e))) (q (q (w 0xb361ed82cc864f 0x59c07d4339854a 0x70c0d9435782d2 0xdce1e083b306d7) (w 0x165a0f9c1f30aa9 0xc7422f4395837a 0xf6406443a3863e 0x2ec17082b48193)) (q (w 0x113c11643e18446 0x2ac06f422d88be 0xa1e081828681bf 0x69a1ffc2e301c5) (w 0xf640dc41a783ea 0xddc1bc84b08817 0xdc1ac437787b2 0x2d406d403786b6)))) (q (q (q (w 0x10461ec843886f3 0x7ca210c3ad0361 0xf7c1fa409f813e 0x109617c85da83e7) (w 0x112a213c2d908b9 0x11440fb442b87ae 0xbcc14241f7829e 0x7d2179c3470692)) (q (w 0x14ba216c0c5018e 0x8542b1437786ee 0xb561ed82d48867 0x111620e83110bd9) (w 0x136a02fc05f06f1 0xb6c1b0437786ee 0xd4420980ed0522 0xcc420d857d01fe))) (q (q (w 0xc4409a436186ee 0x81c0a54135883a 0xaac12c834a8827 0x9740a541098212) (w 0xaae011814a84b3 0x672084c1090495 0x7b409a43f187e2 0xa440098070826b)) (q (w 0x5a41c083e50512 0xf141fe835101f6 0x1074188844503da 0x115c10c407186ee) (w 0x9cc11641698886 0x9ce09d8368845b 0x1e00380a7013d 0xdaa025c0750095)))))))) (q (q (q (q (q (q (q (w 0x964157409f87aa 0x7b40ff40a7855a 0x44c08881b084b3 0xc461c181288523) (w 0x11e20acc37702b1 0xddc0f1435186ee 0x76e1bb81da83c7 0x7a21b5c3770b0d)) (q (w 0xddc0f841e986ee 0x4e1bb801283e3 0x60a0b0c37702c1 0xddc00b418386ee) (w 0x6e1bb801a802f 0x8f2223c3770b99 0xddc16d423d86ee 0x13a40a684e685b7))) (q (q (w 0xdde1cf83f4829b 0x4d604c813509c5 0x11921fac23d03f9 0x80a224c0130036) (w 0x7fc0ef844b847a 0x5a60b4811883bf 0x113627280a50929 0x1004035806d0709)) (q (w 0x774225438581f6 0x112e20d81dd83fe 0x352227c0770109 0x7042254451809e) (w 0x112e1ea81c10522 0xe52229c58b09b9 0x77a1cac3cd023e 0x3ac1fa41df8382)))) (q (q (q (w 0x1474167851a87eb 0x104052800688b3 0x112600b8448800f 0x32222dc1e303fd) (w 0x16dc0ac445d831a 0x12a423a41e383c6 0x11e61fa80f688bf 0x4d2242c12f02bd)) (q (w 0x1c6271809900e2 0x117a09ac41d03bd 0xe34204445f8426 0xb3c1f682fe8813) (w 0x15d40f442ff87b2 0xfd60f483f48917 0x462246c3bf0371 0xd9a0adc19902b6))) (q (q (w 0xc3c00d449987da 0x16f4121449d8606 0x4040bd85888943 0xbf417a826482f7) (w 0x614197804684cb 0xfd40fe80ff01fa 0x7040af857503d2 0x57e230823c808f)) (q (w 0x3d20eec1c103b9 0xa415740f581da 0x10b2014c19b014e 0x9f4266432f80a2) (w 0x3ea1f1c3e3081e 0xd7c1ac802f07ee 0xde6030837887eb 0xf1411280b507e9))))) (q (q (q (q (w 0xfd602b80da816b 0xf141ac831106bd 0x894093835e8623 0x11862a28258881f) (w 0x8f62bb823d0289 0xc4410a84f101b1 0xa540ca81c3016a 0xfd423240b589aa)) (q (w 0x103c0e480b708c6 0xf141aa80b50992 0xfe401b40b589aa 0xd5405a81eb03ce) (w 0x135424483c509ae 0x4842fe403788c2 0x15142a040b5844a 0x2ac27940b7806e))) (q (q (w 0x2ac02f84748157 0x2dc24b81cb0ac2 0x5d40044037806e 0x17e24c83688013) (w 0x29a055c1c708b9 0x101a05bc0430316 0x163410b82f1045a 0xa405382ad073e)) (q (w 0xa614a80430ac6 0x52a053c1c103fd 0x97406380c5003e 0x85415681b70622) (w 0x135c05283550ac6 0xa5426584c909aa 0x52e0e0825881b3 0x104426b417581b2)))) (q (q (q (w 0xe540558526832b 0x5d60ba80ab832a 0x582038c0a500e1 0xf1410080090b22) (w 0x146a004c4d509ae 0x52c00441c9826a 0xc8418d829500e2 0xe540e4400982ea)) (q (w 0x5d41908009032a 0xf14219835e8013 0xc8418d80710972 0x174a038c115021e) (w 0x127c03883c9038e 0x137a004c1750012 0x5d418d83ef08a6 0x6560ef80370012))) (q (q (w 0xc6c0ca858b098d 0x7b401b800902ea 0x5d60e0857a8013 0x366269832101b1) (w 0xb3a0cac1c10a81 0x70427380b50ae2 0x29422680b5878a 0xa422c41c7819a)) (q (w 0xdc406380c50456 0xa614a81b70582 0xc840e085410a39 0x2d427241c98052) (w 0x2d606c81c70392 0x1c425180a50051 0x107401b80d9016a 0xde05580298012)))))) (q (q (q (q (q (w 0x106426f81950a65 0x79c01b40098012 0x163a004c0090052 0xa2c0434029843a) (w 0x1c61ec85ca806f 0x74404a82eb054d 0x65a04ac1910572 0xf3408540ab85b2)) (q (w 0x36620d85ac816b 0x69a085c3cd081d 0x82415541978412 0x71e1038454834f) (w 0x77a0afc1fb02bd 0x2d408641c98832 0x43601f81a6816b 0x69e14682890025))) (q (q (w 0x3ea01bc079006d 0xa242ff41d184c6 0xec41df81b283d7 0x81e11a820e83f7) (w 0x1634115848d06d1 0xea41fe420987b2 0x6341224217876e 0x62c0cd41bd837a)) (q (w 0xc4401985d4843b 0xd54110841505be 0xc141898448845b 0x8d402a804a848b) (w 0xc840a6404b8276 0xcc2df40558636 0xc5c11084150622 0x5fc0b0414d86aa)))) (q (q (q (w 0x7d414241618402 0x65c2c6820b0532 0xc841b883490506 0x9661dd840a8417) (w 0xc6c07f4283826e 0x133c0a684d48533 0x3ea155c1ed0012 0x402167c0690182)) (q (w 0x1e400942eb80f2 0x8140a04085810a 0xd5409082288283 0xe241da81b8840b) (w 0xc84104839d080e 0x9e40a0420987b2 0xed40cd84a9022e 0x5060998187077e))) (q (q (w 0x12a42dc8063041d 0x44c1df81930282 0xfc0cb414187b2 0x10640a081b4807f) (w 0x70409983d903be 0x70414881c88283 0x824274418787b2 0x4d4099814109c6)) (q (w 0xf640e08291030e 0x6240cc41418556 0x65e05885a08313 0x134c16f822d07f5) (w 0x52e0a080990296 0x82a0cdc23b06c9 0x26c05080c7019e 0x101c1c4819a819f))))) (q (q (q (q (w 0xee41ee82bb0ad6 0x7b418b821707fa 0xc841e3809907b2 0x133a0a5c1410296) (w 0x240a581ed014e 0xd5c0b08262814f 0x11e20a5c1ed01f6 0x6d625a819b8382)) (q (w 0x8ec193827304a5 0xaec2b5821b0062 0x46c20083b70772 0x3dc07d80ed029a) (w 0xf641e384b5032e 0xc5c0da831703da 0x264004850703da 0xc6053841d0282))) (q (q (w 0x13dc08d85d10801 0x68c149822b0712 0x26406782c3058e 0xf6418b83c70642) (w 0x65426740a783da 0x5040048031014e 0x128c04c819a8063 0x24270831703da)) (q (w 0xff40a5856c814f 0xc5c0f6841d088a 0xe1414181e2819f 0x3ec0a6847d00d6) (w 0xc5c0f6810300d7 0x128c2ad80cf09c6 0x1aa07bc00909c2 0x138c02a80f70b2a)))) (q (q (q (w 0x7b418b80a7019e 0x128c27081410132 0xc601880090ab6 0x88c1b4813b08dd) (w 0xee415d856b0476 0x53408d8503076e 0x131c1e381970336 0x2641ec81ed062e)) (q (w 0xfa02ac1410062 0xfe16182c5063e 0x133a02ac60100a9 0x154004850f030e) (w 0x88c23b40318062 0xee412c82bb0276 0x65c0a6811b0a06 0x26418b81ed0336))) (q (q (w 0x123c1e384870282 0x116a02ac0090062 0x10740e181730522 0x72035c05507b2) (w 0x2a2053c0ad0176 0x6bc09d80a70a7e 0x154004806b0386 0x29e1ea83e280d7)) (q (w 0xf1c182829f0565 0x9e01381188153 0xe4409c823706d9 0x44c0888174815b) (w 0x33e12b82108177 0xadc06e82a106c5 0x15207bc2e107c2 0x2e415d4113816a))))))) (q (q (q (q (q (q (w 0xf8c1e884d68233 0xf1c26f82d1048a 0x88408c413983da 0x4661e383fd0772) (w 0xf1c24084bd02c1 0x165417781190226 0x4e419084d5068e 0x584240411383da)) (q (w 0xc5c24b84bd0206 0x5a08cc3c700aa 0x2d408c40ad815a 0x134c08981ed0a02) (w 0x46c2b98502816b 0x44e0f683170172 0x46c0bb81ef0a05 0x119208cc0c301f6))) (q (q (w 0x462045c5650116 0x4660f68317078e 0x88405e83e10621 0x3f40758182817b) (w 0xb8405c82b481d7 0xd641fb80bc8237 0xf1c26b822106aa 0xa3c1458448817b)) (q (w 0xa7c05682108273 0x30c15d81e30766 0x6b408583f7032e 0x1541ac802903ce) (w 0x2f426b822106aa 0x127c1a080b5078e 0x26c0fa402989aa 0x81c12140a18142)))) (q (q (q (w 0xb8403380bf0442 0x2d62f7810f040a 0x7f205ec0130421 0x7ec0d78415027e) (w 0xa429381ed0382 0x44c0de8054817f 0x50601480bf0266 0x17bc05a811f00a9)) (q (w 0xa405f814100ab 0x2d61e384668053 0x4d205fc29f066d 0xa428e84d7097a) (w 0xa40898492823f 0x44c08c80308227 0x10dc0184119823e 0xc608f81190226))) (q (q (w 0x1ae08f802900d5 0x44e20084c10355 0x44c08380ad03e1 0xf041de829f0436) (w 0x170c2ea83b30772 0x2b616f830b078e 0x2d2083c13b0371 0x47c06180ad021e)) (q (w 0x134a018c03100d6 0xc408f80550052 0xb6c11a823e8053 0x38405480b30422) (w 0xa418582df0256 0x1541c1806b024e 0x17bc110810f06b2 0xf1c08f803106aa))))) (q (q (q (q (w 0xc611883688053 0x11a202ac3a50841 0x133a035c0290012 0xa428540a98052) (w 0x2ce11782c8815b 0x2ca05ac00909a1 0x842059c32b05b2 0x2cc2a98339005a)) (q (w 0xf6c16c8289045e 0xc1c05f40b38656 0x44408a8368817f 0x44e0e783228187) (w 0xf4c13d8281082d 0xa5c15641198202 0x454087846a823f 0x43c0a8835b06ea))) (q (q (w 0xc2087c4b9022a 0x45408884bd07ae 0xe9424c80c28063 0x454088810f097a) (w 0x64008806b02aa 0x2ec24f406b802a 0xc4239406b80d6 0x5400c801100d6)) (q (w 0x5619e82d28023 0xc604e80a304b5 0xda41b28179072d 0x84c107840500d7) (w 0x11d4008825307b6 0x43e03b81e88177 0xb4c05d833d08dd 0xf4c0088211041e)))) (q (q (q (w 0x117a05dc0bb08de 0x4460088465041e 0x97c094802b0481 0xae1b5835902ca) (w 0x56208ac2fb0695 0x11ba094c1b30322 0xb5c14e846d0162 0x4ae28783af0066)) (q (w 0x21618a83070109 0x4d618a83070025 0x11ba095c12b0a55 0x12920a0c55d0262) (w 0x644064414b86aa 0x3260e08133047a 0xecc18681d10575 0x61409f815f083e))) (q (q (w 0x4fe0e081dd03fa 0x7041a0841f03fd 0x4b41e5813e829b 0xbe07d802f02c6) (w 0xcc058856108dd 0x534292830d005e 0x70428c8029098e 0x137c26381c10916)) (q (w 0x6bc0ed8140805f 0x6ec26f811d0aea 0x143c263802f079e 0x8bc009402f8256) (w 0xe2c1324033888e 0x4761c4854a81f7 0x4ae2a585a90581 0xb32096c10301ad)))))) (q (q (q (q (q (w 0x9406b413f85ba 0xda2012c05100fe 0xf5c118835502f2 0xda03fc393072e) (w 0xbbc2f6403780d2 0x3d618380f48283 0x5fc0c181e901f1 0xab412e841281f3)) (q (w 0x8d4139414d855e 0x9841ba415187b2 0x67c0aac35f06b6 0xd5404a85bb03c2) (w 0xa841dc8153079a 0x6840aa4095854a 0x7341f3842f0b76 0xf640a980950786))) (q (q (w 0x2561e6818d06aa 0xd6c0b380af0355 0xd5409b81590246 0x25400c83cd031a) (w 0x640c681b88033 0x59c0d5401987b2 0x2561e6812306b6 0x11ca057c35502a1)) (q (w 0x6405784690012 0x17220a9c3550216 0xdd41b5835b02a2 0xfac1e182a704a2) (w 0xf340c6835507b2 0x8320a9c1530032 0x2541af803502a2 0xf340c683550246)))) (q (q (q (w 0x94c03540958032 0xd541ec80af041e 0x42c04a81530032 0x440c6807106aa) (w 0xd7c114820c80d7 0x1c4093811080e3 0x6341aa8107079a 0xf6403580110032)) (q (w 0xf6411c827280d7 0xd6c0f0837480e3 0xd42e482270356 0xd61e68355041a) (w 0xd41af81270175 0x30c09b809502b2 0xf340c683d906d2 0xd5403580710032))) (q (q (w 0x133a00cc06b0462 0x55c1bd4035816a 0x63c088406b87da 0x6941e681270352) (w 0x23607c808c812b 0xb52053c419014d 0xcfc08c40af865a 0x2ee04d821c816b)) (q (w 0x442061c0b10ab1 0xffc030805701be 0x91a030c1c305c6 0xab412e80d3021a) (w 0x11a06fc563052a 0x9c40e340478022 0x91c06f81b70006 0x3a414c812a81bf))))) (q (q (q (q (w 0x7c1b0811109be 0x37c06380c5029a 0xab4177825d05ea 0x54426480a50ac6) (w 0x12241aa801907b2 0x135426c84d709ba 0xa540048061008e 0x37e0098110808f)) (q (w 0xd7a083c0ed01d2 0x2c42fc410b844a 0x2b600480ac8163 0x1452086c2e70225) (w 0x9b42a540ad815a 0x2a426e411984de 0x2c02480448153 0xb741dc83c10596))) (q (q (w 0x178a005c33d027e 0xc0c1764049861a 0xc04070412381da 0xe8c2504127853e) (w 0x13401182f7049e 0x35c15680c5018e 0x14d42b1821501a2 0x334172829509fe)) (q (w 0x11c29182bf0552 0x9ac1788004818b 0xd240db83470082 0x13fc29a82c1037e) (w 0x28c0238523052a 0x10b401f80d4800b 0xc7c18e8109052a 0x314051809d000a)))) (q (q (q (w 0x148c14a84ff0a6a 0x1940644005808e 0x40c241853109ba 0x160238523000a) (w 0x14c426e81c50a81 0x8840154005800a 0xae1e583550bde 0xc7412582850229)) (q (w 0x167201fc2f3063e 0x95418c404187a6 0x654264409d849a 0x5641f582b8818b) (w 0x12616f8048818f 0x113a062c0c509cd 0x3aa064c1e901f2 0x4f40f440838106))) (q (q (w 0x29420140cd81e2 0x426194812281e3 0xa8a08ac30d069d 0x1562091c3d30666) (w 0x64c088412b8612 0x3fc13f80fc826f 0x123c023849081fb 0x4fe0528428827b)) (q (w 0x672095c2df0255 0x75c0f9814d82ba 0x55601982d282a7 0x55e16781970221) (w 0x2c62f180b10221 0x57600484030009 0x2f20afc1a70059 0x2f6146828905b6))))))))) (q (q (q (q (q (q (q (w 0x37a009c013019d 0x127418180cf802e 0x6c06740df861e 0x4e00b80128037) (w 0x178417680930419 0xa3400d40178566 0x2f615080bc8127 0xd2067c06d0891)) (q (w 0x30a0b0c60109ea 0x108a061c31505ae 0xa1c23d4163867a 0x119407480fc82cb) (w 0x160c07280570892 0x39605c82e101ba 0x11ec21880250911 0x404039807500f6))) (q (q (w 0xd2012c01f08ca 0x3e2039c4d10052 0x22203dc2010106 0x7a40fc8077019a) (w 0xcfc0674077893e 0x1d408080eb0112 0x2fc24f807702ae 0x5041c084d480ef)) (q (w 0x1cc20c83330892 0x1352039c0a70b16 0x22a041c2b50442 0x112409c806d01f2) (w 0x133c24f80bf0ade 0xbbc03984dd05f2 0xb8405c80828117 0x22c23d85f50912)))) (q (q (q (w 0x137418d82f9099e 0x20e19f82ef00e6 0x122403a85f508f5 0x15bc072810108ca) (w 0xbe42678083017e 0x24203ac07309ba 0x10b414d818b0136 0x1224073803b03ea)) (q (w 0x39407f8465004a 0xd1401f80bf0ade 0x136426580750686 0x167426885c7018a) (w 0xf5417c84cf0106 0x232012c07309ba 0x11ec09c803b80d2 0x13404d81f5009e))) (q (q (w 0x10b405f80d501a2 0x13642658345007e 0xf84244801f093e 0x13e17c84cf05de) (w 0x2fc09c805d0075 0x122402785f508f6 0x1674268802507c2 0x3141ea849f0106)) (q (w 0x137417c84cf0b8e 0xca012c2ef00e6 0x11942d580c30246 0xa7416b846d0bc6) (w 0x10942444033893e 0xe1c062829306e6 0x561ea8233002a 0x133c00a816308c9))))) (q (q (q (q (w 0x25426a403b8066 0x3140f285d70376 0x151416e85b2809f 0xa3c0b240738912) (w 0x41c10f806f04ce 0xdf419e80ff016a 0x13c03980a50b36 0xcc267803b001e)) (q (w 0x17423d400f804a 0x4fc08b82870072 0x3140838465043e 0x122400a80ef01e6) (w 0x13b40b184cf013a 0x16bc005833d01fe 0x312005c3ef0682 0x2c0074015870e))) (q (q (w 0x58426e400b804a 0x180401a400b8016 0xde40c985c4801f 0x1514019c09f01b6) (w 0x26400a80f10912 0x3c26e84d102ba 0x2e4019400b8016 0x2c26784890a8a)) (q (w 0xce19f82ea801f 0x1dc044810f00f5 0xc5424f806d01f2 0xcc2244039851e) (w 0x2fc143847b0072 0x9400584cf001e 0x9d406f400b89be 0xcc420d83530a7a)))) (q (q (q (w 0x11c16f84ce801f 0x134c00782d909a2 0x1192005c4df0016 0xeb402b80ed012e) (w 0x3dc06e84490756 0xf8408d80b90436 0x5a007c49f05c2 0x11241f283350aa6)) (q (w 0xa7416b854f0292 0x2a412283c709a2 0x5e267849f09ba 0x160c2248307001d) (w 0x392007c2e10172 0x135a007c00f04aa 0xdc09a40258492 0x12c232805d0bc6))) (q (q (w 0x17d423d84d70ade 0x122420280250b46 0x4d2012c00b001e 0x4e4046808700f2) (w 0x174060806901ea 0x135c2b7804b08ca 0xb5c2d185f508f6 0x127c0078489004a)) (q (w 0x1192007c00b080a 0x12426940258ade 0xac26a400f801e 0xfbc0128439046a) (w 0xd32007c00f07b2 0x49c16f80e1017a 0x3e00784d6804b 0xcea00bc2a9002e)))))) (q (q (q (q (q (w 0x3c05484d105ae 0xf1c00b80b10552 0x2a426882d709ba 0x137418b82a9001e) (w 0xa94232400f801e 0x4b200bc49f02aa 0x174244847b014a 0x134c12082dd009a)) (q (w 0x5c0598225005a 0x9540388019018a 0x1fc13e8277049a 0x8c41eb842b06aa) (w 0x101424f84d509ae 0x5e00784cf0016 0xfa200cc3950189 0x8c01082af0742))) (q (q (w 0x8e1aa810a8043 0x121428982ff0a29 0x24a015c4d10896 0xb642e7402d8512) (w 0x1600480048067 0x26150829f0025 0x4e00780170069 0x1374005811d0855)) (q (w 0xe6420340358026 0x11c26982f90b26 0x13741ef803509a2 0x3c267800b0026) (w 0xfc409f401389ae 0xc840054035814a 0x1344009804709a6 0x135400784cf002e)))) (q (q (q (w 0x3e01684268017 0x2a009c1cb0015 0x51c00540178032 0xde0a1800a8033) (w 0x4a2002c0f10009 0x4401240398522 0xee0348084804b 0x2a010c0a30041)) (q (w 0x5f4005404b8302 0x13e0c2800a809b 0x2a02bc1c10015 0x19c005405d80ca) (w 0x16e02d800a80cb 0x2a029c0530015 0x4bc005405980b2 0x1b6099800a80cf))) (q (q (w 0x2a037c1210015 0x4c4005406380c6 0x2e0a2800a80e3 0x1ce1ec806d06d1) (w 0x1b403ac057035d 0x7f403381e880ef 0x1e602b8581035e 0x2da03dc15303ed)) (q (w 0x97410c407f8742 0x47c12d4083855e 0x1b402240318062 0x2161968504808b) (w 0x8a2043c0710649 0x38a044c35500de 0x562045c01300ca 0x150c0c881af00ce))))) (q (q (q (q (w 0x2460368324811b 0x64c00e81250045 0x4ec1a8851b075a 0xf640d9851d035e) (w 0x27a00ec1c30a3a 0x7540c440238326 0x256036814a8127 0xf4402283bb01b1)) (q (w 0xcc416f8114812f 0xcf40bd85468137 0x23204ec05707aa 0x11d403780190096) (w 0x440328023010e 0x1424b402380ae 0x147429385150046 0x11c0154023813a))) (q (q (w 0x5600a809d0046 0x8e068832f01ad 0x1ca00ac0150a15 0x2a015c045077e) (w 0x44406380630096 0x64c1da8235071e 0xac02a8579077e 0x4402b806d008a)) (q (w 0x442015c0150017 0x442022c05900c6 0x62029c05300b6 0xaa00cc06300de) (w 0xe2020c33d0082 0x1ea01cc04b009a 0x16c06440558126 0x16e00882cf00d2)))) (q (q (q (w 0x1e2031c38d01f5 0xe602b83db0072 0x7a2032c01102b1 0x440b740698022) (w 0x16d400c81368023 0xd540a8805f009a 0xaf200cc3d900da 0x1b41b3405f874e)) (q (w 0x40c228406f86aa 0x7fc026806880e7 0x12c03240798406 0x2e400985e68097) (w 0x19620d809a8027 0x15bc0888071035d 0x16c029803a80e3 0xee2b78071009e))) (q (q (w 0xea027c3d900dd 0x14e240803b80ae 0x12a02dc0ad0a61 0x6c40fe8191009a) (w 0xddc0cc404b80ae 0x14cc0208514809b 0x1ee036820880df 0x132043c0390a29)) (q (w 0x12a026c1d7029a 0xca025c06d07b2 0x144c28d80ab005a 0x924275402d809e) (w 0xce27c84ef0086 0xba2021c5a50221 0x1dc02d408d822e 0x56c1f4405b8072))))))) (q (q (q (q (q (w 0x20a03fc0a500fe 0x76422b8031011e 0x29403f843f0886 0x34406b8021007a) (w 0x2bc2874031814a 0x1c2020c0410a4a 0x126024807180ae 0x1e620f805700f1)) (q (w 0x16c202834107de 0x20e01c850480ff 0x23e03f807700dd 0x10b401180730141) (w 0x7c0298103007e 0x14b427c850b00e2 0x15c01b401f800a 0x15bc022800b005e))) (q (q (w 0x23c00f800500da 0x143a00fc05b00fe 0x1400f80238056 0x232002c07f011e) (w 0x21c05d80830492 0x11fa006c033001a 0x21c04182490076 0xf4018800d00a2)) (q (w 0x3601980d101ae 0x8c28880650a31 0x57c008401f8082 0xb64118832d0023) (w 0xac29285190156 0x7e037801f0552 0x10141f7804900f1 0xae02d8005003e)))) (q (q (q (w 0xe6c04080270069 0x5c417383230232 0xe3420481050a96 0x53c238843d02da) (w 0x10d421d85670882 0x401080d30196 0x24c02683df0006 0x85417e82b08003)) (q (w 0x10341348241021a 0x1540b583ed072e 0x10141c485510a96 0xe00f8033005a) (w 0xc6c134816b00f9 0x15442a5811300aa 0x13417a806305fa 0xc02c805d0126))) (q (q (w 0xe0438033003e 0x4fc158837f02d1 0x20c00080030b26 0x7c02d804d0056) (w 0x142a000c00d000a 0x141a001c515015e 0x3628e85110492 0x8c416c80850021)) (q (w 0x6a008c0af0156 0x7ac02f80090212 0x2618682df0256 0x3400180110a0a) (w 0x404c80a5000a 0xe03b851c8003 0xd74006c0770a4d 0x4403b850a8023))))) (q (q (q (q (w 0x6740f9837d022e 0x74c025850a8023 0xc02380110092 0x147400585248023) (w 0x11c02480228037 0x1422008c0110036 0x2428580570032 0x29404c84050006)) (q (w 0x16c00280010022 0x8c004801a8007 0x4405280990006 0x602d80050002) (w 0xbbc00780ab0a59 0x2bc28680a50b36 0x14a2001c36f0a2e 0xdc4177831b004a))) (q (q (w 0x1434032853707e6 0x428f8003008e 0x1242000c00500b6 0x10a001c0010072) (w 0x49c1e5815100d6 0xd5402780950112 0xa4202849507b2 0x400182bf027a)) (q (w 0x1404b849a800b 0x124c00084970002 0x2c24d40058002 0x14000800300f6) (w 0x22c000c001092e 0x4030801c8007 0x260488000800b 0x6da005c0130001)))) (q (w 0x14ec190815d000e 0x2c00a8532800f 0x1c285400f8012 0x3c0058009000a) (w 0xa002c0090a2a 0x5c000800505ba 0x1a403380748003 0xd0002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2651003 : (runProg 5 (evenMask 217) (s2651003,get4 s2651003 0) p2651003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2651003 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 (R (R Z1656 u80 80) u95 95) 96),Z3209,(R u1 Z3 1)⟩,⟨(R Z376 u136 136),(R u101 Z2000 101),(R Z3911 u51 51),(R Z376 u136 136)⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95),Z2356,Z4101,(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95)⟩,⟨(R u96 Z1219 96),Z2796,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u1 Z38 1),(R u100 Z1752 100),Z3317,(R u1 Z38 1)⟩,⟨Z473,(R u121 Z2100 121),Z3983,Z473⟩,⟨Z925,Z2388,Z4136,Z925⟩,⟨Z1328,(R u57 Z2928 57),Z1328,Z1328⟩⟩,⟨⟨(R u1 Z103 1),(R (R u100 Z1867 100) u116 116),Z3489,(R u1 Z103 1)⟩,⟨(R u78 Z503 78),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4008,(R u78 Z503 78)⟩,⟨(R Z1038 u116 116),Z2435,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u121 Z2944 121),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨(R u100 Z182 100),(R u101 Z1937 101),Z3666,(R u100 Z182 100)⟩,⟨(R Z615 u75 75),(R u100 Z2264 100),Z4039,(R Z615 u75 75)⟩,⟨(R u85 Z1106 85),(R Z2593 u116 116),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1533,(R u57 Z3117 57),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z15 1)⟩,⟨(R Z403 u80 80),(R u100 Z2042 100),(R Z3922 u20 20),(R Z403 u80 80)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2366,(R Z4116 u50 50),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1242 57),Z2806,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z45 1),Z1758,Z3322,(R u1 Z45 1)⟩,⟨(R Z481 u14 14),Z2117,Z3992,(R Z481 u14 14)⟩,⟨Z930,(R u79 Z2412 79),(R Z4142 u50 50),Z930⟩,⟨Z1337,(R u121 Z2932 121),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1882 37),Z3598,(R u65 Z130 65)⟩,⟨(R (R Z533 u15 15) u27 27),Z2217,(R Z4017 u20 20),(R (R Z533 u15 15) u27 27)⟩,⟨(R u21 Z1045 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u96 Z1432 96),(R u121 Z2979 121),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u78 Z284 78),Z1958,Z3747,(R u78 Z284 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z2287 37),Z4049,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1112 85),(R Z2644 u116 116),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R u121 Z3143 121),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1703 65) 101),(R Z3260 u95 95),(R u65 Z22 65)⟩,⟨(R Z429 u137 137),(R u100 Z2055 100),Z3930,(R Z429 u137 137)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u78 Z2371 78),Z4124,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2851,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z68 65),(R u100 Z1799 100),Z3328,(R u65 Z68 65)⟩,⟨(R u78 Z492 78),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3998,(R u78 Z492 78)⟩,⟨(R u91 Z970 91),(R u79 Z2418 79),(R Z4152 u51 51),(R u91 Z970 91)⟩,⟨(R (R u91 Z1389 91) u95 95),(R u121 Z2936 121),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩⟩,⟨⟨Z152,(R u101 Z1891 101),Z3608,Z152⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z2221 u75 75),(R Z4024 u20 20),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1061 85),(R Z2485 u80 80),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R Z1496 u95 95),(R u121 Z3036 121),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1969 37),Z3757,(R Z296 u69 69)⟩,⟨(R u78 Z705 78),Z2330,Z4084,(R u78 Z705 78)⟩,⟨(R u21 Z1143 21),(R u37 (R u21 Z2716 21) 37),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1544,Z3178,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1735 u36 36) u50 50),(R u96 Z3294 96),(R u65 Z31 65)⟩,⟨Z459,(R u57 Z2076 57),Z3938,Z459⟩,⟨(R (R Z906 u20 20) u50 50),Z2376,Z4132,(R (R Z906 u20 20) u50 50)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 (R u52 Z2860 52) 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z87,Z1811,Z3427,Z87⟩,⟨(R u78 Z498 78),Z2167,(R Z4002 u50 50),(R u78 Z498 78)⟩,⟨Z981,Z2425,Z981,Z981⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),(R u121 Z2940 121),(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩⟩,⟨⟨(R u100 Z177 100),(R u37 Z1906 37),Z3645,(R u100 Z177 100)⟩,⟨Z605,(R u100 Z2254 100),(R Z4028 u20 20),Z605⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2588 u116 116),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u121 (R u91 Z3040 91) 121),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1996 101),Z3868,(R u79 Z335 79)⟩,⟨(R (R u78 Z721 78) u80 80),Z2341,(R Z4089 u51 51),(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u96 Z1647 96),Z3199,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 (R (R Z1657 u80 80) u95 95) 96),Z3210,(R u1 Z5 1)⟩,⟨Z382,(R u56 Z2019 56),Z3916,Z382⟩,⟨Z795,(R u78 Z2359 78),Z4102,Z795⟩,⟨(R u96 Z1222 96),Z2797,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z39 1),(R u100 Z1753 100),Z3318,(R u1 Z39 1)⟩,⟨Z474,(R u121 Z2102 121),Z3984,Z474⟩,⟨Z927,(R Z2404 u15 15),Z4139,Z927⟩,⟨Z1331,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1331,Z1331⟩⟩,⟨⟨(R u65 Z117 65),(R (R u100 Z1868 100) u116 116),Z3495,(R u65 Z117 65)⟩,⟨(R u78 Z504 78),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4013,(R u78 Z504 78)⟩,⟨(R Z1039 u116 116),Z2437,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R u121 Z2945 121),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩⟩,⟨⟨(R u100 Z183 100),(R u101 Z1938 101),Z3668,(R u100 Z183 100)⟩,⟨(R (R Z616 u75 75) u80 80),(R u100 Z2267 100),Z4041,(R (R Z616 u75 75) u80 80)⟩,⟨(R u85 Z1108 85),Z2639,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u78 Z1536 78),(R u121 Z3132 121),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z16 1)⟩,⟨(R Z404 u80 80),(R u100 Z2044 100),Z3926,(R Z404 u80 80)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2367,(R Z4117 u51 51),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1245 57),(R u56 Z2814 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z64 65),Z1765,Z3323,(R u65 Z64 65)⟩,⟨(R u78 Z486 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3995,(R u78 Z486 78)⟩,⟨Z932,Z2413,(R Z4147 u50 50),Z932⟩,⟨Z1339,(R u121 Z2933 121),Z1339,Z1339⟩⟩,⟨⟨(R Z139 u75 75),(R u37 (R Z1888 u5 5) 37),Z3601,(R Z139 u75 75)⟩,⟨(R (R Z538 u15 15) u27 27),(R Z2218 u75 75),(R Z4020 u20 20),(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1049 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u96 Z1437 96),(R u121 Z2980 121),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u37 Z1959 37),Z3752,(R u78 Z287 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z2320 101),Z4081,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1129,(R Z2645 u116 116),Z1129,Z1129⟩,⟨(R u96 Z1541 96),(R u121 Z3144 121),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1704 65) 101),(R Z3261 u95 95),(R u65 Z23 65)⟩,⟨(R u65 Z437 65),Z2064,Z3931,(R u65 Z437 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2372,(R Z4125 u50 50),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2853 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z69 65),(R u100 Z1800 100),Z3415,(R u65 Z69 65)⟩,⟨Z495,Z2164,Z3999,Z495⟩,⟨(R u91 Z971 91),Z2420,(R Z4153 u51 51),(R u91 Z971 91)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),(R u121 Z2937 121),(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩⟩,⟨⟨Z173,(R u101 Z1894 101),Z3632,Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z2222 u75 75),(R Z4025 u20 20),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R Z2486 u80 80),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1500,(R u121 Z3037 121),Z1500,Z1500⟩⟩,⟨⟨Z300,(R u37 Z1970 37),Z3823,Z300⟩,⟨(R u78 Z706 78),Z2332,Z4085,(R u78 Z706 78)⟩,⟨(R u85 Z1156 85),(R u37 (R u21 Z2720 21) 37),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u78 Z1545 78),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1749 100),(R u96 Z3300 96),(R u65 Z32 65)⟩,⟨Z462,(R u57 Z2080 57),Z3939,Z462⟩,⟨Z920,Z2382,(R Z4133 u50 50),Z920⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u56 Z2883 56) u64 64) u184 184),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z88,(R u100 Z1846 100),Z3430,Z88⟩,⟨Z500,Z2168,(R Z4003 u51 51),Z500⟩,⟨(R u91 Z982 91),(R u79 Z2426 79),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u121 Z2941 121),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨Z179,(R u37 Z1907 37),Z3651,Z179⟩,⟨(R (R Z612 u75 75) u80 80),Z2256,(R Z4029 u20 20),(R (R Z612 u75 75) u80 80)⟩,⟨(R u21 Z1081 21),(R Z2589 u116 116),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 Z1527 96),(R u121 (R u91 Z3041 91) 121),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u79 Z344 79),(R u101 Z1997 101),(R Z3900 u20 20),(R u79 Z344 79)⟩,⟨(R (R u78 Z723 78) u80 80),Z2343,(R Z4090 u51 51),(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1171 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 Z1650 96),Z3205,(R u96 Z1650 96),(R u96 Z1650 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1659,Z3211,(R u1 Z6 1)⟩,⟨(R Z400 u80 80),(R u56 Z2025 56),Z3920,(R Z400 u80 80)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2361,Z4114,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1225 96),(R Z2802 u120 120),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z40 1),(R u100 Z1754 100),Z3319,(R u1 Z40 1)⟩,⟨Z475,(R u121 Z2106 121),Z3990,Z475⟩,⟨Z928,(R Z2406 u15 15),Z4140,Z928⟩,⟨Z1335,(R u121 Z2930 121),Z1335,Z1335⟩⟩,⟨⟨(R u65 Z118 65),(R (R u100 Z1869 100) u116 116),Z3519,(R u65 Z118 65)⟩,⟨Z516,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4015,Z516⟩,⟨(R Z1040 u116 116),Z2439,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u91 Z1428 91),(R u121 Z2977 121),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1941 101),Z3670,(R u100 Z186 100)⟩,⟨(R Z617 u80 80),(R Z2272 u124 124),(R Z4042 u50 50),(R Z617 u80 80)⟩,⟨(R u85 Z1109 85),(R Z2641 u116 116),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u121 Z3137 121),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1692 65) 101),Z3245,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z405 u80 80),(R u100 Z2048 100),Z3927,(R Z405 u80 80)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u78 Z2368 78),Z4118,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u56 Z2815 56),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1788 u36 36) u51 51),Z3325,(R u65 Z65 65)⟩,⟨Z489,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3996,Z489⟩,⟨Z934,(R u79 Z2415 79),(R Z4148 u51 51),Z934⟩,⟨Z1340,(R u121 Z2934 121),Z1340,Z1340⟩⟩,⟨⟨Z141,(R u101 Z1889 101),Z3603,Z141⟩,⟨Z565,(R Z2219 u75 75),(R Z4021 u20 20),Z565⟩,⟨(R u21 Z1053 21),(R Z2483 u80 80),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2981 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1960 37),Z3753,(R u78 Z288 78)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2325,Z4082,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1131 21),Z2646,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3155,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1712,(R Z3262 u95 95),(R u65 Z26 65)⟩,⟨(R u65 Z450 65),(R u57 Z2067 57),(R Z3932 u50 50),(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u78 Z2373 78),(R Z4126 u51 51),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1288,(R Z2855 u120 120),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1801 100),Z3424,(R u65 Z70 65)⟩,⟨(R u78 Z496 78),Z2165,Z4000,(R u78 Z496 78)⟩,⟨Z972,(R u79 Z2421 79),Z4158,Z972⟩,⟨(R u91 (R Z1391 u75 75) 91),(R u121 Z2938 121),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩⟩,⟨⟨(R u100 Z174 100),(R u101 Z1895 101),Z3635,(R u100 Z174 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2250,(R (R Z4026 u20 20) u50 50),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1065 85),(R u121 Z2516 121),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1507,(R u121 (R u91 Z3038 91) 121),Z1507,Z1507⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1986 101),Z3854,(R u79 Z331 79)⟩,⟨(R (R u78 Z719 78) u80 80),Z2335,Z4086,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1159 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u78 Z1546 78),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1750 100),(R u96 Z3306 96),(R (R u65 Z34 65) u69 69)⟩,⟨Z463,(R u121 Z2093 121),(R Z3981 u20 20),Z463⟩,⟨Z923,Z2383,(R Z4134 u51 51),Z923⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2924 57),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1859 100),Z3471,(R u1 Z90 1)⟩,⟨Z501,Z2169,(R Z4004 u51 51),Z501⟩,⟨Z985,(R u79 Z2427 79),Z985,Z985⟩,⟨(R u91 Z1422 91),(R u121 Z2942 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 Z1910 37),Z3663,(R u100 Z180 100)⟩,⟨(R (R Z613 u75 75) u80 80),(R u100 Z2258 100),(R Z4032 u20 20),(R (R Z613 u75 75) u80 80)⟩,⟨(R u21 Z1083 21),(R Z2590 u116 116),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3105,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1998 101),Z3901,(R Z349 u69 69)⟩,⟨(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95),Z2346,Z4092,(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95)⟩,⟨(R u96 Z1213 96),Z2753,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3207,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z11 1)⟩,⟨(R Z401 u80 80),(R u56 Z2031 56),Z3921,(R Z401 u80 80)⟩,⟨Z830,(R u78 Z2362 78),Z4115,Z830⟩,⟨Z1235,(R Z2803 u120 120),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z41 1),Z1757,Z3321,(R u1 Z41 1)⟩,⟨Z479,Z2112,Z3991,Z479⟩,⟨Z929,Z2409,(R (R Z4141 u50 50) u51 51),Z929⟩,⟨Z1336,(R u121 Z2931 121),Z1336,Z1336⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1878 37),Z3524,(R u65 Z126 65)⟩,⟨Z521,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4016,Z521⟩,⟨(R Z1041 u116 116),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1431 96),(R u121 Z2978 121),(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R u100 Z187 100),Z1957,Z3746,(R u100 Z187 100)⟩,⟨Z618,(R u37 Z2278 37),(R Z4043 u51 51),Z618⟩,⟨(R u85 Z1111 85),(R Z2642 u116 116),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u96 Z1539 96),(R u121 Z3138 121),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1698 65) 101),(R Z3259 u95 95),(R u65 Z19 65)⟩,⟨(R u1 Z421 1),(R u100 Z2050 100),Z3929,(R u1 Z421 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u78 Z2370 78),Z4123,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1271 121),Z2850,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z67 65),(R u100 Z1796 100),Z3327,(R u65 Z67 65)⟩,⟨(R u78 Z491 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3997,(R u78 Z491 78)⟩,⟨(R u91 Z967 91),(R u79 Z2417 79),(R Z4149 u51 51),(R u91 Z967 91)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R u121 Z2935 121),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩⟩,⟨⟨Z146,(R u101 Z1890 101),Z3606,Z146⟩,⟨Z566,(R Z2220 u75 75),(R Z4023 u20 20),Z566⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2484 u80 80),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1493 85),(R u121 Z2982 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u37 Z1961 37),Z3756,(R u78 Z291 78)⟩,⟨(R u78 Z704 78),Z2329,Z4083,(R u78 Z704 78)⟩,⟨(R u21 Z1133 21),(R u37 (R u21 Z2710 21) 37),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u78 Z1543 78),Z3158,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1730,(R Z3263 u95 95),(R u65 Z27 65)⟩,⟨(R Z455 u75 75),(R u57 Z2074 57),(R Z3933 u51 51),(R Z455 u75 75)⟩,⟨Z883,(R u78 Z2374 78),Z4127,Z883⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2856 u120 120),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z71 65),Z1810,Z3425,(R u65 Z71 65)⟩,⟨(R u78 Z497 78),Z2166,(R Z4001 u50 50),(R u78 Z497 78)⟩,⟨(R u91 Z980 91),(R u79 Z2424 79),Z4160,(R u91 Z980 91)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R u121 Z2939 121),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩⟩,⟨⟨(R u100 Z176 100),(R u101 (R Z1904 u69 69) 101),Z3639,(R u100 Z176 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z2251 100),(R (R Z4027 u20 20) u51 51),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2586,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1518,(R u121 Z3039 121),Z1518,Z1518⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1987 101),Z3866,(R u79 Z334 79)⟩,⟨(R (R u78 Z720 78) u80 80),Z2340,(R Z4087 u50 50),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1167 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z3198,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1751 100),(R (R Z3311 u120 120) u124 124),Z35⟩,⟨Z469,(R u121 Z2096 121),(R Z3982 u20 20),Z469⟩,⟨Z924,Z2387,Z4135,Z924⟩,⟨Z1325,(R u57 Z2925 57),Z1325,Z1325⟩⟩,⟨⟨(R u1 Z92 1),(R (R u100 Z1865 100) u116 116),Z3488,(R u1 Z92 1)⟩,⟨(R u78 Z502 78),Z2170,Z4006,(R u78 Z502 78)⟩,⟨Z1016,(R u79 Z2428 79),Z1016,Z1016⟩,⟨(R u91 Z1423 91),(R u121 Z2943 121),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨Z181,(R u101 Z1934 101),Z3665,Z181⟩,⟨(R (R Z614 u75 75) u80 80),(R u100 Z2260 100),(R Z4033 u20 20),(R (R Z614 u75 75) u80 80)⟩,⟨(R u85 Z1104 85),(R Z2591 u116 116),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u96 Z1530 96),(R u57 Z3106 57),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R Z375 u136 136),(R u101 Z1999 101),Z3908,(R Z375 u136 136)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95),(R Z2354 u14 14),Z4099,(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95)⟩,⟨(R u96 Z1216 96),(R u56 Z2767 56),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z3208,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2651003 ok2651003)
