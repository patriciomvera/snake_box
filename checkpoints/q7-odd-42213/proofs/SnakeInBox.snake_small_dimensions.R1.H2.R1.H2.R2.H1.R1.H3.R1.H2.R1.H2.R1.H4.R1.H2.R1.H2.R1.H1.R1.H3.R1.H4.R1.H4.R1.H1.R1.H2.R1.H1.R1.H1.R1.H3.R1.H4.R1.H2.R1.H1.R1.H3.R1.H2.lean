import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772155968) (lf 57349) (lf 57349)) (lf 12684992677) (lf 14027448519) (lf 2023669)) (node (lf 1207006484530044932) (lf 9002857885867424645268) (lf 15101272279) (lf 9445881521099734106334)) (node (lf 1252047976952643590) (lf 140200686117039) (lf 140202699612375) (lf 3260715)) (node (lf 3020201989) (lf 15637995717) (lf 1908841) (lf 3195259))) (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 1712335) (lf 16980549861)) (node (lf 1187857) (lf 4501284810151336230938) (lf 14967070875) (lf 1157564759124213952)) (node (lf 972878684649324680) (lf 141300197744825) (lf 123709890961617) (lf 3350935)) (node (lf 3154436103) (lf 1044953874766020744) (lf 1925347) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 35737416605713) (lf 14295916691) (lf 17114833147)) (node (lf 1812127763) (lf 11658630518499585720364) (lf 16980353243) (lf 3211535)) (node (lf 12684796045) (lf 1728707) (lf 59930162274341) (lf 3260747)) (node (lf 7046832165) (lf 1794243) (lf 139104127393965) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 1761367) (lf 68726725247036)) (node (lf 14295408787) (lf 12685058221) (lf 69825498701911) (lf 3326235)) (node (lf 122058542596238) (lf 8412670172895966150788) (lf 61029808365639) (lf 3195235)) (node (lf 1532079) (lf 14832738501) (lf 140203773255855) (lf 117659824472116)))) (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (lf 15906349229) (lf 14966972615) (lf 2007219)) (node (lf 11610988677) (lf 4228177943) (lf 1777877) (lf 9445881518900173848766)) (node (lf 1761431) (lf 1144019871287689390) (lf 14967038159) (lf 3244337)) (node (lf 6778298373) (lf 14027382921) (lf 860261) (lf 3342715))) (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 14027448465) (lf 16443547829)) (node (lf 2951695242168969052172) (lf 12819325107) (lf 68725987057755) (lf 3227907)) (node (lf 155037179535378) (lf 869299194305118384) (lf 1153045214564942032) (lf 3260741)) (node (lf 6912532487) (lf 647235) (lf 68726792429613) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 12953460911) (lf 1744981) (lf 17114816699)) (node (lf 10403111059) (lf 106115557187765) (lf 139103322218701) (lf 3277077)) (node (lf 103364428988556) (lf 55531042021381) (lf 486445941139210276) (lf 3293521)) (node (lf 57177826181128) (lf 5436448837) (lf 69826438291503) (lf 876579))) (node (node (node (lf 13356032135) (lf 16913358972) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 5839044630) (lf 9445872513899808129212)) (node (lf 1220741) (lf 1564735) (lf 12913288357932669026382) (lf 3277089)) (node (lf 158336117375009) (lf 12027664488512300269574) (lf 495453140528414758) (lf 3178861)) (node (lf 1053944579064430754) (lf 14832738445) (lf 17248919729) (lf 12080472116)))) (node (node (node (node (lf 548883) (lf 15033983072) (lf 548883) (lf 548883)) (lf 4228259887) (lf 16040714383) (lf 2023603)) (node (lf 1216014783430647814) (lf 4161060886) (lf 8255152219) (lf 141304359002305)) (node (lf 12416376969) (lf 35738356162593) (lf 1843297) (lf 3309885)) (node (lf 125906229502117) (lf 14564335813) (lf 1908965) (lf 105562780467216))) (node (node (node (lf 1409392645) (lf 126458065109076) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 15101206733) (lf 16577781975)) (node (lf 936828446616682632) (lf 1548349) (lf 68725987057741) (lf 3326211)) (node (lf 12550627475) (lf 1153027620231119024) (lf 6913040483) (lf 3211591)) (node (lf 95668720124038) (lf 876635) (lf 15906676941) (lf 1335363))) (node (node (node (lf 4764803079) (lf 138553498501216) (lf 4764803079) (lf 4764803079)) (lf 11879686289) (lf 5704810516) (lf 68727732019293)) (node (lf 46732801122323) (lf 139100906021045) (lf 14832804045) (lf 3227927)) (node (lf 120958896734348) (lf 15369609413) (lf 9003074085041039229092) (lf 3277149)) (node (lf 385059) (lf 7315497029) (lf 17114718439) (lf 16912449571))) (node (node (lf 1188959098322862084) (lf 29140413874196) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 14295408773) (lf 8523358271) (lf 140202833862875) (lf 3195173)) (node (lf 417827) (lf 15503909063) (lf 131407277777063) (lf 3211631)) (node (lf 7315267629) (lf 5436465223) (lf 1071986469257216176) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 53331750395921) (lf 1859795)) (node (lf 11745222791) (lf 4228358203) (lf 14832853203) (lf 17249050849)) (node (lf 14564139145) (lf 35738289045536) (lf 53332622934048) (lf 3244351)) (node (lf 1026915284114751620) (lf 1044953874766020804) (lf 876643) (lf 117657408552976))) (node (node (node (lf 2508919334607006007301) (lf 139652204838996) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4362477615) (lf 1712273) (lf 8389615675)) (node (lf 1204243) (lf 35738221977645) (lf 139103322218715) (lf 3227913)) (node (lf 14698111123) (lf 581699) (lf 59930162520133) (lf 3342663)) (node (lf 7046750245) (lf 1794253) (lf 15906480301) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 15772450916) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 9003002018649834406036) (lf 68727664902236)) (node (lf 1243039680132456466) (lf 139101174472885) (lf 1826911) (lf 3195163)) (node (lf 104463940632718) (lf 15369543813) (lf 9003074085041038983332) (lf 3293535)) (node (lf 1433773) (lf 7315496973) (lf 17114718383) (lf 105565196386356))) (node (node (lf 9731907717) (lf 9002857885867424759972) (lf 123709622509781) (lf 69827176415294)) (node (lf 117110136283269) (lf 11732696719620923932718) (lf 15101321431) (lf 3326245)) (node (lf 1466531) (lf 127008023044231) (lf 8781695141208057757862) (lf 3309935)) (node (lf 7315365933) (lf 7449731143) (lf 1007715) (lf 123158187999296))))) (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14966989007) (lf 2056437)) (node (lf 9731940485) (lf 4228276263) (lf 1777879) (lf 9445881521099734106302)) (node (lf 1237139) (lf 17114341567) (lf 14967070935) (lf 3309867)) (node (lf 6778363941) (lf 13356277897) (lf 7047274597) (lf 3219847))) (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 14027448465) (lf 16980549845)) (node (lf 26940249612297) (lf 12819341499) (lf 9224371956933029675162) (lf 3162371)) (node (lf 118759605059720) (lf 141300197744817) (lf 9445746397716005191888) (lf 3178821)) (node (lf 6912598055) (lf 1044953874766004360) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 4362477585) (lf 14698602707) (lf 16980599003)) (node (lf 3422740499) (lf 11658900736126696767532) (lf 123709890928845) (lf 3244303)) (node (lf 14832279693) (lf 1859779) (lf 486445941139456068) (lf 3293515)) (node (lf 26390829498376) (lf 1925339) (lf 9298226494919463764140) (lf 15302156388))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 52232641372183) (lf 9445872513900345131228)) (node (lf 12147925139) (lf 139100905971885) (lf 69825498701903) (lf 3178785)) (node (lf 53330676293649) (lf 1630279) (lf 61029808365607) (lf 3228003)) (node (lf 1925295) (lf 15906480325) (lf 9372022478413690945710) (lf 123157382692916)))) (node (node (node (node (lf 286727) (lf 14362001475) (lf 286727) (lf 286727)) (lf 15906218125) (lf 16040714439) (lf 2056439)) (node (lf 13758472325) (lf 4161159206) (lf 1843417) (lf 9408965512754617893054)) (node (lf 14429642887) (lf 1581121) (lf 17114587351) (lf 3260721)) (node (lf 55528894341157) (lf 15638143175) (lf 15638257893) (lf 9663963152))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 15101206733) (lf 16443416757)) (node (lf 114908697043081) (lf 12819325083) (lf 68725718605909) (lf 3252619)) (node (lf 1269907) (lf 9445602264933595545776) (lf 1153045214564909264) (lf 3293509)) (node (lf 6912598055) (lf 745551) (lf 13429720636300764741676) (lf 12885426211))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702673) (lf 51132995510293) (lf 16846119099)) (node (lf 14161240211) (lf 12953559227) (lf 15101305037) (lf 3293461)) (node (lf 120956615032972) (lf 11953868503918561476612) (lf 128108474179749) (lf 3342673)) (node (lf 57177826164744) (lf 6241787981) (lf 13503584176538450182222) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661720085) (lf 51682885550102) (lf 9335178535360133824700)) (node (lf 1482901) (lf 4362592315) (lf 12913288357932668993614) (lf 3293473)) (node (lf 1335331) (lf 12027736546106338197510) (lf 468430992672604198) (lf 3244397)) (node (lf 1417261) (lf 15906480269) (lf 17248886961) (lf 15772057652)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 8781650092566125265038) (lf 2056419)) (node (lf 9731956871) (lf 12953526453) (lf 8255168603) (lf 17249067233)) (node (lf 14563860617) (lf 35738221944865) (lf 53332690051105) (lf 3326269)) (node (lf 125905692565637) (lf 14027366537) (lf 1925227) (lf 9664225296))) (node (node (node (lf 2483200005) (lf 14227955796) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 14027432081) (lf 2056315)) (node (lf 936845489248256140) (lf 35738222026805) (lf 68725718556749) (lf 3350935)) (node (lf 14698111123) (lf 1153027620096901296) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 1035923583015338118) (lf 12175328519692063703106) (lf 15906676909) (lf 1597603))) (node (node (node (lf 2617434119) (lf 139653010145376) (lf 2617434119) (lf 2617434119)) (lf 864788446912544912) (lf 50583239688212) (lf 68727732019261)) (node (lf 46732801122309) (lf 16980091067) (lf 16980353237) (lf 3277079)) (node (lf 12819062927) (lf 13758931077) (lf 8707908163813707907236) (lf 3342685)) (node (lf 483375) (lf 5167947789) (lf 16040911055) (lf 16912769148))) (node (node (lf 9731907719) (lf 32988905898004) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 14295670933) (lf 69823350956079) (lf 15101321435) (lf 3227941)) (node (lf 811043) (lf 14430036103) (lf 135805189808295) (lf 3244399)) (node (lf 4094009381) (lf 6376005711) (lf 1153052362329948336) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 4228243471) (lf 1513262256791076940) (lf 1859763)) (node (lf 13892706439) (lf 4094124083) (lf 14832853147) (lf 17249050817)) (node (lf 101165137297544) (lf 35738154827808) (lf 53332622835744) (lf 3277119)) (node (lf 1026919682161262724) (lf 972891882010476680) (lf 1007723) (lf 123154966773776))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 15101206673) (lf 8523833435)) (node (lf 1543675923) (lf 68723839311925) (lf 15101305051) (lf 3326217)) (node (lf 14698373275) (lf 811075) (lf 59930162520101) (lf 3162443)) (node (lf 3288653833) (lf 1925325) (lf 139104127590605) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 138553766936676) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 9002984002601856041108) (lf 68727664902204)) (node (lf 10182981059645083369476) (lf 12953559213) (lf 53332690034775) (lf 3244315)) (node (lf 122056126677134) (lf 117111747289221) (lf 1892455) (lf 3318163)) (node (lf 1532077) (lf 14027432133) (lf 16040714415) (lf 12080144436))) (node (node (lf 9731907717) (lf 9002857885867424759956) (lf 14564384981) (lf 69826371108926)) (node (lf 1237015) (lf 12953575611) (lf 140202833862863) (lf 3162411)) (node (lf 1859747) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3342703)) (node (lf 11879686309) (lf 5302181903) (lf 1007667) (lf 125357211287616))))) (node (node (node (node (node (lf 286725) (lf 139650862661696) (lf 286725) (lf 286725)) (lf 15906218149) (lf 16040730831) (lf 2007267)) (node (lf 11611021453) (lf 4228276247) (lf 15101272277) (lf 9445881521099733975230)) (node (lf 14429642899) (lf 17114325179) (lf 17114587355) (lf 3326251)) (node (lf 3557072901) (lf 14564335815) (lf 7047274597) (lf 3277179))) (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 11879702671) (lf 15101206735) (lf 16980549813)) (node (lf 2951623176328392572936) (lf 12685107379) (lf 1810525) (lf 3187075)) (node (lf 118759605043336) (lf 141300197728441) (lf 1013431976714764496) (lf 3195205)) (node (lf 319495) (lf 647245) (lf 1941613) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 11215908654132681342992) (lf 14430134419) (lf 16980598971)) (node (lf 10134659219) (lf 11658900734477227950124) (lf 139103322218709) (lf 3178773)) (node (lf 14832607381) (lf 1613893) (lf 486445941139456036) (lf 3342667)) (node (lf 57177826181156) (lf 1053962173398220994) (lf 1957999) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 6308945990) (lf 9445872513900345131196)) (node (lf 14295408787) (lf 16980091061) (lf 69825364451415) (lf 3211553)) (node (lf 158333969637392) (lf 56630687948871) (lf 61029808136231) (lf 3309923)) (node (lf 1532067) (lf 13758931085) (lf 17248936173) (lf 125356405981236)))) (node (node (node (node (lf 548871) (lf 14362894422) (lf 548871) (lf 548871)) (lf 1433647) (lf 13893165199) (lf 2023651)) (node (lf 13758734477) (lf 4161159190) (lf 1794139) (lf 17249067261)) (node (lf 14429642899) (lf 35738356260913) (lf 17114587343) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 14564253833) (lf 15638257893) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 1712333) (lf 17114783975)) (node (lf 114910844559501) (lf 16845889723) (lf 53332555767885) (lf 3260675)) (node (lf 1532059) (lf 1153027620231151800) (lf 1153045214430691536) (lf 3342661)) (node (lf 6912532487) (lf 876623) (lf 13429788191944845393964) (lf 12886237248))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 6174711876) (lf 9372081034554964132026)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 16980386013) (lf 3326229)) (node (lf 120958896783508) (lf 11953940561512599404548) (lf 130307497435301) (lf 3178845)) (node (lf 385069) (lf 7315529805) (lf 13503516619794991923246) (lf 1335403))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 32988906012708) (lf 9076798002144061571270) (lf 9445872510601273245884)) (node (lf 1745045) (lf 69823350956091) (lf 12913288357382577635406) (lf 3326241)) (node (lf 303139) (lf 14430101703) (lf 495453140528185382) (lf 3309933)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 1153052362330144976) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 1712209) (lf 2056403)) (node (lf 11745239183) (lf 12886417588) (lf 549490837760466970) (lf 17249067201)) (node (lf 12416360585) (lf 35738289143856) (lf 53332622934096) (lf 3162431)) (node (lf 125906229436549) (lf 15638143185) (lf 893035) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 15772319828) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 1843409) (lf 8523849851)) (node (lf 936845489248256136) (lf 68723839311931) (lf 12839366271999406669900) (lf 3178761)) (node (lf 14698373275) (lf 1597507) (lf 15504023779) (lf 3260743)) (node (lf 3288653861) (lf 1695949) (lf 16980484301) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 9003002018649834406084) (lf 68727731888189)) (node (lf 1243022085866012676) (lf 106115557138605) (lf 16980353229) (lf 3326231)) (node (lf 14966546575) (lf 15369674949) (lf 9003056068993060733092) (lf 3211615)) (node (lf 483363) (lf 7315628109) (lf 16040911023) (lf 17046683683))) (node (node (lf 9731907719) (lf 103916265447589) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 14295408773) (lf 8523341883) (lf 123710025162959) (lf 3260709)) (node (lf 1351843) (lf 15503777927) (lf 9076870068535266394310) (lf 3260783)) (node (lf 7315234853) (lf 7449747535) (lf 1153052362061512880) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 1513254010252525584) (lf 1728691)) (node (lf 13892968591) (lf 8254890043) (lf 14967070931) (lf 141304224555201)) (node (lf 118757323341960) (lf 106115691421873) (lf 53332488618016) (lf 3309887)) (node (lf 1368103) (lf 1044949476048404616) (lf 1941739) (lf 125353990062096))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 4362477613) (lf 14430150867) (lf 8523833403)) (node (lf 1812111379) (lf 68723839311917) (lf 139103053766869) (lf 3178765)) (node (lf 12684845197) (lf 1614019) (lf 55531981545509) (lf 3195211)) (node (lf 7046832167) (lf 1695939) (lf 139104127590573) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 483379) (lf 9003002017000365523092) (lf 68727664771132)) (node (lf 1220755) (lf 139101174472877) (lf 69825498701915) (lf 3277083)) (node (lf 122058542629014) (lf 125907840311429) (lf 61029942616135) (lf 3342687)) (node (lf 1925293) (lf 14832771277) (lf 140203773452495) (lf 13087703092))) (node (node (lf 1122437) (lf 9002839869819446395028) (lf 14564384981) (lf 572024230268092478)) (node (lf 5838659603) (lf 140200686117051) (lf 15101321423) (lf 3195179)) (node (lf 1351717) (lf 14027382981) (lf 9076870068535266164902) (lf 3252619)) (node (lf 12685025453) (lf 7449862223) (lf 811059) (lf 126456722931776))))) (node (node (node (node (node (lf 548869) (lf 14227767363) (lf 548869) (lf 548869)) (lf 12684992653) (lf 14027448463) (lf 2007251)) (node (lf 13758505101) (lf 3422871575) (lf 15101272277) (lf 9445881521099197104318)) (node (lf 1237127) (lf 17114325167) (lf 140202699579599) (lf 3178801)) (node (lf 6778429477) (lf 15638077639) (lf 860263) (lf 3309947))) (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 123709085573265) (lf 16443547861)) (node (lf 2951695233922430500872) (lf 12685107355) (lf 53332555817045) (lf 3195139)) (node (lf 155035032051730) (lf 141300197695665) (lf 1153045214564942040) (lf 3227973)) (node (lf 843815) (lf 745549) (lf 68726792429645) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 106114751783057) (lf 14698569875) (lf 17114816731)) (node (lf 10403094675) (lf 11658900736126696718380) (lf 15101305045) (lf 3227925)) (node (lf 14832607373) (lf 55531042086981) (lf 468429893160960036) (lf 3178833)) (node (lf 57177155076104) (lf 1679437) (lf 69826438291535) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 16912449643) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 6308945942) (lf 9445872513900345000124)) (node (lf 117110136283283) (lf 16980091053) (lf 69825364418639) (lf 3244321)) (node (lf 158336117121040) (lf 56630687883271) (lf 495453140528414790) (lf 3342691)) (node (lf 1925307) (lf 15906611405) (lf 16040960177) (lf 126455917625396)))) (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 3288719399) (lf 16040845519) (lf 2023635)) (node (lf 918828891648401540) (lf 3355754518) (lf 6376104027) (lf 141304359002337)) (node (lf 14429642887) (lf 35738356260897) (lf 9371954918371161194702) (lf 3244349)) (node (lf 99517413499013) (lf 15637995657) (lf 1908967) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 14027432081) (lf 17114783959)) (node (lf 792713258540826760) (lf 9224227824150620029082) (lf 68725987057749) (lf 3293443)) (node (lf 1794203) (lf 1153027620231151792) (lf 1859683) (lf 3162439)) (node (lf 127005338427527) (lf 745539) (lf 16980484325) (lf 548899))) (node (node (node (lf 1543577607) (lf 15772418144) (lf 1543577607) (lf 1543577607)) (lf 12953460909) (lf 6174711828) (lf 2072701)) (node (lf 1220629) (lf 12685107381) (lf 139103053717709) (lf 3211543)) (node (lf 120958896783500) (lf 14295867589) (lf 9003074085041039229124) (lf 3244381)) (node (lf 483373) (lf 6241755205) (lf 13503584176538449985582) (lf 1925283))) (node (node (node (lf 1140924421) (lf 139654889193596) (lf 1140924421) (lf 1140924421)) (lf 32988906012692) (lf 8191327264458147414166) (lf 2089087)) (node (lf 12147925125) (lf 4362592303) (lf 123710025195735) (lf 3178789)) (node (lf 319523) (lf 15503843527) (lf 495452590436827174) (lf 3342701)) (node (lf 4094042157) (lf 1695823) (lf 1153052362330144944) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 53331750412305) (lf 2056371)) (node (lf 13892722831) (lf 1531963) (lf 14967087323) (lf 141304358772929)) (node (lf 14564139157) (lf 35738289143840) (lf 436900847076114464) (lf 3211583)) (node (lf 810742502000967812) (lf 15638143113) (lf 909419) (lf 116557896908816))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 15101206673) (lf 8389615707)) (node (lf 936845489248239752) (lf 68723570860085) (lf 12839492374438441861196) (lf 3211529)) (node (lf 12550627475) (lf 565315) (lf 1876069) (lf 3293511)) (node (lf 2617548809) (lf 1679555) (lf 16980484269) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 15301697636) (lf 4765048839) (lf 4765048839)) (lf 434227) (lf 8117540287063797563540) (lf 68726792364093)) (node (lf 1243039678052057092) (lf 12953559221) (lf 9298167940976811344076) (lf 3162395)) (node (lf 12819030159) (lf 14295801989) (lf 9003074083391570215076) (lf 3277151)) (node (lf 10994736881380318609442) (lf 6241755149) (lf 17114718415) (lf 17046986878))) (node (node (lf 1122439) (lf 6936804533563976614036) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 14295670933) (lf 8523341871) (lf 140202833862871) (lf 3309861)) (node (lf 1368227) (lf 118211393151111) (lf 9076870068535266394278) (lf 3285391)) (node (lf 4094009357) (lf 6375989319) (lf 1153051262549885104) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 4058562945784431820814) (lf 15101206735) (lf 9224480056518695862450)) (node (lf 927837190414786694) (lf 8254906427) (lf 16846151899) (lf 17248821441)) (node (lf 118759605059732) (lf 106115691389105) (lf 141302345490653) (lf 3326271)) (node (lf 385063) (lf 1044953874094915720) (lf 1958123) (lf 126453501706256))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 14698586323) (lf 114248139091603012690067514)) (node (lf 3422724115) (lf 68723570810925) (lf 14832853205) (lf 3244301)) (node (lf 14832328845) (lf 1630403) (lf 59930430971973) (lf 3244363)) (node (lf 3288637449) (lf 1925327) (lf 130307497500845) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 417811) (lf 9003002018649834291348) (lf 563017030879117372)) (node (lf 12147925139) (lf 16980123837) (lf 53332690001999) (lf 3293467)) (node (lf 122058542629006) (lf 125908377182341) (lf 57731273252903) (lf 3162467)) (node (lf 1433763) (lf 15906513101) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 1187977) (lf 9002857884217955877012) (lf 15101272279) (lf 141304358985951)) (node (lf 5838659591) (lf 12953575599) (lf 17114603743) (lf 3244331)) (node (lf 3557138469) (lf 14564253893) (lf 9076870067985174806694) (lf 3187075)) (node (lf 15906250925) (lf 6375989263) (lf 8188084274) (lf 12885778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119231fc59b0c7d 0xa02438c36509be 0x19e213bc2770c12 0x80c0a448738c6a) (w 0xc040f448758402 0x19c20942fd85fa 0x88c11384fd02c2 0x21e61f2808e90ef)) (q (w 0x19a633686030cd1 0xb5c336c29304f5 0x18bc283846c90f7 0x15ac2fe828e90fb) (w 0x154c302855890ff 0xbdc0cf828a8aa7 0x1aa435586ff03ae 0x8cc04f45598026))) (q (q (w 0x184430d85769103 0x183c30a86809107 0x221e2fd828c910b 0x222627e84f30789) (w 0x115e22f860708ad 0xa3222fc61508b1 0x1904331488b84ae 0x18bc238488d8c46)) (q (w 0x1972448c109111f 0x38c0a448938c6a 0x41c01348958256 0x183c23a48978206) (w 0x13d41b6846f88de 0x3e41ab845a88eb 0x1fb42d787e481f3 0xbec17f81e89133)))) (q (q (q (w 0x226e24487de85f7 0x227632086910ccd 0x8d244fc0f308b1 0x1e0c39e48a18bb2) (w 0x229632086669147 0x229e16c86251139 0x22a627f86970a4d 0x20b2455c30703d1)) (q (w 0x20ea456c48b0912 0x153a457c48b0906 0xdc423948b18b5e 0x22d631a86749167) (w 0x115245bc25704e1 0x122c3fc48b9869e 0x22f624588529177 0x199245fc6350ced))) (q (q (w 0x18ac44f48c18c82 0x23161b9846e9187 0x2292463c2f10cf1 0x1e0c36c48a58d1e) (w 0x2326308827a8db3 0x46a465c6cf0201 0x85c14548cd81d6 0xd3c22b42178436)) (q (w 0x234621a852c919f 0x19a2469c50b08dd 0x1d6c3a148d58b5e 0x235e0eb83b30e06) (w 0x9ea46cc5d903d1 0x9a073c0e704c6 0x17642f748db86e6 0x237e16c866691bb))))) (q (q (q (q (w 0xc0c19848e18c4a 0x75c359870491c7 0x239618181608e0b 0x199a473c5fd0a8d) (w 0x7a2474c2e50c4a 0x142c44848eb8c8a 0x1b463be86d09123 0x23b607580ed0fbd)) (q (w 0x23be1cf83db0741 0x7a236ac6b30da9 0x181c33348f183f6 0x19a247ac47311e7) (w 0x23e626a88f78b6a 0xd3c26880e508ad 0x23f632088e891f7 0x117247fc12b0199))) (q (q (w 0xcfc46d49018c3a 0x240e298854691b7 0x2312482c5a50cd1 0x13e4237490789de) (w 0x242e31d86789213 0x75a486c5af0bd9 0x13fc29547038e06 0x102e20585e2921f)) (q (w 0x244622381330945 0x492472c4ff11c9 0x203444b491381d6 0x225a48ac1090f76) (w 0xcca44bc8090f6e 0x1344467491785be 0x246e03f811c9233 0x193248ec35f08b5)))) (q (q (q (w 0x78c0f0849f0cfe 0x1936178828a893f 0x143a33fc0e90249 0x564204891f8942) (w 0x1dfc37d492182c2 0x248e06b81d70d8a 0x187a492c3550aa9 0x228c3b849278c96)) (q (w 0x24ae2e689298766 0x1aa2496c6410d01 0x24be00986ff0efa 0x24c616882e303d1) (w 0x1cfa499c25704d9 0x138423249358efa 0x24e60b1851c926f 0x24ee09784c10945))) (q (q (w 0xa2a49ec5bb0a9d 0xb9c0f4493f84ae 0x25060a882d385a6 0x5840ad82ab0611) (w 0x1ac635986b08557 0x153a359c2630199 0x7124a1c44d068a 0x2f40934945830e)) (q (w 0x18d432c40bd889e 0x251e178893e824f 0x25262fa81ff0bd9 0x6c24a5c5ed0b86) (w 0x19240f4494d8442 0xcc416d82fa929f 0x105428e49518666 0x1aac354801292a7)))))) (q (q (q (q (q (w 0x1aae096815c8d53 0x1dea4aac2bb0cb9 0xf4432c49578e0a 0x256e067845292b3) (w 0x9ba497c92f03ad 0x255415d895d8bf6 0x1bfe37f81d692ab 0x150a4afc5fd0515)) (q (w 0x1cfc1d949618bf2 0x258e16481e88e7f 0xb8617082cf03d1 0x191c282812f0945) (w 0x259e100827a92cb 0x15424b4c25504fd 0x17ec33c496b8b7a 0x1a94351801292db))) (q (q (w 0x1a9607d846a8d47 0x1a2a4a7c5a3129d 0x14624b7c6470a0a 0xd14226497189b2) (w 0x25d6320868292e7 0xa424a6c1771299 0xbb44ab497785d2 0x19d433c821d0b9a)) (q (w 0x25ee12b828e92f3 0x19724bec12b0299 0x1dfc36b497f8bf6 0x260612880b28daf) (w 0x11624c1c3050d15 0x4bc0a6498589a6 0x26260958158930f 0x187a4c5c43d08e1)))) (q (q (q (w 0x228c3aa449f893e 0x260a451c4ed0766 0x8ac04f49838c92 0x263e07d8468931b) (w 0x258a4c8c2430635 0x13e4292496385aa 0x26561a284569327 0xe8a4cbc4010a49)) (q (w 0x17f42a2499980fa 0x17ba4cec2711337 0xbf24cfc5f507be 0xb64332832d0b7a) (w 0x7ec13c49a18c82 0x268e0ff86650c2e 0x57a4d2c19105f5 0x25405a49a7813a))) (q (q (w 0x26ae04281509353 0x11b24d6c5df03d1 0x9da4d7c44309de 0x17da4d8c33303f6) (w 0x258a2b8c5f30ae2 0x7a24d9c2d910d2 0x1a12165c2cb05b6 0x14c42b449b589fe)) (q (w 0x1c963c18724936f 0x76c130819904f1 0x49401f827c9373 0x92419849bb81de) (w 0x26fe215852c937b 0x1fac44449c18992 0x93c17d48898fba 0x14b24e1c32d0666))))) (q (q (q (q (w 0x1f433f49c58996 0x271e1b1857e8cff 0xaba4e4c0eb04ed 0x11e44c549cb825a) (w 0xf401f827688f3 0x262e2e28574807b 0x6c24e6c12d0299 0x19924e7c22900ca)) (q (w 0x88c47849d18b5e 0x9ec140826111e3 0x3cc22d42818666 0x181430d827c93a7) (w 0x275e318857e93ab 0x2766315843d13a5 0x15da358c6b10025 0x13dc23749db8c5a))) (q (q (w 0x162c318857a93bb 0x24c05a49df8a6a 0x18a40ca827c93c3 0x2796252844e93c7) (w 0x15aa4b3c96704f9 0x253c34149e78a62 0x10d42c783a093d3 0xb7416681e893d7)) (q (w 0x262e1b1898a93db 0x14d42ba49ef8cea 0x27ce2e2857e93e3 0x27aa4fac04108b5) (w 0x17644a749eb86ea 0x1c9a4fbc6890d0a 0x24d61a683b3126a 0x17444c188ab13ed)))) (q (q (q (w 0x93c19948ab8c5a 0x184c2ab498385aa 0x1a124fdc66313f3 0x27f64a781e9060a) (w 0xa0430b859d0cc9 0xa0616c832d04f6 0x1a1e343860b0d11 0x1a2602182030331)) (q (w 0x21e2440c4111101 0x1844c64879808a 0x273e0bb89ce931b 0x178a344c1750d11) (w 0xcfc1bd45e38b3e 0xd8619e836086f7 0x6c223ac47f08e9 0x5dc0d941b182ee))) (q (q (w 0x170e2ce85c28367 0x65a0ccc1750331 0x5d40cd419782ea 0x102e2cf840a8337) (w 0x23c24ecc47d13b1 0x3ac43d48f182ea 0x16b62ca85ac90f7 0xd322d5c5950b55)) (q (w 0xce41b4434d866e 0xdae19c836a86d3 0xd2a2e7c5970b9d 0x165c2e5434b866e) (w 0x17362cb85cc8b97 0x632299c5990a65 0xa4c489418d82da 0x249631389249227))))))) (q (q (q (q (q (q (w 0x274a4b5c62112d5 0x18844fd49d38c56 0x268e17189a293f7 0x21da0f2c1e51371) (w 0x18844d04225844a 0x15660b6855890ef 0x4a357c6af0025 0x1ab400946a78d4e)) (q (w 0x1ab637d81d68027 0x75a37dc6fd03ad 0x1cec1d941d78e02 0x1c0639e83b28dfb) (w 0xeca39dc7410765 0x1d141d9473d8e86 0x1d063b185328767 0x14ca3a1c7670a65))) (q (q (w 0x1d9429947458ec2 0x14ce3af85328ec3 0x18fa3afc7850c7d 0x1e0431f47638f12) (w 0x18fe3c3863e8ecb 0x1cba38ac77f0e29 0x1dfc356472f8efe 0x1bf63bf86fc8d5b)) (q (w 0x1bc2299c77f0a65 0x1e0c35346f18f06 0x1bee3c186fa8d4f 0x1d12380c7830e01) (w 0x1e0c3b247458f06 0x1ae63be86b88ecb 0x1bca363c77d0d8d 0x1df439346f38efa)))) (q (q (q (w 0x1cce3be87328e4f 0x1bd23a0c77d0e81 0x1ddc3ba46f58eee 0x1ca63bb87288ecf) (w 0x1cd2385c7770e15 0x1ddc00947358eee 0x75e3bb81d68027 0x1b2a39dc7770e75)) (q (w 0x1d6c36f46cb8eb6 0x1bae3ad86ea8dbf 0x1cda395c75b0e55 0x1d6c3a447378eb6) (w 0x1d663ad87588e93 0x1cf2357c75b0d5d 0x1c8438f473d8eb6 0x1be639086f88e3f))) (q (q (w 0x1aea370c7210dc1 0x1c8436646bb8e42 0x1c4e39087128d9b 0x9a376c7210dd9) (w 0xef401347219042 0xd061a08026877b 0x9a19ec33d004d 0xcd4013475b903e)) (q (w 0xcfe19f8026866b 0x9a1a1c343004d 0xf0401343b7876e 0x1dd640a80268783) (w 0x9a3bbc809004d 0x2094013477d8fe6 0x1e0641480268eff 0x9a3c1c80d004d))))) (q (q (q (q (w 0x204401347859032 0x1e263ee80268f0f 0xf12013c795004d 0x1ecc1e24025804a) (w 0x6e00d83c48f2b 0x1e52010c0210789 0x1f3c39043c58f9e 0x1d6e3e6875a8e43)) (q (w 0xd0a19ac7b10669 0x5cc3a1434382f6 0x1d860b987608e87 0x1d12299c1730a65) (w 0x5cc3a0474582e6 0x1dd63e187748e83 0x1df23bbc7b70eed 0x1f4c3bf477d8f5a))) (q (q (w 0x1e063eb87808eff 0x1e123c1c7bb0f05 0x1efc3c347858f8e 0x1e263d487888f0f) (w 0x268a013c78d004d 0x1a4443b478d8c4a 0x1ece0c3899c8f2b 0x186433085a50aad)) (q (w 0x189c22b845b094a 0x1fce0c385488fbb 0x20260c388e704d9 0x24ba406c07713d5) (w 0x662408c25b04b2 0x205613e8967007e 0x164421a83590745 0x16c421885ec9033)))) (q (q (q (w 0x13c427d8020903f 0x209612b826e9043 0x148a414c5d10bdd 0x239e27d8877884a) (w 0x11724b3c18704d9 0x11c13c499d868a 0x7960f282611343 0xcb43c6822303d2)) (q (w 0x5423c6c2810666 0x19624d1c2770d12 0x23aa4dcc5450bf2 0x7fe334866703fe) (w 0x24ba475c95d0cb9 0x1a124aec1a30352 0x18943c649eb8c82 0x8140cc478d85b2))) (q (q (w 0x185c13c827b008e 0xb124ffc6690cce 0x9ea500c6ad0e1a 0x7a20f2c26103ca) (w 0x15a2126c24d048e 0xdc42bf4a03834e 0x242e26e890a940b 0x11ca060c0c10251)) (q (w 0x69c4db4a078c2a 0x282e13089ca9413 0x71205ec0bd0929 0x24ea24ac16f02da) (w 0x24ee32185030886 0x2836222810d0199 0x283e071812b04c6 0x17fa508c25f0519)))))) (q (q (q (q (q (w 0x33c2284a138a72 0x285e09482a0942b 0x146250cc4a70899 0x27aa50dc4a709ba) (w 0x287e3178a1d8a16 0x1a2a510c62f13d5 0x24c0b04a238a16 0x142c1818a20944b)) (q (w 0x11ec22c4a278d22 0x7ec0cc4a2981ee 0x28b6269866a9457 0x14c4517c1a70ad5) (w 0x28ce1f386669463 0x22e243ec36d10f9 0x943be48b9899e 0xa2a51ac01b0042))) (q (q (w 0x6941474a378bf6 0x6c01087809473 0x1ec05b4a3b90da 0x1d44f0407b8106) (w 0x28f64f2866a93c3 0x2ba51fc303065d 0x11ec2384a41810a 0x43c4624a43887a)) (q (w 0x166c32d8866948b 0x1c341604a478b2a 0xbe40eb871a9493 0x18ac5144a4b8532) (w 0x166c32c4a29887a 0x293e12e85fe949b 0x1972528c50908dd 0x18bc3454a538c72)))) (q (q (q (w 0x3e631580f894ab 0x295e10882130ced 0x19ea52cc3370899 0x230252dc2110426) (w 0x165c33b4a5d8d22 0x1a5451f4a5f8b36 0x1bf43b485ac947f 0x298e0f88a618b2a)) (q (w 0x8441078a3714ad 0x9143568706946f 0x299e01a854894cb 0x1d1e20e86fd0e8d) (w 0x29a6318837108d9 0x1cb2535c1f10b59 0xcdc01a834b0d62 0x29be346892c94db))) (q (q (w 0x5f44b44a718ba2 0x29ce2cc854492d3 0x15aa53ac68d1441 0x83c1484a778bfa) (w 0x8441454a798422 0x29362ca8a4c94f7 0x71a53ec5310bfd 0x198253fc16f02da)) (q (w 0xd1c2264a8183de 0x2a1615a8a529507 0x1962543c58f0be1 0x2a262d383c912c2) (w 0x15aa545c50b1009 0x83c4db4a8d80aa 0x17444314a8f8426 0x2a4e29885449523))))) (q (q (q (q (w 0x2a561fb83fd0acd 0x21ba546c0531519 0xba41454a978a16 0x2a6e14f82f89533) (w 0x150a54ec5d10be9 0x6245334a9f8a62 0xf3c1ea854894cf 0x208c34d87f09543)) (q (w 0x9fc30b86669547 0x29ac382876e8c2f 0x165c33a4aa58b2a 0x5c43264aa78b36) (w 0x18f433c4aa982de 0x21aa556c2ed1557 0x2abe43387ff114e 0x2ac6346869b1009))) (q (q (w 0x2ac4401869510dd 0x2ace1ea85429563 0x1a1a30bc6250c2d 0x10e42f84ab58ba2) (w 0xdc42ba4ab78b1e 0x2aee2e8858f1573 0x2876317868d1439 0xc5a539c59514e5)) (q (w 0x14ec2ff4abd85da 0x258432d453b8ca2 0x2afe024833c92c3 0x1dd2560c033038d) (w 0x2b0e00d80250042 0x1a2a540c1f11501 0x11ec4594ac58ba2 0x1a343334ac7887a)))) (q (q (q (w 0x2b2e31286411593 0x26ce16c87d31365 0x2b3631785d10af9 0x200c55888fd1009) (w 0x10f407b845c91fb 0x2afe0ba8abe959f 0x152251ac8011469 0xf242264ad182fa)) (q (w 0x16542cc854295a7 0x2b5e31e867695ab 0x24b2521ca43100d 0x16dc4604ad98bae) (w 0x2b7631282e315b7 0x2b7e04b84290165 0xcfa570c10f0ee9 0x93c1974ae3804a))) (q (q (w 0x2b9634a830313ee 0x2b9e39e876d0b55 0x1dd2574c77b0b99 0x1ee21c807b13c2) (w 0x24ba4f0c01b0ee9 0x12bc28c4aeb857a 0x2bbe31b865c95db 0x2bc62c785d10aed)) (q (w 0x1c0a55ec2b51579 0xc62579c239047a 0xb945654af585e6 0x2be63468adc95ef) (w 0x9400d80210f05 0x18642ba4afb9086 0x163c1b885d108ee 0x2bfe309868a95fb)))))))) (q (q (q (q (q (q (q (w 0x2b3457e8575139e 0x2b361b886310ba2 0x2c0614685fb118d 0x93c12482fd13d1) (w 0x1de42e649e98d2a 0x2b362c78acc9607 0x161450483f90ad5 0x267a582c1a70a62)) (q (w 0x1512583c58f0ba2 0x27a45834b0983e2 0x29a2585c6950ba2 0x2c2534c47b087a) (w 0x1992586c0970852 0x14fc32c4b0f8c8a 0x8c44fe4b11889a 0x2b7656e8a21125a))) (q (q (w 0x7a449885b70cc9 0x2c560108abe9627 0x1cf258bc30713ed 0x28ea58cc4e309ba) (w 0x278251dc86d004a 0x20e24f0c8590042 0x171433d4b1b8a16 0x2c7e2858826963b)) (q (w 0x2c8628185091469 0x1472591c5851461 0x9240f444198832 0x1a044364b25849e) (w 0x5d413c4b278b46 0x167c5934b2982f2 0x2cae592832a964f 0x2b8a596c2d71651)))) (q (q (q (w 0x3e2571c36d06e6 0x18dc32c4b2f887a 0x2cce15e831a9663 0x2c0259ac37108dd) (w 0x8b40d84b0185e2 0xe6259bc57b0aea 0x9ea59cc3a10082 0x69c0e249a19342)) (q (w 0xa4259ec17d1677 0x2d062378b3f81f6 0x5425a1c4450681 0x133c4464b45810e) (w 0x254059488d8b6a 0xc1c3414b478496 0x98c13f4b498bb2 0x2cae0f28b2a9697))) (q (q (w 0x2d360b78171051d 0x255e0d589570b9d 0x2d3e1778a8f0631 0x146a5a8ca59100d) (w 0x1cac3b64a95952a 0xd45a9c5ab069a 0xa2a5aac44f03f2 0xda25abc2ef0356)) (q (w 0x159a5acc567035a 0x2a541fac3f507e2 0x2d6e280846c952b 0x15d25aec10d0ee9) (w 0x2aea5afc5d10b1e 0xaec32d4abb8c5e 0x2d8e075827a96c3 0x2d9627e841f0a55))))) (q (q (q (q (w 0x5740ad822f013d 0x1f4077812496cf 0xbf416a89b096d3 0x189414049b18d2e) (w 0x19e25b5c69d0503 0x1a643314b6d89b2 0x2dc626c846496df 0x231a5b9c5af0cc5)) (q (w 0x17444f44b7589b2 0x16942a949e98c5a 0x2de62d885f696ef 0x25d24f9c9f30cf5) (w 0x1dc1a04b7b8d22 0x260c17e832c96fb 0x2e060d589b696ff 0x152e024854b0331))) (q (q (w 0x2e0e08f805b0249 0xd32588c6351621 0x2da5c2c6a30e46 0xfe41b54b87810a) (w 0x16cc0c885509713 0x2e3618386849717 0x46a5c7c5350aa1 0x22725c8c0e900f2)) (q (w 0x115244ec2df09a6 0x89c1654b93887a 0x2544181832d0d0e 0x2e5621a85f692a3) (w 0x2e5e15e8a810635 0x11fc5ccc4350a55 0x2e76247844e9737 0x2e7e0b781710515)))) (q (q (q (w 0x2e8634f84f91735 0x29625d1c6350bfd 0x98c55f4ba5895e 0xcd25d3c27704f6) (w 0x2e3441340c7818e 0x17fa5c6c339126e 0x2eae19d8ba984ae 0x5825d6c5d90d0d)) (q (w 0x2ebe34382338466 0x201a063c0f1018d 0x160c2b34bb1974a 0x1a042e285d1102e) (w 0xce42ff8635104e 0x148a5d9c8130676 0x115a5dac43508fe 0x199a5dbc0f506ae))) (q (q (w 0x122422c4bb985be 0x2ef60eb875e9777 0x2b125dfc43b0a51 0x15bc40b8bc18c5a) (w 0xcec1d483390b9e 0x1c143bd8bc3904e 0x206c3d78b97178b 0xbac17882ef05d2)) (q (w 0x2f26244811c978f 0x58c3c98bcb80f2 0x2543c94bc7978e 0x1ec40f5824103d2) (w 0x195418d8bc5103a 0x58419a8bc70a26 0x17fc319812d0256 0x3ec142828909b2)))))) (q (q (q (q (q (w 0x1ebc19c846908ca 0xbbc174833b1036 0x2f1606382eb05e2 0x1ec404180951281) (w 0x183c5dd4941903a 0x2eee31186410d16 0x5824a0c9411101 0xcd45dd8941131e)) (q (w 0xba419c812b09a6 0x25061788827018e 0x17744c7c36f0ae9 0x25044114bbb8c5a) (w 0xce45b88807178a 0x1d7c3b38bc29283 0x136414282890bfe 0x208c320846508d2))) (q (q (w 0xbac4138941174a 0xce417482ef05e2 0x5823afc3af0676 0x7a400d8307013a) (w 0xcd40a880890116 0xc5c096812b0562 0x144c41384d901f6 0x24dc2328469094a)) (q (w 0x201c22880cf16a2 0xcdc40e87b10672 0x188c56449418ebe 0x16242a34ac98c82) (w 0xac42698ac89787 0x17443404ac9862e 0xce449b4bc58c5a 0x2a041078922978f)))) (q (q (q (w 0xc5413786390a26 0xaec49f85ff062e 0x1c40d87af04ae 0xcd2003c33b0022) (w 0x58c3c9812b1796 0x10cc00d4923818e 0x20c05780b7012e 0x2074121879300f2)) (q (w 0xc640958335046e 0x250423480fb1246 0x1fc409783390ebe 0x17fc1078bbc8ebf) (w 0x1f6c12b893f0566 0x2b245a884a51596 0xcec40d87af0cde 0xc5c0f782b1075e))) (q (q (w 0x1bfa1d7c8230632 0x222c15981010da2 0x44006881b0f5e 0x206c3d78a00801b) (w 0xc640f78a37001a 0xa745274011862e 0x9fa4a0c33b1247 0x27645078255157e)) (q (w 0x201c47685ff0c56 0x345d286350fb6 0x202c19d8a370022 0x250418c81ef0562) (w 0x11f44484011862e 0x2ef64038ac9887a 0x4441383af174a 0x92c05740119016))))) (q (q (q (q (w 0x2f2e241811c875f 0x4ac19a80e900f2 0x2f3608481630f26 0xd045e7c07d0239) (w 0x114444880cf088a 0xcdc3d88a430906 0x209c58f862f0212 0x203c5e6801105e2)) (q (w 0x203c3af880b0fe2 0x1d7e27a89968023 0x11d4292842b0035 0x2246240810909f2) (w 0x265e27a841f0a49 0x224640e88910669 0x264a521c6311571 0x265c44880250856))) (q (q (w 0x11a2448c481103a 0x114440349938672 0x1f408e80cf01e2 0x264c07d83370916) (w 0x4bc00888911016 0x224409583349123 0x175c27d86869123 0x243e349890e932f)) (q (w 0x4600884c71121 0x2ae640384a514b1 0x204a008c8910022 0x9dc0be81951786) (w 0xcec19b833505ae 0x47a448c293018e 0x22440648bcd8912 0xcd2448c0c70526)))) (q (q (q (w 0x61c5e14bcf979e 0x116a5e1c33b066e 0x2f4e3138bd186aa 0x10f43ed8bc31026) (w 0x4455c8891018e 0x2f3c0658bd097ab 0x11a440980fb0c4e 0x1f6c06383391786)) (q (w 0x2ae45ea880b1122 0x32e55c84890022 0x199a5e8c2df0cd1 0xc0c4f582df0c02) (w 0x209c26c86910c82 0x2e9449b84651046 0x122c241880f1016 0x2f5619c8489100e))) (q (q (w 0x1f6c1aa8bc31025 0x2f5406384571122 0x424234880a818f 0x2f3a448c33901f6) (w 0x18c44594bcf8256 0x1a443108bb89167 0x2f544488bce97af 0x201c50a80110196)) (q (w 0x32c0088337018e 0x31e2a6845c8023 0x1a1a065c4ff0d0d 0x28b22a6c5d70a1a) (w 0x18cc2ff48918c46 0x4725e7c33b145b 0xee07481510076 0x116a5ecc6411691))))))) (q (q (q (q (q (q (w 0xc625edc45907c2 0x18d44634bdd8486 0x11c25f0c82717bf 0x11da5f1c46d00ce) (w 0x16bc2a84be5821e 0x2fa6083816097cf 0x2f7a5f5c3550a9d 0x33c3ee4bed89c2)) (q (w 0x1f76136826f02fa 0x4725f7c0ed0239 0x12244c98bf181f6 0x1a344114bf381da) (w 0x209c5f98807174a 0x2fce0088077178e 0x22e25fac5090041 0x22e621e847b0c46))) (q (q (w 0x25040f7800d1401 0x1ebc18c8317146e 0x2612006c2f11036 0x11f44a0c62301da) (w 0x193c0064985887a 0x11440678bca801b 0x1e4c0398985100e 0xc2c350800d02c6)) (q (w 0x202c0858511066e 0x285408e400d904e 0x120c3c9c077066e 0x12845fa4a158216) (w 0x11f41b988b908de 0x42c40e8a15100e 0x11f4079811e8943 0xbec19448b98526)))) (q (q (q (w 0x1f6c45c8bb0942b 0x128441186351756 0x202c085800d0fe2 0x2c7c237400d904e) (w 0x19bc08583730906 0x445f9880b001a 0xb7c02f88f4801b 0x12940678bd5023a)) (q (w 0x208c3208a5908a2 0x18bc0858337174a 0x261441144a1977a 0x1f6c5d5863511eb) (w 0x1284413810b1172 0x2f5403b811c8943 0x296422884a5019e 0x42c19b84a1100e))) (q (q (w 0x2f6c24d80208943 0x3cc31588c306ee 0x2eac26c87db08de 0x42c40e863517be) (w 0x22e647a847d087a 0x1fc445c8ac9104d 0xa5408f48b98942 0x114406782e511eb)) (q (w 0x160c40b4b1f866e 0x11cc40983790a86 0xcec19b86010c42 0x2f8c5ba88268a87) (w 0x199c30586330c82 0x150e33485a50a86 0x2c7c2a1861511e5 0x296425280110216))))) (q (q (q (q (w 0x2e9441184830fe2 0x4425088b9100e 0xba45d644a1801a 0x1364289831705a6) (w 0x2f1c4138a5908ca 0xac440e87b10672 0x150c5ea87f08a87 0x54410581e88a87)) (q (w 0x180426c812d171a 0x33c320866708ca 0x19a45e38451104e 0x20743d883390a86) (w 0x150e2248ab9066e 0x202c2a18ba51045 0x264c07d87928a87 0x2fba2a1c80b0a86))) (q (q (w 0x1e4e03b8807020e 0x1e4a140c2930501 0x12842a188070912 0x2912006c00d0022) (w 0x18845b944a18a12 0x1e4e24585268a87 0x149a112c2250169 0x3b440348b98d3a)) (q (w 0x2966067845111e7 0x41c08e4ab9866e 0x1dc2458ab9163f 0x36008800d101e) (w 0xe6a008c42b0a49 0x2e6a55cc42b06a2 0x131c5a84b7389ee 0x89c2f64b51894a)))) (q (q (q (w 0x1fc45f0882296eb 0x136434f86990d26 0x2e3621a85250a5a 0x2e325cdc35508ad) (w 0x11140664b8d8916 0x2ec608280df04c6 0x11d623a89070041 0x2c92483cb511719)) (q (w 0x16bc5874b518c8a 0x2e3611185f2961f 0x11d240cc07d1031 0x1dc08583731572) (w 0x2ae6067811c88eb 0x14925dec44117a5 0xa4c5b54bc789fa 0x2f2e263845896d7))) (q (q (w 0x47246fc69d11bd 0x18844e84bd580da 0x2f86178831493a3 0x1a1a44ec6231139) (w 0x2e8a5f7c403080a 0xdc42be4ba38676 0xbc41464bf38c62 0x9b25fbc25717eb)) (q (w 0x11144594bf98576 0x2ff6075811e97f7 0x2ffe2198087016d 0x2742600c2e511a9) (w 0x17ba601c64105ca 0x1c3a602c5f7080a 0x1a345ec4c078d8e 0x2b72604c62f17b3)))))) (q (q (q (q (q (w 0x33c4124add8d1a 0x303626984549817 0x10842c883550731 0x5f42a94c0f86da) (w 0x304e1b783a09823 0x305608581050669 0x11cc06683730669 0x255a60bc00d182a)) (q (w 0x18e44f385670316 0x160c5d185ff0a8e 0x206c3d783a90672 0xea612b833b066e) (w 0xba4003c0070fe1 0x13645d9868b0d2a 0x18cc12b8907101e 0x205c2e8862d0a6e))) (q (q (w 0x2eac31a88270752 0x1194564880a8acf 0x112419c85671037 0x208c5d58635104e) (w 0xce440d495789a6 0x3054078891c9037 0x11f421e862f08e2 0xc0c003491d8c4e)) (q (w 0x574483880f05d2 0x2474405899301f6 0x1124006881b09b2 0x208c5d58635104e) (w 0x1e4ab881309a6 0xcd240dc1090239 0x276440d804100ee 0x1194405847d1762)))) (q (q (q (w 0x206e079800d0672 0x3e460a88c50669 0x1364006843d1762 0x110435948c59036) (w 0x47402c807d066a 0x202c4c980fb02b6 0x1364079800d118a 0x1f6c40dc4891036)) (q (w 0x11344034007800e 0x1e19b84a5000e 0x1132462c0eb0299 0x2e94407491d895e) (w 0x206c4034957920e 0xdd42ba481b92ae 0x206e40d882286eb 0x11641ab8609182d))) (q (q (w 0x255e21e800708ae 0x203c4118ba511e5 0x159c23248f3920e 0x205c31689571016) (w 0xce41aa88130752 0x115c12b8ba3104e 0x2e9440388f3000e 0x203c411881b0fb6)) (q (w 0x2e944038489120e 0xea6483880f1046 0xc1c1698a590299 0xcdc40e87b102ba) (w 0x209c1d48007001a 0x13644c980fb126e 0x241c407833908ca 0x19a460482d28acf))))) (q (q (q (q (w 0x1c40e87b10d1a 0x159e2b3880b0752 0x1c00682e51189 0x2f0c3ed800d8752) (w 0x6d418a48139026 0x9b41788947102f 0x19ac33182b11546 0x95c2b38bcf104e)) (q (w 0x193c003800d0fb6 0xea440985af0c42 0x361aa8b92800f 0x11c21d4c42d0745) (w 0x140c23845678886 0x3845de48138886 0x23ce03b81229037 0x198a483c69911a9))) (q (q (w 0x188432085af0d1a 0x3cc315827c92af 0x2a8e252866a94b3 0x2b625c9c4f70d01) (w 0x80c0cb4ad989f6 0x1a642c8890c9747 0xf8c1b0490d886a 0x1dda5d2c3991672)) (q (w 0x20d4010801b004a 0x282e1828a0a9757 0x92c0f4894f05c2 0x3bc3bb4bb384a2) (w 0xde45a14bbd81be 0x2d0e318846f08e2 0xa3c17580bb125d 0x15d25e1c28b16ae)))) (q (q (q (w 0x123c1d94bcf8c5a 0x18c45634c1587aa 0x1744316857c958f 0xbd417b88d6982f) (w 0x306e02481969833 0x307606880d30d61 0x307e20f842b0041 0x824610c2a303d1)) (q (w 0x3052611c6670cc6 0x9bc32d80330d62 0x9ba612c26d0cba 0x189c00648119022) (w 0x18bc2218b5a801b 0x309e15f865c96b7 0x1d1a614c07f0235 0x145431b83cd07e2))) (q (q (w 0x12bc32e866108ca 0x28e607f8a389857 0x1982616c7030d5e 0xafc1368c2f83ea) (w 0x30ce1f8836a9863 0x2fe261ac4e108cd 0x30de3d3816d02e2 0x2cba61cc36308d5)) (q (w 0x122407c4b2f88f6 0x30ee21a85f081f3 0x1f524efc37113bd 0x2a8c2264c3d8c6a) (w 0x30fe29a8aba9547 0x48a620c631166d 0x6444b54c4381f6 0x10f423d8bd292d7))))))))) (q (q (q (q (q (q (q (q (w 0x17443168974988b 0x1dec35d8070988f 0x71c24a85cf0486 0x161c2b4856b06ca) (w 0x1ee462387c50d77 0x193417487d5143e 0x5bc14987ab173e 0x5b4005800502e2)) (q (w 0x1aea624c1d102e6 0x5b4005800502de 0x1ee4005c1d102e6 0x1aee17487d5143e) (w 0x5ac16c89d11655 0x2cae62486250f96 0xba459586bb0f55 0x1aee5cf87d50c82))) (q (q (w 0x311c625c2e9173d 0x1aee3ea86bb0f8a 0x5ac5958b510655 0x312c16c8c490f96) (w 0xcac55487aa8657 0x1aee346832b8d76 0x5bc326869b0f55 0x1aec3ea832b02e2)) (q (w 0x1aee2c387c48657 0x1a2c595c61508ed 0x5cc0b885fe9893 0x313616a82fc9897) (w 0x313e31a84e10ce9 0x1aca628c4af089d 0x1a2a629c4410256 0x5cc0b884d9145a)))) (q (q (q (w 0x315e2d5865a98ab 0xfc418d82430e8d 0x146423284b10caa 0x312c31b87c90f5e) (w 0x1f1262cc32b0fa2 0x31542e285d10ade 0x5cc62c856f88c6 0x1f540b8816f051e)) (q (w 0x31665cf82e91552 0x5cc62c856f0a35 0x1f540b8816f051e 0x15be5cf82e91552) (w 0x30ac3e285d118a9 0x246c24487b50016 0x58c187878b01d6 0x1f543e487af0ade))) (q (q (w 0x5c414780fb1552 0xcac3e88b9f05d2 0x2c3e2456f82de 0x2aa43ea856f0c5a) (w 0x1e2e31686848adf 0x18cc00586930f8a 0x13fc5cf82e91896 0x15bc3de8aa90faa)) (q (w 0x15be2c385688017 0x31223d7c62f15f9 0x17141b1862f0a16 0x15ac3ea80fb05d2) (w 0x2aa41478b9f0ad2 0x5c40b787c50d76 0x1ef600587b902e6 0xba42858a2d1589))))) (q (q (q (q (w 0x5c45548b9f0faa 0x1ee43de863102e6 0x1b40e3400b8016 0x1ef603e89128f73) (w 0x1eaa3e4c3290f55 0x186c302800b10f6 0x312c3168c3c945b 0x46c1c68077166e)) (q (w 0x3ec14980eb023e 0x1f440b8816f051e 0x28b400587ab0656 0x3ec466432b8b1e) (w 0x161c5a68a7f00da 0x1eac149832b0f8a 0xbf44de400b8016 0xcae5bf898312c6))) (q (q (w 0x1252466c00b186d 0xbe45cf4983846e 0x9c406b86c50e2a 0x5b4007800502e2) (w 0x2c3d381d503a2 0x3e62588cd0c6a 0x1f1235dc9e90d75 0x173c51f856913d2)) (q (w 0x1c943b3834d074a 0x11342a287170e36 0x195432987d505f2 0x9b431a87ab0562) (w 0x5c40b78c4b119a 0x5b400287cb02d6 0x1e9c0ea81d102e6 0x28fa002c00f0016)))) (q (q (q (w 0x1eac15887d50d76 0x312c466826d0c6a 0x5b43e5816b02e2 0x2e7c002800b0f4e) (w 0x153c2528972800b 0x18842d785350cc6 0x16242c387c10f8a 0x122c468400f8b02)) (q (w 0x24120eac69903a3 0x13340ea46538562 0x8dc18687c88d77 0x3ec08d806d0386) (w 0x5bc5cf828f05d2 0x9b4158816d02e2 0x2c3d3816d02e2 0x1d9e398836a8e2b))) (q (q (w 0xd8431085af0cd5 0x12940a8804507ca 0xd862248345089a 0x3e0078983065d) (w 0x3a1f2c1650a35 0xa545cf82e90d36 0x17fc31980050fa2 0x5b413682b102e6)) (q (w 0x5c400587a70e2a 0x5b40b88270801f 0x3c067800b0f4e 0x16244e887c0801f) (w 0xac4269866682e7 0x1f0630a845c8e2b 0x9b23e2c0cf1329 0x5b40b8832f0562)))))) (q (q (q (q (q (w 0x1f26174800b0f4e 0x1f243d5830d04d9 0x1e9c0b68171046e 0x12565cf84950016) (w 0x149a3e4c6230e29 0x1f2413648cd89fe 0x5b44a387d50c82 0x3c3da80050fa2)) (q (w 0x5c40b7800b0f4e 0xcbc5a88172801f 0x5ac24a826d0562 0x2c3d3816d0f96) (w 0x3c3d58b9f05d2 0x3e00287d102e2 0x5ae002869b0fa1 0x1eac4a3868d0fa9))) (q (q (w 0x1f440b7800f02d6 0x1600587a7000a 0x14b2005c4030a59 0x146a007c435090a) (w 0x160c4f3416b882a 0x5be0828bfa82db 0x17bc2fb84050bc5 0x5ce24188b282e3)) (q (w 0x23e224ac2df13a1 0x16942f647a785be 0x1ed606788b68f57 0x1d023b0c33b0ec1) (w 0xcec3a147418676 0x14ce19d85328e87 0x311a19dc33b0e89 0x3cc5de47458d1a)))) (q (q (q (w 0x3623d800c8f93 0x5ba3e5c4891035 0x1a6c3d3416f8906 0x1f46245880c8f4f) (w 0x2b3a3eac69311cd 0x160c4db480d8c56 0x23463108b0e9037 0x237a40cc48b1031)) (q (w 0x1a3460148df8c4a 0x231616b88c491cf 0x3052482c47b181d 0x160c54949738b2a) (w 0x26562598a829307 0x2c2a23ac48308e9 0x18944ff49bd8c5a 0xcae34a832a93cf))) (q (q (w 0x15f24ffc6251625 0x28222bcc5790c1a 0xeec4de457d8b0a 0x28261e58ad2937b) (w 0x2b4a516c3cb1511 0x18bc56e4a7f8966 0x161c2c488549513 0x2aa60c388b69527)) (q (w 0x2b1625384ad0765 0x2b3e29881870a8d 0x31a569c4cd1801 0x199c33486170c2a) (w 0x31e07b82e509a6 0x66256ec0251629 0x1854102845d0092 0xb9447486170cd2))))) (q (q (q (q (w 0x2bf631184d301ee 0xa6405d8a8d125d 0x714138826d0422 0x69c12b893f051e) (w 0x7bc136492f800a 0x69c12b892f038a 0x2a3e54781c4925f 0x95c497802b04e1)) (q (w 0x2c2e0e3892f800e 0x61c29881a70b0a 0x2c4e2be8597161f 0x71c2be8597125d) (w 0x24be29881a70b0a 0xb0258ac7430bfd 0x145c24b4d81a6 0x2dfe347892c96a3))) (q (q (w 0xa3a5c2c693177d 0x13044744b9f834e 0xf8c33448e98c86 0xa6414d828a87c7) (w 0x257e4af8568977f 0x1e2a5fdc2130422 0x2b0a3c5c6410d22 0x1a445e84ac390b2)) (q (w 0x1214263852c9807 0x13a2607c69f086a 0x21ac60ac7010eaa 0x12ac2264c37904e) (w 0x1ac45a88c3d8766 0x97c1474c47800a 0x25642264c4b81fa 0xd45754c558966)))) (q (q (q (w 0x14227844d0cba 0x1a8c36280d495d7 0x7b40c64c59800a 0x1bbe377818c98b7) (w 0x317608280df023d 0x1e1a62fc5df0d15 0x26b2630c1070206 0x26b6316857f0b3e)) (q (w 0x3162005c00b0a4d 0x19aa631c0fd01fe 0x13dc23b4c65899a 0x132c2944c678c5e) (w 0xc0c4da4c698862 0x31ae15e865c936b 0x30824d3c307134d 0x52c0a6822f040e))) (q (q (w 0x402103c15d02b6 0x8be146828b00a6 0x26be3188371135d 0x18ee31d84e50ce9) (w 0xdaa610c8870ced 0x27942924c6d8e72 0x139427388d693cb 0xf2c28c4c6f800a)) (q (w 0x144bc4c718a36 0x2576002895c92f3 0x4a351c0050d45 0x143534013800a) (w 0x1ac600286b08d4f 0x1aba354c0050d51 0x1438146af800a 0x1c1600287048e07))))))) (q (q (q (q (q (q (w 0x1ab237fc0050dfd 0x1437d46ad800a 0x75e00281d68df7 0x2bca46bc00511ad) (w 0x145324af3800a 0x28060028a0094cb 0x2a92536c00514d9 0x145254aa5800a)) (q (w 0x2f0e0028bc29497 0x204260cc0051831 0x146124811800a 0x30760028c1c984b) (w 0x1c0a002c0051859 0x1aa43b94c2d8d5e 0x235a63ac5cd18e7 0xeca120c7470482))) (q (q (w 0x7ec2f84747983a 0x1a8c35a4c77840a 0x31ee273867a98f3 0x1e1a63ec4e10cf5) (w 0x213c012801b0042 0x16d421685ec98ff 0x320e35883b29903 0xc5c18d82eb15e5)) (q (w 0xa3c2fe8568990b 0xf8a644c1a7190f 0x61c13843e387c2 0x82c10481509917) (w 0x1bf43a684b4991b 0x22fc10c893e896b 0x12cc2558c1911ae 0x9b2647c2bf056e)))) (q (q (q (w 0x120c48d418b8316 0x324e05d8c589923 0x325626f84db0e7d 0x115a64bc2130b99) (w 0xd5c0788c998912 0x184c30d82ae9937 0x3240478148993b 0x49408f872100fe)) (q (w 0x774067867f1706 0xc0c4364c9f8776 0x21a426c88731943 0x113c25286690a4e) (w 0x327c19182e90b3a 0x17b2651c31f063a 0x32962ce859f086a 0x16742d186210cc9))) (q (q (w 0x33c07d811e994f 0x21a2654c44f08ce 0x167425284af0cd2 0x31fc64f844f1957) (w 0xf0c1df83bb1946 0x327e18e8323063e 0x1674313858d17d5 0x13844394beb8b42)) (q (w 0xba4181886d1947 0x168c3118664995b 0x3b408f4caf8b3a 0xba412b828d01f6) (w 0x327e64f8835063e 0x15d2658cbeb10b1 0xe441c2854f0c02 0x16042c488590bda))))) (q (q (q (q (w 0xe162d0859d0b3e 0x5f40c3855310b1 0x15d40ce837f038a 0x16842ce859f0aee) (w 0x32ce245884e86ff 0x18043328869195a 0x168c521884306fe 0x163c2d0859d0b3e)) (q (w 0x327c1c2831d046e 0x1ed408d437f8646 0xa3449f80fb036e 0x31fa1c2c06d04ae) (w 0x15da65ac843195a 0x18744e94cb78b16 0x3cc5c1827b174e 0x152c1ba4ba78c56))) (q (q (w 0x1874131845b157e 0x77413b827b0c22 0x152e31585a10b3e 0xdd62d0859f06e9) (w 0xc7424480f70a95 0x152e1bf87eb063e 0x2afe02f80670245 0x15fc02e89cf0245)) (q (w 0x2afe2d0859f157e 0x60c2a082c10cb5 0x1c3c561886908a2 0x1aa43148625019e) (w 0x5f4016827904ee 0x7242fd825d04be 0x8dc0ce828b038a 0x20741e183bf0776)))) (q (q (q (w 0x15fa65cc5810fd6 0x2afc65c8cbb8716 0x16842cf804d06ea 0x11a255fc83505d2) (w 0xe3c1b888431886 0x6c42bf4c4386c6 0x16840f1859f1886 0x310c0d885769887)) (q (w 0xc7c2d081e30b3e 0x32e665d85769887 0x310c0d885a10b3e 0xc2c2a58abf03c6) (w 0x2afe1bf831f063a 0x310e39f873306d5 0xc7c55f860116c5 0x2afe1bf87eb063a))) (q (q (w 0x14dc4e481dd0331 0x17fc62a873f0e82 0x156c40e859309ca 0x18d433b83fd002a) (w 0xde45f249c990e6 0x21cc26c89c915f6 0xba41e183bf0776 0x152c41a831f1942)) (q (w 0xdfc3f5861d04aa 0xc74304866510d2 0x18442ce83230b46 0x6c465c454b957e) (w 0x1c8401e80ef024a 0x2afc30882630a96 0x78c2cf837f0fd6 0xdfe18e831f0b42)))))) (q (q (q (q (q (w 0x119c26c84e1164d 0xefc1dd848b18fe 0x18444d0454b8786 0x2bea2a5c54b0c02) (w 0x49407d854b0212 0xeec01e80ef0236 0x199201ec3c3077e 0x152e2ce85a30c4a)) (q (w 0x17fc33b85630515 0x9541748ca10c6a 0x218418f80eb04f6 0xc8c2a5886906fe) (w 0x69c1454563863a 0x3ac0cc82769343 0xf40ee85630c52 0xf6191831d063e))) (q (q (w 0x26820ccc1a70391 0x2686174856384ae 0x4924e4c0fb1115 0x1faa55fc123018a) (w 0x21a2593c03d193e 0x32bc23e8487196a 0x2d8e1e183bf0776 0x24dc48583670e8d)) (q (w 0x21c456183471942 0x113c4348ca7089a 0xba440e8593195a 0xeec1df8c7f1956) (w 0x3fc64147478786 0x20d4245874697cb 0x120c57d474796c6 0xf0c1df83bb0e8e)))) (q (q (q (w 0xdfc430831d0646 0xf6593803d0fd6 0x153a18ec60708ed 0x16842ce83550c4e) (w 0xe441c9891286ff 0x153c2a885ed1836 0x16842ce859f03ba 0x2cf42a843918b22)) (q (w 0x167411b83910bd6 0x153a1c8c5870b42 0x120c23847478b22 0x13642708afb0212) (w 0x105463f84af0a2a 0x167c2c885ed194a 0x16741e183bf0776 0x167c2d1868310da))) (q (q (w 0x154c1a284529227 0x69c0e2817d04d6 0x31fc43684af1126 0x244c34f86950bd6) (w 0x18843f5883510d2 0x180430386290c4e 0xeec11b85870722 0xf42ce83c3077e)) (q (w 0x167c065439190b2 0x16741aa85569227 0x9f2593c6270b42 0x61c3f5829301d6) (w 0x2d8e11b81c502fa 0x1a0c3008611034e 0x168c2cf803d0b0a 0x66264fc6950722))))) (q (q (q (q (w 0x42411b812300da 0x2bec24183910b0a 0x32861dd83bf0786 0xa4c3f581a71289) (w 0xe442c282371942 0x1bfc31e8a4e9943 0x15ac2e483670d52 0x6240c18c4b136e)) (q (w 0x20742c981a7038a 0xe4411b85850a62 0xe466508c9f10da 0x327e300861110f5) (w 0x1a0a650c2b71049 0x163c4304ca78c5a 0x1ac46364cad8722 0x28163188a04995f))) (q (q (w 0x6c2448c89110d1 0x26cc2a5437586ea 0x154265ac86903c6 0x61c2bb88590c02) (w 0x7240e5819d02fa 0x32e62d0859d0b3e 0x306e2a88c1b0a9d 0x32ee2d0859d03ba)) (q (w 0x31fc14484e108d5 0xeec193869f070a 0x31fa193c3c3077e 0xc9c6528385926e) (w 0x210c1dd83bf0786 0x21842cf85a11486 0x2b0c5b183630722 0x1804316886d1976)))) (q (q (q (w 0x99c2bb88830af2 0xefc1e185a11972 0xe44430859f0776 0x18041ba4327846e) (w 0x5f40c388590aa2 0x8dc193819d038a 0xe44430859d03c6 0xdd42bb43278b42)) (q (w 0x216465d860106eb 0x99c0f183270b12 0x167c2d0839110c2 0x220e0688834864f) (w 0xc9a5b1c7410bfd 0x19c42ff4327995a 0x32b607e8466994b 0x119265cc62d16f5))) (q (q (w 0x1a2c5e784d906c6 0x16842cf85a30c5a 0x16840f183749977 0xe4443083758b3e) (w 0x37c0778720997b 0x19c0318160997f 0x37c081811e9983 0x122c3de87211987)) (q (w 0x582662c2931982 0x6c4663c06500c2 0xe12664c03d03c6 0x33242bc8363198a) (w 0x167c1dd83bf0786 0xc9c3f58cbb10da 0xe1601e839110c2 0x2da65b48cc3067d)))))))) (q (q (q (q (q (q (q (w 0x2da4245850f0709 0x15dc31686311086 0xf0c1df87cf0b3e 0xa4c1c888610b42) (w 0xe142b98cbc870b 0x2da21c2c39110c2 0x1f3c14983850716 0xe1419387ea870b)) (q (w 0x119426c8cc0870b 0xde44218363007a 0xf61c88861070a 0x1faa1bcc0650361) (w 0x17408d832701d6 0x327c2bf81b100ca 0x167c19387eb0526 0xe4443085a103c6))) (q (q (w 0xd4631403d807a 0x20d423489e5089a 0xaec29284a5098e 0xbc45ef831509b2) (w 0xd8c1ba86311086 0x1a644348237103a 0x17b4349886d1002 0x94c2cf859d0876)) (q (w 0xc9e0f181dd007a 0x19403084d90555 0x21a42bc81b117be 0x1a4c43688010d32) (w 0x167c2ce843b0bda 0x78c0ee803d04a6 0x19c03182aa870b 0xe14245832680c7)))) (q (q (q (w 0xd8c49b8842864f 0xdd4316863110da 0x331a1bac327109e 0x18c418481b10a1e) (w 0x167c2ba8579179e 0x16841e183bf03ce 0xdd401e81e3064e 0x3a406e833e864f)) (q (w 0x163c1934375823a 0xe164b6828a864f 0x18b4345438b833a 0x168c17482f110da) (w 0xae40c543918b3e 0xac415d88908317 0x29822b9c59d0b46 0x288c4364891903a))) (q (q (w 0xba42cf85a305e2 0x298627f868a9447 0x5b45b4c4630521 0x13fc28d884e993f) (w 0xc3c436868b09b2 0x167c2d182e905e2 0x7cc0fc85449977 0xbc4317886c997b)) (q (w 0xdfc42c4a239446 0x18bc5c94cc38b06 0xe825c9c59f0b46 0x29dc3264cc580fe) (w 0x1ac439c4a77834e 0x161c53b4cc986d2 0x33162418cc49997 0x97c465c6a71195))))) (q (q (q (q (w 0x3ec0758c90999b 0x288c49f82910fd6 0x1c2667c03d1002 0xa4407f8c7998f2) (w 0xd9c07f846899a3 0x210c6258c7919a7 0x2184050881d199e 0x7140e4802d064e)) (q (w 0xc9c4308587046e 0xf40f181dd04a6 0xf61938861034e 0x94e31b84ab0cb1) (w 0x2ae2193c2e914c1 0x119c2278a6181f6 0x333e084846e9573 0x11ba66ac4d90709))) (q (q (w 0x2da41c24cd78906 0x2da60d382f114ee 0x61c66cc59110b1 0x1c143bd4cdb84da) (w 0x337e31a865a99bb 0x9ca670c2f10cf5 0x28a441a4ce382fa 0x339e270851499cb)) (q (w 0x9b2674c17d0aad 0x9741454ceb84b2 0x138c2e3867499db 0x33c6356876899df) (w 0x72a679c565038d 0x151a67ac183047a 0x5b267bc1890692 0x17ca67cc1a906ce)))) (q (q (q (w 0xb946324cfb886a 0x31962ce85a30c4a 0x1aa267ec25f0bfd 0x244a67fc6ff034a) (w 0x2182489c6970606 0x123c32c4d01834e 0x2c9c42c4d038c6e 0x290e5218860964f)) (q (w 0x1cee39d8751096d 0x12142924d0589ce 0x20742c98c149a0f 0x34241fb84689a13) (w 0xbcc17687029a13 0x343663288689a17 0x72407f802d0d51 0xa44687cc4b038a))) (q (q (w 0x1dc42e68c970432 0x20742c9873f0e02 0x16403f809e9a23 0x78c24380f3023a) (w 0x1660f182ab077e 0x67c0d2802918e9 0xa34148872104be 0x16407d8103020e)) (q (w 0x2da46888c55106a 0xff426c866f103a 0x2f7c27286350cee 0x166686880105e2) (w 0x218408e80791685 0x18c53b8cbf013e 0x424155846f06c6 0x19bc1df81e30f9e)))))) (q (q (q (q (q (w 0x34344008bdf09b2 0x16602c88430902 0xba463ac2d70651 0x3436245811e997f) (w 0x16742cf869f19f5 0x33ea02cc059007a 0xf42ce859f0d32 0x218267dc84f10d2)) (q (w 0x23c0a84a05940a 0x14c60e84b49a27 0x19dc1fe848f12e6 0x251c5ef8825051a) (w 0x224c1ea825705e2 0x33ec31a82bb0cb6 0x1fac40e85931002 0xeca4b9c84f00b2))) (q (q (w 0x13345e84cfb87f2 0x345e2ce8d158d3a 0x15643b082f50ac5 0x3442ff8a390d5e) (w 0xcc12b881d0b26 0x2e6c41a4d19830e 0x18d40c388591a32 0x7d424580cf094a)) (q (w 0x1974412865b04da 0x345c43482570c6a 0x72a5cdc0590fd6 0x1abc0368703146e) (w 0x9ac06880d3023a 0x346640e8593019e 0x323c2ac84e71959 0x22dc2278451006e)))) (q (q (q (w 0xadc15f881d0b26 0xa3a647c2571472 0x3ec381828d042a 0x3440698d190d5e) (w 0x20742c98a39191e 0x323e15b82bf04ae 0x1c8458fc073163d 0x544095804510f2)) (q (w 0x131c0768457029a 0x323c41a404583ba 0x2e6c158848b008a 0x1643f58d1710d2) (w 0x14941c4811c808b 0x197441284a5019e 0x1ee243cc48108de 0x9ac68c811d034a))) (q (q (w 0xba466047b9819e 0x2d0c39088610ac6 0x11bc3e780e901ba 0xe0c2a94b438212) (w 0x5f40c38859071e 0x11e25cdc46f0b3a 0x1ee443088350c62 0x2e6c0e388b7034e)) (q (w 0x12045a1811d00da 0xadc02c87eb0212 0x13e40848879057e 0x21a431a80451086) (w 0x1643f589731a2e 0x10ec2b84045909e 0x6cc12187a10d26 0x78c036805d0392))))) (q (q (q (q (w 0x1660ce803d0b3a 0x21844d6838f0aed 0x1fc3d082430332 0x79c3e7859f03ba) (w 0x21820d9c06d0b42 0x18b412184798332 0x16403f81b30f42 0x3ac08e880100da)) (q (w 0x6ce3078bca80b3 0x273c148857f1a01 0x167c2d1868b05d2 0x34222b8c0fb0b42) (w 0x17ec5758c550956 0xa4414782eb05de 0x21840d383671896 0x13641b185710c5a))) (q (q (w 0x20742c9846708d2 0x15c607d804510da 0xe043dcc4c708ad 0x16842cf857f0aee) (w 0x69c19382908703 0x167c2d1838110c2 0x18ac1bc81b301f6 0x78c02c8571106a)) (q (w 0x2004632886901d6 0x213c022886d0916 0x6ce34b88e280b3 0x213c01e80590526) (w 0x17ca02cc04510da 0x90c3d086930876 0xc9e01e859d0b3e 0xde634784cd1199)))) (q (q (q (w 0xc54036839108f1 0x200414a8327024a 0x13fc3f58825019e 0x20041bc88690576) (w 0x21b402c8cb30fd6 0x213c489884f008a 0x2e4a02cc04510da 0x21b402c88430d26)) (q (w 0x30ea022c84f008a 0x213c01e859d0b3e 0x1e82022c0450b02 0x105421c851b02c6) (w 0x4ac3904059808a 0x5743d080290126 0x1dc40b186a70556 0xfe468885cd18e2))) (q (q (w 0x19ec485819f126e 0x3ec07f80fd070a 0xc245b48b0105e2 0x20740f381e30616) (w 0xf0c1df85110a1e 0x11443684e108c2 0xf465f8872864f 0x1a6c65a43798526)) (q (w 0xc9c400837910d2 0xde6022886d09c2 0x21640028beb1105 0x9b4019818702fe) (w 0x95c40e8593104a 0x1ab438682c28703 0x11e60d38c4a8877 0x5fc2b8c861000a))))))) (q (q (q (q (q (q (w 0x209413683810066 0xe0612b881d0b26 0x15e22bfc2f705ea 0x10e404f898d1982) (w 0x78c2cf858f0be2 0x213e01e859d077e 0xdfc45b8b4d1069 0x1abc42c81850b22)) (q (w 0x69c6698b131896 0x1a940b0437f903a 0x21842e6884f07f2 0xefc288850f06fe) (w 0x313c27084610786 0x1c143bd8703008a 0x21a415f86ad0e1a 0xf4158832f0d36))) (q (q (w 0x15fc193880105d2 0xbdc2c983790fd6 0x15e2193c86d05ea 0x21841b1837f8b1e) (w 0x24fc2b1819d126e 0x114436859f064e 0x2182193c3790fd6 0x1844316827f167a)) (q (w 0x1a34172854a86f3 0xde2287c7eb064e 0x2a1a1bcc3270c02 0xf42ce859f00b2) (w 0xa2461c89ac8a97 0x79c3e781dd033a 0x162c2a841e78b42 0x1abc381818310b2)))) (q (q (q (w 0x72407f817d005a 0x79c6258467038a 0x20742d0859d0b26 0x79e17782eb064e) (w 0x312c0e2802d18f1 0x21840d38cd30332 0x30ac41a862b03ce 0x20742c981630622)) (q (w 0x12245f841e7808a 0xfc4235857f80fe 0x90c25487a10e7a 0x146428d8c71106a) (w 0x79c576831b190a 0x114075881d0b26 0xb40fa8c2c83cf 0x144c0cc81c50cc2))) (q (q (w 0x11440e85930622 0x21840d382ef05d6 0x1982352c4d90722 0x1cf4258851d079a) (w 0x334c62586a5190a 0x136c1c88861034e 0x164c0f384d909be 0xa420f3c045103a)) (q (w 0x152c43081a70afe 0x20742c98c2b106a 0xc5412187a101d6 0x1aba2bfc04503ce) (w 0x3640da81bb0072 0xa2c51c80fd123a 0x221c1e883d90d96 0x198457988d70bf6))))) (q (q (q (q (w 0x136c2898a850cba 0x21a440e859309be 0xc5411c823d0a1e 0x79c2bf8045062e) (w 0xe63f5850f10d2 0x5543d0807f0169 0x12a446b814d082e 0x136428c8c71094a)) (q (w 0xde465d868b082a 0xba4177830d061e 0x20742c9859f0b46 0x1140758327007a) (w 0x36615e82b50562 0x33420f3c4a50299 0x66462581c5005a 0xc4c2a58861034e))) (q (q (w 0x364022881d02c6 0x235c1f8846487b3 0x146463882390952 0x164c1ec83190a36) (w 0xaf415a8045103a 0x54c05a43d981b2 0x135c0a6807f0872 0xf41e183bb0c56)) (q (w 0x2ada1ddc0450a22 0xf0e01e859d0b3e 0x69c14589690389 0x1a2c1dd83c310c2) (w 0x58c18987a106f2 0x3ac193859f0b46 0x136406c82b1008a 0x17c21bcc86907b2)))) (q (q (q (w 0x147420a8a2d19b2 0xc6411c88d70962 0xf6426f84db06f2 0xe415a82bd01b2) (w 0x20742ce85930b3e 0x21a402287eb007a 0x12c420c40398a1e 0xe601c880081b3)) (q (w 0xa4c01e830318e9 0xe63f583270072 0xc5417582ef0701 0xb7c19743798072) (w 0xeee07f86a88703 0x1bfa1eccc4b08ce 0x6d41ec893f05d6 0xde40c2817f0472))) (q (q (w 0x95c40e859304da 0xe542f943798072 0x1a346558ca90bde 0xaec2b98869106a) (w 0x200414a83790562 0x99c01e859d0b3e 0xde619380450072 0x28fc2f782b119b5)) (q (w 0xf42ce859f0d2a 0xe56193803904ae 0xbac17783910ae1 0x24fa1ecc81d0b26) (w 0xf6420cc315036a 0x95c136818502fe 0x143e300866487b3 0xaec434868d0d02)))))) (q (q (q (q (q (w 0xde426c83d90562 0x167c2d183951002 0xe601c83270b3a 0xc9e10a821d0ad1) (w 0x2f02090c0f10241 0x42464843798a16 0x58c07587a1072b 0x210c5118045062e)) (q (w 0x9b21ecc8010072 0xc542a5c93f036a 0xf643f5857184ae 0x200401c88431446) (w 0x8bc00986d287b3 0x14c05d80330aff 0x2094445893f04da 0xf463a466584ae))) (q (q (w 0x262439046a58526 0x47403b807d013e 0xefc0f184831922 0xba401c88430da7) (w 0x1fac4128109019e 0x210c1ec82e90d4a 0xa4c08f46a58072 0xe442180eb0906)) (q (w 0x210c08483d90f9f 0x207433243d98072 0xf643f586a50072 0x6740d38a0487b3) (w 0x2802332c5a10b3e 0x14640f78239095e 0x1a9602285930632 0x1140b18c910f41)))) (q (q (q (w 0x1a942528ce4903b 0x19945df881d0a32 0x1fac0758a23008a 0x4241ec80391086) (w 0x28f2352c0391086 0x213e2ce85a30c0e 0x5cc4308a230ac5 0x213e41a80cf109e)) (q (w 0x14c44c18a951121 0x5cc42c8861030e 0x129c33586070c42 0x207428c8c71094a) (w 0xe4421859d0b46 0xaec43482b90562 0x1141ec8573106a 0xe4421884f0d4a))) (q (q (w 0x15cc15d88690562 0x210c08486a507b2 0x1f3c2b9c8010072 0x168e01c88430212) (w 0x1c3443682f70d59 0x164c43482c30d22 0x10541cd46a58616 0x12bc48e8515068a)) (q (w 0x37439083730d4a 0xcbc01c88430906 0xf41748329022a 0x15cc02283d90562) (w 0x210c332893f177e 0x9c4074817f0072 0x168c3f58257019e 0xba4369411587b2))))) (q (q (q (q (w 0xe44218665127e 0x4562d187eb022a 0x3c45548197164d 0x7763f581dd019e) (w 0xf660c385311615 0x19940ee8bd310b2 0x10f42c9817310c2 0x210c08a883508fa)) (q (w 0x4242d187eb0072 0x218208ac0391086 0xd8c1b885fd0ad6 0x120c332846f0516) (w 0x45426c80391086 0x27c074891a83bb 0x78c2418a450e42 0x136401c8843077e))) (q (q (w 0x5740b0812b022a 0xefe0b18bdc83c7 0x45608a84d903c5 0x45608a82e903b9) (w 0x4520eec6210aa1 0xe601c88430212 0xc6402c84d90721 0xf0c3d081630486)) (q (w 0x167c2c388610be2 0xe42c0803d0b3a 0x34c3544059808a 0x21b42578ce6822b) (w 0x105434d869510d2 0x16742cf85f10bde 0x11401c8581007a 0xf602c88011086)))) (q (q (w 0x16842cf85871485 0xf601e80390b02 0x330c43085891961 0xe42c0803d106a) (w 0x14402b81c88073 0x116234803d86d6 0x119402cc0551925 0x11a20f1c00708ce)) (q (w 0x1ccc06a803d0176 0x1c1d9873f0d9a 0xac0c481ca8723 0x15ce3ab84e88787) (w 0x27aa2c9c0370395 0x2d44226459d8d1e 0xd34247844c8b3f 0x2d0c72d0766)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328792265445863473156),(3,67),(5,1153045214430691535),(6,125908847091925),(7,140752589652181),(8,1013431976714764493),(9,1805979735667294212),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,657604719426961424),(28,235),(29,990910677895004293),(30,12027745566500202274864),(34,98531291680774605307772950),(44,2619734924631008780292),(49,9371945897976021762183),(61,1026917481862799460),(94,85233771711774290562687034),(96,155037179535383),(99,9445872510600803426485),(101,1153061708313141438),(108,563003284902903825),(115,9002970478057333629075),(124,117112082702469),(138,119989023840511190087385094),(144,7969952807728293412997),(147,69827377856604),(181,114905475432480),(182,56631627399206),(183,15503909011),(184,77380624464302782478155950),(185,127008023134358),(197,454899300049502253),(198,10773348927599370608644),(203,98967590576260),(204,57181517250568),(205,125356406513796),(216,11678310534),(217,1148541612991119536),(232,17181712604),(234,16980386012),(235,1806001728584532012),(238,9335115478367811158180),(241,423386197218467844),(242,9003038032051945537717),(243,103364428988509),(255,5192923329947815094563755007525026),(259,70730351792705522560581780),(267,3355828239),(274,557135889458781340596358414471),(279,1252047979570151442),(281,1076482369484349590),(288,17614096561584327188230061121174118446),(294,8633945523490613641361),(297,68726725238869),(315,846777897163456660),(320,9445872482560035274900),(341,9371945894126522908814),(357,1053948428361777314),(361,1139539361270186146),(368,1053946228801650850),(381,1053948428495978658),(382,9408893426020367302818),(398,9076901588234025877654),(403,468430992672546863),(405,9408893426019897614498),(410,80273342496835),(413,216060880781411),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(422,1459221259950268420),(432,9335178509518388756565),(436,1468220762757849094),(437,1468229558850871302),(442,7969889745238882320518),(444,1148555359436857534),(445,1035945575865442438),(447,130857387475110),(448,1153060605781328048),(450,69825297104934),(453,91817744515134),(456,144297005607451747491374945730800283459588),(458,14429618321),(468,1044953874564677768),(471,788209658913456264),(473,15053020595190753755202),(475,923326993851793540),(477,14647106643978392584196),(478,932334193106534532),(479,53330676531217),(480,986377388634980484),(481,468429889805131781),(482,119860593524899),(492,3911178174619298734118),(497,1153060606586691772),(498,10625761487302972407824),(506,468430992672694351),(517,1144045712428294318),(524,292768064666509349),(541,37480611406061045989883948),(555,990910679573102740),(559,9261364524272049627284),(567,999917878962077846),(570,1053968221987332231),(572,6912925715),(586,1153060609606852801),(591,5213203264276220065956782671282351),(592,118761685901447),(602,262472305979671137239970709570),(647,9445872513900546457788),(665,213861857525859),(669,4612176966318350024741),(673,1153060609606852828),(677,279256165802983473),(678,140754602811582),(681,1062977070777794724),(684,21103644531929143014340069997037010948),(689,6912720949),(691,9076798003793396162710),(695,60480052543526),(696,35738289143861),(697,14757962765303624187982),(700,1071984270166769830),(702,7382818917),(703,25994340371182922812669956),(713,468412297618980869),(718,9408979023552627589310),(719,247615816287215993838238744580),(720,8275485591804860788177345702281220),(725,1639370194458083372),(726,1639378441399271468),(737,1135037413527748780),(741,1648386740300070990),(742,1648378493358686254),(743,1648386740299874350),(753,1144045712428351662),(779,77380587498732848476881044),(797,69826371084375),(799,14905536733288342437946),(806,69823350849574),(809,1153060607592603709),(820,1153060608667254972),(822,9002880406064584867988),(831,14497022085),(835,1153061708313116862),(836,15302172813),(849,1751936540138848260),(851,1769950938648330244),(852,1787965337157812228),(853,122058542899350),(854,1751958533056086060),(855,1823994134176776196),(856,1842008532686258180),(857,7748447747163028619411),(860,3252489),(861,2072801),(867,3252501),(869,3318037),(870,3350805),(872,3252503),(874,3350807),(875,3186971),(876,3219739),(879,3318043),(880,3350811),(885,3318049),(886,3350817),(887,14315123789751604518916),(888,3219749),(889,3252517),(890,3285285),(892,3350821),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(901,3285297),(905,3350845),(906,9445872513900344942653),(911,3350847),(914,3219781),(915,3252549),(916,3285317),(917,3318085),(919,3187015),(921,3252551),(922,3285319),(923,3318087),(925,307041169819187842248950251586),(926,14942340130748496445506),(927,14610298737421724516418),(928,218259904036963),(929,224307217989731),(930,140204712976574),(931,1099008066820260036),(932,3318097),(940,3318111),(941,80273342496875),(943,8302025743849005637831),(944,222108194734179),(945,15053110685878018850874),(946,14499708363666732302394),(947,1765467134257324038),(954,1026900988382969956),(955,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(964,810728206269186100),(965,9408979015306088816830),(966,633901773306308479369983991970),(969,140752589668572),(970,631425893227742222419813114018),(979,16980222145),(981,1153052362061512813),(983,1148544913472413846),(985,486445941139087380),(986,9999654948),(988,1013428677709955220),(990,118760209293445),(992,9261364524271848161428),(994,990910679572062229),(996,99515802632276),(997,15369674899),(1000,15503990919),(1002,1148541614803321039),(1006,567041827846159105529970335794),(1017,486445941139210293),(1028,468429891147628597),(1030,990910129817288885),(1032,2150098844208105591415719610859524),(1033,1108005919353659542),(1034,73752887540551840397688969),(1035,292768064666394661),(1036,15369773189),(1037,60480052568102),(1039,9445804950009323200717),(1040,9408893443614701092999),(1042,4026966036),(1044,9445881513402213130416),(1080,56631359103055),(1081,69827377741886),(1082,95118830026900),(1083,9445746397716005191887),(1085,134153372082354),(1086,1148536666665402575),(1087,468430990793293846),(1088,131401304367238),(1090,1153061708313116883),(1091,8254898198),(1092,1013432525396541492),(1093,4161183766),(1094,1153061709319676109),(1095,9408839395470833500310),(1097,69827377725500),(1098,103366240919692),(1099,116558367064148),(1100,1067452076055625780),(1101,119309091897396),(1102,140204712829121),(1103,9003002018649834406069),(1104,9408695258289840373902),(1105,311992929939422362203222278210),(1106,9408979022453115945148),(1107,1148557007965921461),(1108,1148541614803321025),(1109,77380661348783180349800610),(1110,14563410004),(1111,14563410006),(1112,9335151507164830122180),(1113,1040450275608510614),(1114,69827377872990),(1115,3557064724),(1116,9335065933273747882177),(1117,119309897302080),(1118,139652540383328),(1119,69827377872958),(1120,9445881522748867313852),(1121,990910679573217461),(1122,120959232549018),(1123,69827176415297),(1124,9113790554088039424148),(1125,3173137230899041058820),(1126,1153061707440685272),(1127,990910679573176468),(1128,1153060608197230779),(1129,1148536666665304214),(1130,1153060608197492924),(1131,262470492037476332793191841836),(1132,9408915966558156980386),(1133,968383332164452484),(1134,9445881513402212679855),(1135,9335178524913699397813),(1136,9445872513898734166197),(1138,1148541612990840974),(1139,140204712960181),(1140,140754468692149),(1141,563000534983155732),(1142,9999908916),(1143,1044953874564694152),(1144,1053947328648847525),(1145,118759605059719),(1146,972883084709118100),(1147,1153060607593390268),(1148,140754468577468),(1149,118761551667347),(1150,8117432183074916892736),(1151,945853788350218387),(1152,9003002016999425859732),(1153,468430992873914404),(1154,125908511531215),(1155,1139536614907412668),(1156,1013428677844189334),(1157,69825498669118),(1158,139104194699489),(1159,140202833805520),(1160,1126021967399051411),(1162,10134519894),(1163,1153060605781278896),(1164,118761551667348),(1165,118757323341969),(1166,68725986992196),(1167,9371954918370892693659),(1168,76775054650753708889129102),(1169,6577168443),(1170,1044961022799683748),(1171,74357940935341590908985522),(1172,13540387581146570522690),(1173,274854729019115366590001463342),(1174,9445881522749001547998),(1175,56631627259940),(1176,9335106447525834768546),(1177,4026966052),(1178,262473514794756239832709087236),(1179,69825498636358),(1180,436899746759057425),(1181,16980336855),(1182,76473561146694288360972484),(1183,4161183782),(1184,139102718173394),(1185,73753182904656193364131925),(1186,468429890140897318),(1187,69823350874150),(1188,1153052362061512877),(1189,633901471222454571343560704204),(1190,11879637126),(1191,1148555905367113890),(1192,77380661348778230601416866),(1193,114905475416096),(1194,563000535318700052),(1195,140204712960220),(1196,563017029805252677),(1197,81919790981188),(1198,262474420603587145679784525828),(1199,495453140528119846),(1200,4612172464368527114300),(1201,8633945525140149616802),(1202,140202498285778),(1203,55529364168754),(1205,9335097462319832539309),(1206,69825297104947),(1207,1148553160883396798),(1208,122602056810528),(1210,9445881522749001547966),(1211,12818104342),(1212,314473646127153998484904353836),(1213,3557081110),(1214,120958896734355),(1215,68725651243059),(1216,936843839980814476),(1217,59380540940324),(1218,16980304085),(1219,120960977436820),(1221,9076843046387409870919),(1223,9076870068535266394319),(1224,35738154696721),(1225,5839020054),(1226,68726255427661),(1227,1153061707440578750),(1228,1044953874766004357),(1229,486445941139071012),(1230,9003002017000365129797),(1231,1153052362061488304),(1232,12818636853),(1233,8412706192896019570836),(1234,70730609925541309285965986),(1235,1148539964663128218),(1236,936845491261546632),(1237,990895283725566097),(1238,631419243840446821342454792354),(1239,1040455223679320279),(1240,5172593872878760172899240877768852),(1241,869298644079460476),(1242,9445881521099733999809),(1243,495453140528439334),(1244,4612172464368527310884),(1245,9002983986656991133829),(1246,1148544912331382946),(1247,1153045214430691533),(1248,1153060607929024717),(1249,9445786914167585177762),(1250,1153045214162190541),(1251,9076870067985174544455),(1252,10133946421),(1253,1126004373065261234),(1254,120958897053844),(1256,1153060609606852796),(1257,972894631594852533),(1258,1022418282630906004),(1259,8781690634858913120422),(1260,118211795779765),(1261,9408911461862038323366),(1262,9408852906269715513494),(1263,127008962699430),(1264,8412697195593711370340),(1265,8449437547608159715461),(1266,8302034751047789617172),(1267,77380587534779238151815349),(1268,9408893446911222489250),(1269,9445881522749001416894),(1270,9335106449725394895010),(1271,609136625549358389139277070407),(1272,9076870068535266418886),(1273,609136323133309965396133789758),(1274,73752444949314401467441285),(1275,77380661402821425928437922),(1276,9261364533069014925476),(1277,77380587570812985120686244),(1278,633902378211967181993612247202),(1279,633901773896631307477961785506),(1280,37480611392548597437677612),(1281,60480119693410),(1283,9261373529272213880982),(1284,5704917069),(1285,1148555356550946997),(1286,968371786755506323),(1287,14429888659),(1288,4160929811),(1289,549499084701474866),(1290,70729281737446155435212962),(1291,698235057715145910666859528210),(1292,53332421550148),(1293,572010485097603104),(1294,140204712845502),(1295,1153061709319692478),(1296,9445881522747390746814),(1298,999903580948406407),(1299,140204712845505),(1300,120960709206197),(1301,125356205187204),(1303,57181517660230),(1304,57181517684806),(1305,77380587633871627382005948),(1306,981897982156210240),(1307,8523227183),(1308,5838880775),(1309,1144034165945630846),(1311,140200686092464),(1312,792728651904958600),(1314,122060287959175),(1315,16912310332),(1316,14314961665113761153068),(1317,38085074315869460290191404),(1318,8389484636),(1319,8188084283),(1320,972895730905170070),(1321,68725651243067),(1322,9408965508355497582782),(1323,69827176046639),(1324,959367887847833764),(1325,69825296998447),(1326,9408979022453853921468),(1327,8523702334),(1328,118756382793749),(1329,37480722203628425615786033),(1330,32038895664264827462058000),(1331,486445941138825221),(1332,127008492937429),(1333,1639378441399271473),(1334,3099395315889445421062),(1335,1148557009711120606),(1336,1148557009711063262),(1337,58830852235300),(1338,1148557008100319422),(1339,572014334193483841),(1340,3288719382),(1341,27491079413798),(1342,67077122334770),(1343,68725181653069),(1344,68725651152941),(1345,55531511914573),(1346,68725651284027),(1348,77078356106898279945904290),(1349,1004420927289540672),(1350,468430992672219143),(1351,3837386693621697527844),(1352,1148556459484610662),(1353,15436906601),(1354,3837386691975785865248),(1355,1135029716073300092),(1356,12818202662),(1357,11732696752056584101934),(1358,9445881511203122577584),(1359,486445941273698372),(1360,468429892825489444),(1361,76473782561670214143615044),(1362,37480722140567033904218156),(1363,8523702366),(1364,6778429460),(1365,69825297104955),(1366,69825297129531),(1367,8117382613242311696448),(1368,141295700901952),(1369,3837377684776262672452),(1370,1153061707843354814),(1372,7969605981075069919317),(1373,140203236540631),(1374,572025876515348512),(1375,118759605035144),(1376,468395253376811013),(1377,1026940575633997924),(1378,123314344747336099095494722),(1379,127008023158934),(1380,17114521813),(1381,1148557007965880501),(1382,140203236507863),(1383,468430992873914421),(1384,743153319124181060),(1385,1153060608197533877),(1386,58830852235332),(1387,69826370846779),(1388,9445881522749001441487),(1389,9445881522748866920621),(1390,8634058124478226407589),(1391,113811265822860),(1392,8412683654554367066212),(1393,70730204196258027511496836),(1394,9408947485158948700322),(1395,269902968788186869195566759980),(1396,1837529677708247086),(1399,68725651497020),(1400,1148553160413692070),(1401,1819512527936503857),(1402,571992890025566240),(1403,140204712886453),(1404,140204712566957),(1405,981902380337037398),(1406,1153060608130326709),(1407,9408947493957323702462),(1408,69825297129494),(1409,1819515279198765102),(1410,6913040463),(1411,1153061707843215536),(1412,3837377684773309620260),(1414,113809185407112),(1415,58281029312565),(1416,4686036002406786629717),(1417,6913040437),(1418,1837535725022380082),(1419,77380661402821424921804962),(1420,122408425186410819356295234),(1421,1004420928631717972),(1422,131400163115070),(1423,118757189099655),(1424,1004420928095387712),(1425,6913040454),(1426,1053948428160475298),(1428,1098981675520925859),(1429,9261373532570748764310),(1430,1098984424299995299),(1431,118211795656837),(1432,68726725247067),(1433,562985690770808864),(1434,1040453574210543766),(1435,9076843046387410583686),(1436,1044953874766020741),(1437,57181517250596),(1439,10133946406),(1440,8191327264457340993574),(1442,990904630581035153),(1443,114360954527884),(1444,1153061709118619823),(1445,9002857884217016221843),(1447,3837386693622905561120),(1448,30225949706249592599789572),(1449,4021840609817492029444),(1450,32946918347691286984171581),(1451,56629211316271),(1452,807170154911494033511581073447),(1453,1148538315999994054),(1454,8412683654553561759844),(1455,1148553160413692102),(1456,563017030878896181),(1457,1787996129121304626),(1458,140752589619407),(1459,8191282194922742087814),(1460,572014334193623105),(1461,9335065917328211591316),(1462,122604070322238),(1463,9335178535360133865692),(1464,14965989446),(1465,140754602959063),(1466,9445795942808658780335),(1467,1044961020786016365),(1468,9445777926760882086064),(1469,9408979023553499766974),(1470,950348591616041092),(1471,9408979023553500029150),(1472,495453140528439343),(1473,118759605043335),(1474,1148541614937571473),(1475,936845491127328904),(1476,1468234508263809030),(1477,9003056068993060610221),(1478,9445804952206936891567),(1479,9003074085041173471396),(1480,101165137272965),(1482,1153051262550024368),(1483,563000535318634528),(1484,140752589668568),(1486,52232909922324),(1487,6912622614),(1488,15101255873),(1489,98967120617604),(1490,71637415128356456358346950),(1491,972894630118359221),(1492,8188084277),(1493,981901280825409620),(1494,1153061707239112879),(1495,9445881505702812704918),(1496,118209647952019),(1497,9408893419422357930129),(1498,1153045214564942039),(1499,120960776315013),(1500,9445872513900345000129),(1501,1148545463832297679),(1502,954862636805177428),(1503,4094124070),(1504,1148555359436914878),(1505,17614360195767043513140630773060124676),(1506,1153061709118496990),(1507,1013430876934635727),(1508,117108055900296),(1510,117110337618068),(1511,9408911461862038323398),(1512,1153060608667254977),(1513,1031443076219551892),(1514,118757323341833),(1515,9408979025751919263937),(1516,140204713099439),(1517,9002984002601856114836),(1519,69827377741889),(1520,69823350931504),(1521,9076798002144061571207),(1522,2150158273491163044391430826115076),(1523,9335151507164830122148),(1524,122058542530695),(1526,572025878663061569),(1527,1153061706366836926),(1529,1071984270166909094),(1530,69823350849558),(1531,69823350874134),(1532,562985691106394148),(1533,468430989384081446),(1534,118759605313686),(1535,112711754195080),(1536,1153060608197492917),(1537,1148557009039884481),(1538,1153051262549876912),(1539,2597141),(1540,140204712845487),(1541,9999712309),(1542,9335151498367663227076),(1543,15101239489),(1544,1062977070777794597),(1545,8560329700476370673800),(1546,311992929976338370547801489474),(1547,1148545463832068262),(1548,314468809833471633322033012780),(1549,73753182904656193364852908),(1550,15089819494550180372486),(1551,1053966022494265479),(1552,69826370846742),(1553,5192923331761572821935160869372066),(1554,170161456337575601869779096912309474443270),(1555,563017029805056045),(1556,101165137297553),(1558,262463237744553761983627837444),(1559,563000534983090213),(1560,563000534513369133),(1561,1468229559052197894),(1562,69825498636310),(1563,76771438557433324471173196),(1566,1010196854899825853960200683586),(1567,140203236565207),(1568,8560329705974398500998),(1569,262474119257666047147430658054),(1570,125908511531156),(1571,20771337617170997999964174930765987844),(1572,631423777755100336306609701014),(1573,5838782483),(1574,77077654945958850085691554),(1575,572025879535558743),(1576,68725986992148),(1577,959366236499771539),(1578,68727664713805),(1579,110016861820443817507520556),(1580,2435204416456364179460),(1581,10773348927599706152964),(1582,972895729361526931),(1583,77078245480481981489201327),(1584,123155436830816),(1585,3210030734989714432004),(1587,9408852905719624155286),(1588,140752589668557),(1589,563017029805154349),(1590,1837524728295251974),(1591,2576128491667288936085707345477676),(1592,53332622811168),(1593,1652857348336697348),(1595,1071984268623061157),(1596,2435051291319650533380),(1597,572017631654699070),(1598,572017632325853246),(1599,1008926177124515936),(1600,1153060608801571021),(1601,262470492037476332790507159556),(1602,1819512527936520224),(1603,495453140527923222),(1604,60480119693334),(1605,55528894382100),(1606,130306893258900),(1608,118207567528081),(1609,2435204417556077133828),(1610,119687567288493311217205314),(1611,1648378493358686257),(1612,120960574849172),(1613,14765695109),(1614,1022421581635739802),(1615,3800484194979173351462),(1616,68723436593172),(1617,572025878663061566),(1618,572011035121672242),(1619,9445881521099197178046),(1622,6308945939),(1623,30830486412040401280090116),(1627,9076870067985376362662),(1628,9408979019154983493822),(1630,468429893160902701),(1634,1044953325010206865),(1635,122058542735495),(1636,25994783133581884581265412),(1637,69825901150273),(1638,3173137246292539392004),(1639,122060287959238),(1641,6912925703),(1642,122604069830694),(1643,122060220711062),(1646,1652879341253935148),(1647,69827377856572),(1648,69826371108929),(1649,90713736257556),(1651,572010485164728400),(1652,9003074083391570214949),(1653,32989308690468),(1654,4161232934),(1655,572024229798355023),(1656,1643872141999194156),(1657,4095645615354380845064),(1658,468429890946179080),(1659,468429893161099269),(1660,56631627538439),(1661,123314529255307582965866562),(1662,8188084243),(1663,262463237744553761985037221892),(1665,68726725271643),(1666,21104009714348698342952134173939826754),(1667,1013431976714739920),(1669,14905541226988472623148),(1670,123707407384724),(1671,119989724911368731862810647),(1673,66498447197157975984832644),(1674,139104060448961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e0e4804f08d1 0x11320d4c1a906ce 0x30f2332c3471566 0x22d2352c72d069a) (w 0x139c23286d387f2 0x1e861d584b68e43 0x139c3e7cc9715ad 0x1f3c37f47eb9a16)) (q (w 0x17e433b47738ee6 0x1dec1d98c970cca 0x17f433287008f9f 0x18f42e682a10ee2) (w 0x1b84382812915ae 0x12ac57746e18f9e 0x1b863708c148f9f 0x14641f884a70e7d))) (q (q (w 0x200628d846518e2 0x196a40eca090a39 0x165c64148358b52 0x210e0d3857d1896) (w 0x2202427c007195d 0x1a1c0978437183e 0x1a5c472815d0a52 0xcb221bc03909fe)) (q (w 0x214416b886f0d2e 0x21861fb86fc90b3 0x279a434c057038d 0x1e4a436c2d90d3a) (w 0xc0c3c54879899a 0x1d363a684b68f17 0x220e2c6819d0af5 0x224633586330ce9)))) (q (q (q (w 0x214c471c69915a5 0x18e462b491390ba 0x12ac37e88d70ed2 0x25ce31c865a92d3) (w 0x2d424c4c60b0af5 0x25a43a64337866e 0x694657474d8dfa 0x25a61788b690522)) (q (w 0x16824c6c2f10ced 0x264c4b449cf874e 0x71a4b4c46907ee 0x1bdc0d3819918b6) (w 0x7224c9c6af195e 0x1a1a502c1c718b6 0x1a4452e832f0bce 0x217442d83030c4a))) (q (q (w 0x87417c4a0985ae 0x28b61e78b509447 0xa4251ec02f16a1 0x13a41788c210aca) (w 0xfdc3538caf0eaa 0xb040e682f89487 0x1a9c35787170e22 0x2a1e0f7843a94bb)) (q (w 0x27da559c0250f11 0xeca55bcae505b6 0x1394273863518aa 0x6c0108ab295a7) (w 0x273e1d589ce95d7 0x19e433d849119f5 0x1df2576c6af1a16 0x54403b86891696))))) (q (q (q (q (w 0x1894172803b023a 0xee40188bb01d6 0x1a261b587371605 0x12ac463803b0fb1) (w 0x129423380fb0922 0xaf441a4aef8a6e 0x60c58481c4906b 0x18f414482f70e06)) (q (w 0xfe433a8c7b0bf2 0x3f435786b10766 0xd242328055000e 0x2c26003873a9607) (w 0x2c0a585c1830389 0xdaa581c467079e 0x1ac439980c314fa 0x18d41fc83b30e7e))) (q (q (w 0x2c0a53ec055116a 0x2bbe228844f15de 0x7140c182c50629 0x17fc142825d15e6) (w 0x32bc3888531034e 0x1c01d80fd0d5e 0x119402a84a501f6 0x6c55942c58a6e)) (q (w 0x2c29689c1183e 0x1fb43f7848b0d1e 0x124425582c50fc6 0x129423383ab091a) (w 0x25d2005c0390692 0xb1631685df060e 0x163c4bac4350731 0x201434788cc9567)))) (q (q (q (w 0x2acc43248cd9176 0x2c9e1a28b03917a 0x2c9c59ec69303a1 0x3f435883b306ca) (w 0xd8c1e784a5000e 0xd24233846500aa 0x2d0e3498526964f 0x210a593c00b164d)) (q (w 0x20525a5c05506ca 0x10b41ce83990232 0x186c30c896518fe 0x163c2e885750c0a) (w 0x310c42583ef0c5a 0x1f8c42980eb1696 0x1c577800b164e 0x113c1e78345094a))) (q (q (w 0x119c232805506c6 0x2e22883490a6e 0x37c08cc0770efd 0x122c3de811f0246) (w 0x279a40ac29310da 0x205442882d90d36 0x14dc23380fb0526 0x1f8c0ea87ec902b)) (q (w 0xc0c21b4815902a 0x3ac16b89a2886f 0x122c454486d8526 0x29f443687e30fde) (w 0x1c00588150956 0xf3c252846508ce 0x11441a48537089e 0x30c4218cae8017)))))) (q (q (q (q (q (w 0xeb41d885990bfe 0x1c1a4800b0b36 0x1542278451079e 0x17fa005c46708ca) (w 0x124431d836b0ac2 0x1cbc3a784b70756 0xd3406187230e4e 0x1541e7800716a2)) (q (w 0x3f45a843ad88ca 0xeb61d684668e4f 0x1d3e2d785910bed 0x310a4d1c0070e4d) (w 0x24d4017803719e6 0x279e25588b507f2 0x1ff42c68b1d0af1 0xd8c3fd8289034e))) (q (q (w 0x19ea53ec19d08ca 0x1cdc1788b691712 0x71c53e8aad15e6 0xeb401780370396) (w 0x279c233846500aa 0x119402a83cf000e 0xf3c4d143ad88ce 0x233440149a380aa)) (q (w 0x279e3208542919b 0x1fbc3f28aef8d1e 0x1d8258ec7e30fda 0x12441b585ff0e6e) (w 0x2cf458143ab8756 0x2c9e2c68c169607 0x21245a5c8531096 0x71c0ce81a71606)))) (q (q (q (w 0x119c4d1802f006e 0x11941b18345094a 0xad43a643ad875a 0x25ca3a6c4ab11ae) (w 0xdc0e34973856a 0x268e51e81a716a2 0x2c22783ad08a1 0x310c1fc8c7a875b)) (q (w 0x71c14482870756 0x268c51e8b51006e 0x11941e7805501fa 0x1cac1a643ab88ce) (w 0x1a7419946f78dee 0x6cc437472b85b2 0x214a0d9c2930e56 0x6ce0d98851114e))) (q (q (w 0x1fbc24584ff1171 0x8dc0d987e30fda 0x28f45a880370396 0x129400383ab01fa) (w 0x119c2328055079e 0xdc679836a8367 0xfe439f89350e66 0x119c2328055116a)) (q (w 0x1cae45e8bfc8757 0x1a5c1998c4d0661 0x2c0e01c82930e56 0x21b43148b2d1696) (w 0x2d2e23283630526 0x2d2c3f184370fdd 0x71c11b819d1697 0x268c5a880370396))))) (q (q (q (q (w 0x3ec00383ab01fa 0x119402a83cf094a 0x6ce0d984ab08ce 0xeb40d980fd1479) (w 0x113c22883cf000e 0x2c233846500aa 0x5f414381c68367 0x196c07582b104fe)) (q (w 0x21ac34989e710ce 0x113c2528467154e 0x17fc12a86290b2a 0x23c21d5c59b0b32) (w 0x9e613c832d0c8a 0x17fc0618a3d0755 0x166442687e910ae 0x1c00581b30b36))) (q (q (w 0x1542278451079e 0x2bb2005c46708ca 0x68c46b41b38d62 0x60c0e343ab86ca) (w 0xbdc17a82890e06 0x1abc56283f918f6 0x119402a80fd0d62 0x2c2c37f43ad88ce)) (q (w 0x28c17b82f50512 0xfc41fc851b18f6 0x31e435886a9158a 0x15400383ad01fa) (w 0x28e1a4846708ca 0xa2c2fc81b50a89 0xc44189825d0542 0xa742ff43ad95e6)))) (q (q (q (w 0xa1c29e8703062a 0x7240e5819f0512 0xeb667a85ad075a 0x23f4400816318f2) (w 0x1abc3b786db0182 0x1c07e86b10d52 0x119402a83cf094a 0xd2425784a708ce)) (q (w 0x1c41d640a38146 0x200435b80c102c6 0x1a9c357876f0db6 0x1f6407e86b10d52) (w 0xf3c00383490146 0x129c233846500aa 0xa2463d40a3895e 0x310c01b83f9038e))) (q (q (w 0x3f44d18a3d16a2 0xbc2c943ad80aa 0x129c1e783ac8b27 0x1b6e003846708ca) (w 0x1fec40188e71009 0x16341ce48f18fb2 0x1e94432807f0872 0x2c9c4314aed90ba)) (q (w 0x2bb457b8b0b90b6 0x72c0e38243033a 0x268c51e8b51006e 0xd14252800701fa) (w 0x12bc02a8363079e 0x163444c854e964f 0x188443887e70a6a 0x268a5a6c7ed0fca))))))) (q (q (q (q (q (q (w 0x2d3449a8c430006 0x28c36d88f1164e 0x1541e78345000e 0x12bc253846708ca) (w 0x1b6e1fc8c428147 0x1bfc0c1823f0389 0x59417a82f70512 0xfc41fc851b18f6)) (q (w 0x1ac43548ac50dce 0x119402a800701fa 0xcba478c30b08ce 0x18041818b7b0bce) (w 0x1a4460182df0cce 0x21b43f687ef0c82 0x129429b834911e2 0xeb2478c0a3095e))) (q (q (w 0xcca1d6c465000e 0xdc0e582371562 0xa4c07e8a3d16a2 0x1541e7800705ae) (w 0xc2c257846708ca 0x2d363208bd6964f 0x2c9c3f687ef0fca 0x119c05188f1075a)) (q (w 0x12bc25383cf094a 0x29cc51e81c68147 0x30c13f828702fa 0x189407582e504aa) (w 0x16643f488670bfe 0x2c25780a30b36 0x114423283cf00aa 0x2e0038467089e)))) (q (q (q (w 0x2b42051c3f91121 0xeb633486170b4a 0x119c07d84a50075 0x71a01dc64f0a6e) (w 0x119c015803314fa 0x119402a80071926 0xee005803b08ce 0xa2430bc02b1581)) (q (w 0xac01981ca91e3 0x8f466e8c96947b 0xfe410c81e3147a 0x2da4178867b070a) (w 0x29f65568aa708ca 0x200c43988f103c5 0x29f4233800b0076 0x22ec293403b8016))) (q (q (w 0x201427f86930ff2 0xeb2478c4a50ff2 0x214c48982e50d32 0x22f448d43ad95ee) (w 0x16642ff49138f4a 0x163c60b4ac18b36 0x244c59e884b15a3 0x71c121819d034e)) (q (w 0x78c0158033147a 0x119c07d84a5019e 0x23c4489c46506c6 0x26b201dc00b0076) (w 0x32343fd812d0a6a 0x1ff42d28a67029a 0x189417281a70cd6 0x1eb440288030c82))))) (q (q (q (q (w 0x6742328363019e 0x1a741498916935b 0xca40ba89a4964f 0xa4c16b827710da) (w 0x33c0f18a3d046e 0x99c01d800b094a 0x8ec37f403b8072 0x63c03b8786934b)) (q (w 0x2ca45938a150236 0xa4c13d826304ee 0x2dee01c862505b2 0x1134232803500b1) (w 0x2c02cc00708ce 0xee01d82671713 0x2e4e0bf82b904e5 0x9cc0e5830d12d9))) (q (q (w 0x6cc017803704e2 0x6ce2288b93079e 0x1bfc57982b917c1 0x1f625cdc6a90d5e) (w 0x29f601d800b14fa 0x3f445b818716a1 0xf3c233846500aa 0x1c5e5c44f08a2)) (q (w 0x1fec158890697af 0xd240d982730ff2 0x12945eb8003030a 0x154003844f08a2) (w 0x6ce553846708ca 0x2f5e06788bb023d 0x2ab44a3819f1735 0xec003829517ae)))) (q (q (q (w 0x119c232805501f6 0x29f406880d3154e 0x6ce53e81b31737 0x27045b284b915d5) (w 0x1a7432788150916 0xe6240ac0390fc6 0x29f624584350b22 0xe9455c806d1325)) (q (w 0x1cb440a834d0916 0x1c22580350d62 0x119c05d846500aa 0xec0d9800b0fc6) (w 0x264e0038c92902b 0xbec095801f0f11 0xb7c1978c8d029a 0xa451e82371a2a))) (q (q (w 0x205422684a503c6 0x2c3f180cf0d3a 0x205601c81b30076 0x9cc2d6c1f90b59) (w 0x2f2a55cc1870f66 0x1c575c8b7030a 0x2f5e0548c789797 0x7bc0fb8bdd8396)) (q (w 0x18f433e41f7800e 0xfec0fb82c305ea 0x1c3c6198caf07f2 0x9b233ec0070d52) (w 0x1bfc048817f03ee 0x32bc2b182f705ea 0x1cb41a683a50792 0x34c35486c3183a)))))) (q (q (q (q (q (w 0x95c560800701a2 0x2fc617a8aaa97d7 0x300e12b817f0ab1 0x7bc0e281a70cf9) (w 0x300c136867d8586 0x95c0b48ac117e2 0x1aa439c86e70e1e 0x2f2c06980d1183a)) (q (w 0x119c2328055000e 0x20540d9830b0c9e 0x158430b8cae8367 0xfe414482850bfe) (w 0x2ec31a8873116a 0xec003800b0fda 0x6cc233846500aa 0x165c45a88668077))) (q (q (w 0xec5cd8aea902b 0xbdc37f4b9b800e 0x1aa615c873057e 0x5a433e4c398126) (w 0x9b46158b9b0616 0x1b9c3878bf11806 0x34c60e86a90e72 0x205412b80fd15d6)) (q (w 0x119402a81b30076 0x325a01dc00708ce 0x19ec1fc873d0ef2 0x286414481a7095a) (w 0xcc51e81c7089a 0x2c0f1802b006a 0x2a9c2328467000e 0xa6433c403b8076)))) (q (q (q (w 0x7bc0e241b38c7a 0x19f617882890586 0x158c33d83f9195d 0x300c1368c2b0cfa) (w 0x34c354870f17e2 0xec12b80fd15d6 0x119402a8aa7000e 0x14d45e7403b88ce)) (q (w 0x155a33ec58b0ba2 0xd3240ac6210b5e 0xf3c25b87510e52 0x1d4639e87608e53) (w 0x24d439183650a65 0x1ca432a85ff069a 0x106c0544533879e 0x2122054c1c900e2))) (q (q (w 0x12ac39f4aeb83aa 0x8fc4d24b9b8966 0x26962668848847f 0x30ae2d785910aa5) (w 0x8fc1078c79038d 0x30ee00386a90dfe 0x1e8261ec2b719d5 0x29412247a1874a)) (q (w 0x72262bc41b189b 0x30ec0e24bd797ae 0x1e824aec00712ba 0x2b3c4048caf0cae) (w 0x1d4c069844b0fe6 0x1c5eb4acf983a 0x31960df8c4c97af 0x71463ac19f0dfd))))) (q (q (q (q (w 0x113c5168450991b 0x323e0d38bc2945b 0x167e1d287a10b3d 0x1246248829d0ec5) (w 0x200c26688cd0ff1 0x67c0e248cd8ff2 0x34c0c288b69953 0x32ac5548a2c9957)) (q (w 0xacc5798c8c9963 0x32ce12b826d0572 0x167e35887530b3d 0x2f5a054c0810151) (w 0x2a605483d70796 0x1afc358874b042e 0x1c35386b70d52 0x85c04880a8842f))) (q (q (w 0x1b0c35f86b10e96 0x69c35386b70d52 0x315a054c007195e 0xf2c62642178102) (w 0x6fc048821707ae 0x1ac43a580a917f6 0x69c38486c30d7e 0x1aa43738169195e)) (q (w 0x86c04840a9800e 0x2f5c5fd8c64837f 0x11345a883c907a6 0x5fc64781690152) (w 0x1c2437382571582 0x32bc2b181bf034e 0x1c35486c30b3e 0x7bc5df8c3a8153)))) (q (q (q (w 0x2a40e2826d037f 0x1c2cf8caf034e 0x2f72054c2571582 0x6ec626421b800e) (w 0x74c5df83d38436 0x7dc04082c307af 0x30cc0b4834707f6 0x9b4659844d195e)) (q (w 0x2a40c38acf125e 0x1ce435782571582 0x1c2437386bf0d62 0x2a600386a90e1e) (w 0xc5414f82ef0dfd 0x59c3b082430bfe 0xaec0bf8c85191e 0x95c56080071966))) (q (q (w 0x31d45eb46b78dce 0xfec2ff80810c72 0x32bc6198761074a 0x1ac439c86af1582) (w 0x1b0e00386a90d7e 0x311c22683d10cc1 0x1bfa5eec6a91736 0x18e449f8c478422)) (q (w 0x1d8436185ff036a 0x5fc1358bdd06ca 0x1abc35482571582 0x25743614bdd800e) (w 0x9b415b82bf1876 0x2b0435b816917ba 0x1aa437386af04ae 0x30ec10d46c3800e)))))))) (q (q (q (q (q (q (q (w 0x20415b816907f6 0x32cc6188caf1866 0x2b3c497899504da 0x32c405486c3030e) (w 0x1abc39c86bf0dce 0x2b0465586b10d52 0x3fc07e800704ae 0x215427f88aa8153)) (q (w 0x1b0e01c885d0f86 0x1bfa4dac62d1369 0x9741428287043e 0xa2c14f85fe959f) (w 0x1f8c5bd885097bb 0x2abc3f44b7b8ff2 0x26d634b89b4955f 0x2a626c5fb0cb1))) (q (q (w 0x119c23280a903c6 0x244c5a588f098af 0x8dc0ce81a7094a 0xcc51e81c7089a) (w 0x2c62b802b006a 0x119c07d84650152 0x255c43340a98076 0x1fea478c86b10ae)) (q (w 0x219a489c80313ce 0x21ac3ff8857169a 0x2d2e2258bca93cf 0x72413582890629) (w 0x20040b18c791966 0x2ec06986af0d52 0x119c2328055000e 0x2d3412b8ac0969b)))) (q (q (q (w 0xacc188854a969b 0x1aa4579880104b2 0x1c05d80d30d5e 0x2d34478846500aa) (w 0x2d2c22884a508ce 0x6dc05383e484b3 0x73c136893f0102 0x17fc3b18491053e)) (q (w 0xfc41fd876104ae 0x1b9c35f86af10e2 0x119402a80bb0d52 0xa7c2a540a7800e) (w 0x95c2ff87630922 0x2b1443880a70ec2 0x3074357825913ce 0x2d2c22880bb01a6))) (q (q (w 0x1c25284a7095a 0x29e233846500aa 0x994260850d13c1 0x4b4157814d02ba) (w 0x190416f832f164a 0xe442e87c30ff6 0x2d441e48514836f 0x113c22680bb01a6)) (q (w 0x119402a8007014e 0x29e01d80a908ce 0x30741f883c90d49 0x1134526851501a6) (w 0x15405384af089e 0x2a4003846708ca 0x1f944ab87ec814f 0x26241b042598fde))))) (q (q (q (q (w 0x2bb4172858d0a6a 0xf9657b885d10ca 0x69c1f28b0b10dd 0x90c0ce836304b2) (w 0xcc0e581c708ca 0x33c01d81e30056 0x2c05484af094a 0xa4c19943e5814e)) (q (w 0x2ac412c89ad05ae 0xcc0e58237038e 0x29c00581e30056 0x2a425784a507ca) (w 0x244c40243e58076 0x966558825911c2 0x29e1f280a71711 0x96c358876f1571))) (q (q (w 0x9c425684af0692 0x61c003844f08a2 0x1abc3548cb287cb 0x1c233846500aa) (w 0x1fcc2d6880887f7 0x30743b784ad0896 0x119c02a83e5000e 0x2d240d8449188ca)) (q (w 0x18b42c78c1700ee 0xa543fe86410236 0x152e55888051006 0x52404f8015011d) (w 0x1f1c0f4812d02b2 0x28fc3d3824f0492 0x16b601c8ad10606 0x1a960e28bbf047d)))) (q (q (q (w 0x1e9c51d84c1130d 0x2b4443145ad8b5a 0x1a940ce85ad10de 0x145c0b280a10a96) (w 0x32bc61982b107de 0xec12b892f04da 0x33c1b180fb04ce 0x1aa43738c1d0e72)) (q (w 0x34c06883fb000e 0x1194233805507ca 0x2a4248818714e6 0xadc3e7403b814e) (w 0xfc4619895d0766 0x26544dc85150b52 0x34439c803b095e 0x1541f280d3183a))) (q (q (w 0x61c2338a7308ca 0xee05380a9000e 0xa8416383130a35 0x1b5c38982890182) (w 0x2a941f887690ede 0x7c41078a6314d6 0x299c0e385fd0bf2 0xac01983c319ee)) (q (w 0x1c25384ad03c6 0xec00580a70152 0x9da107c46508ce 0x30cc28a42c78526) (w 0x11341a481e287cb 0xec00580a7041e 0x29c2578058814f 0x2e01d800b0152)))))) (q (q (q (q (q (w 0x23541588ce313f5 0xa8c46c403b8b5e 0x80430689f7125a 0x1644615854f02ea) (w 0x19044e885af0c42 0x2e6202cc68d0072 0x13340e840a78916 0x78e02888688153)) (q (w 0x11a4029804f038d 0x90c0b341e383c6 0x342c107c315062e 0x1fe21fdc17f04d6) (w 0x2e8a248c6990d36 0x1a7442945178086 0x1a4434787f88a97 0x16b42a588048b5b))) (q (q (w 0x16b624588b88a97 0x1ca4352c4df1269 0x113c2288b9d079e 0x1c4e12b8ac11956) (w 0x167e3ae859f09d1 0x1d0c2ff83fb0926 0x2b04659817f191e 0x1b8c35486af183a)) (q (w 0x28e438980d10d46 0xfee655800704ae 0x1ca614781a7195d 0x200612b8ac1139d) (w 0x1d0c2ff829f0ec5 0xa7e12b893f0ada 0x34460e88010b3d 0xbd431e82a090d3)))) (q (q (q (w 0x95c0bf826b0ab2 0x158c339856c8ab3 0x2440fb4673834e 0x17fc14e82c3039a) (w 0x9b4161c6730e86 0x4a41d983c90ab2 0x21a45f584e509ce 0x307412b8ac102d2)) (q (w 0x1b74351870d0dc6 0x34435386c10026 0x30742cf4673800e 0x19c458a459f81a2) (w 0x19c6147828d034e 0x9b433884630585 0x167c0b481290ab2 0x123c25b87a10796))) (q (q (w 0x2b041fd8673089a 0x1c343718c1d0ea6 0x1b0400986dd0d46 0x2c38980d10d4e) (w 0x1c12b8a391956 0xa7c14488168253 0x323c1b585cb08d2 0x1abc659817f04d6)) (q (w 0x136c270877b0e72 0x1aa45608c1d09be 0x28e4655871301a2 0x118c394429f84ae) (w 0xf2e61587fa8587 0x125442e8303036d 0x329a0dbc0fb0796 0x218c18183cb8ba2))))) (q (q (q (q (w 0x2ac40db886f1006 0x1d8c14e826d02fa 0x95c3a185ff0c66 0x15b410e85ce836f) (w 0x11a40db81a70ac6 0x11341a2829f0586 0x136c64a8ac5078e 0x1dec09484df09c2)) (q (w 0x33c0688c1d0d52 0x32ac00580070e26 0x4a612b8a391582 0x20410d81bb042d) (w 0x1c1c35e841b03ee 0x212a0dbc0070d46 0x18043168667099a 0x6da0ddc6410d0a))) (q (q (w 0x1b040c3819f0122 0x1b8c0b483470d4e 0x2512048c0070d46 0x2420dbc187037e) (w 0x95c56081b70e96 0x7dc04083d28123 0x67c04883f307fe 0x2b041a38169036e)) (q (w 0x1af460e818704ae 0x34435187070dc6 0x123c25b4091800e 0x24422641b79542) (w 0x30743a98187036e 0x2b145414091800e 0x32cc04884df192a 0x34460e86af0d52)))) (q (q (q (w 0x4a40c388b704da 0x95c6558ac11472 0x16aa048c00b000e 0x30c4094c66107a2) (w 0x17fa0dbc76f0576 0x174465b41bf8926 0x1daa10bc62d0a6a 0x17fc10dc5ab0e82)) (q (w 0x17fc10d865a853b 0x14cc39384688437 0x2e7413784af0966 0x2b04655844f08a2) (w 0x15b214fc2571472 0x8445eb42c3834e 0x204002819f127e 0x1a8c35e825702fe))) (q (q (w 0x195413643d3800e 0x1d0c2ff863907a6 0xff435b81690586 0x2e6c1fb83f307fe) (w 0x307456084af0966 0x1a8c37186a90d5e 0x95c51c829f01a2 0x20021e9ccab000e)) (q (w 0x28e414f8c1d1956 0x32a438143fb84ae 0x59413582b7047e 0xf4428e8c310cc2) (w 0x1c1d984e90792 0xd3220dc75d04ae 0x6dc1fd841b074a 0x2b4c37183d3089a))))))) (q (q (q (q (q (q (w 0x1a8c35786a90e5a 0x1c14f80d1183a 0x2b0465580910016 0x24fa0dbc2571472) (w 0x1c0c0cf89450422 0x34415b82bf0d5e 0x6dc0c388b704da 0x95c6558ac11472)) (q (w 0x214a048c0070122 0x1f8a0dbc68d0d32 0x1bdc502429f8d32 0xfdc234804f00a6) (w 0x449a83d38002 0x106e003893487f7 0x184c2a74495806a 0x12946828b1c896f))) (q (q (w 0x11441e78b9d0fd2 0x16b43ec4533889e 0x14ce00385328ab3 0x24c431685df16fd) (w 0x8242a186c28adb 0x189432086670cc6 0x167c2a188488b3f 0x153a2cfc6410d1a)) (q (w 0x14d42d785cb8b16 0x18942cf885d10ca 0x167e1fb83fd0586 0x305442b8aef1099) (w 0x28422cfc59f186e 0x1fac579467381fa 0xdc01781cb047a 0x1cf41d987790d62)))) (q (q (q (w 0x19cc52f84e707f6 0xd142cf82f116d2 0x1eb42b687fc8b3f 0xe431288a7114a) (w 0x15b42d688048adb 0x214c45387f88adb 0xfdc1fe82c30ada 0x13640038aaf182a)) (q (w 0x97c65286728adb 0x198c2d787fa8d6f 0x11a235ec62511c2 0xbc0e3836b050e) (w 0x1adc2ff86b1006e 0x71a360c4e70ec2 0x312c3588037005e 0x1af624886bc8d87))) (q (q (w 0x1b0c0d386c10c66 0x1cf438083b30e62 0x1bde273800707f6 0x237c593829304f1) (w 0x1ffc12a869d05b2 0x15b437b8ac1109a 0x2e7429986250b3e 0x113c22883cf094a)) (q (w 0x21ba13cc039000e 0x3414299c851167a 0x12941e7827910ce 0x1c2278451173a) (w 0x1fbc10b87e684f3 0x85c42f456d8fca 0x32ba2cfc85710d6 0xa0440246f7806a))))) (q (q (q (q (w 0xcb2140c54b0fae 0x1c0601c82931362 0x694383c0511409 0x69438384688e1b) (w 0x1c1e37886a701fe 0x1c4e3f184cd1639 0x155403e85bd032d 0x122c2c681250a9e)) (q (w 0x1c4c5b487e70a6a 0xa5413c80cf068a 0x2c3f286210616 0x15e22dec0910fc6) (w 0x30840ce85c50b16 0xbc41b184630522 0x11a407d8d0c8e27 0x2c745b487e70e26))) (q (q (w 0xa542de844d094a 0x9e406787e30fca 0x16f6185800b0122 0x1cbc389c1a706d5) (w 0x1be4391870d0d86 0xe9c1d885a1069a 0x1be601a80070b43 0x17142fe8a990d0d)) (q (w 0x1c9e0d382c30ad6 0x1be4394cc6308d1 0xd4048800b000e 0x312c38984688df3) (w 0x1c1c39a800901fa 0x1be427487550eae 0xd4048800b000e 0x11a405d8b508df3)))) (q (q (q (w 0x1c4e1d283f707a6 0x9e400380350df2 0xeb237cc00b0122 0x9e422684a5019e) (w 0x16f400580910df2 0xbc43398968875b 0x1c01a8c630b7b 0x28f411e86fa8df3)) (q (w 0x165c2e68c590ee2 0x308412e81a5033e 0xbc4003828d0522 0x1ba40b383168e5f) (w 0x17fc31e81d71402 0xa1c56087730e82 0x71c11c823d0486 0x318c0158033147a))) (q (q (w 0xbc43398b690e5e 0x18f613c800709ce 0x1c1c3aa85a109d1 0x1ba44418c4a8dd3) (w 0x21bc42d862d0a6a 0x1684521474b86c6 0x218c0d383671896 0x15523a5c4630e96)) (q (w 0x2bcc0e2817d0b16 0x14d42ff825d050e 0x18a443388630e86 0xd323a9c7ed10b6) (w 0x1d5439684e9074e 0x2ec07f87070d62 0xeb4003874b08d2 0x24413c80350c7a)))))) (q (q (q (q (q (w 0x18cc340474b8016 0x18b434985d10ea6 0x2ec43186b10d5e 0xff41e984690586) (w 0xd43a583a507ee 0x9e426c8007068a 0x18f41d6886f10a2 0x2cf21e9c00b0122)) (q (w 0x21bc1e9844d094a 0x24431e83ad10a2 0x1c37443ad8016 0x18b417287e687a7) (w 0x1fba0ddc9eb0376 0xba40dd42818502 0xd426c83d30ce6 0x6ee06782810a96))) (q (q (w 0x312c00985a10ae5 0x1c0dd81a706ce 0xd40038729006a 0x6ee01a80070e26) (w 0x18841e9c5350b95 0x15ce3f287e71132 0x7a217ec03905f9 0xe417d41e98072)) (q (w 0xb4e01c82d285f7 0x258a170c03905c1 0xe416545cb8072 0x18f601c87948597) (w 0x270a374c0391295 0xe445547138072 0x1d4e01c89ec8e97 0x27f23b1c0391261)))) (q (q (q (w 0xe400d476b8072 0x1dce01c878c8037 0x9320ffc03903fd 0xe4010424d8072) (w 0x9601c80248043 0x2a223c6c0391041 0xe44ff47958072 0x1fae01c8b248f43)) (q (w 0x27a2195c0390655 0xe457148018072 0x11d601c8474902f 0x308a410c03912a1) (w 0xe45d948698072 0x220e01c8c1e90e3 0x2852103c039040d 0xe456e48998072))) (q (q (w 0x21345b587fe8073 0x7b453248a58f9a 0x9743798a79047e 0x28e40f1870d007a) (w 0xd438387310dee 0x229e39b836a847f 0x22ae00486b70ec2 0x1c2b988a5047e)) (q (w 0x118c2738345019e 0x96245cc2790376 0x6ec320844d094a 0x9e406783ad0502) (w 0x6ee00580910c9e 0x129412cc5590fc5 0x2dec4838aea8503 0x318c1728a3d046e))))) (q (q (q (q (w 0x1c23480fb0502 0x9e406783ad09b2 0x1134252800b0122 0xa0c61042818c9e) (w 0x1de431985cd0bfe 0x1cc439b86bd0676 0x28f41b581c714f2 0x1566000802b0066)) (q (w 0x1bcc53c81ed0dfd 0x78c386803d04ba 0x1c1c65787311472 0x6ec27380070ab2) (w 0xa04231844d094a 0x9e406783ad114a 0x22ac00580910c9e 0x2c14081bb09ce))) (q (q (w 0x136422684a504b2 0x2c32783ad0122 0xd445c87288377 0x24413c80070376) (w 0x6ee005864f075a 0x334c12cc61718b1 0x6ec140c1a71896 0x1c048800b04f2)) (q (w 0x9745ee41bb8c9e 0x24401a8c5888c7 0x8fc2344559800e 0x1c048855901fe) (w 0x8fe00581bb09be 0x21ac3ff82930c79 0x138411f87cd10ae 0x1f9a11fc00b0376)))) (q (q (q (w 0x15663ec87ef0f16 0x1c7c31eca9b0bfd 0xdac39887390676 0x312c3398469033e) (w 0x8fc00480fd017e 0x137c26c80910ab2 0x8fe00581bb09c2 0x1c6258cd318b1)) (q (w 0x8fc01a81a70122 0x28245588c00847f 0x35235ec64f11fa 0x1562386cc4b0c2e) (w 0x1c3435ec1a70d7a 0x12b455786fd0d8a 0x24411f844d094a 0x137c32784d9000e))) (q (q (w 0x2c0dd84db09c2 0x2b1435e86c2847f 0x12942568aaf07f6 0x24411f844f08a2) (w 0x137c32784d9000e 0x2c0dd84db09c2 0x1af60038c58847f 0xc4401e478b806a)) (q (w 0x11a414883c90a3a 0x1e2c07f81a507f6 0x1c04887070e62 0x8fc00584db09be) (w 0x1c1e01a844b0376 0x1d9c19d87650bfd 0x2fc339846905d6 0x193c383800901fa))))))))) (q (q (q (q (q (q (q (q (w 0x6ec26d84e109be 0x29c2383c23f0016 0x1d96435885f0c5a 0x18fc18c82830bfd) (w 0x1c3431fc92315e6 0x1cf43668761190a 0x113428984ad158a 0x137c00380910e0e)) (q (w 0x138411f876509b6 0x2c26c864f0376 0x321431f86c28e0f 0x2b1439e83fb0ec2) (w 0x113c2288513095a 0x1c04887650e0e 0x138426f864f09b2 0x6ec11f800b09b6))) (q (q (w 0x9660038258847f 0x113c22884ad1345 0x69c6258cd304b2 0x1c04881bb047e) (w 0x15540ba832a8377 0x14d431483450b1a 0x2fc31e8672847f 0xd436186b1033e)) (q (w 0x1d041fd82598e3e 0x138426f83b3192a 0xa4c11f463d89b6 0x216c401886310de) (w 0x31b4234423f8fda 0x17e451c8c6304b2 0x24411f8c550bf6 0x138426f81bb000e)))) (q (q (q (w 0x219a11fc0350016 0x8fc31e463f949a 0x18fc00380910016 0x63211fc1bb0896) (w 0x2b9231ec6c90dea 0x18a431682d7165a 0x200c431886f0526 0x8fc48e87ed10b6)) (q (w 0x2c26c809109c2 0x13c502423f8376 0x316c01e846900a6 0xdac234470783c6) (w 0x1f5c10b87c68ec3 0x310a3b3c1770f86 0x168423448ab87ee 0x24400580ff07f6))) (q (q (w 0xa6432e45a1800e 0x17fc3a1871f05f2 0x306245ccc150926 0x1394449812703f2) (w 0x312c339819f1172 0xfdc2d08c59017e 0x2440058c6308d2 0xd4225823f000e)) (q (w 0x26ca2d0c44b149a 0xc0c343832d0bbe 0x1d0435b48b98d2e 0xfec1d9873f0d62) (w 0x22e443784e509ce 0x200c43188510526 0x2442d088670fda 0x6ec00584d9000e))))) (q (q (q (q (w 0x9622d0c035047e 0x1bc419d87350e0e 0x13a43aa87570eba 0x40c3bf433b806a) (w 0x1c1e5c1811f0de3 0x2144149848b0f7a 0xcec09387ed1006 0x16841d283a707a2)) (q (w 0x6ec00380910016 0xcee225823f019e 0x21242d0c2171095 0x21bc14988b88eab) (w 0x1fb4401886310a2 0x13640038c150966 0x325c33b475d891e 0x17fc62c8283147a))) (q (q (w 0x1d040d287790d6e 0x2e6c366870d0e7a 0x24456986350966 0x1ade005848f000e) (w 0x2c226848f1611 0x23c12688988ef3 0x9dc09680430406 0xb5c59688c502a2)) (q (w 0xf1c3f682930c52 0x1adc42d88030ef2 0x6ec048800b0eba 0x1134252823f019e) (w 0xe242bd42038676 0x18b42c68525023a 0x20143fe88bb0a6a 0x1d521c4c7fb0ff2)))) (q (q (q (w 0x1d9c149872b1606 0x8dc0ce83890ada 0x2446318a3d0c2e 0x8fc06784d9000e) (w 0xcec273844d094a 0x80c1fb846901f6 0x18e452742038016 0xcee314887a847f)) (q (w 0x2b0442b87ff04aa 0x80e04882030fd2 0x78c0d486f518b5 0x24406a8c590d92) (w 0x8dc0e241a9800e 0x11e40d4438982fa 0x1c04882808353 0xb5c38942038406))) (q (q (w 0x10ac4f242818d3e 0x81c0978a351176 0xfbc1fb846901f6 0x1eb426c8007182a) (w 0x12940058b9d0ffe 0x1f6407587f90966 0x80c22784af0122 0x1b0223cc1bb1006)) (q (w 0x1b063618733034e 0x18d45698b9b0e7a 0x12cc1fd847909ce 0x200c2278451173a) (w 0x1c048800b0ffe 0xca223cc2030376 0xb5c18181cb046e 0x1b451688bd006e)))))) (q (q (q (q (q (w 0xa4c228811b023e 0x11a407d80fd01d6 0x2441fd8c1507ee 0x2c5ce8451000e) (w 0x11e42278c510966 0x1a5c41046f58406 0x136437a884d10d6 0x18a45968c510016)) (q (w 0xa4c22784a510da 0x1e2237ac20308f2 0x1a5c3c9472b8036 0x129437a87e30fde) (w 0x13640488c51089e 0x1bd623c82030016 0xc0c16b8ab10659 0x1bd43f6886f0526))) (q (q (w 0x1bd623c81bb0122 0x2e6c39e83fb0d81 0x1394003809115a6 0x12cc31a800b09ce) (w 0x95419d87e88d83 0x11443608ac110ae 0x11e41018091089e 0x1bd427082790dea)) (q (w 0x80e048800b0406 0x19cc14881a50f15 0xcee26d86a484f3 0xf4428e830f0cc1) (w 0x318c13c833b0792 0x12bc48e863f006a 0x6ec00380910016 0x18f406a42798406)))) (q (q (q (w 0x305219dc00903c6 0x13a223cc46907ee 0x1bfc3ab8741037e 0x2fc625819f03ae) (w 0x11a41fb833b18b2 0x30520dfc00718c6 0xaf43e7866107a2 0x6a45428279037e)) (q (w 0xd4631846907ee 0x80c0038091089a 0x318c23c41bf8016 0x123c13c80070122) (w 0xcee0df84b30016 0xad432a8b630dfd 0x59c3758af289d3 0x13a410d83170c72))) (q (q (w 0x11a410dc2870512 0x90c0d3874d07ee 0x28f430b8239047a 0x2c0df84b30676) (w 0x6fe13c8203000e 0x6546348b851a25 0xac413f86930322 0x291c12a8629094a)) (q (w 0x215c426886b149a 0x2440df87e91582 0x33c0dd800b09b2 0x165c35b41bf84f2) (w 0x1be45b48677089a 0x6fc273863505e2 0x6fe10180910016 0x9e638b87250699))))) (q (q (q (q (w 0x28b2143c2ef0e05 0x11a407e809107f6 0x11443608c1507ee 0x113c2598c51173a) (w 0xcee0058007037e 0x8e411e82430435 0xdc01781cb038e 0xff423482c30676)) (q (w 0x11443608c1507ee 0x113c2598c51173a 0x1c00581bf0406 0xc1c33b886a8437) (w 0x1d6c04c8be905d2 0x9fc0c8819503d2 0x3ac0a6812d0256 0x291c12a86290562))) (q (q (w 0x165c3f48ac110ae 0x129410d87cd0b36 0x136404881bf089e 0x19f204cc1bb0016) (w 0x6a4234886306c6 0x113c226803518c6 0x21bc42d80070122 0x2c10183ad09c2)) (q (w 0x218a0d4c0990376 0x6fe0ce81a7042e 0xcee437821b90b6 0x1c3422883fb0d85) (w 0x12b456286cd0676 0x137c27084db0352 0x80c04c8867075a 0x1c048800b0376)))) (q (q (q (w 0x6a665e82c08133 0x310c1d58a8f11ad 0x78c649846907ee 0x198431c85410b52) (w 0x24400587cf0cba 0x11341a48995000e 0x1c60a41bb8132 0x17fc05f8c588407)) (q (w 0x340c2a0853903c6 0x11e219dc0070926 0x194450943ab8176 0xfee3568a48875b) (w 0xb5c13b817d14e5 0xefc03844e981d6 0x68c4db81c9043a 0x3541c887050012))) (q (q (w 0x1ae43638af3057a 0x1cf454283490376 0x24746288c950766 0x2c26f84db095e) (w 0x2644ca80070122 0xeae00383aa8723 0x2bcc1fb81a10b45 0x1b1436586fd0d5a)) (q (w 0x68600380d518b2 0xeac31a8a13024d 0xaf419d81a1017e 0x113454281bb0692) (w 0x2654048800b089e 0x197a05fc3910132 0x96417c85390532 0x31b424984e50e3e))))))) (q (q (q (q (q (q (w 0x19cc0cf81a71886 0x265400380091896 0xfdc04c844d089e 0x311c0e441bb8016) (w 0x14412e82910306 0x1b1c51c81a503c6 0x11a40dd80d518b2 0x113c226834918c6)) (q (w 0x6ee04c80070122 0x22aa12ccc191829 0x3f46258469034e 0x2644ca80070012) (w 0x2b3a19dc00b091e 0x16a41d6823f1876 0xe4600386a90a72 0x7dc160808107ad))) (q (q (w 0x1c3c38486bf0cb6 0x15142fc80070d52 0xff423481690722 0x2e6c1fb83f307fe) (w 0x1c0f186a90dce 0x24425789950016 0x2641a481bb0676 0xa2c2fd865a83ef)) (q (w 0x67c0b48bd70422 0x2040d483f307fe 0x1b9c3878b9b0dfe 0x2c00386a90d7e) (w 0xcec04884af132a 0x15040c183490376 0x2640fb853d047e 0xa441fb82588103)))) (q (q (q (w 0x20407f81a508d2 0x265400381f70306 0x6ec24784af0132 0x96437040818016) (w 0x2644ca80070016 0x2960b480a48353 0x5a63818a650dd6 0x1c2c37180a50489)) (q (w 0xa8406086dd0dae 0xffc234828902d2 0x67c0d483f707e6 0xac01883c30c2e) (w 0x195c2fe853118b2 0x151c0f186510b52 0x12bc00380910a92 0x6ec19d800b091e))) (q (q (w 0xc604c808108a2 0x35423488610d89 0x1144018803318c6 0x6ec247833b0102) (w 0x265400380910016 0x30ec64640318132 0x14e42d4823f0103 0x202052c0070d52)) (q (w 0x13a2040c0070d52 0xc43f487ff0526 0x2fc018c0990122 0x15040f180a4817f) (w 0xad415e8080814b 0x78c2a285f90cb6 0x67c177821e8103 0x1bfc57983ff07fa))))) (q (q (q (q (w 0x30635486af1736 0x30407f85bd08f1 0x2040c1853d047e 0x26540038349014a) (w 0x123c25780310132 0x20605f833b0016 0x1b9436c8a170df5 0x11a4144831702ce)) (q (w 0x8e412181a907ee 0x14c462c83c30c2e 0x2442a381e30bfa 0x123c2578031000e) (w 0x204228833b0016 0x195c04c85a90ca2 0x9740d040a5817e 0x16a405280330a76))) (q (q (w 0x123c01889950122 0x114405f833b0016 0x682052c0990102 0x258453382b5057a) (w 0xcec0408451014a 0x24400580bf091e 0xc60188099132a 0x213421a848b13c9)) (q (w 0x2b54526844b095e 0x26400584d90062 0x3f442187608063 0x84438140818012) (w 0x9741488183007a 0x6940f18cf908d2 0x20435480ff1472 0x136c64a873d0e66)))) (q (q (q (w 0x152c42c408189be 0x29616b8293065a 0x29405fc5590fd9 0xfdc62184e5119a) (w 0x19cc23481a705d2 0x1c00480fd1896 0x288c64f40a589b2 0x14c42be81a708c6)) (q (w 0x21bc45c88628183 0x2ca43b9416990a2 0x5a42a582d90c4a 0x30446680bf0526) (w 0x1c640b4c53709b2 0x1bec38b81688343 0x60c1fb803d0422 0x33e4234825d0522))) (q (q (w 0x3fc51c81a503c6 0x2940d087330d52 0xd1c00383490102 0x2440188099089a) (w 0xbdc637403d8016 0x78c12e82910306 0x1aa407f8a39034a 0xf427284e70e7e)) (q (w 0xd241a38081014a 0x1c048800b089a 0x1fb201ec0310132 0x23f2052c7e30b5a) (w 0x1c7c06080bf10da 0x24426f84e1158a 0xc429b84d9000e 0x264005803d094a)))))) (q (q (q (q (q (w 0x199467b8842817f 0x1c2988b0519f2 0x14dc43640c18132 0x29404c803d094a) (w 0x129401884d90122 0x29600580bf007a 0xf40b4c4a503a9 0x2943fc80311006)) (q (w 0xd1c040403d817e 0x1c005844d0692 0xd2404040a58132 0x12b404c80070016) (w 0x29ac53340bf814a 0x2fc22880810786 0x294256873d0eda 0x1c00584df09b6))) (q (q (w 0x80c040c0310132 0xfdc04c844d068e 0x943bf40a58016 0x107c441801b017f) (w 0x294246890f0856 0xc4428848b10de 0x11341a487290102 0x2640038091089e)) (q (w 0x68425285328343 0x1d2a0d0c0810062 0x304425868d15f2 0x1efc0d0800b09b2) (w 0x20442980910fc6 0x33e46258c588183 0x29ba0d4c007034e 0x6a4425862d0bba)))) (q (q (q (w 0x1f8c57b84d518fe 0x24442980c1091a 0x684040800b09b2 0x2642268349089e) (w 0x10ac20f8a3a8183 0x6a645e84cd0a4a 0x12340d4868f10f1 0x2446318469014a)) (q (w 0x20400584d9000e 0x11341a4844f0342 0x1e12052c0c10132 0x30600d80250042) (w 0x1f8c42984a515ed 0x1294048808103aa 0x16f2052c1a1014a 0x1c1a4834717ca))) (q (q (w 0x2c27384e50132 0xf405282f10ce6 0x318c0198aa08343 0x1134228872f0e76) (w 0xbc45b486730342 0x20405284e509ce 0x1c048800b007a 0x1d9201ec0310132)) (q (w 0x26400584d90afa 0xc401e88670b2e 0x33c4c688a48103 0x5a42cb859b089e) (w 0x219c04084e1109a 0x244018803d0fd2 0x95c51c400b8016 0x1caa01ecc1d0063))))) (q (q (q (q (w 0x2eb2040c0250042 0x2663b18091860e 0x2322052c30703d1 0x16a433041698c02) (w 0x12e041804a8343 0x9b20d4c2bb0cc1 0x1c143a141bb8bf6 0x6c01080be83ef)) (q (w 0x80e0dd865c817f 0xc1c5d7421f8a82 0x18b41838c5e848b 0x1a3404c8aca84b3) (w 0x2be04a80ae8133 0x214150c12d03d1 0xcee1698151029a 0x1d8a1a3c6091395))) (q (q (w 0x143451a4349844e 0x4ac10343918a0a 0xeae0958788840f 0x81e0118103040d) (w 0xeb633b8c970629 0xf0e34c84250a51 0xf5e34f86991005 0xcba1ffca570629)) (q (w 0x7e41fd44798fd6 0x15da249c21d091b 0x253c50544e98baa 0x13f41e1452983d2) (w 0x14ce28286868787 0x1dd229ec22302c1 0x40c3c445498206 0x15662d48c6e8a97)))) (q (q (q (w 0x168e25d84cb0049 0x16b633f8abf0f11 0x154a2decb170ed5 0x20231ec5b106a2) (w 0xffa32ac4b90992 0x41c37843ff85e6 0x19962e285788cbf 0x1a96300860d0aa9)) (q (w 0x1ade08381030f01 0x235a1f2c3e508c9 0x292a35cc4b30956 0x1b0614786bf842a) (w 0x1aaa361ccf10b55 0x4bc0a546d7860a 0xd9c1b28c828db3 0xd9e1b1866486cb))) (q (q (w 0x199617582ef1859 0x10ea143c2eb050d 0x53a36ec29903e6 0x41c3be46e18256) (w 0x184406646e78206 0x1bc616986668dd7 0x300a37ac2fb0659 0x61c2a246f9830a)) (q (w 0x93419745458a62 0x9cc32987b28dfb 0x1c262e985788ca7 0x2304385c5b705f9) (w 0x174c2fa470d8e8a 0xcbc4e587ea8e3f 0x1cce03b811a8e5f 0x17ba39dc2210af1)))))))) (q (q (q (q (q (w 0x20042e887450e16 0xd640ca85548e17 0xf9460e87388e9b 0x18142ba4755889e) (w 0xcbc33385e70c02 0x31ec33a82e90c66 0x129c3348c4307f2 0x1543aa84a5095a)) (q (w 0x138449b846706c6 0x7fc2c489a48bcf 0x16dc5ca41ff8492 0xcbc2c4884905f6) (w 0x2d9456147578b02 0x4ec24581d10992 0x182415785891092 0xc7c3f581ff0c8a))) (q (q (w 0x301401c41ff8eae 0x153c32187eb06a2 0x274446880398aa2 0x7fc31085350b5e) (w 0x2d941e241ff8b02 0x122c0e884c90972 0x1c2f381ff0f7e 0x21220ffc00b0b02)) (q (w 0xb7c0ff45e78b12 0x1bd612786f483ff 0x1f0c3abc62117cd 0x16040ba817b0b12) (w 0x7fc37a89168ebb 0x7fe16f800b0eba 0x274446886130071 0xb7c01cc5af0c42)))) (q (q (q (w 0x7fc3e385811526 0x162442e41ff8016 0x1d7401c870b0deb 0x16bc42e47618b02) (w 0x1d4c2ea85890bde 0x16043ae87eb0e16 0x177c65c470b859a 0x1c2e38587608bbf)) (q (w 0xb343a987eb11b9 0x160454985af13a2 0x1c2c43286410f8e 0x1f920ffc00b03fe) (w 0x1d86149870b8b12 0x245a37bc3f90ded 0x1c2c31281e50fd6 0x1d7401c875d0ec2))) (q (q (w 0x1d860ff800b0b02 0x1d963f585d50bdd 0x1ea438587530b5e 0x16043b082cd05b2) (w 0x2a4a3b0c1ff0016 0xb643e385810072 0x7fc00587610fce 0xe442b41ff8d36)) (q (w 0x2c2c087cd0b12 0x1384553476183fe 0x1a74348884d10d6 0x1d923b0c1ff0ec2) (w 0x162442b85af0d36 0x1f343b082cd0ea6 0x7fc005858110be 0xb362c3800a83ff))))) (q (q (q (q (w 0x184c4a141ff83fe 0x16bc46a89d1094a 0xbf42ef47618c42 0xe216ec75305ba) (w 0x10d43a740398b22 0x177e17d847885fb 0x166c2cc8ba90fd1 0x17bc2ea87528e9f)) (q (w 0x1dae46887ea8ecb 0x17bc32185d31469 0x8040fd83e313a2 0x14d42a88c1b0a9e) (w 0x1fec3fe86210b5e 0x2c2c085890b0e 0xdbc38443e383fe 0x1db61a8893c8e13))) (q (q (w 0x1a9a38fc4210e3d 0x162400547738052 0x175421085ec8ef3 0x234432181e9146a) (w 0x1e2e2d787ad13a2 0x17b42f7837d0e75 0xd443c587630baa 0x1ff429a896b0a9e)) (q (w 0x18942c087ad0b0e 0x2c3bc87fb0b5e 0x22421f1c3e303fe 0x129425680550db6) (w 0x113450c893708ce 0x153c60d834505ce 0x1fc42c387fd0a6a 0x188400585810ffe)))) (q (q (q (w 0x7fc3bc87fb0b5e 0xf8c558849109c2 0x18cc4f742e78c9e 0x33c1b089370c16) (w 0x1244270845105ca 0xd1432783e31562 0x1ff429a85af0a9e 0x16042c487fb0b0e)) (q (w 0xb9c31281ff0016 0xb9e260866683ff 0xd862e885d31475 0x7a21f1c5b703d1) (w 0x92c4d446db860a 0x180c09a84a28e77 0x174c4c741358c0e 0x17be11085ee8f17))) (q (w 0x17ba3f8c4210101 0x58c038422d845a 0x306c0fd855080e3 0x190c260866a8bdf) (w 0x1043 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150839503328792265445863473156),(3,67),(5,6980034645),(6,125908847091925),(7,140752589652181),(8,1013431976714764493),(9,1805979735667294212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,657604719426961424),(24,5838905351),(28,9445872502352050094242),(29,77380587539282838314983444),(30,15089828512195668254741),(34,98531291680774605307772950),(37,7231862348606625349765),(44,1148557008570138820),(49,9371945897976021762183),(56,79792683055667943508590596),(61,1026917481862799460),(64,981897982156111924),(72,140754602934447),(76,9408979010358152175778),(81,5132053815797784654234914101256263),(82,1148522920823586978),(83,17181712606),(84,17181941985),(87,792729751416569992),(94,85233771711774290562687034),(95,1135026966690889852),(96,1035947774888738918),(99,9445872510600803426485),(101,1153061708313141438),(108,563003284902903825),(115,9002970478057333629075),(124,117112082702469),(138,119989023840511190087385094),(140,1134987379641188476),(144,7969952807728293412997),(147,69827377856604),(148,110016861721360227189096492),(154,1103503969262198971),(180,1112492474403037332),(181,114905475432480),(182,56631627399206),(183,15503909011),(184,77380624464302782478155950),(185,127008023134358),(197,454899300049502253),(198,10773348927599370608644),(203,98967590576260),(204,57181517250568),(205,125356406513796),(208,563005484933021741),(212,563009333223759925),(216,11678310534),(217,69825297096763),(219,141304223744096),(221,67623992074276),(223,1148556458813521959),(232,17181712604),(234,16980386012),(235,1806001728584532012),(238,9335115478367811158180),(241,57180443410439),(242,9003038032051945537717),(243,103364428988509),(244,102266259734690),(251,32040297805993102333558828),(255,139094060081216),(257,563000534983155748),(259,122060555845779),(263,1297089473603420220),(267,140203236565158),(269,1148556451766894631),(271,37782953708079374922121269),(274,557135889458781340596358414471),(278,1153051262549614759),(279,1252047979570151442),(281,1076482369484349590),(287,8389410875),(288,17614096561584327188230061121174118446),(290,1153061707238989974),(294,869296994543485073),(297,68726725238869),(300,1148555359436914863),(315,846777897163456660),(316,1436703261813415940),(320,1013416031379955874),(323,1819512527936544812),(334,36876259347876401184653356),(335,1157564204535513140),(336,95669055668379),(341,9371945894126522908814),(353,60480119693382),(354,1153061709319823535),(355,869298094323564692),(357,106115557081250),(358,6912925781),(361,139100905914530),(366,9408979015304142626978),(368,103915996954786),(371,9445872513900344991932),(381,106115691282594),(382,1153060608197533872),(398,9076901588234025877654),(403,468430992672546863),(405,1148524020201070754),(410,80273342496835),(411,3689691126247949647876),(413,9335043388883439091857),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,1126034609769251003),(420,9335128965523971645602),(421,1459212463857246212),(422,1459221259950268420),(432,1076487319165960318),(434,2150190460839210870385628521054212),(435,1044962118283944007),(436,1468220762757849094),(437,1468229558850871302),(442,7969889745238882320518),(444,1148555359436857534),(445,1035945575865442438),(447,130857387475110),(448,1153060605781328048),(450,69825297104934),(452,97317852872742),(453,91817744515134),(456,1148540514217754688),(458,14429618321),(468,1044953874564677768),(469,810733154071511092),(470,906210496653136089734894305340),(471,788209658913456264),(473,15053020595190753755202),(475,923326993851793540),(477,14647106643978392584196),(478,932334193106534532),(479,53330676531217),(480,986377388634980484),(481,139103322210511),(482,119860593524899),(485,1153061709118496958),(489,1099008066954502340),(491,141302344679488),(492,3911178174619298734118),(497,1139541010336301218),(498,98531217871284161563254790),(506,468430992672694351),(509,32038895677780574549164076),(511,572024227247915055),(517,1144045712428294318),(524,292768064666509349),(525,32040223973969267557703684),(539,1148541614803132566),(541,37480611406061045989883948),(555,990910679573102740),(559,9261364524272049627284),(561,6577152038),(567,999917878962077846),(570,125909182636167),(572,9445602264933595562146),(582,32947139582506186584784942),(584,141304223498304),(585,274855635860936928313903366196),(586,32040223973969267557703701),(591,5213203264276220065956782671282351),(592,118761685901447),(602,262472305979671137239970709570),(603,9261364533069216522436),(628,9076843046387410395302),(647,9445872513900546457788),(651,12080947341),(660,9408686253839297642658),(665,1153061708313092286),(669,4612176966318350024741),(670,999896435800588430),(673,1153060609606852828),(674,486445941273698357),(676,1026903737162039396),(677,810730955048255540),(678,140754602811582),(681,1062977070777794724),(684,172884213794315999365151217887529065201710),(689,6912720949),(691,9076798003793396162710),(694,6641575533349660557364),(695,60480052543526),(696,35738289143861),(697,76471790025018298937933876),(700,1071984270166769830),(702,7382818917),(703,25994340371182922812669956),(713,57179235549189),(718,9408979023552627589310),(719,747666814557536356),(720,9408870925062982385760),(721,123709890871443),(725,1639370194458083372),(726,7969822201139136872500),(734,9445881518899099697314),(737,1135037413527748780),(741,869298644079460514),(742,1648378493358686254),(743,1648386740299874350),(751,9445602263833949601954),(753,1144045712428351662),(755,125359358812256),(759,73753182904656193364852913),(779,57177154953221),(797,69826371084375),(798,127558718431396),(799,16912310364),(806,69823350849574),(809,633901772789241148365995278356),(810,9335065932723052249140),(815,138548599619708),(818,262463238002884740209226858500),(820,1153060608667254972),(822,9002880406064584867988),(824,15053115176281627312150),(825,5838979091),(830,140203236565190),(831,14497022085),(835,1153061708313116862),(836,4095636594411230838790),(849,1751936540138848260),(850,1112516666678870180),(851,1769950938648330244),(852,1787965337157812228),(853,122058542899350),(854,1751958533056086060),(855,1823994134176776196),(856,1842008532686258180),(857,7748447747163028619411),(859,139648111247486),(860,2535563671855448907461402672087084),(861,2072801),(862,234198726703366148),(863,38085074315869460290175015),(864,311992928795602618697516417046),(865,32947139744644019507281964),(867,3252501),(869,3318037),(870,3350805),(872,3252503),(873,572025878461669447),(874,3350807),(875,140202632241302),(876,120960977109132),(877,1148522920018280610),(878,37480611406062145702838309),(879,3318043),(880,120958896726156),(883,105563250786368),(884,77380550686333686760734924),(885,9113637413006729183379),(886,3350817),(887,14315123789751604518916),(888,77380587633871626240901282),(889,3252517),(890,139653278580841),(891,274853518949503037197898629126),(892,314468808947937833145096880134),(893,1769972931565568044),(894,77378373754336014845100177),(895,1783483730447679532),(896,633902377437019264621860896916),(897,1819512527466643500),(898,1842030525603495980),(899,9298131891834128990332),(900,127558852665510),(901,125356406022196),(902,633902378470266639970897199266),(905,1153027620096901282),(906,9445872513900344942653),(911,1153049063459512496),(912,69827377684559),(914,3219781),(915,9445881505697040752710),(916,3210048757086751465476),(917,65894058146388948185825332),(919,77380476696672316262072482),(921,101165137297543),(922,3285319),(923,3318087),(925,114360954527880),(926,14942340130748496445506),(927,14610298737421724516418),(928,218259904036963),(929,224307217989731),(930,140204712976574),(931,1099008066820260036),(932,3318097),(933,9445881510652762488994),(934,9003056068993060610181),(935,1474667),(936,262474119626695511910847709250),(937,1139516821281816738),(938,2069045968353243100729199479398406),(939,1139538264443338916),(940,3318111),(941,80273342496875),(942,16979877993),(943,8302025743849005637831),(944,9445872504003733454933),(945,1139514621721690274),(946,5192923327529889717900547305373858),(947,89618654216292),(949,77380587539267994372153506),(950,9335151507164830122189),(953,1769987775509184518),(954,1026900988382969956),(955,954843394345042004),(956,6778708053),(958,864771401797632064),(959,1134987379439861884),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(964,810728206269186100),(965,1108013067185963215),(966,1148541615004549255),(969,140752589668572),(970,9408979010357816631458),(976,77380587633839737786450082),(979,16980222145),(981,1153052362061512813),(983,1148544913472413846),(985,486445941139087380),(986,9999654948),(988,1013428677709955220),(990,118760209293445),(992,9261364524271848161428),(994,990910679572062229),(996,99515802632276),(997,15369674899),(999,68725584339004),(1000,15503990919),(1002,1148541614803321039),(1006,567041827846159105529970335794),(1013,106115355779234),(1016,981899631423553588),(1017,486445941139210293),(1024,1148544911525945506),(1028,468429891147628597),(1030,990910129817288885),(1032,2150098844208105591415719610859524),(1033,1108005919353659542),(1034,1139536614974324900),(1035,8043748802220791185540),(1036,15369773189),(1037,60480052568102),(1038,436899747094700064),(1039,9445804950009323200717),(1040,1139544861982810300),(1042,4026966036),(1044,9445881513402213130416),(1050,563017030409134125),(1063,3763487110841554223108),(1076,633901773896676362166604251298),(1078,125359091097781),(1080,1148517422661386385),(1081,69827377741886),(1082,95118830026900),(1083,9445746397716005191887),(1084,140754468741342),(1085,134153372082354),(1086,1148536666665402575),(1087,468430990793293846),(1088,131401304367238),(1090,1153061708313116883),(1091,8254898198),(1092,1013432525396541492),(1093,4161183766),(1094,1153061709319676109),(1095,9408839395470833500310),(1096,626471413061253009550160543838),(1097,69827377725500),(1098,103366240919692),(1099,116558367064148),(1100,7121289990348714901666),(1101,119309091897396),(1102,140204712829121),(1103,9003002018649834406069),(1104,9408695258289840373902),(1105,311992929939422362203222278210),(1107,1824013929413140486),(1108,1148541614803321025),(1110,14563410004),(1111,14563410006),(1112,9335151507164830122180),(1113,1040450275608510614),(1114,69827377872990),(1115,3557064724),(1119,69827377872958),(1120,9445881522748867313852),(1121,990910679573217461),(1123,69827176415297),(1125,3173137230899041058820),(1127,990910679573176468),(1128,1153060608197230779),(1129,1148536666665304214),(1131,262470492037476332793191841836),(1133,968383332164452484),(1137,139103590686901),(1138,1148541612990840974),(1139,140204712960181),(1140,140754468692149),(1141,563000534983155732),(1142,9999908916),(1143,1044953874564694152),(1145,118759605059719),(1146,972883084709118100),(1147,1153060607593390268),(1148,140754468577468),(1149,118761551667347),(1151,945853788350218387),(1152,9003002016999425859732),(1153,468430992873914404),(1154,125908511531215),(1156,1013428677844189334),(1157,69825498669118),(1158,139104194699489),(1159,140202833805520),(1160,1126021967399051411),(1162,10134519894),(1164,118761551667348),(1165,118757323341969),(1166,68725986992196),(1167,9371954918370892693659),(1168,76775054650753708889129102),(1170,1044961022799683748),(1171,74357940935341590908985522),(1172,13540387581146570522690),(1173,274854729019115366590001463342),(1174,9445881522749001547998),(1177,4026966052),(1179,69825498636358),(1180,436899746759057425),(1181,16980336855),(1183,4161183782),(1184,139102718173394),(1186,468429890140897318),(1187,69823350874150),(1188,1153052362061512877),(1190,11879637126),(1191,1148555905367113890),(1193,114905475416096),(1194,563000535318700052),(1195,140204712960220),(1196,563017029805252677),(1197,81919790981188),(1199,495453140528119846),(1200,4612172464368527114300),(1202,140202498285778),(1203,55529364168754),(1205,9335097462319832539309),(1206,69825297104947),(1207,1148553160883396798),(1208,122602056810528),(1209,68726725025851),(1210,1044958823105216708),(1211,12818104342),(1212,314473646127153998484904353836),(1213,3557081110),(1214,120958896734355),(1215,68725651243059),(1216,936843839980814476),(1217,59380540940324),(1218,16980304085),(1219,120960977436820),(1221,9076843046387409870919),(1222,69827176546369),(1224,35738154696721),(1225,234199826416320516),(1226,68726255427661),(1227,1153061707440578750),(1228,1044953874766004357),(1229,486445941139071012),(1230,9003002017000365129797),(1231,1153052362061488304),(1232,12818636853),(1234,1139536064882180192),(1235,1148539964663128218),(1237,990895283725566097),(1239,1040455223679320279),(1242,1148555359436939457),(1244,4612172464368527310884),(1245,9002983986656991133829),(1246,1148544912331382946),(1247,1153045214430691533),(1248,1153060607929024717),(1250,1153045214162190541),(1251,9076870067985174544455),(1252,10133946421),(1253,1126004373065261234),(1254,120958897053844),(1256,1153060609606852796),(1257,972894631594852533),(1258,1022418282630906004),(1259,8781690634858913120422),(1260,118211795779765),(1261,9408911461862038323366),(1262,9408852906269715513494),(1263,127008962699430),(1265,8449437547608159715461),(1272,9076870068535266418886),(1273,609136323133309965396133789758),(1274,73752444949314401467441285),(1275,77380661402821425928437922),(1276,9261364533069014925476),(1280,37480611392548597437677612),(1281,60480119693410),(1283,9261373529272213880982),(1286,968371786755506323),(1287,14429888659),(1292,53332421550148),(1293,572010485097603104),(1294,140204712845502),(1295,1153061709319692478),(1296,9445881522747390746814),(1298,999903580948406407),(1299,140204712845505),(1300,120960709206197),(1301,125356205187204),(1303,57181517660230),(1304,57181517684806),(1305,77380587633871627382005948),(1307,8523227183),(1308,5838880775),(1309,1144034165945630846),(1310,57177826041861),(1311,140200686092464),(1312,792728651904958600),(1314,122060287959175),(1315,16912310332),(1317,38085074315869460290191404),(1318,8389484636),(1320,972895730905170070),(1321,68725651243067),(1322,9408965508355497582782),(1324,959367887847833764),(1325,69825296998447),(1326,20936679731121633869434561674052943876),(1328,118756382793749),(1331,486445941138825221),(1332,127008492937429),(1334,3099395315889445421062),(1335,1148557009711120606),(1337,58830852235300),(1338,1148557008100319422),(1339,572014334193483841),(1341,27491079413798),(1342,125909182496964),(1343,68725181653069),(1344,68725651152941),(1346,68725651284027),(1347,37480611406061045989908526),(1349,1004420927289540672),(1350,468430992672219143),(1352,1148556459484610662),(1353,15436906601),(1354,3837386691975785865248),(1355,1135029716073300092),(1356,12818202662),(1358,9445881511203122577584),(1359,486445941273698372),(1360,468429892825489444),(1361,76473782561670214143615044),(1363,8523702366),(1364,6778429460),(1365,69825297104955),(1366,69825297129531),(1368,141295700901952),(1369,1040455223477846212),(1370,1153061707843354814),(1371,77380661402821426129911970),(1373,140203236540631),(1374,572025876515348512),(1376,876594),(1377,1026940575633997924),(1378,123314344747336099095494722),(1379,127008023158934),(1380,17114521813),(1382,140203236507863),(1384,140203236311206),(1387,69826370846779),(1388,9445881522749001441487),(1389,9445881522748866920621),(1391,113811265822860),(1392,8412683654554367066212),(1395,269902968788186869195566759980),(1396,1837529677708247086),(1400,1148553160413692070),(1401,1819512527936503857),(1402,571992890025566240),(1404,140204712566957),(1405,981902380337037398),(1406,1153060608130326709),(1407,9408947493957323702462),(1408,69825297129494),(1410,6913040463),(1411,1153061707843215536),(1414,113809185407112),(1415,58281029312565),(1416,4686036002406786629717),(1417,6913040437),(1418,1837535725022380082),(1420,122408425186410819356295234),(1421,1004420928631717972),(1423,118757189099655),(1424,1004420928095387712),(1425,6913040454),(1429,9261373532570748764310),(1431,118211795656837),(1432,68726725247067),(1433,562985690770808864),(1434,1040453574210543766),(1435,9076843046387410583686),(1436,1044953874766020741),(1437,57181517250596),(1439,10133946406),(1440,8191327264457340993574),(1441,1148541614937571544),(1442,990904630581035153),(1443,114360954527884),(1444,1153061709118619823),(1447,3837386693622905561120),(1449,4021840609817492029444),(1450,32946918347691286984171581),(1451,56629211316271),(1452,807170154911494033511581073447),(1453,1148538315999994054),(1454,8412683654553561759844),(1455,1148553160413692102),(1456,563017030878896181),(1458,140752589619407),(1459,8191282194922742087814),(1460,572014334193623105),(1462,122604070322238),(1463,9335178535360133865692),(1464,14965989446),(1465,140754602959063),(1466,9445795942808658780335),(1467,1044961020786016365),(1468,9445777926760882086064),(1470,950348591616041092),(1472,495453140528439343),(1473,118759605043335),(1475,936845491127328904),(1477,9003056068993060610221),(1478,9445804952206936891567),(1479,9003074085041173471396),(1480,101165137272965),(1481,35737685041172),(1483,563000535318634528),(1486,52232909922324),(1487,6912622614),(1488,15101255873),(1490,71637415128356456358346950),(1491,972894630118359221),(1492,8188084277),(1493,981901280825409620),(1496,118209647952019),(1498,1153045214564942039),(1499,120960776315013),(1500,9445872513900345000129),(1501,1148545463832297679),(1502,954862636805177428),(1503,4094124070),(1504,1148555359436914878),(1505,17614360195767043513140630773060124676),(1506,1153061709118496990),(1507,1013430876934635727),(1508,117108055900296),(1510,117110337618068),(1511,9408911461862038323398),(1512,1153060608667254977),(1513,1031443076219551892),(1514,118757323341833),(1516,140204713099439),(1517,9002984002601856114836),(1519,69827377741889),(1520,69823350931504),(1521,9076798002144061571207),(1526,572025878663061569),(1527,1153061706366836926),(1528,8523595835),(1529,1071984270166909094),(1530,69823350849558),(1531,69823350874134),(1532,562985691106394148),(1533,468430989384081446),(1534,118759605313686),(1535,112711754195080),(1539,2597141),(1540,140204712845487),(1541,9999712309),(1542,9335151498367663227076),(1543,15101239489),(1544,1062977070777794597),(1545,8560329700476370673800),(1547,1148545463832068262),(1548,314468809833471633322033012780),(1549,73753182904656193364852908),(1550,15089819494550180372486),(1552,69826370846742),(1554,170161456337575601869779096912309474443270),(1555,563017029805056045),(1556,101165137297553),(1559,563000534983090213),(1560,563000534513369133),(1562,69825498636310),(1564,7305658333200229924999),(1566,68723436593188),(1567,140203236565207),(1568,8560329705974398500998),(1569,262474119257666047147430658054),(1570,125908511531156),(1572,631423777755100336306609701014),(1573,5838782483),(1574,68726725247027),(1575,572025879535558743),(1576,68725986992148),(1577,959366236499771539),(1578,68727664713805),(1582,972895729361526931),(1584,123155436830816),(1585,3210030734989714432004),(1587,9408852905719624155286),(1588,140752589668557),(1589,563017029805154349),(1591,2576128491667288936085707345477676),(1592,53332622811168),(1593,1652857348336697348),(1595,1071984268623061157),(1598,572017632325853246),(1599,1008926177124515936),(1600,1153060608801571021),(1603,495453140527923222),(1604,60480119693334),(1605,55528894382100),(1608,118207567528081),(1611,1648378493358686257),(1612,120960574849172),(1613,14765695109),(1614,1022421581635739802),(1616,68723436593172),(1617,572025878663061566),(1619,9445881521099197178046),(1621,5704687621),(1622,6308945939),(1634,1044953325010206865),(1635,122058542735495),(1636,25994783133581884581265412),(1637,69825901150273),(1638,3173137246292539392004),(1639,122060287959238),(1641,6912925703),(1642,122604069830694),(1643,122060220711062),(1646,1652879341253935148),(1647,69827377856572),(1648,69826371108929),(1651,572010485164728400),(1652,9003074083391570214949),(1654,4161232934),(1655,572024229798355023),(1658,468429890946179080),(1659,468429893161099269),(1660,56631627538439),(1662,8188084243),(1663,262463237744553761985037221892),(1667,1013431976714739920),(1671,119989724911368731862810647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a421c2210be1 0xc140524367833a 0xebe04a83ae814b 0x146a42cc58b171d) (w 0x13543314861882e 0x1be413648838b76 0x7a42e08668914b 0x21c1f645c185a6)) (q (w 0x16ec1a884d5085e 0x16ee0bf826c885f 0xd6408e80470aa9 0x11fc4d748ab80fa) (w 0x18f62c8863c9173 0x2b62384c58f0e11 0x14344d3468f8d1e 0x31e31480c69177))) (q (q (w 0xbf23a6c6290e99 0x163c3c542fd8d32 0x220e31088828f17 0x6623cac50b0f29) (w 0x193c2b941998b0e 0x14a617085288ae7 0x310a45ec5890389 0x1a5c38048c58672)) (q (w 0xd9619c83648e03 0x2ada0d5c1ab17f5 0x16142a248c98606 0x233655389788a8b) (w 0x2bf246ac29914b9 0x37410340c7818e 0x232634a88c8840f 0x148a46cc3050f41)))) (q (q (q (w 0xf8a46ec4f30972 0xb4c33386690c8a 0x10842ed85f491bf 0x8ce11882328bb7) (w 0x12941a284b70cd5 0x22c62c888b0896f 0x6a470c0770741 0x1d12215c42b083e)) (q (w 0x1a3432082c511b2 0x230651988c091b3 0x17b2478c12f02b9 0x253438f43498692) (w 0x1c7e3e8858f0e12 0xaaa47ec5c50af9 0x94395453d8a7a 0x1cae27d84f10f1a))) (q (q (w 0x160422884b7089d 0x161c42544b78016 0x241e2c388648f1b 0x1d5425684a71189) (w 0x2362253c46700aa 0xa540058a930eba 0x19ea489c1ff0616 0x138449b838506ce)) (q (w 0x270446e8ac286cf 0x1a6421a848b0e3e 0x160417883670bce 0x16240ff800b1526) (w 0x2c489871f8dea 0x1db44108a3a91bb 0x160460d82010f16 0x16bc42c85350016))))) (q (q (q (q (w 0xfe446649138c42 0x7fc27089371122 0x31fa335c66b0c66 0x14d4310878b0eda) (w 0x190c3c58a3a9123 0x188455148cd8c16 0xdf42f849178b5e 0x13a42ba81af129a)) (q (w 0x182c32281e90baa 0xa544b58275122e 0x14d442c854f068a 0x1d740ff830b0b02) (w 0x23742d786210016 0x245c37b84b6835f 0x3f4172867b0c66 0x16bc31082f1118e))) (q (q (w 0x1384233893700aa 0x1574670427583fe 0x138449b827584ea 0x12de0ff80070016) (w 0x10d417e83490ec1 0x241c25b878d0d32 0x16bc0d7829511ce 0x7fc185858111ba)) (q (w 0x2f1a0d7c00b0eba 0xd44c94349883e 0x1294226844f0eaa 0x2f3c114860510d2) (w 0xce41b1805515a2 0x1d742c0846708ca 0x13642e887450ab6 0x2a4c320868d178a)))) (q (q (q (w 0x1624561441f8016 0x107c2f3868f09e2 0x17445e2862d1902 0x2a4c2c086410d1a) (w 0xbc41b3441f8016 0x2c20f871e896f 0x17bc4148912883f 0x16bc310800b0b02)) (q (w 0x244c346841f0a6a 0x80430589168d1f 0xd1442c8c1b0d1e 0x16bc31085350a9e) (w 0x1a3e0058581083e 0x8b42a1860b09d1 0x1d842268763094a 0x188429a854f068a))) (q (q (w 0x1db4466422d8b5e 0x8b434682e5122e 0x14d42a783450d1e 0x1884005875d0b02) (w 0xcda116c41f0b5e 0x145405d80550792 0x16426c846708ca 0x113c2268035068a)) (q (w 0x1e344838957094a 0x107c29b800b045a 0x182c321889080b3 0x7ac10089170cd6) (w 0x113425288590ab6 0x188429a854f068a 0x2c2c0841f0b5e 0xb94051422d80b2)))))) (q (q (q (q (q (w 0x2a9c2338055118a 0x138449b8a19095a 0x28e22684a50ab6 0xb9441081691121) (w 0x114406781af0146 0x306c02c854f068a 0x16bc3108535045a 0x28e0058581083e)) (q (w 0xfe42ae84a70fcd 0x24dc67083390016 0x28c3c684e1154e 0x9d40ff80590016) (w 0x1e3427089370672 0x7fc00580590146 0x161c0604059883e 0x17b425c84c90bae))) (q (q (w 0x1604483843512ae 0xd82051c6990b5e 0x23342f68b6f0972 0x153c1a8843511ce) (w 0x160405185350d1e 0x107c2d786210016 0x306a051c0590d32 0x6be29a88590402)) (q (w 0x103c17482a702bd 0x178c208831503d2 0x17b411b81fd044e 0x16040d7843505fa) (w 0x1a642d786210eba 0xbf20d7c2b10cde 0x6bc3b1843516ea 0x16434c80a30ec2)))) (q (q (q (w 0x7fc2c0841f0b5e 0x24ca02cc00b0eba 0x254c2fb40a38562 0x1f1a0d7c31b046e) (w 0x276a0ffc7c30b06 0x5dc0bd87d70ba2 0x9d6083854a845b 0x23fa19cc1870ca5)) (q (w 0x190c33143c98882 0x129e2698bd0883f 0x1dda274c04708ad 0x8c00c801f09a6) (w 0x157611c8af48a97 0x582329c5890f65 0x1634492466b812e 0x100c05a468f8a6a))) (q (q (w 0x7a237bc09702c2 0x3943c4471f8446 0x1d76072897c8eab 0x100c11a82a102bd) (w 0x15c23542a1880a 0x1bc202bc0ff051e 0x3a378c62309a6 0x5fc002400f898a)) (q (w 0x202002c00704ae 0x141428684c5899e 0x1d145e28b4910d2 0x18b432087a90d1a) (w 0x12f625e84c4899f 0x1c35186c501ad 0xbdc0cf893e898b 0x1db604980b08ec3))))) (q (q (q (q (w 0x10161ed84050041 0x32b433882150e09 0x1be407e8c4b0ce6 0x20940f982571552) (w 0x7ce12b8a39116e 0x259a007c699001d 0x21242d281871336 0x2672338c5430cc6)) (q (w 0x188c19c8809019e 0x76e0ed808e8f1b 0x61c40487c504e5 0x20a63828ae88f8b) (w 0x16414a88ad023d 0x2fdc07d80ed0616 0x19142db85de9123 0x16de26986670cd2))) (q (q (w 0x177e3df86230562 0x5f442485af10b1 0x1fe42ef826d12ce 0x188c12b88910922) (w 0x1f8a248c00f10a6 0x20b2248c491001e 0x124602c84910d76 0x259a2efc62110b1)) (q (w 0x96c536464584ae 0xb74386485984e6 0x1c3604a88a085bb 0x1bc2448c257173d) (w 0x190444683910122 0x2a7a378c89d0f5a 0x163c116489d868a 0xb7c31185b69143)))) (q (q (q (w 0x582466c7d70b6f 0x25437b8159123e 0xf1421f861e8def 0x21a246ec17902f6) (w 0x2ee2434c641060e 0x150a47fc62309a6 0x185433849138c86 0x1fca338c6230f1a)) (q (w 0x169422e878d868a 0x199e33386690c2a 0xce406786710562 0x33c01d43398c46) (w 0x2f1201dc62308ba 0x3cc336467189e2 0x245e28680908cdb 0xd0248fc3030a99))) (q (q (w 0x69c1ec4923878a 0x24be06387e287b3 0x1b6e2a689170db5 0x245e28685051585) (w 0x1904311871512cd 0x215448b8bc48e2b 0x223432082570e2a 0x61c53983d88e2b)) (q (w 0x13145438a3c922f 0x1d840d98cad1263 0x24d612b8a3909c2 0x24f63fd87c30b6d) (w 0x33c15884d30ccd 0x188c37a8aa912ce 0x86446b466784ae 0x179c26983389287))))))) (q (q (q (q (q (q (w 0x16de3d485b69297 0x116408e844116f9 0x1bc44668804929b 0x2aa449a89668de3) (w 0x2a9c02c864f04ae 0x2532466c4e10b12 0xcf249ac4891936 0x24d422b81070206)) (q (w 0x1f6249acc9b0912 0x31c2db494d818e 0x1bc4466894d119a 0x252c42445b7927a) (w 0x16de2db892f0b6e 0x199e3338b130e29 0x1dc42be8b050b9d 0x2042e285328de3))) (q (q (w 0x21a43f3854d0afa 0x1fbc3d4888d099e 0x2382267c0c70c46 0x134c26745338912) (w 0x260c0da881a899f 0x133e33384ce8a9b 0x159410c83f90d11 0x19ec4b6828b126e)) (q (w 0x138461a82f101fe 0x133e2db84cf0ccf 0x188c07684d31269 0x133e26787c30b6f) (w 0x21242f38339125d 0x229219cc4d3099e 0x95c51c8cad05ea 0x18541aa803a899f)))) (q (q (q (w 0x2aac37c403b8a86 0x32b4267826d1472 0x2502267caa704ae 0xec2a186151136) (w 0xce426980c700b2 0x92e12581e88077 0x131219cc0ed08b9 0x1fc1cd45e7995a)) (q (w 0xce61aa83388df3 0x24d238ac48917a5 0x134c3d688698c46 0x144401d869b01da) (w 0x22961498ba68f5b 0x61c4b388591011 0x2336039811a90b3 0x3b426987d710d1))) (q (q (w 0x2386553886a90d3 0xec346866710d1 0x173201dc7ad0a22 0x23122e6c675043a) (w 0x19d6232846700aa 0x1eb624480ed08ad 0xeea497c3551931 0xac40d743bb81fa)) (q (w 0x255c34689d1094a 0x304a0d7c5af0c82 0xf6c2a744238846 0xe0c22d43db87be) (w 0x24f621f896487bf 0x3c01d87bf0b6d 0x1084216801a8077 0x252e05d84c49283))))) (q (q (q (q (w 0x24061af890113c5 0xf74290849b09ad 0x148605b81510292 0x253627b847f08d9) (w 0x1a4c5e286131575 0x215c0c38a7292a3 0x48603e812092a7 0x1ffa4aec4af0cb9)) (q (w 0x26424b1c7e916c2 0x165c2b7496582c6 0x174c4f8456f8b32 0x25a6303846c8b33) (w 0xed421685e318ed 0x16cc0cb45e383b2 0x25e60cf8cfe92d7 0x2d824bec3f308c9))) (q (q (w 0x180c1a349898c6a 0x15d403481b0868f 0x18444e545758aee 0x12e43c9498f8c16) (w 0x266e11883089323 0x26760bc817b0c3d 0x1f824c8c4ef1321 0x1dda4d1c7df00b2)) (q (w 0x21da4d3c03b00b2 0x1645d5487789ea 0x18044b449a995f6 0x48e084812292d3) (w 0x281a4a6c62f1299 0x12fc49e49ad8c16 0xaf415a8c6e927b 0x10e412880b6935f)))) (q (q (q (w 0x18bc27b859c816f 0x26c603f878e8b3b 0x1fc03e8103004d 0x49408f8b831367) (w 0x19f40348216936f 0x18c41b7859880d3 0x16ee15f85ba8b33 0x129415885a50cc1)) (q (w 0x24044ea82770aae 0x2406315819506be 0x12d24e0c4a90765 0x1e024e1c4e509ce) (w 0x273e17482f10b3a 0x2b2430f844309ad 0x19743c086330c5e 0x1dfc25283431126))) (q (q (w 0xf8428882b105ca 0x2474172877e87c3 0x1e0c1f08a290eee 0x2c3fb43e1868a) (w 0x16401d882c8c3f 0x1864674827293ab 0x16944978339019e 0x189c32e865b094a)) (q (w 0x5ec2bd433986aa 0x1eec318837102ee 0x141c28080808af7 0x1f8401d89a293b7) (w 0x118e23186fa9347 0x7124f0c3690e62 0x260e0c1898303e2 0x1dc4147825d0df5)))))) (q (q (q (q (q (w 0x2c4f085cf151a 0x1440618cc893c3 0xc9c0cc82910516 0x275a061c1a70356) (w 0xc524ebc17b02ee 0x16bc2ef49e38576 0x23b4315827e8bbf 0x5e415882bb0f52)) (q (w 0x8c00c877702ea 0xf5425a49e5803e 0x279e4c287d2896b 0x30824f4cac90f01) (w 0xf542ac49eb85e2 0x22d417682f30cb6 0x8b445f86351126 0x1ddc4f2868f0eea))) (q (q (w 0x8c2c7857b0016 0x1ec40ba801f0032 0xbc445f42ed8f9a 0x1f1c1768581045a) (w 0x64011877d045b 0x245446942ed803e 0x643c182f10f02 0x15ea179c01f0046)) (q (w 0x1f4c4d385598b1e 0x6401185c505da 0x275a176c7c7003e 0x169c49448d386e2) (w 0x1dd418a865b192e 0x279427384e50d1e 0x5d400588730eee 0xbc411687cd0f62)))) (q (q (q (w 0x269c3e986350f8e 0x8b600c8023003e 0xe0c2348a6108a1 0x1a3c35287b7068a) (w 0x15dc11685890f86 0x5ec0bb81750b1e 0xd8c3e388d30f76 0x8b62c0822c93af)) (q (w 0x27b624583670f7d 0x8b44f689d70af1 0x234c3dd817705e2 0x1294330422d8f8e) (w 0x163c2bb48d388ae 0x8b43c0862d13af 0x5ec0bb87c705da 0x7c00c80230efa))) (q (q (w 0xce40c38774845b 0x1e2413782730bf6 0x6401180cf01e6 0x12a43df42ed803e) (w 0x15ac62587d506ca 0x183c30a81a711ba 0x61c3d4862b1186 0xd3c29885470312)) (q (w 0x24bc22b8775068a 0x196c32e83d5094a 0x1f3400f80190046 0x66219cc4890b02) (w 0x9c08e824300da 0x69c14780fb1236 0x8c00f822d0efa 0x17ec1b2c4890032))))) (q (q (q (q (w 0x27941768339125f 0x8b42c0800b0eee 0x8c3be89a70fa6 0x1972176c01f0032) (w 0x122422b84a5125e 0x1f4c3be844913ca 0x64011801f134e 0x1ac44e087be8673)) (q (w 0x624582825f0faa 0x183c30a88dd19f2 0x95c3d4862b1186 0xd942fd865d094a) (w 0xd3c54f85470b4e 0x7fc2988339068a 0x122449289e50eea 0x1ec40bd81750892))) (q (q (w 0x1f4c116855b0f9a 0x64011877d134e 0x1eda176c2ed003e 0x8b41768339859a) (w 0x1f24412878885db 0xbb406782cd13ca 0x1df44d387d3045a 0xbb600f80190046)) (q (w 0x2da21b2c00b0f6d 0x7fc5b447d58b02 0x5ec0ba89250ab6 0xbb43eb83390faa) (w 0x8c00f822d0efa 0x150446942ed8032 0x224c4f447d5868a 0x24cc3ea89610a76)))) (q (q (q (w 0x27943bb847d04ae 0x8c00c87830b06 0x279441280cf003e 0x1ddc3be822d13ce) (w 0x7c01180190f06 0x5d42c089248a77 0x2d844f347d582f6 0x1f4a461c5a50c66)) (q (w 0x18bc3eb89851312 0x10f42d288c3133a 0xd542ab87c30c4e 0x5d429d87c30c4e) (w 0x1df43c1877702f6 0x14ee00f80190046 0x9fc1f084c70f7d 0x1f243158a2913a6))) (q (q (w 0x10f423e853b0f52 0x1e0c0ba81790eee 0xf8600f80190046 0xd41478a8d1325) (w 0x247422785fb0bf2 0x2d0a29dc4af0cba 0xbca2abc65d094a 0x17e4145856b06c6)) (q (w 0x69c27b85570bf6 0x643c184810b0e 0x235a2abc01f0046 0x12cc11c823d04ba) (w 0x193445f83fd091e 0xbc45ef889317c2 0x14ec3df85570fae 0x161c0d382e50fa6)))))))) (q (q (q (q (q (q (q (w 0x5d40bc827f0562 0x1df411687cd0f62 0x643d482ed07c2 0x1ea229dc023003e) (w 0xbcc59f455781d6 0x5b41b1848308e6 0x181c3148775034e 0x1e0c2ab853b0c02)) (q (w 0x7c00c80230efa 0xbce11687a905da 0x14ee28085070789 0x155e320868d13a1) (w 0x1f260bd81751029 0x245c3c089570f85 0x7c0118019128e 0xaec3e984d5034e))) (q (q (w 0x8c00f80190efa 0x27a40ac22d0b0e 0x245428581611922 0x209406789470f02) (w 0x8c00c878303be 0x26840d383b5003e 0x643be822d102a 0x4204fc023003e)) (q (w 0x34c2bf40118996 0x7fa0efc25701a2 0x15fe2ad81750c7a 0x205649f81ad03bd) (w 0x27e176809f05e5 0x18bc20684111891 0xf1424185668823 0x582461c53b0c5e)))) (q (q (q (w 0x1e0429d88c30822 0x6401182e905e2 0x20544124411803e 0x245420883e10f62) (w 0xbb43c182f3013e 0x64011877d045a 0x24ec1e2453b803e 0x1d7c4e4846e902b)) (q (w 0x273c266881509ea 0x7c00c877d0902 0x34408a44f58046 0xaec40a87d2822b) (w 0x1e0c04f82f30a76 0x64011877d05da 0x77c227475f803e 0x1ec4562893f035a))) (q (q (w 0x1d7c1f787cd0e0a 0x1efc116825716ae 0xae415d87d309ea 0x27c179853b0566) (w 0x1df417683e10f06 0x6b600f80190046 0x27c0d689150821 0x8c3be82ed0f06)) (q (w 0x335a04fc01f0032 0xba42848161081a 0xf1428188f0835b 0x1f0a0d6c2e9035a) (w 0x6b42bf83d90c7a 0x8c3c187cd02ea 0x6b600c8915003e 0x11bc5b3840d02b5))))) (q (q (q (q (w 0x6b60d68562845b 0x7fe2ad87d503fd 0x5ec0ba85911249 0xbb448b877485db) (w 0x7c011801903fe 0x26fa0d6c1ad0672 0xb3448a41ff8986 0x5e40ba8a590f6e)) (q (w 0xbce00c809f0526 0xb343c1848317f9 0x27c1498a590f6e 0x8c00c817902ea) (w 0x6b43d482f3003e 0xbce2fc8cee835b 0x15a219cc2f515ad 0xd942bd43d996b2))) (q (q (w 0xd960ba858d0d1e 0x29621f0c4a91661 0x5e60ba81790526 0x2422206c1ab07f5) (w 0x11da208c4810212 0x2140a444f58a16 0x15ee24387b88a77 0x1e0a2bfc2870631)) (q (w 0x1e0a347c0df01de 0x1db23afc07900e6 0x25fc4b3407580ea 0x1ec6257886e8edb) (w 0x12427447b980b2 0x1f3612b8bf889d3 0x5f43da80f70fdd 0x1f5641c8c450f6b)))) (q (q (q (w 0x6a276c4ed0a29 0x13a240ac4d1097e 0x240c43248c3898e 0x11f44ec83451166) (w 0x217421e817d0336 0x20e43ea81090dea 0x10242688a3a8337 0x18042398471092e)) (q (w 0x12421e84e908b6 0x4240cd847b008e 0x1ed441c40499072 0x102615b89788337) (w 0x10723dacc730b9d 0x107628e851907e6 0x1f2c3eac0770f01 0x1b412181cb0dea))) (q (q (w 0xfc469c07f0f4a 0x1adc08e48dd82fa 0x1e92484c0ed0912 0x25940f48237015e) (w 0xa9c15882010636 0x2be3eb814b02a2 0x235c05880d90f49 0x209c435820d013a)) (q (w 0x217415d876c813b 0x2c60c781930fde 0xac416782030fdd 0x2c40f4812d0292) (w 0x136c26f8415013a 0x2e5c542851d1476 0x129426884bf0a32 0x21bc0be87d7015e)))))) (q (q (q (q (q (w 0x230a04ec0430076 0x242404e8853090e 0x12442380ed11ba 0xebc3d2409d9072) (w 0x804429896503d2 0x54424382a70562 0x3b43eb84e90296 0x1e92057c043007e)) (q (w 0x214c51d8163161a 0x2bc26384d1097e 0x2424021c03f0086 0x20e40be804311a6) (w 0x1b041464043813a 0x21d409587d4813b 0x2f32057c267032e 0x2f2405787ef0526))) (q (q (w 0x2be41c8043100a 0x131462586bf0ce5 0x95c13685bb1472 0x46c14987ef116e) (w 0x21ac0578029007e 0x21bc021880502fa 0x12442388390076 0x2be0768838807f)) (q (w 0x95c49985bb0139 0x10c0be886b01f6 0x124423803b10de 0x7943f540b19072) (w 0xbec16b83290403 0x21bc3eb818f1202 0xa4c31588470076 0xca413087ea854f)))) (q (q (q (w 0xebe14982d710f6 0x2c43f782a70d6d 0x12441c8043100a 0x159a01fc19b007e) (w 0xdc4559404389de 0x2c625f84588093 0x15ea025c35f0095 0x88461c419b81da)) (q (w 0xa9e04989210dee 0x2a72274c4c71a0d 0x29fc28e44ef8d26 0x414239457b895e) (w 0x205c1b6801a8d6f 0x100c1ee80808d83 0x3a408e46f7892e 0x1f56082878881d3))) (q (q (w 0x130404047d78216 0x209e2148080902f 0x21d621284310101 0x2322461c25d12f1) (w 0xbdc1fd48d38a16 0x262c23248dd85ea 0x29c3f14901916a 0x1a22484c4d909c2)) (q (w 0x21cc07f83f905ee 0x24242338465116a 0x1a0a344c0590fda 0x6c404083010c8e) (w 0x1a45dd8b070ba2 0x1fbc2b6862d1002 0x161c3f385350d12 0x2c2c085890e16))))) (q (q (q (q (w 0x1ea446943018f52 0xc043f087ef0c5e 0x1a262168b788adb 0x1dae12487530ed5) (w 0xf4a484c2650199 0x1bdc1cc49178b62 0x1f9a490ca6906e2 0x3449089258b0e)) (q (w 0x11ec385858106aa 0x115626884549243 0x65c252804708b9 0x1fb42d285b3024e) (w 0x14dc2b983d30aaa 0x162c29a855b0c4e 0x11764ed888e808f 0x223e3f0800b0fbd))) (q (q (w 0x1f621c9c39308ad 0x120c667492f82c6 0x10044d186f712c3 0x25fe26687e292cf) (w 0x205e1ee8967102d 0x120c52284390459 0x105467387e10212 0x126c3f186f7094a)) (q (w 0x259e40b83dd09ae 0x120c5ad83711249 0x1fbc40b83dd09ae 0x1a54180492592ce) (w 0x10e43c789390fb2 0x1fbc49287e1082a 0x1f7c25287e312ce 0x21d625d88748603)))) (q (q (q (w 0xf743f884bf0602 0x1bdc1b889608603 0x2324497878e8fe3 0x18b425f80810852) (w 0x147428a84e10fde 0x1fc43f0800b0fbe 0x1bdc25284150f52 0x21d43f1830107ba)) (q (w 0x153c59187e48fe3 0x180430681270b4a 0x120c22e85670fde 0xdf41c384990212) (w 0x12943d483630d82 0x205c3f683dd0dee 0x120c66787f10fce 0xbc446e437d8dee))) (q (q (w 0x17ec46a865c870f 0x69c148828f1896 0x1f6c66982750052 0xc0c0b080fb0fc2) (w 0x129425f8081080e 0x2c3ef83dd0dee 0xc04337837d0fc2 0x1fc43f388170fda)) (q (w 0x24f4413445d8fb2 0xf7420a89390f1e 0xdf43f0800b0fbe 0x117622e84a50602) (w 0x117424cc4c70fc5 0xdf43f0800b0fbe 0x339c24c445d8602 0x2c3ef845d0fde))))))) (q (q (q (q (q (q (w 0x1054180837d0fc2 0x13646674301894a 0x117649d89a286fb 0x126634d87530071) (w 0x2022b3c93b0101 0x176c18086f79226 0x1dac24c86890bee 0x16bc2c087a90d36)) (q (w 0x108437b47538e16 0x160434485f70602 0x20237bc70b0b5e 0x10b421087f188ba) (w 0x27ac07d8cd6902f 0x103c3d486c10b8a 0x205c2f8845d0102 0x1a343f785810b5e))) (q (q (w 0x1f6438589a30dee 0x161c2b9445d8ea6 0x1c2c29b845d06a2 0x140c284808088bb) (w 0x161c29a87e68ae7 0x264237bc5810bde 0x1d4e4d187e3053e 0x18842d786f708b9)) (q (w 0xd8c517445d8e16 0x268c241845d08e6 0x1daa37bc9a30212 0x241425e476b8d36) (w 0x1f9a006c9a3001a 0x186429785350dee 0x16bc31085ef0c1a 0xbc43f744bd8b22)))) (q (q (q (w 0x1f8c2c881af0632 0x1b022f7c4bd05fa 0x10e4662842f1276 0x268c3d481630f1e) (w 0x12f417e87e30b22 0x102c08482328def 0x146420a84d90be2 0x2662119c9a30a3a)) (q (w 0x1b043c4842d06a2 0x1ea426c893b040e 0x268c1b984830b22 0x90417983f48817) (w 0x102c556851b14b6 0x1f9c11984a5095a 0x268c3f487db06e2 0x11740d787ef1436))) (q (q (w 0xbf43f186f70bde 0x164400687df097a 0x105c4d842338b5e 0x296c20a82410742) (w 0xdf45568c710a36 0x1fa43ed84830466 0x1fbc50d85ef1346 0x1f8c37b8591035e)) (q (w 0x343ef84bd05fa 0x204180841e801b 0x126434485f70bb6 0x12f400687d90d36) (w 0x18843d485af0b22 0x6be2528970801b 0x11ba119c07d16f9 0xfb2120c1090ae6))))) (q (q (q (q (w 0x29ba045c3530116 0x195429142f38c5e 0x1f8c14f843508fe 0x117451743539346) (w 0xdc43f3853106c6 0x3600687e51346 0x1f8c1da84f906a5 0x25fc43b43539346)) (q (w 0xa7c3a983530102 0xa7e4d187e308fe 0x237c334813507c5 0xb4c47c80810982) (w 0x29d417982310f52 0x142c3f7868d1346 0xdf2040c9a30fde 0xbc41df41358906))) (q (q (w 0x1d41d5814e86a7 0xac41a9878f010e 0x1e2416986e086fb 0x1e3c0438075168e) (w 0x1354045837d12ca 0xa7c2da842d0f52 0x29143ea40758102 0x120c120408188de)) (q (w 0x1d603a87f0853f 0x159c03a87a70fb1 0xa7c4d140759346 0x3603a83b5001a) (w 0x1d62eb850705e5 0x19e214fc58b0b31 0x124c45a437d8b9a 0x21cc44982990cb2)))) (q (q (q (w 0xc0429343ab8c6a 0xd3c22a43b58a56 0x11cc23786010ae6 0x43c21e847b06e6) (w 0xf8e07889f4869f 0x1adc120860117b5 0x1f94298856b06c6 0x1f9c3e580e1034e)) (q (w 0xd3c03e81730f12 0x2484084847d087a 0xfd6476811c8483 0x11f408482410892) (w 0x102e31884708483 0x15ca20bc0f50ea9 0x4dc506441f89a2 0x107c4678572826f))) (q (q (w 0x11c424d86ea883f 0x1e2404087d70d82 0x10f43d4834f06ae 0xd5c3eb4081883e) (w 0x20422c860108e2 0xeaa040c41f087a 0x9744a1445597be 0x306445f828d0522)) (q (w 0x1154271845509ba 0x49c07d81f90b4e 0x11c43f687e51126 0x18043118627094a) (w 0x1f8c040845b08ae 0x107c21e87e90fb6 0x3241e04081898e 0x10f436083570946)))))) (q (q (q (q (q (w 0x180c4b4847117c6 0x20422c84570c02 0x20620f843d0f52 0x11c422b835b0fad) (w 0x2045ed841f0c02 0x20604084d1087a 0x105a064c69f03fd 0x1b62040c081069e)) (q (w 0x7bc18c434f897e 0x105e04980b286b7 0x2ad2040c47b0101 0x1a34446441f8d2a) (w 0x116600687ec88ab 0x1c7a1f8c3f112f9 0x11ca0fec2a303fa 0x1804578438f871e))) (q (q (w 0x87466e445d8c0a 0x18ec439837d0366 0xd2a0d9c63509ca 0x13cc05f434b805e) (w 0x14d45c544938692 0x249a24cc58d0c52 0x82413f449b888e 0x82631481910aa2)) (q (w 0x9fa25ec6291715 0xb8e314819105c6 0x24aa283c51707d9 0x19dc10983fd091e) (w 0x193c52383150cf2 0x224c31a8b6107aa 0x122409045278576 0x123614c848c8243)))) (q (q (q (w 0x19322b3c05108d1 0xf54494456b8bf6 0x18d4449865b075a 0xff431a865d091e) (w 0x23321d6c8bf10e6 0x16440ee4573820e 0x5ec0ba81dd8b5e 0xc540f8865a82f7)) (q (w 0x87445a4599857a 0x8ac0d845cd90e6 0x1862bc841300c2 0x247a2edc12d02bd) (w 0x18ac07345ef8d2a 0x4de132813681cf 0x19b22fbc48b16c9 0x16c4d946278c56))) (q (q (w 0x19563468ada8c77 0x122334c5910d11 0x1a4416e404988fe 0x170626a85c085bb) (w 0x12a01cc69b0071 0x1654246404b81ea 0x12362cb882881eb 0xa82336c5851305)) (q (w 0x120c47a42a1880e 0x77e00381de8d13 0x3042348c43509dd 0x112c0d482030b4a) (w 0x18f2225c2bb068a 0x29a283c5b10a0e 0x293424a46b78d3e 0x258a24ac44d089e))))) (q (q (q (q (w 0x122c29246d98b2a 0x19d4375c4d90dc3 0x18d462a855b086a 0x113425584a50e9e) (w 0x1c7e2d283d28def 0x240433a860104a6 0x14d42ad800b0b02 0x25ac1e947538e42)) (q (w 0x70a352c6010d4a 0x8340ce870503de 0x337c2ba85770536 0x22fa14dc5a50bca) (w 0x65c63b85c5050a 0x11a4352829b0aa6 0xbc3c985ff118a 0x1d040148001006e))) (q (q (w 0xecc39f841b094a 0x1d4c26c84e5092a 0x2c2c086f7068a 0x14d42ad8537086a) (w 0x1d3c31a8c55000e 0x124c29240018e42 0x122c22684a5050b 0xd141a88059086a)) (q (w 0x168c28382848537 0x1f4453e877f06de 0xa6c21a848b1032 0x23a000c0590002) (w 0x4ac44a814d07d2 0xbc412183150562 0x246c14987a31006 0x37c2458103023e)))) (q (q (q (w 0x37e02c87d10efe 0x174c27e836f00c1 0xd4448b4061886a 0x1d3425e80de850b) (w 0x400585810a6a 0x37e47086748003 0x10d424a84a50dd6 0x18d462a866f0ab6)) (q (w 0x7e40d9429b8e42 0xa6c1d887cf04a6 0x156c29b80010e42 0x94c5aa844c8003) (w 0xa6e1d384ab0f9e 0x8400d833f0cf9 0x16040308a3b004a 0x600088a10016))) (q (q (w 0xa1431484cb0a0d 0x621a800106a2 0x18634986470ce1 0x1a7c35b849703a1) (w 0x122c2798524874f 0x41d8c4bb086a 0x315439084948003 0x12f625286e08927)) (q (w 0x4283c58710c5 0x12f22f2c0590016 0x124a25ec4d9086a 0x29c34989070c6a) (w 0x400584d9097a 0x29e2f285370536 0x30425983ef0ce9 0x29f41a28351089a))))))))) (q (q (q (q (q (q (q (q (w 0xa6c053846506c6 0x217c2f283b10a6e 0x1132000c001059a 0x12ac129829b0a7e) (w 0x454940a78016 0x2c4424a429b8016 0x37c26c8525094a 0x29c31a872118aa)) (q (w 0xa6c2ad84350016 0x216a06fc66f0916 0x2dc429143b18b12 0x17b45d283e706c6) (w 0x1bd42e886930dd2 0x112424583b101be 0x10d4005858100b2 0x13ba000c29b0002))) (q (q (w 0x8842bb40df9002 0xa6e3168613129e 0x17fa249c4250825 0x337a24acac10ea2) (w 0x6040e281f103de 0x337c0fa89328303 0x123c32e41ef857e 0x16441741f18c6e)) (q (w 0xfb2255c83d091f 0x1fda1f6c08d0b72 0x71225ec7f50002 0xd642aa44ef94f6) (w 0x3bc16345238b1a 0xa0c2cc897881df 0xa0e12f825d0bf6 0x14fe02c803b1061)))) (q (q (q (w 0xfdc36945b9907e 0xa3414182908bcb 0x2fa141c00705e2 0x17b63018647050a) (w 0x3a2338c50511e1 0x131c5db40e980fa 0x161c0d3887e8d4b 0x4600886c08da7)) (q (w 0x1b8609784bb0945 0x2da375c4831669 0x157c23240b7810a 0xbc425b838510c6) (w 0x21bc270800b0b02 0x2a25bc00110a2 0xb243f645078a0e 0xcc415887eb099e))) (q (q (w 0xb263e98823065a 0xf940f3c12d03cd 0xf419787390fd6 0x133c0f982b1019e) (w 0x15416482930fda 0xba417a893708ce 0x1f4c411886706ce 0x2144270800b0b02)) (q (w 0x200c283855b0002 0x2fa01ec86f096e 0x53428b812f0c7a 0xfbc1f284a502a2) (w 0x3074158884f0e72 0x7cc26780cf01a6 0xec441188670fda 0x161c431836705ea))))) (q (q (q (q (w 0x154656800b0b02 0x21bc2708467126e 0xeba05fc00110a2 0xec43e980bf0c52) (w 0x161c431836705d2 0x2144437800b0b02 0xf6000803d0d42 0x15d205fc19d1895)) (q (w 0x119426c85ed04b2 0x14d433e8bbb06c6 0x161c431862d0ba2 0x2c2c0803d0762) (w 0x46603e8118807b 0x7ce32385050d09 0x26ea12cc58f06f5 0x197c164c3e30c3a))) (q (q (w 0x13c2b34331824a 0xebe34a8a9c86f7 0x2d021d8c3711989 0x47a1f1ca7706c6) (w 0xcc631580f30662 0x3cc08e8c530231 0xd8c4a0839a81e7 0x3e4422843f08d2)) (q (w 0x44432f810906ae 0x3ce19880f301f6 0x3ca07cc50d054d 0x42442240f38912) (w 0xa9e0798837007a 0xcc6085848311e5 0x1ef41988c5d0efd 0xf442284830526)))) (q (q (q (w 0x218a1f2c0f3106e 0x464121816f0332 0x324408e87a300da 0xf9440182a701d6) (w 0x20dc01e88450906 0x160c54f40f381e6 0xa9e11e8b328233 0x47a1f2c435121d)) (q (w 0x48403b878901c2 0x48644d87df07ea 0x9d4078807d0249 0x226c18582950242) (w 0x9641cd40f18fbe 0x1f464d83010746 0x904083827506ae 0x4863ef85ef07ea))) (q (q (w 0x2b4212cc3010725 0x1f9c0ce845d07be 0x9d603681990392 0x15f458281890f69) (w 0xe4e0d381c719f2 0xe4c3f3858f075d 0x8dc121823b0fb2 0x19bc12087e10fb6)) (q (w 0x1f94385825904ea 0x2e422080e10f96 0x1f403b89b10f12 0x3863ef889b00da) (w 0x170a078c0f10fb1 0x2222105c20b07d6 0xeaa064c3b50192 0x173211dc4e10952)))))) (q (q (q (q (q (w 0xc0c20f424189c2 0x120c19885ac84b3 0x1cac1da42759362 0x1a020ffc69303fe) (w 0x94412543318a16 0x94630186808497 0x11bc1b9807f06e9 0xecc2d5825286e7)) (q (w 0x3d432e43758ede 0x260207ac635024e 0x1040cd4393810a 0x19bc34a856c8083) (w 0xdce24183728737 0x1fb443984d909d1 0x19621d5c0811346 0xf362588515079a))) (q (q (w 0x1faa1efc69b08f1 0x17cc18f83eb8d56 0xc8c1f543f58e26 0xd8c51887e48647) (w 0x163c09a85910fce 0xfd419185f10b02 0x22fc33c85c509b2 0x1fa43d48301070e)) (q (w 0xac432c81f90b4a 0x42425786350cba 0x1f7c1cd87ef0fda 0x81c3c441358fc6) (w 0xe1c33c84d9148a 0x120c08487e901d2 0x18d432e865903f2 0x1fbc09a87df095e)))) (q (q (q (w 0x1fb43ef87e30736 0x29c33a4135801a 0x161c31a872118aa 0x268c447803d09c2) (w 0xe6c3f781350fc2 0x29e3ef87e30fd2 0xd433e83630e51 0x113c22687e70fde)) (q (w 0x161c38584af17da 0x1f844d1888f007a 0x1f9a09ac7df0fb6 0x81e2c3870b187e) (w 0xc0606780fb0d11 0x15842fd8c6b13c1 0x1b4c14782ef07f2 0x113c1808c870522))) (q (q (w 0x1f7c25787d90fd2 0x142c56687e7034e 0x1f6409a87ef040e 0xc0617786ac840f) (w 0xa54103835304e9 0x29c22c87d9026a 0x38409040a78fc6 0x29c3f784491136)) (q (w 0x386053844901e2 0x3c604087210fc1 0x69c66981810d61 0x3c460c892b0766) (w 0x32b462782410fb6 0x18d427083cd10e6 0x2043f08bed0476 0x29c3f180e10fd2))))) (q (q (q (q (w 0x138430789008103 0x14d43f080e1008e 0x1c2c49087e706aa 0x1fb404085810b0e) (w 0x11e3f180a7001a 0x7fa040c5b10be1 0xed2053c047090e 0x43f084f70902)) (q (w 0x11c34980a70fbe 0x1f7c00087e0814f 0x38602384870902 0x3ec3eb80290505) (w 0x332c3f340f18fd2 0x3c4237836306e2 0x1fb4070804709f2 0x1f7c00087e1001a))) (q (q (w 0x3605387ef008e 0xbc402384350755 0x1f6405387ef001a 0x69c2c383e2801b) (w 0x13e43f040a785e2 0x17143d5812681e3 0x3840644121917e 0x326023800d0d3e)) (q (w 0x3243ef800101e1 0x3434f80e1076a 0x13fc274400d808e 0x4623f8010808f) (w 0xb64312876b0401 0x1eec16c869b0666 0x69c3a140c98526 0x38605d828f0bfe)))) (q (q (q (w 0xcaa078c19f09dd 0x26d441f41358526 0x4d609a800c8303 0x7fe31e83890cd1) (w 0x80631187c111fd 0x37a103c745107d 0x2bea06fc4350b1e 0x3211dc4b90992)) (q (w 0xf3c4ac427585b2 0x13c427d8afa8507 0x69c2b5867685b3 0x64413b432385e2) (w 0xcae17f82fb0b96 0x121c08386a50a91 0x121c47a8001105e 0xc2c000882f01da))) (q (q (w 0x424344433384ce 0xccc41e8c0b0713 0xe22199c2670616 0xcda1c4c2670616) (w 0xf441c4883d1472 0x34c257844d0352 0xe26424825701a2 0x69c3198bc110a9)) (q (w 0x1c1462584d901c2 0xbbc17584c50bce 0x10642dd8a3905d2 0x24cc019825710ae) (w 0x21245f6885d104a 0x15e02b85e681c3 0x386412838901c1 0x3821cdc03b091d))))))) (q (q (q (q (q (q (w 0xe6c42d83331816 0x20bc23e88f48757 0xccc60588250712 0xaec08482670616) (w 0xe2608385488667 0x7a456180f90ee9 0x584096812f0256 0x2141c487c302b2)) (q (w 0x2fb442e40f9810e 0xbec05287fb076b 0xa9406643cf8f86 0x2b0c0f48775087e) (w 0x56404b80950126 0x143456142a58f86 0xe2415243e3927a 0x4f404280830282))) (q (q (w 0x13f45614141810e 0x43c5ae42a589e6 0x14242818ac287d7 0xe6c5f6885a87eb) (w 0xa9442483f5107a 0x11761c4815a88b3 0xc2442e809508b2 0xbec05282a30ff6)) (q (w 0x2143e1813d0282 0x104a09ec083010e 0x8c403580ab8156 0x840b083770452) (w 0x5343ba812f021e 0x25409e80830eba 0x56a0a0c08707ea 0xfd40a0813f07d6)))) (q (q (q (w 0x50604a8083010e 0x2b0c42488bb0769 0x12fc263813f10b6 0x109c112413f89a6) (w 0x8d40568412844b 0xe22056c85d0bc2 0x17c05542a38106 0x1ac20080b480bf)) (q (w 0x8a4118822300be 0x4bc01082a302c2 0x4fc3ae814d0eea 0x25409e8083010e) (w 0x261a055c141107a 0x199c424413f897e 0x2ac1f182a510ba 0x2ae0438141107a))) (q (q (w 0x506052850d02bd 0x2fb441e813715c1 0x20f209bc12d02b6 0x217409b83f517da) (w 0x131c42d88490282 0x7a4096814d09a6 0x20c04287c30156 0x4f409f8ac3012e)) (q (w 0xe240ac40ab810e 0x4da0a0c12d026f 0x8d402e87750256 0x5040f4824d016a) (w 0x25c041840f0806 0x21c09e813f1586 0x21405587fb05f6 0xa8405a405d8f86))))) (q (q (q (q (w 0x4de3ba805b00ca 0x57c0b0824d0256 0x1fec17d805d0bb6 0x4fc56180970156) (w 0x20c04380850f86 0x1dd202ec0ed027a 0x56407c812b00e6 0xe2404383f5054a)) (q (w 0x37448440ab8106 0x2b0c0f48775093a 0x25c04a809302aa 0xe2404380850f86) (w 0xf3c05540f98106 0x16442d808501f2 0x17441782a51092 0x17604383f5107a))) (q (q (w 0x4ac12681371585 0x57c2ed8161025e 0xbec02e8083010e 0x272a055c7c3010a) (w 0xb2c3ba864b04ca 0x2540498ac303d2 0x1f0c17d80ab012e 0x2ae0418087010a)) (q (w 0x244413281471395 0x2b0c0f487750c96 0x1f0c04b80950126 0x1740418087010a) (w 0x212461a80ac81f3 0x19c032883d044a 0x2b0c3ba810f00b6 0x4bc09581e901f6)))) (q (q (q (w 0x3e40af85db02c2 0x20c04380850f86 0xe24035406780ba 0x88c02f80b50802) (w 0x2940f4899b0452 0xe24155405f8f86 0x1f0c052805f03c2 0x2b0c097845c80bf)) (q (w 0x174041808700be 0x17e04280670156 0x17c3ba812b08b9 0x128a02fc05d0106) (w 0xab415480cd0286 0x2b0c0f48775088e 0x25c04a809302a6 0x174033805f02ae))) (q (q (w 0x1f0c04280870106 0x19dc1fe8ae680bb 0xeac41e405f90e6 0x343fd885b0666) (w 0xac417082cb05a6 0x1f0c04a80dd0292 0x2b0a033c12b00ba 0x125c05983dd0806)) (q (w 0x1f0c0a4814b03fa 0x174033815b01ba 0x2172033c3890256 0x38441e850b17be) (w 0xac40a285a309b2 0xb84006809702ba 0x56404a82d310b6 0x52a035c7c30256)))))) (q (q (q (q (q (w 0x1741c4806b01ba 0x2b0a035c0670256 0x100c0a5849707ba 0x57c0ac80b3018a) (w 0x1fec1658095048e 0x4ac02e87c300d6 0x113c417406780ce 0x52425280cf01ca)) (q (w 0x1740958067029e 0x18ac08982c880bb 0x1ae12f88c280cf 0x24e27087210ce9) (w 0x2ae422803d106d 0x2b630486030e5d 0xbec17f85b302e1 0x13cc37040c5863e))) (q (q (w 0x21cc1e68c1881c3 0x236a072c63503de 0x3e632385011222 0x1db2087c2b714a5) (w 0xf445a94113894a 0x80c3308541026f 0x23ac069844d1862 0x115a09ec257095e)) (q (w 0x50625286570f1a 0x233a0a1c1091165 0x125c29641458986 0x441c41478a56) (w 0x45d5414b908e 0x7642e1414f95f6 0x516242814482af 0x56641f80011061)))) (q (q (q (w 0x27320adc7a10019 0x5c612487eb0596 0x20ea0c7c18f01dd 0x5ac2f941d993aa) (w 0x7861cd883c82d7 0x2d820fec49b0049 0x33c0a042238bf6 0x5060c389b90f66)) (q (w 0x1f12111c22304dd 0x55c2f841138226 0x164628803c82af 0x8c626d8466844b) (w 0xe7c2bc84050741 0x77e02981de846b 0xbc45fb894704e2 0x77c145424784ae))) (q (q (w 0xa420efc257051a 0x1ae003828d00d6 0x1022124c2bb0ae1 0x9b4126c007057e) (w 0xa8e0848a508543 0xa9606880d30499 0x922058c43f0161 0x28e433242a985e2)) (q (w 0xab612b80070ae2 0x25604a830702bd 0x25429482e10a75 0x14a20afc0e30256) (w 0xb2604a8149010a 0x248a17fc42b1671 0x19411a431f8036 0x1643fb405b80b6))))) (q (q (q (q (w 0x8418f40658fea 0x7f613281fc846b 0x99612b82a1051d 0xc02150c2bb1049) (w 0xb5c006430185d6 0xc7e5d3800c85af 0x2462199c109023d 0x1fac51f437781da)) (q (w 0xe6e286866a8713 0xa8e1b684830545 0x1c421b6c58f17e5 0xe1c16088731632) (w 0xd3c16d808e870f 0x2d82047c3b9027e 0x1a420ddc2bb0376 0x3dc00642db8b1e))) (q (q (w 0x17645c6868281ef 0xe7e28585bc869f 0x32075c0eb0019 0x180c4fc426384c6) (w 0x219c01d88328743 0xa4e149800c8757 0xed663e8565126d 0x321dcc8a50019)) (q (w 0x9f400643cf90f6 0x9ee13d800c84fb 0x3216ac2d50019 0x9dc006427f84fe) (w 0xf8e44a800c84ef 0x32071c0e30019 0x18ac00643eb8c4a 0x1006314800c87eb)))) (q (q (q (w 0x32130c2610019 0xb4400642cf859e 0x6460c8800c85a3 0xa520cac1950019) (w 0x99c0cb429584ce 0xb96172800c832f 0x32170c2e10019 0x2764006440393a6)) (q (w 0x10263b1800c880b 0x32207ca0f0019 0x2be400641e583ca 0x10ae3ca800c884f) (w 0x3222bc80d0019 0x2ec400644599452 0x1196473800c88bb 0x3223cc6b30019))) (q (q (w 0x21c4006448f965e 0x126e471800c892f 0x3224ec8e90019 0x1c0400640c7818e) (w 0x12c6436800c8947 0x3204cc0990019 0x5a400644b78a52 0x12e646c800c82d3)) (q (w 0x1242261c6270019 0xa04006449184ce 0x5e60bc800c8503 0x1a22163c2c70019) (w 0x39c00644c584ce 0x99e13386d881cf 0x32104c2090019 0x3cc00642e385c6)))))))) (q (q (q (q (q (q (q (w 0x3be077800c81e7 0x32064c0c90019 0xcac00644cf8d1e 0x63e0c7800c8657) (w 0x32033c0670019 0x126400644e9977a 0x57e0af800c8933 0x32164c2c90019)) (q (w 0x14d4291400d913e 0x2a634e80a889df 0x746252869f03a1 0xac43dd82930e25) (w 0x18d434f81d10cba 0x113a278c0a90156 0x13c449f84fb854a 0x18d40e8865d1082))) (q (q (w 0x13c641580a90156 0x132c4e281170299 0x13f42798afb0862 0x1fac196812d0d6e) (w 0xba43dd869f065e 0x74432e82b109e2 0x45e05480ab0c6a 0x74645b82a5038d)) (q (w 0x10c6420830b07f5 0x52c3dd82970711 0x7e421882b1022e 0x2a405584fb033e) (w 0x128a14bc8411056 0xa5c49f844f019e 0x45c0a5882b0f76 0x69c0c042978562)))) (q (q (q (w 0x196462686330516 0x52c05480ab052e 0x3ec21b4181822e 0xc0c400832e852f) (w 0x1a5c3dd81a7107e 0x10c615881170296 0x129421882970521 0x60608b814b0302)) (q (w 0x13fc14bc6d70711 0x3ec08b814b0f76 0x1d0c11f438985ae 0x19140d286b112f2) (w 0x209406980d10b76 0x10c612b893f0ac6 0xa440d380df107d 0x21040c084310712))) (q (q (w 0x2a4055880b0f76 0x37e08b814b1056 0x1eec0d38801107d 0x1fac32489ca8303) (w 0x6041c4c28f04aa 0x1a5c3dd82d7065e 0x37c17481170296 0x18e460e8b148863)) (q (w 0xa3c4bc81a5034e 0x34c06885bb0c8a 0x21042188257104a 0x20ac05480ab1016) (w 0xac40c0832e8863 0x1a5c06f82e90862 0xcbc1c481170296 0x1a5c3dd84310562))))) (q (q (q (q (w 0x37c17481170296 0x1a5c149832c8303 0x37c17481170296 0xb2c37e432f85ae) (w 0x1a1c12286d71102 0x1eec02684ff11ca 0x22a2122c0fb0d2e 0x34422784a5115e)) (q (w 0x45c0a5832f0a22 0x32ac46542cb9056 0x60419782450596 0x45c0a580df05d2) (w 0x12da06fc82b1016 0xeda0c0c2e11356 0xb3c13f42458256 0x25417042cb84c2))) (q (q (w 0x11ec43e40958592 0x7c425a42c9887a 0x28ba0f8c89319be 0x1a02167c28b0bfa) (w 0xcbe31786470a02 0xb3a01ec0590079 0x16c43a342cf834e 0x42c08e438986a2)) (q (w 0x16aa085c0770906 0xaec32e8b6107aa 0x10de0d389468863 0x112425780df1075) (w 0x12d648a811e8947 0x12bc4aa844b1239 0x13ce12a8b9e89e3 0x13ee10c821d127d)))) (q (q (q (w 0x75e0eb871b05f1 0x9ea1e4c2630791 0x1ccc3c144fd84c6 0x6541318507922a) (w 0x1004075827704f6 0x65448a42778562 0x5600a89148a13 0x1e0c27984ef107d)) (q (w 0x54267827d01f6 0x133c13e82630802 0x562848401002a 0x30a213ec0eb0ae5) (w 0x9f426744ef802a 0x22bc08f427d89de 0x9f43cc896501d6 0x141a00ac01504ee))) (q (q (w 0xb5c13182c7032a 0x1fdc20080eb079e 0x97c0804015802a 0xb3c326829100aa) (w 0x123436881a70b0e 0x20f213bc2f10dfe 0xac44cf858b0c8a 0x17442828a3f15f6)) (q (w 0x1a543dd841f1002 0x2bea13ec5ef0606 0x154393850503fe 0x209430b80bb1196) (w 0x17bc34a880b0562 0x2c4c41e81a712f6 0x4d413e883f0b0e 0x19c457d40558f76)))))) (q (q (q (q (q (w 0x8dc0e2817d0c7a 0x3ec41e8055147e 0x69c2c3897b1626 0xc0c2f7827d107e) (w 0x1563fb87bb026a 0xe8a13ec0ed0e29 0xbb411984890b22 0x8d21e7c3550f96)) (q (w 0x1f2c21f83dd0842 0xd561aa87ad079e 0xe8c1cc8077067d 0x9f61aa827c8733) (w 0x8d6220843f0469 0x14341aac60d15fd 0x107e3498996879f 0x10fe24b808315bd))) (q (q (w 0x1162220c4fb0ced 0x13e45da445989a2 0x4241b944ef8d32 0x7b449943738a16) (w 0xdd61f9837483db 0x222a1adc35b062d 0x30c2279c93f00a6 0x256c13f44fb8bf6)) (q (w 0x6a410f891c8a0f 0xf6210fc4af0576 0xf6639887710b9e 0x1952284c4cd09dd) (w 0x18bc604839f05a6 0x148e1b884108a2f 0x1102264c4c911ed 0xbc429342f785ee)))) (q (q (q (w 0x20e402c88468883 0x149e1b8894c80b3 0x190c1e1838915f5 0x188426685430c26) (w 0x122c1f243c38d32 0x17dc11d81d487cb 0x19c48a41d58d32 0x19e07b811f024a)) (q (w 0x7e429c823f070d 0x21040038893024e 0xc2c48e89950946 0x8ee1498015107a) (w 0xc7a11fc055108d 0xa4c44982b10912 0xc2c11f823b1056 0x5425284b08477))) (q (q (w 0x211211dc23b0526 0x19a064c23b0192 0x32441d8117090e 0x19e149830b047e) (w 0x3261f5827504f5 0x45e302861b04f5 0x1f1a11dc0eb0665 0x120c11d4275835a)) (q (w 0x63a033c0670526 0x98c064418f85aa 0x3ba064c29301c6 0x38c27e40ef832a) (w 0x9ee01981c28477 0x12da16ac91d0079 0xc7e39d8497170e 0x1dda1c3c1070e65))))) (q (q (q (q (w 0xe1c251c7750ef2 0xfc65188ac8963 0x98c25884490772 0xba40c8818f00ce) (w 0x5d414988990652 0x130c01d80f3058e 0xa4c0338a2b0962 0x17a42a743b9858e)) (q (w 0xcf444c832d0bd6 0xe1c20081910656 0x5d414981170772 0x328c41c432b858e) (w 0xba4549800b105a 0xe341cb8329166e 0x100408d811f1456 0x32411d810301e6))) (q (q (w 0x19c195801d01ce 0xa4c08b8169058e 0x19e1a387ea803b 0xa4c03381e50fd5) (w 0x63c07782fb1132 0xb1c0ba8293003a 0xb1c0ba8134803b 0xb1c0ba8281003a)) (q (w 0x228413a401d8526 0x32613e882c80cf 0x7607582d70039 0x962073c6451091) (w 0x2fbc63f40ef8a16 0x1efc400899f075e 0x18b418186830c8e 0x45e2c786950ba2)))) (q (q (q (w 0xcc208dc3551575 0x123209ac6410c5e 0x63e4c6816987fa 0x252a0f2c5fb12da) (w 0xa06279823b8066 0xa0c08c42939116 0x26bc0f841198b4e 0x19dc43985c90b8e)) (q (w 0x38c0a641f18c6a 0x1a6426442838256 0xb5e32088c0858f 0x1e0a17dc58f1881) (w 0x143a194c9a70906 0x24cc23989ad0562 0x15144bd85a501f6 0xca417d80c1034e))) (q (q (w 0xcfc4d387830686 0xedc1e083bd0682 0x1042194c775030e 0x10e437c432b867e) (w 0x30c1a989e0865b 0x33dc2be8a2f160a 0x1ddc19587870cda 0xca400e84050efa)) (q (w 0x69c23083350eb6 0x120c19680270b0e 0x3043ba8531067a 0xef41a1833f05f6) (w 0x1e1a060c3b70782 0x1a643be878106a6 0x9c060869b0d1a 0xcfc19e8483065a))))))) (q (q (q (q (w 0x30e31088b08183 0xcf417dc55904e9 0xcf2198c4610653 0x27c19e42ed85da) (w 0x43bb4347981e 0xcc61988783068e 0xcc43c3834505a9 0x6ca1a3c3290eee)) (q (w 0x169c03380930e42 0x1dfc40487f303f2 0x27c0bc85890076 0xcf41a2875b035a) (w 0xd1c3ba83310f0e 0x24e17680678652 0x161c3e382d50ab1 0xcf41a280930eee))) (q (q (w 0x9d2049c3310f0e 0xcf4033809306ca 0x1694067865280cf 0x152c06384a70402) (w 0x1a6c03387c90eea 0x24e04f877f0f6e 0x24e049803d05f5 0x3032063c03b0efd)) (q (w 0x188c063878308f6 0x24c1a0877f00ce 0x31c06089a8818f 0x24c1de83b70782) (w 0xd0c033877f0186 0x18bc08484f48127 0x31e01e83aa8183 0xb620bcc0f709d1)))) (q (q (q (w 0x5ec01c41b389ee 0x5ee2cd82668073 0x3200bc01700b9 0x315401e400d87ea) (w 0x806317839e80bb 0x1ea133c5950d85 0x17245c04017802e 0xb662cb892a80f7)) (q (w 0x57a176c59515cd 0xaec111415f8046 0xbee31a83fe8447 0x12194c019087d) (w 0x1c4654005830a 0x5060a081128663 0x9da02fc59500bd 0x49c3c0427784ba))) (q (w 0xcfc1a18c40867b 0x7e413343478b22 0x12bc4ae83cd0cb2 0x1df410e8ba118fe) (w 0x2f7c45a887317e2 0x18d41de83c1076e 0x3658126 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(2,32039744214494417124630546),(3,67),(5,6980034645),(6,990910679573217332),(7,16980386005),(8,8302034752147771941026),(9,1805979735667294212),(10,1031441974760751156),(11,125356137914468),(13,119860593524869),(14,1581108),(16,119860593524871),(18,119860593524883),(19,657604719426961424),(24,5838905351),(28,139103590424764),(29,16980287575),(30,8322211925),(31,139649050722388),(32,123709353435269),(33,9076811514592278274198),(34,98531291680774605307772950),(35,140202833780944),(36,127008694264004),(37,8449568142649289932933),(42,140202094542912),(43,3468379745207820918788),(44,1144053407936053374),(45,70126220915314025257164935),(46,67076048461901),(47,21104030036376312445122396703003492396),(48,140203236532443),(49,9371945897976021762183),(50,1139528367697559616),(51,108311694327940),(52,140203236565127),(53,477415648314703876),(56,79792683055667943508590596),(58,140204712845519),(61,572014334193737775),(64,8781695140107338227888),(69,1062970472298815621),(71,8080633277118218895492),(72,140754602934447),(73,80273342496892),(74,77077212084469148891095092),(76,9408979010358152020020),(78,38085074315868360040349718),(79,1573027),(81,12684009508),(82,140200551743650),(83,8191327264452576600129),(84,16980385985),(85,138552828133500),(86,9445836453763620503714),(87,139647976980564),(88,1098998720098902164),(91,11611021448),(94,85233771711774290562687034),(95,11207893011),(96,140202162667718),(97,139103590695108),(98,5192925802200968673062973970260130),(99,8322375767),(100,125909114552404),(101,1153061708313141438),(108,563003284902903825),(111,1013427578131193942),(112,137454054760658),(113,10000425012),(114,2576175536713696800435846708215861),(115,1026943866785726517),(116,14496743557),(117,1220660),(119,140203236450497),(120,57177960472612),(121,16912449588),(122,38388006873149258003284014),(123,14295408692),(124,77077138554231571340345476),(133,14429618311),(135,68725651234869),(137,65289853135172510507565109),(138,14647097636781151133702),(139,1148544913606451296),(140,563017030543646797),(141,9408911461311678439614),(144,77379812681405018283933758),(145,118761685713032),(147,69827377856604),(148,110016861721360227189096492),(154,1153061709319880919),(155,490947339595644932),(158,563003285440004149),(159,120410818969748),(160,65289853135174709732483125),(161,127008090284242),(162,123709353992340),(163,1153045214363582672),(165,1144038014773264510),(167,8302016735550037934284),(171,623993719446414914264226988207),(172,1035951623716372582),(173,77380587633839737316589620),(175,1148539960636350516),(180,4095636603756207259692),(181,77380034168461628520775712),(182,56631627399206),(183,15503909011),(184,990898032773185684),(185,127008023134358),(188,81922609545268),(189,105561505751093),(192,77077138351540447627845684),(197,454899300049502253),(198,10773348927599370608644),(199,314473645979548504753575411756),(200,125905692565556),(202,125905155432500),(203,94569074032693),(204,6912606216),(205,15101239492),(208,563005484933021741),(212,563009333223759925),(213,57181517258799),(214,1335399),(215,122610378350624),(216,11678310534),(217,1148541615004549206),(219,141304223744096),(221,563009331411722276),(223,1148556458813521959),(232,309517050192870463236485709832),(234,139103322161238),(235,38085074315869460088864812),(236,139103255052384),(237,918837137985609860),(238,139103590695076),(239,387356301359226901),(240,139103523487844),(241,57180443410439),(242,314467599985242747516731375660),(243,103366643581021),(244,102266259734690),(246,32988906004525),(247,69827377405997),(248,172884213733461341402508058399773213335614),(249,1153061708849963198),(251,32040297805993102333558828),(254,74357940935334443680751763),(255,1153047412446396454),(256,1153061706769203362),(257,563000534983155748),(259,9408979005958091751510),(260,70126147164345635039248436),(261,138554371768461),(263,1297089473603420220),(267,140203236565158),(269,1148556451766894631),(271,4612140935321771057205),(273,563009331411722260),(274,53332153114644),(278,67103352950410354069995654),(279,1252047979570151442),(280,53332421566486),(281,116009349562505),(282,117112150016204),(285,378322711207911430),(287,117656200593472),(288,572025878663061551),(290,923326994455773316),(291,4685860351023786663972),(292,68723839320117),(293,102266460979345),(294,37782842847449505079640068),(296,9445881518900643741918),(297,68726725238869),(300,140203236507841),(304,12550823988),(305,12013690932),(306,37782842811411361070989316),(307,4021840609816753848364),(314,1884323),(315,2576140874392190909347188177223724),(316,1436703261813415940),(317,216193674244063237),(318,1876181),(319,9002857882567748780084),(320,3099332256699642994709),(321,120958896726068),(322,134155922612429),(323,1819512527936544812),(329,378336457116655637),(330,12886417461),(331,9408839382824637448342),(333,631425288912419899384035377314),(334,36876259347876401184653356),(335,127008962699471),(336,68723839246356),(337,1761487),(338,37782842955540295122739221),(339,68723839180832),(340,69827377504309),(341,9371945894126522908814),(342,262469584863424211163059208196),(353,60480119693382),(354,1153061709319823535),(355,139103322087612),(356,140202162692303),(357,1098981124422664244),(358,6912925781),(359,57181517430846),(360,139100906020916),(361,139100905914530),(362,53332153114692),(363,9445881522748867059900),(364,33551455035463848864268334),(365,140203236532400),(366,9408979022453518377122),(368,103915527094324),(369,9335083923479846879284),(370,16980090932),(371,9445872513900344991932),(374,32946918338680239438708780),(377,1148557009174118615),(379,69827176079407),(381,572025876515356719),(382,139103590686896),(383,8560302679978654875781),(384,1751958533525987372),(398,9076901588234025877654),(399,9408776315384538136628),(401,69826371182657),(403,468430992672546863),(404,1148531714164826164),(405,8302003196159423725700),(406,118760544960657),(407,1153061708313092311),(408,387322213545590788),(409,118761685713044),(410,80273342496835),(411,3689691126247949647876),(412,8523726907),(413,9335043388883439091857),(414,76772176598353402007486556),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,69823915659893583939420292),(420,123709823844559),(421,1459212463857246217),(422,1459221259950268420),(423,77380661420849021664755887),(425,69825498456081),(426,1148548762098712766),(429,35738289020960),(432,1076487319165960318),(434,4361119201488574342248421892276309),(435,8560329651540653170750),(436,1468220762757849094),(437,1468229558850871302),(438,130857387614374),(441,140202162274449),(442,67793163348704680956152361997153353772),(443,14497259725),(444,1148555359436857534),(445,5838544903),(446,13503588686185123004494),(447,130857387475110),(448,1153060605781328048),(450,69825297104934),(452,134155788370125),(453,91817744515134),(455,74357535061933774001586313),(456,1148540514217754688),(457,114360820310158),(458,14429618321),(460,70125667467944820164673668),(461,1148531717184864401),(464,1130533264211607716),(467,15101288641),(468,1044953874564677768),(470,314474552821518694062750154812),(472,1044962121573073041),(473,15053020595190753755202),(474,4685936918815998197799),(475,923326993851793540),(477,1787976885251268612),(478,932334193106534532),(479,53330676531217),(480,986377388634980484),(481,1139536614907363414),(482,119860593524899),(484,959349193935314996),(485,1153061709118496958),(486,563017030140936269),(487,1148548762098589886),(489,1099008066954502340),(491,141302344679488),(492,970583075800442688314964295726),(493,9003056068993060839629),(495,9334921800491338252450),(496,68726725288027),(497,103363959160884),(498,2089185),(501,16980549684),(502,990906280989720749),(504,5839134799),(506,16443416628),(509,32038895677780574549164076),(512,16443547700),(513,972894631594852404),(516,1139514621251829812),(517,8523395679932775022742),(518,2150192940647449737105190322315308),(519,14429610036),(520,15101255878),(523,936845489248239751),(524,292768064666509349),(525,32040223973969267557703684),(526,12396648917279309037584),(527,140202833731774),(529,8560329700476303057032),(531,140204712501300),(533,1148557007630123060),(535,139103590523025),(536,110016861820443816769265708),(539,69825901109301),(541,37480611406061045989883948),(544,4686036000755170156597),(549,574473393843658247406673633301),(554,140204712829133),(555,990910129817288756),(556,118211795853364),(558,118207835955252),(559,9261364524272049627284),(561,14499618277375365972006),(562,140204712960052),(567,999917878962077846),(570,125909182636167),(572,7748326147773932134452),(582,4095636594410358423596),(583,118211795263540),(584,9372085527150213128245),(585,8781663611061588770958),(586,302088200883787141713769283634),(587,1148515222631358516),(588,127008962355252),(589,139103590686772),(590,140754468692020),(591,5213203264276220065956782671282351),(592,118761685901447),(593,8412670141005900578903),(597,1139536064413335652),(602,972878684514975830),(603,1148513574035144756),(604,1148557008703864884),(606,1013427578131185728),(610,968379483068465205),(615,963852242866847796),(630,866596112242166784197556568142),(631,139103322210519),(632,70126146709437536547643445),(633,4161183751),(637,563017579560869933),(643,604171565252566992884712636468),(644,16980386007),(651,9445881522748867141794),(656,5111704550177276009935982604419208),(657,15503990999),(659,1148544913673740498),(665,1044952225498579079),(670,9371945894126724235406),(671,139103656788055),(678,495455339551694897),(681,1062977070777794724),(683,140204712960188),(686,69823350824992),(689,6912720949),(695,7181492262),(696,35738289143861),(697,101165003055239),(701,563003285440143392),(702,7382818917),(703,14905446628855168466976),(713,57179235549189),(716,563017027993190445),(718,1148557008301646014),(719,747666814557536356),(720,9408870925062982385760),(721,123709890871443),(731,16980287650),(732,139103657705574),(733,68723033915437),(736,9445872489157440684194),(737,1135037413527748780),(743,1648386740299874350),(751,139103724937380),(753,9371990951015598104741),(754,69827377619015),(755,3468379745205874638852),(759,17114456257),(779,57177154953221),(783,963875880353570880),(797,10134560784),(798,15369609380),(799,16912310364),(802,6778486837),(806,69823350849574),(821,999912929481638033),(822,56631627194406),(824,140202430939286),(825,5838979091),(830,140203236565190),(831,14497022085),(835,1153061708313116862),(849,1751936540138848260),(851,1769950938648330244),(852,1787965337157812228),(854,1751958533056086060),(855,1823994134176776196),(856,1842008532686258180),(859,15101313217),(860,2535563671855448907461402672087084),(861,2072801),(862,234198726703366148),(863,38085074315869460290175015),(864,981902929958592674),(867,3252501),(869,3318037),(870,3350805),(873,6912786454),(874,3350807),(877,1153061706232332450),(878,37480611406062145702838309),(879,3318043),(883,105563250786368),(884,77380550686333686760734924),(885,127008492937366),(886,3350817),(887,14315123789751604518916),(888,1765480330074824750),(889,3252517),(893,1769972931565568044),(895,1783483730447679532),(897,1819512527466643500),(898,1842030525603495980),(899,9298131891834128990332),(900,15503843494),(902,9408695258289840373905),(911,1099005318040944749),(912,69827377684559),(914,3219781),(915,9445881505697040752710),(922,3285319),(923,3318087),(925,114360954527880),(926,14942340130748496445506),(930,140204712976574),(932,3318097),(933,9445881510652762488994),(939,1139538264443338916),(940,3318111),(941,80273342496875),(943,963850594338021462),(944,8523259951),(946,5192923327529889717900547305373858),(947,89618654216292),(949,1139536612759576738),(953,1769987775509184518),(954,1026900988382969956),(955,954843394345042004),(956,6778708053),(958,864771401797632064),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(965,135255434215631),(979,16980222145),(982,14765695172),(983,1148544913472413846),(984,9372080965826292457557),(986,311994440469399473598249353220),(988,9371513496330056687701),(998,68723839246372),(999,68725584339004),(1000,15503990919),(1006,567041827846159105529970335794),(1013,106115355779234),(1032,2150098844208105591415719610859524),(1033,1108005919353659542),(1034,121510330744965),(1036,15369773189),(1037,60480052568102),(1038,436899747094700064),(1039,9445804950009323200717),(1040,1139544861982810300),(1042,4026966036),(1050,563017030409134125),(1057,8781713156155114905767),(1068,31435797930627402039730182),(1072,436900846203306001),(1076,139654957015166),(1081,69827377741886),(1084,140754468741342),(1088,131401304367238),(1089,1153060609606852813),(1090,1153061708313116883),(1091,8254898198),(1093,4161183766),(1096,6912647190),(1097,69827377725500),(1099,116558367064148),(1102,887268507200053349),(1105,311992929939422362203222278210),(1107,1824013929413140486),(1109,73753035317191154867552389),(1110,14563410004),(1114,69827377872990),(1115,3557064724),(1116,127008694296791),(1118,55528558739492),(1119,69827377872958),(1123,69827176415297),(1128,1153060608197230779),(1129,1148553159339679906),(1131,262470492037476332793191841836),(1133,968383332164452484),(1136,17046528094),(1141,563000534983155732),(1142,9999908916),(1143,1044953874564694152),(1144,122060489080982),(1148,140754468577468),(1149,118761551667347),(1150,16039862373),(1153,468430992873914404),(1156,7748474768760792842387),(1157,69825498669118),(1158,139104194699489),(1162,10134519894),(1164,118761551667348),(1165,118757323341969),(1166,68725986992196),(1174,9445881522749001547998),(1176,168797668373308220064587326551530859020294),(1177,4026966052),(1178,1098999269652971668),(1179,69825498636358),(1181,16980336855),(1182,17114554581),(1183,4161183782),(1186,468429890140897318),(1188,1153052362061512877),(1190,1148541614467727558),(1191,1148555905367113890),(1192,1148544913673797847),(1193,125351507066933),(1195,140204712960220),(1198,563017030140862524),(1199,495453140528119846),(1202,53330676514833),(1207,1148553160883396798),(1209,68726725025851),(1210,1044958823105216708),(1211,12818104342),(1212,32038969451238373051219972),(1213,3557081110),(1222,69827176546369),(1223,135802438254779),(1225,234199826416320516),(1226,68726255427661),(1231,1153052362061488304),(1234,1139536064882180192),(1236,9335034403677772824780),(1243,118759605043216),(1244,4612172464368527310884),(1246,1148544912331382946),(1249,2576128491969815615467284274446402),(1250,1153045214162190541),(1251,9076870067985174544455),(1259,1108016365720846502),(1262,9408852906269715513494),(1263,127008962699430),(1264,1405098050492722724388712990868787924119683110),(1265,562985691710398512),(1273,609136323133309965396133789758),(1275,77380661402821425928437922),(1280,37480611392548597437677612),(1281,60480119693410),(1292,53332421550148),(1294,140204712845502),(1295,1153061709319692478),(1296,9445881522747390746814),(1298,999903580948406407),(1299,140204712845505),(1303,57181517660230),(1304,57181517684806),(1307,8523227183),(1308,5838880775),(1310,57177826041861),(1311,140200686092464),(1312,792728651904958600),(1314,122060287959175),(1317,38085074315869460290191404),(1322,9408965508355497582782),(1331,486445941138825221),(1338,1148557008100319422),(1339,572014334193483841),(1343,68725181653069),(1344,68725651152941),(1346,68725651284027),(1349,1004420927289540672),(1350,468430992672219143),(1352,1148556459484610662),(1353,15436906601),(1354,3837386691975785865248),(1355,1135029716073300092),(1356,12818202662),(1360,468429892825489444),(1364,6778429460),(1368,141295700901952),(1373,140203236540631),(1374,572025876515348512),(1379,127008023158934),(1382,140203236507863),(1384,140203236311206),(1401,1819512527936503857),(1405,981902380337037398),(1408,69825297129494),(1410,6913040463),(1414,113809185407112),(1415,58281029312565),(1417,6913040437),(1420,122408425186410819356295234),(1421,1004420928631717972),(1423,118757189099655),(1424,1004420928095387712),(1425,6913040454),(1429,9261373532570748764310),(1437,57181517250596),(1439,10133946406),(1442,990904630581035153),(1443,114360954527884),(1447,3837386693622905561120),(1453,1148538315999994054),(1455,1148553160413692102),(1458,140752589619407),(1460,572014334193623105),(1462,122604070322238),(1465,140754602959063),(1467,1044961020786016365),(1473,118759605043335),(1475,936845491127328904),(1480,101165137272965),(1481,35737685041172),(1483,563000535318634528),(1486,52232909922324),(1492,8188084277),(1498,1153045214564942039),(1499,120960776315013),(1501,1148545463832297679),(1503,4094124070),(1504,1148555359436914878),(1505,17614360195767043513140630773060124676),(1506,1153061709118496990),(1514,118757323341833),(1516,140204713099439),(1519,69827377741889),(1520,69823350931504),(1526,572025878663061569),(1528,8523595835),(1530,69823350849558),(1531,69823350874134),(1532,562985691106394148),(1535,112711754195080),(1539,2597141),(1543,15101239489),(1545,8560329700476370673800),(1547,1148545463832068262),(1554,170161456337575601869779096912309474443270),(1555,563017029805056045),(1556,101165137297553),(1559,563000534983090213),(1566,68723436593188),(1567,140203236565207),(1572,631423777755100336306609701014),(1573,5838782483),(1574,68726725247027),(1575,572025879535558743),(1576,68725986992148),(1578,68727664713805),(1584,123155436830816),(1585,3210030734989714432004),(1587,9408852905719624155286),(1588,140752589668557),(1589,563017029805154349),(1591,2576128491667288936085707345477676),(1599,1008926177124515936),(1604,60480119693334),(1605,55528894382100),(1614,1022421581635739802),(1616,68723436593172),(1617,572025878663061566),(1619,9445881521099197178046),(1621,5704687621),(1622,6308945939),(1635,122058542735495),(1638,3173137246292539392004),(1641,6912925703),(1642,122604069830694),(1647,69827377856572),(1651,572010485164728400),(1654,4161232934),(1655,572024229798355023),(1658,468429890946179080),(1659,468429893161099269),(1660,56631627538439),(1662,8188084243),(1671,119989724911368731862810647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19640fc8c5505d9 0x12bc4ae8cef09ba 0x25d2176c6350a6e 0xbb41b2438788fe) (w 0x1e1429b8093066a 0x16441c38c7f068e 0xef41e08067067e 0xbb613e8777076e)) (q (w 0x153c1b2c5a51899 0x22440d38401051e 0x18bc285847701f6 0x31fc25782ed0f02) (w 0x1e1413e8777070e 0xcfc0338343068e 0xef41e083b70682 0x65a176c0930b22))) (q (q (w 0x8162aa854f040a 0xd1e3fd827d0fe9 0x1e0a1c3c62d16bd 0xcfc1a0800b0182) (w 0xcfc1c387850b0e 0x2c4c20140c18686 0x1ddc13e84890eea 0x19c1c387850182)) (q (w 0x30619f83410686 0x1dd458981430f09 0x1e0c23e843d04fa 0x66e033819a8287) (w 0xe3613e8b130ee9 0xe5e0bb87090789 0xe643c0841519cd 0x12fc2c783970182)))) (q (q (q (w 0x12243d68919094a 0x6c21cbc0ed00ce 0xe5c3c243998452 0x50c0cd8787071a) (w 0xd04244845a8287 0xfd400e80f7013e 0xcaa0a1c0670286 0x128c3c1801d013e)) (q (w 0x9a0cdc1430a6e 0x120c3c0832d06a6 0x1e0c0cd87870182 0x50c03385370946) (w 0x743be809f067e 0x169433e833c804f 0x16042c3854f0f0a 0x1e0c3c3800b095e))) (q (q (w 0x1dd420082ed029e 0xedc1e083bd004e 0x24c00e809f067e 0x50c3bb834300ce) (w 0x1e043b380c0804f 0x1bfc1dd8782813f 0x34c06882ed04ca 0x31440ba817d0ec2)) (q (w 0xafc15b85a50aa6 0x161c04f8893024e 0x19c3ad83350b02 0x1ddc2578775004e) (w 0x49a04fc0930286 0x9d43b3858b16ee 0x1e0c1768175035a 0x19c257809f0016))))) (q (q (q (q (w 0x1dd40a187770126 0x5dc4ef8274813f 0x1e1c000878305da 0x50c3bb8775013e) (w 0x19c0248274813f 0x27c29b84a30f06 0x128c3c1832b0286 0x1260a1809f0a6e)) (q (w 0x994033c04f0661 0x34c068820303a2 0x1243c384af089e 0x14dc2c481870946) (w 0x1ddc049875b013e 0x2162013c0270286 0x8640f2404983c6 0x24e146829104ba))) (q (q (w 0x27e1f081271145 0xbc44c688350125 0xfd413f40938c6a 0x190c16f82e68183) (w 0x50e25781a881a7 0x2eda0bac295023d 0x12fc07c4177902a 0x3e6164817716b6)) (q (w 0x3b448c893d18fd 0x41c08180268337 0x162415d81128207 0x44e0988908820f) (w 0x2952098cbd50391 0x28bc2e285fd1532 0x17ca0d4c1a70586 0x178c0cb41ad91fa)))) (q (q (q (w 0xd442c883a883c7 0x69c66a80a683cb 0x212408c81f08407 0x213440782f10192) (w 0x764428800b0c6a 0x9f442441f188c2 0x1fe400e8b130433 0x161c005882d03e2)) (q (w 0xadc3398c2483e3 0x95c31a8bf105ea 0xb0e17883ac84eb 0x19640f482b103cd) (w 0x82402f820d05f6 0xecc12a825d0e0a 0x166407584e5092a 0x743fc82f1118e))) (q (q (w 0x14dc42687bf101e 0x1740f8884b0a6a 0x1c8400585810c6a 0x11840ec88510192) (w 0x2ea413a81f680bf 0x17c0f782f70062 0x213440785370e42 0x76442881f10c6a)) (q (w 0x31bc2f3405f88c2 0x2aa40c38a671542 0x18d417b85890cb2 0x212440781ef109a) (w 0x11840ec885100be 0x169c637837c83cf 0x7de382877b0c6a 0x196435c8a3903cd)))))) (q (q (q (q (q (w 0x17c424884d03ee 0x18d417b825703de 0x76442881f1101e 0x764428872108c2) (w 0x13cc61241e788c2 0xbd415b84e70ce6 0x203c12b81e717e2 0x7644288635109a)) (q (w 0x169c16c41e788c2 0x18d44c681d312e6 0x263417d848c83a7 0x7de17886350b32) (w 0x139c31a85990919 0x9c04d8c7e8413 0x4b40f48089011a 0xa0c0a8814d025e))) (q (q (w 0x18c1bf40898f7e 0x4ac0a98027198e 0xfa40ed40638556 0x18c0ae81490612) (w 0x1ac40b380290142 0x49c2d383b30dda 0x3fc1558089094a 0x28dc049831901f6)) (q (w 0xac40758209041a 0x139c2e281d303ee 0x263433984d909ca 0x743fc82f1118e) (w 0x212c02f884903ce 0x203c337863503e2 0x11840ec8851109a 0x20b43bc884880bf)))) (q (q (q (w 0x95413f80c10802 0x2122031c19f0516 0x64411c819f117a 0xbbc03184b702fa) (w 0x83402f88530f7e 0x8343df80eb05c2 0x226177857080c7 0x18f45dd896f18fd)) (q (w 0x212442585350ba2 0x16042c4858702fa 0x322046c1c90386 0xaec04440c98016) (w 0x76442887f900c6 0x206c424406388c2 0x20b2044c27d1096 0x8544258089059a))) (q (q (w 0x214c0318117043a 0x45c429408980be 0x59e031811780be 0x59c42581a3127d) (w 0x18e0448063003a 0x22601b8035116d 0x292c499823b1049 0x646456811c82cf)) (q (w 0x22dc41282b70009 0x11a41fb84668347 0x28e42dd816683a7 0x17c42682570ac6) (w 0x161c005830b00c6 0x214408b884b003a 0x74448846103b2 0x41a08bc1171096))))) (q (q (q (q (w 0x214408b87f9115a 0x864416846103b2 0x9a414e4167905a 0x76e32887cd02fe) (w 0x76c0dd89730009 0x2124225844d0966 0x3442c085890b0e 0x18c42681670016)) (q (w 0x76442881170ff2 0x8a44b7416788c2 0xe240d8878b18fe 0x174410b853500d2) (w 0x212442584010c5a 0x17c42985890b0e 0x36c00986c88377 0x59c0dd80c88027))) (q (q (w 0x312c30b87b48193 0x33e40d3857d160a 0x6ec031805f101e 0x76e064884902ce) (w 0xdec1488cf5050d 0x1b1436586a301fe 0x271a06dcc4b01b6 0x136423482e906aa)) (q (w 0x4c65680fd0ce6 0x18b406d819d034a 0x151c29789d68027 0x62430b8035033a) (w 0x212c31685d10026 0x2c064884903b6 0x213440781670376 0x45c3fc805f10a6)))) (q (q (q (w 0x214c30983868027 0x67456840c980be 0x3245e082e90522 0x11a4233836309b2) (w 0x66a064c05f10a6 0x36e41688ad0e12 0x90c3cd88ad1235 0x62406d819d117a)) (q (w 0x1e6c121813081b7 0x33b2098c8ad1236 0x59e11e8af3050e 0x25e20cdc0fb0261) (w 0xa2410782b5057a 0x36c35186e30336 0x32407d80fd01fe 0x214c426880f1096))) (q (q (w 0x11840ec885100be 0x2c08b87f901d6 0x1dcc3b840c98376 0x312c09885cf18c2) (w 0x33e40d3857d160a 0x18c02f880f0192 0x2c08b87f901d6 0x69c2d0405f8376)) (q (w 0x17c10c40c9833a 0x17e0dd800b105a 0x32840c383d504cd 0x9cc5c9822311d6) (w 0x18c009805f0576 0x76442881170ff2 0x3bc425401388c2 0x30a02fc8530ff2))))))) (q (q (q (q (q (q (w 0x1efc46940638a6a 0x18bc46940c38c5e 0x7643df842a81b7 0xf741a740ef90a2) (w 0x16d416b86630812 0x212a07fc3eb0c82 0x28845e282e90ac6 0x45e32081d90a02)) (q (w 0x23e444182b101cd 0x1904077811718fe 0x39e42881d900ea 0x962077c5d10269) (w 0x1d9401c4117952e 0x4c63b5858b0b5e 0x9a09ac1a712bd 0x6e00d8021004a))) (q (q (w 0x9a010c0a90fe9 0x942012c81908ea 0x252414d419b8c02 0x64c1ae83a08377) (w 0x221463341938b7e 0xa441b185c501f6 0x13dc0d38727026a 0x6400f802683b7)) (q (w 0x187c3fa40198046 0x8e009883a803f 0x6a0f3c2e903bd 0x19c400d41f197fe) (w 0x214434680e683ef 0x7ce0f9801a81cf 0x28fa104c0970035 0x171452a420f8562)))) (q (q (q (w 0x10d4349852a842b 0x20f210cc47f09ee 0xaec01e80ab0aae 0xe6c00d42238562) (w 0x2f6416942518ce2 0x24cc0be87570c1a 0x96600c85570562 0x141a134c439063d)) (q (w 0x154c2a883450c36 0x6a139c5a50802 0xac413942758a02 0xa0e2e0801a84e7) (w 0xbfc222805b0681 0x22e41b8852713ba 0x64c122405b88fe 0x19c44a7801b02ba))) (q (q (w 0x3ec1748a971782 0x64e337897b127e 0x19bc4018ab101dd 0x3fc197801a81df) (w 0x1c3a122c0750d1a 0x25da14dc2c10de6 0x142c3d7835501f6 0x17441b68abb033a)) (q (w 0xa4c18086c4853b 0x1a1206bc03301ae 0xba407d83631656 0x18bc2b188910e4e) (w 0xaae51387fc8527 0x11bc30a83630351 0x113a0d4c62f08e2 0x45440842cd81a2))))) (q (q (q (q (w 0xb4e31c895c822b 0x43c37f42df856e 0x43e00382cd0d52 0x7a40e2817d0595) (w 0x852173c19d0452 0x69c1488c8905d2 0x42424181a8842b 0xbde54b868685db)) (q (w 0x9fa17dc99318a1 0x18544a642ff863a 0x13dc369821506c6 0x11fc27b81a901f6) (w 0x4bc04a41a98b0e 0x9740eb42158a0a 0x642184c291051e 0x343a0c8c1c900da))) (q (q (w 0x2894013431d8512 0x12b41a6432b912e 0xb3412d84511916 0x2aa001c00301a2) (w 0x1d1442d4207840e 0x212212dc5891526 0x161c2c4884b187e 0xcd61ed8080865b)) (q (w 0x6a0d0c2bd0341 0x36c3fe433d8712 0xcc43918002867f 0x15bc0e2817f0602) (w 0x66444881a7009e 0x287443140039956 0x64c2d888428663 0x162c00d860307b6)))) (q (q (q (w 0x6fc14f8069042e 0x216c4b78bc106aa 0xcc42e88745152e 0xba400c866f0006) (w 0x219a0c9c62f08c2 0x3444bc41bf943a 0x1c55489450316 0x64c068c2571956)) (q (w 0x62e17481bf05d6 0x161c12d8c3f0661 0x1d407f82748327 0x3fe317868d14ea) (w 0x640c9818b01e6 0xf44133418b85d2 0x87c0a1891d0b76 0xc04377414384ae))) (q (q (w 0x64c15e8c2e8327 0x6640d381c5005a 0x12bc094891c837f 0x14641ba851c8253) (w 0x1da4094830f0af6 0xbac00383010e0a 0x193c257863f05de 0x125c5ff8250843f)) (q (w 0xde413ac79f0212 0x18cc0fa81cb00da 0xaf463589650cc2 0xba400c81bf043e) (w 0x50c32784af0c7e 0x6fe17582ef0316 0x14c40b6866d13c1 0x5b60d3857d160a)))))) (q (q (q (q (q (w 0x3540e5800900e1 0x24743308a3d0a82 0x1ad4257844f0636 0x33f406a40098d8a) (w 0x18dc5ce85390b26 0xfcc46b809f1432 0x2418785190a3a 0xbbc17583010d8a)) (q (w 0x1c32784af0c7e 0x6fc0d08009932a 0x62c0a184af08c2 0x1e7a038c2eb05de) (w 0x17441b6409f86e6 0x2ec147819d013e 0xd3439686cd01aa 0x19842fd803507a2))) (q (q (w 0x31ac4b28c51123a 0x161c2c4821f057a 0x62c257814300e2 0x1c617782eb0032) (w 0x64a001c5870005 0xbbc17586fb0de2 0x19b4232883c8317 0x71401680030316)) (q (w 0x21042c38199034e 0x19bc01e82070156 0x87a001c07105d2 0xbac17781430012) (w 0x67438640098016 0x7d424b81c5096e 0xaf44b286610f32 0x64005800903d6)))) (q (q (q (w 0x50c257807105d2 0x2617582ef0006 0x67441f82171079 0x35405d828f03a6) (w 0x106c1a6872d0d9a 0x19842fd803507a2 0x31ac628891d0f9e 0x161c2c4821f057a)) (q (w 0x12bc0a1863f0012 0xbbc03880030c9e 0x287c401400385d6 0x643378ab101b6) (w 0x2601e805505d2 0x32ac03340718006 0x9ac22740db859a 0x25ec06d81c3027a))) (q (q (w 0xb7c16685bb12f2 0x18fc0038cab04ae 0x4da06dc64f095e 0x113c48e8661147a) (w 0xa6c0c6418b895e 0x18fc35f81c5031b 0x62c14c864f095e 0x164c51e84528317)) (q (w 0x150407881d68343 0x247433085fb0c72 0x12bc327863f0cba 0x97c05d828e837f) (w 0xb0460380d48397 0xa6435f8c510396 0x193c31f818b037e 0x62e25781a101b6))))) (q (q (q (q (w 0x19841e8827905f1 0x12bc0d081bf923a 0x13b210fc1cd039e 0x1d641a683a514fe) (w 0xbe438b871d0e4a 0x94e0fc8253089a 0x73c25781a1043e 0x16a44dc421f839a)) (q (w 0x12bc0c5821f0306 0x198401a81368307 0x62e2578c51123a 0x31320c6c5890319) (w 0x19c147844d026e 0x6340e18c510396 0x193c257863f0d7e 0x16240c5829901b6))) (q (q (w 0xbc0e140678306 0xac13d402f806e 0xfec0cf802f08a6 0x18fc0c5829900ce) (w 0x162406d864f095e 0x19bc0df402b8306 0x19bc1298589095e 0x73c2c48461095e)) (q (w 0xd448e402f839a 0xac017803798a2 0xc33784610306 0xa5c3fe402b80e2) (w 0x29fc28a84d91782 0x28e4147833701f6 0x312c32c8c4d0c66 0x62c35f81370562)))) (q (q (q (w 0x18fc17480190cde 0x16242c3864f095e 0x89416a80350016 0xdac2fd8a38805f) (w 0xd340e9846900ba 0x1c6439287350776 0x73417c87170e36 0x162401a802f039e)) (q (w 0x2c11282d50b0e 0xc038802b00aa 0x212a001c0070cde 0x1a2c5e085c51406) (w 0x99a015c6330bf2 0x17632e865b0966 0x2340e2802d0325 0xba442484310192))) (q (q (w 0x19e42683010ed2 0x1c642585d10235 0x142c0158067160a 0xc17480e70c5e) (w 0x1ae405e88d6811b 0x1c337808d09d6 0x1d6436f82ef05d6 0x19c4ca884d050e)) (q (w 0x20ec317850b0056 0xcb4174800301ce 0xc00980031076 0x7d406481c480cf) (w 0xac41a865b1092 0x2c41d862f0a16 0x8a046c0e7057a 0x16244258849187e)))))))) (q (q (q (q (q (q (q (w 0x23403340bd8b0e 0x2c41d80c30ff2 0xe1748003017a 0x1a143238c690035) (w 0x107c349862f09ee 0x2360fd819680cf 0xf2c16d858f0375 0x32621a86930ba2)) (q (w 0x218a06dc4a51769 0xa84055411b8352 0xb45e183c30326 0x71402885fd107a) (w 0x69c39385690afa 0x17142e881590332 0x19c42084ff0196 0x146003869305d2))) (q (q (w 0x180c0d4838910a9 0x6c34385d10c26 0x18bc20f86850c8e 0x1a4c000805509ee) (w 0x1974127820e80cf 0x27dc2be80db0ffa 0x17442e286330032 0x13dc31786850d0e)) (q (w 0x19c349800100aa 0x1a1c2e8811b00cf 0x14402a859d09ee 0xba400186930002) (w 0x184c323833c80a3 0x16c3428a930c06 0x1a4c00c862f09ee 0x562065c581083e)))) (q (q (q (w 0x642c380cb0192 0x18bc27b89f68193 0x5fc25b40cb8d26 0x1d2c0ac81a7038a) (w 0x7ac06584ff0122 0xc34980c900a2 0x86a001c01905d2 0x95c49f81df1916)) (q (w 0xcc2028c00b01e6 0x1443a280ff0ac6 0xbea065c0030032 0x12bc0d08199009e) (w 0x1e4039802681b7 0x1ebc3cf8275081e 0x68403580fb01b6 0x641df84af0c7e))) (q (q (w 0xc5406582bb0c9e 0x3ec62440cb8006 0xb3c14885c506c6 0x3fe31781a7026a) (w 0x142c00180cb00e2 0x3fc548868680e3 0x2ac428580cb94ea 0xb344bc411b8cde)) (q (w 0x18fc003893f05be 0x1ff20bfc64f095e 0x5fc3d78183803a 0x18fc0d0806b01f6) (w 0x19bc07f805f095e 0xc038811b0c9e 0x158c0bf805e80e3 0x30c3fc40ff9956))))) (q (q (q (q (w 0x1c628580708237 0x135c0a983dd0725 0x171409a809e831b 0x190400c82f3178a) (w 0x64e1df850b0d1a 0x5440a482150319 0x1e7c052808501d6 0x1a41cc418d8032)) (q (w 0x1ebc0c641a9842e 0x14415d83bf01b6 0xc18a82b10326 0x684035850b01f6) (w 0x64c02884af0c7e 0xbfa028c00300e2 0xd8c07d825502fa 0xb3c148828b038a))) (q (q (w 0x212a0c6c0eb034e 0x39c15d818d159a 0xc31783150562 0x218a028c50b00a2) (w 0x3ba0c6c5630556 0x6342e8892d022e 0x3be3378ab10c5e 0x1ff417985c50269)) (q (w 0x3ca08bc01d01e6 0x3bc08b85d1048a 0x3be285862f0032 0x1ebc08bc3030ff9) (w 0x3ec00180ef01b6 0x36c1818a8a81b7 0x3fc31f81a100d6 0x19bc077864f095e)))) (q (q (q (w 0x46c02880710006 0xacc068405180a2 0x127436d801a80e3 0x23e441e8071084e) (w 0x210400c868d0aae 0x15400183150562 0xf8c3af40718016 0x602068cbff010e)) (q (w 0x34426b8251060e 0x3ac035821501f6 0x12bc15d81a1092e 0xac43cc80710156) (w 0x20ec4208315077e 0xc00c805100aa 0x6410040518016 0xae407980710d1a))) (q (q (w 0x7ac0018315057a 0x3bc02a407180a2 0x95c2dd40d18016 0x19740fc865881b7) (w 0x142c5e0818281df 0xa2c0d380a500aa 0x36c07785fb0c66 0xc00c80d1095e)) (q (w 0x2c038805103d6 0x2c03880550236 0x21e2038c21900a3 0x3be34982c70366) (w 0x17142e8813502b1 0x5f4075827e81ff 0x69c14581c504aa 0x53c309878a8237)))))) (q (q (q (q (q (w 0x5643168061178a 0x1a4c634819b0236 0xac407780ab13c6 0x1c407f800b062a) (w 0x14427f800300a2 0x13dc03380ca80c3 0x19e349800b00aa 0x76c0338951022d)) (q (w 0x18402a84f70006 0x14602886930016 0x9a2030cc3f04b5 0x27c3cf822300fe) (w 0x19e2c485870032 0x6e423081df116d 0xc542c4893f0446 0xe52038c0510006))) (q (q (w 0x30fc2c4879d01d6 0x313462a82668197 0xa2c10685fb01df 0x85c034819d0362) (w 0x1e7424b801681ff 0x3fa00bc5890032 0x2ac5df84af057a 0x5c10b8557033a)) (q (w 0xac403380710196 0x16240018315077e 0x218a00bc051017a 0x22dc15882a50072) (w 0x2a4c49f81b91266 0x1ff400e858710be 0x5c02885870006 0xa9416e80aa8073)))) (q (q (q (w 0x22dc3fd83710c0a 0x167c60b85771266 0x24fc0ce81b9042e 0x160400180190cde) (w 0x5c02885890b0e 0x19e01c85d10c5a 0x30fc038c01d0ff5 0xd9414540cb8b12)) (q (w 0x85c200819d07a6 0xc0c2f781f281ff 0x1fec4de8695022f 0xb54257834501fe) (w 0x19c0658055007a 0x2f400b80390c5a 0x1442c480030032 0x161c5b981588007))) (q (q (w 0x5e00180510d26 0x16c01cc1a91079 0xc00080c9002e 0x6402885810b12) (w 0x29d40d789568007 0xc4c2bd841c802f 0x1ab43a487690252 0x1462578a850e06)) (q (w 0x9a02dc42b01e5 0x5745c8804d0256 0x1bfc54b87a3022a 0xc342b780fb002e) (w 0x224417482eb0622 0x1c3378563034e 0xc11e82390486 0x5e18582951956))))) (q (q (q (q (w 0x218c34686210a2d 0x102200bc019002e 0x18bc2ab82450bb2 0x6400b80f300cf) (w 0x3262858292802f 0x215419881e71551 0x217a064c00b0192 0x16542cb88570a9a)) (q (w 0x218c587885a81ff 0xc07f80c90d1a 0x5e00c801700b6 0x209407d80cf1851) (w 0xac418582951122 0x90c3cc855708ca 0x1dc202dc00b0006 0x15f429885cf08c6))) (q (q (w 0x69c02d883d160a 0x5c41f88410156 0x19bc11c823d01ce 0x34200bc00b0006) (w 0x75a004c0170012 0xb7c0bf82110286 0x2a04327863f1956 0x27c41f4017895e)) (q (w 0x90c11c805102da 0x193c31f800b0032 0x19bc00184af1502 0x17ec12e80ee80b7) (w 0x75c52582d2813f 0x69c0d5809f0516 0x12bc540864f0c7e 0x3be00c833e8193)))) (q (q (q (w 0x3bc0d5816d0191 0x12bc31f805b00aa 0x193c00580030cde 0x174285802a80b7) (w 0x18bc17482eb061a 0x27a015c7f9047a 0xa2c1fc825d0d72 0x1c0158135059e)) (q (w 0x8f40d581a7109a 0x30c0d5816d0ff2 0x16c426884b1076 0xc337800b0012) (w 0x155c05180668013 0xae01e8863107e 0x2a04121823900a1 0xac0778051895e))) (q (q (w 0x217c00c81c11526 0x16e00185870b12 0xd409b8c4d0515 0x15411282d5005e) (w 0x2a04028805b005f 0x2f442f802b095e 0x16240de81c11526 0xc00c80090b0e)) (q (w 0x6c30183348013 0x1d1454b896f1782 0x162c29a81a9053e 0x18b400182370cde) (w 0x5aa015c0090ba2 0x6c2b885b50626 0xbcc19782e909b2 0x1a3403a8745048a))))))) (q (q (q (q (q (q (w 0x16e2e8862d046e 0x1914554830d03bd 0x16c42d80f300bb 0x2400180190056) (w 0x17425c402b8016 0x81c05581a90956 0x156c00180190056 0xbda015c00b0012)) (q (w 0x34402a82e90e8a 0x1744337802b1562 0xae073800b0012 0xdc06a80bb00d5) (w 0x1d2420e831118a2 0x1bfc38189950d8e 0x90c11c8051150a 0x12bc540864f0c7e))) (q (q (w 0xdc14e8054806f 0x24001866f002e 0xec200bc02b0016 0x1e6c015c58f0872) (w 0x19bc02f80030486 0x24005883b0ab6 0x16c42d4017802e 0x81a02ac019187e)) (q (w 0x32a01cc55b0072 0x18402a82e9127e 0x1624004803d0072 0xe60018017037a) (w 0x15649f82111495 0x62c02a80cb005d 0x12bc31f8a8100a2 0x2433780390c9e)))) (q (q (q (w 0xc00b81bd0b12 0xe1f28017017a 0xbb2004c9650f2d 0x20c4001866f1636) (w 0x164412c40178006 0xc4198b0f105e 0xb5c09d801a805f 0x29436d8261055e)) (q (w 0x109c1f5815b0812 0x19043468091005e 0xe600188310032 0x1f3406d80d70541) (w 0x90c037819880a3 0x574095832b0f2e 0x15fa02dc029112e 0x10e45c3405d82ce))) (q (q (w 0xc643cb823700fe 0x16c17480a5077e 0x64153805d0d5e 0x69c62588071066) (w 0x7c202dc00319a6 0x290202fc32900f2 0x9c052815300e6 0x25410a805f0656)) (q (w 0x1e5c24b815f01d6 0x20dc028805b02c6 0x312c41980190072 0x20ac4168831034e) (w 0x2201cc003002e 0x6b415882d10496 0x11941f5882f05ae 0x6434685b5005e))))) (q (q (q (q (w 0x262168003105a 0x17425483f10e79 0x69c15385190a36 0x1e5c03f831e805f) (w 0x20dc028802f02c6 0x6c1e3842d0012 0xe426c85050a1a 0x5c41581a71896)) (q (w 0x201c41980191062 0x122004c003105a 0x2c6c4964017830e 0x1744316866f0d1a) (w 0x1da43198430805f 0x106417483011782 0x1f3415d80db030e 0x20cc01788370a16))) (q (q (w 0xa0a017c0090006 0xb1418285050a1a 0x643468745125a 0x85a01cc5d10c5a) (w 0x61441782ad017e 0x1f3415d80db030e 0xbc4158039106e 0xbe00480031066)) (q (w 0xc0048acd1055 0xc337882b1636 0x1cf426f88608073 0xa1c37f831d0462) (w 0xefc06c82b505de 0x126153824312ca 0x1cc17080850a41 0x9c18380a5163e)))) (q (q (q (w 0x125c0af805f0656 0x1460758019042a 0x142024c1630091 0x522028c0190972) (w 0x2cc170817902aa 0x10cc0438b47082e 0x144282850d0036 0x20dc0248797092e)) (q (w 0x6401780390972 0xc41688071066 0x202004c3e50012 0x8844b7801b085a) (w 0x18b42c081a90362 0xdbc03482170ba2 0x20c42c4882f0cfa 0x2600180090b0e))) (q (q (w 0x7da017c08b032d 0x20bc07d81ff0bde 0x158c587889105d2 0x1fd434a8833003a) (w 0x69c2c380030012 0x6a01cc0031062 0x191c00c85ef137a 0x1fd434a8303194e)) (q (w 0xc01c85d10012 0x236c47d86c08007 0xb2423d817701f2 0x18bc23d846d0032) (w 0x262858003087a 0xe65ff82090169 0x2632028c4290035 0x1a9a02dc59b0b2e)))))) (q (q (q (q (q (w 0x77c36784530112 0x95c00384f3045e 0x1b74138405d859a 0x84c246406184de) (w 0x18f41f6802e80d3 0x3a4013402f86a2 0x382037c10b00d7 0x10e22180430c16)) (q (w 0x1d63fc84af1005 0x12bc41840798fea 0x1ec441c408190c6 0x134425f801a810b) (w 0xadc15f86fe810f 0x22e409801a8113 0x1022048c01903d1 0x641de40958032))) (q (q (w 0x28e00c89bc813f 0x125a052c0190fd5 0x6404c40b38032 0x2d600c833a8133) (w 0x24d205dc0190b6d 0x6411940bd8032 0x30e00c876a817f 0x92a064c01907bd)) (q (w 0x6400840cb8032 0x31600c80c48023 0x2b2068c01902e1 0x6418f40ad8032) (w 0x39e00c86da81ab 0xb9a077c0190261 0x6403340f98032 0x18f403e81e28033)))) (q (q (q (w 0x27a033c59103ca 0xdbc1ce409f8942 0x456301845e81ff 0x9b2023c435008d) (w 0x95c07e8bf1000a 0x17bc04380d081fb 0x9f442d40d1947e 0x4c613e885c8253)) (q (w 0x1fda09ac5b910c5 0x8441b40a98152 0x2a605488448043 0x4de4328009107d) (w 0x4ee2cb8c4f1099 0x50e40280090fed 0x52641d800910a5 0x2f820a9c2f103bd))) (q (q (w 0xa320aac2b903da 0x95c17a8c3d0502 0x13cc0a9823a82b3 0xbc45fb82a11266) (w 0x171440f41538576 0x2a6054883a82b7 0x57e42e80091079 0x59e5dd85dd079d)) (q (w 0x21020b5c17d0bbd 0xc02c40c7818e 0x401d802082db 0x5a010c1d90152) (w 0x216c00d82b1078e 0xf413e85ef01a2 0x20e200bc003127a 0x24f400d40a98006))))) (q (q (q (q (w 0x13ec61340d182ce 0x8d4070801a82cf 0x12140a28349022a 0x10c00840e1898e) (w 0x10e06f87f68023 0x37e095810d0459 0x43601181d51089 0x45606e81330299)) (q (w 0x4ce23e843d0815 0x9bc136803300ad 0xa8c045403384ae 0x38202bc4830212) (w 0x516011808b81da 0x270a0b8c0bb1089 0x224c439859507aa 0xbc415d800719be))) (q (q (w 0x5fe1da838482f3 0x1e5a008c4f90021 0x48a0c0c7f506a6 0x3742624183852a) (w 0x1f403b8027020a 0xe2203ec4830306 0x42402b81730c0e 0x27ca06ec5350c62)) (q (w 0x1bac0b984d90c32 0x24fc445819d01f6 0x23a082c3710c62 0x5dc076801b1236) (w 0x2c4c42d408f86ee 0x23c03e417790c6 0x60e15181090906 0x29140ae8139004d)))) (q (q (q (w 0x180430685031156 0x164417480570036 0x218c0bb856300ce 0xa8c08484830012) (w 0x24ec3d3801a830b 0x3120c5c2a300fa 0xe0c0ae81230642 0x11bc01382050272)) (q (w 0x183428188ab148a 0x164402b801b0c02 0x424241800900ce 0x20ba033c2a300fa) (w 0x31612b8c511916 0xc9410583e702a1 0x1714216899f0be2 0x184445a801b071e))) (q (q (w 0x33405284d90a06 0x1114095811301be 0x19c15180e9004e 0x474085891b0666) (w 0x33c084848300fa 0x60c0c58185018a 0x2c4c42440a580ce 0x29603380a51096)) (q (w 0x2194589806702bd 0x19e0048461014a 0x1d840828c5100c1 0x2aa4424815f105e) (w 0x2b1c185846104ae 0x2437584d911c2 0x163403e811d019e 0x4240b980bf11de))))))))) (q (q (q (q (q (q (q (q (w 0x15c1b8848302de 0x1042030c0670c62 0x42424180610022 0x4d458981e08023) (w 0x5c2030c01102ee 0x19fc38340678022 0x1224033803b01da 0x24c445b4067852a)) (q (w 0x2fc465680051266 0x440638a3909c2 0x5c403ec76104ae 0x29600884490616) (w 0x2114052801710dd 0x5e033801101da 0x29400b803b047d 0x5e033830b0022))) (q (q (w 0x5e00b80110289 0x2e43af804b0f05 0x20f40be857301ae 0x259432289330f32) (w 0x1fdc07682bb0542 0x36c0bd84490022 0x25ec0da80448097 0x8ec39b84df1122)) (q (w 0xa845fc82870066 0x28e406d82490576 0x1b9c0ba403384ae 0x3b414a84890cfe) (w 0x5ec14a804b0066 0x12d2019c449002e 0x41c41e87dd06be 0x443fb80ed0576)))) (q (q (q (w 0x9a022c257090e 0x2e45c181250082 0xbbc1758933000a 0x121c12482bb01da) (w 0x1b9a002c0110046 0x121c08f81250082 0xa54022800501da 0xcc011801702f6)) (q (w 0x56465040058022 0x2bec1f7837c8067 0xac42d3813f1632 0x20f458986450282) (w 0x1c244827d06ee 0x1dc4381863501da 0x1d8422480330df6 0x8fc06d80111082))) (q (q (w 0x392020c30b0022 0xa24118846b0bca 0x1bfc0d186a90c2e 0x138409d8033195a) (w 0x36c00387611946 0x11612b8a390a22 0x24f424483770035 0x19e098804b8bde)) (q (w 0x21942448709011d 0x28f40ce8237147e 0x292c07d83bb127e 0x3c41588089013a) (w 0x61c58986451552 0x36c12b800700ce 0x11241858041008a 0x10413e89528083))))) (q (q (q (q (w 0x10460780228083 0x1600b80050022 0x10dc123816b0b71 0x44415800300b2) (w 0x158c1748380802f 0x1a6c06180ef026a 0x44055801700ca 0x2bec64e878a802f)) (q (w 0x324069812d131e 0xba43d3869b015a 0x91c15881df00ca 0x7840c386451552) (w 0x164415801700c2 0x1400880ab0006 0x12341fc89368083 0x10dc1788bf10cf6))) (q (q (w 0x2c03e84e102aa 0x2ac02c87610082 0x4400280230006 0x7441358c508083) (w 0x25e4087897b009e 0x32ac3b08893059a 0x20ac42384af05be 0x36c00180071082)) (q (w 0x4400280230082 0x2c022883880b3 0xc011804100b2 0x432020c011000a) (w 0x10dc2dc84910022 0x52c28880ab0042 0x4400280030082 0x52c0a980428043)))) (q (q (q (w 0x4400280030082 0x56c45a40458042 0x2d942c884d9029e 0x144445683a70d6e) (w 0x1a7c00880030296 0x2d944e2814e80b3 0x4445683a7086a 0x5e425e869f0a22)) (q (w 0x52c01080450016 0x1400180410a22 0x9f441e40058022 0x8600285890022) (w 0xd1c24683ef011d 0x110406d803301f6 0x11242c3800708ce 0x90462784e10912))) (q (q (w 0x162405d81290042 0x3b44db4021800a 0xc2c15d829512ca 0x162424480bb0252) (w 0x28c08b4033800a 0x112401983470d2a 0x162401081310c5a 0x514002827d1526)) (q (w 0x5e00b80218022 0x65c07e81eb0875 0x2fc423382f106b2 0x13841b380630bbe) (w 0x31c2c08761002e 0x5b40028587026a 0x5e00880210156 0x20642ef808d05f9)))))) (q (q (q (q (q (w 0x2ac09a80170046 0x8400285870022 0x90451c810e802f 0x20412b81ef1956) (w 0x20c441f886510be 0xc32780050b0e 0x17c2019c0110042 0x8dc00d8881080e)) (q (w 0x70c47881610142 0x3ec02784d902ca 0x1b941e383cd0af6 0x16941338265009a) (w 0x1bec17482a504d6 0x113c09382cd021e 0x18d40f7876100ba 0x4f465584af05be))) (q (q (w 0x2104415884709e2 0xc00285890b02 0xba020c0110042 0x4bc00d85b1085a) (w 0xac409384a5029a 0x3f413383ef019e 0x119c1e6848d0346 0x13846278cad17e2)) (q (w 0x4ec31a81ef0ec2 0x144400285870b12 0x3fa017c0170082 0x23c40b0801b080e) (w 0x70c28a806d09b2 0x1541e38a7f05d2 0xcdc13580fb127e 0x28e404e824d068a)))) (q (q (q (w 0x8940b382cd04ae 0x13c409e8cab05aa 0xbc41c808510d6 0x16242c080330082) (w 0x193c0108003000a 0x402c402f802e 0x52c1548043097a 0x4400b802f0046)) (q (w 0x43a00bc0210006 0xc40118241095e 0x465580ab03de 0x215c0f0883d10ba) (w 0x142c48017105e 0x1600880210006 0x80a008c4d9014d 0xb44468401785e2))) (q (q (w 0x141e44021800a 0x3545ff8050805f 0x40c017802700e6 0x24f407b80b300be) (w 0x1243cf8031800a 0xce003885f10ca 0x157455e818f17bd 0x27c04340418c6a)) (q (w 0x1421e800d081e 0x10e1398126801b 0x46178801110e5 0x15a022c5871675) (w 0x1360ee863d0c1a 0x120c075840f00dd 0x1ce202ac0050212 0x2a341b481010daa))))) (q (q (q (q (w 0xa442e3856104be 0x69c1918a770c9a 0x14439d405785e2 0xb9407580b5168a) (w 0x12bc0904051800a 0x1428880f30d42 0x13641c5870880b3 0x2454022853d026a)) (q (w 0xb2c11b808302fa 0x24401c8b0d012e 0x10bc05b882115f6 0xc423840101d6) (w 0x2542d7864f04fa 0x1403f84390e76 0xbc42c8843900b2 0xc42383530f32))) (q (q (w 0x15413e882b0616 0x1e4021895c808b 0x18d4288827d0fea 0x740a14043800a) (w 0x2efc2064059800a 0x10c0fc817d038a 0x25742c381a7024e 0x1fd43ff87fd00f2)) (q (w 0x1644288801d01ba 0x3cc002863504fa 0x1172021c00500b2 0x2c8452280270272) (w 0x71c03681e50036 0xa8c026817d032a 0x120c3fe8587034e 0x10c002801d01ba)))) (q (q (q (w 0x1400e87f68087 0x10e0228043009b 0x2da4022c3670a7d 0x161c022405985e2) (w 0x2ac178859100b2 0x11613e846117da 0x221c0e988a7050d 0x318c23482bd1472)) (q (w 0xd432c8661189a 0x21941e982250b4a 0x2c2268587068a 0x20e443587b901e6) (w 0x1c200804502da 0x10c13e800308c2 0xd1438f4035800a 0x161c22681270ffa))) (q (q (w 0xc402801f0802 0x14443fa8075007a 0x9f4230801d00ca 0xd601a8043000a) (w 0x20ac008c4810021 0x126c079858716d2 0x9f400e87f50152 0x9f401a882d000a)) (q (w 0x2442ea890c8087 0x126407986990042 0xac408a4045800a 0x6f43848be1029e) (w 0x2db4292405d833a 0x1fd417888ad086a 0x20b40548635003a 0x17e01a800504fa))))))) (q (q (q (q (q (q (w 0x884249851f0be9 0xdbc38481b10456 0x6c2e984250fa2 0x20b402f84cb0976) (w 0x9f4418858b006a 0x20b40218831008a 0x9fa021c03504fa 0x1407b4045800a)) (q (w 0x18600280e280bf 0xfaa031c00504c5 0x141fa4067800a 0x1be002840080db) (w 0x23b2039c00505c9 0x142074075800a 0x1f6002842680f3 0x2802040c00508ad))) (q (q (w 0x1423c4083800a 0x21e002848e810b 0x264a044c0050d79 0x1404c408d800a) (w 0x25600282e2811f 0x3ca04bc00501e9 0x142674099800a 0x27e0028498813b)) (q (w 0xb2a050c00501d5 0x1400a40a3800a 0x76002801c802b 0x62052c0050181) (w 0x140384019800a 0x29e002811a80e3 0x1162056c00501f1 0x1401b40b3800a)))) (q (q (q (w 0x18404a8090800b 0x5a01bc22700c6 0x10c01e810d0906 0xdc0124061806a) (w 0x8401bc2fd121a 0x1843fc83d7012b 0x26401a801d021a 0x214a030c043007a)) (q (w 0xf40868019006e 0x26401a81b70042 0x52200cc0610086 0x743fc8483002e) (w 0x5e01a80230026 0x9da010c0790049 0x17242e3864d0b32 0x12f431a82f10646))) (q (q (w 0xc2b780010296 0x9f400e8025834e 0x10c00c80170042 0x212c06e8022802f) (w 0x25200cc017006a 0xf41e180990d32 0xaf40b440238132 0xeb443988bf056a)) (q (w 0x860108018806b 0xac40e2817d0089 0xd41d68239033e 0x12ec02e403785e2) (w 0x52c0ce87090036 0x9c00e84bd0006 0x2cfc08e40458fa2 0x21202ec48b05e2))))) (q (q (q (q (w 0x183c02e81110256 0x7425e80030296 0x1763e88027013a 0x111c0a3849f0a49) (w 0x7f400d85a30122 0x193c13e805d0f16 0xa1404f8535002a 0x18c245843500de)) (q (w 0x1143e88819004e 0x2740138063006e 0x1bc3e882851032 0xc0a58023000e) (w 0x210413e801d097a 0x10c0008021107e 0x211a00ac0170032 0x4c0a440178006))) (q (q (w 0x21c23d800c8033 0x20c40158180801b 0x54417858900ae 0xd5c0814021801a) (w 0x163c21c891b0746 0x1e6402f848900fe 0x162402b883f06a6 0x844158015107a)) (q (w 0xd8c59187fc8043 0x424590846f0266 0x1fd43fb80b308fa 0x8600a80210ff6) (w 0x8441d800d1059 0x8616c8338801b 0xa440e4804f0119 0xd4227819f147a)))) (q (q (q (w 0xbc402d84af000a 0x12b440e400580ae 0x2d1409789a88047 0x113c2528709029a) (w 0x69c67b808d107e 0xe142fc8053033a 0x162417886791602 0x11241a98799107a)) (q (w 0x284006883b0fee 0xae00a807300aa 0x8c04180570041 0x202c18b855d06b6) (w 0x1624178890b1082 0x142010c015107a 0x23c433589a909aa 0x135426089a88047))) (q (q (w 0x1cec05680b50e12 0x20fc0338439016e 0x19c41e8589014e 0x2d201bc01500e6) (w 0x10e439d80390982 0x2242274039846e 0xa44014825f034a 0xbc407d810317ea)) (q (w 0xe401b80228053 0x144c01480a100fe 0xac26c84e30042 0xd4c3cc82f10132) (w 0x3441d87f70892 0x1624002402180aa 0x1fdc41e880b0042 0x5402a883b001a)))))) (q (q (q (q (q (w 0xbc40bf4005803a 0x14270846100ca 0x1401d8098801b 0x1642c781348043) (w 0x2ac2558589001a 0xf401087f508c2 0x12006c015000a 0x1b405e402197da)) (q (w 0x87404b84a500be 0x8427088b510e6 0x7a011c00d000a 0x7e00a87fb0b12) (w 0x118400680230042 0x216a006c01d000a 0x2f2010c01503c2 0x340094023894a))) (q (q (w 0x26942774005800a 0x20f400280150a22 0x3600a885b002a 0x4400684610041) (w 0x540388005107a 0x342918854801b 0x3600a883d000a 0x20ba008c58716d1)) (q (w 0x3400280010116 0x9dc326400d802a 0xff42cb81a700f6 0x20d41788873117e) (w 0x4e00686350b12 0x5f402f82550149 0xac40cf81c50c9a 0x1041d680350626)))) (q (q (q (w 0x22fc2cb88350026 0x3c04c86350b12 0x34003800505e2 0x2642848004801f) (w 0x4e0028511021a 0x1934016804f1999 0x8e40cf81c9038a 0xbc401280350126)) (q (w 0x4c1858007000a 0x20ac006858900b6 0x1ff2007c00f00aa 0x10441b18a310a46) (w 0x14026800d0b12 0x12007c00f003a 0x1aec05540138116 0x3c23080050026))) (q (q (w 0x67c03a81908043 0x139c15a806901f6 0xb0c4c68093006a 0x144400882f117be) (w 0x18d441a80050002 0x20cc006800f0b12 0x1400080070026 0x240a000c00f0042)) (q (w 0x1abc0c481c70696 0x1638287030e5a 0x1184009801d003d 0x23a000c001001e) (w 0x39c269801b0a0a 0x3622a868d00fa 0x5a007c00107b1 0x1bec007401180aa))))) (q (q (q (q (w 0x2a145a78a95001f 0x227404040138a62 0x17ca00bc4a50cae 0x4434401f8b86) (w 0x211c00b80128043 0x21ac024896502c6 0x21740d3866d0b12 0x7a009c0150002)) (q (w 0x1e9403f80cb016e 0xddc2be85c50026 0x122400e880510ba 0x1ba2009c001002a) (w 0x4c432858f06c2 0x28c058801b0842 0x8404c86a106ee 0x2bc00e848900da))) (q (q (w 0x1c4298839007e 0x262009c001002a 0x2a2006c013001a 0x136c39e40178002) (w 0x36428c8b97050e 0x12941f783bf02c6 0xc405e801b0f3a 0x12240af89190162)) (q (w 0x1c42b87fb00be 0x76000801500da 0x3e17782eb001d 0xefc07d891b0f31) (w 0x69c336800f0522 0x3e2c488410a62 0x14cc0d8822102ad 0x4dc2c7870906de)))) (q (q (q (w 0xfbc21085d7001e 0x122405883770036 0x17c327806d0286 0x2600080150012) (w 0x69c14883270611 0xbc035400f8002 0x104c04d800f01f6 0x1b4058801b0722)) (q (w 0x3e244837700be 0x47403b802f004d 0x7e244805f01d2 0xbac2fd81190009) (w 0x3ec148828f05de 0x6c210800f003e 0x1b424480b106ee 0x19b42b7853100be))) (q (q (w 0x171467c81a71896 0x161451883630afa 0x5c00e8009000e 0x124011863e800b) (w 0x3e02f864f00da 0x14cc0d8822901a1 0x1ff42c7870906de 0xddc00d8421001e)) (q (w 0x17c03684890162 0x18ec2c78c12801f 0x6c210801f0066 0xddc02f806d0162) (w 0x108a00fc0010912 0x1ff43c8858f00fe 0x2c41bb801b003e 0x3c02f806d0912)))))))) (q (q (w 0x1c00480050b12 0x5c0068017003a 0x12c00080190026 0x382002c013002e) (w 0x1e0008005015e 0x5c00380470009 0x42003c449000b 0x1442e85890016)) (w 0xc00a8001000e 0xe 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h27 h28 h41 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1340,(R u76 Z2256 76),Z3258⟩,⟨(R (R Z534 u12 12) u15 15),Z1588,Z2420,Z3522⟩,⟨(R u20 Z895 20),(R u100 Z1847 100),Z2647,Z3867⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2977 121)⟩,⟨Z353,(R Z1470 u157 157),(R u101 Z2317 101),(R Z3313 u124 124)⟩,⟨(R u76 Z615 76),Z1639,Z2472,Z3613⟩,⟨(R u20 Z942 20),(R u100 Z1869 100),(R u101 (R u85 Z2745 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1196,(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨(R u1 Z417 1),(R Z1521 u14 14),(R u78 Z2365 78),Z3384⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1703 65) 101),Z2560,Z3666⟩,⟨(R u20 Z1002 20),(R u101 Z1898 101),Z2799,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z489 76),(R u78 Z1543 78),Z2388,Z3449⟩,⟨(R (R u79 Z775 79) u80 80),Z1763,Z2606,Z3767⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2852,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨(R u78 Z290 78),(R u27 Z1358 27),(R u100 (R u76 Z2264 76) 100),Z3262⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1601 u91 91),(R u79 Z2426 79),Z3547⟩,⟨(R u20 Z899 20),(R u100 Z1851 100),(R u60 (R u20 Z2662 20) 60),Z3872⟩⟩,⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R u121 Z2981 121)⟩,⟨(R Z377 u136 136),(R u85 Z1484 85),Z2332,Z3321⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1653 u80 80),(R Z2485 u80 80),Z3637⟩,⟨(R u20 Z946 20),(R u37 Z1878 37),Z2771,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1217 120),Z2117,(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),Z1527,Z2369,Z3417⟩,⟨(R (R u78 Z718 78) u80 80),Z1732,(R (R Z2567 u58 58) u178 178),Z3694⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1906 37),Z2824,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3208⟩,⟨(R u78 (R u76 Z496 76) 78),Z1553,(R Z2406 u15 15),Z3472⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R Z1787 u36 36),(R (R Z2616 u59 59) u179 179),Z3810⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u120 Z2900 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4086,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3294⟩,⟨(R u76 Z599 76),Z1614,Z2435,Z3603⟩,⟨Z927,(R u100 Z1855 100),(R u120 (R u100 Z2685 100) 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4117,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1170 85),(R u120 Z2051 120),(R u121 Z3039 121)⟩,⟨(R Z401 u80 80),Z1500,Z2343,Z3327⟩,⟨(R u78 Z650 78),(R Z1657 u80 80),(R u57 Z2490 57),Z3644⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1885 37),(R u120 Z2791 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4139,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1224 120),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3166⟩,⟨Z469,Z1533,(R u78 Z2373 78),Z3425⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1750 100),Z2589,Z3746⟩,⟨(R u21 Z1049 21),(R u37 Z1911 37),(R u120 Z2837 120),Z4013⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2219,Z3227⟩,⟨(R u76 Z500 76),(R u27 Z1560 27),Z2411,Z3489⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),Z2627,Z3820⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u120 Z2908 120),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),Z2026,(R u121 Z2942 121)⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),(R u101 Z2307 101),(R u120 Z3304 120)⟩,⟨(R u76 Z611 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3609⟩,⟨(R Z932 u84 84),(R u100 Z1865 100),(R u37 (R u21 Z2719 21) 37),Z3908⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4123,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u20 Z1187 20),(R u120 (R u100 Z2056 100) 120),(R u57 Z3112 57)⟩,⟨Z406,Z1511,Z2358,Z3353⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),Z2547,Z3651⟩,⟨(R u20 Z993 20),(R u101 Z1891 101),(R u120 Z2795 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),Z2166,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z482 u12 12) u14 14),Z1539,Z2382,Z3443⟩,⟨(R (R u79 Z771 79) u80 80),(R u100 Z1754 100),Z2593,Z3755⟩,⟨(R u85 Z1060 85),(R u37 Z1915 37),(R u120 Z2841 120),Z4035⟩⟩,⟨⟨(R u76 Z178 76),Z1336,Z2250,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z505,(R Z1577 u15 15),(R u79 Z2415 79),Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2643,Z3824⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),(R u57 Z2923 57),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨(R u78 Z284 78),(R u27 Z1352 27),(R u100 (R u76 Z2258 76) 100),Z3259⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1589 79),(R u79 Z2421 79),Z3524⟩,⟨(R u20 Z896 20),(R u100 Z1848 100),(R u60 Z2649 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R u100 Z2044 100),(R u121 Z2978 121)⟩,⟨Z370,(R u85 Z1475 85),Z2325,Z3317⟩,⟨(R (R u76 Z616 76) u80 80),Z1641,Z2482,Z3632⟩,⟨(R u20 Z943 20),(R u100 Z1870 100),(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1199 20),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R u1 Z420 1),(R Z1524 u14 14),Z2366,Z3385⟩,⟨(R u78 Z715 78),(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1901 101),Z2804,Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),Z2188,Z3205⟩,⟨(R u78 Z491 78),Z1544,Z2390,Z3469⟩,⟨Z797,Z1765,Z2607,Z3769⟩,⟨(R u85 Z1068 85),(R u101 Z1937 101),Z2858,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨(R u78 Z291 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u100 (R u76 Z2267 76) 100),Z3263⟩,⟨(R u76 Z547 76),Z1606,(R u79 Z2427 79),Z3548⟩,⟨Z901,(R u100 Z1852 100),(R u120 Z2674 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R u100 Z2048 100),(R u121 Z2982 121)⟩,⟨Z392,(R u85 Z1487 85),Z2335,Z3322⟩,⟨(R u79 (R u78 Z645 78) 79),Z1654,(R Z2486 u80 80),Z3639⟩,⟨(R u27 Z954 27),(R u37 Z1879 37),(R Z2776 u56 56),Z3987⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,(R u120 Z1218 120),Z2135,(R u121 Z3150 121)⟩,⟨(R u65 Z450 65),(R u78 Z1529 78),(R u78 Z2370 78),Z3418⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1734 u36 36),Z2583,Z3696⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1907 37),(R Z2827 u56 56),Z4006⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3209⟩,⟨(R u78 (R u76 Z497 76) 78),(R u27 Z1554 27),(R Z2407 u15 15),Z3473⟩,⟨Z830,(R Z1788 u36 36),(R (R Z2618 u59 59) u179 179),Z3813⟩,⟨Z1076,(R u101 Z1941 101),(R u120 Z2903 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2009,(R u121 Z2939 121)⟩,⟨(R u79 Z331 79),(R u76 Z1432 76),(R u37 Z2290 37),(R u120 Z3298 120)⟩,⟨(R u76 Z600 76),Z1620,Z2439,Z3604⟩,⟨Z928,(R u100 Z1857 100),Z2700,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),(R u120 Z2053 120),Z3105⟩,⟨(R Z403 u80 80),Z1501,Z2346,Z3328⟩,⟨(R u78 Z651 78),(R Z1658 u80 80),Z2511,Z3645⟩,⟨(R Z985 u84 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u84 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3167⟩,⟨Z479,(R u78 Z1536 78),(R u78 Z2374 78),Z3427⟩,⟨(R u79 Z764 79),(R u100 Z1751 100),Z2590,Z3749⟩,⟨(R u21 Z1050 21),(R u37 Z1912 37),(R u120 Z2838 120),Z4014⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2220,Z3231⟩,⟨(R u76 Z501 76),Z1562,(R u79 Z2412 79),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),Z2640,Z3821⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u120 Z2909 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1143 21),(R (R Z2032 u36 36) u56 56),(R u121 Z2943 121)⟩,⟨(R u79 Z344 79),(R u21 Z1452 21),(R u101 Z2311 101),(R u120 Z3305 120)⟩,⟨(R (R u76 Z612 76) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R Z933 u84 84),(R u100 Z1866 100),(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1188 20),(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),Z1513,(R u78 Z2359 78),Z3359⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1678 1) 37),Z2548,Z3661⟩,⟨(R u20 Z995 20),(R u101 Z1892 101),Z2796,Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),Z2167,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z483 u12 12),(R u78 Z1540 78),Z2383,Z3445⟩,⟨(R (R u79 Z772 79) u80 80),Z1756,Z2594,Z3756⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R u120 Z2842 120),Z4036⟩⟩,⟨⟨(R u100 Z180 100),Z1337,(R u100 Z2251 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u79 Z1582 79),Z2416,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,Z2644,Z3825⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u57 Z2925 57),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4078,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨(R u78 Z287 78),(R u27 Z1353 27),(R u100 Z2260 100),Z3260⟩,⟨(R u76 Z542 76),(R u79 Z1595 79),(R u79 Z2424 79),Z3525⟩,⟨(R u20 Z897 20),(R u100 Z1849 100),(R u20 Z2651 20),Z3870⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1158 85),(R u120 Z2045 120),(R u121 Z2979 121)⟩,⟨(R Z375 u136 136),(R u85 Z1478 85),Z2329,Z3318⟩,⟨(R (R u76 Z617 76) u80 80),Z1645,(R Z2483 u80 80),Z3633⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1873 37),Z2753,Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1206 u56 56),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨(R u65 Z434 65),(R Z1525 u14 14),Z2367,Z3412⟩,⟨(R u78 Z716 78),Z1712,(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2806,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3206⟩,⟨(R u78 Z492 78),(R u78 Z1545 78),Z2394,Z3470⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1782,Z2613,Z3773⟩,⟨(R u85 Z1069 85),(R u101 Z1938 101),(R u120 Z2887 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4084,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨(R u78 Z293 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2276,(R u120 Z3292 120)⟩,⟨(R u79 Z551 79),Z1608,(R u79 Z2428 79),Z3598⟩,⟨Z908,(R u100 Z1853 100),(R u100 Z2676 100),Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3036 121)⟩,⟨Z395,(R u85 Z1488 85),Z2340,Z3323⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1655 u80 80),(R Z2487 u80 80),Z3641⟩,⟨(R u27 Z956 27),(R u37 Z1880 37),(R Z2777 u56 56),Z3988⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z1222,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3155⟩,⟨Z455,Z1530,(R u78 Z2371 78),Z3420⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1735 u36 36),Z2586,Z3742⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R Z2829 u56 56),Z4007⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2217,Z3210⟩,⟨(R u78 (R u76 Z498 76) 78),Z1557,(R Z2408 u15 15),Z3475⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),(R (R Z2619 u59 59) u179 179),Z3816⟩,⟨(R u21 Z1077 21),Z1957,(R u120 Z2906 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2011,(R u121 Z2940 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R Z2299 u41 41) u173 173),(R u120 Z3299 120)⟩,⟨(R u76 Z605 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3606⟩,⟨Z929,(R u100 Z1861 100),(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,(R u120 (R u100 Z2054 100) 120),(R u57 Z3106 57)⟩,⟨(R Z404 u80 80),Z1504,(R Z2351 u14 14),Z3351⟩,⟨(R u78 Z654 78),Z1659,(R u121 Z2516 121),Z3647⟩,⟨(R u20 Z990 20),(R u101 Z1889 101),(R u120 Z2793 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2164,Z3168⟩,⟨(R (R Z480 u12 12) u14 14),Z1537,(R u78 Z2375 78),Z3430⟩,⟨(R u79 Z765 79),(R u100 Z1752 100),Z2591,Z3752⟩,⟨(R u21 Z1053 21),(R u37 Z1913 37),(R u120 Z2839 120),Z4015⟩⟩,⟨⟨(R u100 Z174 100),Z1325,Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z503 78),(R u27 Z1566 27),Z2413,Z3493⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1801 100),Z2641,Z3822⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u120 Z2910 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2944 121)⟩,⟨(R u79 Z346 79),(R u21 Z1456 21),(R u101 Z2313 101),Z3306⟩,⟨(R (R u76 Z613 76) u80 80),Z1634,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3611⟩,⟨Z936,(R u100 Z1867 100),(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1193 20),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨(R u1 Z411 1),Z1515,Z2361,Z3372⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1692 65) 101),Z2551,Z3663⟩,⟨(R u20 Z996 20),(R u101 Z1894 101),Z2797,Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2168,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 (R u76 Z486 76) 78),Z1541,Z2385,Z3446⟩,⟨(R (R u79 Z773 79) u80 80),Z1757,Z2600,Z3757⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),Z2849,Z4037⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1338,(R u76 Z2253 76),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u27 Z528 27),Z1583,(R u79 Z2417 79),Z3519⟩,⟨Z883,(R u100 Z1845 100),Z2645,Z3854⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),(R u57 Z2927 57),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4081,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨(R u78 Z288 78),(R u27 Z1355 27),(R u76 Z2262 76),Z3261⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1599 79),Z2425,Z3545⟩,⟨(R u20 Z898 20),(R u100 Z1850 100),(R u60 (R u20 Z2656 20) 60),Z3871⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),Z2046,(R u121 Z2980 121)⟩,⟨(R Z376 u136 136),(R u85 Z1481 85),Z2330,Z3319⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1650,(R Z2484 u80 80),Z3635⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1875 37),Z2770,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1216,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u65 Z437 65),(R Z1526 u14 14),(R u78 Z2368 78),Z3415⟩,⟨(R u78 Z717 78),Z1729,(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),Z1905,Z2823,Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3207⟩,⟨Z495,(R u78 Z1546 78),Z2399,Z3471⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1785,(R (R Z2615 u59 59) u179 179),Z3774⟩,⟨(R u85 Z1073 85),(R u101 Z1939 101),(R u120 Z2889 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3293⟩,⟨(R u79 Z556 79),Z1609,Z2429,Z3601⟩,⟨Z926,(R u100 Z1854 100),(R u120 (R u100 Z2679 100) 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),(R u100 Z2050 100),(R u121 Z3037 121)⟩,⟨(R Z400 u80 80),Z1496,Z2341,Z3325⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1656 u80 80),Z2488,Z3642⟩,⟨Z981,(R u37 Z1882 37),(R u120 Z2790 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1223 120),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3158⟩,⟨Z459,(R u78 Z1532 78),Z2372,Z3424⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1749 100),Z2588,Z3745⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R Z2830 u56 56),Z4008⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4167,(R u20 Z153 20),(R u20 Z153 20)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2218,Z3211⟩,⟨(R u76 Z499 76),(R u27 Z1558 27),Z2409,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),(R (R Z2620 u59 59) u179 179),Z3817⟩,⟨(R u21 Z1078 21),Z1958,(R u120 Z2907 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),Z2020,(R u121 Z2941 121)⟩,⟨(R u79 Z335 79),Z1447,(R u101 Z2304 101),Z3300⟩,⟨(R u76 Z607 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3608⟩,⟨(R Z930 u84 84),(R u100 Z1864 100),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨(R Z405 u80 80),Z1507,(R Z2353 u14 14),Z3352⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),Z2541,Z3649⟩,⟨(R u20 Z992 20),(R u101 Z1890 101),(R u120 Z2794 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2165,Z3178⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1538 78),Z2376,Z3441⟩,⟨(R u79 Z767 79),(R u100 Z1753 100),Z2592,Z3754⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),(R u120 Z2840 120),Z4016⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1335,Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R u27 Z1571 27),Z2414,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,Z2642,Z3823⟩,⟨(R u21 Z1084 21),(R u37 Z1969 37),(R u120 Z2911 120),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1154 u151 151),(R u100 Z2042 100),(R u121 Z2945 121)⟩,⟨(R Z349 u69 69),(R u21 Z1462 21),(R u101 Z2316 101),(R u120 Z3310 120)⟩,⟨(R (R u76 Z614 76) u80 80),Z1637,Z2464,Z3612⟩,⟨(R u27 (R u20 Z941 20) 27),(R u100 Z1868 100),(R u101 (R u85 Z2742 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1194 20),(R u121 Z2096 121),Z3129⟩,⟨(R u1 Z414 1),Z1518,(R u78 Z2362 78),Z3375⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1698 65) 101),Z2553,Z3665⟩,⟨(R u20 Z1001 20),(R u101 Z1896 101),Z2798,Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2169,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u76 Z488 76),(R u78 Z1542 78),Z2387,Z3447⟩,⟨(R (R u79 Z774 79) u80 80),Z1758,Z2604,Z3765⟩,⟨(R u85 Z1065 85),(R u101 Z1934 101),Z2850,Z4039⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1339,(R u100 Z2254 100),Z3240⟩,⟨(R u27 Z532 27),(R u79 Z1587 79),(R u79 Z2418 79),Z3521⟩,⟨(R u20 Z894 20),(R u100 Z1846 100),Z2646,Z3866⟩,⟨(R u85 Z1106 85),(R u37 Z1973 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
