import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (lf 286727) (lf 1581247) (lf 57731273498665) (lf 15772155968)) (node (lf 119859250946194) (lf 14564237449) (lf 549504032302579762) (lf 119859250946194)) (node (lf 101716168335525) (lf 1712273) (lf 3195139) (lf 101716168335525)) (node (lf 7084346957107568115856) (lf 69825498701903) (lf 3285391) (lf 7084346957107568115856))) (node (node (lf 4764917767) (lf 35738154827808) (lf 1941739) (lf 16912449603)) (node (lf 6509830161) (lf 1695939) (lf 16443547829) (lf 6509830161)) (node (lf 3288703013) (lf 1098997070630109380) (lf 3326247) (lf 3288703013)) (node (lf 12416508055) (lf 140202699579599) (lf 138548129792016) (lf 12416508055))) (node (node (lf 11342520453) (lf 1613893) (lf 139104127590573) (lf 15772336214)) (node (lf 95119098552453) (lf 1695823) (lf 16980598971) (lf 95119098552453)) (node (lf 7449485359) (lf 123709622509781) (lf 3350935) (lf 7449485359)) (node (lf 12819341499) (lf 1013430876934635680) (lf 12080971816) (lf 12819341499))) (node (node (lf 14161207443) (lf 15503843527) (lf 16040960209) (lf 138553901154406)) (node (lf 11745435815) (lf 8781650092566125265038) (lf 2089087) (lf 11745435815)) (node (lf 35737416605713) (lf 6510321741) (lf 3342667) (lf 35737416605713)) (node (lf 139101174472891) (lf 9003074085041038983332) (lf 14362771542) (lf 139101174472891)))) (node (node (node (lf 1597575) (lf 17114341567) (lf 15638257893) (lf 1736899)) (node (lf 14966595727) (lf 972891882010476680) (lf 2007219) (lf 14966595727)) (node (lf 8560118009301034123400) (lf 1522266157846519874) (lf 3293443) (lf 8560118009301034123400)) (node (lf 12550840499) (lf 123710025195735) (lf 3187075) (lf 12550840499))) (node (node (lf 13355786375) (lf 869299194305052832) (lf 1941613) (lf 14363033686)) (node (lf 15100813457) (lf 1925339) (lf 974935) (lf 15100813457)) (node (lf 7315234853) (lf 52232641372183) (lf 3260715) (lf 7315234853)) (node (lf 101167016493206) (lf 9371954918371161194702) (lf 12885426211) (lf 101167016493206))) (node (node (lf 112161729912964) (lf 15369674949) (lf 69826438291503) (lf 126458870415456)) (node (lf 125905424130181) (lf 6375989319) (lf 2072701) (lf 125905424130181)) (node (lf 11879702695) (lf 123159866687700) (lf 3293509) (lf 11879702695)) (node (lf 12550824091) (lf 1053968771944571074) (lf 14228455464) (lf 12550824091))) (node (node (lf 5838659591) (lf 15503777927) (lf 1071986469257216176) (lf 17046683755)) (node (lf 11745419399) (lf 1513254010252525584) (lf 572024230805094494) (lf 11745419399)) (node (lf 106114751783081) (lf 139103322218715) (lf 3293521) (lf 106114751783081)) (node (lf 139101174472877) (lf 4353927054535982596134) (lf 1474667) (lf 139101174472877)))) (node (node (node (lf 11074084997) (lf 1564847) (lf 1908965) (lf 15033983072)) (node (lf 1318945) (lf 1044953874766004360) (lf 1859795) (lf 1318945)) (node (lf 385059) (lf 14698602707) (lf 3162391) (lf 385059)) (node (lf 103916265447589) (lf 140202833862871) (lf 12080775184) (lf 103916265447589))) (node (node (lf 1122313) (lf 565315) (lf 13429720636300764741676) (lf 1736811)) (node (lf 319523) (lf 6241787981) (lf 2056315) (lf 319523)) (node (lf 15906250925) (lf 531472590289027094) (lf 3211569) (lf 15906250925)) (node (lf 12416622761) (lf 53332622934048) (lf 14362001443) (lf 12416622761))) (node (node (lf 13892968591) (lf 125907840311429) (lf 16040911055) (lf 139653010145376)) (node (lf 1026915284316102788) (lf 7449731087) (lf 68726725247036) (lf 1026915284316102788)) (node (lf 11745419407) (lf 14967087323) (lf 3227975) (lf 11745419407)) (node (lf 4362575931) (lf 468429893160960036) (lf 11275165736) (lf 4362575931))) (node (node (lf 14429642899) (lf 14564253893) (lf 1007735) (lf 14429642899)) (node (lf 1384489) (lf 15101206735) (lf 572022031244836926) (lf 1384489)) (node (lf 11879702673) (lf 139103322218701) (lf 3318163) (lf 11879702673)) (node (lf 69823350956091) (lf 131407143297191) (lf 12885450816) (lf 69823350956091)))) (node (node (node (lf 2617319431) (lf 1581121) (lf 893035) (lf 15436636262)) (node (lf 4362346513) (lf 12175328519692063703106) (lf 16980549861) (lf 4362346513)) (node (lf 1925293) (lf 121510599237843) (lf 3227941) (lf 1925293)) (node (lf 1098979476296319140) (lf 17114603743) (lf 14228258832) (lf 1098979476296319140))) (node (node (lf 1188972292932182022) (lf 1614019) (lf 15906676909) (lf 123159664394326)) (node (lf 55528357437477) (lf 7315628109) (lf 8523833435) (lf 55528357437477)) (node (lf 15906349229) (lf 999917878962176150) (lf 3227955) (lf 15906349229)) (node (lf 1531963) (lf 8302034753247350751392) (lf 876579) (lf 1531963))) (node (node (lf 7674638256168252850316) (lf 56630687883271) (lf 16040714415) (lf 138553766936676)) (node (lf 56628003282983) (lf 16040730831) (lf 1139548161054572732) (lf 56628003282983)) (node (lf 1450033) (lf 68725987057755) (lf 3195211) (lf 1450033)) (node (lf 68723839311917) (lf 9003074085041039229124) (lf 12886376512) (lf 68723839311917))) (node (node (lf 14429642887) (lf 14027382921) (lf 1007667) (lf 14429642887)) (node (lf 468400752277372964) (lf 1712333) (lf 140203706269886) (lf 468400752277372964)) (node (lf 12953460909) (lf 53332690034775) (lf 3342701) (lf 12953460909)) (node (lf 12953575611) (lf 1071984270166769830) (lf 123158187999296) (lf 12953575611))))) (node (node (node (node (lf 548871) (lf 17114341567) (lf 7047274537) (lf 138551351017536)) (node (lf 761869) (lf 15638143185) (lf 2056437) (lf 761869)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 3227907) (lf 6789194545579406164104)) (node (lf 1466419) (lf 69825364451415) (lf 3309935) (lf 1466419))) (node (node (lf 4765048839) (lf 106115557105825) (lf 1958123) (lf 16913031292)) (node (lf 6510092321) (lf 1794255) (lf 16443416757) (lf 6510092321)) (node (lf 4094042157) (lf 1098999269653364932) (lf 3162411) (lf 4094042157)) (node (lf 12819161239) (lf 14967038159) (lf 139647641436176) (lf 12819161239))) (node (node (lf 11342585993) (lf 178125984538690) (lf 9298226494919463764140) (lf 138552827412566)) (node (lf 125905692598437) (lf 5436465223) (lf 17114816731) (lf 125905692598437)) (node (lf 4228243495) (lf 14564384981) (lf 3178821) (lf 4228243495)) (node (lf 12685107379) (lf 1859683) (lf 105564391079976) (lf 12685107379))) (node (node (lf 14161240211) (lf 13893165191) (lf 15906513073) (lf 139653412798566)) (node (lf 127005338443943) (lf 1712209) (lf 69827243663455) (lf 127005338443943)) (node (lf 35737416572945) (lf 8389402717) (lf 3178833) (lf 35737416572945)) (node (lf 139100906021045) (lf 1892455) (lf 15033860192) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 1564859) (lf 1908967) (lf 14362001475)) (node (lf 855771900466610318) (lf 1044949476048404616) (lf 2056419) (lf 855771900466610318)) (node (lf 8560118009301034107016) (lf 14430150867) (lf 3326211) (lf 8560118009301034107016)) (node (lf 12148170899) (lf 140202833862875) (lf 3219847) (lf 12148170899))) (node (node (lf 11208417415) (lf 869299194036617376) (lf 68726792429645) (lf 15034122336)) (node (lf 15101075617) (lf 1053962173398220994) (lf 8523800679) (lf 15101075617)) (node (lf 7315365933) (lf 531476438915366982) (lf 3309867) (lf 7315365933)) (node (lf 104465954029718) (lf 1843297) (lf 548899) (lf 104465954029718))) (node (node (lf 9731956871) (lf 14295801989) (lf 13503516619794991923246) (lf 15033262176)) (node (lf 99517413499013) (lf 7449731143) (lf 68727664902236) (lf 99517413499013)) (node (lf 12819243183) (lf 6376104027) (lf 3342661) (lf 12819243183)) (node (lf 16845856923) (lf 1876069) (lf 117659019165736) (lf 16845856923))) (node (node (lf 152837887811590) (lf 127008023109831) (lf 130857723101360) (lf 17047576702)) (node (lf 15503581351) (lf 15101206735) (lf 572024230805094462) (lf 15503581351)) (node (lf 11879702697) (lf 139103053766869) (lf 3162451) (lf 11879702697)) (node (lf 139100905971885) (lf 4353900032388126785574) (lf 1925300) (lf 139100905971885)))) (node (node (node (lf 11074117765) (lf 17114325167) (lf 15638241449) (lf 15301640259)) (node (lf 270353) (lf 630851) (lf 1859763) (lf 270353)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3227927) (lf 10994736881380318609442)) (node (lf 846777897163571364) (lf 15101321431) (lf 105562780467216) (lf 846777897163571364))) (node (node (lf 1140924423) (lf 581699) (lf 13429788191944845393964) (lf 1925332)) (node (lf 417827) (lf 7315529805) (lf 8523849851) (lf 417827)) (node (lf 12684992677) (lf 531476438915268630) (lf 3309873) (lf 12684992677)) (node (lf 12953526441) (lf 53332622835744) (lf 15033172003) (lf 12953526441))) (node (node (lf 2951623176328392572936) (lf 125908377182341) (lf 16040911023) (lf 126459138850916)) (node (lf 1026919682362613892) (lf 4058707078566841466894) (lf 139104127525053) (lf 1026919682362613892)) (node (lf 16040452263) (lf 14967070875) (lf 3293511) (lf 16040452263)) (node (lf 68723839311931) (lf 486444291670442020) (lf 15771959336) (lf 68723839311931))) (node (node (lf 1237127) (lf 15637995717) (lf 974931) (lf 1237127)) (node (lf 26940786663461) (lf 123709085573265) (lf 140204511707358) (lf 26940786663461)) (node (lf 106114751766697) (lf 139103053717709) (lf 3178861) (lf 106114751766697)) (node (lf 69823350956079) (lf 1071984270166999238) (lf 13087801408) (lf 69823350956079)))) (node (node (node (lf 4764803079) (lf 35738289143856) (lf 909419) (lf 876611)) (node (lf 6509830161) (lf 1695949) (lf 16980549845) (lf 6509830161)) (node (lf 1532079) (lf 9003002018649834406084) (lf 3211559) (lf 1532079)) (node (lf 1098981675319574692) (lf 140202699612375) (lf 117657408552976) (lf 1098981675319574692))) (node (node (lf 9731907719) (lf 1630403) (lf 16980484301) (lf 125358687682646)) (node (lf 1315075283132653602) (lf 14832771277) (lf 8523833403) (lf 1315075283132653602)) (node (lf 1433647) (lf 972895731106496662) (lf 3277107) (lf 1433647)) (node (lf 4228358203) (lf 1013431976714764448) (lf 1925155) (lf 4228358203))) (node (node (lf 7674638256168252850312) (lf 12027664488512300269574) (lf 140203773452495) (lf 139653278580836)) (node (lf 56627600613383) (lf 14966972615) (lf 1139548160517701820) (lf 56627600613383)) (node (lf 35737416622121) (lf 6510321755) (lf 3244363) (lf 35737416622121)) (node (lf 8389140541) (lf 9003074085041039229092) (lf 1474627) (lf 8389140541))) (node (node (lf 270359) (lf 14564253833) (lf 811091) (lf 270359)) (node (lf 468396903785332744) (lf 15101206733) (lf 1148555359906676926) (lf 468396903785332744)) (node (lf 11879686289) (lf 69825498701915) (lf 3162479) (lf 11879686289)) (node (lf 12953575611) (lf 1071983720075411622) (lf 125357211287616) (lf 12953575611))))) (node (node (node (node (lf 141841429446662) (lf 12953575599) (lf 7047258153) (lf 139650862661696)) (node (lf 761917) (lf 14564335753) (lf 2007267) (lf 761917)) (node (lf 8560118009301034123428) (lf 1728595) (lf 3252619) (lf 8560118009301034123428)) (node (lf 168229171781666) (lf 69825364418639) (lf 3342703) (lf 168229171781666))) (node (node (lf 10134560903) (lf 869299194305118384) (lf 1925347) (lf 17046683715)) (node (lf 53330676293649) (lf 1925327) (lf 1040503) (lf 53330676293649)) (node (lf 7315267629) (lf 1098999269854716100) (lf 3195179) (lf 7315267629)) (node (lf 104465954128038) (lf 17114587351) (lf 11274616867) (lf 104465954128038))) (node (node (lf 756683911430455428) (lf 14295867589) (lf 1957999) (lf 139652339056726)) (node (lf 99517145063557) (lf 6376005711) (lf 17114816699) (lf 99517145063557)) (node (lf 7449468967) (lf 15101272279) (lf 3195205) (lf 7449468967)) (node (lf 16845873339) (lf 6913040483) (lf 11274838056) (lf 16845873339))) (node (node (lf 945853788618670227) (lf 15503909063) (lf 130857723298000) (lf 16912449643)) (node (lf 11342766215) (lf 53331750412305) (lf 69827243663423) (lf 11342766215)) (node (lf 11215841098488869093392) (lf 8389369933) (lf 3211601) (lf 11215841098488869093392)) (node (lf 106115557138605) (lf 61029808136231) (lf 15302295652) (lf 106115557138605)))) (node (node (node (lf 106662426886276) (lf 17114325179) (lf 15638257833) (lf 14362894422)) (node (lf 999903581619536014) (lf 1044953874094915720) (lf 2056403) (lf 999903581619536014)) (node (lf 368675) (lf 14698586323) (lf 3350935) (lf 368675)) (node (lf 1532083) (lf 15101321435) (lf 9663963152) (lf 1532083))) (node (node (lf 13355901063) (lf 869298094524989600) (lf 68726792429613) (lf 15302557796)) (node (lf 123708011454609) (lf 1679437) (lf 8523800663) (lf 123708011454609)) (node (lf 11879686309) (lf 423386199232135190) (lf 3326251) (lf 11879686309)) (node (lf 104465551376534) (lf 53332690051153) (lf 1597475) (lf 104465551376534))) (node (node (lf 11745239183) (lf 15369543813) (lf 13503584176538449985582) (lf 15772418144)) (node (lf 125906229502117) (lf 5302181903) (lf 68727664902204) (lf 125906229502117)) (node (lf 16040468655) (lf 6241869907) (lf 3162439) (lf 16040468655)) (node (lf 9224227824150620029082) (lf 486445941139456068) (lf 123156577386536) (lf 9224227824150620029082))) (node (node (lf 1237139) (lf 127008023044231) (lf 130857454665904) (lf 139654889193596)) (node (lf 15503515783) (lf 1712335) (lf 572024230804963390) (lf 15503515783)) (node (lf 106114751783057) (lf 123709890928845) (lf 3211615) (lf 106114751783057)) (node (lf 1135012671898730668) (lf 4353927054535982366758) (lf 16912908412) (lf 1135012671898730668)))) (node (node (node (lf 13221798021) (lf 2089151) (lf 15638241449) (lf 15302418532)) (node (lf 532513) (lf 876623) (lf 1728691) (lf 532513)) (node (lf 1433773) (lf 14698569875) (lf 3277079) (lf 1433773)) (node (lf 9002857885867424759972) (lf 140202833862863) (lf 9664225296) (lf 9002857885867424759972))) (node (node (lf 2751537159) (lf 680003) (lf 16980484325) (lf 16913170556)) (node (lf 811043) (lf 6241755205) (lf 8389615707) (lf 811043)) (node (lf 11611185293) (lf 122609976533143) (lf 3326257) (lf 11611185293)) (node (lf 106115288703145) (lf 53332488618016) (lf 15301640227) (lf 106115288703145))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 17114718415) (lf 15301697636)) (node (lf 1026919682631049348) (lf 14027448519) (lf 1139548161054703836) (lf 1026919682631049348)) (node (lf 16040583343) (lf 14698569883) (lf 3342663) (lf 16040583343)) (node (lf 8389107771) (lf 486445941139210276) (lf 138549740404776) (lf 8389107771))) (node (node (lf 14429642887) (lf 13356277897) (lf 1007715) (lf 14429642887)) (node (lf 22542605918217) (lf 14027448465) (lf 140204511707326) (lf 22542605918217)) (node (lf 11879686313) (lf 1135030266232520908) (lf 3195245) (lf 11879686313)) (node (lf 1432179870104240174) (lf 1071984270166999206) (lf 14228652096) (lf 1432179870104240174)))) (node (node (node (lf 1543626759) (lf 35738289143840) (lf 876643) (lf 1925187)) (node (lf 6510092321) (lf 1679555) (lf 16980549813) (lf 6510092321)) (node (lf 128655344124076) (lf 990910679573217476) (lf 3227943) (lf 128655344124076)) (node (lf 1098981675520925860) (lf 14967070935) (lf 123154966773776) (lf 1098981675520925860))) (node (node (lf 11342520455) (lf 1728707) (lf 16980484269) (lf 126458199326806)) (node (lf 1315106069726666786) (lf 15906480325) (lf 17114833147) (lf 1315106069726666786)) (node (lf 3288719399) (lf 999917878962077846) (lf 3211583) (lf 3288719399)) (node (lf 4094124083) (lf 1013431976714698912) (lf 16912449571) (lf 4094124083))) (node (node (lf 7674638256168252833928) (lf 12027736546106338197510) (lf 140203773452463) (lf 15435915366)) (node (lf 10846892702916925472774) (lf 16040714439) (lf 9335178535360133824700) (lf 10846892702916925472774)) (node (lf 26941189333009) (lf 8389369947) (lf 3260747) (lf 26941189333009)) (node (lf 8389107757) (lf 8707908163813707907236) (lf 1597620) (lf 8389107757))) (node (node (lf 2147663880) (lf 14564335813) (lf 811059) (lf 2147663880)) (node (lf 468400752277372936) (lf 1843409) (lf 3162371) (lf 468400752277372936)) (node (lf 12953460905) (lf 53332690001999) (lf 3211631) (lf 12953460905)) (node (lf 140200686117051) (lf 1908841) (lf 126456722931776) (lf 140200686117051))))) (node (node (node (node (lf 1597573) (lf 140200686117039) (lf 15638257893) (lf 1736771)) (node (lf 14966595735) (lf 1044953874766020804) (lf 2007251) (lf 14966595735)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 3260675) (lf 8560081976655523119240)) (node (lf 1482931) (lf 12913288357382577635406) (lf 3252619) (lf 1482931))) (node (node (lf 11208302727) (lf 869299194305118368) (lf 2056427) (lf 17047249022)) (node (lf 12953329809) (lf 1794243) (lf 974951) (lf 12953329809)) (node (lf 4094009381) (lf 1761367) (lf 3244331) (lf 4094009381)) (node (lf 104465954128022) (lf 17114587343) (lf 1474595) (lf 104465954128022))) (node (node (lf 112711552868493) (lf 15369609413) (lf 69826438291535) (lf 125359358771296)) (node (lf 125906229469349) (lf 7449747535) (lf 16846119099) (lf 125906229469349)) (node (lf 7449600047) (lf 15101272277) (lf 3227973) (lf 7449600047)) (node (lf 12819325083) (lf 15504023779) (lf 13087604776) (lf 12819325083))) (node (node (lf 1237015) (lf 14430036103) (lf 130857723297968) (lf 16913358972)) (node (lf 15503532199) (lf 53331750395921) (lf 69826438225983) (lf 15503532199)) (node (lf 11215908654132681342992) (lf 123709890978005) (lf 3244369) (lf 11215908654132681342992)) (node (lf 139101174472885) (lf 4353927054535982596166) (lf 15436513382) (lf 139101174472885)))) (node (node (node (lf 9463472261) (lf 17114325179) (lf 15638257833) (lf 15033172035)) (node (lf 999903581216882830) (lf 1044953874766020744) (lf 2056371) (lf 999903581216882830)) (node (lf 483373) (lf 14295916691) (lf 3211529) (lf 483373)) (node (lf 1466515) (lf 123710025162959) (lf 92368640737296) (lf 1466515))) (node (node (lf 13356032135) (lf 1597507) (lf 68726792233005) (lf 15436775526)) (node (lf 303139) (lf 5436448837) (lf 7986798679) (lf 303139)) (node (lf 12685025453) (lf 531476438915366934) (lf 3178801) (lf 12685025453)) (node (lf 12953526453) (lf 53332690051105) (lf 1736739) (lf 12953526453))) (node (node (lf 13892722831) (lf 125908377247941) (lf 17114718439) (lf 138553498501216)) (node (lf 125906229436549) (lf 7449862223) (lf 68727664771132) (lf 125906229436549)) (node (lf 12819226791) (lf 8255152219) (lf 3211591) (lf 12819226791)) (node (lf 1548349) (lf 486445941139456036) (lf 125355600674856) (lf 1548349))) (node (node (lf 14429642899) (lf 8486466157489704943750) (lf 129757943038128) (lf 14429642899)) (node (lf 1035923583082487942) (lf 14027448465) (lf 572024230268092478) (lf 1035923583082487942)) (node (lf 12953460911) (lf 139103322218709) (lf 3293535) (lf 12953460911)) (node (lf 1564735) (lf 4353927053985891008550) (lf 17047126142) (lf 1564735)))) (node (node (node (lf 1543577607) (lf 17114325167) (lf 1908905) (lf 15435874371)) (node (lf 794657) (lf 745539) (lf 1126034062429536434) (lf 794657)) (node (lf 1532077) (lf 8043744303020015894674) (lf 3178789) (lf 1532077)) (node (lf 1098981675520925874) (lf 15101321423) (lf 13087408144) (lf 1098981675520925874))) (node (node (lf 2751602697) (lf 811075) (lf 15906676941) (lf 17047388286)) (node (lf 1351717) (lf 7315497029) (lf 8389615675) (lf 1351717)) (node (lf 15906218149) (lf 999917878962176198) (lf 3195187) (lf 15906218149)) (node (lf 105565532881064) (lf 1013431976714764496) (lf 15435874339) (lf 105565532881064))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 17114718383) (lf 15772450916)) (node (lf 1368103) (lf 14966989007) (lf 1139548161054703804) (lf 1368103)) (node (lf 8781505959783715618958) (lf 1810525) (lf 3162443) (lf 8781505959783715618958)) (node (lf 4362575917) (lf 130307497435301) (lf 139649252048936) (lf 4362575917))) (node (node (lf 1761431) (lf 15638077639) (lf 1007699) (lf 1761431)) (node (lf 26940786647049) (lf 15101206733) (lf 140204511576254) (lf 26940786647049)) (node (lf 106114751766673) (lf 1826911) (lf 3309933) (lf 106114751766673)) (node (lf 1432213954964701230) (lf 1044962122311188646) (lf 117660629778496) (lf 1432213954964701230)))) (node (node (node (lf 2617434119) (lf 35738289045536) (lf 1007723) (lf 1597547)) (node (lf 4362346513) (lf 1925325) (lf 16443547861) (lf 4362346513)) (node (lf 1417261) (lf 1098999269854716114) (lf 3260711) (lf 1417261)) (node (lf 12819308711) (lf 17114587355) (lf 15771762704) (lf 12819308711))) (node (node (lf 9731907717) (lf 1859779) (lf 15906480301) (lf 14362173526)) (node (lf 99517413531813) (lf 15906611405) (lf 16980599003) (lf 99517413531813)) (node (lf 4228259887) (lf 999917328870719638) (lf 3277119) (lf 4228259887)) (node (lf 4228341811) (lf 1013431976446263456) (lf 17046683683) (lf 4228341811))) (node (node (lf 10403111059) (lf 14430101703) (lf 9372022478413690945710) (lf 15772467302)) (node (lf 10847144907794593103878) (lf 16040845519) (lf 1139544861982818492) (lf 10847144907794593103878)) (node (lf 35737416605737) (lf 68725987057741) (lf 3293515) (lf 35737416605737)) (node (lf 106115557187765) (lf 9003056068993060733092) (lf 1736884) (lf 106115557187765))) (node (node (lf 12550627475) (lf 15638143173) (lf 679987) (lf 12550627475)) (node (lf 468400752277356552) (lf 15101206673) (lf 3187075) (lf 468400752277356552)) (node (lf 12953460881) (lf 69825498701911) (lf 3244399) (lf 12953460881)) (node (lf 12953575599) (lf 7047274597) (lf 12885778496) (lf 12953575599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64e0c984890339 0x13b2337c187034d 0x81c08e46718966 0x11dc27641fd83fa) (w 0x11cc196467388e6 0x120c26d432d8666 0x12141f0433389be 0x124c1fa43dd87ba)) (q (w 0x11ce24684f287c3 0x136e1cb838d0555 0xc7619284870639 0x126c26a848d063d) (w 0x126c25e84d4864b 0x137e25984ce890f 0x19d61c7825f0679 0x147a33bc24b0641))) (q (q (w 0x10d4316451f8b02 0x81408e46798c6a 0xf141f341fb83f6 0x19ee25e84d8840b) (w 0x17542e78435090d 0x15622e7c5c90bae 0x127433d467d8b16 0x69a340c1e70cff)) (q (w 0x99419d4683842a 0x1a1e25984e88d0b 0xcac344c47709d1 0x1a36122831a8d17) (w 0x135a347c4b309d5 0x99c19e4691897a 0x1a5625284ea8d27 0xc720b9c1730239)))) (q (q (q (w 0x10d41994697848a 0x127424d85de8d33 0x1a7625284ec8d37 0xa6429585710abd) (w 0x115c08e469f8226 0x1a8e07281a88d43 0x1a2a352c18b032d 0x892166c2cd05a2)) (q (w 0x79c26c42d182fa 0x1434296468b893a 0x161c289452d8226 0x1a9e096811c8a27) (w 0xfe2354c2670675 0x3840d546ab81ce 0x836106811c8d5b 0xf42357c201034d))) (q (q (w 0x10a419946b1878a 0x1ad625c84ec8d67 0x44a35bc371076d 0xb7422f452b8a56) (w 0x10f40ba846e8d73 0x1af61ab84ce8d77 0xf7a1d4c3530751 0x131c24b46bf8492)) (q (w 0xa6433e857c8d83 0x1b1625e84f28d87 0x1b1e0f181eb0239 0x133a364c48f09f5) (w 0xdfc19546cb83b6 0x143428546cd895a 0x14360c580648a17 0x65c10581330239))))) (q (q (q (q (w 0x1b3e0c3866f0332 0x472368c18d092d 0x12cc26546d3831a 0x1b5e25f84968dab) (w 0x119c16a843f0555 0x119216ac23b08da 0x110c098c46d0262 0x131408e444388ca)) (q (w 0x1b6e17183b48db3 0x1236ec4290995 0x133a281c5050a06 0xdc03e4505839e) (w 0x1b8618886c08dbf 0x132a371c52d0b09 0x1b4c0d346e5856e 0x61c0ca46d381d6))) (q (q (w 0x1ba6071811c8dcf 0x44a375c1ef09d5 0x11d41e645278a4e 0x156e2ad82988ddb) (w 0x65a377c1df0239 0x11041ed46f18266 0x13fc27e80048883 0x13fe04b83b089fb)) (q (w 0x1b62379c0670659 0xe7c27d46d9884e 0xddc1d846f58986 0x1be625e84f48def) (w 0x51c22581f10dc5 0x145a371c4e909da 0x85427d45178b12 0x172c1bf85d68df7)))) (q (q (q (w 0xc3c0c784968dfb 0x1c0610784fa8dff 0xeca381c0e70b85 0xc2c19c47058122) (w 0x72c0e484968e0f 0xa6433e856c8393 0x131438041cb870e 0x19f603383308adb)) (q (w 0x1bba380c1630441 0x1c260cb86ef83ca 0xee2385c13303d9 0xc2c190470d8726) (w 0x1c4604a82208e1f 0x5b4377471383b6 0x16a0b6c22b044e 0xe3c19b4715809a))) (q (q (w 0x1c661a0870e8e2f 0x44c05e85170a45 0xc441c48336817b 0x1c4189833a8a2f) (w 0x79c33386ee8e37 0x1c7e1cc84f68e3b 0x1512390c3c507d1 0x1c8e2b285458b16)) (q (w 0x1c9622384490d3d 0x8aa393c3c707e9 0xbdc1e0472982de 0x17742f584da8e57) (w 0x8b40bc81fa89b7 0x9541fd472d844e 0xd5c18e472f888a 0x65c0e0870a8e63)))))) (q (q (q (q (q (w 0x1340ab470b8332 0x1bbc0bb822c8e67 0x2b40b6820703fa 0x5b607581a4815b) (w 0x19c20bbc44507cd 0x80c0d24207894a 0x1c1e1a087068e6b 0x135a39bc24107a1)) (q (w 0x52c3534739886a 0x8b40cb819d0312 0x142e2858004833b 0xfda353c3910679) (w 0x1bba39dc3c7080e 0x7fc377473d82de 0x3ba39fc22d0456 0x13d40d28457089e))) (q (q (w 0x836109820c8e83 0x1d0e25080cf0331 0x13d43a2c1530349 0x6a2109c4bd0426) (w 0x1d1e0c3866f029e 0x6623a4c4c1023a 0xe4419c46f18de2 0x1d2e106866e8723)) (q (w 0x1b3a3a6c3c507d5 0x80c33746cf8e8e 0x1d4602782e08e9f 0x1d4e0c382130d8d) (w 0x3423aac6d909e9 0x66419087578492 0xbf4205828e8eb3 0x2ac0fd822a8eb7)))) (q (q (q (w 0x1d7e1b7831e8ebb 0x1d8621b824707b1 0x1d8e0f481e10239 0x1b623adc2690eb5) (w 0x1d9627c84f708ae 0x1cb23b3c1db0cc1 0x8b239ec73f0e7a 0x135a116c1e502f2)) (q (w 0x65c0ce848f0842 0x3420cec1e7044e 0x117a09ac013026a 0x8ec137445f8846) (w 0xf2611f83c884df 0x19d218bc23d062d 0x108c35c4675868a 0x1cfe0d7874e8d73))) (q (q (w 0x10c2219c4190865 0x2c406e44318832 0x37e05880de81bb 0xc220c2c0b30309) (w 0x8cc12d4309846a 0x976119825c84b7 0x113205dc0af0175 0x8c4121444d8836)) (q (w 0x112e20d844a8487 0x110235fc49f0d7d 0x46416a44418932 0xb361c282cc8233) (w 0x1216ac41b0e49 0x140400245098a12 0x1628380048a03 0x44a283c5230225))))) (q (q (q (q (w 0x14a408945238a4a 0x149629c81848227 0x612294c53b0309 0x155c14c41858a6e) (w 0x14e62ac82988a6f 0xa6229dc55d0531 0x158414c45578abe 0xc262b583088533)) (q (w 0x1532288c5890a21 0x16242bd454d8b12 0x141e2c485068ab3 0xc2229bc5890a6d) (w 0x162c2ba43098b12 0x14062c585008abb 0x612291c58b0a45 0x162c29c41858b16))) (q (q (w 0x14662c385188a73 0x151a28ec5870a39 0x161c2a845478b0e 0x14962c385248aa3) (w 0x44a002c5810009 0x160429d41138b02 0x15262b885488a77 0x15a22a9c5710aa5)) (q (w 0x15c42b7455f8ae2 0x14262b885088ac3 0x14822abc5710aad 0x150429a45218a82) (w 0xa86150800c8a6b 0x3211ec23d0019 0x16b400642398472 0x15a630f800c8a83)))) (q (q (q (w 0x32117c22f0019 0x8fc006423b8476 0xa7614e800c847f 0x32153c2a70019) (w 0x1854006456b8b8e 0x15c6304800c8adf 0x322bac5f30019 0x189c006457b8c46)) (q (w 0x161e306800c8b03 0x322c4c6190019 0x1774006458b8c22 0x362cb800c8b5b) (w 0xaaa005c00b0555 0x241554007800e 0xaae36981aa8013 0x8f2166c4ad0599))) (q (q (w 0x11542cbc009000e 0x165a239c30f08e6 0x108421d8473072a 0xc7c192830f061a) (w 0xa42192c49b06de 0x11ce17e84110492 0x13622cbc0e707ed 0x7b40cb45c78272)) (q (w 0x177624784c50de2 0x106409282b70d3d 0x6622f9c3cf07a2 0x12740c38609818a) (w 0x177624185dc8c1b 0x8aa308c2f1076d 0x904191461583fe 0x187e033833a8c33))))))) (q (q (q (q (q (q (w 0x13da311c5430485 0x12740ce4627897a 0x2dc06b80f8833b 0x1b4e0c386e7034a) (w 0x1ad2392c189032d 0x145403546b586f6 0x2bc07c4005800a 0x1bc032474f8162)) (q (w 0x8040d786d28ed3 0x6bc03b86ae8da7 0xdec1d846af830e 0x1db60d786e68ed7) (w 0x66a3b7c4a707cd 0x13623b8c187016e 0x82431347738982 0x1dae1ad876a8eeb))) (q (q (w 0x65a3bbc2430799 0x1dda3bcc187035e 0x75c110477b88ea 0x1dfe03b83388efb) (w 0x1a3215fc2bf09b1 0x2c2ba478186e6 0x16023c1c0070012 0x1e1633580070012)) (q (w 0x69a114c2090451 0x1abc2fd4787835e 0x2d41e785b48f13 0x2dc373478b815e) (w 0x8dc30983d1035e 0xd0c19c478d8462 0x1e4603b878f8616 0x1e4e03b83a50f1d)))) (q (q (q (w 0x160230fc61f00f9 0x1d4349479580f2 0x107c26686648d27 0x80411547978832) (w 0x1e6620f84ca8457 0x72a3cdc343063d 0x72e26f84cf096a 0xf52354c0750d51)) (q (w 0x12dc267479d8486 0x19da3d0c1d50f3f 0x50427546778946 0x50427847a3827e) (w 0x61c0cd47a5827e 0x1f400f80fa8f4f 0x157429847a9806a 0x49415981670866))) (q (q (w 0x14dc2b984328f57 0x106409282b30f5b 0x1eb620c87ac8f5f 0x141c29747b1824a) (w 0x14dc2b147b382ce 0x8dc3bb456385d2 0xba42b285450a72 0x1ede13283368f6b)) (q (w 0x152a3dcc1250865 0x1eee11882430a16 0x1ee43da841d0eed 0xba42b285450aba) (w 0x1cce10887328f6b 0x18bc08e845301d6 0x1ef63c785990c66 0x19c3d381eb03c6))))) (q (q (q (q (w 0xf1405b80f700fa 0xabc15983cd07aa 0x1efe24e81590f6a 0x1f42fa80670f1d) (w 0xdec3df803702c6 0x189a3dfc2c506ee 0x1e3c31b87c1842a 0x1abc3df837700ee)) (q (w 0x1efe04b83b1076a 0xf3a3e1c0eb0d8d 0x149429347c5883a 0x198a3e4c1bf0f8f) (w 0x1b1a3e1c66b0f86 0x13aa3e5c42302a6 0xddc3c847cd8896 0x7943b247918c6a))) (q (q (w 0x1f3e0d78203044a 0x1f4603c80710af5 0x25c1d887bf0f21 0x59c29a82988f23) (w 0x1e8c09184190856 0x137c1bd83810996 0x12023dfc4a50966 0x186c11b87b3037a)) (q (w 0x1e8c09182350b56 0x129425984df0f7e 0x1e6620c87988f7f 0xdec1da82c50ac6) (w 0x1f4e25984cb0856 0x149c3eac5250901 0x74c11a85ab046e 0x1e8c3cc87bf0fa6)))) (q (q (q (w 0x137c09184a50966 0x40ea869e8f7f 0x145629d851500d6 0x181c2f884a30f19) (w 0xdc0b1807d0a2a 0xed416287990f7e 0x73c25287a306f6 0x132c21584df0246)) (q (w 0xf1424045158966 0x2bc07d478d8896 0x48c26847bf8162 0xba23e9c42d0247) (w 0x1e7a3ebc52b0abe 0x102c234479f83a6 0x1e843d947d9889e 0x17d23edc7d30f32))) (q (q (w 0x61c0d7819b0946 0x3ec3eec0b70326 0xba428085648fbf 0x73c3ef8565806a) (w 0x1f7e16287990396 0x189437780a70451 0x1f7c30e85f10b2a 0x1bb426547df876a)) (q (w 0x1f7a376c42b055e 0x5643ed813b027a 0x1f6e04b83b50dda 0x59c12185490a65) (w 0x2bc05a811107a2 0xed437687d30fb6 0x1e643eb4533812e 0x1e7c1da86ed058a)))))) (q (q (q (q (q (w 0x1c8e39182e88faf 0x2bc05a83d10486 0x1f4c299815b0fae 0x25c1da86ed058a) (w 0x140c3ee87a88a67 0xe1c14b81cb039e 0x1e8429585270ac2 0x58c0ae87bf0f32)) (q (w 0x14543768533006e 0x1f4c04b83b5058a 0xfaa0aec4ff0f22 0x4f439042978042) (w 0xf141e743878282 0x6bc38e81928a67 0xb2416783e68ac3 0x1f4e0f387788f23))) (q (q (w 0x7c14b47db893a 0x8541d284f6852f 0x1f763018605097a 0x19b23efc2af0485) (w 0x1eac3c547e1874a 0x113c23647e38222 0x1f9e1e283cc8fcb 0x66a3f4c4fd0ae5)) (q (w 0x180c300849d0d8e 0x1b9a2b0c1870ac2 0x1fae0d7849d03ce 0x8923f6c6650bfe) (w 0xd8429c47ef8406 0x158409d81670a62 0x1fc605b81210fda 0xf3c08782b90f59)))) (q (q (q (w 0xae41ea47ad8be6 0x140c2ad47f3856a 0x43c0fa84ea8feb 0x160c3d181670896) (w 0x155c23a853f0a6a 0xf3c20e853b0532 0x1fc43f987b10a66 0x14d61c0834b094a)) (q (w 0x1400e808300a5 0x14d401b807d0f7e 0xc2200ec3af075a 0x1dc0d64053869a) (w 0x1f24163878c8107 0x156402984ed09d2 0x59c3d9852f0976 0x1e9405b81210fda))) (q (q (w 0x15f42a287de80a7 0x11d427482c70896 0x14c29983cf07aa 0x12943d287ab0fc6) (w 0xc2c3cd40538766 0x1274184c5f502cf 0x1d1c0d783ad8c06 0xdc03e80670ac2)) (q (w 0x13b423a87ac875f 0x35c0d681ef0d6a 0x19c1d780b701f6 0xdc172807d0f7e) (w 0x1e9404b83b300a6 0x5741ab8187003a 0x123c26c401d894a 0x144403540538336))))) (q (q (q (q (w 0x79c35942e58ae6 0x8dc31085f1079a 0x5741ab801d0462 0xebe15c87b0803b) (w 0x139c39081590f79 0x73c0f581e3043a 0x3cc03e80670f4e 0x58c05180b701ee)) (q (w 0x1f32288c377093a 0x1a7c29c81f10afa 0xf3c2998475083a 0x1e2c28884a50fe6) (w 0x5741a58381075e 0x740af815b094a 0x1ee429685788a23 0x106c274452f8832))) (q (q (w 0x11d42744535883e 0xd6c34f82c70eee 0x7c4297852d0a96 0x2bc3d381cf043a) (w 0xac40af815b016e 0x129429a80a30766 0xebc0f886b48a77 0x11d437143af8a5e)) (q (w 0x14d41d783cf0a66 0x14bc1e743af894a 0x13c427481f108ea 0xac425283af058e) (w 0x15dc2a48242875f 0x2d43c583d10f72 0xecc158853b075e 0x28c0ae849d0a22)))) (q (q (q (w 0x144600e815f02b6 0x13ac22583c50eed 0x15f42a381f10976 0x129429c855b0d3e) (w 0x151625181668a5f 0x15261ab85478c6a 0x15860f884bb0d39 0x152234ec4a30c69)) (q (w 0x1f2288c15d0a22 0xf3407b87b905ca 0x8c411b829307a2 0x7405185110006) (w 0xa4e35787dc803b 0x13e2029c49d00a5 0x19b433087e1089e 0xa4e00e829285cb))) (q (q (w 0x102c288c30108d1 0x9941f94549889e 0x1dde227840b0d67 0xa5e25383c5052d) (w 0xb96336821505c9 0x1be23c6c30b0645 0x7bc0d687c30f96 0x61c02981cf043a)) (q (w 0x19c002829705ca 0x2dc00e815d06ae 0xa4c05180f700fa 0xf543f487b881ef) (w 0xb963f987a90f76 0xa2a3cdc53301bd 0x129c3a647ad8602 0x3dc05182e48e9b)))))))) (q (q (q (q (q (q (q (w 0x135207bc29302ba 0xa4e24e84bd0852 0xb962de85bf0f16 0x188431282930799) (w 0xb9407b8231046e 0x760ae8357003a 0xe041d982c709d1 0xa4e20c87c481ef)) (q (w 0x1e1a172c1f10439 0x5411c4787830e 0x5741b1801c8f67 0x12741ab8166803b) (w 0x741b186590c5a 0x15bc1a1867682bb 0x1ee6185807900e2 0xec41bb862d0f1e))) (q (q (w 0x15ba3c4c7890146 0x1ef6003800b0012 0x7600e815d0f11 0x1e6a091c1250245) (w 0x2e409580f90f52 0x14f429f85230a3e 0x1dec07b415d8e9e 0xd6c1b085570866)) (q (w 0x141c29585430ae6 0x5740fb84a50e9e 0x57610f82210376 0x1e7406f85210a95) (w 0x3e43f987a90a66 0x8840ae80b90256 0x1486253872082bb 0x21600e80850441)))) (q (q (q (w 0xc2234ec49d0d39 0x1e32184c69d0f0e 0x1f6c2ba85f50496 0x1a742a3807900e2) (w 0xd5c1d643098612 0x1c743bc43ad86c6 0xeb434e830903fe 0x216042836306ae)) (q (w 0x3fa184c44f07f1 0x7bc27643ad8ee2 0x21604b80848a8f 0x1c760f780d70105) (w 0x61c38e877101f1 0x17d411081cf043e 0x18043c1471d82ce 0x1c7600e871c8ef7))) (q (q (w 0x17d43c1c1db0441 0x7438e84a30d3a 0x1e2605b83d48e3b 0x72a38ec6af0e39) (w 0x1c720e5c3ad039e 0x17c42b2471d812e 0xdc00e874f0f06 0xed41d882c50dda)) (q (w 0x144c0354565810a 0x87c3cf81430a4e 0x3f400f87990e9e 0x128c0e5406b80fa) (w 0x1e6403585f50be2 0xec416280ff0172 0x742b283b50dda 0xabc391406b810a))))) (q (q (q (q (w 0x147406f41cb8fbe 0xf440a18527078a 0x87c3a780f90526 0xdc0e581d70ee2) (w 0x73c0dd83ad006a 0xec41628221043e 0xa820e5c69d076a 0x97c19e806f00ea)) (q (w 0xdac1a1877b0cee 0x17d4301830b06e6 0x741d883770396 0x1ae03580850e3a) (w 0x1aa03ac4bb09d5 0x1154362406b8d5e 0x7ac21e8690810b 0x25c0354293893a))) (q (q (w 0xeb6051878280d7 0x8840e7867f0cb2 0x35c0d645138146 0x1c76005823a8acb) (w 0xddc1d686270cb1 0x7bc28983570762 0x17ec00e80a3043e 0x49c05e43ad80d6)) (q (w 0x1dc0d680d701f2 0xeb432d81f3030e 0x88410f81ef0376 0x195400e85fb0146) (w 0x18b205ec06b0b6a 0x1ee439f41bb8a8a 0x73c36943ad8c5a 0x144e251836309be)))) (q (q (q (w 0x15162ab85770861 0xeb432d85130c59 0xeb43ed8658875b 0x7600e806b017a) (w 0x1ae00e84050375 0xc2c1a186f7066d 0x99403583570c5a 0x7420284030ca6)) (q (w 0x7bc37c401d812e 0x1b1c0e78457043a 0x19041b186430cfe 0x115c363406b8bee) (w 0x1f5a05ec67f0d8a 0xec40b1815b02be 0x190c0ddc783080a 0x1ac1d88377017a))) (q (q (w 0x1ae2fb85b10c82 0x14aa05ec1d305c9 0x1a7a172c15b02be 0xeb610f81d903e6) (w 0x155c05e82e50442 0x12cc1af835901ee 0x14ec1d74513894a 0x57c0ad84050766)) (q (w 0x10143d8852e875f 0xd2c1c0815f02b6 0x5721d7c513075e 0xd841d7821f03e6) (w 0x18fc30585b10a26 0x57625184050bee 0xeb21d7c1f3043d 0x137c3cf86ed0a2a)))))) (q (q (q (q (q (w 0xb1431f860b0b62 0x10141d8837b076a 0xfd21d6c01d0c76 0x1b1c289c45301d6) (w 0xf1431e840b0f4e 0xf541e680b70786 0x58c3d787b5055e 0xdec1d686430396)) (q (w 0x5741d883b5058a 0x1904251806b0c8a 0x18ec20285f70c16 0x1ae00e8629003a) (w 0x5762fb85b10375 0xa4c320820d0c4d 0xec41bb815d0c86 0x7431d806b06ae))) (q (q (w 0x1e9c269846e82bb 0x2dc1e2863d0816 0x1ed415783d5079a 0x182c0ac81630f5e) (w 0xdec1da82e3058a 0x10142fb83570762 0xd5c0e58643093a 0x19141d684050bee)) (q (w 0x17dc035835702ba 0x190a035c01d0c76 0x5761ab868106c6 0x80c3e781790ec9) (w 0x5741d883770377 0x1c004858682bb 0x1de20e5c6410016 0x18a425183ad839e)))) (q (q (q (w 0x574322836309be 0x8920aec01d00d6 0x8921eac1af03fe 0x190a28ac1af0402) (w 0x74035815d0fb6 0x12ac225401d812e 0x7da035c4ed09de 0x122c27d415d8a7e)) (q (w 0x62c37887588a5f 0x3ea29dc6770946 0x12ec035453f81ae 0x14e434f857d03e2) (w 0x13c423884ee80d7 0x13be0fe87648977 0x5e40b781fd0ea9 0x194e21584ca89e3))) (q (q (w 0x1b4e1a1830b0f6d 0xa3e2058265051d 0x135a151c2a306e9 0x114c1fc47238982) (w 0x1b1c21e84d68eab 0x243d94759823a 0x1e0e1b183b08ee3 0x156a365c3630d95)) (q (w 0xfe23c6c38106f6 0x1e123cdc45104c2 0x1a0a3c2c66b0016 0x35c0d4479d80ee) (w 0x1ebe1ab83b08f53 0x4723dac2e70769 0x19aa0b7c17902de 0x1ede211842709e6))))) (q (q (q (q (w 0x1c723dcc29303f9 0x19da133c25f04ce 0x764110471d8616 0xf2621283c88f7f) (w 0x9ce18582730641 0x121a3e1c3130479 0x5b23e2c43b06e6 0x1bdc27747cb8422)) (q (w 0x87a37bc22503ca 0x1e441d94387870e 0x1f36011825a8f23 0x1f3e16382c307cd) (w 0x58411047918f22 0x1f7607081a48faf 0x105c13280e70611 0x16c00780488fbf))) (q (q (w 0xbac1df400f80b2 0xb6c1374049872e 0xb6e1bb832a80b3 0x18523f0c43509a9) (w 0x1cb40f0876302de 0x13c622784f08c2b 0x3ba3f1c1cf0d79 0xfc6017815307e2)) (q (w 0x89e11681fd044d 0xc8a3abc24b0ead 0xc1419747e9861a 0x19c625686708fdb) (w 0xcea3a2c1550e89 0x1d5c18e47f18616 0xb3616682d28fe7 0x152169c30b0635)))) (q (q (q (w 0x1abc37e40138026 0xd1c124831a80ab 0x1fce1a387f28dfb 0x8823fbc14901dd) (w 0x1a52091c1d90246 0xe3c30846958966 0x1fe617e83be8c23 0xed23fdc4b30901)) (q (w 0x2741d847fd812e 0x200622b84f88fff 0xfca401c3030779 0x201e22d880584c2) (w 0x1b32404c44f09e5 0x872405c2350466 0x76c10e480d813a 0x11541ca84f8901f))) (q (q (w 0x127c1248320872b 0x11541d384f89023 0x1d7e24d875e9027 0xefa40ac163043d) (w 0x126c3c048178152 0x206618583430f03 0x1f8240dc35709fd 0x25410e481d8932)) (q (w 0x11ba410c1db103f 0x264110482382fa 0x1c8e21a8722904b 0xee2413c14b08d5) (w 0x126439c4829872e 0xb5c16c84f88e73 0x8dc11a87fa9057 0x20b624684d48ff7))))))) (q (q (q (q (q (q (w 0x11b240bc399102d 0xb64233482f85da 0x924143483188de 0x20ce12f82ed0822) (w 0x11aa41ac45908cd 0x924169482b9056 0xc46188833885a7 0x6b241bc2fd0521)) (q (w 0x60c0d64839842a 0x8d40f784e50902 0x12f43f04183846e 0x39c2e244e58932) (w 0x1f861ff84050c2e 0x66241dc0e70351 0xfba41ec1870942 0x13ec0d6844501ae))) (q (q (w 0x8dc119848b0926 0x138c37d8624907f 0x138e22283770962 0x1f2410e81bd0f8d) (w 0x7da0dec61b0b56 0x3740af821f0306 0x14a40c2851f0a7a 0x35c00181bd021e)) (q (w 0x138c240807b028a 0x8d411983e707d6 0x20f2001c067046e 0x184c03dc1b1018e) (w 0xc20183ff0b8a 0x8d411983310656 0x181a001c5db0c16 0x182c405860f068e)))) (q (q (q (w 0x8bc03f81cc821f 0x33c0c8811d0db2 0xf1c20486bf019a 0x51610a81870c3a) (w 0x5640b185490b29 0x10a43d381cf0442 0x10141e883cd016e 0x183c05181450c26)) (q (w 0x171430384a3068e 0x20e40d880eb01da 0x43c3128215034e 0x61c11b823100ce) (w 0xcc400186170bb6 0xe30582350466 0xa087c1b1032d 0x185a001c6070686))) (q (q (w 0x13ba0a2c3c7107e 0x187435f83d9026e 0x20e20c1c249093e 0xf9c06b84450d92) (w 0x102430b818587d6 0x8040a2818307fa 0x1b3403383770c4a 0x182c30783310656)) (q (w 0x8d41198343068e 0x181c00185f1046e 0x8dc11883d0828b 0x6940ff87088307) (w 0x128c0c3861d0fc2 0x2dc0cc41bd835e 0x128c0d781bd0306 0x176c3038613030e))))) (q (q (q (q (w 0xe00185f1028a 0x183c2e283c70039 0x182c1a287df0eee 0x185c25286250952) (w 0xe2ed8003094e 0x24003800b0ae1 0x9b43e141458c66 0x6520c1c33d0672)) (q (w 0x5ca0dec0c70312 0x5ac084416982d2 0xa4137417381c6 0x7de143829105ba) (w 0x1432118c2ef0ea1 0x83437c42ef861e 0xb4e24f82d289c7 0x97228fc36d0d19))) (q (q (w 0x1ec2da45498586 0x165620183ff0b4a 0x120230ec1ff0fb9 0xc1c12d468d860a) (w 0xfa41f584470a6e 0x150c205854d0b6e 0x1e2c1e8842b0486 0x2c420884810b6a)) (q (w 0x2d405780010166 0x12941fe85b90b56 0x128c304454d8966 0x16e603c86a28b57) (w 0x95c2a185590899 0x10ac3a685210486 0x16d43c585b707a2 0x2bc05884110816)))) (q (q (q (w 0x15661fe8111016a 0x128c1a182730e35 0x9cc354854084e7 0x15642d8830b0686) (w 0x1c72139c5af0a9a 0x15342ac46098686 0x9cc2d786090b62 0xd8c04b86f684e7)) (q (w 0x156604e87828a9b 0x11aa351c3270039 0x1692364c3e9088a 0x3942a046f7882e) (w 0x111425483e88e13 0xa4c271801d0b6e 0x16ec05884110816 0x9cc2de83fd016a))) (q (q (w 0xba238dc4170b4a 0x15dc2db855f0f22 0x28c1d984330816 0x3ec01b810d016a) (w 0x4361fe80af0162 0x16ec30a87ab0e09 0x6bc2d485bd0222 0xdc15b810d0b52)) (q (w 0x3ec1e883cf06fe 0x10442da801d0e9e 0x169438d85bf094a 0x2d405780b1082e) (w 0x16da086c27307fa 0xf3c20584290d92 0x2bc05884110b6a 0x185625283fd016a)))))) (q (q (q (q (q (w 0xfa4149844509c5 0x18542db85bf094e 0x1d3c0ac82fd0816 0xff405a85bb0162) (w 0x4342d982730b7a 0x1cc2a0410d8dee 0x18560a5810484e7 0xc7a364c4a30b5d)) (q (w 0xc142d985af068e 0x137c240835706c6 0x2cc36385bd0966 0x1bde0e780b50b76) (w 0x8440d5806d04e5 0x66406286f701c2 0x6c40c386c9032e 0x16ac2d742738952))) (q (q (w 0x1a0c03680730a82 0x6c40c382730b7e 0x1504062810484e7 0x1d1c0d280710296) (w 0x6c42dc810d01c2 0x1dc2d84683830e 0x16f2382c2730def 0x7bc306871b9042)) (q (w 0x1c760d887050cde 0x474378849d0e35 0x15041898065038e 0x1c1433781ef0e3a) (w 0x9cc2d885b90d06 0x1960d881870b76 0x19bc0d2805f0e11 0x2fc08e81f9039a)))) (q (q (q (w 0x65c0c98483018a 0x6c40c385bb0dde 0x16a430e80650b52 0x17e0c381b100ca) (w 0x137c1ab87570645 0x1963ed85bd0b5e 0x11a414583d70269 0x9542c6830100ae)) (q (w 0x3ec1f581630062 0x2d405780b10e9e 0x1942d441c78b4a 0x73c02f810d038e) (w 0x1bdc3a340658b2a 0xf5e075872684e7 0x4343a281c70b51 0x9cc254874f02b2))) (q (q (w 0x61c0cc805f0b4a 0x2b42a685b2838f 0x192056c1590b76 0x2b42df84b30d1a) (w 0x6640e387db0b7a 0x1d1408a80b3032e 0x16343a78159030e 0x2d405780fb006e)) (q (w 0x12a4058805f0b4a 0x1b240a8814f04e6 0x2b63a2873280cb 0x2b407580650b6d) (w 0x3ec0ac80370b1a 0x61c05780b10e9e 0x16d2032c05f0b4a 0x100c20285b707ae))))) (q (q (q (q (w 0x4340c3874500ca 0xf3a032c05f0b4a 0xf5c23485b50852 0x58c2c684530602) (w 0x2d4057874f02b2 0x16d422983d6815b 0x53e2db80ad080a 0x10142da82650e75)) (q (w 0x43407580ad038f 0x6bc2d4805f0b4a 0x15fa056c5b100ca 0xb2c226825b0aa2) (w 0x2c427083eb07d2 0x129c08880b50002 0x602f85a50806 0x11142c6830108d9))) (q (q (w 0x1d3c1f4815902c6 0x16a4088c0b50162 0x42db4273894e 0x16dc2ca82728003) (w 0x169403281af015a 0x442056c10d00be 0x4342ca81118952 0x16a4056805f0b4a)) (q (w 0x16a40a78065035e 0x16940868065035e 0x1ddc2d8406580be 0x2b625284a90b7e) (w 0x91c18986d70015 0x10d41ed83d90f66 0xddc03b833e829f 0x1204274830504e7)))) (q (q (q (w 0x11440a785bd0966 0x3b41f985bf088a 0x2cc0e382650eee 0xf1c05680b50b76) (w 0x100c2db84050b6a 0xf641ab86dc829f 0x16cc12486fd038f 0x13a4182837f0b5e)) (q (w 0x113c2df84b30902 0xf1c05a80b3088a 0x474263800a8a9b 0x33c06684370a82) (w 0x16bc12486bf07b2 0x3b425080650b76 0xf1c1f9826107ea 0x16dc08684050b6a))) (q (q (w 0x150602f85a50806 0x12cc1bb86fb0b7d 0x125c18284810656 0x15341f982550a82) (w 0xf1c05680b50166 0x53c2d884030b6e 0x169420285b50942 0x2b60c3810d00be)) (q (w 0x10d41ec82490b5d 0x43425080ad0b7a 0x16dc20285b5078e 0x2b602f85a50806) (w 0x6bc0c386c9032d 0x2ce03285bb0dde 0x11ba05ac689065d 0x53e0ac810d0602))))))))) (q (q (q (q (q (q (q (q (w 0x3ec01b858d0e9e 0x169405680af0162 0x10d42de454180be 0x165621484b30f16) (w 0x10d42de854d08d9 0x16dc180878b0942 0x10a405985a90222 0x56408684a90a82)) (q (w 0x3ec01b858d0e9e 0x169405680af0162 0xf1c3bb40b380be 0x16c42ca85bf0002) (w 0x2b4214878b0166 0x16ec37787788003 0x12843c5406580ca 0x4360ed84cc8167))) (q (q (w 0x16a43c584350b7a 0x10a400080b300ca 0xdc2c6814f015a 0x2bc058874f01f6) (w 0x6056805f0b4a 0x17e18583431021 0x412032c44f0df1 0xddc27c40ad817e)) (q (w 0x12cc1bf84e8815f 0x2ce1b183b48163 0x1d52088c40307d1 0xc3c29d40e381c6) (w 0x12840ef81bc829f 0x7f439441bd836a 0x89e113822d0dde 0x14ee24f82490645)))) (q (q (q (w 0x1ffa2a0c455105d 0x42d3454d86fe 0xbf41a383c08003 0xb0c23b86cc8783) (w 0xffc3a6458d81ee 0x11bc16c845e8b2b 0xbec23745a588ce 0xd0c16945a78876)) (q (w 0x11ce1a3847285a7 0x14822d4c1b10c19 0xffc14b452187fe 0x16be24f86fc852f) (w 0x5ca2d8c4990e45 0xd0c4194173881a 0x38e20680e28b67 0x14ca2dac4bd0bb9))) (q (q (w 0x6bc39e45b787fe 0x16f615886528b77 0x1d622dfc4a50ff5 0x100435845dd893a) (w 0xa8e14d82a28c1b 0x2c205ac4ad0169 0xac437640b1895a 0x1a0e05f87ea8ca7)) (q (w 0x1dc2284c0010a11 0xd407d46898016 0x157c2bb468d81b6 0xef617e83bc8abf) (w 0x1ef2364c2010f0d 0x7ac19946d78cae 0xd1c1db46ed887a 0x10142eb46f785fa))))) (q (q (q (q (w 0x1bf61ab83b48df7 0x1c161918271063d 0x10ca04dc09b0769 0x11ec1e883cd0252) (w 0x43e0c3810e8253 0x145a219c09f0fad 0xe0c274451784ca 0x155412e47098972)) (q (w 0xe0c1c2869e8e37 0x1244191471d8002 0xac41d84723890a 0x437142b18766) (w 0xb5600082d48dc7 0x13f22f9c0010be5 0x428044fd8002 0x142e000850a8a03))) (q (q (w 0x14aa281c0010a05 0x4296452b8002 0x149e00085268a5b 0x148a283c0010a0d) (w 0x408945238002 0x1600080048227 0x1a7a035c00100d5 0x43e4469f8002)) (q (w 0xb9600082e48e4f 0x1eea394c0010fe9 0x4b423440018002 0x147406e4733826e) (w 0x242c540dd8a4e 0x1476326800b000e 0x1cee18980710671 0x41239ec43508dd)))) (q (q (q (w 0x198a3a2c1090022 0x2023a6c4a5094e 0x572040c06306aa 0x6c4373415d8226) (w 0xdf41bc855a8e9f 0x1d5625686b48ea3 0x13ea0a0c1410895 0x92c18e4757841a)) (q (w 0x1dc60d885aa8eb3 0x11923bbc4a30645 0x1e0e210842305fa 0x9720bfc17f0b3d) (w 0x135a12ec55b0aa2 0x1e2e2108427093a 0xf620bfc03702fd 0x10942108249093e))) (q (q (w 0xf62319c4110c66 0x35c0d247ab8822 0x18ce31986568f77 0x109c211820109e9) (w 0x1cc07781a48caf 0x5fe0bf85d28f7b 0x3f42f581870f75 0x8040ac817f0802)) (q (w 0x17aa07ec6330ba6 0x1e1a07ec0fd035e 0x3f20bfc1870f7a 0x1e1c2f540fd82fa) (w 0xfcc12a832d00ce 0x80427a866b06fe 0x10943598641084e 0x147407e865f0846)))))) (q (q (q (q (q (w 0xa7c15282a90f06 0xa7e285871a8403 0xa960d682550de5 0x80407e840b0cbd) (w 0x17ac3c5866681fb 0x56411081cf03b6 0x87a100c0fd0c02 0x25410f42a9813a)) (q (w 0x126c185831e884b 0x1cdc191442786de 0x6c40c381a48bd7 0x49c09583ce8c67) (w 0x6ac0c381b6824f 0x85438f465f835a 0x180404a82008ccf 0x12cc26640fd81fa))) (q (q (w 0x2ce04b80b28403 0xddc1bf833d0c81 0x28403e83b300ce 0xc042e9859f006e) (w 0x119c20b82770506 0x1084211846b05c6 0x19ac326827781fa 0x11ac17e86010cae)) (q (w 0xa0e07e84210846 0x13a22e9c1af02fd 0x15ca300c381088e 0x9642ca46418a0e) (w 0xc0c2cf40db81b6 0x167e051809f0c9a 0x108421182fd08d5 0x9dc3db465781fa)))) (q (q (q (w 0x195c32683b306ee 0x108c23582e30b3e 0x3f614180fd0842 0x1d20b3c49b02cd) (w 0xd14386407583e2 0x148c29e81f484ef 0xa0e034850a83eb 0x1d7a210c36309fd)) (q (w 0x6cc1154423868e 0x14f61b083b48457 0x14aa2cfc0770e0d 0xac2326c1f303e2) (w 0x11d41f44657813a 0x1ace04e83b48cd7 0x2ba379c35f0f69 0x51c1f440af83de))) (q (q (w 0x29440a47078286 0x1c3624c83da814b 0x193238dc0d5020d 0x1cde110871f83ae) (w 0x12023c1c3990f81 0xb2c22645298a52 0xd3c24047878b2a 0xcac1658686869f)) (q (w 0x1524195478b870a 0x1ede1cc88028f6b 0x13323ddc21500c9 0x4f406f47bd885a) (w 0x3ea06fc0fb01fe 0x12a4384413d8046 0x137425884e88e13 0x1cf6208873c8f87))))) (q (q (q (q (w 0x1f1e33681871071 0x87a3e4c4b70999 0x17ba39bc2e50e6e 0x1ef23ebc5e30f06) (w 0xbf414341d983b2 0x1f223efc40b0f7b 0x3f43a447e183a6 0x1fd607683f68e93)) (q (w 0x151e2588547034d 0xccc02984290f11 0xc2620583088f13 0x832271c0fd09c5) (w 0x10441ee420d81fa 0x57c3be47fb886a 0x1b140e086a08efb 0x1ce43fd81330eca))) (q (q (w 0x4f2099c0fd097a 0x5c07d413d8036 0x5e09e8331003e 0x176200fc20309ed) (w 0xf6207dc5ef0eea 0x101c1ec413d8916 0x3f40fe4407878e 0x47607e811c83fb)) (q (w 0xaaa0fdc0fd03f5 0x3f436742ab81fa 0x1b3e07e86ee8d43 0x1cb2221c0fd0885) (w 0x3f42dd46ef81fa 0x1cb607e875c8b77 0x1b1a3aec0fd0ec5 0x3f43a946c781fa)))) (q (q (q (w 0x1d2e07e874a8ea7 0x22003c0fd000d 0x3f4005400981fa 0x177607e85dc8017) (w 0x5ba277c0fd09dd 0x3f4113416f81fa 0x1d8e07e87b8844f 0x99a278c0fd09e1)) (q (w 0x3f40b4426781fa 0x1a2607e868882d3 0x1ba23abc0fd0ead 0x1e6433240fd81fa) (w 0x1d9600385ac8dd3 0x15ea3dcc0730355 0x242c447ff8016 0x692401c0070016))) (q (q (w 0x5f41154815842a 0x20be07086ce8457 0x1d9600580090ec9 0x30c419c43907b5) (w 0x10e41ee483f8826 0xb42420c4130186 0x2c2b542d18ec6 0x79c168456b800e)) (q (w 0x1d8e10b880085a3 0x1d4c08748438d8e 0x1ffa422c49d0ea7 0x15ba3ffc0070012) (w 0x19fa423c07300da 0x8343ee467f9086 0xce019807c9087 0x21260b581750239))))))) (q (q (q (q (q (q (w 0x1d3a083c417020e 0x472425c4a1018e 0x1dea105c2110416 0x1472426c39f074e) (w 0x11b2427c39f074e 0x119a428c2fd082e 0x214e206844f02ea 0x20ea2b5c0090ad5)) (q (w 0x1b42ba483b830e 0x38410881ab00e6 0x12742d4810f0d8e 0x215e07287b890ab) (w 0x216603680730b15 0x1b1c3a780bf0415 0x13ac0a0821a8e9f 0x86e3d1821a8283))) (q (q (w 0x104c21a84990279 0x354082413d903a 0xfa432e47458e8a 0x107420d80d701ce) (w 0x187630e86ce8f47 0x187242dc0bf0419 0x30c220461d830e 0x110622983f48187)) (q (w 0x38a42ec5030ea1 0x4720b9c17304f6 0x65c0c98189017e 0x217e12b832c8313) (w 0x218621b824707b9 0x218e1b483710ec9 0x217a10dc1f30435 0x9341ee485f870a)))) (q (q (q (w 0x15ea064c4150192 0x10c2432c06d00e6 0x8440d646418c82 0x21a617c846e90cf) (w 0x96612c82570e51 0x124c0c684410239 0x892435c20b035a 0x5f4436c43d03f6)) (q (w 0x56407f486f8366 0x13d416f862690e3 0x28436f4873897a 0x21d621e81fc8dbf) (w 0x135a43bc0eb10d5 0x21d4348486d90da 0x1144236487580ca 0x93406783de90f3))) (q (q (w 0x91c4188688849b 0xf6c1ec84bf02de 0x173420286468d13 0x16c424586889063) (w 0x126621a84990e72 0x1be2344c6fb0cb5 0x11741fa46fb88ba 0x179420285c088bb)) (q (w 0x21f60fd81a490f7 0x1d740f481fd0df5 0x1266208849883fb 0x61c101821302fd) (w 0x1a0c0fd417f835e 0x1a0e17e873c8427 0x16ea37dc4990c8d 0x84c112473d8156))))) (q (q (q (q (w 0x1d12109c1b502fa 0x5ba3a2c1b301c2 0x10f4429487f8b62 0x47407e845c90a7) (w 0x1176176887881fb 0x1e1243cc2ed08c9 0x472440c44f08a2 0x144c1998883887a)) (q (w 0x221626c848b0982 0x201238ac1710e29 0x10ec3c2480588a2 0x222622b84e2910f) (w 0xb52299c4010a65 0x222e27684e903e2 0x22361758397076d 0x1f02155c20b0555))) (q (q (w 0x213c3e0488f86ee 0x224e1cf856a9123 0x1f244ac5570c99 0xe7c4014897806a) (w 0x219e07588669133 0x7340318355062d 0x145a031c18d0da2 0x61c3b841cd868a)) (q (w 0xd561a08426862f 0x2182213c1b11075 0x102c3cd45178822 0x1dc625286868da3) (w 0xb423cdc0a90f6d 0x128412642d1836a 0x1ede2058804849b 0x180214fc233053d)))) (q (q (q (w 0x6d430e46018956 0x20163c188908c3b 0x972382c4a30e09 0x1f6c42a425d8466) (w 0x21160d888449077 0x151a12cc23304b1 0x14d43714547891e 0x2156255888a8dc7)) (q (w 0x177241dc1b11075 0x85e25e8217041e 0x21861c68369076d 0x136419984c11105) (w 0x7de0fb84648667 0x4c40c0c2310301 0x1a42441c26108ba 0x116c11842bf857e))) (q (q (w 0x2fc373488b874e 0x9c14548918d8e 0x1f4018828a9137 0x21240708108913b) (w 0x127408781e30d8e 0x22863638188913f 0x228e2e684030c91 0x22962eb84030cc5)) (q (w 0x69a175c2eb1051 0x214c10648298926 0xffc331485380ca 0xffc2f348a78cb6) (w 0x7bc25d48a98bca 0xfe42498445035a 0xcbc12a806707ee 0x11ba366c37f0d9a)))))) (q (q (q (q (q (w 0x22ae11081590db6 0x2282456c0730b01 0x1dcc08e48a1893a 0x8fa3b9c49d0d8e) (w 0x22be004800b000e 0x22c6249818d01f9 0x1dcc07086150349 0x61c06383dd09a6)) (q (w 0x185642581eb0362 0x155c2a4834d0655 0x1b42d645498aa6 0x9143bd48b380e6) (w 0xddc1bf80fa916b 0x114e229846c81f7 0x102c442875d0446 0x88e1b782fd0782))) (q (q (w 0x151a45bc40b1109 0x171c24348b986fe 0x13522e3c49b097a 0x22e445dc4d90272) (w 0x7a443b875c9173 0x19c1ab840b116e 0x22de165829e90ef 0x170a1d7c15b075d)) (q (w 0x102435f48bd812a 0xb5c02d48bf878e 0xa7a027c04f011a 0x52c08e405b8036) (w 0xf0404386f6853f 0x5f4437846e9183 0x230e1cf876490df 0x11141fc83e10549)))) (q (q (q (w 0x11dc33984e903de 0x165a152c37f0d9a 0x14aa11fc23f0476 0x1e020e8c1d103ae) (w 0x6921fcc43b105a 0x11140f783fb0926 0xcb405a867304aa 0x123421143fb865e)) (q (w 0x2400582388d9b 0xa92127c253049e 0x1034129c4ad01ce 0x4e4460886a854b) (w 0x1034366888509aa 0x1bda366c36f01ce 0xd445b482d86ee 0xd603e832d016a))) (q (q (w 0x19c15585471175 0x6dc2e0882d006a 0x12b41f180950d9a 0x177c1b785d90d36) (w 0xd5c45c82aa8d9b 0x170401a854d00ce 0x12b41f182a5036e 0x178c051837f0d36)) (q (w 0x225a155c5d90d9a 0xc1c2b146cd80d2 0x1b7c19780b50596 0x2d61bf84ad065a) (w 0x177c11182a50bc5 0x88c2ef42a58d36 0x21dc01a42238d36 0x170434d80970762))))) (q (q (q (q (w 0xf8c10c80fb054a 0x3ee15582230bc6 0x16a111c1f105c9 0x16e197833106fa) (w 0x17ba152c2450645 0x1d9207dc0fb0f76 0xcaa155c36b06e6 0x1cbe33984bb0e5e)) (q (w 0x14820fec1fd10e9 0xbd423547a98f52 0x11ec2f547bb8b46 0xea404645eb860a) (w 0x13e026804f0116 0x892045c27d08d9 0x1d8a13ec17d036a 0x7843b2811d073e))) (q (q (w 0x82440981e703d2 0x1d94168817e83c3 0x204c0f0867b06d6 0x82424d87c503fa) (w 0x6d405f819482ff 0x21b40fd848f03c3 0x79c0be81b504fa 0x7f6107881283d3)) (q (w 0x22a104c5dd0ef6 0x22e191831f082e 0xb5c21e812f08d5 0x4f425f824e841f) (w 0x1f14402413d903a 0x138c10786c485a3 0xe2c404420f88aa 0xf2c0f386fa8717)))) (q (q (q (w 0x11ac17a859c8753 0x1e2221ec15902c6 0x12340f3849b0c32 0x22243b946198d16) (w 0x198a37dc36f0dda 0xcba3c4c06710ce 0xe5c0474805905a 0x82c443808f80a2)) (q (w 0x20426a880500ce 0x126c2468305061a 0x1dcc211811b06de 0x12a41b786ed0df6) (w 0x95402882e0900b 0x20b6197833106ee 0x20b4033820b011d 0x10ec3bd82f108b2))) (q (q (w 0xc14186808109aa 0x46c1b7849b091a 0x23e3ae83328103 0x9fc0a9824b0e35) (w 0xc7c191808b0502 0x3840ab408b822a 0x147422c81fb00a2 0x123418684d50876)) (q (w 0x23c08a817d0116 0x22e24d81e90936 0x147208dc29309c5 0x4720abc36b06e6) (w 0x13040618849106a 0x30e20984350916 0x169c22b88610f09 0xd1c17e841710a2)))))))) (q (q (q (q (q (q (q (w 0xdbc376877302d6 0xdbc1a3888c83d3 0x30e061813c84ff 0xa061a382f7076d) (w 0x1fba149c0e10eb9 0x1bb43b942f78366 0x169e1d388988667 0xdac2ee81fd1005)) (q (w 0x179c2d3867f0ec6 0x19fa0fec7c5097a 0x204c36b836b073e 0x17ba10bc5e5042e) (w 0x169e24d86050fa6 0x454007c171001d 0x17043e985c28bbb 0x155c39b471b8936))) (q (q (w 0x74411047378ed6 0x169c0bf85d88ebb 0x1a04426867e8fdf 0x1d8c104467f8f8a) (w 0x12f433f836b109a 0x169c0bfc17f0f8a 0xa0c14c42098fde 0xf143b582998f22)) (q (w 0x202c07d80b50bce 0xdfc1d982b10a6a 0xd5c30c84a9080a 0x25c1bf84050762) (w 0xf1414c45a78e36 0x2d403388670bfa 0xec43b583570666 0x14d440582b10766)))) (q (q (q (w 0x61c254837f080a 0x25c2d3871b0bb2 0x126c3e940b58412 0x2d605a85fb0bca) (w 0x17e424d87d30bc5 0x204c44940b5816a 0x175c3e282150f82 0x83c46187c08413)) (q (w 0x1c84222811a841f 0x1940fe853301e6 0x101410e822103de 0x83c0e784870852) (w 0x1f1425e849b09b2 0x223c1d8411b813a 0x12a408d8357013a 0x8143c4832c8237))) (q (q (w 0x1c020fec2c70586 0x7f42ab856303a2 0xecc1d882b106b6 0x189433484050952) (w 0x14820fec13b013a 0x83e29980f381e6 0x83c331840b08a5 0x58c3d885a30602)) (q (w 0x744226822102b2 0x19a429c85570afa 0x144a107c13b0c4a 0xf0c1e286630816) (w 0xed415782b3079a 0xdf41bc820f06c2 0x7f604e840503fa 0x294110870703a1))))) (q (q (q (q (w 0x2742ab856302c6 0xabc15983cc814b 0x29620283c5014a 0x198c20588811105) (w 0xdf41bc82e3014a 0xec41da878506ee 0xccc1ab836b06e6 0x17bc0c3809d03fa)) (q (w 0x82408d86690c4a 0x12a405a82190992 0x46e0eb8432814b 0x16340fec5630d3e) (w 0xac41ab83330276 0x2743b583b30762 0x12a429a880b0b82 0x1632104c37f0ac2))) (q (q (w 0xac439b820f8952 0x158429a880b0766 0x274254820906fe 0x85a052c0b5014a) (w 0x7f2104c0a50f8a 0xecc158876b041e 0x4ec0fec37f0ac2 0x27430986550666)) (q (w 0x196c1bf87af0bca 0x2d4052809d0412 0x1d72104c2d1014b 0x1a401a421785ca) (w 0x158410b850901b6 0x139c07985f2806b 0xf14110821d03e2 0x74628481d081e7)))) (q (q (q (w 0xe14079c0db01e6 0x1dda10bc0350706 0x216424882998496 0x192420588670a26) (w 0xccc09d8187042e 0x1734325860f0bc6 0x194405a86471062 0x60210bc0a50412)) (q (w 0x1b44130813101d6 0xbb4205845108ba 0x60407986488303 0xebc01a83770706) (w 0x86410b81570582 0x20c42e6864b0c1e 0x82432880b50c8e 0x29605a8095014a))) (q (q (w 0x1fac1ea80cd0239 0x18140f385b110fe 0x119205ac7ef02fe 0xecc079c2e30822) (w 0x12c42748445012e 0xdfc21a84a9103a 0x2d41bf881b016a 0x56423540b5814a)) (q (w 0x5fe1d9822105c6 0x1eea0c0c49b0645 0x1164110815902c6 0xccc04e8181049e) (w 0xf2c26485cf0bde 0x12fc24684e5086a 0x82634c81cf103a 0x13a4222809d02fd)))))) (q (q (q (q (q (w 0x207425884350952 0x8241bf8699039e 0x5640f7882a8413 0x1d9422a8221043a) (w 0x85e0e784350bde 0x115c10e80af02fd 0x73c21a87850d8e 0x5fe22c86c6815f)) (q (w 0x8840ac86db08d5 0x10d410b80af02fe 0x73c1b9836b06ae 0x3cc1da40af8412) (w 0x66c066811d08b2 0x1a4424787850bde 0x27405787390b62 0xdac1ab84350936))) (q (q (w 0xd5c2a6820906e6 0x2be05280b50412 0x2bc05283a90bc5 0x3ce0b8811c816b) (w 0x93c22c843d0e21 0x12fc2f186c70302 0x29421a881d091a 0x2bc05a85f90b9a)) (q (w 0xff443c4171839e 0x167417a85dc82ff 0x14411080910132 0x178c3638459087a) (w 0x73c0b8837302ae 0x17e42e680a5086a 0x5fa0b8c0af016a 0x6b20bfc8a308a2)))) (q (q (q (w 0x3a0c0c1ef10b2 0x24404c859d05ea 0x35c0288181043e 0x47422c843d01f2) (w 0x66c05b80cf019a 0xdcc0ab817f0bc6 0x1ce42d88699091e 0x173405a85f902e2)) (q (w 0x126c0528435015e 0x8cc11a832a801f 0x1dac1078556814b 0x57c32683b30562) (w 0x2be1bf8221043a 0xaa205ac3ab001d 0x5c604e82210e3e 0x19a20bfc20f0765))) (q (q (w 0x1dac03541818a6a 0x2bc0bf81d7075e 0x5fa0ebc09d06fe 0xdfc32b417f86fe) (w 0x13a40a3844a8413 0x85e23b8673041f 0xcac197802104b9 0xde41ad83b08043)) (q (w 0x954194889c846b 0x75e10481d684bb 0x1972104c0090479 0x4f2032c66900ca) (w 0x119c17182d90dfa 0x10d4209817d1046 0xd5c0e788aa827b 0x10d425e84e50e72))))) (q (q (q (q (w 0xb0c1ad87288553 0xecc1d882b1065a 0x1d44173853c855f 0x14042878039055e) (w 0x1aec3a240398a06 0x4f40be8417011e 0x210c363408f8936 0x4f60c381b103d6)) (q (w 0xec41718357011d 0x23e2ec80b50766 0xe7c24b80070411 0x21cc22b811d0386) (w 0x1bfc0f7862709ea 0x171c0e783c9101a 0x126c3e2867b09ca 0xec41ab84bd01f6))) (q (q (w 0x6c01c41c3811e 0xe6052807d065a 0x7f42ab87a502e1 0xac425480a5046a) (w 0x70c0c085ef02fe 0x112a047c08f0952 0x5c635a870903e6 0x17ba0e1c7750bfd)) (q (w 0x23c1bf83770f82 0x126c0d88752811f 0x1d1c448874a83fb 0x12a401c80670362) (w 0x126c05a808f01e2 0x69442d86e68413 0x1e8c09e81b1030e 0x2d4254849b0412)))) (q (q (q (w 0x79c109413d811e 0x84e25480388413 0xabe05a883b011d 0x20340f786ad0d8d) (w 0x1362168c1b1039e 0xb4437380bf0e92 0xd5c033849b0362 0xabc0c083b10426)) (q (w 0x2d407884a9027a 0x7f4047413d811e 0x1b445641fd816a 0x84c168810e8427) (w 0xdfc41d81fd062e 0x23c05a849b027a 0x4f610681a4811f 0x82047c097011d))) (q (q (w 0x15242c1821702e2 0xe41d982b100d2 0x5fc1bf84a90a9a 0x17f41ff85fa8043) (w 0xe410488a88073 0x12620b8c08f016a 0x6cc0fd81a50526 0x18541ec84930bb2)) (q (w 0x5c421a82491082 0x23c1fe80b50936 0xccc0b5845282e3 0x824129860483fb) (w 0x214c04783fd01f6 0x23a0b8c0b502e2 0x38445042099152 0x211c0d442178362))))))) (q (q (q (q (q (q (w 0x61c18b81b1042e 0x185c32e8020842f 0x2114453821707fe 0x2d407880a30412) (w 0x6b2010c171011e 0x22cc24988290202 0x21043fd83d90416 0xff424d82490192)) (q (w 0x2d40108435011e 0x212407081048193 0x31c42581e30d8e 0x2d401080c90362) (w 0x3ec010c08f07fa 0x109c039823e8193 0x38c13a83208203 0xc3c44f88a102e6))) (q (q (w 0xc5c0d8849b0202 0x8404783fd0192 0x1fb42114021816a 0x12a41b786f706ee) (w 0x8842848222811f 0x170a05ac095043a 0x2ac2ec40c98156 0x38e007836f0782)) (q (w 0x10d4124841103ed 0x21843c0877a8203 0x1f4c1998081111a 0x12a424d80e30dda) (w 0x3c1a382fd06de 0x58c05485908103 0x151c26c81cf0442 0x6dc04780670fae)))) (q (q (q (w 0x84254849b0b82 0x1bdc1bb83c10122 0xfe2071c21906de 0x5c61a3836f0936) (w 0x5ce44688610ad5 0x223443080350dad 0x20141d780a50302 0x38c37d817102e6)) (q (w 0x2441bb81010102 0xd1c17e83c10dee 0x12a4193800f06de 0x20605482ea806b) (w 0xa61488029050d 0xf02052c0730359 0x134c43740e38156 0x55c20b82ed08de))) (q (q (w 0xd42fc817d0116 0xdbc071408b8042 0x22343bd41018116 0x5c417e834710c2) (w 0x22e045810106de 0x2282080c27f03d1 0x6c418b88590d5a 0x55c108874e82af)) (q (w 0x842f181578936 0x17bc1a3832482e7 0x40601a81730202 0x136c0d886ad0ee5) (w 0xbf437b80670d76 0xdbc047841702e2 0x564428408f83de 0x24425d821f088a))))) (q (q (q (q (w 0x23c37b83c106ee 0x40401a817306de 0x30c40e408b8116 0xd4045817306de) (w 0x3a045c0fb006b 0x3e045802102ae 0x25405a806900f9 0x14c28986c68043)) (q (w 0xd1c3af87f30922 0xd41b786ed0816 0x292029c00f0116 0xbf40fe408f81da) (w 0x3c1b78035081e 0x18ca007c0530116 0x25403e403581ce 0xfcc08c811c80a7))) (q (q (w 0x122c26184c50a26 0x80c22784f109ea 0xd5c16986308117 0x76c3cb40a58dd2) (w 0x8542ff80650cca 0x17a403b86690e7e 0x100c3b740658c7e 0x40603b83908187)) (q (w 0xd1408084950f39 0x46603b863e8203 0x1b9c36581eb0cc9 0x1d2c25085ff019a) (w 0x19a42f4841f0e7e 0x17a40c387a882af 0x106c08c81570caa 0x19a403281010c96)))) (q (q (q (w 0x2c2b441018c7e 0x1ba208cc009000e 0x14020abc66506c6 0x8c12d854f0c36) (w 0x106c14a83e707d2 0x8e03284a7083a 0x19540d982a90bfd 0xff420183ff0ba2)) (q (w 0x19433481570046 0xe940e140238202 0x19a40ab80230146 0xd1432540238c7e) (w 0x6c406185d082af 0x9542f4841d0836 0x1dc32581570d4e 0x19a431f81010046))) (q (q (w 0xddc29a402380ca 0x107420d811080cb 0x19625280648187 0x40631f80770ce9) (w 0x35c1f782650cb9 0xce412a8495035a 0x1a540f78077067a 0x1994252841d0836)) (q (w 0x44631f8023068a 0x15a20abc3450e75 0x6c42dc81570b52 0xdc408c4157830e) (w 0x3ac199411986d2 0x107c27581ef035a 0x5ce0c384a50836 0x30c06b86eb0359)))))) (q (q (q (q (q (w 0x106c20f81730cba 0x174403b8187094a 0x8c2f4811902ae 0x19408081110c7e) (w 0x1e42b440658046 0x1dc0d340c380e2 0x106c20f84eb03de 0x30c133833a8203)) (q (w 0x182440c834306d6 0x294318830b05a6 0x4040d885d1003a 0x192c25281870c7e) (w 0x8e01180650bd2 0x1961c683670771 0x1f3c162847b0655 0x1cb40ef816e814b))) (q (q (w 0xeda061c22d0dde 0x17da080c36905fa 0x18a2088c5f5001e 0x177a08cc101068e) (w 0x5ce08c8157801e 0x6c40c3820b0fb9 0x7ac01b85c90303 0x132434e84d90d8e)) (q (w 0x2a42cc84bf06d2 0x842e441c3801e 0x70c3c181810c6e 0x181c31881eb039e) (w 0x1a7426c800f0d8e 0xef425f83690992 0xda40b9868b0222 0x4041a28119097e)))) (q (q (q (w 0xbe01781ac8043 0x82080c3890041 0x6bc0ce4021871a 0xcda088c0ab02ae) (w 0xd542f0411984be 0x44608887db0bbe 0x4620b9c4a50c89 0x1f7a08cc38f068a)) (q (w 0x1c401823904ce 0x6061a280090016 0x67603c80710471 0x70e091879f0a4d) (w 0x77e0e7842909a1 0x1fe177807f03d9 0x1f400c801b07d5 0x63c3b44019852e))) (q (q (w 0x27c380401b8626 0x78e055822a813f 0x6220f4c00f0c55 0x17820c4c1b50d9e) (w 0x49407c415782ae 0x1ce205cc0b90a66 0xb2434f41ed897a 0x7f61b6872a83ef)) (q (w 0xf9a104c3630da9 0xeea108c3e90f9a 0xbfc13b421786ce 0x1e342a882108447) (w 0x8b6251831a8457 0x14a11fc187092d 0x128c3f4405380ce 0x1cfc015873484a7))))) (q (q (q (q (w 0xe1a13ac187035e 0x169213bc3c50e0e 0x4b608a812d026e 0x1e5209bc0150639) (w 0x17c31b406f80de 0x9ae135871684ff 0x4dc1b68367000d 0xd040378119026f)) (q (w 0x1a8c2f742938616 0xa4c32882958bae 0xa5613f82948527 0xc2c09b838f0671) (w 0x128c19041378682 0xc2c09b80d3052f 0x183433140d38682 0x196c05b83930306))) (q (q (w 0x5412083410bae 0xa4c14a865101a6 0xce2069c63704fe 0x229c358413786a2) (w 0x2dc34281838cc6 0x1bc120865b0616 0x22402e406f802a 0xd0c037405780ae)) (q (w 0x196a037c63704fe 0x4dc18e40898306 0x1944050807d00ce 0xbb417e82f90f0a) (w 0x1cca09bc30b050e 0x3520c1c1150d72 0x99413c8183052e 0x4402185a3026e)))) (q (q (w 0x4620b830b0062 0x35614b812d01a9 0x99406a80c50bdd 0xc2c20b8011051a) (w 0x18dc13f80d300de 0x882008c6370686 0x84a037c12b024a 0x10ac00040d3818a)) (q (w 0x198c044853301b6 0x19b406985d7016e 0x443228637001e 0x1b3c0cb40018cb6) (w 0x40d781870f96 0xc6370946 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76775202130120809108398206),(1,1777731),(2,47283429367814),(3,119860593524869),(4,119860593524871),(5,119860593524883),(6,657604719426961424),(7,16980287575),(8,139652406485118),(9,53198824209243672341971077),(11,35667148993257142550298631),(12,35667149065325185773862919),(13,14429667475),(14,1026920227353051177),(15,140204511576257),(16,16980386011),(17,876630),(20,1044953874766004359),(23,896320791397974151),(25,17593662578695),(26,127006345175209),(28,1035953271506542656),(36,123709555335328),(39,42207532655818064223487422742362464392),(41,10133970952),(42,76773910803985302521897000),(43,8228184702363708260488),(44,1035950524204638342),(45,35667075251319595516215305),(47,15369691349),(49,619043772456578838027178574011),(50,8302021240249244057760),(53,21103644601263457654040081686669410348),(55,59927746158624),(58,572022031244599355),(61,15369412777),(63,623986162184127141704098824339),(64,1013430876934627473),(65,118210252128422),(66,140204712902863),(69,140203303690433),(71,127006345150599),(77,53332488618001),(79,35738154770449),(82,35667149065317488052002886),(86,70124486754715918436475046),(87,2576128492271751800856476037488672),(88,572025879535558743),(89,8389402704),(90,38387305779781416283086854),(92,3837386693621563334694),(93,160531650773029),(94,572025876515348512),(97,1013416031379955872),(100,1013402285940146216),(109,463926292795170823),(110,32038674249289998237229062),(111,88859885123832280323784710),(113,123709823819969),(121,102266461061265),(123,4686022498754461556768),(125,139103724535895),(126,77077581330138582339649705),(128,139103322202327),(131,837762450564874376),(134,68727664902209),(135,134153036538025),(136,16980385985),(137,1806001728584532012),(140,123709488251087),(141,4362444817),(142,12483674284),(145,563000535318634528),(147,468429893160902701),(148,110016824845891427021455428),(152,130857454665901),(153,1148557008570138820),(154,125355601207437),(158,1148519071996018854),(160,7423676388583081251012150938812476),(162,119860996194508),(167,7969952807730374049939),(171,16980295860),(174,4649056922773817245740),(179,139102986625237),(180,106115355779241),(182,1040435979876712623),(183,12953534641),(184,139103322153165),(185,139652338999382),(187,8818075149170713051206),(191,572010484829118496),(192,8302016736099391078502),(194,5172564151738129653347540500496454),(196,1098984424098611369),(201,103366442524836),(206,118210721669252),(221,140202632290485),(222,1031430430090764457),(225,119688268305298858082418720),(227,604184865318429943426855182458),(228,1099002567986733211),(229,981902380337037398),(230,127008694296791),(232,3911007016940053315590),(235,38387305919405099762327593),(236,563017030409134125),(239,130304812490844),(240,73751596286481079238762665),(241,15101075625),(244,139103254085719),(246,140204712960188),(250,3910998008641085620268),(251,2150170653798176453410861072367660),(253,12953575596),(254,1013428677710028960),(256,69827377856572),(258,4353927054535982620742),(259,69827377741886),(260,69827377856609),(261,1564844),(262,17114325164),(263,906210496653208160525018054719),(264,807172572984498698003656917070),(265,139648111247486),(267,8302034752697594978464),(269,4686022498752313917487),(273,1013430876867133585),(275,1148524020201070752),(276,1148524020469465248),(277,11601985140022611045789817076392574660481166966850),(278,8117540287063797563573),(279,80273342496835),(280,1071978770998018193),(282,53332421566496),(284,108311694327940),(285,109411205955716),(286,116008275722372),(287,1126034062429536437),(289,21743894597),(294,1044961022799421573),(295,1031444175731146949),(297,990912328840544437),(300,3911173663871906447431),(301,1468220762757849094),(302,70125372265940914912419872),(307,981902929958592644),(309,8523409190731657134287),(311,1035945575865442438),(313,118211594469471),(314,140200686035079),(315,35667149065325183559393312),(318,869299194305093801),(320,1013431976714739917),(321,224855966892055),(327,1040450275608494216),(331,972894631594852533),(332,990909030104211589),(334,112709740839044),(335,105015844151468),(336,113809252466820),(337,138553499295951),(338,1098999269653364941),(339,120406322233476),(341,1139532216055480500),(344,53332622811168),(351,9408979025752925774012),(358,38387453479846891496267846),(361,125908847091925),(362,314470321470415540720478142508),(365,1004367593928802374),(370,14905446628855839596585),(373,1013430876934627488),(379,1148524020469465257),(388,140203236311206),(392,999919528296767638),(395,117110136447109),(398,120960776315076),(406,51682885550102),(409,139102986346670),(423,4353873005292334759986),(453,1148555359436939483),(458,140202833731774),(470,134153372082237),(471,571992889958408224),(484,15436906723),(491,1071984270167023791),(494,1062977070777794724),(496,1071984270166614182),(504,131404995559591),(509,571983914862439014447174049814),(515,1099008066954502340),(528,8389402718),(530,4362584112),(536,1639370194458083372),(544,1044962122311000230),(545,9298230997419579539660),(550,1648386740299874350),(559,1144045712428351662),(569,125909182619784),(621,123710025072820),(623,69827377725500),(625,140204713033900),(626,140204712960220),(631,140202632290476),(632,140203236270257),(638,26105888774),(639,6510329948),(640,26374324230),(641,26642759686),(642,103912238432348),(643,1751958533056086060),(644,27179630598),(645,27448066054),(646,945855437886111891),(648,1071986469256954001),(649,127558852821167),(650,106115490029744),(651,15369609380),(652,3252517),(654,1008926177124515936),(655,9003024536647971258573),(656,60480052568102),(657,1769972931565568044),(658,26642694195),(659,1783483730447679532),(660,14757944762999943872570),(661,1819512527466643500),(662,1842030525603495980),(663,1148548762098712766),(667,14352044320389790793794),(668,14499618272979467206722),(669,125908847075538),(671,752158315127275528),(672,140203303493808),(674,269902968788186869195566759980),(678,572010485164728385),(680,3252551),(681,3318087),(683,14942340130748496445506),(684,68725987065921),(685,14610298737421724516418),(686,3219821),(687,2990417),(689,32039854998555396720312336),(690,104465551245351),(692,80273342496875),(693,981897982156013608),(694,140203706269883),(695,1026900988382969956),(696,116558031536260),(698,864771401797632064),(701,1134987379439861884),(704,1143994578694602878),(707,963850593599782998),(708,1035908187637710950),(709,1008886589873487968),(714,56631627399206),(715,1044962122311188649),(719,123709958054101),(725,7859141737249454235781),(726,98965845491844),(727,1031448024491663570),(729,125908511531215),(730,1148555906575171765),(731,59380540940324),(733,12953493664),(734,563017030409265229),(735,69827377520690),(745,8486371573100229017768),(757,73752592523208713873023012),(768,572024229798355023),(772,118211795656837),(776,1013430876934693071),(782,106115557138601),(783,7969961829224419688456),(785,26038861893),(800,32947139744644019507281964),(806,14905541226988472623148),(809,563007134804615245),(815,864795593335423126),(819,17114808545),(821,4538430527368699109414),(823,104465954152598),(824,572025878461734974),(826,123709488226454),(827,972894631594729605),(828,130306355986532),(830,680108420758126662),(833,139103590686896),(834,1040450275608510614),(835,572025880072536158),(836,1144039660952993897),(838,468430988847120391),(839,572025880072536126),(841,122060287959175),(842,69827377872958),(843,120960776315085),(844,139103590645948),(845,2072821),(847,262470492037476332793191841836),(848,134152768102550),(850,1098981675520925843),(852,118761685926023),(853,1071984270166769833),(855,14429986997),(856,468430992873914404),(857,53332488618049),(859,9335065933273479381197),(862,121504424476732),(863,1044961022799683748),(864,9003029041896664555698),(865,13540387581146570522690),(866,140204713033950),(867,139100905971886),(868,12953493654),(870,47831507533831),(871,106115557138606),(873,127008492937429),(874,69827377856604),(876,140204578291884),(878,130300517498972),(879,53329065590801),(880,9003029041897000100018),(881,314473646569875856253933592620),(882,563017029805252677),(883,1098981675520925860),(888,1098979476296319149),(889,563003284902903825),(890,140203706245310),(891,123709958095061),(892,140204713033918),(895,1126034062429560979),(897,1040437078246555688),(898,990909030104359093),(899,4353900032388126728239),(900,69826371084375),(901,76171329511625752432779442),(902,9335115478367811158180),(903,1098997070764351684),(904,4362567728),(905,8389140528),(906,936844940499099784),(908,1099002018566676676),(910,2576128491667288936085707345477676),(912,4353927054535982620710),(913,124809335447748),(914,1098981675722277045),(915,477416198540476460),(916,3911115110478942584838),(919,571996608583544968053508464702),(920,118761551593565),(922,1148524020201046182),(925,122060287959187),(926,15101075637),(927,140200686035094),(928,77078245228254560880230534),(929,1031425481885761669),(931,101167217893526),(934,17047535735),(936,119687567288493311217205314),(938,572010485097619518),(939,1148555359906676908),(940,120960776315013),(941,1040455223477338247),(944,1099005867797004493),(946,119860593524916),(947,1135033556780195901),(950,1098984424568430756),(952,69827377872990),(956,134153372139701),(957,981897982156210240),(958,35737148137504),(959,122060287959250),(961,17114833121),(963,110621361574201334557949990),(965,4686036009552672604239),(966,119688342092277903713206338),(967,122060220833942),(968,35667149065323536439697440),(969,17114521813),(971,16912310332),(972,8389484636),(973,140202833838225),(975,68725651284027),(976,8389361723),(979,134153036538020),(981,1099008066820260036),(982,1044943978355630216),(983,121502545199136),(985,108312969494662),(986,807172572689305748030863581190),(987,15503999183),(988,104465954029703),(990,1044958823105216708),(991,562985690770808864),(992,17114833118),(993,5132053815797784654234915712122974),(994,140204712829133),(995,9297974255951700541564),(996,68726724984891),(1000,1135025313731870844),(1002,14647264298557686562874),(1004,1148547662855405744),(1007,1040455223477846212),(1008,68726725025851),(1009,121508719468666),(1010,1148545463832150192),(1011,486445941273698372),(1016,972895731307823254),(1018,1044962122311188615),(1019,1035925232349929606),(1020,123709958062240),(1021,139103590449316),(1022,6510313552),(1023,1135026966690889852),(1024,140202632265903),(1027,1148545463832297679),(1028,140204511650014),(1031,68723839320096),(1032,125908578640082),(1034,140200082030758),(1035,1148541614534819985),(1036,139102651064525),(1037,14831853662),(1039,4362584124),(1040,8389140542),(1042,35738154827793),(1043,1071986467646464175),(1047,869298644079419559),(1048,1026943871617933408),(1049,9003056068993060544676),(1051,1044958823105200264),(1052,140199679279254),(1054,125906430894244),(1055,1099004218327802025),(1061,125906699329705),(1063,1148541065248735328),(1066,2576168108166656024956687278940204),(1067,104465954054279),(1068,123155436830816),(1070,32040113316027771239546886),(1071,572013783364001814),(1073,1139534415615606964),(1074,138548599619708),(1076,129757943013552),(1080,797194311400980488),(1085,125356406538345),(1086,869295895099048102),(1088,1076487319165960318),(1093,1148544912465641617),(1094,123709823844559),(1098,2576128490155799620174094575067180),(1101,8560226107788530868359),(1105,1035951070872674400),(1106,1144040760464621673),(1108,126459139489897),(1111,124809201172684),(1112,9408884439711028183209),(1114,8043739796120914100288),(1118,105564390883361),(1119,127008962683044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc00080cf0425 0x436485ee8003 0x22618782968003 0x1a82069c1db0cd9) (w 0x17bc25181b10426 0x59206ac5ef018a 0x142429880690066 0x87409f852b0a46)) (q (w 0x3542eb40338442 0x90c27e854281ab 0x191425480170c4a 0xf4423f80b70022) (w 0x35405b840508fa 0x18dc007866d0856 0x57206ac0110c8a 0x3e421281bf0286))) (q (q (w 0x101a096c0b70cd2 0x3c424f88a50492 0x74c0df881e826f 0x19a421885730a0e) (w 0x191431b800f0cda 0x35400086050022 0x1e7c29285268287 0x4b40ad81430572)) (q (w 0x1914007866d0cd2 0x4dc00086050022 0x18dc21480d50cb6 0xc42398650825b) (w 0x57c03780ff0146 0x18dc05b8137025a 0x196c21480010c0a 0x31c2f7412d81aa)))) (q (q (q (w 0x35432d812d0bae 0x3c3368479021a 0x181400886450c6e 0x3c06940d58002) (w 0x4432280010c0a 0x430287110c6e 0x175c09b868881a7 0xec416282e8825b)) (q (w 0x17ac00b4137876a 0x5e2ae85010862 0x1741e2803101bd 0xf2c2f581350902) (w 0x146c28485770862 0xc0c36680b7002e 0x10a4328812d0152 0x1f241ab82b906c6))) (q (q (w 0x168c0ae879f096e 0x19a42eb816302be 0x4fc0ac84a30c4a 0x17bc0ed8095043a) (w 0x5e00784a90cda 0x84c2c0807f021d 0x6c405f80c510ae 0x76c10e81ef002e)) (q (w 0x17bc25180d3012a 0x19b4000860501aa 0x18dc0088645001e 0x460ed88248003) (w 0xe24188401782c6 0x1fe13287de80bb 0x34e251830f063d 0x1a06ac43f10d1))))) (q (q (q (q (w 0x1d9206fc26704be 0x37c19d410f86ce 0xc2c40c878f073a 0xbec3b2412d80ee) (w 0x1c42d6413585e2 0x115c06a86d88287 0x5bc2a0846d0eca 0x1d9206ac4c50986)) (q (w 0x9ac03f81cd048a 0x147c087407f8616 0x22a424f82d30b66 0x1fe1a0830b00fe) (w 0x10c2c880a100f9 0x1a14033828f0062 0xe743b2410f8616 0x1b4c08782f905ae))) (q (q (w 0xd0c02f88a910f6 0x17c03f85e280bf 0x1fe0ac846880bf 0x178a087c6b30bb1) (w 0xc0417e85910136 0x177a04dc35705c6 0x1d9202fc15700be 0x178a0b2c39d0746)) (q (w 0x205a080c1570202 0x218c1db418385fe 0x55c2f182fd068a 0x55c0b385de839b) (w 0x59c15585de82cf 0x74e0ab825f02cf 0x178c14d83930399 0xdbc2ef41cd82ae)))) (q (q (q (w 0x7343b286110bc6 0x55c2f183450202 0xcf434981428203 0x74c13981568287) (w 0xd0c3ac8142839b 0x2841d883570bbe 0x59c0e982310b22 0xac20a1c10102ae)) (q (w 0x8442a78539012e 0x13a42f384750972 0x176c0a1844508a2 0xb0402f83270bd2) (w 0x59c04285ef094a 0xe8c0e6810102ae 0x177a02fc16702ae 0x17e02f81570616))) (q (q (w 0x21622a83a10d89 0xeea080c20f09d9 0x17b20a1c3bf0136 0xddc40d416780be) (w 0x74e1b68764839b 0xd440e685e3071e 0x73434b8164839b 0x594185877e82cb)) (q (w 0x7361bb842082cb 0x59a0b2c34302c9 0xd9c0e9416786c6 0x29616180a483a7) (w 0x4be0e0812f053d 0x181a0b9c4a902e5 0x1fd2107c621001e 0x334419421384d2)))))) (q (q (q (q (q (w 0x1024120c4a1078e 0x47418a86c084bf 0x99e3db85130ffe 0x61c0cb81a10a19) (w 0x61c21b826684d3 0x84c126857b0942 0x97e12f8409078e 0x3ac1eb81550359)) (q (w 0xb743b0800a82ab 0x12841e383f704cf 0x67c0cb426b862a 0x2a0cfc1870382) (w 0xf7c1ed82bd0f6e 0xf1c031866f0322 0xc4c187848d0942 0xfd2031c31500c2))) (q (q (w 0xf1c031819f04d6 0x99c1fa40638942 0x18c24b84c707ee 0x9a425083c7030e) (w 0x18c24b81c9038a 0x18e2508187078e 0x66a0c8c1db0be9 0x128406683db0272)) (q (w 0x47403681548273 0x61c1e380630272 0x15c41e3821280c7 0x2c42c5413980c6) (w 0xf1c12681388163 0x3b4126823a8273 0x18c1e383f507e6 0xa1c1a380b082ab)))) (q (q (q (w 0xf6421a846104be 0x22fc000823b0b0e 0x113c109824d0492 0xf1c09c8155088a) (w 0x1fd2058c0630942 0x1144003413984da 0x162a0aac23904a2 0x10d42bd81810412)) (q (w 0x10a414e82a11102 0x5541ef83d9019e 0x3ac120811d0dc2 0x61c1f183f707e6) (w 0x2c409c80630942 0x10240588265078e 0x2c60ad815c80c7 0x3ae24f824f07b1))) (q (q (w 0x4e61b3836d0ad5 0x55612282f90521 0x134409f82b30d3d 0x48c3cf8221043a) (w 0x67e36685028303 0x13340a082b90d85 0xd2c25984a509be 0x81c16784b3099e)) (q (w 0x131407e41418d2a 0x104438640fd8916 0x52c36c41c1886a 0x13ea0a5c7e51012) (w 0x5de258847502ee 0x51e33881470d0d 0x1a920e4c399109d 0xe4c2cf42098946))))) (q (q (q (q (w 0x7860f281e08483 0x88a127c36d0501 0x100405c42238152 0x29625780a48173) (w 0x70a128c4ad07f5 0xffc00c41c38f32 0x6063cc81808033 0x97e33083ff0cb1)) (q (w 0x7e40fd81690159 0xe2a01ac0e7006a 0x10142ea40ad8986 0xd2c26741f98cb2) (w 0x4841e74265896a 0x99e0d7887c8243 0x9a631e800f0c5d 0x9ae16482cb0ee1))) (q (q (w 0x9b616382c50ee1 0x124c0c6883f0239 0x175400785c884e7 0x85e1c6821684f3) (w 0x31c0de81690209 0x21940d54105836a 0x130c1cf84f682d3 0xfc444d80ee837b)) (q (w 0x7e403185ec84ff 0x7e62ea84030cc2 0x1f9a140c1870351 0x57c3df428f87fe) (w 0xa460ed818082bf 0xec41da82c506f2 0x50c0fe84da8527 0xa562ef80ab068e)))) (q (q (q (w 0x49e21681270401 0x52a0a1c3990285 0x2b427c81350262 0x14dc31140ad889e) (w 0x4d604881428263 0xddc25680ad0bdd 0x3ca0a1c32d0662 0x129408040f382f6)) (q (w 0x155c2c1837f0966 0xf8c2ed85e901ee 0xd7c1ac84b3094a 0xdfc27f80fb0bda) (w 0x193207bc5ef012e 0x38c2ec814b8a12 0x16bc2f2887b024e 0x6b20bdc5db0bd2))) (q (q (w 0x5ec20680e707c2 0xc1423d806700d2 0x1e2c0f78445065a 0x1294338868704d6) (w 0x74c1c280fb0bda 0x8020bdc5df0582 0x19342ab842b03b6 0x47c2f281e30bb2)) (q (w 0x474139870909d6 0x6341f08441088a 0x176c2f484890926 0x10340bd84b3094a) (w 0x47e07d85ed01ce 0xd1c12583050635 0x19c03685ad0286 0x13ac0f781ad011e))))))) (q (q (q (q (q (q (w 0x165c1fa8255088a 0x39c20685df094a 0x2ec15a83d2811f 0x1c7428c842b0996) (w 0x17a40f881f30a4e 0x2ee25981d90bb6 0x2ec0a1c8210bb1 0x47c078808f0786)) (q (w 0x5ec2f281d90dc6 0x12cc1f185d9094a 0x19f2135c0fb0bda 0x7bc05d81ad08f6) (w 0xfd412a844509d6 0x1b8c13584850b2e 0x12941f185e503b2 0x1034078817b0966))) (q (q (w 0x47c07d85ed01ce 0xf1c04740bb8bb2 0x177c25980bb093e 0x78c08f80fb0bda) (w 0x178c07185de811f 0x25436680b48177 0x17042ed85e903b6 0x2ec2ec80fb0bda)) (q (w 0x110a047c5e3011e 0x3ec20587b7078e 0x26c1b681d308a2 0x3dc2f185df011e) (w 0x5942ef408f8bde 0x23c05dc5e10137 0x63c0368838811f 0x20e2071c0e7011e)))) (q (q (q (w 0x39c20782130926 0x41a07bc073011e 0x3dc2d680c10082 0x306073811701c6) (w 0xcd412a832d0bc1 0x3f43ab86ab06ee 0x103c45881ad00ce 0x23c060820d01ce)) (q (w 0x1d02060c08f089e 0xfcc076848b0926 0x8640db844f0612 0x38e060808f0816) (w 0x28c1bb80ad0bc5 0x1a603486cd065a 0xc0423484290fc1 0x1c4c2c8815905ca))) (q (q (w 0x176c2f48509002e 0x55c2f6840b089e 0x1a406085c1011e 0x23c20580e304aa) (w 0x1a606085e10b82 0x123418282db09f5 0x1764205808a815b 0x13e2034c08f00d2)) (q (w 0x1a4047844f074a 0x2152034c08f042a 0x7c40f981250e3a 0x176c2f481430e26) (w 0xd741b284b30432 0x179c0ed84df0402 0x55c2f685e100d2 0x43a045c5df02ca))))) (q (q (q (q (w 0x17b405185db0522 0xde41be821900be 0x177c2f787930bc2 0x178c04581670bc6) (w 0x178c02f85ed0ab2 0x76c0c083b4811f 0x7bc27b40c186c6 0x177a071c4b1043a)) (q (w 0x133a076c08f0482 0x4d41ab81db01c6 0x177c1a385ed0dee 0x55c047808b0bde) (w 0x22c2f7839901da 0x10a4086408b811e 0x17bc06a801e811f 0xddc04d85e106fe))) (q (q (w 0x2441da82e30762 0x176402f85ed06c6 0x1d44002409b8116 0x1b7c1e280190a06) (w 0x105c20885c10bca 0x1bcc1b183b10136 0x176c2f4805f0bda 0x24403485e7094e)) (q (w 0x22c2ec80a70b22 0x12c42828228800b 0x17bc277801f02f2 0x22c2ec837706fe) (w 0x59c02f85ed000a 0x1605d816709fe 0x178c04582950bb1 0x2740604005800a)))) (q (q (q (w 0xed416280c0803f 0x5ba02fc1db04ca 0x1a60f3849d0e4a 0x1b92045c6cf0009) (w 0x128c0c4409b856a 0x7840fd81688177 0x6d42518187062e 0x38405d40d5801e)) (q (w 0x128c3bc40bb81aa 0x61c13340d58d9e 0x4e053801281c7 0xd1c02740ed90ca) (w 0xdc2d0814f014e 0x6bc2bd88650baa 0x1682027c03103fe 0xc401b804f0026))) (q (q (w 0x7e42ea80b70a7e 0x4e0a4815101d2 0x54400980ed0e7d 0xdc2d080310292) (w 0x61c0cc80b70a7e 0x17540d781f90946 0xc9c06a811501c6 0x5438c864e8027)) (q (w 0x1f443a18199003a 0x1a8432181870946 0x175425181af0026 0x56007862c8027) (w 0x12027c1c50239 0xc3445a40a78b6a 0x96a06ac31f063a 0xdb434b40e38aa6)))))) (q (q (q (q (q (w 0x3b6131828681d3 0x108207bc82f0209 0xd0c09640fb86fe 0x1b3442e83b081fb) (w 0x18f2082c0a10de6 0x12083c4a9094e 0x16ec002410d8e7a 0x3a61a380e8821f)) (q (w 0x212a08bc1bb0009 0xb5411540f781ee 0x137c2de81dd03aa 0x18ec1e283ff076a) (w 0x12cc252860b0c7a 0x1abc1c0837b06fe 0x6bc20b803501ee 0xd61bf8023012e))) (q (q (w 0xacc174855f0861 0x133c25083ac81ef 0xdfc01a8055003a 0x12cc270800509fe) (w 0x2ec009403586c6 0x1abc009c6430c6a 0x18e201ac005006a 0x92c39840558d5e)) (q (w 0x12cc0e7862b099e 0x47e251862a8177 0x61c0d780bb032d 0x53c31540bb823e) (w 0x2ec2c581970c3a 0x2ee08f8187035e 0x187406886bd0a75 0x1841048199039e)))) (q (q (q (w 0x99c01581af0b16 0x4c41e84061830e 0xd941ae83c510be 0x5b426f80b70c92) (w 0x1b3c41881990c8e 0x65c2d58743039e 0x47c05d834900c2 0x192c30781af064e)) (q (w 0xac0fd80670966 0xae02a818704ce 0x79442c80cb0325 0x1b2400281af0056) (w 0x1408680350c9e 0x9f427887f68057 0x21c39f4035844a 0x194402ac2270376))) (q (q (w 0x6bc02a4061835e 0x14e4217852280ab 0xfac165844d0afa 0x1e8423a84b507d2) (w 0x1d341b184d1099e 0x1894452866d0cc6 0x5b407080550cd2 0x35c36781fb0276)) (q (w 0x73c0308187035e 0x61c0f2826703ca 0x4251876c80ab 0x18608680550c6e) (w 0x80c13a80350e69 0x434015805500c2 0xae0028187035e 0xac0f380690a29))))) (q (q (q (q (w 0x18e2015c005035e 0x5431d403583d2 0x1ac415b8242802b 0x7400240558b6e) (w 0x18613280c0803b 0x1752034c2611115 0x17da05dc5c303b6 0x1242b540c183b6)) (q (w 0x864064821703fa 0x32625886dc8093 0x1ada065c1970009 0x209c27a40d185f6) (w 0x62c002411f88ae 0x4c610a81bc825b 0x4d6332800f0c61 0x1209dc3570f35))) (q (q (w 0x65400240bf817e 0x53e0cc80048287 0x120a8c66f0009 0x66c002415783ca) (w 0x59e0c9800482cb 0x120b4c4a30009 0x314002416d8942 0x5be0d88004818b)) (q (w 0x120bcc1870009 0x33400240c7818e 0x33e0678004819b 0x120bdc1eb0009) (w 0x1a8400241818dce 0x62639f8004830f 0x120c5c6f10009 0x1b1c002418f8e16)))) (q (q (q (w 0x6563a380048327 0x120cbc7a70009 0x182400241998cee 0x1ee03d80048337) (w 0x120d7c83d0009 0x174c00241b18e0a 0x6de3e38004836b 0x120ddc61d0009)) (q (w 0xccc00241c5849a 0x30e061800483a7 0x12069c0d30009 0x8fc00241d5845a) (w 0x226044800483bb 0x120f0c2090009 0x94c00241e384ea 0x18e031800483cb))) (q (q (w 0x120f3c2670009 0x4c00241eb8502 0x1614c80048027 0x1b6039806d0b0d) (w 0x19aa039c1cf02c9 0x27405741fb88e2 0x1ae158806a815f 0x5c1ab82230b31)) (q (w 0xd9436a41ff89be 0x48609281208413 0x496261839b09e5 0x1dea109c0630039) (w 0x1eaa111c36d06ce 0xbda112c247086e 0x31c1ee417d82fa 0x80c0da4227882a)))))))) (q (q (q (q (q (q (q (w 0x6d631c85cb0426 0x6d440081cd0c71 0x138c3218203021a 0x4340da811508ae) (w 0x6ec0be41158bee 0x30a08ac5f7022a 0xdf403040c38156 0x172c2e680bb0762)) (q (w 0x22bc21a80ea80c3 0xbb407640eb86ea 0xbf407540ed8012 0xa8411e828703aa) (w 0x224208823b053a 0xbe4014417d8492 0x12440cc402981da 0xa40be40ed838a))) (q (q (w 0xa620880ed0492 0xa6014830d1021 0xbb417c83630ffd 0x9243fe835703ca) (w 0xdac29d40ed85c6 0x3c1ec81cb0922 0x92424f80ed086a 0xbe401483430822)) (q (w 0xdac07540ed85da 0x118c0b7810a81d7 0x104412480c7044e 0x17e20bec029050a) (w 0xc042ce80170056 0x17341a180350c9e 0x5f4014834701da 0xd5c03984d081db)))) (q (q (q (w 0xd4327849f0a76 0x10a401483470686 0x1afc2498249044e 0x1afa039c411018e) (w 0x10440398491018e 0x9c01281ac80e7 0x14408e40278516 0x11541d382e10ada)) (q (w 0x130c112851c80a3 0x21c4234417d8916 0x72428b8437016e 0x6b20ccc41109f6) (w 0x66422b827f00a6 0xc413d805102fa 0x17342088249093e 0x5e40318029068e))) (q (q (w 0xb40174051841a 0x6c424581c6805b 0x11540bb80ad09f6 0x954016826f00b2) (w 0x228c2fc80510516 0xac0bc820d0c92 0x1044124849f00c6 0x193c31c84a901da)) (q (w 0xd1c0398343006a 0x3341ee402f8052 0x104401780518872 0x12cc047402f8492) (w 0xac2fc80350c9e 0xd1c1a1802f0ca2 0x9fc32f402f8052 0x11bc067814d10b2))))) (q (q (q (q (w 0x82c01783dd08ca 0x1cc07680630056 0xd1c124841100a2 0xb7c075402f8052) (w 0x1f1409984e508ca 0xd1c2088249086a 0xe9c29740538052 0x190c2a6860280b3)) (q (w 0x534151845e80e7 0x1b54214846f08ca 0x1ce1ab807306ae 0x19b41ee81df032d) (w 0x1ce1ab80730002 0xfa407c844500fd 0x1b4105865f01ae 0x33c2e583c30806))) (q (q (w 0x3c13483d9016e 0x1ec03984350ff6 0x127c0b980630056 0xbc07683470686) (w 0x92420880510052 0x3642a881c280e7 0x14bc22283e90422 0x3240ee407f8786)) (q (w 0xb141bb807f07b2 0x100c05183b50762 0x172c08a86430c7a 0xdd203fc063020e) (w 0x1441068347037a 0xa403980ed00a6 0x23e21b82490822 0x10841bb825d02ed)))) (q (q (q (w 0x170c2fe8403012e 0x134426581db015b 0xde42a240c986ae 0xec409182c50566) (w 0xd5c3cc809d076a 0x1e4408280f681b3 0x133c0958097076a 0x170c2fe80ad0806)) (q (w 0xd5c3cc80c901b2 0x9740c240ad8786 0x28c1d8886506ee 0x2b40fc86030cc2) (w 0xf641ee83c3019e 0x127c1e5807f011e 0x144106831906ae 0x18c08382490822))) (q (q (w 0xac001807b0686 0x3b40398053005e 0xb401340038052 0x714187823d0416) (w 0xc07687230a76 0x5e4124841100a2 0x171403085d48007 0xd8c2e685c3013a)) (q (w 0xefa013c3ab0baa 0xa617980a9072e 0x137c1b2835d1129 0x5840f783950bae) (w 0x2ec04c8011043a 0xb042e285d10b86 0x172c13c800f0056 0x46014858f0482)))))) (q (q (q (q (q (w 0x8840b080bd0065 0x174403280a90b1e 0x3c05d82790b8a 0x1242e182410b96) (w 0xa4074856a8053 0x22f2014c2fd0022 0x1bda014c0290092 0x4e401485d70732)) (q (w 0x9a008c3470022 0xac2e140278432 0x17340078327004e 0xb142ac40278022) (w 0x133c25a83b5003e 0x2ec014c363003f 0x171401585c30146 0x4626480110b9a))) (q (q (w 0x172c00880fd0ba9 0xb32008c5c9004e 0x9e1368447070a 0x42016c10b0021) (w 0x123c065402f818e 0x114411840338906 0x26c147404984c2 0x12f415f40518856)) (q (w 0x1860cf875080a7 0x1c3a039c00f0af5 0x161c2bd82390936 0x1cc2c3834300e6) (w 0x1ee20b801080e7 0x7f2036c07700d9 0x12b40a3407f868e 0x2660bc81e6811f)))) (q (q (q (w 0x86a04dc4190c81 0x95c01340ad8966 0x661e28018804f 0x120c0c5804f0065) (w 0x5d40084033891e 0x2ee05f8010809f 0x4205fc40d0021 0x5ac00840c78366)) (q (w 0x10e02180108193 0x4201ec03d0021 0x5bc00840c5818a 0x3660708010819f) (w 0x42070c0e70021 0x39400840418082 0x39e081801081cb 0x3ba008c1090021))) (q (q (w 0x3c402240e981e2 0xa841538144808b 0x1ef2039c29d00e6 0xc2b840eb868a) (w 0x8f411d861e81db 0x1ec02187ac81df 0xa3401880ee8087 0x3405085710686)) (q (w 0x1ec075851d0086 0xa9c14e823b0472 0x3942ba400d8542 0x8bc05182928087) (w 0x2862c5807306c6 0xec2075c2410ae1 0x1cc1b1822f00be 0x17e2c585750146))))) (q (q (q (q (w 0xc9c00680ed0039 0x1ef2006c0eb0b16 0x15d411d80a1068e 0x161c11c807b0056) (w 0x112050c571001a 0xbf411d82890306 0x1604015805f068e 0x11605085710472)) (q (w 0x1442ab83070a51 0x12cc25483c5004e 0x1f7a02fc1130a56 0x15c411c83470476) (w 0xdfc0bf810081df 0x17c2c480ef0b16 0x2f40ec852d0b0a 0xac2ba8095075e))) (q (q (w 0x161c2548569045e 0x1cc25980a1001a 0x822006c56f008a 0x3b400640458856) (w 0xcfc1388338801b 0x13c064811c80bf 0x1ce1c98628809f 0x1cba025c04b01d1)) (q (w 0x6ac0d481ef0926 0x286070825100ce 0x2260cd80890b15 0x1fc406f83530035) (w 0x9140ce805f0b16 0x6e18586a90496 0x5a418f87e30195 0x1aa400d808880bf)))) (q (q (q (w 0x7a4327401b8616 0xbe01781ae8113 0x2fe07080bf0021 0x3260f984490d1d) (w 0x814343870703ed 0x12ac1e282d509d6 0x36404c40df8966 0x47a045c1570116)) (q (w 0x14c26a81930576 0x14e34d84bd0876 0x3aa04cc00304bd 0xda400380090016) (w 0x4442fa40e986e2 0x24003800c81d7 0x13402540078016 0x85c1cb80068013))) (q (q (w 0x12e1a387f88017 0x7aa026c0bb0301 0x1e606780e500f2 0x1a6c067817b0099) (w 0x3b61a6834e809b 0x181c1b18191003d 0x7e31a85f5013a 0x8d2017c0cf005d)) (q (w 0x4bc07340ef813a 0x111427a40e78346 0x35c06c87210066 0x33c0bc8215034a) (w 0x129c017862d07fe 0x49400340338c5e 0x2052029c08500a6 0xcc0bc80cf01c2))))))) (q (q (q (q (q (q (w 0x133c09584ca8067 0x14c22b8192810b 0x1f0400f405383da 0x74a00fc62b0432) (w 0x1be422b80950f5e 0x15641bb8635042a 0x7e315801f06ee 0x5c267813b0b31)) (q (w 0x86433384b10322 0x7c3c186350066 0x43c0438188803f 0x7e00f85f5022e) (w 0xa2019c10d0be9 0x7a014c09d03b6 0x6340d340878f26 0x1a04ec20b023a))) (q (q (w 0x1761a2867500ba 0x10401687b3106d 0x232016c07b001a 0x7d2004c1a10012) (w 0x2361c18671011e 0xf6020803d0019 0x1982020c88d000d 0x4442fb40f184d2)) (q (w 0x3ae075863481ef 0x19b207bc0f70c85 0x190a07ec637001e 0x402081c66d010e) (w 0x1942082c57f0f1a 0x18e2083c639010e 0x116c02c40f781ee 0x82c0414059900e)))) (q (q (q (w 0x42609a80228107 0xd407b800f01d5 0x12c03f800a806b 0x7c31b400b868e) (w 0xdf405283b28097 0x2e055800a80ff 0xe42f880df0bf5 0x2961f18003021a)) (q (w 0x4342fb82410be9 0x93c1ca80068157 0x3de1cc8131042a 0x3202ec07700b9) (w 0xf441b875b0496 0x53a085c34700f6 0x1bc04d410f825a 0x1be26f820106ca))) (q (q (w 0x137c10083650135 0x1e8404281f48137 0xd0c120801a810b 0xec01f800c8037) (w 0x17d406380c28077 0x5e40b68164807f 0x180407182e4818f 0x11140fd807507da)) (q (w 0x1664180841108d2 0x35c07c815902c6 0x2dc066868d0106 0x12ac193802302f2) (w 0xc317802f0806 0x1044288402380c6 0x20c0a481530b32 0x73c0bd8193013e))))) (q (q (q (q (w 0x5e43158023018e 0xc01780530c6e 0x3a424681188047 0x8c0b6869909ae) (w 0x654054800880a7 0x27c03b80830b32 0x64c10e81ef00e6 0x8c02981cf02f6)) (q (w 0xc9c04a802f02f2 0x18d41e5867900c6 0x76c04d40098006 0x2f41d783cb02be) (w 0xbc04a80090096 0x8dc1f540098006 0xc31440238466 0x3bc03540098012))) (q (q (w 0x1662029c37f02fe 0x56407980ff006e 0x11140e08469016e 0x13743e1848b0982) (w 0x1044017800302da 0xdc0e780ae806f 0x15341d9835705c6 0x254303863106fe)) (q (w 0x18c001862f0806 0x7441104037805e 0xdc315868302b2 0x18c425486350cf2) (w 0x12c1d783cb0c0e 0x25400480030d9a 0x64404d4009805e 0xebc00480bd02be)))) (q (q (q (w 0x86400183cb0096 0x17d2004c02f012a 0xe01580090006 0x32a004c03d0021) (w 0x33c0c3401182d2 0x1dc0b4801d005f 0x18d201ec003006f 0x65404e804d0052)) (q (w 0xf4303801d019e 0x53a01ec00300ee 0x42031c169018a 0x82c0d580d90326) (w 0x460678179009a 0x1b400880290c85 0x182c00e80cf00c6 0xc0bc803d0c52))) (q (q (w 0x3403881868023 0x5e4067807900c6 0x6c31c403d82d2 0x17da008c0110c56) (w 0x442fa85f9006e 0x3140b340118006 0x4200dc1e1001a 0x46c2b140118056)) (q (w 0xac41d980ef00a6 0xde051807f04ee 0x3c04c86030cb2 0xf8c107837f095a) (w 0x3943dc40538006 0xffc01b406b819e 0x12b4029862d0bea 0xde001820f06fe)))))) (q (q (q (q (q (w 0x33c01b80a101e1 0xdfc25683270212 0x3940c9801a806f 0x42029c0cf01b2) (w 0x3ec0084037806e 0x1c9a01bc03700db 0x3b419583e50172 0x12b418387550e12)) (q (w 0x156a038c3c506fe 0x1d605182b1033e 0x12e403885030209 0x5fc2a682b100ea) (w 0x199431083af0d9a 0x28c1bf84ad0cb2 0x180a038c00f0006 0x440388075801e))) (q (q (w 0x181c0eb4071806e 0xdc03885f50c62 0xde015806d0022 0x5600180150cb1) (w 0x1b601b80890021 0x76c10e81ef02a1 0x5e4067806310b2 0xdc2fc806d012a)) (q (w 0xebc0cf852680e3 0x76404a80bd00e2 0x12cc325860f0c8e 0x4401b85f900da) (w 0xdc315802b0006 0x44120862c8023 0x5201bc0030c76 0x1ba036c037064e)))) (q (q (q (w 0x1b404a80bd03b6 0xdc25681db015a 0x2c316403780da 0xc00880370bf6) (w 0x1cc068805c806f 0x441a282410c6a 0x1c4c0ac802c80bb 0x1cc06780790e76)) (q (w 0x17400883450482 0x9040ed81fe80db 0x17602e806d0022 0x17602e80ab0021) (w 0xdbc0b883470081 0x4432186290042 0x1ac006402180ba 0x18c0f7835701a6))) (q (q (w 0x18a410e84df068e 0x5e400880cf03b6 0x102c0aa4041812a 0x194003863d0076) (w 0x2a404080df01a6 0xd5c1b2835d068e 0x5c26f86290b36 0x2f40ec80410182)) (q (w 0x25431f860b006e 0x1742fb80210966 0x2fa010c01105fa 0x1f410f803102b2) (w 0x7bc0d48067012a 0x5e406780e1034a 0xffc202863d0063 0x1742fb80370042))))) (q (q (q (q (w 0x14aa010c011021a 0x8840f881210a12 0x744020c037043a 0x25413b8019078a) (w 0xdc01083ff095a 0x4d4107803101e2 0x1f5202ec021064e 0x9c34f8527060e)) (q (w 0x1b61e280510192 0x1e5c02080dd0045 0xf14064801903b6 0x12cc0ec84c9095a) (w 0x6601b8021017a 0x1ac1a380d30019 0x137c0a0835703de 0x643b3865d0c2e))) (q (q (w 0x5e404a803100c6 0x6602e84c90022 0x564069806b0059 0x874110835703de) (w 0xc43b3834709be 0x4400c83ff012a 0x6602e84c9006e 0xc405e806d0c5d)) (q (w 0x643188607012a 0x12b402e84b303b2 0x1d200cc0370042 0xeac07580350026) (w 0x10c0044013864e 0x1e84027835701a6 0x1ec0bc80630372 0x2404680a48013)))) (q (q (q (w 0x17fc0108011068e 0xdc1e28051024e 0x6400880c30966 0x8e0c781a48013) (w 0x5e400485fd0e06 0x5a406184c90032 0xc3c02f40098022 0xe41a3810b025a)) (q (w 0x6400880c30012 0x4c01f80030966 0x8400880cf0032 0x4d40e8821c8013) (w 0x6604a86cd041e 0x4d400c877d0295 0x2541d786cd041e 0x1c9c2df40198042))) (q (q (w 0x76c4108797016a 0x2541d786cd0992 0x2400c84b303b2 0x4200cc021006e) (w 0x4e00c80210026 0x212005c00b0bfd 0xe0c1ae8207011e 0x36c0228728805b)) (q (w 0x9e01b8021004e 0x9c1ae87a10119 0xdc20283c5024e 0x12411140278042) (w 0x24c1bb85930772 0x160c0cf81010122 0x8425685570ab6 0x441a382fd0be2))))))))) (q (q (q (q (q (w 0x88c06a40358bfa 0x441a381690582 0xe401680348073 0x2c2f88045004e) (w 0x12cc01b8011021a 0x6400980330042 0x6a004c0090022 0x1e1c290400b8116)) (q (w 0x29c37f40118012 0x14c09e4013801a 0x5e40818645009a 0xba00cc009019e) (w 0x64007886502d2 0x5e40678063007a 0x5e4000814e8033 0x60048169019e))) (q (q (w 0x8a009c1690025 0x1324000801301ca 0x8640b480630032 0x33c0bc83e30792) (w 0x6004804b0006 0x83405d80e70301 0x3940d481a5004a 0x5e40b480630026)) (q (w 0x198c00f8013819e 0xc400180090792 0x39a000c2190002 0x43c0a1800d004a) (w 0x36067817902d2 0x24000802b0c09 0x83405d800c8003 0x18c07081a50352)))) (q (q (q (w 0x2a006c0cf02f2 0x341e4801303c6 0xc000804b019e 0xa430240018012) (w 0x74007802b0cda 0xc00080090c4a 0x1c54023811c8017 0xee401d800700ae)) (q (w 0x1941ab80d305d6 0x57405481b90f42 0x1c4c09f85a302b2 0x2540af880f002e) (w 0x19a407e810d0c0a 0x90432282fd068e 0x2c32880010012 0x194c030400b8012))) (q (q (w 0x101404b80b30842 0x101413b8010801b 0x4a43da40118002 0xab43a882430766) (w 0x102c37a8059000e 0x35c0088661089e 0x152c2aa85790b0a 0xa0c0db819f042a)) (q (w 0x28c08486cd00ce 0x54202801d0952 0xc0048001010e 0x4407a80548027) (w 0x4da008c001080a 0x1c15282ad06ae 0x113c03483050dea 0x854008866100b6))))) (q (q (q (w 0x142c2c185670a96 0x1b7c28485a1033e 0x5a400a801300fa 0x28c366800b010e) (w 0x400e84a9001e 0x203a003c0290006 0xd8c3d087130162 0x1c30d820f02be)) (q (w 0x4004801d0146 0x17fc00640078006 0x1c2f880750bf6 0xc000801d0056) (w 0x21642b28594800f 0x1204182800504b2 0x10a43ec8649078a 0x1f841ab835d06ca))) (q (q (w 0x57425b81bf0f42 0x5640ad859d0602 0x203c389801703de 0x17e4254809502be) (w 0x191c32581070112 0x5e4005802b000e 0x3dc00180010012 0x4804b0016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h81 h91 h100 h120 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u14 (R u12 (R u10 Z460 10) 12) 14)
  have u2 := (R u14 (R u12 (R u10 Z470 10) 12) 14)
  have u26 := (R u14 (R u12 (R u10 Z471 10) 12) 14)
  have u42 := (R u14 (R u12 (R u10 Z472 10) 12) 14)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u91 (R u79 Z1585 79) 91),Z2651,Z4074⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1859 100),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z669 u69 69) u78 78)⟩,⟨Z1017,(R u120 (R u100 Z2056 100) 120),Z3319,Z1017⟩,⟨Z1229,Z2390,Z3823,Z1229⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4099⟩,⟨(R u12 Z795 12),(R u101 Z1894 101),(R u121 Z2981 121),(R u12 Z795 12)⟩,⟨(R u21 Z1077 21),(R Z2167 u74 74),Z3506,(R u21 Z1077 21)⟩,⟨(R u91 Z1375 91),Z2425,Z3916,(R u91 Z1375 91)⟩⟩,⟨⟨(R u100 Z183 100),Z1712,Z2797,Z4128⟩,⟨Z921,Z1958,(R u121 Z3138 121),Z921⟩,⟨(R u21 Z1133 21),Z2250,Z3613,(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),(R Z2487 u128 128),(R Z4017 u26 26),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z1797 100),(R u120 Z2888 120),Z4152⟩,⟨(R u91 Z967 91),Z2009,Z3211,(R u91 Z967 91)⟩,⟨Z1196,(R u14 Z2344 14),Z3670,Z1196⟩,⟨Z1530,Z2593,(R Z4040 u26 26),Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1589 79),(R u100 Z2676 100),(R Z4082 u42 42)⟩,⟨(R u79 Z759 79),(R u100 Z1866 100),(R u121 Z2934 121),(R u79 Z759 79)⟩,⟨Z1040,(R (R Z2086 u9 9) u42 42),Z3325,Z1040⟩,⟨(R u121 Z1268 121),Z2409,Z3866,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1656 u128 128),Z2753,(R Z4114 u42 42)⟩,⟨(R u79 Z812 79),(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60),(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),Z2188,Z3522,(R u21 Z1083 21)⟩,⟨(R (R u91 Z1391 91) u123 123),Z2429,Z3987,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u100 Z1752 100),Z2824,Z4134⟩,⟨Z925,(R u37 Z1969 37),Z3158,Z925⟩,⟨(R u85 Z1156 85),(R (R Z2272 u76 76) u124 124),Z3639,(R u85 Z1156 85)⟩,⟨(R u85 Z1490 85),(R Z2537 u81 81),(R Z4023 u42 42),(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z521 12),(R u100 Z1801 100),(R u120 Z2908 120),Z4160⟩,⟨(R u91 Z979 91),(R (R Z2034 u36 36) u56 56),(R (R Z3232 u64 64) u191 191),(R u91 Z979 91)⟩,⟨Z1213,Z2358,Z3694,Z1213⟩,⟨Z1541,(R Z2616 u179 179),(R Z4044 u26 26),Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 (R u79 Z1596 79) 91),(R u120 (R u100 Z2685 100) 120),Z4086⟩,⟨Z777,(R u100 Z1870 100),(R u121 Z2942 121),Z777⟩,⟨(R u21 Z1049 21),(R u121 Z2102 121),Z3422,(R u21 Z1049 21)⟩,⟨Z1325,Z2414,(R Z3901 u26 26),Z1325⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56),(R Z4118 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z3105,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u171 171),Z3546,(R u85 Z1106 85)⟩,⟨(R u91 Z1422 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3997,(R u91 Z1422 91)⟩⟩,⟨⟨(R u79 Z346 79),Z1757,(R u120 Z2838 120),Z4140⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3645,(R u85 Z1167 85)⟩,⟨(R u14 Z1503 14),(R (R Z2565 u58 58) u178 178),Z4028,(R u14 Z1503 14)⟩⟩,⟨⟨(R u91 Z554 91),(R u100 Z1846 100),(R u57 Z2919 57),(R u91 Z554 91)⟩,⟨Z989,(R u120 Z2045 120),(R (R Z3236 u64 64) u191 191),Z989⟩,⟨(R u120 Z1218 120),Z2369,Z3756,(R u120 Z1218 120)⟩,⟨Z1557,Z2639,Z4065,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1606,(R u37 (R u21 Z2710 21) 37),Z4090⟩,⟨(R u14 Z791 14),(R u37 (R Z1888 u5 5) 37),(R u121 Z2977 121),(R u14 Z791 14)⟩,⟨(R u85 Z1064 85),Z2144,Z3491,(R u85 Z1064 85)⟩,⟨(R Z1338 u74 74),(R u79 Z2418 79),(R Z3907 u42 42),(R Z1338 u74 74)⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),(R u101 (R u65 Z1692 65) 101),(R u120 Z2792 120),Z4124⟩,⟨Z896,(R u37 Z1913 37),(R u57 Z3117 57),Z896⟩,⟨(R u85 Z1111 85),(R Z2219 u123 123),Z3557,(R u85 Z1111 85)⟩,⟨Z1447,Z2483,Z4005,Z1447⟩⟩,⟨⟨Z403,Z1785,(R u120 Z2842 120),Z4146⟩,⟨Z943,(R u101 Z1987 101),(R Z3207 u128 128),Z943⟩,⟨Z1182,Z2332,Z3663,Z1182⟩,⟨Z1515,Z2588,(R Z4035 u26 26),Z1515⟩⟩,⟨⟨(R u91 Z558 91),(R u100 Z1851 100),(R u57 Z2925 57),(R u91 Z558 91)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),(R (R Z3262 u123 123) u128 128),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2383,Z3817,(R u120 Z1223 120)⟩,⟨(R u91 Z1580 91),(R Z2645 u123 123),Z4070,(R u91 Z1580 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u91 Z1586 91),(R u60 Z2656 60),Z4077⟩,⟨(R u14 (R u10 Z689 10) 14),(R u100 Z1861 100),(R u121 Z2931 121),(R u14 (R u10 Z689 10) 14)⟩,⟨Z1036,(R u120 Z2057 120),Z3321,Z1036⟩,⟨Z1235,Z2394,Z3824,Z1235⟩⟩,⟨⟨(R u1 Z104 1),Z1646,(R u101 (R u85 Z2742 85) 101),Z4100⟩,⟨(R u12 Z796 12),(R u101 Z1895 101),(R u121 Z2982 121),(R u12 Z796 12)⟩,⟨(R u21 Z1078 21),(R Z2168 u74 74),Z3517,(R u21 Z1078 21)⟩,⟨(R u91 Z1384 91),(R u79 Z2426 79),Z3917,(R u91 Z1384 91)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1734 u2 2) u36 36) u42 42),Z2804,Z4131⟩,⟨Z922,(R u37 Z1959 37),(R u121 Z3143 121),Z922⟩,⟨(R u21 Z1140 21),(R u100 Z2251 100),Z3632,(R u21 Z1140 21)⟩,⟨(R u85 Z1478 85),Z2488,Z4019,(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u100 Z1798 100),(R u120 Z2901 120),Z4153⟩,⟨Z969,Z2011,Z3225,Z969⟩,⟨Z1199,(R u14 Z2345 14),Z3689,Z1199⟩,⟨Z1533,Z2594,(R Z4041 u26 26),Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 (R u79 Z1591 79) 91),(R u120 (R u100 Z2679 100) 120),Z4083⟩,⟨(R u79 Z771 79),(R u100 Z1867 100),(R u121 Z2939 121),(R u79 Z771 79)⟩,⟨Z1041,(R u121 Z2093 121),Z3327,Z1041⟩,⟨(R u121 Z1271 121),Z2411,Z3868,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1657 u128 128),Z2770,(R Z4115 u42 42)⟩,⟨(R u79 Z813 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z3010 57),(R u79 Z813 79)⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u171 171),Z3524,(R u21 Z1085 21)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2435,Z3989,(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1753 100),(R Z2829 u56 56),Z4135⟩,⟨Z926,(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z926⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3641,(R u85 Z1157 85)⟩,⟨(R u85 Z1493 85),Z2541,Z4024,(R u85 Z1493 85)⟩⟩,⟨⟨(R (R (R Z538 u9 9) u15 15) u27 27),Z1808,(R (R u120 Z2909 120) u128 128),Z4161⟩,⟨(R u91 Z980 91),(R u100 Z2042 100),(R (R Z3233 u64 64) u191 191),(R u91 Z980 91)⟩,⟨(R u120 Z1215 120),Z2361,Z3697,(R u120 Z1215 120)⟩,⟨Z1544,(R Z2618 u179 179),(R Z4045 u26 26),Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1597 91),(R u120 Z2686 120),Z4087⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z1874 37),(R u121 Z2943 121),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3425,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1335 u74 74),(R u79 Z2415 79),Z3903,(R Z1335 u74 74)⟩⟩,⟨⟨(R u12 Z146 12),(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56),(R Z4119 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u57 Z3106 57),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u171 171),Z3550,(R u85 Z1107 85)⟩,⟨(R u91 Z1425 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3999,(R u91 Z1425 91)⟩⟩,⟨⟨(R Z375 u136 136),Z1758,(R u120 Z2839 120),Z4141⟩,⟨(R Z933 u81 81),(R Z1983 u167 167),Z3204,(R Z933 u81 81)⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),Z3649,(R u85 Z1168 85)⟩,⟨Z1504,(R (R Z2566 u58 58) u178 178),Z4029,Z1504⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1847 100),(R u57 Z2921 57),(R u91 (R u79 Z555 79) 91)⟩,⟨Z990,Z2046,(R (R Z3258 u123 123) u128 128),Z990⟩,⟨Z1219,Z2372,Z3810,Z1219⟩,⟨Z1562,(R Z2641 u123 123),Z4066,Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4091⟩,⟨(R u14 Z792 14),(R u101 Z1889 101),(R u121 Z2978 121),(R u14 Z792 14)⟩,⟨(R u85 Z1066 85),Z2164,Z3500,(R u85 Z1066 85)⟩,⟨(R Z1339 u74 74),Z2420,Z3908,(R Z1339 u74 74)⟩⟩,⟨⟨(R u100 Z174 100),(R u101 (R u65 Z1698 65) 101),(R u120 Z2793 120),Z4125⟩,⟨(R (R Z904 u2 2) u26 26),(R u101 Z1933 101),(R u57 Z3118 57),(R (R Z904 u2 2) u26 26)⟩,⟨Z1129,(R Z2220 u123 123),Z3559,Z1129⟩,⟨(R u21 Z1449 21),(R Z2484 u128 128),Z4006,(R u21 Z1449 21)⟩⟩,⟨⟨Z404,(R Z1787 u36 36),Z2849,Z4147⟩,⟨Z946,(R u101 Z1995 101),(R Z3208 u128 128),Z946⟩,⟨Z1187,(R u14 Z2333 14),Z3665,Z1187⟩,⟨(R u14 Z1516 14),Z2589,(R Z4036 u26 26),(R u14 Z1516 14)⟩⟩,⟨⟨(R u12 (R u10 Z566 10) 12),(R u100 Z1853 100),(R u57 Z2926 57),(R u12 (R u10 Z566 10) 12)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2051 120),(R Z3263 u123 123),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2385,Z3818,(R u120 Z1224 120)⟩,⟨(R u79 Z1582 79),(R Z2646 u123 123),Z4071,(R u79 Z1582 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R u79 Z1587 79),(R u60 Z2662 60),Z4078⟩,⟨(R u14 (R u10 Z690 10) 14),(R u100 Z1862 100),(R u121 Z2932 121),(R u14 (R u10 Z690 10) 14)⟩,⟨Z1037,Z2064,Z3322,Z1037⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),Z2399,Z3825,(R (R (R Z1256 u9 9) u26 26) u27 27)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1654 u128 128),(R u101 (R u85 Z2745 85) 101),Z4101⟩,⟨Z797,(R u101 Z1896 101),(R u60 (R u57 Z3000 57) 60),Z797⟩,⟨(R u21 Z1080 21),(R Z2169 u74 74),Z3519,(R u21 Z1080 21)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u79 Z2427 79),Z3981,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R Z188 u76 76),(R u100 Z1749 100),Z2806,Z4132⟩,⟨Z923,(R u37 Z1960 37),(R u121 Z3144 121),Z923⟩,⟨(R u21 Z1142 21),(R u100 Z2254 100),Z3633,(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),(R u57 Z2490 57),Z4020,(R u85 Z1482 85)⟩⟩,⟨⟨(R Z455 u74 74),(R u100 Z1799 100),(R (R u120 Z2906 120) u128 128),Z4158⟩,⟨(R u91 Z970 91),Z2020,Z3226,(R u91 Z970 91)⟩,⟨(R Z1205 u56 56),(R u14 Z2349 14),Z3690,(R Z1205 u56 56)⟩,⟨Z1537,Z2613,(R Z4042 u26 26),Z1537⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u91 Z1592 91),(R u120 Z2680 120),Z4084⟩,⟨(R u79 Z775 79),(R u100 Z1868 100),(R u121 Z2940 121),(R u79 Z775 79)⟩,⟨(R u21 Z1045 21),(R u121 Z2096 121),Z3328,(R u21 Z1045 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u79 Z2412 79),Z3898,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1658 u128 128),Z2771,(R Z4116 u42 42)⟩,⟨Z823,Z1905,(R u57 Z3011 57),Z823⟩,⟨(R u85 Z1103 85),(R (R Z2192 u44 44) u171 171),Z3525,(R u85 Z1103 85)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2437,Z3990,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1754 100),(R Z2830 u56 56),Z4136⟩,⟨Z927,(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z927⟩,⟨(R u85 Z1159 85),(R u37 Z2281 37),Z3642,(R u85 Z1159 85)⟩,⟨Z1496,(R (R Z2562 u58 58) u178 178),Z4025,Z1496⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z1811,(R (R u120 Z2910 120) u128 128),Z4167⟩,⟨(R u91 Z982 91),(R u120 (R u100 Z2043 100) 120),(R (R Z3234 u64 64) u191 191),(R u91 Z982 91)⟩,⟨Z1216,Z2366,Z3752,Z1216⟩,⟨(R Z1550 u78 78),(R Z2619 u179 179),(R Z4048 u26 26),(R Z1550 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 (R u79 Z1598 79) 91),(R u100 Z2689 100),Z4088⟩,⟨(R u14 (R u12 Z789 12) 14),(R u37 Z1880 37),(R u121 Z2944 121),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3427,(R u85 Z1060 85)⟩,⟨Z1336,Z2416,Z3904,Z1336⟩⟩,⟨⟨(R u12 Z149 12),(R u37 (R u1 Z1677 1) 37),(R u120 Z2790 120),(R Z4122 u42 42)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R u57 Z3111 57),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),Z2214,Z3551,(R u85 Z1108 85)⟩,⟨Z1431,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4001,Z1431⟩⟩,⟨⟨Z400,Z1765,(R u120 Z2840 120),Z4142⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R Z3205 u128 128),(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R u101 Z2320 101),Z3651,(R u85 Z1170 85)⟩,⟨(R u14 Z1510 14),(R (R Z2567 u58 58) u178 178),Z4032,(R u14 Z1510 14)⟩⟩,⟨⟨(R u79 Z556 79),(R u100 Z1848 100),(R u57 Z2923 57),(R u79 Z556 79)⟩,⟨Z992,(R u120 Z2047 120),(R (R Z3259 u123 123) u128 128),Z992⟩,⟨(R u120 Z1221 120),(R Z2379 u78 78),Z3811,(R u120 Z1221 120)⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z2642 u123 123),(R Z4068 u42 42),(R (R Z1574 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4092⟩,⟨(R u14 Z793 14),(R u101 Z1890 101),(R u121 Z2979 121),(R u14 Z793 14)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2165 u74 74),Z3501,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R Z1340 u74 74),(R u79 Z2421 79),Z3909,(R Z1340 u74 74)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 (R u65 Z1703 65) 101),(R u120 Z2794 120),Z4126⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 Z1937 101),(R u121 Z3132 121),(R (R Z908 u2 2) u26 26)⟩,⟨(R u21 Z1130 21),(R Z2221 u123 123),Z3608,(R u21 Z1130 21)⟩,⟨(R u21 Z1452 21),(R Z2485 u128 128),Z4013,(R u21 Z1452 21)⟩⟩,⟨⟨Z405,(R Z1788 u36 36),Z2850,Z4148⟩,⟨(R Z957 u27 27),(R u101 Z1996 101),Z3209,(R Z957 u27 27)⟩,⟨Z1188,(R u14 Z2339 14),Z3666,Z1188⟩,⟨(R u14 Z1520 14),Z2590,(R Z4037 u26 26),(R u14 Z1520 14)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1855 100),(R u57 Z2927 57),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 (R u100 Z2054 100) 120),Z3317,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2387,Z3820,(R u120 Z1226 120)⟩,⟨Z1583,Z2647,Z4072,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1588,(R u120 Z2674 120),(R Z4081 u42 42)⟩,⟨(R u79 Z757 79),(R u100 Z1865 100),(R u121 Z2933 121),(R u79 Z757 79)⟩,⟨Z1038,(R u57 Z2076 57),Z3323,Z1038⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2408 u15 15),Z3854,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1655 u128 128),(R u101 (R u85 Z2746 85) 101),Z4102⟩,⟨(R u79 Z811 79),(R u101 Z1898 101),(R u60 (R u57 Z3001 57) 60),(R u79 Z811 79)⟩,⟨(R u21 Z1081 21),Z2170,Z3521,(R u21 Z1081 21)⟩,⟨(R (R u91 Z1390 91) u123 123),(R u79 Z2428 79),(R Z3983 u26 26),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨Z289,(R u100 Z1750 100),Z2823,Z4133⟩,⟨Z924,(R u37 Z1961 37),(R u121 Z3150 121),Z924⟩,⟨(R u21 Z1144 21),(R u100 Z2260 100),Z3635,(R u21 Z1144 21)⟩,⟨(R u85 Z1487 85),(R u121 Z2516 121),Z4021,(R u85 Z1487 85)⟩⟩,⟨⟨Z512,(R u100 Z1800 100),(R (R u120 Z2907 120) u128 128),Z4159⟩,⟨(R u91 Z971 91),Z2026,Z3231,(R u91 Z971 91)⟩,⟨(R Z1206 u56 56),Z2356,Z3691,(R Z1206 u56 56)⟩,⟨Z1539,(R Z2615 u179 179),(R Z4043 u26 26),Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u79 Z1595 79),(R u100 Z2683 100),Z4085⟩,⟨(R u79 Z776 79),(R u100 Z1869 100),(R u121 Z2941 121),(R u79 Z776 79)⟩,⟨(R u21 Z1046 21),(R u121 Z2100 121),Z3352,(R u21 Z1046 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2413,Z3900,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1659,Z2773,(R Z4117 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),(R u57 Z3013 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R (R Z2193 u44 44) u171 171),Z3545,(R u85 Z1104 85)⟩,⟨(R u91 Z1421 91),Z2439,(R Z3995 u42 42),(R u91 Z1421 91)⟩⟩,⟨⟨(R u79 Z335 79),Z1755,(R u120 Z2837 120),Z4139⟩,⟨Z929,(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z929⟩,⟨(R u85 Z1166 85),(R u37 Z2284 37),Z3644,(R u85 Z1166 85)⟩,⟨Z1500,(R (R Z2563 u58 58) u178 178),Z4026,Z1500⟩⟩,⟨⟨(R u79 Z551 79),Z1817,(R (R u120 Z2911 120) u128 128),(R u79 Z551 79)⟩,⟨(R Z985 u81 81),(R u100 Z2044 100),(R (R Z3235 u64 64) u191 191),(R Z985 u81 81)⟩,⟨(R u120 Z1217 120),Z2367,Z3755,(R u120 Z1217 120)⟩,⟨Z1553,(R Z2620 u179 179),(R Z4049 u26 26),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u79 Z1599 79),(R u120 (R u100 Z2692 100) 120),Z4089⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 Z1882 37),(R (R u121 Z2945 121) u123 123),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1062 85),Z2112,Z3488,(R u85 Z1062 85)⟩,⟨(R Z1337 u74 74),(R u79 Z2417 79),Z3905,(R Z1337 u74 74)⟩⟩,⟨⟨(R u12 Z158 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2791 120),(R Z4123 u42 42)⟩,⟨Z883,(R u37 Z1911 37),(R u57 Z3112 57),Z883⟩,⟨(R u85 Z1109 85),(R Z2217 u123 123),Z3555,(R u85 Z1109 85)⟩,⟨(R (R Z1446 u76 76) u124 124),(R Z2482 u128 128),Z4003,(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z402,Z1782,(R u120 Z2841 120),Z4143⟩,⟨Z936,(R u101 Z1986 101),(R Z3206 u128 128),Z936⟩,⟨Z1180,Z2329,Z3661,Z1180⟩,⟨(R u14 Z1514 14),Z2586,Z4033,(R u14 Z1514 14)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1850 100),(R u57 Z2924 57),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1001,(R u100 Z2048 100),(R (R Z3260 u123 123) u128 128),Z1001⟩,⟨Z1222,Z2382,Z3816,Z1222⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z2644 u123 123),Z4069,(R (R Z1579 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4093⟩,⟨(R u12 Z794 12),(R u101 Z1892 101),(R u121 Z2980 121),(R u12 Z794 12)⟩,⟨Z1076,(R Z2166 u74 74),Z3503,Z1076⟩,⟨(R u91 Z1372 91),(R u79 Z2424 79),Z3913,(R u91 Z1372 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u101 (R u65 Z1704 65) 101),(R u120 Z2795 120),Z4127⟩,⟨Z920,(R u101 Z1939 101),(R u121 Z3137 121),Z920⟩,⟨(R u21 Z1131 21),(R Z2222 u123 123),Z3610,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),(R Z2486 u128 128),Z4015,(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1796 100),Z2858,Z4149⟩,⟨(R Z962 u27 27),(R u101 Z1998 101),(R Z3210 u128 128),(R Z962 u27 27)⟩,⟨Z1193,Z2343,Z3668,Z1193⟩,⟨Z1527,Z2591,(R (R Z4039 u26 26) u42 42),Z1527⟩⟩,⟨⟨(R u79 Z656 79),(R u100 Z1858 100),(R u57 Z2928 57),(R u79 Z656 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2055 100),Z3318,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2388,Z3821,(R u120 Z1228 120)⟩,⟨(R u91 Z1584 91),(R u60 Z2649 60),Z4073,(R u91 Z1584 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
