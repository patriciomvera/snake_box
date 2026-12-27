import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (lf 548869) (lf 12684992677) (lf 9076798001593970114710) (lf 3244399)) (node (lf 918828892453707908) (lf 101717107974313) (lf 1013431976714698912) (lf 14362001443)) (node (lf 828750302635278472) (lf 680003) (lf 16040960209) (lf 125358687682646)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 1153060609606779068) (lf 8412526040113556504708))) (node (node (lf 11074084997) (lf 16040452239) (lf 68725987057693) (lf 117657408552976)) (node (lf 1466515) (lf 4228341811) (lf 129757741613220) (lf 11274838056)) (node (lf 999903581619568790) (lf 56630687948871) (lf 679987) (lf 138553766936676)) (node (lf 127005875364007) (lf 14966972559) (lf 141304224751841) (lf 127005875364007))) (node (node (lf 13355786375) (lf 1466419) (lf 16980353181) (lf 123155503644696)) (node (lf 1237015) (lf 33538661785629) (lf 1925227) (lf 126455917625396)) (node (lf 15100813469) (lf 13960265924) (lf 16712130743) (lf 15100813469)) (node (lf 101716705222823) (lf 123709085556881) (lf 3195179) (lf 101716705222823))) (node (node (lf 9731907719) (lf 846777897163571364) (lf 1827035) (lf 125354795368476)) (node (lf 118209782161559) (lf 12819325111) (lf 15906676909) (lf 14362894422)) (node (lf 55528894308389) (lf 1794255) (lf 2072827) (lf 55528894308389)) (node (lf 1532077) (lf 1728709) (lf 3195211) (lf 1532077)))) (node (node (node (lf 1597573) (lf 1433647) (lf 66526963769369) (lf 3252619)) (node (lf 11745222791) (lf 136901614297257) (lf 1153045214430625952) (lf 15301640227)) (node (lf 14698373275) (lf 1728707) (lf 17248690353) (lf 136353804124246)) (node (lf 56627600613383) (lf 6376005711) (lf 1153058960071049406) (lf 56627600613383))) (node (node (lf 1351813) (lf 3288719377) (lf 139103322218715) (lf 15771762704)) (node (lf 1286291) (lf 16845889723) (lf 468430992672604198) (lf 125355600674856)) (node (lf 18143888220177) (lf 14430101703) (lf 2023635) (lf 138553901154406)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 3187075) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 3691405331) (lf 53332690001999) (lf 15771828248)) (node (lf 47830433718279) (lf 139100906021045) (lf 1007723) (lf 138550545711156)) (node (lf 1335331) (lf 13960265864) (lf 16577781975) (lf 1335331)) (node (lf 6789194545579406164104) (lf 1712273) (lf 3326251) (lf 6789194545579406164104))) (node (node (lf 9731907717) (lf 30239925518358) (lf 1827023) (lf 136349911810076)) (node (lf 12282159239) (lf 12819292335) (lf 139104127590573) (lf 15302418532)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 2056379) (lf 88253503491431971867082756)) (node (lf 1532067) (lf 52232775720983) (lf 3178833) (lf 1532067)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 14832853147) (lf 83572547584016)) (node (lf 6493974569610265067656) (lf 136901614182553) (lf 1876069) (lf 1925155)) (node (lf 8117414157133615939724) (lf 1679557) (lf 1153052362329948336) (lf 15033262176)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 1126035162746568894) (lf 88859811084653856798556166))) (node (node (lf 2617319431) (lf 11215841098488869093392) (lf 15101305037) (lf 10200834072)) (node (lf 1286297) (lf 8389107771) (lf 1108016365720846534) (lf 136350717116456)) (node (lf 53328528777233) (lf 14430036103) (lf 2056371) (lf 16913358972)) (node (lf 26940786647049) (lf 14027448465) (lf 3326211) (lf 26940786647049))) (node (node (lf 13745036271623) (lf 12282388627) (lf 123710025162959) (lf 10940022812)) (node (lf 10268893331) (lf 139100905971869) (lf 2056427) (lf 123157516910646)) (node (lf 811043) (lf 876623) (lf 17181909238) (lf 811043)) (node (lf 828759099802173576) (lf 5839151123) (lf 3309887) (lf 828759099802173576))) (node (node (lf 92919001391241) (lf 105015642742935) (lf 436900847076180000) (lf 12080021539)) (node (lf 1253401) (lf 4228358177) (lf 1958119) (lf 1925187)) (node (lf 99517145063557) (lf 7315529805) (lf 68727664902204) (lf 99517145063557)) (node (lf 4094042157) (lf 396364601467912214) (lf 3342673) (lf 4094042157)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 68725987057755) (lf 92368640737296)) (node (lf 7674638256168252833928) (lf 1116994424628641944) (lf 129757741859012) (lf 16644333688)) (node (lf 12819062927) (lf 15369543813) (lf 1007699) (lf 126459138850916)) (node (lf 100616656707719) (lf 14966972615) (lf 2105593) (lf 100616656707719))) (node (node (lf 4765048839) (lf 11879686313) (lf 123709890863261) (lf 100065759117336)) (node (lf 1286277) (lf 4094074909) (lf 66527500755045) (lf 13087703092)) (node (lf 6509830169) (lf 14027382981) (lf 1126035161941164210) (lf 6509830169)) (node (lf 468400752277356552) (lf 15101206733) (lf 3211559) (lf 468400752277356552))) (node (node (lf 22541666230281) (lf 3557179428) (lf 15101321423) (lf 10469531676)) (node (lf 12282175639) (lf 1564735) (lf 13429720636300764741676) (lf 15772074038)) (node (lf 1859747) (lf 1679555) (lf 2056315) (lf 1859747)) (node (lf 876603) (lf 14698602707) (lf 3342661) (lf 876603))) (node (node (lf 6198790635083801870468) (lf 9076653869361651925142) (lf 123710025212065) (lf 548899)) (node (lf 396334361072549896) (lf 4026925088) (lf 16040714415) (lf 16644595832)) (node (lf 125906229436549) (lf 14027432133) (lf 141304224653533) (lf 125906229436549)) (node (lf 7315365933) (lf 999917328870719638) (lf 3178861) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440767492) (lf 11611185293) (lf 66526963769431) (lf 3285391)) (node (lf 9731956871) (lf 101717107974297) (lf 1153045214564941984) (lf 14362632278)) (node (lf 12550643867) (lf 811075) (lf 17248936145) (lf 126458199326806)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1139548160517701820) (lf 1368103))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 68725718491165) (lf 123154966773776)) (node (lf 1728659) (lf 12819341499) (lf 1892455) (lf 13087604776)) (node (lf 999903581619568782) (lf 56630687883271) (lf 67076786634802) (lf 15435915366)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 17249050849) (lf 127005875298439))) (node (node (lf 11208351879) (lf 3691421747) (lf 9298167940976811278492) (lf 125354526933016)) (node (lf 30238247673875) (lf 68723570810925) (lf 893035) (lf 12080472116)) (node (lf 10805780625) (lf 114362498449544) (lf 2023655) (lf 10805780625)) (node (lf 97318121824393) (lf 14027432081) (lf 3244331) (lf 97318121824393))) (node (node (lf 92919001325703) (lf 1499191) (lf 14967038159) (lf 126454307012636)) (node (lf 12282159251) (lf 12819325111) (lf 16980484301) (lf 15033172035)) (node (lf 55528088969221) (lf 1925327) (lf 16980599003) (lf 55528088969221)) (node (lf 1925293) (lf 1810629) (lf 3244363) (lf 1925293)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 6376104027) (lf 3187075)) (node (lf 927837190414786694) (lf 136901614297241) (lf 6913040483) (lf 15302156388)) (node (lf 981886983818403986) (lf 1859779) (lf 140753462198480) (lf 138552827412566)) (node (lf 56628540203047) (lf 7449747535) (lf 1153058960070918334) (lf 56628540203047))) (node (node (lf 1613957) (lf 3288703017) (lf 16980353243) (lf 136349106503696)) (node (lf 1482899) (lf 9224227824150620029082) (lf 495453140528185382) (lf 126455112319016)) (node (lf 2214830105) (lf 15503843527) (lf 2023603) (lf 16643981419)) (node (lf 1384489) (lf 1513254010252525584) (lf 3227907) (lf 1384489))) (node (node (lf 13356032135) (lf 12282405043) (lf 123710025195735) (lf 136349643374616)) (node (lf 47832447000599) (lf 139100906021021) (lf 1941739) (lf 12214362166)) (node (lf 303139) (lf 13960249480) (lf 16577781943) (lf 303139)) (node (lf 828759099802173604) (lf 15101206673) (lf 3178801) (lf 828759099802173604))) (node (node (lf 92919001325701) (lf 34088551759894) (lf 1843297) (lf 138548935098396)) (node (lf 14429642887) (lf 1564855) (lf 9298226494919463764140) (lf 15435874371)) (node (lf 99517413531813) (lf 1679437) (lf 16846119099) (lf 99517413531813)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 3211601) (lf 1053944579064430754)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 16846151899) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 833265998702641304) (lf 486445941139456068) (lf 1335403)) (node (lf 10805764239) (lf 15369609413) (lf 140753461969072) (lf 15772418144)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 17249050873) (lf 88859811120685952352403462))) (node (node (lf 4764803079) (lf 11879702697) (lf 16980386013) (lf 10939990040)) (node (lf 1253509) (lf 68723570860085) (lf 1108016365720846502) (lf 138549740404776)) (node (lf 6509830173) (lf 15503777927) (lf 1859795) (lf 138555109113976)) (node (lf 468400752277372964) (lf 15101206735) (lf 3350935) (lf 468400752277372964))) (node (node (lf 22541666164743) (lf 1482805) (lf 15101321431) (lf 92369446043676)) (node (lf 100615582834835) (lf 139100905906333) (lf 1941613) (lf 125356540198966)) (node (lf 1351843) (lf 745539) (lf 140754200477880) (lf 1351843)) (node (lf 828759099802157192) (lf 1761491) (lf 3350935) (lf 828759099802157192))) (node (node (lf 10268844169) (lf 135801968320663) (lf 436900847076114464) (lf 12080930868)) (node (lf 17593863946248) (lf 4161241136) (lf 16040911023) (lf 1597547)) (node (lf 125906229469349) (lf 6241755205) (lf 68727664771132) (lf 125906229469349)) (node (lf 7315267629) (lf 423386749323493398) (lf 3178845) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 12819226791) (lf 53332555816989) (lf 98965710602256)) (node (lf 1204243) (lf 1116994424494424216) (lf 129757741858980) (lf 16912769148)) (node (lf 14966841487) (lf 15369609413) (lf 1007667) (lf 15301697636)) (node (lf 127005875314855) (lf 16040714439) (lf 17249018081) (lf 127005875314855))) (node (node (lf 9597689991) (lf 11879686289) (lf 139103322218653) (lf 10201096216)) (node (lf 1482909) (lf 8389107765) (lf 57731273498665) (lf 117659824472116)) (node (lf 6509830161) (lf 13356277897) (lf 2040055) (lf 6509830161)) (node (lf 97318121824421) (lf 1712333) (lf 3309863) (lf 97318121824421))) (node (node (lf 9739988966106397196292) (lf 4026966052) (lf 1843423) (lf 13087506460)) (node (lf 14429659287) (lf 4228341815) (lf 13429788191944845393964) (lf 136351656640566)) (node (lf 1351717) (lf 1794253) (lf 8389615707) (lf 1351717)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3227975) (lf 10994736881380318609442))) (node (node (lf 86321394720901) (lf 9076626847213796245654) (lf 123710025113761) (lf 1597475)) (node (lf 48380659310600) (lf 1597507) (lf 16040911055) (lf 16912449603)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 139104127525053) (lf 6641602578041397330052)) (node (lf 11879686309) (lf 1108007568553951382) (lf 3309933) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 53332287348761) (lf 3309935)) (node (lf 11745239183) (lf 136901614297269) (lf 9445746397716005126304) (lf 15033172003)) (node (lf 14698127515) (lf 1614019) (lf 17248919761) (lf 14362173526)) (node (lf 56628003282983) (lf 1695823) (lf 1153060608667254972) (lf 56628003282983))) (node (node (lf 11074117765) (lf 1450033) (lf 12839492372788972978204) (lf 125353990062096)) (node (lf 10537345171) (lf 12685107379) (lf 495453140528414790) (lf 117659019165736)) (node (lf 999903581619536014) (lf 12027664488512300269574) (lf 2056439) (lf 15772467302)) (node (lf 6715398561535624495238) (lf 1712209) (lf 17249018081) (lf 6715398561535624495238))) (node (node (lf 13355835527) (lf 3959857203) (lf 1826911) (lf 126454038577176)) (node (lf 47830433718291) (lf 68723570810909) (lf 909419) (lf 15772057652)) (node (lf 15100813465) (lf 114362498449544) (lf 2023639) (lf 15100813465)) (node (lf 97318121808009) (lf 1843409) (lf 3260715) (lf 97318121808009))) (node (node (lf 10268778631) (lf 34088551858214) (lf 14967038159) (lf 10469859356)) (node (lf 14429642899) (lf 1564859) (lf 16980484269) (lf 15033983072)) (node (lf 55528894341157) (lf 1794243) (lf 16980598971) (lf 55528894341157)) (node (lf 1532079) (lf 14765670596) (lf 3293515) (lf 1532079)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 14967087323) (lf 3219847)) (node (lf 1187857) (lf 101716973658265) (lf 15504023779) (lf 15435874339)) (node (lf 1286173) (lf 1613893) (lf 140753462198448) (lf 125359358771296)) (node (lf 56628540137479) (lf 6375989319) (lf 1153058959534047422) (lf 56628540137479))) (node (node (lf 13221798021) (lf 3288702993) (lf 14832853149) (lf 138548129792016)) (node (lf 10537345157) (lf 1548349) (lf 495452590436827174) (lf 11275165736)) (node (lf 53328528777241) (lf 13893165191) (lf 2056419) (lf 16644923512)) (node (lf 26940786663461) (lf 15101206735) (lf 3252619) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 15101321435) (lf 138548666662936)) (node (lf 47832446984211) (lf 103915996946589) (lf 1958123) (lf 13087719478)) (node (lf 319523) (lf 876621) (lf 16577650871) (lf 319523)) (node (lf 792726454291169416) (lf 1728595) (lf 3211569) (lf 792726454291169416))) (node (node (lf 10268778629) (lf 101717107957927) (lf 53332690051153) (lf 11274616867)) (node (lf 14429905047) (lf 1564847) (lf 1957999) (lf 15436636262)) (node (lf 95119098552453) (lf 5436448837) (lf 2072701) (lf 95119098552453)) (node (lf 1417261) (lf 423386749323591750) (lf 3244369) (lf 1417261)))) (node (node (node (lf 873787397950718084) (lf 7449600047) (lf 9224371956933029675162) (lf 9663963152)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 486445941139456036) (lf 1925283)) (node (lf 12819112079) (lf 1876165) (lf 140753327751344) (lf 136354475212896)) (node (lf 100617059377319) (lf 14966989007) (lf 2105597) (lf 100617059377319))) (node (node (lf 2617434119) (lf 11879702673) (lf 15101304989) (lf 92369177608216)) (node (lf 1482905) (lf 68723570860061) (lf 1108012517094375590) (lf 100067638165556)) (node (lf 2214797329) (lf 127008023109831) (lf 1859763) (lf 2214797329)) (node (lf 468396903785332744) (lf 123709085573265) (lf 3178761) (lf 468396903785332744))) (node (node (lf 13745036271621) (lf 32988906012708) (lf 15101321431) (lf 98966515908636)) (node (lf 118207768879251) (lf 851282596235411612) (lf 68726792429645) (lf 126456051843126)) (node (lf 1368227) (lf 12175328519692063703106) (lf 16712122552) (lf 1368227)) (node (lf 483375) (lf 1794259) (lf 3227973) (lf 483375))) (node (node (lf 11342585993) (lf 7010591510958326464662) (lf 436900846807679008) (lf 12214255651)) (node (lf 48380659310614) (lf 4161241120) (lf 1958095) (lf 1925315)) (node (lf 125905424130181) (lf 7315497029) (lf 563017030879117372) (lf 125905424130181)) (node (lf 4094009381) (lf 122609976533143) (lf 3277149) (lf 4094009381)))) (node (node (node (lf 4630814725) (lf 11745419407) (lf 68725718605853) (lf 100065222246416)) (node (lf 1237139) (lf 1531963) (lf 125909249589412) (lf 98967321215016)) (node (lf 855771900466610318) (lf 15369543813) (lf 811091) (lf 15772450916)) (node (lf 127004935774343) (lf 13893165199) (lf 2105569) (lf 127004935774343))) (node (node (lf 10134560903) (lf 11879653521) (lf 16980353229) (lf 13087473688)) (node (lf 1482885) (lf 8389107757) (lf 66527500754985) (lf 123157382692916)) (node (lf 10805813401) (lf 14027382921) (lf 16712130791) (lf 10805813401)) (node (lf 101716168335525) (lf 14027432081) (lf 3326247) (lf 101716168335525))) (node (node (lf 84122371432583) (lf 12416622757) (lf 14967070935) (lf 117658213859356)) (node (lf 100615582834823) (lf 4228309039) (lf 16980484325) (lf 138550679928886)) (node (lf 29140078370853) (lf 1925325) (lf 8389615675) (lf 29140078370853)) (node (lf 1433773) (lf 14698569875) (lf 3342663) (lf 1433773))) (node (node (lf 95118293082253) (lf 9076653869361651826838) (lf 141302345474209) (lf 1335363)) (node (lf 12416458905) (lf 565315) (lf 16040911023) (lf 16913031292)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 1153060609606910172) (lf 8412490009117514285188)) (node (lf 12685025453) (lf 1108003719927611542) (lf 3342701) (lf 12685025453))))) (node (node (node (node (lf 1335429) (lf 15906349229) (lf 66526426882073) (lf 3342703)) (node (lf 13892722831) (lf 101717107875993) (lf 1153045214564843680) (lf 15033720928)) (node (lf 120407060603027) (lf 1630403) (lf 15906513073) (lf 15772336214)) (node (lf 56628540153895) (lf 5436465223) (lf 1153058960071049438) (lf 56628540153895))) (node (node (lf 13221601413) (lf 3288719401) (lf 15101305051) (lf 126453501706256)) (node (lf 1253523) (lf 12685107355) (lf 495453140528414758) (lf 123156577386536)) (node (lf 1318945) (lf 12027736546106338197510) (lf 2023651) (lf 136354877866086)) (node (lf 8486285992611741450374) (lf 53331750412305) (lf 3162371) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 3557187603) (lf 53332690034775) (lf 10201423896)) (node (lf 30238247673863) (lf 103916399665309) (lf 876643) (lf 136351522422836)) (node (lf 15100813457) (lf 13289160840) (lf 2023607) (lf 15100813457)) (node (lf 101716168319113) (lf 15101206673) (lf 3309867) (lf 101716168319113))) (node (node (lf 11342520455) (lf 34088551858198) (lf 1827031) (lf 15771861020)) (node (lf 118209782145171) (lf 12819292335) (lf 15906480301) (lf 15301640259)) (node (lf 55528894275589) (lf 1925339) (lf 2056411) (lf 55528894275589)) (node (lf 1925295) (lf 1761367) (lf 3342667) (lf 1925295)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 16846135515) (lf 3277179)) (node (lf 44533509398537) (lf 136901614280873) (lf 8634112179769926238370) (lf 15436374118)) (node (lf 12684894365) (lf 1459208065340948484) (lf 130857723101360) (lf 126458870415456)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 1153056760510791870) (lf 88858040197222780681601030))) (node (node (lf 1543577607) (lf 3288670225) (lf 139103053766813) (lf 85772107743256)) (node (lf 12147990681) (lf 4094124085) (lf 135805189808295) (lf 15771959336)) (node (lf 2214830097) (lf 15503909063) (lf 2056403) (lf 16912449643)) (node (lf 22542605918217) (lf 1712335) (lf 3293443) (lf 22542605918217))) (node (node (lf 1122313) (lf 12550856883) (lf 15101321435) (lf 10469269532)) (node (lf 47832446984199) (lf 139100905971885) (lf 1925347) (lf 117659958689846)) (node (lf 417827) (lf 647235) (lf 2039929) (lf 417827)) (node (lf 828755251310133384) (lf 6107619411) (lf 3277119) (lf 828755251310133384))) (node (node (lf 11342520453) (lf 105015777091735) (lf 53332690051105) (lf 11275624488)) (node (lf 118209782145159) (lf 4228358193) (lf 1648378493627121710) (lf 876611)) (node (lf 125905692598437) (lf 6241787981) (lf 68727664902236) (lf 125905692598437)) (node (lf 3288703013) (lf 423386749323591702) (lf 3293521) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 1810525) (lf 10939924496)) (node (lf 7674638256168252850312) (lf 1116994424628740248) (lf 468429893160960036) (lf 16643981347)) (node (lf 14966546583) (lf 1613957) (lf 1007715) (lf 138553498501216)) (node (lf 127005338443943) (lf 16040730831) (lf 17249050849) (lf 127005338443943))) (node (node (lf 4764917767) (lf 97318390276241) (lf 139103322218701) (lf 98966247473176)) (node (lf 12147990661) (lf 4094074925) (lf 1108016365720617126) (lf 12080144436)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 1728691) (lf 53328528744465)) (node (lf 468400752277372936) (lf 14027448465) (lf 3178789) (lf 468400752277372936))) (node (node (lf 22541666164741) (lf 4026966066) (lf 15101321423) (lf 100066027552796)) (node (lf 10268893319) (lf 1135011022429847708) (lf 68726792429613) (lf 12214689846)) (node (lf 1466531) (lf 1695949) (lf 17181909176) (lf 1466531)) (node (lf 876591) (lf 1728659) (lf 3260741) (lf 876591))) (node (node (lf 11342651529) (lf 9076653869361651925158) (lf 436899747296051232) (lf 12215148598)) (node (lf 48380189523976) (lf 4161142816) (lf 1958063) (lf 16643981379)) (node (lf 125906229502117) (lf 7315628109) (lf 68726725247036) (lf 125906229502117)) (node (lf 7315234853) (lf 1108007568553951430) (lf 3318163) (lf 7315234853)))) (node (node (node (lf 1122437) (lf 16040583343) (lf 68725987057741) (lf 13087408144)) (node (lf 1269907) (lf 4228358203) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 999887088542466190) (lf 1630279) (lf 811059) (lf 136354743648356)) (node (lf 100617059360903) (lf 16040845519) (lf 17249050873) (lf 100617059360903))) (node (node (lf 11208302727) (lf 797232803100295312) (lf 14832738461) (lf 117657945423896)) (node (lf 810733705035399300) (lf 8389107741) (lf 66527500738601) (lf 125356405981236)) (node (lf 10805813393) (lf 14027366537) (lf 16712130775) (lf 10805813393)) (node (lf 92919941079177) (lf 15101206733) (lf 3162411) (lf 92919941079177))) (node (node (lf 92918464454791) (lf 12685058213) (lf 14967070935) (lf 123155772080156)) (node (lf 118207768879239) (lf 1432179320012849198) (lf 15906676941) (lf 14362001475)) (node (lf 29139809902597) (lf 1695939) (lf 13946297033705294348346) (lf 29139809902597)) (node (lf 1417379) (lf 1810643) (lf 3162443) (lf 1417379))) (node (node (lf 112710479126669) (lf 9076653868811560468630) (lf 1153045214564942032) (lf 1597603)) (node (lf 12416393353) (lf 581699) (lf 17248936173) (lf 123159664394326)) (node (lf 8412526037914533249156) (lf 15906480325) (lf 1153060609606910140) (lf 8412526037914533249156)) (node (lf 15906250925) (lf 1108007568553853078) (lf 3211631) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9f22afc4c90abd 0x9e213ac2750a56 0x118c1fb427d8496 0x14d425947358a8a) (w 0x113c1b447378a56 0x14841f7473988b2 0x1cf62b0857c8e77 0x36c39fc54507f5)) (q (w 0xfe429483fe81b7 0xffe228832907f3 0x1afa3a0c2b904ad 0x4023a1c6c909ba) (w 0x122c2524745828a 0x1d2630685e08e8f 0x16023a5c3c508fd 0x100c23a474d8ac2))) (q (q (w 0x1d4617681ea8e9f 0x1cfa3a9c5930aa1 0x9d23aac3d308ce 0xbac13c475785d6) (w 0x137424c47598a8e 0xff23aec3150eb7 0xc441f2475f865e 0x1d8e2b0857e8ec3)) (q (w 0x1d323b2c33107f1 0x12e438647678b2e 0x1dae09e811c8ed3 0x12223b6c0b50ca9) (w 0x90c12c476f878a 0x1dce2a085548ee3 0x17923bac0b50d8d 0x76c1aa85c70bee)))) (q (q (q (w 0x133427b81ea8eef 0x1dee19880148ef3 0x17223bec2d904f1 0x9e22e4c1db0b66) (w 0x147c24b477f8a8e 0x36e23380da8f03 0x1ad23b6c0b10ed9 0x1a7a3c1c69d050e)) (q (w 0x1e0e3c1828d0506 0x1e161a383790691 0x523c3c1fb03d5 0xff237cc6990df2) (w 0x94400a47898662 0x66c2a584b68f17 0xb8e17181ea8f1b 0x73a3bdc3070ef5))) (q (q (w 0x16123c7c15302aa 0x112c3b2479189a6 0x14a429b827a8f27 0x1e562b184148a6f) (w 0x76a3cbc54704f5 0x116c24345c78b8e 0x7423cdc1450f33 0x1e2c13d479d833a)) (q (w 0x1e2e0cd854b0666 0x41e1ee81070829 0x55c33b854d04f5 0x100c1f943dd82aa) (w 0x1e8612182568f3f 0xd2a3d1c16104b5 0x15423d2c3a5009e 0x1ea629e87a78b32))))) (q (q (q (q (w 0xd2a3d5c3150939 0x1ebe18887ad8776 0x15ca3d8c24304c9 0xb6413247b38a36) (w 0xd543a485fe8f6b 0x1d262b085868bff 0xc2e186090b55 0xb2416781ea8f6f)) (q (w 0x1eee29885908f73 0x9523dec2bf0ae5 0x18242f147bf8486 0x41421784148f83) (w 0xb2c16981ea885f 0x1f0e0b9849a8597 0x14e22d8c5b30b61 0x5840d945b3849e))) (q (q (w 0x1f1e12781ea8f8b 0x9623e4c5630a71 0x139c1b447cb82b6 0xc1c289850d0726) (w 0x144c0ff850a8f9b 0x1f4628584eb0f9f 0xbe23e9c56903d5 0x14f42a847d58576)) (q (w 0x1f661d284768faf 0x16ae2d685ab0005 0x3e22d6c1030241 0x30407a47db80b2) (w 0xdd61ba856e8fbb 0x5540d087c704f1 0x1f8612582608fbf 0x1f7c12782a90a71)))) (q (q (q (w 0xaa60d0815503d6 0x76a3f1c19703d5 0x170c0ed47b78f6e 0x145e28b84928b87) (w 0x7aa2f1c5e306a9 0x1052163c2cd058e 0x4162b38461020a 0xb362d485a70005)) (q (w 0xfc22d3c12d08e1 0x13443e945a98196 0x159c23085908fa7 0x1f9e06380f88fcb) (w 0x9a23f4c5610b11 0x167c3eb47eb8486 0xfc429082688fdb 0x1fc618e849c8fdf))) (q (q (w 0x95a3f9c2eb0b21 0x90412b47f58f66 0x90c15d82568fef 0x1fee12082788ff3) (w 0x1ff61eb82510a71 0x1fba3ffc2e50b21 0xa2c2aa47ef8196 0x200e03880969003)) (q (w 0x17be2fb85ef0755 0xfea402c2910aa9 0x15a43ff480787a6 0x22e10e808a8fff) (w 0x1d62404c22f05f1 0x1eee06c82eb0f76 0xbe2401c23d1005 0x1252405c2bf0256)))))) (q (q (q (q (q (w 0x1292406c2590a3e 0x25a407c3f10a3a 0x11441fb4811810a 0xf6422583f69027) (w 0x39c1ed83fc902b 0x116c2c548178a9a 0x124025827a9033 0x207628e84a89037)) (q (w 0x69a40fc48d0965 0x104408548218436 0x9e440d88209047 0x208607083fd04f6) (w 0x10dc412c3b90911 0x1ae43628738904f 0x20a61d984868e73 0x20841eec0e107b9))) (q (q (w 0x20ae00f81009043 0x9da111c0850445 0x20741f8482d8342 0x20be08182aa903b) (w 0x86c13880470349 0x20ce26e857e9063 0x12d23c3c2190f0d 0x16c400148358082)) (q (w 0x20de2a184b28b63 0x20e624685490969 0x69a41dc083012d 0x162413b84f709e2) (w 0xba4171483d8a8e 0x9f410d827a85c7 0x122c253421b8496 0x20fe229873e85d3)))) (q (q (q (w 0x12a2420c4ed0b21 0x21c1d148438916 0x211e1e28348908b 0x211a1eec26307b9) (w 0xafc32b48498666 0x13dc3e9484b8dba 0x1752426c58f0b16 0x1d622eac3550f82)) (q (w 0x21323e0c24b01b2 0x150c27887ff0ea2 0x7ac172858a8ea3 0x14942c7484f8fa6) (w 0x10c045458d8b1a 0x163e0aa88308117 0x123a19bc307066d 0x5540d2448f8616))) (q (q (w 0x6a60aa81a8834b 0x13aa0d3c155034d 0x54c0be44eb8996 0x5ee0a9817a82fb) (w 0x6020bfc15302fd 0x14fc2a8418182a6 0x214629f85549063 0x1e1a3e0c2830f81)) (q (w 0x130c26d478782a6 0x136626184d889b7 0x64a0c7c14d031d 0x5340c84193829a) (w 0xc9617f83248323 0x5a2193c2ff064d 0x131427741698296 0xc3e17e830e89df))))) (q (q (q (q (w 0x1dca3cec0670f39 0x152c3ef42898512 0x1f360f187cc8fbf 0xaa23c5c3070f15) (w 0x98c41042a98a96 0xe2d780029043 0x76a2d7c5bf03b5 0x17140ed45bf8b82)) (q (w 0x17062ef835483b7 0xd522e2c5e106a9 0x179c1aa45df8bca 0x157e307855e86ab) (w 0x17022d7c60b0b5d 0x18342df45c18c16 0x171630685c48b7f 0x175a2edc6090bb5))) (q (q (w 0x180c0ed45d78c06 0xe2fb800283b7 0x16f22efc5f70bbd 0x1bd400a45bd8ba6) (w 0xd7e1af80148ba7 0x52184c3090029 0x19ec00a4305860a 0x179637980148bc3)) (q (w 0x5217dc2fb0029 0xc2c00a4307860e 0xd661ac80148617 0x521b2c3650029) (w 0x1ba400a45e78d46 0x180e37e80148bef 0x52304c6e10029 0x1bb400a460b8d9a)))) (q (q (q (w 0x183e31e80148c1b 0x5231ec6e50029 0x187c00a467b8d72 0x5632d80148c3f) (w 0xda2009c01306d1 0x241b4465b8cfe 0x3e00783688013 0x174a1b4c6950cb5)) (q (w 0x56424745d38d2a 0x17860a485e0891f 0xbea2f2c6930bc9 0x56418542fb8cfa) (w 0x179e33785e68617 0x180a2fbc68b0bed 0x1a0c30446038d36 0x182e33b860a8c13))) (q (q (w 0x183a306c68f0c19 0x1a1c31e460f8c66 0x196e339867a8c7b 0x5230bc6170c3d) (w 0x1f7c13a40158ca2 0x19ee2a688208c3f 0x95233fc1611019 0x19aa351c1610f02)) (q (w 0x1eda35cc2b90576 0x57c366c247048a 0xd2a0afc25b04ae 0x1b961e286e1862a) (w 0x2400780130df1 0xc641a546e98e5a 0x34c18246ed878a 0x152c25a46f381ba))))))) (q (q (q (q (q (q (w 0xefc28546f58336 0x115c00746fd89be 0x81c2c04781889a 0x73c0fd81808f6f) (w 0x1dfa3cec19d0f3a 0xae417c47df85c6 0x29c05985e6901b 0x1bcc18383469043)) (q (w 0x1952429c0d301ba 0xc2242ac2bb057e 0x11fa42bc5370332 0x1cda42cc4570766) (w 0x66c259473789e2 0xa4130485b89e2 0x217e0ad849690bb 0x16aa430c5610b15))) (q (q (w 0x61c17448638186 0x936126882e90cb 0x20be0a6814b0365 0x158c22f83d9085d) (w 0x219e2a28860885f 0x1602434c52104cd 0xe04040486b8aca 0xe0607683fa8103)) (q (w 0xbea436c1870951 0xd2a437c0ab017a 0xca439a487187c6 0x21ce21e87608e6b) (w 0xfec232845f0dd1 0xf4c439854d01da 0x1ec034809890eb 0x20ee030883a80f7)))) (q (q (q (w 0x21de041807d0121 0x1d92063c0c710c5 0x15c4397476581d6 0x15ba431c4c30992) (w 0x15742b948798992 0x164215ac2b510f7 0x20ec37c487d8a8a 0x17e426d483b80f6)) (q (w 0x21fe0f984c30b82 0x17a2440c5af0b95 0xfda2f4c3ab0b82 0x88a441c549065e) (w 0x1534403422385ce 0x221e02c80fa910b 0x2182444c5950e91 0x15c07d488b85d6))) (q (q (w 0x223e2a28806911b 0x21e2448c4c70929 0x7c42bb48798986 0x21ee158887a83e3) (w 0x15ba449c4f10a1d 0x145e26a836d0a2e 0xe2443c85ef0b8d 0x102443d84770a2e)) (q (w 0xde01b84a88adf 0x17be107820b05d1 0x129244ac48b0929 0xda44bc38d0722) (w 0xdb41874035806a 0xdb62788512806f 0x9fa44cc48b0925 0xcbc258489b81da))))) (q (q (q (q (w 0xd244fc4f1113b 0xf241a240358916 0x22462618890868b 0xc12450c13901f5) (w 0xe9428a48a3805a 0x3d40608754914b 0x5f23aac4090272 0x14c3f348a789ca)) (q (w 0x4c00785f68fcf 0x7cc0f848a98012 0x22ae278859083e3 0x1992456c467100d) (w 0x6bc13448af8176 0x151427884b6835f 0x228e0a988a29163 0x11c4060844507f1))) (q (q (w 0x11143ee888e9167 0xafc17c48b588e2 0x130c2638492916f 0x22ee27a87489173) (w 0xb3c45ec4e50ec5 0x184c220862c917f 0x230e2ca874c9183 0x1362462c013060d)) (q (w 0x19722fdc5df0bf6 0x232621088c78176 0x13dc17a82d90fd1 0x230c2ca87b9055a) (w 0x1a0c38388c90e16 0x89c10a82f69193 0xc942ed860109de 0x61c4328843071e)))) (q (q (q (w 0x151c38186cf0fce 0x1ee2300c4bf0a86 0x230c2ca874909ee 0x89c115856e8fcf) (w 0x102425f8471045e 0x15bc45b88c68adf 0x11143f3870b0adf 0x1c1c30088c908e2)) (q (w 0x1f9e20486810d06 0x22de113822b0b8d 0x231e27981a10965 0x1f9e3aa87e70e01) (w 0x1c0a2b7c6810add 0x13b427886cf10ca 0x1c1c430874905c6 0x18042ca84bf0d06))) (q (q (w 0x15bc3858595117e 0x1f9c20b8471088a 0x15be20487550e02 0x1822300c595117d) (w 0x1c1c0098009001e 0x15be09c856e8eab 0xb7a3f3c13f1075 0x14cc25845cf8b9e)) (q (w 0x20ee19784f10802 0x163c464c52d0b21 0x13c4458883b0962 0xff22c7c32f0a92) (w 0x20ee2a6833101de 0x117401e87850dd1 0x151439a83f707fa 0x1be4458c33107a6)))))) (q (q (q (q (q (w 0x15bc38480bd0156 0x22fc171858a8adf 0x125a45fc5610b2a 0xe3c25448cb8916) (w 0x61c24584bb10ca 0x220e1e98882919b 0x25604c81130129 0x1ba2089c32f0691)) (q (w 0x15fa467c3af0776 0x23460f587b909ca 0x234e2c3852d0961 0x1ef2426c2ed1099) (w 0x166441847bd8842 0xea61d484769063 0x98246ac42108e1 0x100246bc15702a6))) (q (q (w 0x2f400a48d9863e 0xcc446248db8176 0xafc17a48c58652 0x237e055830691bb) (w 0xda246dc0ab11b5 0xc2c18381570f92 0x23861e483488f93 0x133c24748e380c2)) (q (w 0xd240118340891f 0xcc407783f88047 0x7ac172858891cb 0x239e11d82350fa6) (w 0x1cf23e8c4f50fa1 0x1622474c4e3087a 0x20b2475c4f705da 0xa143b9482d85ce)))) (q (q (q (w 0x239e473851291db 0x15bc477c53b0f4d 0x217445382608adf 0x14ae292852b0afe) (w 0x11d22f7c5ef05ed 0x22041184897912e 0x229e02781cc9103 0x62e16e818b04c9)) (q (w 0xc063818d04d1 0x12920c6c5c70b86 0x225c1c5c38b070e 0x23c611682f8912f) (w 0xfda479c19504ed 0x151444f48f588ba 0x23de15d8570913f 0x109c04e8009060d))) (q (q (w 0x23e602483e50862 0x20a20bec31502f9 0xe7419b482988b2 0x23f61cc833691f7) (w 0x15f247fc5470fd1 0x11141f649018b46 0x20d601f88349207 0xff2482c59f0aa5)) (q (w 0x16642ab45378a6e 0x24260328308920f 0x1740a180d70201 0x5f618b817c80bb) (w 0x126a485c07d0131 0x123424c490d891a 0x38c07485e6921f 0x244e1e983fc9223))))) (q (q (q (q (w 0x245605e80ab0bcd 0xf9248bc3d307c9 0x10cc2c24919862a 0x106422384709237) (w 0xaf40f882f8923b 0x247e1e2848683e3 0x24860a6814f04c9 0x248e18082ff0b51)) (q (w 0xf92492c48d0a71 0x4b423b4927862e 0x24ae09680f49253 0x1632496c13901e9) (w 0x884092492f89ee 0x101c49142218b1a 0x24c616287a09247 0x1962499c3150dcd))) (q (q (w 0x24d612182570572 0x21bc17d86b70172 0x76c2af4937813e 0xbe416e82db03de) (w 0xae409982f504aa 0x90c1a986ef0cf2 0x157e2ca857c86a7 0x121249cc5a30e95)) (q (w 0x167423f493b8796 0x22ae2a188aa927b 0xbfc27784ad0dd6 0x17243038303069e) (w 0xd3e3778679045a 0x24fe27d832b0961 0x12fc24b49418a86 0x150c27885869287)))) (q (q (q (w 0x36e1e980da928b 0xc0c18082430a45 0x25261d68480928f 0x163244ec5491139) (w 0xbea4a5c4f508ae 0xecc4a6c0130012 0x25462ce879a929f 0x250a465c1611195)) (q (w 0x250e18182fd02c2 0x8140bd49538dce 0x255e25286ea92ab 0x21b23afc5490ebd) (w 0x253a4acc30305fe 0x1d7c375494f877e 0x257642186ea92b7 0x257e27a84690b19))) (q (q (w 0x148a4b0c4410b05 0xc0c18089638ab2 0x259e162825692cb 0x1eaa4b4c9230dbd) (w 0x90c3a0496b891a 0x24de49b86ca92db 0x19624b7c53f07f5 0xae417a49718882)) (q (w 0x253e378894e92e7 0x1b7a2a9c5a50aa5 0x14ec2a845a588aa 0x121a2cdc59b0a77) (w 0x1241fd4975828e 0x14fc1e9897787ee 0x25ee29f875292f3 0x120a4bec4dd0935)))))))) (q (q (q (q (q (q (q (w 0xc5424c497f8282 0x260e11e85129303 0x261605889350d6d 0x248c31d8987816a) (w 0x1b2c47786f71313 0x26361e988729317 0xd2a3c4c3d30f11 0x261c365498f875e)) (q (w 0x2646491856e930f 0x105c49189170dbd 0x1b7a4c9c40908e2 0x1b7a4cac923100e) (w 0x261c31d89230a8a 0x265436588ef0dee 0x248c36f80eb08ce 0x1bdc4c3863b126e))) (q (q (w 0x100249bc6cb11de 0x3ac29785250662 0x26561998346930f 0x2c435b88550f41) (w 0x1041844997816a 0x1eac010834107ae 0xf1437283151232 0xf4c48c49998cfa)) (q (w 0x26762ce84889337 0x24624a7c00f129d 0x26724ccc9990a66 0x26861e2899f828a) (w 0x1e4e1ff8793001d 0xcc43c9803d0691 0xf4c1f2886f0622 0x18ec20386df078a)))) (q (q (q (w 0x18ea3c9c6f11342 0xc0417f85a9028a 0x268e1e2899d1343 0x8cc2d7829d03d5) (w 0x5a428785b70472 0x134c0fb84ed0426 0x125c24984a50952 0x1bac25c89590d42)) (q (w 0xbfc4d186df0226 0x1bbc33c86f10cfa 0x94c18182fd0002 0x19c4374001878a) (w 0x266437387930002 0xf4c3af41698d96 0x16a406086df0b6f 0x267c375863b01f2))) (q (q (w 0x5a435084bf12b2 0xc0417f8001009e 0x267409389990dce 0x63658793078a) (w 0xb642ac85451031 0x49c15f82f50ae6 0x1b7c21a865908fa 0x105c21986fb1342)) (q (w 0x1e4e44186ea82d3 0x5a636581690001 0x253a40cc00f1299 0xdec4a6c3b30de2) (w 0xfb423386de929f 0x121c222830105fe 0x5a4213894f0b3a 0x1bc440c41698002))))) (q (q (q (q (w 0x25661e987349033 0x1b7c20380b50c75 0x109c218881912b2 0x1202000c00102d2) (w 0x10e44ce416988b2 0xfb436f4999877e 0x1054222844b133f 0xc0417f89470ab2)) (q (w 0x26744a683d5126e 0x1adc0a08999086a 0x16324a6c6cb0002 0x267a4ccc395072e) (w 0xc0417f844508aa 0x1adc4a6893488ab 0x99a49ac6cb0002 0x163441f82d90182))) (q (q (w 0x18ea228c3d308a2 0x114436f84070f36 0x10c440c859d09ea 0x253a228c243084e) (w 0x1b7a228c451084e 0x51431d840712b2 0x1adc22883b30902 0x44c2479b88b2)) (q (w 0x24d4203863b0d96 0x258c20a45a58b4a 0x2536181830107aa 0x253440c83bf1279) (w 0x24d4228879b0b4a 0x1b2c00086b70486 0x116c4ba4001926e 0x447786f688a3)))) (q (q (q (w 0x169605382fa8003 0x16923cdc2bb04a9 0x167c29d49358166 0xf0c03f80988a77) (w 0x24f61d785128787 0x19e637786791101 0x5dc0be8331068d 0x1bdc36586a11322)) (q (w 0x21bc00086e311de 0x125c25c895a82fb 0x13c0be81730dce 0x56c49680fb0182) (w 0x1bdc204830305fa 0x4371813911de 0x261c20a417d87a6 0x11d440c8417088a))) (q (q (w 0xd241d283af08ee 0x24dc19880670f0a 0x10241e980010dc6 0x1b8c09c88ef0dee) (w 0x25da440c86f0002 0x1eac4c98527088a 0x22043508991062a 0x23bc37b86cb02fa)) (q (w 0xf4c00086e30272 0x1bdc365896910de 0x25c42af417d91de 0x1b2c2b684dd06a6) (w 0x21be2ac80010dc6 0x72c33c8183069d 0x8940ad81ef069f 0xbe412a82d905ba)))))) (q (q (q (q (q (w 0xaec2ae846705ea 0xa5c09c886f0df6 0x1b7c4a3855901e2 0x90c00086e31246) (w 0x23bc37b817d0d6e 0xd3a33cc1ab0d96 0xb74112815b02ca 0xbd417c825505b2)) (q (w 0x90c15d855d08ce 0xd3e0d585590d96 0x206425c84650f25 0x157c26984e30926) (w 0xd4c32c8441085e 0x19e4373834f0df6 0xa5c09c830305fa 0x1b7c4a3855901e2))) (q (q (w 0x1adc00086e31246 0x1b2c47786f702fa 0x21bc3fc86fa8003 0x435089430dce) (w 0x1b2c0be86b7128e 0xd02000c8ef0dee 0x5f619483af062a 0xd3e2ca84f50a15)) (q (w 0xd2c19680210b49 0xd4e18a84a10682 0x1bac03b832b0691 0x1bdc25f84b90d42) (w 0x19e6000863b11de 0xd4e1d784dd06a5 0x19e424984d3069d 0xbf41d783530dce)))) (q (q (q (w 0xd3e000863b0606 0xd4e16c813305e9 0x10f4215834f1031 0x19e6032835e869f) (w 0x431d89970d95 0xd3e1a787938df6 0x21be031806b05f5 0x12c2440c9990a21)) (q (w 0x12e424949238666 0x10524a3c30305fa 0xebc40c83d908ba 0x1bac27180770226) (w 0x250c4a385590d42 0x24dc18183010a46 0x1e4c1a780010c76 0x1b2c121898b0dbe))) (q (q (w 0x24de26988ef0dee 0x1e4c1a789650b05 0x1e4e49b86cb0486 0x1e4c49bc2ad04ad) (w 0x1ada365c6cb0486 0x1b9c3658793816a 0x266a000c0010c76 0x44c586df069e)) (q (w 0x205c33c83468003 0x1bc433e88c51032 0x3fc33d434f8002 0x3fe070875f00ee) (w 0xd3c1ec883b0b49 0x3fa1a7c7ad0002 0x19417d825107b6 0xfea07fc001069e))))) (q (q (q (q (w 0x15341a7c3d908be 0xeec40c45a58002 0xd2c1a383930b4a 0x3fc00080e100da) (w 0x12744aa849881ff 0xd2a33cc5330b4b 0x4cc406467b878a 0x10cc0d686e30d97)) (q (w 0x1bac37d84bd0952 0x1274269848d0aea 0x96c28d815b0942 0x105c18182ff04ae) (w 0xf9432c85758572 0x1bdc14386a10162 0x414186b70516 0x1eb405986788f5b))) (q (q (w 0x1eb60008283050e 0x90429a87cb0939 0xbfc1f880c10eb2 0x100c3d680010602) (w 0x1b8c3c980ff0dbe 0x34c37682fa81ff 0x1eb43a2800101ba 0x15d41f246ed81fe)) (q (w 0x21bc32c86a10cf2 0x51441580a70162 0x1bb43d680ff04a6 0x1b417d40ff8f26) (w 0x1bb407f803d01a6 0x66c0e740ff8002 0x1bb63b986f68aeb 0x3fe00087ad01fe)))) (q (q (q (w 0x157a3d6c54d04fd 0x13ba2afc56109ba 0x66c4ae47cb8426 0x13c43dd482b8306) (w 0xfb4000854b088a 0x100c18082ff0dd6 0x3040c187568f77 0xc0417f83f11086)) (q (w 0x1eec25c84030002 0x1eee3b980008eaf 0x3fc37387570dee 0x21be4a186a08eaf) (w 0xa2c14386b70dee 0x1b9c00087570506 0x20ec49a475781fe 0x1b7c1e98001128f))) (q (q (w 0x66c35047578eae 0x425c84bf0dd6 0x1b8c2a08552929b 0x154e000828b0eae) (w 0x21ba4a7c0770695 0x1b9c2a986f700ee 0x37449a486f81fe 0xaec25f86a292ab)) (q (w 0x10cc1f246a38d42 0x1a84143874492b7 0x1b8c000886f1286 0x1b9c2a986f70eae) (w 0x3fe000895501fe 0x1e4a2a9c19b04f5 0x1943a240ff81fe 0x19f400083170de6))))))) (q (q (q (q (q (q (w 0x254a3a2c93501fe 0xa1c35080ff062a 0x43a282830d6e 0x1b7c1e989468e8b) (w 0x43a286e30806 0x1bdc14587ba8e8b 0x20023a2c0010e8a 0x1a8c37b47578a82)) (q (w 0xa0c14582870d6e 0x1bb2351c00105fa 0x1bb635180011286 0x1eee00082ff1055) (w 0x72c16c822505e5 0x125c0ad87bb04ea 0xbf6000830305fa 0x152c37a853504f5))) (q (q (w 0x12e437583170f16 0x1dcc37b82fd129a 0x433e86ed0d42 0xbf63c986a301fe) (w 0x1a8e15d82bf0ed9 0xbf607f893305fa 0x1a8222ac74508a9 0x1b9c0808943050e)) (q (w 0x5142408315067e 0x115421980ff0002 0x2d435b82fd0df6 0x206422e899e867f) (w 0x15f4222839f06fe 0xc0417f88610b12 0x42a3874501fe 0xbf437d85950ac2)))) (q (q (q (w 0x255a1bfc00105d6 0xb642c884ed09f6 0xae423882f5088a 0x110440c86590266) (w 0xdfc20b843d0856 0xc0c17f85470ac2 0x1bec19f86e30002 0xcfe3c9874505fa)) (q (w 0x1bdc2a0828b1209 0xbf437d8001067e 0x14d43c584b485fb 0x12fc13d86eb0d42) (w 0xc5c373894d0972 0x19f42aa86f7062a 0xcfe17e80ff0002 0x1bdc37584b91265))) (q (q (w 0x419f85410a96 0x24ca19fc2fd01fe 0xa1c37b86a1097e 0x417e833f0516) (w 0xc5c379428b81fe 0x3fc000867d0516 0xa2e22b88ba81ff 0x1fca101c20302f5)) (q (w 0xbac13f42fd8a8e 0x12343ae433f8a8e 0x115603781ce86ff 0x1f422a0c2bb05e9) (w 0x19f62ce83570766 0x932376c73b04d1 0x1f4c163824d85ca 0x1bce11d823503d6))))) (q (q (q (q (w 0x24123a2c54b04ed 0x10419b453d8a7a 0x1d761a0834b0736 0x16ca3b9c5430961) (w 0x150c25b45b38a96 0x5ea3c5c4f1096f 0x84c0c7402d805a 0x1bd2109c4a50952)) (q (w 0xec44224793891a 0x3c009860e8f77 0x23fa3e8c6490012 0x1cec133480185c6) (w 0xa8c0f548198196 0x20ae2c0857d040e 0x9d2422c40308e1 0x1b3412b486f81b2))) (q (q (w 0x15141ec88f48d9b 0x1d8621887609177 0xb0c12a81f70aed 0x23d61c383268587) (w 0x185247fc0cb04d1 0x8bc027831f11c2 0x238641781b50952 0xff2482c0bd0bc1)) (q (w 0x175401b43fd81c2 0x24ce076827a8bab 0x241249ac0b50c61 0x9ec0cc89438156) (w 0x11524a3c2810496 0x3a42f0417182e2 0xa04138817182e2 0x11c482494d813a)))) (q (q (q (w 0x251c04e894d04ee 0x5c2023c2810496 0x11c140809d04e6 0x89402781d282e3) (w 0x193c09582f901f6 0x101c3488149058e 0x2d4318854d0d02 0x98415688ed0d2e)) (q (w 0x986140824b008e 0x65413a82190395 0x9860b8828104c2 0x654139c2e704e9) (w 0x66404f85e0928f 0x7ac17082750556 0xa412f816b128e 0x11c292817104c2))) (q (q (w 0xa0412586910292 0x38c0748904808f 0x13b4111861482e3 0x97e0d0881e8447) (w 0x986125854b1059 0x3d20b8c1710435 0x894111421b880e 0x3dc41784a700b2)) (q (w 0x12f40a8814d0182 0x11c33682610d1a 0x5c42a68681080e 0x5c613988ed0d2e) (w 0x12a4027831f0099 0x5c60b889348447 0x5c60b8819f1285 0x304044822301f5)))))) (q (q (q (q (q (w 0x101c0a8814d0436 0x193c2f0812b033e 0x18c405e80bb0156 0x1a5c25e81710506) (w 0x226023866d11da 0x143c34484d30929 0x185427983c904be 0x52c4178225045e)) (q (w 0x97a0b8c54b02a2 0x5c425f868909e6 0x1a5c044868d0a96 0x226023866d11da) (w 0x12fc344832f1071 0x1a5c0d08171033f 0x1a04023866d11da 0x686229880682e3))) (q (q (w 0x5440a5814d11c1 0x19b44768697097a 0x2240b8868d008e 0x1a24246889e8113) (w 0x5c625e868d097e 0x17840f5856b0025 0x12640bc817709be 0x1a440a483150f56)) (q (w 0xcac25981a30112 0x12fc344848d0962 0x1a5c25e868d0a96 0x226023866d11da) (w 0xfb40a4c4450fe5 0xc7c0448539079a 0x12342a584f10962 0x5c434084bd0d1a)))) (q (q (q (w 0x11c33684bf0d12 0x22612588ed0d2e 0x23b434b84071269 0x205c01185e082e3) (w 0x1a040cf832f0346 0x12f434683c502e2 0x11c33688ed0d2e 0x18c407085b682e3)) (q (w 0x1a1420184090d02 0x1a5c25e868d02e2 0x224023866d11da 0xc5424b86888113) (w 0x5440a5834b061a 0x16430a804f0792 0x5340da80b50c62 0x11c33680890296))) (q (q (w 0x53c0a688fe808f 0x5c629987aa8113 0x5de27885430fd1 0x13b40bcc4450b19) (w 0x88e29783fa833f 0x24d2130c4171089 0x22602386750112 0x13b429788d90959)) (q (w 0x2242db868084e7 0x53c0a682690182 0x162a155c0470cea 0x5440a6858d04e6) (w 0x14cc3e142738a8a 0x12e4200866d0d12 0x12b4253831f097a 0x5440a684ed09fe))))) (q (q (q (q (w 0x16420a8c8ef0d2e 0x151413981510446 0xb64044868108ce 0x53413480c11242) (w 0x11e0238675029e 0x11e02382ab0d19 0x24f2044c12901f5 0x93c13b414d89ea)) (q (w 0x88e156879082a3 0x19c40a5814f04b1 0xdbc2124047808e 0x53e2a5825e8297) (w 0xbe212fc3a50e9d 0x105c4cd42738272 0x3fe07f863a8557 0x5da200c3d312dd))) (q (q (w 0x167442c41778b2a 0x12b625c8842884b 0xd22b5c4b905d1 0x150c42d40358972) (w 0x185625c88948bc3 0x1e72318c3630cf9 0x151c45f463b800a 0x19b625d88648c9f)) (q (w 0x145a31dc0670c75 0x12fc38c451786de 0x1d43154671897a 0x12e431346758d62) (w 0x19c37c46278c4a 0x5843b8467d8d62 0x1a162cb87488d03 0x1452344c59d1275)))) (q (q (q (w 0x9a228ac4e50476 0xf1c244468d830e 0xf4406283f08913 0x1a5e2a3888a8d23) (w 0x22a23c8c0cb01ed 0x151c29c479d8e3a 0xb3c2c247c38ac2 0x3141f747f389ca)) (q (w 0x18c0cc81ce903f 0x20be05e88de905b 0x336066824904d1 0x101c124c0cb0dd9) (w 0x20e6069863c8ddb 0x136a421c40307dd 0x147424b849303ee 0x10ee21d858283ef))) (q (q (w 0x10e61df84390909 0xfe224bc13511e1 0x205226dc03d0082 0xc9a40ac549065e) (w 0xed400443278bba 0x165c34b43c18782 0x11d41b7847090b7 0x57e023815e86df)) (q (w 0x16c2166c0470599 0x11c2d545b1808e 0xe02380028b57 0x17222e3c0470b8d) (w 0x11c2e145c9808e 0x16be02385ae8b87 0x76a2dfc0470b7d 0x11c3bb41db808e))))))))) (q (q (q (q (q (q (q (q (w 0x219602388b68eef 0x632063c047018d 0x11c366418d808e 0x1b3611288a4808f) (w 0xeaa445c0a90bcd 0x17143bb85eb045a 0xc2dd81908b8b 0x1b4c25c86d48bd7)) (q (w 0x8140fd850e913f 0xb3616685b483f7 0x4c004800f0c79 0x16c41aa45b58e26) (w 0x22a609988d4914b 0xf6c2a680e707f5 0x22de298857c87b7 0x22123f1c1550fc5))) (q (q (w 0xa043f040e181c2 0x112422385e2917f 0x1f7c0ca87c691ab 0xb8c2c847c784ea) (w 0x154e2a5855291b3 0x99e12180cb04cd 0x237e26784cb1301 0x238626784cd1245)) (q (w 0x217429c80a30ba5 0x1922051c4cf09a2 0x61c132485d815e 0x5843ce42658486) (w 0x23c604e810091db 0x174a47fc187036d 0x61c3764905814e 0x101c44e87548ddb)))) (q (q (q (w 0xd9c1b1835d099a 0x150c2c4435d899e 0xc9e2d8832686c7 0xd9e39889610ccd) (w 0x248613485210b51 0x66c18f87ef0db1 0x1c1c25984b10306 0x1fbe26684cf113a)) (q (w 0xb624d802d0931 0x227626784cb03c6 0x23c2491c0a7060d 0x19ec18b8307028a) (w 0x19ee34a84030e26 0x19ec49ac32f0e0d 0xd7432481c30382 0x133425888e10966))) (q (q (w 0xc5c491467b899e 0x8fc03983c90696 0x78c47084b10cf6 0x133c0f38695099a) (w 0x1cb42a1835d0c92 0xf3429c435d8f52 0x120233dc4cf09a2 0x16742854695886a)) (q (w 0x248e26684cb0796 0x52626684d10291 0x19ee362824b0cf5 0x24ee26784cd0ee5) (w 0xae015809f060d 0x12fc0d981610cf5 0x5241f688df0e3a 0x60c18f87a90e5a))))) (q (q (q (q (w 0x133426785430966 0x12cc47081a5126a 0x133c266893b0a86 0x79c357835d044a) (w 0x132c268857c8cf7 0x1b1442e8666926b 0xbdc3d881330272 0x32c43485a88f63)) (q (w 0x1cc421d866690bb 0xbcc15682bb0572 0xf4c4ad443b89a2 0x1924059890490d3) (w 0xd7419984af0fde 0x133441b867b1276 0x8f4314435d899e 0x19ee143886e895f))) (q (q (w 0x3d2257c135095d 0x2d4324886f8196 0x2d432442f185e2 0xbe449dc4af120b) (w 0x1514383822505e2 0xbda49ec5470db2 0x89449e893b9276 0xae415d8366927b)) (q (w 0xd9e26584d1055a 0x1b6449e86c50f42 0x119c2c8493d8a8e 0xb642ce85889287) (w 0x132c21d84cd09a2 0xd9c179443b844a 0x19ec3244947844a 0xbe43d081390db2)))) (q (q (q (w 0x1c4c4a382d906ce 0x10ee49e82250876 0xbe409980af0ccd 0x9cc3244947844a) (w 0x89422d8713128e 0x24f426684d10b22 0xbca4a3c43b0d8a 0x251e112894705b2)) (q (w 0x253625683eb04d5 0x71440d83e1068d 0x92c3f080a30a72 0x28e26784d10502) (w 0xbc432484af05ed 0x28c36c8225016a 0x1b143838947055a 0x250a051c93d0876))) (q (q (w 0xbc626684d105b2 0xf860fa81f90929 0x1b1411282f11275 0x28e051843b127a) (w 0x1922178c54505e1 0xbda21dc40700ee 0x199a257c22505e2 0x1c1c257812b0176)) (q (w 0x12be0518905080e 0x1b6240dc0290301 0x73c14389058f42 0x19241b388df1036) (w 0x78c38384070876 0x28e25786c50146 0x1c7221dc2f105e5 0x10ea40dc4b911be)))))) (q (q (q (q (q (w 0x12bc362822506ce 0x23bc39640a38146 0xbda051c0a30877 0xf2428544af826a) (w 0x24f605d86c49277 0x9fa4a1c1610e39 0x250a4a3c2d90182 0x9d414186c5113a)) (q (w 0xbc43d8489d8d5e 0xb3402d47b1844a 0x9ac09c80cf00b7 0x33c40e42cd85ee) (w 0x7d417c40cf8646 0x16ac02d85c30272 0xb3416d82dd019e 0x1ec43838403019a))) (q (q (w 0x23411286f10982 0x16e00c835d0e4a 0x24f2067c0d91139 0x22a417c86670576) (w 0x33c32484090272 0x151c1758591088a 0x6cc0db805b0db2 0x1654398822509a2)) (q (w 0x133426583c90a16 0xd7439286af097a 0x28c11f89230e26 0x1c7202dc1e703c6) (w 0x17a446f838b0916 0x11d4238836f0832 0x1bc426084090272 0x1b120d9c35d0e4a)))) (q (q (q (w 0x9fc14182410f36 0x192406c80cf04ea 0xbac2c884450366 0x16c0c386d90a8e) (w 0xf2428585950e62 0x132c26684d1097a 0x234357835d0e4a 0x28c11f89230e26)) (q (w 0x24ea02dc1e703c6 0x8fc02d872d0b32 0x79c26681e30146 0x4e417b405b8996) (w 0xb6422d858c811b 0x199a067c4cd0147 0x8fa0d9c1330162 0x69c02581e311c6))) (q (q (w 0x78e02d835d03ce 0x70e01f81c3034d 0x133c26581bb0935 0xc7c42341bb80b6) (w 0x79c0e18183095a 0x1c741ae872500b6 0x181a0e1c1e30376 0xf8410a84ef0b92)) (q (w 0x4ec17c82f7053e 0x122c11284c10c52 0x1c4c25682e9071e 0x6ec38e881b0386) (w 0x60c1ae872503c6 0x10ec0f1823d00b6 0x6ee0b0825480b7 0x174a0e1c15b04b5))))) (q (q (q (q (w 0x95204dc09b0106 0x30442141e3848a 0xa0e2d785f8847f 0x164436282d90a81) (w 0x133426885450176 0xfac0658212859b 0x1c1c07a848b006a 0x225c2ef85bb059a)) (q (w 0x206c46f871d0916 0x107c21084450cce 0x130423b84750832 0x1cb420481390de2) (w 0x150c3f7421391de 0x1c4c20482130e4a 0x6ac28783a5078a 0x1cb402d84cb099a))) (q (q (w 0x61416f421391de 0x6dc17b88ff0562 0x12f4117805905f2 0x25c04d85b0830b) (w 0x1bc4027805700a6 0x4fc03d80fb00b6 0x17440c286290792 0x1c1c22485df06aa)) (q (w 0x10842228667059a 0x11dc23a8419083e 0x4e402d86f10982 0x1ee477872d0812) (w 0x133403d83a50a1d 0x11d203dc05b0996 0x143c0d283a50292 0x1c942a188e10966)))) (q (q (q (w 0x133409c840900f6 0x16c26784cb03ce 0x84c35788ef0e5a 0x62419184ac80f7) (w 0x1c4c1e2850e8137 0x16c26584cd00f6 0x1654398407b8c92 0x132c266807b0a1a)) (q (w 0x60c13b407b80b6 0x31406485b0830b 0x69616c858c8313 0x9f20dbc4331269) (w 0x4e42a041e78502 0x9f621085a68427 0x24820a4c5470291 0xb3606580330062))) (q (q (w 0xbd216fc2d905e9 0x1ea1aec629025e 0x2c403d443b816a 0xcee19d84a08983) (w 0xd720dbc597036d 0x167428883cb019e 0x1cc415d84c10cce 0x16c26584cd036e)) (q (w 0x33e21d86c50e26 0xf243a7813b0c51 0x33c477872d074a 0x16c26584cd0a1e) (w 0x6de060879e80b7 0x1b1202dc14900b5 0x107c1d441498876 0x52402d890486bb))))))) (q (q (q (q (q (q (w 0x5e616c817880b7 0x16e0a4836700b5 0xea61088215094d 0x1ec17881b305e9) (w 0x16e02d8707019e 0x16e02d83670291 0x3da03dc045023d 0x216a067c0530192)) (q (w 0x8740d3414988b6 0xbac0d9c1250086 0x195a10ec141067e 0xe3c27742f1867e) (w 0x116c10e4367895a 0xe3e47a83ec843b 0x16321e5c45b0d11 0x13c422d82eb0b3a))) (q (q (w 0x130617581768877 0x132e36e824b067d 0x1ad2266c55d0ae1 0x52435e44cf8eb2) (w 0x96a268c6b50d92 0x96a2a0c1610572 0xd022b8c2b702ca 0xac42664599878a)) (q (w 0x17460d184b48b4f 0x174e26484c70a45 0x17e60ae82b704b5 0x1dca314c0830099) (w 0x1c32324c4f1091a 0x9fa333c6d30292 0x137425046898a8e 0x78e15981e28d5f)))) (q (q (q (w 0xda2362c57b093d 0x157c36446d988c2 0x91443246f18d7e 0x1c4e2ca86968e0f) (w 0x80a021c043034d 0x55413b4025804a 0xb0412d420382ae 0x13c41b1415d82ba)) (q (w 0xd8e0c384aa8583 0x1b5a38ec5a30d79 0x193e02d86930c9e 0x1a12392c5a30da1) (w 0x6d2396c54309fa 0x3342d8801d0036 0x336274817a8037 0x187a0f5c05b03d5))) (q (q (w 0x16c15444e980b6 0xb2e02d82ca8553 0x1d42163c05b058d 0x16c3c3461f80b6) (w 0xb8e02d82e28e63 0x213a3a8c05b0f71 0x16c3ef478780b6 0x2602d80088f63)) (q (w 0x4a007c05b001d 0x16c3c0401380b6 0x1ee602d88d08f03 0x239a3efc05b11f1) (w 0x16c46247ef80b6 0x207602d882a9037 0x1bca400c05b1001 0x16c1e046f380b6))))) (q (q (q (q (w 0x20ae02d88d88783 0x1f1a3f1c05b0fc5 0x21e4397405b80b6 0x210e004865a8f8f) (w 0x195a427c0e904e9 0xb742e3485b8f82 0x24009860a913b 0xb4616888c2918b)) (q (w 0x24009800f0c19 0x13b40d2894c91a3 0x210a0d2c66d030e 0x126a46cc013001e) (w 0x128246fc16f09c2 0x16a470c16f09c2 0x238e06c805b85d6 0x239e00480130bcd))) (q (q (w 0x1d4447ac2ed125d 0x23fe17681ea91f3 0x952482c2bb0aed 0xadc2e349238a36) (w 0xafc329492f855e 0x24ee4918572926b 0x88249ec1350c25 0x51432f422185da)) (q (w 0x50c3094943827a 0x23e44614953827a 0xb8c47948f98b2a 0x14602880f891e7) (w 0x29605280ad0c79 0x2556119823903d5 0x5cc45f4957839a 0x258e276874692bb)))) (q (q (q (w 0x1d444aa84f70a21 0x15f42bf837b0592 0x52164c56109c6 0x15f60048013001e) (w 0xb2447c846108d2 0x16d2164c6510b2a 0x144a4b2c46108d2 0x9442a94969878a)) (q (w 0x13c411c850c92df 0x239e00788e692e3 0x196a462c00f1189 0x6644274975813a) (w 0x38c074863c909f 0x22fc0b582e29303 0x129c39149858ea2 0x131c26281830336))) (q (q (w 0x34406b86f8930f 0x13ce27984b29317 0x9360f587d30499 0x14424c8c4590dd1) (w 0x1d442bd823309f2 0x15ee23086e889f3 0x21da4c9c4610b19 0x344305405f80be)) (q (w 0x17e11b805e81a3 0x1e1a024c04900f5 0x150c342407b909a 0xc4c250423789f6) (w 0x11a42bd468589be 0x213617289548af7 0x10de214843711b1 0xd1c1a58393066d)))))) (q (q (q (q (q (w 0x265e0c4835490ef 0xc660ba83190941 0x3424ccc5270939 0x85c0d440d181ae) (w 0xa0e14184d881af 0x1ba226cc2e50b59 0x116c4bf45ad8766 0x2676148855692ff)) (q (w 0x22924cfc1650eed 0x25a452c3230642 0xb6c44e49a1810e 0x13f417687e8913b) (w 0x15407d49a38a86 0x269e00c825a934b 0x3424d4c4450d2d 0x11a446240ad815a))) (q (q (w 0xb2c2c049ab88c2 0x26be0a9897c935b 0x15842c4839f10c1 0x1f6e09b87da873f) (w 0x96a4d8c137110d 0x5740af49b3855a 0x96c111867e82bb 0x1264066849c8447)) (q (w 0x1a9c25f870c819b 0x12fc4be868a8cff 0x26d60a981590cde 0x1a723c7c0770f1d) (w 0x2224dbc6bf097e 0x13944b849b980b2 0x7ac3f184f292e3 0x13940f547e38a86)))) (q (q (q (w 0x159446385851377 0x7aa463c5810a5a 0x7f428649bd85ca 0x8d4408450d89ca) (w 0x26fe1d788d89023 0xb4c4e0c4f71001 0x12ec44a49c38596 0x27162bd8696912b)) (q (w 0x23fa4e3c12b0cbd 0xb8c27448ff85ca 0x16409a80fa9393 0x25964b286969397) (w 0x3e24e6c46111cd 0x209c39c405380a6 0x209e41484370906 0x2342414c9a30595))) (q (q (w 0x20a42c049cf88c2 0x274612287769053 0x53a16ac2a305a9 0x9c040414f89fa) (w 0x34606c80d08103 0xa2a27ec2871059 0x12ec465428b8b2e 0xf2e0a383ca8977)) (q (w 0x1e42416c159135d 0x151c4154791880e 0xc9e17f83269057 0x932465c28711c5) (w 0x16544e1424d858e 0x238e0a48964858f 0x17a452c2ff1149 0x364056405f827e))))) (q (q (q (q (w 0x16862d087d6815b 0x1cb6430872d1039 0x1ee23ebc4610fa1 0x15944dd496585ca) (w 0x159616585810b0a 0x26be09e80d10201 0x9924bec17312f9 0x1d74285426585b2)) (q (w 0x1494298827e9377 0x264622789908a4b 0x8840f582cb1179 0x1632110c59509b2) (w 0x213627a814d109a 0xd222b2c8f50ac9 0x116c47c48bd80ca 0x268c4b281769387))) (q (q (w 0x1eea4e9c5950ac2 0x3d24eac46909f6 0x4e431749d78256 0x264424249d98266) (w 0x4c42144858282 0x1aaa421c44d0f02 0x276e33886a90972 0xb8c272850d0afd)) (q (w 0x15842ca817709e2 0x5a61d681688a1b 0xeb634f84bf0da5 0x15fe293853504f1) (w 0x123448682010059 0x5dc4b882e2805b 0x1f343f142018b2a 0x1dcc230890d92aa)))) (q (q (q (w 0x5dc278894505ca 0x17824b8c5610b2a 0x1b02100c20102b2 0x1c3a4eec6bf0972) (w 0xb1c33147698ed2 0x278633b89d293bf 0x278e32184b90c89 0x7aa4f2c4b90cc1)) (q (w 0x1a3a435c75110d6 0x20da4f3c68b0972 0x20de0aa815909e2 0x3c00980090615) (w 0x27ae296858093d3 0x27b629a824f0fc5 0x27be0cd82e30e8a 0x152c28687530d31))) (q (q (w 0x88e0b082228a1b 0x143436d82930a79 0x143612382588527 0x15c412d8167008d) (w 0x1d4e071865a8a7b 0x20a20c9c0310325 0x3322c9c5610b26 0x123418a87ab0052)) (q (w 0x10ac21e88e69053 0x18a6030862893e3 0x27223f8c0290fe1 0xe9427887cf106e) (w 0x27ce201841708ee 0x6c617c81b104b5 0x231c49f84e306d1 0x158c2c289eb0a96)))))))) (q (q (q (q (q (q (q (w 0x6c415688c78b02 0x3ec07a80c113e6 0x14544e449f38806 0x3d430d80c10792) (w 0x27cc20186731362 0x195c220874c8a2b 0x3ec0d882ad0572 0x145620185150d6a)) (q (w 0x1cf23a6c9a91089 0x105c3dbc5610f6e 0x3d406089c90e9a 0xa6c28a866f0d3e) (w 0x145614984030a9e 0x14523a6c4410ca1 0x13944b045158272 0x13a413c82d30a62))) (q (q (w 0x9e62a7829b0a96 0x160a274c2af10c9 0xb2e4e482cb09ca 0x160e0ab815504f5) (w 0x1fea28ac5950a29 0x1fee17a825705b2 0x8441d687c50da5 0x24bc43282f71052)) (q (w 0x1b5c34f81b1055e 0x18a21d6c0030d6a 0x1eda314c1a30666 0x2514171844504c2) (w 0x1654319856102ee 0x2e4314860e84c3 0x4ec31786110152 0x183a497c2610266)))) (q (q (q (w 0x38c31789618172 0x24bc130813301d2 0x98614985150c72 0x110432f82b90361) (w 0x139415445158866 0x1614297853104f6 0xab42a589eb0b02 0x30414d85150362)) (q (w 0x6c6203854f01f6 0x1df2154c4e51235 0xab410382f5116e 0x1a9c4e484330552) (w 0xa6c06085830362 0x9842ca854f0a96 0x1c7441341b18526 0x3ec02c861b028e))) (q (q (w 0x9840d8869d0d7a 0xeb20d8c293080e 0x6c4000869f00ae 0x3ec07a802f018a) (w 0x1eda0d8c293080e 0x160c32f89c90882 0xa6c09581490a96 0x14b441a42078a9e)) (q (w 0xb2c11d863d0122 0x77408880b90232 0x9e4054807d05a6 0x188c32f89c90882) (w 0x152c2a7829b0b06 0x4d403ec12b0b46 0x6c41308207024e 0x2602048c2930182))))) (q (q (q (q (w 0x5240eec65f0172 0x6c413082070256 0x49c03e41498526 0x1fc476407d80b2) (w 0x45c39d811104b2 0xf1c2408445089e 0x2e430b411182d2 0x16421988290222)) (q (w 0xfc41c683268223 0x45e29082470e76 0x442103c8290cc1 0xab410380e901c6) (w 0x45c12c825702c2 0x524095807d03ba 0x33c0d8812704c2 0x128c04880f700ae))) (q (q (w 0x21ca03ec293080e 0x111439c83ef079a 0x186c21983c70902 0x3dc02c807d0d7a) (w 0xa4c20382610122 0x179a03ec1b1024e 0x24605480b90c52 0x194c04880b91221)) (q (w 0x1f409a812b0c32 0x10cc244407d8362 0x1b4409a861d0e4a 0x9840d8812700fa) (w 0x246043812480fb 0x96c0b088290c85 0x3de21988c6819f 0x1f431a80cf0c6d)))) (q (q (q (w 0xab42d180f6819f 0x9843208639019e 0x76c2e7407d80fa 0x10ac21e86e8819f) (w 0x44610c81ea81ef 0x15f2079c3e901e5 0x110408bc42b087a 0x275c4a382f48293)) (q (w 0x118446c41b18256 0xae43fb81b083b7 0x776100807c8363 0x81e29681591039) (w 0x1bd2123c4330edd 0x91a12cc30b060e 0x10f44d542478b46 0x21cc297890084c3))) (q (q (w 0x116c396427989c6 0xa4e2b085430b2e 0x23ac4a28261040d 0x150c2ca897102ee) (w 0x1f40ee86770ac2 0x776122825680fb 0x24b435e84330525 0x81e33984070196)) (q (w 0x16e41e885d30b7d 0x7d414f81910bd6 0x1e841088019059a 0x1dc413382690f22) (w 0x32c13180010486 0x2a432d4191880e 0x1dc40d7819083eb 0x1e4410380cb0486)))))) (q (q (q (q (q (w 0x1be20d7c07d0946 0x1a6414942078152 0x164a130c4330b42 0x197c38a86870882) (w 0x99e06589d7125a 0x89417781c30395 0x96c0f782f884d3 0x9841334293856e)) (q (w 0x1c52133c07d035e 0x99c20281af04c2 0x110446141af8fda 0x1e8415682b90c5e) (w 0x6bc31b807d04c3 0x6be03a89a080fb 0x2462133c4411359 0x4c18242a98a5e))) (q (q (w 0xc7418d8369001e 0xb3609c82f48597 0x99a029c0c900a5 0x2362133c5611346) (w 0x118423482d3887a 0x5dc4a288eb103a 0x150c2b086730b2a 0xb4e21582d28637)) (q (w 0x25ba18ec3cf07dd 0x18f2069c28701a6 0x52193c0a70166 0x20c049438d92da) (w 0xde41cb800e8127 0x1e8415c865e86f3 0xae44a143978162 0xfa615c81ba875b)))) (q (q (q (w 0x10ac1f7c3d507c9 0x1456065892a8913 0x1e82290c2430d19 0x13740164583855a) (w 0x3d4064815c805b 0x13bc00d860682bb 0x164e06585208037 0x257a2d0c0cb0fb5)) (q (w 0x181427742e585ca 0xda41ea85388b73 0x14422e7c15702b2 0x195a2e9c4e503fa) (w 0xe542e945eb8572 0x1584176881c8ba7 0x1a3621587d08c53 0x88a37ac013017d))) (q (q (w 0x2437a47258866 0x26d4392868a8deb 0x1cee47488e28e5b 0x151c40085d30e91) (w 0x11343a545d389ea 0x25123c8c4330efb 0xc244ad47db889a 0x3c0048013060a)) (q (w 0x1fde21984248fdb 0x1e4627187910fda 0x19ba3f6c4330e79 0x1cb63f687910e5a) (w 0x1904203812b10dd 0x2ec32f8791816a 0x13dc40086d10e2a 0x1a1c3a886870c02))))) (q (q (q (q (w 0xb6422288188fdb 0x101c29587e90e92 0x1b4405a86410532 0x10ac2da84f51002) (w 0x23a430087ed1186 0x23d214cc7150d0e 0x49c07a452b88d2 0x91a3f4c4330ede)) (q (w 0x1df43e84247828a 0x91c3bec8e90fee 0x270443547ed8866 0x206621989c28fef) (w 0x2ec40c89d70ca1 0x1fda40cc4070196 0x1fcc2a3828b0b9e 0xa2e47485610866))) (q (q (w 0x10cc14586771385 0x24dc2c047f79032 0x90c414c561104f 0x1cec36886bd106b) (w 0x231e065821a916f 0x13dc09588010da2 0x22dc05d886b0cbe 0x1c5432086870f6e)) (q (w 0x1cec43786d0916f 0x16d2471c12b080e 0x1bd2475c42b087a 0x23a43b3844d021e) (w 0x13dc4b4410f8866 0x10cc3f9886b0466 0x1d9e21988588deb 0x11fa3f9c09d017d)))) (q (q (q (w 0xda418443b98772 0x8de22b823690b3 0x26f214cc2990d79 0x67a435c95f0a56) (w 0x26cc3b1419f85b2 0x23b60b0861509a6 0x11a4488c4610f39 0x160422086629237)) (q (w 0x1aac0dd82ad0572 0x45c1f488e68377 0x99c23484610c52 0x6ec4a28177106e) (w 0x25120ddc8e90ac2 0x90c0dd87191236 0x17aa0ddc8e90ac2 0x160427284411002))) (q (q (w 0x99e2b082ad0ec6 0xfa62c688f512c9 0x2342272c469139d 0x23d421587b905ca) (w 0x1a3c36084e511f2 0x23e2172c8e90ac2 0x26ac1f445eb88c2 0xfa630085611002)) (q (w 0x194c4af82b906a5 0x1a04414844113e2 0x257c4e643538486 0x1a7c47482eb0d2e) (w 0x11a434b86568d57 0x88c38cc441022e 0xd4c35584bf0a82 0x257c295896486a7))))))) (q (q (q (q (q (q (w 0x27c42f5452b8ac2 0x1a74474852b11ce 0x13b44c945eb8cde 0x1b044af866d11b2) (w 0x19cc474831b0c52 0x233400d84928f73 0x122c04d81870cda 0xb6416e817705ca)) (q (w 0x18ba00dc4bf1312 0xbd41668133016a 0x230c26982ad0036 0x6e3dc80bb0e7a) (w 0x17aa04dc0cb1259 0x61c4a6401b8036 0x257c360847105b2 0x195446c831b0266))) (q (q (w 0x25140d282e48637 0x45a0d2c561088a 0x4cc3dcc6510a56 0x110420b81a5108a) (w 0x1104215843d0636 0x6e2f5801b082e 0x1ad42e981db0d2d 0x1b642c641a58ce6)) (q (w 0x6b417484ed07d2 0x5dc4af82e5112a 0x12fc17a82f905b2 0x694156873d09a6) (w 0x6b647485610b02 0x4e4099885b0c5d 0x16040d280bb035a 0x23120d2c8e90ac2)))) (q (q (q (w 0x1a5c33b86b50a56 0x1c640998845088a 0x23a40d284170856 0x6e1a9801b0d56) (w 0x122c30a8897133d 0x12243db8080834b 0x50c3ce80990856 0x574321807312be)) (q (w 0x89c11786250792 0xbd417c82d9044a 0x1b9c38d810d0572 0x206474801b0d52) (w 0xab416387a10da5 0x20433084410b02 0x2062b0801b0d16 0x190c0aec0b10cc1))) (q (q (w 0x23e20d6c1390266 0x76e345852b1222 0x76c215852b0f39 0x23a404086bf0637) (w 0x6e00d81ad0d16 0x23b40dd873b0da1 0x1c34353854f0532 0x2d435e401b8036)) (q (w 0x1c3435382230103 0x197c2a08080835b 0x190435381ad0882 0x100c386867f080e) (w 0x97c288401b8036 0x257a0d6c2f9044a 0x27c4329813305be 0x1b3423b41bb8882))))) (q (q (q (q (w 0xab4201822385f2 0x1c64132895e8533 0xb7e22081170cc6 0x6ec16f81330531) (w 0x94c26e82ad005a 0x13743b1855f082e 0x89416c88808377 0x236427a82f905ea)) (q (w 0x6b214cc2ad09ba 0x1d4427b82f502f2 0x5e615684dd06d2 0xbe411287d90a21) (w 0x137414c817909ea 0xab421e842b082e 0x5e6201855f0376 0x110409987b90ca9))) (q (q (w 0x6b40bc8762835b 0x6c0dd855f09ba 0x6b6343852a82f3 0xb44af82650e1d) (w 0x174c36881ad0d7a 0x13742af876311d6 0x5e435386870036 0xb611a81ea8037)) (q (w 0x5e631781310c21 0x6b617f830107d9 0xb2c009830b0d89 0x10f4215800f0012) (w 0x99604381228377 0x19ca14cc0730695 0x165400d42df91ae 0xb42180c46b0037)))) (q (q (q (w 0x62407a42d18882 0xfa6276850e86a7 0xd4a2f5c67907c9 0x19fe1aa8353911a) (w 0x211212ac70704a9 0x13220dc4470836 0x112433f404d8346 0x1aae00783088d53)) (q (w 0x1dc08080b301a1 0x18a40bb46c5824e 0x20d2314c6510cc6 0x1b362018471082e) (w 0x147405a84930d7d 0xd24186831f07da 0x1cf426980770696 0xe9418086cd0db3))) (q (q (w 0x100c238841708ea 0x21c40146cd8b2a 0x110408b88c1075e 0x49c180856d106a) (w 0x1c1e36681330276 0x1c1c39dc1330ed9 0x882366c6cd0b2a 0x232c4d58657015a)) (q (w 0x19dc068833e815b 0x2b40ab800702aa 0x34638c87b7015b 0x69636986d70349) (w 0x18540ad807703a5 0x3c407f81a5050e 0x8860bb86d4834b 0x1752383c1770e45)))))) (q (q (q (q (q (w 0x185424981d902ce 0x122c44b887f034a 0x69611280f101fe 0x1b4c46585950f6d) (w 0x1edc02d41d98d16 0x19ec06c81550b2a 0x7640d28221050e 0x203417a820d05b2)) (q (w 0xc042b6841b0572 0x105c1b784750d9a 0xda02dc40308e2 0x170444888b902ce) (w 0x17d42eb848b112e 0xd2201bc14b0be6 0xf3c1f6831f00ee 0x3fc180856d006e))) (q (q (w 0xe941b7847101e2 0x2b201bc40308ea 0x23a43db8629027a 0xdc23884170b2a) (w 0x11c420b805b03b2 0xde36684030602 0x4cc2ca88e901a1 0x1b341808037024e)) (q (w 0x105c2ca86d8806f 0x1cec23a8471074a 0xde2018301006e 0x253a02dc0b10cad) (w 0x11d41d280ad862a 0xdc068c4030602 0xec42be414b8266 0xc5405683bd0912)))) (q (q (q (w 0x4ec0b3c0b10c26 0xdc180814b01a2 0x105c1568222806f 0x15842af85951066) (w 0x165441340d189ba 0x21320a5c2430ac2 0x1e8415c81170e9a 0xc042ca814b0882)) (q (w 0x1bc208bc037088a 0xd2405a831f0e8e 0xb642c684ed0a02 0x230c39e82ad05ea) (w 0x21c20a5c5950ada 0x52c20b8477074a 0x16544a282e500ee 0xdc22283010ac2))) (q (q (w 0x45c39d81170806 0x4243db81ea822f 0x231421583d5082a 0x1a5c47a8677109a) (w 0x4262b0859511d2 0xa1c2a380d90ff5 0x111408b81088297 0x98401bc301006e)) (q (w 0x6962ca884c822f 0x45a0ecc5950ac9 0x1f5a08bc4030136 0x165447488f90a56) (w 0x100c23884170c66 0x88608b80370c6e 0x23a447c852b0d19 0x88422286330b2a))))) (q (q (q (q (w 0x88608b80370c6e 0x32c111c4031259 0x157a110c22104c3 0xb4431743b18882) (w 0x88409c81330c6e 0x218208bc037022e 0x174c16a87d108c2 0x23a446187b7058e)) (q (w 0x18e42a386330b2a 0xdc1298221822e 0xb462018471082e 0x1f0c1e6823f10ad) (w 0x18cc180848f0ffa 0xdc31c85470ac2 0x23cc3a8423f822e 0x151c1258281059e))) (q (q (w 0x66c1718744859f 0x257445f823f02d6 0x2f41408633059e 0xdc31c824b0602) (w 0xdc1688637022e 0x18e42228712847f 0x8fe01b823f022e 0x4cc31784410441)) (q (w 0x18bc05d8037047e 0x88601b823f0266 0x165447489ab0211 0x1aaa11fc1170602) (w 0xa9423085390012 0xe7c27b85cf03d6 0x1ff416c88610b12 0x1edc156848f059a)))) (q (q (q (w 0x165447488c30abe 0x1584110803700fa 0x11c420b823f0a8e 0x63c2b540378806) (w 0x45c0848300847f 0xde01b8109888a 0xbac25285611081 0xbfc00083030a8e)) (q (w 0x225c00e8996854b 0x76c24586150926 0xb242ca84030836 0x34405d873d09a6) (w 0xdc201859511d2 0xdbc07a82210602 0x100c1108471082e 0x1b5c16788c2803b))) (q (q (w 0x11c420b801d0d26 0xdc08b83010806 0xb64101401d8212 0x151c15682cf059a) (w 0x1f743d841098502 0x4243f088d702d6 0xa92084c2810496 0x100c00e81ad088a)) (q (w 0x1b544f08036803b 0x100c084801d022e 0x4e401b82210602 0x160c44f401d8442) (w 0x211420b855f1186 0x10ac41340378946 0x279c0d2879d0213 0x23a425c84a30ac2)))))))))) (q (q (q (w 0x34444f82430b2a 0xc042018037088a 0x2b201bc4a3003a 0x2774378842b137e) (w 0x128c180856d006e 0x1654474801d0972 0x45c06889e2822f 0x45e251801d0806)) (q (w 0x1394426810911a1 0x1b54360868f0486 0x165447485610602 0x89412f85128213) (w 0x251416c844505ee 0x165408484f102ee 0xe7a084c1170ac2 0x126446c82d50a4e))) (q (q (w 0xc54220842b11c2 0x27743a186f11066 0x15842ca88e9006e 0x3c403e83010ada) (w 0xde00e84b90212 0xdc36a81910d81 0x6ac08480f100fa 0x1a2c18d40378602)) (q (w 0x1d22084c59511d2 0x149c27c84f5072a 0x20b42af88330376 0x16542b0817312fa) (w 0x7425c83010212 0x109806e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1139533862302326871),(14,1139477233158332503),(17,13960265861),(18,98967322140813),(21,896324638614970502),(22,837766849014022289),(26,544992186538844167),(27,76471273516182585467396128),(33,1035923583082487951),(35,262463237818372264577114095620),(36,999908529421893767),(38,69822771817639228533178503),(40,3246771085906328821767),(41,3247018792682598375431),(45,100065826226204),(46,101165338599559),(47,779215654804922503),(61,1153056759436640418),(62,1139537711398584407),(64,123155570753588),(68,396332711805067272),(69,113260906021007),(70,53330475089945),(72,8191286718314249896081),(73,7674566190327542120583),(74,7674638251220450508936),(77,436897548205482009),(81,140753462108223),(82,1008892638462525536),(86,125908041408665),(99,14647012062339038109700),(102,76473007717332334281031812),(103,3910993502292410744876),(104,1139536606316396576),(105,1040432130579177619),(107,1035927981732978822),(109,1761433),(112,122060220588185),(121,3505282242202554277896),(123,1139547059999326328),(127,548888),(130,120960977617053),(131,9224371956933029240979),(132,76471273250460311847886880),(135,633901772974244575191632191640),(136,860289795288826018),(137,127008023117960),(164,139103053660188),(165,6752269523431387996192),(166,17181565104),(167,127008962437295),(168,9076653871010986516646),(174,125354594041884),(175,262463237818372264577114382342),(179,9335083918530701393936),(180,123709823770784),(184,15369658532),(187,16980435134),(188,5756068777312087449624),(189,810742502202318980),(190,15369691343),(191,1026919682362613892),(192,1026919682631049348),(194,9076653869361651925031),(196,15089828501747556081668),(197,56628540227631),(198,144296838723706290810476723457673614475268),(199,10846928735012546469894),(200,36573769570976976991485977),(201,10847144912193109417993),(207,140744938217535),(208,135255031472278),(211,1035923583082487942),(212,1035927981531652230),(215,7674777876554405118097),(216,74355690162276592152453145),(217,69521425837986203972141206),(219,5571461699147819311174),(225,11073454133),(236,1139532766280695965),(238,4027015221),(241,68723436593188),(243,9076653868811761819798),(245,102266259734690),(248,68725651120160),(250,810734253583138868),(251,110016824845891427021455428),(253,130855843766437),(256,139103724560553),(259,1116979028244332664),(265,563003283896442905),(269,544983385815326742),(270,69521536486930946463080598),(273,544988887064453142),(283,139103724904655),(287,5963328038212358690241756203909126),(291,16980385945),(292,3468384250457051414553),(294,815247201609728157),(298,122105418761066291059302436),(300,69822218352273219801628804),(304,544988887064698905),(306,8191286718314249928849),(307,77380587579783340064423989),(308,6789163018725834006577),(313,53330340872217),(314,855785096552431766),(316,139103322210509),(318,4612122919274195165209),(321,32947139744644019507281964),(324,16711606441),(325,1153060607928754357),(329,3557138464),(332,114362363879569),(340,16846201052),(341,15369691229),(346,68725651234845),(352,140754267463870),(353,563000534513369133),(355,1139514621855809693),(357,125908712800453),(358,53330475188249),(359,9334903782244068171938),(361,1139532215585505332),(367,103366442377268),(369,105015642783906),(370,1153060608263634996),(372,495453140528439334),(376,6567788573550717616156),(381,80273342496835),(382,137454927200439),(384,1139503072822435927),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(391,178125984538628),(396,129757741392005),(398,423388398658183190),(402,1468220762757849094),(403,123155571064928),(411,1035945575865442438),(413,1062975419496824969),(415,100617260679318),(418,108864805675144),(423,135254628819094),(425,123615912074402260211466265),(426,15053020595190753755202),(428,923326993851793540),(430,4612122915974922108945),(431,932334193106534532),(433,4058752127206894788649),(434,986377388634980484),(435,110621177106760597462433830),(436,119860593524899),(438,140752992207024),(439,436900846807654432),(442,563017029805252677),(444,1076480171736342663),(447,16980435173),(448,1108007568553951415),(453,468430992672694351),(454,5756041750219114078261),(455,807167736690852362737047707654),(459,1008890435613417525),(468,468430992672546863),(470,725163659089125429),(472,16980418717),(476,1153045214564942029),(480,1013429776952729733),(481,7563957791726800871560),(485,15101296785),(493,122060220588179),(494,968375087236669593),(496,468429893160902701),(500,129756332163183),(503,14765744324),(508,122060220711062),(510,9076766473646994022553),(511,123709488226454),(512,136904097587350),(530,15101296847),(535,139102919516317),(539,9335065932723052249140),(540,9445746397714998100125),(541,15503990967),(552,140752589553809),(554,828755251310133381),(578,633900261816956547207403905144),(580,16980336836),(583,15436906723),(587,32988368936977),(598,544992186539229222),(599,34088081891345),(603,130857387475110),(605,463926291520200745),(608,16980435127),(613,9297974255951700525110),(614,68726724984891),(615,6789212564924643328052),(616,810716109090504756),(620,999901932352151702),(621,122060220211335),(628,14905446626656480796713),(629,1135037413527748780),(631,201218077605934),(633,1108012517094187174),(638,824251651548455047),(646,3557064723),(650,3579064714899308650521),(651,563007134804615245),(656,463901001746030614),(658,1130507972356915350),(667,74356870898065282923020438),(669,2072825),(670,32040260759361126771572742),(672,55528894308381),(681,8523224525002509721750),(687,16980418780),(693,544996034964398118),(695,8412530502476195242009),(696,6778429485),(698,8523224525001905701000),(701,136354408792184),(702,981897982155915292),(703,1022421581367271574),(710,140753462083774),(711,127008492937384),(713,3800421122591875735577),(716,15101116612),(717,2040033),(720,29319698144455137270374417),(722,8449626707038980866180),(723,8389492795),(724,3247018815225137127449),(725,1787965337157812228),(726,9150598490336890814584),(727,1751958533056086060),(728,1842008532686258180),(729,9224412492627606724791),(730,1008926177124515936),(731,15503909014),(732,222108798533678),(734,3350823),(735,1769972931565568044),(737,1783483730447679532),(738,2150158271677774314969489413120046),(739,1819512527466643500),(740,1842030525603495980),(743,1126035160598937763),(744,9076838540037124972679),(745,9445872490257153712290),(749,3252551),(751,14942340130748496445506),(752,127008761110697),(753,14610298737421724516418),(754,80273342496875),(755,756685010740740136),(756,32039854998555396720312336),(757,8449599685441216643204),(759,3837386693622704234528),(763,1026900988382969956),(764,3557138473),(765,269902968788186869195566759980),(767,13540387581146570522690),(768,16980025517),(769,1134987379439861884),(772,963850593599782998),(773,819735405523927094),(774,1035908187637710950),(775,684627416702812184),(778,544994935452770340),(779,657604719426961424),(783,1153048513099432098),(787,8486529173794392449040),(792,138553767764175),(797,8523422683936004055175),(798,1008886589873487968),(804,15504023750),(807,1139532763662999606),(813,810728206269186100),(819,1139536056761974838),(822,495452590638030889),(824,1035953266741813289),(826,1116968032187777040),(828,8449559153044570308740),(830,9150242661430939549736),(831,17614096578918207895151530725131681817),(832,55529028624425),(834,15369609380),(836,855784546461073558),(840,396364600662237203),(842,1013431975908999325),(843,140754468716727),(849,10268680253),(852,144295842390978568766987958236671956484121),(855,139103590449316),(860,138548934582325),(866,828755250436816929),(869,53329871110173),(880,15369633928),(882,15369773192),(884,1117012568181407864),(886,36573806496007914122453017),(889,815248850206040209),(890,9445872500152221376674),(892,1116972980930379896),(894,1153052361860325581),(899,139100972474470),(908,1153060607659261980),(910,1157564204535513140),(914,77380587521204661755748393),(918,77380587534781985588191285),(920,105015844151461),(922,14430126287),(923,15503614118),(924,1013432525396541492),(927,122060220809366),(928,3557179421),(931,495453140528439366),(932,1153060609338491102),(933,140752589668572),(935,4464548966684452061216),(937,6752319061932744146996),(938,981902380337037398),(939,16711606425),(940,101167352135830),(941,139103590695108),(942,1076486769141743812),(943,127008023134358),(944,15101214925),(945,140754468831420),(946,14899929223),(947,140754468741327),(948,8486529217774857560160),(949,7010469897823791005838),(950,10268082204),(951,140752589652128),(952,3691421732),(953,130857387704518),(954,136349710483508),(955,262470492037476332793191841836),(956,131404123177122),(957,968383332164452484),(958,9445872500154838482968),(959,855785096552530070),(960,123710025072775),(961,833250047327371304),(962,13758939272),(963,9445840973305092604066),(964,135254359851143),(965,15503769766),(966,1071983718196240553),(967,101166412488857),(968,67706524164762253950115869),(969,1040457421293019305),(970,9335052421375286984858),(971,828762948696850582),(972,140752589553824),(973,68723033915428),(975,4464548966684451979286),(976,4026982453),(977,55529364168745),(978,13154000905),(979,2040054),(980,2040039),(981,15369781412),(982,7932955736241568268438),(983,1679496),(984,6789226075725002719382),(985,68725651243059),(986,105007051849766),(987,140754468700333),(989,1071978770998018193),(990,68727664812061),(991,32989040255012),(992,12282405017),(993,1139534964633034930),(994,3837377660034230853670),(995,16912310364),(996,5132058759699407531524040141357188),(997,201218077605927),(998,9445804942310728138925),(999,140753461969069),(1000,981897982155882520),(1001,138000387637410),(1002,68723033899040),(1005,1153058959064309979),(1006,83019033739289),(1007,68009825913684786888851607),(1008,846777897297813668),(1009,8523413677835724071074),(1010,135255903920318),(1011,74961075454361527884324984),(1012,9445872500145979072534),(1013,30240126844950),(1014,140754468741144),(1015,9445840982103467245713),(1016,15369781381),(1017,810733705035440260),(1018,68725651243061),(1019,77380587521246994295873561),(1020,8389058613),(1021,74355727132360018567274528),(1022,1126035161940942995),(1023,135255903944891),(1025,7674606730971398152334),(1026,136905707823257),(1027,135254830145686),(1028,32988100558865),(1029,68722698199065),(1031,33249297426088779860983830),(1032,936844940499099784),(1033,9076811512392852299974),(1034,127008694296791),(1035,118210789040275),(1036,76472859940676523444854809),(1037,8043748802220791185540),(1038,77380587633858430155210914),(1039,3468384250458863247379),(1040,92369245487144),(1041,995397782700515474),(1042,1153045214430601376),(1045,9224444015624163000482),(1046,16980418723),(1047,109413554995334),(1048,2040023),(1051,1892515),(1052,67706598095883976588689504),(1053,118211594346631),(1054,5192915885985235976438556424159366),(1055,123709488251030),(1057,8302039249149591191604),(1058,4464548966684787662880),(1059,15101116552),(1060,127008693616775),(1061,1135007172124975158),(1063,855785096552456327),(1064,16711868600),(1065,6752237998240103989380),(1066,98966516506685),(1068,65894242622850078675615876),(1070,3247018808627530489881),(1071,743151119899574340),(1073,16912310332),(1074,1819512527466668073),(1075,1153060607727689918),(1076,139103322169540),(1077,140751381299362),(1078,3837386691973973729321),(1079,396364599655661593),(1081,16980263117),(1082,1139547059596484728),(1083,1035945575193837702),(1084,8389484636),(1085,8389361723),(1086,1126030763626258622),(1089,15503966423),(1090,122060220588182),(1091,396339309344661521),(1092,139104731644126),(1093,756691058054692904),(1094,396339309344661509),(1095,14899929238),(1097,129757875929264),(1099,31435871780665638412476448),(1100,486445941273698372),(1101,9076766462650871070886),(1102,1819512527802261548),(1104,53332219731976),(1105,108312969494662),(1106,262474421489161483201370275844),(1107,792726454291169289),(1108,563003286044213277),(1109,137454457438398),(1110,16510541974),(1111,12147580956),(1112,136353871356024),(1113,64987068151839254418554903),(1114,7932536851442402852889),(1115,633901773822799313876600750167),(1117,14698602694),(1118,114362498097287),(1121,16980345020),(1123,544983387358887961),(1124,1108016365452378302),(1127,136354073288824),(1129,9445840982105011241158),(1130,119687567288493311217205314),(1132,981897982156111924),(1133,12147802140),(1134,68723637747741),(1135,125909249401001),(1137,633901772936891659402839564313),(1138,122060220588167),(1139,981897982156013608),(1140,17181941965),(1141,1139533865859792992),(1143,249),(1144,828750302635253896),(1146,17181687983),(1147,68727664902197),(1148,1139532766280851618),(1149,1035945575395221638),(1150,1035950524204638342),(1151,12819202210),(1152,1139548160517742812),(1153,1004351101254385734),(1154,68726725247029),(1155,2039992),(1156,7785255666367503343748),(1157,62870636653085369849487496),(1158,5192886187817332462501632526327970),(1159,129757876101316),(1161,135254360244374),(1162,99517077700648),(1163,14765711556),(1164,15369732306),(1166,4612122917624928198688),(1167,140752589668512),(1168,26599578080272880341557270),(1169,67623992074276),(1170,9224480049372071608498),(1171,14765670533),(1172,3579082729849251667993),(1173,436897544312922134),(1174,53332219731990),(1176,68723168157725),(1177,9076766459352336187558),(1178,756690507694317608),(1180,139103322226908),(1181,563000534983155748),(1182,702640708921819161),(1183,135255434215631),(1184,15503999183),(1186,140754267463902),(1188,1013431976714690720),(1189,140752589545662),(1192,15101198489),(1193,88520953921552),(1194,102266461036706),(1195,6862949995027451101320),(1196,1761487),(1199,17181565118),(1200,707148714179870744),(1201,1076417492459233350),(1203,68723033915421),(1204,140753462108336),(1205,15504023716),(1206,3691421725),(1209,34088417493021),(1210,810730955048255540),(1211,1108007568553951367),(1212,136904097587335),(1213,16980582615),(1215,140752589652125),(1216,1008906931979452512),(1217,1153052360450580625),(1218,76471605571119701638324386),(1219,824251651749404776),(1221,1116976830361927800),(1222,16980304077),(1223,13893140616),(1224,1117016417612955768),(1226,127006747459719),(1228,135805055565988),(1229,15369732311),(1230,140754199847065),(1234,396334361072508933),(1235,32988905676805),(1239,6789108968388379574326),(1240,436897545118228497),(1243,8412526037911579992116),(1244,396339309143334929),(1245,9445795941709550059716),(1247,981899631423553588),(1250,9445872512798148714616),(1251,1008892084880678937),(1253,48381263290385),(1256,2150158270771006118239079124811820),(1257,139103724544162),(1258,127007486165137),(1259,48380457984022),(1260,85772108308513),(1261,1035953269896061033),(1262,8486529193585601749044),(1263,76473044444180147453345820),(1265,8486529178192438960152),(1266,8412417925680926089244),(1267,1035953269560516713),(1268,124809201172684),(1270,8523220019203456442530),(1271,8523224525002107068578),(1272,1139532215585407016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274a08bc59505c9 0xdc1298117106e 0x11447d40378212 0x1dc1e488030692) (w 0xc02022c9e30c4e 0xec4317410982ce 0x4ec02281330212 0x7401b81270272)) (q (w 0x1fba022c3e70602 0x184c2a184f10792 0x4cc2ca88370162 0x11401b807d0276) (w 0x2d431989d28213 0xdc09c80450212 0x160427a8148806f 0x52c15682b904ce))) (q (q (w 0x277413185610b2a 0x7414386c513ce 0x2d4180803704c6 0xf540048308808b) (w 0x9b40e087c3029a 0x151c2b087fd0332 0x277a084c59511d2 0x45e4f382c713ca)) (q (w 0x98c08b87190b01 0x16542b0801d006e 0x42406087fa822f 0x45c15c81b101ea) (w 0x123c01b83010a8e 0x100c4ee813913ce 0x11600e804513c6 0xb3c3e183df0b01)))) (q (q (q (w 0x11412585610b2a 0x74180848f13ce 0x3c185401d806e 0x23a421585d30026) (w 0x13742ca855f0ec6 0x15fc0de827e808b 0x1262084c5350a4e 0xdc18a8319008a)) (q (w 0xc0400e882d09ba 0x7618080370402 0x1af201bc9a701f5 0x1a9c368870d0d02) (w 0x18d43928642808b 0x101c3f441178b46 0x1b4c39286b48297 0x52a0a6c5a30d3e))) (q (q (w 0x18da0a5c5a30196 0x534123814b022e 0x1164ed801d008a 0x45e40c85a30fd9) (w 0x51408b87f70c71 0x168c02284330ede 0xaa448040458036 0x11426e801b0866)) (q (w 0x45e05d865e808b 0x53626e83151375 0x59e34e85a30e59 0x15b426887250ccd) (w 0x98c00e81670b46 0x696219827882cf 0x5344ed828b02cd 0x11400d85a3078a))))) (q (q (q (q (w 0x147c1d4404587ce 0x4161ea8104829b 0x59e1a580410681 0xe5a0d6c0e904fd) (w 0x9a417a41b1803a 0x49c1d6819905f2 0xa1c03b8101064e 0x6c4368801d01b2)) (q (w 0x190400e8081003a 0x1bd2040c01d008a 0x91c04041bb8b46 0x10cc2d1877c837b) (w 0x20604081bd03b7 0x158447485470b9d 0x238c32f41bd8cee 0x153c2ca88b70882))) (q (q (w 0x18f2100c01d01e2 0xa0405e884f0156 0xebc1dd80088407 0x80c17389848443) (w 0x52c10042038d0e 0x43c3b7414b8102 0x10cc07882530e96 0x6ec26885a30ece)) (q (w 0x742b6814b037a 0x20410085a30ece 0xc8c1f94045808a 0xf4440f40818192) (w 0x52e10186d0821f 0x34c31d80b304b1 0x1b420ddc687050e 0x1f435e81bb0362)))) (q (q (q (w 0x6c600e801b008a 0x6c0a5801d0f21 0x6c408b81b1003a 0x91c03e401b803a) (w 0x6a00ec0450036 0x1fdc00d81db048e 0x6e00d801d0b46 0x11200ec1a30359)) (q (w 0xfda00dc01b06fe 0xaac3e3404588a6 0xafc45786c2822f 0x1c1c397886311ee) (w 0x1b5c17584c90986 0x6b622988848297 0x1caa0d8c4531105 0x1c142a684090f4e))) (q (q (w 0x6f625e84a48377 0x20ec05380b30bc9 0x1c140dd864707a6 0xc5c3ef41bb8dae) (w 0x11447283290bca 0x153434983d3100e 0x6ec388845307b6 0x20fa0ddc6d70e0a)) (q (w 0x1b5c0edc3d301da 0x9ec0c1856a8403 0x14da101c4c50496 0x1ab43a38987063e) (w 0x80c361861502c2 0x153426284c30972 0x45c09c80d08407 0x1c4407682030e36)))))) (q (q (q (q (q (w 0x52c38286d70402 0x214439541178376 0x1b0a08bc705022e 0x130c05d820191ee) (w 0x1f1c21086650992 0x193c14d42038e5e 0x26c41d58475088a 0x16f42f6818f0356)) (q (w 0xe419285dd0bb6 0x75c1a884a5094e 0x80c26384c5069a 0x6ec0a587051062) (w 0x1c6a01cc647022e 0x80c01c84b901a2 0x52c38288310e56 0xe632381390376))) (q (q (w 0xa0439581bd0d59 0x34626384c5050a 0x6b636b81ad0e21 0x130c18f80d10401) (w 0xf4c1fb40d18992 0x114c2a680d10377 0x165c43340d18dae 0x6b413780d10e5e)) (q (w 0x45c01c871108a6 0x52c38286d70c8e 0xe423380e08073 0x129a01cc7050dae) (w 0x34626384c5097a 0x95a08bc4d311ed 0x12020a5c2430d72 0x1c820d6c44f084e)))) (q (q (q (w 0xfb20dec7170dca 0x80e1c583890a3a 0x14e2123c4290e95 0x91a12fc15702b2) (w 0x6c34142478896 0x9a62a683fc84cf 0x412022c5450089 0xc542504105885a)) (q (w 0x3bc073830484db 0x215435c86c884df 0x10641aa427985f2 0xc401984a8850b) (w 0x17a2018c03501f2 0x2ec00a40338452 0x202430b40358842 0x146c08b84a08517))) (q (q (w 0xaec12d825702b6 0x13f40358258822f 0x34c143819b039e 0x5540ac84b481a7) (w 0x9663418549065e 0x118c152c45d11b1 0xaae00d86ba8553 0xf72164c8ef0d31)) (q (w 0xf4c12f42cf850e 0x1e3a168c56104bf 0x90c337860b050e 0x34003801102c2) (w 0x196c2fb825704b6 0x54c35180b50f56 0x4400d869b02b2 0x19ca16ac00d000e))))) (q (q (q (q (w 0xb5431942e5816a 0xb3c33742d58592 0x1e8412d860b02c2 0x1a8c00680070022) (w 0x3400880070c12 0x15343d0860a859f 0xb9e00680070022 0x1c00883290f91)) (q (w 0x11941b442ff801a 0x158c17f83f70603 0x5415c82e704be 0xb3c34d898d0162) (w 0x44003860907a6 0x1514168425f801a 0x97c3d5868a859f 0x97e172815902a6))) (q (q (w 0x127a168c45d0601 0xb960ac815309ba 0x97e31982d504bd 0x5660ac81530f55) (w 0x19ca16ac4311049 0x2ec16b42e791b6 0x19cc0f481df05be 0xaec15f82e683d3)) (q (w 0x109c24142d7801a 0x10c4213836885bf 0xbfe21088da85cf 0x159c2b4890d0ee5) (w 0x16744a284f10a5a 0xc0e28c83f08603 0xc662ce843512fd 0xc6e24583a90bdd)))) (q (q (q (w 0x2022049c0610125 0xc542f543238276 0x96a192c02902fe 0x101428a434d858a) (w 0xdfe15d87be86a3 0x204a1c5c2210695 0x24ea19ac549066a 0x4dc07d439f858a)) (q (w 0x7cc17c43a98812 0x14411841f383f2 0x16fc00185cd0192 0xbe417a820d0b8e) (w 0x7e615d87a280a3 0x11dc23883890755 0xafc09782f88757 0xec61978598875b))) (q (q (w 0xf6e01480a1060d 0x110a1b6c59d06d9 0x221abc35706c2 0x23621eec81b0652) (w 0xf7e206839506f6 0x23621f6c4210ed9 0xff61d983f1884e 0xb5439c84870906)) (q (w 0x37c06a865a8837 0x112e00280be8853 0x12061d983bf11b1 0x39e07780e70cb5) (w 0x2362077c8ef0d8d 0xcd41d888150622 0x1d841f8433587a6 0xcd44ee899b02fa))))))) (q (q (q (q (q (q (w 0x104c29c433587a6 0xfc626f890e8763 0x220c19783df0681 0x19c4ba83f88827) (w 0xd041a383df00de 0x127e20484768927 0x105c05384a58c6e 0x2cc25244a79336)) (q (w 0x195409884a706ca 0xeec30d88d9085a 0x105c33983a50792 0x266c249833102fa) (w 0xea430d4493862a 0x2b402780750c6e 0x1a7418a84930696 0x266c20986c1097a))) (q (q (w 0x4dc07c40ad862a 0x1d431b861b0812 0x304089804f00ee 0x10a2089c3d30ebe) (w 0xe5415243a98166 0x26dc44181130776 0x1af2056c0ad13ba 0xff2056c0ad066a)) (q (w 0x4e423b411386f6 0x10b40998654866b 0xedc09d861a87fb 0xe9423b83fd11b2) (w 0x26fa1fec37b082e 0x2cc1b2441386f6 0x104c3398331014e 0x104c1d483f88827)))) (q (q (q (w 0x102420186370d76 0x44c35e43df87be 0x4dc23b43df87be 0x1af41ef83fc8827) (w 0x6ea089c0ef0226 0x138448743df8a7e 0xf9418882a487fb 0x44c1d483f9072a)) (q (w 0x39432d42a587a6 0x1b1c05682aa872b 0x5f416943a991de 0x23bc36382ab1336) (w 0xf1e1e384508853 0xaaa249c06d1211 0x129647786c7131a 0x129e05980a70cb5))) (q (q (w 0xf7225ac5451111 0xaac339842f131a 0x11fa217c8ef0d8e 0x1af438e83c5086e) (w 0xae0158794886f 0x1b1c20484a70c6d 0xac1ee44a791de 0x19cc1e9898d07ca)) (q (w 0x23bc36382ab0662 0xca422282d30057 0x131647786c70556 0x1b1c1558331094d) (w 0x105c01544a791de 0x10dc09884a708e2 0x23bc36382ab0652 0xac4c682a88057))))) (q (q (q (q (w 0xaac2178655098a 0xae30d88ef0d8e 0x7ac170824f1135 0x153433982350476) (w 0xb861e489828263 0x1d411e885f0399 0x10bc0c184ac885f 0x1d41a5830d0916)) (q (w 0xc7c21486bf0752 0xac1e4832f0d82 0x10be47786c70556 0x12a40c381310d69) (w 0xc7c1d48235034e 0xcbc360848b0662 0x1afc47786c70556 0x10bc34e802b0852))) (q (q (w 0xea44b185128263 0x1b0418f84290d7e 0x23bc36382ab065e 0x1654098802b0792) (w 0xfe43b283948057 0xaac015845f0263 0xf6449388ef0d8e 0xb4c47786c70556)) (q (w 0x4c20d3c4a511b2 0x69c1d7802b0046 0x119447786c70556 0x69c47786c70556) (w 0x13d423184b48057 0x69e240847e8263 0x120a11ac02b0d91 0x2fa089c4870226)))) (q (q (q (w 0xaa418883e5087e 0xcc4002800b07f2 0xaa2075c0eb07a6 0xa941fc83430622) (w 0xcc4075806501be 0x2cc053865b01d7 0x7d605c81f4854b 0x25e4200809d060d)) (q (w 0x10c446c42d387be 0x3ae07581f4872b 0x112a1d4c4210caa 0x42424c400b8016) (w 0x195421082348213 0xf6622986bd01d6 0x1d221efc59511d1 0x15842c5881d043e))) (q (q (w 0xf4c49382d2843f 0x105c2ce81a685a7 0xea435e41a787b2 0x69e11a835b034e) (w 0x20aa1adc595043d 0x258c2c843a98ef2 0x159c42a82f505b2 0xf7436486c10d7e)) (q (w 0xc7c01588831336 0x3ac32a812b0376 0xb4c36380ad034e 0x18dc339841707b2) (w 0xe52056c545054a 0x9bc2db40eb884e 0xccc02641a7862e 0xe1c101404d80ca)))))) (q (q (q (q (q (w 0xa8c0fe81108407 0x3ec00c87708223 0x24e1de80928033 0x17420fec01b0df5) (w 0x33a151c54b0666 0x152c00e42d3844e 0xb2e1658498803b 0x2a012c0250705)) (q (w 0xe0e1ea83e5085a 0x9fc13a824b0535 0xc54084826c870f 0x29c059835e8213) (w 0x109c21888e6872b 0xf66199878a877b 0x1cc2200c6351042 0x9d40e88429849e))) (q (q (w 0x34c14380770aa6 0x10be11783ac81a7 0x7408c811b0829 0x14d4299837907c6) (w 0x22f425b83470a5a 0x1940d183330546 0xc541fe404d809a 0x5409786168233)) (q (w 0x1b60368073014e 0xd9409988470b69 0xe5400a830706b2 0x2c403680a70166) (w 0xc1c182834680db 0x3c412f80b3014e 0x29c059828a8237 0x36402686a300da)))) (q (q (q (w 0x46a036c0f104be 0x364026806d00e6 0x1b60cd80d2809b 0x1b420081a31041) (w 0x3c412f80d9009a 0x8341b88776809b 0xbe417a857700db 0x16aa039c1f110f6)) (q (w 0x1f8a069c88d00a6 0xb9a08dc52d0ad2 0x16741e9847f0e6a 0xb32145c453078a) (w 0xa2c34382a385ae 0x1e62145c2cf0d36 0x167416c82f5024e 0xa8c34383c505ae))) (q (q (w 0xa2c341801b0d36 0x1d1a145c25f05b2 0x1f4a1bcc4ad0f96 0x8661b689450432) (w 0x1ba20d0c5450341 0x23aa1cac4270862 0x54c1ed43e38866 0x7d605d81f487b7)) (q (w 0x16821dcc4310771 0x75c01943fd880a 0x12e401840338b8a 0x1ce43c80728063) (w 0x75e39484b90e41 0x1a121b6c3c506d9 0x802012c4df004a 0xc4c1f842018986))))) (q (q (q (q (w 0x16742b387da87e3 0x54617181508803 0x125a0d7c23d035d 0x85c2594437857a) (w 0x85e2a1852d0fa6 0x182a1d1c3b30745 0x9a6183830904d2 0xece2ad840b0ae5)) (q (w 0x35606a80df0c79 0x7aa049c07f0125 0x37e29a824f11be 0x12aa205c01b0d65) (w 0xb7a225c211042a 0x109c48c42df889e 0x11842c5444f87aa 0x56c4b544838ace))) (q (q (w 0x129625c8898892f 0x2b42388445100d 0x1b1c20481390a9a 0x8ac15e82f8894f) (w 0x12a620480ee8457 0x12a409c80ad1169 0x4e425480f4896b 0x1afc4ee8746898b)) (q (w 0x14942c880df09da 0xbac32d8199067e 0x1ad400b85470152 0x304065818907d6) (w 0x19cc2e48209098a 0x21ec0f8869d0d86 0x111c0398855088a 0x11dc35b84710712)))) (q (q (q (w 0x131625181390952 0x236430d813f035d 0x1782263c36b06ba 0xb6435a88ab0a5a) (w 0x1314046889d0d82 0x131c1aa80330bbe 0xe940398855020a 0x11dc2228389088e)) (q (w 0x1b0c0f8887b08e2 0x1a7425481390d6e 0x6da254c4b50d76 0x1cdc3c5827f063e) (w 0xcfa0dbc5470336 0x196c06080df0332 0x16c435f801701ea 0x6dc36080810ad6))) (q (q (w 0x85416e86b50152 0x23410482d90422 0x1b0c33980330eee 0x20608781390d6e) (w 0x224c064823f0d81 0x134c2fd82db01f2 0xbe426682f5011e 0x754158895509de)) (q (w 0x17a421b8081053a 0x16f409c867308da 0x181421086550d3a 0x107c35b84190bbe) (w 0x17c1d440818d86 0xcfc292861b049e 0x5c32d8199134a 0x19cc20186b70312)))))))) (q (q (q (q (q (q (q (w 0x26ba02fc0c105d6 0x23e14380770166 0x1114077805f0c6e 0x1064224835508de) (w 0x2a420f86b70d86 0x1b2421086550d6a 0x17e05686bb0056 0x3d2047c08f0d69)) (q (w 0x18dc237840300be 0x108432a869d011e 0x1b2405686bb01de 0x1a8c31b405f8056) (w 0xac36488c705ea 0x6bc03f88d881bf 0x1d41e4813f0132 0xbe4112822d0c36))) (q (q (w 0x1b0c06f889d057a 0x17c32a802b0d92 0x11bc22485df020a 0x106434e86b70d86) (w 0x1b242108655083e 0x3bc05686bb0056 0x1b0c040835480bf 0x1b2420f84190d6e)) (q (w 0x2b435d84030056 0x304084407f874a 0x23643cf89dd09be 0x1fc1c283210406) (w 0x18dc0db84750d82 0x1a74082808f05d6 0x1b2421086550d6a 0x2b435d84030056)))) (q (q (q (w 0xfb4364407f81de 0xe2403640818056 0xecc17a81f108ee 0x4cc45482f90aee) (w 0x1b0c43d876d057e 0x100c01586c90d6e 0xf144a8406d8102 0xa9403686ba8103)) (q (w 0x1b604086bd01de 0x100c31b82a50d75 0x167420d408f8812 0x12043e782188133) (w 0x19cc27884010b1a 0x16743a540ad8b3a 0xb611d802c81bf 0x3be1f2832502e1))) (q (q (w 0x133a084c4e70a1d 0x1152087c0c10196 0x8bc30d417182da 0x49c0a0814704f2) (w 0xaac02686c8835f 0x66c39b8796809b 0x15d40ff833a836f 0x1e4c4f7816f0396)) (q (w 0x5c43a941d58336 0x6dc0ea863b13de 0xcfa0b8c19b0ce6 0x6de0cd825101c6) (w 0x1aea0eac19b07b1 0x102420386bd0362 0x255a0d8c8ef0d8e 0x75432d816d00de))))) (q (q (q (q (w 0x66c33981e1036e 0xc7c1f986ba836f 0x20ac3c6844507ea 0x5c43c186370362) (w 0x30408d81ab04c6 0xb8c0cd89ed0d12 0x46e2788673036e 0x43c2ce82230d79)) (q (w 0x68c2968535107a 0x13c4339878b0ee6 0x1b1c35d86370536 0x1af2087c11b11de) (w 0xfcc09c8445015a 0x1b1c20380c900a6 0x7d432a40ad91de 0x143c26985a682e3))) (q (q (w 0x186c11288650792 0xc0b8842f1016 0x1b2427886b70d86 0x1a7447786c70556) (w 0x9440c241718236 0x15c0b1865b036a 0x1a440568171002e 0x101c087831f0666)) (q (w 0x12fc2a586370536 0x23bc36386bb0d3a 0x13436340178236 0x164200bc01711de) (w 0x13629783cd1206 0x2362056c4211251 0x13c4200859d0dfa 0x7ac3e985b2821f)))) (q (q (q (w 0x1340a7848d0232 0x43c18f86bd011e 0x19cc4a084f10c92 0x23bc36386bb0a96) (w 0x5e00b86bf091a 0xcbc15483bb0045 0x8e00b811b0b1e 0x68431b84a70d79)) (q (w 0x5c01180e7054a 0x18da00bc2eb11de 0x3b4456402380da 0xb2c35f404d8a8e) (w 0x13b427f84f50ad6 0x60c29882fd0b16 0xa6c1c387590afe 0x215408284a90356))) (q (q (w 0x151c35b833500e6 0xac364813901e2 0x1b1c04780170d82 0x111c22482eb11de) (w 0x39e35e804d0d76 0x23c09c86b706a5 0x13435d88ef0d8e 0xd5402f80ed8046)) (q (w 0x1adc36180e7083e 0x111c224802b0d92 0x1af4011804d0d76 0x3b4101835480bf) (w 0x11d420c807f097a 0x1b0c02f836f08e2 0x1b2409c82630d6e 0x1b1c04786c10056)))))) (q (q (q (q (q (w 0x8c02686bb11de 0xba202fc0170d7a 0x1afc2ef831b0b72 0xe1c01282030306) (w 0x1b0c03f81ab097a 0xbac2a382630d6e 0x105c1b7804d0d76 0x11d41d284710832)) (q (w 0x5c360802b0d92 0xc4447786c7011e 0x1114234846111b2 0x8c09c80f100be) (w 0x1cc23b40178d7a 0xae21082bf004b 0x1b1c04787dd002d 0x1af4011813911de))) (q (q (w 0x82c10784aa802f 0x262011c44b05ee 0x16742c5405f824e 0x17c2ac82f505b2) (w 0x105c21a88550ae6 0x5a02fc6c901be 0x151c02f407383b6 0x1b1c03982ab002e)) (q (w 0x5e00b845b11de 0x16002831710ed 0x4e425a88c70d75 0x1af4363806d0c6e) (w 0x17e00b88ef0d6a 0x17a039c1330055 0x6bc089407f8146 0x8d402f856d08b6)))) (q (q (q (w 0x23e02f869d0b3a 0x114c2ce86730f0d 0x6a204cc54500be 0x5bc0e581d3007e) (w 0xc7c0dd403f8472 0xfc35f89dd0e8e 0x1b414b86c70132 0x13b4047801711de)) (q (w 0x151402f845309ee 0xc4442140178d82 0x3ac1e2875d0e96 0x17c2ce84f5002e) (w 0x894257861a802f 0x1b431b896905c2 0x17c2ce807f011e 0x116c1804017802e))) (q (q (w 0x17c339808f002e 0xfe1c98754802f 0x444288405f86fa 0x11ec23c84e30b0a) (w 0x13c411b89450eaa 0x158434181770802 0x1fe1b9837480db 0x23e22684570ea9)) (q (w 0x1dea04cc0c30319 0x28e2b3845d020e 0xd02061c545069d 0x10843d940e7865a) (w 0x472075c967058a 0x1932076c1210742 0x6c3814107816a 0x44e00d86fe821f))))) (q (q (q (q (w 0x23da08cc01b0e01 0x5a08dc2570a36 0xecc015411d8ade 0x4861bd83408057) (w 0x27520a7c4470639 0x110432e41638656 0x214176812282e3 0x61600488588247)) (q (w 0x6120c6c9350d65 0x27c1824185801e 0x6861f28927082a 0x5a0d1c1830f15) (w 0x4ac49e41a9851e 0x1260248336835f 0x5a05ac0b5002d 0x11a404841b185fe))) (q (q (w 0x117c3b281a08123 0xf4c4c688e70ac6 0x1acc20589f10d4a 0x2e444541a18cde) (w 0xce41f48746836b 0x25b432941b7863e 0x1a7c48a80a9002e 0x2ec00b41bb902e)) (q (w 0x1ee233807a8177 0x95a0e5c46511cd 0xbe4106829313a2 0x106423841d585ea) (w 0x7c626a857683b7 0x1cba0fac2eb0905 0x4ac14941ff8036 0x23dc0f789228413)))) (q (q (q (w 0x7be15b81f305f2 0x7ce0e6825d03a1 0x5a0b5c16b002d 0x94c05f40b7816e) (w 0x2ae0558016817f 0x5a05ec0bd002d 0xa3400b421584ba 0x88e14080168433)) (q (w 0x5a116c24b002d 0x94c14d417382e6 0x8de1298296846b 0x5ea11dc2530529) (w 0x94c0bf417b84a6 0x606129818082ff 0x5a11fc7e1002d 0x180400b424b8f82))) (q (q (w 0x9e646d801684bb 0x5a140c2530cf1 0x20bc00b428d8de6 0x79e0f38016851f) (w 0x5a14ac4cb002d 0x93400b429791f2 0x2be0578016849b 0x1f2066c2530199)) (q (w 0xd400b407d84a6 0xa6e12985a4806b 0x80214ec2530fe5 0x94c1c1420184a6) (w 0x2e129800a854b 0x5a077c25301dd 0x7cc00b4107820e 0x7ce05c8206802f))))))) (q (q (q (q (q (q (w 0x37a103c45b01bd 0x2a41ac425388a6 0x249c14e42a98172 0xac616287f48557) (w 0x109c00980e507fd 0x11215bc2530862 0x3c1738009060e 0x109c21882b712b2)) (q (w 0x1142022c3d304a6 0x50421c42538b3a 0x159c22e8586856f 0x137c24c42bd8a8a) (w 0x8140bd42e18626 0x149c4cc84990052 0xae40b8870a85d3 0x1fd438541718576))) (q (q (w 0x105c18a84a10af2 0xba42a881c302e2 0x70e18a80ef02e2 0x241c10a89990f4d) (w 0x241438542ed862a 0x134c1f284170af2 0x266425085330aa2 0xfa17ec3150f56)) (q (w 0xd2c1a382a506f6 0x1ea440281c710ee 0xbf418a81c30aaa 0xd1c02f8498807f) (w 0xf940e385330696 0xbf401f80ef07de 0xfe17683150aaa 0x197202fc1730941)))) (q (q (q (w 0x1bfa077c0b11262 0x70e31f8409078a 0x211420184490055 0x1a94353818d0ca6) (w 0x56424986e08057 0xdec22142a5814e 0xdf41c9818485db 0x14cc18a8499068e)) (q (w 0x29c0ac849307aa 0x3ac3854185854a 0xbf637f82a58cba 0x19a417fc0eb0e65) (w 0xc1a189c7150603 0xc761a5834100ca 0xc2c1a380770535 0x2d40538159060e))) (q (q (w 0x74214dc0b3062a 0xa464ce82910a12 0xba42aa80fd0091 0x10344ca80b50522) (w 0xebc1bd800f0822 0x56405380b3063a 0x12c19881851232 0xc4c18a8065068e)) (q (w 0x2d414d800f0856 0xf1448c837b0162 0x614059831d075e 0x3f60ac8315014e) (w 0xa4623b840305f9 0xa44024c1270091 0x6f4158865e8523 0x104421583310522))))) (q (q (q (q (w 0x3c4ca8347081a 0x105c058849100ca 0xf1448c837b074a 0x29c059831d075e) (w 0x61405a80fd02b2 0x1dc0664065862a 0xd9418583470886 0xdec1e28065060e)) (q (w 0x2c448c80b3063a 0x5640538185016a 0x13741654065862a 0x15da066c44313d2) (w 0x104c30940fd858a 0x22432641858c5e 0x61407e80898c5a 0x3ea07ec2a50806))) (q (q (w 0x188c3208129080e 0x3f4094c6ff0cbe 0x1efc2a386da81fb 0x3f43998669058a) (w 0x14140ad81c70aae 0x12643d5853909a6 0xf141d2804f00ca 0x161a07ec3150792)) (q (w 0x1efa0dec5010a0a 0x1ccc33486db058a 0x71c0df855504f6 0x6f60de826d02b6) (w 0x1c5201fc03f0e11 0x3ac04441bf91de 0x614201804f00ca 0x6f409482a50806)))) (q (q (q (w 0x2841fc80fd0a4e 0x7c05f8079053a 0xf54206842b081e 0xf141e483af019a) (w 0xd0402783a506f6 0x105c0328315068e 0x28607586568113 0x24942a587710dba)) (q (w 0x110c1ea840f07b6 0xcdc4b583f102b6 0x2241f3801b06ae 0x1e9407d40fd88d6) (w 0x19aa094c40908ee 0x5f418a8149022e 0x263424480cc8293 0x4a20bec17d062a))) (q (q (w 0x5f43268185825a 0x19418a814901d6 0x18fa0a4c46b082e 0x3f40a4865d030a) (w 0x3f620b8065062a 0xd320a4c4330225 0xcdc4b5818582b6 0x22438b865f06ae)) (q (w 0x47a0dec0fd0292 0xe6c289826d88fa 0x4c0e28399073a 0x2fc14e817b013e) (w 0x266424c8021040a 0xf1403283150a4e 0x8163728431089e 0xa4632e82b10e15)))))) (q (q (q (q (q (w 0x24fc0108013060d 0x860ac848d12d6 0x9b4243812701f5 0x27c04e804f078a) (w 0xa442038159060e 0xcdc1ce88fd082e 0x3f40a482050042 0x6f4372844f0862)) (q (w 0x45c32640218112 0x6f4372801f0042 0x3f403283150292 0x27e0e2817a8043) (w 0x103422181850d09 0x7c14e888f022f 0x19432f817d0e2e 0x3f607e8021008a))) (q (q (w 0xaf204ec09d111d 0x5ee25085010a0a 0x103404e83650052 0x5f407e834b05da) (w 0xc540ac8021008a 0xe2c0bd834a8043 0x27618a801f0052 0x19404e829d0e7d)) (q (w 0x5f408b409d87a6 0x23bc3998669008a 0x84022817d013a 0x56c1a68668813b) (w 0x143a07ec0210e66 0xe6c43b81fb013e 0x3dc03e88cf0052 0xc5407e848909ba)))) (q (q (q (w 0x8438480650112 0x105c3fa4029813a 0xa43578733058a 0x8601083150cd2) (w 0xd5c26e859f0a15 0xcdc19e839b0b36 0x27401087a910ee 0x19400583150112)) (q (w 0xf5c3f880be8017 0xc5400583e50a66 0x263c007400b80ca 0xa0418482e100ce) (w 0x2e4054853307aa 0x2c18a815907ca 0x3c1d780e68043 0x155c09486f88053))) (q (q (w 0x1e430b81c7026e 0x1eac24c83c90a0a 0xc2c31e83470682 0x56405483070c1e) (w 0xa421a841700ca 0x2c010843f085a 0x7c1c54079862a 0x2c010842d00f2)) (q (w 0x7e05d800b862a 0xd041f283c50199 0xc1c1ac835f0612 0xc5400580ab02b2) (w 0xeec0b34021803e 0xc5401080298052 0x11da010c00b017a 0x19040bc80798806))))) (q (q (q (q (w 0x12424f40898c7e 0x188c4dc86a68093 0x126024809d8cbe 0x12404fc4070385) (w 0x24a2024c3a50112 0x19a43258715080a 0x1940248065007e 0x105c2278361003e)) (q (w 0x59c1e483a50822 0xd942938977091a 0x10340558159017a 0xf5418a800b07ca) (w 0x85425040498042 0x3362a885550a0a 0x12402f8507002d 0x149c06680410096))) (q (q (w 0x56405e836502ce 0xc5400580210156 0x106093811e802f 0x224020809f01f5) (w 0x10144d84041874a 0x19f432587150c56 0xf401d8041007e 0x33400b8347009e)) (q (w 0x7c032852712ee 0x10442068417089e 0x59c1e483d507ca 0x56405e802106ca) (w 0x5e18a800b0156 0x192c02c840501f5 0xcc426d83468077 0x1c24096803a807f)))) (q (q (q (w 0x192c38a862b0d62 0x221c310403b8cd2 0x27409c80790d4a 0xfc01d8089013e) (w 0x5cc10a85050aae 0xf2400b87ab0932 0x105c2068167074a 0x113c1ea836507ca)) (q (w 0x2ac00f80bd0042 0x19418a81590016 0x7e29388c8802f 0xb8c2c4402188d2) (w 0xfe1ae88d48077 0x1acc477802b0d61 0x1a9c32981330d42 0x11ac08686b30842))) (q (q (w 0x95c120877e8057 0x121a020c2350576 0xed40a384590b3a 0x12e2ce894a8093) (w 0x63409782f505b2 0x114352801b0ca6 0x2522024c0490c32 0x12421a84590282)) (q (w 0x1241de82068093 0xbac02080ba8093 0x3c406080cb0d3e 0x100c205854f01ea) (w 0xf9c01586530272 0x10600d80490d4e 0x10402cc0b10c69 0xe9c11840418ca6))))))))) (q (q (q (q (q (q (q (q (w 0x6c015804080bf 0xae02486a707ce 0x10602480eb0d4d 0x124353840900b1) (w 0xac06d86a480b3 0x1a7c233838080f3 0x6d2044c54505b6 0xac35283d312ee)) (q (w 0xdbc02f8032813b 0x27422281db08ea 0x7bc04485af0b96 0x4e410982f9041a) (w 0x194c02c80790c6a 0x1ab42a282bb0082 0xf4c02486a70d42 0x72a019c02b0d4a))) (q (q (w 0xcc05a404188be 0xce01980ba80b3 0x11dc03983891151 0x17e21085730ab6) (w 0x4e40198653031a 0x1a8402c86350812 0xce2b680490d4e 0xcc359895913e1)) (q (w 0x179a024c02b0d4a 0x6843b283290376 0x21cc02489270082 0x1a941e980330d66) (w 0x23bc358402b8056 0xabc0ee402b8056 0x106451849a8067 0x126251801713c5)))) (q (q (q (w 0x4f4076808b0ed5 0xf7c04780de80b3 0x3543c440798866 0x22e0e9802a8113) (w 0x932041c0830df1 0x276408828d1216 0x15da031c0630055 0xaa04fc2c50842)) (q (w 0x60c49040cd839e 0x32c25884b3063e 0x39e18f81a281ab 0x7c16c885d04d6) (w 0x150c27880cb01aa 0x3f600b876881db 0xbd4104820d008d 0x3ec07a82f9005e))) (q (q (w 0x2ec4ec40478572 0x3a44b0410d8496 0xf04228411781c6 0x4bc308859d05be) (w 0x38c30781170c5e 0x434320812701d2 0x79c0d9827e822f 0x8b422d82eb022e)) (q (w 0x4343208547024e 0x214021410d8496 0x116c175812503ce 0x8b413181af05e2) (w 0x4340958547024e 0x10c116821c8087 0x10c11187588087 0x2ec32f4043845a))))) (q (q (q (q (w 0x43409581390086 0x197c05b89808087 0x185c21a83ca810b 0xadc2418008816f) (w 0x2dc22d859d0096 0x151c17580e901c6 0x4e40958043010a 0x1e1a05bc10d026a)) (q (w 0x116c32885470b3a 0x15f4085826481d3 0x42e0f08431084e 0x45e0f288230245) (w 0x116c08b810b01d1 0x6bc07183cb05d6 0x4ac0218085016e 0x10ec093810d0272))) (q (q (w 0x27644e386408087 0x10e02180bb0496 0x21630881390c45 0x2de09a813b0c81) (w 0x38e334812b0c95 0x1292074c01b0cb9 0x1b3a03fc4d500fe 0xdc4354410b8036)) (q (w 0x15cc2ad857708e2 0x1084096802b08ee 0x45e340811c821b 0x45c08fc0450c79) (w 0xac2fb860f07ce 0x1374020875a822f 0x472020c30b022e 0xa2c37c41178976)))) (q (q (q (w 0xc1417388ef0096 0x109422683688247 0xc44182812301be 0x1a6c16786088247) (w 0x9644f34129860a 0x4d612c8304825f 0x6dc2a282d107ed 0x4e416b82f9044a)) (q (w 0x183444c84d30622 0xc34094812f026a 0x17dc091863d060a 0x6a2094c60907a6) (w 0xa2430588510ff2 0x4d408b802a826b 0x17dc091863d061a 0x4a434c87a90c1a))) (q (q (w 0x1a6a08bc3050c12 0x4a434c811712f6 0xc1412f8609060a 0x4a612f8304822f) (w 0x6dc23484f50f75 0x20dc082860d06d2 0xc8c00a82250c2e 0x13ac16b810d04e6)) (q (w 0xbec2f2801b0c06 0x45c20285f703be 0x48c31e83110356 0xc141648129060a) (w 0x32c3448676802b 0x4360aa81570182 0x89408688a701f1 0xb5c151827305b2)))))) (q (q (q (q (q (w 0x228c00d86030272 0x4a4202830502aa 0xac08b81230c7a 0x5618282c9002a) (w 0x5441b89e70591 0x24ca00ac315060a 0x25ec33b82350a9a 0x21a431e811d0082)) (q (w 0x3c40aa815707ce 0x54172802b04be 0x43613382c88083 0x182a020c6030082) (w 0x1542e187ad018e 0x185c1f082d9053e 0x89411e82f9011a 0x3ec060804f039a))) (q (q (w 0x4e417d85e501ea 0x122c09c831b0812 0xca44c68368811b 0x168c1e282470682) (w 0x1be4097808d0c7a 0x55c12c897b0c1a 0xb942fb815502a6 0x97c30183e7002a)) (q (w 0x106301810d0082 0x104058838d04d1 0x6c29d86e8811b 0xd7c0468609018f) (w 0x180c020835906ca 0x31c301408d816a 0x1041af836506b2 0x1024459892c818f)))) (q (q (q (w 0x4e418383e5082e 0x234307897b0df2 0x21a431e80410612 0x31c3048603002a) (w 0x236229808e8083 0x212047c54703e9 0x13241004085816e 0x24e09f8092816f)) (q (w 0xea03dc54500f5 0x130c141403b8a8e 0x436204892a818f 0x46a036c59700d9) (w 0x12e41bc41178576 0xc624580308237 0xaa091c2390055 0x5ac015412982da))) (q (q (w 0x4d611e802a825f 0xaa09dc2330055 0x1c4015413d8382 0x1d603a802a80e3) (w 0xaa03bc0770055 0x19c015406b80d6 0x51e143802a80cf 0xaa0aac2230055)) (q (w 0x65c0154157832a 0x5ae0ce802a82b3 0xaa0b6c19b0055 0x5d4015416f82de) (w 0x1be037802a82e7 0xaa0bac1990055 0x6a401541798432 0x5f60e4802a82f7))))) (q (q (q (q (w 0x5fa015c1d10055 0x6ac11a417f8356 0x6360d5823a830b 0xd120cac077068d) (w 0x1cc13c419780ea 0x4e42388449088e 0x100c02081b105f6 0x33a039c6f90c7a)) (q (w 0x9cc1668229048a 0x7b40cb86170f36 0xdfc00b818102fe 0x56c00a85e50fa2) (w 0xd7c1b28359060e 0x10415d863d02a6 0x5fe078825e82a7 0x540bf83070329))) (q (q (w 0x5c3d185f682ff 0x2d40bf80410576 0x20dc18384b082ff 0x1be20c0c30b09e2) (w 0x11431e84091062 0x14f20cac17f0c1e 0x8340c0860d0062 0x12742fb82f9059a)) (q (w 0x4e415d854502a6 0x542f282fb08d6 0x1be40ca80410616 0x47c0bf860f1062) (w 0x65615d87f4823f 0x2fe18c817f017d 0x57e15d805302bd 0x84c10682bb0a79)))) (q (q (q (w 0x66e2a181808333 0x664018819d8c1a 0x1f540a9849d0bee 0xbec09c88ef0df2) (w 0xc2c00a80410bca 0x183c05f863d080a 0x2fe08f860902fe 0x9208fc8ef0df1)) (q (w 0x54e23b83890766 0x11c40a982bf04f1 0x10405f803505f6 0x18f409c811f0812) (w 0xd60bf860f008a 0x54e08f84b90339 0x1d6406080430435 0x47c0bf860f02aa))) (q (q (w 0x66605f80350c12 0x53c18f85990c79 0x66430580cb0b52 0x156c1e785230482) (w 0x18242038041002a 0x5fc307811f006a 0x18f409b88c6829f 0xc7c0cb85990c2e)) (q (w 0x18240bf860f002a 0x46a09bc11f006a 0xfcc1c8807f0bfe 0x32c09b880f0606) (w 0x122c0a785e505f6 0x101c0a9819b0c1a 0x1824020817f0c1e 0x1ca03fc11f006a))))))) (q (q (q (q (q (q (w 0x5540f483070b32 0x15b400a807f0c16 0x2fc0bf860f0082 0xd4304811f0a9e) (w 0x18c419b859880ff 0x2fc2b6801500e6 0x1040bf860f0a9e 0x60408f80350c12)) (q (w 0x9aa00ac60b0a8e 0x61c33686ed033e 0x150c06a40418196 0xc2c020860d09e2) (w 0x182403f811f080e 0x1060bf860f006a 0x183c020859d00e5 0x47c2a780bf02fe))) (q (q (w 0x17dc00a80350c12 0x1dc0664015802e 0xdc0234035828e 0x1cbc01bc12b0572) (w 0x4ec0f540418df6 0x37400a40478246 0x1932039c8f10202 0xacc0ee407f8036)) (q (w 0x2e4054801481ab 0x103409085b481bb 0x40637f83d307ca 0x2a40b0839f0cbd) (w 0x46e20b87170156 0x40401e83af0685 0x46c3bd80151226 0x5c38686ff0d0e)))) (q (q (q (w 0x101c37f83d307ca 0x245c37f41018812 0x18f208dc409080e 0xac408fc0bd0156) (w 0x1b4441d811b082e 0x101c20486ff07a6 0x9441d883dc8237 0xfec31e8913091e)) (q (w 0xc5c188826f034e 0xf4c41d854d0d0e 0x16d41d783408243 0x1a1c4c6848907ba) (w 0x4dc08d8716826f 0x1bfc00b86d10242 0x47a08dc409080e 0x1bfc19881379262))) (q (q (w 0x4da0a7c409080e 0x46c0a7834700ce 0x1e142da411b8812 0x18f43bd80671176) (w 0x1bfc4ac80b90d0e 0x25da09bc409080e 0x2a415481370202 0x15141e986870622)) (q (w 0x15b420386ff0172 0x22ec21680a28203 0x263438b40a38172 0x256405185b50202) (w 0x28e34384070dfe 0x28e05180b10c81 0xf742da846307f1 0x6fa061c0c30d0e))))) (q (q (q (q (w 0x19438640a38146 0x4de0fc870c8203 0x44c0a7c71700ca 0x249c044832682a7) (w 0xf4c0a7895907c6 0x2d40df81530a8a 0x147c3da887c8113 0x61c1b1886d09da)) (q (w 0x56c0ba8034829f 0xc9c3d0825b0da2 0x36c0898717057e 0x28c32f8715016a) (w 0x12da01ac8ef0112 0xd0a044c33302d6 0x263418883e505da 0x25641e988bb0b6a))) (q (q (w 0x54c198828e82a7 0xf448941538d0e 0x46a0b5c11f0662 0x28c32f80170242) (w 0x1e8436880350c82 0x1c54051865f0572 0xaac061411b91de 0x1c5c061c98d07c6)) (q (w 0xf4c01a80a30236 0x19c08f411b92b2 0x46e051811b02a6 0x47e2a2816b02a5) (w 0x30a090c017026d 0x30e08f895907a6 0x30c090c1210e2d 0xd4051811b023e)))) (q (q (q (w 0x1bfc20381be8147 0xd601a86410146 0x197a051c175064d 0x1ca052c0a50e82) (w 0x35c06640738166 0x10a401540c38116 0x7aa06bc27504f6 0xb8c127827502ae)) (q (w 0xe5c05a411b8f62 0xaa08fc7570da2 0x5b401540a38146 0x5d441c811a826f) (w 0x22c015816f02e6 0x4dc387856b0e1a 0x82c114862300e2 0x51c3438225041e))) (q (q (w 0x5d412080a48057 0xb6406c82750eb2 0xaec0a3802b05e6 0x40425f87c48057) (w 0xac11382f30422 0x2d415d87a10da2 0x1c541f381130e2e 0x1dc051402b823e)) (q (w 0xdfc05a4071828e 0x44c38b808b02b6 0x1dc08f871507ce 0x22c3fc81788117) (w 0x44c38b80710da2 0x1c61f3811f0e2a 0x23fc3f580c100b1 0xeb432f80af0206)))))) (q (q (q (q (q (w 0x1c5408987170d0e 0x60c31183e7023e 0x1b4406c811a80b3 0x894343813d00b2) (w 0x22e2a3815080b3 0xeb432f87f90499 0x44c38b808b0da2 0x8941f3811f0e2a)) (q (w 0x4d409d80590c46 0x1c40918687008e 0xaec3d086d080b3 0x1c5c02c8179028e) (w 0xf9c08f87150226 0x5841bb80c680b3 0x17e408b87f501aa 0x16405a82bb04b6))) (q (q (w 0x1c5408987170056 0x332015c3e7023e 0x1660ba806701ae 0x1c626b81650929) (w 0xf8c10f845d0b69 0x1514098868707be 0x222045c7170226 0x5c0eb408989e2)) (q (w 0x2960ac84f28147 0x198a057c7cf042d 0x52063c7291262 0x26009800f0012) (w 0x3e1df84e70a21 0x247c22b844d0011 0x1ac05f401385aa 0xac37f406380c6)))) (q (q (q (w 0x2fe05b872e80d7 0x22a04cc2930131 0x19aa045c7170b2a 0x22020c64d0082) (w 0x5340674087810e 0x5f2066c0d504ae 0x3a06bc2710222 0x161c01d808d0246)) (q (w 0x150c0b684b30a5a 0x234a007c59d09e2 0x11c3e6403b8a86 0x116c3ff861f0076) (w 0x167420084f10a86 0xbdc27482f48077 0x14bc18f814e81b3 0x3042a283fb07f2))) (q (q (w 0x8440c941018a42 0x40e0b087c50372 0xdb2088c1830d11 0x167427882c1015e) (w 0xbac36e40af878a 0x46e1e38610822f 0x9cc0f7822702bd 0x264496411f8272)) (q (w 0x26609c82430316 0xd6c091c42b0011 0x4c62a283df0262 0x26202fc2bf00bd) (w 0x4e400c87a1055e 0x1c00680148033 0x28436840078022 0x19ac086864c801b))))) (q (q (q (q (w 0x17e099805e8023 0x1c05c80a90ef5 0x23fc28185908133 0x884094856700f6) (w 0xc5c037834b0186 0x36c07282370ef6 0x153c403897707ee 0x220c00383d30a8a)) (q (w 0x25dc14783f680f7 0x28600383d30a8a 0x2943e9407b80f6 0x1c27888ab003e) (w 0x460088716803f 0x31a026c04d00f5 0x404394407b8202 0x1ec00640a58dba))) (q (q (w 0x1c0268131014a 0x5c1fb86710132 0x1341e985451106 0x3fc02f862e801b) (w 0x3ac0fc866080f7 0xfdc06080990022 0x340708017100e 0x4c402683d30a8a)) (q (w 0x1340988121000e 0x3602280a1000e 0x1eba008c0b302fd 0x119c006404d80ee) (w 0xf0c0438096801b 0x25e09a8087827e 0xf0c04383b70011 0x18aa043c13f026a)))) (q (q (q (w 0x25e4678675012e 0x2204cc8b103e5 0x5040b4859d056e 0x29618880088143) (w 0xae43d088750db5 0x1c5433482ff0cd2 0x1c0f540998132 0x31e00382e28187)) (q (w 0x207206dc00710a5 0x1c14b40e1800e 0x40600382c681cb 0xb2086c00706b5) (w 0x1c0ec402d800e 0x276003809c8243 0x35a094c00710d5 0x1c02340d7800e))) (q (q (w 0x3e003800e808f 0x2ba01dc0070075 0x11404c4007800e 0x18e05380628133) (w 0x262057c4310011 0xf7c4e240999062 0x40446141318b2a 0x10d408280a0826f)) (q (w 0x4ee21989388143 0x1b6a079c0f301f5 0x1c5420286970a2a 0x264384813b0b2a) (w 0x4f633484450c96 0x11fc1ca80170c61 0x3ac38a83c50b3a 0x1114334813d0e66)))))))) (q (q (q (q (q (q (w 0x1ccc2208120827b 0x16ac01f4121888a 0xb201fc40500aa 0x18ac09f87e709b2) (w 0x30406480c5007e 0x1bdc05480f301ea 0x4e420284450e56 0x192c0908105119e)) (q (w 0xfe04c8709027a 0x4f401f80a10e29 0x4c436d403f888a 0x264384866906a2) (w 0x22a439940c98c96 0x26438484050192 0xfe3258669007e 0x1c5409d81a51321))) (q (q (w 0x1c5400b8631007e 0x116c3a540c9807e 0x1c542ce80c9072a 0x154001403f807e) (w 0x3d406586da8193 0x101409c88c30202 0x1ccc22087090c96 0x1212079c03f0132)) (q (w 0x1c541e285a3034a 0xfc399844101e6 0x31406a805081e7 0xaec09c840501ea) (w 0x1cac450857100aa 0xfc08280970dee 0x1c7c04c8709080a 0x14632580f3002e)))) (q (q (q (w 0x18ac127802d0fcd 0x1440c289cb0eb2 0x3040548105119e 0x4e443780f50db6) (w 0x192c04c8709080a 0xc44014402d807e 0x1a540d686f91322 0x5041e280b90152)) (q (w 0xa60168715007e 0x49405380b30105 0xfe0588668805b 0x1e52008c0a70021) (w 0x257c06186e9054e 0x43407087b70a52 0x23d41ef85611186 0x110409b40518b2a))) (q (q (w 0xebc3e7812880ab 0x165402880f709ea 0x1ddc2ae87bc80a3 0x20c26a809e8107) (w 0x108412182c305ba 0xa64013898a812f 0x4d41e4802d012a 0x25ca013c62b0286)) (q (w 0x1bdc2238449012e 0x1b6c04c87090e56 0x14439980170e3e 0xb6014804d0af6) (w 0x15ca04ac9730cd1 0x26621082b90ab6 0x26404b83a708e5 0x5c38f872b0dee))))) (q (q (q (q (w 0x9c36d87330842 0x144016809505b2 0xa403b804d0af6 0x17400840278cd2) (w 0x634365822f0c56 0x2c40148669004e 0x4cc01f40278052 0x42013c029004e)) (q (w 0x4c4180402d80b2 0x9e01480b1004e 0x254416a82df0b59 0x9c38a81450b3a) (w 0x18c03940278052 0x193403287208053 0x1bc0338014807f 0x16600b870080a3))) (q (q (w 0x31a02ec4050069 0x18e02584f50f9e 0xcda033c0170c85 0x9a037c34102ce) (w 0x1ce0c8802791de 0x19aa04ac10f0e51 0x34367409781d2 0x27e00687028133)) (q (w 0x1bfa053c00d0e15 0x28433140b3801a 0x286375803708b6 0x1c12045c08b004d) (w 0x6c38b40c3801a 0x3a608586dc81c3 0x3ea079c43d0245 0x1c02017c0f5005e)))) (q (q (q (w 0x11438540f7801a 0x1d603a80868203 0x27c09c87dd0b6d 0x5c44614087804e) (w 0x5dc16c82cd055a 0x21e013809f010e 0x4a085c00d004d 0x22c2ca810b00da)) (q (w 0x9c04f80a7010e 0x1024022803480db 0x102401a8079004e 0x102401a8101004e) (w 0x82036c02700da 0x372010c94109f6 0xdc04b80878112 0x101c0ff81fd012a))) (q (q (w 0x1b6013806d07ce 0x1a043b884970e01 0x1304367408b80fa 0x254036807d0116) (w 0x9a045c0270216 0xbbc12a409584c2 0xc2dd80d90206 0x1c840b084bf0a1a)) (q (w 0x14c4468095002e 0x1cbc37d806d0272 0x42c045870b080e 0xc64070406d804e) (w 0x101c01b809700da 0x22c37d872f0e16 0xe2036c0270216 0x400c403983fe)))))) (q (q (q (q (q (w 0x66013840904c6 0x25a045c1ff0e09 0xdc00c80e900aa 0x1b7c01384090116) (w 0x1b4013810b0036 0xbc06280c880ab 0xbe20380f501f6 0xf1423f83df0119)) (q (w 0x44c00d81490b2e 0x15602a8027001a 0x18b418d802f0b8d 0xa4c00b80750e42) (w 0x4e425180a30066 0x101c01b866b020a 0x9c39786fb014e 0x19aa017c06d00aa))) (q (q (w 0xbc38b80370632 0x29c203872f0df6 0x52017c02700aa 0x24400480b90126) (w 0x3d431680c1027e 0x10405481051362 0x164c20381170272 0x9c053806d005e)) (q (w 0xc64020402f80aa 0x29c203802f0e2e 0x1972017c02700aa 0x27c0438033801a) (w 0x106013802f01d6 0x1cc02ac0d5019d 0x2dc13981ef041a 0x10415d81390426)))) (q (q (q (w 0x107c1424041805e 0x1124101847480db 0x64106805480e7 0x84c05b827303de) (w 0xbc02082bb0272 0x1bc22680a48033 0x8941b686ea8083 0x22e01d866280ab)) (q (w 0x282003c2d9000d 0x2a402880151092 0xda028c08b0172 0x2dc028880b00aa) (w 0x212028c027080e 0x21c32f405580ea 0x14438786e3006e 0x640138407016e))) (q (q (w 0x109c06f4051805e 0x105c10340858012 0x41402a408b832a 0x1fe402ac0cd05ea) (w 0x3f4386848b00e2 0x1b8c01b80170cbe 0x2dc02884a30116 0xaec00c8027080e)) (q (w 0x109c0574037805e 0x14600b80df0c62 0xc44046408b88b6 0x18c4028800f00de) (w 0x26402283c5002e 0x9c15d856d0f42 0x9c00c80370166 0x7e402c400f805e))))) (q (q (q (q (w 0xbc00780450033 0xd62048034806f 0xbac1dc804b0011 0x1662ce845b011e) (w 0xf1402282530c41 0x1fe40f782d280df 0xaec09c821304e6 0x5c07b816103c6)) (q (w 0xdc05980270186 0xde007802f004e 0xf1c33089b90c49 0x7e400b859d0632) (w 0x3c0178027080e 0x1b9c08f408d806e 0xaec01384070e1a 0x3c01781f9002e))) (q (q (w 0xbc05b808d006e 0x3c085863e801f 0x1934043807a805f 0x1f401d86410806) (w 0xde0178027001e 0x5c02886310081 0x9c32083c50036 0x3c01b802f07ce)) (q (w 0x11ac32380548083 0x124033848b00e2 0xaec03d80370c8a 0x104201800f00fe) (w 0xde1318027005e 0xdc31c87f900fd 0xde0078027005e 0xbc00781f900fd)))) (q (q (q (w 0x3c0338027006e 0x3c058814a801f 0x18c3c08336805f 0x1342ce80510692) (w 0x25a01bc077078a 0x22400840418162 0x6c0174011801e 0x3bc007402f804e)) (q (w 0x25b4020402f805e 0xbe013800f005e 0x16a014c029001d 0x3c407f840300be) (w 0xd22024c027001e 0x1441e2878111fa 0x44026804900d6 0x1dc013801b005e))) (q (q (w 0x107c0ea4049801e 0x3c07880ff004a 0xe9c4a940258576 0x2fc01284490e9e) (w 0x3fc201805f123a 0x49c013801b01e2 0x9600781470052 0x94035801b006d)) (q (w 0x3c02480270022 0x1406d802c804b 0x151c002c14700ee 0x44007802501d2) (w 0x12012c027005e 0x9436785470022 0x2c00f005e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1823994134176776196),(2,14361731112),(3,15503990847),(4,14631420108),(5,1876021),(6,1761401),(7,1245237),(9,17181712544),(10,9798992004),(11,229),(12,963839045505818665),(13,16979533911),(14,1040435979809603719),(15,9076838537837564756008),(16,15503843518),(17,468430990793367584),(19,983093),(21,123155570753623),(24,36573806527533659726225415),(25,85770027843612),(26,123153423212569),(28,68177841971254),(29,15503990824),(31,138546787418136),(32,963854441219301404),(33,12281348129),(34,1843415),(35,12483698728),(37,15101190334),(41,3247018792682598375431),(44,1843383),(46,123151275712537),(47,563003285641379869),(50,1876121),(53,123159664861280),(54,123315045764145496264917058),(55,15100198928),(57,31435871776157090915672096),(58,119857304707112),(60,139103322161238),(63,684615321202122776),(64,1843353),(65,20771337609744868921526411569718984733),(66,123709957980364),(69,2064609),(77,436897548205482009),(78,7674566196924947431476),(83,138546787590230),(85,1204276),(86,4612122915975123410969),(89,123153423269974),(90,1253428),(93,1286196),(94,1089588),(99,12819292332),(103,3910993502292410744876),(104,544994385696464934),(105,982950990770654189054752661522),(107,472950223541218124266982146088),(111,15101313244),(112,1008874494372872279),(113,1116978479696379937),(114,139103120883764),(115,15502729255),(116,963870384137904182),(118,8523395609555439640601),(121,16980353230),(123,125352446558294),(127,548888),(130,1794205),(131,138546787024920),(132,1071971074282225837),(133,1761333),(136,855784546460942375),(139,138551283908662),(140,1139536064412590180),(141,1153045209865715728),(142,8412152194057900466201),(148,17181565100),(151,95118829191208),(152,139104865411192),(170,101717106917416),(174,125354594041884),(177,15503843473),(186,100616522227752),(189,136901613223976),(196,15089828501747556081668),(199,10846928735012546469894),(216,603551076054704180),(223,15033368672),(248,563005484933161020),(251,110016824845891427021455428),(252,68726255165481),(254,68177841807427),(277,68722496970784),(278,12282388532),(287,846777897297674292),(292,3468384250457051414553),(302,16979959860),(304,544988887064698905),(318,4612122919274195165209),(330,9297906693159451541556),(346,68725651234845),(361,32038858770779429023350825),(376,6567788573550717616156),(391,178125984538628),(397,468430992873742368),(425,123615912074402260211466265),(426,15053020595190753755202),(430,4612122915974922108945),(435,110621177106760597462433830),(455,807167736690852362737047707654),(458,1117016417478754424),(465,8781663611061588770958),(469,101553347930358699658575888),(476,140752589668557),(495,2072781),(510,3579060193706555678737),(535,68722228437009),(598,544992186539229222),(651,563007134804615245),(672,55528894308381),(693,544996034964398118),(723,8389492795),(734,3350823),(739,1819512527466643500),(751,14942340130748496445506),(753,14610298737421724516418),(831,17614096578918207895151530725131681817),(935,4464548966684452061216),(950,10268082204),(954,136349710483508),(977,55529364168745),(1010,135255903920318),(1023,135255903944891),(1029,68722698199065),(1058,4464548966684787662880),(1061,1135007172124975158),(1085,8389361723),(1094,396339309344661509),(1097,129757875929264),(1099,31435871780665638412476448),(1106,262474421489161483201370275844),(1108,563003286044213277),(1112,136353871356024),(1123,544983387358887961),(1127,136354073288824),(1130,119687567288493311217205314),(1134,68723637747741),(1143,249),(1155,2039992),(1166,4612122917624928198688),(1171,14765670533),(1216,1008906931979452512),(1240,436897545118228497),(1253,48381263290385),(1259,48380457984022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x46007806502b9 0x16013800d0009 0x1972012c0b1001d 0x1408580250a82) (w 0x1c2c013800b0232 0x64002400b8216 0x102005c00b0216 0x6600780270216)) (q (w 0x6400881f90009 0x17c3d1803e8023 0x3c07880ff0572 0x100c008801b000a) (w 0x42c03580270016 0x160078081001e 0x14055400b8176 0x1405d8662801f))) (q (q (w 0x6600280b48023 0x272012c13311b9 0x52013c005027e 0x2f2014c06100d2) (w 0x14116402d800a 0xde002876c805f 0x8fa01fc0050ee9 0x1412e4041800a)) (q (w 0x136002811c8093 0x392028c0050529 0x140d84055800a 0x186002810680b7) (w 0x10a031c00502f5 0x140aa4043800a 0x16002812e80cb 0x190401580b30e29)))) (q (q (q (w 0x19e00c864a8057 0x1a6007802d0029 0xfa00ac32d0029 0x1fc325403f8036) (w 0x1c607486da80d7 0x5c38f81190e41 0x5c00c864280ef 0x5c13080f680f7)) (q (w 0x1f4045870c80fb 0x1ec00b80f70036 0x1ee00b871f0da6 0x15aa03ec00d0c7d) (w 0x6403e407f86ce 0xfc035407d80ce 0x15201fc06100fa 0x4a4079800908c2))) (q (q (w 0x1261ef85950092 0x22c0704055814e 0xf9c038801b04c2 0x1cca01fc03f00aa) (w 0xca01fc03f0092 0x4204805f0016 0x22a019c07d007e 0x2cc01f80558ada)) (q (w 0x22c403440338066 0x18ba043c0330e12 0xde201805f006e 0x2c01b80550055) (w 0xde043803f0002 0x197a02ac40300bd 0x2c13089d70116 0x226203856d0196))))) (q (q (q (q (w 0x16f4302818f00fd 0xd7448e83550bbe 0x101c00080750c3a 0x122c44b81390dae) (w 0x195c09c831b0062 0x12e4203800100be 0x402f8657020a 0x1b42018c089080e)) (q (w 0xdc04480310116 0x21c03d803f0ada 0x1d622488a88063 0x172044c03100cd) (w 0x22401f856d0116 0x135c2bb408d810e 0x7c421082bf0106 0xb7421082bf0107))) (q (q (w 0x23e03a891d11ba 0x38c047808b0e29 0x1ec000800b0cd2 0x3c4395803f0ada) (w 0x21c01886db0112 0x35c0204031811a 0x9dc01e80c7000a 0xbc034817504f6)) (q (w 0xc4002c54700ca 0x92407383f28063 0x4406580ed088a 0x101c06589d7080e) (w 0xbd400386d08023 0x195c425812b00be 0x4436a80710016 0x3420380010062)))) (q (q (q (w 0x1e01b80330036 0x11c084401180ce 0x1ffc00f88cf0012 0xb6422287e50042) (w 0x19a421088dd08e2 0x101409c85430016 0x4427880490e66 0x1c0188727010e)) (q (w 0xc401d87268023 0x1400380110e2a 0x140318906800b 0x1e0248060800b) (w 0x18ba008c2dd0049 0x1f400c864b00aa 0xac00380ff0016 0xa4013400791de))) (q (q (w 0x20400340198792 0x14217811a803f 0x1ac2ce800b0c5e 0x7c47780450c7e) (w 0x26c40024007800e 0x1404d804c803f 0x960038035002e 0x145c1c484470cfd)) (q (w 0x12fc09680ad04fa 0x1b5c36980710cae 0x4026800b004a 0x3400380350a9e) (w 0x275a012c017000a 0x2c32f80cb006a 0x3401286d10dfe 0x5c0264025800e)))))) (q (q (q (q (q (w 0x13c0134029800a 0x32c1fe80f90c56 0x4e408288cf000a 0x1124041402791de) (w 0x108400882bf08e2 0x1ccc48e80270cd2 0x1cac00081390092 0x1c01488ef0e3e)) (q (w 0x17447786db002e 0x6fc01280070052 0x8c2e34001804a 0x211443d800307d6) (w 0xd4c07d806d00ae 0x14c25e80d100e6 0x13406281390456 0x1fa001c017000a))) (q (q (w 0x4600284bf0636 0xc3c3a781f7071d 0x84004836b11aa 0x4439484f10fca) (w 0x17742fe86070306 0x14406981170bb2 0x151c06080c50312 0x2234131803900a6)) (q (w 0x12fc003804d0272 0x142a7800d00ee 0x6c09c80f5002e 0x40038035009a) (w 0xeaa006c017000a 0x1f94004836b00b6 0x13c400e81630be2 0x60c001866306a6)))) (q (q (q (w 0xbc13180c105e2 0x7c30982eb0a8e 0x13402f800b0272 0x3d400b8005000e) (w 0x1c01a8139001a 0xb4c46e40038002 0x8ac21082b51016 0xc37781fd0cb2)) (q (w 0x413181390016 0x5c0028007009a 0x644e586228007 0x1c01a80030152) (w 0x4442564009800a 0xf4449388a51302 0x1c3c2458523079a 0x107421184d31126))) (q (q (w 0xa8415a85a7082e 0x188c1e480cf0aba 0x10bc16c8225044e 0x197c46e888d1016) (w 0x384021822b0012 0xc38687110166 0xbc1318007006a 0xe00b80050002)) (q (w 0x2647781310e65 0x2a400c89b10c55 0x36003800511de 0x108403a81f10bc5) (w 0x31406982bf123a 0x13438f86f70e56 0x5c002813911de 0x34334813901ea))))) (q (q (q (w 0x174004800711de 0x40018007009a 0xc0df8017000a 0xbe4117806e8003) (w 0x1e432e80a7057e 0xe00280450e12 0x195a002c8c70db9 0xee40424009918e)) (q (w 0xbd416c804b08b6 0x6c0028009057e 0x167400981270006 0x52001c8ef0016) (w 0x4541d1800f005a 0x37c1ca804b09ea 0x167400988ef08b6 0x16400080070006))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h96 h100 h106 h108 h116 h120 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1107 85),Z2222,Z3821⟩,⟨(R Z298 u69 69),Z1422,(R Z2483 u108 108),Z3997⟩,⟨(R Z616 u108 108),(R u37 (R u1 Z1677 1) 37),(R u120 Z2888 120),Z4125⟩,⟨Z934,(R u101 Z1938 101),(R Z3207 u122 122),Z934⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2345,Z3908⟩,⟨(R u74 (R u65 Z440 65) 74),(R u21 Z1458 21),(R (R Z2593 u116 116) u122 122),Z4020⟩,⟨(R u79 Z773 79),Z1782,(R u57 Z2928 57),Z4146⟩,⟨Z980,(R u101 Z1999 101),Z3302,Z980⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R u106 Z2374 106),Z3931⟩,⟨Z512,Z1517,Z2700,Z4043⟩,⟨(R u79 Z807 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z3029 121),(R u79 Z807 79)⟩,⟨Z1020,Z2052,Z3519,Z1020⟩⟩,⟨⟨(R u100 Z174 100),(R Z1336 u122 122),(R u127 (R u79 Z2424 79) 127),Z3953⟩,⟨Z548,(R u79 Z1591 79),(R u120 Z2792 120),Z4084⟩,⟨Z898,(R u101 Z1895 101),(R u127 (R u121 Z3132 121) 127),Z898⟩,⟨(R u85 Z1062 85),(R u106 (R u74 Z2152 74) 106),Z3663,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,Z2242,Z3854⟩,⟨(R u79 Z343 79),Z1429,(R Z2487 u108 108),Z4001⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1703 65) 101),(R u120 Z2905 120),Z4130⟩,⟨Z946,(R u37 Z1960 37),(R u127 Z3259 127),Z946⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u32 Z1190 32),Z2358,Z3913⟩,⟨(R u106 (R u74 Z492 74) 106),(R u85 Z1488 85),(R (R Z2618 u59 59) u179 179),Z4026⟩,⟨Z788,(R u100 Z1796 100),(R u121 Z2937 121),Z4152⟩,⟨Z988,Z2026,Z3318,Z988⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),Z2387,Z3935⟩,⟨Z521,Z1533,(R u37 (R u21 Z2720 21) 37),Z4048⟩,⟨Z830,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z3039 121),Z830⟩,⟨Z1036,(R u120 (R u100 Z2056 100) 120),Z3525,Z1036⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 (R u79 Z2428 79) 127),Z3958⟩,⟨(R u79 Z555 79),(R u127 Z1597 127),Z2797,Z4088⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3144 121) 127),Z904⟩,⟨(R u85 Z1069 85),Z2177,Z3689,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),(R u101 Z2311 101),Z3895⟩,⟨Z400,Z1440,Z2541,Z4006⟩,⟨Z721,(R u106 (R u100 Z1749 100) 106),(R u120 Z2909 120),Z4135⟩,⟨Z959,(R u37 Z1972 37),(R u127 Z3263 127),Z959⟩⟩,⟨⟨(R u1 Z91 1),(R Z1205 u56 56),(R u106 Z2366 106),Z3920⟩,⟨(R u106 (R u74 Z498 74) 106),(R u32 Z1504 32),(R Z2641 u116 116),Z4031⟩,⟨Z792,(R u100 Z1800 100),(R u121 Z2941 121),Z4159⟩,⟨Z1001,(R u100 Z2044 100),Z3327,Z1001⟩⟩,⟨⟨Z146,(R u121 Z1277 121),Z2413,Z3942⟩,⟨(R u79 Z539 79),Z1545,(R u101 (R u85 Z2746 85) 101),Z4056⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),(R (R (R Z3099 u108 108) u116 116) u122 122),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1040 u116 116),(R u57 Z2080 57),Z3611,(R Z1040 u116 116)⟩⟩,⟨⟨Z184,Z1384,(R (R Z2458 u64 64) u176 176),Z3983⟩,⟨Z565,(R u32 Z1609 32),(R u127 (R u120 Z2837 120) 127),Z4092⟩,⟨Z923,(R u37 Z1908 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z923⟩,⟨(R u21 Z1078 21),(R (R Z2194 u59 59) u171 171),Z3696,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2332,Z3900⟩,⟨Z405,(R Z1445 u96 96),(R (R Z2588 u116 116) u122 122),Z4012⟩,⟨(R u79 Z764 79),(R u100 Z1754 100),(R u57 Z2924 57),Z4141⟩,⟨Z970,(R u101 Z1995 101),(R u127 (R u120 Z3295 120) 127),Z970⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1221 120),Z2370,Z3924⟩,⟨(R u106 (R u74 Z503 74) 106),(R u32 Z1512 32),Z2649,Z4037⟩,⟨(R u32 Z796 32),(R u100 Z1845 100),(R (R u121 Z2945 121) u122 122),(R u32 Z796 32)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2048 100),Z3500,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z158,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3947⟩,⟨(R u79 Z544 79),Z1553,(R Z2776 u56 56),Z4060⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z3105,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),Z3641,(R u21 Z1057 21)⟩⟩,⟨⟨Z188,Z1390,Z2465,Z3989⟩,⟨(R (R Z590 u28 28) u140 140),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2842 120),Z4098⟩,⟨Z929,(R u101 Z1932 101),Z3198,Z929⟩,⟨(R u21 Z1085 21),(R Z2218 u108 108),Z3810,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1108 85),Z2229,Z3823⟩,⟨(R u79 Z331 79),Z1423,(R Z2484 u108 108),Z3998⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1678 1) 37),(R u120 Z2893 120),Z4126⟩,⟨Z936,Z1957,(R Z3209 u122 122),Z936⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2349,Z3909⟩,⟨(R u74 (R u65 Z441 65) 74),(R u85 Z1475 85),Z2594,Z4021⟩,⟨(R u79 Z774 79),Z1785,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩,⟨Z982,Z2009,(R u120 Z3304 120),Z982⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1239 57),Z2379,Z3932⟩,⟨Z515,Z1518,(R u37 (R u21 Z2710 21) 37),Z4044⟩,⟨(R u79 Z808 79),(R (R u100 Z1866 100) u108 108),(R u127 (R u121 Z3036 121) 127),(R u79 Z808 79)⟩,⟨Z1021,(R u120 Z2053 120),Z3521,Z1021⟩⟩,⟨⟨Z175,Z1341,(R u127 Z2425 127),Z3954⟩,⟨(R u79 Z550 79),(R u127 Z1592 127),(R u120 Z2793 120),Z4085⟩,⟨Z899,(R u101 Z1896 101),(R u121 Z3137 121),Z899⟩,⟨(R u85 Z1064 85),(R u106 (R u74 Z2161 74) 106),Z3665,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),(R u37 Z2278 37),Z3866⟩,⟨(R Z349 u69 69),Z1430,(R u57 Z2490 57),Z4002⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),(R u120 (R Z2906 u116 116) 120),Z4131⟩,⟨Z954,(R u37 Z1961 37),(R u127 Z3260 127),Z954⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u32 Z1193 32),(R u106 Z2361 106),Z3915⟩,⟨(R u106 (R u74 Z495 74) 106),Z1496,(R (R Z2619 u59 59) u179 179),Z4027⟩,⟨(R u32 Z789 32),(R u100 Z1797 100),(R u121 Z2938 121),Z4156⟩,⟨Z989,(R (R Z2034 u36 36) u56 56),Z3321,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),Z2409,Z3937⟩,⟨Z522,Z1536,(R u101 (R u85 Z2736 85) 101),Z4051⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z3040 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1037 u116 116),(R u120 Z2057 120),Z3545,(R Z1037 u116 116)⟩⟩,⟨⟨Z181,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2435,Z3959⟩,⟨(R u79 Z556 79),(R u127 (R u79 Z1598 79) 127),Z2804,Z4089⟩,⟨Z920,Z1905,(R u121 Z3150 121),Z920⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,Z3690,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),(R u101 Z2316 101),Z3896⟩,⟨Z401,(R Z1441 u96 96),(R (R Z2562 u58 58) u178 178),Z4007⟩,⟨(R u79 Z755 79),(R u100 Z1750 100),(R u120 (R Z2910 u116 116) 120),Z4136⟩,⟨Z962,(R u101 Z1985 101),(R u127 Z3291 127),Z962⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1215 120),(R u106 Z2367 106),Z3921⟩,⟨(R u106 (R u74 Z500 74) 106),Z1507,(R Z2642 u116 116),Z4032⟩,⟨(R u32 Z793 32),(R u100 Z1801 100),(R u121 Z2942 121),Z4165⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2045 120),Z3328,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z149,Z1288,(R u127 Z2414 127),Z3943⟩,⟨Z541,Z1546,Z2753,Z4057⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1882 37),(R (R Z3101 u108 108) u122 122),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1041 u116 116),(R u121 (R u106 Z2093 106) 121),Z3613,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z185 100),Z1387,(R (R Z2459 u64 64) u176 176),Z3984⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2839 120),Z4093⟩,⟨Z924,(R u37 Z1910 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z924⟩,⟨(R u21 Z1080 21),(R (R Z2195 u59 59) u171 171),Z3742,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1166 85),Z2333,Z3901⟩,⟨Z406,(R Z1446 u96 96),(R (R Z2589 u116 116) u122 122),Z4014⟩,⟨(R u79 Z770 79),(R u106 Z1755 106),(R u57 Z2925 57),Z4142⟩,⟨Z971,(R u101 Z1996 101),(R u127 Z3296 127),Z971⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1224 120),Z2371,Z3926⟩,⟨(R u106 (R u74 Z504 74) 106),(R u32 Z1513 32),Z2651,Z4040⟩,⟨(R u32 Z797 32),(R u100 Z1848 100),(R u127 (R u121 Z3026 121) 127),(R u32 Z797 32)⟩,⟨Z1016,(R u120 (R u100 Z2049 100) 120),Z3505,Z1016⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u127 (R u79 Z2418 79) 127),Z3948⟩,⟨(R u79 Z545 79),(R u32 Z1554 32),(R Z2777 u56 56),Z4062⟩,⟨Z883,(R u101 Z1891 101),(R u57 Z3111 57),Z883⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3645,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z284,Z1391,Z2470,Z3990⟩,⟨(R (R (R Z591 u10 10) u28 28) u140 140),Z1659,(R u127 Z2849 127),Z4099⟩,⟨Z930,(R u101 Z1933 101),Z3204,Z930⟩,⟨(R u85 Z1103 85),(R Z2219 u108 108),Z3816,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2230,Z3824⟩,⟨(R u79 Z334 79),Z1424,Z2485,Z3999⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1692 65) 101),(R u120 Z2899 120),Z4127⟩,⟨Z943,Z1958,(R Z3210 u122 122),Z943⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R Z2354 u42 42),Z3910⟩,⟨(R u74 Z486 74),(R u85 Z1478 85),(R (R Z2615 u59 59) u179 179),Z4024⟩,⟨(R u79 Z775 79),(R Z1787 u36 36),(R u121 Z2935 121),Z4149⟩,⟨Z983,Z2011,(R u120 Z3307 120),Z983⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2382,Z3933⟩,⟨Z516,Z1519,(R u37 (R u21 Z2716 21) 37),Z4045⟩,⟨(R u79 Z810 79),(R (R u100 Z1867 100) u116 116),(R u127 (R u121 Z3037 121) 127),(R u79 Z810 79)⟩,⟨Z1027,(R u120 (R u100 Z2054 100) 120),Z3522,Z1027⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3955⟩,⟨(R u79 Z551 79),(R u127 (R u79 Z1595 79) 127),(R u120 Z2794 120),Z4086⟩,⟨Z901,(R u101 Z1898 101),(R u121 Z3138 121),Z901⟩,⟨(R u85 Z1066 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3668,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R u101 Z2304 101),Z3868⟩,⟨Z353,Z1434,(R u121 Z2516 121),Z4003⟩,⟨Z671,Z1712,(R u120 (R Z2907 u116 116) 120),Z4133⟩,⟨Z956,(R u37 Z1969 37),(R u127 Z3261 127),Z956⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1196 32),(R u106 Z2362 106),Z3916⟩,⟨(R u74 Z496 74),Z1500,(R (R Z2620 u59 59) u179 179),Z4028⟩,⟨Z790,(R u100 Z1798 100),(R u121 Z2939 121),Z4157⟩,⟨Z990,(R u100 Z2042 100),Z3322,Z990⟩⟩,⟨⟨Z139,(R u121 Z1268 121),(R u127 Z2411 127),Z3938⟩,⟨Z528,Z1543,(R u101 (R u85 Z2742 85) 101),Z4052⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1876 37),(R u121 Z3041 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1038 u116 116),Z2064,Z3546,(R Z1038 u116 116)⟩⟩,⟨⟨(R u100 Z182 100),Z1369,Z2437,Z3981⟩,⟨(R u79 Z557 79),(R u127 (R u79 Z1599 79) 127),Z2806,Z4090⟩,⟨Z921,(R u37 Z1906 37),Z3158,Z921⟩,⟨Z1076,(R (R Z2191 u59 59) u171 171),Z3691,Z1076⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1144 21),Z2325,Z3898⟩,⟨Z402,(R Z1442 u96 96),(R (R Z2563 u58 58) u178 178),Z4008⟩,⟨(R u79 Z758 79),(R u106 (R u100 Z1752 100) 106),(R u120 (R Z2911 u116 116) 120),Z4138⟩,⟨Z967,(R u101 Z1986 101),(R u127 (R u120 Z3292 120) 127),Z967⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1218 120),(R u106 Z2368 106),Z3922⟩,⟨(R u106 (R u74 Z501 74) 106),Z1510,(R Z2644 u116 116),Z4034⟩,⟨(R u32 Z794 32),Z1808,(R u121 Z2943 121),(R u32 Z794 32)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2046,Z3351,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z152,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3944⟩,⟨Z542,(R Z1547 u96 96),Z2770,Z4058⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u108 108) u116 116) u122 122),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1050 21),(R u121 (R u106 Z2096 106) 121),Z3635,(R u21 Z1050 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1388,(R (R Z2460 u64 64) u176 176),Z3985⟩,⟨(R (R (R Z588 u10 10) u28 28) u140 140),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u127 (R u120 Z2840 120) 127),Z4094⟩,⟨Z925,(R u37 Z1911 37),(R (R Z3183 u58 58) u190 190),Z925⟩,⟨(R u21 Z1081 21),Z2214,Z3746,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1167 85),Z2339,Z3902⟩,⟨(R u74 (R u65 Z434 65) 74),Z1447,(R (R Z2591 u116 116) u122 122),Z4017⟩,⟨(R u79 Z771 79),(R u106 Z1758 106),(R u57 Z2926 57),Z4143⟩,⟨Z972,(R u101 Z1997 101),(R u127 (R u120 Z3298 120) 127),Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1227 120),(R u106 Z2372 106),Z3927⟩,⟨(R u106 (R u74 Z505 74) 106),(R u32 Z1515 32),Z2656,Z4041⟩,⟨(R u79 Z804 79),(R u100 Z1851 100),(R u121 Z3027 121),(R u79 Z804 79)⟩,⟨Z1017,(R u100 Z2050 100),Z3506,Z1017⟩⟩,⟨⟨Z172,(R u74 Z1328 74),(R u127 Z2420 127),Z3951⟩,⟨Z546,(R u32 Z1558 32),(R u120 Z2790 120),Z4063⟩,⟨Z894,(R u101 Z1892 101),(R u57 Z3112 57),Z894⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3651,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,Z1392,Z2477,Z3991⟩,⟨(R u74 Z603 74),(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127),Z4100⟩,⟨Z932,(R u101 Z1934 101),(R Z3205 u122 122),Z932⟩,⟨(R u85 Z1104 85),(R Z2220 u108 108),Z3817,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),Z2233,Z3825⟩,⟨(R u79 Z335 79),Z1428,(R Z2486 u108 108),Z4000⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),(R u120 Z2901 120),Z4128⟩,⟨Z945,(R u37 Z1959 37),(R u127 Z3258 127),Z945⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1187 32),(R u106 Z2356 106),Z3911⟩,⟨(R u106 (R u74 Z489 74) 106),(R u85 Z1481 85),(R (R Z2616 u59 59) u179 179),Z4025⟩,⟨Z777,(R Z1788 u36 36),(R u121 Z2936 121),Z4151⟩,⟨Z985,Z2020,Z3317,Z985⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2383,Z3934⟩,⟨Z520,Z1532,(R u37 (R u21 Z2719 21) 37),Z4047⟩,⟨(R u79 Z812 79),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u127 (R u121 Z3038 121) 127),(R u79 Z812 79)⟩,⟨Z1029,(R u100 Z2055 100),Z3524,Z1029⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u127 (R u79 Z2427 79) 127),Z3956⟩,⟨Z554,(R u79 Z1596 79),(R u120 Z2795 120),Z4087⟩,⟨Z903,(R u101 Z1901 101),(R u127 (R u121 Z3143 121) 127),Z903⟩,⟨(R u85 Z1068 85),Z2170,Z3670,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R u101 Z2310 101),Z3870⟩,⟨Z372,Z1435,Z2537,Z4004⟩,⟨(R u74 Z709 74),(R (R Z1734 u36 36) u42 42),(R u120 (R Z2908 u116 116) 120),Z4134⟩,⟨Z957,(R u37 Z1970 37),(R u127 Z3262 127),Z957⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1199 32),Z2365,Z3918⟩,⟨(R u74 Z497 74),(R u32 Z1501 32),Z2640,Z4029⟩,⟨(R u32 Z791 32),(R u100 Z1799 100),(R u121 Z2940 121),Z4158⟩,⟨Z992,(R u120 (R u100 Z2043 100) 120),Z3325,Z992⟩⟩,⟨⟨Z141,(R u121 Z1274 121),(R u79 Z2412 79),Z3941⟩,⟨Z532,Z1544,(R u101 (R u85 Z2745 85) 101),Z4055⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1878 37),Z3052,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1039 u116 116),(R u57 Z2076 57),Z3610,(R Z1039 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),Z1373,Z2439,Z3982⟩,⟨Z558,(R u32 Z1608 32),(R (R Z2830 u56 56) u63 63),Z4091⟩,⟨Z922,(R u37 Z1907 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z922⟩,⟨(R u21 Z1077 21),(R (R Z2193 u59 59) u171 171),Z3694,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),Z2329,Z3899⟩,⟨Z404,(R Z1443 u96 96),(R (R Z2565 u58 58) u178 178),Z4011⟩,⟨(R u79 Z763 79),(R u106 (R u100 Z1753 100) 106),(R u57 Z2923 57),Z4139⟩,⟨Z969,(R u101 Z1987 101),(R u127 Z3293 127),Z969⟩⟩,⟨⟨(R u1 Z103 1),Z1220,Z2369,Z3923⟩,⟨(R u74 Z502 74),(R u32 Z1511 32),(R Z2645 u116 116),Z4036⟩,⟨Z795,Z1817,(R u121 Z2944 121),Z795⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2047 120),Z3488,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z155,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u127 Z2416 127),Z3945⟩,⟨(R u79 Z543 79),(R Z1550 u96 96),Z2771,Z4059⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R (R Z3104 u108 108) u116 116) u122 122),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1052 21),(R u121 (R u106 Z2100 106) 121),Z3637,(R u21 Z1052 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1389,(R (R Z2461 u64 64) u176 176),Z3986⟩,⟨(R (R (R Z589 u10 10) u28 28) u140 140),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u127 (R u120 Z2841 120) 127),Z4097⟩,⟨Z927,(R u37 Z1913 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z927⟩,⟨(R u21 Z1083 21),(R Z2217 u108 108),Z3756,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u85 Z1170 85),Z2343,Z3905⟩,⟨(R u74 (R u65 Z437 65) 74),(R u21 Z1449 21),(R Z2592 u122 122),Z4018⟩,⟨(R u79 Z772 79),Z1765,(R u57 Z2927 57),Z4145⟩,⟨Z979,(R u101 Z1998 101),(R u120 Z3301 120),Z979⟩⟩,⟨⟨(R u65 Z117 65),(R Z1229 u96 96),(R u106 Z2373 106),Z3930⟩,⟨(R u74 Z506 74),(R u32 Z1516 32),Z2662,Z4042⟩,⟨(R u79 Z805 79),(R u100 Z1857 100),(R u121 Z3028 121),(R u79 Z805 79)⟩,⟨Z1018,(R u120 Z2051 120),Z3517,Z1018⟩⟩,⟨⟨Z173,(R u74 Z1331 74),(R u79 Z2421 79),Z3952⟩,⟨Z547,(R (R Z1579 u15 15) u63 63),(R u120 Z2791 120),Z4083⟩,⟨Z897,(R u101 Z1894 101),(R Z3129 u63 63),Z897⟩,⟨(R u85 Z1061 85),(R u106 (R u74 Z2150 74) 106),Z3661,(R u85 Z1061 85)⟩⟩,⟨⟨Z288,Z1393,(R Z2482 u108 108),Z3992⟩,⟨(R u74 Z605 74),(R u37 (R u1 Z1672 1) 37),(R u120 Z2887 120),Z4124⟩,⟨Z933,(R u101 Z1937 101),(R Z3206 u122 122),Z933⟩,⟨(R u85 Z1106 85),(R Z2221 u108 108),Z3820,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
