import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2611282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 1925293) (lf 360328107062231048) (lf 16712016073)) (node (node (lf 11342520453) (lf 13422649416) (lf 11342520453) (lf 11342520453)) (lf 11879653521) (lf 16040845519) (lf 1126034062429536434)) (node (lf 10738630792) (lf 35738222026805) (lf 14899929298) (lf 3326217)) (node (lf 11342749829) (lf 106115557105825) (lf 140202699579599) (lf 3309933))) (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 745551) (lf 1941709)) (node (node (lf 11745239183) (lf 139652339056726) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 123709085556937) (lf 1007675)) (node (lf 6241624097) (lf 106115557187765) (lf 16846119067) (lf 3162411)) (node (lf 88859811120685952352403462) (lf 1859779) (lf 1013431976714698912) (lf 9664225296))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 7315529805) (lf 9372022478413690945710)) (node (lf 1204243) (lf 1098981675319459988) (lf 102157552558725185994768402) (lf 69826438225983)) (node (lf 6510092321) (lf 11732696719070832541742) (lf 6241820749) (lf 3178821)) (node (lf 26940786663461) (lf 14295801989) (lf 1892455) (lf 12885426211))) (node (node (node (lf 891803995215036551) (lf 15033172035) (lf 891803995215036551) (lf 891803995215036551)) (lf 26941055115281) (lf 5436465223) (lf 1007699)) (node (lf 5704687637) (lf 4228358203) (lf 117112149942421) (lf 141304358772929)) (node (lf 1351843) (lf 17114325167) (lf 69825364418639) (lf 3211601)) (node (lf 128104984289447) (lf 127007486189767) (lf 1071983720075411622) (lf 876579)))) (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (lf 1925307) (lf 114912455614661) (lf 15638012073)) (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 3691421747) (lf 53331750412361) (lf 2007253)) (node (lf 1310856) (lf 4094124085) (lf 6376104027) (lf 3227927)) (node (lf 6641602578041397330052) (lf 1153027620231151776) (lf 9371954918371161194702) (lf 3285391))) (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 1679555) (lf 1957999)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 32988906012708) (lf 14027432081) (lf 17114816699)) (node (lf 12819112091) (lf 103916332548268) (lf 6510321755) (lf 3309867)) (node (lf 100616656707719) (lf 46734143692805) (lf 1153045214430625952) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 123158187999296) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 7315628109) (lf 17248936145)) (node (lf 3422740499) (lf 30239992635415) (lf 14698602707) (lf 69826371108926)) (node (lf 1843361) (lf 106115691372719) (lf 123709890928845) (lf 3342661)) (node (lf 57727649128487) (lf 56630151028807) (lf 61029808136231) (lf 1335363))) (node (node (node (lf 40134925950983) (lf 876611) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783081) (lf 7449731143) (lf 679987)) (node (lf 14295408787) (lf 8254906427) (lf 1098995421161226388) (lf 1157564758855778496)) (node (lf 1351717) (lf 35738356260897) (lf 123710025195735) (lf 3211615)) (node (lf 8560081976655523119240) (lf 127008023109831) (lf 57731273269289) (lf 16643981347)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 8560226109437932765320) (lf 876643)) (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691405331) (lf 53331750363153) (lf 140754200461544)) (node (lf 14698111123) (lf 4362575925) (lf 4501428942933745877018) (lf 3195173)) (node (lf 56628003282983) (lf 1597507) (lf 53332622934096) (lf 3187075))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 1794255) (lf 13503584176538449985582)) (node (node (lf 44533509529617) (lf 136354877866086) (lf 44533509529617) (lf 44533509529617)) (lf 32988905898004) (lf 15101206673) (lf 7315628093)) (node (lf 104464343318670) (lf 69823350956091) (lf 761947) (lf 3309875)) (node (lf 127005338427527) (lf 13758963909) (lf 15637979301) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 14832738501) (lf 17248886961)) (node (lf 14161240211) (lf 30239925518358) (lf 1744981) (lf 1153061709118423230)) (node (lf 12953329809) (lf 140200686117039) (lf 123160135106764) (lf 3260743)) (node (lf 216195324652584968) (lf 56629748359175) (lf 495453140528185382) (lf 14227767331))) (node (node (node (lf 9740205138888510980100) (lf 16643981379) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702673) (lf 4058707078566841466894) (lf 2007251)) (node (lf 14295670933) (lf 12685107355) (lf 52232641470487) (lf 3227907)) (node (lf 29140078338053) (lf 35738289143840) (lf 140202833862871) (lf 3342687)) (node (lf 385069) (lf 8486430125394151096454) (lf 15638257865) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 647245) (lf 1925347)) (node (node (lf 112711552835717) (lf 126458199326806) (lf 112711552835717) (lf 112711552835717)) (lf 12148170899) (lf 14027448521) (lf 17181909224)) (node (lf 4093861909) (lf 4094074925) (lf 14832853147) (lf 3326245)) (node (lf 56628540203047) (lf 811075) (lf 123710025212113) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 15772074038) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 1053962173398220994) (lf 17114718415)) (node (node (lf 7674566190327676371080) (lf 17046683755) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1098981675319574692) (lf 6107603027) (lf 67077457805372)) (node (lf 122058542629006) (lf 69823216705591) (lf 6510321741) (lf 3277119)) (node (lf 8486285992611741450374) (lf 13490495621) (lf 1062977070576468132) (lf 12080021539))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 14832738445) (lf 1153052362329948336)) (node (lf 5704425491) (lf 12282380454) (lf 46734747664404) (lf 141304358969569)) (node (lf 303139) (lf 17114325179) (lf 53332690001999) (lf 3244363)) (node (lf 468400752277356552) (lf 98530627489893313900199942) (lf 1071984270166999238) (lf 15033172003))) (node (node (node (lf 11342520455) (lf 116561655005256) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 14027448463) (lf 2056371)) (node (lf 47832446984199) (lf 12550824091) (lf 47834259308566) (lf 3326211)) (node (lf 95119098552453) (lf 141300197744829) (lf 17114603743) (lf 3309923)) (node (lf 10994736881380318609442) (lf 57729259987013) (lf 128108608430249) (lf 13087604776))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 1532079) (lf 468414498119122952) (lf 16712016041)) (node (node (lf 13490004101) (lf 15772221512) (lf 13490004101) (lf 13490004101)) (lf 12953460881) (lf 14966972559) (lf 2040053)) (node (lf 10738630792) (lf 4362575931) (lf 14430126278) (lf 3178765)) (node (lf 12148121765) (lf 141300197728433) (lf 14967038159) (lf 3342701))) (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 876635) (lf 1941677)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 33538661834773) (lf 14027432137) (lf 8523833435)) (node (lf 4093812749) (lf 106115557138605) (lf 9224371956933029675162) (lf 3195179)) (node (lf 100617059377319) (lf 1613893) (lf 1153045214564941984) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 109964048269376) (lf 13221798021) (lf 13221798021)) (lf 4058562945784431820814) (lf 6241755205) (lf 17248936173)) (node (lf 1543675923) (lf 1499191) (lf 14430150867) (lf 69827176546398)) (node (lf 53330676293649) (lf 106115691405495) (lf 761941) (lf 3195205)) (node (lf 22542605918217) (lf 7822338331541218279556) (lf 61029942616135) (lf 12886237248))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 6376005711) (lf 1007667)) (node (lf 46732801122309) (lf 4094124083) (lf 1098999269653364932) (lf 17249018081)) (node (lf 1368227) (lf 9371810785588751548590) (lf 12913153249393756520526) (lf 3293521)) (node (lf 128104447402121) (lf 127008023060679) (lf 1908841) (lf 1925155)))) (node (node (node (node (lf 286727) (lf 139649252048936) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 128106595147973) (lf 1925227)) (node (node (lf 13490266249) (lf 123159530176596) (lf 13490266249) (lf 13490266249)) (lf 3959857203) (lf 53331750412305) (lf 2007221)) (node (lf 10738630792) (lf 499771) (lf 8255152219) (lf 3277079)) (node (lf 1368103) (lf 9445602264933595480224) (lf 1843297) (lf 3309935))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 1794253) (lf 69826438291535)) (node (node (lf 44533509398541) (lf 139653010145376) (lf 44533509398541) (lf 44533509398541)) (lf 32988906012692) (lf 15101206729) (lf 16846119099)) (node (lf 12819112079) (lf 105565801316524) (lf 6510321755) (lf 3326251)) (node (lf 127005875314855) (lf 11953832472922519257092) (lf 1859683) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 14027432133) (lf 17248936113)) (node (lf 10403094675) (lf 34638307581975) (lf 14430134419) (lf 141304358756543)) (node (lf 12953329809) (lf 12953575607) (lf 123160135155924) (lf 3162439)) (node (lf 26940786647049) (lf 43435608825863) (lf 495453140528414790) (lf 1597603))) (node (node (node (lf 40134925950981) (lf 1925187) (lf 40134925950981) (lf 40134925950981)) (lf 11879702697) (lf 5302181903) (lf 67076786634802)) (node (lf 117110136283283) (lf 4501284810151336230938) (lf 9003002017000365523092) (lf 3162371)) (node (lf 29140078370853) (lf 35738356162593) (lf 140202833862875) (lf 3277151)) (node (lf 1044928033423917192) (lf 118211393151111) (lf 66527500509225) (lf 16644333688)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1044945627757707400) (lf 1007723)) (node (node (lf 95117487743109) (lf 136353669906516) (lf 95117487743109) (lf 95117487743109)) (lf 92484965266054652776169490) (lf 12396576851988690042896) (lf 140754200461544)) (node (lf 14698373275) (lf 4362575917) (lf 14967087323) (lf 3227941)) (node (lf 30239321546759) (lf 565315) (lf 53332622934048) (lf 3219847))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 1925327) (lf 17114718439)) (node (node (lf 1771031555610981269512) (lf 139653412798566) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 99517816152213) (lf 8265082710607389065360) (lf 8188166236)) (node (lf 122056529363086) (lf 35738356211759) (lf 53332555767885) (lf 3162431)) (node (lf 127005875298439) (lf 112713432342661) (lf 15906414757) (lf 139647641436176))) (node (node (node (lf 4765048839) (lf 139650862661696) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 15906480325) (lf 1153052362330144976)) (node (lf 945853788618653843) (lf 34088551759894) (lf 51132995510293) (lf 1153061708313116862)) (node (lf 15100813457) (lf 17114341567) (lf 1826911) (lf 3342663)) (node (lf 468400752277372964) (lf 56630687948871) (lf 495452590436827174) (lf 14228414548))) (node (node (node (lf 9731907719) (lf 16644595832) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 14027448519) (lf 2007219)) (node (lf 117110136283269) (lf 16845873339) (lf 52232641372183) (lf 3252619)) (node (lf 10773096719422698307588) (lf 35738289045536) (lf 15101321431) (lf 3162467)) (node (lf 483373) (lf 8486466157489704943750) (lf 15638257833) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 630851) (lf 2056427)) (node (node (lf 112161729912964) (lf 14362173526) (lf 112161729912964) (lf 112161729912964)) (lf 12550856883) (lf 15101206735) (lf 2056315)) (node (lf 6241345557) (lf 4094074925) (lf 16846151899) (lf 3211559)) (node (lf 56628540137479) (lf 1614019) (lf 141302345474257) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 1679437) (lf 17114718383)) (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574676) (lf 5704933395) (lf 7248511036)) (node (lf 1318945) (lf 69823216672815) (lf 6510321741) (lf 3309887)) (node (lf 8486322021408760414342) (lf 14295867589) (lf 1099005867595432100) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 26941189333009) (lf 15906480269) (lf 1153052362061512880)) (node (lf 46732801122323) (lf 12752183462) (lf 414377900465750036) (lf 141304358969537)) (node (lf 319523) (lf 12819292335) (lf 69825498701911) (lf 3293515)) (node (lf 97318121824421) (lf 98531217785703672605851654) (lf 1071984270166999206) (lf 15033720928))) (node (node (node (lf 13490004103) (lf 117661166649416) (lf 13490004103) (lf 13490004103)) (lf 11879686289) (lf 14966972615) (lf 1859795)) (node (lf 1252030384766599174) (lf 16845856923) (lf 51682885550102) (lf 3350935)) (node (lf 11611218085) (lf 106115691323553) (lf 140202699612375) (lf 3342691)) (node (lf 1433773) (lf 40136939708425) (lf 2040041) (lf 109962437656616))))) (node (node (node (node (node (lf 286725) (lf 11275165736) (lf 286725) (lf 286725)) (lf 1925295) (lf 468418346611163144) (lf 15638012073)) (node (node (lf 11342585993) (lf 136352864600136) (lf 11342585993) (lf 11342585993)) (lf 7084346957107568115856) (lf 16040714383) (lf 16712114389)) (node (lf 1310868) (lf 4362575931) (lf 14899929286) (lf 3277077)) (node (lf 11611185285) (lf 869299194305052832) (lf 17114587351) (lf 3211631))) (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 13892706439) (lf 15033262176) (lf 13892706439) (lf 13892706439)) (lf 29140480991253) (lf 15101206733) (lf 8523833403)) (node (lf 6241624085) (lf 105565801365684) (lf 1810525) (lf 3244331)) (node (lf 96218610196615) (lf 46734412161093) (lf 9445746397716005126304) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 7315497029) (lf 16040960209)) (node (lf 3422724115) (lf 34638307680295) (lf 14698586323) (lf 69827176546366)) (node (lf 1319057) (lf 12953575611) (lf 761933) (lf 3227973)) (node (lf 57727112241189) (lf 1630279) (lf 61029808365639) (lf 548899))) (node (node (node (lf 22541129293831) (lf 15435874371) (lf 22541129293831) (lf 22541129293831)) (lf 35737416572945) (lf 7449747535) (lf 811091)) (node (lf 10182981059645083369476) (lf 4228341811) (lf 990909030104334484) (lf 17249018049)) (node (lf 1466531) (lf 1581121) (lf 12913288357932669026382) (lf 3227987)) (node (lf 792726454291169416) (lf 118210990497927) (lf 66527500755017) (lf 1335403)))) (node (node (node (node (lf 548871) (lf 100067638165556) (lf 548871) (lf 548871)) (lf 1417261) (lf 1044949476249747652) (lf 893035)) (node (node (lf 7379454313395251101828) (lf 126458065109076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3557187603) (lf 53331750395977) (lf 16443416757)) (node (lf 1269787) (lf 35738221977645) (lf 6376087635) (lf 3326231)) (node (lf 30239724216359) (lf 1153027620231053472) (lf 53332690051153) (lf 3342703))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 1925325) (lf 69826438291503)) (node (node (lf 26940249612297) (lf 15435915366) (lf 26940249612297) (lf 26940249612297)) (lf 29140413874196) (lf 123709085524113) (lf 1144052309766652090)) (node (lf 14966841505) (lf 1564735) (lf 6241869909) (lf 3178801)) (node (lf 127004935774343) (lf 11953868503918561476612) (lf 13060772241828601151522) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 14832771277) (lf 16040730801)) (node (lf 12013707411) (lf 34088551858214) (lf 14698569875) (lf 1153061709118554334)) (node (lf 15100813457) (lf 140200686117047) (lf 123160135155916) (lf 3211591)) (node (lf 57727649128485) (lf 56630687899719) (lf 495453140528414758) (lf 13422362659))) (node (node (node (lf 40134926016521) (lf 1597547) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 7449862223) (lf 2056437)) (node (lf 12147925125) (lf 12819341499) (lf 1098999269653250196) (lf 3187075)) (node (lf 24741763391493) (lf 35738221944865) (lf 15101321435) (lf 3293535)) (node (lf 1044931881915957384) (lf 127008023044231) (lf 1908967) (lf 17046683683)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1044949476249747592) (lf 1941739)) (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 12282405043) (lf 12396644407632502292496) (lf 17181909236)) (node (lf 119859250946194) (lf 4362575917) (lf 14832853203) (lf 3260709)) (node (lf 56628540153895) (lf 581699) (lf 53332622835744) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 1794243) (lf 16040911055)) (node (node (lf 114908697059465) (lf 16643981419) (lf 114908697059465) (lf 114908697059465)) (lf 134702322458773) (lf 1728595) (lf 8188166204)) (node (lf 122058542678170) (lf 69823350956087) (lf 6510321749) (lf 3211583)) (node (lf 6715398561535624495238) (lf 14295834821) (lf 1099008067021586628) (lf 11274616867))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 13758931085) (lf 1153052362330144944)) (node (lf 1220629) (lf 104465887019174) (lf 50583239802948) (lf 1148555359906676926)) (node (lf 15101075617) (lf 12819325111) (lf 53332690034775) (lf 3162443)) (node (lf 468396903785332744) (lf 56630151012359) (lf 128108608413863) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 17046683715) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 14966989007) (lf 2056419)) (node (lf 954862087049461892) (lf 12819325083) (lf 51682885648454) (lf 3260675)) (node (lf 10773132750418740527108) (lf 35738154827808) (lf 140202833862863) (lf 3195235)) (node (lf 385059) (lf 1646665) (lf 15638257865) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 745549) (lf 1941613)) (node (node (lf 9731956871) (lf 15772336214) (lf 9731956871) (lf 9731956871)) (lf 12282388627) (lf 123709085573265) (lf 1040507)) (node (lf 4093911061) (lf 499765) (lf 14967070875) (lf 3309863)) (node (lf 88858040197222780681601030) (lf 1630403) (lf 123709890896033) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 5436448837) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098977826827436180) (lf 6107619411) (lf 2089087)) (node (lf 4362346513) (lf 11732417495893935570990) (lf 794717) (lf 3326271)) (node (lf 8486322024707295297670) (lf 117111747289221) (lf 1099008066618687652) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 8707854109071898083468) (lf 1153051262549885104)) (node (lf 3556941829) (lf 104465887019174) (lf 50583239688212) (lf 17249067233)) (node (lf 417827) (lf 140200551833775) (lf 69825498701903) (lf 3342667)) (node (lf 92919941079177) (lf 98531217821735768159698950) (lf 1044962122311188646) (lf 15435874339))) (node (node (node (lf 110512261111943) (lf 123158724870216) (lf 110512261111943) (lf 110512261111943)) (lf 106114751733905) (lf 16040714439) (lf 1859763)) (node (lf 1252047976952643590) (lf 9224227824150620029082) (lf 122609976631495) (lf 3178761)) (node (lf 99517145063557) (lf 141300197744817) (lf 14967070935) (lf 3178861)) (node (lf 1417379) (lf 44535120437257) (lf 1908937) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 15771959336) (lf 548869) (lf 548869)) (lf 1532067) (lf 468418346611146760) (lf 16712016073)) (node (node (lf 13490069641) (lf 139651399532616) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 1712209) (lf 16712114357)) (node (lf 1212552) (lf 4094124085) (lf 122060220809414) (lf 3211543)) (node (lf 12148056197) (lf 1153027620231151792) (lf 17114587343) (lf 3244399))) (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 1695949) (lf 15906480301)) (node (node (lf 927837190414786694) (lf 15772418144) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 123709085556881) (lf 17114816731)) (node (lf 414364153214615564) (lf 105565801365676) (lf 53332555817045) (lf 3260715)) (node (lf 127005338443943) (lf 42336097181701) (lf 1153045214564843680) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 5167947789) (lf 17248936169)) (node (lf 5570207763) (lf 34638307680279) (lf 14295916691) (lf 69827176415294)) (node (lf 1581217) (lf 140200686117051) (lf 123709890978005) (lf 3293509)) (node (lf 26940786663433) (lf 47834058006599) (lf 61029808365607) (lf 1597475))) (node (node (node (lf 40133315338247) (lf 15436636262) (lf 40133315338247) (lf 40133315338247)) (lf 11215908654132681342992) (lf 6375989319) (lf 811059)) (node (lf 12147925139) (lf 4228341787) (lf 1098999269653364884) (lf 17248821441)) (node (lf 1859747) (lf 35738356260913) (lf 12913288357382577635406) (lf 3277139)) (node (lf 1044931881915957412) (lf 127007083520135) (lf 66527500754985) (lf 1925283)))) (node (node (node (node (lf 286739) (lf 105565196386356) (lf 286739) (lf 286739)) (lf 3288703013) (lf 936859236700815496) (lf 909419)) (node (node (lf 1155085) (lf 14227955796) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 53331750395921) (lf 2039929)) (node (lf 12550627475) (lf 4362575925) (lf 8255168603) (lf 3178789)) (node (lf 25841275035655) (lf 1153027620096835744) (lf 53332689952801) (lf 3252619))) (node (node (node (lf 4630683653) (lf 116560447045686) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 1695939) (lf 13503516619794991923246)) (node (node (lf 44533509398537) (lf 15772467302) (lf 44533509398537) (lf 44533509398537)) (lf 270245118056103956) (lf 14027399313) (lf 8255283293)) (node (lf 14966546575) (lf 35738356244535) (lf 6241869909) (lf 3277107)) (node (lf 127005875364007) (lf 117111747322053) (lf 1892579) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 15906513101) (lf 17248919761)) (node (lf 14161191059) (lf 34088551858198) (lf 8043744303020015894674) (lf 1153061709118554302)) (node (lf 15101075617) (lf 12953575599) (lf 121510666338508) (lf 3227975)) (node (lf 57727112224777) (lf 47833655336967) (lf 468430992672604198) (lf 13423108168))) (node (node (node (lf 9740061023700435124228) (lf 1925315) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12953460911) (lf 7449731087) (lf 2007267)) (node (lf 14295408773) (lf 12685107379) (lf 1761367) (lf 3195139)) (node (lf 29139809902597) (lf 35738289143856) (lf 123710025162959) (lf 3318163)) (node (lf 1044931881915941000) (lf 7896134315035445444742) (lf 16712016103) (lf 17046986878)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 1044949476249731208) (lf 1958123)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 12550840499) (lf 123709085573321) (lf 16712106216)) (node (lf 4093911067) (lf 532541) (lf 16846135515) (lf 3309861)) (node (lf 56627600613383) (lf 680003) (lf 53332488618016) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 1925339) (lf 16040911023)) (node (node (lf 6493974569610265067656) (lf 16644923512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 5839167571) (lf 8188035132)) (node (lf 122058542678158) (lf 69823350956079) (lf 6510321749) (lf 3244351)) (node (lf 8486322024707362447522) (lf 117111478853765) (lf 1099008067021586596) (lf 11275624488))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 15906611405) (lf 1071986469257216176)) (node (lf 3556941843) (lf 12752183474) (lf 50583239802900) (lf 17249067257)) (node (lf 1335331) (lf 140200551866551) (lf 69825498701915) (lf 3195211)) (node (lf 468400752277372936) (lf 56630687883271) (lf 131407143297191) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 17047249022) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766673) (lf 16040730831) (lf 2056403)) (node (lf 47832446984211) (lf 16845889723) (lf 51682885648406) (lf 3293443)) (node (lf 99517413531813) (lf 106115691421873) (lf 15101321423) (lf 3228003)) (node (lf 876603) (lf 44535120453701) (lf 15638257833) (lf 11274838056)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 647235) (lf 1639370194860736556)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 14027448465) (lf 1007707)) (node (lf 6241394709) (lf 499757) (lf 14698569883) (lf 3326247)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 1153045214564942032) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 6241787981) (lf 140203773452463)) (node (lf 7674638256168252833928) (lf 9002857884217955877012) (lf 5839151123) (lf 69827243532351)) (node (lf 6509830161) (lf 11732696719620923932718) (lf 6241820749) (lf 3350935)) (node (lf 1384489) (lf 13758931077) (lf 1099008067021340836) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 35737416605737) (lf 1695823) (lf 1007715)) (node (lf 5704425477) (lf 1531963) (lf 121510330785941) (lf 17249067201)) (node (lf 811043) (lf 17114325175) (lf 69825364451415) (lf 3178833)) (node (lf 97318121824393) (lf 118211393167559) (lf 1071984270166769830) (lf 15436374118))) (node (node (node (lf 9731907717) (lf 126457259802696) (lf 9731907717) (lf 9731907717)) (lf 12953460905) (lf 13893165199) (lf 1728691)) (node (lf 10805747849) (lf 1548349) (lf 122060220809414) (lf 3293449)) (node (lf 12148088997) (lf 141300197744801) (lf 17114587355) (lf 3244397)) (node (lf 1532077) (lf 468418346611163204) (lf 1908905) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0245fc3cd09e9 0xb5a15bc2b70ce6 0x1a7436342c1852a 0x230e25b84f69183) (w 0x2316359866109a9 0xd1e1a383510415 0xb42463c6610d8d 0x13ea464c5cf0cce)) (q (w 0x19bc2df48cb879a 0x63416645b98b72 0x1c940b981f90676 0x1bc437686f30e1e) (w 0x176a2dfc0110dd6 0x19dc36648cd8cfa 0x234633182ce919f 0x234e2bb856d0871))) (q (q (w 0x1396276867109c9 0x135a276c289059d 0xf7c28248d5896e 0xedc27448d78ade) (w 0xa6c08a40f381e6 0x52408448d9853a 0xd141a7820a91b7 0x237e0a3810891bb)) (q (w 0x139a470c17f03d5 0x12dc27a48e381e2 0x239e3c9875691cb 0x168a474c6850d21) (w 0x52408148eb8dc2 0x23be1b0820a91db 0x130c478c5850a01 0x206440b882511e7)))) (q (q (q (w 0x23de46f884891eb 0xb6a47cc1090292 0xd7c09848fb86be 0x23fe1af82d691fb) (w 0x140a480c6050b69 0x15cc280490387c6 0x13d433086c2920b 0x24261d784e2920f)) (q (w 0x1412471c68d11c5 0xcd4363490b87ca 0x243e0d2820a921b 0x1a62488c70701f5) (w 0x1c1c07e49138c0e 0x245e139820a922b 0x8ee11f823b0599 0xe3a48cc3af09c9))) (q (q (w 0x12ac2d4491b84fe 0x247e14482ac923b 0x1ff4490c0f10fe1 0x21e407888149247) (w 0x20940788894924b 0x1ca43b7875a924f 0xaea494c1f9084a 0x24b6075892b8532)) (q (w 0x11ae235846f120d 0xb5a237c3e50049 0xd4c1c64907865a 0x1bec395492f828e) (w 0x130c273472b83f2 0x24ce0d482da9263 0xa7416b49358696 0x1c263c78708926f))))) (q (q (q (q (w 0x105249cc2950575 0x1c3249dc4130896 0x86c105470d8df6 0x1fac4398024927b) (w 0x24fe1f2850290e7 0xb6a4a0c29d0049 0xd5c10549438346 0x206c0aa880e86af)) (q (w 0x11be1ce846e928b 0x251e44581551089 0x252644b8155108d 0x5fc4a5c27f03dd) (w 0x5840b181ea929b 0x254625b84d8929f 0x4da4a9c5691215 0x15cc28249558af2))) (q (q (w 0x256635186c692af 0x4024adc67f05b1 0x19a426c495d828e 0x1ca639481f892bf) (w 0x25860a485790b4d 0x6ac1f3894105b1 0x144c22884389283 0x258e2d385a908f6)) (q (w 0x1efa4b2c27f0719 0x259e0b1816505b2 0x25a6304827f03d9 0x25ae29e831d0d6d) (w 0x40a4b6c3b509d1 0x18742db496f810e 0x25ce09d837492e3 0x1ada4bac5250d6d)))) (q (q (q (w 0x113c2da49778d3a 0x188432b49798896 0xcd41b9497b890e 0x25fe19a82cc92fb) (w 0xe124c0c6830d2d 0x25da4c1c24b048a 0x35408349858622 0x262614482a8930f)) (q (w 0x1c824c5c51d0b11 0xed42dd498d8f22 0x7e44c68702931f 0x1aac34040918122) (w 0x263618e82a88e07 0xaaa4c8c6630d6d 0x156c27a49938cd2 0x10944738784932b))) (q (q (w 0x16da4ccc62f132f 0x24324cdc1d302d2 0x267e4bf899d8cc6 0xb324d0c30f06e9) (w 0x1e3c37849a38512 0x269e0088725134b 0x1d624d4c3c507fd 0x26962128011134a)) (q (w 0x7524d5c61d0d69 0x19e436a49ad8062 0x26c619682cc935f 0x4e24d9c53d0b2d) (w 0x62c1684139822a 0x26de0318400936b 0xaea4dcc4b71329 0x5fc2db49bb85fe)))))) (q (q (q (q (q (w 0x4cc17a8362937b 0x1bec37c49bf826e 0x1bee14c80d28df3 0x1aca4e0c0d509b9) (w 0x1a6c359497192e2 0x271630e86b29387 0x88c10549c78d3a 0xb0415e82bb06aa)) (q (w 0xa6c34049c9852a 0x27361a582d69397 0x273e37687410755 0x82a4e8c4250eaa) (w 0x1a7435949d38536 0x275e19a89a293ab 0x16ea4ecc55309e9 0x38426b49db82d2))) (q (q (w 0x16ea4efc53713bb 0x198c16649e18746 0xa240c5897e93c7 0x279e0b482ac93cb) (w 0x1a424f4c4910b2d 0x189421c49eb8d06 0xe7432d865508e6 0x196c110865293db)) (q (w 0x27be18883708443 0xb424f8c6a90415 0x121c2cb49f38512 0x27de343869293eb) (w 0x1bc637986f10021 0x16d2379c68312e1 0x19a426b49718d06 0x92c122838693f3)))) (q (q (q (w 0x27f61d184dc93f7 0x1e324ffc4c90e05 0x11143594a018e56 0x28160ed85b89407) (w 0x1d54376877d0c3d 0x274c16b4a07884a 0xae2504c163035e 0xa544104a0b852a)) (q (w 0x283e0d3820a941b 0x282a4d3c9a703f1 0x198c1554a118306 0x285614482aa9427) (w 0x14d42cb4a178622 0x1c9639281f89433 0x1aca50dc6670599 0x109250ec4d70cc2))) (q (q (w 0xc8410547598eb2 0x288633086b6943f 0x14dc26e4a2389aa 0xab64af82ac944b) (w 0x1362513c2230575 0x198c3634a298746 0x28b629984d49457 0x1bb637686eb0021)) (q (w 0x1baa517c53709ad 0x164a375c011139e 0x154c2c949cf8a6e 0x27c630d89f09463) (w 0x1a9c519c57f0da9 0x1e4c39a833c946b 0x13e251bc4250eae 0xcc45004a39896e))))) (q (q (q (q (w 0x1b0c36382410c5e 0x28f606581149477 0x28fe27c866905a1 0x13aa520c3c10b75) (w 0x156c2c94a438a9a 0x291e1af86d4948b 0x19cc16b4a498aa6 0x26ae18889aa9497)) (q (w 0xaaa526c69d12d5 0xa1c1554a4f9322 0x294e0ed85b694a3 0xb5a52ac31d0555) (w 0xf042724a57850e 0x296e1da841694b3 0x202a52ec3b509c5 0x1a0252fc7ff0ab6))) (q (q (w 0x1b52530c4c7053a 0x51405e4a6386b2 0x299e2ea898094cb 0x1a5a4edc9db03a9) (w 0x21405e4a698d0a 0x2ec03f809a94d7 0x3841554a6d817a 0x130c2804a6f863a)) (q (w 0xbec17c868094e3 0xbee132837485f3 0x1da2539c0630201 0x159c473c42511ce) (w 0x298e3548a6294eb 0x1a5a53bc08b0215 0xc8c50f4a798d0e 0x29ee1118326943f)))) (q (q (q (w 0xc9a53ec1870579 0x1aea53fc1fb0406 0xa045354a818c3a 0xc940ff832a94d7) (w 0x149409d85a4864b 0x2a0e2b985a08657 0x2a162dd84530b6d 0x13a2543c4730b41)) (q (w 0x150c35b4a898986 0x2352546c31d1517 0x2a460708a8f8a86 0x2a4e32d844f0ca9) (w 0x2a5627c86650b95 0x82a54bc54309ad 0x15bc27f4a998c7e 0x13242b484fe9537))) (q (q (w 0x2a7e2658502953b 0x2a861a685710da1 0x22f2551c68b0575 0x1b42552c6b70d3a) (w 0xe8c2de4aa78af2 0x1d0e3c987429553 0x167a555c05f05b1 0x18b44944aad8a9e)) (q (w 0x19942e74aaf8c56 0x2ace2d785da9563 0x174255ac24b0371 0x15c0844ab7832a) (w 0xb5c5558ab49573 0xe3255ac50305b2 0x18a42e84abb84de 0x2afe2a985a6957b))))))) (q (q (q (q (q (q (w 0x234a560c69d0d85 0x2372469c8131042 0x2b0e1c4838f04f2 0x169a562c49b0b4d) (w 0x259c55a4ac78ae6 0x126c2b785a6956b 0x2b2e2d884e89593 0xb62566c3c50bc1)) (q (w 0x412567c5030baa 0x1392568c1090066 0x17bc4c04ad38a4a 0xaec1768a7a95ab) (w 0x9e41054a7b857a 0xe241c783430692 0x2b6655884f895af 0x25da56dc6e70ca9))) (q (q (w 0xd415b4add8a86 0x18a42ec40338066 0x2a863708aa095bf 0x21fe2f585e710fd) (w 0x1952570c61d0b79 0x91c49e4ae38bda 0x2b9606a8a96927b 0x13a2573c0590bb9)) (q (w 0x19f415c4ae981e2 0x19f415e4aeb8cde 0x130c5744aed8cde 0x116c04d4aef8d1a) (w 0x1be637c801088b7 0x2bc62d785ed0bb9 0x287a579c06d080d 0x15c16c4af584de)))) (q (q (q (w 0xb6257cc10915ef 0xd2450f4afb8366 0x29f257ec38f071a 0xf3427c4a7d8d16) (w 0x2c062fd869895ff 0xada581c3cd0ba1 0x27405e4b05830e 0xd5e1ae8356960f)) (q (w 0xa54160824b05b1 0x2c261f3841486bb 0x1402513ca270579 0xcb416d4b0b8ae2) (w 0xbce1798680961b 0x212a587c0ed14f9 0x93409b4b11879a 0x2722589c35b05b6))) (q (q (w 0x27c436749c986ba 0x12ac2fa8414962b 0x53c46e838c962f 0x2c6e2fd86929633) (w 0x27c24b3c2c312cd 0xf1456f42498492 0x2c760708a9695bf 0x80e0fd82030651)) (q (w 0x13a258fc5af0bb1 0xd2c16d4b21806e 0x2c9634e86c49647 0x27c258bc3e7162d) (w 0x2c9e36986d10c76 0x23fa594c32d0da1 0x23bc5934b2b852a 0x2b5a596c63314c6))))) (q (q (q (q (w 0xe3a57acafd15ea 0x1b4257ec32304f2 0x2cbe4f8820b06b2 0x6da0ddc1630375) (w 0x186c35641b782c6 0x190630b86408d5b 0xfc21f9c39d07e5 0xe741f743f1873a)) (q (w 0x133e1cf84ce87df 0x6d21e1c39b0785 0x58c0de41b582c6 0x6e60b181b8837b) (w 0x24f20c4c1610311 0x183430f493d82c2 0x6760ad819c8c3f 0x67a0d0c15b0341))) (q (q (w 0x574149419f82b6 0x13061cb84c08527 0xeaa1d6c3930759 0xe541ec43ab8726) (w 0xf761ca83dc87b3 0x18c21edc39507b5 0x183c31746318c1e 0x16b630885ac8c5f)) (q (w 0x5d20b9c15902e5 0x1a244c7417582b2 0x29063448a40931f 0x258a574c68d15d1) (w 0x8044f649638736 0x25061ce894093db 0x2aba235c56108d5 0xb0c55a4aaf8c1e)))) (q (q (q (w 0x16fe0ac85be956b 0x4237bc6f70021 0x1bd400846ef8dde 0x1bd639081f88023) (w 0x7e2390c72303f1 0x1cbc14941f98e4e 0xa4e39882928e47 0x1092393c7550849)) (q (w 0x1d6c212472f8eae 0x10963ae84248e63 0x13023aac7650981 0x1ddc2d644c18ece) (w 0x1d6e3bd85ac8eaf 0x16b23aec7750b59 0x1dcc2d647658ef2 0x1cce3c887328b5b))) (q (q (w 0x1bd23a5c7910e95 0x1e4439346f58f22 0x16b63c885ac8e4f 0x1bba388c7930e21) (w 0x1e4c39046ef8f26 0x1cbe3c9872e8e43 0x1c4a3aec7930eb9 0x1e3c3a247138f1e)) (q (w 0x1d3e3c7874e8e8b 0x1d5a3aac78f0ea9 0x1e2438a47578f1e 0x1d463c487508e2b) (w 0x7e2008c7890021 0x1dbc37f41f98f12 0x1d1e3b787468dff 0x1db23b1c76f0ec5)))))) (q (q (q (q (q (w 0x1dbc37b47678ede 0x1cc63b787308def 0x1c6239ec73f0e79 0x1cfc38f47198e7e) (w 0x1c0639f87008e3f 0x9239fc86f0049 0xe7c012442f885e 0xe6e1cd8024873f)) (q (w 0x923b6c7c70049 0xe44012476f90da 0xe761ce80248723 0x921d0c3a10049) (w 0x10d401244298852 0x1dce3fc8024886b 0x923bac8570049 0x2104012477790b6))) (q (q (w 0x1dee43b80248ef3 0x923c4c85f0049 0x219c012478f9056 0x1e4e43180248f23) (w 0x923e3c8130049 0x8c21c40258f46 0x1e8e3e584388047 0x10e200cc0190871)) (q (w 0x1f9c3d1401f803e 0x1cfe3f3873e8873 0x1dba3b6c1570ed9 0x1f241c8476f8fca) (w 0xe860b383a08723 0x1d923adc15f0eb5 0x57c2d6476582be 0x1d760af875c8b5b)))) (q (q (q (w 0x1dca3abc15f0ead 0x1f3c3ba47738f6e 0x1dde3e987768eeb 0x1dea3bcc7c30ef1) (w 0x1f5c3c4477b8fde 0x1e3e3df878e8f13 0x1e4a3c8c7df0f21 0x1eec3e347938fb6)) (q (w 0x963cb80248f47 0x1aea3cbca0905b5 0x13a4292867b15c2 0x2c5a3e3c68909ca) (w 0xa2c4d347cb80f6 0xaac0b787f9851a 0x17f452d48138562 0x21ca420c4ab1057))) (q (q (w 0x22dc00c801f0046 0x12ac1dc841690af 0x6ac2ee485b8bfa 0xa5c311832690bf) (w 0x2bb415b82bd0b6e 0x218e2ff817f0d16 0x219e31084a50ca5 0x21b62b58575003d)) (q (w 0x1aa451383270575 0xa6415e486f8cf2 0xd5c16b487782fe 0x296e1d184e89413) (w 0x2c5e07480ef0ee5 0x2cc625586090829 0x2cce40a83cd1039 0x2cd62fb86330ca9))))) (q (q (q (q (w 0xe7a437c66d10dd 0x167a59bc95b0352 0xe6a59cc5750936 0x2cee27288e3098e) (w 0x176c31181a713e1 0x16bc3198b350d9e 0x6ac2ed4b358bfe 0x92259fc633167b)) (q (w 0xae2124c6d3043a 0x12e44d24b41807e 0x257c15549a58976 0x6440cb89a69687) (w 0x2d1e0c581d2968b 0x9b41054b4982d2 0xcb41c2426d84ee 0x2d2e0ca85cc84ef))) (q (q (w 0x74a4acc55712b1 0x17825a6c15b02b2 0x111426e4b4f87c6 0x2d4e14882ce96a3) (w 0x13625aac2951399 0x149c26a4b5781aa 0x2d6e2ab859296b3 0x2d761a583531079)) (q (w 0xb3a5afc57b10ad 0x14ac5ad4b618cd2 0x2d8e22a809a96b7 0x1de25b2c1950b9d) (w 0x2d9e00c801f0046 0x1dea5b4c19305a1 0x2dae45d8019003e 0x135a03bc077160d)))) (q (q (q (w 0x184c35a4b078a4a 0x7e439c4b6d8c1a 0x139a5b7c2e1067e 0x184c3594b7181aa) (w 0x2dd6147866a96e7 0x1ada5bbc5830a09 0x2dee1858b798d42 0x1b12079c68d01e5)) (q (w 0x13525bec235046e 0x2df25bfc3970726 0x278e11a823313c6 0x99e13386f50e59) (w 0x124c396c7270ebd 0x2e0e1f184fe9703 0xd341c38323164d 0x199c2e74b858dbe))) (q (q (w 0x8d411982d2970f 0x2e2e11a82cc9713 0x7525b9c60d16e5 0x1aea5c6c15b02b2) (w 0xc145bc4b8f8422 0x2e4e2c288529723 0x2e5602780510b9d 0x17725cbc5850da1)) (q (w 0xcfa5ccc5f507c6 0x18cc32d4b9b85d2 0x184c30786c2973b 0x2e8635286c6973f) (w 0x18cc3694ba38662 0x17d42578656974b 0x2ea61f185d8974f 0x10425d5c6330bea)))))))) (q (q (q (q (q (q (q (w 0x11943614bad895e 0xdc25d7c55d0b2a 0x161441e4bb18662 0x2ed624484049767) (w 0x101a5dbc0430735 0xb40ea4bb98922 0x2ef622284249777 0x1b525c7c213171d)) (q (w 0x130c4814bbf8c66 0x2f0e19686c69783 0x2d9a5dbc161176d 0x1a6c36a4b67909e) (w 0x2f1e35286c4978b 0x2f2627484510a99 0xe725e5c18b05b9 0x11044624bcd8046))) (q (q (w 0x8645034bcf887a 0x2f4e3c6862e97a3 0x1ada5eac315134d 0x18cc2ed4bd78d3e) (w 0x2ec61828bb097b3 0x2f6e12c825f0e51 0x176a5eec33706e5 0x2c9a5efc637035e)) (q (w 0x1b7c1a68b8504f2 0x6400f8788970b 0xd025f0c89d0046 0x19ec2ec43418e72) (w 0x17d41f186330a0e 0x2f9617f897697c7 0x141a5f3c6750da9 0x4642884be98986)))) (q (q (q (w 0x2fae25c84d48233 0x2c9a4cec99d059d 0x2c525f6c6df068e 0x1b7c13c826f068e) (w 0x2fbe0ca81d4962b 0x2a4a3c5c78b0c5d 0x2c545f8c5f50c66 0x2e0a5f9c6df0c66)) (q (w 0xf142824b838986 0x2fde218854c97eb 0x75a5fcc3a30805 0x7c5db418f831e) (w 0x2ff629e859297f7 0x1ada5ffc361164d 0x1cc2600c53d062e 0x2d62601c55d0aae))) (q (q (w 0x8c5b54b598972 0x161444a4b6b9176 0x301e2c28874980b 0x30262be858316cd) (w 0x165a605c47d0da9 0x9bc1054c0d891e 0x1b3445d4c0f84f2 0x58415c4c118c36)) (q (w 0x185c6084c1382ca 0x30561e285069823 0x2f3260bc3ed0a05 0x105a5e6c3df07ca) (w 0xcd44ce4c198766 0x176412781b4933b 0xdc2064c1b8bba 0x3ac2744c1d882a))))) (q (q (q (q (w 0x2d065a082ba983f 0x1ab2610c19503a5 0x132c1cf4c238a2e 0x309e10d80b6984b) (w 0x27c410583590d9d 0x1b3a614c27b04e2 0x27405b4c2b8c76 0x30a6614865a816f)) (q (w 0x2162348c6d70d21 0x161436a4c2d96fe 0xeac3a38780985f 0x8640178c318c3e) (w 0x6641664c3389ae 0xb4261bc333186b 0x11842e54c398336 0x1e143184c3b88ca))) (q (q (w 0xe4c1ff8854987b 0x15ec27f4c3f872a 0x2cfe2fb8b3e9883 0x197c36a86290b99) (w 0x176a621c6b70d36 0x1ad2533c5d914ce 0x10ac2a54c458622 0xed4574442b8aa2)) (q (w 0x15463be861e8a97 0x1b9434c4c478dea 0x312e24885949893 0x2fa626c141139d) (w 0x125c2d34c4f8136 0x9440534c518aee 0x15b4629c1350266 0x116404d4c558862)))) (q (q (q (w 0x2e405e821f0072 0x315e34284e88073 0x20c62cc0ed0215 0x2c563198b1498b7) (w 0xfc24bac2ff12e9 0x140c2b78c5d80b2 0x18742dc4c5f8a02 0x2b9e02b8ae698c3)) (q (w 0x1972631c6210b71 0xd45204c658c42 0x31a636d869498cf 0xb64635c057020d) (w 0x93c2eb81b898db 0x1fc0854c6f80be 0x31ce2fd869698e3 0x164263ac95b0a05))) (q (q (w 0x1ec1cf4c778aa6 0x31ee300898098f3 0x140c280847b07e1 0x5140844c7d8996) (w 0xd1c1c44c7f80e6 0x17944014c8195fa 0x1b7c4974c838ff6 0x321e57685ba990b)) (q (w 0x22fa644c68d0575 0xb6c0c58c8b9562 0xf342f288c1065a 0x188c0c185b6991b) (w 0x32462d785b6991f 0x22fa58dc6d71635 0x130c2814c93896e 0x325e1da84e4992b)))))) (q (q (q (q (q (w 0x11c264cc18b05b5 0x130c271446b88d6 0x52c136838488e3 0x326e34e8a8c8297) (w 0x14a464ec5550b25 0xc545c78374993f 0x328e25585a69943 0x3296284850d09ad)) (q (w 0x329e0ad815d0599 0x21d2654c32d1649 0x32b63708cab8d3a 0x16bc3404caf8b46) (w 0x32ce18b8adc9963 0x2eda65ac53516fd 0x32de15b82bb0532 0x216265cc4870801))) (q (q (w 0x32c1c84cbb89b2 0x32fe65a8858997b 0xe5c660c2890cd5 0x331634e8cc38732) (w 0x2182663c99510e9 0xc5c4bb4cc9996a 0x33362ad8c4c9997 0x4da667c54316fd)) (q (w 0x32f212ac6d304aa 0x1a2c4084cbd81de 0x334e34484e699a3 0x25343fb4cd5997a) (w 0x10042f185eb00c6 0x10061c9839507fe 0x30b24a6cccf10b1 0xc3c1554ccf8a6e)))) (q (q (q (w 0x336650b881099af 0x139a66dc14d0b41 0x147e28c851f197a 0x216266ec4b10b49) (w 0x20a4144868914de 0x147c4a64cd199a2 0x2ac048451f99a2 0x165c0938ca106ea)) (q (w 0x1f1429e8141062e 0x24620d800710d2 0x18c42e98bbf10c9 0x21d41cc841f072a) (w 0xccc08680908157 0x2804055441b865e 0x2ae43487c504c6 0x18f420fc3e10bb1))) (q (q (w 0x28060bf82b690d3 0x2652668c6330d99 0xdc266fc397072a 0x338e1888ce18282) (w 0x504672c31706e1 0x20fc414841b19cf 0x32d447988588837 0x106e20d886099d3)) (q (w 0x2a1a66ac4c319a9 0x18c65c4a878ade 0x5242b981030b42 0x2d5c42a8393072a) (w 0x335442c8393072e 0x168425080189973 0x168266ac57311ae 0xe42675c56f092e))))) (q (q (q (q (w 0x2a0a66ac86b19aa 0x33ac66a80230942 0x32e60a48cb910d6 0x33561cb839509f1) (w 0x354077895110b1 0x33ae1c980830206 0x254406a89b70205 0x40a4dbc393072a)) (q (w 0x216465e84e5006e 0x21542d08487136e 0x17ac3fb49b799d6 0x26da676c40319d7) (w 0xe5c1ca84f50aa6 0x106c65c885d0292 0x334c4a649b78a3e 0x26dc1c880cb01a2))) (q (q (w 0x3462ba86d28197 0x641c849b78c72 0x33be24d8cb98046 0x2582678c86b089a) (w 0x149466549618dba 0x33c44b0887519e7 0x20fc28f841b0196 0x106e0708cd68197)) (q (w 0xd4085451f8512 0x40c031840299e3 0x33de23c813699eb 0x33b267cc68b10ed) (w 0x5440808063010a 0xe5420084910f42 0x51c08244018726 0x100a65eccbd19db)))) (q (q (q (w 0x33ee1c983950bd6 0x16bc60d4cfd80da 0x89c0c44cff87c6 0x340e1da87c69a03) (w 0x341636f827f125d 0x2182683c08b020d 0x333e42c8155199e 0xe4c1cb80e109b1)) (q (w 0xe641ca8b649a13 0x32be2b88cae9a17 0x412686cd091021 0x2d5c0658cbd199e) (w 0xe4c1cb8cbd10b2 0x129467740cb8196 0x333e2bc86d2997b 0x33be31c85870da5))) (q (q (w 0x5ca687c69b0cd5 0x11ec2814d118e26 0x5540824d138a02 0x345e0a2896e9a2b) (w 0x51468cc0850201 0x347630187f69a37 0x13a268fc33506e1 0x139a690c4e708a2)) (q (w 0x27a43d04bc99792 0x348e041807f10aa 0x1fc69181430f41 0x349614080be9a47) (w 0x2c6a693c5e91a15 0x1a0c3484d298d06 0x172a303c6070d23 0x21ac65e4d2b8c52))))))) (q (q (q (q (q (q (w 0x34b634e890c997b 0x342c3fb4d2f90ea 0x34ce2b9885c9a63 0x219269ac54909c9) (w 0x180c6984d378bde 0x17bc43288290bc6 0x34c66858d368bdf 0x1a5a69bc3eb0a09)) (q (w 0x301a69cc5010ce2 0x34b46034d3b92ee 0x34fe69c8d3d8aa6 0x20a469f8c49107d) (w 0xf0c2dd4c498bde 0x337c36b88749a7f 0x11d4252801e99bf 0x35062d185a90a3a))) (q (q (w 0x29417a8149026d 0x152400f81150aee 0x149428c8b7f10b2 0x350e430801b10d6) (w 0x350c43581491a81 0x1a626a0c8610dc6 0x35040654d438dc6 0x35161da85b49a83)) (q (w 0x1e84140809d14c9 0x299603c84870922 0x29941ff85e313d5 0x196a4f5c393072a) (w 0x27ac3fb4a658502 0x32c48988551a4e 0x350456a88651052 0x351e2ad8d2c93d7)))) (q (q (q (w 0xaac0b480d50f8d 0x337c4f547c78552 0x27ae624885d1a82 0x2f410f82f511dd) (w 0x51404e80b9026e 0x121c24880630f42 0x1f241ca8c3f0806 0x23be42a839310d6)) (q (w 0x219431981ad1565 0x178c2f585e50fee 0xe5427a855311de 0xe546638855072e) (w 0x1ec46f4c49872e 0xdd2663cc49107e 0x2dec0484cdf862e 0x1e8466f825d0a7a))) (q (q (w 0x2460818d170276 0x35466cc0f119b1 0x31240868cbf0122 0x27ac43880cb198e) (w 0x32c624807b1052 0x25b2048c9eb10e2 0xd94374496d8d12 0x2d5c0814c498b16)) (q (w 0x33b25abc393072e 0x23741c24cc781e2 0x20446638cbe9a83 0x312441f869d1986) (w 0x24442e8ce910ea 0x24ea048c82913d6 0x33144084c4987ca 0x32fc6748875198e))))) (q (q (q (q (w 0x348428c801e998f 0x3c434688e307d6 0x330c2a988110a0a 0x130c435869d1a5a) (w 0xfac479887487d7 0x32c65f8cc7107e 0x33ac47743eb9052 0x23be03d807910aa)) (q (w 0x204465fc28914a9 0x331e08180d501e2 0xdc40bf830f1021 0x178c0c582cb03d2) (w 0x18cc43285cb0ba6 0x337c12b82650fee 0x20fc36987a10c52 0x4ec0a38129028a))) (q (q (w 0x335442c8399198e 0x154c4ca887511de 0x4a61cb839509ea 0x7a6292813b0b25) (w 0xfac42e8cb50251 0x20a44f588710196 0x27642d140918122 0x1402094c397072a)) (q (w 0x15cc48543eb8cee 0x331e66c885891df 0x21741c980d512a2 0x52403d810311de) (w 0x20a4065809110c2 0x2d5c06a8cc699b3 0x33ec3fb4b578206 0x2d5c663c06300f2)))) (q (q (q (w 0x336442a814916af 0x27ac438809110c2 0x42266cc8290196 0x422663ccc702aa) (w 0x331c42a8ce980f6 0xec42074cc782aa 0x15c46514ceb8942 0x352e326838a9a93)) (q (w 0x218466c8cc7107d 0x32c4f588710122 0x1b74697883e8123 0x16842d485530dce) (w 0x27ae00f8cbc8197 0x168c252849b0ada 0x2cea65ec86b0b52 0x61c5db83c301d6))) (q (q (w 0x21542db85b516ae 0x32c25584a50c9e 0x32f4373883f0f92 0x3c464b4cbd8d16) (w 0x20a40a48cbc998f 0x33660a485a8997b 0x32cc43a4d2f8956 0x34bc37386dd107e)) (q (w 0x32f433d88e310b2 0x32c2438c3e9a9b 0x353442a85e50292 0x32f42d788651052) (w 0x215469387f68197 0x17b42fe85ff10ca 0x32e41480cb197b 0x39c14c84cb01a5)))))) (q (q (q (q (q (w 0x235c4a9801e9a4f 0x254e2b8859e91af 0xbf26a6c2f70711 0x5240488d4d068a) (w 0xa5c1378a1f0dce 0xbf63e4886b181e 0x12041a2c01f1971 0x21ac32e865b08ae)) (q (w 0x32f42cc82fd0a26 0xbf637388290196 0x9ac0f3824b0719 0x1fdc0bf891b143e) (w 0x12c442a87a119fa 0x1b9c17e85a70956 0x32f40a4886b0f92 0x4f41ba42fd9052))) (q (q (w 0x126c43589ea8b33 0x14942a38c2c93d7 0x27ae22689ea985b 0x149436e8ccb10e9) (w 0x13d469e885c9973 0x169c2a98397072a 0x20fc61689eb1972 0x524065882905fa)) (q (w 0xbf643583448197 0x235a1a2c08310b5 0x235e03d83e519d6 0x16ea616c4c712d9) (w 0xe542014cb98b5e 0x33f60318ceb8726 0x32ee06a80f11975 0x34360658d0d10b1)))) (q (q (q (w 0x34f62b4856f05f9 0x34ca6a6c33506dd 0x11dc3694d3389ea 0x32bc42e4d4f88ea) (w 0x4a665581550252 0x168c2bb856d05f9 0x354272844b0292 0x4a441f830f0556)) (q (w 0x4a666c8cc30512 0xe5c1ca85531a65 0x11e405a8c529957 0x2d6099810300aa) (w 0x3540a48cab0b42 0x32b441f830f0556 0x343414480910252 0x20a406588111986))) (q (q (w 0x27ac36e85a68253 0x1a7443a85750292 0x4a42a3854905fa 0x20444148d0d1986) (w 0xed420640cb8196 0x11e60aa85a68253 0x21d24f5c28914dd 0x34c44144c53998a)) (q (w 0x34742f180cb10e2 0x21c434c80cb10e2 0x32c43886e30196 0x32ae26485008197) (w 0x3322656c3110551 0x14942cb4caf8196 0x33262658902998b 0x29e440886d718a5))))) (q (q (q (q (w 0x17bc34c85ef1052 0x314e24c865a8bdf 0xf7c24c85fd0251 0xd4c670883e8253) (w 0xf941c84cd9865a 0x3436048850301a6 0x217268ecce3107d 0xe5c1ca84f511e6)) (q (w 0xcb41a98d1c9a63 0x174a68ec0cb10c2 0x20fc4328ce30596 0x1b5436f86290c66) (w 0x21841cc83950da2 0x338e2a988290196 0x29c442e8cd51a3a 0x21d434d8d310aa6))) (q (q (w 0x34c64148cc30d3a 0xe442008b57107d 0x20a44b683c110aa 0x17bc43880cb10c2) (w 0x24469384c301e2 0x217409d840195de 0xe5c1ca84f50b26 0x40a5abc0cb10c2)) (q (w 0x242c1c84d3380f6 0x1e84248885501e6 0x100409d8597028a 0x218404884c31a4e) (w 0x3ce5ab85530196 0x1a6c19982cb0155 0x1adc66c837106ea 0x1e8441f8b7b062e)))) (q (q (q (w 0x335409d8145028e 0x32c430899510ea 0x2ae4148397072a 0x348c1c884c70df5) (w 0x40c1a98055107e 0x21d405581350266 0xe54079885d132a 0x32c4308091072e)) (q (w 0x3ce5ab855301e2 0x20425abc0550201 0x3ce2928d3101e6 0x336603c80810721) (w 0x149407984d510b1 0x3362079c393072e 0x5fc34581ef10ee 0x7ac48783909a47))) (q (q (w 0x87466c8a41052e 0x348c43b8aed057a 0x3c4346817f1402 0x21ac3e48cb510b2) (w 0x8762f180cb10c2 0x32d442a8cc710b1 0x218410e87f70bd6 0x3cc2f788710196)) (q (w 0x2d5c0da85da843b 0x154c09986330142 0x21744ca84f510ea 0x51443284010b5e) (w 0x2441cb87f71a16 0x12443d08cbd01e2 0xe541c9882907fe 0x21840798cc710aa))))))))) (q (q (q (q (q (q (q (q (w 0xa0469144018196 0xffc24887a10802 0x3c46638855197a 0x3cc4148393072a) (w 0x1352200c0cb10c2 0x100442c490f8a6a 0x343210ec21d195e 0x139427383b70ce6)) (q (w 0x32fa200c4c301e6 0x8744088b5781aa 0x3cc64b4caf9052 0x218465a8859195e) (w 0x51408140f38196 0x18c24887a1197b 0x3cc42a8ceb07fe 0x32c4308393072a))) (q (q (w 0x301c42e40f3995e 0xcb467186d509ea 0x176c0c589a305a2 0x1a742d788750c66) (w 0x179466188650d36 0x20441448397072a 0x17bc4388829043a 0xe42079c0f30bc6)) (q (w 0x100407780e9127e 0x216426180f310aa 0x3ce0658861196a 0x347409a853d0155) (w 0x1a7443a84f50aa6 0x2044079885d1986 0x2441cb8395043a 0x24641480cb10c2)))) (q (q (q (w 0x11c2055c0f11261 0x15f428040cb876a 0x4b408440f38992 0x876048850105ae) (w 0x872200c32d05b9 0xf941c8829d0996 0x2ad210ec0910826 0xe4414e84cb1206)) (q (w 0x24410e808b00f6 0xbf469e8caa843b 0x289442c42fd8942 0x218408380d501de) (w 0x105c209847305fa 0x8761c9821d0106 0xb6416d829b1279 0x1fdc0d581eb03da))) (q (q (w 0x21ac2f285eb10ca 0x1a2427142fd8122 0x149418e8d3a8bdf 0x1a24280881109c6) (w 0x1362414c4c315de 0x21641c98397130e 0xd41c848299052 0x19f414e80570b76)) (q (w 0x24416b82db0ce6 0x1a2c0738876944b 0x32be14e82d8980f 0x21943fb81ab19b2) (w 0x330e04885e50bd6 0x2154414806319d6 0x8764c08871043a 0x19ec2dd8d010b69))))) (q (q (q (q (w 0x12ac20b48298ce2 0x16e430e86b899c7 0xaac158866302d2 0x279a680c30f0a4a) (w 0x19f408385bb01aa 0x23fc51282870ce6 0xe544ca887506be 0x87442e8091072e)) (q (w 0x156c595887493cf 0x279c40884f50122 0x87442e8397072a 0x33ec42a421d90c2) (w 0x33641c887f700f6 0x289646d821c93cf 0x33644148d0109c5 0x136442c868901d2))) (q (q (w 0x5240828ad101aa 0xe5c10e83930542 0xe5c65d4cd9944a 0x9943d04cbb8726) (w 0x4ec0a983750fee 0xaf408282ff02fe 0xa543458cbb0576 0x8740488cd91022)) (q (w 0x216407489e69977 0x41456880d509b2 0xe5c65d883f02aa 0x2894031821d0726) (w 0x279e0748c2c843b 0x87610e898110e1 0x5143d04a258bfa 0x33ac031806d0212)))) (q (q (q (w 0x8742f185ff0fee 0xbf210eca2510aa 0x1bfc38e42fd9986 0x71c057819d00de) (w 0x244161800d000e 0x363428694800f 0xb5a037c34d05b5 0x6ac16c41c78cfe)) (q (w 0x3c434682bc8dff 0x30b60a48104944b 0x31d602b805918e9 0x29a265dccfd0211) (w 0x8dc0034cc38bf6 0xdd42e785cb187e 0x21946758cbb0276 0xe641ca85e30bda))) (q (q (w 0xc5c10e83b510aa 0x204452882d6800f 0xdc406a80f1065a 0x2446758063020e) (w 0x4ec10e83b510aa 0xed442a82fd1976 0xc5c6618871043a 0x124461f4007800e)) (q (w 0x5540a888610f42 0x8741da88551976 0xbf2003c007107e 0x330c43880070bc6) (w 0x253410e83b510aa 0x8762fd8980800f 0xa5417ec68b0579 0x215604581088f43)))))) (q (q (q (q (q (w 0x6224a6c5710d99 0x62c2e94a51844a 0x32ee0bf87a0987f 0x62c31489af05b1) (w 0x17624d7c5cf0b96 0x16bc5d54cd98bda 0x64011877699d7 0x1dda67dc891003e)) (q (w 0x309267ec0e701da 0x3096282850107da 0xb4419780c3134d 0xae24d3c2cd186e) (w 0x245a680c17f052e 0x1641f9426984d2 0x245e206841708fa 0x342e22485090849))) (q (q (w 0x343619c833b1251 0x67268ec0430311 0x6762e585cf047a 0x1be2691c5af10bd) (w 0x288a698c0db01c6 0x3ac37d4d3b8a6a 0xbd408a46fb898e 0x125c250801e85eb)) (q (w 0xb437c8d0a9a7b 0xaa435b82ab0d6a 0x1fe63fc82aa9a17 0x3102065c6890195) (w 0xbd40994c418992 0x354618d86b685eb 0x29c1f484830a0d 0x189e31385bc8907)))) (q (q (q (w 0x24226a9c5f31a45 0x85c62349098a92 0x311e35b86b50892 0x1c4c07c8b6902e5) (w 0x355639487250dee 0xc6c15482170d75 0xb4402984f89aaf 0xf342e74d5981f2)) (q (w 0x35764bf87ec9ab7 0x1db26afc72f1221 0x21de03c808110ee 0x356a6b0c3a30b71) (w 0x1a526adc15f02b6 0x31ca6b1c6870dc6 0x152c3e84c738d0e 0x156c64684b70f9a))) (q (q (w 0x57c34e866b096a 0x152e0ae8c730fd2 0xf142a585030fa9 0x19ac25a815b0b9e) (w 0x5740af869d0bc6 0x152c2f687dc8a97 0x28942d88ae88a97 0x6a42b783f08b63)) (q (w 0x2ad4280850305b2 0x1f4425b87d5159e 0x19ac25a85fd0b62 0x57c0ae854b0fb2) (w 0x25da2a5c69d052a 0xbfc27585b18a4a 0x2ad634680f10576 0x152e2a58b2b0fd9))))) (q (q (q (q (w 0x23826b2c5710a09 0x3b43b681a900f2 0x238665d854b01ce 0x359e07380ed0ed9) (w 0x195a55acbb71569 0x6bc5594d698956 0x35ae3a787869567 0x1b0c25a85530a0d)) (q (w 0x1fb4314869d0cd6 0x5741f18bab0bb2 0x179c3ee85af02be 0x27125d5c5eb0f9a) (w 0x29742da8d6d8a4a 0x12d425b87d1076a 0x18cc3f6869d0cd6 0x35be2d7815f02ba))) (q (q (w 0x1db410586ab0045 0x16d40c381830c42 0x12dc3e883b5131e 0x55c0ae869b0cd6) (w 0x1a2c1ae815f0fc6 0x17641f085db0366 0x17ac3e6854b0b5e 0x31cc3f485e70fba)) (q (w 0x1fb26b8c8e10f6a 0x13d434e8553148e 0x35c434084b50cd6 0x5746b785d9078a) (w 0x179c3ee85af02be 0x2eac3ea85eb0f9a 0x152c47087b50d16 0x152e14a8c730fd2)))) (q (q (q (w 0x2eae25881530179 0x12e41fd843d1701 0x50426b84dd0b2e 0x1e545d587d90a6e) (w 0x11a41a587c104ca 0x1f443ee85cf0b9a 0x359c07881b300b6 0x1f843e2815f01aa)) (q (w 0x7540318b4d04ae 0x1ed42a5815902b6 0xb0414a82d911c2 0x54467287c08f8b) (w 0xd2c3e047e18276 0x4043f0879504ca 0x2d34160832d0f8a 0x5640ad81d500c6))) (q (q (w 0x152e47087b50a96 0x3540788a8f0fa1 0x5740ad897e8f8b 0x1f3467f87dc8fc3) (w 0x178c3da85eb0bce 0x33fe33f82bc91c3 0x1e40a48d670209 0x8c3b64d6f91b6)) (q (w 0x25b23b6c019003e 0x1c040384d718986 0x2d3431882650f1a 0x17342e783d303aa) (w 0x140ad85e71ab6 0x7d40af81590016 0x7d62d78ba8800b 0x1a52380c44507fd))))))) (q (q (q (q (q (q (w 0x154c3694b4d8d0e 0x1a1c58d4d5b8c52 0x35ce22983c29637 0x1b546bac6770a0d) (w 0x1ef458d8d5c9aef 0x2c6e0ad815d0a96 0x1f0434386e50d29 0x160c3b646959636)) (q (w 0xe323b6c7e30afa 0x1b643494b1b82aa 0x1a742ad86c28d27 0x35e60bf87b49abb) (w 0x23526bdc4911365 0x343c36a4d7d8a6a 0x57c0ae855309e2 0x18cc2e987dc9a1f))) (q (q (w 0x2ff42798d0f0c52 0x5740ad82d102be 0x329c19687e10fda 0x174e0a0854b0f7a) (w 0x343e2e98d6f0fb1 0x15e436e8ba50fb9 0x329c3f6832d000a 0x1fa468787b50fc2)) (q (w 0x1f642a587bd0d2a 0x179c2e640058ba6 0x15c469687ec8ba7 0x1f542a587bd0aa6) (w 0x24ec3b64d0f800a 0x9ac0de83e50a0a 0x5fc04581eb03de 0x17942f387cd0f6a)))) (q (q (q (w 0x1a543f4854b0bc6 0x1db63ee80050faa 0x18a41e285851aed 0x17342e787ed065a) (w 0x1f743b687e1194e 0x152c3de815f02b6 0x159a3b6c0050faa 0xda42c9859708c6)) (q (w 0x1a6c33586b70972 0x1f443b88535177e 0x3f447985850e1a 0xb4465387ed065a) (w 0x5740ad87d90fc2 0x1ef40af800f0016 0x143ea876d0a96 0x5245688c248017))) (q (q (w 0x1f543b68157001f 0x160058d0f000a 0x21dc0f581a7143d 0x1a2c2f98a0102fe) (w 0x143e087e302ae 0x1e52005c3ed1ace 0x18c036810102a2 0x1db600287c1171a)) (q (w 0x359c00587b511c2 0x152c1f183ed0f9a 0x16ea005c6950fd2 0x15322a5c5b71ae6) (w 0x2c28147958a26 0x1ef66b388768017 0x141449d8481003d 0x287c15d8d6700f6))))) (q (q (q (q (w 0x55c2ec85dd049e 0x19c400287c10fc6 0x2c264867b0cfe 0x35e2127c5f107c6) (w 0x2a5c06a82bd0eda 0xaf40d68d668edb 0x1ed413f817f03ce 0x1f343b685e30bd6)) (q (w 0x12d426187d1049e 0x1fa400586710cfe 0x2e00287c10d2a 0x1f040a387c50209) (w 0x2e00587d5000a 0x3402127c1471a81 0x1ef23b6c68b0642 0x17fc0f7868b00f2))) (q (q (w 0x55c0bf876d04d2 0x55e00287c10fc6 0x143e087c512b9 0x2e340318106800b) (w 0x1fa400587dd0bce 0x4ec51847bd8d2a 0x42428287d90f83 0x13741fd87cd11ae)) (q (w 0x3c46b387d10a86 0x143ea87bd01aa 0x2e342e78063078a 0x179c0af87e302b6) (w 0x2c3ee81570f6a 0x2aea002c6950fd2 0x320457e8a1f068e 0x55e4cb86308017)))) (q (q (q (w 0xfba0adc34d12c9 0x4020afc5db08fa 0x5644c6447d80f2 0x160ae80050f72) (w 0x314a0acc15f10bd 0xed448b415d8c72 0x1ed602183c28d2b 0x1ee60a984b10b4d)) (q (w 0x1d923dec69b0da1 0xe643ab47658732 0x1d6e1cc875a8eaf 0x1d722d6c3990b59) (w 0x1a1449843998732 0x1f160788cfc8ebb 0x2ce2055c68d0155 0x1a2452e47cd8dba))) (q (q (w 0x1f5600d8c7c8fa3 0x2a3ecc0f11675 0x109c5fb400b8dbe 0x1f862168bf28fbb) (w 0x10923f1c53f179d 0x2fea3f4c5270a66 0x21fc64147ed8046 0x235e3ad866a90ef)) (q (w 0x3372375c0050dd5 0x1d8c3c048e18dba 0xb8417182cc922f 0x263650d85cc9263) (w 0x172a50dc237046a 0x15c43dc4a31879a 0x2ce633284d69577 0x2cee03c81a903d5)))))) (q (q (q (q (q (w 0x3d600d801301e9 0x2e3639787690ac9 0x1bac212852d09a9 0xb425e7c0050df2) (w 0x13525f9c0f70522 0x2f525fbc53f1406 0x135c26a86b7005e 0x118c2024bd5800a)) (q (w 0x5d25fdc3c711ca 0x98424a4c53841e 0x320e38781749903 0x412653c0ed18e1) (w 0x5540854cdd81ce 0x340629e897699fb 0x5f457685ff1481 0xe6c5214d0f81e2))) (q (q (w 0x2572521c429086a 0x59433f8a4300f2 0x1a34603817f057a 0x1b52521cd0f01e2) (w 0x185c54c4d0f8c7e 0x926a0c5e11533 0x1ebc00f80190046 0x35be29a85909acf)) (q (w 0x2a9a6bcc5710a0d 0x14342604d7f86a6 0x143618a86b68983 0xb3c166804f01f9) (w 0x360e02f85049b03 0x2a726c2c0590a09 0x157c3614a9d87c6 0x23443624d878d46)))) (q (q (q (w 0x36263a983da91a3 0x24a2583cb070b41 0x362e002855f0ac2 0x3636253849d0031) (w 0x363e2ca843f0b25 0x2aba51dc0051475 0x144094aaf800a 0x2d160028b449027)) (q (w 0x42376c0050dd9 0x143774011800a 0x269600289a48ddf 0x1bc237cc0050df1) (w 0x1437b46f1800a 0x1ca600287288def 0x1c92395c0050e55 0x1437a4725800a))) (q (q (w 0x1c8600287208deb 0x24a20fcc00503f1 0x145ed4929800a 0x99e002826697b7) (w 0x269a5b7c00516dd 0x1468649a7800a 0x1fe600287f89a1b 0x311a685c0051a15)) (q (w 0x146984c47800a 0x160028d549a63 0x173a0fac5f103e9 0x98c4944d5587a2) (w 0x364e46682d89b23 0x16bc0d585f30bb5 0x365e32086569b2b 0x3666113821b0cad))))) (q (q (q (q (w 0x1c5a37ec6ed0df9 0x1e4a6cdc1730dee 0x229c0118019003e 0x367e37c84249b3b) (w 0x17326d0c14117f9 0x14026d1c2d10cce 0x19cc5704da58996 0x5542d44ae18cfa)) (q (w 0x283e0b18a0e9b4f 0x14126d4cd850205 0x366a6d5cc2507e2 0x366e15482ab005a) (w 0x198c34e82ab1049 0xf1c27a4dad8d6e 0x1bbc4884daf8ac2 0xd060fc83409223))) (q (q (w 0x36c60d683ed0bb9 0x36ce2ac85550eb1 0x274a6dac2370c5d 0x274e16d8a090346) (w 0x150c6dbc0e1149d 0x36ee1d28d9e9b73 0x2a3c26a80df01b2 0x36f61e783c7096e)) (q (w 0xf0c01b80410215 0xedc07784e48217 0x37060d585e09b7f 0x194a6e1c27f100d) (w 0x371630a86170956 0x10b42da87b50b6d 0x22ea3dac6190c2a 0x365441c4dc7869a)))) (q (q (q (w 0x1a242f88d449b93 0x4126a2c6190c2a 0xd2c41c8dcb96ae 0x17b42ed4dcd86f6) (w 0x37462f985b69b9f 0x17626e9c0f10209 0x185c6eac5db00be 0x35144414dd78c32)) (q (w 0x20841bd8dd29a8b 0x2aac2f04dd99b9a 0x376e30c86170366 0x74c0b4868b0571) (w 0x95c0c581e1100e 0x1a026eec5e31042 0x17841f684cf0d16 0x186c00d8dd71bba))) (q (q (w 0x208430c84370c2e 0x1a04067873e9bbb 0x186430d8b410576 0x20841bb8ddd0d16) (w 0xf6a5a0cdd91b9a 0x2b926eec7590e9e 0x1d5c3ac4ae5896e 0x157c3358bf71bbf)) (q (w 0x1704435860b096e 0x230434e86c508da 0x2f841f685069bc3 0x10b446085531bc2) (w 0x378619684370866 0x37846f1c3531175 0x19fc1438dd91122 0xcc62c4dd99682)))))))) (q (q (q (q (q (q (q (w 0xa646ec873f06ee 0xdec6e688211682 0x2c160768b049683 0x224262cc06d03b1) (w 0xb326ecc0f115ca 0x65416645c78b8e 0xdec6ec81049bc3 0x379e1be8b009bcb)) (q (w 0x21dc6f4c19503ad 0x1ec03c8839100e 0x1cfc084806318ea 0x22dc6f28be119ba) (w 0x10b412b8b051bce 0xddc1bd84370866 0x37821bbcb41115e 0x3734410437b8512))) (q (q (w 0xf0c2dc437786ee 0x2d062f38dc2960b 0x18541da86890b69 0x37364418dc38c32) (w 0x220a6f0c6e51601 0xa0c6b3825718b2 0x5a421684370866 0x316630a86190b6e)) (q (w 0x367450cc13f1431 0x224421b842d0866 0x121c62c8dc51b86 0x201c30a86170ca6) (w 0x10dc21982831ace 0x5a45544c59885a 0x186430a81d9080e 0x379609f85969553)))) (q (q (q (w 0x2aa603684911551 0x6546f3c2db1071 0x220c03681d70316 0xddc12b8c590bfa) (w 0x10cc1418d67100e 0x22dc5a0842d086e 0x2aa44414c599bc2 0x308441c4aa9876a)) (q (w 0x14d426e80d51272 0x5a468e8aa91122 0x36742da85b70746 0x316437386510706) (w 0x186430a820104ae 0x10cc1418d67100e 0x22dc5a0842d086e 0x14045f04aa99bc2))) (q (q (w 0x14d42c885530ab6 0x194c6e284871b3a 0x10cc21686170bfa 0x20e262cc615086e) (w 0x62c0ca8dc585aa 0x220c03681d71bd7 0x186c36788bb18b2 0x27f42dc4c598c2e)) (q (w 0x37ac0e98169054e 0x367445d853512ee 0x316437386df0ca2 0x1a2c34488211122) (w 0x2d0455486710ce6 0xa0c6b38de1116e 0x10dc219842d04ae 0x27f640383770c2a))))) (q (q (q (q (w 0x33f2554c0e90e7d 0x9fc4fe4b4181de 0x31663028dc293fb 0x1a0246cc8d905ad) (w 0xa5430c861b0986 0x31644484cfd8d1a 0x359e37c8d8898b3 0x36264fe85ed115d)) (q (w 0xadc2de80410785 0x186430a842d0d16 0x37ae5d488829b87 0x8042db8d1d0b69) (w 0x6d268ec6190c2a 0x19cc2ed8dd705ae 0xddc102827f1a3a 0x18644fe88af0542))) (q (q (w 0x43409a4ded8c2e 0x36266c48dec9bdf 0x13da49bc9370e7d 0xb044104ded81ee) (w 0x1cfa6f8c3771b12 0x4e26f9c0e701da 0xe726fac01b00ba 0x37e662d8df799ba)) (q (w 0x37da6fdc0e70229 0x37de0a387e715a2 0x24126fec0e90209 0x36244104dff8986) (w 0x153c2d14df79bee 0x380e36788ba9c03 0x82447285531be9 0x22741e28377086e)))) (q (q (q (w 0x27f44578df707da 0x2084078895c9c0b 0x22446fb80591b12 0x31ac0da4df79c0a) (w 0x185c2f085d903c2 0x27f44578619040a 0x20840788df11bee 0xbfc56e4c6b9b12)) (q (w 0x12d44818dc29c0b 0x5a46ec8a97113a 0x201c12b85e303a6 0x17840c585d903c2) (w 0x27f44578c6b1122 0x3546fb86190c2e 0x380a703cd891042 0x186c70383831c0a))) (q (q (w 0x31ac448861706ee 0x4041c082b686ef 0x201c0e9816906ee 0x7840da80570bc6) (w 0x20842f085d90316 0x81430b8d891be2 0x27f445782570c32 0x3a408343779bee)) (q (w 0x186430b8a668703 0x18c0a981088707 0xf8c44185eb03ae 0x299e3f38df893fb) (w 0xaac448867316e1 0x19a425a84b705ae 0x14942d0855309ea 0xc441b786b7065a)))))) (q (q (q (q (q (w 0xfbc0a68a671042 0x62c0da89fd113a 0x186421985db1bae 0x213c34e880704ae) (w 0x12c432986dd1176 0xe0c45b86170c2a 0x8141008377050a 0xc5c1b74383878a)) (q (w 0x299e09d89be93fb 0x2dc630b86190bb1 0x2dc2635c05d137d 0x18546b043838706) (w 0x185c30d8a4896e3 0xd8c21b8df49493 0x337a6b0c2050412 0x95c1c188a70282))) (q (q (w 0xe0e2f68377109e 0x18544de4d898be6 0x185c59e49bd8c32 0x5041b94b3d8c32) (w 0x37d651582cc9be3 0x186c36a832d13f9 0xddc42782570c2e 0xadc51e81349bef)) (q (w 0x35341b982ff0276 0x37dc45d8363066a 0x10dc104820503b6 0x213c161838304ae) (w 0x186430b85db06ee 0x28f6187836e83b7 0x37de1bb884f04ae 0xcb419a86d51175)))) (q (q (q (w 0x20826fcc6170c36 0x213c6fc81db1bee 0x76e1c185f306ee 0x14026fbc30f1041) (w 0x76c6e4495b92b6 0x176a0edc3830c2e 0x186430b805f1b12 0x380e2c281da9b93)) (q (w 0x213c701899f1175 0x62c0ed855306ee 0x362430b86190bb6 0xcb451e8820933f) (w 0x2cf456782db052a 0x13f44cf88390356 0x95c2198dc907de 0x76c1c18377109e))) (q (q (w 0x186430b8dc089fb 0x185c6c485de933f 0x2b3c0f085d8959f 0x2b3e1c186190c2e) (w 0x224408380ef1551 0x22741e2855311ca 0x76c1f183e703be 0x176c1c18acf09fa)) (q (w 0x185c56784fd0bea 0x22c46d41db8c32 0xa0409e87ae8707 0x213c12b833506e6) (w 0xa043d744fd86ee 0xa1c1448dc491cb 0x2242554c1690552 0x16dc3448acf9b72))))) (q (q (q (q (w 0xc3c1b7832d1552 0x213c12b86190c2a 0x30bc45d4aa986ee 0x26f634589bc9b13) (w 0x36226e0c4f305a5 0x185c30d832d066a 0x2aa44de88209b8b 0x37262f28dcc9553)) (q (w 0x253630b861b1299 0x16da6e6c0870829 0x5bc1544e038d12 0x38261968de69c0f) (w 0xddc42788c11a5a 0x383667985a09c17 0x5142588e0b0aa6 0x8041bb8285109e))) (q (q (w 0x382e55488a7040a 0x383e0ca8b8712fd 0xcb44d08a0d05b9 0x213c12b814106e6) (w 0xa5468e4a0d86ee 0x283441c4d1d8ce6 0x22bc40385e71c1e 0x213c4c088b703b6)) (q (w 0x28361bb8aa91c16 0x12bc50683c51b99 0x2aa41028201050a 0x347416c4a0d86ee) (w 0x1bbc48a4dcd9552 0x1a403582911c23 0xcd46f482d312fe 0x13bc6e68839032a)))) (q (q (q (w 0x179c506888310d6 0x2aa40ed88af100e 0xddc4278981116e 0x38244634e1384ae) (w 0x156c1e688bf1c1e 0x28344418e13113a 0x260445b85e71c16 0x76c4578377109e)) (q (w 0xb72506caa9100e 0x194a68ec35f1a3a 0x185c2588e098dba 0xf3448a4e0b8c2a) (w 0x199c14885cf0dde 0x21ac19682d3059a 0x245641c81db115e 0x2272645c3cd1915))) (q (q (w 0x1b542a98c8b0b0a 0x75c034806b122a 0x186c6e68839032a 0x201c2f382570c2e) (w 0x283445d81db115e 0x37146f84dcd9552 0x384e1bb884f04ae 0x2b62038c6fd00e1)) (q (w 0x1c437ec3d701f2 0x21ac709889d17e6 0xa40ed88af0152 0x2b6668e88388153) (w 0x95c0e981d70152 0x22bc40385e71b9a 0x22ec70588a703b6 0x8045548285141a))))))) (q (q (q (q (q (q (w 0x2b62054c377040a 0x76c45780a9032a 0x2aa450688bb100e 0x186c63b86cc8153) (w 0x23a444885350c2e 0x185436b8653090e 0x229c05488b70c2e 0xa1450688bb1c16)) (q (w 0xddc10282011552 0x1a403589148153 0xd7c41c81951bd2 0x194e0ed88af04ae) (w 0x1b3a474c1951915 0x194c48ac6170c36 0x220a329c0a90bc6 0x194e05486530bfa))) (q (q (w 0xcb41b9814311c9 0xddc4278257122a 0x2a43288653100e 0x1a7c29686b28ca7) (w 0x283632880a891cb 0x2a9a554c5ff0151 0x95c4fe4aa786be 0x333a56cc377109e)) (q (w 0xb3263bc617065a 0x20e45c3c195170e 0x347663b81db115e 0x2b4408480730e7d) (w 0x12dc448868914c2 0x54c30c861b09ea 0x186c68e86cd0aa6 0x253444e83cd0c2e)))) (q (q (q (w 0x17f444181db115e 0x8045548807050a 0x2a42f18377040a 0x194e32988a7141a) (w 0x253619683351bcd 0x13f632984fd1175 0x10cc6b085fd07e1 0xb0c32981db0152)) (q (w 0x19c415c4a0d86ee 0x20840b48507050e 0x25fc1bd81d305fe 0x178c12b8a0d1a9a) (w 0x194c45d83350152 0x201c0ca8377109e 0x28360ed88af09fa 0x283468ec5531be9))) (q (q (w 0x22bc27e8807032a 0x194c45d833503b6 0x40a27ec377109e 0x37da506c50318ba) (w 0xb641bb884f052a 0x213c12b894d06de 0x20e432988bb06ee 0x37046fa44fd89fa)) (q (w 0x25360ca83351c1e 0xb6441c8aa9100e 0x76c45780a90bc6 0x194c45d8377109e) (w 0x232a554c4fd113a 0x174437886c10186 0xf3420181c300d2 0x17f42de88830746))))) (q (q (q (q (w 0x5ac19883370e4a 0xaac1b7816902de 0xa5441083110552 0x182c403894d1072) (w 0x95c43586190c2a 0x76c45780a90bc6 0x194c45d8377109e 0x19cc14384fd113a)) (q (w 0x2a605485ff1552 0x77e02b81df0371 0x13f60dc805f1929 0x141a329c05f0a05) (w 0x194c1f88aa98b0a 0x130c0ed80a90866 0x1b544d888388ca7 0x62c30b861b1492))) (q (q (w 0x294a62ec5530152 0x199c62e4a5383c2 0x2a40c58c8b0b9e 0x76c45783cd0bca) (w 0x186430a8a5298bb 0x317444e4a538152 0x2082329c8830ca6 0xbfc18781691416)) (q (w 0x201c0db836f03a6 0x1a2427a8a530d82 0xf342e785d10cca 0x2a40c58257040a) (w 0xddc42786531176 0x76c45788830bca 0x194e3448a52836f 0x8140db889d09fa)))) (q (q (q (w 0x103a0dbc0a903b6 0x12bc0ef84fd876a 0x6e402f8201050a 0xddc0548205036e) (w 0x1cac3c641b783b6 0x6de32981b698bb 0x26f426c80e11041 0x17c2e781b90cca)) (q (w 0x338c20a83a3078a 0x77c0c584ab0bfa 0x76c45782050152 0xfc2329c1b71122) (w 0x7845024d6180be 0x16e432885a8940b 0x5a40a981030072 0x201c14281d30962))) (q (q (w 0x4c02d83c3140a 0x95c30a842d0402 0x2a40ef818b06ee 0xe60db820503b6) (w 0x7844de8c9b1041 0x2a410280390372 0x194c0db889103b6 0xc44483836e8073)) (q (w 0x2cc4339805f037a 0x26f44418a531042 0x178c2f385e5100e 0x2a40ef82570072) (w 0x213c0ed88af040a 0x31dc56c403986ee 0x229c01c88bb0dba 0xc444bb88ba8073)))))) (q (q (q (q (q (w 0xcb441089150a6a 0xf0c2de8ad90d16 0x74c328801302d2 0x8140f088070372) (w 0x95c30c8615085a 0x213c01c80a90316 0x22bc44185e506ee 0x7860db889103b6)) (q (w 0x2dc4216c1690551 0xc4435b8d3b0cc6 0x1ed434588210a6a 0xe40db889103c2) (w 0x27420f0c377109e 0x1a7c37585cf07aa 0xbc06d84450cbe 0x293c69d86b70d76))) (q (q (w 0x62c435860b0622 0xfd40ed88af0152 0x14d41bb884f03c2 0xf5601c81b71122) (w 0x26f4345899b100d 0x62c12b86190c2a 0xf5441046538152 0xf560f085fd0ca6)) (q (w 0x20841d183111a75 0x179c40389bd140a 0x18540f085fd07aa 0x22440ed88af0152) (w 0xddc4278039036e 0xe434188b68073 0x31fc142403994a6 0x81401c82010372)))) (q (q (q (w 0xe61bb81db0152 0x1ad2054c1410b25 0xe432a41b78d3a 0x1b940edc6150c2e) (w 0xa1629a897683c3 0xc4434b86851122 0x1a4445d81e1109e 0x229a0f0ca791042)) (q (w 0x76e0ed81e10dc6 0x2cf42ed89e51071 0x13520f0c6190c2e 0xca41c34377896e) (w 0x80601c82090402 0xf5645f86651461 0x16420edc5fb03b5 0x153427146538ab6))) (q (q (w 0x17602e83f08d23 0x201a34bc1690b79 0x156c64647b5937a 0x245617f8d00920f) (w 0x16342948aaf0d85 0xa2c154499b8d3a 0x281614782cc93cb 0x294e2ae862b0d85)) (q (w 0x2df456cc6f50ef9 0xdd422482130c3e 0x1a7430589770d6a 0x2d142e74b719762) (w 0x323637b8bda98ef 0x1b0a396c72d0929 0x195a6e0c46508c6 0xcc45e34dcd8bfa))))) (q (q (q (q (w 0x12b625685a09bcf 0x37de39281930de1 0x382e34f85090d65 0x384e35083090d69) (w 0x267e45783c5133d 0x16f270ac1ab05b5 0x22ea70bc17f0d16 0x165a524c55b1492)) (q (w 0xe8c70b45338a66 0x386619683709c2f 0x386e231846707fd 0xcc43944e1d8746) (w 0x37cc0824e1f866e 0x388e09e83709c43 0x3882712c32d0581 0x4ca6edc2951bb6))) (q (q (w 0x6e400d805b022a 0xb6421b8209040a 0x376e0a482951bb6 0xb640d48df31975) (w 0x23042a982951bb6 0xa43784ddb9c4a 0x2fcc0e981d701f2 0x18bc6da823d05a6)) (q (w 0x182c3ac872f0f0a 0x12dc5fb4e2190d6 0x12c42f686569c4b 0x3c40818055014e) (w 0x185421982050c2e 0x52410289bf0072 0x22bc7108e251122 0x11b42a986bd129a)))) (q (q (q (w 0x34b42af869d0d8a 0x213c6ed8839066a 0x40403c80a680ab 0x37ec21982051a36) (w 0xd8c21b89bf026a 0x201c104c2050412 0x154c35e814900aa 0x213c6ed88391a5a)) (q (w 0x40c03f8c2480ab 0x383c6f980a7115e 0x141440383c518d6 0x1f9c0a489bf0412) (w 0x154c35e8433040a 0x213c6ed88391a5a 0x345202ac055113a 0x1cfa102c0551bb2))) (q (q (w 0x15cc0848ad11b0a 0x554102889d19ba 0x3a4567405580aa 0xd8e5e581d6840b) (w 0x2dc23f3c36f065a 0x16842a988c106d6 0x1f9c13287af0962 0xa74102810300c6)) (q (w 0xc444bb85250e7e 0x201c02a88210292 0xac40b588128fcf 0x2dc6435860b159f) (w 0xdd41b78337023e 0xdc2724dd9808e 0x37645be8b709bb7 0x4143f380d5008e)))))))))) (q (q (q (q (w 0x25dc34e880715a2 0x15441083110292 0x1cfa3f3c8a7109e 0x41403c8205840a) (w 0x5243f3810915a2 0x154410884f0622 0x47c1b847e7914e 0x20e419a8a1516e3)) (q (w 0x213c18889770fce 0x1f9e45380551042 0x1541a586e70401 0x41455c82048403) (w 0x33b2102c2db15a2 0x208450a8ab981aa 0xc74100883900aa 0x229c3f380551042))) (q (q (w 0x42403c8df280ab 0x15e43664201820a 0x22ec36e86170c36 0x1ed202ac8a700aa) (w 0x178c0ed88b70bd6 0x185430b8d688f6b 0x1542f188a70072 0x1f9e02a87b51106)) (q (w 0x17ac6b4cd691105 0x22dc01c86150c2e 0x1542f188a703b6 0x185c2f28d689bb3) (w 0x76c45b80390c2a 0x35a602a85e3114e 0xe430a861715b5 0x2b6e02a85e3114e)))) (q (q (w 0x201c6b481e1115d 0x208402a85e31bb2 0x78656d884f0fce 0x229c2bc8df91345) (w 0x2b6c42787e71042 0x37644038b3d1072 0x78445d85db0316 0x185c6b488af0c32)) (q (w 0x1eba02ac0550bc6 0x121c25785950286 0x1f9e6e681e180aa 0x229e01c86150c2e) (w 0x56dc0550ab6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,67),(5,9408893426019696132256),(6,17181909205),(7,1040455223880638626),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(25,103366240837765),(28,1925297),(42,1925216),(46,1035941177416278159),(55,140200686051494),(56,21763099804354644795244548),(59,7674750854956036792455),(72,1491011),(84,53332622934081),(85,120960709206197),(90,999914026980032660),(91,6493974569610130817159),(101,120960709206217),(104,9445881514501254799550),(121,1794263),(122,116560313360519),(133,954875284611965088),(140,36875705900513246224818197),(148,118211795869897),(156,8191336257911895769230),(165,70729281746455554384216209),(171,311994441502525245713119985710),(172,4706091024657542299553403883536518),(173,9445881489759424290976),(174,9445881511201511907504),(175,574474002033391393989526339718),(185,1315075283132653572),(186,1315079681447600132),(196,810742502202318980),(199,3837138965954975301639),(206,727940178971584252433408524294),(207,10847144907794660253702),(208,10847144912193109417990),(218,819750800968704134),(219,8523710524),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981531652230),(227,14161526967),(237,2040043),(239,1035925232752582793),(240,1058460824886820929),(244,121506840191070),(250,130857387614409),(252,1806001728584532012),(256,129204764352672),(257,12685050031),(258,8670825499188741505077),(260,628944572540094699035971362976),(270,249),(272,1153052362061512877),(285,30239925592079),(292,633902378396380561943999946914),(295,8633945524590058242210),(298,9445881505702812704928),(307,32038895664264827462058000),(308,8633945523490613698722),(310,8633945523490613641361),(315,869298093987987519),(322,69825498619964),(329,14905230450026009223186),(342,382843355278901268),(347,103366241058964),(352,12752183477),(377,9003029036947452944562),(378,8191336258459906752654),(380,1099002567986733211),(381,292766963879641105),(382,99517749035156),(402,12886450356),(405,9445746397715198877729),(416,38085074311363111413989420),(418,15101141125),(419,9408893426020367302818),(427,9408893424920318804130),(430,12282405039),(433,57430728741723774992588808),(443,50583374045252),(445,463904850171043881),(448,14295392392),(449,15101141161),(456,80273342496835),(460,26374619235),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(469,1459208065542299652),(470,1459212463857246212),(481,954875284611965060),(490,4058752127208505663561),(492,12027664488512367419398),(493,12027736546106405347334),(494,12027736550504854511622),(501,16846143703),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(512,100617260679231),(525,46733606690866),(527,8781695141208057831625),(530,15053020595190753755202),(532,923326993851793540),(533,15034196180),(534,90713736257586),(535,932334193106534532),(538,986377388634980484),(540,119860593524899),(557,130303671771268),(565,38387453479846891496267846),(567,7933005284632488460420),(568,1098999269787607236),(572,1153045214564843713),(574,92919471177863),(577,69823399128548118870745222),(598,8302034753246343725201),(608,14757823148216879308818),(615,981902380739747986),(626,120960574849172),(630,34088551882774),(638,959381083329708168),(646,67076383842349),(655,46733606707253),(665,436895898468458528),(677,73753035303672658330419332),(680,213312571277356),(716,35738154827793),(726,26106183779),(728,14832099388),(732,129757942939812),(735,172881056005563541084852520398541734068228),(739,4095641109555126394930),(745,4464607518428148080678),(759,120960574963908),(771,17114800329),(783,200118431744044),(787,9003029034199143522468),(791,1648378493358686254),(792,1648386740299874350),(800,1144045712428351662),(809,572010485164728400),(840,73752740119739232385859780),(841,1148554810553598177),(842,72241878047169870755922121),(843,1099008066618687525),(854,139654822838458),(885,22972247214609227875139588),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,9187523508076727451740),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,117110136324243),(894,3837386685925653004295),(895,127005875388585),(896,4021858626415561875526),(897,9003029041896664555698),(900,3252503),(902,3350807),(904,3219749),(905,3252517),(906,3285285),(908,3350821),(911,3350823),(912,1769972931565568044),(913,14757656497436332810258),(914,1783483730447679532),(915,14352044320389790793794),(916,1819512527466643500),(917,1842030525603495980),(918,262472305868950137102397882384),(919,14499618272979467206722),(920,14942340130748496445506),(921,3187007),(926,3350847),(927,129202415255684),(929,3219781),(930,3252549),(931,3318085),(933,3187015),(935,3252551),(936,3285319),(938,14647120165776485146642),(939,26643054691),(940,14610298737421724516418),(941,27381252195),(942,1121517267924459668),(945,3318097),(946,27112816739),(947,3318111),(950,106115422920873),(951,80273342496875),(953,756685010740740136),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1143994578694602878),(964,963850593599782998),(965,1819515279198765102),(967,819735405523927094),(968,1035908187637710950),(969,1008886589873487968),(970,123160269398220),(971,1053969319149887660),(976,100617461989524),(977,810728206269186100),(986,129204763828297),(988,140752589668497),(990,1153061707239112827),(992,122606351818844),(994,99515802632276),(995,959374476796403762),(997,127008694149255),(998,140202833838287),(1000,120960574963913),(1002,126458267238547),(1004,8117526758669507674244),(1006,15034196175),(1008,9408879921819226218658),(1009,5704917069),(1011,71939794188729651965968449),(1012,123314344747336099095494722),(1014,8634058124478226407589),(1020,2150098844208105591415719610859524),(1033,2150098844208105591415721020260358),(1044,8560239617486827618436),(1045,117111948648584),(1056,123709353959560),(1066,13490266272),(1067,1117012568181407864),(1069,123708548120709),(1071,8560329705973257527465),(1073,105565264355476),(1075,1153052362061652173),(1076,9408884439714182586569),(1078,9408893443614701092999),(1079,1148555906575147156),(1081,1116972980930379896),(1083,1035937876733272169),(1087,1035937873579024425),(1107,129206105915457),(1119,463922444504809545),(1120,8523595838),(1121,51682885672982),(1122,59379802611780),(1123,69825297276990),(1124,3837386676579804168214),(1125,463922444504735766),(1126,1071984270166614182),(1127,1153061708313116883),(1128,572017629976780822),(1129,1013432525396541492),(1130,50583374045204),(1131,1837535725022232626),(1132,119859519611035),(1133,1843336),(1134,1053948428495978658),(1135,1581192),(1136,9408852909568585629841),(1137,120960574963893),(1138,7248502869),(1139,12950091770787864870978),(1140,31435871762645741338026025),(1141,9408852909568585900192),(1142,15100706952),(1143,123709488177287),(1144,17114521810),(1145,17114521813),(1146,810717207931289652),(1147,123154429902912),(1148,9127592000),(1149,17114259622),(1150,1148518521032097934),(1151,17114259634),(1152,9003074081740625051817),(1153,127008023134409),(1154,15101255890),(1155,55313042265356193239851081),(1156,9003024534998502449353),(1157,122060220735623),(1158,572024229194113079),(1159,53332018872388),(1160,2435213424755130548228),(1161,17181909193),(1162,12684615777),(1163,2990417),(1164,990909029768831124),(1165,1153027620096778400),(1166,1153045214430568608),(1167,30240126828564),(1168,959359089606295592),(1169,756686656652083240),(1170,900801844728102964),(1171,1143996227424780340),(1172,262470492037476332793191841836),(1173,1098981675319328915),(1174,1098995419684708499),(1175,140754602696880),(1176,33539064520742),(1177,104465886945415),(1178,106115154387079),(1179,1058450378318725252),(1180,1098981675453816980),(1181,1044947826982305928),(1182,1053947328648847525),(1183,118211594494087),(1184,69822882570179408582426756),(1185,104465886994601),(1186,810736450055700532),(1187,954851638131720256),(1188,963858837386477632),(1189,1044941227764777096),(1190,38387232159450402621153321),(1191,127554691555464),(1192,47834460618772),(1193,9445881507354093740240),(1194,1148541612789596302),(1195,15101255878),(1196,69825498669118),(1197,122060220588198),(1198,12953223304),(1199,46733808001044),(1200,17114603728),(1201,77379886544987041975279776),(1202,1153027620230996128),(1203,1499299),(1204,905329639316308104),(1205,8188076085),(1206,117112082866324),(1207,110511657222289),(1208,1121526065158439108),(1209,88515048603696),(1210,14832607354),(1211,8523579452),(1212,1099005867595538637),(1213,1071984268421759057),(1214,571992890495336480),(1215,571992890495352870),(1216,2040040),(1217,869298093920936096),(1218,69825162911797),(1219,1114133),(1220,32989040255012),(1221,9371954918370892693659),(1222,4058752127206357917734),(1223,1044959372659728548),(1224,6174507059),(1225,45633759518740),(1226,572010484829143110),(1227,13540387581146570522690),(1228,274854729019115366590001463342),(1229,2576121064631737517063753284665388),(1230,572008834085085206),(1231,1058446529088241735),(1232,35737685065760),(1233,34088551882790),(1234,262468981064678267941168398340),(1235,144296838723723621971026709771024144056324),(1236,896273505820680260),(1237,130300315705397),(1238,3837233538248413872133),(1239,631416522429119516040705622086),(1240,105007051849766),(1241,6510215200),(1242,91812912316438),(1243,1153061707440578750),(1244,572010484829167686),(1245,1098977826827305021),(1246,129208187003049),(1247,76774980764688875326275726),(1248,81919790981188),(1249,16845209692),(1250,15905800284),(1251,15905841244),(1252,9003065050900527857812),(1253,9224471039422762541239),(1254,12953510066),(1255,53332622876704),(1256,262470492037476336092465086468),(1257,77077654932443652016119970),(1258,8523710556),(1259,571992890495377446),(1260,122601385640006),(1261,604184865207614306663943946248),(1262,50583239802933),(1263,53332018872373),(1264,1099005867595169861),(1265,69822679752751),(1266,32989308690468),(1267,14295834771),(1268,436899746289025041),(1269,5704704053),(1270,77380034150470326601253037),(1271,35738289086496),(1272,1148555905367113890),(1273,30240126844950),(1274,114905475416096),(1275,140754200363189),(1276,50583239548948),(1277,1153027620096827559),(1278,4362584112),(1279,9003029041897000100018),(1280,103366241099924),(1281,67076383940677),(1282,34088820334630),(1283,32947139699609123953328172),(1284,9408893420521936748706),(1285,1098981675453816996),(1286,69521167673662057521348756),(1287,8634116660276118233255),(1288,1098981675453817005),(1289,67623992074260),(1290,32989040254996),(1291,35737819324436),(1292,53332018855953),(1293,3837386668333064380454),(1294,59379802611732),(1295,8633945525140149616802),(1296,6174695484),(1297,50583239688252),(1298,117110136520868),(1299,1098977826827509908),(1300,108307600261140),(1301,69825297104947),(1302,436895898602676292),(1303,53332018872340),(1304,4058752127208774099017),(1305,1148555359906652350),(1306,140203706245310),(1307,17614096554156082120664082384234659886),(1308,47834460635158),(1309,314473646127153998484904353836),(1310,35738289086512),(1311,391851654179504150),(1312,1044959372659425413),(1313,1008923427472842921),(1314,572010485164728352),(1315,1148555359906676919),(1316,1058446524256346199),(1317,16443228343),(1318,8523620405),(1319,50581561843732),(1320,810740302977540228),(1321,572024229798355023),(1322,3557179412),(1323,12752183347),(1324,120960574455941),(1325,1098995421160833093),(1326,1098999269653364937),(1327,9371909852130196578344),(1328,9224471039422963835027),(1329,140203706269883),(1330,9445804950007913455761),(1331,76774980764688875326128161),(1332,16712007893),(1333,936841641964216462),(1334,62871669684270893737582734),(1335,5704687666),(1336,14899929301),(1337,10738630665),(1338,311992929939422362203222278210),(1339,110512261300372),(1340,16712007861),(1341,9002875904114224939156),(1342,99517748904069),(1343,12886450351),(1344,15905554492),(1345,1013430876867526816),(1346,1099005867595505828),(1347,8302025743298712887456),(1348,1098996520874180756),(1349,8187977788),(1350,8187977781),(1351,5839167508),(1352,5839167541),(1353,1153052362061488304),(1354,4058752127208035762198),(1355,5704925204),(1356,9408915964908889538722),(1357,1013428127752904902),(1358,1040455223679312073),(1359,14430027923),(1360,9408965501208202059959),(1361,103366241173652),(1362,1144050652847767612),(1363,1153061709118447799),(1364,140202162667718),(1365,109413689344135),(1366,77379554490088414751883468),(1367,314470321470415540720478142508),(1368,468430991665971238),(1369,1071984270166646959),(1370,527425932019624851274736910463),(1371,4058752127206894788649),(1372,1581077),(1373,1153061707440644241),(1374,1076417492458979366),(1375,1153045213624926303),(1376,8523726942),(1377,9445786914167584997536),(1378,1153045214564835488),(1379,1153045214095081632),(1380,1153045214095073440),(1381,9003060563795521085588),(1382,1071983720075149383),(1383,262463237818372264576912883718),(1384,1310853),(1385,117111142907997),(1386,2040039),(1387,77379886400860857709117600),(1388,1643872141999194156),(1389,1058456421874196545),(1390,8523522108),(1391,1044962122310475847),(1392,107764153352301),(1393,1153052362330136752),(1394,9999933525),(1395,1044962122310688903),(1396,117112082825397),(1397,124807187701924),(1398,124806717800596),(1399,118211795779765),(1400,15503769766),(1401,3837283095438514528273),(1402,77379886400858108795830432),(1403,100617260441735),(1404,100617260630151),(1405,127005875388551),(1406,1153027619627049120),(1407,463918595878494230),(1408,2097401),(1409,4058752127208035786790),(1410,71335183601388607151308932),(1411,68010268644528307246350356),(1412,8560329696077853819015),(1413,140202833797330),(1414,12282282047),(1415,12148162693),(1416,8486367012868504215616),(1417,122058073039008),(1418,9408893446911222489250),(1419,959359089606967336),(1420,77379886544978794094362786),(1421,1153045212618539184),(1422,5704925237),(1423,130857454854342),(1424,9002970490149545255045),(1425,12953510054),(1426,8523726910),(1427,9445881505702812680354),(1428,1153061709118423103),(1429,17114259637),(1430,77380661348783180349800610),(1431,77380661348778229326250146),(1432,1013420430365892744),(1433,8486403092793753395252),(1434,77380661335249838392287394),(1435,7785350250756844961924),(1436,54432000286740),(1437,1044935730206638215),(1439,1148544913740587177),(1440,1013427027099844741),(1441,382843355748802580),(1442,2150190453584585897409895756611588),(1443,752158315597078564),(1444,752191854459879465),(1445,4058752127208773836841),(1446,17181909173),(1447,8781690634858913144998),(1448,490942942623146004),(1449,34088551628819),(1450,12953510069),(1451,9999671349),(1452,53332421550148),(1453,69825498669088),(1454,106115690905654),(1455,77078171589914098054824056),(1456,45633893752854),(1457,108313439215748),(1458,3837386691973973729321),(1459,981897982156210240),(1460,247725470047715335),(1461,1144034165945630846),(1462,876604),(1463,38085074315869460290191404),(1464,418870503634599957),(1465,876636),(1466,549493036112371767),(1467,14430101702),(1468,6174507067),(1469,753723),(1470,69827176046639),(1471,6174711875),(1472,262470492148165809933201719312),(1473,1040453574143418569),(1474,9408839382824302059682),(1475,3837386676580274069545),(1476,30239858483222),(1477,247725470584791078),(1478,311992929976338370547801489474),(1479,6174416941),(1480,6174548027),(1481,1004420927289540672),(1482,468430992672219143),(1483,1153061709118365886),(1484,1040455773166575782),(1485,11732696752056584101934),(1486,9445881511203122577584),(1487,8523702366),(1488,69825297104955),(1489,69825297129531),(1490,1153061707843354814),(1491,8781713155604889338001),(1492,8781695141208057897161),(1493,1013406682913554568),(1494,8560194582591139094664),(1495,572024229395554336),(1496,69823350923296),(1497,1004420926618452022),(1498,3837359659931050491912),(1499,108312969494662),(1500,3837359656632179630088),(1501,3837107435808439205893),(1502,123314455468331288261861442),(1503,1148555359436914878),(1504,127008023158985),(1505,105011884277854),(1506,1148548761762906235),(1507,69826370846779),(1508,9003020034147855515796),(1509,104465887019047),(1510,579421832775745762476176982148),(1511,17613995152012189008475724079551266820),(1512,32947139699609123953328189),(1513,1837529677708247086),(1514,166075409194554278433489542603624016920582),(1515,6174761020),(1516,1148545463832297638),(1517,14905446628855839596585),(1518,571992890025566240),(1519,1044962122311065775),(1520,981902380337037398),(1521,1148544913472413897),(1522,12684615772),(1523,1148548762098712766),(1524,122060220833990),(1525,50583642480708),(1526,9408893441963420123298),(1527,3837386668332527419400),(1528,9445881510651621875888),(1529,47832447107091),(1530,14899929159),(1531,67075914219597),(1532,887266306096152584),(1533,3837314627233714348040),(1534,6510329888),(1535,9445881505701806047394),(1536,8188076097),(1537,122408425186410819356295234),(1538,1004420928631717972),(1539,12148088979),(1540,1004420928095387712),(1541,9408965499558397796542),(1542,436899746557460497),(1543,1053948428160475298),(1544,140753260757118),(1545,134153036538019),(1546,122060220809287),(1547,127008023134343),(1548,8560226111637156855941),(1549,70126220951332925597876358),(1550,1044949476249747589),(1551,9002970490152766840979),(1552,3837386668332997222436),(1553,139654822863034),(1554,1040453574143000708),(1555,52292129844532700460974216),(1556,633902377916819282314099179665),(1557,1153061709118161071),(1558,1843348),(1559,1148555359906619582),(1560,4021732521227411881988),(1561,269898736994379865885369737277),(1562,463904850171019311),(1563,463906499438460975),(1564,463901001544548359),(1565,468430992672694351),(1566,1765480330611507246),(1567,752161617823416390),(1568,140202431144134),(1569,631416522428763731119649030182),(1570,67077457584181),(1571,4501482968534873391141),(1572,8560257636834548449415),(1573,436900845800652817),(1574,53332622876737),(1575,515044718053547161498277707908),(1576,1153045213558153376),(1577,1315079681783144452),(1578,8302021209458958532742),(1579,1121513419298078868),(1580,129206106529876),(1581,110513066606725),(1582,1652879341253935148),(1583,8486515702034146590857),(1584,127556503502957),(1585,127557107744932),(1586,1153049061915992240),(1587,1044959372659204229),(1588,140204444647617),(1589,628940642682630724100044357767),(1590,100617260531847),(1591,131404995559591),(1592,87970863521925),(1593,2039989),(1594,118209782030471),(1595,144297005627753958997277645950011090026500),(1596,7785431311700773118084),(1597,2040009),(1598,1035946125218177158),(1599,1187975),(1600,831924723608170158329017245737),(1601,1747425245675167748),(1602,17114341552),(1603,9003056050848098713748),(1604,959370086871089300),(1605,3837386689776091471910),(1606,2150098845719447346883892655210500),(1607,1099005867595309229),(1608,1099008067021627556),(1609,463922444504834121),(1610,14430150854),(1611,120960574890132),(1612,12752183335),(1613,8523522101),(1614,436899747497435168),(1615,53332421566496),(1616,50581897322528),(1617,1153045214564786336),(1618,52232909922324),(1619,99516540919941),(1620,12818833518),(1621,14899962071),(1622,35737685082148),(1623,12282282131),(1624,1126034062765080754),(1625,8523522113),(1626,6510256195),(1627,9002898420463094104198),(1628,1099005867930976420),(1629,100617462030484),(1630,9933299848),(1631,3691421716),(1632,549493036112338997),(1633,2040021),(1634,121502545084448),(1635,120960574890165),(1636,127008023060627),(1637,8523579457),(1638,572010484829167681),(1639,1153061708313141438),(1640,1153061709118496990),(1641,120960574963860),(1642,5839020054),(1643,35737685082132),(1644,130857387704518),(1645,1013431976714698897),(1646,12148015251),(1647,4362469408),(1648,53330676531260),(1649,1044958822098567304),(1650,4362584096),(1651,6510092350),(1652,13490192519),(1653,140203236450505),(1654,1581204),(1655,140754602811582),(1656,90720447922309),(1657,14832099393),(1658,5903624693511411515460),(1659,999914030134444192),(1660,99517144924307),(1661,981901280825409620),(1662,1058464124227739829),(1663,1098994319703179412),(1664,8523620412),(1665,959377232555573308),(1666,17114341545),(1667,13490266260),(1668,5704802357),(1669,20272877106370138091793196425368715270),(1670,2576128490155799620174094440783916),(1671,9408965504507206680751),(1672,1787953244006555652),(1673,14430126287),(1674,15101075604),(1675,13490094225),(1676,92919471177873),(1677,11342610577),(1678,1004372540053184550),(1679,571992890830938144),(1680,1098995421161300116),(1681,1044962120432017577),(1682,7674606730970861240456),(1683,118209647952019),(1684,2089209),(1685,1076417492459208774),(1686,69825297129527),(1687,140752589652169),(1688,15089819494550180372486),(1689,110511657222279),(1690,1013427027905642644),(1691,122060220784775),(1692,136904768733399),(1693,53332018757692),(1694,8634089656273023344775),(1695,604184865207686419244234604676),(1696,631419243840446821342454792354),(1697,16712007905),(1698,129208120156232),(1699,572010484829003831),(1700,9445881507353758081184),(1701,77380070940361938091606176),(1702,571992890830938160),(1703,1153061706366836926),(1704,67076383744045),(1705,127006882062505),(1706,3837386691974174916615),(1707,50581092057133),(1708,391858251249369095),(1709,1153061705090981983),(1710,69826371133527),(1711,2150158270771006118239627001348102),(1712,1035941177416278183),(1713,16711950517),(1714,140202833797318),(1715,252563344724350999821138575364),(1717,3006791),(1718,15906611322),(1719,53332622876752),(1720,118211795820692),(1721,1067469673342738564),(1722,138003609215174),(1723,9408911456363406213310),(1724,1148541614467727558),(1725,53331213156369),(1726,53332153114644),(1727,1153061709118447809),(1728,10256777048639016419346),(1729,122060220457095),(1730,122060220211335),(1731,69826371084375),(1732,9224444022773136212094),(1733,2576128491667288936085707345477676),(1734,8634089656273022886021),(1735,53332622811168),(1736,17614096554156082120668583234478915601),(1737,1071984270166646950),(1738,130857387352233),(1739,628944875140655635248625090734),(1740,1071984268623061157),(1741,163426221028544491710826299398),(1742,1008926177124515936),(1743,262470492037476332790507159556),(1744,6510329921),(1745,4058752127205888016406),(1746,14899929235),(1747,1153045214430625985),(1748,999917325514866823),(1749,67103316016415099577221252),(1750,1144013267573112852),(1751,572004986935435337),(1752,8560329705974398263431),(1753,119687567288493311217205314),(1754,1648378493358686257),(1755,50583239622709),(1756,5704745013),(1757,17614096571487847391846150224063021060),(1758,262471096943157547919076810818),(1759,120960574890117),(1760,69827176308815),(1761,8670924587728272531620),(1762,1058464114294644791),(1763,1058452028123439230),(1764,8671014666863148605543),(1765,10737868853),(1767,130857387704486),(1768,9003074084491081621668),(1769,14295670944),(1770,1071984270166999175),(1771,129208187412615),(1773,990909025943101573),(1774,2150187984958800258232302042628102),(1775,32040297801484556246286402),(1776,2040001),(1777,129205569839230),(1778,53332488618001),(1779,69826370871355),(1780,3837386668332997222408),(1781,71939757281747201695604808),(1782,423386199232012307),(1783,122058542678043),(1784,53330676531248),(1785,129204764188806),(1786,572008833883758630),(1787,17613609726801645310645872814238875652),(1788,1058467962585342007),(1790,14295498899),(1791,15101255893),(1792,77379554490088414751850656),(1793,1062977070576607396),(1794,12684615765),(1795,270245118056144901),(1796,9408911464061128679632),(1797,7248535643),(1798,8302034746646522224705),(1799,38387232159441056772317225),(1800,3173137230899041058820),(1801,7248240693),(1802,127006345191593),(1803,1062973769021464645),(1804,105007723020320),(1805,468426593351049284),(1806,887266307572621385),(1807,14905541226988472623148),(1808,319883870053746837115137639095955494461481),(1809,35738289143825),(1810,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611282,get4 s2611282 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611282 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc1e28cd9115d 0xcb459ec8c7132a 0x156c30c86170582 0x1eba66cc0551176) (w 0x37362ca8d698922 0x22ec56d8cd91105 0x38840a08d8e99b3 0x1b244ac899508d2)) (q (w 0x20e44a68335118e 0x15445d855b19b2 0x245413b4cd9900e 0x376602a80391182) (w 0x156c66c884f028e 0x195a66cc0551176 0x1f9c4414dfb83c2 0xb0419688c7117e))) (q (q (w 0x22bc01c86150c2e 0x156c66c82950dfe 0x1eba3f3c0551176 0x11a46c783731b22) (w 0x8f44ca813b028a 0x231c36489590412 0x1f9c41c83351bea 0x21ac30583651746)) (q (w 0x10dc219858b0b12 0x15445d855b09de 0x4ec4e7420999b2 0x1542ad8dd90fcf) (w 0x8244278a431122 0x15445d858b19b2 0x33660a080548413 0x1a8c25e88bf1475)))) (q (q (q (w 0xc3c1ba825f1252 0x33642ca8d8f0912 0x2e8c435860b066e 0x2b6c44180550ab6) (w 0x22ec1048821100e 0x186430b8b3c9b23 0x220c6c880550ab6 0x268256dc8bb15b6)) (q (w 0x5143d78b3d84ca 0x197c2e64d918276 0x185c3048dfa9bb3 0x22ba6fdc0390c2a) (w 0xb6c70a818b1916 0x265445f899e9c2b 0x220c70a832d118e 0x267e02a855b1bf6))) (q (q (w 0x1bbc18681710551 0x17240cf871b0e42 0x231c3648995047a 0x275c19a80f701f2) (w 0x21ac3058289133a 0x267602a855b1746 0x6fc4ce899f1071 0x82441088bb15b6)) (q (w 0xd2c46c8134933b 0x81221bc147086e 0xd2c01c838505fe 0x1a746234205828e) (w 0xcec1c282ff0552 0xe4305832d0672 0x81441c88c10512 0x15445d855b028e))))) (q (q (q (q (w 0x267442782091042 0x15452488a6840b 0x12fc70389108413 0x232c64581970cd2) (w 0x2924161886b117e 0x375c1f748a780aa 0x22bc2f688d98bb2 0xc441048883114e)) (q (w 0x2cac4108619100e 0x81427784330c2e 0x62c47d4209909e 0x37ec45788831916) (w 0x18644278209167e 0x82602a82051492 0x40402b8037126d 0xaa406a81690b7a))) (q (q (w 0xb6c30c86150556 0xa1c339838505fe 0x2cac47f81471042 0x81401c8209069a) (w 0x229e6d080548413 0x20e445385531bf1 0x338402a42098412 0x2e9a104c209114f)) (q (w 0x267601c86150c2e 0x3032104c3170411 0x824427499f8a72 0x82401c8c848413) (w 0x3e43784205840a 0xdbc0e089a28413 0x185c2fb88d893af 0x1c9246cc6190866)))) (q (q (q (w 0x66c37e4adb9a22 0x8e412085cc967f 0xb0419688a6974f 0x74c1438bca981b) (w 0x3bc0834bcb8552 0x185c3748654988f 0x162c0ed80390c2a 0x19fc5064dd780aa)) (q (w 0x354219818b05ba 0x29ce06a8a72941b 0x1224295c52b0849 0xdac2c985951b1e) (w 0x21ac5068a7303ae 0x36441968205113a 0x208402a8ba30e56 0x220c3058337181a))) (q (q (w 0x35560cb8d54941b 0x283415588130cce 0x17b42fe88af1106 0x21ac305816b1bae) (w 0xcdc4038c0d1042 0x28ea506c84f1176 0x164c2ca8d8f1336 0x198c1b5825f175e)) (q (w 0x2e8c50682a91796 0xcb4435860b1176 0x213c606882100aa 0x185c30d8c2f100e) (w 0x182e1968205113a 0x204506c5ff03dd 0x6a4154873f02d2 0xb5c16d8287053a)))))) (q (q (q (q (q (w 0x303441080390c16 0x213c453884f065a 0x22746e288a68c17 0x213c3058839040a) (w 0x268c0e082a88c17 0x4438541c186de 0x30c01688a79b02 0x13b44d182a9009e)) (q (w 0x140a51dc289142a 0x5446e6440b8816 0x102c44181050276 0x3540b485bd0b6e) (w 0x186430a82ab0552 0x182c102889d00aa 0xb5c41082870ce6 0x152205c1c70582))) (q (q (w 0x14d44484baf827e 0x2f2e2c985250156 0x36225d7c055175e 0x1ebc0a88385122a) (w 0xe430b861b175e 0x2ebe102889d00aa 0x1544b7813f0f5d 0x18c5fc4c0d8276)) (q (w 0x40c2de83c517f3 0x224426186890a06 0x4ec30c861501c2 0x227406a8c0d1106) (w 0x266a606c821040a 0x22bc36f88bb0672 0x185c32b85ed0cb2 0x15401c886b0c2a)))) (q (q (q (w 0x164c2ca8d8f090e 0xcb45d78055181a 0x2854154816902d6 0x20e45d788210512) (w 0x201c305832d0816 0x224470b8d3a9337 0x162c30c86151486 0x3036305899b00aa)) (q (w 0x24dc04089870555 0xb6c16b81a9050e 0x3034410899b065a 0x30be09d8104930f) (w 0x54468c4d8981aa 0x341c44184910f5e 0x35402a8d890b2a 0x261c41c8a151b13))) (q (q (w 0x3034410860b1336 0x266e5d7860a930f 0x30361a688c11175 0x266e4cd89870c16) (w 0x6546c7cdcf115d 0x364630c86170316 0x198c6e6c5350d6d 0x261c6c88055059a)) (q (w 0x4124cdc99b1072 0x15407880ab03d2 0x7a44cd889083d3 0x7a64038205113a) (w 0x224410087e700a9 0x7a402a858b1486 0x62c6c741e98c16 0x186430b89a306f6))))) (q (q (q (q (w 0x20e4606840a8fcf 0x201c4c3860b0fce 0xb5a205c1e91042 0x1f9e1438a2b1b8e) (w 0x19cc49b80410b79 0x185416d82d70352 0x140a49bc34b0c32 0xb6c0e381ab1ac2)) (q (w 0x24dc1a58d070866 0x1f9c6c482af02d2 0x1f9c51d88388fcf 0x261c102889d10d6) (w 0x182c20581e91042 0x224466c89ce83d3 0x182e02a8cfd0817 0x102e02a80f10815))) (q (q (w 0x62c0ca8b4f115d 0x1523f3c6190c2e 0x25bc3d74937939e 0x2f2c02a813b0286) (w 0x261e410840b00aa 0x182c41c8d91100d 0x38424cdc205113a 0xdb40eb806900d6)) (q (w 0xb4c1668291126e 0x201c0f4886b1336 0x208430588391b8a 0x2a2305c205113a) (w 0x182c44880ab0a4a 0x81444e89871106 0x2802054c82100aa 0x2a40f482ff0816)))) (q (q (q (w 0xc3c0f440a99042 0x378a054c84f0152 0x2a45d7832d1182 0x2a418e88208153) (w 0x17f44c740a983d2 0x22746c18df283d3 0x2a8c0548553040a 0xcb466c837105fe)) (q (w 0x102e14a82c105b2 0xf8c33385cf115d 0x1f9c28282cd078a 0x2a42a98205113a) (w 0x1f9e6c881d48c17 0x20e46e28ce700a9 0x81444e88210816 0x19a44ef440b909e))) (q (q (w 0x213c20589378836 0x35a42cb440b80aa 0x261e02a813b02a2 0x154c30b861b0da9) (w 0x51c1c2461b8152 0xe430d88bb1c0a 0x37cc495873e8c37 0x12ec1d488a68e7f)) (q (w 0x21ac26b84dd0cd2 0x21ae02a8537040a 0x35408080630fcd 0x61c39f804710d6) (w 0x13443458dc302d2 0xcb43058883130e 0x14dc5aa88390c36 0xde4608460b80aa))))))) (q (q (q (q (q (q (w 0x154c30d860b1c0a 0xde620588070152 0x20e221bc553086d 0xde4410843713d6) (w 0x22421bcc0a90816 0x22741bc843794e2 0xde60548553040a 0x80620581470402)) (q (w 0x141c0d5885507e1 0x12d41a582db028e 0x81444e843313be 0x102c02a80a90aa6) (w 0x10ce100882106f2 0x80610089eb1041 0x80441c89350865 0x227421b83790816))) (q (q (w 0x2a60548553040a 0x154c5248df91071 0x50c132837303c2 0x26745d487af113a) (w 0x17ac45788830cae 0x185430b88070bce 0x2a42f180390c32 0x78602a81db116e)) (q (w 0x178c4de89371041 0x7860f080550152 0x194a100c0e30de1 0x121c36f88bb0a6a) (w 0x185430b86570caa 0x15405485e30072 0xe60f0884f113a 0x179c2f58deb115d)))) (q (q (q (w 0x76c45b86190c2e 0x237a102c0a90bc6 0x81440383798116 0x102e18e8db6840b) (w 0x81444187b51042 0x78442780390a6e 0x351201cc0550152 0x22446e488af0bd6)) (q (w 0x178c0ed88b70072 0xe462c40558152 0x201c46c8055100e 0x22446e488af00aa) (w 0x22dc05485e30072 0x7741c041e183b6 0x1a242da85b7176e 0x201c0f08db10bb6))) (q (q (w 0x22446e488af00aa 0x22dc05485e30072 0x185c30a861903b6 0x13402981d68073) (w 0xc40ec405587b6 0xdcc08e836e8153 0x78623384f883b7 0x2faa102c3d709f1)) (q (w 0x1d2421283ab0a12 0x10de285866a8867 0x13d4285c4691581 0x15e4470460b8ac2) (w 0x15846da8bc68c2b 0x2f5a30bc7251c3e 0x8cc0d046198a5a 0x75230dc1d503b2))))) (q (q (q (q (w 0xa5416c473f80a6 0x1ed635086b48f5f 0x5d40eb81f10341 0x209a30dc61b18a6) (w 0x10f42cb47e78f5e 0x208619a86c4900f 0x1bdc38d87170c35 0xe946b348398dde)) (q (w 0xb4c3078193084a 0x157c19a894d11a2 0x12dc27c846719aa 0x37a462981d4909f) (w 0x1bdc6b38717032a 0x75462981d690d7 0xac1fd86ea9107 0x227647f88249123))) (q (q (w 0x18343098c451099 0x22de18782b0915f 0x1092149c6f70525 0x157c2b0869d1c4a) (w 0x23661208a369177 0x23864198b2b1155 0x24ae2fa84ab0819 0x34ba4c3cb2b1059)) (q (w 0x1c7c30d499b8dba 0x26762d6875b0e1e 0x1ed24dec17503a5 0xf1c6cf47b5860a) (w 0xc07d49df8752 0x1c3f489d10e1a 0x2a2001c5270886 0xd3416b40a98056)))) (q (q (q (w 0x28ae0d985dc8a4f 0x28de34d8bc305ad 0xd0c1a481630415 0x28ee01c82d705b2) (w 0x37c29785411b3d 0x29260138bba9487 0x762551c0df1221 0x2a8a5a7c027005a)) (q (w 0x13d402880c3000e 0x1852551c8c3096e 0x184433546158292 0x16bc6a04ba98c26) (w 0x2eee1d28424975f 0xac212dc25b0e49 0x7625e1c16b061a 0x1c4884bc78426))) (q (q (w 0x20e601788389797 0x2f5e25585fd0819 0x303602880e31221 0x16fa5d0c3391741) (w 0x4122dfc28902d6 0x2740304c1181aa 0x1a9417086c698b3 0x17b43198b1e99ab)) (q (w 0x14fc296875899b3 0x96e130825a99cf 0x20e2130c30913c9 0x303241cc3cd07f6) (w 0xdc24f2c0070186 0x30c5e543038606 0x33f627a8051181b 0x682551caa3151d)))))) (q (q (q (q (q (w 0xf1c1e684250e3e 0x277c3b284368343 0x2ea426b84d90886 0x10de1e684b70512) (w 0x135c26c84430dd5 0x38c0b7891e9a5f 0x12dc21b8d2e9a83 0x135221bcd410dee)) (q (w 0x111435d4bbb9776 0x339c5e784d51a5f 0x38421b4d458de2 0x10de07c80f7000e) (w 0x19aa6b4c69f1b79 0x49a174c2cd05d2 0xa3c49882cd05ce 0x65403880ad04b6))) (q (q (w 0x10642238d6710d6 0x1c37884d30dd6 0x186434f8118815b 0x26f208cc543096e) (w 0x1546a28195063e 0x36f437580ad0832 0x150c26a8b730232 0x12dc27a8437151e)) (q (w 0x1bdc38b86f90ea6 0x230c07c800701ee 0x198c35940ad9546 0x2a3c06f80ac84b7) (w 0x10de02d81b8815b 0x19e431d863305ba 0xeaa223c6d10da6 0xf3c4ef463b880a)))) (q (q (q (w 0x111c09b4753874a 0x13439f444786be 0x13c02481d48e7f 0x294239fc73f09f2) (w 0x18c0eb486b8076 0x5ac18c82b0937b 0x65435f88d693bf 0x1b3a35fc2d1059e)) (q (w 0x2f6c0c748d78c66 0x2744398892900d2 0x1df412c86f4831f 0x124027861f03ae) (w 0x63e0c7846709f2 0x1aec528c4450c3d 0x16bc3198dce9547 0x359e1a686d09a8b))) (q (q (w 0x186435d8445031d 0x13e20c7c4b71722 0x1094385846701f6 0x1c25b8d310022) (w 0x100a385c0db01c6 0x1dfa6c1c3cf00d2 0x3626335861f0eae 0x13e457f83fb0c35)) (q (w 0xeac3a387168c37 0x12402784051106 0x4233846309f2 0x220c02784f89b1f) (w 0x274438b83cf00d2 0x60008d8f0e62 0x30c38b871d0c35 0x244441c84f88c37))))) (q (q (q (q (w 0x1c760178007096e 0x186c38e48398dd6 0xbc1d280010e62 0x1c4e88007096e) (w 0x5a439f461b805e 0x2ea406282930f42 0x7de06a800703ee 0x214a149c0d91485)) (q (w 0x17b42da4a439656 0x2d4e07b8b529b23 0x1be4018802b03a9 0x351440e4d9f97e6) (w 0x1344414dc3904a 0x13e26e3c1931b8b 0x1bbc07c81931b8a 0x6541ed4dc58e22))) (q (q (w 0x1d046e38d9f0e96 0x108c21983ab0e32 0x26c43694433883a 0x2adc2e786290cce) (w 0x32f43d5474b832a 0xb4c0c986f8997b 0x213e19a8b53109e 0x36d430b86130d89)) (q (w 0x1bdc0ed825904be 0x1e1442780f90de2 0x1c25b802f1b8a 0x253419a8b530ac2) (w 0x4960928b708c2f 0x3642427c18b1a89 0xe41a34b718b5e 0x82e01c820a868f)))) (q (q (q (w 0x23724b1c03912c5 0xe43cb48dd8072 0x272601c89c88f2f 0x2b0a50fc039143d) (w 0xe45964ac38072 0x2bd601c8af4965b 0xd5a49ec0391279 0xe456b43578072)) (q (w 0x2c6601c8b1895af 0x2822597c039165d 0xe400c4a098072 0x9b601c826c8033) (w 0x8a00fc039003d 0xe443640238072 0x2fb601c8bec90db 0x30a2607c039181d))) (q (q (w 0xe40054c298072 0x2c5601c8b148017 0x52a5e6c0391799 0xe4134414b8072) (w 0x34f601c8d3c84d3 0x93a6c6c0391b19 0xe43f6424f8072 0x283e01c8a0e8fdb)) (q (w 0xba201cc03913a5 0x2e6c33542e9851e 0x199c12082cc93a7 0x65455b85cf0c62) (w 0x50440384249737 0x201e01780070df2 0x63406289d316a5 0x1cf40178d9f0df2)))))))) (q (q (q (q (q (q (q (w 0x36cc3ab80010e7b 0x15542ad8559084a 0x1aec08e859693a7 0x134c6c8c43d088a) (w 0x2a4405684b713a6 0x274e2698b73000e 0x2dcc4e98d910c35 0x2b42aa85591522)) (q (w 0x85c0ba49d389a6 0x12dc4e9890e9b3f 0x19ac171872293a7 0x367c38787150b5a) (w 0x186c2878e0b0c32 0x2401784d316e6 0x2b45488d8f0e7e 0xfec4ce42e3896e))) (q (q (w 0x30c06284f90cd6 0xbc54884b70e3a 0x1d042d6866a8e2b 0x1c545e783ab018a) (w 0x2b425b861b0a1e 0xb8c01780071522 0x207c0fb8836818b 0x31460681e083ef)) (q (w 0xbc0fb80ad05c6 0x220a062c4b71522 0x13e402781e18092 0x15639f8c5300aa) (w 0x15460683db09f1 0x1da43b587110ea2 0xe9422289d50aca 0x12dc0628419083a)))) (q (q (q (w 0xbc2698a91015a 0x1fbc6a287de818b 0x274c06242e382c6 0x16b62a184d4818b) (w 0x10ca062c4b7018a 0x3e400084f9079e 0x1c54880ad096e 0x12c436e8c288e2b)) (q (w 0x212c3cf86330bda 0x187a38ec2e310a6 0x1acc30c87238432 0x1e0c21280ad0a1e) (w 0x143e00387150df2 0x1b465e895d0e39 0x363c3758bfb00c6 0x12dc06c850f0ac2))) (q (q (w 0x35405680071522 0xbc26980c513a6 0x1cf2287c4d316e6 0x1c441cc875100aa) (w 0x15943b4876b0ee2 0xe9422289d5005e 0x12dc2878419083a 0x274c0038a91015a)) (q (w 0x228a02ac4d3018a 0x1a2c4dd40c59a8a 0x207c5d486b9050e 0x16b21ccc60d0c26) (w 0x2dd202ac4b700aa 0x1c8c35b450f8d42 0x1df45ca865f0d66 0x274439386f915fe))))) (q (q (q (q (w 0x1c06c8d91084a 0x14d405685550ab2 0x1ae625b890f005e 0xe140b4825703a5) (w 0xe6435c4715856e 0x35454884b70a6a 0x290c41346b980aa 0x1c5417f86188e3b)) (q (w 0x20e238ac14716ba 0x2b45c68715032e 0x36406a80071522 0x12dc2a184d501be) (w 0x65c0f084f88e2b 0x65e38886ef07ae 0x2b42b2841d0e29 0x36406f81970ed2))) (q (q (w 0x65e25b8a91000e 0x119c6c78c0d09f1 0x65c38e41e18832 0x13540f086b900aa) (w 0x2b454880df0a86 0x1b842234197896e 0x20344078945104a 0x154c54881971036)) (q (w 0x65e35c81bf015a 0x158434e8e250c35 0x150c26a81970abe 0x65e54880ad096e) (w 0x2e6a0f0c6e715e9 0x159230dcab708da 0x186c23383cd0866 0x37143c287690d72)))) (q (q (q (w 0x135405686f91176 0x2a440038a490a86 0x1540ca8bf30dfa 0xe6202ac4b7032e) (w 0x2a4425b80550a86 0x75202aca8f01aa 0x238440d41979932 0x10ce00c87a28733)) (q (w 0x63a30dc1410b2d 0x50418b88071942 0x15542ac800701b2 0x15429a8b73015a) (w 0x63e25b890f005e 0x1aec22280011071 0xc5c0fb84d50c32 0x12dc06c80df0a86))) (q (q (w 0x1540038a91015a 0x76c16581d28003 0x13e43878bdb1b3e 0x356423386ed0dee) (w 0x1aec3b486630aca 0xc5c6e286190d6e 0x36406f854316f6 0x1c54880ad096e)) (q (w 0x63e000818f00aa 0x63c0edc54316e5 0x430b85ac831f 0x2a4405684b7031e) (w 0xccc394400180aa 0x60008a8e80ab 0x2b62f886330bb1 0x64011801f0f21)))))) (q (q (q (q (q (w 0x7de50f8388831f 0x34c430bc2891ab1 0x22c3048ce28d73 0xaf457086ba8dfb) (w 0x28040bf868b05fe 0x17fc3458c868e2b 0x7c219472382fe 0x9cc1a3473d8046)) (q (w 0x16da39fc389071e 0x1dae2ff817b0c46 0x1edc403c1470015 0x3843f848398002) (w 0x12dc40584d71072 0x58417e48398002 0x355c6cd42fd82ca 0x238668288389177))) (q (q (w 0x17fc0bd86230b71 0x1c540708824921f 0x35447084d50746 0x20e646a8839096e) (w 0x203a01cc35f0071 0x1b42470c71501c2 0x26761af88ff0cf2 0x26ee1e1808103dd)) (q (w 0x12dc26a83a311c1 0x20e400087f501aa 0x106420e85649073 0x20e641c88d48acb) (w 0x238600c80230ee5 0x82a4e9c76d04d1 0xbd409b4a4386c2 0x12dc35c42f5814a)))) (q (q (q (w 0x1bc407c8b888d73 0x2b861998b5306e6 0x22ea5bacca10e51 0xc4430b80db0512) (w 0x2dd65c88b749177 0x1874331842d0b71 0x2b845ba442d8d6e 0x35439187f315c3)) (q (w 0x6725c4c02f0746 0x2cac5c4419d972a 0x10f42c78db30e62 0x23542aa85590002) (w 0x186c25b84d516fe 0x355c6884b899072 0x11143318db30552 0x1fc418886bb0d6e))) (q (q (w 0xdd411a83709737 0x2fee1888b7596ea 0xbc5bf8ae1101a 0x2b8646a84b709aa) (w 0x62c0d58c431039 0x30361af88fb062e 0x36cc3988ae117f6 0x15642a9843d0b1e)) (q (w 0x23540178b9b0aaa 0x425b84d516fe 0x30a618886ba95c3 0x2b8430d4c53901a) (w 0xaa2570c8391712 0x35438a4b898cc6 0x202c25b84d50746 0x1ae45de8c28990f))))) (q (q (q (q (w 0x2b8441e8c87104a 0x12dc26a88d50002 0x20e42ac855516fe 0x2b8465d880a8d73) (w 0x1ae446a80d50002 0x346c0a187b28d73 0x354570882517f6 0x235401786b91736)) (q (w 0x20e425b84d516fe 0x11146144b9b8002 0x2b845cd88250e62 0x155426a8b7f0d72) (w 0x1ae641c84b70ab2 0x35400087150fe5 0x12dc26a83a311aa 0x1bdc6178b748e2b))) (q (q (w 0x13e406180f9062e 0x135401780d508ce 0x1d6a570c8d5096e 0xc5c30c4b9b8e56) (w 0x1c545708bbd971a 0x1c5604886b91072 0x1114570c3170d75 0x1c545fdc4b709aa)) (q (w 0x17cc65c47159072 0x172c2f98834990f 0x2e34233846d0b72 0x198c32f82a902d2) (w 0xc4430e86b70c32 0x43f9880d18a6 0x13541d180910d72 0x314e25b88390e2a)))) (q (q (q (w 0x22ee25b88bb09ad 0x2dd409e8d190f35 0x3e40a483170dee 0x12dc23384f90186) (w 0x2ef400087f101aa 0x462988bb1036 0x135401780910d72 0x20e438a84b709ae)) (q (w 0xdba38ac83917f6 0x22ee1548d9b041e 0x202c3d081831411 0x235406a80010f6e) (w 0x35465d8715052a 0x1ada5bac71511aa 0x10143fd4bbd9712 0x16e402488030be2))) (q (q (w 0x11b40b484f90b96 0x2e34154846708c6 0x186438586630cbe 0xc4430e84450d6e) (w 0x2dfc16187f11852 0x12dc26a8b750746 0x20e435c871511aa 0x30344124bfb8002)) (q (w 0x2fec41c8b750aa6 0x1d1c31d4b758e2a 0x5cc27c87170092 0x355c154846708c6) (w 0x18643858663171a 0x30a418884450d6e 0x13545bf802f16ea 0x20e400084b711aa))))))) (q (q (q (q (q (q (w 0x18ee38a82c30d72 0x13e235cc08b1661 0xe8c391470b879e 0x5940b082bc8e2b) (w 0x54c2588d248e47 0x9561b082549073 0x20321b0c3611a1d 0x3e43854b3181c2)) (q (w 0x27764ee88248e17 0x18ea5bac17f1415 0x5fc643463b8a86 0x2fee1d18b7f8d16) (w 0x30361e28d531665 0x314e13582750415 0x210a643c70f02e5 0x1a2c5ba4cb990aa))) (q (q (w 0xd6c1aa820a96eb 0x22ac1c1888686ab 0x3546178592997b 0x18ec687c53511aa) (w 0x346665d881a9a23 0x15e41a9825503ed 0x1fd43f881550dc2 0x7de00087b71002)) (q (w 0x9560a38c1111a9 0x2c4627a8bfb1621 0x32e45fdc4b709aa 0x150c12a88490292) (w 0x95631d8d1103ee 0x1adc27a8d691029 0x12dc46a80d514ee 0x1cfc17f8543000e)))) (q (q (q (w 0x203c3dd881b0dc2 0x18ec0fb8255128a 0x1a7c28841f79a22 0x36f422286ea84ab) (w 0x37c18b81190d76 0x1c26b84d50186 0x230c25b84f500a2 0x161c6ce41198a86)) (q (w 0x182432d473f8afe 0x4640fb4c118956 0x1bfa08cca910c76 0x7c47041f7853a) (w 0xd0e1a1820a91c3 0x20403c8c070ef5 0x349606a8d7c9a23 0x22ac0a48d110201))) (q (q (w 0x464405863b1a1e 0x32f2688c0d50002 0x18ec000880b1a1e 0x2dfc4594cbd8232) (w 0x13d41d18cbd079a 0x202c31d84b709b2 0x18ee68880010232 0x209265ec5f91a45)) (q (w 0x46608c863b1522 0x67a31dcab9151d 0x2ae65f98b530472 0x3446000863b0fe9) (w 0xb9433585c50ec9 0x3772172c69d0d86 0x1d4e3a9866b0b8a 0x1b0c234839311b1))))) (q (q (q (q (w 0x1d4a46cc4b709ea 0xb9446c80f7058e 0xe4c02884690e62 0x14b426c84f50d86) (w 0x230446a88c30a7e 0xb1e08c84b70d3a 0xb9608c8e051401 0xa4e14986f91775)) (q (w 0xb9654780d505c9 0x1db4302826903dd 0xb94688475382fe 0x37c06c829285cb) (w 0x68c0d581de8527 0xd2c16d83850202 0xea406f84d891b3 0x2043d180c10de2))) (q (q (w 0x2364406870b0202 0x381423e8007096e 0x1c34e8e250eb2 0x205440785610abe) (w 0x156c4a28d1114ee 0xb9657282e50232 0x7921a1c3490685 0xb1a0d2c1a500f2)) (q (w 0xb9467682c781aa 0x524687884891b3 0x1e2a5ddc8d905ca 0x2b0439883cd0482) (w 0x389429684f51b5e 0x12dc34e88c117f6 0xb9453b8843000e 0x23645dd8d110232)))) (q (q (q (w 0x32e458884d88f17 0x2eec3c580d5096e 0x1e2e1728d1111b2 0xb940828d0f1289) (w 0xb1e17282c70f16 0x67e0cf871f17a5 0xb4c2e4823d00a6 0x14e25b84f911a2)) (q (w 0xb1a172c3a91b75 0x67a38fc119199a 0x37d423485c9047a 0x14400083350d92) (w 0x46446184b709ea 0x20045728c2c833f 0x14a2e4c0010e3e 0x46419a85610002))) (q (q (w 0x1c7e1c989d080a7 0x134c286861f13a9 0x1a7471287310f02 0x15842af84b70b5a) (w 0x1e2e08c82c7000e 0x12dc3c5871509b1 0xd6c4a147158b92 0x1c56572871486b7)) (q (w 0x12dc172829309b1 0xb1c08c833516a6 0x339c5ea429381f2 0x230407d83370e12) (w 0x1441ca8ba30d3a 0x46446184b709ea 0x12dc6d788c30186 0x234616387150232)))))) (q (q (q (q (q (w 0x11f40408cbb0f1d 0x3464419447d8202 0x3040a4847c91b3 0x1441ca88d91222) (w 0x11f4617859488fb 0x234426c83a907ee 0x1c5446184b709ea 0x20b223ecae50b92)) (q (w 0x11f42e48cbb1a0e 0xb1c38a819f15ca 0x1726683881488fb 0x303238ac78b151d) (w 0x11f440687f107ea 0x438a84b709ea 0x35400087f10b92 0x172623e84b709b2))) (q (q (w 0x1fc43c5c0d51a0d 0xc40d48d18002 0xf4c46888d50d72 0x1441e28cbd103a) (w 0x13d460683f51186 0x43f8880d096e 0xe38a85c908fa 0x29dc06a84ab160d)) (q (w 0x206c14988150292 0x156c2af856100a6 0x1fc4001819f0aa6 0x12dc163847d1022) (w 0xaa2000c1190002 0x36d41b74003842e 0x2df41b740538d8a 0x654880008233)))) (q (q (q (w 0xffa0cfc9411979 0x76c0004293887e 0x57e0af85dc8003 0x103a0edc9e10805) (w 0x2912163c4a10766 0x18dc2ed443f8a6a 0x17260a189e888fb 0x215a38ac4b10b51)) (q (w 0x44462a48d18aee 0x23662bf885691ab 0x1dea488c44107fd 0x35cc2db494180f2) (w 0x16dc0208d7293a3 0x88c1c749e18b76 0xdda53bc14f1632 0x34a441243778a6a))) (q (q (w 0x2c4611e86c4960f 0x26a2597cbff165d 0xec42dc49a9890e 0x15d442b4bbb8c42) (w 0x161c46c4bd58ad6 0x280457589e091b3 0x2fee2b08d2c9403 0x311208cc3370231)) (q (w 0xfca509c3111426 0x2ffe209841708e6 0xfba606c6290bbd 0x27ac41d4c558c7a) (w 0x2d0e0188b429973 0x261265ec65f1461 0x2aac1ce4ccd8a6a 0x6f612281bc99cf))))) (q (q (q (q (w 0x24a2683c6291b29 0x2602687c53f0a5a 0xbfc13b49818c06 0x344611c8b6e84ef) (w 0x267256ccad90c3d 0x126c42b4d198af2 0x354e25285a89a47 0x79a6b4c4a30cb9)) (q (w 0x30326b9c16102c6 0x2a644664c0d878a 0x152466c2d50536 0x5bc2df4055865e) (w 0x81607c82048b7f 0xb9254cc49115e5 0x144c39e42e58726 0x363e31a865a95e7))) (q (q (w 0x36461dc81870b75 0x253e3e7808b129d 0x28a26ddc63f0bb5 0x253c3db4a2981aa) (w 0x36f603681d6929f 0x8c00c801f0ee9 0x371e660881e9b8b 0x36ea500c17f1401)) (q (w 0x363a6ddc20b141e 0x18d45b54d8f8932 0x15b400c4dc98c66 0x107e31a841e9b9f) (w 0x303264cc3551931 0xa2c63b4dd78316 0x290a63bc667051a 0x2f7c105435986b2)))) (q (q (q (w 0x32462f68c909487 0x387a6f1c3550f2d 0xa341554deb8e62 0x37e614589289be7) (w 0xaa26fdc63f1565 0xda42c94e0782d6 0x385e03481d69c2b 0x2d8a710c07310e5)) (q (w 0x9140ef4b63807a 0x2c3e14a8b0e83bf 0x2aea5ddc5fd1775 0x1b846bf4abb8dba) (w 0x12b60a984ac9aff 0x364241cc0851071 0x17d420f4d918d16 0x26961cb89a49c4f))) (q (q (w 0x37a2375c3930dd5 0x1c0384e298bce 0x22461ca889080e3 0x23520adc6df02b5) (w 0x58453b48d58036 0x1c8e39189c894ef 0x3772007c573001d 0x6c17a4ddd872a)) (q (w 0xbd63458a008037 0x28da500c1991435 0x2455c4a1b8cf2 0x6861e781a08013) (w 0x22421e7c9a5179d 0xc746dc4891809a 0x6e218801a946f 0xb720d0c3950341))))))))) (q (q (q (q (q (q (q (q (w 0x15b446843958cf2 0x2ae66b5862e91a3 0x10ca5e7c1450209 0x15d42b5886d0046) (w 0x202c2f388b28867 0x37d46eb86c890db 0xf0a6b5c55b132a 0xb5a204c4090896)) (q (w 0x27b46dd4dd78cfa 0x44c2914c5398a6 0x170e2e184f48a47 0x58c0b38bd90fdd) (w 0x19f414d8dba9beb 0x36ee0d5835705aa 0x1392715c49d0b41 0xcb452b4e2d807e))) (q (q (w 0xb7252bc3710556 0x9645ee4e2f850e 0x38c64b38de297bb 0x15dc719c0a3026d) (w 0x16bc2f8898e9c6b 0x37462d78dd09c6f 0x29020acc1ab02b1 0x217a0c0c5af0302)) (q (w 0x144242fc3a1073a 0x1a8e2af84bd0d46 0xc1e18383190e51 0x13d218cc28b0555) (w 0x1b244638629159a 0xac410783748d93 0x231c6b54acd861a 0x9940ec4d6b8ab6)))) (q (q (q (w 0x7c011839a9c73 0x38ee1e083bb0872 0x1271ec3351ad5 0xb0c048828902d6) (w 0x37b625f8dec9c7f 0x390619d818d1345 0x390e07480ef0f25 0x7a722c09d0171)) (q (w 0x1caa23bc44b08ee 0x2d4c6f686bf0472 0x16fc25f80f717e6 0x247c50a82150512) (w 0x2da607c8b688d7f 0x2f4a35fc2890d7e 0xd0c3cb4bd38e56 0x35c06e86f69c8f))) (q (q (w 0x17c42094307860e 0x25a604589689c93 0x4da725c66509e9 0xae2098c1311316) (w 0x15ac668498b82ee 0x33be1a98cee9c9b 0x26f2727c06d0f55 0x10e41cf49bd84ae)) (q (w 0x126c2bb85a69ca3 0x395611083569ca7 0x29b272bc48d0e5d 0x165a138c1fb04e2) (w 0x38e229dc48d0a76 0x2ae41ed4a6d80da 0x363e2fa8d8e9573 0xb5271cc1510719))))) (q (q (q (q (w 0x304c3dd4e598366 0x396e581887c9827 0xac24e4c0f11391 0x52a72ec121023e) (w 0x1cc080414b83fe 0x39865cf88b89cbf 0xdd2138c0a104e1 0x18ba189c31304be)) (q (w 0x231c317c6c30482 0x1446ee48c78cc2 0x1e5a731c4f509ee 0x1d020a5c34b0296) (w 0x67427d47978dda 0x399645f83cd0cca 0x268456682591025 0x399e0d980609027))) (q (q (w 0x25a60b189690f9d 0x486090811f1429 0x105a4c3c9871029 0xed4734c08b0c0a) (w 0x82607b82089cd7 0x39b6397823d1879 0x10141ff802b0759 0x39c601681729cdf)) (q (w 0xaaa52bc0d514ad 0xf142e84df99bf2 0x39d6302898e9ce7 0x39de42585e51085) (w 0x221a73cc019073d 0x205273dc8b30bca 0x1b1273ec81d0bca 0x1fd273fc3370c5a)))) (q (q (q (w 0x3bc4144e81829e 0x2d865b08afe9053 0x1c9437b82091871 0x250261cc32f00aa) (w 0x128c00c494181d2 0xb2c2e84e838932 0x17c1f74a95952a 0xdba742c5d90bb6)) (q (w 0xcd43f94e87866e 0x27b41054e899016 0x1a9c3548bdf0bb2 0x18cc58a86cf0cea) (w 0x17b44f6c34d0dbe 0x213418b8b6c9d17 0x22e445687e51d16 0x358416d4e8b906e))) (q (q (w 0x256c1e28c3e9d1b 0x1614308860f0a0a 0x226c41b88b91d16 0x207c65482c0987f) (w 0x32a63078b6d063a 0x4e2745c1c70a01 0x20da747c43108fe 0x183c2e94ca99952)) (q (w 0x132c62f45d38c22 0x2c7e31a8b1e9d23 0x138a61fcca9187d 0x264c26b4ca99c76) (w 0x16d4310854c9327 0x25b4272867b098a 0x19046cc4e93876a 0x3a560fd84270946)))))) (q (q (q (q (q (w 0x37da74bc02903a5 0x14c43ac4df7831a 0x168274cc0070de2 0x138a74dc56d0a8e) (w 0x38aa414c4e51052 0x33dc2d04e2b8aee 0x118c7254cf78aee 0x160c1f84e4b9876)) (q (w 0x17c0da4e9d8a06 0x303a74fc5db0bb2 0x2b0c58c8ea18642 0x4f459e4afd95fa) (w 0x3a8e2b58d66967b 0x3a962b783df09fd 0x242c6d28c1d073d 0x15bc24b83df1d4a))) (q (q (w 0xe6c5e6892a9d4b 0x7c0118019031e 0x11cc00f83f0831f 0x3aa60aa8ac69d4f) (w 0x3aae18b831f16dd 0x3ab61da86050b71 0x3abe31e83e90bb1 0x30365608c0d09e9)) (q (w 0x3ac618a83051b15 0x3ace6508b910e49 0x3ad666c805f1a89 0x38ec75bc54909c5) (w 0x381e18d8e069d73 0x3aee339867f1a41 0xc9a75ec13f17f9 0x13fa37dc6fb021e)))) (q (q (q (w 0x211a75fc39d073e 0xa6c6074ec18002 0x3b1613c838c9d87 0x22fa763ca4d1129) (w 0x16e2764c4bd0abe 0xaac0b486631356 0x365a4d5c3110562 0x217a6cbc4270896)) (q (w 0x6ac0f58b3b0102 0x1a5c15841f783ee 0x325c52e80d50cf6 0x1adc35a85250c3a) (w 0x79234bc3b50d12 0x59c2ee41e593a6 0x1f5c1f189d382c6 0x16042bd873c94bb))) (q (q (w 0x35ca64bcbe31677 0xba43904d7384fe 0xba61ec89a50e9a 0x1e14168828f0e41) (w 0x41748631172a 0x31ec53483c285d3 0x16ec2db8453002e 0x59c34181610bf6)) (q (w 0x14e435943d98fd6 0x1e3c19a8df48e9b 0x594010832d05ba 0x26960b1801d002e) (w 0x176c3148b251be9 0x1f7c4d2816302ce 0x58c00e815e934b 0x26943bc415f82ce))))) (q (q (q (q (w 0x2696010801d002e 0x3b2e25e850909e9 0x1f7a149c4430525 0x158a4d2c9a50bda) (w 0x17c452e48e791ce 0x23b606a88ec94bb 0x1e8c15586630d2d 0x5c01080d501e2)) (q (w 0x1ddc18b8d03003a 0x1de40b085e30002 0x1a5e00e80170042 0x1a5c0b38161131d) (w 0x253e2f3894e931f 0x26944c787d30002 0x380a34bc69707ea 0x18744c7c16702c2))) (q (q (w 0x1ddc18b869d0d6a 0x8400e85e50002 0xb2c4654e03802e 0x28c473685ce9d9b) (w 0x197c34f82931876 0xe8c35a86bb07fe 0x1a244c785bb0c3a 0x1f240b381611c06)) (q (w 0xc5c3bb83cd0fca 0x8400e85e50002 0x11b40ab4e03802e 0x28c42e784f5047a) (w 0x198434e869f0526 0x1f2435a86bb0cbe 0x55e2f283cd0fca 0x1dcc0ca82d90f1d)))) (q (q (q (w 0x380c0b181650bfe 0x1a5c3ba8779134a 0x8400e801707b2 0x3b2c2c6872c9cdb) (w 0x1dcc35b84f500da 0x173c2ff865f0cca 0x100c2208e4b1cda 0x18742de83a307fe)) (q (w 0x59c0b0868902ae 0xc5c1e687e50f92 0x380c2f280010eee 0xf644d286970eea) (w 0x7400b80210ef2 0x5840b28a2482af 0x130c74e8a708d2f 0x8400b87770f93))) (q (q (w 0x59c0b081e9003a 0x1e243bb89a50b82 0x1f9600e80170042 0xc9a4d2c5e71c1d) (w 0x380e609820703fa 0x253e2f185e5129d 0x380e3dd868b1c05 0x229a473c62b11cd)) (q (w 0x39b614480db01c6 0x1e3c144841b0fc9 0x1de40ab8e0312ce 0x55e00e80170042) (w 0x4dc23f84851aed 0x80606d8200890b 0x17423f2c48d1251 0x135a0cdc19b07a2))))))) (q (q (q (q (q (q (w 0x2952701c0db0976 0x55c0a3810501aa 0x59c0b081e894ab 0x29561448a5483d3) (w 0x2625c13f1895 0x11cc1f8494f929e 0x2954591878e9d3b 0x58c00e80170042)) (q (w 0x1b9c1c74a5582ae 0x1dcc7148e0504ae 0x554084885500c6 0x28943e989670f1e) (w 0x5c0b2816102ae 0x304a767c01d0042 0x14d44bb82ff0d16 0x1f4c76787db1da3))) (q (q (w 0x1eec0b28161144a 0x3b4676887ba9d9f 0x35454b84b518bd 0x1f6c0aa8109020a) (w 0x1e242e08ecf1da2 0x58451287d3129e 0x5c0ab87bb02ca 0x153a62fc021003a)) (q (w 0x168c2268e9d1882 0x55437085710b4e 0x5840ab8a25003a 0xbfc5104ecf82ca) (w 0x1a2c06a8c1309ae 0x1f6c17ec53505fa 0x28943e983f51d9e 0x3b3e0b281610f76)))) (q (q (q (w 0x1f4a768ca2109ad 0x29543dd8a2505fa 0x352217ec16502c2 0xbf43ed81550dc2) (w 0x317c3bd8ecf0f9e 0x1f4c4a787890b82 0x29543dd8157144a 0x8400b816502c2)) (q (w 0x38143e942fd803a 0x1dec36d8b4c929f 0x7400b8021129e 0x1fac3438a251826) (w 0x1eec0b2815705fa 0x169a0b2c16114aa 0x2a1217ec6e10ae2 0x1e420b3c16702c2))) (q (q (w 0x7400b894f82ca 0x11342d14a558042 0x304e2a385a2950b 0x264262fc5431da1) (w 0x14942f749918a4a 0x3afe2a98ebe9d9f 0x2b4a769c68d09c5 0x1a143484ad381aa)) (q (w 0x12f470584f48d23 0x2be60aa8af89dab 0x6e2bb81490035 0x1762475c15511d5) (w 0x19d435386a918a6 0x1b7466886330bee 0x3b5e33084f898a7 0x3b6607380ed0f11))))) (q (q (q (q (w 0x1e22644c0f11911 0x1e2276dc07f00e6 0x257a76ec0790102 0xaba4afc41b01c2) (w 0x50c17d42af93f2 0x12742538b6a85f7 0xf5c1e68070894f 0x21b45a285cf03ae)) (q (w 0x22cc43a88b91016 0x39ec5ca8afe87af 0x21d47568d9b110e 0x32424fcc8b3037e) (w 0x221a756c6890c3a 0x2d142e783cd1a06 0x202c75688b310da 0x1adc32f88751172))) (q (q (w 0x340e35d821702d2 0x198432f866313f1 0x187410b81690d6e 0x37406b8d030d76) (w 0x2ef41508dad01aa 0xc745bd8a37112a 0x1a246e849f98a7a 0x37406b8d0313f2)) (q (w 0x36b40b4861d01aa 0x2dec44a8bbd0d76 0xa8429e8a37063a 0x330e661889493f3) (w 0x3002681c17f1049 0xfa458f4c018d36 0x330e66188bc963f 0x16d26d6c0431c59)))) (q (q (q (w 0xc745de4dd18c42 0x3ab60a287b29c5b 0x41276fc3111311 0x33c24a0c1091282) (w 0x25060a4894101de 0x22de46f88b710a5 0x82a62bc4c318ad 0x2daa51dca3b0536)) (q (w 0x15bc2b48e3b1d6e 0x1dea678c6890986 0xfc26189e7127e 0x22da49fc8951ae2) (w 0x3a9a45bcc9500b2 0x168c2d385470a92 0x249c45b877a9ae3 0x225406a803f01d2))) (q (q (w 0x33c428048b782d2 0x3ab2678c8950986 0x40c09d85970922 0x1a2426184e70a4a) (w 0x225449f88b7110e 0x1fb2756ccf11156 0x195c28284810a26 0x100c12b8487078a)) (q (w 0x5a440581d9080e 0xe8c5658d2109ce 0x1a2426184e90b66 0x225449f88b7110e) (w 0x1eca240cead00c6 0xe8c24080851772 0x221c34484c309d2 0x22ac44a893f116e)))))) (q (q (q (q (q (w 0x1206756806319e2 0x140c289847b1c75 0x120473d85b3984a 0x1fbc27484e70086) (w 0x225434484c31986 0x16ca021c8b7127e 0x159c2c844818986 0x16ce1f48a9a8acf)) (q (w 0x354a3f6c68d183d 0x84c1ba48b78a92 0x131c3f6493f8432 0x2a6e1848df68fdb) (w 0xd02565cedf1a05 0x2ee61ba8371046a 0x165c2c984630925 0x24e437d877a983f))) (q (q (w 0x2094493817702fa 0x24fc35a417d912a 0x32b414586630682 0xd940b488b902fa) (w 0x20f44998375046a 0x5f618b8371065a 0x5f237dc1691595 0xcb437d883d1496)) (q (w 0x249a0bec31706e2 0x1bee0b480d50562 0xd14420807b0ef5 0x11045c04a4b93ce) (w 0x1aec6d085970ab2 0xdd435b82650d3e 0xfd452588ab0a7a 0xc5c40588751172)))) (q (q (q (w 0x2e4423189289497 0x165c29d8c9f1b42 0x118c27a4acb8a7a 0x2e06220849508c2) (w 0x61c0c18063189d 0x2b6421d8445080e 0x20945ed87631702 0x2ef45108b910d76)) (q (w 0x95c2f581691172 0x9943d9825f04b2 0x8945b14b819016 0x68476f882496c7) (w 0x1cc0ea84030fb2 0xe8c5b180bf00c6 0x15142988dad09ca 0x54c2588b810a4a))) (q (q (w 0x1ecc37d8acb1156 0x95c132825904be 0x292c44385eb06ea 0x1fbc18b817d1016) (w 0x22840b488751172 0x5f666188950086 0x14942a384a71701 0x131c07481d919a6)) (q (w 0x1cc443877b0bd6 0x5a40318035010e 0x68645583171016 0x2e410d803b0135) (w 0x2dac25380a3017a 0x309a253c5490a8e 0x1dec4358189013a 0x36b408180e901e2))))) (q (q (q (q (w 0x1ecc45581a1094e 0x330c44a813d0282 0x5f409d80431142 0x5044a088aa8343) (w 0x5f644a817d0342 0x99c0d0c13f1af5 0x22844fc8926894f 0x22ac0828cc30086)) (q (w 0x10e0be8853028e 0x55444a8dd31049 0x1fbe0be88530086 0x1fbc68a831d0df5) (w 0x10e0be88530086 0x28541438af91079 0x3a43bd831d0556 0x5f644a80d5124e))) (q (q (w 0x41237dc43d0759 0x16620bec15502fa 0x250613287ef862e 0xcb472c49f99016) (w 0x20f412c836f07ae 0xa1c333828b051a 0x11c4fc8acf02de 0x1dec15882ab142a)) (q (w 0x249c0748bc30622 0x5f44298c2d01aa 0x202c44a88751172 0x5f467888a082fb) (w 0xf5e3718b0082fb 0x167a43ac5691955 0x26aa493c49b0dc6 0x44a885e30746)))) (q (q (q (w 0x27e62be8e3a9357 0x24aa525c27f03cd 0xc5c68f4acb87c6 0x2c062b98daa95f3) (w 0x165a5b1c6dd1739 0x35a25c0c5350fc6 0xf7c00c4c278c4a 0x113439e4bcd979a)) (q (w 0x34d223ac51308ea 0x151c39e4c4f8776 0x334e3148cce9987 0xb5c678c67f1209) (w 0x54c38a4d03865a 0xf7603483dc8e2b 0x34d624d84a50e79 0x354e2d185a90ad2))) (q (q (w 0x354c56488b71985 0x35a60368e289aa7 0xe1a6a7cd4f0b4d 0xf5c4114d7b9d86) (w 0xf1455b4dad9036 0x27e62c189f89d5b 0x3a2a75bcde11045 0x18a45604ee18696)) (q (w 0x1a0429086ac9dc7 0x2b7c27a42f985f2 0x251465145219582 0x1ab62a9855b1036) (w 0x55456b89751239 0xa0c1a58e3892eb 0x14d4522813f0f36 0x209434e89751036)))))))) (q (q (q (q (q (q (q (w 0x20542f187bb13da 0x42f3881d0bd6 0xcec55c49759d6e 0x2b0446080f908d2) (w 0xd9435688c309ea 0x1b3a356c815096e 0x6d439e83510d4e 0x3ad44348bf10c66)) (q (w 0x1ab44128dc3162a 0x20742d78975101a 0x178c2f585e7102a 0x6fc75b87bb0002) (w 0x2c545f88c968d5b 0x128c63249758f76 0x206c4a282fc9573 0x17f455c4adf86ca))) (q (q (w 0x18a47568c409573 0x188c0ae86550e7a 0x20742f3880d0bfa 0x2cec5f68eb712ea) (w 0x2fc63dd86ad1032 0x2cec5f8827917d9 0x2fc635688190f76 0x95c0e981691775)) (q (w 0x179c5f88c659572 0x20944ba881d032a 0x3adc40686ad1032 0x20746b4879a92eb) (w 0x1eec12b8b150506 0x129456f4bf19d6e 0x6843cd4adf9036 0x32926b4c4a9192f)))) (q (q (q (w 0x1fa417385110186 0x83c37a87270dda 0x75438787191402 0xea41fd88831c52) (w 0x6542f5881f1022 0x30c37842e78792 0x2d6426c87591492 0x19941e482cd05ce)) (q (w 0x17440cd86670cbe 0x20740ca85cd1b46 0x188432c86290c66 0x10ec2f5881f1022) (w 0x1ab440c8adf1ad2 0x25d440a8eb717e2 0x2b8a0cdc825101a 0x3a9c28342e78c66))) (q (q (w 0x1b3446786590d4e 0x1cf41e28c4087f7 0xfec31486390ba2 0x188c173881d032a) (w 0x2fb459d88150bd6 0x20545f8819b1676 0x3adc3dd880d12ea 0x66e3568819104a)) (q (w 0xd3416b8679172d 0x1ab440c88250336 0x344c3108af28337 0x3bc0c485b90a02) (w 0x130c34484e91052 0xfee245859085cf 0x32c09489091985 0x1cf2094c4c30d12))))) (q (q (q (q (w 0x21d4245c6891d72 0x130c0948e7d0b66 0x140428d86808253 0x120427440cd819a) (w 0x1a2426180cd09ce 0x18845b840cd8b5e 0x1cf4288ce3b0903 0x6043d180cd163e)) (q (w 0x16bc3f881819b62 0x1eec40a8e7d0bd6 0x103228dc6890bc6 0x16ce5c183e308ea) (w 0x1e6c09f8cc50195 0x1fc47358487095e 0x32c2d9881d0bce 0x146e2f1851b076a))) (q (q (w 0x206a2d9c5690915 0x602094c51b0252 0x1eec2d786890bda 0x33471d84e88303) (w 0x33634484c301d2 0x624292803f09d5 0x16ec30e862313aa 0x17b42d7868916e2)) (q (w 0x33460b8434807f 0x130c3dd83c11c76 0x2dc431182e6819b 0x60406685ed0d12) (w 0x1402066c5ed163e 0x12ac73e41819676 0x146e0a0880e85cf 0x121c2578de50f35)))) (q (q (q (w 0x26d2441c5250fd3 0x3ad41f749098cd2 0x26d673e897599b2 0x209256fc4ab0855) (w 0x17ac3f88c531996 0x14943dd8adf102a 0x2b7e21582e708ea 0xe34176890f0651)) (q (w 0x1fc413f838f0216 0x20542f5810b901e 0x10ac2ce859b089a 0x2b7e21584ab15be) (w 0x2b7c571c5471a69 0x2cee226854c95e7 0x194c4124b8395e6 0x121c5c18431136a))) (q (q (w 0x2064579881b0a4a 0x206a4dacadf0252 0x220e4da8af31106 0x19a425d8df705a1) (w 0x1014036810a936b 0x25dc27f8317078a 0x334400088251032 0x151c28b8515102e)) (q (w 0x12c469a88150f36 0x121c2cd859d0956 0x220c22684750a4a 0x13fe36f8cd08217) (w 0x2fa228ac10b0855 0x145628a847508e6 0x11d428a8cab0e79 0x13fc28d4515889a)))))) (q (q (q (q (q (w 0x156c412854d0a2e 0x145440c85970b22 0x113423a8525090e 0x2f32085c10b1036) (w 0x113423a87bb1956 0x4ca28ac4750a0a 0x11d42828e9d013a 0x146409d85150216)) (q (w 0x165c226849f0e7a 0x141224fc525090e 0x162c24f84b308e6 0x127e28a844d08ea) (w 0x255c74e80f50169 0x354c69a85190a2a 0x206c2cd859d08ea 0x186a05ac10b093e))) (q (q (w 0xe3207ac525090e 0xd4c36f86d30c9a 0x165c07a813b101e 0x14942438ae31036) (w 0x2064000881708ea 0x206a085c883016a 0x42c412865315c6 0x2d440c8001102e)) (q (w 0x2d629284871106 0x3adc40780f51b5a 0x188c5b840b5816a 0x42e63086ba81eb) (w 0x141223ac7451cdd 0x2d4065449f8aa6 0x15f42c1873c8197 0x14560a183728967)))) (q (q (q (w 0x1c7a28bcb490b6d 0x135426b8519805e 0x166e0418c788a9b 0x29922cec0e90f45) (w 0x1362326c4af0c12 0x1c7e0ba83a9005a 0x2c7a441c3a51459 0x18bc3634a2d8bda)) (q (w 0x1b0c23483fe8c5f 0x3912532c55d0912 0x12242c84adf80e6 0x68440a4ae38aba) (w 0x2c7e03c810895e7 0x2d262d380b50b45 0x153258fc147163d 0x2f322a6c4b70aaa))) (q (q (w 0x140c53880d30a3a 0x19cc27283af0f76 0x13f2273c4c309ce 0x20541f2807b0196) (w 0x13f60778b208197 0x16ca28ec0ef1bb5 0x16ce2618a710ade 0x2c8626184b30a01)) (q (w 0x43c0978c0f0175 0x1e8c0748ebb01a6 0x51c039807f1b56 0xc5c0d0880f0f36) (w 0x25dc590842708b2 0x149426187bb07ea 0x134427788f5016a 0x4be4f387a28177))))) (q (q (q (q (w 0x2ec40a80cb0106 0x20c3d180e909ce 0x100a273c8150196 0x13941d18503078a) (w 0x127c62548f58986 0x1e8c63f80590f36 0x2ec28e88f501d2 0x4a42d9881b09ce)) (q (w 0x144c71d40bb80c6 0x1e8c074875d18ae 0x13f42818d1300b2 0x2ec411868514e2) (w 0x325c4a240bb8986 0x2fa273c80f02a2 0x1e6a27ec1510506 0x139c065451d93d2))) (q (q (w 0x41c08480ef073a 0x140c05d87bb0702 0xc5c68040bb8986 0x23cc41280bb0197) (w 0x2ec482881a8177 0x5245a440bb8986 0x24a418a833c8703 0x1b1c560824119aa)) (q (w 0xcf6398873b0d3a 0xfc2273c6e7116d 0x6ac14d829d1d1e 0x2c8c1a58935139a) (w 0x101437d84028b67 0x23d636f8ba48df7 0x24d603d83e71ccd 0xf601e84550785)))) (q (q (q (w 0x3172230c4611c95 0x23043178cd50482 0x27a634e855f1b0e 0x13ec27a86650339) (w 0xfbc23d8c0a833b 0x2c861f38a2a89f7 0x60c2db822b1415 0x2e0e2f8868b0b5e)) (q (w 0x152a266c4cd0e05 0x1a2c2d781831706 0xb0417689388a97 0xb02067c68b019e) (w 0x16bc067868105ee 0x2112067c68b052a 0x3ac2a54703862e 0x60c2db822b057e))) (q (q (w 0xa542d781af0416 0x33c01080150d16 0x8ac15f40cf8f5e 0x3ae34581830b6e) (w 0x61c6c889e114f9 0x26e43c9454b8d16 0x24e63bb87890ef6 0xafc10584cf05e5)) (q (w 0xfbc4f086230862 0x4c0c38d910b6e 0x2bec49c42f38d16 0x33c14a85af0a96) (w 0x202c2f58886899f 0x1dec6ae87929273 0x339c2ee81b30f12 0x33c14a85af0a96))))))) (q (q (q (q (q (w 0x152c1e289d28a97 0xbcc1ce44cf899e 0x176455981630366 0x33c14a85af0bb6) (w 0xe6a2a5c63305e7 0x16ec02089e11642 0xa542d7818301d6 0x1772020c0cf0d16)) (q (w 0xa542d781b31556 0x17ac5eb877481d7 0x27dc26788730002 0x1dcc1cd85b50c86) (w 0x217c1ce87770f12 0x33c34585af01d6 0x2c3c2a582f30c52 0xb8c2008b2481d7))) (q (q (w 0xbcc31480eb02c6 0x57a075c2950b82 0x1a2c647415f83d2 0x38ec6e8801e85e7) (w 0xb7417b8681098a 0x1a2c14a85d707de 0x16bc5ef82f30416 0xfbe31a80eb02be)) (q (w 0x10062dd8a410735 0x18cc2688ab50085 0x6cc2008187073e 0xa5406783ef0bba) (w 0x3ac0af85af0d16 0xe740c3840087df 0x16bc2ed85d90366 0x3ac0af80cf0d16)))) (q (q (q (w 0x16d4322840c899f 0x2c846c883b5073a 0x3ac0af84cf07de 0x3ae067868b0b5e) (w 0x33c2008bb715dd 0x57e34585af01d6 0x81c6a28c230155 0x130c340815f02c6)) (q (w 0x1a2c2d7829501d6 0x81e1f68a2a82bf 0xe6c1df86350031 0x1a6c75f86c287df) (w 0x10a41cf86811b92 0x27fc1f785bb030e 0x6bc31480410416 0xa542ee85d913a6))) (q (q (w 0x81c0af80cf0d16 0x290a1f7c5af01d6 0x16ec1df801913fe 0xa54020839d030e) (w 0x81c0af80cf0d16 0x3ac1f783e90b5e 0x5840b38d3e8083 0xfbc1f18041002e)) (q (w 0x16bc075820702be 0x60c31340418d16 0x287c50840cf8d16 0x102075c68b0686) (w 0xc5c76840418bda 0x59e01e85bc82bf 0x29421f7cc590f55 0x29bc40c44018f06))))) (q (q (w 0x440c44cf9112 0x21ac22e454b902e 0x12e429682548baf 0x11b428489988c4f) (w 0xdbc36386c5046e 0x1a74622844916da 0x34a31ac31112ee 0x238426380e90222)) (w 0x1b0e1db83af0736 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,490925348289396781),(2,144294180267714720978730915843553859092484),(3,67),(4,10847144930335655264275),(5,1148524019999588512),(6,17181909205),(7,127008694263970),(8,1805979735667294212),(12,119860593524869),(13,15101190279),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(25,103366240837765),(28,1148518521837527202),(30,116561655931021),(31,69823325341583921076568191),(32,15503646901),(33,139649050722388),(41,906210496653136089734894305340),(42,14905446628856175190060),(46,1035941177416278159),(55,140200686051494),(56,2656412220204165152772),(59,7674750854956036792455),(72,1491011),(84,468412297619251205),(85,120960709206197),(86,1148544913740734662),(90,121510062096436),(91,6493974569610130817159),(93,118211795648564),(98,1148541061422694496),(101,8523620417),(102,1040449725718233140),(103,1017926228882399405),(104,9445881514501254799550),(117,7121303500598176759970),(121,1794263),(122,134155922342061),(133,1044942876696084540),(140,572024227247915055),(144,51130982113313),(146,51131653275669),(148,7933059317379904643124),(151,7859218297890410627124),(152,76775054650757557179908238),(156,8191336257911895769230),(165,8523265060148270612625),(171,1573027),(172,574474002033391393988452622470),(173,1148524020133863584),(174,9445881511201511907504),(175,50583239663636),(178,1335399),(179,73753182877625248006832269),(185,1315075283132653572),(186,1315079681447600132),(190,76775091337039435514454100),(192,9408807866974168580148),(196,810742502202318980),(199,557138912068617926376649146470),(203,7010586963918794817544),(205,77378373709265926932037673),(206,727940178971566247381821734952),(207,8523301086195570983044),(208,6510157841),(210,792729753027379335),(218,819750800968704134),(219,8523710524),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981732978822),(224,19647332235249081842548777),(227,14161526967),(237,604184865207470191478015836168),(239,126455716831369),(240,8301904128514842706080),(242,58337349278960148035158152),(244,14295834787),(250,130857387614409),(251,8560329682331811217570),(252,1806001728584532012),(256,14647097636781151133702),(257,12685050031),(258,463918595878346759),(259,8560329705974398378119),(260,14647106643980540108804),(261,102266259734690),(270,249),(272,1153052362061512877),(285,30239925592079),(292,633902378396380561943999946914),(295,869298093988085922),(298,423388948615282714),(301,7248511027),(304,3959857188),(307,32038895664264827462058000),(308,869296994543542434),(310,869296994543485073),(312,936860884424458385),(315,869291495843684413),(322,69825498619964),(329,468425493705203782),(342,382843355278901268),(343,3394583748519789887508),(347,103366241058964),(352,12752183477),(355,8301958181607116439685),(369,10939777126),(370,262470492295739760873408970758),(371,69521536604025633131798580),(372,6327999056618036435086783427181860696531838490353150411980804),(377,127558516908205),(378,8560244123286015221929),(380,9372044992012438880411),(381,436884902009708561),(382,9408852905719489896608),(385,35738289135648),(387,32038969464754120205443078),(393,35737148137504),(396,32989308690452),(402,12886450356),(405,9445746397715198877729),(414,2576128491365168170659189658984502),(416,38085074311363111413989420),(417,869299743725289634),(418,15101141125),(419,1148524020670759074),(426,105015642783906),(427,1148522920622260386),(428,140200551743650),(429,12282355881),(430,12282405039),(432,1148555359436914863),(433,57430728741723774992588808),(443,53332153114692),(444,13490462889),(445,463904850171043881),(448,1153045214564614196),(449,15101141161),(456,80273342496835),(458,138001461469350),(460,1008875592206434356),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(469,1459208065542299652),(470,1459212463857246212),(481,954875284611965060),(487,2150145891370613291465072508452868),(490,4058752127208505663561),(491,2040033),(492,1335416),(493,12027736546106405347334),(494,807167736395659413864101257225),(501,16846143703),(503,67707151556744736760659984),(504,1035941177416278150),(505,1035945575865442438),(509,436900847076106257),(512,224307687497772),(516,954878033323925636),(517,6174711861),(525,46733606690866),(527,1044962122311262409),(530,15053020595190753755202),(532,923326993851793540),(533,15034196180),(534,8560172015657754787893),(535,932334193106534532),(537,9408852910117267865652),(538,986377388634980484),(539,1035923583082487951),(540,119860593524899),(543,572010484829167648),(547,9445881505702342885536),(557,130303671771268),(560,468430991934496847),(565,38387453479846891496267846),(567,7933005284632488460420),(568,1098999269787607236),(570,119989724897865631441428550),(571,1076480171736342663),(572,1153045214564843713),(574,1044962122311000230),(576,134155922415812),(577,69823399128548118870745222),(578,9408839394920540651680),(581,68010121093121211618459700),(591,14430027871),(595,262472607473139170062973124652),(598,1013431976714641553),(601,1004420928095289396),(608,14757823148216879308818),(614,9003029041895120978067),(615,963886880570130482),(626,120960574849172),(627,1013427027905618080),(630,34088551882774),(637,77078245336349749439611014),(638,936854835097075848),(639,1148555359436914881),(645,69825297244231),(646,67076383842349),(647,53881573171255),(648,9003051559345247076557),(650,436884902143983633),(651,604186074354929992805298602025),(652,32039854985043498058162197),(653,864790091011620897),(654,54406974981851287501832224),(655,46733606707253),(656,70126220951293887028846674),(657,9224371956933029675195),(659,140200686051506),(661,123314344747336098625716290),(665,436895898468458528),(669,53331481927712),(677,963886880570277940),(678,2150175607070081237328646583713864),(680,213312571277356),(690,1576329145255452749),(691,866596112242166784197556568142),(716,35738154827793),(717,950370033166598281),(718,7859123705255805616180),(726,5704925252),(728,14832099388),(729,8191255198066875490473),(732,129757942939812),(735,21103644531929143198848045331077283846),(737,4095650118955552137298),(739,4095641109555126394930),(740,436899746289295377),(745,544994385696464934),(747,584374197137547174708000391333),(759,120960574963908),(771,17114800329),(773,69824827506767),(778,140202833838225),(779,391858251249393671),(780,6107603004),(781,53332488618049),(783,200118431744044),(787,51683154108442),(791,13503588686185123004494),(792,1648386740299874350),(794,4685932398172464201781),(797,12952723541),(800,1144045712428351662),(806,1153052359980818577),(809,572010485164728400),(840,75263897394257518854242500),(841,1148554810553598177),(842,72241878047169870755922121),(843,14295670947),(849,572007736318550042),(854,77378373709244486455296041),(860,123708548628649),(863,2576128489248662452534512252690452),(865,4320663337629782631507284076838952),(868,69823804758733514997424190),(885,2804229396311381688324),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,9187523508076727451740),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,97926828689894800309157892),(894,123708548612265),(895,127005875388585),(896,4021858626415561875526),(897,116561118134333),(900,3252503),(901,391858252457369607),(902,3350807),(904,3219749),(905,3252517),(906,140752589652113),(908,3350821),(910,864790642713690166),(911,88254721147695765486141477),(912,1769972931565568044),(913,134152700993684),(914,1783483730447679532),(915,14352044320389790793794),(916,1819512527466643500),(917,1842030525603495980),(918,262472305868950137102397882384),(919,14499618272979467206722),(920,14942340130748496445506),(921,3187007),(926,981897982156111924),(927,1148541065248735328),(929,3219781),(930,3252549),(931,3318085),(933,633902377325937933076073472041),(934,67077457846349),(935,3252551),(936,3285319),(937,7416460411876467294344),(938,14647120165776485146642),(939,26643054691),(940,14610298737421724516418),(941,27381252195),(942,1121517267924459668),(945,3318097),(946,27112816739),(947,3318111),(949,134155586609321),(950,106115422920873),(951,80273342496875),(953,756685010740740136),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1143994578694602878),(964,963850593599782998),(965,13490266133),(967,819735405523927094),(968,1035908187637710950),(969,1008886589873487968),(970,123160269398220),(971,1463706163987136516),(976,100617461989524),(977,810728206269186100),(983,12282405030),(986,7248289851),(988,140752589668497),(990,1153061707239112827),(992,122606351818844),(994,99515802632276),(995,959374476796403762),(996,1035946126091026566),(997,127008694149255),(998,140202833838287),(1000,120960574963913),(1002,126458267238547),(1004,8117526758669507674244),(1006,15034196175),(1008,9408879921819226218658),(1009,5704917069),(1010,17614238560735380225243086713983975468),(1011,864790645398044726),(1012,7711644345298250858548),(1014,117111143178387),(1015,4362469393),(1020,2150098844208105591415719610859524),(1027,140200686035106),(1033,2150098845719521151874586942537734),(1040,572024230267854903),(1044,73753035276651610053705896),(1045,117111948648584),(1052,123706400710796),(1056,123709353959560),(1063,17114652711),(1066,13490266272),(1067,1117012568181407864),(1069,123708548120709),(1073,105565264355476),(1075,1153052362061652173),(1076,9408884439714182586569),(1078,9371981909726180876393),(1079,1148555906575147156),(1081,1116972980930379896),(1082,15101288663),(1083,1035937876733272169),(1087,1035937873579024425),(1089,436895898602676297),(1096,342312608973602825),(1102,824257699801710644),(1107,212945636320753039272520499204),(1111,12885778485),(1115,1153045213960839328),(1117,1338799984786681399450123550998534),(1119,463922444504809545),(1120,8523595838),(1121,51682885672982),(1122,59379802611780),(1123,13503588675189469765710),(1124,3837386676579804168214),(1125,463922444504735766),(1126,631419546256333135290557579426),(1127,1153061708313116883),(1128,1117016417612955768),(1129,1013432525396541492),(1130,1013430323420225680),(1131,1153061709118496958),(1132,1148554259388268664),(1133,1843336),(1134,106115691282594),(1135,1581192),(1136,981897982156013608),(1137,120960574963893),(1138,7248502869),(1139,21103746043025966528323443807335579714),(1140,31435871762645741338026025),(1141,1148541614937571521),(1142,15100608533),(1143,123709488177287),(1144,17114521810),(1145,17114521813),(1146,1148544913472233662),(1147,123154429902912),(1148,9127592000),(1149,17114259622),(1150,1148518521032097934),(1151,17114259634),(1152,9003074081740625051817),(1153,127008023134409),(1154,15101255890),(1155,55313042265356193239851081),(1156,91814791405590),(1157,122060220735623),(1158,572024229194113079),(1159,13154754729),(1160,4021858624766025973828),(1161,17181909193),(1162,12684615777),(1163,2990417),(1164,990909029768831124),(1165,1153027620096778400),(1166,1153045214430568608),(1167,30240126828564),(1168,959359089606295592),(1169,756686656652083240),(1170,900801844728102964),(1171,1121520017173348559),(1172,262470492037476332793191841836),(1173,1040455222471213252),(1174,1098995419684708499),(1175,140754602696880),(1176,33539064520742),(1177,104465886945415),(1178,1040442027123261575),(1179,53332018733109),(1180,9371846801737359761513),(1181,1044947826982305928),(1182,105015844151461),(1183,59927746158624),(1184,4362412049),(1185,104465886994601),(1186,810736450055700532),(1187,954851638131720256),(1188,963858837386477632),(1189,1044941227764777096),(1190,38387232159450402621153321),(1191,1035917534291869828),(1192,47834460618772),(1193,9445881507354093740240),(1194,1148541612789596302),(1195,15101255878),(1196,69825498669118),(1197,122060220588198),(1198,12953223304),(1199,46733808115765),(1200,17114603728),(1201,9445746390018014355616),(1202,1153027620230996128),(1203,1499299),(1204,106114214813768),(1205,8188076085),(1206,117112082866324),(1207,110511657222289),(1208,1121526065158439108),(1209,88515048603696),(1210,1148544912935469256),(1211,8523579452),(1212,1099005867595538637),(1213,1071984268421759057),(1214,571992890495336480),(1215,571992890495352870),(1216,2039977),(1217,869298093920936096),(1218,69825162911797),(1219,1148527860974534708),(1220,32989040255012),(1221,9002857884217955950761),(1222,4058752127206357917734),(1223,129757943079075),(1224,14831550515),(1225,414377898989232148),(1226,572010484829143110),(1227,13540387581146570522690),(1228,274854729019115366590001463342),(1229,140202833838281),(1230,140754602934455),(1231,53331481591825),(1232,35737685065760),(1233,34088551882790),(1234,38387859348739562897072169),(1235,144296838723723621971026709771024144056324),(1236,941361730507317316),(1237,391859901187923988),(1238,3837233538248413872133),(1239,631416522429119516040705622086),(1240,105007051849766),(1241,6510215200),(1242,17613995154484441645428280801531969540),(1243,1153061707440578750),(1244,572010484829167686),(1245,574468258824028433212132106404),(1246,797212457570738214),(1247,76774980764688875326275726),(1248,81919790981188),(1249,16845209692),(1250,15905800284),(1251,15905841244),(1252,1098995419349164194),(1253,9224471039422762541239),(1254,12953510066),(1255,53332622876704),(1256,604184865207686417045010022532),(1258,8523710556),(1259,19647332235249081842475045),(1260,122601385640006),(1261,604184865207614306663943946248),(1262,9371756706652786171986),(1263,29140078370836),(1264,73753035303672658330419349),(1265,69822679752751),(1266,3136266277794537988117),(1267,14295834771),(1268,314468810276252043934337310764),(1269,5704704053),(1270,9408884439711967797410),(1271,35738289086496),(1272,1148555905367113890),(1273,30240126844950),(1274,114905475416096),(1276,122609976647877),(1277,1153027620096827559),(1278,4362584112),(1279,9003029041897000100018),(1280,468430989786751023),(1281,67076383940677),(1282,34088820334630),(1283,32947139699609123953328172),(1284,1148518522240204962),(1285,1098981675453816996),(1286,96768365985928),(1287,1040433780048076967),(1289,59377990410260),(1290,32989040254996),(1291,35737819324436),(1292,53332018855953),(1293,138000991248478),(1294,59379802611732),(1295,869298644079460514),(1296,6174695484),(1297,50583239688252),(1298,117110136520868),(1299,1098977826827509908),(1300,108311895253074),(1302,15503909071),(1303,53332018872340),(1304,4058752127208774099017),(1305,1148555359906652350),(1306,140203706245310),(1307,696373),(1308,47834460635158),(1309,869295345074798754),(1310,35738289086512),(1311,391851654179504150),(1314,572010485164728352),(1315,1148555359906676919),(1316,468396903785209861),(1317,1044941227764793508),(1318,8523620405),(1319,50581561843732),(1320,200118431686700),(1321,572024229798355023),(1322,1884323),(1323,6752179403060328964128),(1324,120960574455941),(1325,1098995421160833093),(1326,127007083225174),(1327,9371909852130196578344),(1328,9224471039422963835027),(1329,140203706269883),(1330,38387896246746154290192452),(1331,76774980764688875326128161),(1332,16712007893),(1333,936841641964216462),(1334,3837251565841264443409),(1336,14899929301),(1337,10737590281),(1338,311992929939422362203222278210),(1339,1153045212618424485),(1340,16712007861),(1341,9002875904114224939156),(1342,99517748904069),(1343,12886450351),(1344,15905554492),(1345,1013430876867526816),(1346,9445746397715266904224),(1347,8302025743298712887456),(1348,1098996520874180756),(1349,8187977788),(1350,8187977781),(1351,5839167508),(1352,5839167541),(1353,1153052362061488304),(1354,33249297426088228964261943),(1355,5704925204),(1356,3837359656632179826705),(1357,17613609734229285804612571495567343620),(1358,1040455223679312073),(1359,14430027923),(1360,9408965501208202059959),(1361,1639360846528741420),(1362,1144050652847767612),(1363,1153061709118447799),(1364,140202162667718),(1365,109413689344135),(1366,77379554490088414751883468),(1367,314470321470415540720478142508),(1368,468430991665971238),(1369,1071984270166646959),(1371,4058752127206894788649),(1372,140751247319216),(1373,140202833797265),(1374,1076417492458979366),(1375,1153045213624926303),(1376,8523726942),(1377,1153027620096721056),(1378,1153045214564835488),(1379,1153045214095081632),(1380,1153045214095073440),(1381,1040455223410761924),(1382,292763115857379348),(1383,262463237818372264576912883718),(1384,1310853),(1385,117111142457365),(1386,2040039),(1387,9445602263833748193440),(1388,4021867631414518071340),(1389,32038674249289998237212676),(1390,8523522108),(1391,936836693155217543),(1392,7248511041),(1393,572010485164662857),(1394,9999933525),(1395,1044962122310688903),(1396,117112082825397),(1397,124807187701924),(1398,124806717800596),(1399,118211795779765),(1400,15503769766),(1401,900818888030584849),(1402,9445602261084834906272),(1403,100617260441735),(1404,69823350890528),(1405,127005875388551),(1406,9445746381770468901024),(1407,463918595878494230),(1408,68010010381126071458250884),(1409,4058752127208035786790),(1410,71335183601388607151308932),(1411,136901278285876),(1412,8560329696077853819015),(1413,140202833797330),(1414,12282282047),(1416,572024227046481959),(1417,122058073039008),(1418,1148544911525945506),(1419,959359089606967336),(1420,9445746381770133438626),(1421,1153045212618539184),(1422,5704925237),(1423,12953395335),(1424,8560329705973458854023),(1425,12953510054),(1426,8523726910),(1427,9445881505702812680354),(1428,1153061709118423103),(1429,17114259637),(1430,9445881510652762488994),(1431,1153061707238965410),(1432,819754093932625941),(1433,8486403092793753395252),(1434,77380661335249838392287394),(1435,7785350250756844961924),(1436,54432000286740),(1437,123160135155921),(1438,35737685008401),(1439,468430991934283783),(1440,1013427027099844741),(1441,3136216737647807332357),(1442,2150190453584585897409895756611588),(1443,752158315597078564),(1444,9445746397713320378420),(1445,4058752127208773836841),(1446,17181909173),(1447,468400752277233669),(1448,490942942623146004),(1449,47832917008403),(1450,12953510069),(1451,9999671349),(1452,53332421550148),(1453,69825498669088),(1454,106115690905654),(1455,77078171589914098054824056),(1456,3800421132488084480022),(1457,9408884439714115485872),(1458,3837386691973973729321),(1459,981897982156210240),(1460,391843407506776071),(1461,1144034165945630846),(1462,876604),(1463,38085074315869460290191404),(1464,134156258173124),(1465,876636),(1466,103366375415977),(1467,14430101702),(1468,6174507067),(1469,753723),(1470,69827176046639),(1471,127006747828393),(1472,53332018831392),(1474,9408839382824302059682),(1475,3837386676580274069545),(1476,67623992074276),(1477,247725470584791078),(1478,311992929976338370547801489474),(1479,6174416941),(1480,6174548027),(1481,1004420927289540672),(1482,468430992672219143),(1484,1040455773166575782),(1485,3911169165218134999084),(1486,9445881511203122577584),(1487,8523702366),(1488,69825297080375),(1489,69825297129531),(1491,468430992672546863),(1492,7181320242),(1493,1013406682913554568),(1494,8560194582591139094664),(1495,77077544288009656045191330),(1496,69823350923296),(1497,1004420926618452022),(1498,3837359659931050491912),(1499,108312969494662),(1500,311992928832482594397054402592),(1501,13758963876),(1502,50581561843748),(1503,1148555359436914878),(1504,127008023158985),(1505,292763115857453076),(1506,1148548761762906235),(1507,4021858607171692167176),(1508,9003020034147855515796),(1509,243207025469734916),(1510,8043748802220925706402),(1511,1212561),(1512,32947139699609123953328189),(1513,33551602663459632861003820),(1514,9408956494009484279928),(1515,123708548628676),(1516,1148545463832297638),(1517,14905446628855839596585),(1518,571992889958408224),(1519,1044962122311065775),(1520,981902380337037398),(1521,1148544913472413897),(1522,12684615772),(1523,1148548762098712766),(1524,122060220833990),(1525,50583642480708),(1526,1148539963723579554),(1527,3837386668332527419400),(1529,47832447107091),(1530,14899929159),(1531,67075914219597),(1532,887284450118410310),(1533,572004986733994039),(1534,6510329888),(1535,70126184003803232857030790),(1536,16845119553),(1537,122408425186410819356295234),(1538,1004420928631717972),(1539,12148088979),(1540,1004420928095387712),(1542,70126220681077909386616914),(1543,106115355779234),(1544,9445804946159153053865),(1545,9445746397715938058400),(1546,122060220809287),(1547,127008023134343),(1548,8560226111637156855941),(1549,70126220951332925597876358),(1550,1044949476249747589),(1551,101553347930352102320373776),(1552,3837386668332997222436),(1554,1040453574143000708),(1555,9445777913566272553133),(1556,59379802447925),(1557,1153061709118161071),(1558,1843348),(1559,1212449),(1560,4021732521227411881988),(1561,269898736994379865885369737277),(1562,463904850171019311),(1563,463906499438460975),(1564,1182079706313987707294388824990926874981056516),(1565,468430992672694351),(1566,1765480330611507246),(1567,7181353014),(1569,631416522428763731119649030182),(1570,67077457584181),(1571,14295302277),(1572,8560257636834548449415),(1574,53332622876737),(1575,123709353992340),(1576,1153045213558153376),(1578,77077839584549018143350918),(1581,110513066606725),(1582,1652879341253935148),(1583,5704744980),(1584,127556503502957),(1585,127557107744932),(1586,9445656314170799628326),(1587,1044959372659204229),(1588,140204444647617),(1589,628940642682630724100044357767),(1590,100617260531847),(1591,131404995559591),(1592,87970863521925),(1593,2039989),(1594,118209782030471),(1595,17614380569785721819540063253036343300),(1597,2040009),(1598,1035946125218177158),(1599,1187975),(1600,831924723608170158329017245737),(1601,1747425245675167748),(1602,17114341552),(1603,1747420847360221188),(1604,117110606307506),(1605,3837386689776091471910),(1606,2150098845719447346883892655210500),(1608,134156258173092),(1609,463922444504834121),(1610,14430150854),(1612,100616857993255),(1613,8523522101),(1614,436899747497435168),(1615,53332421566496),(1616,50581897322528),(1617,1153045214564786336),(1619,99516540919941),(1620,9003002019749346033870),(1621,14899962071),(1622,35737685082148),(1623,12282282131),(1624,1126034062765080754),(1625,8523522113),(1626,6510256195),(1627,9002898420463094104198),(1628,1116992771199770677),(1629,100617462030484),(1630,4538394495273078022217),(1631,3691421716),(1632,549493036112338997),(1635,120960574890165),(1636,127008023060627),(1637,8523579457),(1638,572010484694786101),(1639,1153061708313141438),(1640,1153061709118496990),(1641,1153061707440439407),(1643,35737685082132),(1644,17114652870),(1645,1013431976714698897),(1646,12148015251),(1647,4362469408),(1648,53330676531260),(1649,1044958822098567304),(1650,4362584096),(1651,7342628397935618048132),(1652,13490192519),(1653,140203236450505),(1654,1581204),(1655,140754602811585),(1656,15101255859),(1657,14832099393),(1658,5903624693511411515460),(1659,1013430876330508448),(1660,99517144924307),(1661,981901280825409620),(1662,28412966863737468869582852),(1663,1098994319703179412),(1664,8523620412),(1665,123709488029759),(1666,17114341545),(1667,127005875314799),(1668,5704802357),(1669,20272877106370138091793196425368715270),(1670,2576128490155799620174094440783916),(1671,262471398990104467996261335084),(1672,38085074315869460290175015),(1673,14430126287),(1674,15101075604),(1675,13490094225),(1676,140754602959031),(1677,11342610577),(1678,1004372540053184550),(1679,571992890830938144),(1680,1098995421161300116),(1681,9150598490336890814584),(1682,81920126541909),(1683,118209647952019),(1684,2089209),(1685,1076417492459208774),(1686,69825297129527),(1687,50582702825532),(1688,15089819494550180372486),(1689,110511657222279),(1690,1013429776953016372),(1691,122060220784775),(1692,136904768733399),(1693,53332018757692),(1694,1013429776953188487),(1696,382836208453361669),(1697,16712007905),(1698,17114652838),(1699,572010484829003831),(1700,9445881507353758081184),(1701,77380070940361938091606176),(1702,571992890830938160),(1703,77380661308245834894655648),(1704,67076383744045),(1706,3837386691974174941191),(1707,50581092057133),(1708,391858251249369095),(1709,1153061705090981983),(1710,69826371133527),(1711,2150158270771006118239627001348102),(1712,1035941177416278183),(1713,16711950517),(1714,140202833797318),(1715,9445881521098123124919),(1717,70126220505421030774784055),(1718,15906611322),(1719,53332622876752),(1720,633894821650777291323883446432),(1721,127556302217379),(1722,138003609215174),(1723,9408911456363406213310),(1724,1148541614467727558),(1725,77378373754336014643912866),(1726,53332153114644),(1727,140204511600833),(1728,10256777048639016419346),(1729,3837314620635906121735),(1730,122060220211335),(1731,69826371084375),(1732,36876259347866505580003372),(1733,2576128491667288936085707345477676),(1734,1013429776952729733),(1735,1153048512093036720),(1737,1071984270166646950),(1738,130857387352233),(1739,628944875140655633598753669294),(1740,1071984268623061157),(1741,163426221028544491710826299398),(1742,1008926177124515936),(1743,1315111018065862660),(1744,6510329921),(1745,4058752127205888016406),(1746,14899929235),(1747,1153045214430625985),(1748,999917325514866823),(1751,572004986935435337),(1753,119687567288493311217205314),(1754,1648378493358686257),(1755,50583239622709),(1756,5704745013),(1757,77077581330114941900103842),(1758,3837251556495415623697),(1759,120960574890117),(1760,69827176308815),(1761,810739200848347188),(1762,981897982156275784),(1763,6641377364520427208759),(1765,10737868853),(1766,67076719550524),(1767,1013432525530955909),(1769,14295670944),(1770,1071984270166999175),(1771,15235268791),(1772,554003234286264358),(1774,262474119257666047147497807878),(1775,32040297801484556246286402),(1776,2040001),(1777,127005875339426),(1778,53332488618001),(1779,69826370871355),(1780,3837386668332997222408),(1781,2576128490155799620174094575067180),(1782,51682885427219),(1783,122058542678043),(1784,53330676531248),(1785,32988905766931),(1786,127558852305022),(1787,2150098843603716459575852614696964),(1788,17614096554156082120646062487361650708),(1789,1148545463831945391),(1790,14295498899),(1791,15101255893),(1792,77379554490088414751850656),(1793,50583239565331),(1794,12684615765),(1795,29140413947945),(1796,9408911464061128679632),(1797,7248535643),(1798,8302034746646522224705),(1799,38387232159441056772317225),(1800,3173137230899041058820),(1801,7248240693),(1802,3579091739246523310141),(1803,3837251556495415623687),(1804,105007723020320),(1805,468426593351049284),(1806,887266307572621385),(1807,14905541226988472623148),(1808,9150242665829321703544),(1809,35738289143825),(1810,67076048461901),(1811,127008761307337),(1812,4464575966839121977352),(1813,1013430876330262673),(1814,6174449700),(1815,104465886920755),(1816,15503646892),(1817,999912929481719953),(1818,1013423728363831441),(1819,127007888842916),(1820,1153027620231053457),(1821,119861063303365),(1822,70126220505421030774808631),(1823,17614035657403322253988199937570127876),(1824,571987392802971689),(1825,1008923424519667808),(1827,1040437629076996258),(1828,1040442028130336904),(1830,9445881521098727366875),(1831,8264789916149677891593),(1832,65894242622850078675615876),(1833,140752589545632),(1834,633902377916810261919564226722),(1835,973052910991602402545413726274),(1836,1040435979809603719),(1837,554657587949583221822182842406),(1838,51130847756321),(1839,87970863521927),(1840,17046528094),(1841,2150187986168168849249794175631432),(1842,727940178971566247382023061544),(1844,114362699776169),(1846,212951378866001689299296362502),(1847,97926828689898649003040838),(1848,1315075283132653589),(1849,896276805966422054),(1850,1017930627264356516),(1851,8486403099393105141824),(1852,65894242622850079749456006),(1853,9371981927318366920809),(1854,8486403092796035375156),(1855,572024229798092847),(1856,1013402285940146216),(1857,119860794826885),(1858,71939646596776410226475208),(1859,571992890830880815),(1860,9371765736939972976680),(1861,122060220645559),(1862,8486430125394151063735),(1864,8486515702033475068041),(1865,9003056066243409289364),(1866,76775349870719781553152165),(1867,3837138962656239099909),(1868,32039965665507936691077124),(1869,1013430326977495200),(1871,71939646596776408078729384),(1872,869298644079485090),(1873,77380661420837475651690679),(1874,8560302678328783478946),(1876,1153045214095081665),(1877,567511831393312814),(1879,9408884439714182652111),(1880,2576128491667288936085707815362606),(1881,14610298738520363483168),(1882,17114652807),(1883,106114952658996),(1885,117111747141780),(1886,6510329873),(1887,7932829615108083712095),(1888,963875880353570880),(1889,869295345410384034),(1890,1153027620231028896),(1891,1144030860094898229),(1892,572013783632502857),(1893,51133398310982),(1894,31133308234815862628343847),(1895,117112082825309),(1896,50583239622676),(1897,990909030104334517),(1898,59379735519302),(1899,67625804152854),(1900,963869836059918422),(1901,963850594338021462),(1902,963863238788849750),(1903,35737819324452),(1904,122060220670135),(1905,16040058974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611282 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf84272892b0fb9 0x3a4077842e8fbb 0x23823eec7dd10bf 0xd02435c5470a92) (w 0x200452286b70d42 0xdc412e826310d6 0x14943cc813d0fde 0x201416184e51a2e)) (q (w 0xa7436149d3862e 0x2c5c4e983b70736 0x1f761da87dc8d87 0x2963ee80a51269) (w 0xf9c03d83b51c91 0x2f043ff80a50d86 0x2961b281570ffa 0x7b4361c29b1279))) (q (q (w 0x7dc04586ff05b6 0x1a344e446ff8bf2 0x33a409582da8fbb 0x1622095c1b3126a) (w 0x454495813311fa 0xe7421a839b014e 0x2b44074885f010e 0x4ac5e081050212)) (q (w 0x4ae6f181ff03f6 0x3d634483b501e9 0x105a2c4c1491d35 0x216c74948fd8946) (w 0x89c0c480ef0106 0x17c471b83b50b6a 0x1f740df86890b5e 0x1bfa42dc36502ae)))) (q (q (q (w 0x134442d80a50356 0x24a2052c36502ae 0x1aec37fc2350882 0x32845c8837506e2) (w 0x1340258a3e90b7 0x2ec429d89288097 0x24f6331897e926b 0x1a2c0bf89e110c5)) (q (w 0x265a431c5f70b5e 0x25dc35a80530892 0x1a7435b85090d3a 0x14e59288c108da) (w 0x37d24cbc6690e15 0x179417149c98bea 0x334412389f093a7 0x1a2465849f796c6))) (q (q (w 0x28ae1f885029423 0x1a6c32f8d2b0da9 0x290643a8d8c947f 0x278e6da89e318b9) (w 0x207c521c31700a5 0x29be40683351022 0x1bdc4ea83a71221 0x18b455787290526)) (q (w 0xdbc10986b4874f 0x171c2874911862a 0x157c1d384f1051e 0x183c4608b5316c2) (w 0x2cfc1e682c30122 0x22fc25e83a689e3 0x13c419c86c11bda 0x24430783cd167e))))) (q (q (q (q (w 0x110438043a78586 0x187a278c29313aa 0x904560450f8f06 0x33ba380c8c10b8f) (w 0x15e439f4ab58dbe 0x24b6346892c8e7f 0x262a4a1c3491285 0x53471a498b8646)) (q (w 0xbf60aa82fc961f 0x3aa5b0c6a71d45 0x161c24240eb8692 0x2e0e3078bd2890b) (w 0x2bf25cbc5e7156d 0x10e40c74afd8dce 0x114e2298d96831f 0x3aca414c6891051))) (q (q (w 0x1c7364ba596e6 0xe5e1cb89b49783 0x216a19ecb9f0679 0x3534423485b96e6) (w 0x2d8a4dac8a11062 0x179441a4b9f8956 0x22c3a94bd3905a 0x18446e3883697e3)) (q (w 0x10b461446138c26 0x10b618883a309a6 0x5fc3b68a0f1495 0x2542507c5af05e6) (w 0x1e2e37e83a30f16 0x2c941968e2f0cd5 0x2eea605c4b70d3a 0x328a2ebc6210bae)))) (q (q (q (w 0x1462611c6e702aa 0x146626a84d716e6 0x1202620c61d16e1 0x150c28c4c4b8762) (w 0x1a7471283f518a7 0x27a262bc4b70c16 0x108c30c88e50432 0x170425b860b18ae)) (q (w 0x23946198bea8847 0x12dc20e852d0c32 0x641ce8cd897d7 0x2dae5b58023003e) (w 0x16bc00085e3083e 0x3a7a20fc4231392 0x30ce32b85db048a 0x30cc3198b1d1049))) (q (q (w 0x107c3108c4b0d16 0x12ac00085e3096e 0x107e211878b0b5e 0x14944ee86331c11) (w 0x2dac1d886210bae 0x12dc20f80411c4e 0x16bc25580010bc6 0x107e21189c90f16)) (q (w 0x175e36e86a71c99 0x24723c5ca371049 0x27260aa8c230a26 0x39c0a48d1711a9) (w 0x272246acb1d104a 0x23543bd49dd8dce 0x175c25b83450f96 0x314a20fc423083e)))))) (q (q (q (q (q (w 0x108e34e8e250c16 0x5fc65d8a290b71 0xbfc30e81b691ab 0x2b0246acb7511aa) (w 0xd5c59345c38b86 0xd4c0ab83569453 0x1a744b0886c98af 0xfcc22f851917ee)) (q (w 0x1bf45eb8ce300f6 0x2fac2a184d50746 0xfd42f184b709de 0x107e000841f0956) (w 0x176a28cce250a31 0x91633a89f1048a 0x88424d84a516d5 0x1af42f186330bae))) (q (q (w 0x26ea0fec1fd0dba 0x243c0bd865d094a 0x7f443b82750c46 0x1f3a0fec6dd0bc6) (w 0x15e4514486d93a6 0x1af44368358921f 0x420f84d103fa 0x1b7435e886d164e)) (q (w 0x426881fd0af2 0x5242d241fd883e 0x377c335486d894a 0x5fc4e849bb9752) (w 0x27462d7868b16fe 0x274e6ca86291815 0x1be417280df12a1 0x1d944e9880d0522)))) (q (q (q (w 0x157c39889bb084a 0x1a747128c0d1b5e 0x207c41288151022 0x13440d689d11522) (w 0x7f400085e3096e 0x11c00985c1083e 0xdcc09d8c6a8ecb 0x2e0c4f185df0462)) (q (w 0x208448886290c1e 0x1a7416185c1066a 0x1fd42f5884293a7 0x26ec14789d296d7) (w 0x182c71285530abe 0x178c25b869d181a 0xb0c04885c10002 0x2bf24e9c00116d6))) (q (q (w 0x1b9c00e86ad029e 0x1fc47408afc8d5b 0xa244e983650d5a 0x178c606855f1376) (w 0x389400e85c103fa 0x1c25b860b0d3a 0x274e000841f0eca 0xdca4aec0d512b9)) (q (w 0x183c14789e314ce 0x2084488897f0aa6 0x25745b583351a5a 0x62c02b805b0362) (w 0x1a742e081fd13a6 0x1d9416184b70c16 0xb924aec001083e 0x7424e9c7fb100a))))) (q (q (q (q (w 0xc40158bdb0592 0xf3c5b587311472 0x17ac35688811bba 0xa24147829113a6) (w 0x254426b852d1376 0x11c2e0800712ba 0x1d94305869d1c4a 0xb2625b8001083e)) (q (w 0xf3e41680411029 0x17ac3f980410fe1 0xd2c72c43cf879e 0x2dac4e985eb105a) (w 0x26ec14389ab051a 0x254426b83930a5a 0x1a7471280470b82 0x41e784b70c16))) (q (q (w 0xa8c5b68424851b 0x1d6c317866b0abe 0xa346848d310f1a 0x389430582c9079e) (w 0x11c2e084b70d3a 0x24e4000841f0eca 0x7f420f80010eca 0x27546a8861e851b)) (q (w 0x36c6988e990f06 0x1542164c69d01c6 0x275435b86ed0432 0x1a742a180df01b2) (w 0x26ec06482e48aa3 0x135c1fc852d1472 0x471284b712a2 0x2044e88b3087f3)))) (q (q (q (w 0x2a3c26880d50202 0x178c27781590292 0x16bc146841f0002 0x14b454683ce8a5b) (w 0x14b6000841f0d3a 0x14b440581591079 0x12dc27785eb0e16 0x7f420f80010bc6)) (q (w 0x108a296c5af051a 0x14b4211c88717d6 0x14b620f81fd096e 0x1ab64028159106d) (w 0x1a744a8839307f1 0x1e2a1c9c4b70c16 0x3844d543f9941e 0x202c2688863104a))) (q (q (w 0xfe442980010bd6 0x107c0fe85e31016 0xe4a1fcc0010bd6 0x184e30985518aa2) (w 0x1c2e084d110c6 0xb0c34e8e25096e 0x1d6c40285508eb7 0x42f580070b82)) (q (w 0x20323adc69d1c4a 0xb241e7815910c6 0x13bc3ad86ad0726 0x16bc2e085e309a2) (w 0x182c00085eb000e 0x1d6e34e8e25096e 0xf3c0ac8a0f1019 0x13bc35683930592))))))) (q (q (q (q (q (q (w 0x1c2d785c10bc6 0x12dc30580010bd6 0x5663ad869d1c4a 0x17042f18a0f0c25) (w 0x1a7471284b7000e 0x40ac82c30eb6 0xfe420f828d0a5a 0xb2457e87f082b3)) (q (w 0x5643db88050726 0x182c712875b028e 0x12dc2f583f90d3a 0x1c296828d0b82) (w 0x12dc2118001083e 0x15420acc41f03fa 0x1a7471288650e16 0x56473d84b7115a))) (q (q (w 0x107c0fe80010bca 0x235451b8e7c851b 0x178c43b828d17a6 0x7f420f8e7b096e) (w 0x314a146c1590002 0x3894305828d17d6 0x7f40ac8e7b0d3a 0x56600084b7083e)) (q (w 0x74c1098211036d 0x85c4c4416d82da 0x6da108c31b036e 0xec40c7428d863e) (w 0x17045658a2d153a 0xe741cf8502831f 0x1a7c28486b68593 0xfe624685328727)))) (q (q (q (w 0x21444228159108d 0x14265c581d28847 0x2abc12084651705 0x14b64608ac10b22) (w 0x14ce2f883b90b75 0x37122a8c0ed056d 0x30ca309c5470a92 0x17640c3817f0812)) (q (w 0x17b45b88c910b5e 0xefc5b846ad8d16 0x15cc5428ac68e17 0x42402c8b008eb7) (w 0x1d964ab814915a2 0x25da285c4670a15 0x2b023c5c11d023e 0x82a431c46508c6))) (q (q (w 0x219633e829b0ed6 0x235611c82410ba1 0x14145238c6f05b1 0x161428086770cfe) (w 0x25462b68c129273 0x25f222cc459017d 0x2d1c16a495d84ca 0x24f649e86c492fb)) (q (w 0x23224d5c96319c5 0x1f42464c5e7032a 0x27ea4e8c4c50a8e 0xd4c59a42038406) (w 0x30e24e9c27f0dbe 0x1b9456149e3986e 0x1a9c2bf86d093f7 0xfce2fa83f2941f))))) (q (q (q (q (w 0x247a025c0490095 0x2e72183c989060e 0x15f42834a398dbe 0x128c2064a678992) (w 0x151c4714a858762 0xcb46704a9d898a 0x2b2e2f68e9e958f 0xa5407680e719cd)) (q (w 0x283612b8a0c9603 0x33fa598c1451cbd 0x12ec1724b358ce2 0x2d1e26e84d70972) (w 0x2dae08485731b09 0x15745ee83131269 0x2c2a49acc4d0282 0x1c346c04b7f8996))) (q (q (w 0x12e425d84251a1a 0x2e042a64b8b8cd2 0x205c40f85930ab2 0x19cc4324b9d9032) (w 0x165c23186fe90cb 0x1aec1c983711942 0xc5c0a08da106ea 0x14f4408881f1722)) (q (w 0x4ac0ef892e8dff 0x1b7c0a388df00de 0x2ea625589608257 0x203409586ff101d) (w 0x2ea440d88170f76 0x1bfc40d412b902a 0x20aa37fc8151752 0x2ea440d853d0fd2)))) (q (q (q (w 0x1ec09747e9902e 0x4be40b88150106 0x1a8c2c9811712ed 0x1c02351c55b0a52) (w 0x281c35947018ab6 0x203434d8a4697bb 0xac22282090d66 0x14e4246840507fe)) (q (w 0x207c3c287870e5e 0x15542ac85531022 0x10da3c3c55b104a 0xe5406081390ed6) (w 0x2f2c53186a713e2 0x306161835f148e 0x1dfc6d98a510e99 0xac060880d0412))) (q (q (w 0x1eec20283ff0092 0x20741e68811103e 0x3062ad88250aa6 0x304246858d17b9) (w 0x8f42e7865f0b56 0x1e1c318823103e2 0xf34408881f0c52 0x20742aa85590ab6)) (q (w 0x39f469488228183 0x173a09cc5c107ea 0x24346af43958322 0xf342f284f10c56) (w 0x10de25f84bd0cc2 0x1b7445b84331691 0x34d411089f68867 0x1eec31985d70da6)))))) (q (q (q (q (q (w 0x4bc420474d8dba 0xe7c0c04787902e 0x20641d883e516fe 0x1fc40fe8e690d72) (w 0x4e42f383450f0e 0x1d3440e8e7d05ce 0xf5c41187bb0bc6 0x206c36e8b488273)) (q (w 0x7f629289d48303 0x1392173c3c71769 0x368440d474d877a 0x3adc40783d713ef) (w 0x3062531c5530d1e 0xf945e687a30946 0x141465584cb0b36 0x34e21f2c7bb0a02))) (q (q (w 0x26ca531c5fb14c6 0x291458349b38282 0x1a3c75b880f0282 0x206c53188190a7a) (w 0x1cac2004a6387ae 0x165624485948803 0x1e0c212861f11c9 0x2ed649f81b6960f)) (q (w 0x24725e5c6891921 0x14125eec6e7029e 0x1c2a1f4c3e90ade 0x18842808c250ce2) (w 0xfa439e87bb0ae6 0x1682385c81b10ea 0x25dc3cd85250962 0x20940a483171282)))) (q (q (q (w 0x19fc72c87a29817 0x122c19680ef01d2 0x15dc2b688c1189e 0x2094605855311a6) (w 0x298c4118159102e 0x3a40d987a29817 0xd2c6168ad105b6 0x205c605880f128a)) (q (w 0x206c385881902b2 0x3732385ca631046 0x205c34e8c0b862e 0x2d6a606c70b104a) (w 0x12ca49ac9350282 0x17c41f183e5150a 0x51c1a581308967 0x4c6407858b014e))) (q (q (w 0x13f471882290295 0x12cc09884af010e 0x1c2c3dd8e2717be 0x16bc5908c0d101e) (w 0x8ac2db41318be2 0x3afc2ea814b030a 0xa7428381b30906 0x71c16d81370ce6)) (q (w 0x154c0a3834b139a 0x1eec72381fb0b5e 0x9e477186568297 0x35bc24385ed0c46) (w 0xf3c2a58e470296 0x205c606880f0262 0x1c2c0df82c30f76 0x4c64128a631046))))) (q (q (q (q (w 0xf040c286230b79 0x298416d81b30f46 0x156c4608a1b065a 0x2ec412870b1032) (w 0x391c09886890b5e 0x3684407414b8f76 0x20642ad814b0453 0x209438581310176)) (q (w 0xcb468386c48263 0x1fc40d5869d05b6 0x7da098c8250262 0x17cc6dd85f302f6) (w 0x1b520a5c1310f76 0x7de33b84b513b2 0x175c36e88670e79 0x27c44e544838c66))) (q (q (w 0x16bc34480f50416 0x3892259c5f11bf6 0x156436a854d0d36 0x12dc29a84f50aa6) (w 0x206c0fb84b3102e 0x18cc66c8483078a 0x1eec1fa85f110d2 0x16bc40c8131103e)) (q (w 0x188c6cc85b683ef 0x6bc27d847313e2 0x3ad42f68cd912ea 0x4c43dd85af1a8a) (w 0x7dc1e7854b0d12 0x298c0a582c31046 0x206a0a5c1310c66 0x205c36986dd1816)))) (q (q (q (w 0x1b5434d814b019a 0x4c447a880f0c66 0x1af436f819a819b 0x4c42c280cc8337) (w 0x336098835f0296 0xd1474a86fd0311 0x4c62fe8bbb0762 0x141a0a5c5fd07c9)) (q (w 0x51428e41f7838e 0x19fc47f43cf8276 0x161431c83f10a0e 0x12141f88d768907) (w 0x17243cd809d0906 0xd7c29a83cf026e 0x3341fa88250b0a 0x161436e8380879f))) (q (q (w 0x120e30483e48703 0x206c1e788151272 0xe0641285850702 0x204440f89350fe1) (w 0x152c0a588150702 0x1dac1aa414b89a2 0x19fc33d814b05ae 0x152c3dd85010ce2)) (q (w 0x38320a5c81b09a2 0x52c43a81491a6a 0x52e268854b0702 0x154c2b98c4d1035) (w 0x52e268854b0296 0xf921c0c14510a9 0x206442a82d7025a 0x50c432889d087e)))))))) (q (q (q (q (q (q (q (w 0xd6c40d83810f36 0x39f42f387f10706 0x208c3dd814b0bc6 0x52e066881d14c6) (w 0x205c1adccf30fa1 0x1fbc24a43818296 0x1d043af82131cde 0x13c46c58727051a)) (q (w 0xe0440a8e7d1666 0x361c3628561066e 0x204440f8de71582 0x205c05d869d1032) (w 0x52c2c58a631046 0x2e5421b428d819a 0x207c46588bf0cca 0xe0653188231022))) (q (q (w 0x5242d084871cdd 0x1c9c4bb87410a4a 0xe042a9855f1d62 0x205473e8b3309e2) (w 0x298c4118811103e 0x52c40b80bb1032 0x33440e862b0c5a 0x154c0a48e0c8703)) (q (w 0xd6c1c043839182 0xa360a58817051a 0x2ec40c855b1b41 0x206a1adc14b102e) (w 0x216a146c35b051a 0x4ac2cb8c9d0912 0x204429e8141062e 0x205c05d88190586)))) (q (q (q (w 0x12fc07d43818296 0x322c45f870d009e 0x3ee246858f084a 0xe0614683811049) (w 0x165a1e7c4610849 0x14f418b83e590b6 0xe061c0881a886f 0x54c1ba80af0f35)) (q (w 0x100c24385a1062e 0xe0476783a307fe 0x20641e685250aa6 0x17940a588170176) (w 0x33440e8a631046 0xffc1d185ee815f 0x208c2f285a1090e 0xf34057813b14c6))) (q (q (w 0x205c29280bb1032 0x20742a983810296 0x60441240af819a 0x154c1c0858b051a) (w 0x2fa440c41818276 0x1742242c3c51666 0x2e3224ac233046e 0x187c7378e0b08c6)) (q (w 0x2e44650872b0f06 0x15942f28ba50e8a 0x204440f872b0ee2 0x208c6508b910b16) (w 0x12541b944b394c6 0x1794259849591aa 0x20740c08a631046 0x154c1fa8485015e))))) (q (q (q (q (w 0x52c40b828d0702 0x32845dc40af819a 0x4ec21941819722 0x207c29283170302) (w 0xa3441283810586 0x20543e8814b102e 0x2be0a58817015e 0x122a0c0c7871029)) (q (w 0xa34412856b0aea 0x12160a588170702 0x1994672832d135d 0x4e409d83cd117e) (w 0x207424284330302 0x2bc1468825019a 0x205c05d88190702 0x20408340af8296))) (q (q (w 0x1eec3f88b3701de 0x52c40b80af098e 0xedc05a840e8273 0x25043cd40b59b7e) (w 0x1e8c2708d3302a6 0x166c3f880b5081e 0x1eec1e28b330d72 0x130c40c84c7019a)) (q (w 0x205c05784c51a6a 0x166c42040b58296 0x205c05784c70f76 0x137c2d041818296) (w 0x25043cd81530206 0x25041c9872c851b 0x100c231843d062e 0x154c1468063080a)))) (q (q (q (w 0x179c0c08815117e 0x2074408881f0272 0x130c40c84b5019a 0x34d42c58a631046) (w 0x52c40b80af098a 0xc5c35a40b5816a 0x291c0c58abc8273 0x22fc412855305b2)) (q (w 0x20742f283cd06b6 0x12d433f8677019a 0x205c05784c31032 0x208c05a881b0296) (w 0x2d44fb418194c6 0xd6e37f8824851b 0x130c40c828d0ab6 0x206c0a58817015e))) (q (q (w 0x1aca057c181016a 0x2d629c85910882 0x203a0a5c34d1d15 0x26720c0c0af028e) (w 0x156c412828d8dbe 0xe062a980af101e 0x28c04e83f103ed 0x1e6c1c08819026e)) (q (w 0x164c2cb85530922 0x203c1a580cd0a7a 0x7de1fa8181015e 0x141c02d85b30371) (w 0x4dc0e382db1626 0x2bc40780cd0696 0xa0c5f2838480b7 0x164441284910f36)))))) (q (q (q (q (q (w 0xd2c02d85530b0a 0xfd40c080af101e 0x118425e80fa80b7 0x207c2c888bf1196) (w 0x20742f282c31022 0x16c40c81f7019a 0x20641c08a631046 0x1da02dc53d00b6)) (q (w 0x111a03bc283095e 0x2bc40786df02b6 0x1adc351833c81f7 0x2044431869d016a) (w 0x4aa0e3c5910586 0x20940ad87f10336 0xb0c29e8381038e 0x16c0c080af101e))) (q (q (w 0x3ee2c280fa80b7 0xcf408b84b904a9 0x2094431869d0d6e 0x164c2c887e301f6) (w 0x14d40c082c31022 0x16c40c80bb102e 0x3ec2a98e8a81f7 0x203c1a5805b1032)) (q (w 0x27c4523405b815e 0xe340ef82da81f7 0x1b9c0a7834b11b6 0x2bc40780cd0257) (w 0x2fda02dc05b1036 0x179c55785cf0cca 0xf141f1881d032a 0x256459286c7093e)))) (q (q (q (w 0x208c02d880d1022 0x2072057c69d14c6 0x1b041e283e3172e 0x208c02d880d093e) (w 0x218c24940cd94c6 0x2d44e78591027e 0xcec3908761019a 0x207c40a8b7b015e)) (q (w 0x1a7435b86b30432 0x16c40688170a6a 0x2e2c08b8254815f 0x86405a89cf140e) (w 0x2b8c34e86b70d66 0x47426e40cd8a6a 0x6065c083a502b7 0x155c50381c78a6a))) (q (q (w 0x207c0578ae3019a 0x86440684ef1022 0x209434e86b70d66 0x206c29a805b0336) (w 0x398a057c7f1102e 0x1a743058bf717d6 0x12dc2ad85e70bd6 0x209405788190a96)) (q (w 0x1fc440d881f0336 0x2be5318823102e 0x17ac29a81411739 0x1fc441188170a96) (w 0x33ac40a40cd94c6 0x208c2f385eb103a 0x1bd20cdc7f114c6 0xeac0288741092a))))) (q (q (q (q (w 0x30bc5c08ca10dd6 0x14d45c8881f0186 0x77e06a880f102e 0x198c5fb850d05d1) (w 0xb4419984690b8a 0x77c6d182d31192 0x207c26b84d51492 0x14d45318823101e)) (q (w 0x16c4068195102e 0x199460a85ce83bf 0x6540ef81f7896a 0x161440a8be3103a) (w 0x66c02d87f1101a 0x77e40780cd104a 0x95629a83f70c35 0x30dc359850d0801))) (q (q (w 0x9542e786670cbe 0x207c0ca81f709aa 0x203440b85351722 0x27145b8425580b6) (w 0x92c36a866d0d36 0xe8c2f685af1d3e 0x16c40b84d51b86 0xba6412881d0c66)) (q (w 0xb3419ec3330de9 0xea45288df70efa 0x33644d48c328703 0xe0431985ed0b5e) (w 0x12ec359850d0c3a 0x207417486690cc2 0x16140cd81df04aa 0x334408881f104a)))) (q (q (q (w 0x203440b85351722 0x332c407805b0fe2 0x2bc40788170a6a 0xa3c17540af9036) (w 0x1e5a066c6a50672 0x39bc025806b1bda 0x12e1e382e70ab2 0x20745998629172d)) (q (w 0x2ad41a989750da6 0x208c02d880d0aa6 0x66e36f881914c6 0x77e1e28cd91665) (w 0x207412acab512e9 0x77c27a866516ca 0x1fc440683f50336 0x2ec40c882500b6))) (q (q (w 0x205409787e88337 0x2bc412819b09a2 0x187434d8138825f 0x11cc74f8c3306c2) (w 0x25d42f685af19b2 0x20740608b968273 0x16c4068a631046 0x30431981388183)) (q (w 0x77c02d87f1102a 0x370a060c5531032 0x30446484f91212 0x206434481df1b42) (w 0x206c41180af0176 0x16c53187f1101a 0x306097880f104a 0x203c06083f506b5))))))) (q (q (q (q (q (q (w 0xfc40e40c1825e 0x1a743058a53096a 0x1be2097c0bb1032 0x10940ca8b3f02da) (w 0x20440978d0d1332 0x23046f68d5d0e02 0xed434e855b016a 0x203405d88190d46)) (q (w 0x4be3f8881f00b6 0x23a44cc84890095 0x1a8c05a812f102a 0x20642ad87011aba) (w 0x207c06080bb0d3a 0x1fc440d880d1022 0x12e05784d100b6 0x92c353857f177d))) (q (q (w 0x370c43481b50e7a 0x16bc2f1805b104a 0x62400986891896 0x179c40e80f51c6e) (w 0x12c3f885eb102a 0x3060578a631046 0xfc2ad84b50a41 0xed42d788190182)) (q (w 0x17ac094881d102a 0x2bc02585e30bce 0x298c411881b0fe2 0x38f44078379007f) (w 0x2ec40c805b101a 0x12e01f86091036 0x182458f83b517fd 0x203c01f804b0116)))) (q (q (q (w 0x206c05d88191a8e 0x189a025c05b101a 0x119419d8929022e 0x2e8456088c10b22) (w 0x204440f8593016a 0x373429a89d50432 0x2be02d880d0d3a 0x34345c0844502b5)) (q (w 0x275410c8811103e 0x203434e8dcd0a6a 0x2bc2ae855700b6 0x165c09d8854815f) (w 0x203c13f8657090e 0x1e6a060c03f1036 0x195432682570a2a 0x182406083650dd2))) (q (q (w 0x2c9431489d50c3a 0x12c40b8535015e 0x206c53186bd007e 0x204440f8a068097) (w 0x1adc4ea821915c6 0x12c40a81c70d3a 0x2ec34e86b7102e 0x30640d89591036)) (q (w 0x205c06080af1035 0x2ec40b85370176 0x3b3464540af9036 0x3d629e86528183) (w 0x122440d80af1032 0x2d46ae80c11332 0x207c46086a30676 0x1a742ad88151022))))) (q (q (q (q (w 0x2bc40c805b101a 0x2712060c81b0096 0x18a44cc86570a52 0x35ac34e833b1aba) (w 0x207c243848d0912 0x351c407827f1022 0x2bc40c85e50bc6 0x205440d805b101a)) (q (w 0x208c0608e7d007e 0x206407a804b14c6 0x2592025c81b015e 0x341441240af8dbe) (w 0x8a4060c03f0096 0x10da07ac81b0ab2 0x20440a08da10aaa 0x30440780f51036))) (q (q (w 0x45e0a0843681eb 0x203a057c353015d 0x209401f89f71a0a 0x11fc39e41298096) (w 0x3d440c8cab0a0a 0x116a097c1290aa6 0x37bc0934139845a 0x2fb4407831706b2)) (q (w 0x20943dd812f012e 0x14dc09485530096 0x3d440c80bb102e 0x2fc0478a6b1036) (w 0x51401f80850502 0x2064241803e8097 0xfe094855301ea 0x206c0258af30f35)))) (q (q (q (w 0x205c29b89f5007e 0x206c07a88190176 0xfc060851a807f 0x12e219803f9036) (w 0x56440c85711691 0x298c411804b102e 0xfc0a4803f0dba 0x3060a4803e8097)) (q (w 0x209402d8d1f1019 0x40a07ac3170096 0x3a6c39e80950b3a 0x4a6051809d007e) (w 0x29ac0948a8b102d 0x1e6c2588839010a 0x1a7418b80f5027a 0x3040258825007e))) (q (q (w 0x383c40e40c1901e 0x1eec4ab800f078a 0x17ac01f805b101a 0x56440c804b104a) (w 0xfc5318823102e 0xf8c4d2881c81eb 0x208c2b98505078a 0xfc02d880d14c6)) (q (w 0x56440c80f5102a 0x12c412803f102e 0x3d63f88a631046 0xcd401f84ab0705) (w 0x29ba094c05b101a 0x4a440a85eb074e 0x206434e89111042 0x3043f880f50176)))))) (q (q (q (q (q (w 0x20340258825066a 0x298c411805b101e 0x179c5fa8e0e8097 0x2ee2b9881880b7) (w 0x1b9c5a484e711a5 0x162c0258365128a 0x56405d40c1807e 0x1b9c5a480c1102e)) (q (w 0xd944a28a631046 0xfe01f858b0096 0x1e22025c47f00b9 0x329c63f810501ce) (w 0x164c09d813f0f52 0xe3202ec8970a6e 0x2ee37283891d42 0x3060aa87d715f9))) (q (q (w 0x2b1207ac18d0a11 0x2c01f41298aea 0x18cc2d78aca8017 0xe3476182d6825f) (w 0x151c2b588ea82b7 0x66e50f803e82db 0x280a0e3c76d007d 0x15d45f041df8886)) (q (w 0x126c5f042298ad6 0x22dc2d185a70a8e 0xcd40ca893c845b 0x16bc2f682f285cf) (w 0xbae4cb8b6885d3 0x281a1adc6710e45 0xd8646086c508da 0xfa1bcc58116bd)))) (q (q (q (w 0x15243a640418082 0xe0e437803e8703 0x398a1d4c2951449 0x13721dbc55b0c16) (w 0xc245bc43f794a2 0x103e2228c308803 0x38c26a8d570d76 0x14d46e68a4f0cc2)) (q (w 0xc461844338512 0x10f648f8a1d09ba 0x2462221c57b1955 0x116e07884478a92) (w 0x11963468cb71511 0x28ea23fcb81183d 0xd0c16082db0406 0x120e6bd82d68407))) (q (q (w 0x12162fa83e31839 0xd34550867905ad 0x127e18e81b68917 0x12ce37384ab1d51) (w 0x222225dc279184d 0xfcc16344df946e 0x109c009808319c6 0x2f72163c4b30766)) (q (w 0x31446e743b38a92 0x16a21f9c14f0b4e 0xfca270c5a70a26 0x22521f9c4ab0dce) (w 0xfca27ec8a102b2 0x107c3eb42c7858e 0x153c48e43f38fa6 0x1426373814f1392))))) (q (q (q (q (w 0x14565f0815919f5 0x26dc21c815502b5 0x146e373834d16c2 0xe6c1ce892b0255) (w 0x4ae21c801f0046 0xb6a28ecaf5007d 0x363c34a452180ae 0x152e13f86091822)) (q (w 0xcb435b82ff0711 0x14942a9869d1182 0x5f40a3891d0b4e 0x152c26884ab0dce) (w 0x146c25586e70256 0xb1c28489d10a12 0x8c1cd840c8257 0x3a9443a8bcd003e))) (q (q (w 0x10e20bec4ab12ce 0x17f40be440d89c2 0x2eea095c2c70256 0x122c320417d82c2) (w 0x309c31285f50cb2 0x1b9c10181fb04f2 0x2eea101c4270956 0x1b9c2fe84bb0312)) (q (w 0x5f60be82028873 0x80e44c81591119 0x1902245cb85007d 0x250c60884bb0072) (w 0x1b9c13f8609033e 0x2bd421c4039884e 0x1b9c1f98039029e 0xb1c095817d0766)))) (q (q (q (w 0x1b9c0a788b68073 0x1b9c3e7815a8257 0xe601c814f0696 0x28dc0becb55007d) (w 0x38c413c8384833f 0x1f7401f42c78696 0xfce10b82b08767 0x187a21cc31b036e)) (q (w 0x124e2208493122e 0xc2c35180b50a59 0x14f434e8977063e 0x138666481b88977) (w 0x9de460827712ed 0x222a270c4e10591 0x28dc41745098002 0x133626680228a37))) (q (q (w 0x276a296c42d1445 0x28dc445454b8316 0x159651b88448a9b 0x31121dfc3bf0031) (w 0x29042d0457f8cc6 0x12ac4d5458f8ae6 0x16ce54888a08b3b 0x1aea21bc393086d)) (q (w 0x11c22e2c31d0a7a 0xcbc18144718d0a 0xc442968a4e8607 0x13c5e0452d8a6a) (w 0xb3e14482cf059a 0x702068c63d01a1 0x174618881c18512 0x2a6a232c465007d))))))))) (q (q (q (q (q (q (q (q (w 0x175616180910636 0x38c2ea45ef8552 0x51456f45d581b6 0x189e32580be8c37) (w 0x49a2e8c3350ba1 0x2b9c584410d821a 0x18f617f8d3a824f 0x128424b8d3d1cf1)) (q (w 0xf9c5738412892f 0x192e00c8e508943 0x211a326c3170fe9 0x87c04d4653862e) (w 0x192a04dc0bd0172 0x53c3ad40b9803e 0xa7e14f84cc843f 0x133614485ef05a1))) (q (q (w 0xe18d80030d69 0x2be44bb811f0555 0x2ab22f7c3170512 0x202a218c431084e) (w 0xcf2325c8010d26 0x2c7401f433d865e 0x238232ac4b7169a 0x15f429146598ad2)) (q (w 0x394c47045238992 0xd94740895109ce 0x1a566e9803e8d27 0x202a351c9f914e1) (w 0x366a352ca710b0a 0x285433080d71ab2 0xa2418e8d570d6e 0x1b42360c53d0d73)))) (q (q (q (w 0x1a9c5e446c58dbe 0x162c06a86c50cee 0x201c01f46e986a6 0x1edc3748cbf0dfb) (w 0x1ba433686c48dd3 0x1ae400546c586a6 0x1b142a985930276 0x1fdc29e86a50ffe)) (q (w 0x1bf2362c80b0f6e 0x1b143fe87b7146e 0x12dc28c46c59016 0x52e2c2814a8a33) (w 0x19e429346e98fe6 0x37467e84f68dff 0xa1c35b82ab0cc2 0x2cac01f8527063a))) (q (q (w 0x14f43f9828d0aa6 0x38ca146c6e90ffe 0x1b1414645878b0e 0x15d4435428d9016) (w 0x168a2d3c5a70b52 0x126c43588e10ad6 0x1a4a2d3c8b70b4e 0x202c14688010dc2)) (q (w 0x129465588e08d8b 0x15c40aa82fd1592 0x1b143fe81590ffe 0x20043708de11012) (w 0x1ff2146c80b051a 0x1b9c3ff841f0d26 0xbf62598de11012 0x1dca20fc3df16ed))))) (q (q (q (q (w 0xfc62d8ce919ba 0x20041468a4d028e 0x43ff42fd85fa 0x2f444ea46c58ffa) (w 0x1a7429a84f11b9a 0x18ba374c55d0aae 0x12242c6872f0f0a 0x18be5da8e1e8b1b)) (q (w 0x4f45d8893f1b15 0x24fc56c470b8892 0x11243858ba3027a 0xc44622811912ee) (w 0x202c54e869d007e 0x1b7447087990fea 0x168c25284b10dce 0x21ac40287f70b42))) (q (q (w 0xfa386c8010292 0x12d456c88e30006 0x1cf634e8daf0cd2 0x1cbc4cc871b1cc9) (w 0x20143fb85310e9b 0xc5c0db47618876 0x22fc4f4473d8e7a 0x1d8425e89770a1a)) (q (w 0x20143fb873d0e9a 0xcdc19a843b0d3a 0x230427387f50662 0x4c2198c1491582) (w 0xcc43fd845b014a 0x230427387f51d12 0x15e42b6880b11c2 0x524435870d0aa6)))) (q (q (q (w 0x3c441440a59002 0xcc62f183af09ca 0x2e7a19bc3b51051 0x193456e445b8bea) (w 0x1c3658b8c2c8a1b 0x2cba39ec56f124d 0x2d3401f474d8b0a 0xb745dd8d608ec3)) (q (w 0xac41558169050e 0x1fcc64a8371065a 0xc442138ad5142a 0x348406a8de10fea) (w 0x1fd40a086850986 0x5043fa476b9bc2 0xa143fe476d9bc2 0x37843fa83110ed6))) (q (q (w 0xfa142cd291016 0x293a142c28518e6 0x1b5c744476b8a4a 0xc5c53d8ce105ae) (w 0x37843fa800d1d76 0x36490803f0d0a 0x293a2cac5590b29 0x1fd43b8c3110a7a)) (q (w 0x8143f947879bc2 0x164c6d986f111fe 0x2b5440188050fee 0x35c06e8a451016) (w 0x3aec69084b50a7a 0x1e1c342843b01aa 0x1fd400681410ffe 0x202a006c2851bc2)))))) (q (q (q (q (q (w 0x1ff429a8a450c0e 0x1db414287ff001a 0x26e436b880a8c0f 0x181c3fd83cd169a) (w 0x1ff456a8803007e 0x28dc14287ff001a 0x293a006c00d0ffa 0x1dc449142858622)) (q (w 0x3546f087f51a4a 0x344c2be88e08c0f 0x1dc63fe84c30a02 0x1e1e079841f11c1) (w 0x34da3cbcde10a19 0x202c22188e10b02 0x3b407387730f2e 0x1dc429a8285007e))) (q (q (w 0x37843fa86070ffe 0x31c2303c0d5001a 0x17243cc4771828a 0x160c69b87730ee2) (w 0x2b5407988e10faa 0x181c29a8de10fea 0x1e1c3fe87fb001a 0x160c4704771801a)) (q (w 0x1d740068a710a26 0xfa289c6070ee2 0x30bc5fe42998532 0x2b346fc475d8aa6) (w 0x1dc61b88375046a 0xa303c6070eb9 0x3004366475d8cd2 0x164c52f86390dae)))) (q (q (q (w 0x1b423c3cde10fea 0x1fd435386d7158e 0x291440547979bc2 0x1ffc3c388e10f2e) (w 0x181c29e876d0c9a 0x366f0800d0a26 0xe02288c6890a21 0xd7c507438181de)) (q (w 0x31141078b888c0f 0xc36186893f06ea 0xbd230ac5250c29 0x5dc01f42f58be6) (w 0xae615c803e82ef 0xfa15ec2bd007d 0xaec01f42c18582 0xc86190803e8577))) (q (q (w 0xfa191c323007d 0xafc01f40f181e2 0xade15b803e857f 0xfa345c68b007d) (w 0x3b401f40e781ce 0x1a1e343803e81db 0xfa346c68d007d 0xa5401f42b5856a)) (q (w 0xca61508328852b 0xfa159c2b3007d 0x5fc01f4297852e 0x60e0c1803e82ff) (w 0x6220c3c187007d 0xa8419241898542 0x1db6471803e864b 0xfa3c3ca0b007d))))) (q (q (q (q (w 0x29e401f47238e46 0xce019803e8f2f 0xfa3cdcb2b007d 0x2bbc01f47a395d2) (w 0x1f56513803e8f77 0xfa3eeca7b007d 0x29f401f435d86ba 0x1fc6575803e8fd3)) (q (w 0xfa403caed007d 0x33e401f47d98fb2 0x203e663803e901b 0xfa408cd27007d) (w 0x1e8401f47c58f8a 0x2ae055803e8f43 0xfa40acc07007d 0x1f9c01f481799ba))) (q (q (w 0x1c7638e803e8fcf 0xfa3a9c753007d 0x78401f481996ea 0x206e644803e83c3) (w 0xfa40ec98b007d 0x2bf401f41e583ca 0x1a5e34b803e903f 0xfa411cd63007d)) (q (w 0x1fb401f48259da6 0x20a6496803e8fdb 0xfa075c0eb007d 0xbcc01f40cf819e) (w 0x133e15084ce85e7 0x4c241cca9d007d 0x1ab401f41318542 0x1ebe3d7803e8d5b)))) (q (q (q (w 0xfa420cb35007d 0x2c0401f45518aa2 0xea61d4803e90ab 0xfa060c0c1007d) (w 0x2ec01f405d80ba 0x216e76c803e8177 0xfa1adc35b007d 0xba401f486597e2)) (q (w 0xa86150833685d3 0x2fa01fc2f5007d 0x17f420a42f58952 0x4bc44c43378956) (w 0x14ce2d7853290df 0x20c40608289099d 0x9a60e382688183 0x22761c689bd0201))) (q (q (w 0x23260718b430561 0x53c0608a3703c1 0xb5a060c7d71112 0xcb41c68c0f05de) (w 0x2b5c11685531182 0x228406087d702aa 0x1b9c24d8be116c2 0x232e4bb88a085df)) (q (w 0x8b42d482290a4a 0xbbc37380c102aa 0x4ae060812b063a 0x1f5c095815503c1) (w 0x78619c85be8257 0x188432e844b0b71 0xbbe5268896845b 0x15d41a686e11a9d))))))) (q (q (q (q (q (q (w 0x4ae09588968897 0x16a616180910d81 0x197626186891951 0x1412360c8070b75) (w 0x385c37b48d38b0a 0x3bc52c48e39bee 0x24260ab82c891d7 0x239a48bc31d149d)) (q (w 0x25dc59288c10a62 0x239c2a2897691cf 0x343459248e7862e 0x24860a8800a9233) (w 0x1b36353857b0d99 0x140216eccf105b9 0x77c21e435b86b6 0x248e34e853509ba))) (q (q (w 0x10f650e8b510879 0x2f1a493c13f133d 0x17f42da492b82d6 0x187a496c3b10c42) (w 0x1adc62289358892 0x3c467649398622 0x227a4a1c847127b 0x260444f494587ae)) (q (w 0x262e29a8c2892cb 0x26244cbc33d190d 0x25ca167c0e3059e 0x26660a287a904ca) (w 0x211c32989650ffe 0x14f444b4965828e 0x34a444f499f928a 0x26a60b482bc934b)))) (q (q (q (w 0xd9432989a51195 0x1f5c4fd48cb933e 0x232c423889f12ca 0x2ec3eb88dc933f) (w 0xc8c3eb889f12ca 0x2ee4658847133e 0x228405d894505dd 0x211c444868518d2)) (q (w 0x245a177c89f1196 0x2ec17780e10a6e 0x21ba05dc945112e 0x268a177c7ff0bce) (w 0x2b6a342c23d0482 0x21be35b8d570d42 0xcfa057c0af1141 0x2272465c1f90e72))) (q (q (w 0x226450a819501aa 0x9bc58a82ff05de 0x1f5c36f838d0712 0x2ec3ff83530586) (w 0x1f5c00580af1142 0x17ac53640af9142 0x25b4598887b0f52 0x5a40c3867f0f12)) (q (w 0x1a2c15b82bb1052 0x9be05d894301e2 0x250c07889990209 0x225a137c26f05fe) (w 0x4043d481490342 0x3b7473a887b1a36 0x1ffc0bf8815100e 0x26d2137c0f104de))))) (q (q (q (q (w 0x225c499809d12aa 0x4f40a0832d0f52 0xd941ba836f0276 0x5fc18b885b141a) (w 0x2832177c8151dba 0x20a60bf88151dba 0xbbc41489730201 0xbbe40a8edd062e)) (q (w 0x2f4080809d10b5 0x12be0a284af010e 0x3b6c0ea82991351 0x216a414c10100c6) (w 0x654414889d98fe 0x21ec4ba85eb1132 0x22840a28587095e 0x99419683350f52))) (q (q (w 0x1a2c1ba837104ae 0xbbc3ff83170176 0x351402988a0895f 0x6540ec889906d6) (w 0xaf441481690316 0x3b6c43d82990bd6 0x226c0808063010e 0xbbc3ff868b10ba)) (q (w 0x227405d813b062e 0x4f43d4436b895e 0x16621b5c4af06d6 0x326441444af84ca) (w 0x1f5c039885b0faa 0x12bc3d482950d16 0x20c402088990bce 0xc5c17787ff06d6)))) (q (q (q (w 0x1ea40a281090176 0xc5c17787ff095e 0x216c039810885df 0xbbc4238151020a) (w 0x27545e886b682a3 0x155c2cb848f0d3a 0x17429b813f0aba 0x222444b885d1136)) (q (w 0x5443d4826f0182 0x1761778847015e 0x1f5c14a80eb05ad 0x1720a8c2ef108e) (w 0x211c0a88831028e 0xa4407e405d85de 0x2e1c4bf82d300a2 0x2e0c38481950bce))) (q (q (w 0x384a028c3350e4a 0x2ba0a8c1f3126a 0x20c2137c1470d7a 0x51c1a9826f02b6) (w 0x56e42386df0fae 0x10da137c14f103d 0x200432685930ab2 0x198c35a42ef8ffe)) (q (w 0x7a42cd882a86d7 0x125c59d443793ce 0x279c26281e9086e 0x123c2fe82a0891f) (w 0x113c23980b88543 0x1a2430289010826 0x166c262867b076a 0xa8421b89e703d2)))))) (q (q (q (q (q (w 0x113424c80b88543 0x131421b82a1101e 0x35448b42a193ce 0x1e8c3e8852512da) (w 0x22aa150c3b50542 0x293445e43b592ee 0x131c26280b8886f 0x283c3218a328173)) (q (w 0x1a9c4968d9c889b 0x60c2dc444f8cea 0x1b7c615448f8c46 0x13161a386ce895f) (w 0x1fd40a087f705dd 0x162c29e82ef9002 0x18162ad84ba8b37 0xdc2384c2a110ed))) (q (q (w 0x1b9c349462f8c5e 0x20023d1c7f50d27 0x1fd414687a30976 0x16bc74244bb8fee) (w 0x33dc05285e310ee 0x18a419685250292 0x13bc56088c112ee 0x5242d347a39002)) (q (w 0x20043d1880b0dba 0x12ee25d83171b42 0x15cc3868d8511b5 0x1cc04f809a8e1b) (w 0x1edc42f815301de 0x54c082849d084e 0x27e36e89b68137 0x25dc2a285311bd5)))) (q (q (q (w 0x98c196809f1016 0x193409e87ef06e2 0x117c3fb88050fea 0x1b9c55f84ba893b) (w 0xbf438687ff0936 0x26c3cc849d02aa 0x12d415588248137 0x14c4398860b0cd2)) (q (w 0x127634e86b70c5e 0x1272052c3310149 0x10ec22383af01aa 0x1fdc402858911c2) (w 0x1ffc326809b10d6 0x12ac34987f50e1a 0x3a6c05288e08663 0x26c435858b0276))) (q (q (w 0xcc4255870d0ffe 0x12c43858798814b 0x5242d081b70232 0x29425d85530d6e) (w 0x1fdc402869d0c9a 0x26c435870d0ffe 0x1fe2052c6930fea 0x209406a864d061a)) (q (w 0xe8c015806709ca 0xf341ff8405092a 0x1e642eb88030e12 0x129425888e10172) (w 0x21ac3fb8805090e 0x4ec34987f50136 0x29440586dd0b4e 0x167a033c70d0ffe))))) (q (q (q (q (w 0x21ac3fd80670af2 0x29440586dd0136 0x21ac052880b1336 0x13437c40678136) (w 0x2961b2859a8137 0xa342ad82fd0975 0x2943fa80671002 0x296033880109de)) (q (w 0x202c05288f30ffd 0xcc63448d208173 0x1bd460185c712b1 0x2b8c3be8781140e) (w 0x2e21d7c6b10c3e 0x2e60338801149a 0x14f432689770d49 0x2943ff80671002))) (q (q (w 0x19e05c80f119da 0x3682052c219075d 0x1a7c2cb811708c6 0xebe29e80b98d6e) (w 0x111e03383d71011 0x2004033800d1011 0x2d4c45d4067888e 0xc061808318888f)) (q (w 0x16846d284971ac1 0x15cc16e890519ee 0x3a2443a814912ae 0x5643ff88c1065a) (w 0x1af403387fd0f6e 0x385436342dd9012 0xb744008dcd0a6a 0x87403387fd0d3a)))) (q (q (q (w 0x144c40042dd8b82 0x129432c449587ae 0x5546d385a31592 0x21dc36284978dce) (w 0x202403382fd0b82 0x127616e87f51bc2 0x275405a82e10149 0x1a744608dcd0a6a)) (q (w 0x127405ac801014b 0xb743fa82fd0ff6 0x19c3fe87f7100a 0xa346d087f485bb) (w 0x15c4436449d85ba 0x110c3e688e08977 0x202c25dc6dd0976 0x139624e880105ba))) (q (q (w 0x144e0338a370ff9 0x1ff40ac86551011 0x22fc3fd45a780ce 0x56440486d91226) (w 0x200427287ff096e 0x1ff416e880b093a 0x15cc3ff42dd80ce 0x127603387fd02b2)) (q (w 0x175c36e886711c1 0x1ffc51685ed0c66 0x202403387fd02b2 0x163c05344e595aa) (w 0x81c0a48c25026e 0x12741968e8917be 0x17b42d787b71182 0x125c3fa8a2d0d7a)))))))) (q (q (q (q (q (q (w 0x19c3fe81590ffe 0xb744018ad51012 0x1fec3fb8805016a 0x2002053c0670ffa) (w 0x139405ac7f51b42 0x200c053880b051a 0x28dc02040a785ba 0x200224ec0670ffa)) (q (w 0x20243ff81590b36 0x163e03387fd15aa 0x2d605382fd0169 0x49a2cdce831839) (w 0x166c3b984a108ee 0x7d42f885af153e 0x63c05a412787c6 0x200c05382fd0b1e))) (q (q (w 0xf8c53340a785ba 0x118c58340b5824e 0x202c7448b24824f 0x7d63148633031f) (w 0x7d416ec52d0081 0x1ff20fac0670ffa 0xb763fa806705ba 0x27543598bc51015)) (q (w 0x128630e86ac88ef 0x3a7c125852d08ee 0x1fd40fa85db05ba 0x14d42d780a70aa6) (w 0x4da0fac0670ffa 0x24c44948b810276 0x2acc1a7824d0fe6 0x8643fb88050462)))) (q (q (q (w 0x14d44ea869d1b9a 0x62c03387fd051a 0x12742d785db1d3e 0x2c940c08d0c849b) (w 0x12743f9824d0c52 0x15744ea8dcd0432 0x7d4146869d0aae 0x154c3fb88050a6a)) (q (w 0x1ff405a87fb014e 0x18cc40540b580ce 0x202c2a189d48303 0x19c3fe861d09ca) (w 0x2eda0fac0b51002 0x7d42da85b71b4a 0x16bc6ea80a70aa6 0x7d451b868a83eb))) (q (q (w 0x16920fac0670ffa 0x18dc373819b1a96 0x63c19687f51d02 0x154c3db86bd164a) (w 0x18a405a8801014e 0x604289804103ea 0x61c2a840b583ea 0x2d62f680b48303)) (q (w 0x19c3fe84970a19 0x281c08e83f8831f 0x27541e88219168e 0x157429a8dcd0dd2) (w 0x7d634e85e50aae 0x20240fa818f1001 0x1ff43fb8805092a 0x2d440180a700ce))))) (q (q (q (q (w 0x19c2a187fc831f 0x35468b879883eb 0x158c5c084dd0286 0x106420e84450ed2) (w 0x13bc4028ad90e42 0x1ff417e87f51722 0xbf43fa8e7f00ce 0x7d435b89d50432)) (q (w 0x63c3fd80a70d3a 0x37620c7c0b51006 0x2f320facb7d0466 0xd4209841712f2) (w 0x132433d86710b76 0x9363db85fd0772 0x132c126890b073d 0x23c405385530f6e))) (q (q (w 0xe4a126c18f1016 0x1fdc4028a750c9a 0x107408b42dd851a 0x13bc05387f705ba) (w 0x45e0c7828d0fea 0x172c2028a731671 0x20242f285970276 0x119c244800d0a6a)) (q (w 0x19c3fe811708da 0x1fec05a8803014e 0x12ec40040b5849a 0x2d60c7880b016a) (w 0x156c29a828d05dd 0x1ffc05381591002 0x29e03387fd016a 0x20043ff86d90b4d)))) (q (q (q (w 0x2d40538809001a 0x34286880a801b 0x1ff405388091bc2 0x57c3fe400d80ce) (w 0x29e006852500ce 0x2b644018877174d 0xd8430e880516e2 0x199425c83a3074a)) (q (w 0xc7c1858a9709ba 0x1fd4146869d0d6e 0x1fdc4028a1d014e 0x28dc345800d0a4a) (w 0x1ff41eb88090ff6 0x345432640a780ce 0xe7a05ac0a701aa 0x36a430e85bd030e))) (q (q (w 0x52435d83a30cf6 0x15c45bf8a2311e2 0x35405a89771016 0x1edc51b868b014e) (w 0x5643ff800d0a4a 0x19c3fe83d71012 0x268c02784ec814f 0xa246ab82ce809f)) (q (w 0x143a05ac311050a 0x220c61481730e32 0xc446e68661177a 0x355a08bc28501c6) (w 0x373408b815f8cc6 0x10ac00641178622 0x10aa053c067014e 0x61e2c5800d00ce)))))) (q (q (q (q (q (w 0x192a0c7c9c1057d 0x378434186010a1a 0x19c3fe81591012 0x19e0c38801014e) (w 0x3522006c5b10019 0x2004006880b0292 0x29c03387ff030e 0x1b7440540678c9a)) (q (w 0x2004326800d00ce 0x3605382fd030e 0x19e26d86690835 0xb0c04888e30e51) (w 0xb2c25f8afe814f 0x61e161809113c6 0x29e199832f014d 0x1d2a126c2870571))) (q (q (w 0x2743e2428d879a 0xcec58889a28597 0x1d643968474859f 0x18ac2b0846a85bb) (w 0x206400642ef90c6 0x2e44269831885fb 0xbfc3f8430b860a 0xd3e2f68b628677)) (q (w 0x101c1ff80270135 0xd8629a8a1c8137 0x37408d80cd0009 0x8441678a151312) (w 0xc74144869d12ee 0xee619a8634800b 0x17721fcc535105d 0x20c2209c5db18aa)))) (q (q (q (w 0x105e419882f02b2 0x19a20ec17f0019 0x514719406781c2 0xfee2ae83fa88d7) (w 0x41c0aa87951b09 0x1eec22880f1020a 0x1b6c3b044758156 0x7be0f7800c88ef)) (q (w 0x246a24ac0ed19d9 0x168c046852517ca 0x55446085530f72 0xe2419681090dce) (w 0x1ddc1fa86e71c0a 0x253a24bc155102e 0x15c4005835311ea 0x1dd224ec155102e))) (q (q (w 0x12743bd84970966 0x3224bc155102e 0xaea24ec5eb101a 0x39c14c84b38d16) (w 0x24f424a84970f26 0x2c45544bb80ba 0x132617f854312ee 0x125c44587db0976)) (q (w 0x51c49e805d092a 0x12ee3728760892f 0x32269c5e5170d 0x17ac45184db807e) (w 0x3ac41944e58bca 0x19bc33e82ba81d7 0x25dc5d788aa89db 0xbfc19183210a86))))) (q (q (q (w 0x14360b482b88643 0x305c0ec86710cfe 0x143e0318079001a 0x1fc41f686510bb9) (w 0x75c1368e4e8a27 0x144c15c818b052e 0x3412b887d003a 0x62c03683ee8a27)) (q (w 0x144c0b481d303b2 0x95c1f6887d001a 0x95c287868b007e 0x21f42728389070a) (w 0xfe25d8ce91152 0xfc0cd81b10641 0xfe445801d07da 0x9b414b868b0571))) (q (q (w 0x74c03681690f56 0x179412b81951c52 0x66c134800c8337 0xfc45184c9070a) (w 0x21f400e82c11066 0x222c25d88a919d2 0x1b2c46088aa807f 0x19fc02f85070aa6)) (w 0x82c0bb881d03ca 0x9a41c7868b038e 0x17e196801d00f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,67073766473773),(2,38387305874357557878235154),(3,67),(4,10847144930335655264275),(5,1148524018724503604),(6,1376296),(7,127008694263970),(8,1805979735667294212),(12,119860593524869),(13,15101190279),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(25,103363288014900),(28,1013416031312355400),(30,116561655931021),(31,4543792129515056627042088248934452),(32,15503646772),(33,139649050722388),(37,126457260597391),(39,34088551882759),(40,1416262035217472893586792406134290453312667689),(41,38387305941911552959955004),(42,14905446628856175190060),(45,549710361891531115279700910121),(46,14362001460),(47,304928727678525586302981095181969466851380),(51,414377899526201397),(55,140200686051494),(56,2656412220204165152772),(59,905329638712156295),(72,1491011),(77,1012666387158558897180176982034),(79,140202833731774),(82,38387305919408949328158786),(83,144297005019199964729108640402231269670916),(84,468412297619251205),(85,120960709206068),(86,1148544913740734662),(87,7896075746245157240887),(90,262471096795574577133821272104),(91,6493974569610130817159),(92,3579082717753617383456),(93,14362280022),(96,1013427578131193942),(98,1148541061422694496),(101,8523620417),(102,571990141984759834),(103,1017926228882333748),(104,9445881510652964102334),(115,10000425012),(117,67706967201908281382977588),(118,10000310324),(120,14295408692),(121,1794263),(122,3837170492802037260324),(125,77077802650511429902631074),(133,1044942876696084540),(134,698108523804098572),(139,29319845709410424907538472),(140,572024227247915055),(144,51130982113313),(146,51131653275669),(147,1010191112096354316499278118956),(148,1153061707440578720),(149,963876435411075158),(151,1148544910787723432),(152,9371981941067564523573),(156,15905955972),(165,140202162528439),(168,200117357862965),(171,1573027),(172,123703179010133),(173,140202094542912),(174,9445881511201511907504),(175,67626139557933),(178,1335399),(179,73753182877625248006832269),(182,1148541614736187585),(185,1315075283132653572),(186,1315079681447600132),(190,12953509940),(191,11342749748),(192,12617556020),(193,11611185204),(195,144296839149674033711134568686998706774020),(196,774711505958502453),(199,604171565252566992884712636468),(203,7010586963918794817544),(206,727940178971566247381821734952),(207,12953509973),(208,6510157841),(210,792729753027379335),(218,819750800968704134),(219,8523710524),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981732978822),(224,2398355985748178935849),(237,604184865207470191478015836168),(239,8187912261),(240,21103644531930654356122563617545666566),(244,14295834787),(247,1044931881580167208),(250,4685968447862754123823),(251,8191322699828443111462),(252,1806001728584532012),(254,14832099436),(256,14647097636781151133702),(257,8486515701484524347494),(258,463918595878346759),(259,8560329705974398378119),(260,14647106643980540108804),(261,102266259734690),(264,69822679785517),(270,249),(271,1153045214095057089),(272,1153052362061512877),(276,9408852910117939150934),(278,1153049061714428068),(285,30239925592079),(290,631425288912419899384035377314),(292,633902378396380561943999946914),(294,1098981674177691699),(295,869298093988085922),(298,1148544912935420097),(301,7248511027),(304,3959857188),(307,32038895664264827462058000),(311,123708011462708),(312,936860884424458385),(315,7121235933955757949020),(322,50581897388052),(326,5192928275054083547768540939870249),(329,468425493705203782),(330,12282388532),(331,12550823988),(332,12013690932),(335,9003029034749436321939),(336,1745097),(342,382843355278901268),(343,3394583748519789887508),(345,98417364869172),(346,134701248585780),(347,103365100077108),(348,1098981675118133300),(349,1098981675118002228),(350,1098976176620339252),(351,9002857882567748780084),(352,12752183348),(355,1040437629412630688),(356,968362990125498500),(357,671116068668473396),(359,572024226576769071),(366,144297005485757288962770558487691243569168),(369,10939777126),(370,262470492295739760873408970758),(371,4685968447310448222249),(372,15503564852),(373,391853303446970375),(375,572013783364001862),(377,127558516842548),(378,7563957791725995524232),(380,9372044992012438880411),(381,436884902009708561),(382,103366374359080),(384,35738087759892),(385,35738087776288),(387,32038969437732522441342982),(389,382843905840209973),(390,35737685041184),(393,35737148137504),(396,32989308690452),(401,106115557072948),(402,12886450229),(404,103916332482613),(405,9445746397715198877729),(408,117112082899092),(411,123708548628616),(413,124805576106036),(414,14352044306644888641580),(416,38085074311363111413989420),(417,869299743725289634),(418,15101141125),(419,1148524020670759074),(423,1148544913673683120),(426,105015642783906),(427,1148522920622260386),(428,140200551743650),(429,999917327058370612),(430,12282355764),(432,59380138156052),(433,57430728741723774992588808),(437,7248248883),(443,53332153114692),(444,9408956492909435781240),(445,463904850171043881),(448,123709353992325),(449,1148555906574876724),(456,80273342496835),(457,6376087612),(458,3837386691973973663785),(459,2150145892881106406623418683408388),(460,1008875592206434356),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,314470321507367581710836752428),(468,117110270623796),(469,1459208065542299652),(470,1459212463857246212),(471,436885452101222432),(473,117110270607412),(474,1144037457097621564),(475,2576128493783278118354723858382920),(476,4685932398172464144437),(479,119860593467525),(481,954875284611965060),(487,8275485593014081778220100504617026),(490,4058752127208505663561),(491,2040033),(492,1335416),(493,12027736546106405347334),(494,807167736395659413864101257225),(498,240188176235980160128348815392),(500,127008694264015),(501,16846143703),(504,1035941177416278150),(505,490925348289355796),(507,13429720628603176452116),(508,954863183070994486),(509,572010485164662801),(512,6174498869),(516,954878033323925636),(517,6174711861),(518,77379554427031422361690272),(519,490931946432856068),(521,631419546256495281921452195974),(523,7896161326732369723446),(525,46733606690866),(526,11073388584),(527,14430101705),(529,9150598488138068787264),(530,15053020595190753755202),(532,923326993851793540),(533,15034196180),(534,8559672094107072110613),(535,932334193106534532),(536,9445746397715468255439),(537,3579051195854425088053),(538,986377388634980484),(539,1144050652847808565),(540,69822545502228),(542,27808430121918414939586580),(543,572010484829167648),(545,17114554583),(547,14456693254145746799237360753293197318),(549,9408852901320436670624),(550,1148555359839543486),(551,77078282364959080289214560),(553,76775349870719781284741294),(556,66800826302577616448790664),(557,1148544913673625776),(560,468430991934496847),(562,7933059321779763331124),(565,122059683774609),(567,7933005284632488460420),(568,1121517267924459716),(570,968391030826131508),(571,140204444229684),(572,1153045214564843713),(574,1044962122311000230),(575,101553347930357050122698768),(576,134155922415812),(577,9445602264933595537570),(578,1040449725382860933),(581,9408839382824301903924),(583,127556503576628),(585,4021755042524284944400),(586,12953100340),(587,869268401804722228),(590,5460898341490751250484),(591,8523710517),(592,8781690627160116404276),(595,262472607473139170062973124652),(598,1013431976714641553),(599,1148555356886515887),(601,103366039601204),(605,16711688244),(608,14757823148216879308818),(610,77380661420844620732268706),(614,262459913014059858620387049476),(615,963886874261626930),(617,36573806401422976568713257),(621,8523350635138595061800),(623,117661971955765),(624,532374971835372787531068260484),(626,4543784698247858677697200758792244),(627,1013427027905618080),(630,124807187431476),(632,572014332448677958),(637,77078245336349749439611014),(638,9371959417022582866041),(639,1148555359436914881),(644,1008922871743643735),(645,8523472967),(646,1098981675117215781),(648,1040451374985887949),(650,68010121097625910757654649),(651,604186074354929992805298602025),(652,36875632104527553310081096),(653,116560446799925),(654,9445602261083559821364),(655,46733606707253),(656,104465886683271),(657,1126020867820282043),(659,140200686051506),(661,123314344747336098625716290),(662,1044888445568688181),(665,1099005316161634437),(669,53331481927712),(677,604184865207614341302788104200),(678,123159530176565),(690,116561117970485),(691,866596112242166784197556568142),(703,59377990410291),(707,1148531717184946321),(708,123709756711120),(710,172883715272960446481429991568464832700482),(714,436896997912944672),(716,35738154827793),(718,77379812758006898846072968),(724,436896996302168104),(726,5704925252),(728,14832099388),(729,1144031961552691253),(732,129757942939812),(735,21103644531929143198848045331077283846),(737,4685945929314257789010),(738,7248551989),(740,436899746289295377),(744,571992890495377449),(745,544994385696464934),(746,262468980252917933260457435157),(747,140203236532443),(759,69823350890549),(770,69825498636354),(771,140754602909879),(773,69824827506767),(777,8302030245798761529416),(778,140202833223773),(779,391858251249393671),(780,6107603004),(781,114358941220999),(783,200118431744044),(787,77682302390743850795761800),(792,1648386740299874350),(794,4685932398172464201781),(797,12952723541),(798,103910359081028),(800,1144045712428351662),(809,117660629778493),(814,990911779219087566),(834,61026586763311),(835,16712114228),(837,2007092),(838,16443416628),(840,75263897394257518854242500),(842,14295498804),(843,14295523380),(849,14430150853),(854,8781713155605627584564),(860,3394592759017713868840),(863,2576128489248662452534512252690452),(864,9003056050846957731892),(865,860288146155643045),(868,69823804758733514997424190),(870,1153061708313092311),(884,2576128494387741050678936466931778),(885,2804229396311381688324),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,9187523508076727451740),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,97926828689894800309157892),(894,140200685879348),(895,140204578447543),(896,69825498636335),(897,116561118134333),(904,3219749),(905,3252517),(906,140752589652113),(908,3350821),(910,864760401983094836),(911,88254721147695765486141477),(912,1769972931565568044),(913,134152700723252),(914,1783483730447679532),(915,14352044320389790793794),(916,1819512527466643500),(917,1842030525603495980),(919,14499618272979467206722),(920,14942340130748496445506),(921,3187007),(926,1121520017039089871),(927,140202699489376),(929,3219781),(930,3252549),(931,3318085),(933,633902377325937933076073472041),(934,1153061706769203362),(935,3252551),(936,3285319),(937,7416460405278927552564),(938,14647120165776485146642),(939,26643054691),(940,14610298737421724516418),(941,1153045214095057056),(942,67075779764269),(945,3318097),(946,1013428127484412066),(947,3318111),(949,121500061835284),(950,120960574963764),(951,80273342496875),(952,17614096554156082120668584334258864148),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1143994578694602878),(963,1098981675453677620),(964,963850593599782998),(965,8523096085),(967,819735405523927094),(968,1035908187637710950),(969,1008886589873487968),(971,16712007732),(973,17114259508),(976,100616321007668),(983,12282282036),(986,7248289851),(988,140752589668497),(989,118211795779636),(990,1153061707239112827),(992,122606351818844),(994,81922609545268),(995,959374476796403762),(996,1035946126091026566),(997,127008694149255),(998,140202833838287),(1002,1098976177224319028),(1004,8117526748222268145716),(1006,9002875904114023366708),(1008,9408879921819226218658),(1009,5704917069),(1010,17614238560735380225243086713983975468),(1011,864782392215650356),(1012,97866468073524),(1014,117111142899764),(1015,4362469393),(1016,124807187562548),(1020,2150098844208105591415719610859524),(1027,124805576818740),(1032,118207835955252),(1033,2150098845719521151874586942537734),(1034,11342602292),(1035,10738622516),(1037,117110606282804),(1040,572024230267854903),(1041,16711950388),(1052,123709756710964),(1056,116009483796532),(1063,17114652711),(1066,896316942033526836),(1067,1117012568181407864),(1069,963852242866847796),(1073,8523489359),(1074,905329639316275252),(1075,1153052362061652173),(1076,9408884439714182586569),(1079,2150163217090148449205513728860164),(1081,1116972980930379896),(1082,15101288663),(1087,1035937873579024425),(1096,342312608973602825),(1107,212945636320753039272520499204),(1111,12885778485),(1115,1153045213960839328),(1119,463922444504809545),(1121,51682885672982),(1122,59379802611780),(1123,13503588675189469765710),(1124,46733271146501),(1125,38085074315869460088864812),(1126,631419546256333135290557579426),(1127,1153061708313116883),(1128,1117016417612955768),(1129,17114521798),(1130,468430990793498671),(1131,1153061709118496958),(1132,1148554259388268664),(1133,1843336),(1134,106115691282594),(1135,1581192),(1137,4516045199707470388600080980147937699560570884),(1138,7248502869),(1139,314468810313168049529332179006),(1140,31435871762645741338026025),(1141,14765695109),(1142,15100608533),(1143,123709488177287),(1144,17114521810),(1145,17114521813),(1146,1148544913472233662),(1147,123154429902912),(1148,9127592000),(1149,17114259622),(1150,1044947826982289544),(1151,17114259634),(1153,127008023134409),(1154,15101255890),(1155,55313042265356193239851081),(1156,968379482799915140),(1158,572024229194113079),(1159,9445881507351610359970),(1160,67074571878445),(1162,12684615777),(1164,2576138398512259912545276376047660),(1166,1153045214430568608),(1167,30240126828564),(1168,1148524018724380724),(1169,314466089565883026525785522196),(1170,900801844728102964),(1171,6510190609),(1172,262470492037476332793191841836),(1173,4021858611570007154696),(1174,134155586871497),(1175,140754602696880),(1176,33539064520742),(1179,53332018733109),(1180,1639377338934665260),(1181,1044947826982305928),(1182,14295769140),(1183,59927746158624),(1184,4362412049),(1187,954851638131720256),(1188,963858837386477632),(1189,1044941227764777096),(1190,38387232159450402621153321),(1192,1153045214363558048),(1193,9445881507354093740240),(1195,15101255878),(1197,122060220588198),(1198,4685765758937326682129),(1199,46733808115765),(1200,17114603728),(1201,9445746390018014355616),(1203,1499299),(1204,106114214813768),(1205,8188076085),(1207,110511657222289),(1208,1121526065158439108),(1210,1148544912935469256),(1211,8523579452),(1213,1071984268421759057),(1214,57430728741723774992588836),(1215,571992890495352870),(1216,2039977),(1217,869298093920936096),(1218,69825162911797),(1219,1148527860974534708),(1220,32989040255012),(1221,486442091774746677),(1222,4058752127206357917734),(1223,129757943079075),(1224,14831550515),(1225,414377898989232148),(1226,572010484829143110),(1227,262462935697606831461552660484),(1230,140754602934455),(1232,35737685065760),(1233,34088551882790),(1235,144296838723723621971026709771024144056324),(1238,3837233538248413872133),(1239,631416522429119516040705622086),(1240,105007051849766),(1241,6510215233),(1244,572010484829167686),(1245,302088200514816231442559287346),(1247,76774980764688875326275726),(1249,16845209692),(1251,15905841244),(1254,12953510066),(1257,1148544911525879970),(1258,8523710556),(1259,19647332235249081842475045),(1262,123709756612801),(1263,29140078370836),(1264,73753035303672658330419349),(1266,3136266277794537988117),(1269,5704704053),(1270,9408884439711967797410),(1271,35738289086496),(1272,1148555905367113890),(1273,30240126844950),(1278,4362584112),(1279,9003029041897000100018),(1280,468430989786751023),(1282,34088820334630),(1283,32947139699609123953328172),(1284,1148518522240204962),(1287,140754602909886),(1288,1126026914731540658),(1289,59377990410260),(1290,32989040254996),(1291,35737819324436),(1292,53332018855953),(1296,6174695484),(1297,50583239688252),(1300,9445881505702342918306),(1301,8486470663288825380998),(1302,15503909071),(1303,53332018872340),(1304,4058752127208774099017),(1306,140203706245310),(1307,696373),(1308,9408884439712974512304),(1309,869295345074798754),(1310,35738289086512),(1311,77077212210552893074104390),(1313,4685950432362250117182),(1314,572010485164728352),(1315,1148555359906676919),(1316,468396903785209861),(1317,1044941227764793508),(1318,8523620405),(1319,50581561843732),(1320,200118431686700),(1321,572024229798355023),(1322,1884323),(1323,6752179403060328964128),(1325,1098995421160833093),(1326,127007083225174),(1330,38387896246746154290192452),(1332,16712007893),(1336,14899929301),(1338,311992929939422362203222278210),(1339,1153045212618424485),(1343,12886450351),(1344,15905554492),(1345,1013430876867526816),(1347,8302025743298712887456),(1350,8187977781),(1351,5839167508),(1352,5839167541),(1353,1153052362061488304),(1354,33249297426088228964261943),(1355,5704925204),(1356,3837359656632179826705),(1361,1639360846528741420),(1362,1144050652847767612),(1363,1153061709118447799),(1364,140202162667718),(1365,109413689344135),(1367,314470321470415540720478142508),(1368,468430991665971238),(1370,17114456257),(1371,4058752127206894788649),(1372,140751247319216),(1373,140202833797265),(1376,8523726942),(1377,1153027620096721056),(1380,1153045214095073440),(1383,262463237818372264576912883718),(1384,1310853),(1385,117111142457365),(1386,2040039),(1388,4021867631414518071340),(1390,8523522108),(1392,7248511041),(1393,572010485164662857),(1394,9999933525),(1395,1044962122310688903),(1400,15503769766),(1403,100617260441735),(1404,69823350890528),(1405,127005875388551),(1407,463918595878494230),(1409,4058752127208035786790),(1410,71335183601388607151308932),(1411,123314344693284656625762348),(1413,140202833797330),(1414,12282282047),(1415,123708951216273),(1418,1148544911525945506),(1420,9445746381770133438626),(1421,1153045212618539184),(1425,12953510054),(1426,8523726910),(1427,9445881505702812680354),(1428,1153061709118423103),(1430,9445881510652762488994),(1438,35737685008401),(1439,468430991934283783),(1440,1013427027099844741),(1442,2150190453584585897409895756611588),(1443,32039928803546089866297350),(1445,4058752127208773836841),(1447,468400752277233669),(1449,47832917008403),(1451,9999671349),(1452,53332421550148),(1454,106115690905654),(1457,9408884439714115485872),(1458,3837386691973973729321),(1459,981897982156210240),(1460,391843407506776071),(1461,123709487841415),(1462,876604),(1463,38085074315869460290191404),(1464,134156258173124),(1465,876636),(1469,753723),(1471,140202833797267),(1472,53332018831392),(1473,4095636594410358423596),(1475,3837386676580274069545),(1477,21103644581454906052675932435790618668),(1478,311992929976338370547801489474),(1479,6174416941),(1480,6174548027),(1481,1004420927289540672),(1483,4464607518426269147177),(1484,1040455773166575782),(1485,3911169165218134999084),(1488,69825297080375),(1492,17114603721),(1493,1013406682913554568),(1494,8560194582591139094664),(1496,69823350923296),(1497,1004420926618452022),(1499,108312969494662),(1501,13758963876),(1502,50581561843748),(1503,1148555359436914878),(1505,292763115857453076),(1509,129757875970212),(1511,1212561),(1513,8486403093895547002934),(1514,9408956494009484279928),(1515,123708548628676),(1516,1148545463832297638),(1517,14905446628855839596585),(1520,981902380337037398),(1523,1148548762098712766),(1525,50033618231368),(1526,1148539963723579554),(1527,3837386668332527419400),(1529,47832447107091),(1530,14899929159),(1531,67075914219597),(1532,887284450118410310),(1533,572004986733994039),(1538,1004420928631717972),(1540,1004420928095387712),(1543,106115355779234),(1547,127008023134343),(1549,70126220951332925597876358),(1551,101553347930352102320373776),(1552,3837386668332997222436),(1553,123709957939393),(1554,1040453574143000708),(1558,1843348),(1562,463904850171019311),(1563,463906499438460975),(1565,468430992672694351),(1566,1765480330611507246),(1567,7181353014),(1568,134155922341997),(1569,631416522428763731119649030182),(1570,67077457584181),(1571,14295302277),(1572,8560257636834548449415),(1573,134155922415817),(1575,123709353992340),(1576,1153045213558153376),(1579,140200551833772),(1583,5704744980),(1584,127556503502957),(1585,127557107744932),(1586,9445656314170799628326),(1587,1044959372659204229),(1590,100617260531847),(1594,118209782030471),(1595,17614380569785721819540063253036343300),(1597,2040009),(1598,1035946125218177158),(1599,1187975),(1600,831924723608170158329017245737),(1601,1747425245675167748),(1602,17114341552),(1605,3837386689776091471910),(1606,2150098845719447346883892655210500),(1608,134156258173092),(1609,463922444504834121),(1610,14430150854),(1613,8523522101),(1615,53332421566496),(1616,50581897322528),(1617,1153045214564786336),(1622,35737685082148),(1623,12282282131),(1625,8523522113),(1626,6510256195),(1628,1116992771199770677),(1630,4538394495273078022217),(1631,3691421716),(1632,549493036112338997),(1636,127008023060627),(1638,572010484694786101),(1639,1153061708313141438),(1640,1153061709118496990),(1641,1153061707440439407),(1643,35737685082132),(1644,17114652870),(1645,1013431976714698897),(1647,4362469408),(1648,53330676531260),(1652,13490192519),(1653,140203236450505),(1654,1581204),(1657,14832099393),(1658,5903624693511411515460),(1664,8523620412),(1665,123709488029759),(1668,5704802357),(1669,20272877106370138091793196425368715270),(1671,262471398990104467996261335084),(1672,38085074315869460290175015),(1673,14430126287),(1675,13490094225),(1676,140754602959031),(1677,11342610577),(1678,1004372540053184550),(1680,1098995421161300116),(1681,9150598490336890814584),(1684,2089209),(1686,69825297129527),(1687,50582702825532),(1693,53332018757692),(1696,382836208453361669),(1697,16712007905),(1698,17114652838),(1700,9445881507353758081184),(1704,67076383744045),(1706,3837386691974174941191),(1707,50581092057133),(1709,1153061705090981983),(1710,69826371133527),(1714,140202833797318),(1715,9445881521098123124919),(1718,15906611322),(1720,633894821650777291323883446432),(1721,127556302217379),(1722,138003609215174),(1723,9408911456363406213310),(1724,1148541614467727558),(1726,53332153114644),(1727,140204511600833),(1729,3837314620635906121735),(1730,122060220211335),(1732,36876259347866505580003372),(1737,1071984270166646950),(1741,163426221028544491710826299398),(1742,1008926177124515936),(1743,1315111018065862660),(1744,6510329921),(1755,50583239622709),(1756,5704745013),(1758,3837251556495415623697),(1760,69827176308815),(1765,10737868853),(1766,67076719550524),(1770,1071984270166999175),(1771,15235268791),(1776,2040001),(1778,53332488618001),(1780,3837386668332997222408),(1784,53330676531248),(1785,32988905766931),(1786,127558852305022),(1787,2150098843603716459575852614696964),(1790,14295498899),(1791,15101255893),(1792,77379554490088414751850656),(1793,50583239565331),(1795,29140413947945),(1799,38387232159441056772317225),(1800,3173137230899041058820),(1801,7248240693),(1804,105007723020320),(1805,468426593351049284),(1806,887266307572621385),(1807,14905541226988472623148),(1808,9150242665829321703544),(1809,35738289143825),(1810,67076048461901),(1811,127008761307337),(1812,4464575966839121977352),(1813,1013430876330262673),(1814,6174449700),(1816,15503646892),(1820,1153027620231053457),(1821,119861063303365),(1823,17614035657403322253988199937570127876),(1824,571987392802971689),(1825,1008923424519667808),(1827,1040437629076996258),(1834,633902377916810261919564226722),(1835,973052910991602402545413726274),(1837,554657587949583221822182842406),(1838,51130847756321),(1840,17046528094),(1847,97926828689898649003040838),(1848,1315075283132653589),(1849,896276805966422054),(1851,8486403099393105141824),(1853,9371981927318366920809),(1859,571992890830880815),(1862,8486430125394151063735),(1864,8486515702033475068041),(1866,76775349870719781553152165),(1867,3837138962656239099909),(1868,32039965665507936691077124),(1869,1013430326977495200),(1877,567511831393312814),(1879,9408884439714182652111),(1882,17114652807),(1886,6510329873),(1888,963875880353570880),(1890,1153027620231028896),(1891,1144030860094898229),(1892,572013783632502857),(1893,51133398310982),(1896,50583239622676),(1898,59379735519302),(1899,67625804152854),(1903,35737819324452),(1904,122060220670135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611282 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13640ea85411121 0xae406a8169168e 0x19a4452868b0576 0xb4c16680c9050e) (w 0x340ca84d30792 0x33a443e804700be 0x17e25d88a9065a 0x178412b8647071d)) (q (w 0x18c02b8ae703b2 0x5de1f6810109da 0xbdc34084b5152d 0xacc2d781830416) (w 0x5a40bb80d5056a 0x17b44f04177803a 0x5dc15b87f10d16 0x21f4272805f1146))) (q (q (w 0xfc25d88a919d2 0x17c45184db1116 0x33a443e84e5007e 0x17e44584bb1152) (w 0xfb42f0867b0a05 0x1e45f7800c82ef 0x134c20e419b80c6 0x5a40cd8061078a)) (q (w 0x1a2c12682cc80c3 0x1840d2800d032a 0x94412381771146 0xcb402f898304a6) (w 0x33a443e84e5007e 0x7407584bb1152 0x24f424b8147007e 0x150c1da405f80ba)))) (q (q (q (w 0x17c17f8323068e 0x1744458147007e 0xfe24b801d127a 0x2daa02fcaf110fd) (w 0x17424b803f02aa 0x9dc05887b2807f 0x1cc29e85930b22 0x2943bd406184ae)) (q (w 0x1c07687c50eea 0x205c0308ced1cc2 0x1dbc5fa86e880c3 0x1c3ba877b0eee) (w 0x361449e84950aa6 0x18640b80610aa6 0x2c644381a10f65 0x1fc17f853d12ee))) (q (q (w 0x51c03040338066 0x3ae3e7800a80c3 0xae436586710a01 0x1adc17f8385071e) (w 0xb340b482870cc6 0x18c119823503aa 0x2dec253417784ae 0x5dc5c78b7306ca)) (q (w 0x18429e814701d6 0x33ac52a4061801a 0x3ae03081470016 0x28bc49383fb1715) (w 0x1dec3b78025171e 0x205c29e80d50f8a 0x21c075814719da 0x1c030808300f6))))) (q (q (q (q (w 0x1e42030c03f00ba 0x51c40b83a11732 0x5de041807b01d7 0x39c14c868b0579) (w 0xca0d2c1690337 0xce0a380170016 0x25dc431831f1705 0x2c42c88ac11742)) (q (w 0x14f428288d30aa6 0x6c6019808d00b2 0x351464889c70ef5 0x6943c8853d0d16) (w 0x5dc01981b100e6 0x38a40b4818b031a 0x17403081d903ae 0xce0068063007e))) (q (q (w 0x188401b893d0785 0x1a2c2d78c910b76 0x306a01bc5e310fe 0x18666483e30742) (w 0x5de07382990579 0x1ec030819b0f21 0x179c2f180370106 0x6ec0754037801a)) (q (w 0x179c2f1807b00c2 0x18601b8035001a 0xa6426582f91021 0x2b9c04687751242) (w 0x18443f868b0b5e 0x17ac01b8161006a 0x17416180330bc6 0xbfc2594033801a)))) (q (q (q (w 0x39c14c883d12ee 0x2343c783f91242 0x1e7201bc7bf127a 0xdc03f80618342) (w 0x39c1644037905a 0xde0be8036811b 0x15c3d780611059 0x33b201bc03700e6)) (q (w 0x1ec04187bf011a 0xb041a484e080c3 0x1ec03089670f5e 0x17401980370106) (w 0x1192019c8df007e 0x1d4a01bc0f108ea 0x1861fa808b12d2 0x5fc01985ff1295))) (q (q (w 0x684012408d8066 0xfc03088150eea 0x234042808100f2 0x59c11740338066) (w 0x51c56140618fe2 0x205c439408d8fd6 0x188c03040eb99d2 0xdf407588dd0306)) (q (w 0xdc3f5808d06fe 0x3792030c1810d16 0x221414187b10922 0x51c0c080eb070a) (w 0x18401b88930a6a 0xde019803f00ba 0xfc01b89151179 0x28aa01bc4bb0066)))))) (q (q (q (q (q (w 0x41c01a80831082 0x1bf2009c0ed0026 0xcc01b84770fd6 0xd601681d08067) (w 0x1f7a01bc9810019 0x1f4a01fc1651bea 0xa8443e40618d2e 0x9ba075c88b011b)) (q (w 0x4fc21f416782ca 0x1dc00587b1117a 0x3b44548873028e 0x37840b28ced01ce) (w 0x20bec03302ce 0xcc0be817f8bce 0x181444a417d801a 0x5f444581470016))) (q (q (w 0x33b40788033000e 0x594432816702ca 0x68463f87a682fb 0x59c44587c50303) (w 0x33b40be892501e2 0x59e676803315ca 0x5f645e8e7b0001 0x320cdc63b0065)) (q (w 0x604445407980f2 0x66c030826e8303 0x3c43e289250302 0x29120c0c19b19da) (w 0x2c3d38895027e 0x222c29e814700ee 0x18444681810f96 0x3c4019819b0f8a)))) (q (q (q (w 0x23a2005c16719da 0xa8472d40338bd2 0x1de150882c80c3 0x3209fc6030019) (w 0xa9c35f416783d6 0x22ac30e81b71c26 0xf344518cd91922 0x22941618091078a)) (q (w 0x1d2c451418182d2 0x212445588f50dbe 0x268c053832d03c2 0x1d0437d81c30396) (w 0x13e42a980f70dda 0x5bc344818109ea 0x222c45282c30122 0xa247038b690bd6))) (q (q (w 0x2c54239865a8337 0x1b7c66c863312ea 0x3d418341a58bda 0x229416180910363) (w 0x6ee1448b690bd6 0x78442481a51155 0x70c0e589a3014e 0x1d045b286fb1146)) (q (w 0x12fc34486ed0302 0x6ec0b7819b0cca 0x44458b691c0e 0x2294161809109de) (w 0x17ac1fa82890fb6 0x17b45498d9c814f 0x19d427f4181945a 0x6020cdc5811d5e))))) (q (q (q (q (w 0x2c5436f86330d9a 0x274c09741818fb6 0x4be3ed8351069a 0x17b40d28869089d) (w 0x19d433681810fb6 0x1b7c319812f0d9e 0x160c2be8d9c825f 0x70e13c822e8377)) (q (w 0x1e9a0e3c1410f25 0x7863d487b102b2 0x1720f2c29515ed 0x79446d41eb82b2) (w 0x216c0ac88568467 0x10bc48484351046 0x3b407387c50852 0xd540cb424782ae))) (q (q (w 0x1a2c3d087d502d2 0x91c6164197852a 0x1eaa119c3650466 0x40403f8141027a) (w 0x91e119813b01da 0x1e4c031849d032d 0x341b2815703ca 0x22a43438722832f)) (q (w 0x346c043887d032e 0x91c09e87ab0202 0x225a0cbc2330276 0x239a0f2c88b151e) (w 0x79427782c1065a 0x39c0e38afb1146 0x22ac0cb80d501e2 0x1c3cd8295114a)))) (q (q (q (w 0x65e0a082470466 0x2e1a0e3c0411145 0x19145e54233878a 0x2bc42ed89630812) (w 0x55c52a86e702aa 0xe6c0b18bb70742 0x9362f68a54848f 0x254a123c39b048e)) (q (w 0x17dc6b942518dba 0x1de2129ca5502ae 0x340db83171496 0x1dd45db81630bd6) (w 0xe6c4c7861d03d2 0x9a61cd83d90bc6 0x1ddc29a869d0de5 0xe845db82470f26))) (q (q (w 0x1f3c1bb8a5c84db 0x9be2f385eb0fbe 0x9bc13bc2530019 0x9a43bb826d10e6) (w 0x91c3c9839b0746 0xe6c2f1803f0bc6 0x18746488a54807f 0x34ea134c535118a)) (q (w 0x1ddc134868b063a 0x91c3c98bb70746 0x31c04d42698736 0x163415184251376) (w 0x27540db85390a52 0x2f2c34e8a650c3a 0x59452a869705c6 0x2edc1d183910ede))))))) (q (q (q (q (q (q (w 0x1e4c13481e90eea 0x26e01f839b048e 0xffc380874f07b9 0x16344948759080e) (w 0x275470985390a52 0x1a7421c8a650c3a 0x1a5c1718bcb001a 0x26c0b28a5504a6)) (q (w 0x2edc1d183910ede 0x9a40f48775007e 0xfe12387930736 0x8a204dc6090019) (w 0x1aac29141e98ae2 0x6ee2b981ba8453 0x1442123c0e10015 0x5347154253884e))) (q (q (w 0x9a61a884ae829b 0x28ea136c147058d 0x183456c426f92ce 0xa8e34586c084f3) (w 0x281a159c6a70899 0x8dc0fa42b58c1a 0x46634e811883eb 0x38fa11bc3d305dd)) (q (w 0x17941d342bb82de 0xbbe0038e10858f 0x32139c2730019 0x5e4006427584ea) (w 0x9f613e800c82f3 0x3213fc27f0019 0x17cc00642f78bfe 0xc862fc800c860f)))) (q (q (q (w 0x32140c2810019 0x214006426b84d6 0x226044800c810b 0x32045c08b0019) (w 0x1d400640818102 0x1f603e800c80eb 0x320f1c1e30019 0x69c00641a38346)) (q (w 0x6b60d6800c834f 0x320d5c1ab0019 0x774006417b82f6 0x6a60d4800c83bb) (w 0x320f3c1e70019 0x6fc0da400d83da 0x6e60df81b8836b 0x1420c4c1bf0311))) (q (q (w 0x27543bd41bf851e 0xc6c49581b683db 0xd1e30e825a8647 0xd26345841d0b75) (w 0x16ec113c2270311 0x16d21a8c68312e2 0x32113c5bb044e 0x14b43bc437d84fe)) (q (w 0x26c0448bac86ff 0x210c15088448113 0x209c0d48778870b 0xbdc34485ba8713) (w 0x295418381e68737 0x921d3c16102c6 0x22424387931432 0x1dd4045841117ae))))) (q (q (q (q (w 0xe7401f85e30bca 0x1e22012c777074e 0x15fc65640898592 0x1de413f8024874f) (w 0x1e2400085e70a5a 0xa843bb82c90bfa 0x10740bf8788876b 0x2aa43c4417f8592)) (q (w 0xed40bf43d98002 0x2b43c882a10eee 0xf620bfc3a1073a 0xd221dac39d073e) (w 0xfc1da85e30bce 0xe841ce80ad0f22 0x193c32284c4876b 0x10443bc866d0c46))) (q (q (w 0x22c29685bb0b72 0x1e4401f85e30bce 0x5fc1d0839d015a 0x404440ad876a) (w 0xa843bb4089815a 0xd3424140898112 0x342c1888b6e815b 0x197c5f986850ab2)) (q (w 0x2e5c019837b1c0e 0x2cfc1e68b65032a 0xca20bfc2890bca 0x1b9c1c7838d05da) (w 0x17143c943b582aa 0xe9c3bc827f076a 0x16d40b4817b0c3a 0xfc34482f70736)))) (q (q (q (w 0x934113439b8742 0xe8401f86890592 0x1dd2126c7890736 0x31da1ecc5eb0542) (w 0xaac4ef83dd82de 0x13a418e80d50562 0x29543c8839f079a 0x1a243ba82270bda)) (q (w 0xfc3b783910542 0x9341cd83d90742 0xe6e12581b4849b 0x13a21ecc2951035) (w 0x2c0788157073e 0x93601f824d0d1a 0xfc1f6c2f70691 0x33640f643ef8742))) (q (q (w 0x179c2da87910c3a 0x1e4c00085350bc6 0x1a2c16485150f12 0x10a421a842f07de) (w 0xfc0058157073a 0x7b612687770742 0x7b4126837f0eed 0x1dec171808886ff)) (q (w 0x1c9410487888113 0x38c06d82c9099a 0x248c0b081691c82 0x187413685b90f1e) (w 0x275417f831b0612 0x1dd41bf808912ee 0x178c2f385eb0f22 0x7b401f876f0722)))))) (q (q (q (q (q (w 0x22612687770a6a 0xb8c2f68c6113a9 0xb240b0816514aa 0x14d404480010f12) (w 0x2261268777007e 0x176c31086450819 0x28b40aa86e70b72 0x58c52a81570bda)) (q (w 0x5643c482c902c2 0xe8401f80890f26 0x1dea044c24d0eee 0x943c88cd91936) (w 0x178c296877904fe 0x1ddc16487890002 0x9dc1ce81ed049a 0xb2428a40258112))) (q (q (w 0x10d421780250f26 0x93404482770852 0x22609f8d42804b 0x1b5c3bd8ccd0f2d) (w 0x4fc6f087790d32 0xe7c21486910eee 0x2b5452a8435007e 0x9443980890f26)) (q (w 0x2241d083508113 0x1e5c0128873007e 0x21cc2fd802510e6 0xc1c5ec4025804a) (w 0xe742ec403f8356 0x1dec1d086331bea 0x1a242de4089860e 0x118c1c983e4827f)))) (q (q (q (w 0x32bc01241578b2e 0x22c0b341618102 0x5960d4802482c7 0x82a0f6c28105e9) (w 0x1052126c27504d6 0x16e2135c08b0136 0x622136c6210776 0x16f422e82250076)) (q (w 0x8960408b408077 0xb2608485210049 0xb64196867d0d91 0x92171c1ab05b6) (w 0xaaa17ac10900f2 0xc2414582611ce2 0x237a145c7110e42 0x344c746435180f2))) (q (q (w 0x4221bfc4c3192a 0x19ec4964391810a 0x29fc0dc82d4873b 0xa541ec8c6d0fba) (w 0xb5634680f10016 0x36e21d0c6bd0731 0x26c436a43bb861e 0x2adc5b286290cce)) (q (w 0x6b42ef43d9832a 0x20462341ad87ce 0xf9e1e087ba87cb 0x110c68983311b39) (w 0xfee14081ee87df 0x101e282804b026d 0x41a204ce950311 0x23f2206c1a91c86))))) (q (q (q (q (w 0x335a1d8c3b10bfa 0x347402d441181aa 0x3b607687e880b7 0x11ba213c41d0579) (w 0x6ac0b044298996 0x10d63468722885f 0x109e3468299084d 0x59a0f2c0d503c9)) (q (w 0x320dec1ef037a 0x10fe16d82d90d86 0xa6c16d81a30415 0x592226ca0906ae) (w 0x59647f88fb053a 0x1c8a1d9c7db0765 0x1a1c27783b303ca 0x3dc17285ac83cb))) (q (q (w 0x12dc5fd8aff040a 0x25743d542059d92 0x3c4082813b028a 0x79441982051116) (w 0xdc6f08849114a 0x2b544518c7b10fa 0x222a0f2cd291156 0x17ec534820581c2)) (q (w 0xf7415842e583ca 0x22944308bc30556 0x2b5445183cd0bd2 0xb9401b8c7b10fa) (w 0x7946f088490622 0x2e440a88196806f 0x1fbc16e41e59762 0x1cc43c081e517b6)))) (q (q (q (w 0x41e68ec909e2 0x20cc4528861046e 0x4445808d129a 0x268420e83a8811b) (w 0x4f443082b50426 0x222c18b81b705ba 0xf3427882371d92 0x2294430808d01d6)) (q (w 0xb1c075408d8002 0x20cc19a88211222 0x22a4000869d011a 0x4075408d806e) (w 0xb1c54a8b2483cb 0x20cc10881e5079a 0x212400580371152 0x7740ed4213811a))) (q (q (w 0x404344806303c6 0x375c16d81a91c86 0x222c1e681470696 0x84c04688490002) (w 0x78e206800c83b7 0x21f4109c08b11bd 0x76e046884903b6 0x51c08080630df5)) (q (w 0x1d1404688490002 0xf342788ec90eb2 0x2294430823703ca 0x644640892885cb) (w 0x9840ea840503b2 0x1c9c3af816f00d6 0x37ca0ecc861114a 0x390c02386f9063a)))))))) (q (q (q (q (q (q (q (w 0x10940ec82e501aa 0x7941e68ec909e2 0x444588a510c2 0x212400581db046e) (w 0x150c28c408d811a 0x222c34e8beb046e 0x2342f2887d0542 0x1e82046c0371152)) (q (w 0x2c3431a41d9883a 0x76e45181ab10c2 0x23445181ab0f5d 0xb960d58b2283cb) (w 0x7940ed88491146 0x1e40b041db811a 0x18d41a5884882c3 0xb64196829503cb))) (q (q (w 0x71a1d4c86105b6 0x35b427541c7811a 0x222c72183c1027e 0x14cc43e85eb0002) (w 0x19fc14e8793030a 0x38c42d7869d0ce6 0x22a40ed83a90366 0x61604688a3006e)) (q (w 0x61416b832d03c9 0x6160e3808d10c2 0x34e26382f901a5 0xce41848b531a15) (w 0x6ce144869d1742 0x22a40c280a71065 0x2400241c7806e 0xb3c0e3828b0e36)))) (q (q (q (w 0x1a7445288610422 0x21f404681851066 0x14a002c88b0542 0x212418b8009866a) (w 0x229443080050016 0x160c28833011a 0xa3c39583170231 0x24442af89bb084a)) (q (w 0x2c4248335121a 0x389404688a510c2 0x1425b860b0d3a 0x2e6a0e3c1851066) (w 0xb3c30b8cc10366 0x12dc30581c70422 0x1a744528861000a 0x160c28833011a))) (q (q (w 0x402046c2950965 0x9643d58185810a 0xdc41b7813b027a 0x20cc19983170367) (w 0x2a3c445408d811a 0xe620e3c0d501e2 0x6ca0edc0050586 0xbfc0ed88330666)) (q (w 0x111a046c1c7011a 0xccc14481c1009e 0x7bc0bd844c8367 0x1eac04282f70383) (w 0x76e3ed825704ba 0x104401280810201 0x23fc0d48287053a 0xdbc09d832d05b6))))) (q (q (q (q (w 0x76e18881db1342 0x2eec4348a351b39 0x228c43e85af0c66 0x179c2f5816903cb) (w 0x9760eb81d10bc6 0x7962f385eb03c9 0x16ec2db82b31c75 0x173445142b38d12)) (q (w 0x161c15985ab0b5e 0xa8443e806d0f56 0x22a40f280011116 0x79600288ab006e) (w 0x7940b48e5d1779 0xcb412e89a10276 0x22ac424831106de 0x79601b88a9000a))) (q (q (w 0x21f458185ed1145 0x178c000888b0542 0xdbc11c824103ca 0x6cc41981db04b2) (w 0x2184424808d0622 0x22aa046c0051156 0x2340d9c005025e 0x4030888a83b7)) (q (w 0x178c0ed88a300c3 0x2c0a0f2c2410472 0x22a4150887d0bca 0xaba17cc8a3006e) (w 0x91c17f81690a86 0x9fc045838703de 0x179c2f286df10fa 0x228c17c888b0002)))) (q (q (q (w 0x1445580371152 0x8e4196808d0016 0x22ac09781e50482 0x1b3a0f2c08d000a) (w 0x90631486df0dfe 0x268c419834d00c2 0x76c45181910bce 0x1445580371152)) (q (w 0x76e0f2808d0016 0x904030818b00dd 0x90604680051156 0x9fc0f7817b04dd) (w 0x178c2f2887d0116 0x8c401b88a90482 0x76e451808d03b6 0x228c00582891869))) (q (q (w 0x20cc1a681da8483 0x23400288ab0482 0x22ac046812f03ca 0xbc48f408d800a) (w 0xc2418c41db8062 0x13e423384f683cb 0x154c64580ea8483 0x62c03086290daa)) (q (w 0xd34293806f0cf2 0x179c00080051156 0xdc45481b31146 0xa84053887c81d7) (w 0x444580eb1066 0x6cc451800b0bce 0x24ba075c0371152 0x22ac0d9c6df04fe)))))) (q (q (q (q (q (w 0x30f2075c0eb000a 0x18445f828b08da 0x1860468005114a 0xa54030803f1145) (w 0xfe00288ab0cfa 0x228c721806103b1 0xfc16c81ab0352 0x113410680011116)) (q (w 0xfe3ed80051156 0xc1c31981ab1b25 0x1447d88aa80c3 0x62c558803e83b3) (w 0x18445183cd03b2 0x78a01fc0051156 0xfc43e808b0136 0x70201fc0011116))) (q (q (w 0x228c2f2887d0116 0x7062f187db0356 0x178c0e081610019 0x22ac01b88a9007e) (w 0x71c24e403f800a 0x5a443e80251dbe 0x79c03c808b0102 0x212401b88a9001a)) (q (w 0xfc41985e301d6 0x61e162818682c3 0x390c0128edf084d 0x79c03c808102d2) (w 0x444582f7001a 0x20cc075884902c2 0x1a342844161807e 0x9443e8177093a)))) (q (q (q (w 0x1e4045808103ba 0x7060e380371152 0x7bc0b48edf0839 0x1fba0ecc0eb1092) (w 0x27cc07c8d9b04c6 0x7043d583110512 0x2fcc43081d9010a 0xbdc07588490316)) (q (w 0xfe01f883302c2 0x1eac07587ef1091 0xfe01f828104ae 0x27433e81b905b1) (w 0x4dc15989750142 0xa8439f81450b0e 0x13bc4a087ab04da 0x1445580eb1092))) (q (q (w 0x38745c640f9807e 0x16ac30e8449027e 0x28fc4d78c450d6e 0xf3445f85530726) (w 0x218407c85ed1146 0x3ac4248311114a 0x21f42f580051156 0xdc454803f0542)) (q (w 0x97c1ab897c81f3 0xa1c2248279041a 0xc446568bbd04c2 0x5a41af80f882c3) (w 0x22ac3ed816101f3 0x3ac424808d000a 0x21f405388330bd6 0xdc454803f0542))))) (q (q (q (q (w 0x58407c83a682c3 0xa8443e80a71066 0x212401f80051156 0x222c01b88a901d6) (w 0x30ec1e98e6e814f 0x1d1c43e88a310fe 0x1e041508bcb0e62 0x24e40b4861d0892)) (q (w 0x32b47038c450d6e 0x19a43308665097a 0x2294430888b014e 0x3ac4248311007e) (w 0x3622053c0371152 0x3ea07cc16b054a 0x20cc13c81af041a 0x1abc07c8edf04c2))) (q (q (w 0xdba07cc8a30fb6 0x5ac0e682bb0682 0x154c07c83a70f6a 0x288c1e2853f09ea) (w 0x10b43198d4519b2 0x36c2f185e71146 0xc440538001096e 0x23400288ab114a)) (q (w 0x22a40758849007e 0x92c51a40a7806e 0x24b40da8e271b3a 0x351402085af1d6a) (w 0x228c43e868b0c66 0x1445585e70bd6 0xde01b88a9007e 0xbac07280110e09)))) (q (q (q (w 0x20cc008cbf31492 0x21846a280410316 0x21f401f80051156 0xdc000888b0542) (w 0x65400840e5814e 0x3e639188328023 0x21f407288a30022 0x35401f88610542)) (q (w 0xdc000888b0d1a 0x71c07c4011814e 0xdc000888b0d1a 0x2f6c02a8a04814f) (w 0x386c27a405584be 0x15143ac83ad078e 0x1ad435d86610d3e 0x74c0ba8d9f062a))) (q (q (w 0x1bc43a4870f00aa 0x218437c86ed0dee 0xa8443e82eb114a 0x21245f980011116) (w 0x3364451405581d6 0x152a072c3c5079a 0x3e66a285af0bda 0x228c0ca89ad00a9)) (q (w 0xfc20183a301f2 0x21f407280a70d1a 0xdc000888b0542 0x312072c0051156) (w 0x154062c18b032a 0xa8443e80e500d6 0xdc000888b014e 0xde01f80051156))))))) (q (q (q (q (q (q (w 0x293c0f2844904f1 0xdc1888bc31426 0x2124046803f0022 0x1d405b401181d6) (w 0xfe21f8166806f 0x22ac42481811145 0x81426183ee80ab 0x2c17f8a1501aa)) (q (w 0x222c71d813e80d7 0x375c00582ab048e 0x8ac2938287069a 0x82c2bd85810446) (w 0x19e414d82691ace 0x1f6c03588330a4e 0x23cc445406b85fe 0x20ca03ac00b13d6))) (q (q (w 0x1f6c0358075015a 0x26c0d4837c80d7 0x18cc0d6407580fa 0x154c019407d8136) (w 0x29e1e6874b011b 0x11f205bc2a1110d 0x2632072c307034e 0x8c01240eb832a)) (q (w 0x38a200cc019003e 0xd6a00fc06d04ca 0x12945b3402390aa 0x3e622182510f9a) (w 0x16e207dc49b0861 0x9209fc2f7083a 0x2dfc0b0c34511de 0x6062f6886682cf)))) (q (q (q (w 0x2d8c0d3c2210489 0x9cc10541ad8c66 0x1b4c1c586a90c7e 0x5541c741af8da2) (w 0x6e62218018836b 0x35e20e0c6a70031 0x3ac1e28629119e 0x620e3c5710e96)) (q (w 0x5b60aa88b702da 0x7362a3856b0b49 0x28e4549849b0031 0x18cc2eb830704fe) (w 0x5c00e802483b3 0x151c00c40178042 0x11e445b85a30936 0x2b2400c401d82aa))) (q (q (w 0x53c010c75b12a2 0x37f411282f4829f 0x15dc00c41dd82aa 0x18c1b141e392a2) (w 0x95c6078b410536 0x5546fe838d0592 0x5ec3118bca83cf 0x1e40408024840b)) (q (w 0x45a112c29d0447 0x3b04422411787f2 0x92e0088896848f 0x98e41780011061) (w 0x1b4205ac5350169 0x2140f7426d87d6 0x1e7417b841d0502 0xc4429a80b884e7))))) (q (q (q (q (w 0xbf41394295800e 0xbfc4c385350b92 0xa5429a859302ae 0x1e6c1394157800e) (w 0x45e08b882c84e7 0x29440b987130efd 0x14d44648bbd1a76 0x113410683111316)) (q (w 0x50c139811704ee 0x178c296411782ae 0x22bc00080b48287 0xe8c31e40b5822e) (w 0xbdc20e82a3056e 0x18741d1813e822f 0x45c06a836109ba 0x2d605a853502af))) (q (q (w 0x178c29a852d02ad 0x190c36a40b5816a 0x123c33a874d06b2 0xbdc2c28349027e) (w 0x27bc186899682af 0x14f438180b882e7 0x2d405cc14110b2 0xf4192822e816b)) (q (w 0x9d4311817b0b72 0x1134413427385ee 0x211413989eb0f86 0xcec62f4273816a) (w 0x1a2c08b80d513c2 0x211413982f7083a 0x5cc76f40b5816a 0x288c1d18156822f)))) (q (q (q (w 0x28dc3ed83170a86 0x179400088971092 0x2d4445887d1146 0x4ec70c82d6816b) (w 0x55e28081090cfe 0x55c41788ed1429 0x55e2b88b7f0446 0x3ec33f8aab07e1)) (q (w 0x15c436e85010a0a 0x9ce507801882e7 0xfb213bc6dd013e 0x19ec252825108a2) (w 0x110c07d8b0b0032 0x2d42b88a370dba 0x3ee05a8a3703d6 0x1e9c19687031c45))) (q (q (w 0x15c436e8abb04da 0x20ba0f5c0fb016a 0x1ae2128c6dd1a32 0x285401681170242) (w 0x216444783111dbe 0x334c54a41179112 0xb2c0804121865a 0x95c3d380851756)) (q (w 0x5241b8836f027a 0x94408b81210e06 0x22241e685e50dba 0x3ec43c888d03d6) (w 0x27ac09f40fb816a 0x209c2a7845108ae 0x108c22180f902e6 0x3ec42280b50d1e)))))) (q (q (q (q (q (w 0xd4c3de40b58366 0x2c1207cc2ff0d6e 0x355c21e40fb8c46 0x107c0dc41018512) (w 0x4f62558a828243 0x284a09fc20f132d 0x21120dcc1e504f2 0x7ae44580b98172)) (q (w 0x2ea405a420f946e 0x10a2107c20f04a3 0x107c46988f10026 0xa56000805c8027) (w 0x1aea011c0231ac9 0x15c401142a38a86 0x19f40c74023802e 0x1a2c2dc85b70746))) (q (q (w 0x5c009418f8c3a 0xa8a009c0b5041e 0x4c14a42a38ca6 0x28845174295841e) (w 0xe8c08542a58a6a 0xae417f810b9446 0x7bc29e824d052e 0x107400b808b0496)) (q (w 0x83c05a85e30d16 0x42a159c013052a 0x1074329810b8a86 0x178c00982b302b2) (w 0x337a009c20f052a 0x26c20e81ef04ae 0x50410780b50116 0x4e00988451116)))) (q (q (q (w 0x236a05ac141193d 0x944009420f8116 0x9460ac80c08027 0x4a0c7c2ff031d) (w 0x167419b40138366 0xa5604d808b02aa 0x81c0d5842f007d 0xfa103c3070b5e)) (q (w 0x16bc183841315ce 0x15c44ad42b38356 0x86c62b88cc858b 0xc840458163001a) (w 0x129400c400d8356 0x19d40d68eaf02c7 0x175c36e857119a2 0x1b340cd80188437))) (q (q (w 0x7620cdc6330dbe 0xa5c15e41d98dc2 0x1a2c07289e10416 0x5c2d782e9083a) (w 0xa7c04442cb860e 0x14cc07288690416 0xba420e868b1896 0x1f418386bd0b5e)) (q (w 0xc1c549819a80fb 0x22613f86df0c66 0x1f600b807d0595 0x4a14fca370026) (w 0xa7c0f5406180c2 0x222a044c0130112 0x20bc04488890b52 0xaca030c29f00c2))))) (q (q (q (q (w 0x18400b800d058a 0x55a006c0130356 0x4c0ec88450622 0x6ba044c061053e) (w 0xd4c6bf892f0492 0x21144a386e10af2 0x4c00b8089022e 0x3441780610b16)) (q (w 0x36009807d053e 0xcb41e28d750da1 0xf62030c37b0e96 0x14042828677078a) (w 0x22610087f880fb 0xc2408bc6a11b99 0x3e00b800e82af 0x1f20d7c041104d))) (q (q (w 0xa5c4ff41d98ae2 0x1f62f3807c83d7 0xb220d8c2890361 0x1c40eb420195a2) (w 0x9261a68e3880e3 0xab214fce9703ad 0xab60b780e30152 0x228c159cceb10f9)) (q (w 0x262a162c5e70bd6 0x20d2164cd57081e 0xe7a175c82d19d6 0x2aa433f84cb01da) (w 0x51409b804b013a 0x12e1fa85c90f3a 0x20b4090839d11e1 0xcb400b868b0096)))) (q (q (q (w 0x1aca025c6bd1766 0x18cc5df869b0942 0x14d4196804b01db 0x103a025c6bd1766) (w 0x2d64472802907fa 0x8e453a81d303ae 0x2e042c9834108c6 0x12c0cb85971942)) (q (w 0x3435e8cb51722 0x28dc2778c3f0a6a 0x4860cb8cde8097 0x12c2f385eb05d6) (w 0x62025ca37001a 0x28d41f082f5925a 0x18cc66c85af0d16 0x179c2f58835105a))) (q (q (w 0x1e6c17cc00d04c6 0x12e51b804b065a 0x28dc02581211065 0x27b467588428097) (w 0xbf600588268243 0x1b7c24587c10a39 0xbf438e8309802e 0x14d40258a370d7a)) (q (w 0x40358896861b 0x4bc36f88a30bce 0x34025830d1092 0x381c22282788097) (w 0xc44144898b1a76 0xc3619e8c82825f 0xc6629a8aa31a75 0x2e042c981270b2d))))))))) (q (q (q (q (q (q (q (q (w 0x1cac3be831906d2 0xcbc1618091067a 0x49e29a8b730666 0x14d409381411941) (w 0x12417741278096 0xbbe7018d410093 0x17ac21982a70201 0x27cc17781d703a2)) (q (w 0x55c7018e071bee 0xb0c0488d410512 0x3d2080c53516e6 0x103c37a87190e3e) (w 0x198c350877d0f06 0xc6435d8a21169e 0x2dcc76886b71a76 0xfdc1b040f58a6a))) (q (q (w 0x19460f42ef8a6a 0x47437688e31702 0x1d8c3c182ef01b2 0x5d438787170e32) (w 0x24468881d303ae 0xb8429a8b730586 0x2d3c26e406581ea 0x30c16840a98152)) (q (w 0x40403240c38522 0x1bba032c5350152 0x64c19f873501b2 0x3b4435d821703a6) (w 0x14d405482c30122 0x159a07ac1f103e6 0x64e1d584190fc6 0x196032831f01e9)))) (q (q (q (w 0x34ec35d802f081d 0x11fa07ac535054a 0xbbc091811d0166 0x1c5c38c87630f06) (w 0x17ac29a81cf02ea 0xd8420784dc8167 0x103c12d41238a6a 0x1241cb82d109aa)) (q (w 0x2cc0e881230186 0x2dcc68888cb047e 0x3d417081010a6a 0xbba024c0650bd6) (w 0x2ce37a877d01be 0xae018802b03a1 0xac26e80270069 0xb8402480b3031a))) (q (q (w 0x17ac29a8b7301ea 0x1ccc19f402780ca 0x1aec22283ab0e82 0x17ac29a86bd1a76) (w 0x1d9c0c9402b801a 0xcfc39a873b0e86 0xac10c88e5118a 0x17ac27785350d7a)) (q (w 0xae0f881f3001a 0xc6152802f1a75 0x8641b0802f1189 0x194013802b0062) (w 0x12c00686bd09de 0x2e02013c535024e 0x96c5b486eb023a 0x3d4688840f17e6))))) (q (q (q (q (w 0x17ac29a8b730d7a 0x35f41bb802f0002 0x198c5b4402b801a 0x90427c8e2507b6) (w 0x1d0c3a882090756 0xcfc39a87390e6e 0xbc01581f303e2 0x35f41bb85e70bd6)) (q (w 0x9c0ad8001096e 0xb0c04886bd024e 0x228a013c04b001a 0x1b545df86291696) (w 0x9e2018c69b0cbe 0xd635b86b50a7e 0x9740e980290619 0x341968939018a))) (q (q (w 0xc4452833d0efa 0x225c2c2832d001a 0x225c16280270096 0x9c0088027001a) (w 0x85c06281d28093 0x225c2c280310d6a 0x19618a800d0002 0x2ce43e8ceb0495)) (q (w 0x342f385eb1146 0x31636f806a8187 0x31442480650091 0x9c0618001112e) (w 0x1ada013c32d0096 0x74a024c3750656 0xc141a082390a1a 0x1af402482ff0622)))) (q (q (q (w 0x19b40ac8c3f001a 0x64252869b0cf2 0x1b742b886d10d4e 0x12e013832d013e) (w 0x129434d86530091 0xcb42bc8277154e 0xd9401386dd02b2 0x116c2fa81a68093)) (q (w 0x12ac36e863311ae 0x12c024883080cb 0x70a024c02702b2 0x15c4136403d807a) (w 0x56c196804b8dba 0x126013804902b2 0x9e435985250b3d 0x1a9c00c84a50876))) (q (q (w 0x1b742b886d10d36 0x285c18640df813e 0x1343338029134e 0x6543a585cd03a6) (w 0x18a431982031c52 0x37c44d8579199e 0x1b74196832f0666 0xa600682c30122)) (q (w 0x189406781830079 0x12c0ad403d925a 0x124014804b82b2 0xa6196802702b2) (w 0x19b433a86a705e9 0x15c410d86d110fe 0x27c36e800d002e 0x19443d40498bc6)))))) (q (q (q (q (q (w 0x179c2f580490406 0x2c9a024c00d002e 0x243a026c6dd0ae2 0x124014820d0dba) (w 0x5c196802702b2 0x74c10b82a280cb 0x15e45968203032a 0x1341288065082e)) (q (w 0x1b740248029041a 0xcb4013858b02b2 0x27f4013c00d002e 0x77c44885ce8053) (w 0x135c26e86610cca 0x74c0eb8c43054e 0x380c1568157168a 0x3435e871d0a6a))) (q (q (w 0x13641f8001187e 0x17b46a2861d0a2d 0x1a6c29a800d0d66 0x18cc5df8be70cda) (w 0xa4424804d1096 0x28dc18482fc809b 0x13436f806b0a6a 0x35da026c5850052)) (q (w 0x3ac5c38629078a 0x55c7018df680cb 0x2dcc16180911346 0xf400c406b8a6a) (w 0x18e433686750d4e 0x2fb407c86d30da2 0xf600b884b0dbe 0x14d4054806b01da)))) (q (q (q (w 0xb0c35e806500aa 0x9c0268029001a 0x1960628848809b 0x209a026c5850099) (w 0x1af4054cb5d06be 0x13401389fd019f 0x351475a839a81bf 0x3e60138df081db)) (q (w 0x198c5fb889109a9 0xb340fb8a9701b2 0x14d47148195170e 0x4061a9884a81b3) (w 0xb0c06c811d81da 0x2e4a06cc00d004e 0x13435e80d906a6 0xa4032802901be))) (q (q (w 0x56c6f88896809b 0x1360008027009a 0x134013831506dd 0x14d418d8bbc81b3) (w 0x56a06fc00d02d6 0x310a091c00100ca 0x1f9c0c581d3042a 0xc240d78b931096)) (q (w 0x14d400686bd05fa 0x40ad812301be 0x364067804d01b2 0x37e1448e06819f) (w 0x48e35b82190d65 0x161401ecbbf0079 0x65408e853502b6 0x48c331869b059a))))) (q (q (q (q (w 0x134013853501be 0x34161800101b2 0x3640ad8065019e 0x8c17e404d8002) (w 0xa4032c15b146e 0x86a067c04d0002 0xb0c07640d98bda 0x340e3804b0202)) (q (w 0xa40ad8027019e 0xa602686dd0002 0x178c451852d0581 0xa42f585e705d6) (w 0x50c020404b801a 0x179c175804b0566 0xd7c00680290bd6 0xa42f585e705d6))) (q (q (w 0x14b43cd404b801a 0x179c2f188a3106a 0x33e0138a3c809b 0x47602080ed05f1) (w 0xa4025804d019e 0x67c425404b801a 0x5c1758121009b 0x342f585e70bc6)) (q (w 0x179c0268834819f 0x11ec0e0404d801a 0x23d43f08cd911ae 0x486413882d0dbe) (w 0x15645df869b0a31 0x33641e284f50aa6 0x4844f688490a6a 0x3b2090c4b70bc6)))) (q (q (q (w 0x5c5f5812106be 0x33c0ad800d0bd6 0xa40258121809a 0x96c5fb82788097) (w 0xa407c80c2824f 0x26242ea891e81f3 0x179c45689a3038a 0x9c425800b02d7)) (q (w 0x12c00680290bce 0x213c4d1417581f2 0x6360ba804b004e 0x210c0c9c6210335) (w 0x178c3198ceb0d5a 0xb320cdc00d0bd6 0x1a2c0c58b71068e 0xddc29a83a31a8a))) (q (q (w 0x5d40c6819b02b6 0x12c16180c301f2 0x20d2025c029004e 0x12400685e706be) (w 0x3e6025802902b2 0x3b443d84ab1ca9 0x5c07c86330436 0x1b7400685eb0bc6)) (q (w 0x12c01481590092 0x4ec1b9810081f3 0x9c101887f1a92 0x12400686dd0bce) (w 0x3b4025802902b2 0x56402480f90586 0x9e00680290096 0xad40e583c90805))))))) (q (q (q (q (q (q (w 0x2e4418582610892 0x1864684825f0f6a 0x197c6aa40298622 0xa439280350112) (w 0x2324684825f04b2 0x14fc0dc40298622 0x307c2448b068093 0xc641b68b810b2e)) (q (w 0x1bd439587630efa 0x32d429a8b910e52 0x97c51b83a10097 0x9c006826504b2) (w 0xbf2044c001187e 0x2a40448a370582 0x12a044c0890d7a 0x2a6132825904be))) (q (q (w 0x179c02688a3115a 0x136013800d0112 0x1ac11a812f1195 0x2e3c5b98d4102ae) (w 0x964025406b8a6a 0x14d45c78b7304ca 0x22600680270097 0x198c334828f024d)) (q (w 0x232c5b7811681f3 0x65450080f9059a 0x45e29a8b8f16e6 0x45c093c00b1095) (w 0x9c35e806b0112 0x16140184089801a 0xcb41978367006a 0x3e2018c84904be)))) (q (q (q (w 0xb34234828f1a1e 0x24401880eb170e 0x28040ca88a50586 0x225c062884904be) (w 0x9c00080891146 0x5aa01ac00d009a 0x1a9c093857b1652 0x1b7c0ae8ab90032)) (q (w 0x179c45680a91096 0x21fc2f1802704ae 0x96c1664089801a 0xddc015802f081e) (w 0x224015c15b1afa 0x22b429a8b8f0152 0x179c2f581c90186 0x9c006804d006a))) (q (q (w 0xd661f80a8805f 0x25ec00c404d8002 0x2262a9857b0b22 0x1043568193104d) (w 0xbc31985ed146e 0x34013804d02b6 0x270c01e404d8002 0x3b435680890c3a)) (q (w 0x170412b85ed145a 0xb0c29a802f0c66 0x1af4035804b02b6 0x40068027009a) (w 0x1a41308c8c807b 0x36c21684030396 0x12c0248a4e8097 0xacc1e283111192))))) (q (q (q (q (w 0x21842f68cd90082 0x15412f8259114a 0xbc01385c10d7a 0x34000803d112e) (w 0xc4401889d68093 0x9c12c80c51dbe 0xbc2e086bd00aa 0x20cc0068001112e)) (q (w 0x2efa018c03d0092 0x188400c86a70af6 0x18cc51680ed0d5a 0xf444b80490062) (w 0xc6017800d0002 0xc42778035019d 0x47201ac00d004e 0xc42f1802f0a5a))) (q (q (w 0xc40908035001a 0x268c11a8b6e806b 0xf40cd802a807b 0x2dcc5c780a901ea) (w 0x1af429a80350586 0xc40e485eb005e 0x17ac059800d004e 0xae006802f0062)) (q (w 0x9940118abb0f39 0xeec013802b001a 0x2aec03e87ac8047 0x9c1328571001a) (w 0x364006802b0046 0x172011c02b002e 0x7a2014c89b0052 0x2474651808708b2)))) (q (q (q (w 0x95c0a9802910f6 0x78425886dd02b2 0x9c00682650d1e 0xd3c01580230406) (w 0x8c0f084b104ae 0x9c00682650d1e 0x2d8c10140298056 0x12c401485e30bce)) (q (w 0x1a3c132802303c2 0xac0138257001a 0xac0ac80650047 0x1f4080826c804f) (w 0x56c2b8800d0dba 0x9c01581590046 0x56c00b80d8804f 0x9c01581590046))) (q (q (w 0x222c1b280b88047 0x8c05c40278046 0x18543d3402986ca 0x1a6c38189410d6e) (w 0x3436e8365154e 0x62015c023004e 0xac417402f8302 0x764013402b8046)) (q (w 0x21e2018c00d0056 0xc444483cd1752 0x1b7401185790e96 0xc6015800d004e) (w 0x223431980ed199d 0x8c01582c30062 0x9e01386dd001a 0x18cc36e85d7005d)))))) (q (q (q (q (q (w 0xac014888a8057 0x223443c8cd907c2 0x3401385e70bd6 0x52c42240278046) (w 0x16da014c023004e 0x21e40b4822b0bfa 0x322c15482690416 0xa1c33c86730536)) (q (w 0x1bc2938dd70316 0x2c1a6800d0bce 0x5c013884505fe 0x154c4ce402f8046) (w 0x1b7c00b80ad005e 0x22244468027108a 0x182014c0230052 0x179c36f800b180a))) (q (q (w 0x9c422800d0d7a 0x2ad4139402f8046 0x2c1bd832d18ca 0x8c01388450dbe) (w 0x21e400681950bce 0x20bc0178889014e 0x1b7c44685e70052 0x8c0068027108a)) (q (w 0x1b7c07686d28053 0x9c4228633001a 0x3601485850046 0x341a68c0511e9) (w 0x8c01388450d7a 0x1f840d2400d8052 0x1a9c00b8ab50032 0x211436f83530d9e)))) (q (q (q (w 0x340148633004e 0x8e479800d8046 0xeba013c7471cdd 0x384a014c141062e) (w 0x210a017c1f3056a 0xd604880318052 0x348201ec0ef0049 0x12634684c301e2)) (q (w 0x21fa025c3310031 0x14dc44a404d84a6 0x28dc0118ec680ab 0x1960bd81ee80c3) (w 0x2992035c20d0311 0x5bc15a8747075a 0x384c0a882610f02 0x14a429c869d03e6))) (q (q (w 0x22618385b680fb 0xb5a053c6a308e1 0x5c1aa820b0536 0x29e053888a8153) (w 0x6425285730b3d 0x29c39e86e310ea 0x29e29e85250a86 0x1d92056c1530721)) (q (w 0x5c0a4813d150e 0x22a429285730a0a 0x2122053c53d014e 0x30e42280b38a6a) (w 0x3162b4856f0cb9 0xad2067c51f1125 0x137435984b9074a 0x3cc00c40d989ae))))) (q (q (q (q (w 0x3ae2b98ee081b7 0x27c207ac0170415 0x5c56140f9802e 0x45e00b8b188203) (w 0x2c5208ec017181d 0x5c6124121802e 0x4be00b824e824f 0xd5209ec0170685)) (q (w 0x5c723414b802e 0x57600b835882af 0x9120b5c0171451 0x5c3ec416f802e) (w 0x60600b81e682eb 0x6b20c6c0170499 0x5c2264193802e 0x66e51b8892802f))) (q (q (w 0x25da0a7c6e7029d 0x3a4111419f814e 0x69e46f8ced034b 0x66a0d6c8f31179) (w 0x26c032419b8542 0x6b452688a880cb 0x6bc2058892835f 0x32e444941af814e)) (q (w 0x6bc0aa86e70042 0x3cc70041c190a2 0x70e0aa8573043e 0x21440d780eb0381) (w 0x35c06e88a681d7 0x2be40d641c18512 0x6b607580cf0282 0x130c4c28b0b1179)))) (q (q (q (w 0x6b445480eb014e 0xf0a067c0eb019e 0x7bc2dc808108a6 0xc3c0cf417b82f6) (w 0x67c0b988bc833f 0x33c41d80eb1bfe 0x37fc0d740cf835e 0x5a42f68c6282e7)) (q (w 0x38403382b10746 0xfa443a889310ae 0x6bc18780a702e6 0x195a033c0cf01d6) (w 0x2a4320862504ea 0x26c045803f0346 0x20c20440cf883e 0x3ae2fe83b11776))) (q (q (w 0x1b9c564813110ad 0x19c0d7815513ba 0x4c44c288508263 0x6bc0b380a7117a) (w 0x121443940a780ce 0x12ac0538cc90f96 0x9aa033c067035e 0x75a053c49907be)) (q (w 0x62098c19103ea 0x3162b780c50a92 0x29c20b9c32d080d 0x188c0bd419f818a) (w 0x620bdc1fb04ea 0x6b620f80f301d6 0x336a033c21d00cd 0x1a2404441af91a2)))))))) (q (q (q (q (q (q (w 0x2260b4861d0b5e 0x4f20e2ca911125 0xa0c124413d8c46 0x7262f48c8a838f) (w 0x14f413f8c851549 0x340445e41cb90a2 0x22c40468134839f 0x40408e812105e2)) (q (w 0x73c36f8c8506a6 0x19c44f8885028e 0x154c0e488b0811b 0x19e40c586d111ae) (w 0x1b7c293806f069a 0x2214046883b039e 0x72c4288067113e 0xfa037c31d0336))) (q (q (w 0xc1c0d582d9044a 0xf6074803c811b 0x1fc7104101813a 0x12444d9806e823b) (w 0x2540f64121910a 0x5e4540822e8317 0x44c07a419b8126 0x4dc09a88570142)) (q (w 0x574089c14508d6 0x2140a2818b0336 0x4320aec2810a7a 0x27401b8133011e) (w 0x215c04b81ec806f 0x284087811101ea 0x5142358137026a 0xdc0128e19010a)))) (q (q (q (w 0xc9429e828102ba 0x154c09087b1028a 0xc3c0a0843706ca 0xde0378da100de) (w 0xccc2cb8e070fc9 0x22d443889ef0606 0x1bc1448141110a 0x20ec2aa85590a7a)) (q (w 0x368401b8067113e 0x191c0f7403780de 0x5c4ce8a4704ea 0x23e1af82d70cf2) (w 0x224c07783bd0089 0x154c46c8c930132 0x2040bc88b1011e 0x23ec0b280170356))) (q (q (w 0x12a43138a46802f 0x5ac08980f9012a 0xd7c0a281370142 0x192451a404580fe) (w 0x24c08a80bf0c0e 0x1fc02281ff04f6 0xd7c0a28135002a 0x9414e88fe802b)) (q (w 0x51409b809d002a 0x5c1af82fb0f62 0x1bc21b830f006e 0x56033889f110a) (w 0x1bc00a85531b41 0xb2451140158542 0x14d414280e30622 0x40c08080bc802f))))) (q (q (q (q (w 0x540e24037828a 0x41200ac067113e 0x25446914045807a 0x52436e8961116e) (w 0x23e0d2810880df 0x224c049c149185a 0x227c54880151152 0x8b407d409580ce)) (q (w 0x27637382948133 0x1b9c27388d10039 0x540a488a88143 0x2fe2f48de8817b) (w 0x224a071c1890b71 0x19c44f8a910142 0x28600a88a9017a 0x254050894110a1))) (q (q (w 0x38a05ec7b10143 0x4e404b84550ca2 0xf408e861b006e 0xe0438a809501d2) (w 0x5445484b1035e 0x2f425881af189e 0xc742d880151152 0x19c44f8a911126)) (q (w 0x2f543dc4037917a 0x7140a986dd116e 0x22a444f80a10f62 0x560338037002a) (w 0x315a01bc3bb105d 0x19e04f86390442 0x225200ac21d0029 0x2b4c2004095946e)))) (q (q (q (w 0xdac155409783ca 0x24a446a8b24813f 0x3b242788439155e 0x7941e685e5046e) (w 0x8c44c40a1802a 0x56c45040bd9166 0x54006809481c7 0x20c4011883c81f3)) (q (w 0x406129801881f7 0x231a086ca371119 0x43e3aa84c10842 0x4463078d5d1149) (w 0x44e4298023108d 0x45644b80231155 0x27e18d83f3013d 0x1d5c33580c7021d))) (q (q (w 0x3d416f872503f2 0x2c1a063c4d1040a 0xb1c48c410f8c56 0x3b241e684f1046e) (w 0x22fa08ec0150bca 0x198474c8a3108da 0xc0b882930cbe 0x2cfc4c480f71aae)) (q (w 0x542f283cd0512 0x387c09240f78636 0x3b244bb80a10e62 0x17941e6823709e2) (w 0xffa090c311002a 0x4ce24685391a5e 0x265209ac62910cd 0x28209bc69d0eba)))))) (q (q (q (q (w 0x3b5c00140a18f16 0xe1e6828901ee 0x542f5807d0801 0x142c43183fe80fb) (w 0x14c45b882b50746 0x127c4bb861d0892 0x19c07640f7863a 0x25d42f6849b01a2)) (q (w 0x1f439440678dba 0x542f580010e02 0x1b4098892880fb 0x17ac27882dd005e) (w 0x13c4398807d002a 0x17ac0008ec9046e 0xf3a017c3cd002a 0x413c8e6f1daa))) (q (q (w 0x1f63958749079a 0x1c03e831d0265 0x3461e680150bd6 0x722098c53d0801) (w 0x9a09ccb031ab6 0x54415a878108c2 0x100470982931d96 0xf3400a85eb0002)) (q (w 0x4dc03682dc804f 0x8dc278802f0646 0x542f580011d92 0x18c465e402f879a) (w 0x1064149878d0d6e 0x17ac013807d0e56 0x9e01783cd002a 0x1f643d8023110d)))) (q (q (w 0x14aa09bc00d1129 0x57c6a841518a72 0x306060884682b7 0x170a04fc09f0371) (w 0x57e000815d896e 0x33420b2c27f0769 0x31c65f416b8326 0x1e1414485af01ca)) (q (w 0x84434e82cf0516 0x31e00a88a5022a 0xa2400381c119ad 0x388a027c335009e) (w 0x2b43d68d03061e 0x15b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,32040334640920160744415277),(2,123153825923159),(3,67),(4,38387305941911552959938615),(5,1581108),(6,17114497145),(7,15503990999),(8,15033172055),(9,1148544363044741160),(10,983093),(11,3579051195854760615986),(12,14631420108),(13,15101190279),(14,1153045214564884673),(15,36573806401420227319767057),(16,1153045214095122592),(17,17114521721),(18,9798992004),(19,17614360247762943605133707777931575337),(20,6510100545),(21,140203236532430),(23,314468810313127509985860165673),(24,900825485100515394),(25,3800452665382795665449),(26,900825490804973640),(27,954863180923191349),(28,1013416031312355400),(29,4949492319301976595413297862713385),(30,14295408774),(31,1044935730005082152),(32,15503646772),(33,139649050722388),(34,14295498886),(36,118211795853364),(37,981901830849675412),(38,65894316405320573185237033),(39,572004436038574133),(40,1416262035217472893586792406134290453312667689),(41,38387305941911552959955004),(42,1144030862041161821),(45,4361032538128893993128264437407782),(46,14362001460),(47,7379589433477626142761),(48,968390476238168117),(50,905320293735661608),(51,9408879932815214968873),(53,743166509840703529),(55,1148554259522560120),(56,2109548876654053458386376405860356),(58,905329640255578152),(59,117110202761270),(60,9195020328),(62,900789202827526216),(64,9195003944),(66,9731907624),(68,1040448619226136613),(69,13490004008),(70,15503646760),(71,117108726997032),(72,1491011),(73,15101239336),(74,139652204838965),(75,117111142178869),(76,633895425633972653187442966660),(77,15638011944),(78,123708548587560),(79,342309309365207060),(80,314468810313127509985860165665),(82,38387305919408949328158786),(83,118211393167400),(84,12282347692),(85,120960709206068),(86,569520428081552415851045888040),(87,7896075746245157240887),(88,1144024266179592289),(89,1008911875889078336),(90,53332421566529),(91,139652271947848),(92,116561118240852),(93,14362280022),(94,1035897191648772182),(95,3800358072196757004296),(96,1013427578130317376),(97,1008922877649199168),(98,1013432526336352469),(99,4685791279960199180957857075339304),(101,8523620417),(102,571990141984759834),(103,628943061124637833957333196840),(104,17614360272525975889455374310704513065),(105,76775792574567548575711379),(108,302085178015781736984567185428),(109,14430093516),(111,30240126902313),(113,117656200593472),(115,10000425012),(117,9371981930072178597929),(118,1148544911391768617),(120,14295408692),(121,1794263),(122,12483674284),(123,604184559323289728205688578092),(124,14228111413),(125,819724409534857270),(128,127008224485582),(133,127554355372092),(134,126458065109045),(135,8275537588611462687527384889442348),(136,123153826013271),(137,864760405808562240),(138,1008875593884500054),(139,1153045212618424492),(140,69823350931503),(142,2576128494085140561804166611509292),(144,2576128494085140561804167282597932),(145,8188035117),(146,51131653275669),(147,127008492937348),(148,1153061707440578720),(149,963876435411075158),(151,106115489988780),(152,6510043189),(153,3837359658831538864188),(154,1153049063056842863),(155,116556689252436),(156,5192928265382676990851507542106150),(158,130305081467063),(159,262462935697606834210331729924),(161,472931292892635189),(165,12819292332),(166,123709823770769),(167,123709488275649),(168,15053020599040051101762),(171,127006546518188),(172,123703179010133),(173,6174449709),(174,4685945929314257789013),(175,572013783833829461),(176,123709488177298),(177,123709689569486),(178,1013416030573600808),(179,140202833797321),(181,77380661339775981296795856),(182,9445881507353623904449),(183,77078282337941882249027756),(185,8486502191234593062975),(186,990909025003536436),(187,134151425646644),(189,76775349870723629776740392),(190,76775940166527386445865045),(191,171522419651779695392949513425079096483881),(192,633893310050650298233666732073),(193,11611185204),(194,87970863521832),(195,17614360247762943568253731528771952644),(198,12483698728),(199,70123748560647611488903220),(203,100609676443681),(206,727940178971566247381821734952),(207,123709689618645),(208,6510157841),(209,100617059360808),(211,14295769128),(212,100616522227752),(213,127005875298344),(214,9371981935569736736809),(216,262474722835028543486132781062),(217,17114341416),(218,1153045212618522800),(219,8523710524),(221,122609976574048),(222,70126183859667699789512744),(223,1416262035217472893586792406120777455407300649),(225,1153045214095114433),(227,1153061705292898449),(228,3800452665382795550758),(230,77380661308244186030014624),(237,37936842579973),(238,123709353893928),(240,9150598488138068394000),(241,9445746398265291145376),(244,1148541615004549206),(245,9003029041897000099892),(247,1044931881580167208),(254,14832099436),(256,104465886871698),(257,8486515701484524347494),(258,127007888613416),(259,127008022913064),(263,15101141032),(264,69822679785517),(265,13490462760),(270,249),(273,9799016488),(275,73753035303663857673084969),(276,120960977658043),(281,7342272572326658105385),(285,30239925592079),(291,963886881375584320),(293,15034138720),(298,1148544912935420097),(305,963886880704495670),(307,32038895664264827462058000),(311,106115154428076),(312,936860884424458385),(316,490934144717930540),(318,106114751537192),(319,12953460776),(320,11879456808),(326,5192928275054083547768540939870249),(331,12550823988),(332,12013690932),(335,468400752277372933),(336,1745097),(343,3394583748519789887508),(346,4021795574921199894572),(347,103365100077108),(348,1098981675118133300),(349,2150150837085366486082543937691666),(350,1098976176620339252),(351,9002857882567748780084),(352,12752183348),(357,1040448075577327656),(362,1035945024564920361),(369,8523219990610918957096),(370,127006546518056),(371,4685968447310448222249),(372,15503564852),(377,127558516842548),(379,1908776),(381,436884902009708561),(382,100059853537332),(384,35738087759892),(387,15638257704),(393,35737148137504),(400,128108608430120),(404,103916332482613),(408,117112082899092),(424,12953116712),(430,12282355764),(444,9408956492909435781240),(445,463904850171043881),(446,1044941227563221032),(447,8486470664937690087607),(449,1148555906574876724),(450,105558754000960),(452,58034601211620937035071528),(458,3837386691973973663785),(470,1459212463857246212),(472,13758963848),(475,2576128493783278118354723858382920),(476,4685932398172464144437),(479,119860593467525),(490,4058752127208505663561),(491,2040033),(498,14295277608),(499,118211795263540),(509,1044925283235332136),(512,6174498869),(515,8486502191234593308832),(523,7896161326732369723446),(525,46733606690866),(526,11073388584),(527,14430101705),(529,9150598488138068787264),(530,15053020595190753755202),(533,15034196180),(537,3579051195854425088053),(538,117110270492724),(549,9408852901320436670624),(560,468430991934496847),(576,134155922415812),(585,4021755042524284944400),(591,8523710517),(598,1013431976714641553),(615,963886874261626930),(617,36573806401422976568713257),(623,117661971955765),(627,1013427027905618080),(632,572014332448677958),(637,77078245336349749439611014),(638,9371959417022582866041),(650,68010121097625910757654649),(653,116560446799925),(655,46733606707253),(662,1044888445568688181),(669,53331481927712),(678,123159530176565),(690,116561117970485),(708,123709756711120),(714,436896997912944672),(716,35738154827793),(724,436896996302168104),(728,14832099388),(729,1144031961552691253),(735,21103644531929143198848045331077283846),(738,7248551989),(744,571992890495377449),(745,544994385696464934),(759,69823350890549),(770,69825498636354),(777,8302030245798761529416),(783,200118431744044),(792,1648386740299874350),(794,4685932398172464201781),(809,117660629778493),(834,61026586763311),(837,2007092),(842,14295498804),(854,8781713155605627584564),(887,1769950938648330244),(891,1823994134176776196),(892,1842008532686258180),(897,116561118134333),(913,134152700723252),(916,1819512527466643500),(917,1842030525603495980),(919,14499618272979467206722),(930,3252549),(940,14610298737421724516418),(949,121500061835284),(950,120960574963764),(952,17614096554156082120668584334258864148),(963,1098981675453677620),(965,8523096085),(986,7248289851),(988,140752589668497),(989,118211795779636),(995,959374476796403762),(996,1035946126091026566),(1014,117111142899764),(1027,124805576818740),(1033,2150098845719521151874586942537734),(1052,123709756710964),(1079,2150163217090148449205513728860164),(1082,15101288663),(1087,1035937873579024425),(1111,12885778485),(1115,1153045213960839328),(1119,463922444504809545),(1121,51682885672982),(1125,38085074315869460088864812),(1130,468430990793498671),(1131,1153061709118496958),(1139,314468810313168049529332179006),(1141,14765695109),(1147,123154429902912),(1148,9127592000),(1153,127008023134409),(1154,15101255890),(1155,55313042265356193239851081),(1160,67074571878445),(1171,6510190609),(1172,262470492037476332793191841836),(1174,134155586871497),(1176,33539064520742),(1179,53332018733109),(1181,1044947826982305928),(1183,59927746158624),(1184,4362412049),(1188,963858837386477632),(1190,38387232159450402621153321),(1192,1153045214363558048),(1195,15101255878),(1199,46733808115765),(1205,8188076085),(1207,110511657222289),(1210,1148544912935469256),(1211,8523579452),(1215,571992890495352870),(1220,32989040255012),(1224,14831550515),(1225,414377898989232148),(1233,34088551882790),(1235,144296838723723621971026709771024144056324),(1244,572010484829167686),(1247,76774980764688875326275726),(1254,12953510066),(1258,8523710556),(1262,123709756612801),(1266,3136266277794537988117),(1273,30240126844950),(1280,468430989786751023),(1288,1126026914731540658),(1290,32989040254996),(1291,35737819324436),(1302,15503909071),(1304,4058752127208774099017),(1307,696373),(1313,4685950432362250117182),(1318,8523620405),(1321,572024229798355023),(1323,6752179403060328964128),(1325,1098995421160833093),(1336,14899929301),(1339,1153045212618424485),(1347,8302025743298712887456),(1350,8187977781),(1354,33249297426088228964261943),(1356,3837359656632179826705),(1373,140202833797265),(1376,8523726942),(1383,262463237818372264576912883718),(1386,2040039),(1390,8523522108),(1392,7248511041),(1393,572010485164662857),(1395,1044962122310688903),(1409,4058752127208035786790),(1415,123708951216273),(1421,1153045212618539184),(1425,12953510054),(1426,8523726910),(1438,35737685008401),(1439,468430991934283783),(1449,47832917008403),(1451,9999671349),(1454,106115690905654),(1458,3837386691973973729321),(1460,391843407506776071),(1462,876604),(1472,53332018831392),(1473,4095636594410358423596),(1475,3837386676580274069545),(1492,17114603721),(1496,69823350923296),(1501,13758963876),(1502,50581561843748),(1505,292763115857453076),(1509,129757875970212),(1511,1212561),(1513,8486403093895547002934),(1520,981902380337037398),(1525,50033618231368),(1531,67075914219597),(1532,887284450118410310),(1540,1004420928095387712),(1547,127008023134343),(1552,3837386668332997222436),(1553,123709957939393),(1558,1843348),(1563,463906499438460975),(1567,7181353014),(1568,134155922341997),(1572,8560257636834548449415),(1575,123709353992340),(1576,1153045213558153376),(1583,5704744980),(1587,1044959372659204229),(1594,118209782030471),(1597,2040009),(1598,1035946125218177158),(1599,1187975),(1608,134156258173092),(1615,53332421566496),(1625,8523522113),(1631,3691421716),(1636,127008023060627),(1638,572010484694786101),(1644,17114652870),(1648,53330676531260),(1657,14832099393),(1658,5903624693511411515460),(1673,14430126287),(1675,13490094225),(1686,69825297129527),(1720,633894821650777291323883446432),(1726,53332153114644),(1729,3837314620635906121735),(1744,6510329921),(1755,50583239622709),(1756,5704745013),(1758,3837251556495415623697),(1760,69827176308815),(1765,10737868853),(1766,67076719550524),(1770,1071984270166999175),(1787,2150098843603716459575852614696964),(1791,15101255893),(1795,29140413947945),(1799,38387232159441056772317225),(1804,105007723020320),(1811,127008761307337),(1814,6174449700),(1821,119861063303365),(1824,571987392802971689),(1825,1008923424519667808),(1835,973052910991602402545413726274),(1849,896276805966422054),(1851,8486403099393105141824),(1859,571992890830880815),(1864,8486515702033475068041),(1869,1013430326977495200),(1877,567511831393312814),(1882,17114652807),(1886,6510329873),(1890,1153027620231028896),(1891,1144030860094898229),(1892,572013783632502857),(1903,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611282 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2f4056804f1069 0x8140b2404f802a 0x5aa056c8470182 0x1b74072c49b0aea) (w 0x2b41dc88a112ea 0xc1c046820f1062 0xca2056c0071132 0x6d401082ed02f6)) (q (w 0x1b9c0aa809d071a 0x13c42582f704fe 0x3c00a80ad0046 0x6ac16d4021815a) (w 0xee431a8831065a 0x2f2027c899000e 0x31c2a640ad801e 0x92c45182071066))) (q (q (w 0x78c00e40218042 0x31e0aa86e709ce 0xae36e80e50055 0x42047c08f0209) (w 0x105a072c0210126 0xee2046c015011a 0x2340068895000e 0x4400a815901ca)) (q (w 0x7ba046c02109de 0x29dc08b80990102 0x108c04e827f0dce 0x1a3c18380e5011a) (w 0x54010801109de 0x13bc0498202811b 0x54010808d0022 0x23600380288043)))) (q (q (q (w 0x2245de40998042 0x8429e831d0b8a 0x9f40f740898b82 0x16a40104085810a) (w 0x416172883081cb 0x214a027c04f108d 0xa240068895002e 0x16cc44a4017802a)) (q (w 0x45e0448015001a 0x170414480e5099d 0x170401080610112 0x2072c0150112) (w 0x225442988a10286 0x20ba0a1c015001a 0x3941718827199a 0x1704010855b0112))) (q (q (w 0x170401080890286 0x840448143009e 0x294416404f8b82 0x1c1718111105e) (w 0x45c2ad858b01ca 0x44604485c10042 0xc8404581ab06f9 0x35f44f288c28287)) (q (w 0x20bc0b2c9b90ab6 0x170401081110286 0x45c02780e50112 0x13e072804f020a) (w 0x13a06dc41f01b5 0x1704010808900c2 0x2354121404f802a 0x66411d8a010d0a))))) (q (q (q (q (w 0x76c67a40898512 0x232c3948b530dee 0x2fe404b40e5800e 0x2240a480e50206) (w 0x210c59f8003079a 0x544578e7716ae 0x21bc0c381248113 0x17940018b3f134e)) (q (w 0xc441448c37000e 0x5476f8a17005a 0x4a430985a2812f 0x221c0a485790dba) (w 0x840278089012e 0x2262d4824b115e 0x16a404bc1dd0495 0x2d5c61640898112))) (q (q (w 0x211c046889701cb 0x51c05741058112 0x2261508089020a 0x3fc20184c714b5) (w 0xfa057c0630446 0xf94074838905ee 0x1a240578827020e 0x39dc42183cd011e)) (q (w 0x22400a804f1096 0x4a400c403f811a 0x1b740a48951116e 0x2be049824a8113) (w 0x41a01fc2a1007e 0xbdc04240e9807a 0x13440d980430162 0xa8401f81dd0496)))) (q (q (q (w 0x2340498896807f 0xfc423803f010b 0x24c1b280e28127 0x24e526803f807e) (w 0x209c42180030239 0x17bc001c007109a 0x28449f40b18042 0x20b4050c1b70242)) (q (w 0xc18880b1106e 0xfc00380930042 0x1c6c764872e8007 0xf3431584f1033a) (w 0x20dc5e9882d1582 0x542ad85a9106a 0x25c058c04f000e 0xe1508003007e))) (q (q (w 0x25e02780991095 0x1c00a89070061 0xc01f8097015e 0x6143d640318542) (w 0x51c0d48ebd007a 0x25e2ad804f1646 0x3af401e81850f49 0x241c59181470352)) (q (w 0x25e2ad8015012e 0x25c045807501d1 0xfc01881dd0496 0xc604280038006) (w 0xc40498949011d 0x5f444a40038006 0x223c08e88788063 0x92c20b81590422)))))) (q (q (q (q (q (w 0x1a3c01880b10042 0x13c0018013000e 0x194097403f802a 0x5c219827f05fe) (w 0x225427e883d0496 0x5402780030026 0x5e01f808b07ea 0x17bc2114075949a)) (q (w 0x1a3c03a824b082e 0x5e00a80170006 0xfc03a809d0495 0xc741574017802e) (w 0x9fc0f7816901c2 0x178c02a852d10a6 0xc4000824b0116 0x4c347889509fa))) (q (q (w 0x4e00a804f0006 0x91a018c1651119 0xfe2ad884502ba 0xfc1888dcd0171) (w 0xb0c001804f0062 0xfe009869d002e 0x223c00380a110f1 0x564211820f0622)) (q (w 0x1a3c01f80210496 0xfe0098003002a 0xc02780310041 0x8600980170586) (w 0xdf40d1806504dd 0xc43c808b0136 0x5400b890704fe 0x57c01f80210026)))) (q (q (q (w 0x4e01080130ab6 0x1b9c13f834b1635 0x4c125803f002e 0x4c00184de8027) (w 0x4e04681128007 0x504670813f06e9 0x262450a802d1172 0x3ec0118113061e)) (q (w 0x5e00a800309de 0x130c00b89050229 0x5e00a800309de 0x37fc4244021949a) (w 0x17bc6ff8832805b 0xc010802d0006 0x147c0894017802e 0xda010c89501f6))) (q (q (w 0x8400b85650bde 0xc01184ef002e 0x69c0304017802a 0x8600a80170006) (w 0xb600b81471b95 0x8441981dd002d 0x2a344174017805a 0xb441e869d002e)) (q (w 0x5e00a80030046 0x13c06d84a3019d 0xc00b80150046 0xdfc0968a708043) (w 0x540278061011e 0x88a016c003002e 0xc6001804f1d22 0x424083813b14ad))))) (q (q (q (q (w 0x31f41114037802e 0xc3c01b803f98ea 0xc00b804f1092 0xda032c021005a) (w 0x19401888f9061e 0x1f22016c021005a 0x54010806106a2 0x860168003009e)) (q (w 0xfc016836511ed 0x5c02780210426 0xc2001c02d0006 0xb40aa81090116) (w 0x2f3c3d940038006 0xc3c50a82fb01aa 0x13bc52680fb0226 0x5e00a80030046))) (q (q (w 0x20cc08a85d11091 0x5c00a800309de 0x860758002802f 0xb652682a10a99) (w 0x130c53883310375 0xc12c8e868063 0xf2c6e08404806f 0xdc567892900d2)) (q (w 0x2f0c1d286630a5e 0x257c20d89930602 0xc3c018888b01c2 0x5c1618c3f000e) (w 0x21f4424800309de 0x1532016ca4d005a 0xdc56780471c86 0x212401680d5061e)))) (q (q (q (w 0x30fc0018007149a 0xb627780170586 0xc644a80551b6d 0xde44a80551325) (w 0x130c01fcd130095 0x8c455830f0062 0x54277811301e6 0x11c4094031805a)) (q (w 0x30fc0018007007a 0xc3c06a84ef0586 0x3540a0830f006e 0xb408988ab0062) (w 0x5c00a802309de 0x2a1c0b185a0802f 0xa016c57312ae 0x16c40164031967a))) (q (q (w 0x5c0a4831110ea 0xb46ff8094805b 0xb600b80150046 0xb451b819f1089) (w 0x17a00bc01710ea 0x5402c807b00ae 0x3324012402d8006 0xb462440378106)) (q (w 0xf8c49d402d8bc6 0x36c0168021006e 0x862f180150046 0xc2f5893710f1) (w 0xefc240402d802a 0x15cc48281270ce2 0x64026802d10fa 0x8443f8a2d01e6))))))) (q (q (q (q (q (q (w 0x5400180170bd6 0x240c338892c8043 0x212c016c5af01b6 0x17ac2f380211086) (w 0x5e0018015002e 0x5401181ad0005 0x10ec13c4021805a 0x15f40a8801913aa)) (q (w 0xce4203872b0b06 0xdec52985d3065a 0x37c0108007032a 0x1a740018e41002a) (w 0x7f201bc017028e 0x10ec34484e304f2 0x160c2be81bb1c76 0xdec1968339080e))) (q (q (w 0xc72080df0042 0x29342618017028e 0x11c0a788a2808f 0x432023c017149a) (w 0x10ec0874037806e 0x15cc0dd8ac11116 0xce4203872b0aa6 0x6541bd85d3065a)) (q (w 0x5406f8021000e 0x5c0a380031c82 0xde0238037021a 0x3e471d831d0f8d) (w 0x8420385830afa 0xdec1968017028e 0xc01180371166 0x20f201bc289002a)))) (q (q (q (w 0xdc00a8023149a 0x15cc3738d70808f 0x84023883312ae 0x146c00b8147006e) (w 0x3cc01f4021806e 0xde2618c17007a 0x293404a40218042 0x540118021007f)) (q (w 0x222c37381c28047 0x5c0108023146e 0x273414e82008043 0x5c01081470696) (w 0x86063824a802f 0x212a009c0130029 0x18740b4817f1796 0x2342e281b1070a))) (q (q (w 0xa24526801316d2 0xc45784d1000e 0xa44134013802a 0x92a009c0070026) (w 0x8e00b801301ca 0x1e740a98c7f0089 0x92c01188270062 0x38a009c0170026)) (q (w 0xd9400b8023949a 0x8d44938070808b 0x37dc3c189a30c3e 0x37420082bb0df2) (w 0x14f42e281b101ae 0x2da406f8007197e 0x11e0018289008a 0x110409984f30b21))))) (q (q (q (q (w 0x37dc3c189f30c3e 0x35c06e84010df2 0x32fc29e831d0b8a 0x2da406f8007008e) (w 0x11e02280030512 0x220451882551159 0x183c30888b90542 0x5c0228a4d008e)) (q (w 0x4a40b640218042 0x5c0108012808b 0x11e526824a8043 0x12e00980c7002e) (w 0x4c43348e0701a1 0xf5445f81c9047a 0x92c41888370006 0x5c12a883500ee))) (q (q (w 0x4c150804b107a 0x199c703404d8042 0x4c431480d11462 0x2d7409c86d30322) (w 0x95441a804d0aa6 0x20dc00180770542 0x12c41e86df1062 0x5c010824b0026)) (q (w 0x1340aa8044809b 0x4c025883d0dbe 0x5c26f80138042 0x840008ec68043) (w 0x5c009800d0496 0x4d45604045802a 0x31442fe85530a2a 0x13f443c89dd1846)))) (q (q (q (w 0x1b9c00b8015001a 0x16fc08d80cc8097 0xc740d880d712ee 0xa245b48007197e) (w 0x98c0108001111e 0x11400684fd0006 0x4e00a8013002e 0x162406a8c4f17c1)) (q (w 0x14942a2809f029a 0x12c418e89770232 0x23412580310f52 0x54c45b4021802e) (w 0x228436e87b903d2 0x92c01887a90042 0x4aa010c017011a 0x5c00988470046))) (q (q (w 0x36e444440218042 0x8600b831d0042 0x4a445b81cd0031 0x112c0b640238dba) (w 0x1eb42308492808b 0x235c2a98ebd0b22 0x1b7c1a681c70da2 0x56c05b869b070a)) (q (w 0x14f42e28a4d12d6 0x23401080010026 0x360a026c0170496 0x37406b86f9075a) (w 0x10943ac87710e8a 0x504457853b0b2a 0x1c1b280b5061e 0x5c12580030002)))))) (q (q (q (q (q (w 0x342027c04d0042 0x212c02ac3cd072a 0x56c457804d1796 0x197c2e2861d0802) (w 0x14f4716816912d6 0x8400180170496 0x644068404f809e 0x1b7c1a687ad0272)) (q (w 0x4c3d986891922 0x1340d08a4d009e 0x10040ad831d16da 0x38b40b485c50c3a) (w 0xc00b824b0a7a 0x15401040578042 0x2f2c45940558006 0x16436f81c680b3))) (q (q (w 0x2934027801300ae 0x38b40b485c50c3a 0x10044b5865f00aa 0xc745b6853d02b6) (w 0x13600b824b009a 0x47c1898bb104f1 0x25dc08c8545013e 0x13e18e8003093e)) (q (w 0x13c02ac089016d 0x1340008039070a 0x15e00980150042 0x1884271867b0075) (w 0xc00c8e3b0a92 0x9c02c403b8d12 0xdbc106862304b2 0x4c003832d0296)))) (q (q (q (w 0x40218b6d00ae 0xc010831d009e 0x12c42c4803b161e 0x13402780310f66) (w 0x54c2588022804f 0x13404480268063 0x3dc0358bca804f 0x149447580c71096)) (q (w 0x127c01789770c3a 0x2db40268057000e 0x9c0108003063a 0xe8c3e3403b8d12) (w 0xf3445f84030cd2 0x17e18e802100ae 0x17c02c813d0301 0x42400e80630aa6))) (q (q (w 0x214c02186e702aa 0x13400080130076 0x7601380030042 0x154c3e389910b3d) (w 0x101402f83a3090e 0x1e7c1e6806d0806 0x15c02680031096 0x11201dc31d0042)) (q (w 0xea022c6dd02aa 0x1b74018804500ce 0x4c00b8027003a 0xc026805707ea) (w 0x340278894803b 0x540108001003a 0x225401c8046804f 0x5c0138247001a))))) (q (q (q (q (w 0x84000801d0026 0x3b140ab4031802a 0x2234125834b0dce 0x1c0178a4d028e) (w 0x223c00688950006 0x4c00b8027048e 0x540108001003a 0xa41c240018062)) (q (w 0x21fc52680b704aa 0x134400b80070542 0xc00a80010bd6 0x174406383848027) (w 0xa8443f8067016e 0x5400085eb09a2 0x5c009824b0006 0x9414e80d2803b))) (q (q (w 0x178c0818ae718ce 0x21fc2d780670d12 0x52400e80770542 0xc00a80010bd6) (w 0x7600b80130496 0x38ec74d864912a1 0xf4113801b1baa 0x16bc0a4801d01de)) (q (w 0x178c150868910fe 0x400980170496 0xfa009c003002a 0x6e00a8013001a) (w 0x108c0ac81550095 0x105c27e85d10182 0x5c347801b0496 0x3400180010bd6)))) (q (q (q (w 0x92a00ec0150026 0x2fac34e8bf7076e 0x220444384b702b2 0x179c2f5887b10f2) (w 0x4c00680030002 0x782010c017002a 0x7401c84231282 0x1a3c00180010bd6)) (q (w 0x6c1258013002a 0x1dac2564027802e 0xec406a80190ada 0x389c01380871a2e) (w 0xe421185af0622 0x1a3c00d824b0406 0xc00085e70bd6 0x8400b80150026))) (q (q (w 0x65402d4001803a 0x9c44df4003866a 0xa7c37740138146 0x3f4028870704be) (w 0xb4c1e8828f0192 0x654707862d12fe 0x17ac00382e70c56 0x40f54015866a)) (q (w 0x6e000805c802f 0x417b82f3064d 0x201c15b82bd052e 0x420e868b01e2) (w 0x8ca00ec0010016 0x14144258021865a 0x30240a28127080e 0xf9c1d18a990f3e)))))))) (q (q (q (q (q (q (w 0x211c2f587bb0092 0x13440658851070a 0x9e00082a1003a 0xbe0008cf30155) (w 0x65431681bf0599 0x244422f8b251136 0xc605d83350d3a 0x6401886530011)) (q (w 0x226c44b8839189e 0x741618091005e 0x26000802701e2 0x14140a48021080d) (w 0xdc41c80c51096 0xe1442388490bd6 0x1344013800910a2 0x2600082a1003a))) (q (q (w 0x8616180910c09 0x1400081490d29 0x402002c0090042 0x12004c5770ada) (w 0xd2002c0010016 0x24401440218586 0x44c017c2c3004f 0x1eca018c0010016)) (q (w 0x52404485770026 0x6424d800b0586 0x2282009c0011072 0x7c05e80370112) (w 0xc408a8c4f0026 0x1f4005811301e2 0x82009c0010542 0x8600082a10016)))) (q (q (q (w 0x1e143978eab0265 0x15545c388d50c62 0xcc1e68b030ab2 0x17ac1618091032a) (w 0x187429e86b28063 0x13ec34d816f0cae 0x3ad4076863308e6 0xba42f6897519b2)) (q (w 0x213442980311096 0xa8400582c3005e 0x84000801309de 0x1eca010c005003a) (w 0x2e1c011832d161e 0x17ac00f83cd0292 0x1494570401f8936 0x240a4861d0b42))) (q (q (w 0x134402188b300b2 0x3c462780190936 0x7c04480011072 0x20e40788c4f0032) (w 0xa3442540098002 0x214c2ba80670dba 0x13bc150800b0012 0x20e40788c4f0032)) (q (w 0x4402a80010bd6 0x7400280130042 0x1241bc85008013 0x4e00080bb0986) (w 0x7e0368265017d 0x18c43c28e570b2d 0x17a41618091152a 0x338419983cd193e))))) (q (q (q (q (w 0x50429e8da10ab2 0x2c42888b5062e 0xe0c27d40218002 0x22c466c8eb501da) (w 0x2c07882c30042 0x13bc12588bd110a 0x4c03780010542 0x1400e8009117a)) (q (w 0x3ec679876c800b 0x6c261800105fa 0x407884348013 0x2600280090027) (w 0x13bc00380290495 0x4004800505fa 0xf345088834800f 0x1adc1d1869b0806))) (q (q (w 0x149426382990fda 0x1cc03f8175004a 0x54c081800100c6 0x1c18b89410f3a) (w 0x1dc17e80f10bd6 0x40048005003a 0x10400082d4800f 0x1e000801d000e)) (q (w 0x1c00280131075 0x1e1e28b64800b 0x2752002c21d0009 0x8a40c64009831e) (w 0x22c5dd81ef0032 0x417b841d014e 0x9404081bc8027 0x862f38c20803b)))) (q (q (q (w 0x162c002842b0025 0x30c0048dcc8027 0x1a742c58005108a 0xfec3cf40098002) (w 0x210c00e81a100f2 0xb2c345800b02ee 0x400282f7083a 0x2c08940138026)) (q (w 0x4c00d40238002 0x99c49382788027 0x5a40e989311402 0x6544ea80090432) (w 0x212c0618dcd0bce 0x2c0168845109a 0x1a7400285fd0b16 0x2e02012c0230002))) (q (q (w 0x155c06c82b50f16 0x29457189d50246 0x2114421884d0186 0x2c002869d0b16) (w 0x4c17e80250002 0x6c00080910046 0x2c4284013804e 0x401380130037)) (q (w 0x178c20e80088027 0x3442984ef048e 0x2600080050016 0x275442583a31881) (w 0x1a2c00485e709aa 0x12dc0068853048e 0x2c2c588450166 0x4c000800509de)))))) (q (q (q (q (q (w 0x4013801b004e 0x16643d34009843a 0x1c0c0f782570502 0xbdc0bb801d00f2) (w 0x21142e0868b083a 0x4e00080050016 0x179c19a894d11cd 0x223c04881370026)) (q (w 0x1400588450012 0x1c0c02940138002 0x224c09b8013066a 0x222c005884507ae) (w 0x240488005111e 0x415c40138002 0x8e00082be8037 0xa62012c00101cd))) (q (q (w 0x434540278002 0xb600082968053 0x1e1a017c0010305 0x439140318002) (w 0xd6000835c8067 0xba201bc0010d59 0x420e40398002 0x2e000800a8077)) (q (w 0x5da01ec001032d 0x417e403f8002 0x600082c08083 0x42a021c0031151) (w 0xb400d82ff0076 0x7403c81ef031a 0xec2e08029007e 0x45200dc01305ee)))) (q (q (q (w 0x212463d88a90086 0x5408a401d8016 0x22a200ac87d114a 0x212400e8015043a) (w 0x6c004824b0022 0x5244b740158016 0x9400189410f66 0x10543148e728007)) (q (w 0x75412b80630cae 0xbfc01181690042 0x150c4ea86b70c3a 0x179c00181130d3a) (w 0x12ac277800b032a 0x22f2001c025004e 0xc428801d9966 0xa40b385fd02c2))) (q (q (w 0x255a001c3d70016 0xc5c35b865f000e 0x5ca003c5e70a86 0x15cc1e284d30292) (w 0x1704003884312ae 0x32cc42840078016 0xf5c00180070016 0x1ec41328dbc8043)) (q (w 0x17a401088bd1576 0xc0038851110a 0xe005819507ae 0x18ac4bf8911037d) (w 0x1a7419a82e70c5a 0x174c0ac84fd0846 0x1e0ca868f001a 0x861eb8ba91179))))) (q (q (q (q (w 0x15e43dc801f03c1 0xf5c44288bd0dba 0x1c6598021000a 0x5400180050016) (w 0x108a003c0130036 0x54001800707ae 0x6c00980050016 0x5c11880f48007)) (q (w 0x18843da80191706 0x18a423680370c3a 0x1a745928d2d1222 0x22a44248115066a) (w 0x16bc01c800b145a 0x228c125801115aa 0xc00480050052 0xcd44568a42800f))) (q (q (w 0xc0038091001e 0x4c0ac8003015a 0x3c4254011800e 0x1c00580030022) (w 0x13f43298adc801f 0x3c002800b001a 0x3e003801302b2 0xf5c2f6802b0039)) (q (w 0xf5c00188b10026 0xf5c428800f000e 0xe003800b001e 0xc0028cb3105d) (w 0x20ea003c0030082 0x1c41e800d07ae 0x2400280031066 0x1400588448007)))) (q (w 0x418b8e18800b 0x60028003007a 0x35401882ff18bd 0xd40548033005e) (w 0x180290002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h108 h114 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R (R Z1840 u44 44) u164 164),(R u114 Z2687 114)⟩,⟨⟨(R u76 Z181 76),Z4108,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1501,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3359⟩,⟨(R u114 Z925 114),Z1646,Z2425,Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u79 Z334 79),Z4132,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2048,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u14 Z687 14),Z1527,(R u101 Z2322 101),Z3517⟩,⟨Z962,(R u101 (R u65 Z1704 65) 101),(R Z2483 u108 108),Z3904⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2858⟩,⟨Z406,(R Z1340 u92 92),Z2086,Z3231⟩,⟨(R u14 Z793 14),(R Z1579 u15 15),(R u14 Z2347 14),Z3632⟩,⟨Z990,(R u114 Z1758 114),Z2594,Z3987⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4085,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1194,(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨(R u14 Z478 14),(R u21 Z1449 21),Z2152,Z3300⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1599 79),Z2399,Z3690⟩,⟨Z1022,Z1797,(R Z2646 u123 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),Z1845,(R u120 Z2692 120)⟩,⟨⟨Z186,Z4114,Z186,Z186⟩,(R u57 Z1239 57),Z2016,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u62 Z1507 62),(R u37 Z2278 37),Z3425⟩,⟨Z930,(R Z1655 u92 92),Z2429,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),(R u101 Z1890 101),Z2806⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨(R u79 Z753 79),(R (R Z1551 u78 78) u126 126),(R u62 Z2332 62),Z3524⟩,⟨Z970,Z1727,(R Z2487 u108 108),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u37 Z1913 37),(R u120 Z2893 120)⟩,⟨(R u1 Z420 1),Z1355,(R u121 Z2102 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1584,Z2366,Z3641⟩,⟨Z996,Z1771,Z2613,Z3991⟩⟩,⟨⟨⟨Z151,Z4091,Z151,Z151⟩,Z1213,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R u76 Z489 76),(R u21 Z1462 21),(R Z2167 u108 108),(R Z3313 u126 126)⟩,⟨Z883,Z1609,Z2409,Z3752⟩,⟨Z1038,Z1808,Z2657,Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z1867,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1251 57),Z2029,(R (R Z3099 u108 108) u123 123)⟩,⟨(R u79 Z657 79),(R u62 Z1513 62),(R Z2299 u173 173),Z3489⟩,⟨Z943,Z1659,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨⟨Z373,Z4151,Z373,Z373⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2057 120),(R u62 Z3178 62)⟩,⟨(R u79 (R Z771 u75 75) 79),Z1557,(R u62 (R u14 Z2339 14) 62),Z3560⟩,⟨Z981,(R u114 Z1750 114),(R u114 Z2583 114),Z3915⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),(R u101 Z1936 101),(R u120 Z2903 120)⟩,⟨(R u65 Z450 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R Z3260 u123 123)⟩,⟨(R u76 Z820 76),Z1588,(R (R Z2381 u78 78) u126 126),Z3647⟩,⟨(R (R Z1010 u28 28) u148 148),Z1775,(R (R Z2619 u59 59) u179 179),Z3995⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4097,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1218 120),(R Z1983 u167 167),(R u121 Z2933 121)⟩,⟨(R u76 Z501 76),(R u85 Z1481 85),Z2183,Z3321⟩,⟨Z900,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2414,Z3757⟩,⟨(R u21 Z1044 21),Z1814,(R u114 Z2676 114),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z292,Z4126,Z292,Z292⟩,(R u121 Z1271 121),(R u120 Z2043 120),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨(R u14 Z677 14),(R u14 Z1517 14),(R u101 Z2311 101),Z3496⟩,⟨Z954,(R u37 (R u1 Z1678 1) 37),Z2463,Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120)⟩,⟨⟨Z401,Z4160,Z401,Z401⟩,(R Z1336 u92 92),(R u57 Z2070 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u79 (R Z776 u75 75) 79),Z1566,(R u62 Z2343 62),Z3610⟩,⟨Z985,(R u114 Z1754 114),(R u114 Z2590 114),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R u101 Z1940 101),(R u120 Z2909 120)⟩,⟨(R u14 Z466 14),(R (R (R Z1391 u75 75) u92 92) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1595 79),Z2387,Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),Z1787,(R Z2641 u123 123),Z3999⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4103,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1223 120),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z532,(R u85 Z1490 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨Z921,Z1636,(R u79 Z2418 79),Z3773⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1821,Z2683,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R (R Z1842 u44 44) u164 164),(R u114 Z2688 114)⟩,⟨⟨(R u76 Z182 76),Z4109,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u14 Z1503 14),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3372⟩,⟨(R u114 Z927 114),Z1647,(R u79 Z2426 79),Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u37 Z1885 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1294,(R u120 Z2049 120),(R u57 Z3117 57)⟩,⟨(R u14 Z688 14),Z1537,Z2325,Z3519⟩,⟨Z967,Z1712,(R Z2484 u108 108),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1154 u151 151),(R u37 Z1910 37),(R u120 Z2887 120)⟩,⟨(R u1 Z408 1),Z1341,(R u121 Z2093 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1580,(R u62 (R u14 Z2348 14) 62),Z3633⟩,⟨Z992,Z1760,Z2600,Z3988⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,Z1196,(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z479,(R u21 Z1452 21),(R Z2164 u108 108),(R u120 Z3307 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1601,(R Z2404 u15 15),Z3694⟩,⟨Z1025,Z1799,Z2647,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4033,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1847,Z2700⟩,⟨⟨(R u76 Z187 76),Z4115,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1242 57),Z2020,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u62 (R u14 Z1510 14) 62),(R u37 Z2284 37),Z3427⟩,⟨Z936,Z1656,Z2435,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u101 Z1891 101),Z2823⟩,⟨⟨Z369,Z4140,Z369,Z369⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u121 Z3150 121)⟩,⟨(R u79 Z758 79),(R (R Z1552 u78 78) u126 126),(R u14 Z2333 14),Z3525⟩,⟨Z971,(R Z1735 u50 50),Z2488,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u120 Z2894 120)⟩,⟨(R u65 Z437 65),Z1358,(R u121 Z2106 121),Z3247⟩,⟨(R u79 Z811 79),(R u79 Z1585 79),(R (R Z2378 u78 78) u126 126),Z3642⟩,⟨Z1001,Z1772,(R (R Z2615 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,(R u120 Z1215 120),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z495,(R Z1470 u157 157),Z2168,Z3317⟩,⟨Z894,Z1614,Z2411,Z3754⟩,⟨(R Z1039 u92 92),Z1809,Z2667,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R Z1868 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z285,Z4121,Z285,Z285⟩,Z1256,(R Z2034 u56 56),(R (R Z3100 u92 92) u123 123)⟩,⟨(R u79 Z660 79),(R u14 Z1514 14),(R u101 Z2304 101),Z3491⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨⟨(R Z374 u136 136),Z4153,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1322,Z2059,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R Z772 u75 75) 79),Z1558,Z2340,Z3606⟩,⟨Z982,Z1751,(R u114 Z2586 114),Z3917⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R u120 Z2906 120)⟩,⟨(R Z455 u75 75),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2135,(R Z3262 u123 123)⟩,⟨(R u76 Z821 76),(R u79 Z1589 79),Z2382,Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),Z1782,(R (R Z2620 u59 59) u179 179),Z3996⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4098,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1219,(R u101 Z1985 101),(R u121 Z2934 121)⟩,⟨Z505,(R u85 Z1482 85),Z2188,Z3322⟩,⟨(R Z906 u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3765⟩,⟨(R u21 Z1046 21),Z1817,(R u114 Z2677 114),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4127,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1274 121),(R u120 Z2045 120),Z3105⟩,⟨(R u14 Z678 14),(R u62 Z1518 62),(R u101 Z2316 101),Z3500⟩,⟨Z956,(R u101 (R u65 Z1692 65) 101),Z2475,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),Z1905,(R u120 Z2841 120)⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,(R Z1337 u92 92),(R u57 Z2074 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z777,Z1571,(R u14 Z2344 14),Z3611⟩,⟨Z986,(R u114 Z1755 114),(R u114 Z2591 114),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1188,(R u101 Z1941 101),(R u120 Z2910 120)⟩,⟨Z469,(R (R (R Z1392 u75 75) u92 92) u123 123),(R (R Z2142 u58 58) u170 170),Z3297⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1596 79),Z2388,Z3668⟩,⟨Z1016,Z1788,(R Z2642 u123 123),Z4000⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4104,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1493 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u114 Z922 114),Z1640,Z2420,Z3774⟩,⟨(R u85 Z1060 85),Z1822,(R u120 (R u114 Z2684 114) 120),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R (R Z1843 u44 44) u164 164),(R u114 Z2689 114)⟩,⟨⟨(R u76 Z184 76),Z4111,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1229,(R u101 Z2000 101),(R u121 Z2975 121)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R u62 Z1504 62),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3417⟩,⟨(R u114 Z928 114),(R Z1653 u92 92),(R u79 Z2427 79),Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R u79 Z344 79),Z4135,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1296,(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨(R u14 Z690 14),(R (R Z1549 u78 78) u126 126),Z2329,Z3521⟩,⟨Z968,Z1723,Z2485,Z3906⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R u85 Z1156 85),(R u37 Z1911 37),(R u120 Z2888 120)⟩,⟨(R u1 Z414 1),Z1352,(R u121 Z2096 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1582 79),(R u62 (R u14 Z2349 14) 62),Z3635⟩,⟨Z993,Z1765,Z2606,Z3989⟩⟩,⟨⟨⟨Z147,Z4089,Z147,Z147⟩,Z1199,(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨(R Z483 u12 12),(R u21 Z1458 21),(R Z2165 u108 108),(R u120 Z3308 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1606,(R Z2406 u15 15),Z3701⟩,⟨(R Z1036 u92 92),Z1800,Z2655,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4034,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R Z1865 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z190,Z4117,Z190,Z190⟩,(R u57 Z1245 57),Z2022,(R u121 Z2982 121)⟩,⟨Z618,Z1511,(R u37 Z2287 37),Z3430⟩,⟨Z941,(R Z1657 u92 92),Z2437,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u101 Z1892 101),Z2824⟩,⟨⟨Z370,Z4148,Z370,Z370⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,(R Z3155 u126 126)⟩,⟨(R u79 Z760 79),Z1553,(R u62 Z2335 62),Z3545⟩,⟨Z972,(R Z1737 u50 50),(R Z2511 u50 50),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u101 Z1933 101),(R u120 Z2895 120)⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R Z3258 u123 123)⟩,⟨(R u79 Z812 79),Z1586,(R (R Z2379 u78 78) u126 126),Z3644⟩,⟨Z1002,Z1773,(R (R Z2616 u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,Z1216,(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨(R u76 Z499 76),(R u85 Z1475 85),(R Z2169 u108 108),Z3318⟩,⟨Z895,Z1620,(R u79 Z2412 79),Z3755⟩,⟨(R Z1040 u92 92),Z1811,(R u120 (R u114 Z2674 114) 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z1869 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z286,Z4123,Z286,Z286⟩,(R u121 Z1265 121),(R Z2035 u56 56),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 Z1515 62),(R u101 Z2307 101),Z3493⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,Z1334,Z2064,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R Z773 u75 75) 79),Z1560,(R u62 Z2341 62),Z3608⟩,⟨Z983,(R u114 Z1752 114),(R u114 Z2588 114),Z3981⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R u120 Z2907 120)⟩,⟨Z459,(R (R Z1389 u92 92) u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3263 u123 123)⟩,⟨(R u76 Z822 76),(R u79 Z1591 79),Z2383,Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),Z1784,Z2630,Z3997⟩⟩,⟨⟨⟨Z173,Z4101,Z173,Z173⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨(R Z510 u78 78),(R u85 Z1487 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z908 u50 50),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2416,Z3767⟩,⟨(R u21 Z1049 21),Z1818,(R u120 Z2679 120),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u37 Z1875 37),Z2753⟩,⟨⟨(R u79 Z331 79),Z4128,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1277 121),Z2046,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u14 Z683 14),(R u62 (R u14 Z1519 14) 62),(R u101 Z2317 101),Z3505⟩,⟨Z957,(R u101 (R u65 Z1698 65) 101),Z2476,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R u37 Z1906 37),Z2849⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,(R Z1338 u92 92),(R u57 Z2076 57),Z3211⟩,⟨(R u14 Z791 14),(R Z1574 u15 15),(R u62 (R u14 Z2345 14) 62),Z3612⟩,⟨Z988,Z1756,(R u114 Z2592 114),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z1957,(R u120 Z2911 120)⟩,⟨(R u14 Z476 14),(R (R Z1393 u75 75) u123 123),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1597,Z2390,Z3670⟩,⟨Z1018,Z1791,(R Z2644 u123 123),Z4003⟩⟩,⟨⟨⟨Z177,Z4105,Z177,Z177⟩,Z1225,(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨(R (R Z534 u12 12) u15 15),Z1496,Z2207,Z3351⟩,⟨Z923,Z1641,(R u79 Z2421 79),Z3810⟩,⟨(R u85 Z1061 85),Z1831,(R u120 (R u114 Z2685 114) 120),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4029,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),(R (R Z1844 u44 44) u164 164),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z185 76),Z4113,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1235,Z2011,(R u121 Z2976 121)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u14 Z1506 14),(R (R Z2222 u75 75) u123 123),Z3424⟩,⟨(R u114 Z929 114),(R Z1654 u92 92),(R u79 Z2428 79),Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4050,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u101 Z1889 101),(R u114 Z2798 114)⟩,⟨⟨(R Z349 u69 69),Z4136,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2052,(R u121 Z3143 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1550 u78 78) u126 126),Z2330,Z3522⟩,⟨Z969,Z1725,(R Z2486 u108 108),Z3907⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u85 Z1157 85),(R u37 Z1912 37),(R u120 Z2890 120)⟩,⟨(R u1 Z415 1),Z1353,(R u121 Z2100 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1583,Z2356,Z3639⟩,⟨Z995,Z1770,Z2607,Z3990⟩⟩,⟨⟨⟨Z148,Z4090,Z148,Z148⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R u76 Z488 76),(R u21 Z1461 21),(R Z2166 u108 108),(R u120 Z3310 120)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1608,(R Z2408 u15 15),Z3703⟩,⟨(R Z1037 u92 92),Z1801,Z2656,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),(R Z1866 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,(R u57 Z1248 57),Z2026,Z3052⟩,⟨(R u79 Z656 79),(R u14 Z1512 14),(R u37 Z2290 37),Z3488⟩,⟨Z942,(R Z1658 u92 92),Z2444,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨⟨Z372,Z4149,Z372,Z372⟩,(R (R Z1313 u58 58) u154 154),(R u120 Z2056 120),(R u62 Z3166 62)⟩,⟨(R u79 Z765 79),Z1554,(R u14 Z2336 14),Z3559⟩,⟨Z980,Z1749,(R u121 (R u114 Z2516 114) 121),Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u101 Z1934 101),(R u120 Z2899 120)⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2112,(R Z3259 u123 123)⟩,⟨(R u79 Z813 79),(R u79 Z1587 79),(R (R Z2380 u78 78) u126 126),Z3645⟩,⟨Z1005,Z1774,(R (R Z2618 u59 59) u179 179),Z3994⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4094,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1217 120),(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨(R u76 Z500 76),(R u85 Z1478 85),Z2170,Z3319⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3756⟩,⟨(R Z1041 u92 92),Z1813,(R u114 Z2675 114),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R Z1870 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,(R u121 Z1268 121),Z2042,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨(R u14 Z674 14),(R u62 (R u14 Z1516 14) 62),(R u101 Z2310 101),Z3495⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨Z400,Z4157,Z400,Z400⟩,(R Z1335 u92 92),(R u57 Z2067 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R Z775 u75 75) 79),Z1562,(R u14 Z2342 14),Z3609⟩,⟨Z984,Z1753,(R u114 Z2589 114),Z3982⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u101 Z1939 101),(R u120 Z2908 120)⟩,⟨(R u14 Z465 14),(R (R (R Z1390 u75 75) u92 92) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3295 120)⟩,⟨Z830,Z1592,Z2385,Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),Z1785,Z2639,Z3998⟩⟩,⟨⟨⟨Z174,Z4102,Z174,Z174⟩,Z1222,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨Z528,(R u85 Z1488 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z920,Z1634,(R u79 Z2417 79),Z3769⟩,⟨(R u21 Z1057 21),Z1819,(R u120 Z2680 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u37 Z1878 37),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,(R u121 Z1280 121),(R u120 Z2047 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u14 Z684 14),(R u62 (R u14 Z1520 14) 62),(R u101 Z2320 101),Z3506⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),(R Z2482 u108 108),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R u37 Z1907 37),Z2850⟩,⟨Z405,Z1339,(R u57 Z2080 57),Z3227⟩,⟨(R u14 Z792 14),(R Z1577 u15 15),(R u62 Z2346 62),Z3613⟩,⟨Z989,(R u114 Z1757 114),(R u114 Z2593 114),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1193,Z1958,(R u57 Z2923 57)⟩,⟨(R u14 Z477 14),Z1447,Z2150,(R u120 Z3299 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1598 79),Z2394,Z3689⟩,⟨Z1021,Z1796,(R Z2645 u123 123),Z4004⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4107,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨(R u76 Z602 76),Z1500,(R (R Z2217 u108 108) u123 123),Z3357⟩,⟨(R u114 Z924 114),Z1642,(R u79 Z2424 79),Z3813⟩,⟨(R u85 Z1062 85),(R (R Z1839 u44 44) u164 164),(R u120 (R u114 Z2686 114) 120),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
