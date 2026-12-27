import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s1885731 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040714383) (lf 3277079) (lf 57349)) (node (lf 1253401) (lf 123709890978005) (lf 1179664) (lf 1253401)) (node (lf 1450033) (lf 16712016103) (lf 1450033) (lf 1450033)) (node (lf 2089151) (lf 16443416757) (lf 2089151) (lf 2089151))) (node (node (lf 2751537159) (lf 745555) (lf 3162411) (lf 2751537159)) (node (lf 158331889188880) (lf 8523604047) (lf 1490998) (lf 158331889188880)) (node (lf 11289668611578937106450) (lf 62129856897103) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 6912860231) (lf 8523833435) (lf 6912860231) (lf 6912860231))) (node (node (lf 2951623176328392572936) (lf 5570617367) (lf 3195211) (lf 2951623176328392572936)) (node (lf 10847144907794660253702) (lf 123709958095056) (lf 123157382692916) (lf 10847144907794660253702)) (node (lf 30239992635415) (lf 4169459615997977296944) (lf 30239992635415) (lf 30239992635415)) (node (lf 181425459019852) (lf 1139548161054572732) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 10182981044251920580612) (lf 8255152219) (lf 3309923) (lf 10182981044251920580612)) (node (lf 483375) (lf 495453140528185382) (lf 139654889193596) (lf 483375)) (node (lf 68723570810925) (lf 2023669) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376005711) (lf 3187075) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 4630585349) (lf 6510223437) (lf 3211553) (lf 4630585349)) (node (lf 17593863946248) (lf 139103322218709) (lf 139647641436176) (lf 17593863946248)) (node (lf 62125695672361) (lf 16175145129) (lf 62125695672361) (lf 62125695672361)) (node (lf 1556668) (lf 17114783975) (lf 1556668) (lf 1556668))) (node (node (lf 22541666230281) (lf 1744981) (lf 3309867) (lf 22541666230281)) (node (lf 29139809902597) (lf 17114587355) (lf 1966192) (lf 29139809902597)) (node (lf 33538661720085) (lf 69826438291503) (lf 33538661720085) (lf 33538661720085)) (node (lf 6912860231) (lf 17114833147) (lf 6912860231) (lf 6912860231))) (node (node (lf 5570207763) (lf 5503500310) (lf 3342667) (lf 5570207763)) (node (lf 26940786663433) (lf 15906709701) (lf 139650057355316) (lf 26940786663433)) (node (lf 30239925518358) (lf 132507057856721) (lf 30239925518358) (lf 30239925518358)) (node (lf 5436448837) (lf 69827243532351) (lf 5436448837) (lf 5436448837))) (node (node (lf 14295670933) (lf 14967087323) (lf 3309933) (lf 14295670933)) (node (lf 7315267629) (lf 135255501365446) (lf 7315267629) (lf 7315267629)) (node (lf 16980091061) (lf 2023635) (lf 16980091061) (lf 16980091061)) (node (lf 5302181903) (lf 3252619) (lf 5302181903) (lf 5302181903)))) (node (node (node (lf 1543577607) (lf 7583965201) (lf 3178789) (lf 1543577607)) (node (lf 118757524684948) (lf 16980353237) (lf 100065759117336) (lf 118757524684948)) (node (lf 16174686377) (lf 68727060930637) (lf 16174686377) (lf 16174686377)) (node (lf 1613893) (lf 136905708437736) (lf 1613893) (lf 1613893))) (node (node (lf 79790579942186610048679940) (lf 46734747664404) (lf 3178813) (lf 79790579942186610048679940)) (node (lf 25841275035655) (lf 53332690051105) (lf 98967321215016) (lf 25841275035655)) (node (lf 32988905898004) (lf 140203907735783) (lf 32988905898004) (lf 32988905898004)) (node (lf 4765294601) (lf 68727731888189) (lf 4765294601) (lf 4765294601))) (node (node (lf 29138736029715) (lf 136903762026649) (lf 3277149) (lf 29138736029715)) (node (lf 468400752277372936) (lf 16376496324) (lf 138550679928886) (lf 468400752277372936)) (node (lf 16510279830) (lf 1085497268139327664) (lf 16510279830) (lf 16510279830)) (node (lf 7315497029) (lf 69827176415294) (lf 7315497029) (lf 7315497029))) (node (node (lf 30238247673863) (lf 68725987057755) (lf 3285391) (lf 30238247673863)) (node (lf 4228259887) (lf 7584161895) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705591) (lf 2040053) (lf 69823216705591) (lf 69823216705591)) (node (lf 4058707078566841466894) (lf 3350935) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 4765048839) (lf 132506252353681) (lf 3211559) (lf 4765048839)) (node (lf 120958896783508) (lf 6510338127) (lf 138548666662936) (lf 120958896783508)) (node (lf 3959857203) (lf 16980517101) (lf 3959857203) (lf 3959857203)) (node (lf 14295867589) (lf 2056315) (lf 14295867589) (lf 14295867589))) (node (node (lf 1216014783430647814) (lf 9003002017000365523092) (lf 3326271) (lf 1216014783430647814)) (node (lf 56628540203047) (lf 53332622835744) (lf 131952670539816) (lf 56628540203047)) (node (lf 16376045716) (lf 139654084813006) (lf 16376045716) (lf 16376045716)) (node (lf 57179973926920) (lf 68727664771132) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 46730922074117) (lf 136354006204568) (lf 3318163) (lf 46730922074117)) (node (lf 127555161366664) (lf 56631493189671) (lf 138553498501216) (lf 127555161366664)) (node (lf 4228341787) (lf 811091) (lf 4228341787) (lf 4228341787)) (node (lf 14832738501) (lf 1148555359906676926) (lf 14832738501) (lf 14832738501))) (node (node (lf 3691175943) (lf 68725987057741) (lf 3187075) (lf 3691175943)) (node (lf 7449468967) (lf 66528037642281) (lf 7449468967) (lf 7449468967)) (node (lf 1432213954964701230) (lf 16980549845) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14966972615) (lf 3244303) (lf 14966972615) (lf 14966972615))))) (node (node (node (node (lf 155653) (lf 1712209) (lf 3195163) (lf 155653)) (node (lf 13745439023113) (lf 14832853205) (lf 98965710602256) (lf 13745439023113)) (node (lf 26941189333009) (lf 15638257833) (lf 26941189333009) (lf 26941189333009)) (node (lf 17114325175) (lf 17114800375) (lf 17114325175) (lf 17114325175))) (node (node (lf 22541666164741) (lf 679955) (lf 3195179) (lf 22541666164741)) (node (lf 158336117121048) (lf 12913288357932669026382) (lf 1736788) (lf 158336117121048)) (node (lf 1482805) (lf 69826572574799) (lf 1482805) (lf 1482805)) (node (lf 843847) (lf 8523833403) (lf 843847) (lf 843847))) (node (node (lf 2951695233922430500872) (lf 6375923735) (lf 3244363) (lf 2951695233922430500872)) (node (lf 10847144912193109417990) (lf 123709958062288) (lf 126455917625396) (lf 10847144912193109417990)) (node (lf 34638307581975) (lf 508967238012370992) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794253) (lf 1139548160517701820) (lf 1794253) (lf 1794253))) (node (node (lf 12147957909) (lf 6376087635) (lf 3342691) (lf 12147957909)) (node (lf 163831125229612) (lf 1108016365787996358) (lf 163831125229612) (lf 163831125229612)) (node (lf 1423171021246464044) (lf 2056437) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 7449747535) (lf 3195139) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 2483200005) (lf 7583965261) (lf 3244321) (lf 2483200005)) (node (lf 17593863929864) (lf 15101305045) (lf 1245208) (lf 17593863929864)) (node (lf 62125695639569) (lf 16712016041) (lf 62125695639569) (lf 62125695639569)) (node (lf 12752224432) (lf 17114783927) (lf 12752224432) (lf 12752224432))) (node (node (lf 1677860873) (lf 51132995510293) (lf 3326251) (lf 1677860873)) (node (lf 1315075283132653572) (lf 17114587343) (lf 2031736) (lf 1315075283132653572)) (node (lf 32988906012708) (lf 13503521126143398363182) (lf 32988906012708) (lf 32988906012708)) (node (lf 6912794631) (lf 16980599003) (lf 6912794631) (lf 6912794631))) (node (node (lf 3422740499) (lf 6308806678) (lf 3211601) (lf 3422740499)) (node (lf 26940786647049) (lf 134156258181316) (lf 123157516910646) (lf 26940786647049)) (node (lf 12752183446) (lf 132507057856689) (lf 12752183446) (lf 12752183446)) (node (lf 6241787981) (lf 69826438225983) (lf 6241787981) (lf 6241787981))) (node (node (lf 1237015) (lf 9224371956933029675162) (lf 3342701) (lf 1237015)) (node (lf 4094009381) (lf 135255904018630) (lf 4094009381) (lf 4094009381)) (node (lf 2072765) (lf 2056403) (lf 2072765) (lf 2072765)) (node (lf 7449862223) (lf 3260675) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 4764803079) (lf 101553901350691461298487312) (lf 3227941) (lf 4764803079)) (node (lf 118757524668552) (lf 1826911) (lf 123155503644696) (lf 118757524668552)) (node (lf 132503030800529) (lf 68727060930605) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704884293) (lf 136905708437720) (lf 5704884293) (lf 5704884293))) (node (node (lf 92919001391241) (lf 9003002018649834406084) (lf 3244349) (lf 92919001391241)) (node (lf 56628003282983) (lf 53332555735073) (lf 100066832859176) (lf 56628003282983)) (node (lf 12617949332) (lf 140203907735759) (lf 12617949332) (lf 12617949332)) (node (lf 57179973926980) (lf 68726792364093) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 46730922074131) (lf 136904298930329) (lf 3342685) (lf 46730922074131)) (node (lf 468400752277356552) (lf 1892455) (lf 139650191573046) (lf 468400752277356552)) (node (lf 4228358203) (lf 1007715) (lf 4228358203) (lf 4228358203)) (node (lf 7315628109) (lf 69826371108926) (lf 7315628109) (lf 7315628109))) (node (node (lf 1677910023) (lf 68725718605909) (lf 3309935) (lf 1677910023)) (node (lf 7449485359) (lf 8121032807) (lf 7449485359) (lf 7449485359)) (node (lf 69823216672815) (lf 16712114389) (lf 69823216672815) (lf 69823216672815)) (node (lf 14027448519) (lf 3178761) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1122313) (lf 1080978823360118928) (lf 3227943) (lf 1122313)) (node (lf 120958896734348) (lf 8523620447) (lf 139648178307096) (lf 120958896734348)) (node (lf 3557187603) (lf 138554573168844) (lf 3557187603) (lf 3557187603)) (node (lf 14228750533) (lf 8523849851) (lf 14228750533) (lf 14228750533))) (node (node (lf 13892722831) (lf 9003002018649834291348) (lf 3350935) (lf 13892722831)) (node (lf 56628003266567) (lf 53332488618016) (lf 138549740404776) (lf 56628003266567)) (node (lf 134153036538004) (lf 1974385) (lf 134153036538004) (lf 134153036538004)) (node (lf 57179973910536) (lf 68726725247036) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 46732801155093) (lf 136354476007576) (lf 3342687) (lf 46732801155093)) (node (lf 15570641032) (lf 61029808136231) (lf 139653010145376) (lf 15570641032)) (node (lf 8254906427) (lf 811059) (lf 8254906427) (lf 8254906427)) (node (lf 15906480325) (lf 1148553160883421374) (lf 15906480325) (lf 15906480325))) (node (node (lf 10256632912558071889926) (lf 68725718556749) (lf 3219847) (lf 10256632912558071889926)) (node (lf 4228243471) (lf 7584161833) (lf 4228243471) (lf 4228243471)) (node (lf 1432213954964668462) (lf 16980549813) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 16040714439) (lf 3293455) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 141838207991812) (lf 6510223439) (lf 3326235) (lf 141838207991812)) (node (lf 17593863946260) (lf 16980353243) (lf 126453501706256) (lf 17593863946260)) (node (lf 62125695688745) (lf 136904835915945) (lf 62125695688745) (lf 62125695688745)) (node (lf 12752224432) (lf 16712130791) (lf 12752224432) (lf 12752224432))) (node (node (lf 1677795333) (lf 14698586323) (lf 3244331) (lf 1677795333)) (node (lf 158336117121040) (lf 15101321423) (lf 1835104) (lf 158336117121040)) (node (lf 33538661834773) (lf 69826572574767) (lf 33538661834773) (lf 33538661834773)) (node (lf 581639) (lf 8255135803) (lf 581639) (lf 581639))) (node (node (lf 2951695242168969052172) (lf 6308905030) (lf 3260747) (lf 2951695242168969052172)) (node (lf 1384489) (lf 123709823844560) (lf 131953475846196) (lf 1384489)) (node (lf 34088551858214) (lf 508966138500743216) (lf 34088551858214) (lf 34088551858214)) (node (lf 1794255) (lf 9335178535360133824700) (lf 1794255) (lf 1794255))) (node (node (lf 14295441557) (lf 8255168603) (lf 3178861) (lf 14295441557)) (node (lf 3288703013) (lf 135255904026855) (lf 3288703013) (lf 3288703013)) (node (lf 1423205656064114732) (lf 2007251) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6375989319) (lf 3219847) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 4630683653) (lf 7584096337) (lf 3293473) (lf 4630683653)) (node (lf 84122707067016) (lf 139103322218701) (lf 92369177608216) (lf 84122707067016)) (node (lf 11216124826914795126800) (lf 1117024664621465768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1556656) (lf 16577781943) (lf 1556656) (lf 1556656))) (node (node (lf 2751602697) (lf 50583239802948) (lf 3244337) (lf 2751602697)) (node (lf 1315079681447600132) (lf 1843297) (lf 2064508) (lf 1315079681447600132)) (node (lf 32988906012692) (lf 13503584177088541343790) (lf 32988906012692) (lf 32988906012692)) (node (lf 1687751) (lf 17114816731) (lf 1687751) (lf 1687751))) (node (node (lf 3025491222364862709779) (lf 136904298930389) (lf 3178845) (lf 3025491222364862709779)) (node (lf 468400752277372964) (lf 16376496360) (lf 126456051843126) (lf 468400752277372964)) (node (lf 16510337207) (lf 1085498367919587504) (lf 16510337207) (lf 16510337207)) (node (lf 7315529805) (lf 69827176546398) (lf 7315529805) (lf 7315529805))) (node (node (lf 30238247673875) (lf 1810525) (lf 3211631) (lf 30238247673875)) (node (lf 7315234853) (lf 1908841) (lf 7315234853) (lf 7315234853)) (node (lf 16980091061) (lf 137455464251602) (lf 16980091061) (lf 16980091061)) (node (lf 6375989263) (lf 3293443) (lf 6375989263) (lf 6375989263)))) (node (node (node (lf 2617434119) (lf 132506252353743) (lf 3309861) (lf 2617434119)) (node (lf 155037179789339) (lf 6510338139) (lf 126454038577176) (lf 155037179789339)) (node (lf 16174686353) (lf 1639371844329504812) (lf 16174686353) (lf 16174686353)) (node (lf 5704818693) (lf 136905708339416) (lf 5704818693) (lf 5704818693))) (node (node (lf 1207006484530044932) (lf 8117540287063797563540) (lf 3211583) (lf 1207006484530044932)) (node (lf 30239321546759) (lf 53332622934096) (lf 123156577386536) (lf 30239321546759)) (node (lf 16376103093) (lf 140203773452495) (lf 16376103093) (lf 16376103093)) (node (lf 43985163288584) (lf 68727664902236) (lf 43985163288584) (lf 43985163288584))) (node (node (lf 46732801122323) (lf 136354476007636) (lf 3211615) (lf 46732801122323)) (node (lf 11812544648) (lf 61029808365639) (lf 126458870415456) (lf 11812544648)) (node (lf 4094124083) (lf 1007699) (lf 4094124083) (lf 4094124083)) (node (lf 6241755149) (lf 1148555360443678910) (lf 6241755149) (lf 6241755149))) (node (node (lf 3691192343) (lf 53332555767885) (lf 3342703) (lf 3691192343)) (node (lf 4228243495) (lf 7047274537) (lf 4228243495) (lf 4228243495)) (node (lf 1432179320012849198) (lf 16712114357) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14966989007) (lf 3178765) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 22541666164743) (lf 1728595) (lf 3309863) (lf 22541666164743)) (node (lf 122058542596238) (lf 69825498701903) (lf 1376296) (lf 122058542596238)) (node (lf 3959873587) (lf 1957999) (lf 3959873587) (lf 3959873587)) (node (lf 1630279) (lf 8389615707) (lf 1630279) (lf 1630279))) (node (node (lf 13825605775) (lf 6376022087) (lf 3227973) (lf 13825605775)) (node (lf 56628540137479) (lf 1013431976714764496) (lf 139649252048936) (lf 56628540137479)) (node (lf 1499191) (lf 508967238281003088) (lf 1499191) (lf 1499191)) (node (lf 647245) (lf 1139548161054703836) (lf 647245) (lf 647245))) (node (node (lf 46732801122309) (lf 6376104027) (lf 3162467) (lf 46732801122309)) (node (lf 385069) (lf 495453140528414790) (lf 131956831289446) (lf 385069)) (node (lf 1548349) (lf 679987) (lf 1548349) (lf 1548349)) (node (lf 13758931085) (lf 9408965512754617893054) (lf 13758931085) (lf 13758931085))) (node (node (lf 12282175639) (lf 12839366271999406669900) (lf 3309947) (lf 12282175639)) (node (lf 7449600047) (lf 8121032745) (lf 7449600047) (lf 7449600047)) (node (lf 1564855) (lf 2007253) (lf 1564855) (lf 1564855)) (node (lf 13893165199) (lf 3178773) (lf 13893165199) (lf 13893165199))))) (node (node (node (node (lf 1409359877) (lf 7583965263) (lf 3178785) (lf 1409359877)) (node (lf 13745371906056) (lf 123709890928845) (lf 131951059927056) (lf 13745371906056)) (node (lf 26941055115281) (lf 16712081641) (lf 26941055115281) (lf 26941055115281)) (node (lf 12752224432) (lf 16712130743) (lf 12752224432) (lf 12752224432))) (node (node (lf 2751537157) (lf 14631469267) (lf 3260715) (lf 2751537157)) (node (lf 29140078370853) (lf 17114603743) (lf 1884262) (lf 29140078370853)) (node (lf 29140480991253) (lf 69826438291535) (lf 29140480991253) (lf 29140480991253)) (node (lf 6912794631) (lf 13946306041455445753914) (lf 6912794631) (lf 6912794631))) (node (node (lf 1543675923) (lf 6308904982) (lf 3293515) (lf 1543675923)) (node (lf 22542605918217) (lf 23757373539) (lf 138550545711156) (lf 22542605918217)) (node (lf 34088551858198) (lf 132507192107217) (lf 34088551858198) (lf 34088551858198)) (node (lf 14631420108) (lf 1139544861982818492) (lf 14631420108) (lf 14631420108))) (node (node (lf 117110136316053) (lf 6376087579) (lf 3244397) (lf 117110136316053)) (node (lf 4094042157) (lf 130857454854342) (lf 4094042157) (lf 4094042157)) (node (lf 1548469) (lf 2056439) (lf 1548469) (lf 1548469)) (node (lf 7449731143) (lf 3227907) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 4630814725) (lf 6510223377) (lf 3326241) (lf 4630814725)) (node (lf 972861642219094152) (lf 16980386013) (lf 98966247473176) (lf 972861642219094152)) (node (lf 11879653521) (lf 1941613) (lf 11879653521) (lf 11879653521)) (node (lf 1540272) (lf 2039929) (lf 1540272) (lf 1540272))) (node (node (lf 2751668233) (lf 50583239802900) (lf 3309875) (lf 2751668233)) (node (lf 30239724216359) (lf 53332690051153) (lf 2080894) (lf 30239724216359)) (node (lf 29140413874196) (lf 13503584176538181550126) (lf 29140413874196) (lf 29140413874196)) (node (lf 5436399685) (lf 2072701) (lf 5436399685) (lf 5436399685))) (node (node (lf 1220629) (lf 123709622493337) (lf 3244381) (lf 1220629)) (node (lf 468396903785332744) (lf 16376463556) (lf 131953610063926) (lf 468396903785332744)) (node (lf 135252682399894) (lf 1085498367919390896) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241755205) (lf 69827176546366) (lf 6241755205) (lf 6241755205))) (node (node (lf 1677910035) (lf 53332555817045) (lf 3244399) (lf 1677910035)) (node (lf 3288719399) (lf 66528037642343) (lf 3288719399) (lf 3288719399)) (node (lf 1564735) (lf 16980582645) (lf 1564735) (lf 1564735)) (node (lf 7449731087) (lf 3326211) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 4764917767) (lf 123709085573265) (lf 3326245) (lf 4764917767)) (node (lf 1794203) (lf 69825498701915) (lf 131951596797976) (lf 1794203)) (node (lf 3691421747) (lf 1639378441399271468) (lf 3691421747) (lf 3691421747)) (node (lf 1459212463857246212) (lf 136905574121688) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 13691388045) (lf 9003002018649834406036) (lf 3277119) (lf 13691388045)) (node (lf 56628540153895) (lf 53332622934048) (lf 126455112319016) (lf 56628540153895)) (node (lf 134153036538004) (lf 131957436235982) (lf 134153036538004) (lf 134153036538004)) (node (lf 57179302821896) (lf 68727664902204) (lf 57179302821896) (lf 57179302821896))) (node (node (lf 29138736029701) (lf 123159866671256) (lf 3277151) (lf 29138736029701)) (node (lf 15570698409) (lf 61029808365607) (lf 131956428636256) (lf 15570698409)) (node (lf 8254890043) (lf 1007667) (lf 8254890043) (lf 8254890043)) (node (lf 15906513101) (lf 1148555360443547838) (lf 15906513101) (lf 15906513101))) (node (node (lf 3691175955) (lf 68725987057749) (lf 3252619) (lf 3691175955)) (node (lf 3154436111) (lf 8121098345) (lf 3154436111) (lf 3154436111)) (node (lf 1432213954964701238) (lf 2072821) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 16040730831) (lf 3293453) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 1677795335) (lf 696403) (lf 3326247) (lf 1677795335)) (node (lf 53328528744465) (lf 8523604059) (lf 1474612) (lf 53328528744465)) (node (lf 3691405331) (lf 69826572574823) (lf 3691405331) (lf 3691405331)) (node (lf 647239) (lf 8389615675) (lf 647239) (lf 647239))) (node (node (lf 1187857) (lf 6376022039) (lf 3162443) (lf 1187857)) (node (lf 10846928735012546469894) (lf 123709958095064) (lf 100067638165556) (lf 10846928735012546469894)) (node (lf 34638307680279) (lf 508967238281003056) (lf 34638307680279) (lf 34638307680279)) (node (lf 745551) (lf 1139548161054703804) (lf 745551) (lf 745551))) (node (node (lf 10182836929063844724740) (lf 6241869907) (lf 3228003) (lf 10182836929063844724740)) (node (lf 483373) (lf 468430992672604198) (lf 139653412798566) (lf 483373)) (node (lf 68723570860085) (lf 67076786634802) (lf 68723570860085) (lf 68723570860085)) (node (lf 5436465223) (lf 3162371) (lf 5436465223) (lf 5436465223))) (node (node (lf 12215058583) (lf 12839492374438441861196) (lf 3342715) (lf 12215058583)) (node (lf 4058562945784431820814) (lf 16175145191) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 17114325175) (lf 2007221) (lf 17114325175) (lf 17114325175)) (node (lf 16040845519) (lf 3211543) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 65536 in
private def p1885731 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf42271c1a30489 0x87c12344e58736 0x13a61aa83d089cf 0xf0a01bc1dd006d) (w 0x4b21b1c3c706c6 0x4da1e1c11700b6 0x68c12543c782ce 0x5cc057814489d7)) (q (w 0x104421280ab01c6 0xf7c1f383e107d2 0x1d404244ed800a 0x13c618c83bc89df) (w 0x91a279c357028d 0xd9411a44f586ba 0x87c11742358476 0x131418c84c68477))) (q (q (w 0x13de1d483c086cb 0xe561cb83610729 0x13da1cbc47b0881 0x91227cc16906f6) (w 0xbbc1a144fb843e 0x13fe0c1814a89fb 0xf32280c36f0725 0x1416122850386aa)) (q (w 0x100a1dfc3a9077d 0xffc03d440388f6 0x3ec07b814487ff 0x1426088818e8a0f) (w 0xd8a285c117025d 0x1164223450d8632 0x143e07181c10852 0x7a60f481ef0a09)))) (q (q (q (w 0x7be1bd81690781 0xf02282c1810319 0x10aa288c26d02ba 0x53a215c0e307e2) (w 0x60404e414f8716 0xa441bc82368a27 0x4de0b681368a2b 0xf420b6c3830721)) (q (w 0x10a407145178742 0x14661c183928853 0x7e413481d9038d 0x144a0ecc2c3058a) (w 0xd9c1e04269854e 0x4de1bd81368a27 0xee228dc16b031d 0xe5c236451d8736))) (q (q (w 0x9121cbc32b0382 0x45c0a2451f8536 0x110c23b83e68a43 0xffa291c1c1000a) (w 0xf9600283e307ca 0x9aa1ffc21f0a3d 0xfc41f7426b812e 0xfc61cd83b487df)) (q (w 0xae228fc3570289 0xe141c84525841a 0x14a61b883908a4f 0x14ae17d820d0371) (w 0x522296c0750495 0xa6c296452f822e 0x14c61ba83908a5b 0xf9e1f483e70009))))) (q (q (q (q (w 0xc521f4c1d10769 0x70421f83e108ca 0x14d602d850a8a67 0x6e229bc10f0309) (w 0x45c0964539805e 0x109621280e28a77 0x70229ec02f036d 0xaa413544438886)) (q (w 0x16c097426b875a 0x14fe1b783908553 0x122a0c35707a1 0x6121efc3e107be) (w 0x1d412443e182fa 0x11ec21a81748a87 0xf520bac1c10882 0x9b411b44358752))) (q (q (w 0xd740a44545809e 0xee22a3c0750492 0x2322a4c12d06ae 0xc941e6454b80fa) (w 0xb3c0ed82cc8a9b 0x154601780868a9f 0x154e124835905b9 0xf32108c2110371)) (q (w 0x9341c94555863e 0xc04174437386e6 0xc041c84557870a 0x156e15383d68ab3) (w 0xce22aec3850ab1 0xca4287433983f6 0xd6416f455f864e 0x158e1b883928ac3)))) (q (q (q (w 0xf322b2c0b705c1 0xdc42ae45678736 0x15ae2b082488ad3 0x5322b6c28f0781) (w 0xb420bfc38b02fe 0xc7c2b3456f861e 0x75e0eb82c48ae3 0xb921f7c3ef0009)) (q (w 0x68c12445738712 0x15de0d182e08aeb 0xf1219fc31f067d 0x6da1e2c30f0732) (w 0xc7c2bb45798346 0x15f618383908af7 0x52a11bc289046d 0xe1c2b1457f82fa))) (q (q (w 0x16061cd83ce8ac7 0xf6a2c1c07d09fd 0xf21ecc3d906ce 0x18c1e3403d8402) (w 0xf6e1bb82d0878f 0x15ea0f4c2a103d1 0xfb4002457b85e2 0xf8e1f1800487db)) (q (w 0x38a002c3eb0009 0x108c07143eb8842 0x38e21380e28843 0x702090c42f0241) (w 0x11040e04423887e 0x10be22281c0884f 0x70221fc4470381 0x117c16341c18892)))))) (q (q (q (q (q (w 0x111623182c68883 0xb1a223c461058d 0x11fc1d342c788ba 0xe9e23e83a68893) (w 0x108a1f5c47907d5 0x11e4163442388f2 0xf8e23d83e2858f 0x109a210c47b0841)) (q (w 0x11dc209442788f6 0x106e23b841a8827 0x110221ec4770879 0x11c4002444188ee) (w 0x38e23880e2800b 0xfda217c471085d 0x11641fd43f788b2 0x103622c840c87f7))) (q (q (w 0x10fa1f6c45907d9 0x10ec21c443f88b2 0x105e21d84168873 0x107a202c43b0809) (w 0x10ec207441f8876 0x10ee1c682e8881f 0x92c11181a507cd 0xa40694459848e)) (q (w 0x117e0c8823888bb 0xf5a230c20d0375 0x1b41f343d78752 0x118e14b851680db) (w 0x5ea238c11f028d 0x134a0bbc17701c2 0x51a0bdc17d0302 0xf141e6435d86ba)))) (q (q (q (w 0x2d40a443c5867a 0x11e60c0818a88ef 0x58a036c07100d9 0x1c60ab83eb0862) (w 0x54c0bc80e3086d 0xeec03883b481c7 0x58e08e835e80e3 0xf3a0bcc3ed0829)) (q (w 0x3bc28f80f101e6 0x60c1eb40f381e2 0x10de07383ba8307 0x22a23dc01705bd) (w 0x11ea23ec02300b2 0x5a409a447b802a 0xf421bdc37b08ff 0xbc045451f8746))) (q (q (w 0x161e10781ba8b0b 0xed22c4c00b019d 0x3a421b458b862a 0x10de063814881d3) (w 0x62a2c6c39d0771 0xa5c21f458f822a 0x4fc1af4297853a 0x4ce0b381328b23)) (q (w 0x161a2c9c1670269 0x77c16e45878056 0xe0c17241e383c6 0x165e035814a8b2b) (w 0x8d2113c22706d9 0xdc428c45998512 0xdfc1e3459b84a6 0x15be0c8856e878f))))) (q (q (q (q (w 0x138a2cec2f3096d 0x5bc2cb459f8ac2 0x168617b84b88b2f 0x138a1ffc1a307fd) (w 0xa4427b45a3843e 0xc0417245a582d6 0x16c11745a7870a 0x1bc03983ee8b53)) (q (w 0x110c0e084590b57 0x67c0f481f08b5b 0x98c11741e98646 0xddc1e041f184ba) (w 0xc641bb83bc84c7 0x16c617e81b68b5f 0xc642d9c16b06c5 0xccc15583d88b6b))) (q (q (w 0x8de1bc82368557 0x232199c2530121 0xdc42be45b78066 0x16e612983948afb) (w 0x16ee00d811301b1 0x16020ebc1d706c5 0x13c09945bd863e 0x16fe15382c08267)) (q (w 0x16921a8c11106a1 0xea427845a586f2 0xde411944f186ee 0xe0409c45c18512) (w 0x194048406780ce 0x170e27a81488703 0xb8a2e2c38d0299 0x6b417345c78712)))) (q (q (q (w 0x74c12e81c08b93 0x5c40b9850e8b97 0x173e03a84e68b9b 0xb7416f80f9017d) (w 0x15402e83ee8ba3 0xbcc17b84dc8ba7 0x1d427a81468bab 0x2c1f785ca89eb)) (q (w 0x4ac1dc812d076e 0x175e03e814a8b97 0x2422ecc1610771 0xc0c21d409184aa) (w 0x1e423b80aa84ab 0x10a421283ed0826 0x4ac07683ba8827 0x6412445db82c2))) (q (q (w 0x139a2eec0790292 0x140c12345df8536 0x178618583908a07 0x66a2f1c1010315) (w 0xa6c1e6419b83b6 0xc541db41db8736 0xb9c0f985c88bcb 0x6160b381848b93)) (q (w 0x6b22f3c1af0569 0x14a20fdc2e503f6 0x5f40c445298616 0x17ae0b581888bd3) (w 0x14322f0c3870bc1 0x7d416245ed8522 0x17be1d0835e83eb 0x146a2acc36f0ab1))))))) (q (q (q (q (q (q (w 0xa340eb45f18202 0xa361c1853083af 0x7a223cc11508f1 0xe0c2be41e98542) (w 0x7a610381e88be7 0x81e13782750381 0x167209bc069026d 0x11141af459d85fa)) (q (w 0x1dc09f83ef0beb 0x91c27281a50346 0x8b410f8195048a 0x1d42a845f7843e) (w 0x17ee18c82cc8bf3 0x68c111806f0491 0x17fe12c82be8bfb 0x35a0c1c38b0305))) (q (q (w 0x5540a2438b8616 0x68c16e460182a6 0x6cc10e845e8c07 0x1d4043445f848a) (w 0x92400a82e08c0b 0xfbc22381a5063e 0xd640f481c1087e 0x13442c184e08c0f)) (q (w 0x115415146098932 0x47c0a4460b884e 0xfa4116460d80ee 0xff402f43e984f6) (w 0x394056405f87be 0x42408382128c1f 0x24e12780928c23 0xd0a0fac1f5057d)))) (q (q (q (w 0x156a309c0ef01f2 0xa7c1e6455b8302 0x13cc1e743a18742 0xa7c150850e89e7) (w 0xae40e582b68c2b 0xfb420e80c0856f 0x2ae0bc80aa8573 0x9f20bcc20d0685)) (q (w 0x2aa13ec423089a 0x2ae095812d0016 0x69405d832905c1 0x70422185d30882) (w 0x67c12240bb8a1e 0x111230bc2a10653 0x18660d181a50ba6 0x110a02fc04700bd))) (q (q (w 0x148a30dc299052a 0x1d40a3461d8326 0xa6c272461f822e 0x188e17f82e48c43) (w 0x512312c4410885 0xa6c2fb4145816e 0x45c0a245f78736 0x189e189850e828b)) (q (w 0x14be03a80b70a5d 0x170a314c19d05cd 0x1dc123462b80ea 0x18be14582c08c5b) (w 0xd7603a835d0a85 0x167a318c37d0599 0x1e42b5459f8346 0x1541f2456b8356))))) (q (q (q (q (w 0x18d61cd83b68c67 0x15ea31bc167031d 0xa6c15a457b816e 0xc9c1e64639841a) (w 0x72c13e463b853a 0x18f601781ba84fb 0x2d621280b507cd 0x18fe1cf815f076d)) (q (w 0x15fa0c3c16b030d 0x190618f850300d6 0x1146217845104fd 0x5f40c64643839e) (w 0x5660ac80948c8b 0xcf2323c1cb0689 0x192618883b50396 0x192e0f081e50365))) (q (q (w 0x16ca1f4c21f07d1 0x394095464d851e 0x18e031809081cb 0x193e1f5843102c9) (w 0xaea05ec0bd0ad5 0x1cc043456b84da 0x640684651803a 0x7ac0f083428ca7)) (q (w 0x17e00b805e8687 0x195610f84e7048a 0x92232bc2a70305 0x6ac124465983ca) (w 0x1976130835e8cb7 0x9fa32fc1e70acd 0x743294661837e 0x194e2d583ef0492)))) (q (q (q (w 0x13422c6c2730b19 0x3bc061457f8afe 0x81a331c0cf01a6 0xac414c80850b56) (w 0x33a042c21f045e 0x7412486658032 0x113413f401d80e6 0x2b406f81208ccf)) (q (w 0x1054130866306be 0xbc0cf85ad0832 0x16ac1f183ed088a 0x914039806f00ea) (w 0xe7c2f240df839e 0x9cc211850f08ca 0x34406e80c28243 0x2b6331860f015a))) (q (q (w 0x37a06ec3e109a5 0x139c09185a3032a 0x179610f822f0462 0x37e12281a301bd) (w 0x2b20c2c17b0309 0xfb420c84150346 0x19a602c808307c6 0x1d403780730bca)) (q (w 0x48c10f84e7048a 0x14e40f081c08bcb 0xd7a29cc2430b56 0x48433342d785ae) (w 0xa8421141218846 0x13e413f80dd089a 0x37613683af02d2 0x54c0aa82d70b01)))))) (q (q (q (q (q (w 0x41c1cd850f0242 0x198c05282a30216 0x10bc20f840f08ae 0x3bc158821f0382) (w 0x61415080d3019e 0x40415880dd0afe 0x24007847d01a6 0x7c403580750a72)) (q (w 0x8c40e786510bca 0x4cc2a8821f045e 0xfbc307801c81bb 0xd7a00ec4170ca6) (w 0x1054056410b874e 0x4861f183ed0832 0x55626884f909a5 0x616067860f01a1))) (q (q (w 0xd1408280e900e1 0x3a60c981c080e3 0x6c404342d7845a 0x2404543a78492) (w 0x8c411780850562 0xe9c1184085843e 0x37424e43a7843e 0x130432b84c881bb)) (q (w 0x10a207c4bf098e 0x10a408180d101ee 0x294130835f0232 0x198c053827f006a) (w 0x22c0d181af088e 0xfb403a80df0362 0x106420485ab08a6 0x1bc1ef83f507c6)))) (q (q (q (w 0x73c2738073048a 0x10e10f822f0462 0x10c139819f0b59 0x9141178231039e) (w 0xcfc1b24043843e 0x62c080830f015a 0x131c207864d02d6 0x3de25f817d0982)) (q (w 0x13221fac19f0381 0x2b416d856709fe 0x20c25f80f7030a 0x106420a804300b6) (w 0x1d403583e307da 0x914273807300de 0x79c2874043843e 0x65411840838ace))) (q (q (w 0x10c207c05901ef 0xe9a021c0dd043e 0x8c40e781f10a72 0x10e021821f045e) (w 0xa841cd83e90381 0x16c24f4417853e 0x103a021c0dd0086 0x198a021c043043e)) (q (w 0x10840f5841905ba 0x33c06980ef0a1e 0x8c406f84e6881f 0x61a06fc21f045e) (w 0x3c069810102fa 0x9dc26380df0046 0x12fc10f822f0462 0x1d433484e700ea))))) (q (q (q (q (w 0x914273807300de 0x16ac1fa4023843e 0x39c077864e81bf 0x4c406780d30232) (w 0x6c406f800f0552 0x8c4137827504ee 0x914011805b045e 0x17aa011c21f09ce)) (q (w 0x11e424143f58302 0xaec262815d013e 0xfd426380710776 0x81c11681c903a2) (w 0x164029801d0382 0xa6410f84c9010a 0x37401182950536 0x16c042401d8086))) (q (q (w 0x3740218023003a 0x75c18c821a803b 0x5ac01f82c503ea 0x29425d82590c9a) (w 0x37c1f182730812 0x73c13680810452 0x8e25a807300de 0x159c27280fd0105)) (q (w 0x22c0ca8022807f 0x8c427382450362 0x87c258805b045e 0x8e00e838f01ba) (w 0x12d401182930bfd 0x16c117826d0452 0x37410f801d0962 0x5d2011c38f0102)))) (q (q (q (w 0xf342a081e701fa 0x4640ae84f7097a 0x3c154813106ae 0x12ec03a80df06ee) (w 0x9bc13b84e7048a 0x9b40e78023010a 0x12c402d822f0462 0x7610f80dd003a)) (q (w 0x110c208841b0159 0x5040c240238846 0x107c056404386be 0x14e16384450822) (w 0x14c1af82610045 0x10a011c1210096 0x10e222841504c2 0x12e0ca819f0a45))) (q (q (w 0x87c0ca819f0045 0x168c0d88017039e 0x8e273821f048a 0x12c1f783ed0085) (w 0x68c0d8821f032a 0x8c0e7801700ee 0x8e273821f048a 0x544270836703dd)) (q (w 0x12fa021c15509fe 0x10e02184c909fe 0x1382029c169031d 0x8c2029c0530a0a) (w 0x8e10f822f0046 0x1660d480b30a1d 0x1622038c15706bd 0x2c0694083800e)))))))) (q (q (q (q (q (q (q (w 0x13e424d40a5800e 0x48c0998022815b 0x91400b83e481bb 0x109206fc4e7043e) (w 0x3402f41218206 0x87c273822d048a 0x556011801d00bf 0x4c20b4c05d0c65)) (q (w 0x145a0bac0a701ce 0x29c276804b02e2 0x5c08b80770a16 0x8c40e784e7048a) (w 0x18ca0c2c21f045e 0x139c10f8245002e 0x18642f7418f80ba 0x15410f81930096))) (q (q (w 0x19542f880a48353 0x6120ebc01d0046 0x5420c2c50b0152 0x14341e084cf06ce) (w 0x54c212415186ee 0xd7c2a683d10882 0x68c1bb83c10732 0x4b4053815d02a2)) (q (w 0x1ac06f811b025e 0x8bc136824509ce 0x155406141ef843e 0x3bc21081510832) (w 0xd5c08c815d01ce 0x4bc09880d3019e 0x1ac0f780a90012 0x8c42738245002e)))) (q (q (q (w 0x61410f822f04da 0x5460b5815083df 0x86e0d881a30cc5 0x6a2154c18f03dd) (w 0x5c428f4357822e 0x45c05384ec8813 0xd7c1cc82628823 0x39c06680b7088a)) (q (w 0x1044095815d02ca 0xd5c116826d0812 0xf9c21982a9022e 0x7bc02e80550ba6) (w 0x87c1228017003a 0x75e0eb83af09ce 0x11120a5c14b097d 0xd7c16a808307de))) (q (q (w 0x5bc0a58143027e 0x11c1cd84e50ace 0x1ac06e8023098e 0x139c10f8245002e) (w 0x57c01f40dd83ae 0x46c096857f04e6 0x73c12284e700d6 0xfe10f822f0462)) (q (w 0x198c16d856702c9 0x10941f5841b0862 0x34c08c80ef02ea 0x240978131019e) (w 0x139c12280170152 0xfa09fc21f0462 0x37c08d812f014e 0x91400b8169027e))))) (q (q (q (q (w 0x109201fc4e7043e 0x12b4272816102e6 0xf9c20484110256 0x45c03b818500ba) (w 0x5c0eb80dd007e 0x7410f84e7048a 0x16420d8662807f 0xf4202cc0cf084a)) (q (w 0x12a206ec3a302a6 0x37e0c883db0632 0x41406880f90681 0xbfc19885c6827f) (w 0x138427f84d08287 0x464212813f01be 0x984139835f062e 0x68c02581af088e))) (q (q (w 0xf9c1f681b108d6 0x87c05480a707de 0x106410d40df839e 0x91400b823107c6) (w 0x59209fc4e7043e 0xfac02c843104e6 0x33c069817501de 0x4c408c813f0012)) (q (w 0x73c03580df025e 0x91400b822f0462 0x108a06fc4e7043e 0x73c13f844d033e) (w 0x10c40d182c6827f 0x984139835f02ca 0x68c312414b843e 0x5d61af8169833e)))) (q (q (q (w 0x6160e7813f0762 0x10419e810d01a1 0x28c18b832f0186 0x11bc20f80350072) (w 0xfec206842d08ce 0x111c220844507ee 0x3840d181b1035e 0x984139814b06be)) (q (w 0x73c10f8185037e 0x5a421f810a806b 0x29c01a4041833e 0xc08d812f025a) (w 0x5c117823101be 0x8c273821f048a 0x1092001c03f003a 0x110a01ac109020a))) (q (q (w 0x48206fc27b04e6 0x6f433040e1820e 0xc00e818e820f 0x5c02383e48217) (w 0x11e273821f048a 0x68c0e0841f0185 0x10c13d8273033e 0x33c11680ef04da)) (q (w 0x1c006800b014a 0xc01f801d008e 0x87c122801700d6 0x1972001c10b09ce) (w 0x8c40e7804b088e 0x68c10f8117045e 0x148406381ba8087 0x30e0ab8448808f)))))) (q (q (q (q (q (w 0xd4066410b84c2 0x2bc06640358c02 0x174054850a821b 0x4841f680428243) (w 0x72c0ad80468087 0x8ac130827f0892 0x3c4068404788a6 0xe9420980af0a42)) (q (w 0x8b40d881930382 0x45c10f80a7008e 0x6c40694047833e 0x42c0b2822d01ce) (w 0x87c023812b02ae 0xe7416b4047822e 0x18641af804701be 0x67c219821f022e))) (q (q (w 0x10c09083e707de 0xe2021c07700f2 0x7441dd403981f6 0x3ee28d84d8808f) (w 0x91402186550045 0x139c00e803f043e 0x16fc264410b8006 0x29408080fb00a6)) (q (w 0x42c006822d04da 0x139c12280430046 0x14e10f8003007e 0x112c1cf86110855) (w 0x11040e0842706be 0x72c02980df04e6 0x2940cf81bb0406 0x2dc057800d045a)))) (q (q (q (w 0x2c00380cf0282 0x91402180230216 0x87c00184e7007e 0x10e2f3822c8007) (w 0x46c02080710259 0x10610f81690096 0x9d410385d30462 0x14e0cf821f04de)) (q (w 0x139c12280170086 0x9dc0214017843e 0xfc10f8245002e 0x13c426240178006) (w 0x40431b84c9098e 0x1954003800b01a6 0x7432a800708c2 0x9b400b80230456))) (q (q (w 0xe01f800304ee 0xe001801702a9 0xf6a005c1a50081 0x440dc40178632) (w 0x64c0d2804a8047 0x1060c184ca807f 0x33a038c0130cc9 0x1c412480150022)) (q (w 0xc640b583be80e3 0x12a430484af06ee 0x3ee0be85d6814b 0x5a085c49909a2) (w 0x16d4136822d0322 0xa3c0a84141843e 0x125c26b84cf00fa 0x29414d810b0282))))) (q (q (q (q (w 0x191a03ec003003a 0x136a052c45103a6 0x97405240418082 0x5ec2f540a58686) (w 0x13840bf84d08217 0x190c118410b8216 0xa7c150821f045e 0x50608580030536)) (q (w 0xd7c08283a30c29 0x54053812701a2 0x174c12480710042 0x87c30381c1007e) (w 0x15402e82a1053e 0x191425040158326 0x5411680a50202 0xc14d821f0282))) (q (q (w 0x92200ac07d0216 0x1dc1ef407d87ca 0x9fc09f844d0492 0x1dc02640a5839e) (w 0x2c03b8248809b 0x29414d861b07ce 0x8bc11881f1039e 0x87c08b85dd0242)) (q (w 0xb8407e832c8017 0x186422380b7028a 0x45c0df826506be 0x1122052c475043e) (w 0xb84222835f02b6 0xd7a085c1170a42 0x31c222812b0186 0x7ac0dc810b016e)))) (q (q (q (w 0x45c15181e503c2 0xddc16740c388b6 0x42c1ec84e08217 0xc34170816f063a) (w 0x111c16980b7028a 0x2941af833b0c32 0x174c14980c304ca 0x45c0c8805507da)) (q (w 0xf2c170413f843e 0x3a20a0c0b7028a 0x174c09f829f0542 0x174c10f80c281d3) (w 0x4fe1e485f48187 0x52e0a48147016e 0x30c0a582430365 0x8b412e827f0396))) (q (q (w 0x174c229838f01d2 0x177409080030016 0x30e00a821f022e 0x186c10381930459) (w 0x174c1f380c30532 0x484001800b00aa 0x5410f81170bba 0x561a183148017)) (q (w 0x87c08d804b00f9 0xa8c2af82e08097 0x143c22084550166 0x6e203ec443084e) (w 0x2ce22282e1018e 0x6e406580c701fd 0x2cc21c842b02ee 0x7840f681eb0542))))))) (q (q (q (q (q (q (w 0xec40c2835f00fa 0x4bc09680a702be 0x8bc13d82770096 0x12e10f823103e2) (w 0x34408281030425 0x8422580b10372 0x2c6213850f034a 0x8e0f080230491)) (q (w 0x46405880c383ca 0x2c2068c071014e 0x4b40af81850046 0x12c03880a701a2) (w 0x7c4117827b04ee 0x103a011c21f0462 0x4640b080ef00b2 0x4c406780d306b6))) (q (q (w 0x40548009025e 0x8c40f8827b0046 0x922000c21f045e 0xf8c20c83e50436) (w 0x17410f812700e2 0xf9432c402380aa 0x87c03883e701be 0x8c116805500ba)) (q (w 0x8e000821f024e 0xfc30c826506bd 0x15402e83e50492 0xcc4311404b843e) (w 0x8c02540598712 0x30c30540238002 0x14742c68047043e 0x8ac01180710252)))) (q (q (q (w 0xc0058001043e 0x14ac18a4047803a 0x10fc0d2802108d2 0xa6414a83bb03a2) (w 0x1c40538129008e 0x2c000822b0046 0x8e10f801d0006 0x10040f2807b0491)) (q (w 0x87c2e980050382 0x6da002c05500ba 0x9ec00281a50042 0x4011822d04ba) (w 0x87c0058003003a 0x7ac1f780b28003 0x92403e807703c2 0x57c1d8818506be))) (q (q (w 0x4b413b827b014e 0x8bc118850b03e2 0x87c08b85dd0242 0x8ac32580de8047) (w 0x1774011805507ce 0x11e090821f022e 0x163405b81290069 0x994052835f088a)) (q (w 0x48402a83e707da 0x177401185d3082e 0x10a201ac21f022e 0x4a40af80e1021a) (w 0xaec2ed83bb0142 0x70415181c903a2 0xeea025c45b022e 0x4ac05380cb002a))))) (q (q (q (q (w 0x33200ac1bd022e 0x10a4057852101e2 0xe7c00a812902c2 0x6e42b2844506be) (w 0x12c0f281e103d6 0x101c023822d006a 0xfb41f3846b082e 0x8c02a85d307be)) (q (w 0x4840058003003a 0x410f81170bba 0xe2ff84928003 0xa64150804109b1) (w 0x1dc238400b8526 0x129c02c84a8802b 0xdfc2c9401d895e 0xcbc08283448047))) (q (q (w 0xe7c0b14035867a 0x314000849e808f 0x59c0c440018046 0x5fc250404b8302) (w 0x1c608b85dc80b3 0x424e407b8ba6 0x5740c0818880fb 0x45c03885db0156)) (q (w 0x154256817f0942 0x410f8133093e 0x12bc1fa823b095e 0x12fc02d84908143) (w 0x1ee10f807a814b 0x302055c47b0ba1 0x16c26040b185b2 0xc741ec40b38926)))) (q (q (q (w 0x12e025849e8187 0x32e05082770949 0x48c05280850921 0x540ac804c814b) (w 0x4bc118800f07ce 0x87c038811700f6 0x60c24c40cd880a 0x294149805b019f)) (q (w 0x186c14c8207019a 0x12c050825d04ea 0xa4c04280ce81a3 0x81c06680a501a2) (w 0x97414c82750c36 0xe9a042c04b0142 0x2c22840a580ea 0x87c11881cf04ba))) (q (q (w 0x21424980b3014a 0x32c02581230142 0x32c1fa84d08017 0x81c13a8443019a) (w 0x12c050825d0532 0x102005c00b0b06 0x32c00584d90526 0x116c2e982308083)) (q (w 0x97430582a3039e 0x114c066844e810b 0x1c412e8085020e 0x2c0208085843e) (w 0x2e02580a10196 0x10625d86570965 0x14141ec810f0079 0x1ac01ec2690302)))))) (q (q (q (q (q (w 0x97430581e50492 0x28413d821f055a 0x1f603e800b0526 0x212052c0b106bd) (w 0x2c15680a100fa 0x137a005c04b00b2 0x2c257404b84aa 0x12840bd814e8017)) (q (w 0x1f600584e700d6 0x8ba021c21f0085 0x126202fc21f00be 0x17c1368277015a) (w 0x2c03e85cf091e 0x10c13b805280bf 0x139c03c824500be 0x10e005821f00fa))) (q (q (w 0x8a411d804f0121 0x139c03582ad071e 0x18c02984c680bf 0x1ac03c83f5048a) (w 0xe3c10f822909ce 0x16402f8277055a 0x10e252800b0086 0x1ac24e82a70079)) (q (w 0x10c005800109ce 0xf601f82448017 0x5d2005c00b095d 0x16ac20b404384e6) (w 0x17e011849e80a7 0x5241e481730149 0x3e40604063828e 0x8c400381b680fb)))) (q (q (q (w 0x65430e4085832a 0x28619283ce8123 0x6941248011036d 0x87c1cd80428023) (w 0x29622285ee8087 0x72c0dd801b0a95 0x44118804f000a 0x2c14f805f043e)) (q (w 0xafc05940058102 0x17c091821f0462 0x9b4005829b0526 0x46114838f04b2) (w 0xe114805b0005 0x8b400880050941 0x8541604005843e 0xa8414f86428023))) (q (q (w 0x10a056c00b0536 0xd7a01fc03f0236 0x1764092815f0176 0x1282021c51d0476) (w 0x14c24540b181f6 0xa7c0ca803f0492 0x2c410f839b07d2 0x10c005805f000a)) (q (w 0xe6c1f482a1053e 0x10e10f805f0016 0x1602180ad0009 0xe3c11d828f0005) (w 0x2c14d84930526 0x17c00285a90932 0xe02180b1043e 0x15402e83e701bd))))) (q (q (q (q (w 0x1142002c231045a 0xddc1654043814a 0x129a029c3090632 0x9140ce81a304aa) (w 0xe2508003043e 0xfa40028273007d 0x1610f86170736 0xe00080030939)) (q (w 0x4fa01fc16f0bc5 0x68c0318147083e 0x18e08b821f0486 0x2440e081cb0365) (w 0x924042807707de 0x87c038800100c6 0xa8414f805f0006 0x45c02140638016))) (q (q (w 0x148403e83d28087 0x11407380e480fb 0x5cc0b88039084a 0x7540dd803100fa) (w 0x106405180430396 0xf8c1fc840b07e6 0x17403d83e707be 0x185c08b80010462)) (q (w 0x13ec00580050346 0x139c03b821f00e2 0x292000c00300be 0x160ca809107de) (w 0x2c30b81a30002 0x13ec10f8071022e 0xc02f84e700ee 0x9bc06684428003)))) (q (q (q (w 0x185c000820704ea 0x17c2e7800b043e 0x242000c0630006 0x2c018c29f0542) (w 0x8bc02a8071045a 0x17c001821f0002 0xe40d484fa8073 0x45c000822d045e)) (q (w 0x17c005821f00e2 0x7ec17440018006 0x2e19c82e48007 0xe6003800d08c1) (w 0x1782021c21f0ae9 0xc14293404586e2 0x46152801080bb 0xb32031c0010955))) (q (q (w 0x17da038c3190612 0xf9c30d407b84ee 0x216129850080fb 0xb3c048c19b0599) (w 0x18c1ba82290616 0x29618886268147 0x177a051c0a3093d 0x95c28c40ad80ea)) (q (w 0xc7417340b389b6 0x32e0b080e28177 0x2ea066c11101ad 0x43c1f040bb833a) (w 0x34619c85a6819f 0x12a2070c5110259 0xe0c25740e580e2 0xffc074c52901cf))))))))) (q (q (q (q (q (q (q (q (w 0x1761b7805d094e 0x122c18585b90949 0x144c294405d80ba 0x8ec1e1826d02ba) (w 0x28c02e805b06de 0x17402284a080bb 0x1760548410808b 0x8ea054c0790cb5)) (q (w 0x50412240e181c2 0x87c0d1849d01df 0x5ac2b640f1808a 0xdbc042836701f3) (w 0x4162ae84d48207 0x414081855d0929 0x9bc01e410386de 0xa6c03b822f0462))) (q (q (w 0xf614d84e7043e 0x8b2082c2090375 0x87c1948207000a 0x174c02a829b022e) (w 0xa6c01e84e700f2 0xb02002c0f10206 0x133201ec1f903e6 0x1561c88527070e)) (q (w 0xdbc02a8301094d 0x132a02ac3ff000a 0xdbc1b3838701f2 0x132c0b585e881e3) (w 0x122c02a80f1010a 0x5140bd4005800a 0x6240b7830109be 0xdbc1c884bd02d6)))) (q (q (q (w 0xea4142822680ab 0x1540b5836f09ee 0x1407380450452 0xf540ff83d6800b) (w 0x4d424f40558752 0x140b5836f010b 0x8a412b8392800b 0xab4002808106de)) (q (w 0x14d4063808681e3 0x16c03a81170292 0x6dc01885a2810f 0xbc2ba807300de) (w 0x87c04384cd0346 0x15d2037c5590063 0x1bc25b84b300ea 0x532037c559043e))) (q (q (w 0x1be037808782fa 0x127a063c2570a01 0x1932081c3010a62 0x130c25f857b06ca) (w 0xdbc083c47f075e 0x20411480c70206 0x11fc25840c780de 0x21c037836f018e)) (q (w 0x1282037c005008a 0x1bc1c38005015a 0xe1c1c28030815b 0x382018c00500de) (w 0x16c01884b3022e 0xd9c002804506de 0x1292018c06f070e 0xe1c1c2836f020e))))) (q (q (q (q (w 0x127401880ad00de 0x39c0784031808a 0x156c05940458062 0xdbc11484af0752) (w 0x11401880050102 0x136c1b780f8800b 0xc400283670706 0xbb429f4005808a)) (q (w 0xdbc2fd4031800a 0x16e1c284a6808b 0xbb417880450971 0x11417880e4808b) (w 0x141b7805b05ea 0xbfc16640058062 0x1161bb83190063 0x12aa02dc00500c5))) (q (q (w 0x11425c4005800a 0xddc03840458b3a 0x114037c4a900c7 0x1402d82fd05ee) (w 0x1161798000800b 0x10d2005c00b05d1 0x5e202ac055066e 0x29c095405b85f6)) (q (w 0x29e03284a280e3 0x132056c2ef067d 0xb241ca404d823e 0xef412683690466) (w 0xdbc1b983670512 0x136111804c8167 0x31e18083350b29 0x15ca070c2fd0b41)))) (q (q (q (w 0xaf2072c4af0662 0xa442d940e7842e 0x3e600284a281e3 0x1284081c38d010d) (w 0x99c2018094820f 0xc74314835c812b 0x91a086c07509e6 0x88c0268419012a)) (q (w 0x940a982b90182 0x181429d80f5003e 0x1d408b861f0292 0x25611182b8809b) (w 0x41c062804d093d 0x2ec281411985a6 0x142c21b804c8177 0x12c208dc075022e))) (q (q (w 0x464302811b0bf2 0x25208cc10705a6 0x13d42e1824702e6 0x464245409580ea) (w 0xc9430980fe8233 0xfac0b9850701e6 0xbdc10681650862 0x92a06ec29b01ba)) (q (w 0x1e40a480f38032 0x46e17b833c81ff 0xe18183670005 0x80c08fc63d0939) (w 0x71a090c2890582 0xc1e041238332 0xe1bc816b0522 0x4840fc81ff05c5)))))) (q (q (q (q (q (w 0x64412d81230592 0xdac1d582390a2a 0x5ac14880f10782 0xe34001837901c2) (w 0xe08c804f0942 0xc078c16b0bd9 0x17aa001c4ab01f2 0xe001861f02de)) (q (w 0x1d42e180f30129 0xe001849e812b 0xe001836f0ab9 0x122a079c5a5095d) (w 0xff403040038006 0x88c316406187be 0x5cc05785208233 0x49e03280028243))) (q (q (w 0x166414481f50245 0x49c1278237044a 0x3d421541278006 0x183400a81190296) (w 0x45c02e822300ee 0x56285853b01d6 0x5402ec07908ed 0x49c2524015822e)) (q (w 0x4ae0618552824f 0x4b60e3822506d9 0x16bc02983ab0245 0x4be0c082aa80a7) (w 0x151a099c5a509b5 0x30a09ac0b70346 0x1d41ae855302de 0x4fe12883948187)))) (q (q (q (w 0x68c17e856101dd 0xa4c12540ef816e 0x182061c0750186 0x17429780b70c1a) (w 0x2dc29d8083022e 0x15541aa84e280bb 0xd1401f83d08107 0xd8c1e0830f0732)) (q (w 0xa6c106863904da 0x12a41bc849d05f2 0x5060b580f301e2 0x2b4187830d0599) (w 0x2b61c7837905a6 0xf3a099c1410265 0x135418f80ad007e 0xde41e08399024e))) (q (q (w 0x5ac078814109ae 0xfe14881370266 0x2b61e680fd0655 0x34c33181090b99) (w 0xfbc0138461001e 0x704041822309d2 0xd2007c43f083a 0xd1423680c905be)) (q (w 0x9c01081d107c6 0x88c11e852b0366 0x32614c829b06b2 0x68c1ac80ab0495) (w 0x18ec22140ab89c6 0x2ac1aa82210836 0xe403040ab89c6 0x3ac06e84ae8073))))) (q (q (q (q (w 0x1bc01c853b0a16 0x20400283af07ea 0x45c07f81410232 0x2160b5808480c3) (w 0x502030c37900c2 0x12c269406f80de 0x133418182e68097 0x12c1e2831d01f6)) (q (w 0x6740d185a502d6 0xad4136806508be 0x1841bc806f041a 0x15ac029404b8282) (w 0xd441a6820303ee 0x50418c83090222 0x6cc004819680a7 0x10f430d40098372))) (q (q (w 0xaec0d981cf0012 0x18614d80f28013 0x34082404b8096 0x9420c8605084e) (w 0x68c0cf82b90182 0x68c004400d8032 0x6614d84ae8013 0x32032c04b0915)) (q (w 0x92c12380f50442 0x31427a85c30232 0x6403280750282 0x2ac257400d8b4a) (w 0xadc0068141018a 0x43c0c3406f8b4a 0x1372055c17b0912 0xc03780530a4a)))) (q (q (q (w 0x14e1bd80610096 0x121a030c00d0941 0x5040b58509019e 0x1840328053013e) (w 0x12240bd853680df 0x1694037816b0c82 0x14c04f800d0282 0x2aa037c06100ca)) (q (w 0x2ae149829b0306 0x1bc242816b019d 0x12c0a080030156 0x194029809f001a) (w 0x12a2001c13700c2 0xe078800305ee 0xeac16880110245 0xa241bc8319077a))) (q (q (w 0x68c29e400d807e 0x12f414980828023 0xa2412785a5057e 0x30c020404b8972) (w 0xc3c08d4041875e 0xa4c1608203059a 0x12f4029c083063e 0x68c025848d0082)) (q (w 0x3841bc84b70972 0xa241c7800d061a 0x8742e04041807e 0xa4c0d984e30322) (w 0x93c16282bf0406 0x12ba025c1a30512 0xde4025849700a6 0x14e07085a50512))))))) (q (q (q (q (q (q (w 0x14c00881910215 0x3418684a701c2 0x36020803f071e 0x154a008c22504d5) (w 0x129201fc0730356 0x12c24540418006 0x154a020c2f30082 0x1d430f84eb0796)) (q (w 0x940dc404b8346 0x106421383e30416 0xd4c1e780f5017e 0xfc1d0860305c2) (w 0x12c254831f03d2 0x3140d185fd01e6 0xde4042403f80c6 0x17540068041007e))) (q (q (w 0x129c006c00d00c6 0xfc0018126807f 0x7f404e4003826e 0x10605780b4807f) (w 0x522025c2a501cd 0x14402b804100da 0xc07c4041822e 0xc05984aa80a7)) (q (w 0x42030c0050946 0x58403840118506 0x11042c8824680c7 0x3f4052842504be) (w 0x13942aa84090646 0x196189839b0ace 0x474023823f028d 0x2842de84410852)))) (q (q (q (w 0x9742e68443087e 0x74c1cd80650542 0xa6c04140478626 0x1b6149859e80cb) (w 0x3e2037c2530ac5 0x3442ab40718166 0x1561c1805480e7 0xb8418e806d07b1)) (q (w 0xeb4096406d8346 0xb4409181990107 0x6840d94085861e 0xbcc0dc40a183c6) (w 0x120400d820f014b 0x15e2046c5b7011a 0x23c11a801b0322 0x232047c24f0516))) (q (q (w 0x38a046c48b0346 0x68c077856501fa 0x12740a2806300ba 0x29c04784a5011a) (w 0xb4c00682f3095a 0x176114848b022e 0xe02031c30b0939 0x122c02e84ab04a2)) (q (w 0x129403284a880bb 0x23624585b9019a 0x45c0a480b700c5 0xf2c06585ca811f) (w 0x154c12583550446 0x2f405c81a30aea 0x3425681470292 0x45c169808f0956))))) (q (q (q (q (w 0x36176805d00d6 0x6c25482110901 0x36c06681a3021e 0x52405b849d01ae) (w 0x4fc255408f85e6 0x174035800d011e 0x5b2006c48b022e 0x129403d84af06e2)) (q (w 0x14256848b0b72 0x12bc0c0806c811f 0x2dc00284ad00f6 0xf9c06f822e80db) (w 0x12b4199804f01ee 0x1dc10f80a9000a 0x34251804300d6 0x1b425240438916))) (q (q (w 0x127404782ed0086 0x3a2021c00d0946 0x12ac021830b011a 0x3600684a3008a) (w 0x10e24e83090199 0x12a2036c06f0915 0x1b425280650afa 0x128402c84af070e)) (q (w 0x16f42cb855280db 0x34058406f863e 0x114251400d8916 0x3424f848b00ce) (w 0x12ac1ba859280f7 0x36006849f00f6 0xc8402d81010a09 0x16e2f984a9001a)))) (q (q (q (w 0xe0c02d85290939 0x12a419084fc80f7 0x23606a81010222 0xc8425481150319) (w 0x5142b2848102de 0x6c046849d005a 0x1ec25582f3014a 0x16400681a1040a)) (q (w 0x11402d84aa805b 0xb424f80670946 0xbb4051405b8916 0x12aa03dc49f051a) (w 0x16c24e807b008a 0xb424f80670946 0xd4c31d402d8916 0xc9c0d082f305ba))) (q (q (w 0x16e006802d095e 0xc2c06685550951 0x159416e849d06a6 0x236088838a80f7) (w 0xbd4178849d0952 0x23c03d806c811f 0xc9c14e805b0956 0x340d0802d095e)) (q (w 0xbb42b28062805b 0x129419381a10b72 0x16e245800d005a 0x1b402d859b095d) (w 0x16e01684a50916 0x1ac0c082a70255 0x128c033849f00ba 0xb42528059008a)))))) (q (q (q (q (q (w 0x12ac17981a10916 0x12b2016c00d00b6 0xc9c02982a10ace 0x16c255802d095e) (w 0x153c18d400d801a 0x194257402d859a 0x5f42e2817f094e 0x31c0d640458942)) (q (w 0x129a02dc0730aae 0x17619d805b09d6 0x3c0dd856f0069 0xb4181849d004e) (w 0x110c21f845908e6 0xad40cf81a504f2 0x91c25382210496 0x83419d83af09d6))) (q (q (w 0xbdc00084a306fa 0x12b2007c05d0956 0x174255800f00a6 0x14c02d84aa801f) (w 0x3402d84a6806b 0xcec022800f00ea 0x45c1d8835e80bb 0x127c12081690a76)) (q (w 0x29c1be83c708be 0x9b413c82710072 0xbdc00084a3056a 0xd4256805d0956) (w 0x1dc245800d094e 0xcec007807500f2 0x6b2007c045041a 0xb4201cc293007e)))) (q (q (q (w 0xc3c01d803f8246 0x27c04e83b50902 0xee1be82930562 0xec15d854509dd) (w 0xdf41b68399075a 0xcd4187803e80bb 0xc74253803f867a 0x87411283dd0aea)) (q (w 0x1fc03a805d06d6 0x834156848b04b6 0xb41768293027a 0x3c0c0833b06fa) (w 0x1762568045071e 0x80418e80850679 0x83401c809d05d6 0x20a01cc37d0526))) (q (q (w 0xfa031c1c50386 0x1f201fc37d063a 0x9c01082230192 0xbac0ce81b90492) (w 0xe40358063007e 0x342538303093a 0xbb4106805d0102 0x60419d837d005a)) (q (w 0x4401d4021801e 0x2042a1807f06aa 0x129c00681a30012 0x4f410680210712) (w 0xb417684ad0452 0x604022833b06fa 0x4d40064009801e 0x4618584a7093a))))) (q (q (q (q (w 0x11400484ab0602 0x6419d837d005a 0x640074009801e 0x12ac0c08054801f) (w 0x240078003006a 0x4401640038676 0x2004c37100b6 0x24255800f85ee)) (q (w 0x128c022833b000a 0x1c425240038006 0xe1c04340058006 0x2624e81350942) (w 0x34002802d0616 0x15a419d8371094e 0x46176802c800b 0x4425383610015))) (q (q (w 0x12ac19d82ed05de 0x68c037400b800a 0x11c2508107094e 0x12bc1cd83b9076e) (w 0x12ac029800b095a 0x12c0e34011800a 0x93c11a81dd006e 0x26c04c848b012e)) (q (w 0x54212804f0082 0xda00ac28b0242 0x24c04d82350066 0x128c14580a7049e) (w 0x18541e586488033 0x1340b98057012a 0x127400c848b0c3e 0xe6c08184a1002a)))) (q (q (q (w 0x57400084a3095e 0x2c008815f02c2 0x14c2568023093e 0xc25280050956) (w 0x3d42bb4015894e 0x16f42b886490c2a 0x5840af8015063e 0x12bc1cd800b0022)) (q (w 0x14c2568023093e 0x162005c0050956 0x3417781a30186 0x4600580050956) (w 0xfa00ac03d0359 0x12ac17b837d00c6 0xa2c00a82eb000a 0x129400884a70712))) (q (q (w 0x18ba008c00b0006 0x2c0088203054e 0x71a001c003094a 0x128a005c2870502) (w 0x142558003001e 0x161c3857c8007 0x2007c1a7036d 0x27c045401185fa)) (q (w 0x9400f83e6802b 0x7e0d681428033 0x6ca010c0ad07a1 0xa7410283cd03ce) (w 0xa7410282b48047 0x9e00184a8804b 0x159a016c02f0b61 0xd6272803381fa)))))))) (q (q (q (q (q (q (w 0x9a00ec0030039 0x5c013403781ca 0xe60668026802f 0xee0ae830f0c69) (w 0x33201ec62506bd 0x1274013800105da 0x197a000c00105fa 0xa6c01a403f83ca)) (q (w 0xc61be8030806b 0x58431a80ed0261 0x1160ff82e68083 0xabc213846d0041) (w 0x1a424f4021840a 0x12e09c849e808f 0x127a026c13b093d 0x2ec125405380ce))) (q (q (w 0x15603a810d0796 0x140c01f82db072d 0x9e4138862b0a5a 0xa6c31083f102e6) (w 0x54240403f80ea 0x4c1f740158916 0xa5c01984628027 0x1194234853307d6)) (q (w 0x961d98315004a 0x6ec0d980070025 0x4e00684a6800f 0x1662b480338102) (w 0x1541f883a104f9 0xc417f801d061e 0x6dc0ef84a3094e 0x12ac00082fd0c7a)))) (q (q (q (w 0x4d401784a70ad2 0xab40c8849d004e 0xac0d181b4805f 0xd1c2e48013094e) (w 0x120410181910c62 0xb2015c0270432 0x127400984a70346 0xc1c18482ff0956)) (q (w 0x644013802b00ab 0x64402a80268057 0x68c21d84a680ab 0x14255802d033a) (w 0x9c24e802f0942 0x18425680550322 0x1602a8027019a 0xb0c0ec80450015))) (q (q (w 0x122c009824f058a 0x160158055000a 0x9c18383710121 0x2e25180010956) (w 0x16ec0db4005800a 0x674240802d093a 0x64401382e90b0e 0x1282015c005094a)) (q (w 0xbe0358075029e 0x9c17e80cd0939 0xe424e404585da 0x12ac2b484a705ea) (w 0x9a01cc2ed008a 0x4c2538009011a 0x12400340098ad2 0x8409281c1007a))))) (q (q (q (q (w 0xfc431a827904e2 0xc41cd8023061e 0x340098053003a 0xfc25040218916) (w 0xdc015830f071a 0xc01382ff0062 0x14252800b0072 0xfba015c0090956)) (q (w 0x14402b8019001e 0x5740e08443009a 0xfc431a827904e2 0x3e027839b0c76) (w 0xde013815d08f1 0x64159847b0111 0x704221800707de 0xeec050827904e2))) (q (q (w 0x15c01b83b706a6 0x12bc2c3848100a2 0xac253830f001e 0xdf401380030042) (w 0x1425280390016 0x13c1be804b0322 0xdf402540078016 0x17642c5400f8016)) (q (w 0x11ac0e08271073a 0x3c028805707de 0x18f40d081a70412 0x18c4184849d005a) (w 0x8401584a7000e 0x6440018027009e 0x12ac00284a50016 0x47a003c0390012)))) (q (q (q (w 0x9431881cd0612 0x57c25783f1061e 0x9c2a48161006e 0x2c2c384810006) (w 0x1425281910072 0x18f415985848007 0x22c15981ba8013 0xc2408980d90036)) (q (w 0x9c0018009093a 0x64401c85870902 0x3a001c005094a 0xe0058003008e) (w 0x9e413880350a1d 0x8c18783f10c7e 0x74018839b0082 0x122c006801300a6))) (q (q (w 0x64401380070006 0x14252800b0072 0xc07884ac8007 0x5c001c00b004e) (w 0x44424e4005895a 0x261b882ce800f 0xdf416782ff0065 0x128a005c0270006)) (q (w 0x9c021800b0022 0x2c02c84aa8017 0x2618380088017 0x5bc0be861f0941) (w 0xb42006c00b0916 0x12ba007c2cf0696 0xc3c1a486350b7e 0x62c0ae82cf05a2)))))) (q (q (q (w 0xc006837d001e 0xd3a008c027000a 0x42009c18b0076 0xa400a40118516) (w 0x62c2c780070902 0x34013854902ba 0x56002800b0916 0x1c24082fd08b9)) (q (w 0x4a40c5858f0202 0x122c006802702ba 0x4425280150016 0x561be82d0800f) (w 0xc00383bb061e 0xbc2ba4007800a 0x96c11984a7043a 0xc013837d003e))) (q (q (w 0x441c7800b0916 0x1c136800d025e 0xd240094007804e 0xdf41678015001e) (w 0x76c272831d02de 0x9c00384af0536 0x4425280050006 0x1e00484aa800b)) (w 0x160018027000a 0x1c00280010945 0x2f8003004e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885731 : (runProg 5 (evenMask 217) (s1885731,get4 s1885731 0) p1885731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h81 h92 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u43 := (R (R u81 Z3998 81) u107 107)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885731 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z2000 101),Z3427,(R u1 Z3 1)⟩,⟨Z565,Z2356,(R u81 Z3899 81),Z565⟩,⟨Z1182,(R u114 Z2675 114),Z1182,Z1182⟩,⟨(R u96 (R u79 Z1589 79) 96),(R u121 Z2982 121),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩⟩,⟨⟨(R u36 Z151 36),(R u57 (R u43 Z2076 43) 57),Z3517,(R u36 Z151 36)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u43 Z2399 43),(R u81 Z3986 81),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R Z1256 u17 17),Z2812,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u36 Z1771 36),(R u57 Z3117 57),(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R Z375 u136 136),(R u43 Z2185 43),Z3663,(R Z375 u136 136)⟩,⟨(R Z959 u17 17),(R (R Z2485 u80 80) u128 128),Z4041,(R Z959 u17 17)⟩,⟨Z1355,(R Z2882 u184 184),Z1355,Z1355⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3207 u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R Z481 u14 14),(R u37 Z2284 37),Z3773,(R Z481 u14 14)⟩,⟨(R u21 Z1050 21),(R (R Z2619 u59 59) u179 179),Z4167,(R u21 Z1050 21)⟩,⟨Z1518,(R u121 Z2930 121),Z1518,Z1518⟩,⟨(R u37 Z1960 37),Z3318,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z2022 36),Z3470,(R u1 Z39 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2367,Z3917,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1195,(R u114 Z2686 114),Z1195,Z1195⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R u121 Z3036 121),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨Z158,Z2117,Z3524,Z158⟩,⟨Z897,(R u79 Z2424 79),(R u81 Z4010 81),Z897⟩,⟨Z1305,Z2824,Z1305,Z1305⟩,⟨(R u43 Z1782 43),(R u121 Z3132 121),(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3670,(R u1 Z415 1)⟩,⟨Z995,(R u114 Z2579 114),Z4049,Z995⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2897,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1906 37),Z3227,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u78 Z504 78),(R u101 Z2304 101),Z3816,(R u78 Z504 78)⟩,⟨(R u21 Z1080 21),(R (R Z2644 u83 83) u113 113),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 Z1539 96),(R u121 Z2937 121),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u37 Z1971 37),Z3322,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u36 Z2030 36),Z3488,(R u1 Z90 1)⟩,⟨(R (R Z614 u80 80) u92 92),(R u78 Z2374 78),Z3924,(R (R Z614 u80 80) u92 92)⟩,⟨(R u96 Z1226 96),Z2767,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1712,(R (R Z3100 u92 92) u128 128),Z1712,Z1712⟩⟩,⟨⟨Z162,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598,Z162⟩,⟨Z942,Z2439,Z4017,Z942⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2837,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1822 36),Z3168,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z462,Z2265,Z3746,Z462⟩,⟨(R (R Z1014 u28 28) u148 148),(R u114 (R (R Z2592 u82 82) u113 113) 114),Z4063,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R Z2911 u128 128),(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1911 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z520,Z2332,Z3823,Z520⟩,⟨(R u21 Z1131 21),(R u36 Z2653 36),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1566,(R u121 (R u114 Z2974 114) 121),Z1566,Z1566⟩,⟨(R Z1983 u167 167),Z3328,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2057,Z3500,(R u1 Z104 1)⟩,⟨(R (R u78 Z720 78) u80 80),(R u43 Z2387 43),Z3938,(R (R u78 Z720 78) u80 80)⟩,⟨(R u57 Z1242 57),(R u114 Z2790 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u114 Z1755 114),Z3105,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2168,Z3612,(R (R Z326 u5 5) u15 15)⟩,⟨Z954,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4030,Z954⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R Z2856 u87 87) u117 117),(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨Z474,(R (R Z2273 u100 100) u107 107),Z3756,Z474⟩,⟨(R (R Z1038 u82 82) u83 83),Z2610,Z4139,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u21 Z1461 21),(R u57 Z2926 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z1936 101),(R Z3261 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u43 Z532 43),Z2343,Z3866,(R u43 Z532 43)⟩,⟨(R u21 Z1142 21),Z2665,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u121 Z2978 121),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u101 Z1995 101),Z3385,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2011,Z3443,(R u1 Z5 1)⟩,⟨Z567,(R u78 Z2362 78),Z3901,Z567⟩,⟨Z1188,(R u114 Z2677 114),Z1188,Z1188⟩,⟨(R u79 Z1598 79),(R u121 Z3026 121),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨Z155,(R u57 (R u43 Z2080 43) 57),Z3519,Z155⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R Z2406 u15 15),(R u81 Z3996 81),(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨Z1288,Z2814,Z1288,Z1288⟩,⟨(R u43 (R u36 Z1773 36) 43),(R u57 Z3118 57),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩⟩,⟨⟨(R Z376 u136 136),(R u43 Z2188 43),Z3665,(R Z376 u136 136)⟩,⟨(R Z962 u17 17),(R (R Z2486 u80 80) u128 128),Z4043,(R Z962 u17 17)⟩,⟨Z1358,(R (R Z2884 u64 64) u184 184),Z1358,Z1358⟩,⟨(R u101 Z1891 101),(R Z3208 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u78 Z497 78),(R u37 Z2287 37),Z3774,(R u78 Z497 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2641 u113 113),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u121 Z2931 121),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u37 Z1961 37),Z3319,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z2023 36),Z3471,(R u1 Z43 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z2368 78),(R u81 Z3921 81),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1201,(R u114 Z2688 114),Z1201,Z1201⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u121 Z3038 121),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u36 Z159 36),Z2135,Z3525,(R u36 Z159 36)⟩,⟨(R (R Z906 u17 17) u50 50),(R u79 Z2428 79),(R u81 Z4012 81),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2829 u53 53),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z1785 43),(R u121 Z3137 121),(R u43 Z1785 43),(R u43 Z1785 43)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3690,(R u1 Z420 1)⟩,⟨Z1001,(R u114 (R Z2588 u113 113) 114),Z4056,Z1001⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2898,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1907 37),Z3231,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z512,Z2325,Z3817,Z512⟩,⟨(R u21 Z1081 21),(R (R Z2646 u83 83) u113 113),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u121 Z2940 121),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u37 Z1972 37),Z3323,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2035,Z3491,(R u1 Z92 1)⟩,⟨(R (R Z617 u80 80) u92 92),Z2382,Z3931,(R (R Z617 u80 80) u92 92)⟩,⟨Z1227,Z2768,Z1227,Z1227⟩,⟨(R u36 Z1723 36),(R (R Z3101 u92 92) u128 128),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨Z184,Z2164,Z3601,Z184⟩,⟨Z943,Z2450,Z4018,Z943⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2840,(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3178,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨Z463,Z2268,Z3749,Z463⟩,⟨(R (R Z1015 u28 28) u148 148),Z2594,Z4064,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),(R u57 Z2923 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u43 Z521 43),Z2335,Z3824,(R u43 Z521 43)⟩,⟨(R u21 Z1133 21),(R u36 Z2655 36),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1571,(R u121 Z2975 121),Z1571,Z1571⟩,⟨(R u101 Z1985 101),Z3351,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨Z141,(R Z2060 u100 100),Z3501,Z141⟩,⟨(R (R u78 Z723 78) u80 80),(R u43 Z2388 43),Z3939,(R (R u78 Z723 78) u80 80)⟩,⟨(R u57 Z1245 57),(R (R Z2803 u86 86) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u57 Z3106 57),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z2169,Z3613,(R u79 Z335 79)⟩,⟨Z955,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4032,Z955⟩,⟨(R (R Z1339 u82 82) u89 89),Z2859,(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨Z475,(R (R Z2274 u100 100) u107 107),Z3757,Z475⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2613,Z4140,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1462 21),(R u57 Z2927 57),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u101 Z1937 101),(R Z3262 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z533 u15 15),Z2346,Z3868,(R Z533 u15 15)⟩,⟨(R u21 Z1143 21),(R u36 Z2666 36),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R (R Z1578 u15 15) u32 32),(R u121 Z2979 121),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u101 Z1996 101),Z3388,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z2016 36),Z3449,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z2365 78),Z3911,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1189,Z2682,Z1189,Z1189⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u121 Z3027 121),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z2096 121),Z3521,(R u36 Z156 36)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u79 Z2417 79),(R u81 Z4000 81),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1294,Z2815,Z1294,Z1294⟩,⟨(R u43 (R u36 Z1774 36) 43),(R u57 Z3124 57),(R u43 (R u36 Z1774 36) 43),(R u43 (R u36 Z1774 36) 43)⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3666,(R Z377 u136 136)⟩,⟨Z989,(R (R Z2487 u80 80) u128 128),Z4046,Z989⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2885 u64 64) u184 184),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1895 101),Z3209,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u78 Z498 78),(R u37 Z2290 37),Z3810,(R u78 Z498 78)⟩,⟨(R u21 Z1077 21),(R (R Z2642 u83 83) u113 113),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u121 Z2933 121),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u37 Z1969 37),Z3320,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u36 Z2028 36),Z3473,(R u1 Z44 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z2369,Z3922,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1206 u32 32),(R Z2698 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u121 Z3040 121),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3547,(R u36 Z160 36)⟩,⟨(R (R Z908 u17 17) u50 50),Z2435,(R u81 Z4014 81),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2830 u53 53),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),(R u121 Z3143 121),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u107 107)⟩⟩,⟨⟨(R Z429 u137 137),Z2261,Z3742,(R Z429 u137 137)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u114 (R (R Z2589 u82 82) u113 113) 114),Z4058,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R Z2907 u128 128),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1908 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z515,Z2329,Z3820,Z515⟩,⟨(R u21 Z1083 21),Z2647,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u78 Z1545 78),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u37 Z1973 37),Z3325,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2045,Z3495,(R u1 Z102 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u43 Z2383 43),Z3933,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u96 Z1228 96),(R (R Z2776 u50 50) u53 53),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z1727 36),(R (R Z3103 u92 92) u128 128),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z2165,Z3608,(R (R Z272 u5 5) u14 14)⟩,⟨Z944,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4025,Z944⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2849,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R u36 Z1840 36) u44 44) u164 164)⟩⟩,⟨⟨Z469,(R (R Z2270 u100 100) u107 107),Z3752,Z469⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2606,Z4134,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1452 21),(R u57 Z2924 57),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1914 37),(R Z3259 u128 128),(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨(R u43 Z522 43),Z2340,Z3825,(R u43 Z522 43)⟩,⟨(R u21 Z1140 21),(R u36 Z2657 36),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R Z1574 u15 15) u32 32),(R u121 Z2976 121),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u101 Z1986 101),Z3372,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨Z149,Z2064,Z3505,Z149⟩,⟨(R (R u79 Z775 79) u80 80),Z2390,(R u81 Z3982 81),(R (R u79 Z775 79) u80 80)⟩,⟨(R u57 Z1248 57),Z2806,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1765,(R u57 Z3111 57),Z1765,Z1765⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u43 Z2181 43),Z3635,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z956,(R Z2483 u80 80),Z4033,Z956⟩,⟨Z1341,(R (R Z2880 u64 64) u184 184),Z1341,Z1341⟩,⟨(R u37 Z1873 37),(R Z3205 u128 128),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z479,(R u37 Z2278 37),Z3765,Z479⟩,⟨(R u21 Z1044 21),(R (R Z2615 u59 59) u179 179),Z4150,(R u21 Z1044 21)⟩,⟨Z1500,(R u57 Z2928 57),Z1500,Z1500⟩,⟨(R u101 Z1938 101),Z3263,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u79 Z544 79),(R Z2351 u14 14),Z3871,(R u79 Z544 79)⟩,⟨(R u21 Z1144 21),(R u36 Z2667 36),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R u121 (R u114 Z2980 114) 121),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u101 Z1997 101),Z3412,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u36 Z2017 36),Z3469,(R u1 Z37 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2366,Z3914,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1194,(R u114 Z2684 114),Z1194,Z1194⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u121 Z3029 121),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z2112 u73 73) u97 97) u107 107),Z3522,(R u36 Z157 36)⟩,⟨Z894,(R u79 Z2418 79),(R u81 Z4004 81),Z894⟩,⟨Z1296,Z2823,Z1296,Z1296⟩,⟨(R u36 Z1775 36),(R Z3129 u53 53),(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3668,(R u1 Z408 1)⟩,⟨Z992,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4048,Z992⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2888,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3210 u128 128),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z501,(R u37 Z2291 37),Z3813,Z501⟩,⟨(R u21 Z1078 21),(R (R Z2643 u83 83) u113 113),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u121 Z2935 121),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u37 Z1970 37),Z3321,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z2029 36),Z3475,(R u1 Z45 1)⟩,⟨(R Z613 u80 80),(R u78 Z2371 78),Z3923,(R Z613 u80 80)⟩,⟨(R u96 Z1225 96),Z2753,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z3052,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3560,(R u36 Z161 36)⟩,⟨Z941,Z2437,(R u81 Z4016 81),Z941⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2832 u53 53),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1819 36),Z3158,(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩,⟨⟨Z459,Z2262,Z3745,Z459⟩,⟨(R (R Z1013 u28 28) u148 148),(R u114 (R (R Z2591 u82 82) u113 113) 114),Z4061,(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z2909 u128 128),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u37 Z1910 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u43 Z516 43),Z2330,Z3821,(R u43 Z516 43)⟩,⟨(R u21 Z1130 21),Z2652,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1553,(R u121 Z2973 121),Z1553,Z1553⟩,⟨(R u37 Z1974 37),Z3327,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2046,Z3496,(R u1 Z103 1)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2385,Z3936,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u57 Z1239 57),(R (R Z2778 u50 50) u53 53),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z3104 u92 92) u128 128),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2166,Z3610,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z945,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027,Z945⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z2855 u87 87) u117 117),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩⟩,⟨⟨Z473,(R (R Z2271 u100 100) u107 107),Z3754,Z473⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2607,Z4137,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1456 21),(R u57 Z2925 57),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1934 101),(R Z3260 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u43 Z528 43),Z2341,Z3854,(R u43 Z528 43)⟩,⟨(R u21 Z1141 21),(R u36 Z2664 36),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R Z1576 u15 15) u32 32),(R u121 (R u114 Z2977 114) 121),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u101 Z1987 101),Z3378,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R u57 (R u43 Z2067 43) 57),Z3506,(R u36 Z150 36)⟩,⟨Z795,(R u43 Z2394 43),(R u81 Z3984 81),Z795⟩,⟨(R u57 Z1251 57),Z2811,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 (R u36 Z1770 36) 43),(R u57 Z3112 57),(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩⟩,⟨⟨Z353,(R u43 Z2183 43),Z3661,Z353⟩,⟨(R Z957 u17 17),(R (R Z2484 u80 80) u128 128),Z4034,(R Z957 u17 17)⟩,⟨Z1353,(R (R Z2881 u64 64) u184 184),Z1353,Z1353⟩,⟨(R u37 Z1879 37),(R Z3206 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R Z480 u14 14),(R u37 Z2281 37),Z3769,(R Z480 u14 14)⟩,⟨(R u21 Z1046 21),(R (R Z2618 u59 59) u179 179),Z4153,(R u21 Z1046 21)⟩,⟨Z1507,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1507,Z1507⟩,⟨(R u37 Z1959 37),Z3317,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),(R Z2353 u14 14),Z3872,(R (R (R Z562 u67 67) u73 73) u107 107)⟩,⟨(R Z1154 u151 151),(R u114 Z2674 114),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u96 Z1586 96),(R u121 (R u114 Z2981 114) 121),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u101 Z1998 101),Z3424,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885731 ok1885731)
