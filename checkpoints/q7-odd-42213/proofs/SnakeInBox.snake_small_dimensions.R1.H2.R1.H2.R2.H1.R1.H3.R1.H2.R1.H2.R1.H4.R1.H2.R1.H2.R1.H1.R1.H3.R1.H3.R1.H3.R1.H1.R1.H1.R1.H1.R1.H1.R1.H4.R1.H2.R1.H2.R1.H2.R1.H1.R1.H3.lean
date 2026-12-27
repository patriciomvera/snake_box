import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416622761) (lf 140202833862863) (lf 3375445)) (node (lf 792713258540826760) (lf 55531042086981) (lf 1007723) (lf 3539325)) (node (lf 122058542629014) (lf 15906480269) (lf 141303956299993) (lf 116560312827956)) (node (lf 11879686309) (lf 9076798002144061472918) (lf 3350935) (lf 15435915366))) (node (node (lf 4630814725) (lf 12685107381) (lf 1585320401457250336) (lf 3318163)) (node (lf 46732801122323) (lf 12027664488512300269574) (lf 1135037413930401964) (lf 126453501706256)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 17114816731) (lf 15033983072)) (node (lf 11879702695) (lf 16846135515) (lf 3227941) (lf 17046683760))) (node (node (lf 11208302727) (lf 8523341883) (lf 57731139018789) (lf 3359079)) (node (lf 153933775536136) (lf 118761216065732) (lf 1144045712696787118) (lf 15033172003)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 1139548160517701820) (lf 125358553464916)) (node (lf 11879686289) (lf 139103322218715) (lf 3391797) (lf 11879686289))) (node (node (lf 9731907717) (lf 17248526513) (lf 61029808136231) (lf 3506545)) (node (lf 12684796045) (lf 1925339) (lf 2023635) (lf 12080971828)) (node (lf 1433773) (lf 121510330671253) (lf 141304359002361) (lf 139652339056726)) (node (lf 1387141674136010772) (lf 1826911) (lf 3350935) (lf 1387141674136010772)))) (node (node (node (lf 1335429) (lf 4228358203) (lf 17114587355) (lf 3490133)) (node (lf 936845489248239752) (lf 14295867589) (lf 2056427) (lf 3441023)) (node (lf 6509830161) (lf 7449747535) (lf 1153058410315055288) (lf 126455917625396)) (node (lf 11611185293) (lf 15101272279) (lf 3547567) (lf 138553901154406))) (node (node (lf 13221568645) (lf 16980091067) (lf 141302345441489) (lf 3473761)) (node (lf 46732801122309) (lf 13893165191) (lf 62129856897071) (lf 16644177936)) (node (lf 125905692598437) (lf 62127843418129) (lf 2072701) (lf 15436636262)) (node (lf 11745419407) (lf 9224371956933029675162) (lf 3309863) (lf 11745419407))) (node (node (lf 13355835527) (lf 17114325179) (lf 13134550210374361710628) (lf 3506535)) (node (lf 153933775536136) (lf 118761216065672) (lf 13577312605488510795824) (lf 15435874339)) (node (lf 127005338427527) (lf 14295916691) (lf 69826438225983) (lf 14227996756)) (node (lf 3557187603) (lf 16980353243) (lf 3359031) (lf 3557187603))) (node (node (lf 11611021453) (lf 140750240579760) (lf 127008828350631) (lf 3473779)) (node (lf 103364428988556) (lf 6241787981) (lf 2056371) (lf 14362673238)) (node (lf 1532079) (lf 990909030104334484) (lf 141304224751841) (lf 15772418144)) (node (lf 101716973625493) (lf 69825498701911) (lf 3293509) (lf 101716973625493)))) (node (node (node (lf 1597575) (lf 12685107379) (lf 9371954918371161194702) (lf 3424599)) (node (lf 10403111059) (lf 15369543813) (lf 62129722662957) (lf 10939924496)) (node (lf 417827) (lf 14966989007) (lf 8523849851) (lf 16644472884)) (node (lf 8707709976289488437388) (lf 136904298930389) (lf 3375385) (lf 2031723))) (node (node (lf 11074183301) (lf 1548461) (lf 1153045214564909264) (lf 3195235)) (node (lf 12147925125) (lf 127008023044231) (lf 69826438291503) (lf 1376419)) (node (lf 125906229436549) (lf 15101206733) (lf 1711436586065559612) (lf 2031683)) (node (lf 8781505959783715618958) (lf 68725718605909) (lf 3244331) (lf 8781505959783715618958))) (node (node (lf 7305658333200028598407) (lf 17114325179) (lf 130307497435301) (lf 3309933)) (node (lf 12550627475) (lf 1695949) (lf 1007699) (lf 917539)) (node (lf 101716705222821) (lf 1744981) (lf 1720444884026638398) (lf 123159664394326)) (node (lf 12148170899) (lf 139103322218701) (lf 3506487) (lf 12148170899))) (node (node (lf 113809185431687) (lf 581699) (lf 1071983720075411622) (lf 3187075)) (node (lf 120958896734348) (lf 7315628109) (lf 1126035161941164210) (lf 1376363)) (node (lf 1053944579064430754) (lf 188022797295698) (lf 1157564759124410592) (lf 139653010145376)) (node (lf 846776247694688404) (lf 12913288357932669026382) (lf 3293511) (lf 846776247694688404)))) (node (node (node (lf 1409359877) (lf 68723570860085) (lf 53332689952801) (lf 3178845)) (node (lf 7748434236364146507923) (lf 1630279) (lf 110016824868412175078228012) (lf 116557896908816)) (node (lf 1466531) (lf 16040714439) (lf 8523833403) (lf 14228676692)) (node (lf 7449485359) (lf 6376104027) (lf 3490073) (lf 17046683755))) (node (node (lf 2617319431) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 954862087049461892) (lf 14564253833) (lf 131407143362735) (lf 14227767331)) (node (lf 8412526040113556504708) (lf 1728595) (lf 139104127525053) (lf 17046683715)) (node (lf 97318524493969) (lf 68725718556749) (lf 3211569) (lf 97318524493969))) (node (node (lf 92918464454791) (lf 17248542905) (lf 129757741613220) (lf 3408241)) (node (lf 10403094669) (lf 1695939) (lf 679987) (lf 16912449571)) (node (lf 828755251310133384) (lf 1531274456545771540) (lf 9445881521099733975230) (lf 15772336214)) (node (lf 33538661834789) (lf 14832804045) (lf 3309885) (lf 33538661834789))) (node (node (lf 13892706439) (lf 1630403) (lf 197919140266084) (lf 3416479)) (node (lf 14966513807) (lf 15906480325) (lf 17114783975) (lf 16912810108)) (node (lf 7315267629) (lf 9076798002144061571270) (lf 3227907) (lf 15301738596)) (node (lf 20804255794) (lf 15101321435) (lf 3244363) (lf 20804255794))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711622837) (lf 15101321423) (lf 3391829)) (node (lf 936828446616682632) (lf 55531042021381) (lf 1941739) (lf 3359103)) (node (lf 122058542629006) (lf 8707854109071898083468) (lf 136905775325369) (lf 117659824472116)) (node (lf 12685025453) (lf 9076798001593970114710) (lf 3416479) (lf 15772467302))) (node (node (lf 9463472261) (lf 1548475) (lf 1585320401323032608) (lf 3375457)) (node (lf 3556941829) (lf 12027736546106338197510) (lf 1957999) (lf 9664552976)) (node (lf 10773348923200854310916) (lf 1712209) (lf 17114816699) (lf 15301640259)) (node (lf 12819243183) (lf 14832853147) (lf 3309861) (lf 16913465468))) (node (node (lf 13355786375) (lf 8523341871) (lf 59930162274341) (lf 3408231)) (node (lf 18790744084) (lf 972891882010476680) (lf 62129856946257) (lf 15033720928)) (node (lf 96218610196615) (lf 5839151123) (lf 1153060608667254972) (lf 126458065109076)) (node (lf 11879653521) (lf 15101305051) (lf 3424565) (lf 11879653521))) (node (node (lf 11342520453) (lf 17248493745) (lf 13208364209916567371846) (lf 3539313)) (node (lf 14832279693) (lf 1053962173398220994) (lf 2023603) (lf 1376323)) (node (lf 1417379) (lf 990910679573217476) (lf 17249067261) (lf 125359358771296)) (node (lf 101716973740197) (lf 53332690034775) (lf 3547567) (lf 101716973740197)))) (node (node (node (lf 1597573) (lf 4094124083) (lf 14967038159) (lf 3539285)) (node (lf 10134659219) (lf 15369609413) (lf 1941613) (lf 3473791)) (node (lf 158336117121040) (lf 6375989319) (lf 136905708208312) (lf 12080472116)) (node (lf 15906218149) (lf 136904298930391) (lf 3383707) (lf 139653412798566))) (node (node (lf 10000375941) (lf 12685058221) (lf 1013431976714764496) (lf 3490145)) (node (lf 12147925139) (lf 15503909063) (lf 69826572574799) (lf 138548129792016)) (node (lf 99517145063557) (lf 62128917192721) (lf 68726792364093) (lf 1597547)) (node (lf 16040452263) (lf 1810525) (lf 3326247) (lf 16040452263))) (node (node (lf 11208417415) (lf 1564847) (lf 13134568224772871192612) (lf 3539303)) (node (lf 1269907) (lf 118761216049288) (lf 13577312605488242360368) (lf 15436374118)) (node (lf 783718705347707014) (lf 14698602707) (lf 1720444884832075870) (lf 16644735060)) (node (lf 483379) (lf 123709890928845) (lf 3408183) (lf 483379))) (node (node (lf 13758505101) (lf 140750240546992) (lf 131407143297191) (lf 3506547)) (node (lf 120956615032972) (lf 7315529805) (lf 1859795) (lf 15033761888)) (node (lf 1925295) (lf 990910679573102740) (lf 17249050873) (lf 15033303136)) (node (lf 846777897163571364) (lf 69825498701903) (lf 3342661) (lf 846777897163571364)))) (node (node (node (lf 1335443) (lf 16845873339) (lf 1843297) (lf 3473751)) (node (lf 12013723795) (lf 125908377247941) (lf 68727060930637) (lf 11275468816)) (node (lf 811043) (lf 16040730831) (lf 8389615707) (lf 138550545711156)) (node (lf 1433647) (lf 16711885013) (lf 3408153) (lf 2031851))) (node (node (lf 13221666949) (lf 16980091053) (lf 1153045214430691536) (lf 3228003)) (node (lf 14295408773) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 12080021539)) (node (lf 6641602578041397330052) (lf 14027432081) (lf 1711436585126035516) (lf 2031811)) (node (lf 1450033) (lf 53332555767885) (lf 3260715) (lf 1450033))) (node (node (lf 1122313) (lf 17114325167) (lf 129757741859012) (lf 3162479)) (node (lf 14698373275) (lf 1679555) (lf 1007667) (lf 1335408)) (node (lf 6789194545579406164104) (lf 51132995625029) (lf 141304358985951) (lf 125358687682646)) (node (lf 12550824083) (lf 15101305037) (lf 3522871) (lf 12550824083))) (node (node (lf 11745239183) (lf 680003) (lf 1108012517094375590) (lf 3219847)) (node (lf 12819062935) (lf 14027432133) (lf 17114800375) (lf 1925288)) (node (lf 1417261) (lf 188022327492678) (lf 3162371) (lf 126459138850916)) (node (lf 846777897163456660) (lf 12913288357382577635406) (lf 3342663) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 68723570810925) (lf 53332555735073) (lf 3277149)) (node (lf 1220629) (lf 56630687948871) (lf 139104127590605) (lf 117657408552976)) (node (lf 1859747) (lf 16040845519) (lf 17114833147) (lf 14362001475)) (node (lf 4228243495) (lf 6241869907) (lf 3522841) (lf 17047576702))) (node (node (lf 4764803079) (lf 16980091061) (lf 15504023779) (lf 3457381)) (node (lf 14429642899) (lf 14027366537) (lf 140203773255855) (lf 14228414548)) (node (lf 1368103) (lf 5839167571) (lf 1153060609606910172) (lf 17047249022)) (node (lf 11879702673) (lf 12839366271999406669900) (lf 3244337) (lf 11879702673))) (node (node (lf 9731907719) (lf 17248542897) (lf 1892455) (lf 3441009)) (node (lf 12684845197) (lf 1794255) (lf 1666398938913718322) (lf 16912769148)) (node (lf 828759099802173576) (lf 1531270608053633044) (lf 9445881521099197104318) (lf 14362214486)) (node (lf 1387141674136125476) (lf 16980353237) (lf 3211583) (lf 1387141674136125476))) (node (node (lf 927837190414786694) (lf 1728707) (lf 893035) (lf 3441021)) (node (lf 14966841487) (lf 13758931085) (lf 17114783959) (lf 17047027838)) (node (lf 4094009381) (lf 8191327264458147414166) (lf 3252619) (lf 16644866148)) (node (lf 20804157478) (lf 123710025162959) (lf 3260747) (lf 20804157478))))) (node (node (node (node (lf 1106053) (lf 136901614280873) (lf 17114603743) (lf 3424597)) (node (lf 936845489248256140) (lf 11953868503918561476612) (lf 1958123) (lf 3383707)) (node (lf 122058542596238) (lf 1695823) (lf 140754200477912) (lf 123157382692916)) (node (lf 15906250925) (lf 14564384981) (lf 3449251) (lf 15435956326))) (node (node (lf 10000343173) (lf 16980091067) (lf 141302345490649) (lf 3408225)) (node (lf 5704425477) (lf 14430101703) (lf 69826572574823) (lf 15771762704)) (node (lf 99517413531813) (lf 62128917192783) (lf 16846119099) (lf 15302418532)) (node (lf 16040468655) (lf 16846151899) (lf 3211559) (lf 17047683198))) (node (node (lf 10134610055) (lf 1432213954964701230) (lf 13134568226422340206660) (lf 3424615)) (node (lf 18790645768) (lf 114362498449544) (lf 13577312605488510992464) (lf 15301640227)) (node (lf 127005338443943) (lf 14430150867) (lf 2089087) (lf 14227955796)) (node (lf 1466419) (lf 139103053766869) (lf 3506485) (lf 1466419))) (node (node (lf 11342585993) (lf 104466222612656) (lf 13208364209916567371814) (lf 3359091)) (node (lf 14832607381) (lf 1679437) (lf 2056419) (lf 1597608)) (node (lf 1532077) (lf 990910679573217428) (lf 17249067257) (lf 126458870415456)) (node (lf 101716973740181) (lf 69825498701915) (lf 3178821) (lf 101716973740181)))) (node (node (node (lf 1204359) (lf 8254890043) (lf 17114587351) (lf 3359063)) (node (lf 10403094675) (lf 15369674949) (lf 68727060930661) (lf 3506559)) (node (lf 303139) (lf 7449731143) (lf 140754200232120) (lf 15772057652)) (node (lf 15906349229) (lf 16711885015) (lf 3178761) (lf 917611))) (node (node (lf 11074117765) (lf 1548469) (lf 1153045214564942040) (lf 3514795)) (node (lf 14295408787) (lf 14430036103) (lf 69826572574767) (lf 139647641436176)) (node (lf 125906229469349) (lf 15101206735) (lf 1711436586065690716) (lf 917571)) (node (lf 16040583343) (lf 53332555817045) (lf 3162411) (lf 16040583343))) (node (node (lf 13355901063) (lf 17114325167) (lf 13134568226422339960868) (lf 3228009)) (node (lf 1532059) (lf 647245) (lf 13577312604388730732592) (lf 1335403)) (node (lf 1035923583015338118) (lf 14430134419) (lf 1720444884832075838) (lf 138552693194836)) (node (lf 417811) (lf 139103322218709) (lf 3424567) (lf 417811))) (node (node (lf 918828891648401540) (lf 140750106329264) (lf 1108016365720846534) (lf 3252619)) (node (lf 120958896783508) (lf 6241755205) (lf 1859763) (lf 15302197348)) (node (lf 1532067) (lf 1761367) (lf 17249050849) (lf 16644833376)) (node (lf 846777897163571348) (lf 69825364451415) (lf 3211591) (lf 846777897163571348)))) (node (node (node (lf 1597587) (lf 9224227824150620029082) (lf 53332690051153) (lf 3490135)) (node (lf 14161207443) (lf 125908377182341) (lf 68727060930605) (lf 98965710602256)) (node (lf 1351843) (lf 14027448463) (lf 8389615675) (lf 139650057355316)) (node (lf 3288719399) (lf 16711950553) (lf 3424537) (lf 16912449643))) (node (node (lf 13221798021) (lf 2072765) (lf 1859683) (lf 3375461)) (node (lf 14295670933) (lf 14564253893) (lf 140203773452495) (lf 12080930868)) (node (lf 8412490009117514285188) (lf 15101206673) (lf 141304224653501) (lf 16912449603)) (node (lf 1369121227842879504) (lf 68725987057749) (lf 3309867) (lf 1369121227842879504))) (node (node (lf 1140924423) (lf 12819341489) (lf 129757741858980) (lf 3285391)) (node (lf 12550627475) (lf 1794253) (lf 811091) (lf 2031651)) (node (lf 828759099802173604) (lf 51132995510293) (lf 9445881521099734106334) (lf 126458199326806)) (node (lf 837768498751226002) (lf 16980386013) (lf 3178813) (lf 837768498751226002))) (node (node (lf 13892722831) (lf 811075) (lf 1108016365720617126) (lf 3375485)) (node (lf 14966546583) (lf 14832771277) (lf 16712130791) (lf 1376368)) (node (lf 3288703013) (lf 188022797295686) (lf 3187075) (lf 15301697636)) (node (lf 4228276263) (lf 123710025195735) (lf 3162443) (lf 4228276263)))) (node (node (node (lf 4630585349) (lf 1423171021246464044) (lf 1585320401457348688) (lf 3342685)) (node (lf 3556941843) (lf 47834057990151) (lf 139104127590573) (lf 123154966773776)) (node (lf 1351717) (lf 14966972559) (lf 16980599003) (lf 14362894422)) (node (lf 7449468967) (lf 6376087635) (lf 3293473) (lf 2031728))) (node (node (lf 4765048839) (lf 16980091053) (lf 1876069) (lf 3506533)) (node (lf 14429642887) (lf 14564237449) (lf 1144045712696983758) (lf 14362001443)) (node (lf 6912598055) (lf 6107603027) (lf 1153060609606910140) (lf 117661971955796)) (node (lf 11879686313) (lf 12839492372788973043788) (lf 3326257) (lf 11879686313))) (node (node (lf 11342520455) (lf 12685090993) (lf 57731273482279) (lf 3457393)) (node (lf 14832328845) (lf 1925327) (lf 2056439) (lf 17046683683)) (node (lf 828759099802157192) (lf 1531274456545656852) (lf 9445881518900173848766) (lf 16644751446)) (node (lf 1387141674136125460) (lf 16980353229) (lf 3244351) (lf 1387141674136125460))) (node (node (lf 1187857) (lf 1859779) (lf 909419) (lf 3473789)) (node (lf 104463940632718) (lf 15906611405) (lf 16577781975) (lf 12080144436)) (node (lf 7315234853) (lf 9076798002144061571222) (lf 3293443) (lf 138553766936676)) (node (lf 20804255782) (lf 140202833862871) (lf 3293515) (lf 20804255782))))) (node (node (node (node (lf 1204357) (lf 16711622825) (lf 14967070935) (lf 3473749)) (node (lf 936845489248256136) (lf 11953940561512599404548) (lf 1925347) (lf 3408255)) (node (lf 999903581216882830) (lf 5436465223) (lf 140754200477880) (lf 125356405981236)) (node (lf 12684992677) (lf 136903762043093) (lf 3514795) (lf 16644882534))) (node (node (lf 11074084997) (lf 139100906021045) (lf 141302345490641) (lf 3440993)) (node (lf 5704687637) (lf 15503843527) (lf 62129856897103) (lf 9664593936)) (node (lf 95119098552453) (lf 62128917192781) (lf 9372081034554964132026) (lf 15435874371)) (node (lf 12819226791) (lf 14967070875) (lf 3227943) (lf 139654889193596))) (node (node (lf 11208351879) (lf 1564859) (lf 13134568226422340206628) (lf 3457383)) (node (lf 18790744072) (lf 118760544960648) (lf 13577312605488510992432) (lf 15302156388)) (node (lf 127004935774343) (lf 14698586323) (lf 69827243532351) (lf 15772319828)) (node (lf 434227) (lf 14832853205) (lf 3522869) (lf 434227))) (node (node (lf 9731940485) (lf 140750240579768) (lf 13208337187768711561254) (lf 3391859)) (node (lf 14832607373) (lf 5436448837) (lf 2056403) (lf 14228455508)) (node (lf 1433763) (lf 972894631594852500) (lf 17249067233) (lf 15033262176)) (node (lf 99517816152213) (lf 53332690001999) (lf 3227973) (lf 99517816152213)))) (node (node (node (lf 1335431) (lf 12819341499) (lf 17114587343) (lf 3408215)) (node (lf 12013707411) (lf 14295801989) (lf 62129722662989) (lf 3539327)) (node (lf 319523) (lf 14027448519) (lf 2056315) (lf 12080513076)) (node (lf 15906218125) (lf 15101272277) (lf 3227913) (lf 1925232))) (node (node (lf 13221601413) (lf 16980091061) (lf 1153045214564942032) (lf 3539297)) (node (lf 117110136283283) (lf 15503777927) (lf 69826438291535) (lf 1376291)) (node (lf 125905424130181) (lf 14027448465) (lf 1711436586065690684) (lf 1597552)) (node (lf 16040452239) (lf 68725987057755) (lf 3195179) (lf 16040452239))) (node (node (lf 13356032135) (lf 2089151) (lf 130307497681061) (lf 3309929)) (node (lf 1794203) (lf 12175328519692063703106) (lf 1007715) (lf 1925283)) (node (lf 97318121824421) (lf 14698569875) (lf 1720444884831944766) (lf 139652204838996)) (node (lf 12550840499) (lf 15101305045) (lf 3473719) (lf 12550840499))) (node (node (lf 9731956871) (lf 565315) (lf 1108016365720846502) (lf 3449251)) (node (lf 120958896783500) (lf 7315497029) (lf 1728691) (lf 15436415078)) (node (lf 1925307) (lf 1540282755446358086) (lf 17249018081) (lf 138553498501216)) (node (lf 828761849185206420) (lf 69825364418639) (lf 3227975) (lf 828761849185206420)))) (node (node (node (lf 873787397950718084) (lf 1548349) (lf 53332690051105) (lf 3539287)) (node (lf 14161240211) (lf 8412670172895966150788) (lf 68726792429645) (lf 13087408144)) (node (lf 1368227) (lf 14966972615) (lf 8523833435) (lf 14227767363)) (node (lf 4228259887) (lf 1794139) (lf 3473689) (lf 16913358972))) (node (node (lf 1105927) (lf 12685058221) (lf 6913040483) (lf 3391845)) (node (lf 117110136283269) (lf 13356277897) (lf 140203773452463) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1008921229322190992) (lf 141304224522429) (lf 16913031292)) (node (lf 11879702697) (lf 68725987057741) (lf 3326251) (lf 11879702697))) (node (node (lf 1188959098322862084) (lf 12819308721) (lf 125909249589412) (lf 3375473)) (node (lf 14698111123) (lf 1925325) (lf 811059) (lf 2031779)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 9445881521099734106302) (lf 14362173526)) (node (lf 1482805) (lf 139103053717709) (lf 3277117) (lf 1482805))) (node (node (lf 11745222791) (lf 1614019) (lf 62129454243941) (lf 3391869)) (node (lf 12819030159) (lf 15906513101) (lf 16712130775) (lf 2031784)) (node (lf 4094042157) (lf 122610110881991) (lf 3195139) (lf 15772450916)) (node (lf 170428463464486) (lf 140202833862875) (lf 3195211) (lf 170428463464486)))) (node (node (node (lf 4630683653) (lf 1423205656064114732) (lf 1585320401457348640) (lf 3211615)) (node (lf 5704425491) (lf 56630687883271) (lf 1067481769849749676) (lf 125353990062096)) (node (lf 55528894341157) (lf 16040714383) (lf 16980598971) (lf 15033172035)) (node (lf 7449600047) (lf 14967087323) (lf 3178789) (lf 16912449648))) (node (node (lf 10134560903) (lf 1564735) (lf 55531981545509) (lf 3539301)) (node (lf 117657878806662) (lf 14564335753) (lf 1076488969238724782) (lf 14362632278)) (node (lf 6912532487) (lf 5704933395) (lf 1153060609606779068) (lf 123159530176596)) (node (lf 97318390276241) (lf 123709890978005) (lf 3375413) (lf 97318390276241))) (node (node (lf 92918464454789) (lf 17248526521) (lf 57731273252903) (lf 3482023)) (node (lf 14832607387) (lf 1794243) (lf 2023651) (lf 17046986878)) (node (lf 10994736881380318609442) (lf 121510599237781) (lf 9408965512754617893054) (lf 138552827412566)) (node (lf 1387137825643986964) (lf 9298167940976811344076) (lf 3277119) (lf 1387137825643986964))) (node (node (lf 97316510998665) (lf 1613893) (lf 876643) (lf 3506557)) (node (lf 122056126677134) (lf 14832738445) (lf 1144050661371723990) (lf 13087703092)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 3326211) (lf 139653278580836)) (node (lf 170428463464486) (lf 15101321431) (lf 3342667) (lf 170428463464486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea614d83e706dd 0x189a3d5c3db0a81 0x107c2cac5950cde 0x189e05383b50186) (w 0x1eb6058812b03e5 0xdc23d7c5110a9d 0x62407447b18676 0x9340b84189830e)) (q (w 0x13442a742498492 0x18de33c8636849b 0xbec03647b38cb2 0x71c05381dc8f6b) (w 0x1ee6342860c8f6f 0x16443ddc6850b91 0x1ef60e380c303f2 0x19e433b47bf814e))) (q (q (w 0x14b43e1c6250f83 0x125c1db841f0f8b 0x138c276846e8f8f 0x1f2e252854c8f93) (w 0x17442a784d303f1 0x18542c285870d12 0x13641b847cd8c22 0xcc05680168f9f)) (q (w 0xd923e8c36306ca 0x71c0fc47d389ce 0x1f5e19d83588fab 0x19d43ecc6850d05) (w 0xdec27083808fb7 0xe061fd82a506f7 0x19623eec28f06cd 0x131429687df8f82)))) (q (q (q (w 0x1f8e0d3814c8fc3 0x1dba3f2c2050a15 0x5c23f3c56b0ade 0x1c023f4c2470496) (w 0x14fa3f5c7110726 0x18023f6c51b0ac6 0x136a3f7c60d0d0a 0x1e9a332c58b0cca)) (q (w 0x14323f8c5650ad6 0x19cc2fb47f3840e 0x1fde11787ec8feb 0x1a0c3fcc6850c45) (w 0x54a3fec4210ff7 0x170a3ffc1bd024a 0x81428648018cde 0x201612785589007))) (q (q (w 0x1fc43d185630f49 0x191c32f8612900f 0x202e3dd85be9013 0x1894406c6790c05) (w 0x160c2e081de901f 0x1fe63fc860c9023 0x18aa409c2ab08e5 0xaac1bf462b8c5a)) (q (w 0x205e288854a902b 0x152a40cc66f0c09 0x19c42ea481b89a2 0x207e1448362903b) (w 0x20860de812502b9 0x14f2411c5110a99 0x1ddc0b848258a36 0x209e08a8125025a))))) (q (q (q (q (w 0x7b2414c2ad06f5 0x6f40b8482b89c6 0x20be144836a905b 0x1d82418c1c703bd) (w 0x195a419c4f309ee 0x20de32088358d0a 0x196241cc12d03d5 0x18842fe483b8cf2)) (q (w 0x20f60af82cf0b6a 0x143241fc1d103d9 0x8bc29f48418ad6 0x57c2c085b69087) (w 0x211628f81708b6f 0xd92423c4a50aa1 0xf64171484987b6 0xbcc164484b878e))) (q (q (w 0x19e42e0484d858e 0x1b5c3998016909f 0x214631685c48e67 0x197c30348538c12) (w 0xab41bf48558c76 0x129423b87e090af 0x182242cc511091a 0x1584283485b8c5a)) (q (w 0x814283485d89e6 0x45408b815890bf 0x1906342864090c3 0x57a342c4d906b5) (w 0x13cc28445b58b6a 0x1a0e41a868290c7 0x51c0ad48358a9a 0x936126837090cb)))) (q (q (q (w 0x219e2c585c903f5 0x1f42434c8010cf5 0x19bc33d47d19096 0x21ae43485309097) (w 0xdaa1d0c3a109e1 0x5c1ec82890166 0x1f441a3834905c6 0x21be1ec882e90db)) (q (w 0x149a438c34705c6 0x5ac0b483a50aa6 0x69c0d082648aa7 0x21d62b2874e90e7) (w 0x104243bc2f90941 0x41407e8317074e 0x21ee146845690f3 0x21c243ec52509e1))) (q (q (w 0xe4c08b87d1016a 0x21c61c9886c8fa3 0x13c08b8279054e 0x2206337861090ff) (w 0x1552441c36f0d12 0x19bc2e648858a36 0x153c0fb85cd8d12 0x115c0c584a0910f)) (q (w 0x8e40b8488988a6 0x1f1420e4227844e 0x222e3e185308f8b 0x17e2446c1c703b5) (w 0xfa41b7488f8cda 0x33c1e483a89123 0x225624d84529127 0x5c20fbc1c703ed)))))) (q (q (q (q (q (w 0x15fa114c229047a 0x61443b457f8b02 0x4b422a815d08ae 0x18ac20e4581840a) (w 0x19d244bc68d10ef 0x18b430a48998f72 0x20fa44ec5d11137 0x1eb400b883f8156)) (q (w 0x228608e81de913f 0x141a3e1c7c30845 0x229627a88a3840e 0x13c08b81a70296) (w 0x22a60d08268914f 0x85c10381170296 0x161c2e281c703ba 0x22ae05383590c12))) (q (q (w 0xcec456c2070dd1 0x9a2455c3b51156 0x19d429888af842e 0xcec1b7860d0b16) (w 0x6841da82030e06 0xddc45588a30296 0x155c28785050a0e 0x13d414c83e1114e)) (q (w 0x229e235804f022e 0x141c455c2070295 0x13d4453855d034e 0x229e235804f022e) (w 0x107a458c0a70fad 0xddc282488b9116 0xe1c28243778aba 0xddc0d388aa9167)))) (q (q (q (w 0xdde02781170a0e 0x1cf4455c3930a09 0x93c2ae437786ee 0x161c30a837507c2) (w 0x22d609d81fd0ba2 0x71c38082050dcd 0x18542c385d103f6 0x8fc2ae83e106ea)) (q (w 0xe4c283813b116a 0x11ac1bb82990a0a 0x5c21bbc8a709ea 0xe4c39e48a78a46) (w 0x22de0a286e8916b 0xdd444ec89d03f5 0x22ee1f488b9838e 0x22f637086fb0532))) (q (q (w 0x141445fc3930dcd 0x1f042c948c189ea 0x231610388c09187 0x1fa22cdc5890b35) (w 0x231e136826b0462 0x141a464c32b0841 0x19ea462c4f5118a 0x14b41ae88cb9032)) (q (w 0x115422b848b04fe 0x14c42688358919b 0x16142c3867b0c12 0x170e3db85c30b8a) (w 0x18141ac84d903f5 0x19ec2c585850b92 0xa2e4c0a70cea 0x1e822bcc57b0af2))))) (q (q (q (q (w 0x85c3db457b891a 0xddc45286fa8c0b 0x123422987528c13 0x1fbc44848cf8916) (w 0x22a2468c33b06b2 0xaac37448a9834e 0xa64053860911a2 0x182646288a5076a)) (q (w 0x22a4468c2170a61 0x18342c586750296 0xaac381833b1122 0xed402781170532) (w 0x233c3ad48d38a22 0x141c10188d2919f 0x13d446288a50c12 0x14b426981fa91ab))) (q (q (w 0x162c2c386750ba2 0x1e843068615091a 0xaac3b0833b06e6 0x4ec14c88d50efe) (w 0x23561bb88c5076a 0x13c404a8097020d 0x5c16a84110a4e 0x115c0f181310942)) (q (w 0x9e415382b508a6 0x69c15585290826 0x5840b4816b0352 0x235437d88d30296) (w 0x229430485050a0e 0x45c27a8377118a 0x14b204ac469009e 0x16242e9409785de)))) (q (q (q (w 0x1eb40e88016820f 0x5140b8416983da 0x78e06680ee8353 0x171a1bbc0a71061) (w 0x172429645278b12 0x172610386ec8b13 0x57a2e9c2070dc1 0x232c1ac45b18b62)) (q (w 0x134429646098a5a 0x20c6300867506b2 0x231626984d90c11 0x227a2fcc5f9059d) (w 0x8840b848cb845a 0x8140b48237846e 0x197632f865c82d3 0x234e21184cd0c52))) (q (q (w 0x102446ac0cf0751 0x81437c48d78a42 0x170433c859291b3 0x237605381de91b7) (w 0x85246fc56b1145 0x127422a48e1819a 0x2396269854e91c7 0xd6c473c80d0b25)) (q (w 0x15d42b9800291d3 0x15d6102889e8ae7 0x1be244fc0cb0201 0x180c1ac48eb840e) (w 0x21cc0a546038b06 0x236408b822d1196 0x16fa465c04f04f2 0x22ec3f848d98f72))))))) (q (q (q (q (q (q (w 0x23ac27a85070276 0x1d7c14c88cb0e26 0x22741b948cb8556 0x23b619d81c711d7) (w 0x30a453c489114d 0xd62477c35911ce 0x23440f648f191ce 0x7ec04d81c509a6)) (q (w 0x180433a85d106b2 0x183430a858b0b0e 0x159438a820306e6 0xa641da833b0276) (w 0x87440e86528b0f 0x67c18484c30966 0x152c0bf820908f6 0x1074298852d0f5e))) (q (q (w 0x161431186750d12 0x224430686110b16 0xa642c3851107d2 0x23b419d83b508b6) (w 0x1622259c13b0532 0x81c28582b5119e 0x15943b085110dd2 0xed4234813b09ea)) (q (w 0x161615580950966 0x233c2c3c8671061 0x233c4624589876a 0x81428582b50b12) (w 0xed4234813b09ea 0x25425985850e06 0x12cc37482ab1196 0x11a615588cb012a)))) (q (q (q (w 0x5a608b81690295 0x5a22c4c27f06ad 0x1c0c234809b116e 0x9e425987590b0a) (w 0x232c04a82ab009e 0x155a234c56b02d3 0x8d445444b38a36 0x11a408b88df0296)) (q (w 0x5a602784f502d2 0x14141c388bd0dd1 0x52c0d386e70966 0x13d428388df0406) (w 0x11ac027813b022e 0xaac39e446982d2 0x26c1d5836488d7 0x9e415387d08b0b))) (q (q (w 0xe4c285458b809e 0x162e379858a8c1b 0x1832234c56b08d1 0x162c308c4f5040a) (w 0x51411b85748b17 0x13c13c86e7022e 0x15d60b4858b0e8e 0x3222c5c8bb10e9)) (q (w 0xa642c546158146 0x2542ba87010276 0x11ac23481690e9a 0x22d4436409582d2) (w 0x1d64027811704f2 0x11ae06580ec88d3 0x5a445d82a708d1 0xa6409d82ab012a))))) (q (q (q (q (w 0x11a643f809482d3 0x13c08b827910e1 0x194e03480848b17 0x19dc0ee84d30a61) (w 0x7722c1c5830b82 0x1706061859910a2 0x5a42b2879b08d1 0xdd43fc842082d3)) (q (w 0x1f4614a836a88d3 0x1fe637483e90df5 0x15d40b4870d0b15 0x25427a82a71156) (w 0x5a606780ec812b 0xd622bac09b06b1 0x14b22c5c44710aa 0x86c297481d891a))) (q (q (w 0x154c2784851892a 0xb3c3fa861e90ab 0x1a0c26343f387e6 0xe5437547f58a96) (w 0x81c438c50510db 0x141c04a84f510ff 0xffc21548a989ea 0x2542b78770916b)) (q (w 0xbe422a48b79152 0xb2a45ec4571177 0x159445b48c5804e 0x122c0c848a99152) (w 0x232e26b8446916f 0x19bc2e3863903be 0x171e340867b0bc6 0x131a2f1c3870a15)))) (q (q (q (w 0x6040f54835906a 0x233e0c2853d09d2 0x132a46fc4a50a95 0x1a22476c54b0d06) (w 0x10ec23948f38cde 0x212c31c48f589ea 0xd2c1fa83789097 0x1ec43f7835891ef)) (q (w 0x88c11881708fdf 0x23ee202855891f3 0x142a060c8f10181 0x20241b948f1872a) (w 0x73c09a81ea91fb 0x4740f948ff82ca 0x240e18c84c09203 0x241625784b11079))) (q (q (w 0x118a483c7b3098d 0xcc42194909899e 0x18e2486c3d11217 0x23cc32246398cde) (w 0x23b628888ec91e7 0x10ca323c65f0c8d 0x1234297490f87a6 0x18ee32f863a9223)) (q (w 0x9aa32fc4f50a15 0x7043f449138342 0x6c248ac26704da 0x14fa48bc1bb00e6) (w 0x12943a1491987aa 0x10c239491b8e92 0x14b43ef84cc923b 0x248627681ea923f)))))) (q (q (q (q (q (w 0xa491c4ed03dd 0x8fc133457f8afe 0x21a493c217124b 0x10dc232492980de) (w 0x24b615782c89257 0x131a480c2171201 0xc8233bc6771076 0x1fa4135432180ea)) (q (w 0x191633786449077 0x1432337c33b0fdd 0x223c2f347ef872a 0x1572447c287059e) (w 0x1ed22adc55b09ba 0x4640ea455d805e 0x12f624284bc83ab 0x12fa159c2790565))) (q (q (w 0x9dc14b44bf890a 0xe061c48380852f 0x5320a5c1170295 0x1214260414d822e) (w 0x127e241849e8983 0x4d2250c4830941 0x4540994135822a 0x4de08a81368267)) (q (w 0x1f8a09cc1150271 0x13dc45947b5822e 0x178e27b85e28fc7 0x1262459c4851205) (w 0x43c0a0449988f6 0xa1e13782868283 0xa8a150c2710541 0x9bc14242a384e2)))) (q (q (q (w 0x10e623f8438850b 0x2192091c10d0245 0x804410486580ba 0x8e611c88ce9043) (w 0x24120b6c16d11fd 0x15f400148cf88fa 0xe2bb80028afb 0x57a2bbc5ad02bd)) (q (w 0x16cc0af45ad8b5e 0x16be2fa82ce82bf 0xb3a2d9c5f7059d 0x17f416745f58bf6) (w 0xb3e2ff82ce8bef 0x10e22fdc6330871 0x199c26d44398c62 0x17fe33584da8bfb))) (q (q (w 0x17f226dc66909b5 0x18b42cc45fd8cf2 0x15de33885768b33 0xa2d7c6710b5d) (w 0x19cc2d640038ce6 0x16ce33985b28b5b 0x163a21cc6730871 0x19b42d0458f8cda)) (q (w 0x169e33685a68b43 0x17ba2f3c66d0bcd 0x19b432645ef8cda 0x17ee33685fa8c5b) (w 0x17d20afc65502bd 0x18842ce45f58caa 0x17a631085e88b3b 0x15f22f8c6210be1))))) (q (q (q (q (w 0x18842fb457d8c42 0x16ae2f085aa8bef 0x5a2dec5e10b79 0x9ec00b42d985b2) (w 0x9de13b801684f7 0x5a2f0c72b002d 0x9f400b427984f2 0xb4e169801684fb)) (q (w 0x5a16fc2df002d 0x1c9400b46218dca 0x18ce38c80168c63 0x5a326c737002d) (w 0x1cbc00b46558e76 0x19a638e80168ccf 0x5a335c729002d 0x1bfc00b466d8e42))) (q (q (w 0x5e34b80168ce3 0xb8a00ac01505c5 0x2c17146738d6e 0x4600882e28017) (w 0x1782171c6cf0ce5 0x46c13e45e18d9a 0x10e6089843884fb 0x18822fdc1130bf5)) (q (w 0x1b1c31846218d62 0x18ce35d86328c63 0x1952326c6db0c99 0x1b4c33346558dbe) (w 0x19a635f86688ccf 0x19b2335c6cb0cd5 0x1ad4338466d8d86 0x5e34880168ce3)))) (q (q (q (w 0x2c00880150e65 0x41c0fc46738f26 0x14fa348c68f0cf3 0x7ba34bc49f031a) (w 0x1c2235bc12d03a2 0x14ea367c70f094a 0x1f343d846978d2e 0x1bfe01881ea8dcb)) (q (w 0xa120b6c16d039e 0x133c29645e58bca 0x1c6631b87c1088e 0x7ac17e818b093d) (w 0x1374271853d0a7e 0x203434281dc8e3b 0x6144224685909e 0x1562390c5430a7e))) (q (q (w 0x5b40f647258a36 0x6ec0b8416d839e 0x8fc13247298382 0xc9419382ce8e57) (w 0x1cde24784c48e5f 0x224a39dc1cf11c1 0x211628e84070696 0xd361a680bb0131)) (q (w 0x224e05580cb03a2 0x1b5c3c987290d51 0x17dc328849891ff 0x19460e681f88933) (w 0x103412784fb0e49 0xe141b249038ac6 0x24be05a8364920b 0x207a498c2fd0a7d)))))))) (q (q (q (q (q (q (q (w 0x101c339481f87ae 0x129423149338816 0x4432a4935886e 0x22249bc79b0016) (w 0x1c9249cc06700c2 0x16c494493b8ac6 0x24f612782689253 0x2c49fc32f0111)) (q (w 0x2024a0c06700c2 0x2516037894380d2 0x7ea4a3c3270845 0x20a24a4c10f0222) (w 0x1f642c84829817a 0x25361da84229297 0x11ec240852f0f29 0x25462888910929f))) (q (q (w 0x15dc10ec5d50439 0xed438c420d841a 0x57c2ef4719891a 0x8324a9c209048a) (w 0x836299852d0902 0x14c242bc0bd10ad 0x24a439949558a2a 0x2f439949579272)) (q (w 0x9bc1ab49598176 0xaac1bc495b84e6 0x15fc2f5495d89fa 0x257e137801f050a) (w 0x25861a2838506f9 0x65e0cb819503f9 0x7f60cc81951255 0x11124b1c2e70509)))) (q (q (q (w 0xd144824965886e 0x120423e854a920b 0xd561aa895e92cf 0x152a4afc2ab08d9) (w 0xc261f584210612 0x2c00a80110c61 0xd141c2881492d3 0x25b62cc80c292d7)) (q (w 0xbee16282fb052d 0x2124b7c5190a99 0x5413c40dd81ba 0x25ce2ca80c692e3) (w 0x5400580110cd1 0x13942af49758eb2 0x25e61a2838292ef 0x25ee1ee83c90ce5))) (q (q (w 0x25f64ac893306f5 0xb9c296884b0889 0xd144ae4497892e 0x128c2a5497f870a) (w 0x260e083864a9303 0x26161f583e50bed 0x261e1f583e50bf1 0x24de3cd8015126d)) (q (w 0x26261a2838706c9 0x7aa4c5c5611049 0x7ca4c6c119022a 0x8b44c6498f845a) (w 0xa9415689709323 0x54008866692e3 0x144c29649938f1e 0xa942058378932b))))) (q (q (q (q (w 0x11b40d5814a932f 0x203c1ae499988e6 0xb2401482c09337 0x267e14b82c0933b) (w 0xd62469c3b511a5 0x7b24d0c41f101e 0x6b425f46ff8dfe 0x24c6498898a835b)) (q (w 0x1fee20f87fb0a95 0x13024c5c06f0101 0x256c38b49a38626 0x269e09f81fa934b) (w 0xa824d4c5b50afa 0x56a150c463027e 0x18c24d5c0650276 0x22a423749ad8176))) (q (q (w 0xe4c28648a988da 0x100c1968430935f 0x129428887e09363 0x26d62fe86869367) (w 0x1fd625285110fe9 0x26de34387c11221 0x20d2071c0e30105 0x131241ac48d0a22)) (q (w 0x10448e49b98cba 0x218e2b28862923b 0x26ee31187b906e1 0x107a4dec4d106e1) (w 0x158c25949bb9376 0x270603980fc937f 0x1ec24e1c56b0a11 0x10c31049c58f72)))) (q (q (q (w 0x272627986fa938f 0x26ea425c84b0a65 0x248c22b49cb89a2 0x1f0e3e18532939b) (w 0x11ba4e7c4f50a0d 0x114a04ac46d012a 0x1ca446349d18876 0xf6c3f649d38446)) (q (w 0x10ec04a49d5846a 0x29c1ac49d789ea 0x276e255854a93b3 0x118e1ba880908c5) (w 0x237c341c6830989 0xd141b14809894a 0x277e1c6850a93bb 0x99248ac9d31229))) (q (q (w 0x15942ac49d38e52 0x278e146836293c3 0x27142c849e5871e 0x279e479854c938b) (w 0x27a621b8477088d 0xebc1f183411375 0xe641ce835893d7 0x27b621d84f0873b)) (q (w 0x17124f7c1c703b9 0xcc1b2496d92da 0x81c37149f186c6 0x1bf410286e293e7) (w 0x256e1da895a93eb 0x27de139827106e5 0x27e629f822f0df9 0x14fa4fdc56b1085)))))) (q (q (q (q (q (w 0x214c0ee49fd846a 0x2cc147836a90a7 0xcd619a842a93ff 0x28061fd832d0855) (w 0x156a501c4fd12bd 0xa341b34a058802 0x205627e8814940f 0x267a504c4050ab5)) (q (w 0x8cc29e499f933a 0x185a505c49d0a36 0x80c37f46798cf2 0x2836293863e8dff) (w 0x2462507c7f30dc5 0x16fc0ee49198ad2 0xe4c38b4a118cca 0x285610181ec9427))) (q (q (w 0x141250bc5fd0c1d 0x15942824a1989ea 0x2876155884c9437 0x9d413981c70bfd) (w 0x27d644d89f50a22 0x215a507c56f141d 0x127a42bc34509ee 0x8144ef42f985f2)) (q (w 0x28861c68504943f 0x42511c4f70a15 0xdfc1bd83110696 0x13dc1c682c9109a) (w 0xe0a1bfc0410096 0x1ecc262484d817a 0x159450c47b3888a 0x289e4d182c8944b)))) (q (q (q (w 0x9bc13980a706b5 0x28ae28785fc9453 0x6b62aa81ad0ab1 0x9cc13889f506e5) (w 0x27d614684528aab 0x237c288856b0e69 0xe1440f4a2d87d2 0x4244644a2f868a)) (q (w 0x28c626f887a9193 0x20a2519c1c70bf9 0x10aa51ac3ff0712 0x10142174a378662) (w 0x28ee1a483649473 0x115a51ec349140d 0x100c2154a3f8876 0x214e429835a9483))) (q (q (w 0x1cc20c6c18d0941 0xf0c1d44a0f941e 0x1cc41ca8a0e9487 0x13dc1c68508941f) (w 0xeac51489f88a13 0xe4c4d287350e2e 0x27cc2a5850d0a22 0x183c44d880d0d1a)) (q (w 0x1c7c1f484dd13ee 0x13cc39c84a5141e 0x1b8c45184f50e4e 0x27e627b8a20934b) (w 0x284a4d2c9a50e36 0xdbc307880d12b6 0x1c7c1f4827304e2 0x1cd42b28739141e))))) (q (q (q (q (w 0x27da139c9a50ad6 0x1c9c51686891102 0x9cc2aa850b09ea 0x15942b587390e6a) (w 0x9ce4d28a0f0e3e 0x1c6a1b7c65d0991 0xe344f982731446 0x11ca139c2730e36)) (q (w 0xaac27b899906fe 0x15563fe855086ff 0x312139c2730e59 0x80c283473991ce) (w 0x9ce139873091cf 0x5624adc28d0581 0xa344ee49a5828e 0xdf61a5837c93bb))) (q (q (w 0xd8a450c09b1141 0x35410a49f3879a 0x27de03082c281ab 0x7ea507c0a70185) (w 0x543194a138f9e 0x28863a380110016 0x1302128c2510e75 0x73c0f5473b834a)) (q (w 0x6dc4164a29825a 0x25ae27e896a905b 0x28b612082431079 0x4ca522c3910a09) (w 0xcbc1904035806a 0x291e28887fa8643 0x292619683310021 0x1ee43dd87cf03f1)))) (q (q (q (w 0x1e3c00589929497 0x23c0f281d49327 0xf641e38992811f 0x9a4470882c83ab) (w 0x12fa0f2c4ed09ca 0x93225fc1af063e 0x814357424d87d2 0x293e44d87b0949b)) (q (w 0x44419d83e90bfe 0x277c35e4a518226 0x29561c9836494a7 0x119a52bc29906e9) (w 0x206c1b848fd91fa 0xf4424f853c9037 0x296e096887a94b3 0x1b542b68a4d0fdd))) (q (q (w 0x227644e837094bb 0x1ae436e833b07d2 0x217c1c986bd09e6 0x44408788030a12) (w 0x1abc1028a5d0d82 0xd141c28a069007 0x200e40186d494bb 0x200a4afc43b12bd)) (q (w 0x277a401c6d50ad6 0x13d44ef4a5f89ee 0x298e08381fa94c3 0x296e35c8a5b0d89) (w 0x294a532c5cd0a99 0x294e52684f706da 0xdca533c56f0fdd 0xcec2fe4a698c1e))))))) (q (q (q (q (q (q (w 0x299a535c1130222 0xfa446f4a4d949a 0x13d436e86c90a22 0x298c31f4a6d89e6) (w 0x444087848d088e 0x200c36c8113021a 0x26c13f89cc94c7 0x25221abc35906ae)) (q (w 0xcec1ab860b020e 0x1b6452986bd076a 0x81452686c11006 0xd5e53186c5025a) (w 0x8141ab860d0d71 0x4b41ab86b91462 0x152a1abca630d8a 0x239a362c51107d2))) (q (q (w 0xd5c3574a318aca 0x29441c986b886af 0x1b64101850b0a22 0x1b0452986bd1006) (w 0x296c3574a51949a 0x1b24343847714d6 0x294426f84f514da 0x1af440186d90a22)) (q (w 0xd5c52686c114a6 0x1b262e5894886af 0x1b74401c4f31461 0x1f5a1abc6d106ae) (w 0xd5c36a47d7876a 0x8041108a2886af 0x293614683689463 0xf3c3608a6d0da1)))) (q (q (q (w 0xe4c10383650c1a 0x41c34786af0daa 0xce40ef81fb0136 0x434088810f0bfa) (w 0x1ae41ab86b30226 0x13cc50d410f909e 0x1aba089c3930223 0x159428386c1840e)) (q (w 0x1b5428886dd09e6 0x114a087c6c9021e 0x70c0ad46c985ee 0xddc40589488da3) (w 0x4361ab86b3021a 0xeac2c4410f821e 0xc040c7849e86af 0x16261d98946831f))) (q (q (w 0x1b0408689af0d71 0x43608786d90ad6 0xef2087c3110865 0x43436a46b385d2) (w 0xc1c2688890821b 0xa6416343098612 0x1b061da85c28d73 0x13dc36cc20713bd)) (q (w 0x436357810d0d7a 0x237a29dc3dd0a75 0x43436a46af91e6 0x17ee13a85fa821b) (w 0x282a13ac2750871 0xe144ee44398ac6 0x25627a80948ac7 0x278235ec38d1439))))) (q (q (q (q (w 0xe2450046d589e6 0x202e27a89ec8dbb 0x24c2448c4771269 0x11ec24c49318a36) (w 0x125e17484968933 0x11d20f2c11b03c9 0x24c2238c47109be 0x121c0f244758ac2)) (q (w 0x1bdc03286a883cb 0x1bdc02e87329263 0xeb41d982ce926b 0x150c0c780f0928f) (w 0x252609081de8a87 0x27763dd87b91425 0x277e0ef8a0d0891 0x25a24e2c9c50185))) (q (q (w 0xd041b849698eee 0xfc24f6c3e313c3 0x27a21f8c5b30c3e 0x5400b461f9096) (w 0x1a9635280110016 0x2212087c10f0859 0x674265484b8ac2 0x13444ed4195832a)) (q (w 0xcb4200842e910b 0x23ee12788fa93b7 0x131426581790931 0x12663fe88de82f3) (w 0xdee01f804306f5 0x111c17784911079 0x23da177c10d0892 0x27da3fec4fd0556)))) (q (q (q (w 0xfb42a548f7851e 0x17cc15149f78a2e 0xfb41f7883c8be7 0x13ac1b44a01821a) (w 0x1084174841e9417 0x233e08688ce941b 0xa2b9c10d0ae5 0x4342bf4003821a)) (q (w 0x15e608685788aff 0x16d22bec10d0af9 0x4342db45b5821a 0x16c608685b08b6f) (w 0x16b22bbc10d0aed 0x4340af45ad821a 0x836086820c82bf 0xd5241ec10d1079))) (q (q (w 0x4344a94355821a 0x26a608689a892a7 0x1e12086c10d1459 0x50250ec4ab095e) (w 0x186a516c57d0b52 0x1ace359861b8bea 0x15ce02b85730b19 0x1e2a2c6c4f31095)) (q (w 0x19b2425c4f309ea 0x1da400a800b0022 0x294e2bf82ce94a3 0x12c41218a6503ed) (w 0x45c0d44a5b827a 0x16bc30c83ba8353 0xf9c1f185f88c33 0x29ae08387d494c7)))))) (q (q (q (q (q (w 0x252536c23f0c16 0x1da2537c487090a 0x14345378a71872a 0x1e6a537c25b04ae) (w 0x122429e4a73849e 0x120c4fa4a758906 0x17bc15149f5890e 0x29bc3c94a778bf2)) (q (w 0x1f2e28887ca94df 0x29cc41ac4a51069 0x29bc3c1823f0366 0x95453a87970f1e) (w 0x11dc3c74a7384b6 0x29ce537878314e6 0x14442528a650fa9 0x209c279870d0f36))) (q (q (w 0x5ac3c784550a0e 0x8fc243848302de 0x1e5c537878304ae 0x1ddc12d825514ea) (w 0x5ae379879314e6 0x99a0b7c59b0189 0x1b1434387c111a2 0x9563ac83b50a22)) (q (w 0x198212bc4951079 0x13cc2ab448390ee 0x15ac53a470d8aca 0x1bcc1038792904f) (w 0x5ac386879290ef 0x2932244c489090a 0x8d453a470d8136 0x8d441348d18f2e)))) (q (q (q (w 0x1d1a413c7970f26 0xe4c1c68a5104aa 0xb7416b850d072a 0x1e6c3c984a505c2) (w 0x5ac3c788770912 0x4243fd416b904e 0x1d6452883b507d2 0x27d452f856f0e8e)) (q (w 0xb5c23b87770f26 0x144425282e105ba 0x108c1da874684ab 0x19844ba862b0bc6) (w 0x42447684cb07d2 0xb5c2b78a510656 0x95425282e105ba 0x5ac3cd878f0f26))) (q (q (w 0x1a9443b8489104e 0xb5c0d986f30386 0x1e0a0b5c2e105ba 0x15bc1ca816b1432) (w 0x121c24280950ed2 0x17ca0b5c16b0f06 0x5ac3c942558afe 0x115401a845282d7)) (q (w 0xb5e1a185fc806b 0x26fa16ec5fb0bf9 0x23413c42e189f2 0x5fc223408d8066) (w 0x7440f5448982f6 0x3bc01580ec8997 0x17ce4a489a88057 0x14b2330c4771069))))) (q (q (q (q (w 0x1a964b185130762 0x20f2413c4e303d5 0xe4c3a348358952 0x23b610386f290ef) (w 0x1a2444087b110ed 0x1d6425283e90d8a 0x141c27984f70f36 0x1e3c24380950f06)) (q (w 0x2344476850d090a 0x21de476850d14e2 0x1ddc08e848d13d1 0x4ec37989f502aa) (w 0x41c0b587cf03f6 0x220434386370d1e 0x1e5c25286c50d12 0x15943cd83e90ad6))) (q (q (w 0x121c24280950f06 0x21dc2b787690f1e 0x5ac3d8874682d7 0xfa436286891102) (w 0x1e0c252856b0f2e 0x12142b78769012a 0x15943cd878f090e 0x297c3ac416b90ee)) (q (w 0x15320b5c8ed02d6 0x12162528511136e 0x212243c3e90839 0x123c41e46f381ce) (w 0x1f3c348448f8922 0x220c46f46918f9a 0x1d661f483748e8f 0x12be1f584af0a95)))) (q (q (q (w 0x22d23b4c3ef059d 0xe3c19a47778712 0x10841d7872e866b 0x864297441f883e) (w 0x22bc3db47838a2a 0x1e5e28888de8f1f 0x5ec02b858f0b61 0x1f3e053866e8f37)) (q (w 0x169243bc38f0855 0x1e4a441c1410b5a 0x16940a0416b82d6 0x1f4605987d08f27) (w 0x129446f84cf08c9 0x15fc14f8372899f 0x22d61398254915f 0x152a2edc5db0489))) (q (q (w 0x7444748d18a1e 0xe741b980c50616 0x23b606680fc911f 0xd6c176888f0f61) (w 0x175a447c33b06b2 0x175e10f815f82be 0x9b24dbc29b1079 0x19924dfc22f0ada)) (q (w 0x13124fac48108fe 0x142183c307061a 0x8242a7405180de 0x151c3324a658a32) (w 0x9220e6c1cd0ca2 0x5ac0b8424982d6 0x19460b587e882e3 0x16023f4c16b118d))))))))) (q (q (q (q (q (q (q (q (w 0x5ac114458182d6 0x8de0b582368453 0x23e2444c16b1111 0x5ac41d48c782d6) (w 0x89e0b582269077 0x1c82005c16b0015 0x5ac394472182d6 0x460b580108e53)) (q (w 0x250200ac16b0029 0x5ac4b848f982d6 0x25c60b589d29283 0xdfa48ac16b1229) (w 0x5ac416437f82d6 0x274e0b58a48905b 0x14ca0b5c16b0351 0x15dc10e41a99202))) (q (q (w 0x240600a864c843b 0x9ac136822b0491 0x8dc12482668457 0x8ae11581b7037a) (w 0x9224e6c12d1399 0x2926133826d037a 0x46608c811503dd 0x992537c24f04cd)) (q (w 0x29ce3288a71905a 0x7cc0f68125039e 0x80436f809b14eb 0x2c00a862094f3) (w 0x924416826a94f7 0x28c428f8a5894fb 0x6dc11c882d0e42 0x76a11cc22f137e)))) (q (q (q (w 0x4448049bf89a6 0x29c38249018016 0x29fe0a1815894b3 0x1132540c0a70e0d) (w 0x4b451f444d891a 0xed41dc83f09507 0x8c453e43998732 0x2021f8ca490446)) (q (w 0x3340b84a7d80e6 0x29c60668a70950b 0x9a2543c2f70589 0x2a2646380cd105a) (w 0x50253dc01114f5 0x29c40764a8b8336 0x2a36022810094e3 0x3345394a8f8206))) (q (q (w 0x29cc3288a8e94e7 0x2a4653980ec951f 0x99417f81c300d9 0x29cc3288a9101d2) (w 0x8e62b6823885ff 0x162e1d5848b0b15 0x4b4518882d02b9 0x2a4e0de86509523)) (q (w 0x8cc112882d1075 0x5062d581409077 0x27e04f80a50afd 0x952052c17d03b5) (w 0x5ec0914255860e 0x2a560db88c68b57 0x87254bc8b308dd 0x8240cf817f82fe))))) (q (q (q (q (w 0x1ebc40b85310a5a 0x40a54cc511076a 0x4a44714a9b897e 0x1f7e3ef8910953b) (w 0x226c3e0868d1531 0x2a661f487b10c1e 0x54a53ac22d14e9 0x47454781bd0096)) (q (w 0x18ec3d8844d07c2 0x1804303803f0f72 0x26c045835b017e 0x1b5c19d822d14ea) (w 0x1094161415386da 0x19445478267084e 0x24d4025804d0ffe 0x1eb4045827f017e))) (q (q (w 0xdb41168a7502a6 0x2a643b686d70f3a 0x11361e1867282a7 0x70c024855d0585) (w 0x3f40778427084a 0x29cc547826704ca 0x23cc49544258ca2 0x8fc3c384a50f96)) (q (w 0x1ffc13288650276 0xeac49a8425037a 0x1db43ce848d0c12 0x26c05587331532) (w 0xcec11687ad14ea 0x54e0a985110dae 0x9460b888a704a1 0x942212c1c30d51)))) (q (q (q (w 0x93c13281bd036e 0x56a213c6d7045a 0x109c3d2455d8286 0x1cc11b415382a6) (w 0x1aa40e18265010e 0x109e36b83230656 0x19ca3ffc4030ce5 0x8e43b648a78812)) (q (w 0x5044a342398dae 0x211c25584ad03fe 0x1aa20a0c55111ca 0x10840e181ff8212) (w 0x50411f842704ca 0x2ac3998037126a 0x1a343d686d714ea 0x1ee444d81070c46))) (q (q (w 0x1e941f487b10c2e 0x1e7411783ab0fee 0x154604386a8884f 0x1b5c337809b14e9) (w 0x146c38e88048fef 0xf841f487a5100e 0x8bc21e84270fee 0x54c11cc7a30472)) (q (w 0x226c447415384e6 0x172c2e8880d0b32 0x9d613a8792884f 0x1eb436b89351521) (w 0x4b411681f30156 0x1fde02c89448f27 0x54e0a987930ef5 0x5c23c9c4a51211)))))) (q (q (q (q (q (w 0x89c514892111c6 0x89e0ac815d0342 0x9dc0b8893514fd 0x115c47181d10066) (w 0x28a40f9892103d6 0x942402c12d0dae 0x1f643e54251846e 0x218411348e38cea)) (q (w 0x7d43e54227825a 0x19043ec86651256 0x239609d815883eb 0x131a0b7c16f0c2d) (w 0x14c06248f382ea 0x72c4da896e9213 0x299c0a941cb8a32 0x251e02e89a4928b))) (q (q (w 0x268c16882970589 0x11c40d2873b134b 0x1740a38865055e 0x13cc2b0885e936b) (w 0x73c09281709453 0x8dc53fc1ed03e6 0xf840d987f4953f 0x1d943288a8f04ca)) (q (w 0x19b402e89b51042 0x8b453a87ad0156 0x1d8c361876b091a 0x2a862a283510ede) (w 0x6dc326805d0ab9 0x7b43d68a9f03a2 0x157604d8119045a 0xbbc551c11d02b1)))) (q (q (q (w 0x118c267829b0276 0x90c1208437094a 0x1e7c4da81410f12 0x20fc326803700ba) (w 0x19bc1d6822d0f5a 0x1a3454c877d0aba 0x226c08386370c8e 0x1ec430b860f0c26)) (q (w 0xd442a28aa107d2 0x1fda0a0c94504e6 0x200c3b842ef837e 0xc9414d84688abb) (w 0x15943c5446987ce 0x200c1168a788fef 0x1744108a8e936b 0x8b43d6883f0caa))) (q (q (w 0xed433783e10dbe 0x5044a2855d136a 0x15760a9880302a6 0x5042ae88030f4d) (w 0x26c2c5414182a6 0x10dc29e89fb023a 0x1d9426e88271056 0x15ac4e78507045e)) (q (w 0x15ac42f455d8ec6 0x162e04d823b1056 0x15ac4fd84dd0a0d 0x162c33788218756) (w 0x1c74283458b87d2 0x15742c58807045e 0xcec4a281410a52 0xa2c0c6414182a6))))) (q (q (q (q (w 0x137c413845708aa 0x16022aec12d11e2 0x273449182bd857a 0x2a0a2c5c50b025a) (w 0x119215ec43b057a 0x95a478c4a9027a 0x138c2c542578926 0x1aaa2c5c12d03de)) (q (w 0x2ac336492380ca 0x1b0c548805d00c6 0x20fc02e864c928b 0x1b6c1168a910f5a) (w 0x42449149b5876a 0xfa436d89bb1522 0x1ab2491c33b1532 0x14c03280c10212))) (q (q (w 0x248c40186df1522 0x162c04d8945136a 0x5040a9833b0aba 0x162e2b487ee8abb) (w 0x19b633680ab0d6d 0x5a265c22f0995 0x1ade084823b107e 0x26ec1f484cb0ca9)) (q (w 0x162c33688210d6e 0x28a402e806300ca 0x504096855d044e 0x23920a0c1530676) (w 0xf4c00a4153823a 0x299c38842278786 0x93c36a44cb8282 0x1ad42b283f08abb)))) (q (q (q (w 0x132c3828a990e2a 0xfc60a087110e26 0x1cba2c5c3ab13f9 0x162c20e866f013e) (w 0x1b3c26789f7027e 0x1a3438484dd0e1e 0x273c28386470c46 0x15ac30987b91136)) (q (w 0x217438a83e90f62 0x9cc1f884cb0e0a 0x1ce204fc1410e22 0x15320a0c35b0036) (w 0x80404f419d833a 0x132e1ea842c87e3 0x27c1f882070e21 0xfc61e9844c813f))) (q (q (w 0xb2a226c40f114d 0xaa400844cf926a 0x99c24e86508b17 0x191e41d853d8a7a) (w 0xdcc1f7803b14ed 0x164c30780c50f62 0x2a412a466d8676 0xdcc21b803d0142)) (q (w 0x199432e81fb03ba 0x19f408385270f72 0xcec48886810cea 0x1da2050c1c7091a) (w 0xcec33687b1115e 0xb2c18782b28153 0x128c2384255858e 0xfbc14d84628567))))))) (q (q (q (q (q (q (w 0x199621387d488c7 0x223a32dc8010cb5 0x17143dc859910b6 0x29c3db86b78b7e) (w 0x1ce627588888dab 0x1ec23b4c4df08ad 0x279c49548019132 0xe6618583989043)) (q (w 0x7ea0a6c1a10299 0x3cc07641a18276 0x54c1bb40f394e2 0x1cc421386b703f6) (w 0x2e20a9c1c7014e 0x20ee04580bf000a 0x29c3db80a10d6d 0x124c0868a6a8143))) (q (q (w 0xc14305888f87da 0xfc41ac866f0c12 0x85c10d80f30756 0x1e94288883b0142) (w 0x1b5c2b380a70f3a 0xcec1b683510e62 0x20f244cc09f03ae 0x118c453c3b90762)) (q (w 0xcec24684370c12 0x2fa231c4a50a22 0x244067842b13a6 0x223a07ac0ed01ea) (w 0x19bc304860b07de 0x2262215c3ab06b2 0x296c231488f8ade 0x13417d44638a22)))) (q (q (q (w 0x10a405f800500ba 0x3c407680f50122 0x10f424686090756 0xdb40eb883b0676) (w 0x13604f851106a2 0x48c062802111d1 0x15dc0ab859f00a6 0xddc121813b023a)) (q (w 0x109c35b87d503f6 0x28410c821b009a 0x1e743d28511038e 0x1cc42b3825f04c6) (w 0x15bc04f80a70676 0x10ac079404d911e 0x20ec05082170436 0x15943b8876b0a22))) (q (q (w 0x1c7c3618a59040e 0xdb41a8804d0eda 0x13604f81d70676 0x17f41bb843f06b5) (w 0xec4336884f101a 0x123423186090772 0x8640e380a70676 0x3b628880a10436)) (q (w 0x167c09180210281 0x1f541bb82430aee 0x86c07684270d6e 0x1e9428880a10432) (w 0x159c053879d01e7 0x15bc04f833b0e62 0x3f418e807a81eb 0x70c02e8a730202))))) (q (q (q (q (w 0x9940ac81bd036e 0xddc11f813b023a 0x1adc10b87d503f6 0x71c07680a1084e) (w 0x15943b8876b0a22 0x1c7c3618a59040e 0x75c02680f50eda 0x1f9c3d1404d813e)) (q (w 0x85c395404d809a 0x2862a2857080f7 0x66c4a940f58826 0x5063ea81fb0247) (w 0x254a07ac0f50f49 0x7ec20c821b032a 0x71c3ea8a0f0f6e 0x149c2cd81070cde))) (q (q (w 0xd64303865d0c16 0x1e8c1da833b014e 0x13407a879d0a8a 0x130c30440f5813e) (w 0xed419d85110d8a 0x20343ec8625083a 0xed419d83590c02 0xbee1f4866e832b)) (q (w 0x106605383b50f42 0x108a0cac3e90329 0x1eda214c1090656 0x1ab40e187d500f6) (w 0x189420c81950852 0x182c40681070a4e 0x81c19d83b506b2 0x70c4d5407b814e)))) (q (q (q (w 0x42408386ab03f6 0x71c3d889c50c2e 0x29c03d880707d2 0x13404f82070aca) (w 0xcec079404d81ea 0x3ce04f80a70e62 0x148446b84e111f5 0x276c21783310ce6)) (q (w 0x2a2408140f5880a 0xfc425d831f0833 0x10142ad86d701ea 0x1e8c02680f3049e) (w 0x70c3c740f38f3a 0x189421486a9049e 0x1e94305880d0a4e 0x1db41da819506b2))) (q (q (w 0xcec053879d01e6 0x3ce3d1804d013e 0xdcc3d8839906b1 0x16fc2e287b910b6) (w 0x65606780ea81eb 0x48a07ac33b01e9 0xfc60fd83998436 0x10ae08a811702a9)) (q (w 0x71c3ea83f10f6d 0xfc63058527020e 0x3b63b5871f01d9 0x1edc231c2171491) (w 0x1c7c07680f50ee2 0x81c02687ef0d86 0x3b604f80a701e6 0xd641f8854500f5)))))) (q (q (q (q (q (w 0xcec05380ed076a 0x1f5203dc0f3013e 0x109c076c217124a 0x13413980f58daa) (w 0x29c03d80f3040e 0x1343f7407b813e 0x1aaa1f8c0f3040e 0x1b6c4e28109122a)) (q (w 0xfc43b783e9014e 0x3cc103804d013e 0x81c3f743f180f6 0x15de27985068977) (w 0x81c03d83f10f4e 0x294a026c0f3009a 0xaca03dc29f0536 0x1d404340f38532))) (q (q (w 0xfc633c87b08567 0x201c2b683e90ed9 0x19b6026859f8a52 0x19e6026856d0ed9) (w 0x175426284ab0b5d 0x29940bd821f0886 0x71c05381dd11ba 0x1a341ad89c50836)) (q (w 0x226c293880d0cba 0xeb430b860f0c26 0x1cc433787b10766 0x27c3368679014e) (w 0x1e7429488070676 0x90c0af4443809a 0xddc532817b043e 0x149c34686d50f9a)))) (q (q (q (w 0x201c3d886171136 0x110c0afc7310a52 0x110e026809f0cda 0x175609f829f11d5) (w 0x13e425b82530965 0xa1e2f382868967 0xcb4339851d13f9 0x1db41f0842f0662)) (q (w 0x175a1eac76d07aa 0x184e10485d782f6 0x7ec3db83770336 0xfc430b81070a4e) (w 0x14a40e383d50f62 0x19b604f8443009a 0x9a425f81b70831 0x24ec27c855b046a))) (q (q (w 0xf841f487a5049e 0x109413444198dae 0x27141f88109047e 0x19b40e382350832) (w 0x13404f8443014e 0x110e032815c884b 0x109402685290fcd 0x14a41f487f08cdb)) (q (w 0x19e63368425009a 0x1e6a301c6030b95 0xddc1ad801d0072 0x20340fd80c50f6e) (w 0x90c083859b0a4e 0x42430b860f0482 0x71c4e287b10dca 0x19b433c80a7100e))))) (q (q (q (q (w 0x134294809f0676 0x4ec0298aa2809b 0x149c0fd80c506ee 0xdc430b81070b36) (w 0x19b60e380a70676 0x19e63f48a9304cd 0xfa411a885d0dbe 0x233c468466d8cda)) (q (w 0xddc10b817b0a7e 0x226c293868d0f6e 0xeac1d683b30c2e 0xfc433783710482) (w 0x71c053833b07d2 0x14fc29386048d6f 0x19bc1b883ab0c2e 0x180a302c0a70676))) (q (q (w 0x8fc3df87d5082e 0x13cc30283e10ab2 0x180e053833b0a36 0x143c34689810129) (w 0x19b2395c89b09ca 0x734054478f840e 0x2a614187bb0f72 0x1b0c0e6c2350cf1)) (q (w 0x134141c50d072a 0x1e6e04f804d0f1e 0x16fc42782810151 0x29c19d87b710a6) (w 0x1e6a054c3ed038e 0x8d448c4281840e 0x4ec14c88ea8f37 0x1c9241dc46f08da)))) (q (q (q (w 0x155e28d85570636 0xfa4302872b0f61 0x15ac14088e70dc2 0xd6c21f86ec8e57) (w 0x17fc293880d06ee 0x143c30b860f1136 0xcec0e386050f62 0x1ca4134443f814e)) (q (w 0x8fc35086cb046a 0x1b9408486b70a3e 0xfa44e282730c0a 0x194413446b7814e) (w 0x15ac39586b690a7 0x217647386e08e57 0x1cae140872b0ad6 0x17fa0b7c16f0f61))) (q (q (w 0x226c01c824304ea 0x22741f8843d0a1e 0x10fc30287b102de 0x9d60e380a70676) (w 0x29ea21fc56b10e1 0x1cac21f45ff8782 0x15ac35b443f8502 0x1c72395c43f09ea)) (q (w 0x1ac4101822f0a7a 0xa0439588718dc2 0x1cae21f84dd0ad6 0x24344d885ff0a7d) (w 0x10dc0548217072a 0x26c453d40a98c0a 0x14f41e883c10a06 0x1bb436a82170a7e)))))))) (q (q (q (q (q (q (q (w 0x1ac437586ef0152 0x13d426e856b0502 0x2a6395843f04e6 0x80c1e0c22f0e39) (w 0x2a443843d18ad6 0x15ac140843f09ba 0x10fe30186fa8153 0x2174054856b0502)) (q (w 0xa044e4856b0502 0x13cc47d45038152 0x1bec2b586eb0a36 0x2a614080a90a06) (w 0x2520c4c0cb0311 0x1e3c37842818946 0x17fe473870a8a07 0x17fc054856b0a05))) (q (q (w 0x1bc2281c0a90ad6 0xe544e145ff840e 0x2a428187670bfe 0x180e30783708a07) (w 0xeac10185751055 0x28cc385822f1086 0xcec1f48603101a 0x13742b5847f0902)) (q (w 0x1d9a2bac4f30f32 0x140c26e85750f36 0x81c13a40a98152 0x9d62b5850707d2) (w 0x15ac13a845b0d6d 0x141c10388e70dc2 0x141c103843f0ad6 0x141c10386e10ad6)))) (q (q (q (w 0xd6a13ac56b11ce 0x149c40683770882 0xcec3d886170c1e 0x21fc283435b814e) (w 0x1c2213ac2750ad6 0x212c2b586b707a2 0x81c377443f89ea 0x10fc3b287ef0a07)) (q (w 0x10f42b5827509ea 0x15d610386f4887f 0x1bec1e886b70dc1 0xf462b584f509e6) (w 0xf02301c4770e1d 0x19b430183c18ad6 0x15d421e856b07a2 0x2a413a843f08ee))) (q (q (w 0x1434141886c87a3 0x11dc2ba83d10ad6 0x1bba141c0a9087e 0x1b2c3b985030c8e) (w 0xf462b584f509ba 0x117c22e8a3314d1 0x109c3ea81fb0a8e 0x1b8405381c70c0a)) (q (w 0xcec10182070df6 0x15ac13984f309ba 0x3b40ee43d187a2 0x9cc05380f481db) (w 0x9d4141856b07a2 0x8bc29e40f58152 0x137437686b10dc2 0xf04383443f8ad6))))) (q (q (q (q (w 0x15ac35a81cc8783 0x7341178838839b 0x736271843f0782 0x2a414183d101ea) (w 0x61c09940f584ea 0x9d62ff89ce830f 0xdca141c4770f19 0x172c30781fb08be)) (q (w 0x73419d81c71466 0x1e042ff85070506 0x120423f856b04ea 0x5c2054c0a901ea) (w 0xe7c339407780ee 0x8a441287ed05fa 0x1c941708557096e 0x3d636b84390492))) (q (q (w 0x3d20e6c1af10f1 0x4c422b40f589f2 0xd5c39042758522 0x9a40a881b7147e) (w 0x2184416815a82a3 0xb8625b82e08507 0x2a74416816b02a9 0x5ae21d8a31025a)) (q (w 0xd5e148812f147d 0x1c2a1e0c6250839 0x1dea1e8c5fd038e 0x2a5c239443988b2) (w 0x140e1f483d4887f 0x183c11f880d02a1 0xd6c3d883f10ef6 0x1b5c19d81c70a06)))) (q (q (q (w 0x54a0a8c791084a 0x140c1ad816f00a6 0x5443c88425014e 0x10641ea41518152) (w 0x3d43bd835b02a7 0x1bdc21281510f4a 0x3d605487870f22 0x1cc43c885290471)) (q (w 0x20143bd82010152 0x1c4437b80a90402 0xb8207ac0a901ea 0x54611482330492) (w 0x1cc4281835b0da9 0x1e9437b8791084a 0x85c117871102a2 0x2a43c386d701ea))) (q (q (w 0x5461ad815e81eb 0x1e4421282010e22 0x1e440a8842482bf 0x8e43bd41518dee) (w 0x544388816b02df 0x1cc43c886f702be 0x14a4054859f0dae 0x3d6054878701ea)) (q (w 0x183c22e8a2b0a7d 0x19bc3d8889d0756 0x1094053833b038e 0x2a428180a90f22) (w 0x804402816e82d7 0x1cc4294816b0e22 0x5ae05487910dee 0x1e720a9c1530c09)))))) (q (q (q (q (q (w 0x804402877b08ee 0x1e9428d81530e22 0x1e4437b842502d6 0x54438841538152) (w 0x2a407a81530b3e 0x201423b877a82a3 0x54437b842502be 0x54c3ce859f0f22)) (q (w 0x2a611a80a901ea 0x3d61bb85ab0f6d 0x546240847f07a1 0x149c342844103c1) (w 0x22520a9c6170c1e 0xf2429f415f8516 0x14741e4854082d7 0x3ce09d80f282df))) (q (q (w 0x14ea119c90713d1 0x34c10a42398936 0x856253883481a7 0xf74199806b0605) (w 0x1ff2170c49b0516 0x13f44af43038712 0xd56176835486b7 0x8aa1e8c2011521)) (q (w 0x46454f422b8402 0xf564c68a7e8233 0x29d21f8c27114ed 0x11ec12b44198402) (w 0x109623d848e84af 0x85203dc27100f5 0x9040e5421588fa 0x8ce23b82328397)))) (q (q (q (w 0xbe2138c23b107d 0x13bc1b484510316 0xf6c0f684e90a82 0x8ee11d80b503e6) (w 0x1ffa17cc477013d 0x129445a444187f2 0x260c23344518956 0x103c25a832088cf)) (q (w 0x11f643385908643 0x11fe47e84d711d5 0x526157814911e9 0x120649b84b91151) (w 0x1aa2190c2a70641 0xfa4527448f80aa 0x12e61968a408937 0x4400a800b04f9))) (q (q (w 0x13a613f86b889af 0x77a281c0a90dcd 0x1a5a29dc1c912da 0xd24424453d8a3a) (w 0x16540614547815a 0x15d62b589ce8aaf 0x15b448684410859 0x16561e6838f0eda)) (q (w 0x3c2184c3090841 0x1e922cfc0670166 0xf5c339424d849a 0x68c0b845ab878a) (w 0x15d610385748bff 0x28b2301c01d0891 0x3cc40d46058686 0x11aa079c75913ba))))) (q (q (q (q (w 0x2b4399446b815a 0xdc412186048c8f 0x9cc3dc8a4b13ba 0x1ee43ec80f28c0b) (w 0x1a3c2a740f387d2 0x16543a5466d820e 0x2a4209856d114a 0x1a1654281028b2b)) (q (w 0x1ade18983110362 0x6d423c862d0b75 0x13140f0819302ee 0x47425184c10992) (w 0x11c421e85bf0cae 0x122c24f80f302ae 0x1adc008816f055e 0x21c03583230f3a))) (q (q (w 0xbbc03786510102 0x11ac0e18733028e 0x1aa411a83db0b3e 0x31406180530212) (w 0x1d2c36b854508b6 0x5be2ca876d0152 0x1db40b780f30b21 0x27543d2416f8b2a)) (q (w 0x15d43a5816f093f 0x15d4388416f8152 0x165637b816f82de 0x23022ddc4f51155) (w 0x16542b5816f0152 0x165601e837482df 0x27922ddc5610b75 0x9da35cc3cd09ce)))) (q (q (q (w 0xa4c1718011002a 0x1ae42a14293852a 0xf6c11a856d0a7e 0x181401e87588a87) (w 0x1ae61f487b913ba 0x1f34083868f0499 0x9361f485450faa 0x1ccc063859f03fd)) (q (w 0x7fe51680370072 0xbc399803708a1 0xce4347854b06d2 0x22e444e810709a2) (w 0x11ac07881ff03f6 0x1ae42c8824d0486 0x1db41f481c704e6 0x8d43ce845b0a86))) (q (q (w 0x26c054874b07b6 0xbe0b7809d0146 0x1ee44ee85950c09 0xbe017871083ff) (w 0xd241a382e304f1 0xa9c157828f0512 0xe4c16482cb06ca 0x247408b827a849b)) (q (w 0xadc275834908e6 0x9341b2836b0052 0x2302014c4f50726 0x93605485750ad6) (w 0x5ac510402f805e 0x275401787a482d7 0x268a15bc0a90e96 0xd1c144883b0902))))))) (q (q (q (q (q (q (w 0x21241b5833909d6 0xf6c27a83930052 0x5bc04d82b7038e 0x103c2c64029805e) (w 0x16ec014416f896a 0x11d40b54029856e 0x1aec259816f0452 0xa43a785610a36)) (q (w 0xa615b802f0152 0xdc2017c3ed13c1 0x1bc041416b8686 0xbcc18980108107) (w 0xf141a3836282df 0x30c46d89ee8453 0x7ec26a8466856f 0x68423942f391d6))) (q (q (w 0x11fc26c82f28343 0xd0e273836285e7 0x43a228c0410591 0x9ea087c3cd071e) (w 0x8e400882e385c6 0x27cc2a387d109ce 0x41211cc3cd0526 0xd0c29f40498092)) (q (w 0xd0e15482c68527 0x1882233c4a51035 0xef223ac9391252 0x1ee418443bd8c36) (w 0x73c4b843098fb2 0xcbc53d447f847e 0x12944fb44818666 0x110e0e184428967)))) (q (q (q (w 0x15fa0d0c2990341 0xaca26cc0a3013a 0x17c42d442b3865e 0x146e14682c489cf) (w 0x180a0ecc1d913d1 0x21ea29fc6150242 0x77a2a1c1150236 0x7160e284ef0e1a)) (q (w 0xb022a3c34711ad 0xdd2021c2cb0086 0x70c132454b853e 0x1464120854e8ac3) (w 0x90c09e88208a33 0x11b4027814a8b1b 0x138c470414b88de 0x69c489459589ba))) (q (q (w 0x14b424a821c834f 0x16a628883b10a62 0x1c0a2ddc4df1111 0x1ba22f8c7010152) (w 0x1aea301c6e70152 0x2a451046058152 0xffc265461592ea 0x186e2b683890997)) (q (w 0x30a2a3c3c70a8d 0xbca00cc0c70032 0x352179c13f053e 0x1cda06ac51f044a) (w 0x8542624225864e 0x1b561008a9e8d73 0xaac08b811b08e5 0x188236bc6bf09fa))))) (q (q (q (q (w 0x1c3600780090026 0x242a390c3d3146d 0x45445e47258796 0x58c22a84a10236) (w 0x10720b1c11b022a 0x16f40da472b9336 0x1cde120896e8b7b 0x11923c6c24304ad)) (q (w 0xebc4ca42a18542 0x4c004873288cb 0x8b450a478f801e 0x18dc46589488f37) (w 0x14123e6c121109e 0x27e433447d189ee 0x1fb643d86bb0152 0x1b6c0b1848d0c61))) (q (q (w 0x1fbe00780090026 0x143435f83930c09 0x14262b582070a12 0x3c00480130fd9) (w 0x1882302c11b022a 0x3c00480130a12 0x1fb610189908a13 0x29c19d81090181)) (q (w 0x1aec35f8017076a 0x26bc1c6805300ca 0x1ac4103850d02b2 0x45400780090026) (w 0x197c36540c1822e 0x18cc0d983930fea 0x24009804d0856 0xfa43c786cd001e)))) (q (q (q (w 0x1e3c2b286df040e 0x42446986ba8d9b 0x19a400b85e30656 0x10ac36680650366) (w 0x304386820702b2 0x1b6c3f787ed0ce2 0x3c00480130a12 0x5e3c78117022a)) (q (w 0x3060b1856b0c09 0x218445982b910c5 0x13d404a820708e6 0x18c423b86cb0d62) (w 0x4c3c780170182 0x46c08b800f0012 0x15bc25d401782ce 0x45646c83728183))) (q (q (w 0x2400980c10c41 0x5e00b86c3001e 0x129428887df098d 0x28e208bc48d08ee) (w 0x5c39941638ace 0x260098009001e 0x1302007c4f70e65 0x4e239846d0356)) (q (w 0x1b6200bc2030a15 0xb7c16c8673001e 0x3e310800905a6 0x25a20b3c073118d) (w 0x10342ae42b99112 0x12ee1c987328857 0x47c4df450986c6 0x14222aec8510436)))))) (q (q (q (q (q (w 0x9ee004827b04ee 0xb041638065066d 0xb6413c82770a13 0xf3c310800905a6) (w 0xae213dc4bb04f6 0x9ec30a827704fa 0xb6416982df001e 0x118c29942b98012)) (q (w 0x81c32a867f0aca 0x18241ac851110b6 0xe5452883b5014e 0x188415c848d0e66) (w 0x193431989750676 0xb7c007827b0c2a 0x9ee00482d905a6 0x19cc15cc0c10a11))) (q (q (w 0x9e413b862104f6 0x2416982d905be 0x9e413b82b884f7 0xae600482d305b2) (w 0x13d44e785650025 0x222431884770cd6 0xe4c3198615013e 0x178413e82050572)) (q (w 0x3c4ba827904ee 0x2416982d905be 0x3e399827b0ce2 0xd8a13cc4f51331) (w 0x3c310427b8726 0x9f62688372801f 0x205a15cc6c91111 0x27400142df8956)))) (q (q (q (w 0x264c005800e8007 0xcc44e9801508c7 0x20e02d80828977 0x45619d81150f6d) (w 0x1e9a284c2a7133d 0x14ca2f0c0a9076a 0x112431d867d0af6 0x11dc3d04449886e)) (q (w 0x14dc13f87a70892 0xd941b382170756 0x142c28684e11056 0x1dfc102865f0f16) (w 0xe4c096811d016a 0x11263d287150e9e 0x108a29bc4f50c19 0x112437d457b876e))) (q (q (w 0x223446d80c68893 0x1a0413e852c8c0b 0x18562df85270f72 0x31a319c207135d) (w 0x2a5433c447d88fa 0x1654306464d8fd2 0x1b7c130882d04b6 0x1e2a334c633040e)) (q (w 0x123431b89e90a6e 0x19ac2e587d48cd7 0x8fc32881290efe 0x81c08e86df04ca) (w 0x4ec141466b8f42 0x1eec30281fb00a6 0x81c0e3888d0b7e 0x19a433582170446))))) (q (q (q (q (w 0x231c2b04605823a 0x49c040865100e6 0xb60e18027005a 0xbbc32a80ad0311) (w 0x154c40584bc824f 0x3f408180930636 0x16432a83490196 0x7ec09d82830362)) (q (w 0x223403985bf0f76 0x158410b8223118e 0xb409386510272 0x42435681c3038e) (w 0x15bc2b587710c0a 0x47436f8807040e 0x1e9437d863303ae 0x76c2698910805b))) (q (q (w 0x18fc31d85270cfa 0x1122093c48d13d2 0x34a016c74f005a 0x24407440d38a4a) (w 0xc2c1f840918116 0xa0e1fa837c8313 0x782177c3cf10ed 0x2a0bac17702ea)) (q (w 0x14221bec941054a 0x11b400982d10626 0x45c493866087eb 0x8fc471852e822f) (w 0x6cc136826b042e 0x45e288848d022e 0x270a135c4ab114d 0x145c46f44498ba6)))) (q (q (q (w 0x17b42f785b3130e 0xe3427b84488a13 0x112638983510be2 0x138440f89e50d2d) (w 0x15a41e68a4509ba 0x81c2b589ae8aa7 0x1c4c22487010dc2 0x16ce06086e08893)) (q (w 0x12342f6c47712c9 0x1c442b28a6e8bdf 0x1fa40db86e08be3 0x159435a85f1118e) (w 0x174c38845f18e22 0x1c442e985f08c0b 0x17c608e88b68ba7 0xcf4192832707e5))) (q (q (w 0x1d6422f8a1287e7 0x1a3c34481071102 0x13dc38183e90d8a 0x197c28587090d9e) (w 0x174c38a87110892 0x142415046338c0a 0x142632087d90543 0x1f8433a8327064a)) (q (w 0x1bf41da809f103a 0x10dc24685110e16 0x1d6403284e88c7f 0x18dc440869512ca) (w 0x202434386890656 0x178c38183e90d8a 0x18fc380848d0a22 0x181432f87090d9e)))))))))) (q (q (q (w 0x1c5437086330e0e 0x13a638884490ba6 0x114c2dd82fd04f5 0x1c0c04f8701051a) (w 0x142c26f84e109ee 0x14a4385863309d2 0x1b8430287110892 0x1a443d744e98e1e)) (q (w 0x18ce06781028c0b 0x14b431fc3e91001 0x1fac1c683b50e06 0x112428886fd04ae) (w 0x90438784e90e22 0x19562e987150486 0x1c0c527867f0b51 0x1c2c1f287eb071a))) (q (q (w 0x90c12087110892 0x10741da87ea8b53 0xfac40b868d0c56 0x1c4422484ab064a) (w 0x19842d486548cc3 0x174c38a84e90e1e 0x19561f486048b53 0x1c542d4838d0e06)) (w 0x13a438884490ba6 0x9d3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438108649581494276),(4,1335409),(5,119860593524869),(7,80273342496881),(8,119860593524871),(9,9372054001961546662086),(10,119860593524883),(11,136905708208309),(12,18790744069),(20,1139537711398051893),(21,120958896783493),(22,139649050722388),(23,188025011920983),(26,8707894651362471149736),(33,118761216049287),(36,999908531435126919),(38,9482387620504831451221),(40,7305658333200229924999),(59,837764099563708551),(61,262474421489161483201370275844),(65,114358941220999),(70,7342691439533838475398),(71,102266997989525),(72,103364227653772),(74,1121527164602957921),(75,14020088513049064480837),(79,6235476935654773530676),(80,1157563659344150655),(82,11363685274753373192237),(84,16979255381),(96,16711950505),(105,986392784616775858),(106,1139515171880190099),(110,8154397726069541183630),(113,8154397711225463095432),(118,93703115367505829357305876),(121,1860113648220643415),(122,11364509455477562056708),(131,3547447),(134,314468809833471633322033012780),(135,1153060607929000143),(136,17114800344),(137,17114800341),(138,391859901523525685),(139,77378041429181272033124453),(140,828761848916811924),(145,4649056922774018555943),(147,37783101291044111051563044),(153,810742502202318980),(154,1026915284316102788),(155,1026919682362613892),(156,1026919682631049348),(160,93696400077055435009835052),(164,1121523316177625223),(165,9076870067985174610088),(166,126455716831366),(168,229260254863442),(169,103669263303120226372460564),(175,139103590695117),(177,140202833838288),(179,103914721648783),(180,120960977436820),(181,188022797295635),(182,8412562077158187901096),(183,1076480171736342663),(184,102266259734690),(186,1387137825576951828),(188,500916249433740747871160036878566971506754),(191,4021867623168180912174),(195,851279296895164548),(196,32040297783470157602545670),(198,138554371571901),(199,15906668685),(202,120960977109132),(203,20804149295),(206,14093884496541143916583),(208,11438089338217015337010),(211,140749837820071),(212,940890047122979238019804659749),(214,77380661420849021262217422),(226,93095737710021233449803812),(229,572017632392921147),(230,628945781539800378498239291542),(234,121510330744944),(236,881447464110555515214675484723),(241,120958897053836),(242,1153046311928823977),(250,562167574183426719163234791435327993823314),(251,170428463489062),(254,13208337187768912715823),(255,15237582618118167650308),(262,114852565035847539765919788),(266,279808000370424893023302664236),(270,3910984495093021786156),(274,111225344864159682825822285),(275,123709890871443),(276,1139531116745236676),(277,1153061704487477410),(281,34156213174254881670037540),(283,103915996954786),(284,633901773121827541580049457358),(285,139102516609205),(292,140200551743650),(294,139104932913239),(296,1148517422460141730),(298,8486475169086804394118),(299,309519165997544756919495245870),(309,172884213875458018691234231915361341915180),(312,139100570427539),(313,67),(314,125909249466501),(315,887298196832829572),(316,9187519004479382159494),(317,1121517267790217412),(318,188024743452742),(320,1121523315975774305),(321,9076811514592278274198),(322,1459212463857246212),(323,1787984032748314628),(329,77380587498748243787415740),(331,1026937276964839556),(336,285879038751113741322322270426359037289875089757143106),(337,1468229558850871302),(345,113811265822856),(347,32988905865236),(348,1135033015347060932),(350,76171514154727767931265193),(359,15053020595190753755202),(361,923326993851793540),(363,15385134050510213890067),(364,932334193106534532),(366,126045163959114853190877234),(367,14093884498193834295375),(368,139103590523025),(369,65894242622850078675615876),(375,123709958037712),(377,57181517570055),(380,418457889344036316109309911092),(381,4685909894469455093780),(383,56826302698418751839305860),(385,127008694296791),(387,13577312604388730724423),(388,1022644862607760090003017424928),(400,140203236384913),(410,1013431976714739857),(417,972891332119953543),(422,968371786755506323),(426,418872699906048006),(427,127008962322565),(429,130857387729111),(439,15680241429891399680048),(443,169330495365156),(445,999917878961578119),(446,981902929958592674),(447,1121523315976626344),(448,123709488226454),(460,38085775481295445602770983),(462,1531276106215890964),(464,9076816019291618558130),(478,307041169708493863709275947074),(480,1873550777609060432),(488,1031423831812882568),(490,6936804533563708219540),(504,32040297760945562395926534),(505,20937633108370245921887870582495256642),(506,628947897418302186371164045510),(524,99517145038996),(527,8276094665860639745236720700375072),(530,279807395833728110513388732462),(531,93997893635188841955999764),(532,1585329197751697425),(533,140204511797463),(540,1117022463114641508),(543,9372054001961546399910),(544,136354543165644),(545,101166412497041),(548,136901278269492),(550,140204377366732),(552,972891882010239111),(561,981897982155833478),(562,1711436585126076507),(563,115465033918162785513750615),(564,4169428084752130891808),(565,120960574783635),(568,130857387475110),(570,936845490791792785),(574,27490341093384),(575,56826302738956646043754559),(576,119860794556561),(577,1661881595122647120),(578,38388006967746293205024828),(579,12987079838376689066064),(580,13134550210374361653293),(583,136349105594375),(587,37783433336941040001228877),(588,314473646385412920766806753312),(589,1932114065640579157),(591,139104865656958),(592,138554371571884),(599,14093884496543895789647),(601,14093884491596093415511),(604,123709823844559),(605,123709689569486),(606,139654017630414),(607,16040902799),(608,139654017433774),(613,1153060607929024727),(615,9150557952441813450884),(619,124809201172684),(620,1842008535035191302),(621,1909593318791725106),(627,2679079),(628,12080390196),(641,139102449369175),(644,37726427264749947154101270990001396369246539841602),(652,210015244501051),(653,1031441426616467592),(659,3547445),(667,136904701550776),(669,238710573607583763),(670,9445872501804106473676),(671,881497936615941464543983828997),(673,15369674915),(675,17114554581),(677,1540287703718486023),(680,9150521906048984481808),(681,1139547610023657685),(682,38387453493361538668937248),(683,23689691156),(685,1153061708313116862),(686,114859316620751259287593005),(688,855787295642820753),(689,125908847091925),(697,2435051291319650533380),(698,139104932913321),(699,140754603155640),(700,1787965337157812228),(701,12987070831176628936736),(702,1823994134176776196),(703,1842008532686258180),(704,76171514145718916993065096),(705,15385147558008749203476),(706,972894631594008597),(707,37782916774054981290737684),(708,12987016787981436035104),(709,119860459266183),(710,38387896273771601955954735),(711,3252489),(714,135802438254779),(716,3514649),(717,3547417),(718,3318049),(719,990909028627521669),(720,3252517),(723,3252519),(725,1139547059999383758),(726,1769972931565568044),(727,14352044320389790793794),(728,1783483730447679532),(729,136904298627124),(730,1819512527466643500),(731,1842030525603495980),(733,1135042911152996548),(734,1841999188716781584),(736,270245118056071188),(737,4612100396326377136148),(739,115154169283443240294711316),(740,136904499994724),(742,3137847),(746,463918595878305799),(747,4575269945379467411493),(749,1765480327390117934),(752,9371513496330056687701),(753,136903627808952),(754,1747442840008957956),(755,3252549),(756,3318085),(758,13134590746619634556996),(759,13134644792563942072388),(760,6936768500366360551461),(761,28320028682343657189770625020210788924644844011538),(762,14794766178158820032578),(763,14942340130748496445506),(764,14610298737421724516418),(765,218259904036963),(766,1878068121400131634),(767,860289795288826018),(769,139102583947432),(770,572025878461734974),(772,37783433354950489835978772),(774,136905708183736),(776,1121523315103932585),(777,4575269946479180365861),(778,11400650846885726838854),(780,262472305979671137239970709570),(781,16980386007),(783,309519165960709828213360525348),(784,92368775725188),(787,4612122919273994035232),(789,3514721),(790,3252585),(792,1026900988382969956),(793,122060489080974),(795,3416421),(796,3449189),(797,3481957),(799,1715941283526795349),(800,3383655),(802,3449191),(803,1117009815576559748),(806,140749837770914),(808,12819202210),(809,936845491127328910),(810,572025878663061566),(813,3023157),(814,3481969),(815,136904701575352),(818,262473514684107295089815363604),(819,80273342496880),(822,1400689311288639550),(823,423388948346871828),(825,136354073264332),(827,14056927951404959334448),(833,14130714927699797540944),(834,8191210148325296980110),(843,9445872513899271258316),(850,940932357460450251106844975108),(855,13245334269153927553118),(857,2515281262251981731508037960171586),(859,517521505343009488080813179022),(860,500914421643819640010504582637496452988972),(862,1121523315238346888),(864,4612122914324513988628),(866,14093884498193632993367),(872,828755251309977736),(874,815247201408401556),(875,15503482966),(878,123709823836367),(882,572008835561726014),(889,8154397733217776050318),(895,1121499673456427141),(908,1032479775865302696979031826468),(910,77380587620352029118365877),(912,123709958062285),(914,1153045214162231501),(916,102266460979345),(917,29319919527918515213860884),(919,123314603042287727034376258),(921,136349240836228),(923,210015244632123),(924,1135033014340387012),(925,139654017433777),(931,314473646385412919117069566022),(940,1540300898059345990),(948,135805055565988),(955,123709823836368),(961,1711436585125765173),(966,2576175538829759688598220408610874),(969,108203546882508916916019270),(971,14093884498193834369118),(973,136901345820820),(980,12618036870511105556559),(981,1139548160517644476),(982,846777897163497605),(983,1720444885033271358),(984,188022797295701),(985,279807698323500494243930701892),(986,126456656355462),(987,169330495422517),(988,3383639),(989,3383607),(990,34088417493012),(991,46733405364256),(992,3416445),(993,37782916796576829731733536),(994,37783433354953239219109968),(995,37783433323428041827393568),(996,130857387319462),(997,14093884498193834369086),(998,126034501659974902866935813),(999,423388948346871861),(1000,140754200232151),(1001,1130524467246309524),(1002,20804255797),(1003,12544348973408069525524),(1004,3383679),(1005,3137917),(1006,972894631594459269),(1008,309521886228302930912586989648),(1009,140754200223957),(1010,1121531561642467497),(1011,141303955292256),(1012,140749837828258),(1016,141303955308668),(1017,140754200232105),(1018,314474553079800153585719427120),(1019,1157562008867946598),(1020,1144031964371361887),(1021,38387896273767753061204000),(1025,17114800309),(1027,17248010364),(1028,314473646385435442613838397520),(1030,3416405),(1031,2892117),(1032,1878030185027371028),(1033,1108012517094514854),(1034,1040450275608510614),(1035,1720444885033402462),(1036,3449173),(1037,14094852773213029253207),(1038,14020088513050473963612),(1039,1139529467276443853),(1041,1720444885033402430),(1043,1112492474403037348),(1044,122060287959175),(1046,102266461036706),(1047,990910679573176468),(1048,15200680126069894455316),(1049,136905774579798),(1051,3023207),(1054,262470492037476332793191841836),(1055,103366442524819),(1056,139104932790456),(1058,16980336855),(1059,14093884491596093440062),(1062,9076798001593970114695),(1063,3416373),(1064,14020088513050473570349),(1065,1153024870512427170),(1066,636377351596137203326682284207),(1067,1121515068901204103),(1068,38388006967746293205270608),(1069,3514709),(1071,1153058410314768553),(1073,140204444418232),(1074,1040432680804884615),(1076,3121461),(1077,1391681012522254396),(1079,118761551667348),(1081,103366442475687),(1082,1157562007659987028),(1084,76775054650753708889129102),(1085,125909249728676),(1086,9076816018191502762162),(1088,3449175),(1089,32040297616812779986280454),(1090,14093884491595489370191),(1091,4686022485557972975654),(1092,1135033015347019972),(1093,37783433305411993916112928),(1094,169328817643556),(1096,13208440776058035019846),(1097,14429888659),(1099,1724931989905834064),(1101,3514711),(1102,423386199231971366),(1103,122058542596243),(1104,1387199404939059250),(1105,140754200477865),(1106,140754200354985),(1107,2535563671855448907461402672087084),(1109,140754200477909),(1110,136903560470614),(1112,1531274456680013877),(1113,139654017376430),(1116,423386198426689574),(1117,1031448573240713380),(1119,136903761657940),(1121,3121433),(1122,972891881876004997),(1123,12685000866),(1124,1585329197751713809),(1126,567044848352607465658708041748),(1127,314470321470415540720478142508),(1130,1126021967399051474),(1131,140202498285778),(1134,1387155418031472676),(1135,14093884496544566927454),(1136,1126004373065261234),(1139,140754200477877),(1141,391858252256002086),(1142,104466155225230),(1143,414377900465455124),(1144,13208377720715449483311),(1145,111225344864161882049978405),(1146,1121523316177813670),(1147,7969952820925654245509),(1148,981896880765149317),(1151,136351925542928),(1152,1135026966690889852),(1153,17114833111),(1154,120960709206164),(1156,18791604244),(1159,1153045214162190541),(1160,14020088513050473963580),(1162,140749837713553),(1163,1071961176664227985),(1165,1035944471051493460),(1166,1108012517093875847),(1167,309521886228293921513503588400),(1168,1022420481855627428),(1174,1040450275138142343),(1175,990910679573217461),(1176,16644120592),(1177,136354408882380),(1178,136349240860804),(1180,114361021636741),(1182,140754602655920),(1183,932341889620869256),(1185,792728651904958600),(1187,1040432680335081607),(1189,3137817),(1190,12987070831176964505632),(1191,208924121587772),(1192,14020097521898996146236),(1194,1711436584052031547),(1195,1117007068609527953),(1196,136353871487108),(1197,1031443076219535558),(1198,1040453574210543826),(1200,1108007568553975958),(1201,1459212464192790532),(1202,13134568226422474448964),(1203,210015244607582),(1204,1026940575633997924),(1205,127008023158934),(1208,7010609527006506008721),(1209,23689691144),(1211,9408947493957323702462),(1212,9076798001594171441302),(1213,139104865722574),(1214,9150557956290641444996),(1215,127008492937429),(1218,122408425186410819356295234),(1220,1121517267924459668),(1221,792713258406576263),(1223,101167217803412),(1227,1108004270019068111),(1228,9076838540037124849798),(1230,118761216065669),(1231,8412688191693260423366),(1232,29319919527918515347783700),(1233,139654017458350),(1234,5152323843582896769329105611063428),(1235,170431214927879),(1236,51509735027119074660946957828498800644),(1238,8412683654553561759844),(1240,140752589619407),(1241,314474553079800153585719410768),(1243,17614360255194815450199068847160803372),(1244,15680241429891399876688),(1245,3579091739247999860768),(1246,188024743510103),(1248,855780146803818641),(1250,423386199433150484),(1251,896308694622478468),(1253,4538335942979625869344),(1255,140754200355000),(1256,129757876101316),(1258,17114833109),(1259,1121527164602982497),(1260,1531274456545771573),(1262,227055460081702),(1263,257522057164172478927826354196),(1265,1031445275444158674),(1266,1031448024491663570),(1268,13134590746619634556964),(1269,563003285842878496),(1270,188022998655063),(1271,169328817643540),(1272,990910679573217413),(1274,227056332455986),(1275,1720444884026613847),(1276,17181909207),(1279,120960776315013),(1280,2576128491667288936085707345477676),(1281,130857387704535),(1282,9445881514501254799550),(1283,1031443076219551892),(1284,1153061708313141438),(1285,1022438075987951764),(1286,1585320401457225760),(1287,153937332576288),(1288,36875853429412795251048468),(1290,1121499673456427156),(1291,1544801748974714930),(1292,140754200355032),(1293,140204444664024),(1294,126452360929359),(1295,1121531561575358633),(1296,981901280825409620),(1297,136903694934200),(1298,140204444541144),(1299,9372022468515938549896),(1303,139102651064525),(1305,1878068121400131637),(1306,15101255815),(1309,990910679572709523),(1310,1031443076219043987),(1311,127008962543780),(1313,9224385468831423414426),(1315,38388006954232195318513696),(1317,227055460081726),(1318,1031445275242807444),(1319,235851553103957),(1320,1008926177124515936),(1322,1121517267790217364),(1323,188029843783767),(1324,1008905279020638229),(1325,572024229797994543),(1326,125908511531156),(1327,16711868600),(1328,136904701567160),(1329,119687567288493311217205314),(1331,16711950520),(1334,22885687349),(1337,6936804528615570292891),(1341,119860593524904),(1342,792729751416569992),(1344,1026919677798555669),(1347,1067465824917815432),(1349,1324114369768120326),(1350,999903581216825479),(1357,1076486769678467226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4427485b30e09 0x16a6251881689d3 0xdaa211c5570845 0x59c08142bb8576) (w 0x2a6c2af416784ca 0xe1c1a283788abf 0xa3439c45b389ee 0xf7a2e9c393140e)) (q (w 0xbd416d830f0b66 0x10ec0d58472861f 0x12f426084fd0556 0x1986154851a897b) (w 0xa341a480ad06d1 0x19a641b84c486d3 0xea2335c3c711a9 0x652046c363011a))) (q (q (w 0x1bc0424195878e 0x1ca446381e28753 0x14840d641e38376 0xe0518002835b) (w 0x17fa184c3e90611 0x20a107c20f0306 0x91c47640838666 0x7414245ff8e52)) (q (w 0xe861a783a0850b 0x199a338c34f10f9 0x243694667801e 0x2ac05886668013) (w 0x1d2c054875c8163 0xd1c1e383628cf3 0x5fe104817e8d23 0xa8e15184e71515)))) (q (q (q (w 0x4c40f681d1001d 0x2a2c0fd413183e6 0x67c40b44e783f2 0x334081419f8f5e) (w 0x11b627a846c8d2b 0x256a06ac24701a9 0xd1c33546b58726 0xc3e188830e8cd7)) (q (w 0xa8a0bfc47b02fd 0x27429d42a3807a 0x14ee17486b288f7 0xfd218ac3150d6d) (w 0x2b441743f589ea 0x10be2b3842e8d67 0x1ade06780cb08c5 0xdc235dc4f7143d))) (q (q (w 0xfa446f86891102 0x47422587728d87 0xb1c0ae827f051a 0x1a8412b80650386) (w 0x232414c84d50682 0xdc428c819f110a 0x1f6431c862b0eb2 0x19d433d867f0f72)) (q (w 0x2772364c3e90e4e 0xfa43dc87590546 0x1942c084e88d97 0x1dcc503809b13de) (w 0x1a842b0821712a2 0x1b2c2df86231192 0x153c362823f143a 0xfa427084df0a22))))) (q (q (q (q (w 0x18342f187550d92 0x1e243c2856f0eca 0x112a2a7c3930ad6 0xa3408e8773091a) (w 0x70c163815d04fe 0xa6426a86a100ca 0x18ac3ac83711192 0x1a2434686371102)) (q (w 0x1d541f4854f0d0e 0x15ac3c483930bc6 0x112e2b787650f0a 0x7e226ac5111039) (w 0x204a104c20b0412 0x20a105c4fd0876 0x1a4077408380d6 0x92c32888c70a9f))) (q (q (w 0x178e0568a3a8b03 0x6261b9818906e1 0xe2e1c585690995 0x4bc14a8a0b08ad) (w 0x3b60e380ec825f 0x27fa14ac0c10df1 0x33c5214457879e 0xd1c1df89e48997)) (q (w 0x1b26230881a8ad3 0x3bc07f839f07bd 0x166c317830887bf 0xa543d143098b22) (w 0x1484067855e8d97 0x1b362b285068abf 0x1b3e10384f389e6 0x42435580650da1)))) (q (q (q (w 0x1b3c3d383e9138a 0x71c21381fb0276 0x1dbc39a8795040e 0x29c37c87a30d96) (w 0x9b40d388c68d9f 0x1aac03281c302b6 0x1ec43dc86231192 0x1e8c37c82070db6)) (q (w 0x69e365876f07d2 0x54c35582170ac1 0x1b943d88109047e 0xfa40d3804d138a) (w 0x29c365876f0f2a 0x1be410386cf0f3e 0x201c2bb41538f46 0x1e8c10381530f4e))) (q (q (w 0x2ac36a41538df2 0x1e244328145001e 0x5743be812b08ee 0x1940e183d102b6) (w 0x1ee431188c90d56 0x1e9c1f4879f0f62 0x1b2c3b786db1006 0x27c3d18449040a)) (q (w 0x27e3ca86f902a6 0x3a20a9c217107d 0x34603f872901a2 0x69e1458a8708a5) (w 0x7bc10b811d0c3d 0x15ea136c48d03da 0xf9c1f182cf0e5e 0xfa40cf43d1883e)))))) (q (q (q (q (q (w 0x9f613e8910833f 0x1a9220fc5af0bc9 0xb9c2da883d0bd2 0x1234232872e85cf) (w 0x15de1c784568893 0xedc20e82eb0a59 0x6b616d81ac85d7 0x34e4b881cf01a5)) (q (w 0x25a117c22f09d1 0x13c163409785da 0x7e00f841e809f 0x13e627c85210ab1) (w 0x78e46381e314f9 0x18c41a382110131 0x1cc037896902e2 0x26636380fd00ea))) (q (q (w 0x25a4335821302e1 0x1b1c03a80f900e6 0x277207cc06b00d2 0x88c39481b10276) (w 0x20f2108c6c7118e 0x14bc175834102fa 0x76c288889d0a32 0x13a43be813b038e)) (q (w 0x88c39481930362 0x1dd4463822d046a 0x19d410b87230d8e 0x5f610886230b7e) (w 0xdc419c8a550ef5 0x103c4b441db9102 0xc6c0be42118a8e 0x29541a38969060a)))) (q (q (q (w 0x39c0ed86890ef6 0x40c108877f07c2 0x19c070809901f2 0x5f603580db00d2) (w 0x76e1fc840312d1 0x5f43a980bd1359 0x3e408181db0ec6 0x19c03580690132)) (q (w 0x25a204cc0db01c2 0x26207cc40b080e 0x26603486c70ca2 0x40a0b4c3c702d1) (w 0x1bb20bec249081e 0x19437642138386 0x1d41888213010e 0x1ac04c816912d2))) (q (q (w 0x12c18a80868493 0x32c18ac631007e 0x1a5408181050e52 0x25a403a86510492) (w 0x1ac03486c702d2 0x15c2124c09900ce 0x63c3d5840f8b92 0x25a41d2821103b6)) (q (w 0x9a413282118622 0x3f401f8099010e 0x2b4318806f0206 0x1ac12480d900ce) (w 0x1a436386510426 0x2a0420c86ec8133 0xed4363866f0136 0x1d4c1f080a90efa))))) (q (q (q (q (w 0x1ac0ed876301f2 0x25a204cc0990e82 0x33c0658729062a 0x1ac0818695020a) (w 0x1a4328809900ce 0x74c47040998d8e 0x5c446386310a4a 0x1d4039806f12d2)) (q (w 0x1a436386510132 0x194204cc06700d6 0x17c41bb40d98d8e 0x172c3dd884f1062) (w 0x1df40e081c703f2 0x2641d583c901ca 0x2ac274809b047e 0x3642c080ad0e82))) (q (q (w 0x1d406586c712d2 0x644032813681b3 0x1ca417a82fd0112 0x19441238581118e) (w 0x36409bc0990d8e 0x36603980cb0156 0x1cc06c88c701d1 0x36606580990d8e)) (q (w 0x21417a831112d1 0x3a4075820f073e 0x2a43a9420f8d8e 0x2640ed80f907be) (w 0x4da07cc74101fe 0x3e417a80850346 0x26407f820f01ca 0x83c05680ab0b02)))) (q (q (q (w 0x26436380d901fe 0x92c46340ab8196 0x1b1c055809101b3 0xbd44b440ab8132) (w 0x22c18880eb073e 0x6ec08180fd010a 0x26436388c700e6 0x1dea072c0ab0196)) (q (w 0x103a075c4110aca 0x99413480eb081a 0x25a411383dd0426 0x40407e839f00ea) (w 0x2ac072809101de 0xf02048c0990196 0xd64304880d0986 0x194434a4099876a))) (q (q (w 0x237a055c7290382 0x30437a40e58f26 0x1d6c35d86f481d7 0x1d7c04f874c81f3) (w 0x159411586f481ff 0x67c0bf41378012 0x1a34302852d0a62 0x14441f48a4f0cfe)) (q (w 0x27c1da81370f42 0xe343b5875b0152 0x285209bc4e9072a 0x26c353860508fe) (w 0xfa44dd866f0212 0xcec0048203076a 0x299c3b540f981f2 0x1e7c43187a101f2))))))) (q (q (q (q (q (q (w 0x4dc11682031082 0x2d43cd40f989d2 0x1d24101860d09c6 0x1bd207cc4e901f2) (w 0x81c07641378fe6 0x182c08385270dea 0x27c19d83b506b2 0x1d6c3a480a70152)) (q (w 0x1dac09b838d0726 0x4de1da835881db 0x5fe05980ad0ccd 0x1d220cfc0b30fb9) (w 0x4242ca89c50c1a 0x158413286a7105a 0x81c00489ef042e 0x1fec10d88ce8347))) (q (q (w 0x144444589eb0f8e 0x70c15941c187d2 0x70408486a700ca 0xd943bc83ab03aa) (w 0x112c43784e10ba6 0x1d241c9860d0a6e 0x9040d1809b014e 0x1cb41f48605047e)) (q (w 0x1e84103856b0f3e 0x297c3ad41a38aca 0x68e10381a30383 0x27743ac84610f09) (w 0x205c52f875b01e6 0x7020eac7d90f72 0x68c2df81d507d2 0x15ac3cf85650f42)))) (q (q (q (w 0x1dac07686f5040e 0x1b02075c0f901d6 0x27d409140ed814e 0x1f5410d82fb03f6) (w 0xcec1da81c713de 0x18043058527020e 0x14b207cc0a70fae 0x149c2f941238b8e)) (q (w 0x20c4340833f0f76 0x29c0e3852d0c12 0x1ba407c86e68347 0x28d433341c18dd6) (w 0x76e1fc84ca83ab 0x32c4b084e30699 0x199a107c0bb015a 0xd14414820f033e))) (q (q (w 0x8644f7420f870a 0xe3c1e7842c8427 0x8240cd85d68457 0x1e72104c1fb03f2) (w 0xf2c417424981d6 0xc5605d838085f7 0x194400884070209 0x2040438069065e)) (q (w 0x16c03780830bfe 0x19c0f1434d817a 0xc7407e406180c2 0x72416b431d8202) (w 0xb5e1c782fa8393 0xb6217dc7831079 0x159426042d9804a 0x130418f86528703))))) (q (q (q (q (w 0x239a1cfc1611346 0x19c400a43c18ad6 0xf7625080348793 0x1b121efc0a70fad) (w 0xa543b7440f8fb2 0x112e1fb84f88823 0x3a230c0a90ea1 0x229223fc59f08d6)) (q (w 0x178c00744c18aca 0x1a0c36244c393fe 0x15fc31583d08997 0xf462bf83d089f3) (w 0x29c3008099081d 0x14441f4833b07be 0xf7e27588148133 0x1f5a20cc6df0831))) (q (q (w 0x1ab404d8429101e 0x9840e181b707aa 0xf562f080a9013e 0x27a20cc0b10831) (w 0x1e8228cc0a901f2 0x273c20c886507aa 0xe543b8851909d2 0x1dc428c84e9040a)) (q (w 0x1fca1eac761072a 0x14643b844198ade 0xf543b084e90832 0xf5627a83d50fca) (w 0x9e40d58041144d 0x27a0d5c43b11ea 0x1bea20cc0a90fae 0x81c53043d587aa)))) (q (q (q (w 0x178a1eac6fb07aa 0x81c3064521878e 0x13d41ea874f0a4b 0x149627a852487ab) (w 0x14de0e880af03e1 0x263a1eac3d50df5 0x81c32f457b8406 0xd141c383628b03)) (q (w 0x62601d8188870f 0x1f540fd839903b9 0xe660e385d10b8a 0xb222d7c4c107a9) (w 0x5be163847102de 0x23d217dc85105f5 0x118439f45c794ae 0x52c45981aa88c3))) (q (q (w 0x28120a5c43b09ea 0x18fc26a41ab896a 0x10d414044b5876a 0x17261c68a188503) (w 0x28fa048c0910ccd 0x247449645d79176 0x1f040d487188bcb 0xdfa0d4c3b5091a)) (q (w 0xb1a1efc38d07be 0xb8a2f4c2af123a 0x12c0b742e38016 0x13d400b416f807e) (w 0x44231401789d2 0xf4c11383c308c7 0xf0e00a8462844f 0xf4e222863b09b5)))))) (q (q (q (q (q (w 0x13a2222c43b0bad 0x5a15ec017057a 0x6dc09a44638726 0x11bc3e489210dfe) (w 0x8b41328873034a 0x92c0b08203087a 0x14ba09ac4e909ea 0x183c24587c102a6)) (q (w 0xad4333837313a2 0x52413c82750532 0x4d43b1843b057a 0xf54288833b0406) (w 0x27c27480171006 0xdb423184610e7e 0x20b427288e0826b 0x219421f81e704b6))) (q (q (w 0x4640588147128e 0x200c09a82370dd6 0x2410184f511ce 0xe343a8411989d2) (w 0x5c1ca80170232 0x994470882c8233 0x4417141358ca2 0x5261c686e88023)) (q (w 0xe3407f4153802e 0x13a440183d483cf 0x5c40d28094846f 0x28540c084ed039e) (w 0x8b400481190af6 0xc6c4eb418189d2 0x20c0b68a210d2a 0x1a644b880d300de)))) (q (q (q (w 0x60404d80b10832 0x2408c822d04ca 0x13a410180170726 0x3cc30086231192) (w 0x8dc1f48655047e 0xe02069c11901d6 0xabc23881b7134a 0x3c0a3886500ba)) (q (w 0x8b441f86110f5a 0x13a442f820501d6 0x3e15e854509ea 0x34e29480d30b5e) (w 0x54c2d78529001d 0x1e342a6400f81a6 0x9cc33f868d0a5a 0xe3439e40d38a22))) (q (q (w 0xf0427441198726 0xd440f384f502a7 0x1d320b6c017001e 0x5b408c824d0726) (w 0x79a007c00f002e 0xa40a440178726 0x5b62ba800f03ae 0x5b60b6856b1431)) (q (w 0x6061e283d70785 0x111417b88c50265 0x5841ee80350516 0x75c51285810296) (w 0xd621d816d001e 0xa5a099c1d30791 0x5400380350a42 0xd9c04783a08297))))) (q (q (q (q (w 0xd3c27a850b04f6 0x40c0498854811f 0xe040d780d710f2 0x15941a784f5012a) (w 0xfd41bf86eb02da 0x23c2c0856504b2 0xd400a81330296 0x23e50c84f50a16)) (q (w 0x1bac04a81cd0701 0x4c1bf82af017e 0x142c2c0856504b2 0x23e0478a1909ea) (w 0x160418985e51331 0x13d404782a708da 0x66c01c8882811f 0x41c2cd87d5018a))) (q (q (w 0x23ac10d82190c2e 0x29c19d811506e6 0x71c3a887670e7e 0x3c2c081c08127) (w 0x294204ac16d01fe 0x101c51040bf880e 0x166c48482c681af 0x1074395862f04fe)) (q (w 0xed420389008267 0x2fc06b80a70266 0x267c1f083230622 0x13d404a82ab06f2) (w 0x13ac01a816d001e 0x13d44cb40bf811e 0x35c20384d681af 0x13ac27a82ab06f2)))) (q (q (q (w 0x1e0c378888281af 0x1f0424681fb0aba 0x1a1c10881070a4e 0x3ac12f80810d1e) (w 0x149439d88170326 0xf5425189a3066e 0x1142a382c908e2 0x71c22d803f0096)) (q (w 0xd450c84f50a16 0x135c1f082af006e 0x116007808f017e 0x9641c081af01f9) (w 0x3f2099c2af08e2 0x4ec0238887047e 0x3c0e385110266 0x15941ea404787c2))) (q (q (w 0x28641d38045008e 0x23c26b84f50a16 0x135c05f84e50cd6 0x148413b4045811e) (w 0x1141e3836313e2 0x2fc275811b09ae 0x3cc3744045811e 0x24434f40478cea)) (q (w 0x3cc1f486231192 0x1bac02384d50ea6 0x35c2c0811307aa 0x67c26183ab006a) (w 0xd604784eb017e 0xc6c188845108e1 0x5bc12c8079020a 0x13d42858a19006a)))))))) (q (q (q (q (q (q (q (w 0x3ac02282a705b6 0x5b42c086f8806b 0x13ac2f44035806a 0xa241ec83630986) (w 0x3ac01a84f5012a 0x8c17a80f0808b 0x2ec169899d004a 0x298435e825f007e)) (q (w 0x11415585c907be 0x8e2c080350012 0x1edc2df87bb0341 0x2862012c1c7022a) (w 0x702011c0230ade 0x17f428883d50982 0xa8c21a81f90b96 0xdc414c830b08e6))) (q (q (w 0x71c27a845b06e6 0x5c1c68393072a 0x4ec007816d0046 0x47c10c8882806b) (w 0x169400181df13de 0x149c3ea84e70336 0x116c01a8617020e 0x8c00b81c704e6)) (q (w 0x17f201fc00f02da 0x16bc28886c50502 0x183c44d86e70d1a 0x116c049837301f2) (w 0xe341c98395038e 0x3c0b68023002e 0xfc0a8860e808b 0x75c022803d006a)))) (q (q (q (w 0x110c34d4035801e 0xfe1bb8429023a 0x3ac10385270c4a 0x29c09b860b101a) (w 0x1d4439e86e9076a 0x5c1c68393072a 0x11e007816d0046 0x54406283b90311)) (q (w 0x75c0538359073a 0xfa42d74079901a 0x226c03c873f0dce 0x22742e585d10b32) (w 0x11c022803503f6 0xe5400781c708b6 0x5b401180170726 0x149c315803e806b))) (q (q (w 0x81c40e86810cfe 0x1cf437483b501d6 0xe4c1ca800f0ea2 0x5b40118017071a) (w 0x1a6201fc03509a2 0x244446482170ac2 0x188c11f80eb040e 0x3cc1f486550cea)) (q (w 0xcec39f86e70b5e 0xe5401a84d1007e 0x5b401180170726 0x7ec09d85c6806b) (w 0x1a3c34481071102 0x16bc25183e90d8a 0x1cfc3a086e713ae 0xe4c1ca800f038e))))) (q (q (q (q (w 0xd40b68023002e 0x18b423c804c807f 0x86c10c85b11146 0x10ec0fd819b004a) (w 0x1bac3b184270cca 0xfc05380f90ece 0x71c13984f508b6 0x5b40118017072a)) (q (w 0x1cea012c035001e 0x2e40458265063a 0x4a417f865114e6 0x130407688cd042e) (w 0x10ec1ab84d1040e 0x11c4eb83b5014e 0x1d4439e87530dd2 0x3c0eb80250dae))) (q (q (w 0x5c1c68393072a 0x3e01a816d0046 0x253200bc4ab0219 0x21a44f740238aae) (w 0x6642da40258a5e 0x15743c184c5099a 0x173c42787c10cba 0x220a01ac48d0b96)) (q (w 0x16443dd81fb0336 0x404e87bd0186 0x2942974001838e 0x8420f403f8436) (w 0x11e10284e8808b 0x1e63cb87db12a1 0x1e0c183812105cd 0x27a42c688090bda)))) (q (q (q (w 0x1294139848d1122 0x197434486450c6e 0x1f0428888510d16 0x11dc045c7970d0e) (w 0x2461e785e2811f 0x123423b84370f65 0xa2c29a818c8127 0x4b43b48455104e)) (q (w 0x25628584df0a1a 0xbac4f68241136d 0x18ac42887d50eb2 0x1a3408387c11102) (w 0xfa434786870d12 0x1cf439f86c514b6 0x9cc3a187451236 0x4a409a40a58a22))) (q (q (w 0x29c2e188cd042e 0x13741da85110012 0x81c28584e309be 0x117450b83728173) (w 0x296421381fb08be 0x3c3b28511009a 0xcec27481c70ece 0x3fc05280b90ea2)) (q (w 0x81c3f98a5f0ad6 0x10f4060800f01d6 0x252052c4e904e6 0x142204ac0a5040a) (w 0x20743f08675064e 0x10dc252848d08ee 0x8240ef40a58a22 0x192c083852703ba)))))) (q (q (q (q (q (w 0x3fa05cc0a7038e 0x81c286856b1446 0x68c22186a2817f 0x86c10c832b023a) (w 0x123407687e10246 0x81c05f8511076a 0x23c42528273014e 0x1d4205fc43708ee)) (q (w 0x2fc3b3804d1446 0x11dc103850d0182 0xd4c2f6404d81d6 0x144424684d51466) (w 0x2fe3e08637086e 0x190c05f87950171 0x14342b580eb009a 0x110c350404d840e))) (q (q (w 0x18ac0ef8429023a 0x2074340867f0a4e 0x1d943c48511076a 0x30400781c7009a) (w 0x81c286856b01d6 0x12bc052404d814e 0x1d9c17c87508173 0x2e43aa40bf8eca)) (q (w 0x19fc3ec849b0eae 0x2fc1da881d0cea 0x1aec07f82730a22 0x304007804d09d2) (w 0x81c286856b01d6 0x105433482a0809b 0x1e5c25780a5076e 0x12342888477086e)))) (q (q (q (w 0xc1c0fe82fa814b 0x11944488225098e 0x1a2c3e086450cba 0x13a405286870d12) (w 0x1d1438b873d0d76 0x1d0c23b80c10e7e 0x2e62468511001e 0x17b44f484650089)) (q (w 0xc9c19286370f82 0x2e436284cb0d0e 0x1cfc3a68477091a 0x1c5c3a187451236) (w 0x3ac060800f009a 0x116103850d0ad6 0x136288833b0d85 0x1dcc0268a230ea5))) (q (q (w 0x1143b187410efa 0x3ac04a80c1001e 0x116103850d0ad6 0x17b204ac4a50149) (w 0xc8c31b82cb04fe 0x11dc3cb88090d0e 0x6b2052c48d0a22 0x2341b240b989f6)) (q (w 0x13a2046c51d078a 0x89c21640bf845a 0x35e2b783951362 0xfe453d8331121d) (w 0x15bc1ca89b101ae 0x45616a853c81af 0x5241c9804d0dcd 0x1e5a08dc00f0dde))))) (q (q (q (q (w 0x46c3754123912e 0x140a08dc6f501ae 0x46c37c81490726 0x133425481b48237) (w 0x7042744133898a 0x1be41b683510406 0x4d606b88bf0152 0x13a4076821704cd)) (q (w 0x1be412781351006 0x159406b86eb0152 0x46e45f811b0df6 0x4d621585230e51) (w 0x24f208dc11b0291 0xdba09ac565026a 0x14b419e867d0e5e 0x4da0a4c3b50c12))) (q (q (w 0x1a1c397880d067a 0x124c4c287970246 0x16b42dc81b50292 0x144452d85b70b6a) (w 0x70409a86fb094a 0x1bbc35886f10dc6 0x1a4c1da8351001e 0x86410d8217014e)) (q (w 0x35c37586f501da 0x73c12388e0826b 0x288c3744149845a 0x80c43186fb009a) (w 0x1bbc084813509d2 0x35c375811b001e 0x297c3fc41358dea 0x1bec25285110ff6)))) (q (q (q (w 0xed409a800f0dde 0x218c37a80d70dd6 0x18ac2c4414b8236 0xfac1f2883d01a6) (w 0x129428887fb14b6 0x286c37d40d3876a 0x13dc10d821901a6 0x80c27481c101da)) (q (w 0x1b8c1a881350296 0x46c00786ef0de2 0x34e37a80d70dd6 0x372088c11b0221) (w 0x9a206ec1030156 0x165428241358de6 0x1d409a825d0e52 0x46c3588693122a))) (q (q (w 0x1b9c1e383d914f6 0x424375413581a6 0x4d609a814b81ae 0xc8c09187e30ff1) (w 0x1bac37a800f0dde 0x29ea0a8c3ab0df6 0xf641e3865300ea 0x91c328872902c3)) (q (w 0x52c3498151026a 0x34c37380d70d62 0x121c37441358222 0x1a4c0b08323061e) (w 0xf641e38a7b0296 0x96c3e5868d0c56 0x1bbc358823f0ca2 0x35c3758529001e))))))) (q (q (q (q (q (q (w 0x1bec06986e70dea 0x4d609a83ab0222 0x2b405989c701c5 0x207437685d30d6a) (w 0x48c34383230f82 0x14a437487f90d8a 0x1bd400786ef094a 0xf641d586fb0a22)) (q (w 0xc3c20580dc81c7 0x29ec349807501c6 0x1ac41ec83c70296 0x1b9c29480d70dd6) (w 0x37609a811101a6 0x174c31b85ef0dd9 0x9fc362868710de 0x14a44c4836b0dd2))) (q (q (w 0x1bd400786ef094a 0x1fe405286ec81c7 0x1ac41a6828d00b6 0x1b9c06b86eb0236) (w 0x1bbc08886fb01a6 0x42434986f5001e 0x38c2f180b30c42 0x46c08886fb01ba)) (q (w 0x34c37380d70dd6 0x16c24082c2814b 0x1fe419c87470532 0xe1c34883630dd2) (w 0x38c0598621014a 0x1bbc2f181090d26 0x35c375811b001e 0x144406986e70dea)))) (q (q (q (w 0x29606e81110df6 0xf843fc837d0b65 0xeac1ec83c70ff6 0x1bbc25286eb0d62) (w 0x29437d8511001e 0x35c06986e70222 0x103c2c840dd8dea 0x4d605e80c30dd2)) (q (w 0x1a4c03785ff08e9 0x1fe424c83230656 0x1bd400786ef0d62 0x215c37d80d70dd6) (w 0x3c37784a5026a 0x2cc310809b0a22 0x178c37586fb01c6 0x35c08880a501ba))) (q (q (w 0x46c06986e70dea 0x2543ed84d4814b 0x34e09089de812b 0x1be42b5811b0fa1) (w 0xf1408a40d7814a 0x8a4146811481bb 0xa2411a829281c7 0x15ac0c080e314f6)) (q (w 0x1be406b86030236 0x278c34b40e3814a 0x141426e84e10223 0x46c2b583db0df2) (w 0x29437c80d70c06 0x1aca052c0e305a2 0x227a06bc3d9070a 0x38e127840d0176))))) (q (q (q (q (w 0x1eba08ac0a50ded 0x8c4036411b821a 0x1b616a8169032a 0x4d624888f3088d) (w 0x13a205ac0b509d1 0x744274414b84da 0x55c0f4815a82a3 0x49609284e882c3)) (q (w 0x13a20b4c1eb09d1 0x7b4274416d83de 0x62611084e88303 0x13a20cac1f109d1) (w 0x2bc274419983e6 0x2de05b84e8815f 0x13a20d0c20109d1 0x73c274412b8256))) (q (q (w 0x4b609684e88347 0x13a209cc1d70271 0x248427441a590be 0x6be44984e8835b) (w 0x13a20e0c71d09d1 0x209c27441cd9006 0x7460eb8a58839f 0x13a20f3c25109d1)) (q (w 0x8ec27441e9907e 0x7b613884e883d7 0x61a014c1d70051 0x2c4274418783ae) (w 0x4c609884e88163 0x13a20ebc53709d1 0x24bc27441a98352 0x5260a484e883df)))) (q (q (q (w 0x3420b0c16109d1 0x34600481bb118e 0x6ee1e383d90785 0x281a0f8c0a31351) (w 0x16ea0f9c87b1142 0xf6404a8753051a 0x1d5438d87570756 0x7e62948833001e)) (q (w 0x2543d984150115 0x1d4c2468477086e 0x7e413d827f051a 0x1294270871b0eae) (w 0x22e419800f0eaa 0x3ac04580450dd1 0x299c3a840459066 0x1d7a022c8ad008a))) (q (q (w 0x11645680451082 0x114280864d0dd1 0x1cca022c8ad0d7e 0x24c2045c05b11ee) (w 0xcb425d407d80fa 0x7e418180b883f3 0x154205cc3fd0862 0x25e20fec3230656)) (q (w 0x47c093420189f6 0xe140cf41278436 0x27fc3234203868a 0x27fc05682d2840b) (w 0xe244ff81d48413 0xe241a28365015a 0xefc18a80148423 0xb6200ac2110796)))))) (q (q (q (q (q (w 0x8861b082c306f6 0x8841b3828f03a9 0xf0c0fc837d07f6 0xefc1a283890012) (w 0x5600a82110796 0x5b204fc0a9013d 0x23fc4a140a989c6 0x11620b6c1650d52)) (q (w 0xed404a41d5825a 0xd241a380108423 0x1d6436481fe8023 0x1f643dc83e913ba) (w 0x8a626f89768443 0xa3422b8091099d 0x1db42b481f9071e 0x8b60568a3c8123))) (q (q (w 0x2ac18b808b0585 0x22e197807512ae 0xd8c26180830021 0x150c116808b0376) (w 0x424354879d051a 0x1f6440d408b8122 0x16fc0e242378f72 0x113c25284f1046e)) (q (w 0xa43d5878709fe 0x38408e82690ae2 0x1bdc0e1808102ae 0x40c1f4804b074a) (w 0x19443d280fd016a 0x5b446b80cf149a 0x20c02d83c30022 0x104c3ce854300de)))) (q (q (q (w 0x1d7404881090d52 0x11fa025c08b070a 0x1982037c66700c2 0x1bc02d804b065e) (w 0x424354879d0a86 0x1fc28d404b8122 0x88c066831701d2 0x1d44ab87290156)) (q (w 0x12c0dd835f065e 0x24408486a90a86 0xc5c28d404b8116 0xcbc2a180870156) (w 0x12c1b481bb00ea 0x1be04881090d52 0x19440be857104d1 0x344042865301ce))) (q (q (w 0xf6c197807500de 0x2b406583690376 0x104c08486a90096 0x24d2025c5430122) (w 0x1fe056806f8166 0x3600680051269 0x1082042c0630ded 0x1db4045c32b12e6)) (q (w 0x12c3ce83e10806 0x22a055c6a900a6 0x12c3ce87a507d2 0x29743ae86a900a6) (w 0x222418f82288117 0xa3439980cb0206 0x93c4ea808505a2 0x2ac177876d0116))))) (q (q (q (q (w 0x3603f807d001a 0xdac50383db0e71 0xb4403f800d057e 0x61c05f400d851a) (w 0xc0439980f100ba 0x4443d8453004e 0xda41468a4d1416 0xda4037800d0376)) (q (w 0x1cca006c00d0376 0x58405b835f009e 0x6340c2819503ae 0x1cca013c2fd0942) (w 0x75c05b835f0686 0x9c29c85ab032a 0x4b40ea887b09da 0x291a013c00d051a))) (q (q (w 0x1bda027c3e9094a 0x4b443d4027804e 0xa3405a8a0b0dee 0xc4c28d4027804e) (w 0x93c22682290632 0xf64006828d1112 0xa94163406f8376 0x13c3ae838500fb)) (q (w 0xa34444843b0f0e 0x244006804b0f3a 0x1bc3d283ab0f46 0x1bda027c3d90376) (w 0xda433380b3025e 0x10ec44481a7055e 0x1be027800d051a 0x16640f280a10731)))) (q (q (q (w 0x1ef40618217047e 0x104c0258791056e 0x1bdc04880270f46 0x13c1468a0b0136) (w 0x13e203fc11d10f6 0x223415b85c50146 0x641e8408588f6 0x7c200cc5990c56)) (q (w 0x1f540fd81df0336 0x86c00c85d10b8a 0x71c23d80850432 0x172c04d8810810b) (w 0x4fc19c81fb149a 0x1fc0e380850baa 0x12c3c887310f3a 0x1e1c04880270f46))) (q (q (w 0x13c2b1875d00de 0x226c2a58018809f 0xe1403e85aa80df 0x13c006828d0ac6) (w 0x1f61f48466801b 0x206a03fc3db009d 0x2163ec87b907d2 0x1f43d289d5009d)) (q (w 0x30c2c887b90fb2 0x1e1c3ce80910096 0x9c006875d0052 0x27dc1de407d809e) (w 0x188c44d8a0d0d1a 0x129411b83711376 0xce424f846907d2 0x1fc03e809b149a))))))))) (q (q (q (q (q (q (q (q (w 0x12c3c8873106a2 0x1e1c3ce80910a52 0x1d7402780270052 0xcbc1e1400d801a) (w 0xfa42528236804f 0x1f634088508097 0x52203fc59b141d 0x7e43bb408b8a3e)) (q (w 0x28606080a48123 0x19e2052c9d50cf1 0x43c055c61b0142 0x15a411c40ad8ada) (w 0x7e421940b3871e 0xe3c1e6856d01ba 0x2ac2b680ad0166 0x2b60db81148157))) (q (q (w 0x2242059c2070229 0x63c07740b78d5e 0xf6c3d580cd0183 0x6740fb40d18a3e) (w 0x37612187bb0fb2 0xeea070c1290229 0x14c2073c5b70c3a 0x29c01140fd8b0a)) (q (w 0x43e0d281148207 0x8bc0e0812d039d 0x15ac08a8047021e 0x4a605385c0821f) (w 0x15ac45680450a0d 0x4ac08a4045821e 0x4ae0ae8114821f 0x452097c22f0301)))) (q (q (q (w 0x51c08a4125824a 0x4b60968114827f 0x1dea0a2c1450229 0x15943b84147801a) (w 0x3f44f7415d8ade 0x45207ec84f0f82 0x2341be415982b2 0x2361568345145e)) (q (w 0x2241d182f50015 0x98c07880e9127e 0x26ca005c06704be 0x1f52074c493076e) (w 0x3c3aa40f18cda 0x55e0ab811482c3 0x1fda023c0470229 0x74c06a417d801e))) (q (q (w 0x61e1c7872481ab 0x2e20c6c3cf0669 0x26404f40b98712 0x63e25a809e8133) (w 0x107a0cac4b10b19 0x9bc00f419d84de 0x696204855e803f 0x4520d3c0a70cc9)) (q (w 0x6fc08a41b7837a 0x6fe0e18114837b 0x4520d0c1a10229 0x6e408a414f829e) (w 0x19603281148373 0x45202fc05f0229 0x17408a405980b2 0x50e0a1811480bb))))) (q (q (q (q (w 0x452031c0630229 0x56c08a415582aa 0x46e4b3811a822b 0x28c062801b03bd) (w 0x1a3432480e482b7 0x70e059850c81cb 0x5620e2c0b30a15 0x199a0a6c12b029a)) (q (w 0x41406580cd00ee 0x16b42ed40778202 0x12342ae87830203 0xdcc185837083a7) (w 0x75e02c898a83ab 0x4aa0f2c3e90a95 0x50c0208171024a 0x12dc0db81708083))) (q (q (w 0x15642ad82690a46 0x6ac22583c283e3 0x106020815483ef 0x8ac20083f70785) (w 0x6f40c84187830e 0x1152103c0e100d2 0x4aa111c49d01c2 0xf0a0c2c1850316)) (q (w 0xea4043806b00e2 0x6dc05681e680e3 0x93c0d080bf04ca 0x62e02f8666810f) (w 0x37c06d81d703c6 0x36e0df826502ce 0xebc1db852b0d71 0x59e24e820681bf)))) (q (q (q (w 0x13bc05882ad1099 0x199a0f1c1690332 0x199a031c05d00c6 0x79e0df893900e2) (w 0x9a103c1bf02ad 0x79e0f380278666 0x6fc132422980ca 0x8ee10b86a10473)) (q (w 0x91e0df80650255 0x8e2043c009010d 0x6dc08a424b842e 0x9460d18168849b) (w 0x22603481bd0111 0x1420dec4290d35 0xac409f8059017a 0x514129891680a3))) (q (q (w 0x10ec0af4253896e 0x2fc058813082bf 0x96610c89548263 0x37a0c5c0590315) (w 0x82415d40df8cba 0xb1c160816f05ea 0xa241c282ab12d6 0x184c0ef416f8012)) (q (w 0x2344be41df83ba 0xe1451789f11266 0x11dc0a3408d868a 0x101c1e141478f0e) (w 0x59e11e81668413 0xd2c14184dd03b5 0x5e632d8178847b 0x18bc121852703bd)))))) (q (q (q (q (q (w 0x9760e384210aaa 0x55409580590f69 0xddc10b811d0472 0x20f202cc1bf0f6e) (w 0x5564f782130436 0x19da12fc0b314bd 0x5d624a885102ea 0x30c10c80df0b2d)) (q (w 0x129412e40df856e 0x98e499807684bb 0x3540b8426d8ca2 0x24046426f80e6) (w 0x9c612f83ab011b 0x87c064894b0e6d 0xddc07a817b0036 0x17642d180a70f6e))) (q (q (w 0x17142cc8a0e8037 0x6a064c4a50036 0x11e41ad84a302f2 0x261432780c90f0e) (w 0x1cc43c8841507d6 0x10f43ce83b3075a 0xc942fb80c88037 0x14a4398879104ba)) (q (w 0x32621e879d014e 0x24cc0a286510d09 0x82c25e831f0446 0x241ad843b02be) (w 0x6e20b801a82bf 0x23e432880bb04c5 0x59c0df81e705c2 0x32408486a91262)))) (q (q (q (w 0x21140af87870036 0x1d2c1d983ad0a52 0x151412f876d04e2 0x15243df401b8012) (w 0x13240bb81288193 0x4a60c985b5084a 0x147c06680c10a81 0x33608687be8183)) (q (w 0x3340b980c102e1 0x1a3c06487370252 0xfac4c2807f0cc6 0x1e441d58415082e) (w 0x8d41d983ad0e62 0x240e3877b0f3a 0x108403f862e8183 0x7f4044826e80ff))) (q (q (w 0x1aa449881bf12ae 0x32600483230656 0x3bc035806904d9 0x79c00380bb0196) (w 0x1fc08486a91262 0xeac42280c10192 0x243b6879d046a 0x97c138801b0e96)) (q (w 0x1c48187a4800f 0x83c3a5400784be 0x1eba00dc3e1076a 0x1f644288817002e) (w 0x144431286230f82 0xed4006874a802f 0x255c06b893280d7 0x16a203fc323041e))))) (q (q (q (q (w 0x51433a81b10fb2 0x231c06c895100e6 0x6fc028847f042e 0x23c3c340738012) (w 0x1aa4035877b00e6 0x1e441d580171192 0x1d2c1d783b70e62 0x1e8c00d879d076a)) (q (w 0x6e12f876d000e 0x167a035c21b0219 0x153a030c00900c2 0xe144ff40738462) (w 0x1c3d183b50e96 0x3061d5825f0eda 0x256433380490401 0x126206824f01c6))) (q (q (w 0x1d2c00d87a50182 0x1db400387a3076a 0x168407a400784be 0x256414888888037) (w 0xd2c0ed823d09ca 0xeac1c487210122 0x92060c0070156 0x8f44ac802b042e)) (q (w 0x1b7439080910d6e 0x14441d58389146a 0x1dec246874b014e 0x3043ce80ab0f46) (w 0xffc00387a5002a 0x159c05c402b800e 0xae003802b0123 0x27e205cc4ad04d5)))) (q (q (q (w 0x1e003802b0ade 0x24fa015c3db0119 0x4144ac806700be 0x108a02fc1bf00ea) (w 0x19444e04067814e 0x32c06a807302e2 0x1aa449881e70176 0x211406480670212)) (q (w 0x1db4004879d000e 0x5b2039c02b0e96 0x1d402f865100ca 0x102c03381090d52) (w 0x1d2c3ce80070192 0x1cc4bd876d0056 0xf84107402b8012 0x129428880070ff6))) (q (q (w 0x1f6c12c40678f3a 0xfac086883d0f96 0x26cc091849507ca 0x1aa40df807f01d2) (w 0x1e4400380670212 0x14443ce8a5b0e62 0x19e3c3879d028e 0x1fec1f2872f0205)) (q (w 0x122c41840738a22 0x38403487d90322 0x9a411f86510f96 0x1cc08486a9037e) (w 0x86410d877b0b6e 0x29c0768211042e 0x129452d80670e96 0x1e44003836d0f0e))))))) (q (q (q (q (q (q (w 0x24288879d0e62 0x24cc203816e80cf 0x224429407392fe 0xcac3548931037e) (w 0x3b410b81030646 0x3dc1c140758012 0x280c04084eb01f6 0xe7c03482ab1262)) (q (w 0x1aa40df82690ca2 0x3b410b80750212 0x19c27e80730e96 0xac3d185450ae2) (w 0x19e004876d0f3a 0x6ea03ac40d041d 0x93c024806100be 0x12608486a9081a))) (q (q (w 0xcac35481bf12ad 0x1d2c07181030646 0x8a202fc79d00ea 0x1aa412780e3034a) (w 0xac3d1805f0212 0x19c3d284fb0eda 0x189c1f9802280bf 0x1d2c053836d11de)) (q (w 0x1cc43c8800700e6 0x123421c40238f3a 0x55c09d85870916 0x7c400580330062) (w 0x36c0538667118e 0x6fc02882530316 0x1d2c206824f01c6 0x8c08480490d52)))) (q (q (q (w 0x19c3d284fb00be 0xac3d18007038e 0x2e004876d0f3a 0x16c2011c86b13dd) (w 0xa1a015c2190436 0x135404b802b0042 0x1f0406e837706ba 0x164c2c8884f101a)) (q (w 0xc605385c30a22 0x15e42ce80550215 0x1e1c52d802b0b6a 0xce419f801d12ba) (w 0x1cc43c8835906ba 0x86428883890826 0x1c05385c30436 0x2ac3d180150e96))) (q (q (w 0x6a00ec00b07fe 0x19fc0ad802b09aa 0x180442d852701ba 0x314061801d0c16) (w 0x71c05385c30a22 0x1e7400a874b0062 0x1e4400580ab0f46 0x2a003c7a5000e)) (q (w 0x5c2003c0070122 0x24328400b8012 0x6e00487e8802b 0x1ca200ec009118d) (w 0x2403b40318012 0x2600480408067 0x99a020c1db0785 0x12600d81b7002a))))) (q (q (q (q (w 0x14605982350ad6 0x3d202ac0b30d99 0x97c003405f8042 0xd7404b8984800f) (w 0x216c34088170b6a 0x171429387d901ba 0x18628882730b7e 0x9433a80a303fd)) (q (w 0x8fc134821712a2 0x19e24685110c0a 0x14ec17882ed0f65 0x28cc3434073877a) (w 0x1e9428b839b0966 0x1d621b80070eba 0x27c3c8873100e5 0x10dc25280070eba))) (q (q (w 0x134444d87a880e7 0xfa414d80b701ca 0x1dc03a807280ef 0x1e943d180ab0eda) (w 0x343bd80070eba 0x51c00387a30cf2 0x1e8c01486790f0e 0x15fa039c0070eba)) (q (w 0x166c31b81c90a7e 0x1a1c14f841b0e5e 0x2dc21b88090d1e 0x1cc43c3814711be) (w 0xebc1f485110f22 0x1d743d280990e96 0x19a03ac48d000e 0x5c46486a9037e)))) (q (q (q (w 0x343bd807508b6 0xebc1db85710e96 0x1cc4209809907d2 0x14a4003875d0f22) (w 0x1f200bc79d0f4a 0x69c0aa810d0a4e 0x19e053851114b6 0x149c10981751079)) (q (w 0x19a03ac2fb0d02 0x10f43d287910e62 0xec41dc80070eba 0x19e294804f0e96) (w 0x19c14d83ef0e8d 0x1d74027874b0676 0x1e942888529000e 0xbb417487b280cf))) (q (q (w 0x29c0ca807480fb 0x14443c887310c32 0x123423b843700fa 0x2da03ac7a5094a) (w 0x1f6288829b07de 0x1a1c31b81d90bf9 0xfb41cd84b300f2 0x123421b807d00ea)) (q (w 0x1c3ae80670ef6 0x2842033c7a50a22 0x14440e381a700d6 0x17e42fd833b014e) (w 0x10f43d287910e62 0x1d74294804f0e96 0x22040ea406b800e 0x12ac1f788170d12)))))) (q (q (q (q (q (w 0x1d2c19d83b900d6 0x14a4003875d009e 0x4a035c79d0f4a 0x81426e84e5055e) (w 0xcb41a3806d03b6 0xf84177818d03f2 0x812009c577071e 0x1b40678633151a)) (q (w 0x12e42208673031a 0xe3c28880f1047e 0x4e009806d8aee 0x1cc43a5861905ca) (w 0x1db43d283ab0f22 0x1f542e6882280eb 0x86c05c810d00fb 0x29c28880250432))) (q (q (w 0x1e4439880750772 0x1e743bd848d0f4a 0x15743d880e680eb 0x90429387c11102) (w 0x1a3c34386890486 0x12ac1f7881701e2 0x1ac3bd8075059a 0x1444003875d0f22)) (q (w 0x5c03387870f4a 0x812033c79d00e6 0x1b414482d70086 0xec40fc874b071e) (w 0x1db4033839707da 0xeac003875d002e 0x5e3ce87a500e6 0x12c26c85bf03bd)))) (q (q (q (w 0x211c26982f30486 0xfa43c8873111be 0x1d743d180ab0eda 0x4840f04043800e) (w 0x7940b584d90af2 0x1a3c34485271102 0x1db4398804307d2 0x1c3ae87a30156)) (q (w 0x12c31a84888087 0xfa44238437021a 0x1db403b87910e62 0x121a033c7a30156) (w 0x19c346862b0192 0x10c3d180ab0eda 0x1e4439885f9059e 0x19e4006877b00ee))) (q (q (w 0x1d743d180ab0eda 0x120c1124043800e 0xc44ab4067864e 0xf6c068832308d6) (w 0x18ac3548487046a 0x12cc3fd868d0212 0xfa43ce84a50a2e 0x10c00680ab0eda)) (q (w 0xfa4006877b00ce 0x51c00b80ab0eda 0xa43c384a50cf2 0x1e74003875d0f46) (w 0x22c43a5400d8f4a 0x434256807c8087 0x86c10c83ef1402 0xf3c500806c80cf))))) (q (q (q (q (w 0x1db4120811f05ae 0x3cc3ea888d0136 0x1e44398802301ba 0x1dec28880070eba) (w 0x41c33a8529009e 0x1dec40e86810a4e 0x1e942888529009e 0x19c16f811a80d7)) (q (w 0x1f64035806d8436 0x13c3bd881d0cea 0x1c3ae87910e62 0x1ae3d285110a52) (w 0x1f6433f806d0a61 0xcec1ac860110b6 0x1cc4035874b014e 0x5c003875d0f22))) (q (q (w 0x1e9400685110f3a 0xf3c009406b8f0e 0x1c3ae80f30eda 0x19d4172800d0f4a) (w 0x14443ce84930a5a 0x1e1c00680170f4a 0xcec304401380d6 0x124c009874b014e)) (q (w 0x5c003875d00d6 0x1e9400685110f3a 0x19d43dc802e8027 0xaa035c0070eba) (w 0xbc121860f05ba 0xfb428881c701e2 0x1ac40e402f8682 0x1444294804f0ef6)))) (q (q (q (w 0x1ac3e7874a80d7 0x1c3ae801307da 0x1e743d2800d002e 0x125c010819c8027) (w 0x10dc42c85ef13d2 0x13c0a3877b091a 0x1444294879106a2 0x1e5c1f7804308b6)) (q (w 0x19ec3ec88190c72 0x86003875d0cea 0xd6430087d900d9 0x13c3a580a70676) (w 0x14c4296877b0926 0x1e44398802109aa 0x3400985110a52 0x1e94003875d002e))) (q (q (w 0x27643a540218f3a 0x1f0426a877b009e 0xd042598687101a 0x1c3ae80130042) (w 0x1e940068529002e 0x71c0a0400d8f3a 0x5e12781f68027 0x160c011860f1379)) (q (w 0x18bc08380128043 0x7ec15187d48047 0x71c2998681020e 0x24c41034043891a) (w 0x7ec214813b0d52 0x19fc08e81070c56 0x71c299888d0d02 0xf423e406b891a)))))))) (q (q (q (q (q (q (w 0x1e0a01dc3f10076 0xe412280c71186 0x71c0fd87d50336 0x1f0444d827c8073) (w 0x136401c85cb0ba2 0xe624681c70b82 0xdc063847f091d 0x42e880190b32)) (q (w 0x85c10c821b0026 0xb3c2ef803b0072 0xeac1db84170bea 0x3e43a587910e62) (w 0x1d741f383e3038e 0x20c23f4001800e 0x1aa419081bb0ce6 0x4c2e8862b0852))) (q (q (w 0x15143c882170436 0x3e43a585470f3a 0x1aa00cc0070eba 0x400c80430c2a) (w 0x12343c3854507ce 0x63ce80070eba 0x292c01cc19b03a5 0x195c29387c113ba)) (q (w 0x11fa01ec6630cb2 0x4243548253003a 0x1e441f8803b006e 0x145412240378f0e) (w 0x169c00185dd004a 0x1f5427381970b4a 0x26f4488403b838e 0x172c2e887c11136)))) (q (q (q (w 0x1aa201dc48d0076 0xb1431583331192 0x11ac00980630ba2 0xa2401d82170436) (w 0xc9414e86730992 0xa6401b8305061a 0xedc1d783ab0e62 0x1d2c0e3848d0a8e)) (q (w 0x1d742a2803d01f2 0x1f5201bc791000e 0x41c29387c10072 0x22e41ba86170c1e) (w 0x1d742a28791006e 0x21a40354037800e 0xdc00c848d0a66 0x1d2c027877b0002))) (q (q (w 0x1e8c3c3879d01f2 0x8aa000c0070eba 0x5a00cc00d0ace 0x342b3842f0662) (w 0xd6453681aa802f 0xcec00b83ab044e 0x1d7400c874b014e 0x10140068567000e)) (q (w 0xa400680010eda 0x6003875d0f0e 0x5e00380a50f45 0x105416784d901bd) (w 0xedc1d783e7082e 0x86410a401985e6 0x106c26884c5004a 0x166444d80c306e2))))) (q (q (q (q (w 0xebc246803d0732 0xa60938019076e 0x1cbc16784a70f65 0xa404e84d906aa) (w 0x12341d783b705e6 0x159c0c34029886e 0x1dec01480378eda 0x1e44398804f028e)) (q (w 0x14a422d85450f3a 0x1c3ae8001002e 0x18cc0fc4029801a 0x10145048163097e) (w 0x3e43b6824f0ace 0x116c1d580290e96 0x1c3ae8001002e 0xa140694029801a))) (q (q (w 0x298c2c785e700ae 0xb9415986728073 0x14c35481bf0072 0x166431580c50852) (w 0x71c3c887310732 0x247a01cc0070eba 0x1f0c28a8109036a 0x1f54009813d0202)) (q (w 0x1cbc2dc803503f6 0x27426c80030afa 0x1cc41f180390146 0x12341a881c70f22) (w 0x116c0a382f3086e 0x1dec003875d024e 0x15ca01ac529009e 0x5ac46485cb0f9a)))) (q (q (q (w 0x226c3158013018a 0x12341cc80210b32 0x4244e587c48027 0xd041e940218656) (w 0x4cc39789630a26 0xc2f585b90042 0xf400980a309b2 0x1e443988547006a)) (q (w 0x12341a881c70a8a 0x116c0a382f3086e 0x14a4027877b024e 0xdc003875d002e) (w 0xa400680010f3a 0xd6442d83988003 0x43a580a70676 0x15143c880170052))) (q (q (w 0x6003875d001a 0x18dc3e6819d0bdd 0x11a424680c30b26 0x1bc31e89648007) (w 0x1234001809d003e 0xc2441e400388d2 0x30c4f587c70436 0x90c1f48511056e)) (q (w 0x152a006c6550482 0x26a42be85d11136 0x19d42df803f0b6a 0x71c051809d0442) (w 0x90412183e90a22 0x2b400e40138caa 0x2a00bc01b0092 0x54019401b836e)))))) (q (q (q (w 0x7e05587a2803b 0xa6061804b0b21 0x1374270881f0221 0x20cc02a40339156) (w 0xfbc12b40358ec2 0x1e5c25987370a5e 0x16fc29387d90d02 0x12940e38a5b03ba)) (q (w 0x28400040378a22 0xee022875e8073 0xca01ec0b3002d 0x3c3c483db0ad6) (w 0x1a409c40338726 0x130c13d81d7051a 0x91c0df82b30376 0x188c46486ab00ca))) (q (w 0x12941f4819f010a 0x1f9c2b587f109c2 0xe4c0e180b3038a 0x1c000803b0066) (w 0x67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031669),(1,766332336755281972179083173967531094619792077469287620640),(3,1761333),(4,6863017554519419576372),(5,12483674284),(6,21104029996759813225657017908311883796),(7,2040039),(8,117112150016204),(9,2576175536713918174873880032092181),(10,1564844),(11,2097336),(12,1393950400152392780325350976276863806255570988),(13,12483698862),(14,122057334636676),(15,16644841596),(16,309519165960682802767305826321),(17,13023968827870202470444),(18,4612235516959581970452),(19,14631444625),(20,38387564200849228427427860),(21,14610384314609596538926),(22,139649050722388),(23,2576175536713881294898731927707701),(24,12483698833),(25,117106310783029),(26,136903559987286),(27,2576175538829538314151939539378196),(28,1843253),(29,136903559970902),(30,2097401),(32,1126023615995297996),(35,16711622708),(36,17181409464),(37,15237582624166085664855),(38,38388006967746292936794197),(40,2072825),(44,11364230278484180246581),(46,1122439),(47,93098061459272189442695205),(48,3445638017386795873775028239503387161826525204),(49,1196169),(50,1187977),(51,172884213875445635966184702720637212794933),(56,8043717261626612711559),(60,38388006967746293205286972),(61,262474421489161483201370275844),(67,2089012),(69,16980074548),(71,314474553079791145836574654517),(73,37783101322570410706468932),(74,21104030014092485154350856367713730626),(76,4685981954812272091189),(79,8322211925),(80,2040033),(84,1112490274037334068),(85,2072801),(86,1450159),(87,117107988783156),(88,10000318516),(89,2039993),(90,14295408692),(95,1548340),(100,1139547052750676049),(117,2039920),(118,563003285440004149),(120,572024229194088501),(126,1032507282617525139290985037877),(127,138552828133500),(131,3547447),(135,11074052148),(137,17114800341),(138,101166882275464),(139,77378041429181272033124453),(140,136903760986196),(146,11611185204),(147,4612194981816908029997),(149,101166882259080),(150,15369281588),(151,1139511872741081140),(152,1031425478731112500),(154,911231467481445198121057140781),(155,12544348973407935283220),(159,15503515783),(161,11745419399),(164,16778747956),(165,3732404118460760474107254697328692),(166,1035929080371937414),(167,11879637157),(168,12013690932),(169,139104933036084),(172,101166211170440),(173,1387262620415180805),(174,141303955308640),(176,136903559790678),(180,846777896962129972),(181,188022797295635),(190,141303955308646),(191,14295408774),(192,846777896961998900),(194,130304477339784),(196,12685107252),(199,4685981957011966451797),(202,4686022491058282995759),(204,846777896022474804),(208,1515572),(209,12550823988),(212,69289741610123846512237058394652581940),(214,1022420481855488052),(215,14429610036),(220,11879702673),(221,14832804046),(222,106393367981131390320869462),(223,1450129),(224,77380587620352029118365748),(226,16712122584),(229,572017632392921147),(230,17114800180),(231,1112492474402897972),(232,1008859098793811989),(241,74357129229045707612389428),(244,103366442246196),(245,139102516609076),(246,139100570148916),(247,990910679573217332),(249,762640283541868402806423461938),(250,562167574183426719163234791435327993823314),(257,14430150789),(260,122609976590540),(262,114852565035847539765919788),(264,21104030014092485154350856367311069250),(270,3910984495093021786156),(278,125908578640019),(279,16980090932),(281,34156213174254881670037540),(283,1860056472475123799),(284,104466222612625),(285,8486358058997509496848),(291,12349374609),(292,112),(293,104465953857597),(294,101166680948872),(296,846779546632224820),(298,8486475169086804394118),(299,309519165997544756919495245870),(303,2040023),(313,67),(317,1121517267790217412),(330,138555177050236),(345,113811265822856),(348,1135033015347060932),(359,15053020595190753755202),(363,123709353992340),(373,114860939934234693262360653),(453,139104932864215),(520,138555176222816),(524,1531277205459083284),(532,1585329197751697425),(543,9372054001961546399910),(548,8276163990502839726534314276036674),(578,38388006967746293205024828),(580,13134550210374361653293),(588,314473646385412920766806753312),(604,123709823844559),(609,990910679572594801),(618,14020097521898996146268),(620,1842008535035191302),(633,17114800312),(652,53332153114677),(659,3547445),(681,1139547610023657685),(709,119860459266183),(714,135802438254779),(717,3547417),(720,3252517),(733,1135042911152996548),(734,1841999188716781584),(752,9371513496330056687701),(772,37783433354950489835978772),(774,136905708183736),(789,3514721),(797,3481957),(800,3383655),(810,572025878663061566),(819,9798992004),(821,137453853434069),(823,423388948346871828),(866,14093884498193632993367),(931,314473646385412919117069566022),(940,1540300898059345990),(985,279807698323500494243930701892),(992,3416445),(993,37782916796576829731733536),(994,37783433354953239219109968),(1001,1130524467246309524),(1002,20804255797),(1018,314474553079800153585719427120),(1028,314473646385435442613838397520),(1030,3416405),(1044,122060287959175),(1048,15200680126069894455316),(1049,136905774579798),(1058,16980336855),(1068,38388006967746293205270608),(1069,3514709),(1082,1157562007659987028),(1085,125909249728676),(1088,3449175),(1092,1135033015347019972),(1107,2535563671855448907461402672087084),(1110,136903560470614),(1124,1585329197751713809),(1134,1387155418031472676),(1144,13208377720715449483311),(1154,120960709206164),(1180,114361021636741),(1191,208924121587772),(1232,29319919527918515347783700),(1235,170431214927879),(1244,15680241429891399876688),(1270,188022998655063),(1280,2576128491667288936085707345477676),(1303,139102651064525),(1306,15101255815),(1325,572024229797994543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x27c01980510e99 0xce00380010076 0x401980510f3d 0x9ec27582b88067) (w 0xfe1c9828d0596 0x1d82021c3910aa5 0x10543d9404589e6 0x1d4c04a8437091a)) (q (w 0x1d5c38d827f051a 0x16ec3a9404f894a 0xd8c1d583d9012a 0x13843ab871b0a52) (w 0x11dc027808e80a3 0x20cc028828d0ea6 0x1d5445683930c1a 0x3c00387510eae))) (q (q (w 0x1ea027c0010066 0x71c3ac815b13da 0x92028c3e902d6 0x3424681090476) (w 0xd94146809b0ee6 0x1e04139851104f6 0x71427080b3001e 0xbc07e400d8726)) (q (w 0x1f14312848d04ae 0x961f48511083a 0xbe0df80650565 0xc14012832b0d42) (w 0x90400683ab0376 0x3c4270823f0486 0x1e043b283e9038a 0x9cc1c98511001e)))) (q (q (q (w 0x253c059824a801b 0x1f54028823f0d46 0x18ac17588c90a52 0x166c29387c11102) (w 0x1a1c344868d020e 0x14441f486c50d1e 0x24c3b14025894a 0x1d8a028c27f051a)) (q (w 0xeac1ec88591112 0x1294294805104f6 0xa242c582c880a3 0xe4c261827b00ba) (w 0x13642e589a680a7 0x19c167803701fa 0xfbc1f681c70a22 0xca4017869c80ab))) (q (q (w 0x19ac02981bb00aa 0x13743b3827307c2 0x137c27080510646 0x7ca017c393038a) (w 0x23c11b87630b7e 0x71c26f84e1005e 0x12940128767038a 0x40198393001a)) (q (w 0x5f401e400d809e 0x10a401187c2804b 0x11dc24681270032 0x1ab43bf81090656) (w 0xb426f824710f6 0x2cc08981c50f32 0x66139839306a2 0xb1c12a82a90375))))) (q (q (q (q (w 0xa341168063007e 0xa011c393001e 0x8408483b7075e 0x91c23b848d0d5a) (w 0x44c3cc802d0efe 0x6413983510166 0x9429480070046 0x13c0008033001a)) (q (w 0xc0ae803c8007 0x2841248001001a 0x1640de40038002 0x182c40685270c4a) (w 0x400388ad001e 0x23742d0805e801b 0x129452d80610056 0x3c3aa8757006a))) (q (q (w 0xed405380070002 0x3b410d8219038e 0x6410880448033 0x3409b835d09a2) (w 0x3c3aa87570e36 0xc39e83b5014e 0x400388ad0066 0x92003c0070ea2)) (q (w 0x3600787430132 0x8fc08482390d31 0xdc32a8029042e 0x21d400b40198e2e) (w 0x2cc00680190043 0x6400980208033 0x2cc38b8745001a 0xcc00180010a32)))) (q (q (q (w 0xa6c3a3400d800e 0xcec1dc88a71402 0x124c50040138a22 0x86c009866f0c12) (w 0x144401b8a5b0432 0x57400b40198676 0x7443b3871f0032 0x1cfc059800f0eca)) (q (w 0xcc0008007001a 0x601c82490006 0x1d7a001c0ab0e99 0x2b400d40078156) (w 0xe001873e801b 0x1c200cc3db1209 0xc449c866700b6 0x102c104401b804e))) (q (q (w 0x1f4c00880408043 0xf3c1c782d70972 0x8e056800a8023 0x22013c1ad08a9) (w 0x14340e782610312 0xa600080470a16 0x4ac0c18185004d 0x22a013c001025a)) (q (w 0x68400b402b8002 0x8a00bc5710002 0x1740d1812b004e 0x4b405f813102d2) (w 0x6a013c0010342 0x40d788450056 0x40c482508037 0xc604f803a805f)))))) (q (q (q (q (q (w 0x602013c0270491 0x40cc40338002 0xde00080b4806b 0x54201cc001015d) (w 0x40d1403d8002 0x106000822e807f 0x702022c001035d 0x405f40478002)) (q (w 0x14600081cc809f 0x872029c001039d 0x40f440558002 0x16600081ec80af) (w 0x52a02dc0010419 0x40f7405d8002 0x18600081ea80bf 0x522032c0010351))) (q (q (w 0x40a940678002 0x1ae00080b080d3 0x682036c0010151 0x4097406f8002) (w 0x1ce000810e80e3 0x21a03ac0010249 0x40f140778002 0x6000800880f7)) (q (w 0x1e8a004c04f0065 0x5843ae40338822 0xe14414866680fb 0x28bc01c80210406) (w 0x5413240198032 0x2c0568015809e 0xe6037824c8043 0x1fe33380730069)))) (q (q (q (w 0x1fa029c05300f5 0xdc004407b80d6 0x5e2a280168013 0x4fc01c80230229) (w 0x114015806300f6 0x5a011c04100de 0x26e2015c06f00c2 0x1e1c3148477094a)) (q (w 0x122c06480230842 0x1e743bd83ab0a82 0xe6013850f0082 0xd401f80750041) (w 0xe44d0809b00e2 0x1bc02080190e96 0x6c354401989a2 0x1d4029401b8212))) (q (q (w 0x761f080bd003a 0x1ec002801b0032 0x1db4037804100b2 0x1e1a00cc0170eba) (w 0x6c06480230932 0x6400e876d0f3a 0x1043ae807b000a 0x1600b806f00b2)) (q (w 0x3ac002401784be 0xeac270805e8033 0x2cc04a81190c1a 0x1c6c01d82110e7a) (w 0x9c3ab875300fa 0x1400b87510032 0x5403a8034800b 0x5e037804f00d6))))) (q (q (q (q (w 0x2200cc1b90229 0x26059860d09c6 0xcac22481770b79 0x12c40487f50cea) (w 0x6e03c8477032a 0x1a2004c0090055 0x1d2c059856b008e 0xdb404f80ff0082)) (q (w 0x760138009000a 0x1d2a010c0270ef5 0x9240048021031e 0x1343b94021800a) (w 0x1d0a011c0270e82 0x9cc0c787450036 0x8c246851107d2 0x2400e8021001e))) (q (q (w 0x1dac00dc0050492 0x144419d81f4803b 0x11dc2528437013e 0x1cfc3b6800f0eca) (w 0x6c3b180050012 0x4a010c027003a 0x18d432b84d5026a 0x72c0ca80210cea)) (q (w 0x144419d87670e3e 0x11dc2528437013e 0x1cfc3b6800f0eca 0x6c3b180050012) (w 0x42002c027003a 0xa52004c005006e 0x7c00240118716 0x1e00280070022)))) (q (q (q (w 0x1bc027804500f5 0x45a008c005146a 0x9243a980070ade 0x143ae80b300fa) (w 0xa003c0270022 0x27c019801f0086 0xe00380050826 0x5cc11f80550909)) (q (w 0x13c124801504ca 0x8cc08e802e8023 0x72c00881b3001a 0x129423b8437032a) (w 0xc124848d0a22 0x1d4000400380de 0x1bc00a801702ca 0x13940a7843e8003))) (q (q (w 0x96c0338595005e 0x1e1c00080ad001a 0xcec02780490006 0x1dec03780090e96) (w 0x9c00385450f22 0x405080048003 0x199c0a180188003 0xf403a80730016)) (q (w 0x60c0054003807e 0x5340ac812b0286 0x17401f8003006a 0x1e92001c0b3001e) (w 0x14ca002c0770002 0x18ec33f805b0912 0x1904303885b11e2 0x11dc21b88310832))))))) (q (q (w 0xa40bf4007891a 0xb4306839300da 0x1402880b30e9e 0x10a435640098002) (w 0x18c03280030c4a 0x13c00380570136 0x943bf84770166 0x2401887610bc2)) (q (w 0x1402880eb04be 0x1443b880270002 0x140508001000a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h96 h100 h116 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1431 96),Z2416,Z3707⟩,⟨(R Z400 u80 80),Z1729,(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1941 101),Z3084,Z4039⟩,⟨(R u85 Z1103 85),Z2221,Z3328,Z4148⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1527 96),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z469,(R Z1787 u36 36),(R Z2803 u120 120),Z3911⟩,⟨Z903,Z2009,(R u121 Z3143 121),Z4086⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3491,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1566 27),Z2557,Z3784⟩,⟨(R (R u12 (R Z587 u11 11) 12) u44 44),(R (R u100 Z1865 100) u116 116),(R Z2856 u120 120),Z3999⟩,⟨(R Z959 u20 20),(R u57 Z2076 57),(R Z3209 u122 122),Z4116⟩,⟨(R u96 Z1222 96),Z2358,Z3564,(R u96 Z1222 96)⟩⟩,⟨⟨(R u100 Z180 100),(R u96 Z1647 96),Z2613,Z3831⟩,⟨(R u78 Z714 78),(R u101 Z1901 101),(R u121 Z2937 121),(R Z4017 u20 20)⟩,⟨(R u85 Z1060 85),Z2161,Z3291,Z4132⟩,⟨(R (R Z1314 u28 28) u58 58),Z2382,Z3613,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1449 21),(R u79 Z2424 79),Z3713⟩,⟨(R Z405 u80 80),(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨(R u12 Z795 12),(R u37 Z1961 37),(R Z3101 u122 122),Z4043⟩,⟨(R u85 Z1108 85),(R u100 Z2254 100),Z3339,Z4152⟩⟩,⟨⟨(R u65 Z65 65),(R u78 Z1536 78),Z2478,Z3761⟩,⟨Z479,(R u100 Z1798 100),Z2813,(R Z3915 u60 60)⟩,⟨Z922,Z2027,Z3158,Z4090⟩,⟨(R u85 Z1167 85),Z2325,Z3505,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1583 96),(R Z2565 u58 58),Z3791⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R (R u100 Z1869 100) u116 116),(R Z2883 u64 64),Z4003⟩,⟨Z981,(R u121 Z2100 121),Z3231,(R Z4120 u120 120)⟩,⟨(R u57 Z1245 57),(R u78 Z2365 78),Z3572,(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R Z1656 u80 80) 96),Z2636,Z3839⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1907 37),(R u121 Z2941 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1066 85),(R Z2168 u122 122),Z3302,Z4136⟩,⟨Z1328,Z2388,Z3639,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1478 85),Z2429,Z3719⟩,⟨(R u65 Z443 65),(R u100 Z1754 100),Z2766,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),(R u57 Z3106 57),(R Z4047 u60 60)⟩,⟨Z1128,Z2261,Z3432,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u78 Z1540 78) 96),(R Z2486 u80 80),Z3767⟩,⟨(R u78 Z502 78),Z1811,Z2824,(R Z3982 u20 20)⟩,⟨Z929,(R u100 Z2048 100),(R (R Z3181 u58 58) u64 64),(R Z4097 u60 60)⟩,⟨Z1180,Z2335,Z3521,Z1180⟩⟩,⟨⟨Z139,(R u79 Z1595 79),Z2586,Z3816⟩,⟨(R u78 Z650 78),(R u101 Z1889 101),(R u57 Z2924 57),(R Z4009 u120 120)⟩,⟨Z1026,Z2117,(R (R Z3236 u59 59) u64 64),Z4124⟩,⟨(R u121 Z1271 121),Z2369,Z3578,(R u121 Z1271 121)⟩⟩,⟨⟨Z333,(R u37 (R u1 Z1672 1) 37),(R Z2643 u116 116),Z3866⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),(R Z4028 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R Z3311 u120 120),Z4140⟩,⟨(R Z1339 u122 122),(R Z2406 u15 15),Z3649,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1507,Z2444,Z3742⟩,⟨Z455,Z1765,Z2778,Z3907⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),(R u57 Z3118 57),Z4082⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),Z3437,Z4160⟩⟩,⟨⟨(R u1 Z91 1),Z1544,Z2511,Z3778⟩,⟨(R Z509 u76 76),(R u100 Z1853 100),Z2851,Z3995⟩,⟨Z934,Z2064,Z3204,Z4101⟩,⟨Z1214,Z2346,Z3546,Z1214⟩⟩,⟨⟨Z173,(R u96 Z1639 96),(R (R Z2593 u116 116) u122 122),Z3827⟩,⟨(R u78 Z702 78),(R u101 Z1894 101),(R u57 Z2928 57),Z4013⟩,⟨(R Z1039 u116 116),(R (R Z2140 u44 44) u58 58),Z3260,Z4128⟩,⟨Z1293,(R u78 Z2373 78),Z3603,Z1293⟩⟩,⟨⟨(R u79 Z344 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2671 u20 20) u36 36) u60 60),Z3875⟩,⟨(R u79 Z768 79),(R u101 Z1937 101),(R u121 Z3036 121),(R Z4032 u20 20)⟩,⟨(R u21 Z1080 21),Z2217,Z3321,(R Z4144 u120 120)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u79 Z2412 79),Z3665,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1433 96),(R u79 Z2417 79),Z3708⟩,⟨(R Z401 u80 80),Z1732,(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨(R (R u79 Z774 79) u80 80),Z1957,Z3088,Z4040⟩,⟨(R u85 Z1104 85),Z2222,Z3331,Z4149⟩⟩,⟨⟨(R u65 Z62 65),(R u96 (R u78 Z1529 78) 96),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R u12 Z473 12),(R Z1788 u36 36),Z2806,Z3912⟩,⟨(R Z906 u20 20),Z2011,(R u121 Z3144 121),Z4087⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3495,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1571 27),Z2560,Z3786⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u100 Z1866 100),Z2862,Z4000⟩,⟨Z968,(R u57 Z2080 57),(R Z3210 u122 122),Z4117⟩,⟨(R u96 Z1225 96),(R u78 Z2359 78),Z3566,(R u96 Z1225 96)⟩⟩,⟨⟨(R u100 Z183 100),(R u96 Z1650 96),(R Z2615 u59 59),Z3832⟩,⟨(R u78 Z715 78),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),(R Z4020 u20 20)⟩,⟨(R u85 Z1061 85),(R Z2164 u122 122),(R u96 Z3294 96),Z4133⟩,⟨Z1316,Z2383,Z3620,Z1316⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1452 21),(R u79 Z2426 79),Z3715⟩,⟨(R u65 Z434 65),(R u100 Z1750 100),Z2753,Z3884⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1969 37),(R (R Z3102 u116 116) u122 122),Z4044⟩,⟨(R u85 Z1109 85),Z2255,Z3341,Z4153⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1537 96),(R Z2483 u80 80),Z3762⟩,⟨(R u78 Z491 78),(R u100 Z1799 100),Z2814,Z3916⟩,⟨Z923,Z2031,Z3178,Z4093⟩,⟨(R u85 Z1168 85),Z2329,Z3506,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u79 Z1587 79) 96),(R Z2566 u58 58),Z3792⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u100 Z1870 100) u116 116),(R Z2884 u64 64),Z4004⟩,⟨(R Z983 u91 91),(R u121 Z2102 121),(R (R Z3232 u59 59) u64 64),(R Z4121 u60 60)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2366,Z3574,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u78 Z288 78),(R u96 (R Z1657 u80 80) 96),Z2639,Z3840⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1908 37),(R u121 Z2942 121),(R Z4025 u20 20)⟩,⟨(R u85 Z1068 85),(R Z2169 u122 122),(R u96 Z3303 96),(R Z4137 u120 120)⟩,⟨(R Z1336 u122 122),Z2390,Z3641,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1482 85),Z2435,Z3721⟩,⟨(R u65 Z446 65),Z1755,Z2767,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R u57 Z3111 57),Z4048⟩,⟨Z1129,(R u100 Z2263 100),Z3433,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1541 96),(R Z2487 u80 80),Z3769⟩,⟨(R u78 Z503 78),Z1817,Z2829,Z3983⟩,⟨Z930,(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64),(R Z4098 u60 60)⟩,⟨Z1182,Z2340,Z3522,Z1182⟩⟩,⟨⟨Z141,(R u79 Z1599 79),(R (R Z2588 u116 116) u122 122),Z3818⟩,⟨(R u78 Z654 78),(R u101 Z1890 101),(R u57 Z2925 57),(R Z4010 u120 120)⟩,⟨Z1036,Z2122,Z3240,Z4125⟩,⟨(R u121 Z1280 121),(R u78 Z2370 78),Z3579,(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1677 1) 37),(R Z2644 u116 116),Z3868⟩,⟨(R u79 Z762 79),(R u101 Z1932 101),(R u121 Z3026 121),(R Z4029 u20 20)⟩,⟨Z1076,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3317,Z4141⟩,⟨(R Z1340 u122 122),(R Z2408 u15 15),Z3651,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1518,Z2450,Z3746⟩,⟨Z459,Z1782,Z2796,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1998 101),(R u121 Z3132 121),Z4083⟩,⟨(R u21 Z1140 21),(R u37 Z2281 37),Z3439,Z4161⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1545 78),(R u121 Z2516 121),Z3780⟩,⟨(R u79 Z551 79),(R u100 Z1857 100),Z2852,Z3996⟩,⟨Z936,(R u57 Z2067 57),(R Z3205 u122 122),Z4102⟩,⟨(R u96 Z1216 96),(R Z2351 u14 14),Z3547,(R u96 Z1216 96)⟩⟩,⟨⟨(R u100 Z174 100),(R u96 Z1641 96),Z2594,Z3828⟩,⟨(R u78 Z705 78),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4014⟩,⟨(R Z1040 u116 116),(R (R Z2141 u44 44) u58 58),Z3261,(R Z4129 u120 120)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u78 Z2374 78),Z3608,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨(R u79 Z770 79),(R u101 Z1938 101),(R u121 Z3037 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1081 21),Z2218,Z3322,(R Z4145 u60 60)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2413,Z3666,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1435,(R u79 Z2418 79),Z3710⟩,⟨(R Z403 u80 80),(R Z1734 u36 36),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨(R (R u79 Z775 79) u80 80),Z1958,(R (R Z3099 u116 116) u122 122),Z4041⟩,⟨(R u85 Z1106 85),(R u100 Z2251 100),Z3333,(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1530 96),Z2467,Z3759⟩,⟨(R u12 Z474 12),(R u100 Z1796 100),Z2811,Z3913⟩,⟨Z920,Z2019,(R u121 Z3150 121),Z4088⟩,⟨(R u85 Z1159 85),(R u101 Z2316 101),Z3500,(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1577 u15 15) u32 32),(R Z2562 u58 58),Z3787⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R u100 Z1867 100) u116 116),(R Z2880 u64 64),Z4001⟩,⟨Z969,(R u121 Z2093 121),Z3211,Z4118⟩,⟨Z1235,Z2361,Z3569,Z1235⟩⟩,⟨⟨(R u100 Z186 100),(R u96 (R Z1653 u80 80) 96),(R Z2616 u59 59),Z3833⟩,⟨(R u78 Z716 78),Z1905,(R u121 Z2939 121),(R Z4021 u20 20)⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),(R u96 Z3297 96),Z4134⟩,⟨Z1317,Z2385,Z3632,Z1317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1456 21),(R u79 Z2427 79),Z3716⟩,⟨(R u65 Z437 65),(R u100 Z1752 100),Z2764,Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),(R (R Z3104 u116 116) u122 122),Z4045⟩,⟨(R u85 Z1111 85),(R u100 Z2257 100),Z3351,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 (R u78 Z1538 78) 96),(R Z2484 u80 80),Z3763⟩,⟨(R u78 Z492 78),(R u100 Z1800 100),Z2815,Z3917⟩,⟨Z924,(R u100 Z2042 100),(R (R Z3179 u58 58) u64 64),(R Z4095 u120 120)⟩,⟨(R u85 Z1170 85),Z2330,Z3517,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1588 96),(R Z2567 u58 58),Z3795⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1873 37),(R Z2885 u64 64),Z4007⟩,⟨(R Z988 u91 91),(R u121 Z2106 121),(R (R Z3233 u59 59) u64 64),Z4122⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2367,Z3575,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 (R Z1658 u80 80) 96),(R Z2641 u116 116),Z3854⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1910 37),(R u121 Z2943 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1069 85),Z2170,(R u96 Z3306 96),(R Z4138 u60 60)⟩,⟨(R Z1337 u122 122),Z2394,Z3644,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1496,Z2437,Z3722⟩,⟨(R u65 Z447 65),Z1758,Z2768,Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1988 101),(R u57 Z3112 57),Z4049⟩,⟨(R u21 Z1130 21),(R u100 Z2266 100),Z3434,Z4158⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u78 Z1542 78) 96),Z2488,Z3775⟩,⟨(R u78 Z504 78),(R u100 Z1846 100),Z2849,Z3984⟩,⟨Z932,(R u100 Z2055 100),Z3199,Z4099⟩,⟨(R (R Z1203 u20 20) u32 32),Z2341,Z3524,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u12 Z146 12),(R u96 Z1634 96),(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨(R u79 Z656 79),(R u101 Z1891 101),(R u57 Z2926 57),(R Z4011 u60 60)⟩,⟨(R Z1037 u116 116),Z2135,Z3258,Z4126⟩,⟨(R Z1282 u91 91),(R u78 Z2371 78),Z3598,(R Z1282 u91 91)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R u1 Z1678 1) 37),(R Z2645 u116 116),Z3873⟩,⟨(R u79 Z763 79),(R u101 Z1933 101),(R u121 Z3027 121),(R (R Z4030 u20 20) u120 120)⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3318,Z4142⟩,⟨(R u27 Z1352 27),Z2409,Z3661,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1521 u14 14) u32 32),(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨(R u12 Z462 12),Z1783,Z2797,Z3909⟩,⟨Z883,(R u101 Z1999 101),(R u121 Z3137 121),Z4084⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3473,(R (R Z4162 u60 60) u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1546 78),Z2541,Z3782⟩,⟨(R u79 Z556 79),(R u100 Z1859 100),(R Z2853 u120 120),Z3997⟩,⟨(R u27 Z954 27),(R u57 Z2070 57),(R Z3206 u122 122),Z4114⟩,⟨(R u96 Z1219 96),(R Z2354 u14 14),Z3551,(R u96 Z1219 96)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1643 96),Z2598,Z3829⟩,⟨(R u78 Z706 78),(R u101 Z1896 101),(R u121 Z2935 121),Z4015⟩,⟨(R Z1041 u116 116),(R (R Z2143 u44 44) u58 58),Z3262,(R Z4130 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u78 Z2375 78),Z3609,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z353,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1939 101),(R u121 Z3039 121),Z4036⟩,⟨(R u21 Z1083 21),Z2219,Z3325,Z4146⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2414,Z3668,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1438 96),(R u79 Z2421 79),Z3712⟩,⟨(R Z404 u80 80),(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨(R u79 Z776 79),(R u37 Z1959 37),(R (R Z3100 u116 116) u122 122),Z4042⟩,⟨(R u85 Z1107 85),Z2252,Z3337,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),Z1533,Z2469,Z3760⟩,⟨(R u12 Z475 12),(R u100 Z1797 100),Z2812,(R Z3914 u120 120)⟩,⟨Z921,Z2025,Z3155,Z4089⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3501,Z4167⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u79 Z1582 79) 96),(R Z2563 u58 58),Z3789⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R (R u100 Z1868 100) u116 116),(R Z2881 u64 64),Z4002⟩,⟨Z972,(R u121 Z2096 121),Z3227,Z4119⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u78 Z2362 78),Z3570,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R Z1655 u80 80) 96),(R Z2618 u59 59),Z3835⟩,⟨(R u78 Z717 78),(R u37 Z1906 37),(R u121 Z2940 121),(R Z4023 u20 20)⟩,⟨(R u85 Z1065 85),(R Z2167 u122 122),(R u96 Z3300 96),Z4135⟩,⟨Z1322,Z2387,Z3635,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1475 85),(R u79 Z2428 79),Z3718⟩,⟨(R u65 Z440 65),(R u100 Z1753 100),Z2765,Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),Z3105,(R Z4046 u120 120)⟩,⟨(R u85 Z1112 85),(R u100 Z2260 100),Z3353,(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1539 96),(R Z2485 u80 80),Z3764⟩,⟨Z495,(R u100 Z1801 100),Z2823,(R Z3981 u20 20)⟩,⟨Z925,(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64),(R Z4096 u120 120)⟩,⟨(R u85 Z1171 85),Z2332,Z3519,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u79 Z1589 79) 96),Z2574,Z3799⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4008⟩,⟨Z1016,(R u121 Z2109 121),(R (R Z3234 u59 59) u64 64),Z4123⟩,⟨(R u121 Z1268 121),(R u78 Z2368 78),Z3577,(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z3861⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1911 37),(R u121 Z2944 121),(R Z4027 u20 20)⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),(R u96 Z3309 96),Z4139⟩,⟨(R Z1338 u122 122),Z2399,Z3645,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1500,Z2439,Z3724⟩,⟨(R u65 Z450 65),Z1763,Z2770,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R u57 Z3117 57),Z4081⟩,⟨(R u21 Z1131 21),Z2276,Z3436,Z4159⟩⟩,⟨⟨Z88,(R u78 Z1543 78),(R u57 Z2490 57),Z3776⟩,⟨Z505,(R u100 Z1848 100),Z2850,Z3992⟩,⟨Z933,(R Z2061 u120 120),Z3200,Z4100⟩,⟨(R u96 Z1213 96),Z2343,Z3525,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 Z1637 96),(R (R Z2591 u116 116) u122 122),Z3826⟩,⟨(R u79 Z657 79),(R u101 Z1892 101),(R u57 Z2927 57),(R Z4012 u60 60)⟩,⟨(R Z1038 u116 116),(R (R Z2138 u44 44) u58 58),Z3259,Z4127⟩,⟨Z1288,Z2372,Z3602,Z1288⟩⟩,⟨⟨(R u79 Z343 79),(R u101 (R u65 Z1692 65) 101),Z2648,Z3874⟩,⟨(R u79 Z767 79),(R u101 Z1934 101),(R u121 Z3028 121),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u21 Z1078 21),Z2201,Z3319,Z4143⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2411,Z3663,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1524 u14 14) u32 32),(R (R Z2458 u44 44) u64 64),Z3752⟩,⟨(R u12 Z463 12),Z1785,(R Z2802 u120 120),Z3910⟩,⟨Z901,(R u101 Z2000 101),(R u121 Z3138 121),Z4085⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3488,(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2551,Z3783⟩,⟨(R (R Z562 u76 76) u91 91),(R u100 Z1862 100),(R Z2855 u120 120),Z3998⟩,⟨(R u27 Z956 27),(R u57 Z2074 57),(R Z3207 u122 122),Z4115⟩,⟨Z1220,Z2356,Z3563,Z1220⟩⟩,⟨⟨Z179,(R u96 Z1645 96),Z2604,Z3830⟩,⟨(R u78 Z707 78),(R u101 Z1898 101),(R u121 Z2936 121),Z4016⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2156,Z3263,Z4131⟩,⟨(R (R Z1312 u28 28) u58 58),Z2376,Z3610,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z391,Z1712,(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1940 101),(R Z3050 u91 91),Z4037⟩,⟨(R u21 Z1085 21),Z2220,Z3327,Z4147⟩,⟨(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u79 Z2415 79),Z3670,(R (R u27 (R Z1367 u11 11) 27) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
