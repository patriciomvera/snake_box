import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 1679555) (lf 128108474212521)) (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 62125695672337) (lf 123709085573321) (lf 62129789829168)) (node (node (lf 30238650327047) (lf 17047249022) (lf 30238650327047) (lf 30238650327047)) (lf 4501284810151336230938) (lf 14967087323) (lf 8255152189)) (node (lf 1466531) (lf 11953832472922519257092) (lf 53332488618016) (lf 3309863))) (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 7315496973) (lf 1941739)) (node (node (lf 918828891648401540) (lf 15771959336) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686353) (lf 8855446076609906966728) (lf 9445818464107209818288)) (node (node (lf 10067542152) (lf 136353804124246) (lf 10067542152) (lf 10067542152)) (lf 11658617006051033448476) (lf 12839366271999406604316) (lf 140204310388927)) (node (lf 99517145063557) (lf 56630687899719) (lf 59930162520101) (lf 3260741))) (node (node (node (lf 13221666949) (lf 14362001438) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 6375989319) (lf 132507057823917)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 33538661834789) (lf 14161584277) (lf 2056371)) (node (node (lf 33537319477275) (lf 15772467302) (lf 33537319477275) (lf 33537319477275)) (lf 11732696719070832476190) (lf 69825498701903) (lf 17248952545)) (node (lf 56628540203047) (lf 127007486173319) (lf 61029808365607) (lf 3293523))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 8781650092566125265038) (lf 140203907735783)) (node (node (lf 1220755) (lf 14362894422) (lf 1220755) (lf 1220755)) (lf 34638307581975) (lf 423386199232135190) (lf 141303956300009)) (node (lf 52229017165847) (lf 140750240579760) (lf 140202833862863) (lf 3277077)) (node (lf 8486322024707295297670) (lf 114912455614601) (lf 9076870067985174806694) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 136349106503696) (lf 286739) (lf 286739)) (lf 1044931881915941000) (lf 1794255) (lf 136904835670185)) (node (node (lf 110512261111941) (lf 17046683683) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 123709085573265) (lf 141303419363565)) (node (node (lf 10256632915856606773254) (lf 126457259802696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16845873339) (lf 14967070931) (lf 8188035132)) (node (lf 55528357437477) (lf 112713432342661) (lf 1153045214564942032) (lf 3244331))) (node (node (node (lf 2483134469) (lf 15771861020) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 15906513101) (lf 1941613)) (node (node (lf 113261375774854) (lf 100067638165556) (lf 113261375774854) (lf 113261375774854)) (lf 3959857203) (lf 1728595) (lf 1007699)) (node (node (lf 1212552) (lf 15033262176) (lf 1212552) (lf 1212552)) (lf 12685058205) (lf 15101305037) (lf 9445881521099733975230)) (node (lf 125905692565637) (lf 47834057990151) (lf 55531914428452) (lf 3227975))) (node (node (node (lf 1543577607) (lf 876574) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 7449731087) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 32988906012692) (lf 14094467220) (lf 1126035161941164210)) (node (node (lf 51131384602653) (lf 16107044971) (lf 51131384602653) (lf 51131384602653)) (lf 17114325175) (lf 52232909938719) (lf 3195139)) (node (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 56631426072614) (lf 3211615))) (node (node (node (lf 22541129293831) (lf 13423108168) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 12147990677) (lf 15302418532) (lf 12147990677) (lf 12147990677)) (lf 34088551759894) (lf 1108007568553951430) (lf 17181909224)) (node (lf 18144022470673) (lf 565315) (lf 1144037465621479630) (lf 3178785)) (node (lf 26940786647049) (lf 128106595131529) (lf 128108608659625) (lf 85771570872336)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 9150634525732254580904)) (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686313) (lf 114912724066449) (lf 141303419347121)) (node (node (lf 12282159239) (lf 136352864600136) (lf 12282159239) (lf 12282159239)) (lf 1548349) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 29140078338053) (lf 15369609413) (lf 140752589668560) (lf 3178801))) (node (node (node (lf 9463472261) (lf 286750) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 15906611405) (lf 7584194637)) (node (node (lf 792713258540826760) (lf 117659824472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282405043) (lf 1761491) (lf 679987)) (node (node (lf 102814874558611) (lf 139653010145376) (lf 102814874558611) (lf 102814874558611)) (lf 34638576148511) (lf 1008927827197264028) (lf 141304358969569)) (node (lf 8412526037914533249156) (lf 118211393167559) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 4764917767) (lf 17046683678) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 16040730831) (lf 62129856897071)) (node (node (lf 14161207443) (lf 12214689846) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 52232641470535) (lf 16712130743)) (node (node (lf 121506572181645) (lf 17046683755) (lf 121506572181645) (lf 121506572181645)) (lf 1144019321196298414) (lf 69825364418591) (lf 3293443)) (node (lf 100616656707719) (lf 44535120437257) (lf 135805324288167) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 15033720928) (lf 40134925950981) (lf 40134925950981)) (lf 16040452239) (lf 44535388905489) (lf 9372026984762366017742)) (node (node (lf 1482901) (lf 1925187) (lf 1482901) (lf 1482901)) (lf 1107989974220161190) (lf 1108007568553853078) (lf 1007675)) (node (lf 1297054836638056464) (lf 1614019) (lf 53332690051105) (lf 3326241)) (node (lf 26391030841352) (lf 1044949476249747592) (lf 136904835915977) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 7315529805) (lf 893035)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 132503030833297) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 118209782145159) (lf 126458199326806) (lf 118209782145159) (lf 118209782145159)) (lf 33538661785629) (lf 6510321741) (lf 69827176546366)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 106993846205060452603936802) (lf 3277119))) (node (node (node (lf 10000375941) (lf 12214255646) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 1695823) (lf 7315693613)) (node (node (lf 936845489248239752) (lf 12080472116) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388627) (lf 14430134419) (lf 2023635)) (node (node (lf 119859250954395) (lf 131956697071716) (lf 119859250954395) (lf 119859250954395)) (lf 69823216672815) (lf 53332690034719) (lf 17249067233)) (node (lf 56628003282983) (lf 118210990497927) (lf 1062975421309026468) (lf 3178833))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 13893165199) (lf 69826438291503)) (node (node (lf 29139004465157) (lf 139650191573046) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 51682885648454) (lf 16577781975)) (node (node (lf 990895282651824268) (lf 139654620758136) (lf 990895282651824268) (lf 990895282651824268)) (lf 17248526513) (lf 123710025195735) (lf 3211529)) (node (lf 127005875298439) (lf 43985364615176) (lf 9076870068535266394278) (lf 3211631))) (node (node (node (lf 9731907719) (lf 15436374118) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 62127843385361) (lf 1974385)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 6241869907) (lf 17114816699)) (node (lf 417827) (lf 1613893) (lf 436900847076114464) (lf 3260709)) (node (lf 128104447402149) (lf 745551) (lf 132506789388489) (lf 109960827043856))))) (node (node (node (node (node (lf 155653) (lf 9664552976) (lf 155653) (lf 155653)) (lf 1044931881915957412) (lf 1794253) (lf 136905372803273)) (node (node (lf 92918464454789) (lf 16107044899) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 132505178595529) (lf 62129789599792)) (node (node (lf 47830836371463) (lf 117661166649416) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 14832853203) (lf 7315628093)) (node (lf 1859747) (lf 11953940561512599404548) (lf 123710025212113) (lf 3326247))) (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 3984911095072614285324) (lf 1958123)) (node (node (lf 918828892453707908) (lf 131952670539816) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 8265082710607389065360) (lf 9445818464106941382832)) (node (node (lf 1228948) (lf 139652339056726) (lf 1228948) (lf 1228948)) (lf 12685107381) (lf 15101305051) (lf 140203773386943)) (node (lf 125906229469349) (lf 47833655336967) (lf 59930162274341) (lf 3293509))) (node (node (node (lf 13221798021) (lf 15033171998) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 7449731143) (lf 132507057627309)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 33538661834773) (lf 14832672917) (lf 1859795)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 12819325111) (lf 53332689936415) (lf 1157564758855909600)) (node (lf 56628540137479) (lf 127008023044231) (lf 61029808136231) (lf 3178845))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1712209) (lf 132507192058063)) (node (node (lf 10537312403) (lf 15033172035) (lf 10537312403) (lf 10537312403)) (lf 34088551858214) (lf 118211661586583) (lf 140754200477928)) (node (lf 52231030448159) (lf 17181425840) (lf 140202699612375) (lf 3211543)) (node (lf 1384489) (lf 128106595147913) (lf 132506789404901) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 139647641436176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 1925327) (lf 9150666052579048063176)) (node (node (lf 11342585993) (lf 17046986878) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 132505178595473) (lf 132507192107217)) (node (node (lf 10256777031044682629126) (lf 13422649416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325083) (lf 16846151899) (lf 67077457805372)) (node (lf 29139809902597) (lf 15369576645) (lf 123709958095056) (lf 3260715))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 14832738501) (lf 7584194661)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 6107619411) (lf 1007667)) (node (node (lf 32437673631771) (lf 15772418144) (lf 32437673631771) (lf 32437673631771)) (lf 12684992669) (lf 15101304989) (lf 9445881521099197104318)) (node (lf 125906229436549) (lf 56630687883271) (lf 59380406452260) (lf 3293511))) (node (node (node (lf 2617319431) (lf 1925150) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 1957999)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 29140413874196) (lf 120960373522580) (lf 17114800375)) (node (node (lf 3394471143134332141580) (lf 16108052592) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 17114325167) (lf 69825364451359) (lf 3227907)) (node (lf 100617059377319) (lf 1646665) (lf 60480052314150) (lf 3318163))) (node (node (node (lf 40133315338247) (lf 14362001443) (lf 40133315338247) (lf 40133315338247)) (lf 16040452263) (lf 53331750412305) (lf 140203773452495)) (node (node (lf 1286293) (lf 15435874371) (lf 1286293) (lf 1286293)) (lf 105015642841239) (lf 999917328870719638) (lf 2056315)) (node (lf 53328528793629) (lf 581699) (lf 1144036915530088654) (lf 3211553)) (node (lf 26391030841380) (lf 1044949476249747652) (lf 136905372803303) (lf 9663922192)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1679437) (lf 9150666052579047833768)) (node (node (lf 9887797121270329483268) (lf 13087604776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 14429642887) (lf 139651399532616) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 1810525) (lf 69827243532351)) (node (lf 55528894341157) (lf 13758931077) (lf 140752589652176) (lf 3178813))) (node (node (node (lf 10000343173) (lf 1335326) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 14832738445) (lf 7584194605)) (node (node (lf 936828446616682632) (lf 123157382692916) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550840499) (lf 1794259) (lf 67076786634802)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 1826911) (lf 17249067257)) (node (lf 8412526040113556504708) (lf 127007486189767) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 14027448463) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 15772074038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366241173668) (lf 52232641470487) (lf 17114783975)) (node (node (lf 846763051944411276) (lf 17047576702) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819341489) (lf 69825364353055) (lf 3326211)) (node (lf 127005875314855) (lf 43985364631620) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 15301640227) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 10537312389) (lf 1597547) (lf 10537312389) (lf 10537312389)) (lf 1107989974220161174) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 1335331) (lf 1630403) (lf 53332689952801) (lf 3178789)) (node (lf 26391030824968) (lf 1044949476249731208) (lf 136904835915945) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 6241755205) (lf 909419)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 11879653521) (lf 123709085524113) (lf 9445818464107210014928)) (node (node (lf 963870385950048390) (lf 14362173526) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094074925) (lf 53332555702301) (lf 69827176415294)) (node (lf 99517413531813) (lf 47834058006599) (lf 15504023779) (lf 3350935))) (node (node (node (lf 11074117765) (lf 548894) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 5436465223) (lf 7315497005)) (node (node (lf 1204243) (lf 15772057652) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14698569875) (lf 2023603)) (node (node (lf 119859250946194) (lf 136354743648356) (lf 119859250946194) (lf 119859250946194)) (lf 69823216672799) (lf 53332690001999) (lf 141303956250849)) (node (lf 30239321546759) (lf 127007083520135) (lf 1062977070777794724) (lf 3293521))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 1243008891726479364) (lf 13422362691) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103366241058964) (lf 51682885648406) (lf 16577781943)) (node (lf 18144022454295) (lf 12752224432) (lf 140202833862875) (lf 3326221)) (node (lf 6715398561535624495238) (lf 114912455614661) (lf 8781695141208057757862) (lf 3244399))) (node (node (node (lf 11342520455) (lf 876579) (lf 11342520455) (lf 11342520455)) (lf 62125695688721) (lf 62128917192721) (lf 62129856946257)) (node (node (lf 30238650327059) (lf 16643981379) (lf 30238650327059) (lf 30238650327059)) (lf 1531963) (lf 6241869851) (lf 16846119099)) (node (lf 811043) (lf 55530505183301) (lf 53332622934048) (lf 3309861)) (node (lf 97318121808009) (lf 876635) (lf 132506789388457) (lf 117657408552976))))) (node (node (node (node (node (lf 286725) (lf 15771762704) (lf 286725) (lf 286725)) (lf 1044928033423917192) (lf 1925325) (lf 136905372803241)) (node (node (lf 11342520453) (lf 16107462768) (lf 11342520453) (lf 11342520453)) (lf 11215841098488869093392) (lf 114912858284177) (lf 62129655382064)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 12685107379) (lf 16846135515) (lf 8188166236)) (node (lf 1351717) (lf 13758963909) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 14027432133) (lf 1925347)) (node (node (lf 113809185431687) (lf 136350717116456) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 10067542152) (lf 125359358771296) (lf 10067542152) (lf 10067542152)) (lf 12685107357) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 125905424130181) (lf 56629748359175) (lf 59380406698052) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 15301640222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 5302181903) (lf 130307497500845)) (node (node (lf 3422740499) (lf 13087719478) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 14765670596) (lf 1859763)) (node (node (lf 51129505521685) (lf 136354877866086) (lf 51129505521685) (lf 51129505521685)) (lf 17114325179) (lf 69825498701855) (lf 3162371)) (node (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 60480052543558) (lf 3277149))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 12147925139) (lf 15033983072) (lf 12147925139) (lf 12147925139)) (lf 34088551858198) (lf 122609976533143) (lf 17181909238)) (node (lf 34636696870935) (lf 17181409456) (lf 140202699579599) (lf 3277079)) (node (lf 26940786663461) (lf 128107132035269) (lf 136904835916005) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10469228572) (lf 1106053) (lf 1106053)) (lf 385059) (lf 1794243) (lf 9150666052579048063144)) (node (node (lf 13490069641) (lf 98967321215016) (lf 13490069641) (lf 13490069641)) (lf 11879702673) (lf 123709085556937) (lf 132507192107185)) (node (node (lf 12282159251) (lf 15772221512) (lf 12282159251) (lf 12282159251)) (lf 16845889723) (lf 14967070875) (lf 7248511036)) (node (lf 55528894308389) (lf 13490495621) (lf 140752589668572) (lf 3309867))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 15906480325) (lf 62129722662989)) (node (node (lf 26940249612297) (lf 13087703092) (lf 26940249612297) (lf 26940249612297)) (lf 3959873587) (lf 5839151123) (lf 811091)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 851282596235411612) (lf 123709890863261) (lf 9445881518900173848766)) (node (lf 6641602578041397330052) (lf 98531217785703672605851654) (lf 125909316706469) (lf 3162443))) (node (node (node (lf 4764803079) (lf 16107044894) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 14027448519) (lf 69826572574823)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 270245118056103956) (lf 14765555860) (lf 16712130791)) (node (node (lf 3394471141484863324172) (lf 16643981419) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 140200551866551) (lf 69825364418639) (lf 3252619)) (node (lf 96218610196615) (lf 44535120453701) (lf 131407277777095) (lf 3228003))) (node (node (node (lf 40134925950983) (lf 14362632278) (lf 40134925950983) (lf 40134925950983)) (lf 12819226767) (lf 53331750395977) (lf 140203773452463)) (node (node (lf 12147925125) (lf 15436636262) (lf 12147925125) (lf 12147925125)) (lf 105015642742935) (lf 1108007568553951382) (lf 1040507)) (node (lf 53328528793617) (lf 680003) (lf 1843297) (lf 3244321)) (node (lf 216195324652584968) (lf 936859236700815496) (lf 132506789404873) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 5436448837) (lf 9150666052578913616040)) (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 11879686289) (lf 123709085556881) (lf 141303419314385)) (node (node (lf 14429905047) (lf 123159664394326) (lf 14429905047) (lf 14429905047)) (lf 4094124085) (lf 6510321755) (lf 69826438225983)) (node (lf 55528894275589) (lf 15369543813) (lf 1859683) (lf 3211583))) (node (node (node (lf 11074084997) (lf 11274616862) (lf 11074084997) (lf 11074084997)) (lf 7315234829) (lf 15906480269) (lf 62129722466349)) (node (node (lf 936845489248256140) (lf 125356405981236) (lf 936845489248256140) (lf 936845489248256140)) (lf 12148170899) (lf 1728659) (lf 2056439)) (node (node (lf 102265051635858) (lf 15301697636) (lf 102265051635858) (lf 102265051635858)) (lf 69823216705567) (lf 53332690034775) (lf 141304358904033)) (node (lf 1368103) (lf 113812943986823) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 14966972615) (lf 69826572574767)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 103366241173652) (lf 47834326425623) (lf 17114783959)) (node (node (lf 990878240020267148) (lf 136355548954736) (lf 990878240020267148) (lf 990878240020267148)) (lf 17248542909) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 127004935774343) (lf 40136872591368) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 15302156388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 12147990677) (lf 1925315) (lf 12147990677) (lf 12147990677)) (lf 1107986125593821334) (lf 1794139) (lf 8523833403)) (node (lf 303139) (lf 1728707) (lf 53332555735073) (lf 3195173)) (node (lf 97318121824421) (lf 647245) (lf 128108608430249) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 7315497029) (lf 876643)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 16174686377) (lf 132505178546321) (lf 9445818464107210014896)) (node (node (lf 10134659209) (lf 15772336214) (lf 10134659209) (lf 10134659209)) (lf 4094074909) (lf 6510321693) (lf 69826371108926)) (node (lf 95119098552453) (lf 56630151028807) (lf 8634112179769926238370) (lf 3178821))) (node (node (node (lf 13221601413) (lf 1597470) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 14832787653) (lf 2056419)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 69823216607263) (lf 69825498701911) (lf 17249018097)) (node (lf 56628540153895) (lf 127008023109831) (lf 1892455) (lf 3227987))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 7449600047) (lf 14966972559) (lf 110621361578709332567638062)) (node (node (lf 10537312403) (lf 13423370312) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 47834259308566) (lf 16577650871)) (node (lf 34636831121435) (lf 140750240579760) (lf 123710025162959) (lf 3178773)) (node (lf 8486322024707362447522) (lf 110514274869385) (lf 9076843046387410583718) (lf 3285391))) (node (node (node (lf 13490004103) (lf 1925155) (lf 13490004103) (lf 13490004103)) (lf 26941055115281) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 47830836371475) (lf 16644595832) (lf 47830836371475) (lf 47830836371475)) (lf 4228358203) (lf 6376087635) (lf 1144052309766652090)) (node (lf 1351843) (lf 42336097181701) (lf 436900847076114464) (lf 3211559)) (node (lf 128104984289445) (lf 12175328519692063703106) (lf 136904835899593) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 1695939) (lf 132506789159081)) (node (node (lf 13490004101) (lf 16644333688) (lf 13490004101) (lf 13490004101)) (lf 11216124826914795126800) (lf 132506252353743) (lf 132507192107241)) (node (node (lf 47832446984199) (lf 125357748158536) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 14832853147) (lf 8188166204)) (node (lf 29140078370853) (lf 125907840344261) (lf 141302345474257) (lf 3195179))) (node (node (node (lf 4630585349) (lf 10469859356) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14832771277) (lf 2056427)) (node (node (lf 113811198713999) (lf 139649252048936) (lf 113811198713999) (lf 113811198713999)) (lf 3691421747) (lf 8855446076609906966672) (lf 1007715)) (node (node (lf 1228936) (lf 126458870415456) (lf 1228936) (lf 1228936)) (lf 12685058221) (lf 14832853149) (lf 9445881521099734106302)) (node (lf 125906229502117) (lf 56630687948871) (lf 59380406698020) (lf 3211591))) (node (node (node (lf 1105927) (lf 15435874334) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 7449862223) (lf 1080994218401956012)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 14765670548) (lf 1728691)) (node (node (lf 33537319477261) (lf 139653412798566) (lf 33537319477261) (lf 33537319477261)) (lf 12819292335) (lf 69825364451415) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 60480052543526) (lf 3342685))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 10537312389) (lf 15301640259) (lf 10537312389) (lf 10537312389)) (lf 30239925518358) (lf 135804116066455) (lf 16712122600)) (node (lf 52231030431767) (lf 1597507) (lf 1008928926708973774) (lf 3326235)) (node (lf 22542605918217) (lf 114912455598217) (lf 128108608659657) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 876591) (lf 1925339) (lf 8855486620552901755048)) (node (node (lf 13490266249) (lf 100066832859176) (lf 13490266249) (lf 13490266249)) (lf 16174686383) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 14429642899) (lf 131954818023496) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 14698569883) (lf 2089087)) (node (lf 55528088969221) (lf 125907571875973) (lf 1153045214564942032) (lf 3326251))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 13758931085) (lf 62129722662957)) (node (node (lf 97316510998665) (lf 109963242962996) (lf 97316510998665) (lf 97316510998665)) (lf 3691405331) (lf 12470404365078690807826) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 136354475212896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 14832738461) (lf 9408965512754617893054)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 130307766132901) (lf 3195211))) (node (node (node (lf 2617434119) (lf 16643981342) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 14966989007) (lf 62129856897103)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 32988905898004) (lf 1761367) (lf 16712130775)) (node (node (lf 3394471143134332092428) (lf 16644923512) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 140200551833775) (lf 52232641437727) (lf 3260675)) (node (lf 127005338443943) (lf 44535120453641) (lf 131407277777063) (lf 3309923))) (node (node (node (lf 40133315338245) (lf 15033172003) (lf 40133315338245) (lf 40133315338245)) (lf 16040583343) (lf 62127843418185) (lf 140203773255855)) (node (node (lf 1220741) (lf 876611) (lf 1220741) (lf 1220741)) (lf 855784546461073558) (lf 1108003719927611542) (lf 1007707)) (node (lf 53328528777233) (lf 811075) (lf 53332690051153) (lf 3293473)) (node (lf 22542538801160) (lf 1044945627757707400) (lf 132506789404841) (lf 92368640737296)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 6241787981) (lf 1925227)) (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 16174686381) (lf 132505178579089) (lf 141303419314353)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 4094124061) (lf 6241869853) (lf 69827176546398)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 6913040483) (lf 3244351))) (node (node (node (lf 13221568645) (lf 12080021534) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 8707854109071898083468) (lf 7315693645)) (node (node (lf 936845489248256136) (lf 126455917625396) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550856883) (lf 14698602707) (lf 2023651)) (node (node (lf 119857237680274) (lf 15772450916) (lf 119857237680274) (lf 119857237680274)) (lf 34638307647519) (lf 69825498701915) (lf 17249067249)) (node (lf 30239724216359) (lf 127008023060679) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 10134560903) (lf 12080021539) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 16040714439) (lf 69826438291535)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (lf 99517749035156) (lf 52232641372183) (lf 17114783927)) (node (node (lf 990895282651873428) (lf 139654083887216) (lf 990895282651873428) (lf 990895282651873428)) (lf 17248542897) (lf 105785658228184424664121374) (lf 3178761)) (node (lf 127005875364007) (lf 43985364631560) (lf 9076870068535266394310) (lf 3342701))) (node (node (node (lf 9740205138888510980100) (lf 15435874339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941189333009) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 12147925125) (lf 16107044931) (lf 12147925125) (lf 12147925125)) (lf 1107989974220062870) (lf 6376104027) (lf 17114816731)) (node (lf 319523) (lf 1859779) (lf 53332622934096) (lf 3227941)) (node (lf 92919941079177) (lf 647235) (lf 136905372803301) (lf 13087408144)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 7315628109) (lf 1007723)) (node (node (lf 95118293049477) (lf 11275165736) (lf 95118293049477) (lf 95118293049477)) (lf 132503030800529) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 10067542152) (lf 131955757547606) (lf 10067542152) (lf 10067542152)) (lf 4094009373) (lf 6241755165) (lf 140204578824383)) (node (lf 125905692598437) (lf 43435608825863) (lf 1876069) (lf 3227973))) (node (node (node (lf 11074183301) (lf 13422362654) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 7449747535) (lf 132507057823949)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14832787605) (lf 2056403)) (node (node (lf 18143888236565) (lf 15435915366) (lf 18143888236565) (lf 18143888236565)) (lf 11732412989545260630046) (lf 53332690001951) (lf 17249018081)) (node (lf 56627600613383) (lf 118211393151111) (lf 61029808365639) (lf 3277139))) (node (node (node (lf 13355835527) (lf 548899) (lf 13355835527) (lf 13355835527)) (lf 4058562945784431820814) (lf 16040714383) (lf 110621361574202983892762670)) (node (node (lf 12147925139) (lf 14362001475) (lf 12147925139) (lf 12147925139)) (lf 34638307680279) (lf 51682885550102) (lf 2039929)) (node (lf 34636831121431) (lf 17181425852) (lf 140202833862871) (lf 3227925)) (node (lf 8486285992611741450374) (lf 128107132035271) (lf 9076870068535266164902) (lf 3309935))) (node (node (node (lf 110512261111943) (lf 1335403) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 101553901350691461298487312) (lf 62129789829200)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 4094124083) (lf 4501428942933745877018) (lf 8255283261)) (node (lf 1368227) (lf 55530236715013) (lf 53332622835744) (lf 3227943)) (node (lf 128104447385737) (lf 1695949) (lf 136904835899561) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13624adc3a109b1 0xbda4aec3a70a76 0xbca177c2ef0d76 0x1bb438d42f78562) (w 0x54a4b0c33b12bf 0x8924b1c23f0482 0x1c6a1a2c3450696 0x1ce42c949658d52)) (q (w 0x25a621780a092cf 0x13a24b5c32905a9 0xb9a4b6c6d50aca 0x137a4b7c5c90d5e) (w 0x15144b049718742 0xce40db82e292e7 0x1dcc3c481970422 0x1d143a587470e9a))) (q (q (w 0x1b142ec49758016 0x193438c49778d76 0x1ae435f872492f3 0x564183813a92f7) (w 0x1aac172415582aa 0x25f635884da860f 0x4144bfc2a705c9 0x260e36a84ec9303)) (q (w 0x13c24c2c6ed0e11 0xec4275c4eb0d72 0xe3426444f18aba 0x17124c4c0f7130f) (w 0x3c4263498b8b2e 0x263e3f387ae931b 0x1ba24c8c7390b19 0x18042d949938c12)))) (q (q (q (w 0x265e1db84ee932b 0x13644ccc6a90e2d 0x26761c284c49337 0x2052084c7630211) (w 0x1aec16a499f81e2 0x268e14882249343 0x95e12d825705c5 0xd9212dc3850999)) (q (w 0x12642c949a5853a 0x26a615382ca934f 0x26ae36586cf1245 0x22ba4d6c0f11119) (w 0x14cc2be49af81e2 0x26ce07888a89363 0x18244dac6d10dcd 0x26e607888c0936f))) (q (q (w 0x1ed24ddc0f11179 0x8441fe878d0f96 0x26fe36786e4937b 0x7a4e0c6d10dc9) (w 0x11244cd49c381ca 0x18243734445888a 0x266e14e835c8893 0x1e3a4e2c3b9003d)) (q (w 0x4823c7c2110eaa 0x12c426349c781d6 0x272e36b82f29393 0xbca4e6c1d105dd) (w 0x1abc2d449cf8572 0x267e075899e93a3 0x274e1f7842507e1 0x7a4eac2370449))))) (q (q (q (q (w 0x15fa47ec88711fa 0x72c17749d78a7a 0x276e1a6822493b3 0x8124e2c3731389) (w 0x1c6a4eec17d02fe 0x1b1c17a49df8de6 0x1e3410849e18d72 0x278e36586e48f1b)) (q (w 0x1c724f2c5130b25 0x9a41a849e78c9a 0x75410349e98606 0x115c33b49eb8bea) (w 0x1404215841093db 0x27be2c8859308aa 0x27c625d81330a21 0x136a4f9c29d06c5))) (q (q (w 0x20f400f49f592ca 0x44c087883d9066 0xbd24fcc84113ef 0x5fc0c0885d0dba) (w 0x27f6121869c93f7 0x27fe088810d003d 0x2806303829d040d 0x27fe48089ff11b1)) (q (w 0x1474501c31d0e11 0x281e15382c8940b 0x6341674a09863a 0x270e07b89c29417) (w 0x1b22506c51d0e11 0x14bc12d4a0f8a0a 0x284e04681209423 0x1c2250ac08d024d)))) (q (q (q (w 0xe542644a178a26 0x286e25884ec9433 0x49250ec18d058d 0x39c0944a1f81aa) (w 0x288e1c585b69443 0xb1a37dc6fb0d91 0x1aac3844a25863a 0x28a629e84d8944f)) (q (w 0x1f62515c4750afd 0x196c516c3fd131e 0x28c61bc83d2945f 0x1d2a519c2a705c5) (w 0x28d600587890fc6 0x16cc2db82430c8d 0x28e60c681ea946f 0xf4a51dc5130995))) (q (q (w 0xe5451b4a3d8732 0x29063158684947f 0xb1a521c47507a5 0x1f8c3d84a45854e) (w 0x292635385a6948f 0xb5a525c3110e0d 0x6342d44a4d8562 0x1d4e3aa8752949f)) (q (w 0x8923aac2b70d91 0x6141654a51856e 0x29561a1835e94a7 0x295e466862b11a9) (w 0x1a7422686430821 0x1a6a52cc3730d46 0x1a6c32486a3047a 0x297637c822494b7)))))) (q (q (q (q (q (w 0xb9a52fc47507ad 0x11ec2bf4a61854e 0x1d343a5800a94c7 0x9a4130835c8e97) (w 0x1a8c21486488e9b 0x18ac4874a658d3a 0x1e3c3f04a67920e 0x29ae20e870494d3)) (q (w 0x5fc0eb8a5105e5 0x29be15882d294db 0x29b415b830d0d91 0x29c60eb817f044a) (w 0x842539c1cf0449 0x11dc2c04a35946a 0x1e263c4821094eb 0x169253bc6af05c5))) (q (q (w 0x1ec41fe4a798d4e 0x29ee19182248f63 0xb5253ec62b0e19 0x8fc16a4a7f807e) (w 0x11d423d87f89503 0x2a1604a81589507 0x2a543c6ab0e35 0xd6a3a2c7470e8a)) (q (w 0x2a2613a87478622 0x2972545c3490e4d 0x144c2634a5d8c4e 0x25cc41a4a8d81aa) (w 0x137435882e6951f 0x2a4e1ca85b69523 0x261254ac33b1099 0x1ac426e4a978a3a)))) (q (q (q (w 0x2a6e51382c89533 0xb2254ec0f905cd 0x14f42bb4a9f863a 0x2a8e3768a049543) (w 0x1332552c2990169 0x15144af4aa7872a 0x2aae06a84ca9553 0x2ab644b853d114d)) (q (w 0x2abe25a82b90d91 0xb22558c53f106d 0x1b343734ab38d56 0x2ca55bc5d3156b) (w 0x22c4534ab98102 0x15ea55dc1291016 0x18ac3824abd82d6 0x18cc18d8706957f))) (q (q (w 0xff44c787c89583 0x2ae604a8ab8931f 0x137a561c08f0251 0x2b1e29f8ac5820a) (w 0x20da564c6a909b1 0xc9c53d4acb92e6 0x2b3628e857694f7 0x1b8a567c6550e2d)) (q (w 0x10b42da46e38d9a 0xde4266442d8b6e 0x2b4e226858a95a3 0x169a56ac4b10991) (w 0x1a7256bc2cb0d5e 0x137a56cc6a30852 0x171256dc3a10aa2 0x2b7e26e8add8d5a))))) (q (q (q (q (w 0xd8c1af828d14f5 0xd9414a834495c3 0x193438b4ae386be 0x4ac09689bc95cb) (w 0x2ba639f86e495cf 0x892575c09b02b1 0x8e41514aed8cda 0x2bbe1b1835f04ce)) (q (w 0x13a2578c73f137d 0x29fc5374af38aba 0x15642744a7f8562 0x12e42774af5896e) (w 0x13ba57bc6dd022e 0x8dc16d4af98962 0x157c3944afb86ca 0x270257ec6dd0692))) (q (q (w 0xcac1124aff8e7e 0xde42dc4b01864a 0x2c162cb85c69607 0x2c1e031806505e9) (w 0x19d2584c18505b5 0x19644de4b0b88ae 0x1ab42e44b0d8cae 0x270e1b989c2961f)) (q (w 0x1b9a588c59b0bb1 0x9a40ef4b138be2 0x1b1c4f082f3162b 0x2c660de85ca962f) (w 0x1640934b1b8c9a 0xbcc5838b14963b 0x2c5608a84ef05ea 0x171a58fc64d1609)))) (q (q (q (w 0xd416b4b218c9a 0x2582591c0ed0252 0xa3c1b14b258aa2 0xd941a38b00964f) (w 0x2c0452a4b2986c6 0x2ca414b828f044a 0x2cae35385c494ab 0x164a596c0f105ad)) (q (w 0x4b427f4b2f891a 0x2cc631c870a825b 0x1642096c4ab0259 0x1bb438b4b338a66) (w 0x2cde2438590966b 0x27ea598c31f1661 0x2c5658a8b39822a 0x2cee243855d0b21))) (q (q (w 0x2cf62ac85250b19 0x77a59fc46313c9 0xbcc0bf82610222 0x21c5104b4185e2) (w 0x2d1631587069687 0x192c5a3c3990bc1 0x2d2e197895e9693 0xd2439385cf05e1)) (q (w 0x13bc2e982f4969b 0x49c0198122969f 0x2d4e01b84c896a3 0x2d5e0778b558252) (w 0x13325acc5130999 0x17943734b5b806e 0x17ac3744b5d8d9a 0xb525b0c73b16bf))))))) (q (q (q (q (q (q (w 0x11e41ec4b6381e2 0xd8a5b3c07316cb 0xa5c1124b6984c2 0xd7c1b28343068e) (w 0x2db60eb82f096d7 0x8925b7cb0f09b9 0xd241784b718686 0x1ce457e4b738dae)) (q (w 0x2c760308b1c95fb 0x9a4176806103b5 0x2dd62a8895e85db 0x2dde48f83a1121d) (w 0x1772131c26313a9 0x3c426449d580b6 0x2dee3268b3496f3 0xf625bec35106b5))) (q (q (w 0x12c45bc4b7f86f2 0xd8c13387269703 0x1d4c0054b83868a 0x2e1636985d88ea7) (w 0x15642754b878b36 0x2e2e37687049713 0x166c2f186d90bb9 0x2e3e03983d8971b)) (q (w 0x2e46188832f06bd 0xbc25c9c28f14f5 0xbd25cac34716d2 0xd1c53d4b9783b2) (w 0x13725ccc36506c6 0x4144264b9b8742 0xe842e54b9d91aa 0x276e1a789da973f)))) (q (q (q (w 0x1c9a5d0c1ab05ad 0x9ac1784ba38c96 0xbdc13482f4974b 0x1b6c5b64ba78562) (w 0x2ea61dd83f096db 0x260a540ca8105ad 0x3408d4bab8abe 0xcbc1774bad801e)) (q (w 0x19343404baf836a 0x2c261888b089763 0xbba5d9c64b0e5d 0x11e43424bb584c2) (w 0x2ee62cb85c8976f 0x1b5c17b4bbb8742 0x29743934bbd8692 0x13241c581ae977f))) (q (q (w 0x17b41f84bc185ae 0x1841784bc38932 0x2f1e32685ca978b 0x2cb259cc2dd1671) (w 0x20da5e4c17d0302 0x8741964bcb8aa2 0x1b043934bcd8426 0x2f462cd85d6979f)) (q (w 0x2ed61a38bb506c5 0x2d5a5e9c64b0bc1 0x1bb438c4bd58d72 0x2f0e1dd8bc297af) (w 0x1cb4394866914b9 0xff4523879e97b3 0x2e645c98b6a948f 0xc9c14b83649727))))) (q (q (q (q (w 0x1cac35a872c9733 0xac415a811a8e57 0xec12081ae8e5b 0x25a601e896897b7) (w 0x2f6a176c17f05d9 0x5fc0ee4bdb82fa 0xaf60c082bc83bb 0x19da37ec6270df9)) (q (w 0x188c33846778c46 0xf261b983c88ce3 0xf1a339c6230ce5 0xddc2ce43c786e6) (w 0xf161b983c48b3b 0x76a1cbc371072d 0x5fc0f041db82fe 0x77e0bf81de83c3))) (q (q (w 0x191a33ac6230ce9 0x188432446478c42 0x6be0be81ae8c93 0x6c20d6c17d0359) (w 0x5f40d941b182fa 0x27b631189ec8367 0x1b9a5eec6d105ed 0x5f41314bdf8d9e)) (q (w 0x2c2e3118b0a84c7 0x18f24b5c0e912d5 0x5dc0e2463d8c32 0x7260bb81c8838b) (w 0x12ba0e3c177038d 0xda41c144af86da 0xebe1b583ae8707 0x19721d6c36b0759)))) (q (q (q (w 0xda41c0465d8c36 0x197e30d865e8703 0x166232dc61b0cb5 0x5d40cb45998c3a) (w 0x6660ba8198832f 0x27fa4f5c07f13d5 0xdc44f749ff9116 0x29b636d8a6c93df)) (q (w 0x2c5a52cc21914b1 0x15342224b178d72 0x2f8628e8abc888b 0x2d32096c5490259) (w 0x186c5864b4d8dae 0x29c636d8a70961b 0x25d258ac2dd1629 0x1d44005497582ea))) (q (q (w 0x1d263a4800a8ea3 0x842005c74f0015 0x1e1c108474f8f0a 0x8463c582108f0b) (w 0xff23c3c7ad07f9 0x1ecc1fe478b8f5e 0x1ebe3da83fc8f5b 0x12ba1fec7b707f9)) (q (w 0x1ef425747b38f82 0x12be3df84ae8f6b 0x16623dbc7cd0b31 0x1f3c2cc47bd8fa2) (w 0x1d3e3f2874e8b33 0x1dd23c3c7e50f0d 0x1f9c3a447758fce 0x1e163f387848e93)))))) (q (q (q (q (q (w 0x1d7a3c5c7e70f15 0x1f8c3bb475f8fc6 0x1dfe3f1877e8eef 0x1ea23cfc7e30f3d) (w 0x1f8c3da47a98fc6 0x1ede3f187b68f6b 0x1e823bcc7dd0ef1 0x1f7400547a18fba)) (q (w 0x8463ee82108017 0x1dba3d6c7dd0f59 0x1f2c3d1476f8f96 0x1eae3e587aa8f47) (w 0x1d423ddc7cb0f75 0x1f2c3d747518f96 0x1ece3e587b28f5f 0x1e0a3b3c79b0ecd))) (q (q (w 0x1e6c3ad47838f36 0x1dc63cd87708eb7 0x7a3cdc8f5003d 0xdd400f4407880e) (w 0xdc61b8801e86eb 0x7a3dfc861003d 0xd9c00f47c191e6 0xdce1b9801e86cf)) (q (w 0x7a1bbc377003d 0x103400f44018802 0x1f2e449801e881b 0x7a3e6c8e9003d) (w 0x240400f47cf91ba 0x1f7647c801e8fa3 0x7a3f1c8e1003d 0x23b400f47e5918a)))) (q (q (q (w 0x2186472801e8fcf 0x7a449c8ad003d 0x206c00f47f78fee 0x7600e8410803f) (w 0x104240dc8650821 0x6420840138026 0x1046440881a8033 0x16723cdc8810f35)) (q (w 0x5cc3df459d8306 0x1f0643f87c08f7f 0xdda1b3c86306cd 0x5ec3de43778306) (w 0x16660bd85988f7b 0x1f2a3dbc17b0f6d 0x21d43e647cb90aa 0x1f3e43487ce8f9b))) (q (q (w 0x1f723e8c88b0fa1 0x21b43f147dd910a 0x1f9642e87e48fc7 0x21823f3c8790fcd) (w 0x2164449481b90e2 0x1fb63f687f690c3 0xbba00fc811003d 0x1b7458a47f794da)) (q (w 0x224e0c68ad690cb 0x1c34456c6290b71 0x133426485130d86 0x23760c685aa918b) (w 0x23860c689d1058d 0x28d2472c07d1785 0x62c474c2ab0552 0x6ba476c2cf0592))))) (q (q (q (q (w 0x23ce16b8a81006a 0x4c00c801d11f9 0xe3c1f948f5929e 0x444086837091f3) (w 0x44408688fc9203 0x2b5e36d85dc94db 0x158400c4b1583a6 0x8dc0d94bc38ab6)) (q (w 0x17d44f58be3840a 0xcec4c049eb83aa 0x68c15a82d697cb 0x2fa64ed89ca97cf) (w 0x1f2a5f5c3790991 0xfc25f6c0e101de 0x22da5f7c4990c0e 0x1a725f8c8af0742))) (q (q (w 0x1d2a5f9c5ef0cc2 0x136c26f84ad0746 0x153c2a487ae97eb 0x22f432688b697ef) (w 0x24041b983ee97f3 0xdc25fdc10d0222 0x13344c68bfd896a 0xbc41a6826297ff)) (q (w 0x17bc4bb8207040a 0x30060e986d70cc2 0x300e088810d0f95 0x3016088810d10c1) (w 0x2dc2603c34b06c5 0xd941af828d052a 0x30261bc84ca96e3 0x302e5a286ab1439)))) (q (q (q (w 0x562606c0f909dd 0x1c125edc2db17b6 0xf62607c5a70d4e 0x6142d44c1188ea) (w 0x6e40df8a349827 0xa541468224982b 0x3066197835a982f 0xff24efc53713bd)) (q (w 0x2c1260dc46908e6 0x14e42bd4c1d837a 0x5dc0ba81ea983f 0x308e1db85e09843) (w 0x2142612c2af05c9 0x23d2613c8390692 0x1ac41724c298ac6 0x30b621780a29857))) (q (q (w 0x1c72617c1bd0b91 0xfb2618c33b0a8a 0xec44b64c33876a 0x30de07b84c6986b) (w 0x30e62cb864d0b89 0x1f4261dc1bb05cd 0x30f64a980130032 0x1c6a61fc6290cfd)) (q (w 0x186c33f4c41866a 0x169c4394c438c32 0x28ea622c17502f6 0x18ac2d24c4781aa) (w 0xda41b788e71893 0x186430f87069897 0x313e3768b44989b 0x1d0a190c7930641)))))))) (q (q (q (q (q (q (q (w 0x1e4e1b2835b0692 0xbf41a082110f31 0x314e1a4872e98a3 0x1c1262ac32f06c1) (w 0xab43594c578c3e 0x316e378870898b3 0x1b543974c5d862e 0x19440dc85c698bf)) (q (w 0x944129871898c3 0x31960c281ee98c7 0xa1e143874f0f21 0x1ee2633c02d0b55) (w 0xedc2744c698f0e 0x1d4c3d24c6b8db2 0x31b61b4802d0702 0x169a637c2b105a9))) (q (q (w 0x1abc2e44c718c3a 0x94412782e898e7 0x31de12882e298eb 0x7ba62bc61918ad) (w 0x1c3263cc17702ea 0x29e43824c7b8456 0x1aca63ec637082a 0x1442e445a18b42)) (q (w 0x94c1278b0498ff 0x320e2cb85a69903 0x321622084470b89 0xe0263fc04f18fd) (w 0x19843514c87882a 0x322e2cb85a49913 0x16aa633c18f18cd 0x1c5a646c41b083e)))) (q (q (q (w 0x1c5a647c61f0c36 0x19843954c918d4e 0x32561db85d69927 0x132a64bc6610bda) (w 0x10fc38b4c998962 0x31c264dc5410afe 0x8ac3834c718c32 0x29e43834c9d8c72)) (q (w 0x328623283d6993f 0xf62651c04306e1 0x292464e4ca588ee 0xac0f74c9d8c72) (w 0x7400c87cc994f 0x8b463d4ca98026 0x32ae258899698f7 0x7c2656c6dd05ed))) (q (q (w 0x14cc4af4caf836a 0x32ce197871a9963 0x13aa651c17d1945 0x32d607c83990a66) (w 0x32de46a82a10fe5 0x32e640582a112ad 0x14c265dc6f50e31 0x20ba65ec4c90856)) (q (w 0x741b94cbf8e6e 0x1ebc3ea863c9983 0x33163f0865a9987 0x1762663c6ef0e11) (w 0x1762664c5ed0cc2 0x1f8a665c66503ae 0x247400e80130032 0x333e232857e999b))))) (q (q (q (q (w 0xad40728a811781 0x4642774bc19312 0xfb2668c6dd0772 0x23d42478cd3870a) (w 0x13a4277856300ae 0xee425886d5186a 0x335e1bc83d499ab 0x2f6639b834517b1)) (q (w 0xa5c1478345177d 0xdfc1ea4cd98e6e 0x33762cb85a899b7 0x337e19480f518dd) (w 0x2b62670c2ad05c9 0x198466c85ed0cc2 0x12c46354ce38e6e 0x1324215839698d7))) (q (q (w 0x3c0728ce5898e 0x33a608c81de99cf 0x15ea675c5450af5 0x14742bd4ced8a26) (w 0x10ac009839699df 0x1eba678c4c70992 0x1ec2679c5410a6e 0xf6267ac5410a6e)) (q (w 0x7461e4cf788da 0xe646064c3d92a6 0x293607b8a4c981b 0x1cba67cc65f0d01) (w 0x11342504cfb88ae 0xa5c147822499fb 0x189c392895299ff 0x1b0416b4d018c46)))) (q (q (q (w 0x34162898b8a9a07 0x7a16fc2df0d65 0x330207ac0f501ee 0x1f72660c3b10772) (w 0x341e4a5801d0032 0xfca684c4b11311 0x1bbc38243898712 0x34361db84ea9a17)) (q (w 0x76a07ac0e501e9 0x343e2ee85d704d6 0x34461f889d3094d 0xfaa2cec6250b39) (w 0x1322689c3f1006e 0x11ec3424d1581ca 0x2c5a68cc62b1a2f 0x138e16e84e313f6))) (q (q (w 0x19ca4fdc1bd03d5 0x12441f64b1784de 0x347632688469a37 0x1a0268fc5050df9) (w 0x34862d38b0503ca 0x562691c4b906e9 0x19a4393409d813a 0x349e0de865e9a4b)) (q (w 0x34862cb864d1a41 0xb9a694c4510ce9 0x1972695c17702f2 0x1692534c1c114d2) (w 0x13a2696c37b0c6e 0xe741e94d2f8732 0x3216642857e9a63 0x1712699c1c305cd)))))) (q (q (q (q (q (w 0x321469ac43f0876 0xda41b785a4990b 0x34e63ec865c9a6f 0xdac1b483d311b5) (w 0x34f62a1857e9a77 0x13a269fc1cb05e1 0x17b42eb4d418ac6 0x1b5464b4d438cc2)) (q (w 0x35163548708992f 0x175c55bcab70bb1 0x115427283c49a8f 0x33409d4d4980c6) (w 0x353629f857a9a97 0x6ba6a7c53f1069 0x1cf43744d518716 0x28a6aac6031aa7))) (q (q (w 0x355e05a80b70062 0x4a26acc0f905dd 0x12042c84d5b81de 0x357e326867e9abb) (w 0x48a398c73113c5 0x300c3e58d6181c2 0x117402e80a89ac7 0x10cc0a880a29acb)) (q (w 0x2cc05b823b0072 0x54622a83c88073 0x1a02219c4c307d9 0x1f43e54d678c56) (w 0x21c07681289ad3 0xd141938afa9ad7 0x14cc26c4afb8e72 0x2e5e36d8b969adb)))) (q (q (q (w 0x2de26b7c5131309 0x2c8c01b8d718d8e 0x35d608a81229ae7 0x35de369866119b1) (w 0x27526bcc05b078d 0xde45bc49d580b2 0x35f601b87ca9af7 0x1c724f1c73313c5)) (q (w 0x1640924bd397a6 0x4542764d7f85ea 0x360e2a28be09b03 0x13ba6c2c0810251) (w 0x2c026c3c11513c2 0xdd25c1c32b1706 0x11541e34d8980fa 0x363627784ed1b17))) (q (q (w 0xd7a6c7c0810f95 0x6ba6c8cb99068a 0x4a26c9c0430b62 0x4a26cac12300ae) (w 0xe346a84d97806e 0xb5c54081ae9aa3 0x366e14a835a9b33 0x256a6cec53f0aed)) (q (w 0xbbc0da8d9f961e 0x257c4b8832f01f2 0x69c2da4da18742 0x18ac5c54da38c82) (w 0x369e29f857e9b4b 0x47a6d4c59b0b69 0x36b60738dab8102 0x1f2a5d2c26f1749))))) (q (q (q (q (w 0x2f726d7c0f701ca 0x2f1615886d1178a 0x19b45e7cbcf16e5 0x1840ef4bdd83ae) (w 0x36ce23a86849b63 0x1b342f2859b1a8d 0x1116222844a9b6b 0x3122225c6530736)) (q (w 0xde42624db78b2e 0x36ee25884c49b73 0x303a6deca811b25 0xe2c2624dbf830a) (w 0x370e13081de9b83 0x2be26e2c4990d49 0x12642c84dc78232 0x372e37688fe9b93))) (q (q (w 0x373e2c68dcd8e72 0x131a6e8c59b0d91 0x28826e9c4c50082 0xad46514dd5810a) (w 0xd9a6ebc2db05aa 0xa9c3594dd98192 0x1caa6edc36f06da 0x41441d4ddd8cd2)) (q (w 0x3bc6ec4ddf89ba 0x298e0b68a629bb3 0x192c33085c511d5 0x1acc37688ff0e4a) (w 0xdb41b58c4b11ee 0x37642634c4b86de 0x2af26f0c50f0a0e 0x12642c44abd8a7e)))) (q (q (q (w 0x3cc1c684cc9bc7 0xda41b58a429bcb 0xdb41b58dde9bcf 0x34de3158d369bbf) (w 0x237a6f4c6ed0d65 0x2343fa4deb9bbe 0x37be1d985d69bdb 0xb6a6f8c6d30cd6)) (q (w 0x19843924df38346 0x377c4614df58da6 0x37e6231858a9bef 0x162a569c55d15a5) (w 0x32526fdc55d0902 0xdac26e4dfd8db2 0x19c1ea4dff86da 0x380e1b4836b1c03))) (q (q (w 0x1caa702c1f50bb1 0x38263338e078ac2 0x382e00e801306cd 0x380408f4e0d890e) (w 0x3372700c36906d6 0x3340914e0f831a 0x14ac65288e29c23 0x21c3fa88db026e)) (q (w 0xd9c09480670102 0x37846ec83691c22 0xda41b583d4994b 0x384636c84ee9bc3) (w 0x293e1b78369149d 0x2312709c2430359 0x272446f4e158716 0x4926eccdd91bbe))))))) (q (q (q (q (q (q (w 0x19ac2f04ddf811e 0x265e36c89969c2f 0x38661b7836b185d 0x230a6e7c55f1b9d) (w 0x3832652cca51bb2 0xe2c2644dd98926 0x386e19782e49c1b 0x3876276845509dd)) (q (w 0x1c6a70fc6cf09d9 0x22c08f4e218a8a 0x131c21584c89c47 0x32f665e84c69c4b) (w 0x38664758e191121 0x3762713c3bd12d9 0x14ac2c64dd991e2 0x38ae39f86e89c53))) (q (q (w 0x1332371c5e50dc5 0x12c42744e2d8a52 0x13a403184ec9c5f 0xefe1df84ea9c63) (w 0x38ce36784b11c61 0x13ba71ac6ff0b49 0xdac26c4e3780c2 0x15445bd4e3986da)) (q (w 0x1c9458b87289c77 0x38f61c585b2962f 0xb240c280d51189 0x3541644e3f858e) (w 0x390e03d82069c83 0x22ac722c0f10245 0x237c08986ed1bb6 0x271c09b4e4791fe)))) (q (q (q (w 0x13bc4c1805b0a1a 0x1b5408980150962 0x32946fb88df1c8e 0x1f446d4ca59186) (w 0x143c28384c69bef 0x391e1dd83ee8a1f 0xdb41b58d6d0b19 0x392e6ff88de9c93)) (q (w 0x2062726c52b098d 0xa9c16480eb063a 0x3946246858a9c9f 0x164a2c7c52b0b1d) (w 0x646ec4e538e82 0x39561c584cc9bb3 0x17ec70c4e5781e2 0x12e40694e598bc6))) (q (q (w 0x396e08780df056a 0x394a72ec4b5098d 0x118c7294e5f8932 0x382a72fce5f1a76) (w 0x9a41b14e0b8032 0x23c46ec4e618406 0x382a6ecc427090e 0x14cc26c88df1676)) (q (w 0x148c2948dd90b22 0xdb4478836b0e82 0x23c47054dd99cbe 0xefe08983be9c17) (w 0x38662f386011c31 0x397e09380610409 0xe2c70584811865 0x1f472b85230a52))))) (q (q (q (q (w 0x399612486469cc7 0xdd40d580450b72 0x3c45bc86c3096a 0x218c72b85290716) (w 0x3832733cdd91cc6 0xd9c06f8e69896a 0x398e7318e67010e 0x398c4738d3711ed)) (q (w 0x19c0904dd99bb2 0x236c70181289cc7 0x1caa6ecc0f11bb2 0x237a733c44f08a2) (w 0x376c6e58e491b9e 0x37644558ddb1b9a 0x120469d4dcb9186 0x37342c84d3b88c6))) (q (q (w 0x1bb447f85611a76 0x372c29185291c16 0x376445588c31bb6 0xdbc1b68de89a77) (w 0x373604383ec9b97 0x38c26e7c4790d05 0x3841b34dd9896e 0x39262f986e69bd3)) (q (w 0x19341b7836b0b89 0x39b628985809cd7 0x37a225cc4b9132d 0x3ac4e44de981de) (w 0x120e24186a29cdf 0x230a738c0d5140d 0xcec4fc4e599cb2 0x44c08783669ce7)))) (q (q (q (w 0x17140c98a689ceb 0x1acc2d486f11772 0xdb41fb836b1b96 0xdbc1b488ef10be) (w 0xfde46182a71a6e 0xa9c29987371895 0x23ac369859f0dd6 0x23fc69b88f707ee)) (q (w 0x23be4618ddb0dda 0x206439b852f14b5 0x15dc231883b02d6 0x17bc33088ef0af6) (w 0x293c47b88eb1122 0x23c42cf8d3707ee 0x23fc2898d3b11c6 0xfde4618ddb0dda))) (q (q (w 0xa8470586670d45 0x1fd439b85270a5e 0x20ec0b5816d1032 0x238c2bd857708c6) (w 0x286240cc5131a76 0x13b473a883b81de 0x14cc6f584b10daa 0x23fc72c881911d7)) (q (w 0x239c4618ddb0dda 0x23ac47f481987ee 0x23ae4618ddb0dda 0x118c23d8ded07e5) (w 0x38641c588eb0aee 0x206447b8de711b6 0x34ec47183f711ce 0x38021fbc8c30a26)))))) (q (q (q (q (q (w 0x38341ca88db1cea 0x20665c084b101e2 0xdc1cb807d06cd 0x329472d88190252) (w 0x3c42588e251702 0x22ac40cc8c31bd6 0xf1c27443f787ee 0x293e2588c3491d7)) (q (w 0x296e25883f7098d 0x206445580d51c9d 0x23bc26c48c39186 0xe2c4738a5b11be) (w 0xfdc266836d06d6 0xdb640c88ab1186 0xf440cc2a10171 0x3e46ff88df1cea))) (q (q (w 0x118c23b87f50242 0x37841e988f700ce 0x13341b688db1bce 0x238c1fb836906d6) (w 0x27221b4c8c31a76 0xe2c6dd436d81e2 0x1fd625b84ec87ef 0x286a461c0ef0249)) (q (w 0xbd2473c6dd022a 0x384c2d948ef8572 0xfca52dc6c30b6e 0x3545294a698932) (w 0x312e0708e6894a7 0x444652c07d024d 0x34ee0888d7e9a6f 0x392a6bfc1b50b91)))) (q (q (q (w 0xbba6e5c0f9022a 0x1b1c1794ddb8692 0x379e0e982f49bc3 0x37ae01b80410249) (w 0x1b7402c805b1b0d 0x37b670181269b0f 0x37a26ffc73d0dc9 0x48c0938ded1bee)) (q (w 0x1b9a6e5c3691b96 0x49a6f4c6d10bfa 0x157c3924ded811e 0x38063bf81c89bef) (w 0x812701c2410359 0xb9a705c5f50112 0xf0c6914e1392fa 0x348e36c84eb09da))) (q (q (w 0xb4a70cc2670ce9 0x268a725c1a30566 0x1b6c17849a38512 0x115c02d83c89c9f) (w 0x175a72cc3eb07e6 0x1b641e24e758da6 0xff273bc5d90bb6 0x32aa73cc41f09ee)) (q (w 0x1b6c3aa4cab8db2 0x198436985de8eab 0xccc19c89bc9cf7 0x39fe02181ac9cfb) (w 0x17142e482590389 0x3a0e2cd8b149d03 0x11bc382841b07a5 0x123400c4e858c62))))) (q (q (q (q (w 0x25f41724e878902 0x252c0098d069d13 0xac3a98e789a0f 0xb1c38482c90e0e) (w 0x14bc2938d069cf3 0x23a647482c89d17 0x350636a84b71a81 0x3a3635c80e10991)) (q (w 0x15fa747c31b0e11 0x16e2748c47702da 0x17a47414e938c8a 0x2676294899c9d07) (w 0x1ddc0838c3b032d 0x3a563c687890ea2 0xc6c16382310e19 0x2e563608b949d2f))) (q (q (w 0x1ce41af8b011706 0x13725c1c6d70692 0x3a6608382e700a6 0x169a74dc43b0759) (w 0xe842e44e9d8c56 0x2145f387be9d3f 0x14f426d4ea180f6 0x3a961cc84de9d47)) (q (w 0x1efc753c0ed1741 0x3aa61588111021a 0x3a7a69fc3471a7d 0x2c8274fc17b02ee) (w 0x16a2590c17b02ee 0x4542774d7b9af6 0x5ec0ba8d7a9d57 0xc446b784ca9af7)))) (q (q (q (w 0x2ef2756c0f105aa 0x1efa757cb7300c2 0x2cb2758c111021a 0x3b43df4eb38562) (w 0x18ac6074eb581be 0x2614289898c9d6f 0xc4436b88890d72 0x27d275cc2b105aa)) (q (w 0xcbc1a788890aa2 0x2eec4c488669d77 0x75c43b8eb102ee 0x3aa44398ebb05e2) (w 0x3e4418811510d6 0x3aa675c82b1174e 0x3af6397853309b5 0x3af4444855109b5))) (q (q (w 0x3aec75486bf0952 0x20c407c82b1174a 0x3ae45d3811510d6 0x2c460eb8b109d53) (w 0x1b6c0eb834705e1 0x3aa60788ea89d73 0x5cc53d80f118dd 0x136a754cea910fa)) (q (w 0x33a417849999332 0x3aee6c3812699d3 0x20c275fc6c705ad 0x3b06754885b020a) (w 0x3b047548d2b10b5 0x12c47064ec190d6 0x3b160788df29d87 0xf4a64ac59b1929))))))))) (q (q (q (q (q (q (q (q (w 0x30844294ec7883a 0x3b26299872a9843 0x18a46d44ecb8c96 0x3b3e39989be9d9b) (w 0x3b46376853d15c9 0x3b4e376853d0e2d 0x267a76ac51d0b01 0x2143df4ed78a3a)) (q (w 0x4a276cc129021e 0x3ad476c4edb810a 0x3ad40914ed98786 0x398a76cc3c31db2) (w 0x5dc1738c7901f2 0x3b76754885b02f2 0xf0c75a8ed910a6 0x3b760788edc9db3))) (q (q (w 0x14c443983291be5 0xdb47128d7b0a02 0x15b476e885301e2 0x35ee36c8ed909d2) (w 0x14cc2af89611111 0x3aa442d84e91062 0x20c46bd886e9063 0x3a826bdced90db2)) (q (w 0x12c46bd4ea19d6a 0x3aa60788ac29af7 0x2f026bdcd7b1d81 0x113473b4bc1896a) (w 0x19845324e778bb6 0xc8c7254ec18e6e 0x2f9e0728be69c97 0x82403f80890f7e)))) (q (q (q (w 0x392c4d181a30c02 0x2b3276cc87d02e6 0x21bc2998acd88ea 0x22241cc88310e5e) (w 0x3a7c59085c910d6 0x35ec43b817b02ee 0x1aec36086c7101e 0x3ad46f982d70652)) (q (w 0x219c0d181cd04d6 0x1ec75048319db2 0x804134883090df 0x392c4d181a310de) (w 0x3b12418c87d02e6 0x21f40b9883114f6 0x80c02c8ea09063 0x20c444185fb0412))) (q (q (w 0x5cc0d18e4b1346 0x3b74429417390fa 0xd14593417382e6 0x20c66c88b9914f6) (w 0x1bb43778a2d0cb9 0x18dc43d885f041a 0x171c2218c450c56 0x5cc439817b0b92)) (q (w 0x8360bb8d7b10ee 0x83435984a916f1 0x5cc43985a906f2 0x5ce0bd817502f2) (w 0x3ac166831d101d 0x215c0ba817901aa 0x18dc1c0420d82e6 0x5d400285a90b4e))))) (q (q (q (q (w 0x36c3b087a102f6 0x140bc831d0596 0x5cc42b81750012 0x219c7068873058e) (w 0x5cc42b817502f2 0xd244f94005841a 0x176422b83c48013 0x44403d811e901f)) (q (w 0x21415c87be90bf 0x74c42f811f05ea 0x17bc10347bf8db6 0x3e4091485f853a) (w 0x214a439cd2b10df 0x47c3df806703de 0x4a23dfc17502ee 0x21f663c887b80ce))) (q (q (w 0x3ac443e8edb10a5 0x1efe74f88770f7e 0x834002887310b6 0x5e40bd86b30952) (w 0x5ee325867e800b 0x120a429c80f1629 0x2b0c61044838cce 0x1efc1ad886704ea)) (q (w 0x21bc173885b0692 0x354376888902ee 0x5d416383110596 0x140b9885702f2) (w 0x5ce0ce8208800b 0xbc20bac4a9098d 0x1e9c1d64667856e 0x215e06a8ad08f7f)))) (q (q (q (w 0x15ea433c44f0b25 0x1aa451448738a7a 0x2c4243bcc9b0876 0x2d244cc487d8db6) (w 0xbc407c86c509be 0x220e29e86db05de 0x216a25cc10f0971 0x5dc07c811505ce)) (q (w 0x16002886b02f2 0x164a0bbc4b1130d 0x1409141798926 0x216e0778cbc800b) (w 0x12435c4310c8d 0xdbc2cc4005841a 0x16661b787b6841b 0x39923dbc36f0f79))) (q (q (w 0x12c470f4435886a 0x22263668d468f7b 0x371a516c6cd1625 0x6c5e04ad18dba) (w 0x27ae00689ea9623 0x338a590c0f117fd 0x1046cb4b278da6 0x20c639b88308083)) (q (w 0x2f725ccc2891cc1 0x1b6c5a74bc18db6 0x2f761148c9c969f 0x177a225c54d0895) (w 0x339a2edc5db0d6e 0x1fc4f545df896a 0x2c9e2028b2693d7 0x31f25e0c34f1781)))))) (q (q (q (q (q (w 0x119c2254bff882e 0x30860c689a88897 0xbf405e8c7f1469 0x7ac16582c704a2) (w 0x6f41538a3305ce 0x8ac1634a35800a 0x6f41538a3503d6 0x28d401182ca946b)) (q (w 0x7bc16e8369054e 0x6342cb81bd146b 0x307660e861b188b 0x1ec463cc79f0701) (w 0x32763db86b298fb 0xb9a671c1950595 0x1eec3ea4ce7837a 0x351e0de8bba9a57))) (q (q (w 0x1aec5bc8dbd1659 0x35ee07886e50d72 0xb8a6c8c1bd1c25 0x171a6dec2fd05fe) (w 0x29de129825114ee 0x371e02185b1072d 0xd4479807b06e9 0x1712479c17d0d8e)) (q (w 0x387e2cb8df38742 0x13641e984a91811 0x32a649b8ca89813 0x164a730c04b0389) (w 0x39963a084990a56 0x3a7e03d81d10409 0x3a8616d80431701 0x3ac6089810f0fa1)))) (q (q (q (w 0x155e3c587c90aad 0x1ab41bd862d0b49 0x3ad64e184c68f93 0x3b1607f82af05cd) (w 0x11fa76cc2290331 0x361276ec27f04fa 0x37c0914edf81da 0x3c46cc4ee1821e)) (q (w 0x3b960788eda9dc7 0x1602773c3a107a5 0x147423b8ee982de 0xdc429884ca9dd7) (w 0x25c2776c401081a 0x14fc4914eef8a7e 0x14f44284ef18a8a 0x1c32778cef11082))) (q (q (w 0x3bc44b84ef38a3a 0x3bde4b989589deb 0x5f407888f31dd9 0x3be628e87e891e7) (w 0xd6a77dc53f1095 0x3bf6376853d1966 0x251277fc16d0af5 0x3bc42bd4f0192e2)) (q (w 0x202423b85789e07 0x27d619d89f48af3 0x206a0e6c1cd0401 0x29245a24f05821a) (w 0x2ee44924a498c56 0x2f9c2ef4f078742 0x3c2e31585aa9e13 0x23ca786cb251261))))) (q (q (q (q (w 0xca477282071c86 0x7ec09448f38346 0x23cc04785de83f7 0x3c40fd81a3040e) (w 0x268c0e6822491e7 0x32f4776840f00f6 0xca40c086c7056a 0xb6c16b83270646)) (q (w 0x4a20e6cee501e2 0x390e07881cd03ee 0x1324776cd9506e1 0x3b9416a82b50d8e) (w 0x3b9607881cd02fa 0x4a2787c51d103d 0x390c77288f303fe 0x20320e6c0f1039a))) (q (q (w 0x1fa2479c7eb02de 0x23ce479816b02da 0x1b4c2f0862315d9 0x243460b87f895db) (w 0x243a721c47508f6 0x1fb2772c47b08ee 0x201400c8013003a 0x219e433858c9e23)) (q (w 0x3c4e27c84fd0aed 0x3c5612782590d05 0x12ba78bc1d316e5 0x13c08544af89fa) (w 0x13aa27ec2e505c6 0x2bd278cc05700b6 0xba278dc6d9076e 0x1c5a78ec33b020a)))) (q (q (q (w 0x26f278fc6f30a8e 0x3c8600285470a9a 0x15ea791c6c30995 0x2b9a792c57f082e) (w 0x145864ae7800a 0x23b600288ec961b 0x1d1260ac0051829 0x140054745800a)) (q (w 0x1d2600287488017 0x1d2a3a9c0050ea5 0x143a8474b800a 0x1e36002878c8ea3) (w 0x1e223c7c0050f1d 0x143a74789800a 0x1e1600287848e9f 0x2fd2108c0050421))) (q (q (w 0x144de4bf5800a 0xa1e0028286937b 0x3142636c00518d9 0x1473e4c51800a) (w 0x23a600288e89cfb 0x3a5273cc0051cf1 0x14042b34005800a 0x3c9e23289bc9d2b)) (q (w 0x81a794c5ff1369 0x1692795c07b03a2 0x23f2796c9bd06f6 0x71a797c0dd01ce) (w 0x15a2798c7510f02 0x179c64a4f338a02 0x3cd63a8878c992b 0x136a1d2c3a50b91))))))) (q (q (q (q (q (q (w 0x25dc17a4f378206 0x74c2f485d89e73 0x63444b4f3b8b36 0x22c1004f3d922e) (w 0x3d060da82009e7f 0x3d0e12182370d3d 0x1dea3abc7450ead 0x7127a2c1970ea2)) (q (w 0x1a0a0e2c7890efe 0x1b344a34f4788ea 0x6440d4f498d96 0x3d2e495801d0026) (w 0xf4a7a6c75307f9 0x28ca7a7c4650736 0xb2a7a8c1c10672 0x109c1f64f53831a))) (q (q (w 0x92412381589eab 0x29ce0bf8a728493 0x3d5e0898f190241 0x1ae47acc11505e5) (w 0x1f0c2904f5b8d8e 0x13ee27d8f5d8f0e 0x3d7e69183c709d5 0xb1c164802b1e89)) (q (w 0x305c04b80b09e8b 0xb244604f618102 0x3d8e38486ab0dda 0x194c38b843d0cfd) (w 0x15341cd84d89ecb 0x4263a481089ecf 0x3da629d85350f61 0xbbc5f481cb14a1)))) (q (q (q (w 0x3dae4ed872e94a3 0x4c61e86d51a01 0x379e36d8de69a03 0x3db61c680ef0999) (w 0xe34266803307d9 0x25e637689789edf 0x17827b8c18d03e5 0x1b6c79d4f73836a)) (q (w 0x18842f38e3c9eeb 0x3bc44af4f778c4a 0x133c197834912a6 0x3dee4c0884a9ef3) (w 0x3de61978f7911a6 0x3df640282a11295 0x14cc2bb847708ea 0x3e465584ed121a))) (q (q (w 0x12c436c82a705ca 0x254c554884a9eff 0x102c7a5832f0692 0x1e6a7c0c40f080a) (w 0xf0c26380f301c6 0x20a451981b50bc2 0x234c7bf85130a3a 0x333436c84b11f02)) (q (w 0xcbc31286231ef2 0x103c202840b1e96 0x3e065d583509eff 0x212a7c1c31d1051) (w 0xd244a98f8596ea 0xf127c3c91d065e 0x3e0c5034f8980b6 0x3e409180d501d6))))) (q (q (q (q (w 0x3e1c46982a705ca 0x3e027c3c32f099e 0x88c10f82bd019e 0x3e2e65884ec9f03) (w 0x3e041a482eb12a6 0x333436c84b10d92 0x102c20286271f0e 0xafc1978625081e)) (q (w 0x1d3c3ce42eb9efe 0x1a040138c8704b2 0x28e40f985ab0d0a 0x18ac605831b062a) (w 0x3544d44c87831a 0x3e40f3811f1eff 0x19c15382e51466 0x3e1e2f185d89f03))) (q (q (w 0x35c27c6c5e90b69 0x3c46ca82d51bae 0x188c0fe8e049ae3 0x1942eb4e058c4a) (w 0x328c7028d930bb2 0x1aec36382b50992 0x188c10c82db05aa 0xd4c6b84e058c4a)) (q (w 0xbae17588bb1f1f 0x3e463d887a90759 0xb8a7c9c11505e9 0x24727cac2a7037a) (w 0x212c0938d8716ea 0x234c1a4811112a6 0x234a7cbc32f1f2a 0x3e40888f9992fe)))) (q (q (q (w 0x3e5c450807b024e 0x22ec1758941065e 0x3e0c1644f979f1e 0x3e409180d501ba) (w 0x35827cdc2a705ca 0x3e6c4698f9d821a 0x1e6c7c788bb065e 0x31c0944f979f2e)) (q (w 0x4443cd4f9b824e 0x25c44864f9f821a 0x3e40778129010e 0x212c48e855116a2) (w 0x25041a4811512a6 0x3e647cb8b5105d6 0xcbc7cb8b5101f2 0x24da175cf8f1176))) (q (q (w 0x2c0c1ec4f8f8b6a 0x3e862a2884a9f2f 0x38f631286211c79 0x7c27d1c64d1acd) (w 0x1cc0f94fa5837a 0x17e40c2890d1f4f 0x188413a85b30b72 0x102c1508f110c4a)) (q (w 0x1e6a7d4c405081e 0x234c6668ad115ee 0xf540de83990742 0x103c205840503e2) (w 0xe2c1ca890d00e6 0x228413a8fa906f2 0x103c20582a11e22 0x44c3cd4fa9880a)))))) (q (q (q (q (q (w 0x184a7d5cf9b024e 0x16f436f8fad8716 0x3e7c15e86c89f5f 0x49c07880ef0982) (w 0x253c37081291f36 0x19c2da85b91f5e 0x189c0f581f1030a 0x228431286210446)) (q (w 0x4a40778f9e857b 0x6f446982ef00ce 0x2cd2370c1b51142 0x254c4a7c64d1f42) (w 0x184c39f87331e96 0x16f4207840b080a 0x16d42dc838b1296 0xaf437081f3030a))) (q (q (w 0xbac312862104ea 0xaf645089371f52 0x38cc370c4b111d5 0x3eb42dc48eb8d9e) (w 0x3eb631286210b6a 0x1b5c4fdc9fb11a5 0x3ebe31186270e4e 0x14cc7d8c4630b21)) (q (w 0x1bb44a587170d06 0x3ecc4a78f4a9f67 0x6147d789530c9a 0x102c20282751f5a) (w 0x252c2de82eb081e 0xaf445089371f52 0x3ebe31989bc929f 0x1ba27d9c1bd14c1)))) (q (q (q (w 0x27044694fb58bfa 0x3ed448683a11636 0xaf445089bf123a 0x24dc7d4894b129e) (w 0x3ede36587269f53 0xaf44a78fa912a6 0xaf617586230c4e 0x22ea4a7c7331f6d)) (q (w 0x7ac0c2818d165a 0x3843cd4fa984ea 0x234c0de8fa89f6f 0x228439386bb0dae) (w 0xaf4313862305d6 0x63416988ba9f53 0x234c0de81eb030a 0x159a169c6bb0dae))) (q (q (w 0x1ce4169872f099e 0xd6413a840f0816 0x189c31182eb1142 0x33a27dccfa9057a) (w 0xfc2674cbbd0562 0x7c42e480670732 0x333467488d3037a 0x118c72188bb1f72)) (q (w 0x22046418685031a 0x18342cb8223043e 0x252c315859f0b7a 0x1ce47a582d30e6e) (w 0xd6420784050816 0x188c175894f1f52 0x9d445082bd0c4e 0x4a40778faa85a7))))) (q (q (q (q (w 0x3ea619d82e899d3 0x45442588d3037a 0x361c0ef4fb981f2 0x19c7d288d305de) (w 0x49c45085bd043e 0x254c7dc82eb04ea 0x103c66688a105a6 0x30e27dcc4050816)) (q (w 0x6f451c4c398732 0xbc46d882f29f77 0x3ef62a28b7a9b63 0x212a6bdcd7b0dd1) (w 0xb4c4a981bd1e3a 0x3efe45088d31f72 0x6ba7e0c9891dc5 0xac410c8eb31646))) (q (q (w 0x3efe15e859f1f7e 0xe8416584ad18d9 0x154426f897d09b6 0x6fc17780f91096) (w 0x320c20e81eb036a 0x254c17582751c1e 0xaf40c68fb905a6 0xb2e7df88bb1142)) (q (w 0x3d2a169c0871ab5 0x1cf439f894b1da2 0x3ee6207840b080a 0x22ec0c682cb13f5) (w 0x228415e82751f7e 0xd7c075832c857b 0x24ac48687391586 0x18ac342847b08f2)))) (q (q (q (w 0x3c44111821904ea 0x1014207840b0536 0xbac15e829d1296 0x345c7a542cb857e) (w 0xa6c78882750e72 0x18ac202840f0816 0x27ee15e829d1296 0x1aec07881fb1659)) (q (w 0xbac15e89fb0e4e 0xb2c45d86270c46 0xb2e3008e3c83f7 0x212a4fdc971121a) (w 0x234c4fd8e3d820a 0x1b5436b8533123a 0x188c49b87270e56 0x3d1445d4fbf8c4e))) (q (q (w 0x1c0c4de81cd055a 0x15dc07f81070a2a 0x78c478861713f6 0x10142058f4b126e) (w 0x19443278efb081e 0x1a1434186310c66 0x3efc39c8f4b08f6 0x1014207840b1e22)) (q (w 0x23c47c8faa93f7 0x5b4515890d0c02 0x1b5439785331096 0x1cba47cc6230c4e) (w 0x27ec46986d70ace 0x188c49b88f9123a 0x3efc39c8f4b0c4e 0x1014207840b1e22)))))))) (q (q (q (q (q (q (q (w 0x9d47df8739094e 0x252c202840b0536 0x7ec17582bd053a 0x23e66e7890c83f7) (w 0x2ec431582cb126d 0x12c436e86c88597 0x27ee15886250c4e 0x252c0fd82cb12a5)) (q (w 0x23e413a82bd053a 0x102c14d8f1104ea 0x252c3268405081e 0x7ec4a982bd053a) (w 0xaf6592884a83f7 0x234a165c6d30e4d 0x17b415148f9857a 0x11dc7be4dcf8bea))) (q (q (w 0x243411188811c86 0x1b4c15e89529c87 0x16ca7bec6db11a6 0x1a127dfc6250c42) (w 0x1cfc7a5862b1c86 0x103c205840504ea 0x7ec4a086cd0dca 0x3f1601b83969f87)) (q (w 0x20a407584cd0252 0x10142bb85130a3a 0x32a40398f709f8f 0x10142f685e3121a) (w 0x3e3a7e4c40f0816 0x7cc7c7c185031a 0x188413a80731f97 0xa7445082a11e22)))) (q (q (q (w 0x1014205840f0c4a 0x18943108fca9f9b 0x16d473f85b29f97 0x189431082191cff) (w 0x24747be85d89f9f 0x3f344868f7d9bfa 0x7ec4a086230c4a 0x6d47c781ea9f9b)) (q (w 0x188413a8fcd1f1f 0x3f36312829d1142 0x3dde0fd8f771281 0xe642ed81f50b69) (w 0x3ddc486847907a6 0x18843118fbf06f2 0x3c440fd89410c4a 0x1014207840b0536))) (q (q (w 0x243423c8a409eef 0x9d414d8f111f7f 0x3f344a58f771952 0x3dde2058405081e) (w 0x3df631186251ef9 0x234c1538e3d05cd 0x24747be81b503a6 0x7ec4a08f771bfa)) (q (w 0x3e3a6fec6230c4a 0x3dde31288a10c42 0x32a461080d510f5 0x176436d8fcf11a6) (w 0x37f44508fcb1eee 0x102c202862304ea 0x7ec4a08625081e 0x12b43594dfd857e))))) (q (q (q (q (w 0x14cc4b0884a9eef 0xa847e48f109efb 0x103c205840504ea 0x49a7c7c1fb1282) (w 0xb9c0338fc981f2 0x212a7e5c2a703e2 0x22847c08fcd8676 0x3e47e682e49f03)) (q (w 0x3f4615381271f9b 0x1c6c35984d3095d 0x83419986f505ca 0x3f4e3a8800b12ea) (w 0x3f4403c80810f35 0x61c0c58fd30176 0x6ec7c081f3031a 0x23c430b82751f96))) (q (q (w 0x3e3c15182a703f6 0x87c10c8dfd1142 0x17c47e18ca89f03 0x103c20584050bca) (w 0x18527e1c1fb1282 0x321e2cf8c870796 0x19c3818e71023d 0x390c52f86850aee)) (q (w 0x24dc2f3890d1a92 0x14cc1cc8f4b190e 0x1c9c3978aed0e72 0x3f0c7c089530da6) (w 0x86413a8f8f1296 0x88c44086230c4e 0x185c207840b080a 0x7ec4a082eb0c4a)))) (q (q (q (w 0x254a643c8a11bfa 0x137c29985510e5e 0xe6448e884b1c87 0xbbc2f080f9022a) (w 0x189c64388d30db6 0x250417586250c46 0x39c08f4c8783f6 0x1e6c7cf89ce9f03)) (q (w 0x3e3e1ca85b8939f 0x7ac0c2818d126e 0x6d445086250c42 0x17440ec89cf04ea) (w 0x37f40fd8941190e 0x3f0c4a545d185d6 0x3f0e0fd89410bd6 0x6d42e88fcb11a5))) (q (q (w 0x174613a88a1190e 0x3efa643c0ff09b5 0x9d414d8f110bea 0x17a4654829d1296) (w 0x10142078dfd0ba2 0x17460fd89410816 0x3c446fec07303e1 0x9d448686150542)) (q (w 0x6d4207840b080a 0x1b6c17b8f9f1d4e 0x393c0e98fc31142 0xbac2e888bb0562) (w 0x4a27dfc1fb1282 0x3efc6e78fc3811a 0x3e7c076821f0432 0x7ec4a086db05ee)))))) (q (q (q (q (q (w 0x373e2e888bb05d6 0x373c2eb83991c85 0x3e408a891d1096 0x188c31386db05ee) (w 0x7ec4a082eb0c4a 0x159a6e7c5d11176 0x1b4c393872f0e72 0x188c3138b2512a6)) (q (w 0x390e267840f0816 0x3efe06f80ed0f35 0x24746e78e4311a5 0x212c0fd894105d6) (w 0x261416589529b9f 0x3814289831106b2 0x174445d80f106da 0x373c17586230c4e))) (q (q (w 0x2ba20fdc1fb1282 0x1840ed42eb8d9a 0x43c07081248ba3 0x381608a81269b9f) (w 0x48407380dd06e5 0x3f2e1588ee29c87 0x13b27e8ca8705c5 0x3bc7db4fd393c2)) (q (w 0x8bc11985a69fab 0x189c36a8df69faf 0xaac60a4df78c46 0xe846cf4fd98552) (w 0x1de3ab80769b3f 0x1d5e1d5810716dd 0x1e225b7c1bd1b3d 0x4144b84fdb8eee)))) (q (q (q (w 0x3f7e08a82ee9fbb 0x4827f0c1bd1fa1 0x35627f1c4ef1af2 0x1945684d59865e) (w 0x38da0eec1df03ba 0x1e3c3f04e3780ca 0x3f9e0c282c69fcb 0x24727f4c6511379)) (q (w 0x6346414feb97be 0x1c1a7f7c62b1fdb 0x3b444a94ff18dda 0x188c44489410e66) (w 0x24ac39e894b0c4a 0x22267f586e90e7e 0x1b927f5c5151619 0x14f47e34ff38d9a))) (q (q (w 0x3f1e48684750b3e 0x3b7c3cd80791f55 0x144c1b64fab9dc2 0x13227fbcb8b1feb) (w 0x20a40758ce91f8a 0x22ec605831d0962 0x10147e3891d1fee 0x13127e2c62b0b3e)) (q (w 0x3f144a94fc7872e 0x22844a586e50e66 0x22242f985f10bd6 0x3f1619488288be7) (w 0x3ee63998fb912a5 0x144c28e8e6f1051 0x1bb47dc891d0e0a 0x254c39e894b0c56))))) (q (q (q (q (w 0x17cc37289410e66 0x3ee60fd83628be7 0x17ce2f98ae91255 0x254c46982bd1239) (w 0xaf636586d10d9e 0xaf437245f38be6 0x256c3568df2857b 0x172c60682e69fef)) (q (w 0x15a44754c0d837a 0x3b4c48e840f0816 0x24ac2fb894b0c9a 0xaf439989530e7e) (w 0x24dc2f289410bfa 0x1c6a15ec8890be6 0xd6c3c6832f19e6 0x20a22f9c311062a))) (q (q (w 0x11d455048898a3a 0x3fe6075853091d7 0x3fee0c7837f0b51 0x254a7fec0eb0245) (w 0x18b44de4fa19f42 0x11bc342462d8c5e 0x3ffe03c81268c5f 0x2a2a800c05f078d)) (q (w 0x2a2e31186270dae 0x2472801c1850b71 0x14542bb49fb93f6 0x304e6098208a00b) (w 0x26126d0c53d1b41 0x222618883291112 0x15bc28a8b0d0e2d 0xaa416350078dda)))) (q (q (q (w 0x402e07c84daa013 0x40362a086570e2d 0xe84255854709b1 0x40463a787d2a01f) (w 0x11fa809cc150b91 0xeac5dc447f98d2 0x7946414c69837e 0x6ec3a55015960a)) (q (w 0x13dc38250178f12 0xc5438350198dde 0x40764de901b8de2 0xf1280fc6550f11) (w 0x1ce4545502180c6 0x1a0c116867e9517 0x40961d1874aa047 0x19fa813c7850ef9))) (q (q (w 0x40a63188705082e 0x26f2813d027038d 0x1ce46fb502ba052 0x189c36b8c529bef) (w 0x3efc0914c538c46 0x2f1c1d0890d1a6e 0xbbc36d81b51282 0x1d044a54bc785ee)) (q (w 0x2f1e0fd8363178e 0x24da7c2c32f1f09 0x3e7c4a58b451d4e 0xd6c5e387410622) (w 0x1bb40fd8f8506c6 0x23e45e3c9fb0562 0x2d4478c879aa05b 0x1045c0502f824e))))))) (q (q (q (q (q (q (w 0x3df481781130f36 0x234c816891d1dc2 0xe844a04bc7978e 0x11e478a502d87ae) (w 0x48c58e8fb6a063 0x2a9a819c2ef16a2 0x24dc8198f9f01e6 0x252c3848b450a26)) (q (w 0xd6c3a08311065a 0x88c10c8f851f72 0x3e165e386ed03f6 0x2d440918d871f6d) (w 0x3e1448e8115024e 0x3d7a7c2c8f91b0f 0x4841f084a50102 0x16342c58f570e82))) (q (q (w 0x1c24503851301aa 0x13ac20584051102 0x3ede36c8a1a87c3 0x20a409180dd205d) (w 0x3df47e683e1063a 0x234c1538f85123a 0x2f1c45d86ed1b0e 0xc1c38443e19256)) (q (w 0x220459085131053 0xd941888363065e 0x36540918bad03f6 0x234c425810501e2) (w 0x254c4958a8b0e72 0x5625e3c4cf07c2 0xcbc7bd4d87807a 0x3df624f86a09ef7)))) (q (q (q (w 0x1ce44698f7b06c5 0x7ec5e388bb1516 0x2a2e1f089531256 0x254c5458df71239) (w 0x31ba1f0c92b07c2 0x23e41f080f11112 0x1a9c2e3488992a6 0x24ae3268ae511f3)) (q (w 0x144c7b68f9f2065 0x7ec1ad8311130a 0x2540aa4a8b92a6 0x220c0ec89cf001e) (w 0x144c4a080eb0db6 0xc4419689851b42 0x2434748880506b6 0x103c11182191516))) (q (q (w 0x2f94469853d03f6 0x22ec4a983e11096 0x22ec1f08f791112 0x35456148899112) (w 0x159c6294a8b940e 0x133c2b6840f0816 0x2bb25e3c88907c2 0x8640da82e11d4a)) (q (w 0x314e31282231102 0x25026fbc25d0d05 0x25f417281bd18a6 0xf8429f81051c26) (w 0x2f1c4698c539096 0x7344504ea59112 0xf842b688bb1d4a 0x3de629a83fc9d4b))))) (q (q (q (q (w 0x22827c2c1070e95 0x22245e388d318a6 0x1d143ae80da98a7 0x38f671e8e129f3f) (w 0x2434576847b2059 0x22c0478f89100a 0x38f40da820100ce 0x102c11188810432)) (q (w 0x222426781fb0c4a 0xf84163818518a6 0x3a945e388d3054e 0x188c2b3872a98a7) (w 0xf842b6840f0816 0x252c3a38c529c7b 0x7ec7bd8e3d0e6e 0x2f1c4698889099e))) (q (q (w 0x70c3ab48899d4a 0x95412e85c68eaf 0xf8477d8888978f 0x398a4fdc9fb1113) (w 0x3540914c5381aa 0x22ec15282c91c7b 0x45436e8cad05e6 0xd6a656c889123a)) (q (w 0xf840fd816f1f8a 0x3a947fa857a9d4b 0x3eac4024ea587c2 0x3a96444891d1d4a) (w 0x284c402816d1095 0x19c66b4efb87c2 0x13bc09085b90732 0x243431286210962)))) (q (q (q (w 0x222448e80d51df6 0xa1c6298fa499af 0x184c19983390cf2 0x1b647e789531282) (w 0x228430b8cd70daa 0x247406a8efb057a 0x1cc7cb4c539112 0x3bec4868c5308ee)) (q (w 0x22841f086250c42 0xccc8034c5381aa 0x1a844a0873712a6 0x1884311869f0bc6) (w 0x118c1f081fb11e2 0x2434509880499af 0x335c4a5847508f6 0x314c2bd857f1e4a))) (q (q (w 0x3541978ea507c2 0x250427285e09427 0x254c0de86d50e5e 0x3e42e88fcd05ce) (w 0x189410f86230c4e 0x24da629c8d31142 0x6140c681871426 0xa9c5038c53058e)) (q (w 0x32b44698ea51176 0x2284444891d065e 0xf842b681cc9427 0x287c1644cd79426) (w 0x74415289cf010a 0x45436e82ef05e6 0x284c444891d065e 0x201250fccd71176)))))) (q (q (q (q (q (w 0x2141004e239c46 0x43c173879b036a 0x38f40fd80f90226 0xa9c50382c7030a) (w 0x222448e8a1f11a6 0x284e66b88bb1426 0x1e3250fc3991771 0x1d4438389370c72)) (q (w 0x6dc0dd80211742 0x1e6c15282ad055e 0xb9418382e91f7e 0x391407c8113021e) (w 0x222448e88f10c2e 0x22844fd88d31426 0xc1e1f0856d039a 0x178c4868a5f1295))) (q (q (w 0x176449b8399076e 0x6340f386d90bc2 0x3e5416381b51282 0x189431182a71466) (w 0x27ee444891d07c2 0x32b41a4895f12a5 0x228450989fb11a6 0x388a4fdc3071176)) (q (w 0x273a5d0c84b1d22 0x1b7417781d101de 0xd242b48a1a939f 0x15b4207840b139e) (w 0x24324e7c6dd07c2 0xf844e78ddf1742 0x13f47488804939f 0x80448687630116)))) (q (q (q (w 0x6140158ddf0e92 0x3540da804f017a 0x281c51982e5058e 0x23c44e788d3054e) (w 0x222448e83e103f6 0x27ec18388bb1426 0x3e408a8f9889fb 0x284c444891d09fa)) (q (w 0x802183c3071176 0x1b6461144fd830a 0x188c0da81bd1282 0x3a843cd47638c4a) (w 0x3914089810f1f7e 0xc1c1888889123a 0xbbc1a4856891e3 0x15b4207840b11ce))) (q (q (w 0x17e47d649cf87c2 0x30840d689371446 0x189410c80d501de 0x86645088bb057a) (w 0x24dc0c685971469 0x234c3b182191c1a 0x265c4a081dd139e 0x24742588617043e)) (q (w 0x23c445d88a11112 0x22ec0758f8283bb 0x87e23a85768433 0x20439b85691ebd) (w 0x252c40286a100f2 0x15dc231847508ee 0x86426381210a26 0x220431181dd121a))))) (q (q (q (q (w 0x7ec310840f0816 0x23c418383e10ada 0x776444891d0962 0x3e4172832f18a5) (w 0x234c153811511a6 0x222448e81dd022a 0x3e0a0eec8f11176 0x23c445d83071ffa)) (q (w 0x1e6c0428ce883f7 0x7740fd8113021e 0x317a0eec889123a 0x222448e86230c4e) (w 0x3e820fdc1dd0a66 0x24741f084b11306 0x8660ee85331112 0xc426681530a61))) (q (q (w 0xd547ea8ce9006e 0x15144a98d0103f6 0x43c6a5884b0f36 0x77429982190226) (w 0x10141118889123a 0xf842b6840f0816 0x111c21e86828063 0x7ee083875283bb)) (q (w 0x136410cc4431669 0x3a6c26c42238a9a 0x7cc12781c8857b 0x14c0f7430783de) (w 0x10163ca834087c3 0x2522205c6f10e0d 0x8ac342440f8cfe 0x7bc76c81f08457)))) (q (q (q (w 0x1b6c36b89468c2f 0x12641f5462185ea 0xca45ed46238bda 0x16fc359462581d2) (w 0x189e70087888b7f 0x279a3b1c34905e5 0x17723cdc92b175e 0x32cc179480583b2)) (q (w 0x892425c6b50dd6 0xbd41a1834702fe 0x329a440c03105e6 0xac0f948898046) (w 0x187435948a18046 0x17b473d48bb8c3e 0x23c62cd8aec91a7 0x243621d84430cfd))) (q (q (w 0x310213bc2770f11 0x1bcc1fe491d8dea 0x250611681f2926f 0x634153818712e9) (w 0x1bd417e871a9297 0x19842cd8e7492a7 0x1b5c3b149758bc6 0x27ee3d7820c939f)) (q (w 0x1aca509c39b0742 0x9e43c44a35841a 0x9f413b4ba184fe 0x93c03b81ee84ef) (w 0x372c3a5878904ee 0x9f618a900884ef 0x308e37883170e15 0x372c60a827703d5)))))))))) (q (q (q (q (q (q (w 0xff43c181c884ef 0x7c2620c39b0742 0x1aac3824c5384a2 0xf8602683e098bf) (w 0x1374027804903dd 0xec70143e187c2 0x1d8a653c5b90077 0xb0435947638d82)) (q (w 0x6040bf82f08583 0x1d8e3b1872e995b 0xb3a659c06703e1 0x137266bc1870632) (w 0x1c4c64e4ce981fe 0x1c4e17382e5037a 0x3e1a64ec6610595 0x3406369859b0cc2))) (q (q (w 0x352e36b83490e51 0x38061d1806d07a9 0x1c46388864d1469 0x309251ac5e30b65) (w 0x2bec1af4c2581fe 0x18a48014e038062 0x28d62cd8a349c47 0x8921a2c0310689)) (q (w 0xc44f742258062 0x28fe0188a3e93df 0x29c23fbc0310fed 0xc45324a718062) (w 0x28de0188a3694cb 0x2c0253dc03114f5 0xc45944b018062 0x2e4e0188b929653)))) (q (q (q (w 0x276a131c03104c5 0xc45b549db8062 0x2b860188ae096d7 0x30025f4c03117d1) (w 0xc40094c018062 0x2dc60188b708027 0x305a571c03115c5 0xc400c4c178062)) (q (w 0x76018801c8033 0x33625e1c0311785 0xc46784cd98062 0x2f660188bd899e3) (w 0x33fa57dc03115f5 0xc44184cff8062 0x35de0188d769063 0x330252ac03114a9))) (q (q (w 0xc45c14cc18062 0x268e01889a29707 0x3b0271ec0311d0d 0xc47b54e458062) (w 0x3a1e0188f609cf7 0x2942539c03114e5 0x8c40cc40318062 0x372c05e81088333)) (q (w 0x2214680887894a3 0x3a6e0bf88751116 0x19fc32f82790d09 0x31663788c589d43) (w 0x2364417832918dd 0x3b063a08b929d4b 0x39d276cc01310c1 0x2dcc3f24efb8cc2))))) (q (q (q (q (w 0x303c584870c9ec3 0x96412a8bd69613 0xc863a783209ed7 0x39f44de83310aad) (w 0x7400c87e69ef7 0x1cdc4964f838026 0x18ac5844f878e72 0x3e5e1538e989613)) (q (w 0x29a27ccc3270689 0xc827d0c08f0c0e 0x6476c4fa58de2 0xa441a24fab803a) (w 0xf5a7d6c35f06ca 0x9ec0b8406b80d6 0x68c5cc8a7a9f73 0x3efe02483d69733))) (q (q (w 0x4400b817f1ec1 0x1e227b0c01b0302 0x1f2a7dcc76d1f72 0x268a7e2c013003a) (w 0x3f361b2835f0686 0xb1a740cc7f1d01 0x3f563848fcf8d56 0x13725f7c08f17dd)) (q (w 0x192c3954ff58746 0x3fd60838ff4a00f 0x55a804c6071b89 0x4444e6502d819a) (w 0x374073881a939b 0xc64ed8030a05f 0x4c00e8019003d 0x40d637784fea067)))) (q (q (q (w 0x40de24c86070d45 0x379a81cc6ef0d65 0x647e24de78572 0x40ee1a182249f8b) (w 0x71a81ec6510d05 0x3b14612903f84aa 0x410e0e98e4ea083 0xa743038e59206d)) (q (w 0x40de1a3903a9cb3 0x1f3a81dc6550e31 0x1241ea5045810a 0x3cea823c3a309ba) (w 0x3cee36d8e831616 0x2952824c231058d 0x1954340504b8e82 0x413e3bf87b0a09b))) (q (q (w 0x177220bc41707a5 0x2c2c2ec480f901e 0x11621a8044a0a3 0x3042829c53f109d) (w 0x33aa82ac023005a 0x8cc190505782d6 0x14cc5d9505984ba 0x416e01087509767)) (q (w 0xf4a82ec6650bb1 0x1934595505f8832 0x181439d86e8a0c3 0x29e653c8abea0c7) (w 0x3da2832c07b0fa1 0x318c82650678e96 0x41ae3668e48a0d3 0x1944836c1c10b8d)))))) (q (q (q (q (q (w 0x3ebe3188faea0df 0x72838c23f06c9 0x30fa839c5250a5a 0x96438c50758c96) (w 0x41e65d68deaa0ef 0x41ee2ad856111e9 0xfbc1f9844d0791 0x41fe33583c4a0fb)) (q (w 0xdca840c3a31e99 0x9840f04b07960e 0xb9a130c209040a 0x194c4de5083836a) (w 0x421e22c83eca10b 0x3062844c5ff0dcd 0x954628508b8622 0x404431e508d85ce))) (q (q (w 0x5c43b7878ca023 0x2fbc4f78fa0a11f 0xaf42bb4bef8932 0x3e8624786a4857b) (w 0x49c7cd81110f99 0x424e08682f4a123 0x425608681110f9d 0xd9284bcb011f59)) (q (w 0xa241b150999602 0x80a84bd0970696 0x1ba284dc17d02fe 0xe9c7a6509d8bfe) (w 0x70c79a43ab8756 0x3cec13782ee8387 0x3caa79ac1d31eea 0x65a795c9cd06ae)))) (q (q (q (w 0xc440ac4f3b9fb6 0x427e23b83d69fb7 0x1e6a4a5c18b1295 0x2e3a3cdc4db01f2) (w 0x17dc46a50a188ee 0x1cc52f50a3919a 0xbc43a68db094bf 0x429633185da8e9b)) (q (w 0x3e02853c23f0359 0x4144274f81810e 0x42ae03e88fca153 0xe3e1c781ab0b6d) (w 0x393a856c0610bb9 0x268c10350af856e 0x23c4ee50b193ba 0x19b42ec49dd90d2))) (q (q (w 0x23c53990b0a167 0x42de133887ca16b 0x1f3a828d0510bb9 0x42e600e80130032) (w 0x42ca852c3b32149 0x29ce369822514e6 0x42ce33086631879 0x42ee2f585ed1221)) (q (w 0x42aa79cc6db1e71 0x198c6f750ab810e 0xaac15490129bdf 0x36a285ec6af2027) (w 0x11ac2bf4da98bc6 0x42fe336887c88d7 0xb1a7f4c64f1fd1 0x39c54250c1830e))))) (q (q (q (w 0x430e03681f0950b 0x3252616c03d1859 0xac47534c958db2 0x42962f690a4a18b) (w 0x332a863c41b18d9 0x17b46f74ccb8db6 0x39ee36b8e7a9bdf 0x1da7e9c6dd1fa5)) (q (w 0x372c08440779b96 0x2639b80088213 0x3a1a85ac5f52169 0xdac7c84e878022) (w 0x380e39c8e029f23 0x3eba1b7c36f1425 0x18643164a138c32 0xeae1b583aa8c5b))) (q (q (w 0x29da7d7c61b1fd1 0x1b044254a778382 0x3fa600390409097 0xdba620c3a31881) (w 0xdac620436f8c3a 0x31060da8d9e86d7 0x3d32820c44d0bad 0x2362864c46f00e2)) (q (w 0x24f2865c913136e 0xbe2866c9130bfa 0x4082867c6b50d82 0x43241ea502188ae) (w 0x1e143df50c987a6 0x43467f2865e8f7f 0x1e22219c4330251 0x10d3844e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,140203907276969),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,9408663730893022838934),(28,8154397711225463095432),(29,98967322140813),(32,1613957),(34,72544293816364385661157509),(53,360328107061813255),(59,2656412220204165152772),(78,8117490733720443977873),(122,99515802632220),(132,1992383480595044417540),(150,4501419935184466468893),(168,1035950524204638342),(170,8117549263472565567628),(185,8560081978854747472005),(186,14765162579),(187,118210990080133),(188,1153054010859290829),(189,131399223705680),(203,10773348923201055662084),(204,10773389486384832880644),(214,810742502202318980),(215,1026915284316102788),(216,1026919682362613892),(217,1026919682631049348),(225,17614360195764928077432756408097587204),(226,262460819745340580137078677510),(227,10847144907794660253702),(228,10847144912193109417990),(230,15033868457),(237,819750800968704134),(238,62128782958640),(239,1035923583082487942),(240,1035927981531652230),(253,123615875086332472095555588),(262,222108194734179),(264,1806001728584532012),(268,69825297244231),(271,508960090515800137),(273,69824827506767),(274,102266259734690),(277,508966136889974829),(292,1067474069576982676),(299,30239925592079),(301,120960038019220),(304,70126183859670450447646854),(305,105015844151461),(315,17614360210620208143006427687684194308),(318,3959857188),(323,33853833920188962826453008),(350,6612318099878378303702498200322054),(352,4501446951832683716645),(357,9445881521099197178046),(361,1646725),(367,4501446951832817950743),(373,16711999713),(374,105014636109975),(375,104465886920854),(379,1107989974220185750),(387,88859811120683203371794438),(400,32038784983802034472189980),(418,140200551743650),(435,80273342496835),(436,1491011),(437,2150158273491089243907087965470759),(438,14765711541),(439,30226798351064124178899015),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(448,1459208065542299652),(449,1459221259950268420),(452,8560226111637156855941),(455,8560320698774204096645),(459,1026932878649892996),(466,463924642588180487),(469,262474421489161483201370275844),(470,12027736546106405347334),(471,12027736550504854511622),(479,122060220784775),(482,963883583378350214),(483,1035941177416278150),(484,1035945575865442438),(496,391858250309730311),(507,125908847091913),(510,15053020595190753755202),(512,923326993851793540),(514,14462814841979846115358),(515,932334193106534532),(517,7248248891),(518,986377388634980484),(519,1080924390957080656),(520,119860593524899),(523,418877101442646084),(534,1044961022799618212),(537,995409880348672136),(538,16108069005),(546,38387453479846891496267846),(548,136905708085417),(549,572019280922140745),(565,436900846203306001),(575,2271892347914856037619194541916176),(577,77380661380308926490812592),(599,1801492083522560018),(604,127008023060627),(625,69521167678161807717236870),(629,122060220711062),(632,1013428127551529110),(637,262472305979617089645590052891),(638,792726454290939941),(647,14698111124),(683,2555846082366163931527589801771038),(700,614061785242710221537623482400),(711,1153045214564843677),(716,218259904036963),(718,15436906723),(720,4501496501875354517541),(735,4501505510174121058354),(744,819750800968704151),(749,1071984270166769830),(751,125357748822163),(761,239579890281490208070785691933965449281580),(779,88255274414892394825711620),(784,6752310062980900307046),(785,8892371098750475092164),(786,1026941673467609245),(787,262474118076966323544475885574),(790,279807395833728110513388732462),(791,508966136688746544),(798,13429734148748914294828),(803,131957301805228),(804,130307430383788),(813,13503521126143398363182),(814,13503584177088541343790),(815,13503584176538181550126),(819,1107989974488637606),(824,1144046262788341966),(825,1080995317645164718),(826,1144046262788145326),(827,1144045712428351662),(880,74357424408490929240473734),(881,140754200355045),(893,9076816018191502762162),(894,139654822838458),(904,1000293939306824141793743487026),(905,8275537585286510760625446454632470),(917,1153061708313116862),(918,963869838073323654),(920,17114800353),(930,1751936540138848260),(931,12752126013),(932,1769950938648330244),(933,1787965337157812228),(934,633899657538379061644565561512),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,9224412492627606724791),(939,56630687752199),(941,3350797),(943,3252501),(945,77078097870495644843958422),(947,3350811),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(956,3285285),(959,3252519),(961,3350823),(962,1769972931565568044),(963,14352044320389790793794),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(969,9150666047628426797232),(973,55313042229327396019560530),(975,3252549),(976,3285317),(977,3318085),(980,3252551),(981,3318087),(982,14794766178158820032578),(983,14942340130748496445506),(984,14610298737421724516418),(985,1824007332880343058),(986,1787978535861379090),(987,224307217989731),(989,3318097),(990,136904097587350),(991,2150187981331801415933833607741446),(992,80273342496875),(996,508962288800735305),(997,756685010740740136),(998,1026900988382969956),(999,900800198816596040),(1000,1143994578694602878),(1006,1080944183911415920),(1009,963850593599782998),(1010,819735405523927094),(1011,1035908187637710950),(1014,657604719426961424),(1018,1108007568822427798),(1019,1040435979809554582),(1026,74357498236005667501957255),(1031,609136625549358436973267959942),(1036,1085481869137510536),(1037,1008886589873487968),(1044,414365254605529110),(1048,140203907260578),(1053,15369650309),(1054,80273342496798),(1061,1130504121851306078),(1065,40878466961410820634091620507504132230),(1067,14764515349),(1069,1008926177392558213),(1071,1085494515132055688),(1072,810728206269186100),(1074,8486470663287281696936),(1075,140752589652175),(1077,131957301944492),(1079,1212439),(1081,572010485164728352),(1083,4685909891720273322016),(1085,1212425),(1086,8781695141208258961583),(1088,1107986125593870486),(1089,69822476669742844266422359),(1092,22542538678277),(1097,486444288650321940),(1104,26391030702085),(1110,1031448572636463213),(1117,7181320242),(1121,10067443845),(1122,1031432077814431804),(1129,9408924972109151125670),(1134,486444289657053225),(1136,454900949786730537),(1138,1085494518890438791),(1139,14899929271),(1140,2150098844208105591415719610859524),(1141,4685981954812607651913),(1142,2150098844208105591415721020260358),(1143,1107986124788383891),(1144,631419243951127285784712102050),(1145,85771571437601),(1146,1117012568181407864),(1148,67627347927078),(1150,1116972980930379896),(1152,887309742778802308),(1158,62129655373895),(1166,69825297080351),(1173,572019281996005414),(1179,123315119627687931564097602),(1184,490917101146767368),(1189,21103644531929143198848045331077283846),(1191,1148555360645005502),(1193,69825297096763),(1197,463922444504809545),(1198,463924093772251215),(1199,8523595838),(1200,69825297047583),(1201,779213455781740692),(1202,69825297276990),(1203,140202833838288),(1204,108313439240333),(1205,12148162717),(1206,1148536116574019782),(1207,463909248217432086),(1208,463922444504735766),(1209,69825498374175),(1210,1148550411634647238),(1211,1071984270166614182),(1212,69826572509246),(1213,1153061708313116883),(1214,51682885394454),(1215,34088551882774),(1216,391847256133115935),(1217,1148539965200285846),(1218,8523579452),(1219,115462211010693),(1220,115462211281029),(1221,60480052568134),(1222,14765670581),(1223,12950091770787864870978),(1224,140202833854684),(1225,140754200109225),(1226,8707894651363880632489),(1227,1040449725517078678),(1228,572017632124526614),(1229,1153054008510218409),(1230,123709152665801),(1231,9999646748),(1232,135802303979668),(1233,102266461036706),(1234,140753663131817),(1235,1153054010859290825),(1236,30240126828564),(1237,136905774579798),(1238,92368976379944),(1239,109961162588212),(1240,1004356049392238624),(1241,100065557790772),(1242,16712007863),(1243,136902688039081),(1244,139647976980532),(1245,131951395471412),(1246,262470492037476332793191841836),(1247,17181909207),(1248,17181909175),(1249,896315842521899142),(1250,7933005284632488460420),(1251,10537320584),(1252,14765711508),(1253,1148522370866495638),(1254,104465886945415),(1255,140200014921878),(1256,55529901023268),(1257,1044947826982305928),(1258,9076843046387410083975),(1259,572010484829126688),(1260,855784546259771542),(1261,1148522920622260386),(1262,127554691555400),(1263,69825498669118),(1264,116010759012502),(1265,2089209),(1266,140752589553757),(1267,572019281996005438),(1268,1144019321397624999),(1269,8523422693281852891271),(1270,1144045712428294318),(1271,1153045213625245893),(1272,9224371956933029240979),(1273,140753663148201),(1274,4685896380919645986838),(1275,118207634505758),(1276,83021986971678),(1277,262474119626695511910847709250),(1278,77380144857964061660651685),(1279,1143997327339405366),(1280,1085478022457639048),(1281,67076383744029),(1282,67076719288349),(1283,32989040254996),(1284,30240126771220),(1285,454896551270359060),(1286,67076719345693),(1287,9076816019291618558130),(1288,112713432014996),(1289,34156176199688194714189870),(1290,13490110609),(1291,14832058428),(1292,125908175454341),(1293,135254830145686),(1294,454896551270432809),(1295,109408320004134),(1296,10537205893),(1297,1044961022799585444),(1298,29140413874205),(1299,6174507059),(1300,572010484829143110),(1301,508960090515644448),(1302,16711999689),(1303,2271904730338006202848682145497134),(1304,108307264643142),(1305,34088551882790),(1306,1085497268072390852),(1307,8855482116403384385732),(1308,454892702644117542),(1309,115461875466333),(1310,109406776270916),(1311,8855482116403384385669),(1312,62129185620016),(1313,508960089106333764),(1314,32989040255012),(1315,11990861078954968186946),(1316,62129185456164),(1317,12684574828),(1318,100617461989509),(1319,140202162643145),(1320,1992383480595245744132),(1321,90719708946482),(1322,1153054008040243357),(1323,1080989267109191734),(1324,633898146676441616215547707565),(1325,70126147096801536703266948),(1326,1148555905367113890),(1327,4169401049959085973521),(1328,30240126844950),(1329,508960090515300369),(1330,77380144857964065150337196),(1331,1080989268317151304),(1332,8892375602350102446216),(1333,67076383940677),(1334,1116993323036344440),(1335,103366375415972),(1336,69823804956922690162450582),(1337,631419546256495266526410383522),(1338,436899746289025041),(1339,56628540219439),(1340,508966138299514948),(1341,103915996954786),(1342,62129185718332),(1343,103366375415941),(1344,99517749108884),(1345,900799097895395409),(1346,990895282651799685),(1347,69825297104947),(1348,12751183921),(1349,905316437860999221),(1350,14093623317),(1351,756674562896617512),(1352,391851654179504150),(1353,1044961022799282309),(1354,1080933737073991735),(1355,69825498415133),(1356,47833453846550),(1357,50581561843732),(1358,83016819294246),(1359,29140413816852),(1360,572010485164728400),(1361,69825498357789),(1362,8892267487367984693388),(1363,125908846542981),(1364,69825498431519),(1365,120960373522453),(1366,9371909852130196578344),(1367,1126035161940942995),(1368,810701265616691252),(1369,67623992074260),(1370,16712007911),(1371,75264709141079201391853767),(1372,936835043887792261),(1373,1143995677668605968),(1374,436899747228540957),(1375,67077793423452),(1376,67077793030189),(1377,13490266260),(1378,423386198426705951),(1379,436896997308817439),(1380,67626274054214),(1381,810717758425063476),(1382,508960090515644445),(1383,572024230469419055),(1384,118210789040263),(1385,1013430876867518663),(1386,14430011540),(1387,8560329705973257527462),(1388,9445818464106941358256),(1389,4685936913317500280854),(1390,60480052420678),(1391,495452589698629654),(1392,1153025970359517329),(1393,1153061704957182097),(1394,572024230469492830),(1395,2150128559605231334346751075393563),(1396,16712122593),(1397,8117414164280441471121),(1398,631419243840446821342454792354),(1399,9445813961054250926224),(1400,16711950551),(1401,9076811512392852299974),(1402,1108009218089869510),(1403,118210789040275),(1404,135254360244374),(1405,9408852892523538170004),(1406,1148555359034204343),(1407,16711950519),(1408,103915527094429),(1409,1062975421308764229),(1410,60480052568102),(1411,74356280534697629862477956),(1412,815232903998644316),(1413,1144046262788087982),(1414,314470321470415540720478142508),(1415,56630419439654),(1416,110513066672275),(1417,136905708331209),(1418,8560329705973257527465),(1419,633902378359595187678180262094),(1420,495452588557656105),(1421,4685981958109665878057),(1422,1368199),(1423,572019281996062758),(1424,990891434696556676),(1425,12148162693),(1426,69824827285535),(1427,9408924972109419585698),(1428,1153022121733275805),(1429,67627347927110),(1430,12148162724),(1431,1153045214430601417),(1432,549494686050787357),(1433,140752589553759),(1434,8523726942),(1435,1153054010859307215),(1436,14429905059),(1437,1153054010859249871),(1438,1153045214363574429),(1439,140752588611665),(1440,74357424264358147099336872),(1441,13490167941),(1442,67077793423420),(1443,9076870067985174544455),(1444,9076838540034976899143),(1445,12818833502),(1446,77380661420841874503426226),(1447,70428452356703584127434902),(1448,1228933),(1449,115458654150789),(1450,14094073989),(1451,1720453),(1452,13154549853),(1453,120956212289669),(1454,16711999717),(1455,140754200436967),(1456,136905372786913),(1457,12617949362),(1458,508946894630821896),(1459,508946894631018513),(1460,140750240473255),(1461,1153054008375959714),(1462,1040435979809603759),(1463,3800452665382795665449),(1464,1153024870982107281),(1465,140200014921894),(1466,69824827342879),(1467,8855401035659521876039),(1468,14094467253),(1469,69826572509278),(1470,9371792768441194512558),(1471,108307264643080),(1472,14430011573),(1473,1148541612319850653),(1474,9408911461862038323366),(1475,9408911461862038347942),(1476,1013430327111630998),(1477,8523710556),(1478,8892371100950437871782),(1479,360328106927792145),(1480,17180385341),(1481,1153054008040399010),(1482,1153059509826412719),(1483,1040432131183132807),(1484,77379812776014699077902498),(1485,463918595878494230),(1486,1080963973643952151),(1487,495452589698654246),(1488,14610330271413866733609),(1489,9445881521099733713007),(1490,1108016912255041711),(1491,1107986125795221654),(1492,8560329696077853819015),(1493,1148541614467727510),(1494,117659959222405),(1495,100615380787239),(1496,572019282331623472),(1497,9408965512751395758175),(1498,140749770711190),(1499,508966136420106257),(1500,56631627399206),(1501,463926292795432998),(1502,140200014946454),(1503,633902378211985178799935684770),(1504,1153061707843035311),(1505,1148541615004549255),(1506,1121500773102297223),(1507,56631426015279),(1508,1482915),(1509,810717758291107892),(1510,103915929854108),(1511,77380661402830222021550246),(1512,9076870068535266418886),(1513,609136323133309965396133789758),(1514,2023557),(1515,8523726910),(1516,9408947495606255190178),(1517,68916889132202542184505492),(1518,6778396717),(1519,16712007895),(1520,53332622434333),(1521,574473093641759578005508784260),(1522,572004985123282975),(1523,125906229469331),(1524,9408663734191759048854),(1525,14094073925),(1526,92368977051688),(1527,1153054010859135145),(1528,8486403092793753395252),(1529,77380661380311127124476073),(1530,119989355976491107170304004),(1531,122407650373614628820762655),(1532,8855473082259450224692),(1533,70125113953013925757911172),(1534,950367834143244420),(1535,6778658893),(1536,9408924972107942928520),(1537,824251100920053800),(1538,824257697989820468),(1539,140754602557615),(1540,66496380738436621734060102),(1541,508962287257034793),(1542,609131486839339345114072236073),(1543,59380406648868),(1544,508960089106317320),(1545,70124191552745548490227780),(1546,2150190453584585897409895756611588),(1547,102266460979345),(1548,12617908287),(1549,123314603042287727034376258),(1550,463926290647785513),(1551,436899747496984607),(1552,454893802491289620),(1553,59379802398749),(1554,47832917008403),(1555,105011816611870),(1556,77078171589914098054824056),(1557,45633893752854),(1558,108313439338637),(1559,463924642386993193),(1560,572017632325591071),(1561,7674777890300112208007),(1562,1148536116574019785),(1563,120960373399685),(1564,896286152419237989),(1565,247725470047715335),(1566,1144034165945630846),(1567,130299712094288),(1568,752157768928649289),(1569,7584178256),(1570,3911173669917072728105),(1571,115461875015701),(1572,62129185767492),(1573,15369576595),(1574,876604),(1575,69826572492860),(1576,38085074311364760144543774),(1577,283752617799368712),(1578,140750106263615),(1579,876636),(1580,53881573171255),(1581,6174507067),(1582,6174498845),(1583,7248511027),(1584,508963389318750249),(1585,69827176046639),(1586,90712461066248),(1587,486444287844851717),(1588,463926292795170823),(1589,127008492937417),(1590,2804229396311583113222),(1591,103366375415956),(1592,7181475876),(1593,56629546868774),(1594,30239858483222),(1595,247725470584791078),(1596,1787970838340345860),(1597,6174416941),(1598,262470492037476336092465086468),(1599,56631425687559),(1600,56631627227183),(1601,59380540940324),(1602,463924644199129120),(1603,423386199232012307),(1604,77380661380308928101482672),(1605,59380540940356),(1606,55531578957860),(1607,8523702366),(1608,69826371149918),(1609,9445881516150925017278),(1610,1071983720276877513),(1611,9408924972110828986569),(1612,120960709066900),(1613,572024229395554336),(1614,9445881521099398504638),(1615,59380406452284),(1616,436892599463755784),(1617,108312969494662),(1618,13490110599),(1619,71335072983970160288530573),(1620,1026940575633997924),(1621,127008023060630),(1622,135252682399907),(1623,91812442480648),(1624,14966317118),(1625,75319768064038),(1626,118203875909655),(1627,819752446477123600),(1628,1144011620587798544),(1629,69826370846779),(1630,1008926177392558228),(1631,1157557605855379484),(1632,65894390187793823386845316),(1633,2271899778577775274351287710793772),(1634,15053047628335000698926),(1635,6174761020),(1636,77078097884011393944461478),(1637,8892375605650314944687),(1638,981902380337037398),(1639,436900846203641888),(1640,968389382095954055),(1641,936861435925414024),(1642,77078171670978891011383416),(1643,238715522013962260),(1644,9408947495607328972962),(1645,454903699236519941),(1646,56631627382820),(1647,12282405021),(1648,34088820334614),(1649,454892702778163205),(1650,1026936177184374916),(1651,463901001544704022),(1652,391858252256043027),(1653,572010485164277791),(1654,121502545199136),(1655,53332622442525),(1656,8412697197792869286036),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,436891499952111624),(1660,906210194089666827543604756526),(1661,77078245480477032680317118),(1662,8855446076609772716231),(1663,132503634845858),(1664,1148550411634647206),(1665,138000857333908),(1666,14832099436),(1667,1080983771162443888),(1668,118210990350469),(1669,7248511067),(1670,1040453574143320214),(1671,609136625549358428175966994566),(1672,594281344819589377503037358216),(1673,1044949476249747589),(1674,115461875736723),(1675,508966138030718993),(1676,508962289740021777),(1677,7564070402610823307400),(1678,1035897740867788830),(1679,139654822863034),(1680,4685981960860659916841),(1681,8523395679379461947524),(1682,77380661420849022000152751),(1683,906210194015744717419274641447),(1684,1144046262788169902),(1685,2990417),(1686,55531914502217),(1687,1108007568553951303),(1688,463914747386470468),(1689,463901001544548359),(1690,56631426162767),(1691,13490380935),(1692,14462814868921438027822),(1693,1107986125593673863),(1694,436893149621911583),(1695,1107986125593895081),(1696,140202431144134),(1697,77078097884011393944461510),(1698,6174695484),(1699,3800484190580187258921),(1700,122608969900183),(1701,1153061709118423223),(1702,436899747228549151),(1703,756658070088245288),(1704,905331838540906661),(1705,16712081640),(1706,16712081609),(1707,62871669684270893469147278),(1708,100616454529047),(1709,1114245),(1710,1153045214564835529),(1711,572019282331623504),(1712,1228947),(1713,824251099779203112),(1714,122607224676495),(1715,62129789771824),(1716,7416347802642181816360),(1717,13490364549),(1718,122601385640006),(1719,14832099388),(1720,1540277),(1721,12147826821),(1722,14429905044),(1723,1148550411634221218),(1724,1035941177416278153),(1725,140754199945384),(1726,7268773850052505419816),(1727,91816133935174),(1728,1108007568553951415),(1729,69825498177565),(1730,9933299845),(1731,8117454704923425013893),(1732,7785431311700773118084),(1733,1035950523265114246),(1734,74357424376962982666748038),(1735,6198763614035793461288),(1736,3800452665381587591190),(1737,1049447026616762533),(1738,1212551),(1739,13221658757),(1740,8412530547011919970436),(1741,104466222522513),(1742,436899747228942367),(1743,463922444504735782),(1744,6752080344761731047497),(1745,8892375604550803300525),(1746,69826572492892),(1747,436896997979717663),(1748,1085497268072390820),(1749,82473305383045),(1750,86321730297989),(1751,815243901531111464),(1752,74357424264358147099312296),(1753,508966138030923824),(1754,136905171460325),(1755,62129320009796),(1756,14765670469),(1757,14765711556),(1758,33539064520742),(1759,90716957876316),(1760,125908847050953),(1761,1035925232349929606),(1762,77380144848956865694474416),(1763,1049450876786745509),(1764,1153054010859307209),(1765,67),(1766,936859236700815493),(1767,14429610120),(1768,9224480049372071608498),(1769,14765670533),(1770,11342684293),(1771,887312492832915590),(1772,1108007568822427783),(1773,140200014823574),(1774,9445881516150320775343),(1775,110512261218452),(1776,1108001519562055830),(1777,9445818456959444811977),(1778,120959769223301),(1779,1040432130579153043),(1780,136904567234743),(1781,13221675141),(1782,13490266262),(1783,9076883578784056991945),(1784,9408884439714182586569),(1785,495452590436966473),(1786,9445881521099398504670),(1787,508950742586228783),(1788,123709958094929),(1789,1013430876867518665),(1790,328789163828887569),(1791,16712122609),(1792,391853304319385607),(1793,9408852890874270728340),(1794,14429905032),(1795,9445881514501254799550),(1796,9445881516150522241214),(1797,8523301078498788278405),(1798,125908175888532),(1799,463926291520200745),(1800,1040449725517054102),(1801,423386197419933718),(1802,1031434826593501244),(1803,77078097838972647616594086),(1804,1144046262788145329),(1805,105007051849750),(1806,1108003719927685270),(1807,495452590638293065),(1808,572024229395415071),(1809,1031448572636012581),(1810,14094540948),(1811,1148544913002610895),(1812,140752589668509),(1813,16712007905),(1814,123708817047700),(1815,135254830145734),(1816,1108007568553951367),(1817,136904097587335),(1818,553998286080999485),(1819,1108003719927357575),(1820,6308945987),(1821,572019281995948063),(1822,1013429776953188487),(1823,1031432070834331698),(1824,81917643235378),(1825,7342533810797765787782),(1826,77077913376038260336623788),(1827,8560329692229227577479),(1828,136905708331177),(1829,125906632220841),(1830,123709152272532),(1831,1040435979809603750),(1832,1013431976714674377),(1833,132506252443856),(1834,125908846977172),(1835,125908846977205),(1836,5192893615155299808382027507990697),(1837,118209647952019),(1838,14765162643),(1839,1044928033289470087),(1840,10846928735012546469897),(1841,10067542025),(1842,132506252288157),(1843,1153061706366836926),(1844,125907571474579),(1845,69826572509251),(1846,121502545084448),(1847,14765711517),(1848,81917643251765),(1849,5571511255235857735735),(1850,9408911461862038323398),(1851,589329584920792349826102902918),(1852,20272877106370138091793196425368715270),(1853,77078245444448234050519202),(1854,2576128490155799620174094440783916),(1855,71335183677961894102401192),(1856,88859848212345678522023959),(1857,1040457421293019305),(1858,549501282114150470),(1859,837764648178663557),(1860,423386197889835030),(1861,1080985420429500528),(1862,16577495187),(1863,67076383744045),(1864,436900845800644625),(1865,8449626711987856973988),(1866,1008928926910300366),(1867,50581092057133),(1868,391858251249369095),(1869,734156016010969188),(1870,62129185767460),(1871,1044935730206638215),(1872,906210194089666827543739220009),(1873,572010484829143062),(1874,9371761222349322895388),(1875,125906229543045),(1876,13490364585),(1877,1108003719927611575),(1878,945863686035488895),(1879,1148518522441580679),(1880,1144032512986611838),(1881,12282405028),(1882,8117513257767505510534),(1883,62129185718308),(1884,127005875388591),(1885,118209782136967),(1886,631424986976139899957829845014),(1887,116010624778388),(1888,1085491217536819362),(1889,125908511432852),(1890,47832447107091),(1891,490936345016475718),(1892,1153061708312854623),(1893,1153061705090981983),(1894,1044962122512236653),(1895,17114800343),(1896,572019281996030039),(1897,69826371133527),(1898,53331682918429),(1899,81920126591028),(1900,65894058146388948185825332),(1901,11342610565),(1902,831924723608170158329017245737),(1903,12147892357),(1904,14429888659),(1905,1026920232789540996),(1906,1080973868241920017),(1907,463918595744276548),(1908,436899746758762513),(1909,53331213131793),(1910,887298196967145604),(1911,3800466176181677580310),(1912,139652338819167),(1913,59380137951261),(1914,76774685215916594054111254),(1915,9372062948129247780895),(1916,702640713217318928),(1917,9408924972660920434886),(1918,846773495492517975),(1919,436900847075713041),(1920,74961886858864553395560470),(1921,1144031959606591520),(1922,8264965586775809491040),(1923,68917036323302428853739558),(1924,109963310866579),(1925,62129185521700),(1926,9371954848543380267039),(1927,963856088674574422),(1928,981897982155816976),(1929,53332421533776),(1930,62127776063527),(1931,1148544910854865065),(1932,122060220211335),(1933,1040455223679312073),(1934,572004985123160095),(1935,69826371084375),(1936,2576128491667288936085707345477676),(1937,124809335308436),(1938,53332622811168),(1939,17614238560735380151456110419145769004),(1940,136904567087273),(1941,1157552659865346183),(1942,147019596829555599771721415410340885545004),(1943,1116979029250982008),(1944,252559716987521837668862312452),(1945,1144037465621504206),(1946,76775645023141753464889494),(1947,423386199231815687),(1948,8781695141205171814550),(1949,262473513614020486333089488900),(1950,8412679160296561352741),(1951,792726454291169425),(1952,792726454156722215),(1953,8892402627796626940069),(1954,2028404386586195586886435954900998),(1955,508967237542551600),(1956,136905774579814),(1957,1008926177124515936),(1958,262470492037476332790507159556),(1959,436896997912944708),(1960,572013781216305199),(1961,454892702778335252),(1962,8154384229017440518280),(1963,122060220301447),(1964,1108003718585311410),(1965,118211661512887),(1966,262472305979671133941301526556),(1967,549710364806472495737670254724),(1968,17114095670),(1969,1144013267573112852),(1970,572024230469533775),(1971,572004986935435337),(1972,119687567288493311217205314),(1973,8523210791),(1974,14765596805),(1975,990906280721301637),(1976,454892702644117512),(1977,9076870067985174806567),(1978,1071983720276615337),(1979,549493036447842323),(1980,1010191112170186332089059213378),(1981,144295676237479092629783422816950273032236),(1982,77380144857966263972266129),(1983,81917307691044),(1984,110511455912069),(1985,1035947774888738918),(1986,119989097627488584571437060),(1987,141304357847136),(1988,963883583378350217),(1989,9076766473643772338238),(1990,8707903660214080315556),(1991,1062975421308764293),(1992,262474119257666047147497807878),(1993,1108003718115508390),(1994,463904850171043881),(1995,391858251249393671),(1996,1148522921024987298),(1997,1204360),(1998,1499283),(1999,2435096330065307287556),(2000,77380144848956864352297136),(2001,572019281996062768),(2002,37178379937641641206448156),(2003,328789163828871185),(2004,571987391796207638),(2005,981897982156111924),(2006,1153061704957239458),(2007,279808000370424893023302664236),(2008,140752589668433),(2009,463901001746030614),(2010,140754200338633),(2011,127008492937366),(2012,8032114009533614246626035360841756),(2013,3800484172986658979881),(2014,572019281996029983),(2015,360328107061862407),(2016,8412661164046370095272),(2017,13490094225),(2018,981897982156013608),(2019,8412706204991989809284),(2020,1114135),(2021,1026921332502495364),(2022,1153024870982164642),(2023,67623992074276),(2024,572008833883758630),(2025,999917327058518166),(2026,50581561843748),(2027,55531914371117),(2028,2150190453584401461496005454520324),(2029,990878239617548349),(2030,3800452665382795665439),(2031,118210252169382),(2032,4685936917165052977193),(2033,609136020496080757307890385044),(2034,1652879341253935148),(2035,90713736257586),(2036,10847144930335655264275),(2037,2576140873485902440565880637571116),(2038,486445391383273513),(2039,508963389520125993),(2040,8523710524),(2041,17181909223),(2042,391858252457369607),(2043,495452590168531017),(2044,1008927827197264021),(2045,454917443333464069),(2046,1286294),(2047,10067517575),(2048,1035941177416278159),(2049,1062975421309026341),(2050,53332622925904),(2051,1153061707239112815),(2052,77380144848953015792959657),(2053,83019436843090),(2054,572024229798355023),(2055,572013783632502857),(2056,277331515939669825596911108140),(2057,17614360274996717775015836556793815044),(2058,4058770141607484596265),(2059,17613609726801645310645872814238875652),(2060,7248535643),(2061,7248240693),(2062,2190762707686417882119095995187244),(2063,119688342123810798424244268),(2064,1076477972109123735),(2065,62129789599789),(2066,119989097659022580941733892),(2067,262474118076930293647676858374),(2068,67077793497165),(2069,20273019120384028198309662186038214700),(2070,8117414155483945795731),(2071,1008892638194090080),(2072,508946893221715985),(2073,981897982155915292),(2074,423388948615282714),(2075,105015642783906),(2076,53882177339442),(2077,572024230469156911),(2078,508963388110798895),(2079,10847144917140509089798),(2080,74357719601440902302277839),(2081,1040435979809603753),(2082,7379458818094390100040),(2083,391858252457476103),(2084,490925348289396781),(2085,1085491217536663709),(2086,572019282331172911),(2087,10884056434532395089986),(2088,628947897750361596845895303334),(2089,1116958684795887703),(2090,508960089105932293),(2091,572010485164269597),(2092,274855635860932423614562992156),(2093,1824030971037630470),(2094,74357830281905344559308966),(2095,490934695480574020),(2096,572024780225306694),(2097,136905372737705),(2098,9371707178055021658238),(2099,2150175607069896720337864199553028),(2100,572024230469533743),(2101,16711999657),(2102,495452590436704303),(2103,508963389318815791),(2104,140749300932773),(2105,1013431426018943123),(2106,131407545245776),(2107,572024227046481959),(2108,117660966109317),(2109,9408956494009484279928),(2110,70126184003803232857030790),(2111,77077839584549018143350918),(2112,17614096576439607659686152916426702852),(2113,91812912316438),(2114,21103786620225480697436294949256937516),(2115,7674777890300112265352),(2116,136905708314793),(2117,11811676221),(2118,2555846072391271383468504592400406),(2119,262460819450183661710485979152),(2120,1026921329482301540),(2121,1107986125593821331),(2122,900820540922560584),(2123,1153061703682113693),(2124,1153018273308360861),(2125,127555161366691),(2126,140754200338601),(2127,436889300727111688),(2128,436889300593090577),(2129,9187527987483609169974),(2130,1085494517682479270),(2131,851279296895164548),(2132,1116958684124471319),(2133,1117003218305491064),(2134,74357498236005667501695111),(2135,1040435980078080166),(2136,1044937379474096264),(2137,8892407130847169839230),(2138,1040442027324833961),(2139,8560329707621518287023),(2140,981897982156275784),(2141,1085495618804056136),(2142,2150190454793806905467598824349700),(2143,9408884439714383716527),(2144,270245118056177705),(2145,328789163828887559),(2146,125906363785349),(2147,3431418694817707868166),(2148,153825243944818340661019213899207897399302),(2149,9372067478668856328246),(2150,9372067513853228646472),(2151,1130507972356915350),(2152,311994441502579288907440308268),(2153,1783520567308533806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c5e1801d1db1 0x56286ac5611db3 0x1b14179496992d2 0xeec1b950d78d6e) (w 0x222c3308b84a1b3 0x29ca5c2c17f0306 0x276c72786c5056e 0x156c6834a7383a6)) (q (w 0x72602581c8a1b7 0x2a4c86ec03f0999 0x21dc2bf50df872a 0x43860eb822490ef) (w 0x438e476832f2075 0x288a872c18b060d 0x1a12873c59b0bce 0x3e32874c2310452))) (q (q (w 0x11342f04f8d8b36 0x1b6c4294d299a52 0x694549485383a6 0xdcc58a50eb8b36) (w 0x1bcc27f4b1586ee 0x1e32876c5470956 0x2742877c3130632 0x27460ca8ce306fe)) (q (w 0x2fd425587c90f61 0x10941cb47c989b6 0x43ce15482c8a1e3 0xcbc2f086c51c9d) (w 0x26644b283990c96 0x43d636d84db09be 0x25943258b4709b1 0x38c47e4b478e3a)))) (q (q (q (w 0xb9c02984dea1ef 0x11442f050f9820e 0x43f625484daa1f7 0xdc287fc0f921e9) (w 0xe442088019003a 0xde44705101872a 0xf5c1bd9080a207 0x1e741c1508187b2)) (q (w 0x6340c38004a20b 0x44263368ebca20f 0xb741b482a7220d 0x442e1978980a20f) (w 0x420a886c9f10039 0x100c2b35083854e 0x11e4035510f87fe 0x444625584da80d7))) (q (q (w 0x372c7cf51138a8e 0x1a0c31a901e9f3f 0x1ec45d0846f0d0a 0x1d2c0818bf48c6b) (w 0x3e7c01582c6a03f 0x445e0118f9ea22b 0x136a643c4ad190d 0x44667cf8a51095a)) (q (w 0xce488dc1b71465 0x379e0868de6a23b 0x447e07080ef1035 0x1e3a890ca0711ad) (w 0x3094643871304aa 0x252c25680ff1d8a 0x281c11782a71842 0x41c61d47139352))))) (q (q (q (q (w 0x1c4e15387131877 0xb9438d84d30e21 0x1d4419986f51976 0x1c461538c3b1296) (w 0x6344708857059d 0x33163c78cc490af 0x1fda891c2ed06b9 0x3643a85125a06e)) (q (w 0x414421512781ae 0x44ae4c08842a253 0x2c0a877d12721dd 0xa9c50e4b038c52) (w 0x44b625984c6a24f 0x3f02897ca1d1275 0x338a7e0c6b90d76 0xaac6364ce381b2))) (q (q (w 0x3843ee4c6d859e 0x43e419b9026a263 0x3b267648d9ea267 0xf1289ac3791915) (w 0x2e142f085ed08aa 0x44de00b817f0306 0x2442500c08f1401 0x1b1c178513992e2)) (q (w 0x4146c8513b8d72 0x44f635684d89b23 0x137c6c883a11129 0x1cc1eb513f820a) (w 0x84c10b8350a283 0x104425986c8a287 0x21128a2c1810306 0x93c143514797ca)))) (q (q (q (w 0x452e1bc88dca293 0x27d28a6c55b1be9 0x2c9446549f5820a 0xd2c703514f9086) (w 0x3b2e7658adea2a3 0x45428a9c3710989 0x2c94426466f8cde 0x3d362558f4ca2a3)) (q (w 0x32ca2c4c48d0b11 0x10441ba4cb384ea 0x455e199878ca2ab 0x20d28accb25108d) (w 0x2c94422515b964a 0x11b428d8580a2bb 0x457e2a888428a37 0x20d28b0cf6d1f95))) (q (q (w 0x45962bd916382d6 0x459e417816b10a1 0x45a605a82451aad 0x20548b5c16b106d) (w 0x7cc0e481eaa2db 0x459629991648393 0x15ea8b7c0a71aad 0x3e7a8b1d1631a9e)) (q (w 0x2341f65171990e 0x2dfe23a8b7ea2e7 0x1e6e57286a90f35 0x256a805c4a92015) (w 0x31528bacae50d52 0x6f44954c5584ea 0x45de07884ca9257 0x407a8bcc66b1139)))))) (q (q (q (q (q (w 0x238280fcbf501fa 0x31b60c68a1d18da 0x7ea8bdc079023d 0x262a0fdce39190e) (w 0x25428bec64f074e 0x14f443b517f991e 0x1c5c12e865a90ef 0x460e35489652303)) (q (w 0x136426d80511f21 0x3e4607584cc80a3 0x7cc183827f1cf9 0x1d4c0388c11005e) (w 0xff48ba84ad12ca 0x184a183c7af0f02 0x6142dc85bb0b36 0x1a140f983790c52))) (q (q (w 0xf2c1418073171e 0x25963a2879c8c27 0xe843568e8109bd 0x1e43e8518592b6) (w 0x5fc5008868a30f 0x1fb414d8200a313 0x2214434847b011e 0x4400b817d02fe)) (q (w 0x514503518b8036 0x3bc89841458292 0x445688a8a068293 0x3e7a3e4c39b0f91) (w 0x33408d5055a0aa 0x23c30083f2819b 0x3cfc3f651318716 0x4400b817d02fe)))) (q (q (q (w 0x24042664f3f8036 0x3e1607f8f84a31b 0x463e30d8e1f127d 0x103e30c861b081d) (w 0x2eec3c582591a71 0xe0a69cd18f1c3e 0x463e1eb83d3004e 0x46468c7879f1ed1)) (q (w 0x1d643a484ad19d1 0xf4c1eb802700ea 0x1d66e583a10eae 0xfba3acc2a72229) (w 0x23c625838b21b2 0x33a6873817d21d6 0x42ba86cc01306e9 0x3d4a1a1d0b10686))) (q (q (w 0x3bc52d50af81aa 0x232c7868842a1d7 0x30ae6158b9a9e1b 0x419288ac5331589) (w 0x41965a8812701c2 0x1caa735ce6b11ed 0x445632585c3222a 0x464e56f82e10b95)) (q (w 0x436a8cac6a71be5 0x1f2426f50db8ac2 0x465e05e8f9e8f93 0x46667a990ef1439) (w 0x45d28cdcd471279 0x27d442751758a7a 0x46764cf812893eb 0x35f60948d951af9))))) (q (q (q (q (w 0x467e37a83330e35 0x13a28d0c115132d 0x296411251a38abe 0x1bdc37c8ccb0bae) (w 0x19846bb82cb0d7a 0x31c2165c3490e6e 0x103a37cc935031a 0x230a49ac94908ea)) (q (w 0x186c2e248c3810e 0x24d44854a598c3a 0x2f463318bd098e3 0x469641b8b251161) (w 0x405a8d3ca130e0d 0x1bc45199017836e 0x1ec428b8f9ea353 0xc028d5cdcb0e96))) (q (q (w 0x441c163412b8256 0x43ac26251ad854e 0x108404950eb899a 0x108608a82f88127) (w 0x44f28d7c41d0c79 0x2da289ecd35087a 0xe6c8404b6984d2 0x60c364508187ae)) (q (w 0x156c6a551b18302 0x15741d884e8a367 0x17840bf90e0a36b 0x330431150e18b36) (w 0x4c6838f8306e2 0x3aaa7c1c019003a 0x641e34eab8dba 0x1b548d151b7889a)))) (q (q (q (w 0x46e618f8c50a347 0x16ee1c586010b75 0x46ee33583bd1ce9 0x46f6319862b1e89) (w 0x1b342cd85e50bad 0x13242818530a37f 0x23445751c1899a 0x19468051c38fe2)) (q (w 0x14a426251c592ea 0x43028e4d101238f 0x1b1c71250c18636 0x5be0b78ceea397) (w 0x136a88cd1712231 0x1e2427c859905be 0x467c329825d1426 0x1bb459a895f15ca))) (q (q (w 0x134c17242df8c66 0x16643c682ad18b2 0x1ec43d7903b12f2 0xb7c2a684f71cfa) (w 0xb7e319841f0dda 0x13a227cc51507f9 0x1c128cfc37306ea 0x184a7d2c70d1f4a)) (q (w 0x17942db461388f2 0x29741828b4ca39b 0xd8c1af8239044a 0x29525a6c3491782) (w 0xadc67f4bc18e7a 0x47466d88363239f 0x1c248e9c6ef1425 0x474a8eac51d18ba))))))) (q (q (q (q (q (q (w 0x3ebc33f51d38de2 0x4766580835ea3af 0x26f28edc73d1381 0x21458a51dd9a5a) (w 0x379c0e982051d3e 0x1b0c80182ce962b 0x18a472a8dc101aa 0xe2c38487070a26)) (q (w 0x5fc0c185dc9d3f 0x477e43686d9076e 0x47862b285631f55 0x10428f1c105106d) (w 0xa7484d51e58a4a 0x221432687e6a137 0x6c10a9189216a 0xf2c11080170022))) (q (q (w 0x172c3258ec8a3cf 0x14b48f24ec98742 0x47a68808396a3cb 0x60c0bf8017101d) (w 0x12ac27b84d8901f 0x105e20d8416a3d7 0x19f6315867d231d 0x15528f6cb2d10b1)) (q (w 0x1bdc8a24555931e 0x1334289870c931f 0x60c0be85b4a28b 0x1bb43778d38a3df) (w 0x362c2774d398b7a 0x12c436e811511ce 0xde42d191449b17 0x34c669a8d30a28b)))) (q (q (q (w 0x104269ace25072d 0x39428f8c5630aca 0x11044de51f38a5a 0x5f42fc8a22a3eb) (w 0x2a7c00f51f78306 0x47ee18e801ea3f3 0x6c06a80eb23f1 0x1fb28fcc0170022)) (q (w 0x6c033808b16ca 0x21a28fec0170022 0x215456f83a11bbe 0xcbc0de911523f2) (w 0x4144c087d105ce 0xb74436811b164a 0x5c00d8011054e 0x30745618854a22b))) (q (q (w 0x6c4348ec30f9a 0x3b528ffc0170022 0x2fac8fe4ed588ea 0x2cec3704beb8962) (w 0x34ba370c6d50abe 0x11dc74883d70a66 0x2fac3ee86e110e2 0x4a4033808b0fda)) (q (w 0x16f400b80110036 0x1b861e586d50962 0x3ff45d5850b1979 0x192c07c872b0e4e) (w 0x3e5460682e7065e 0x6c37087cb037a 0x12c415380170022 0xa9c8fc86d523fe))))) (q (q (q (q (w 0x11342c846e1a22a 0x15142758871078e 0x5c1e589610a66 0x30346f68868981b) (w 0x3e54172885501f2 0x4454370888b0676 0x47fa370c2a70b7a 0x4a2606c2a723f2)) (q (w 0x57c5154beb97d6 0x6f41738f9502ce 0x22148fc8beb0f96 0xa9c39c873710e2) (w 0x6c00886e1181a 0x25e44424beb802e 0x25842a288710e82 0x1b845f5888b0676))) (q (q (w 0x4456509867e97d7 0x25c42e184ab2316 0x215429f8ac509b6 0x1cdc0de8871110a) (w 0xb9c19883370e72 0x2c9408289810fa2 0x218c3708beb10da 0x6c0088833054e)) (q (w 0x58c2c04beb802e 0x479c618518b8aee 0x15147e881bd10aa 0x12042084c318676) (w 0x16342c885230a52 0x2cbe2948b2e9fa3 0x3f442b0855b0822 0x1ccc3724fd18e72)))) (q (q (q (w 0xcbc5ba883ca3cf 0x3d844458cad23f3 0x5c3f28b3910da 0x47ea8fec0110036) (w 0x10742648c6d01d6 0x383c2d38c6906f2 0x6c00887cb031a 0x20ca8ffc597002e)) (q (w 0x46244428b7b0aa2 0x47f435c83cb23fe 0x443f28b3910da 0x3d8444580170036) (w 0x370443585b8a3ff 0x47fc43a91f70716 0x5f410a91fd0d72 0x356456f486b8306))) (q (q (w 0x47e26acc64d12f2 0x47e600b80110036 0x3e44b885511079 0x21ac3e791f905de) (w 0x3d844458b3910da 0x4400d8beb0fca 0x21625f5c17f002e 0xc446a251fd9792)) (q (w 0x6045f591eca3ff 0x30c44194beb82fa 0x30c643491fd10d6 0x21b41d38ac51065) (w 0x20ca606cbeb181a 0x47f45f58c0d0a86 0x6c61887d11ec2 0x15da606c011002e)))))) (q (q (q (q (q (w 0x193c34145438a86 0x80413a829d110a 0xd8a618c17f02fa 0x193c3ee87370542) (w 0x3e5458c87ed065e 0x19c61887cb00e6 0x5c008801b07ae 0x2fac606839d08ca)) (q (w 0x5f40c091ed1ec2 0x1714353900c9863 0x222c32b8c0d073a 0x13aa2e2cbeb1862) (w 0x15342a987e313f2 0x5c008801b0a66 0x171c2208c90981b 0x30c632b81bd1632))) (q (q (w 0x45f4648ce7305c9 0x180444280f90f9a 0x21544ee91891bda 0x47f443582a71862) (w 0x6c008886917d6 0x3f443e8486b802e 0x1714438886910d6 0x21ae00b801b0022)) (q (w 0x2cb443086e11065 0x5f40c08f610e72 0x6c00885c510e2 0x153459a45c5802e) (w 0x195c6068b348dc3 0xf2c1e385c51116 0x10e42de801710d6 0x157c2c845c597d6)))) (q (q (q (w 0x3d416c486b8e72 0x5f421640f590b2 0x10b62da86470306 0x20ca4eec53f1065) (w 0x1b742104beb8a8a 0x16e2210c17f0302 0x45d44454c0d987e 0x6c7278b730fce)) (q (w 0x5fc00b80110302 0x2d2a210c42110da 0x20f41a4888b0a8a 0x4400d80170842) (w 0x5c008801b0fca 0x30c60bd85e08843 0x1f2643f88630f91 0x1f24356837f1891))) (q (q (w 0x85421647c989b6 0x3a82216c18302fa 0x1c418383d91606 0x1f7c21685e90f96) (w 0x14643d887af17ea 0x137c2bb839b0746 0x25c426d88790956 0x218c0c1817d0cf2)) (q (w 0x6c008847510fe 0xc1e3e48875002e 0x2182216c31d1815 0x1f343e586251842) (w 0x1f2600b80110036 0x218405689d12101 0x9d43e481cd1e7e 0x218c3e6862b0d0a))))) (q (q (q (q (w 0x5c00d801110fe 0xa9c38086b28f93 0x218426a836f140e 0x1f242cf896b1812) (w 0x1454408905501d6 0x15dc289851d0a32 0xc1c08380ff1456 0x5c00881810036)) (q (w 0xc1e21084750ada 0x21840758145003d 0x15dc289836d098e 0x12c421084751456) (w 0x6c00883070fc6 0x28c42dc4145802e 0x27740a243078732 0x406c5c088588f93))) (q (q (w 0xf4c1bc837b137a 0x12c436a84e90732 0x2fac44587c90fc6 0x19fc5ee844704a6) (w 0x1f3431590190d0a 0x218c00b80110036 0x514299847510fe 0x26f480d80f48f93)) (q (w 0x1c14188851d0a32 0x5f400b81810e0e 0xf4a07ac87f10c6 0x18a42dc83791a5e) (w 0x12c4299818302fa 0x5c00d80110fc6 0x1c1c11580f493a3 0x1bac0a2847513a2)))) (q (q (q (w 0x443f184b12362 0x3d63e480170036 0x10e422391011819 0x20ca115c18302fa) (w 0x1bdc11580f50a72 0x1f8c36a84b12362 0x1f2400b801b0022 0x19fa07ac475028a)) (q (w 0x3d44e8868504a6 0x1f8c36a814508ea 0x1f2400b801b0022 0x8ae88085b881eb) (w 0x274633f866b0c52 0x263e2048403131d 0x60c0be864b13a1 0x5144ee80f493a3))) (q (q (w 0xccc19c911481eb 0x6c3f3864d17ae 0x222c43180170022 0x191c18385e093bb) (w 0x1bf420484030cea 0x12c44ee86d92362 0x14dc29e85410fc6 0x19e43e480f51116)) (q (w 0x5c008801b042a 0x86c0c1817f02fa 0x51421084750442 0x5161998cba81eb) (w 0xde410dc5131f21 0x1f2c0c688dd181e 0x8542e28879216a 0x6c00b80110442)))))))) (q (q (q (q (q (q (q (w 0x5f487343078c56 0xc7418388108843 0x5f418882db10c2 0x21e421087cd01aa) (w 0x6c07a88690b8a 0x47b2183c0170022 0x10843e683071816 0x171443c90b50f96)) (q (w 0x8840be8181042a 0x6c00880f510d2 0x14546854307802e 0x1f2645687048dfb) (w 0x10862e2842110f1 0x277607a886910ea 0x42d43e5889323d9 0x6c10a85c510f2))) (q (q (w 0x5f400b80110302 0xc1c4ee862b0442 0x264a07ac0f510d2 0x14ac26643078e7e) (w 0x28c619d8f9493bb 0x1632581c55d1c5d 0x393a5f5c5590a46 0x30368fc817f0302)) (q (w 0x6c008888b0fca 0xe846ac4c3f802e 0xb7c3f28c3f0fce 0x18a42dc838b0f9e) (w 0x2d14384870710ea 0x218c0c1817f02fa 0x4444586ed10fe 0x222a61fc0170036)))) (q (q (q (w 0x2c944194c0d981a 0x222c6068cbb8fca 0x21e4008801b002e 0x318c6fc8682981b) (w 0x2dec81485331e42 0x20442958c0d0c9a 0x30fc18d831d062a 0x21fc431888b0dda)) (q (w 0x2f2443080f510e2 0x204600b801b0022 0x18ac43a898f13a1 0x148c20848638cfe) (w 0x15842c848758a52 0x1ce44b3887510ff 0x5fc22690fa931f 0x192c43149d18306))) (q (q (w 0x118c4e883c50bc2 0x171443c86d3131e 0x21c40c1817f1fa2 0x204400b84cf01ea) (w 0x16344e888748307 0x1ce42e2886b10f2 0x3d443886d50abe 0x6c00881830fc6)) (q (w 0xcec17240f5802e 0x3e43f28811854e 0x218e41e8a1b11ce 0x263e29989611079) (w 0x1b6459c87e510c6 0x2f2443085c510f2 0x3d444581830fc6 0x3d600b801b0022))))) (q (q (q (q (w 0x18a421a8fdb0e0d 0x10d631887048307 0x4544fc833b0fc9 0xcec41e4863899e) (w 0xdcc27786dd0fca 0x274643180f506ea 0x286e1588a7b05a9 0x1aac17280f909d5)) (q (w 0xdcc36e87e50e32 0x3d432689e70a66 0x30364e886d90fce 0x3d46068cb1233d) (w 0x45cc3f649d193a2 0x118c23a847b2172 0x101c1b98371081a 0x40ca606c0f50802))) (q (q (w 0x5ac61fc4cd01d6 0xdc42bb857f0a26 0x3d2c606883d0a66 0x101c4e887d10abe) (w 0x13a407a840d0802 0x1b5407a837506e6 0x3a7a4e8c9d10fa2 0x3ac00f831d1566)) (q (w 0x2d62559ce0d01aa 0x6344498c0f01aa 0xdc455987cd0c56 0x1a12559c0f506ea) (w 0x2acc85c4b598506 0x3d42008407081a 0xc6c0c98fce9567 0x147c7d74c0d9582)))) (q (q (q (w 0x1c3433f81930dde 0x18ac641901b168a 0xdd48a94d0b863a 0x10347fc4d2f81ea) (w 0x39ce69780f50802 0x118c3008d0b0f99 0x7c04783ed07de 0xd9c2648e730a56)) (q (w 0x42e41ba837306e2 0x101c6978ab30f96 0x342e07a840d0802 0x1f9c2fa808f07dd) (w 0x42e41b983711a16 0x3d42008407081a 0x2de2559cab30f96 0x218407a837506e2))) (q (q (w 0x6d458f4ab39566 0xc7c83489bc963f 0x342e28f8517062e 0x71e1cd904f038d) (w 0x17842eb81d30c29 0x12ac80c84d88c2b 0x144c28b8c3e9ce7 0x14ac8fd8860987f)) (q (w 0x15da74fc4c516f2 0x3d8623a8f3f8a6a 0x30fc3848e9f1e96 0x33341ba83710dde) (w 0x1034200840713a2 0x7aa74fcab301ea 0x1f2c50982791e2a 0x1f9c35985e905fe)))))) (q (q (q (q (q (w 0x463c1d084d106de 0x28dc2dc879f030a 0x18a4318853b1ed2 0x1c2438285771952) (w 0x1f041bb8679157e 0x2744666837106ce 0x3d42068401080e 0x3a7e55984751d3e)) (q (w 0x147481980eb0995 0xdd41b88e9f0a26 0x3d42068401080e 0x14ac8fd87089d3f) (w 0x2de44308d2f0a26 0xdd41b88e9f1e96 0x3d42068401080e 0x32a47f385b89a5f))) (q (q (w 0xc7438686290c56 0x101c1b88377003e 0x1aac07a840d0802 0x14fc41e4ca99a5e) (w 0x333455984750aee 0x1034200840713a2 0x27747a549d181ea 0xdc465480eb13a2)) (q (w 0x3d42068401080e 0x31ec1298fa493a3 0x32a637f867f0d0a 0xdc44e88b7910c1) (w 0x28ec4e8c0f506ea 0x390407a837106ea 0x144c380917710c2 0xdd469786ab13a2)))) (q (q (q (w 0x38c24e8c0f506e2 0x15647184a3b8aba 0x390635484dc9a5f 0x1e3c509831f0e0d) (w 0x3e9607784c89d3f 0x38c4087883b06ed 0x20ee36186b709da 0x2d12757c2b11d5d)) (q (w 0x1bb45c58f651a16 0x4443f14d0b8c56 0x1e43f14fcf821a 0x2143f14fd18102) (w 0x371c2644fdb80f6 0x3fe616d8dc79c4a 0x1c22513ca271439 0x125461e50558d4e))) (q (q (w 0x31fc5cd50698912 0x167c2dd8f451226 0x42064a381e311fe 0x18c42bb904720cd) (w 0x16e44ab847506f2 0x439c2cd8da91226 0x411e31488ff12a2 0x17241d08e151225)) (q (w 0x24f48238947182a 0x23fc4a888a7031a 0x61438486a90d4e 0x1362823c70d0462) (w 0x24f431b83ab1de2 0x133c4a889472102 0x1bbc35486a70d56 0x18a411881850e12))))) (q (q (q (q (w 0x36406b90470e1a 0x3f5415f8f6301aa 0x419e28e831d18ba 0x3da43d38f4f0579) (w 0x3a643a587490f62 0x255c2f78b1511b2 0x222c31585a30c6e 0x16f40c288ff12a2)) (q (w 0x1e9c7c6893c8f4f 0x36406b904720ce 0x1bbc0c2862901aa 0x1c347b186ab0d52) (w 0xc7462e87091faa 0x3bd23d3c2bf0a3a 0x3c2c49e4ef581f2 0x180c1bc85b112ae))) (q (q (w 0x1b1c3738b791ff2 0x180e0c28b631342 0x180c1688b231b31 0x12d46ca87d085a3) (w 0xe8452189309343 0x1b9c4d58e2b12ae 0x49403381ee9647 0x2c8c39d89311dea)) (q (w 0x26d44d588d9037a 0x364c48986e717be 0x26845bc8e0d06f2 0xb445ae81ab128e) (w 0x8fc6bd88a7030a 0x3aa41cb42d18c06 0x1b9c35c8b791c4a 0x2c8e69a8b788c07)))) (q (q (q (w 0x180c3028e9d12ad 0x41ac49e89470b2e 0x26e416881a30342 0x3b9a168c8c1030a) (w 0x20ba301c47506f2 0xe6c3d74d358a3a 0x11b428c85809b27 0x3b9e1de8bd09d3b)) (q (w 0x4372168c2d112b1 0xe2c52d4ef58086 0x2e422980b09ec7 0x3e3631f85b28163) (w 0x21427fcc28d1601 0x6f41739047820a 0x27044d588d9054e 0x2d744a388a70dca))) (q (q (w 0x420618e8fd4a0cf 0x614075882f0a3a 0x3b0c6e38bdea16b 0x180c48950dd8962) (w 0x2d744a38e0d0992 0x180e4d090dd1246 0x1b9c77889712199 0x132409286b901f2)) (q (w 0x248c3018395006a 0x1cf44ab90b521ba 0x167c5ae894720ce 0x6b411b90708c07) (w 0x268639f86e517aa 0x268449886030361 0xd40944603857e 0x180c833c0ef1343))))))) (q (q (q (q (q (q (w 0x3d8e7b18e0c8c07 0x6ca301c60312b1 0x1b941b28bd5047e 0x38ac39f85ff03fa) (w 0x3f7446c5071857e 0x3f764d589131de2 0x45485aceef1245 0xb74865812701f2)) (q (w 0x20ba865d06b128e 0x35407582cd063a 0x371c25890b4859b 0x8fc5be50b59226) (w 0x3bc0d98213042e 0x18242ff81fd216a 0x2144865906b128e 0x10246884b7d81f2))) (q (q (w 0x3bbc09b80631226 0x4a47cd80eb0fa2 0xa6c1ac8357061e 0x214449882072162) (w 0x312c489413781f2 0x78410981b31dde 0x2eb409b80610fa2 0x2f7c35a86bb1356)) (q (w 0x3e45be86e90dce 0x2144865906b128e 0xb3409241379262 0x432c46c82a7026e) (w 0x41c449882bf030a 0x4de4ac860310a2 0x4dc166c6051aa5 0x3f7209bc60312b2)))) (q (q (q (w 0x23c4da86e717be 0x251c428813703fe 0x180c838893120d6 0xc74522413792b2) (w 0x10c01f84c883ff 0x26a446c430f8962 0x4de09b82d086af 0xb4644082b70449)) (q (w 0x61477a85131fa9 0x44048e38c3c8c07 0x2df6258855d0ab2 0x26e43e88ebb06ad) (w 0x35401f80e11d62 0x3ac40914357830a 0x12c426480431a23 0x1154880435786ae))) (q (q (w 0x12c469184ef0a02 0x42b46874d538db2 0x149c05880129a1f 0x149c0094fdd8a5e) (w 0xef457950718a5e 0x148c2634af38db2 0x3c2c4ab50ad8962 0x42d62948178a163)) (q (w 0x2cec85a8beb1879 0x41968328122a197 0x1f42866c59b15ad 0x141c09d50dd819e) (w 0x3de42bd50fb82b2 0x345625a8d149ef3 0x1c3288ac315202d 0x26e28a9c31f0c66))))) (q (q (q (q (w 0x45ce0c280d5059e 0x3b6a616c2411859 0x27fc832403f807e 0x14ac0ff882ea0cb) (w 0x12d478488c1098e 0x6145618d950236 0x48c01f906505ba 0x3544d489b883ff)) (q (w 0x61401f906503fe 0x3a44405403f86ae 0x4a404588511de2 0x7fe0758ac31226) (w 0x20ba832d08d05c9 0x73446087a703fe 0xd5c01f89311246 0x244c23a8286807f))) (q (q (w 0x15dc625831502da 0x4ec1278fd50af6 0x141c0f981ef0a26 0x89c11f896302b2) (w 0x6c40d6882f042e 0x254415f87a70076 0x6c642888a7030a 0x3e7a0ffcbe1105d)) (q (w 0x1e9c417496380e2 0xd5c49189b901d6 0x321c61d9116a11b 0x3bc44d482a70362) (w 0xfc453818513fe 0xd5c49187a7211a 0x1e9e16e8bac8363 0x6c684689a10361)))) (q (q (q (w 0x31bc28e91ff09b5 0x248c46c8ea51de2 0x3a9667f87429343 0x3e449887a71341) (w 0xd7c1598ea48f4f 0x7fc194896b06b6 0x3bc44be82e5065e 0x23043d389ff10a2)) (q (w 0x4dc36f888b0362 0x48c07c83571246 0x45ba09bc931211a 0x24461e9069051a) (w 0x6bc62585290a46 0xca401a87d11642 0x4a46ca823f14f6 0x222c46089b91ae2))) (q (q (w 0xd420d8c137007e 0x48c1ad89ff05ba 0x84c10b8237047e 0x180a0ffc2bf035a) (w 0x3bd4295882f063a 0xc748b941ff83fe 0x6c40ff80eb105e 0x404a01fc03f026e)) (q (w 0x2c7448986210742 0x1abc46c89ff1a6e 0x281c66b818b054a 0x23fc4a882cf0592) (w 0x1f44417831d114e 0x3544dc80e101d6 0x6c64ff8122826f 0xa9c50e8e151279)))))) (q (q (q (q (q (w 0x7fe453803f0362 0xd5e3d891ab198d 0x19c0f38a9d0241 0xf641bc88c48c07) (w 0x10541c14621807e 0x441c80b8c52882b 0x10643858c232352 0x1c2e0c5831d0a3e)) (q (w 0x1c2c1fe84ab2071 0xf541d0839b041a 0x1e943018621082a 0x35c49e87510ea6) (w 0x430450e8c3b0316 0x25441538a45140e 0x836453831d11fe 0x11e425a91871015))) (q (q (w 0x164c3a08957098e 0x48403383d908c6 0x188629584cd06f2 0x162c299817509b5) (w 0x44b483441758a56 0x5d42318b8f1016 0x13341bc862101f2 0x229c106882f0a56)) (q (w 0x42c20bac1370362 0x39541bc893d031a 0x229c2958e65099a 0x20bc18e81fe8363) (w 0x4dc0ba89130362 0x48c6ca90dc82eb 0x4dc0ba88c1165a 0x1d048654137807e)))) (q (q (q (w 0x1724289905482eb 0x281c0de80d5098e 0x13ac46c89470732 0x24f45be88e71a46) (w 0x12c4453888b1816 0x26e409141b19d62 0x8360758e4c83ff 0x7fc0d8831d105e)) (q (w 0x12c4758817512ae 0x1ba209bc1371246 0x1fd20bac73b0bee 0x166c8e641b18ab2) (w 0x18861c68fa483ff 0x131a385c0eb105d 0x3ac26347a78a4e 0x26863538e34918b))) (q (q (w 0x1acc0c784ad1e99 0x3ac4ee49ff8b52 0x2a76295858a93bb 0x2df625a80e5098d) (w 0x166c7a48ab7237d 0x6f458784e0956f 0x131c01b8bfc89c3 0x14ac4ee8d950252)) (q (w 0x33c6e38b2c97fb 0x3654094837107d2 0xdd21f4cb790246 0xfa425a8c239b2a) (w 0x419c75f8b5487d3 0x1cd464443e987d2 0x190e3218fa098a7 0xcc070807d10c1))))) (q (q (q (q (w 0xffc2048530998f 0x13fc0a087089b8f 0x1ec42bd84ab0dde 0x20da71ac51d1ed2) (w 0x38d455888ab203e 0x393645588b908ca 0xa43b3812f0299 0x3d3c2d483fd0056)) (q (w 0x37d445b402986fe 0x14cc29d8d390e6e 0x147433c88ab0aee 0xa47264d398dd6) (w 0x52a014c8b91156 0x294205fc14f017e 0x321c061814d02d6 0x24c05f857317ea))) (q (q (w 0xa2001c003000e 0xff43ad8003157a 0x22f469c84651c6a 0x1bbc31b86390c56) (w 0x3174384870d0d4e 0x22ac4c28eeb1182 0xe28e88b51172 0x4a003c5331ebd)) (q (w 0x3eaa014ccc10762 0x2fe280844f084e 0x144c28e899f098d 0x5361c88e2c8187) (w 0xd920a7c5231f55 0x18ac7d182751496 0x12247d54a518dda 0x2fc458d4cc1892a)))) (q (q (q (w 0x278c4df88c11162 0x270445486e3116e 0x22f42fe909d111a 0x17f639f8e2b0bee) (w 0x2302138c2710151 0x2bbc39346e38e62 0x2c6e0de8f1c95df 0x34e641b8b251151)) (q (w 0x16162c286e31382 0x1574716c5291f55 0x16162c288b10a02 0x1cfc52886cd116d) (w 0x1b8c2fe88b515d2 0x2d8458d88b69c9b 0x124c7d585591162 0x2234371859310ce))) (q (q (w 0x22f439d883720c6 0x22a22c2c5851c9a 0x22f439d85851382 0x3ec46af45859c9a) (w 0x17f445a862b0b0a 0x22dc39888c1117a 0x21822c2c6e50d9a 0x2c6c46045fd821e)) (q (w 0x22c44e087311152 0x22345b088b7137e 0x16162c2883720c6 0x16122fec1130bf9) (w 0x18c43045858e7e 0x1b8e36184b51a1e 0x2ad42f890fd19c9 0x17f4458853f01f2))))))))) (q (q (q (q (q (q (q (q (w 0x1cee2c288b3106e 0x1b8c6878e0d2041 0x1cec6da85e50b36 0x41ac3668c050bfa) (w 0x2304399897a8dc7 0x144c2e68d4911d6 0x22cc2f888af1162 0x17362f588bd0b0a)) (q (w 0x1b342f082ed129d 0x443c397473b8cd6 0x1b342c285e105da 0x230439d8fab02f6) (w 0x12cc31585cd11d6 0x132445886bf0d86 0x179445a906b15aa 0x22bc2f588bd08ea))) (q (q (w 0x16144598ab50be2 0x365c371417b8a26 0x2ae46e3417b82f6 0x28f42f045cd88b2) (w 0x2304335894f05da 0xde41c98fab1d46 0x12a436184b31162 0x131c4e484cd0d7e)) (q (w 0x22f4457847502f6 0x1b8c55a85eb0be2 0x161445986cd20d6 0x2e6c45b417b81f2) (w 0x1fc42e683c885db 0x22cc231847b07da 0x2ae22e6c087001a 0x1b8e0438485210e)))) (q (q (q (w 0x1b8c39dcb590fe1 0x1b8e31585851b8e 0x1b8c7d583c91ea9 0x161400680870b9a) (w 0x3eac242873a8b9b 0x15c1f68463084e 0x12f42e68ab300c6 0x12cc25a862b02f6)) (q (w 0x44d426644bd915e 0x22bc224888d097a 0x22c407c84a905da 0x1b2c315817b116e) (w 0xbb489a84c885db 0xbb6315817b116e 0x22cc1768ed11181 0x5ec45b88b10b0a))) (q (q (w 0xbb66a6883682f7 0x20da25ec53d1255 0x2fe438e45cd8a8a 0x1c7603683ae8dc7) (w 0x124e24384931f55 0x124a2c2c5851165 0x1cee2c685930ab2 0x148c39d8b3b1c59)) (q (w 0x45043f8473b8e76 0x28f63158d20929f 0x1a0c66082830fe1 0x16442c684630a46) (w 0x22f45fc8b7b0a66 0x2fc44a74ab3916e 0x118c24c849f115e 0x192c5998b34929f))))) (q (q (q (q (w 0x27945c5469b8d36 0x2acc4a7869b0c52 0x292c1b0469b911a 0x18a43258bd7065e) (w 0xa7437686a50d46 0x2c7443046a58d36 0x4a47cd820701de 0x22bc5f883d700ce)) (q (w 0xa7435284630932 0x2f2c59a469b8d36 0x1a6e34d86a597f2 0x253e2e581b51ab1) (w 0x1a6e34d87410d49 0x3a7c50985210e09 0x15543e2833d066a 0x155637683fd0f5a))) (q (q (w 0x20da352c553106d 0x22ac35285550a96 0x1bb4814856d1172 0x22dc34d8b7b17ae) (w 0x1cea352c8bd17f2 0x1a6c45886a50e82 0x1eb61e18ad08d4b 0x267a3e2c16d106d)) (q (w 0x2dec45e49e5a2d6 0x292e5168d55116e 0x405a559c9e3117d 0x399c2c84ab5855a) (w 0x2c6e8e7835c95a3 0xc825accc072131 0x2d7a5b0c3330672 0x2b2c4604b5f8e7a)))) (q (q (q (w 0x292c4574bcb9566 0x292e55988c1117e 0x301e25880c30af9 0x301c687c16b1029) (w 0x45452584751ffa 0x22a455988c10b9a 0x22da2e6c8371796 0x5ea525c53d16f6)) (q (w 0x147440a8ffd133e 0x17c445a88af11d6 0x22c43738a4b16ba 0x1b4455988c10b9a) (w 0x5ee45f8bcb1152 0x22a40bd91db1179 0x1a120bdc8bf1796 0x14f44af45cd84fe))) (q (q (w 0x2ca47fc8b709497 0x22fc0bd85849567 0x161670d836082f7 0x277429580eb12d1) (w 0x4f44cf49699602 0x301e8e48faa9797 0x32c276850b0d91 0x33c36440cb818e)) (q (w 0x131c26485051aa6 0x166c36c84b10196 0x33e36c8ee68197 0x3486880863f1469) (w 0x32a6a6cf6d0bf9 0x47844c140cb801e 0x35046ec83c69aa7 0x9c622f82709ab3)))))) (q (q (q (q (q (w 0xf1222fc6dd1b01 0x20da6c0c975238a 0x36764598d979b3a 0x144c2318fab0902) (w 0x2fc63588b1084e 0x36d42918d9c9b6b 0x144c2318c6b1162 0x109c0a74db5817e)) (q (w 0x168c30988b4829f 0x1cc0f98b650d0a 0x22f436f888d0506 0x9ec14091dc8b47) (w 0x1a1435386ef0de2 0x2302140c62b157e 0x175c73a86d9234a 0x166c7ba85e91152))) (q (q (w 0x22e44558281116a 0x1134228843908c6 0x1fc42d184890fe2 0x144c231814f0912) (w 0x53e6da88af117a 0x22cc28984631b2d 0x1b647174281829e 0x53c67e82811162)) (q (w 0x53e6da8427017e 0x53c140c5230925 0x168e39b8df48927 0x22a441b89731182) (w 0x36d6258850508be 0x1b6405f844d1c5d 0x37646da8faa9bb3 0x22cc0a78427017e)))) (q (q (q (w 0x365c458414f8926 0x22cc2898463029e 0xf7c275414f8926 0x20ec0778a370bfa) (w 0x109c05f838b1d86 0x20ee6ad85fc8927 0x18ac6af88c11aa6 0x129c0468493116a)) (q (w 0x22dc2138463117a 0x124e20484b1029e 0x230419d8bf917ad 0xcec5eb4db5906e) (w 0x22a46a08db49bb3 0x1a944604db588be 0x2232273c4e7162e 0x22f40da81bd1402))) (q (q (w 0x16cc45a862b1772 0x230435b8b8b0c52 0x117c4548d530fea 0x386e0b685809beb) (w 0x127424c87f11166 0x20dc2498e4d88c6 0x144c21388590052 0x124c2c384e68927)) (q (w 0x140c6fa88371c9a 0xa41ed83df0a0a 0x144c42c8399089a 0x53c45b8427017e) (w 0x3eac2818db487bf 0x20dc72684270902 0x144c0a780bf07be 0x35042428faa8927))))) (q (q (q (q (w 0x25cc0b688c10fe2 0x20dc24988b30b02 0xf7c27581151152 0x109c05f851308c6) (w 0x3eac293916c87bf 0x118c2c084270916 0x1f143f844938a26 0x144c23185810926)) (q (w 0x22cc2c3873a8927 0x25ec4b644938926 0xc4462a868289cf 0x23044c28bf912f2) (w 0x3eac8db845109ce 0x144c23185870a46 0x124c45e8427017e 0x140e0a788b707be))) (q (q (w 0x25e4454823316c1 0x230436e89851abe 0x4f4258896d09d2 0x140c2508cfd1b8e) (w 0x2fc28984631172 0xf7c24988bd084e 0x365a05fc14f116e 0x399c7d543df8a26)) (q (w 0xf7c45985870a46 0x22c421384630692 0x47fc7d643df817e 0x1cc082888d1736) (w 0x22bc5f883d7106e 0x3eac66084810fe2 0x118c42c85870a46 0x2fc45884270a26)))) (q (q (q (w 0x22a46ce814f116e 0x22c4289846307be 0x9ec79043df817e 0x1fc457286310d06) (w 0x330445e8bf918ba 0x14ac2918281102a 0x2e2c1198aa11166 0xf7c46086ed130a)) (q (w 0x53c45b80bf1162 0x144c23188b91156 0x114422684e6817f 0x9ee3678e2e829f) (w 0x5ea140c6411469 0x1e7c8c743df817e 0x140e4f388bc8927 0x22d445b85971825))) (q (q (w 0x1b8c7f0888d053a 0xf9c1f288370676 0x131446088a906f2 0x22dc29986d50dba) (w 0x35344cb84eb09de 0xf9625883df07ee 0xf941f886070a05 0x34ca1f2c8b7011e)) (q (w 0x17f44cb43e798fe 0x140e66383ec87e3 0x1772371c02909d5 0xedc2cd85e704d6) (w 0x9ae33886750db2 0x3622338c07d07d9 0x343c2bd473b810e 0x25b607088608f8b))))))) (q (q (q (q (q (q (w 0x2ee24f3cd9b0fed 0xf944464b61836a 0xa841b043e59fc2 0x33e2f180ce9827) (w 0xf4a38dd1810e35 0x150423287170886 0xf6402683ae98ab 0x11942bb43af87a6)) (q (w 0x416459a4cc78a82 0x257c4c282fd0e0a 0x1ec8ce4cfd8dda 0x2f8e5f182069a1f) (w 0x22ba699c99f1585 0xa6c3f88eeb19d2 0x1ec006820717c6 0x303a674cd0f163a))) (q (q (w 0x18ac28e829b09fa 0x22d44578eeb0fe2 0x22f467485e90bea 0x343c58e807b10be) (w 0xd9434a80b889fb 0xc0d983110482 0x5ec45886df0c16 0x273445440038796)) (q (w 0x11d44608075068a 0x17ec0cf88bd11d6 0xa6c10382010006 0x78c42c8eeb0fe2) (w 0x147458e807b001a 0x22c427e88b71a1e 0x2b0c4f282ec8007 0x22c428e8003115e)))) (q (q (q (w 0x44c09340039a1e 0x16441ef858c8483 0x2d1460388b485db 0x22f426d86a90952) (w 0x156c5e18561216a 0x3eb418882ed0a66 0x22a459288c10e72 0x49c07c8c05106e)) (q (w 0x90445880031166 0xe03d800d10b2 0x230227ec6d517b1 0x3842305c2ef1696) (w 0x45c17a485f8786 0x3df24e6c6dd0572 0xf924f2c2a10e82 0x14cc46088370676))) (q (q (w 0x22dc27784eb0daa 0xee445483f10226 0x22bc258800d19a2 0x148c01483ec87cb) (w 0x21647b6838d017e 0x13ac8568028817f 0x2fc43085fd01c2 0x1514459899d10b2)) (q (w 0xcec65884b112be 0xf8c35288b2817f 0x17f47f084eb0a8a 0x2fc0478087111a) (w 0xcec6588c6b116e 0xfc66b08860817f 0xfc45e1c0ef16a5 0x4745a943f18962))))) (q (q (q (q (w 0xfc625883f10bfa 0x2d4e2fe811d16b5 0x1a925adc0ef16b5 0x2e242ae8c070c22) (w 0x1ec02d8f1910be 0x1b7c25883f10226 0x184639c82ec87e3 0xfc446086a58abe)) (q (w 0x301e23b8e1a87e3 0x20dc28987f1115e 0x17f45a98081010e 0x14cc29787c496a7) (w 0x25cc46089831aa6 0x2d4c41b85130962 0xae443247c59152 0x218407089c90f8a))) (q (q (w 0xf940478087132e 0x15a21f2c4b1115e 0x2bdc1de8501139e 0x1f146c588e70572) (w 0x131c1f283cb0ada 0x1f16258886101c2 0x3c643f885331d21 0x1f121f2c3e500f2)) (q (w 0xf9625883e51786 0x42b457b85290051 0x2fc07088a91392 0x1f404388c110c2) (w 0xf9445983f11756 0x2fe41b84b110b2 0x389428083dd23d1 0x218407089c915aa)))) (q (q (q (w 0x2f0c2778e1d00b6 0x2fc45f86cf0f7a 0xdc56a40bf8962 0x2fe05f85fd023a) (w 0x14e44de43e59076 0xf9405f812687e3 0xf9679984c6817f 0xdca2fec53316f5)) (q (w 0x9ec71987bd018e 0x1f165e3871884f7 0xd6a41dc7412169 0x1bdc58b48659602) (w 0x2c5e39b8c92917f 0x38b25a9c4651a79 0x9bc33a4bab8a46 0x2ec45448ff08ceb))) (q (q (w 0x1cbc36082f09513 0xf9c8de4bb18dae 0x35c384870d0d4e 0x324e18e82a7140e) (w 0x35e2674c43b2279 0xf8e70e84ef07c6 0x343e25584ad2191 0x3f9221bcca7086d)) (q (w 0x257c38d895304ba 0x329e37685471e3e 0x3a0269ec0270701 0x353626f84d90d5a) (w 0x33ee1e2845519f5 0xeee36d83bb1009 0x1bea507c4bb141d 0x9bc17c44bb8976)))))) (q (q (q (q (q (w 0x1bee36d81d710fa 0x1b2418480e518dd 0xac42cd86db096a 0x91c07282d890fb) (w 0x75c11281a70b6a 0x21f400d82b10b36 0xac406382f49aa7 0xb626b0c6db1aa6)) (q (w 0xb660d385b5048e 0x3443648d1f1d69 0xb6411290bf0df6 0x21f46a98ad71ac2) (w 0x166c36d80150036 0x47dc407487d8562 0x62407c0f5110a 0x1b2425991011f1a))) (q (q (w 0xf1403182f9061a 0x368c11282b10baa 0x1b6c407859b1996 0xdd4538430d8cc6) (w 0x17560ec859b0356 0x198e2db8a9306e1 0x1a2434691230ba9 0xdd436483091d06)) (q (w 0x17740ec86630356 0x894158887d061a 0x203c2cd8ccb1b46 0x198c65185b30db6) (w 0x166c18685dd03b2 0xc2636d880f10fa 0x7641b981ab0cc5 0x21f42cd85d90bae)))) (q (q (q (w 0x1f72186c6db101e 0x198c0d585d593a2 0xb6426085b68d13 0x1c7c4ed86c9034e) (w 0x18c37d82f91616 0x166c34481d915ae 0x1b6c407887d0562 0x1a2c1f542d9861a)) (q (w 0xe3c1c583730b66 0xc3416c83090776 0x21f42cd86db101e 0x198c6518b8085b3) (w 0xc262cd82d910fa 0x22146808d1f06d9 0xc240bf822101ea 0xac416c84b10d92))) (q (q (w 0x2012110c6db0b36 0x884184c6db0786 0x2212110c59b05b2 0x424c58342d981ea) (w 0x3902186c2b1218a 0x174c186438f81f2 0x1b6c11085e305b2 0x29ec5d290e0861b)) (q (w 0x1b6c6378a810646 0x8842f182d90562 0x29ba1ddc0e5061a 0x130681b8a7b034e) (w 0x17842f182d904de 0xc342cd86db03b2 0x76415882f10442 0x4445cb430d8db6))))) (q (q (q (q (w 0xc3486285d48cc7 0x8861dd82210bc6 0x2f82186c34906b5 0x44042d943bb8a7e) (w 0x376a346c6450d13 0xf0470b46c983b2 0x101a1e0c1d90db6 0x3f1237dc0e101de)) (q (w 0x98a38fc5230a52 0xe2c1404263856e 0x17542f683ee8503 0xfca3eec37306e2) (w 0x2a42247c385091e 0x22f2025c04d0096 0x2ada402c8b51892 0xad44e8480f8bca))) (q (q (w 0x6ae16d81ab05aa 0x1d4417286b11fe9 0x30c243ecc251f0a 0x165426e8399079a) (w 0x16ae2d585a70d5a 0x18e43568fd70e0d 0x17b45c24a718d52 0x131a540c0f5110a)) (q (w 0x13b400f91f10a5e 0x291406a80f9063a 0x63425889a905ca 0x17bc4c088550fc6) (w 0x21643698b85054e 0x17145e488791d36 0x4400d832f0e1e 0x20cc07a8885002e)))) (q (q (q (w 0x20ce1a4834510ba 0x15ec2bf85151e4d 0x40fc173485d9e4a 0xdf482f488585ca) (w 0x1e3420b87511716 0xb8a548c659161a 0x134c1568c590b82 0x309461585471522)) (q (w 0xb741b4861b12be 0x2a42269c7570742 0x1c54643895b0956 0xe843ab84d30666) (w 0x134e16e83690c36 0x10fc31e837f07a5 0x2a4630d87af0896 0x105c5c584191d8d))) (q (q (w 0x10fc7df874a956f 0x12ac25689bd1522 0x1f5c59a84df09b2 0x1e343c787891e42) (w 0x257c12e8b349523 0x148c29488f495af 0x3d607a8e9a960f 0x19ba585cb8505b1)) (q (w 0x462416c466f8e72 0x24e11a8092970b 0x3f3a11ad09b05b1 0x16f44074bc9822a) (w 0x27661a389d8901f 0x1622618c2171d0d 0x1d045f745898a52 0x31be37b91b297df)))))))) (q (q (q (q (q (q (q (w 0x34ba5e8c5e317a1 0x15940a744b7896e 0x13061a384c0829f 0x4582665d13705b1) (w 0x1b5c1654d1f9cae 0x34be36d90e08597 0x3aea431c11310c5 0x15942734d538222)) (q (w 0x331630d8cc489cf 0x2c8a6b0c4111f05 0x38e45fa4b2381e2 0x35e671c901e97eb) (w 0x467a30ac6db0c29 0x38747f14d898a66 0x32a66218ca89b37 0x2a2309c1e30c25))) (q (q (w 0x99605c80b304ca 0x37226cec29d0405 0x1bdc8a64da38e82 0x276c3334db58e6a) (w 0x314e6bb8c528ccf 0x1aca6fac0130ba9 0x1c6a45dc8bb13f6 0x24dc3f083fd0a8e)) (q (w 0x3fc41188a44926f 0x14845c549fb8636 0xff43768a131d3e 0x1f923e1c7870f86) (w 0x38461b983751d56 0x1c2270bcc5d1425 0x211a70dc6ef09ee 0xcec4234e2d92e6)))) (q (q (q (w 0x38e681b82f09c67 0x331263bcc7703d5 0x2c3412e867b087e 0x39364af8b350aee) (w 0x3a0608781131035 0x862071c0e31cb9 0x106c21a42198882 0x10fc21e8b34886b)) (q (w 0x2340788128887b 0x11ec0b68da69cbb 0x95412e85ca9b4f 0xf5c20a83d49d0f) (w 0xb945c882c89d37 0x109c2c84b91854e 0x27bc5344e9f8b1a 0x25be0de896e9d47))) (q (q (w 0x3a9625985231b81 0x8220b9c08902e5 0x2e541514eab834a 0xd8c1af823915de) (w 0x62c3a942a38692 0x3aee62082ee972b 0x2bc60b813102a5 0x126024804a815f)) (q (w 0x12e52290ef1351 0x3b8a098c7371911 0x28b45ae8b230d8e 0x12cc291898c9647) (w 0x3b1e5fa87889913 0xd0a652c1131949 0x3ac094434383a6 0x2c3457390ec9dcf))))) (q (q (q (q (w 0x2cd456b8b310c6e 0x158446086ed1716 0x14cc41b8c5d0872 0xbb440a85131756) (w 0x2fc4588e65134e 0x22dc45588b90e82 0x5ac67e4ae78bda 0x3f5c7f84b318af6)) (q (w 0x50467e4f1d8c72 0x1454876857b130a 0x14f456b41418a7a 0x3c9605f88b099fb) (w 0x2ece2bb8bb30d05 0x2012793cab10afd 0x3e4472a86ad06f2 0x145440a899f00a2))) (q (q (w 0x11cc45c85130a3a 0x22f423a88af08d2 0x1aa43778050900b 0x11cc23488050e0a) (w 0x22f445c868508ea 0x3eac2598dc088e7 0xfb424283df0922 0x3022402c38b011a)) (q (w 0x182a76bc5771dae 0x20dc08288a91bb6 0x4354176460b81f2 0x22ca7a4c735216a) (w 0x31f44d046118c22 0x2afc386818f0dde 0x136263ec62b181e 0x254c1904f4d921a)))) (q (q (q (w 0x2a727a7cc4f1a16 0x7a41ec88af0936 0x3d746468bff086a 0x2e2c685854d102a) (w 0x22cc45588b90dda 0x1fc431590190a66 0x341446041e98506 0x10d645986110b16)) (q (w 0x10d423a856f18f9 0x18ac45588b90a66 0x136221acbff08c6 0x31f435489a1079a) (w 0x2ffc3158abf0e1a 0x6241bc8f0a879b 0x254c40a832113ba 0x23046278d0b209a))) (q (q (w 0x22cc1e6851312ce 0x10fc231843508e6 0x22ac45c8d670d0a 0xf36792862b0cf2) (w 0x2e844548f8505cd 0x23043788311061a 0x317c386818f03ca 0x22e46078b8b157e)) (q (w 0xf3413a862b1156 0x169a21ac0bf1162 0x1a9c38085a5228a 0x10d428e899f0c56) (w 0x22a48f182e4887f 0x14f44a94473861a 0xbf417f84731182 0x10fc5a283110642)))))) (q (q (q (q (q (w 0x9e413a88b90a3a 0x2fc45883cd04fe 0x156c66042fd886a 0x3d3a17fc9671322) (w 0x22cc17f88c103d2 0x22c421a851305fa 0x9e413f87f1017e 0x22ac45c83cd0506)) (q (w 0x14747c8881483d3 0xde428982ff1166 0x18ac51e88c11916 0x40546b3427f83d2) (w 0x287c1f742fd8c56 0x1a1445791c303ca 0x1bc47d78bff06f6 0x2ac13f8abf0dde))) (q (q (w 0x78c36f860d1156 0xde433c859f0b7a 0x18ac64181891916 0x9fe0f4817b05fa) (w 0xfcc352805b02a1 0x11e4457861107d6 0x345c34288b308c6 0x230413f87f10506)) (q (w 0x18346458a3d06f2 0x78c2cf817b0dbe 0x7a42de862b0cf2 0x15844ce8faa82f7) (w 0x31bc393872b0d7e 0x7a61a486d70e72 0x192c3308e1f116d 0xbf61cd8ca084ff)))) (q (q (q (w 0x63c2ca8f7303dd 0x2a6417242ff9ff6 0xe4e1c984cc879b 0xe2221acba51b61) (w 0x23472143898112 0xd4511443f8772 0x3c9a239c6c314b6 0x1abc617449b88ea)) (q (w 0x1c060ce8e0a8c1b 0x20da4d0c09b1549 0x218250fc32f16ea 0x2d2c1774a2383b2) (w 0x3844308a3d83b2 0x296e4608c050246 0xe545a8900b0991 0x20dc2a88a5b01de))) (q (q (w 0x296e46080bf1162 0x301454ccb5b1ab5 0xa5c38491250a26 0x1d045b583630622) (w 0x22cc42c8b75065e 0x2fc45888c10dda 0x22d40bd88bd106e 0x23ac45e4a5b94b6)) (q (w 0x132c2dc85130c82 0x3bc1ca81a9115e 0x1b1c0ec88611186 0xcbc55782f305de) (w 0x14f436d895f1096 0x2fc4608a5b1162 0x254c662484b8b36 0x31524a9ccc7130a))))) (q (q (q (q (w 0x14642658a2f06f2 0x3bc45789530a26 0xae40ec88611186 0xbbc7698cfd0d8e) (w 0x5044af832f05e6 0x89c42588b502f6 0x22ac45c8859224a 0x22c429e86db0b7a)) (q (w 0x230405f86ed14b6 0x3b4c1d48cc49097 0x12b43c4874b09be 0x257c26d8335067a) (w 0x22ac45c88b502f6 0x144c59843a98a7a 0x22e426d84a90996 0x2fc45883950a7a))) (q (q (w 0x1ab42d3495381de 0x136c31c8189153b 0x20dc4a988b50752 0x212c07c8c050042) (w 0x296c458853d0b7a 0xbba0c4c0bf1182 0x62444681d3143e 0xea646080bf1162)) (q (w 0xea460280851ab5 0x2c520c4c189111a 0x6221d4c5e9033e 0x29ca425c1d31bb6) (w 0x8021d4c5e90752 0x2dca4a9c1d30522 0x21450fc8610572 0x212c0e9895300ae)))) (q (q (q (w 0x15c50f49538312 0x22c431585aa94b7 0x3c5c15c88610232 0x67452d8c01117a) (w 0x74c36d8953030a 0xea445788b501f2 0x16ae42c81891096 0x2bb43368d490e5d)) (q (w 0x1b0436282b7044a 0x21642d589db2086 0x212c0e981890db6 0x29cc3808a1e8b57) (w 0xea42d585f513d6 0xea60e9818910b2 0x1cba2d5c07119b5 0x1c0635f84a91ada))) (q (q (w 0x16ac038839905fd 0x62442c8b4c85ff 0x5ec45e87370596 0xea4446818910b2) (w 0x212e39c8c6e8b57 0x254e8808e931f55 0x1d561128a5d0ea9 0x43ac2d98431146d)) (q (w 0xa043aa49eb8716 0x1c042f390bf0b36 0x27ac33089750732 0x62436d88590bce) (w 0x22d42cd88b10752 0x3d0c2da4a1f8b56 0x33ec2268a5d0c82 0x178c4ba8d8103ae))))))) (q (q (w 0x166c36d8d01238a 0x1c42a4810894b7 0xf5486484dd09b2 0xde405d8e011a1e) (w 0x10e451f8a3710c2 0xe640ec83c507fe 0x22ac45c8e750bb2 0x166c44681890db6)) (q (w 0x22bc45e83a905ba 0x286460241099162 0xf0437d8cfb219e 0x1c0408485d30b36) (w 0x16ac45a8a5b0732 0x6244588a1f10b2 0x3a98db6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,98967389003828),(2,1182075622925584638699248678375628351238979588),(3,532376483951850966704941203551),(4,140203907276969),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,8043748802220925706402),(24,9408663730893022838934),(28,8154397711225463095432),(29,98967322140813),(31,17047003262),(32,1613957),(34,72544293816364385661157509),(36,47832446869511),(37,262463237633904823839481896966),(40,2150187986168168849249794175631432),(53,508946894765039623),(58,31133049948873632766033936),(59,2656412220204165152772),(73,1207024624592855044),(78,8117490733720443977873),(87,465518955716273157100169994377),(88,932341889620869256),(95,14429880372),(97,115455231238196),(101,8523427206779433664659),(102,963870386218524806),(103,1085494519158989007),(113,14765236371),(122,89618654216292),(132,39881667661507147428746969684926431284),(149,36874525164759746403885085),(150,4501419935184466468893),(152,9408924972660920287408),(155,1144038011685601406),(160,4685950429615148949556),(162,69826370822199),(164,131951395651696),(166,125909182554260),(167,1153061706769506511),(168,1035950524204638342),(170,8117549263472565567628),(183,53332622417937),(185,8560194570494967881861),(186,136905372770529),(187,118210990080133),(188,1153054010859290829),(189,810710062112079913),(193,8855504629449087942778),(196,1144041311227510836),(203,10773348923201055662084),(204,10773389486384832880644),(213,8449455562004655816817),(214,810742502202318980),(215,1026915284316102788),(216,1108009218089869462),(217,1026919682631049348),(225,17614360195764928077432756408097587204),(226,262460819745340580137078677510),(227,1182078345683406479799258878105598260983160838),(228,88859811120687052333850660),(230,15033868457),(237,819750800968704134),(238,62128782958640),(239,1035923583082487942),(240,1035927981531652230),(244,77077802664032124993437748),(253,15089860038491833032708),(255,1121523316177797284),(262,15101214877),(264,1806001728584532012),(268,8523472967),(269,13154623581),(271,508960090515800137),(272,127008962437301),(273,69824827506767),(274,102266259734690),(277,8707894651365021565092),(282,15570641059),(288,14429520007),(292,1067474069576982676),(299,30239925592079),(301,120960038019220),(304,70126183859670450447646854),(305,860288146155643045),(306,7674773355910401163398),(309,76775645059170552631640265),(312,16040190086),(315,17614360210620208143006427687684194308),(317,9187478466033005797508),(318,3959857188),(319,631422266634530092303598034996),(320,1085494519158874285),(323,33853833920188962826453008),(337,77380661402831321063293072),(350,6612318099878378303702498200322054),(352,4501446951832683716645),(357,9408924972660920082594),(358,16712081577),(360,9076622338665963864214),(361,1646725),(364,1966243),(367,2576145827059780384436795417837623),(373,16711999713),(374,1153045214564614196),(375,104465886920854),(379,1107989974220185750),(382,436896997912944648),(383,74357719596865824150069253),(387,136904298799273),(388,8560329705974398378119),(390,140200350507184),(391,14429757573),(400,32038784983802034472189980),(417,1044962119425269896),(418,140200551743650),(427,65798935919912940940135833984479313924),(435,80273342496835),(436,1491011),(437,2150158273491089243907087965470759),(438,14765711541),(439,30226798351064124178899015),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(448,1459208065542299652),(449,1459221259950268420),(452,8560226111637157126277),(455,83021383000134),(457,120960037585029),(459,1026932878649892996),(466,463924642588180487),(468,4827785478652416604336417536376884),(469,262474421489161483201370275844),(470,12027736546106405347334),(471,98531217821736868141146180),(477,53332152672285),(479,122060220784775),(482,963883583378350214),(483,1035941177416278150),(484,1035945575865442438),(486,391851654649405462),(495,121510062096436),(496,391858250309730311),(497,74357535124984168784773257),(498,9371954918370624258196),(499,463924641380319239),(500,128105252667540),(504,17614238573113873849913672600012554271),(507,125908847091913),(510,15053020595190753755202),(512,923326993851793540),(514,14462814841979846115358),(515,932334193106534532),(517,7248248891),(518,986377388634980484),(519,16107003984),(520,119860593524899),(522,1459221260285812740),(523,51132458672198),(528,15369576611),(534,508962286787174429),(537,995409880348672136),(538,74357756485899307592335528),(539,4787215711312213236697871265726632),(542,8523489359),(543,64987179291709346206105745),(546,38387453479846891496267846),(548,136905708085417),(549,572019280922140745),(559,122060220809399),(565,436900846203306001),(569,574473397017020715468198314121),(575,2271892347914856037619194541916176),(577,77380661380308926490812592),(583,1085495067304075400),(585,14647165198473687015494),(589,54405831283715968730562592),(599,1801492083522560018),(603,1108009218089869447),(604,127008023060627),(605,9076816018189959184531),(606,38387564200849228427616297),(608,1031429330310701218),(617,38387490413867435091746860),(624,31133308234814212823916566),(625,69521167678161807717236870),(627,9445881514500583710918),(629,122060220711062),(632,1013428127551529110),(636,123314344747336098625716290),(637,262472305979617089645590052891),(638,9408924967162288111778),(641,62871559102898838764167220),(647,14698111124),(653,436891499951816733),(673,436899746759172127),(682,172882219891450332566027941934418606178367),(683,2555846082366163931527589801771038),(700,614061785242710221537623482400),(706,9445579739229950722070),(708,1153045214564819145),(711,1153045214564843677),(716,218259904036963),(718,15436906723),(720,4501496501875354517541),(721,1148555360108077278),(725,1040432131316949044),(733,1062975419631083684),(735,4501505510174121058354),(738,1335399),(742,508966136889843753),(744,819750800968704151),(746,131951194325124),(749,1071984270166769830),(751,125357748822163),(761,239579890281490208070785691933965449281580),(766,122604070248551),(769,5460483971288075116553),(773,6641575515756467486743),(774,463909248217538601),(776,1148539962850541620),(777,74962256284648831390654481),(778,5030631864864080937448332884230327),(779,88255274414892394825711620),(784,14094508165),(785,8892371098750475092164),(786,1026941673467609245),(787,262474118076966323544475885574),(790,279807395833728110513388732462),(791,508966136688746544),(794,65799361937179488204363274760380432425),(798,13429734148748914294828),(801,77380144830927622167199917),(803,131957301805228),(804,130307430383788),(813,13503521126143398363182),(814,13503584177088541343790),(815,13503584176538181550126),(817,127005875388551),(819,77078097640790622163222690),(823,140202833731759),(824,936859236700815495),(825,1080995317645164718),(826,1144046262788145343),(827,1144045712428351662),(830,97927160843879767234625585),(836,8707908163813708087502),(838,70126147164367627486863533),(845,70126184053331279255101492),(850,1148541614467481652),(868,1148544910854635655),(880,69826371051599),(881,67103426737414140121596054),(892,125351506649129),(893,113810326331526),(894,7248552027),(901,139647976980508),(904,1416251145350842234205020179713939033307627524),(905,2576128489248662452534512252690452),(909,110621398517234025747955790),(910,807167736395659413864101257225),(911,1013431426019033128),(917,1153061708313116862),(918,963869838073323654),(920,17114800353),(925,950370033166598281),(930,1751936540138848260),(931,12752126013),(932,1769950938648330244),(933,1787965337157812228),(934,633899657538379061644565561512),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,631419243840500862888850063522),(939,56630687752199),(940,2213857015963588902918),(941,3350797),(943,3252501),(945,77078097870495644843958422),(947,3350811),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(956,3285285),(959,3252519),(961,3350823),(962,1769972931565568044),(963,14352044320389790793794),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(969,9150666047628426797232),(973,6752080350259691896919),(975,3252549),(976,3285317),(977,3318085),(979,120410617389204),(980,3252551),(981,3318087),(982,127008022913159),(983,14942340130748496445506),(984,14610298737421724516418),(985,1824007332880343058),(986,1787978535861379090),(987,224307217989731),(989,3318097),(990,136904097587350),(991,2150187981331801415933833607741446),(992,80273342496875),(993,21103786607843057990042468324678778926),(994,4686022494356817854511),(996,8449626707037906747484),(997,756685010740740136),(998,1026900988382969956),(999,900800198816596040),(1000,1143994578694602878),(1006,69822882403525879189782660),(1009,963850593599782998),(1010,819735405523927094),(1011,1035908187637710950),(1014,657604719426961424),(1018,1108007568822427798),(1019,1040435979809554582),(1026,8449514118147808043060),(1031,1121527164602982526),(1032,571987392802840598),(1036,1085481869137510536),(1037,1008886589873487968),(1044,414365254605529110),(1048,140203907260578),(1049,17114325164),(1053,16175079629),(1054,80273342496798),(1061,140202833830071),(1065,574474002033391393988452622470),(1067,990847447385677865),(1069,1008926177392558213),(1070,2150175606767148711559750597574688),(1071,1040449725516660871),(1072,810728206269186100),(1073,7932780075512048377919),(1074,855780697901908125),(1075,140752589652175),(1077,140202833797328),(1079,1212439),(1081,572010485164728352),(1082,123709890871459),(1083,572010484829118496),(1085,1212425),(1086,1002851420918817042500185153540),(1087,1153061707440586959),(1088,1107986125593870486),(1089,69822476669742844266422359),(1090,88859811125191751070040070),(1092,22542538678277),(1097,486444288650321940),(1104,26391030702085),(1110,1031448572636463213),(1117,2474706541639984282934696663859250),(1119,633902378211994207992644591822),(1121,13490110597),(1122,14765670557),(1129,9408924972109151125670),(1134,486444289657053225),(1136,454900949786730537),(1138,1085494518890438791),(1139,14899929271),(1140,2150098844208105591415719610859524),(1141,4685981954812607651913),(1142,2150098844208105591415721020260358),(1143,1107986124788383891),(1144,631419243951127285784712102050),(1145,85771571437601),(1146,1117012568181407864),(1148,67627347927078),(1150,1116972980930379896),(1152,887309742778802308),(1158,62129655373895),(1166,69825297080351),(1173,4685981958111276490793),(1178,131948576776265),(1179,8275537588913694137928542201675842),(1184,490917101146767368),(1189,21103644531929143198848045331077283846),(1191,55313042229331244914237510),(1193,567044850345220649080430297140),(1197,463922444504809545),(1198,463924093772251215),(1199,8523595838),(1200,69825297047583),(1201,22064408967093362268119046),(1202,1463706163987136516),(1203,140202833838288),(1204,8301818554073333604496),(1205,12148162717),(1206,810729855536627764),(1207,463909248217456662),(1208,463922444504735766),(1209,69825498374175),(1210,1148550411634647238),(1211,1071984270166614182),(1212,69826572509246),(1213,1153061708313116883),(1214,51682885394454),(1215,34088551882774),(1216,391847256133115935),(1217,1148539965200285846),(1218,8523579452),(1219,115462211010693),(1220,115462211281029),(1221,60480052568134),(1222,14765670581),(1223,8227905456096194584631),(1224,140202833854684),(1225,140754200109225),(1226,8707894651363880632489),(1227,1040449725517078678),(1228,572017632124526614),(1229,1153054008510218409),(1230,123709152665801),(1231,9999646748),(1232,8892267487368790024334),(1233,102266461036706),(1234,140753663131817),(1235,1153054010859290825),(1236,30240126828564),(1237,136905774579798),(1238,92368976379944),(1239,109961162588212),(1240,1004356049392238624),(1241,100065557790772),(1242,16712007863),(1243,136902688039081),(1244,139647976980532),(1245,131951395471412),(1246,262470492037476332793191841836),(1247,17181909207),(1248,17181909175),(1249,896315842521899142),(1250,7933005284632488460420),(1251,10537320584),(1252,14765711508),(1253,1148522370866495638),(1254,118209782268051),(1255,140200014921878),(1256,80273342496881),(1257,1044947826982305928),(1258,9076843046387410083975),(1259,572010484829126688),(1260,100617059377302),(1261,1148522920622260386),(1262,15101100189),(1263,69825498669118),(1264,116010759012502),(1265,2089209),(1266,1085498367919530129),(1267,8523251549349388402833),(1268,1144019321397624999),(1269,72544109497576524686459048),(1270,1144045712428294318),(1271,1153045213625245893),(1272,9224371956933029240979),(1273,140753663148201),(1274,9150157083689620267063),(1275,118207634505758),(1276,83021986971678),(1277,69822679785517),(1278,77380144857964061660651685),(1279,1360489753617433827893051737927245455358763014),(1280,132504641413286),(1281,67076383744029),(1282,67076719288349),(1283,32989040254996),(1284,30240126771220),(1285,454896551270359060),(1286,67076719345693),(1287,9076816019291618295955),(1288,112713432014996),(1289,34156176199688194714189870),(1290,13490110609),(1291,14832058428),(1293,824258249289384084),(1294,454896551270432809),(1295,69823362194536373515878452),(1296,10537205893),(1297,69822218401815564481757236),(1298,29140413874205),(1299,454914143926263849),(1300,572010484829143110),(1301,508960090515644448),(1302,16711999689),(1303,2271904730338006202848682145497134),(1304,4685936895723972141087),(1305,34088551882790),(1306,1085497268072390852),(1307,8855482116403384385732),(1308,454892702644117542),(1309,9076811512392852299911),(1310,8523220003258054467678),(1312,62129185620016),(1313,508960089106333764),(1314,32989040255012),(1315,11990861078954968186946),(1316,62129185456164),(1317,69825498636350),(1318,100617461989509),(1319,140202162643145),(1320,1152991331179356261),(1321,90719708946482),(1322,1153054008040243357),(1323,1080989267109191734),(1324,7181492294),(1325,42374031015687956116877443063965212834),(1326,1148555905367113890),(1327,4169401049959085973521),(1328,30240126844950),(1329,508960090515300369),(1330,77380144857964065150337196),(1331,1080989268317151304),(1332,8892375602350102446216),(1333,67076383940677),(1334,1116993323036344440),(1335,103366375415972),(1336,6778675245),(1338,436899746289025041),(1339,56628540219439),(1340,508966138299514948),(1341,103915996954786),(1342,62129185718332),(1343,103366375415941),(1344,127007083225214),(1345,900799097895395409),(1346,990895282651799685),(1347,69825297104947),(1348,855753755772944487),(1349,905316437860999221),(1350,14093623317),(1351,756674562896617512),(1352,172881555277430151444359448653753261342764),(1353,1044961022799282309),(1354,1080933737073991735),(1355,69825498415133),(1356,1802373),(1357,50581561843732),(1358,59380406575140),(1359,29140413816852),(1360,572010485164728400),(1361,69825498357789),(1363,125908846542981),(1364,69825498431519),(1365,120960373522453),(1366,9371909852130196578344),(1367,1126035161940942995),(1368,810701265616691252),(1369,1153022120793710737),(1370,2150098842696874520912291057254404),(1371,69824156344390),(1372,936835043887792261),(1373,1143995677668605968),(1374,436899747228540957),(1375,67077793423452),(1376,67077793030189),(1377,13490266260),(1378,423386198426705951),(1379,436896997308817439),(1380,67626274054214),(1381,810717758425063476),(1382,508960090515644445),(1383,572024230469419055),(1384,9445881507354227892414),(1385,1013430876867518663),(1386,14430011540),(1387,8523595823),(1388,9445818464106941358256),(1389,4685936913317500280854),(1390,60480052420678),(1391,495452589698629654),(1392,1153025970359517329),(1393,1153061704957182097),(1394,572024230469492830),(1395,72846377827940185584476212),(1396,16712122593),(1397,8117414164280441471121),(1398,631419243840446821342454792354),(1399,633902378359595187675495465104),(1400,16711950551),(1401,1040455223410835663),(1402,1108009218089869510),(1403,118210789040275),(1404,135254360244374),(1405,9408852892523538170004),(1406,1148555359034204343),(1407,16711950519),(1408,103915527094429),(1409,1108009217821368518),(1410,60480052568102),(1411,1117016417478754424),(1412,815232903998644316),(1413,127558852305022),(1414,314470321470415540720478142508),(1415,56630419439654),(1416,110513066672275),(1417,136905708331209),(1419,1148550411634589886),(1420,495452588557656105),(1421,77380144641767090760868002),(1422,1368199),(1423,752170964343382117),(1424,990891434696556676),(1425,1121523312956342404),(1426,69824827285535),(1427,9408924972109419585698),(1428,1153022121733275805),(1429,67627347927110),(1430,12148162724),(1431,140752589529289),(1432,38387305919408949797748767),(1433,140752589553759),(1434,8523726942),(1435,1153054010859307215),(1436,14429905059),(1437,1153054010859249871),(1438,1153045214363574429),(1439,140752588611665),(1440,74357424264358147099336872),(1441,13490167941),(1442,67077793423420),(1443,609136323133165828765366542398),(1444,9076838540034976899143),(1445,12818833502),(1446,9445881511752878186658),(1447,70428452356703584127434902),(1448,1228933),(1449,436892599463444511),(1450,14094073989),(1451,1720453),(1452,1153061704151875741),(1453,14765072517),(1454,16711999717),(1455,16712081639),(1456,91816133959750),(1457,12617949362),(1458,508946894630821896),(1459,508946894631018513),(1460,17181302951),(1461,1153054008375959714),(1462,1040435979809603759),(1463,3800452665382795665449),(1464,1153024870982107281),(1465,140200014921894),(1466,69824827342879),(1467,8855401035659521876039),(1468,14094467253),(1469,69826572509278),(1470,14765432979),(1471,887271255509114888),(1472,14430011573),(1473,1148541612319850653),(1474,11342733384),(1475,9408911461862038347942),(1476,1013430327111630998),(1477,8523710556),(1478,8892371100950437871782),(1479,360328106927792145),(1480,1152951744733560852),(1481,1153054008040399010),(1482,123615100264526885496700934),(1483,1040432131183132807),(1484,77379812776014699077902498),(1485,463918595878494230),(1486,1080963973643952151),(1487,495452589698654246),(1489,9445881521099733713007),(1490,1108016912255041711),(1491,1107986125795221654),(1492,8560329696077853819015),(1493,1013431426019131444),(1494,117659959222405),(1495,100615380787239),(1496,9408911456361728368806),(1497,5172633493306766826251792895574064),(1498,140749770711190),(1499,508966136420106257),(1500,56631627399206),(1501,463926292795432998),(1502,140200014946454),(1503,633902378211985178799935684770),(1504,1121528810648649885),(1505,14093983877),(1506,1121500773102297223),(1507,56631426015279),(1508,100615448461398),(1509,10537312308),(1510,103915929854108),(1511,77380661402830222021550246),(1512,9076883578784258318534),(1513,609136323133309965396133789758),(1514,2023557),(1515,8523726910),(1516,9408947495606255190178),(1517,68916889132202542184505492),(1518,6778396717),(1519,16712007895),(1520,53332622434333),(1521,70126110063686956488917124),(1522,572004985123282975),(1523,125906229469331),(1524,9408663734191759048854),(1525,140752589643991),(1526,92368977051688),(1527,132506252288169),(1528,8486403092793753395252),(1529,77380661380311127124476073),(1530,14647138180724011745284),(1531,122407650373614628820762655),(1532,8855473082259450224692),(1533,70125113953013925757911172),(1534,123705931047060),(1537,824251100920053800),(1538,824257697989820468),(1539,436899746289016849),(1540,66496380738436621734060102),(1541,508962287257034793),(1542,62129185398829),(1543,59380406648868),(1544,508960089106317320),(1545,1153054008510218385),(1546,2150190453584585897409895756611588),(1547,102266460979345),(1548,12617908287),(1549,123314603042287727034376258),(1550,463926290647785513),(1551,436899747496984607),(1552,454893802491289620),(1553,950348591750332548),(1554,47832917008403),(1555,105011816611870),(1556,77078171589914098054824056),(1557,3800421132488084480022),(1558,108312969576589),(1559,463924642386993193),(1560,95117487751301),(1561,7674777890300112208007),(1562,1148536116574019785),(1563,120960373399685),(1564,896286152419237989),(1565,391843407506776071),(1566,1144034165945630846),(1567,8043708269823942959195),(1568,752157768928649289),(1569,7584178256),(1570,3911173669917072728105),(1571,115461875015701),(1572,62129185767492),(1573,15369576595),(1574,876604),(1575,69826572492860),(1576,38085074311364760144543774),(1577,77077913376038260135559330),(1578,4686022487208381456452),(1579,876636),(1580,53881573171255),(1581,6174507067),(1582,6174498845),(1584,508963389318750249),(1585,69827176046639),(1586,90712461066248),(1587,486444287844851717),(1588,463926292795170823),(1589,127008492937417),(1590,30528181174660752589791238),(1591,1153061707440677047),(1592,131954817982561),(1593,56629546868774),(1594,30239858483222),(1595,2029367053930694230052),(1596,1787970838340345860),(1597,6174416941),(1599,56631425687559),(1600,56631627227183),(1601,59380540940324),(1602,463924644199129120),(1603,51682885427219),(1604,15101288629),(1605,59380540940356),(1606,55531578957860),(1607,8523702366),(1608,45641820202892146034229270),(1609,279805582112849196206541570077),(1610,1071983720276877513),(1611,9408924972110828986569),(1612,120960709066900),(1613,572024229395554336),(1614,9445881521099398504638),(1615,59380406452284),(1617,108312969494662),(1618,14430052487),(1619,2576143350272859834476988276908076),(1620,37178638331685655758143516),(1621,127008023060630),(1622,135252682399907),(1623,91812442480648),(1624,14966317118),(1625,97315973308454),(1626,118203875909655),(1627,819752446477123600),(1628,1144011620587798544),(1629,55012139088632878497521751),(1630,1008926177392558228),(1631,1157557605855379484),(1633,2271899778577775274351287710793772),(1634,33854018585804027250196524),(1635,572010485164662857),(1636,77078097884011393944461478),(1637,74357719596932903822712958),(1638,981902380337037398),(1639,436900846203641888),(1640,968389382095954055),(1641,936861435925414024),(1642,77078171670978891011383416),(1643,238715522013962260),(1644,9408947495607328972962),(1646,56631627382820),(1647,12282405021),(1648,34088820334614),(1649,454892702778236933),(1650,1026936177184374916),(1651,463901001544704022),(1652,56630687965263),(1653,572010485164277791),(1654,121502545199136),(1655,53332622442525),(1656,8412697197792869286036),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,436891499952111624),(1660,906210194089666827543604756526),(1661,631424986976031819071848169606),(1662,69825498636335),(1663,132503634845858),(1664,1148550411634647206),(1665,138000857333908),(1666,14832099436),(1667,1080983771162443888),(1668,118210990350469),(1669,4685981959761013784605),(1670,1040453574143320214),(1671,153825243883983492761725020421144304754694),(1672,1144032512785285246),(1673,1044949476249747589),(1674,13154820243),(1675,508966138030718993),(1676,508962289740021777),(1677,7564070402610823307400),(1678,1035897740867788830),(1679,990902431222505640),(1680,8892371100950639263949),(1681,8523395679379461947524),(1682,77380661420849022000152751),(1683,906210194015744717419274641447),(1684,5152341178370925285346085134778534),(1685,2990417),(1686,55531914502217),(1687,71939609694265668510605484),(1688,463924642991120452),(1689,110512260415516),(1690,1144000075715584093),(1691,13490380935),(1692,819754096751468596),(1693,1107986125593673863),(1694,1459208065542299657),(1695,1107986125593895081),(1696,140202431144134),(1697,77078097884011393944461510),(1698,6174695484),(1699,3800484190580187258921),(1701,1153061709118423223),(1702,88859848194340626935234600),(1703,756658070088245288),(1704,905331838540906661),(1705,14429905031),(1706,16712081609),(1707,62871669684270893469147278),(1708,631423777459952433327421112520),(1709,1114245),(1710,1153045214564835529),(1711,572019282331623504),(1712,557138912068617926376648736870),(1713,824251099779203112),(1714,122607224676495),(1715,62129789771824),(1716,7416347802642181816360),(1717,13490364549),(1719,14832099388),(1720,1540277),(1721,12147826821),(1722,14429905044),(1723,1148550411634221218),(1724,14647138180724011819012),(1725,140754199945384),(1726,887301495502028840),(1727,91816133935174),(1728,77077913371533560258347208),(1729,69825498177565),(1730,9933299845),(1731,8117454704923425013893),(1732,74356870735914802328141919),(1733,1035946125218472070),(1734,74357424376962982666748038),(1735,6198763614035793461288),(1736,3800452665381587591199),(1737,1002763471676183598563062243394),(1738,1212551),(1739,6641264766282667524148),(1740,8412530547011919970436),(1741,74357424376962982666748052),(1742,1085495064887869604),(1743,463922444504735782),(1744,6752080344761731047497),(1745,132506252460233),(1746,69826572492892),(1747,508960090045538321),(1748,1085497268072390820),(1749,82473305383045),(1750,86321730297989),(1751,815243901531111464),(1752,74357424264358147099312296),(1753,508966138030923824),(1754,1148550411634614491),(1755,62129320009796),(1756,14765670469),(1757,14765711556),(1758,33539064520742),(1759,90716957876316),(1760,125908847050953),(1761,1035925232349929606),(1762,77380144848956865694474416),(1763,123160135065756),(1764,1153054010859307209),(1765,67),(1766,936859236700815493),(1767,14429610120),(1768,9224480049372071608498),(1769,14765670533),(1770,11342684293),(1771,887312492832915590),(1772,69826370789407),(1773,140200014823574),(1774,9445881516150320775343),(1775,110512261218452),(1776,1108001519562055830),(1777,9445818456959444811977),(1778,120959769223301),(1779,127005875314835),(1780,136904567234743),(1781,13221675141),(1782,13490266262),(1783,9076883578784056991945),(1784,9408884439714182586569),(1785,495452590436966473),(1786,8855419053362740609158),(1787,508950742586228783),(1788,123709958094929),(1789,1013430876867518665),(1790,328789163828887569),(1791,16712122609),(1792,391853304319385607),(1793,9408852890874270728340),(1794,14429905032),(1795,9445881514501254799550),(1796,9445881516150522241214),(1798,125908175888532),(1799,463926291520200745),(1800,7932829615108083712054),(1801,423386197419933718),(1802,1031434826593501244),(1803,279807395501686717186616705053),(1804,1144046262788145329),(1805,6376087612),(1806,1108003719927685270),(1807,495452590638293065),(1808,572024229395415071),(1809,1031448572636012581),(1810,14094540948),(1811,1148544913002610895),(1812,140752589668509),(1813,16712007905),(1814,1035897740129476663),(1815,135254830145734),(1816,1108007568553951367),(1817,1035897740129198135),(1818,980480551227301171746524643357),(1819,1108003719927357575),(1820,9076622340864987152546),(1821,572019281995948063),(1822,1013429776953188487),(1823,1031432070834331698),(1824,67625804152854),(1826,77077913376038260336623788),(1827,8560329692229227577479),(1828,136905708331177),(1829,125906632220841),(1830,21103705455921118287155139763268698156),(1831,1040435979809603750),(1832,1013431976714674377),(1833,132506252443856),(1834,125908846977172),(1835,125908846977205),(1836,5192893615155299808382027507990697),(1837,118209647952019),(1838,13490364561),(1839,1044928033289470087),(1840,10846928735012546469897),(1841,10067542025),(1842,132506252288157),(1843,1153061706366836926),(1844,125907571474579),(1845,131949919002691),(1846,121502545084448),(1847,14765711517),(1848,81917643251765),(1849,59379735519302),(1851,589329584920792349826102902918),(1852,20272877106370138091793196425368715270),(1853,77078245444448234050519202),(1854,2576128490155799620174094440783916),(1855,71335183677961894102401192),(1856,1008924524165496928),(1857,1040457421293019305),(1858,549501282114150470),(1859,56629546967087),(1860,423386197889835030),(1861,1080985420429500528),(1862,16577495187),(1863,67076383744045),(1864,436900845800644625),(1866,1008928926910300366),(1867,50581092057133),(1868,391858251249369095),(1869,11953940559863398596612),(1870,53331481927712),(1871,140752589668557),(1872,906210194089666827543739220009),(1873,633898146455049156636217761928),(1874,125909182669001),(1875,125906229543045),(1876,13490364585),(1877,8560320671284265549957),(1878,945863686035488895),(1879,140200014946439),(1880,1144032512986611838),(1881,12282405028),(1882,8117513257767505510534),(1883,62129185718308),(1884,127005875388591),(1885,57430728615622438757785673),(1886,631424986976139899957829845014),(1887,116010624778388),(1888,1085491217536819362),(1889,125908511432852),(1890,47832447107091),(1891,2150168177011292778917105923964932),(1892,77380661150554418940813350),(1893,633902376145341804362129260566),(1894,1044962122512236653),(1895,17114800343),(1896,572019281996030039),(1897,69826371133527),(1898,508960089106022429),(1899,544722937205072718723442851892),(1900,77077323039681759478710324),(1901,11342610565),(1902,831924723608170158329017245737),(1903,12147892357),(1904,14429888659),(1905,1026920232789540996),(1906,1080973868241920017),(1907,1286280),(1908,436899746758762513),(1909,53331213131793),(1910,887298196967145604),(1911,3800466176181677580310),(1912,139652338819167),(1913,59380137951261),(1914,14765301893),(1915,9372062948129247780895),(1916,702640713217318928),(1917,9408924972660920434886),(1918,846773495492517975),(1919,436900847075713041),(1920,74961886858864553395560470),(1921,1144031959606591520),(1922,8264965586775809491040),(1923,68917036323302428853739558),(1924,109963310866579),(1925,62129185521700),(1926,1144037462869016663),(1927,963856088674574422),(1928,981897982155816976),(1929,53332421533776),(1930,62127776063527),(1932,122060220211335),(1933,1040455223679312073),(1934,69825767161901),(1935,69826371084375),(1936,2576128491667288936085707345477676),(1937,124809335308436),(1938,12080300084),(1940,136904567087273),(1941,1157552659865346183),(1942,147019596829555599771721415410340885545004),(1943,1116979029250982008),(1944,252559716987521837668862312452),(1945,1144037465621504206),(1946,76775645023141753464889494),(1947,423386199231815687),(1948,8781695141205171814550),(1949,262473513614020486333089488900),(1950,8412679160296561352741),(1951,436899747497435216),(1952,792726454156722215),(1954,2028404386586195586886435954900998),(1955,508967237542551600),(1956,1148550411231592500),(1957,1008926177124515936),(1958,4169450601101000327247),(1960,572013781216305199),(1961,454892702778335252),(1963,122060220301447),(1964,1108003718585311410),(1965,118211661512887),(1966,262472305979671133941301526556),(1968,4169401060405856100425),(1969,70126147051756743531069572),(1970,572024230469533775),(1971,572004986935435337),(1972,119687567288493311217205314),(1973,8523210791),(1974,14765596805),(1975,990906280721301637),(1976,454892702644117512),(1978,1071983720276615337),(1979,549493036447842323),(1980,8275485590898055752009130818682912),(1981,144295676237479092629783422816950273032236),(1983,81917307691044),(1984,110511455912069),(1986,14647106643980540108804),(1987,141304357847136),(1988,963883583378350217),(1989,9076766473643772338238),(1991,1062975421308764293),(1992,14765555869),(1993,1108003718115508390),(1994,463904850171043881),(1995,391858251249393671),(1996,1148522921024987298),(1997,1204360),(1998,1499283),(1999,126112335646474244),(2003,328789163828871185),(2004,571987391796207638),(2005,981897982156111924),(2007,279808000370424893023302664236),(2009,463901001746030614),(2010,140754200338633),(2011,127008492937366),(2012,8032114009533614246626035360841756),(2013,3800484172986658979881),(2014,572019281996029983),(2016,1112514465776443560),(2017,13490094225),(2018,981897982156013608),(2019,8412706204991989809284),(2020,1114135),(2021,1026921332502495364),(2022,1153024870982164642),(2024,963850594338021462),(2025,999917327058518166),(2026,50581561843748),(2027,55531914371117),(2028,2150190453584401461496005454520324),(2029,963863238788849750),(2030,66799645494767073151221893),(2031,118210252169382),(2035,90713736257586),(2036,10847144930335655264275),(2037,2576140873485902440565880637571116),(2038,486445391383273513),(2039,508963389520125993),(2040,8523710524),(2041,17181909223),(2042,391858252457369607),(2043,495452590168531017),(2045,454917443333464069),(2046,1286294),(2047,10067517575),(2048,1035941177416278159),(2049,1062975421309026341),(2050,53332622925904),(2051,1153061707239112815),(2052,77380144848953015792959657),(2054,572024229798355023),(2055,572013783632502857),(2056,277331515939669825596911108140),(2059,2150098843603716459575852614696964),(2060,7248535643),(2061,7248240693),(2062,2190762707686417882119095995187244),(2065,62129789599789),(2066,119989097659022580941733892),(2067,262474118076930293647676858374),(2068,67077793497165),(2069,20273019120384028198309662186038214700),(2070,8117414155483945795731),(2071,1008892638194090080),(2072,508946893221715985),(2073,981897982155915292),(2074,423388948615282714),(2075,105015642783906),(2077,572024230469156911),(2078,508963388110798895),(2080,74357719601440902302277839),(2082,7379458818094390100040),(2083,1143983580423577623),(2084,490925348289396781),(2085,1085491217536663709),(2087,10884056434532395089986),(2088,628947897750361596845895303334),(2089,1116958684795887703),(2091,572010485164269597),(2093,1824030971037630470),(2094,74357830281905344559308966),(2096,572024780225306694),(2097,136905372737705),(2098,311992928684886119410523422742),(2101,16711999657),(2102,495452590436704303),(2103,508963389318815791),(2104,121509860581509),(2105,1013431426018943123),(2106,131407545245776),(2107,572024227046481959),(2108,117660966109317),(2109,9408956494009484279928),(2110,70126184003803232857030790),(2111,77077839584549018143350918),(2112,50581091942429),(2113,91812912341014),(2114,21103786620225480697436294949256937516),(2116,136905708314793),(2117,11811676221),(2119,262460819450183661710485979152),(2120,1026921329482301540),(2122,900820540922560584),(2123,1153061703682113693),(2126,140754200338601),(2127,436889300727111688),(2128,436889300593090577),(2129,9187527987483609169974),(2130,1085494517682479270),(2131,851279296895164548),(2132,1116958684124471319),(2133,1117003218305491064),(2135,671091873372586025),(2137,8892407130847169839230),(2138,140753663434957),(2139,8560329707621518287023),(2140,981897982156275784),(2141,1085495618804056136),(2142,2150190454793806905467598824349700),(2144,29140413947945),(2145,328789163828887559),(2146,125906363785349),(2147,3431418694817707868166),(2148,153825243944818340661019213899207897399302),(2150,8560329707622524969126),(2152,311994441502579288907440308268),(2153,1783520567308533806),(2155,124807321936022),(2156,65894242622850079749456006),(2157,9408920465212465315952),(2159,1044961022799741061),(2161,2129894050175089457224518008251721048144379910),(2162,727939572700690847966047551493),(2163,127008962584740),(2164,62127776047141),(2165,8560320695475333660840),(2166,572007736318550042),(2168,1026935627428962436),(2169,32989308690452),(2170,69822218338743175975985174),(2171,9150292207624044707960),(2172,423386197420032007),(2173,56826376417833354746019980),(2174,116004785676310),(2175,69822218338756372330168407),(2176,125908712800453),(2177,887264655956156457),(2178,1747451636101980164),(2179,17614035657403322253988199937570127876),(2180,5172633493308279806085889004290070),(2181,860235361274994719),(2182,75566055071188231870718099),(2183,123160269340877),(2184,51683154124822),(2185,69825095983126),(2186,17613609734229285804612571495567343620),(2188,28412966629535994460815364),(2189,279253417023889449),(2190,571987392802971689),(2191,123155302629472),(2192,9150404781666843664404),(2194,1040432130780577942),(2195,454896551404675113),(2196,1008859098928046103),(2197,8264573738419023700021),(2199,74961813071869564577792041),(2200,125908041670825),(2201,1182078346348020445500741730946190732085747743),(2204,74960780054225079094665238),(2205,116011228913830),(2207,60452489550662669649240095),(2209,139650796011693),(2210,666588274819039269),(2211,8412287309745651900469),(2212,33853833920188962692194320),(2213,887268506998317097),(2215,1008906380612730967),(2216,1080933737074188343),(2217,62128581353501),(2218,65894242622850078675615876),(2219,122106193731488467680346156),(2220,1035897740129394743),(2221,756674562225528872),(2222,1026890540740436023),(2223,1008876141962584151),(2225,6198542908513637957661),(2226,8228004514944346554397),(2227,1144000075715584033),(2228,62871669742819887648219278),(2232,28412966742125985145077764),(2234,4685981958111478079561),(2236,9408915951713541472296),(2237,82473305383047),(2238,508963389520404559),(2239,17046528094),(2241,110621398472192531379150926),(2242,88859848194340627136561192),(2245,436899746759041055),(2246,8117391640234588012676),(2247,11953940563712092479558),(2248,17614299425299583302691257629165535298),(2249,4058747614811174461495),(2250,554003234219024457),(2251,126113435359428612),(2252,2150185501824244315472405742198790),(2253,628942453377734638681794732073),(2254,9127231516),(2255,74357129229031411410845828),(2256,1040449725517078711),(2257,1148541614467727558),(2258,963869284827062324),(2259,302091525060802150676136673326),(2261,262471398731841019023376564228),(2262,17614035662355989179312936250324959236),(2263,13429734148748914237484),(2266,9076811512392852299977),(2268,38085074311364760144429085),(2269,9408884439714182652111),(2270,2292182176090692842454464659079174),(2272,1008918479871639700),(2273,810723254305456144),(2277,13758783636),(2279,1085468127524167842),(2280,5192905997880423025465607060783266),(2281,4538408008819061309486),(2282,279807395686100108130711355421),(2283,2292179711394285029385142635282476),(2284,1153025969889755293),(2285,16712081591),(2287,1044962120633180246),(2289,810695765373911063),(2290,1013431426018992285),(2291,17114800374),(2293,51133398310982),(2295,129757943210147),(2297,1013431975708008605),(2298,2150170653798176453410861072367660),(2300,105014300237911),(2302,1335348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea41e281111bb5 0x62452d81090ba6 0x16ac45a8a1f10b2 0xea615c89ce8213) (w 0x6241e0cc0510c2 0x1b6c08485e103b2 0xf162d588b50b36 0x29742e9c1a912a5)) (q (w 0x273a380c8590dee 0xadc2548ebd01f2 0x22c42e98d2f0eaa 0x75c1e2870110b2) (w 0x166c36d81090bc2 0x174e0c485ab116a 0x174c25985010995 0x3bc1ca87010e5e))) (q (q (w 0x17840eb8189078a 0x22d42cd86db0212 0x2ae440a43c58b56 0x3a4451587f102d6) (w 0x11742b088371166 0x1f2222ec533089e 0x297426581a90a26 0x117439786bf0dd6)) (q (w 0x1bec1e08859072a 0x17840eb81d9078a 0x216452d88bd0212 0x22bc2cd81890db6) (w 0x4262d588b5143e 0x2abc37b868d1f55 0x1b6c0ec85cf10c2 0x376c0c4866b0b36)))) (q (q (q (w 0x22d42cd88590eaa 0x624084866d0b56 0x288c17c43c1980a 0x30141e086c7096a) (w 0x10c486f42f98db6 0x2dca1e0c3950b66 0x12cc7d583c10b9e 0x16ac45a859b0d8e)) (q (w 0x624084866b05f2 0xbe407783950992 0x42605f85ab116a 0x42217cc99f02b1) (w 0xff2084c1890692 0x94c2e5418999d2 0x36e462443c1849e 0x10c628f870c878b))) (q (q (w 0x1d2c71a8ffd1029 0x257426d80f901fa 0x42445b88ab1172 0x1c0c180445d8a7e) (w 0x15dc0af815b182a 0x33a464284df1772 0x12ac25689ff0756 0x63c22e86b10d52)) (q (w 0x322c66e86370c72 0xe2c45a859718d2 0x14fc45588b906f2 0x1c120adc109116e) (w 0x63e28c85770832 0x5b40b591c32339 0x205222ec53f0af6 0x56c22e851d0436))))) (q (q (q (q (w 0x3684460415b8796 0x367c07c81b51bb6 0x56c10dc8af12e2 0x56e29f8109116e) (w 0x86e084821b116d 0x16ae6ef88c312d9 0xf2c22e851d1a65 0x14fc0ad888d0436)) (q (w 0xd247ad845e82b7 0x20dc0ad8f248437 0x2260448eaa82b7 0x25c43568d7f0c15) (w 0x22ca22ec55112b6 0x22d22e7c15b1e92 0x20da2e9cae70bf2 0x174c4578bf108ba))) (q (q (w 0x22dc2e788c10d36 0x3c940ad88b30212 0x8e43398bbe88bb 0xd7c1b18561179a) (w 0xd2439c8b830c22 0x22cc08488590dae 0x253a2e7c15b08ba 0x2fc42e788c117f2)) (q (w 0x22f445b80bf1162 0xa8a2e7c10908ba 0x12344b345d39566 0xbb42b08fab1756) (w 0x2eac72842ed8e72 0x165c1e2460b9f56 0x370445a8109116e 0xf1622e88bd0b9e)))) (q (q (q (w 0x173c1698c051bd9 0x1e6c299860a8d1b 0x34fc33981e91182 0x42422e88bd116e) (w 0x1b1c05f88b10b9e 0x22cc5d583c50966 0x2a2446041e982b6 0x18a4322903705da)) (q (w 0x22340bd88b5086e 0x117445e88b710b2 0xe1424686c30212 0x2eac1e284b31f56) (w 0x182e2e7815b1166 0xf1430586b903d1 0x7a60ad88b31756 0xbb42c585fd1181))) (q (q (w 0x117445e8109116e 0x173c0f484810812 0x6621e2c15b1166 0x9540f881eb004a) (w 0x1e1c4de877318c6 0x2054814863318ba 0x2fe478f89791716 0x2304289852b0dda)) (q (w 0x22340bd82ed078a 0x7a420484390d1a 0x22f42e780bf1162 0x22e40ad88b308ba) (w 0x42608488b71156 0x185a0adc5451d21 0x1ddc3a581bb00da 0x66608488a91156)))))) (q (q (q (q (q (w 0x7a6013802f03e5 0x197a176c6330b99 0x1e7c3ef918f0742 0x14ec29a8f690f5e) (w 0x1f7c6938dbc878b 0x102e4de87af0816 0x1454205839b1dad 0x94c1e285770a26)) (q (w 0x22ac45c86850cfe 0x424454847505da 0x1c46438964878b 0xbf429d918f0092) (w 0x429c17c40498736 0x166c1bc85b90076 0x840388bf11822 0x20543cf8199231e))) (q (q (w 0x144c28a851d0f62 0x22d445c8c870aee 0x223423a80490796 0xee45581091152) (w 0x6dc7a3825d05d1 0x135c62c8a1304f2 0x1e7c8c784d106de 0x12401d85351ed2)) (q (w 0x22ac45c83c50c52 0x11d4084888d1152 0x108c1be887c8077 0x1e240a3878d2372) (w 0x14fc3788ca904f2 0x15dc382870d0d0a 0xec28c86310b02 0x22ac45c847505da)))) (q (q (q (w 0xee084888d1152 0x2fc2024cab11161 0x137a0a3c39912ea 0x22f4024814723c6) (w 0x42445483cb0076 0x22d405f88b11182 0x6b41ef8ef48077 0xa048738d770262)) (q (w 0x25ba024c5f910b2 0x4244548147a3c6 0xf7c23984c48333 0xe641c583eb07de) (w 0x17e402488b70332 0x27aa024c8af111a 0x140a0ccc5e70b36 0x383461783df0732))) (q (q (w 0x22a436185951b82 0xa061c58109111a 0xa0c3428e2303d5 0xe640a342f988f6) (w 0xa0417c87f1100a 0x22f40cc88b7037a 0xec457838b0092 0x42444688a9116a)) (q (w 0xee05f88b11182 0xe6445b81b511a5 0x14fc26f8d911c26 0x20dc08488a9020a) (w 0x5ec45e80bf1162 0xcc453890168093 0x3a2470984db190e 0xbfc41b81050a7e))))) (q (q (q (q (w 0x9fc6a388b70da6 0x5ec45e8049115e 0x22e405f88b10076 0x223445488b31156) (w 0x28ba01dc8c10212 0x2b2c45440498432 0x22cc01d81478212 0x51e0a388b28077)) (q (w 0x15da0bdc73713e5 0x205426f851d0876 0x1cdc41b8b59020a 0x4244548859053a) (w 0x22cc29d81471182 0x14ec2bb41998076 0x22cc45e827f88d2 0x47c03382fc8503))) (q (q (w 0xbe61cd84df01f2 0x14744cf8ac3115e 0x14ec01d81990502 0x1cdc84b41999166) (w 0x230401d88590503 0x22cc28e8815028e 0x34cc24d88ae86fb 0x147401d837d117a)) (q (w 0x25f4442437d9166 0x1ebc3c0803b03c6 0xdf42b881091152 0x22e445985150a32) (w 0x22a21e2c8ab0332 0xe841e2810923c6 0x9c0fd43c58746 0xf1426f83d307ae)))) (q (q (q (w 0x14641fe81091152 0x66445588b90a2a 0x22cc1be85750ae2 0xec56188ae8333) (w 0x664459851d133e 0x20dc55e88148333 0x230401d88590502 0x51e0cc88b3028e)) (q (w 0x66445984751b2d 0x46a0a3c147117a 0x22bc04785ab1f36 0x4242678003028e) (w 0x4c201dcf250076 0xea0a3c29d0bde 0x12ac02441999e92 0x22a405f91a48093))) (q (q (w 0x6660cc88c10212 0x1ce44c888671db1 0x133421281fb8076 0xf7c0fd428187be) (w 0x7a4198901683f7 0xa0c0f882ed1d12 0x321c0828073171e 0xc2998837111a)) (q (w 0x125445787f10c22 0x3bc43081fb091a 0x22ac45c828101c2 0x22c42b681091152) (w 0x118c0cc88bd0076 0x1842001c03b12ce 0x15b40018bab0ac2 0x230435288c10076))))))) (q (q (q (q (q (q (w 0x102445f40038076 0xc0848d388077 0x4002001c0bf1162 0x2e6453240bf88b2) (w 0x3f6a084c327053a 0x17ec07881290bbe 0x2da41378a010212 0x21b44d28a7b06c6)) (q (w 0x1d040e64109853a 0x35cc59041098212 0x10a42268ccc8333 0x44c4300899507de) (w 0x6dc63b41fb8716 0xa062b08b3684df 0x2d021bec8310005 0x26421e2c363239e))) (q (q (w 0x102e29183df8ab6 0x314a211ca7b0005 0xa22ec4990bda 0x126472c44699c96) (w 0x106e20d8a6a88e7 0x126e2ad85611999 0x164429184871999 0x62281d0b50b1a)) (q (w 0x1ca22bac4b71476 0xc022d5c6d30dee 0x173e37a82ad0666 0x111c4de903b1985) (w 0x30a22fec95f0e32 0x2d24341460b8aca 0x217c2ea461187a6 0x19168308ae48c2f)))) (q (q (q (w 0xe4a339c62b11b9 0x44c42f468d8a52 0xabe1578ab48d37 0x1a9629e822300a1) (w 0x1afe4ab8d551225 0x1c064268d55107d 0x28ca3b9d1db121d 0x449c188835d065e)) (q (w 0x1dde0de8fbb04ea 0x35ec0014781912a 0x2d7c48487810f37 0x1ba42fb89070c0a) (w 0x243c3b988c70e7a 0x228c3bb89428c0b 0x3ed44c985f11272 0x17ca3b9cd550dd2))) (q (q (w 0x3d4413a822d0c6e 0x1bb47dd8fed224e 0x24b44b987008be7 0x278c35f87730e7e) (w 0x2132380c6051aaa 0x1c0446a477392e6 0x257a380c6051aaa 0x1cfc4964781952a)) (q (w 0x2b0c6cc8a971f6a 0x1f266aa80df056a 0x1f242ea89bb1b29 0x20ac0018d6b1aaa) (w 0xc6aa83110652 0x278c35f80031ae2 0x24b2380c6050e02 0x77c2f88e2b152e))))) (q (q (q (q (w 0xbd44158347063a 0x175415c80dd05e6 0x1afc0918ded16a2 0x34dc6aa86d113c6) (w 0x4a22f8c7010c0a 0x4342ea80870292 0x34dc6aa85f10d7f 0x17522f8c7010c0a)) (q (w 0x35ac4db8d9901be 0x34dc2f880030562 0x18146aa87011bd2 0x17c68a8891e81bf) (w 0x341a302cce71285 0xea380d0db1aba 0x360c42647c98ac6 0xd246d847df9056))) (q (q (w 0x20160c28f7e8fe3 0x27ec4af818f1cf9 0x29dc12f48158dda 0xce412b86590382) (w 0x158c4f889c4906f 0xc5462d48598dee 0xd061a0851910c3 0x3b0c45191271271)) (q (w 0x144c513487d9bbe 0x3db449c88a3110b 0x5242ea8ec31db6 0x228a446c10f0226) (w 0x385449c8a1d1586 0x2914164818501aa 0x1332454c2a7121e 0x22ae28987032296)))) (q (q (q (w 0xaf63d58bf70579 0x1eae1538c3b0956 0x26f43d58a4f123d 0x1e3447b890f0872) (w 0x1ab415e47ab9292 0x17542d4891f008e 0x1434099837918d6 0x341c7b684cd02ae)) (q (w 0x255c42687ab1d16 0x22ac60786370ee6 0x9bc3c68c451286 0xa9c47b8949031a) (w 0x284418d83150622 0x20ac0758ac31146 0xaf648788a9063a 0x4842f380f90c09))) (q (q (w 0x39a4361873b146e 0x143616c838b1c1a 0x228c28682bd1271 0x243c0758a111586) (w 0x22a418e882b054e 0xedc33885d4857b 0x9540e1450d8972 0x70e153897f05ce)) (q (w 0x43c0a481770ba9 0x158c3fa41778226 0x1f2468346058daa 0x21ac36a8f87091a) (w 0x5242664671925a 0x1564291858b07b6 0x223443e43db8772 0x1e023b9c31d0292)))))) (q (q (q (q (q (w 0x1dcc41591f30a66 0x19c44ab83db0052 0xb641db83b10772 0x45444ab43db925a) (w 0x1dce29189908ce3 0x3e1c59790db0e02 0x24b41ed891f0ce2 0x247c0bb8b8887b7)) (q (w 0xf7c4ab884d164a 0x2cbc38046718a46 0x13c2380c92d1f0e 0x2134592891f02ee) (w 0x133403e814882ef 0x1234294838507da 0x1c044ab81771a0e 0xaf449683db0ce2))) (q (q (w 0x14a412d4177921e 0x3b8465285d484b7 0x36542ea42bd9ad6 0x35ac4dd8ea91622) (w 0x5de48781770006 0x32f21edc51d1055 0x2d0c8c646718c0a 0x15ec7fe80eb0a26)) (q (w 0x20ac559880702da 0x1c3c2a287431b06 0x1afa380c92d05b2 0x34dc2ea46bf8222) (w 0x1afc4e782b91186 0x243c06f870112ae 0x2d8a35fc17711aa 0x524091470194f6)))) (q (q (q (w 0x1afc42647819a6e 0x1eae1558f768d7f 0x17523e4cf2112bd 0x175243ec119022e) (w 0x1e04169888d821a 0x243c0bb88d51a6e 0xe240b9864882ef 0xa743038dc50112)) (q (w 0x1d32044c4990e82 0xedc68941739636 0x27b458143898bda 0x157423046778cee) (w 0x1d045b544618762 0x19dc350474d8022 0x40dc1a38353048e 0xd4e36e84990e82))) (q (q (w 0xd8a33bc28f23a1 0x1d041a986770e82 0x1b0421a46778dba 0xd242af8afd0e56) (w 0x19dc0b944358dba 0xe2421a80110dba 0x19de3a080890932 0x10d433b83530e99)) (q (w 0xe2404480110e82 0xc747f840898932 0x10d6258899c86a7 0xf22321c2970c85) (w 0x14a47b7856b164e 0x1d041ff84030b12 0x22400680110932 0xcc2f68a688ad7))))) (q (q (q (q (w 0x148c7b784cd0792 0xe3400684990026 0xece1d986228cef 0xecc00681511b45) (w 0xe346e6838d0cee 0x5dc044856b0932 0xdc423983c48113 0x104400c801d08ba)) (q (w 0x1b5c1a48c6f1c12 0xac46cc41518e82 0x16402b82ee8767 0x1c24188835e88bb) (w 0x14cc376895f065e 0x4dc4d385910a26 0x5445f784990e82 0x5463258bd6826f))) (q (q (w 0x4de044813702ed 0x45c57b81b10051 0x13c400c44738dba 0x46636e8119096e) (w 0x46416e84731c21 0x21d42ac8de28233 0x46425891b50822 0x5dc3a081370dba)) (q (w 0x17b48ef40898112 0x1d0459780888233 0x20ec0bb408982ee 0x367411f9036826f) (w 0x17bc7e681d306c6 0x2dd448944b7853a 0x15ae1978349107e 0x1d046378e092171)))) (q (q (q (w 0x2f5473f8fc68c47 0x374c84a46778d6e 0x1a4c259867705a2 0x219c2c990b90d32) (w 0x2e4c8258b6b179a 0xd8c14b89f310d2 0x244c3768a170e82 0x2dac188856b0c46)) (q (w 0x5dc3a08903026e 0x42e209bc08910d2 0xb4659d90b517d6 0x4da311c62906a5) (w 0x2240bb874105a2 0xd0c7959044826f 0x21a425b8de70bde 0xc242b5890285a3))) (q (q (w 0x7645cb82ef0d8a 0x54a1a1d0950f9e 0x27c25bc32b21f6 0x12426d409f842e) (w 0x33f476984df031e 0x3e408a89031de2 0x2a8c40e809f224a 0x24142de890b11b6)) (q (w 0x21a448986ed026e 0x360c41f404981de 0x1240018cdf103a 0x244c09b89050686) (w 0x15ae84a81228687 0x20fc28e85451661 0x1240018cdf103a 0x3e74489890b0ad6)))))))) (q (q (q (q (q (q (q (w 0x5dc39b8137120a 0x28941528b968093 0x63484a87cf103a 0x1244d780ef01d6) (w 0x3e741a185e3120e 0x5dc16888950e6e 0xa965a682ca8093 0x147415289851225)) (q (w 0x29545b5881d0622 0x241443481770092 0xc4454b4049826e 0x337c5b18913103a) (w 0x241400182b11062 0x1b5c3f842d190d2 0x4f45518bcd1226 0x12b41d54343857e))) (q (q (w 0x240c77884df09b6 0x3e484a81150042 0x63466143ab9216 0x6d40f881ef0452) (w 0xeac08f82ef00ce 0x236c4c285190a2a 0x40347f888951216 0x244c48482d10dda)) (q (w 0x4dc48281770092 0x1cdc1aa80eb0ad7 0xc441a1881d14aa 0x2414434817705a2) (w 0x30521a1c049026e 0x383c51c87ab03d2 0x39fc48189070b2e 0x1a5c34886b70dba)))) (q (q (q (w 0xc6c13a82971682 0x236c2b5835b062a 0x1bb444a82bf1216 0x244c551881d01d6) (w 0xb441a18b6b0e6e 0x21a40bb80491212 0x20fa0f4c137120a 0x1a46197895f0a8a)) (q (w 0x2dac39b891303d2 0x4dc43489050686 0x1d1c2b541e982ee 0x2a8c40e80eb0d22) (w 0x4dc48282d11226 0x21a40f482b719fe 0x1cdc1b142d182ee 0x33fc16883438692))) (q (q (w 0x5dc43481e9056e 0xeac4ec8b0083d3 0x146428e8515103a 0xc444898869130a) (w 0x2414e890906b6 0xcbc710883e85a3 0x2448986ed05a2 0x24140bb804903d2)) (q (w 0x337c0014049826e 0x3fc411882ce83d3 0x34ac31e42318636 0x26f2168c41908fa) (w 0xdd21d5c335067a 0x15ae2638b7d1dea 0x5045c5818f1c99 0x1bb44c2831f062e))))) (q (q (q (q (w 0x3a409141418a3a 0x2e9c38040e991e6 0xac436e81151672 0x4940478d1e862f) (w 0x15ec289851d133e 0xc5c7788a1501d2 0x2612074c70f0006 0x12218fc95f2116)) (q (w 0x6845fd40e981d2 0x181c5c2808f0412 0x144c68f41a1853a 0x2f8440f469190e6) (w 0x23ca34bc3291082 0xca434b86911cba 0x6845b1870f1de2 0x1240bb831701d2))) (q (q (w 0xeca074c0030562 0x38320d0c0f11186 0x130417b86b901e2 0x68675488710342) (w 0x4440868d6b1035 0x12409b80e90342 0x35dc6e140498006 0x24c2074c35d1336)) (q (w 0x20c20d0c8711062 0x18ec3c242f782fe 0x110c32e87d90f16 0x1a9c37785c70b92) (w 0x1474386870918ba 0x254447f882f128e 0x40dc1268b6d05ee 0xac40da817f14f6)))) (q (q (q (w 0xc9c19483110342 0x248c55e885085ef 0x20bc71c851d0dba 0xc9c17b8b731116) (w 0x6860d082b10652 0x4dc0d0803f14dd 0x32b407442f782ee 0xd2439b8eaf16e6)) (q (w 0x1240d082f70dae 0xc158813702ee 0x3a601984068093 0x7ba0d0c28f06b9) (w 0x14647f542f7830e 0x1e143ca833e862f 0x12ee25d801c8767 0x272a260c55b0b55))) (q (q (w 0xb6448085d50572 0x224c06a88aa8b8f 0x26f231dc18d181e 0x18ec6054691959e) (w 0x19ac1de84e68d2f 0x1ade24a859289cf 0x44c0878b571c21 0x3842380c4b105b2)) (q (w 0x1d1e2588ce501c2 0x1d1c6f580ef15a9 0x12c45168b5d10be 0x3392380c2d90e02) (w 0x303a3a3c4c920f2 0x63440b874d8a3a 0x1e0631589b301d6 0x36543f9808106e9)))))) (q (q (q (q (q (w 0x13341bc8b670252 0x236429e85770a26 0x1d1c25a847513c6 0xb6438088c90f02) (w 0x41ac4478b5d119a 0x28b446388d51196 0x1a5a3a3c6cd15d2 0x32347ae47818c56)) (q (w 0x1fc644288568f2b 0x2d6a1a7c34f16d9 0x43409485d519da 0x255c6c1882b1ffa) (w 0x213429f814913c6 0x2042ea4149925a 0x3ac7fe8129021a 0x5ac0b6882b100e))) (q (q (w 0x198c496884d0292 0x33920a4c74705d6 0x1f7c36380eb16aa 0x52451689e312ae) (w 0x5265ae82eb125a 0x2d3a30bc87d0c2d 0x185e43e86170572 0x5260a48701123d)) (q (w 0x2932331c45b0bb5 0x3ae453d430f861e 0x2d6a3efc2b114fe 0x3ff484a81291a0a) (w 0x217c3a6881c90bf 0x278c489862b031a 0x425451e89d08e9b 0x14f43a680ef01c2)))) (q (q (q (w 0x174a3a6c9e31226 0x1d3448145d38e66 0x2044e8474d920e 0x48c0948d95021a) (w 0x522434c0eb10bf 0x5b442248738f02 0x274243ec47513ae 0x3bc070909100f2)) (q (w 0x245c43e87ff10be 0x21f44f1893c90fb 0x1d1c5ae874d10e6 0xe023a6c7010292) (w 0x1d321c0cf0b0836 0x35f4266474d945a 0x147440980eb01c6 0x278c55685770a26))) (q (q (w 0x1c04516889508ea 0x38e835874d0292 0xc16c87df1f95 0x1d1c8358b5d01c6) (w 0x39607289d081c7 0x1c061978b751085 0x286c3ef80e5178a 0x24c416c82b11d72)) (q (w 0x185a072c91513c6 0x3942588bdf061e 0x1c142898b5a81cb 0x3ac6ca81290122) (w 0x24c4376882110d2 0x2922187c9c10e66 0x634315830f063a 0x249407280031132))))) (q (q (q (q (w 0x41ac3a38149145a 0x38e07182eb16ba 0x39629685250025 0x29920a4c4991d45) (w 0x2d7c071430f93fa 0x185e1cd8a9081c7 0x131a3a3c2470c91 0x14d4888474d9d7e)) (q (w 0x203c83a85b48fbf 0x19cc49e859b0bca 0x28b44898475007e 0x1d32407c2eb1262) (w 0xfc40780031372 0x3bca3a6c37912ae 0x3924453480f863a 0x1b9a3a6c6cd0e9a))) (q (q (w 0x1d36366874d0bd6 0xde449e862b14f1 0x2d7c4ab874d0a26 0x1a5c001474d96ba) (w 0x18ac34b88a690e7 0x3afc5bc487d92ae 0x1cf443e80031372 0x24f47f9906b007e)) (q (w 0x7fe3a6803f03fe 0xe4e00990710725 0x1d3608383a309bd 0x407243ecfe901b5) (w 0x44c2ea48859582 0x22ae574892c9153 0x1a5e31586971131 0x1040928ad51759)))) (q (q (q (w 0xc59180f11ae6 0x22ac17589250d2e 0x1b3437385eb0bca 0xbae83580e305ba) (w 0xda417282af05d1 0x19ac70342af85ba 0x17ae7eb8f2c8bcb 0x1632335c8a91a45)) (q (w 0x1a6c1b846978e3e 0x27246dd8dd301c2 0x30ec8cc48a98962 0xa9c16e836904de) (w 0xc6c88a48af831a 0xb1c458c2dd06d2 0x19ac0878d229167 0x22a42898da48cd7))) (q (q (w 0x22a65af82d9109a 0x22a4071897305d5 0x22d64b988449153 0x38c5ae82eb1152) (w 0x22a476781fe9153 0x2b8c7cc8ae09153 0x7fc592883e916f 0x22a4071890313c6)) (q (w 0x479a45cc6cd1626 0x1bb444246cd8d9a 0x3b4c30d86530caa 0x133245ec2dd06d2) (w 0xc4cf8b230082 0x147428a8519117a 0x38c29e85770a26 0x11d436681ff20d6))))))) (q (q (q (q (q (q (w 0x10645c862b05d6 0x346b9811b0249 0xb7459180f10bbe 0x225c4398b5d01c6) (w 0x22a4835862b0082 0x245a020c8b90796 0x2d74454804122ba 0x17c436681ff01c6)) (q (w 0x22a45af86cd03fe 0x12cc3d3404181c6 0x327c8a28a4881c7 0x27545d441ff8c56) (w 0x3c6078800285d7 0xdca2f8c51d1f3d 0x4362072c0e520e6 0x1b3624684811c7a))) (q (q (w 0x36623d3c01322a9 0x7ca439cce50d8e 0x3bd475f48a98506 0x28a07bcc3701ee) (w 0x28e05b80b30476 0x15ea059c0191be9 0x2ca45cc53d11e6 0x149629690730a4a)) (q (w 0xff2059c01d0165 0x34643f4447188e2 0x201a45ec82b1046 0x14d480248bf9dca) (w 0x1e9e00c87a68a6b 0x12ea460c6531425 0x3241b842bb8576 0x3262628dd30a22)))) (q (q (q (w 0x2ca25dc7811045 0x22cc17348db891a 0x1e1c88248b3854e 0x23fe2ad80b291ef) (w 0x1ade35b858d10ce 0x164c2c6849511fd 0xc6c824870691ff 0x259639f8a5092a7)) (q (w 0x3f124b6c38d20f9 0x1b5401d496f8ab2 0xca619480029327 0x223a4d2c6cb1bfd) (w 0x225c41a8b251382 0x2694453873d137e 0x26be87884c4934b 0x1c7c4d9d1010989))) (q (q (w 0x2c944df88969373 0x223c41a873f114e 0x463a398c73115fe 0xa4ddc62b0c62) (w 0x3ef441a49c99ae2 0x26944518041113a 0x278c45387311132 0x43c5e187ca8e63)) (q (w 0x3ac7fe81291b2a 0x44046dd49a58962 0x275628e91649397 0x1b547188bed15a9) (w 0x38948e049d78962 0xcbc41449d99b5e 0x32f426385050e52 0x4f42b6831d17da))))) (q (q (q (q (w 0x12c427680f91c62 0x375a414c51d0daa 0x14143948345064e 0xc6d78cbd098e) (w 0x15b442a89d71052 0x12c436a8e31027a 0x275e1aa8dd69053 0x29ec33682bd078d)) (q (w 0x14144eb872f1bae 0x36bc4ec8cbd098e 0x38c409e856d10aa 0x1cdc25886d509d2) (w 0x29f444d43c79052 0x2fb43358ad5072a 0xc18e8c93113a 0x147442a8891078e))) (q (q (w 0x228c36a84b11c62 0x229c4ea88290e6e 0x38c45f68cbc878f 0x12c41e384090aca) (w 0x229c09e856d0daa 0x3d1431b87b0878f 0x35c06c8e990e96 0x281c38686a90dde)) (q (w 0xa9c18e8e970e12 0x1c2421d8ac88a0b 0x20d221dc31d0a0a 0xf1e1e388970776) (w 0x13f414b873716b1 0x20a640988a310aa 0x38924eac0eb1421 0x3f1425889d781d6)))) (q (q (q (w 0x20a44ecc5650ac6 0x5844bf48299026 0x27ae2bb85812316 0x27c644a89ed88ea) (w 0x30d44fed0711ed9 0x27c400149ff8962 0xde42668b790a26 0x27fc44a847507a6)) (q (w 0x260c1cc810f0f96 0x12c40758e2f1eae 0x20a441a89d90daa 0x20a645383c71026) (w 0x224444a913f038d 0x24344de41c7913e 0x226c31581ff1fae 0x227c44880eb1c1a))) (q (q (w 0xe9c4a989bc9307 0x234c418889d0006 0x63c0e389831146 0xe640da8331066e) (w 0xb9435484a90d5a 0x136c3ef84df1c26 0x14fc082897d21f2 0x71e42a889f1122)) (q (w 0x20d2418cc751bed 0x204c4148897038e 0x225a0e3c8a7078e 0x223c2998d4f0436) (w 0x1cdc43488a2878f 0x223c0b588131566 0x1bac383482990aa 0x19a435087270c52)))))) (q (q (q (q (q (w 0x204c60983111602 0xa8439b88550a3a 0x28ac2bf88a308c6 0x1b5c74887ef1052) (w 0x225444783c70692 0x21a444743c7906a 0x48a414ca630fde 0x223c7b680eb1806)) (q (w 0xf1c469c51d1026 0x2fb48e543c78a26 0x4546ed89cf1c6e 0x3f124c1c4b10dae) (w 0x260c10d85630aca 0xf1c8b1421b911e 0x35a24c1c21b112e 0x273c08f8f810572))) (q (q (w 0x5b46c287ee93b3 0x300c41a853f0af6 0xe848bc872e93e3 0x41c42bb83d70a66) (w 0xdc3f784cb08ee 0x16444a87cb1b5a 0x1b0436382b900ce 0x273c6ed811f13b2)) (q (w 0xd2436b80eb13e2 0x204c44b83c7111e 0x229c0e3821b1306 0x229c39c858e80b3) (w 0x259a0e3c0591132 0x229c0e385610a4a 0x71e02c88990cf2 0x15847e2842513b9)))) (q (q (q (w 0x16444c88a70ab6 0xe8c78a90268437 0x229c39c8e28878f 0x71c10d80591132) (w 0x164c2b0871e838f 0x226439c821b8b22 0xf7a292c8a700b2 0x12342408fc50e3e)) (q (w 0x123602c8899114e 0x163e2af814f0d2d 0x282444786d70545 0x109426680d5135a) (w 0x204c38f88ff094a 0x19e44538739038e 0x149424680591132 0x30ac1e382e88d2f))) (q (q (w 0x20d44478105079a 0xcbc1a48c5d22a6 0x1a5c4338e670a26 0x123444a858f112e) (w 0x1ce444f852508c6 0x204c45380591132 0x156c2c641c7838e 0x86c243871f1f8a)) (q (w 0x16444c8739216a 0x1660e388a3114e 0x223c02c915b112d 0x71e33c83cb0112) (w 0x16419d8cb10b11 0x19e41e58089111e 0x378a044c741106a 0x1d0438f808912de))))) (q (q (q (q (w 0x71c3a08b3b038e 0x71e4af80588113 0x144c0e3833b11a5 0x16404488990a8a) (w 0x1fbc0758fc2838f 0x15ec0b5816d1026 0x22444c8545038e 0x162044c83500b2)) (q (w 0x228c2a2882912c2 0x71e41a80590112 0x20d40b58ceb00b1 0x71e0e388130a3a) (w 0x86e69b82d31ac5 0x228c02c89791139 0x3f1402b8cd285a7 0x3c6c5798cab1c7a))) (q (q (w 0xee441a833b05a6 0x71c44c808900b2 0xba6258821b111e 0x55c3e581331f89) (w 0xc444098f6d1bf6 0x2e2c7f883530a26 0x3b0c001889b0c56 0xba45f682bd04b6)) (q (w 0x226404488a300b2 0x456c02c4089838e 0x225c10d8133911e 0x35450440898112) (w 0x153419c87c2838f 0x2cd45eb81452052 0x1c6a0a2c6ed1e3e 0x11942b7878b0fb2)))) (q (q (q (w 0x96e1c590ea8437 0xa9c17280f91f15 0x20d44c6833b0006 0x12c436c8af30e3e) (w 0xb4c3a08b3a857b 0xb4e41a80590676 0xb4c174c71f098d 0x2a7c40942d38962)) (q (w 0xf1e4d680eb054e 0x363a169c2d301aa 0x48c0948d95021e 0x13ac03284e2879b) (w 0x123608a845f1fa6 0x2a6a271c53b199d 0x158c6ac45258a3a 0xad400145898812))) (q (q (w 0x1b9c2d88d98856b 0x1ae426680f71d7e 0x254a07bc4c70d8e 0x4447ff458f8d62) (w 0x1a322d8c88f17da 0x318c341468d81de 0x11d417646978caa 0xf623e5c9bd0f86)) (q (w 0x1372414c41b08de 0x3a1c68788bb018a 0x359c1e783d10e96 0x40ec34b86352052) (w 0x1bb4107865518c6 0x372c038806d0896 0x14cc2c58928818b 0x310c8bf893508c6))))))))) (q (q (q (q (q (q (q (q (w 0x1edc3d5420f8cf2 0x1734190878f11ba 0x40a4237851f0c9a 0x18d43e5874b0836) (w 0x3fc45c58513041e 0x1bb438780c51426 0x372c038806d0896 0x3e143cc833e818b)) (q (w 0xbb43c482111af2 0x257c56b84db079e 0xfec255854709b2 0x3166e58071018a) (w 0x207c2958d8713b9 0xc446b88003063a 0x2102107c0ef0e12 0x2722190c5470a96))) (q (q (w 0x1ce40a7433f863a 0x44c655414f90d6 0x151e12b825e87f7 0xa0cdc19b0005) (w 0xb5c00145cd92d6 0xb5616a800285af 0xa191c3230005 0xb6c0014327864e)) (q (w 0x3b6076800285b7 0xcb2158c2b10005 0xacc001432d857e 0x68e0d180028567) (w 0x6b20d3c1a70005 0xafc0d941ad857e 0x1a5e4c680028367 0xa3cccbbd0005)))) (q (q (q (w 0x2e0400147cb96f2 0x25ae570800291a7 0xa4b7c2bf1799 0x1cb400149839642) (w 0x177e2ef80028e5b 0xa4c6cb110005 0x2bec00149899312 0x27665ed8002935b)) (q (w 0xa4f8ce570005 0x396c00149ff9bae 0x285e75680029403 0xa50ccb2d0005) (w 0xdb40014a1b9a12 0x287e5f3800286db 0xa511ceb50005 0x3b7c00141cd839a))) (q (q (w 0x28b67848002944b 0xa51dcee30005 0x3aa400149c39386 0x28fe7e58002947b) (w 0xa526d0c50005 0x18940014a5b9c06 0x299658480028c4b 0xa534cec10005)) (q (w 0x3f040014a6b96c6 0x29c668f800294df 0xa539cb7d0005 0x3abc0014a799a2a) (w 0xfa61f4800294f7 0x2f8a110c2210005 0xafc21b4a7d857e 0x6ae0d58002886f))))) (q (q (q (q (w 0xa53fcea70005 0x340c0014a899912 0x2a7e75f8002952f 0xa552cd730005) (w 0x4240014aad9d66 0x15ae2b580028213 0x19da0ccc1990005 0xafc7b14677857e)) (q (w 0x22de45b8002955f 0x96a439c8730005 0x3dc001425b857e 0xa3458080ae8007) (w 0x269a057c2a105b2 0x3de24c87410866 0x26f215fc2792185 0x152c1d54433866a))) (q (q (w 0x8641eb43ab8aa6 0x32cc08f4ab1887a 0xcdc3c64ab586c6 0x1d443b2810b0662) (w 0x2ed48ec400b8016 0x3a0c03188528217 0x1d962f4859b1e6a 0x214e33c86df0c25)) (q (w 0x2ae648f886d2095 0x215c5a08dd1122d 0x1a6444b8677060a 0xd8c4f9829719fe) (w 0x14cc285895f065e 0xf2c4368b6b0a06 0x3fc431485230966 0x33346378923063a)))) (q (q (q (w 0x248a285c741090e 0x126c2898857930a 0x142c3a085030b26 0x2ae441d881f063a) (w 0x21b45348137123e 0x14bc059450b923e 0x36cc48a49f38a4e 0x2af6199894a9573)) (q (w 0x15841a4873915a1 0xbbc58e86fa9593 0x144c1074acb8246 0x2f24077812916b6) (w 0x248c376886d1596 0x2e2a565c915041f 0x38a4289881f1c2e 0x248c21c88df10ce))) (q (q (w 0x1c2418e881e959f 0x34a2568c5130a56 0x7c479e81b50b36 0x1fec03982831152) (w 0x162c24084891206 0x2b3c1aa89c915a2 0x14cc19089190db6 0x2f5c4af864d0caa)) (q (w 0xcbc2858679112e 0xd2449186ed068e 0x165480d85ea868f 0x18542a5862b189e) (w 0x240c3b28841122e 0x2b2c240844d068e 0x19e436f88df1236 0x1954329864b0e1e)))))) (q (q (q (q (q (w 0x2454285864d1232 0x4a4075881e868f 0x379c48b8fdb1a16 0x192c46f891b1eea) (w 0x1d96285864d1232 0x207c565c0eb01c5 0x284c2098353199a 0x194c46f891b0f86)) (q (w 0x50c7ae47c38caa 0xc0438482c90c62 0x1f0c18a82a92036 0x14cc38a858b068e) (w 0x2b4432988df1236 0x1bb432689190442 0x21021a3c9150a16 0xcbc10787c3066a))) (q (q (w 0x884387834712be 0x2454285864d1232 0x13145e48de0868f 0x83c05991010d1a) (w 0x13d4190895f065e 0x19e41108ad1068e 0x246436d86ed0e1e 0x83e48a850b0c9a)) (q (w 0x313c40f863b03d1 0x83c48b8d0b0c56 0x237c48d8765112e 0x1552107c9150a16) (w 0x40a4420854b0aa6 0x1bb41078bd7166a 0x245428588df1236 0x2f2401882a2841f)))) (q (q (q (w 0x2cc294868d11fe 0xd7c1b18c6f0472 0x1b5c1a487391592 0xc410789228063) (w 0x21b448a850b0cf2 0xc457f89208063 0x39c42634031922a 0x1f8a107c4b31512)) (q (w 0xe5425a82219b2a 0xafa11cc4cd098e 0x1dec3a981970376 0x18c48e987af07fa) (w 0x1c2438680d70dde 0x144c295881f1d2e 0x53405984390472 0x19e446f891b0b3e))) (q (q (w 0xa9c163802b01aa 0x15b401888c9140e 0x3540ff89168473 0x15b401888c9140e) (w 0xa348b442398472 0x2448808489014e 0x177c50f8a790a52 0x2ff455287e30332)) (q (w 0x272421181291b2a 0xf2c436823901e2 0x664291820e8333 0x6662b680311192) (w 0x15da107c51d0a09 0x187c107853b0876 0xb741b4851d0e12 0x120446d420f863a))))) (q (q (q (q (w 0xb6c2898dbe8473 0xc4452442a393b2 0x4e2151c62b0546 0x3c6c4c941398a0e) (w 0x157c2c88dc90472 0xedc6e6850c857f 0xd1e6f290f68643 0x274221dc0ef154d)) (q (w 0x33441e581371ba6 0x10d423945058962 0x2ca239c5050036 0x378a282cd610cf2) (w 0x142e2ac85078e82 0x38cc4a387391325 0x288c07c850b12fe 0x12c42ba8af50fea))) (q (q (w 0x3c6c467855910f2 0x154c316450b88e6 0xab4543903b0b4a 0x250c17286ab0d5e) (w 0x3e4283833b1266 0x3241dc884709d6 0x1314263894706f2 0x21e428586b50daa)) (q (w 0x13d478d8559119e 0x11cc1b483f70962 0x118419d81508193 0x5463f3805d108e) (w 0x3dbc46784c7018e 0x120457983b1128e 0x11cc2588a4f09e2 0x31c0648504818f)))) (q (q (q (w 0x62063c4b1133a 0x3261dc84f11712 0x171426283710226 0x31c2588f6d01c2) (w 0x31e25884c7086a 0x4022156c31d1535 0x250a1fbc741053a 0x10d64a389331b4a)) (q (w 0x11ce49e8db712ad 0x12064668db711a9 0x148c00e810f09e1 0x3a2282c0c70a52) (w 0x3834074c3ed1e32 0x3a2283c4b10716 0x376442240e98986 0x322c31581768a17))) (q (q (w 0xf2c24084730a16 0xde416c8507149e 0x192c21a84b10992 0xe342ea805d08c2) (w 0x1b7428380e90992 0x13c42ae8af3236a 0x2cc11c8029149e 0x148c28984b105b2)) (q (w 0x17628280c70a52 0x3a4264838d02a1 0x31c4a388cf10f2 0x293c02e84990a0a) (w 0xec42ae8af309e2 0x54625891b50dba 0x12c40748987080d 0x5441df85c50762))))))) (q (q (q (q (q (q (w 0x126428280c70aba 0xc74469405d80ba 0x468c61e86ed0e12 0x4c819837306e2) (w 0x141402e801910ea 0x144c29185290a56 0x51202ec4b1018e 0x254c66240c79da6)) (q (w 0x137c4be89990432 0x183417140e98dda 0x54673e8bd6828b 0x1b5437b85630e49) (w 0x7ac1168ff08763 0xb5a1dfc1870636 0x6f40a242d78d76 0xcbc8038b18828b))) (q (q (w 0x2b5c8424145828a 0x10d62a88b35123a 0x12da230cf2f023d 0x4041734473842e) (w 0x61c4a041bb8376 0x21ac21389908903 0x17e42d944b78abe 0x482282c3870c7e)) (q (w 0x2f22283c07d0226 0x107c31e450b9686 0x1556679885c8a1b 0x4a22bacbc90f31) (w 0x162e0788a1f1fb6 0x2a240a6866f1999 0xe5477645a581e2 0x108c2d283292382)))) (q (q (q (w 0x308a2efc0f110da 0x177c8e58e2514fe 0x339a2efc0f110da 0x1c2448c80f90d56) (w 0x283c28786d301a6 0x286488088c90b5a 0x29e425a85751b8e 0x3c40078a73056a)) (q (w 0x1474188858b112e 0x21b421185a5122a 0x34e2ef8329103e 0x11d42c0816b1081) (w 0x162e146835a8a1f 0x27220d0c7370341 0x144c34b40d381a6 0x34e18880d310ae))) (q (q (w 0x1b1c25a8a7f0441 0x34e4e480f101a6 0x2abc2f38fb31231 0x7ec46480f9112e) (w 0x12cc39d8d3b024a 0x1f8c35c86c70d86 0x7ee4368c4b1c1a 0x1ce42818199123d)) (q (w 0xc7440889230936 0x232440f80f913f2 0x24540188bfd0246 0x12d4712890310da) (w 0x34c0fd8d950fc6 0x2d4c27a87ae8443 0x4f40b58cbd0a36 0x14e43d745038ada))))) (q (q (q (q (w 0x146e2c0857b08da 0x11d41b18737123d 0x58c3fd8577015e 0x7421c851b02da) (w 0x140c40f80e30252 0x237c48d8e970f1a 0x12d426385131c4a 0xb9419b8331065e)) (q (w 0x248a057c2a71206 0x3e417280af0676 0x48c4fc82a70246 0x23245e48122815f) (w 0x36543f18221015e 0x1fea057c0d303f6 0x21040948fd1180e 0x240c21d8513001e))) (q (q (w 0x8865d6812283f7 0x7ee0fd80870251 0x2bc0fd80310441 0x7ee16b86e4815f) (w 0x7ec110c0f91f65 0xc439f81231192 0xcc01a8085112e 0x15b40208919122a)) (q (w 0x29bc37340339ab6 0x42407883e910e6 0xcc4368a51123e 0x1cfc0208919122e) (w 0x4263bb88968067 0x4248318965123d 0x245c02089190066 0x15b401888c90e7e)))) (q (q (q (w 0x26ac37240339242 0x248439f80330213 0x7ee19d88408067 0xc446486ed0e32) (w 0x10448c864d0ada 0x278c0ba8923123e 0x992019c9210066 0x55420484030942)) (q (w 0x3c00680e7012a 0x240c23a8d5e801f 0x248c01989150892 0x10448c862b0e66) (w 0x1b94490873d123e 0x39e4909089122e 0x23240aac9611081 0x26ac3658ef10da2))) (q (q (w 0xcc48a892101ce 0x5d6551881e81cf 0x144c28e899f0005 0x24840738033122a) (w 0x2484073879a8007 0x1bb4001870887d3 0x34c48b40039246 0xfa439980028943)) (q (w 0xe49089c90622 0xc0198aa31229 0xfa649089e31246 0x1fea0fdc1fb1f29) (w 0x6f413a82a11bfa 0x2d644b989228a07 0x2f0446488410a06 0x21b448f80df0e7a)))))) (q (q (q (q (q (w 0xcc48a80411232 0x207c49080e7112e 0x7ec44b450387d2 0x39c49080411232) (w 0x2ba084c9210212 0x245c1f4881f01d6 0x42439989230be6 0xcc48a88df1236)) (q (w 0x10448c80e7112e 0x1b442e941099242 0x24547788b7a83f7 0x19e40fd89230066) (w 0x39c1f4881f0a06 0x2484020891910da 0x232408480028067 0x3c3c60740038066))) (q (q (w 0xce48b862b0546 0x24540c2819b034e 0xdf44d682db123e 0x25fa073c83310da) (w 0x39c197810990de 0x69e0b58ed481cf 0x7ee0758a09103d 0x39e07380d501e2)) (q (w 0xc442118e710211 0x21b4197834b01ce 0x24540d3884081cf 0x35456189030332) (w 0x108c5808a07103e 0x28ca084c86d0622 0x16fa0d3c25904ba 0x1ebc86891d31e26)))) (q (q (q (w 0x18cc3c686310886 0x69c3c687a31376 0x245c3418469054e 0x246c5db862b0c66) (w 0xa8e23d82fb11be 0x245c5618a530b75 0xa9c68b86290c56 0xa8c0e68903123e)) (q (w 0xa6c4d189150ff6 0xd7c1ad873904ea 0x39c0bd891f0212 0x732084c92310da) (w 0x3cea151c3111516 0x3a5c38686f10c56 0x3d0453043e98e12 0x2f605d80bd1fb6))) (q (q (w 0x1d3c3788b45032d 0x11a40c9918e88d3 0x1e1c3bc87a1073e 0x1d6406d875d0ec2) (w 0xfa428a8519017a 0xb1c09e81850056 0x246c153832d140e 0x11d418881e311be)) (q (w 0x7341518903122a 0xa241b1835b0e72 0x424109821d049a 0x248c073817b123e) (w 0x9e40d38682817b 0x5ee06a81fa8213 0xe02057c917015e 0x1e8c39c82751572))))) (q (q (q (q (w 0x1e34353835f06b6 0x9f42d3831118ce 0x302c7a9862b04de 0x246c86080af031a) (w 0x2f444b892301ce 0x3e455a40af854e 0x281c0de80d514c2 0xd7c6bb83111232)) (q (w 0x39c436873706c6 0x2bc48f41fb912e 0x2be05e892303f6 0x7ee54b82d715dd) (w 0x240c48c85e7170d 0x7ac48b8073037a 0x7ec0c28a4903e6 0x2da413a82670ff6))) (q (q (w 0x247c0738363116e 0x108c188889706fa 0x18ac250426790da 0x1ce448a851d0e1a) (w 0xc44194881f04ce 0xb541598aec84cf 0xcc0d5859b00c6 0x6d40de811f1232)) (q (w 0x24540f981eb00ce 0x296c13a8185046e 0x247c073835b05b6 0x99c44b886d06fa) (w 0x3c4436837d123e 0xce05e8923015e 0x3242057c90d231d 0x63428640bd81f2)))) (q (q (q (w 0x39e105827d2036 0x6ae39b886d0549 0xf120b9c99b02e5 0xd2436b81ab0012) (w 0x2648f873710da 0x6ae464870f0065 0x291211bc8330e55 0x240d542678622)) (q (w 0x6ae0758e0c8013 0xfb41da86fb0251 0xe2c62584210e76 0xace18e88168547) (w 0xa8c1e48063024d 0xe2c1f983ed0bce 0x312c210873b0962 0xb6e21385308547))) (q (q (w 0x4a21c0c4290c8d 0x312c21084bf0e76 0x23b43578c60876b 0x24a418e8cd70592) (w 0x2264493892d1042 0x1abc63088e8878b 0xb3c16481870316 0xf2613c903c830f)) (q (w 0xfa63818f3f1425 0x1fa420984850f4d 0x1a1429a8283137a 0x207c4ae83c907d2) (w 0x61c18e83150636 0x1492234c4630952 0x11a44154485863a 0x103c24288251026)))))))) (q (q (q (q (q (q (w 0x179c0238463078a 0x3e441ba80d50bf2 0xed47b68e5504b6 0x1b342588dcb0716) (w 0x312c25984210546 0x10a422687a684b7 0xe2c300899507de 0x108439d84b30d86)) (q (w 0x235a1dac2a31896 0x96a207c84f1462 0x173416d425b876a 0xa8c366825b13e2) (w 0x312c21086c70966 0x2454242881e84b7 0xf241f486848547 0x1fa413f847b0506))) (q (q (w 0xc5441288131056 0x3ba21daca9b090a 0xed41e243e988f6 0xed602385130546) (w 0x14a471e8c330165 0x1f46e0838b1d4a 0x96c3108c4b0baa 0xfb402f803888d3)) (q (w 0x20ac1e4908e80bf 0xc5418d88251026 0x15dc29f8a9b090a 0x315c02f84630b02) (w 0xed405582a3078a 0x11c28980d51b96 0x179c723405f80fa 0xfb428082da8547)))) (q (q (q (w 0x1f408983b909d6 0x2854253405f80be 0xfbc6e3842700c6 0x1f2c02f86012262) (w 0x11a403e82a31c1a 0x37043108c4b0baa 0x17e1c5825b0356 0xdca151caa312b1)) (q (w 0x1f61f983eb00fa 0x20821dac8f30b01 0x3540d583b5055a 0x370423185131c1a) (w 0x17e403e849d0932 0x17c2108c4b0c42 0x17e1c5825b0f96 0x6ae25a84b30f4d))) (q (q (w 0x1af437b85051e95 0xab6004892284b7 0x1c9a1c5c7371a49 0x414c49043b593b6) (w 0xf26592884e878b 0x25621f5cb75109d 0x1ce42c843f38792 0x2b7426c4427a0f6)) (q (w 0x11a629d864f074e 0x36c407c85bd01d1 0x6ac34c86771102 0x18a428988670b26) (w 0x33fc7f88709056e 0xd8c18e896f052e 0x24744478a6916d6 0x1d0441d8835164a))))) (q (q (q (q (w 0x2b5c409867910aa 0x1644af832f0dda 0x2264551814081d3 0x224444f805901d2) (w 0x42d47e240e99026 0x239c3a085591676 0xb4a0a0c961111e 0x14cc22f888f057a)) (q (w 0x50625880590282 0x20d2106c4b10419 0xaf402c41418282 0x2fb417442bd85a6) (w 0xe64322889d0f5a 0x157c2ae8af9114e 0x239c36e81150a66 0x228c25882bd111e))) (q (q (w 0x29405141418282 0x1bec07580ef00f2 0x28e24483ff10aa 0x225c0918c030265) (w 0x28e05181411b0a 0x121c3a08b3301d1 0x2960448141112e 0x20d2099c311067d)) (q (w 0x147c28b8633086a 0x228c09989851fe2 0x227c4098059014a 0x2960a088971122) (w 0x27741bc887b16c9 0x1d0445182bd81d6 0x1fbc044889510ce 0x28e052852b0146)))) (q (q (q (w 0x2c94074904b111d 0x22402c88350aa2 0x2960a0889710aa 0x133421281ab098d) (w 0x12941e385b081d3 0x35404480a50146 0x28c38f84c485a7 0x226a174c2d3084a)) (q (w 0x4cc68582cf2006 0x227c15e80f11026 0x228c04488951122 0x109406a8059014a) (w 0xb4c24a87ef0852 0x1c7c07482e90d86 0x56440940e98146 0x226c0ff8d0b0622))) (q (q (w 0x12cc0d59101085e 0x224444f84cd098e 0x29445180a30e3e 0x3ac40942bd80b2) (w 0x224444f8d0b05a7 0xaf405288a300b2 0x3c4311843685d3 0x26e436180eb1026)) (q (w 0x100c174889b0722 0x16407480a30e3e 0x18c421a40e9857a 0x3c45608353106a) (w 0x1bb44518891113e 0xaf40a0889700b2 0x28c07480b309ea 0x28e15e82d3014a)))))) (q (q (q (q (w 0x204a026c04d0ea5 0x1640f486ed141a 0x223c1588a6b0622 0x162052c0a31132) (w 0x2940518899151e 0xa840eb8864814b 0x2acc44e87431106 0x223c19787ef1b42)) (q (w 0x1c3c4b98b751d22 0x14fc0448059112a 0x1b7c42a8813106a 0x162074c0a31132) (w 0x226405280e91546 0x151448e40a58146 0x35d4547888e81d3 0x204c052889701d6))) (q (q (w 0x28c44c80591546 0x1fbc4798a7480b3 0x22444a89a5079a 0x28c44c80f10186) (w 0x16405288970962 0x226297809c80b3 0x16602c87311149 0x28e631824f11f1)) (q (w 0x13e519804f12fd 0x2482052c6ab1d2d 0x25c449040c387e6 0x114482041419222) (w 0x355c0538224849f 0x13c79840a787fe 0xb4e2568b9a857b 0x28ca174c3311301)))) (q (q (q (w 0x124a19fc33920ee 0x11121e3c7b108fe 0xf3621e86570a9a 0xfc21f9ca8d0e11) (w 0xe921f8c85d16a6 0xaac0c58187182a 0xb2416786af0552 0xf4c011804c830f)) (q (w 0x173c002404d87b2 0x281c52280d90286 0x1bb44c289fb067e 0x455a1d2c31d054e) (w 0x1e3219cc33913f6 0x41fc2ee4403a036 0x2e2c46c44358bb2 0x11162898a02886f))) (q (w 0x207a22fc0331191 0x3b4532851d03d2 0xcc46480310aea 0x34c48b870f0012) (w 0xc444e440ed9246 0x76c0ed130a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14362280022),(2,1182075622925584638699248678375628351238979588),(3,532376483951850966704941203551),(4,140202094755926),(5,17614015394803177156301048845757890564),(7,594278926820349149864434663557),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,8043748802220925706402),(24,117660025880662),(25,117656200593463),(28,8154397711225463095432),(29,77380661402831324217852123),(31,17047003262),(32,2040039),(34,72544293816364385661157509),(36,100612830724148),(37,262463237633904823839481896966),(38,123615616863447787264712722),(39,34088551882759),(40,2150187986168168849249794175631432),(44,1376296),(46,15101255881),(47,1876169),(53,508946894765039623),(58,31133049948873632766033936),(59,2656412220204165152772),(62,70125372288514443420254340),(68,923341288241266833),(73,1207024624592855044),(78,8117490733720443977873),(79,779209057131184261),(81,572017632728195119),(82,67626139557933),(83,515045625116864774941070033041),(87,802219301596277655278585479241),(88,932341889620869256),(89,131956026753228),(94,5571511255235857670194),(95,126457260597391),(97,1144050659156230199),(98,38387564128778438303883273),(99,38387564232379373621624887),(100,8302003219252859027591),(101,8523427206779433664659),(102,963870386218524806),(103,1085494519158989007),(105,125908443381812),(111,16711024712),(113,14698127508),(114,68010231742054406217244806),(115,13429734139950069620777),(116,69825498406943),(118,117653918892084),(120,1220660),(122,89618654216292),(123,1085491218744918152),(132,4169324478868675223593),(133,9445588750284677685398),(140,1085494517279514710),(149,36874525164759746403885085),(150,4501419935184466468893),(152,9408924972660920287408),(153,499741),(155,123707339964488),(156,121508518396059),(160,74961296923356459604623382),(162,77380661294669605875671081),(163,1148550411634475177),(164,77380144830938617283666056),(166,125909182554260),(167,140202833797327),(168,2576138398512259912545276376047660),(170,963840145554587703),(173,572010483889201169),(183,53332622417937),(185,633899657944387576351117729954),(186,7895909094915056517173),(187,16107044936),(188,1153054010859290829),(189,963852239645368373),(193,8855504629449087942778),(195,18777495630917637206067979594068467732),(196,1010191112391524742975638306882),(199,67076719624269),(203,10773348923201055662084),(204,8301998665617734443068),(205,95119098552372),(208,1148550408882847919),(209,125905424130100),(211,61026586763311),(213,14161658060),(214,774711505958502453),(215,1026915284316102788),(216,1108009218089869462),(217,1026915284114505781),(221,247725470047789063),(225,17614360195764928077464281604348329988),(226,262460819745340580137078677510),(227,81917307691037),(228,88859811120687052333850660),(230,15033770036),(237,819750800968704134),(238,62128782958640),(239,1035923583082487942),(240,1035927981531652230),(253,5192928280497422868791362279571508),(255,81371444584508),(262,15101255837),(263,3579060193707361107997),(264,1806001728584532012),(268,8523472967),(269,1416263396513094116433585431682831959747797058),(271,508960090515800137),(272,680100172273197097),(273,69824827506767),(274,102266259734690),(277,8707894651365021565092),(280,69822545502228),(282,15570641059),(283,1153061708313116844),(284,1080987620258488521),(288,14429520007),(292,1067474069576982676),(295,9076843046387410673871),(299,30239925592079),(301,631425289023086849181066272864),(304,70126183859670450447646854),(305,860288146155643045),(306,7674773355910401163398),(307,103907540246564),(309,76775645059170552631640265),(311,247725470450524196),(312,16040190086),(315,17614360210620208143006427687684194308),(317,9187478466033005797508),(318,3959857188),(319,508960090381541455),(320,1153061708514468047),(323,33853833920188962826453008),(337,9372062948129247764509),(338,9445881516150924697762),(342,117656200806486),(343,32038821863774984626946052),(344,12282388532),(345,819740898182479925),(346,12013690932),(349,9076816011044274528403),(350,16948995738812707946740435164724346884),(351,1153061707440644297),(352,4501446951832683716645),(357,9408924972660920082594),(358,16712081577),(360,277331515718223329419927584784),(361,463918595274096659),(362,103366039601204),(363,135800693096500),(364,1966243),(365,1008927827197304988),(367,2576145827059780384436795417837623),(372,391845606865674271),(373,74357498236005668173193351),(374,62127776047145),(375,104465886920854),(379,238715522014035976),(380,5460673146664767840329),(382,436896997912944648),(383,74357719596865824150069253),(387,136904298799273),(388,8560329705974398378119),(390,140200350507184),(391,77380144857964065150337189),(395,314470321470447075263718572076),(399,96765546840156),(400,8855477605105967636676),(401,12685107252),(403,12684992564),(404,12684861492),(406,851282595698409525),(412,14905541226988338339893),(415,572024226576769071),(416,787367949727834877763980214302),(417,140203907276976),(418,140200551743650),(419,74961518288809287799062648),(423,1148544910854865071),(425,69826236555293),(427,65798935919912940940135833984479313924),(435,80273342496835),(436,1491011),(437,2150158273491089243907087965470759),(438,14765711412),(439,30226798351064124178899015),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(446,140203907104820),(448,131957301846188),(449,1459221259950268420),(452,8892371093253386739845),(453,9408965512754818957487),(455,83021383000134),(457,981897979001733253),(459,1026932878649892996),(466,2576128493178446165561949890519058),(468,140200014692499),(469,314468810017930061362114166815),(470,12027736546106405347334),(471,98531217821736868141146180),(472,1153061708313092311),(473,32038858770779428822024222),(474,633902378359595186575514108066),(477,53332152672285),(479,571986292754423846),(480,56629546852399),(482,1117010363385913439),(483,152464114680003253823326610698850307424272),(484,1116962534630023223),(486,572013783364001862),(493,1080949679992873053),(495,140202833838299),(496,391858250309730311),(497,74357535124984168784773257),(498,9371954918370624258196),(499,463924641380319239),(500,508960090381066257),(501,1116962534630023230),(504,17614238526070640830823786998963372063),(505,115456908689429),(507,1085497267669508265),(509,127008023060615),(510,15053020595190753755202),(512,923326993851793540),(513,14905455658594747138092),(514,14462814841979846115358),(515,932334193106534532),(517,17114603739),(518,986377388634980484),(519,74960116002972969394937897),(520,119860593524899),(522,1459221260285812740),(523,51132458672198),(525,8187912261),(528,15369576611),(529,103915527094324),(531,9408956494008477646968),(534,508962286787174429),(536,59378795773981),(537,21103644591356310488466181658297860127),(538,5172623585556725316543522345894022),(539,1144014368158744630),(541,15369732229),(542,8523489359),(543,64987179291709346206105745),(546,121504222584861),(548,136905708085417),(549,572019280922140745),(558,104465886683271),(559,117659959017558),(560,9150292208173934755960),(564,508963389251969103),(565,436900846203306001),(568,1010191111911868859714204352529),(569,779209057131184268),(575,2271892347914856037619194541916176),(576,490921499461754888),(577,77380661380308926490812592),(578,53329870954516),(582,1035949974515802280),(583,1085495067304075400),(585,14647165198473687015494),(589,9408852910117939150934),(599,1801492083522560018),(603,140202833797325),(604,127008023060627),(605,8412417921279389409308),(606,38387564200849228427616297),(608,9445881510652964200638),(617,38387490413867435091746860),(624,31133308234814212823916566),(625,436896997912944672),(627,1153061707843297487),(629,122060220711062),(632,1013428127551529110),(636,123314344747336098625716290),(637,262472305979617089645590052891),(638,9408924967162288111778),(643,118210990080135),(645,905324140952739926),(647,64681700750443066367221789),(666,53332421566544),(673,436899746759172127),(675,33247747683392912806502438),(682,551278538056528997677131735270465764425760),(683,2555846082366163931527589801771038),(693,8117310575441093902388),(700,614061785242710221537623482400),(706,9445579739229950722070),(708,9408947489558740263112),(709,104466222538897),(711,67075779764269),(716,218259904036963),(718,15436906723),(720,4501496501875354517541),(721,1148555360108077278),(725,9445881510652762874046),(738,1335399),(739,77077876324901582950940804),(743,571990141984759834),(744,819750800968704151),(746,131951194325124),(749,1071984270166769830),(754,9445881510652964102334),(757,147019596829555599771721415410341086969902),(760,3579087196611078569988),(761,2576128494085657178724621535846441),(766,172883715333817579719282907070393343229996),(769,5460483971288075116553),(770,140202431144086),(773,9408956492909435781240),(776,4990044759106894406187790411268144),(777,74962256284648831390654481),(778,5030631864864080937448332884230327),(779,172881555277430152351164507339966281793580),(784,14094508165),(786,1026941672595103796),(787,262474118076966323544475885574),(791,508966136688746544),(794,65799361937179488204363274760380432425),(797,486444289187291177),(798,13429734148748914294828),(801,9445818460806594502829),(804,130307430383788),(813,13503521126143398363182),(814,13503584177088541343790),(815,13503584176538181550126),(817,8560329704324594188454),(819,77078097640790622163222690),(821,8855477608954727776388),(824,77077286110167010842427540),(825,508962287793905705),(826,1144046262788145343),(830,97927160843879767234625585),(836,8707908163813708087502),(838,15101173893),(840,172883715414947216320500868356935667630124),(843,14765670452),(845,127008023134343),(850,2576128493783278118354723858382920),(859,9445881515600766533777),(863,131956428636232),(868,1148544910854635655),(880,69826371051599),(881,67103426737414140121596054),(892,125351506649129),(894,7248552027),(896,1008911328415055959),(901,139647976980508),(904,1416251145350842234205020179713939033307627524),(905,2576128489248662452534512252690452),(909,110621398517234025747955790),(910,807167736395659413864101257225),(917,1153061708313116862),(918,963868736682508340),(930,1751936540138848260),(931,130307430383805),(932,1769950938648330244),(933,1787965337157812228),(934,423386198628032519),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,631419243840500862888850063522),(939,56630687752199),(940,2213857015963588902918),(941,3350797),(943,3252501),(945,77078097870495644843958422),(947,3350811),(951,3318049),(952,3350817),(953,140202833854683),(954,3219749),(959,3252519),(960,62129185398825),(961,3350823),(962,1769972931565568044),(963,14352044320389790793794),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(969,9150666047628426797232),(970,2150185510892663882269600275267612),(972,140200014692404),(975,3252549),(977,3318085),(980,3252551),(981,549493036447866899),(983,14942340130748496445506),(984,14610298737421724516418),(985,1824007332880343058),(986,1787978535861379090),(987,224307217989731),(989,3318097),(990,136904097587350),(991,2150187981331801415933833607741446),(992,80273342496875),(994,4686022494356817854511),(996,2576128489249031423448632088969260),(997,14094467124),(998,1026900988382969956),(999,900800198816596040),(1000,1143994578694602878),(1006,69822882403525879189782660),(1007,53332421566486),(1009,963850593599782998),(1010,819735405523927094),(1011,1035908187637710950),(1014,657604719426961424),(1016,55529364168745),(1019,1040435979809554582),(1026,90719708962869),(1031,59380137893917),(1032,571987392802840598),(1034,2576128492272010163367046256451637),(1036,1085481869137510536),(1037,1008886589873487968),(1044,549501282114150408),(1048,4169324483266855952406),(1049,17114325164),(1051,572013781216280623),(1053,16175079629),(1054,80273342496798),(1061,140202833830071),(1065,8449153783441192722449),(1068,5172559208745083154613084496306308),(1069,1008926177392558213),(1070,2150175606767148711559750597574688),(1071,100615247241329),(1072,6174498869),(1073,7932780075512048377919),(1074,855780697901908125),(1075,140752589652175),(1076,100615851221105),(1077,140202833797328),(1081,8412616109905939562548),(1082,123709890871459),(1083,572010484829118496),(1085,1212425),(1086,5963711797206095015914077228802052),(1087,1153061707440586959),(1090,20273019115432268041168146584536784942),(1092,22542538678277),(1094,1080964526017396868),(1097,486444288650321940),(1104,26391030702085),(1108,508929300297293832),(1109,1121531563252514912),(1110,1031448572636463213),(1111,32040260853933970167242781),(1112,262461726476630302804435681284),(1113,262459913014059858620387049476),(1114,1026890540740517943),(1116,5756032739169220132951),(1117,2474706541639984282934696663859250),(1118,72543961594816075254857756),(1119,8855337954478413062225),(1120,314470926228558829303919755310),(1121,13490110597),(1122,14765670557),(1129,14430011444),(1134,486444289657053225),(1136,454900949786730537),(1138,1085494518890438791),(1139,14899929271),(1141,4685981954812607651913),(1143,1107986124788383891),(1144,631419243951127285784712102050),(1145,85771571437601),(1146,1117012568181407864),(1147,262473514794756239832709087236),(1150,1116972980930379896),(1152,887309742778802308),(1158,62129655373895),(1166,69825297080351),(1173,4685981958111276490793),(1178,131948576776265),(1179,8275537588913694137928542201675842),(1189,21103644531929143198848045331077283846),(1191,55313042229331244914237510),(1193,67073766473773),(1197,463922444504809545),(1199,8523595838),(1200,69825297047583),(1201,22064408967093362268119046),(1202,9187491928450087575653),(1203,140202833838288),(1204,8301818554073333604496),(1205,1153025969084309556),(1206,70126184003803228830482565),(1207,103915594154037),(1208,463922444504735766),(1209,69825498374175),(1210,1148550411634647238),(1211,1071984270166614182),(1212,69826572509246),(1213,1153061708313116883),(1214,51682885394454),(1215,34088551882774),(1216,391847256133115935),(1217,990880987457028148),(1218,8523579452),(1220,115462210887732),(1221,60480052568134),(1222,110512194084916),(1223,8227905456096194584631),(1224,140202833854684),(1227,1040449725517078678),(1232,8892267487368790024334),(1233,102266461036706),(1235,1153054010859290825),(1236,30240126828564),(1237,136905774579798),(1239,8412706204992325353604),(1240,1004356049392238624),(1241,1031445275578351822),(1242,16712007863),(1243,136902688039081),(1245,11953999126450435334214),(1246,262470492037476332793191841836),(1247,17181909207),(1248,17181909175),(1249,896305396288897076),(1250,7933005284632488460420),(1251,10537320584),(1253,1031445275578392782),(1254,118209782268051),(1255,140200014921878),(1256,80273342496881),(1257,1044947826982305928),(1258,13758963869),(1259,14094540957),(1261,1148522920622260386),(1262,15101100189),(1263,69825498669118),(1264,116010759012502),(1265,2089209),(1266,1085498367919530129),(1267,8523251549349388402833),(1268,1144019321397624999),(1269,3579082725449527631903),(1270,34155733486834875422384159),(1271,1153045213625245893),(1273,131956228079773),(1274,9150157083689620267063),(1275,118207634505758),(1276,83021986971678),(1277,69822679785517),(1278,113263187828869),(1279,887312490618208308),(1280,118207835955252),(1282,67076719288349),(1283,32989040254996),(1284,30240126771220),(1285,454896551270359060),(1287,9076816019291618295955),(1288,112713432014996),(1289,34156176199688194714189870),(1290,13490110609),(1291,945863685833744436),(1292,11946721332),(1293,118210989957172),(1294,454896551270432809),(1296,10537205893),(1297,8117513257766230212660),(1298,9731874868),(1299,454914143926263849),(1300,572010484829143110),(1301,508960090515644448),(1302,109962505379892),(1303,2271904730338006202848682145497134),(1304,4685936895723972141087),(1305,34088551882790),(1306,1085497268072390852),(1307,8855482116403384385732),(1308,454892702644117542),(1309,1026918582850715700),(1310,13490266164),(1311,1026921331629785140),(1312,62129185620016),(1313,508960089106333764),(1314,32989040255012),(1315,11990861078954968186946),(1316,62129185456164),(1317,69825498636350),(1318,125906363392052),(1319,140202162643145),(1322,1153054008040243357),(1323,1080989267109191734),(1324,7181492294),(1326,1148555905367113890),(1327,4169401049959085973521),(1328,30240126844950),(1329,508960090515300369),(1331,1080989268317151304),(1332,1085491217536663604),(1334,1116993323036344440),(1336,990902431222399028),(1339,56628540219439),(1340,13154541620),(1341,140200014569524),(1342,70126110014145709307101237),(1344,127007083225214),(1345,900799097895395409),(1346,990895282651799685),(1348,15101288500),(1352,172881555277430151444359448653753261342764),(1353,1044961022799282309),(1354,1080933737073991735),(1355,137999716352052),(1356,1802373),(1358,59380406575140),(1359,116009483796532),(1360,572010485164728400),(1361,69825498357789),(1362,9195003956),(1364,69825498431519),(1365,120960373522453),(1366,12282265652),(1368,69824290562056),(1369,1153022120793710737),(1371,69824156344390),(1373,1143995677668605968),(1374,21103644531930654356122563617545666566),(1375,67077793423452),(1376,67077793030189),(1377,13490266260),(1378,423386198426705951),(1379,436896997308817439),(1380,140202833731767),(1381,1794205),(1382,508960090515644445),(1385,1013430876867518663),(1386,14430011540),(1387,8523595823),(1388,9445818464106941358256),(1389,4685936913317500280854),(1391,495452589698629654),(1394,572024230469492830),(1397,8117414164280441471121),(1398,631419243840446821342454792354),(1400,16711950551),(1401,1040455223410835663),(1404,135254360244374),(1407,16711950519),(1408,103915527094429),(1410,60480052568102),(1411,1117016417478754424),(1413,127558852305022),(1414,314470321470415540720478142508),(1415,56630419439654),(1419,1148550411634589886),(1420,495452588557656105),(1422,1368199),(1423,752170964343382117),(1426,69824827285535),(1427,9408924972109419585698),(1428,1153022121733275805),(1429,67627347927110),(1431,140752589529289),(1434,8523726942),(1436,14429905059),(1437,1153054010859249871),(1438,1153045214363574429),(1439,140752588611665),(1441,13490167941),(1442,67077793423420),(1443,609136323133165828765366542398),(1445,12818833502),(1448,1228933),(1451,1720453),(1452,1153061704151875741),(1453,14765072517),(1456,91816133959750),(1458,508946894630821896),(1461,1153054008375959714),(1463,3800452665382795665449),(1464,1153024870982107281),(1465,140200014921894),(1466,69824827342879),(1467,8855401035659521876039),(1469,69826572509278),(1471,887271255509114888),(1477,8523710556),(1478,8892371100950437871782),(1480,1152951744733560852),(1482,123615100264526885496700934),(1485,463918595878494230),(1486,1080963973643952151),(1487,495452589698654246),(1489,9445881521099733713007),(1490,1108016912255041711),(1494,117659959222405),(1495,100615380787239),(1496,9408911456361728368806),(1497,5172633493306766826251792895574064),(1499,508966136420106257),(1500,56631627399206),(1501,463926292795432998),(1505,14093983877),(1507,56631426015279),(1508,100615448461398),(1509,10537312308),(1511,77380661402830222021550246),(1512,9076883578784258318534),(1513,609136323133309965396133789758),(1514,2023557),(1515,8523726910),(1516,9408947495606255190178),(1518,6778396717),(1519,16712007895),(1522,572004985123282975),(1524,9408663734191759048854),(1525,140752589643991),(1529,77380661380311127124476073),(1530,14647138180724011745284),(1531,122407650373614628820762655),(1533,70125113953013925757911172),(1534,123705931047060),(1540,66496380738436621734060102),(1541,508962287257034793),(1542,62129185398829),(1543,59380406648868),(1544,508960089106317320),(1546,2150190453584585897409895756611588),(1547,102266460979345),(1548,12617908287),(1549,123314603042287727034376258),(1550,463926290647785513),(1551,436899747496984607),(1552,454893802491289620),(1554,47832917008403),(1555,105011816611870),(1558,108312969576589),(1559,463924642386993193),(1560,95117487751301),(1562,1148536116574019785),(1564,896286152419237989),(1565,391843407506776071),(1567,8043708269823942959195),(1568,752157768928649289),(1569,7584178256),(1571,115461875015701),(1574,876604),(1575,69826572492860),(1576,38085074311364760144543774),(1578,4686022487208381456452),(1579,876636),(1580,53881573171255),(1582,6174498845),(1584,508963389318750249),(1585,69827176046639),(1586,90712461066248),(1587,486444287844851717),(1588,463926292795170823),(1589,127008492937417),(1590,30528181174660752589791238),(1592,131954817982561),(1593,56629546868774),(1596,1787970838340345860),(1597,6174416941),(1599,56631425687559),(1600,56631627227183),(1601,59380540940324),(1603,51682885427219),(1605,59380540940356),(1606,55531578957860),(1607,8523702366),(1610,1071983720276877513),(1611,9408924972110828986569),(1612,120960709066900),(1613,572024229395554336),(1614,9445881521099398504638),(1617,108312969494662),(1618,14430052487),(1619,2576143350272859834476988276908076),(1623,91812442480648),(1626,118203875909655),(1627,819752446477123600),(1628,1144011620587798544),(1629,55012139088632878497521751),(1630,1008926177392558228),(1631,1157557605855379484),(1633,2271899778577775274351287710793772),(1634,33854018585804027250196524),(1635,572010485164662857),(1636,77078097884011393944461478),(1637,74357719596932903822712958),(1640,968389382095954055),(1642,77078171670978891011383416),(1643,238715522013962260),(1644,9408947495607328972962),(1648,34088820334614),(1649,454892702778236933),(1650,1026936177184374916),(1651,463901001544704022),(1652,56630687965263),(1654,121502545199136),(1655,53332622442525),(1656,8412697197792869286036),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,436891499952111624),(1660,906210194089666827543604756526),(1661,631424986976031819071848169606),(1662,69825498636335),(1663,132503634845858),(1664,1148550411634647206),(1669,4685981959761013784605),(1670,1040453574143320214),(1672,1144032512785285246),(1673,1044949476249747589),(1677,7564070402610823307400),(1678,1035897740867788830),(1680,8892371100950639263949),(1686,55531914502217),(1688,463924642991120452),(1690,1144000075715584093),(1691,13490380935),(1694,1459208065542299657),(1696,140202431144134),(1697,77078097884011393944461510),(1698,6174695484),(1699,3800484190580187258921),(1701,1153061709118423223),(1702,88859848194340626935234600),(1704,905331838540906661),(1705,14429905031),(1709,1114245),(1714,122607224676495),(1715,62129789771824),(1719,14832099388),(1722,14429905044),(1723,1148550411634221218),(1724,14647138180724011819012),(1728,77077913371533560258347208),(1729,69825498177565),(1730,9933299845),(1732,74356870735914802328141919),(1733,1035946125218472070),(1734,74357424376962982666748038),(1736,3800452665381587591199),(1737,1002763471676183598563062243394),(1738,1212551),(1741,74357424376962982666748052),(1743,463922444504735782),(1744,6752080344761731047497),(1745,132506252460233),(1746,69826572492892),(1747,508960090045538321),(1748,1085497268072390820),(1749,82473305383045),(1754,1148550411634614491),(1755,62129320009796),(1765,67),(1767,14429610120),(1770,11342684293),(1773,140200014823574),(1774,9445881516150320775343),(1783,9076883578784056991945),(1784,9408884439714182586569),(1785,495452590436966473),(1788,123709958094929),(1792,391853304319385607),(1794,14429905032),(1799,463926291520200745),(1800,7932829615108083712054),(1801,423386197419933718),(1804,1144046262788145329),(1805,6376087612),(1806,1108003719927685270),(1807,495452590638293065),(1810,14094540948),(1811,1148544913002610895),(1812,140752589668509),(1813,16712007905),(1814,1035897740129476663),(1815,135254830145734),(1816,1108007568553951367),(1821,572019281995948063),(1823,1031432070834331698),(1824,67625804152854),(1826,77077913376038260336623788),(1831,1040435979809603750),(1833,132506252443856),(1839,1044928033289470087),(1840,10846928735012546469897),(1841,10067542025),(1842,132506252288157),(1843,1153061706366836926),(1845,131949919002691),(1846,121502545084448),(1847,14765711517),(1849,59379735519302),(1851,589329584920792349826102902918),(1852,20272877106370138091793196425368715270),(1853,77078245444448234050519202),(1856,1008924524165496928),(1858,549501282114150470),(1859,56629546967087),(1860,423386197889835030),(1862,16577495187),(1863,67076383744045),(1864,436900845800644625),(1866,1008928926910300366),(1867,50581092057133),(1869,11953940559863398596612),(1870,53331481927712),(1871,140752589668557),(1872,906210194089666827543739220009),(1880,1144032512986611838),(1883,62129185718308),(1884,127005875388591),(1885,57430728615622438757785673),(1886,631424986976139899957829845014),(1890,47832447107091),(1891,2150168177011292778917105923964932),(1892,77380661150554418940813350),(1893,633902376145341804362129260566),(1894,1044962122512236653),(1896,572019281996030039),(1897,69826371133527),(1901,11342610565),(1902,831924723608170158329017245737),(1907,1286280),(1909,53331213131793),(1911,3800466176181677580310),(1912,139652338819167),(1915,9372062948129247780895),(1916,702640713217318928),(1917,9408924972660920434886),(1918,846773495492517975),(1919,436900847075713041),(1920,74961886858864553395560470),(1921,1144031959606591520),(1922,8264965586775809491040),(1923,68917036323302428853739558),(1925,62129185521700),(1926,1144037462869016663),(1928,981897982155816976),(1930,62127776063527),(1933,1040455223679312073),(1934,69825767161901),(1935,69826371084375),(1937,124809335308436),(1940,136904567087273),(1943,1116979029250982008),(1944,252559716987521837668862312452),(1945,1144037465621504206),(1947,423386199231815687),(1948,8781695141205171814550),(1949,262473513614020486333089488900),(1954,2028404386586195586886435954900998),(1955,508967237542551600),(1957,1008926177124515936),(1958,4169450601101000327247),(1961,454892702778335252),(1964,1108003718585311410),(1965,118211661512887),(1966,262472305979671133941301526556),(1968,4169401060405856100425),(1970,572024230469533775),(1971,572004986935435337),(1972,119687567288493311217205314),(1973,8523210791),(1974,14765596805),(1976,454892702644117512),(1980,8275485590898055752009130818682912),(1981,144295676237479092629783422816950273032236),(1984,110511455912069),(1986,14647106643980540108804),(1987,141304357847136),(1988,963883583378350217),(1991,1062975421308764293),(1992,14765555869),(1993,1108003718115508390),(1994,463904850171043881),(1995,391858251249393671),(1997,1204360),(1998,1499283),(1999,126112335646474244),(2003,328789163828871185),(2004,571987391796207638),(2007,279808000370424893023302664236),(2009,463901001746030614),(2011,127008492937366),(2012,8032114009533614246626035360841756),(2020,1114135),(2024,963850594338021462),(2026,50581561843748),(2028,2150190453584401461496005454520324),(2030,66799645494767073151221893),(2031,118210252169382),(2035,90713736257586),(2036,10847144930335655264275),(2038,486445391383273513),(2039,508963389520125993),(2040,8523710524),(2042,391858252457369607),(2043,495452590168531017),(2045,454917443333464069),(2046,1286294),(2047,10067517575),(2050,53332622925904),(2054,572024229798355023),(2055,572013783632502857),(2056,277331515939669825596911108140),(2059,2150098843603716459575852614696964),(2060,7248535643),(2061,7248240693),(2065,62129789599789),(2066,119989097659022580941733892),(2067,262474118076930293647676858374),(2068,67077793497165),(2069,20273019120384028198309662186038214700),(2070,8117414155483945795731),(2071,1008892638194090080),(2072,508946893221715985),(2074,423388948615282714),(2075,105015642783906),(2083,1143983580423577623),(2085,1085491217536663709),(2087,10884056434532395089986),(2088,628947897750361596845895303334),(2089,1116958684795887703),(2091,572010485164269597),(2093,1824030971037630470),(2094,74357830281905344559308966),(2098,311992928684886119410523422742),(2102,495452590436704303),(2103,508963389318815791),(2109,9408956494009484279928),(2112,50581091942429),(2113,91812912341014),(2116,136905708314793),(2117,11811676221),(2126,140754200338601),(2127,436889300727111688),(2128,436889300593090577),(2129,9187527987483609169974),(2130,1085494517682479270),(2132,1116958684124471319),(2133,1117003218305491064),(2135,671091873372586025),(2137,8892407130847169839230),(2138,140753663434957),(2139,8560329707621518287023),(2141,1085495618804056136),(2142,2150190454793806905467598824349700),(2144,29140413947945),(2145,328789163828887559),(2147,3431418694817707868166),(2148,153825243944818340661019213899207897399302),(2150,8560329707622524969126),(2152,311994441502579288907440308268),(2153,1783520567308533806),(2155,124807321936022),(2161,2129894050175089457224518008251721048144379910),(2162,727939572700690847966047551493),(2164,62127776047141),(2166,572007736318550042),(2168,1026935627428962436),(2169,32989308690452),(2170,69822218338743175975985174),(2172,423386197420032007),(2174,116004785676310),(2175,69822218338756372330168407),(2176,125908712800453),(2177,887264655956156457),(2179,17614035657403322253988199937570127876),(2180,5172633493308279806085889004290070),(2181,860235361274994719),(2182,75566055071188231870718099),(2183,123160269340877),(2185,69825095983126),(2188,28412966629535994460815364),(2189,279253417023889449),(2190,571987392802971689),(2191,123155302629472),(2192,9150404781666843664404),(2194,1040432130780577942),(2195,454896551404675113),(2196,1008859098928046103),(2197,8264573738419023700021),(2199,74961813071869564577792041),(2201,1182078346348020445500741730946190732085747743),(2204,74960780054225079094665238),(2205,116011228913830),(2209,139650796011693),(2210,666588274819039269),(2211,8412287309745651900469),(2212,33853833920188962692194320),(2213,887268506998317097),(2215,1008906380612730967),(2216,1080933737074188343),(2220,1035897740129394743),(2223,1008876141962584151),(2227,1144000075715584033),(2228,62871669742819887648219278),(2232,28412966742125985145077764),(2234,4685981958111478079561),(2237,82473305383047),(2238,508963389520404559),(2239,17046528094),(2241,110621398472192531379150926),(2242,88859848194340627136561192),(2245,436899746759041055),(2247,11953940563712092479558),(2248,17614299425299583302691257629165535298),(2249,4058747614811174461495),(2250,554003234219024457),(2251,126113435359428612),(2253,628942453377734638681794732073),(2255,74357129229031411410845828),(2256,1040449725517078711),(2259,302091525060802150676136673326),(2261,262471398731841019023376564228),(2262,17614035662355989179312936250324959236),(2263,13429734148748914237484),(2269,9408884439714182652111),(2270,2292182176090692842454464659079174),(2281,4538408008819061309486),(2282,279807395686100108130711355421),(2283,2292179711394285029385142635282476),(2284,1153025969889755293),(2285,16712081591),(2290,1013431426018992285),(2293,51133398310982),(2295,129757943210147),(2297,1013431975708008605),(2298,2150170653798176453410861072367660),(2300,105014300237911),(2302,1335348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c28e8625103d 0x3b42b681cd01a6 0x28ec51e8a2c81db 0x3654552872d0236) (w 0xc407881290246 0x2802069c0d301da 0xdc419483230272 0x234c1b691fd13fe)) (q (w 0x3c46ca40ed81e2 0x7a610480588273 0x1b5427e85ab0075 0x82654b87268077) (w 0x20ba0d1c1a300b1 0xdb6406881712c2 0x3b609c8aa501d9 0x244c4058eeb105d))) (q (q (w 0x12762e288788273 0x1752069c0ed01a5 0x22fa076c7dd0232 0x3c409444a19506) (w 0x1cc45440d381a6 0x255a253c7e91056 0x12ce415884d20ae 0x23f225fc6cf2111)) (q (w 0x2112280c10f0226 0x140e49288230776 0x24b441583bb1099 0x20ac28e84b28a0b) (w 0x1cb416a44b3925a 0x34c2678d950246 0x14366c1882c85ab 0x46a28dcf0d01a5)))) (q (q (q (w 0x48c06984cf131a 0x45a2292cac31b2a 0x132471291010912 0x28945448a19035e) (w 0x108c60b896b04da 0x46c396801b01a2 0xc9c19480d3099e 0x48c6ca82d50646)) (q (w 0x2a946ca809081a3 0x149406880918252 0x246292809081a3 0x5342c380a70165) (w 0x20403c88731306 0xb6404881291512 0xca406883590e82 0x149416a8323064e))) (q (q (w 0x133c516811a8123 0x2446ca812301a6 0x2a0424e40918a4a 0x17145858878814f) (w 0x1a5a068c70f06fa 0x399c74a85670a12 0x16bc16b82088237 0x443c08d86a10c92)) (q (w 0x108c1a286691bba 0xb5419380d3099e 0xc8c67f80d10122 0x2a7a068d1fd05aa) (w 0x46e26684c71aa2 0x6be29d854f1085 0xd8a104c51d07d1 0xb5419391fd068a))))) (q (q (q (q (w 0x20840b487fc84db 0x22a20b4c8f31086 0x22f216bc7fd10f6 0x47521acc81d00be) (w 0xdf628e870d04fe 0xb5c1be84a706b1 0x3bac40342d79b96 0xb5c49686bf1056)) (q (w 0x244194831101a6 0xb548fe8423049a 0x7ec0c2805904ea 0xc8c4d18c1701a2) (w 0xc9c8fe834504da 0x261440540d185aa 0x7ee188851d0412 0xccc80288c11fe1))) (q (q (w 0x14f4525847b166a 0x7ec41787e9102e 0xca418880d31b96 0x19e416c8423049a) (w 0x18ac16f870883f7 0x24a446586ed1fe2 0x34c6e581fb1262 0xb5406880910622)) (q (w 0x20bc8b38cee83f7 0xcbc194820992be 0x19e416c8ef112d6 0x7ec28d80d3099e) (w 0x7ee068809105aa 0x146c1978ef10411 0x34c26791fd12d6 0x34404882d50652)))) (q (q (q (w 0x146c52581388413 0x9b606983290796 0x3bc45258d350af5 0x144c08d42d7899e) (w 0x24c44828985039a 0xc44069826d05ae 0x8240b480d1064e 0xcbc16a83290122)) (q (w 0xc8c8fe8cff06c6 0x2440fd83290966 0x146a068c2d501a2 0x140a08dc0910e1e) (w 0x136a0b4c05f03fe 0x1c346a291d30a9e 0x338450941fb8e12 0x41449481af1ef6))) (q (q (w 0x23c2104c6331086 0x384c4938399036a 0x140c104897109be 0x210c08288710c56) (w 0x1b4c88442099196 0x1bac3548ce7124e 0x147c10487070d56 0x5a448281fb0a2e)) (q (w 0xc446e581cd00b2 0x20841aa8323064e 0x232c42181050652 0x21c4211824d01a6) (w 0x34408d89311f0e 0x469a08dc2d50122 0x136c3ef83310d52 0x41440e8e8905f2)))))) (q (q (q (q (q (w 0x205c40681690a7e 0xc442828dcb06fa 0x34c08d80910652 0x1cdc16c8423049a) (w 0x20b2048c2d501a2 0x147440640d18776 0x20e20b4c985164a 0x5a40fdc8171b06)) (q (w 0x20bc1dd885082d3 0x34c08d809102d2 0x24616a83290622 0x136428b851f0aad) (w 0x193c35386ad0e12 0x6f41d08b190b92 0x153421e8c088237 0x2edc315892482d3))) (q (q (w 0x3af2104c28310a6 0x1e6436b80f9174a 0x3514384803f0dd6 0x1ec2136c2b1130a) (w 0x11a423a83a10926 0x2094415881d1492 0x147428c851514e2 0x372c626826d0a26)) (q (w 0xc9c81b83290622 0x7340698aad030a 0xb548fe84231d72 0x1e1a16bc0910562) (w 0x463c604879d035e 0x1e6216fc0d31b96 0x253a17cca7b1e0a 0xe8417c89310c9a)))) (q (q (q (w 0x2494526805f120a 0x2ab40c283111492 0x108c75c892701a6 0x24b404882b123fa) (w 0x24c216bc2d505ae 0x40dc5b9913b142e 0xac416a91fd064e 0x10c5b083238122)) (q (w 0x7345568a3f124a 0x108c75c89270742 0x12415882d523fa 0x34c04882d70cf2) (w 0x7b40da83228087 0x330c1ea822d06f2 0xb7c23f8ff100e6 0x2adc289851702d2))) (q (q (w 0x293417c8931130a 0x249c1d080430b3e 0xc446e589291042 0x2ab40c280590652) (w 0x47f42118eb9039a 0x19e402482b105aa 0x10e069809105ae 0x368401f8a7b0ad5)) (q (w 0x9b4289851d104a 0xb5c33c80490086 0x2ab4194831101a6 0x108c75c8327206e) (w 0x24415882d523fa 0x175455281288087 0x47f4534810d0222 0x10e09180430122))))) (q (q (q (q (w 0x10a024c07b00b1 0x339c02c404381e2 0x114c0544091854e 0x84c14a8c310172) (w 0x1ccc49840a98102 0x14b40bc41698e7e 0x210c4b2884c82f3 0x21120e6c041108e)) (q (w 0x2c7c53e41ed897e 0x182404786b90c42 0x411c048422d8892 0x9b625e80588123) (w 0x8b6021805f0459 0x19341168ed31249 0x2f7c001830700be 0x2112116c6df0c12))) (q (q (w 0x210c0e68e2b0bfe 0x3bc13d80031da6 0x736020849d0dbe 0x210c672873f2139) (w 0x3b6c6ca85d5096a 0x12c461c84e884f7 0x14f400186cf03da 0x19e436f81cd04f6)) (q (w 0x19341168b7b0a66 0x2bc447388ca839b 0x15142a8833b0006 0x25e45bd8533039a) (w 0x123446541cd8dbe 0x20e20f6c04115e2 0xc2a8884315fe 0x1b7c5bd853303da)))) (q (q (q (w 0x2bc442141ed839a 0x17c5cf8904845b 0x6f4326827b924a 0xb561f98a068563) (w 0x1b941af83110d72 0x8b400182b10e7e 0x3fbc7ca832f0676 0x1bb402186df03da)) (q (w 0x2b520f6c1cd00b2 0x3ac4fb822d872a 0xc422880d1ffa 0x2a8c7f786df04da) (w 0x7b40e6805912e6 0x123441c426d8086 0x1045bd85330a8a 0x73613681ed039a))) (q (q (w 0x9b6466805f118d 0x3ff45a18d371119 0x73476980028563 0x73636f864d03da) (w 0x1f9c0b68ced0875 0x4340888801108e 0x2bfc4938ffd10d2 0x2a8c41241ed8082)) (q (w 0x10c30781ed05af 0x2bfc49389b50cf2 0x24220f6c1cd0082 0x73457f8927159a) (w 0x4442ea42df8082 0x20947fe8dd5021a 0x73433c804105be 0x239c00141ed83da))))))) (q (q (q (q (q (q (w 0xb5a16fc5330a7a 0x249c16f81ed0562 0x10c36f804115fe 0x10a0f6c1cd0cf2) (w 0x38b446742b19546 0xb5e0e6804103da 0x2bc416fd1590005 0x7b446782d7124e)) (q (w 0x73636f8041039a 0x476c4df82df119d 0x10436f89430e7a 0x2f5467241ed839a) (w 0x17dc37286b901d6 0x211216bc73d0dd2 0x10c6e588390be6 0x17dc166805923b6))) (q (q (w 0x26fc0018ed30c36 0x7b439e86e90dbe 0x205c2f9882285bf 0x10c6e582df1b06) (w 0x17dc166805923b6 0x26fc0018ed30c36 0x7b439e86e90dbe 0x73406f83cb05ae)) (q (w 0xbe66a98d8a85bf 0x4540018b7709bd 0x2352183c0f90796 0x20ac7fe830712e6) (w 0xb7c42685450562 0x7b40e680df0dbe 0x282c8a390a28563 0x10c5ea8ce501aa)))) (q (q (q (w 0xb3402c83cb23b6 0x1ba42fb86e50d72 0x1b7c39e89bf0006 0x208a16fc1cd01be) (w 0xb7c18e82b31a8e 0x1ba402c80030bee 0x476c16682d7137e 0xf2c36f80430e7a)) (q (w 0xb5e0f681cd01be 0x138216fc0eb17f9 0x427402c884d0aa2 0x1cfc0918ce501f2) (w 0x2ddc36f80030d72 0x37c1e581ed15e2 0x2bfc46a88ab17aa 0x73416b82b1125a))) (q (q (w 0x2bfc50388d483db 0x24b416f882b063a 0x10c020849d0562 0x73416b81ed01aa) (w 0x1642fb919a839b 0x476c16686e911b2 0x251c06f89570e7a 0x37e4f18041039a)) (q (w 0x7b60e689e310a1 0x15fc405886922cd 0x11d40f6853f14c6 0x278c46c89c102d2) (w 0x9820f6c0df039a 0x244c304808f1cbe 0x17c0f6891284c3 0x37c0218fef127a))))) (q (q (q (q (w 0x278c02081cd128e 0x251c02180590122 0x2464f18041039a 0xbec4de86ef0259) (w 0x1f4403d82011346 0x3ac0778513105e 0x64c74684c9098a 0x41bc2d38379036a)) (q (w 0x36dc5dd917d1a5a 0x1ae449e85970c56 0x12746e586e5213a 0x2444a8803f0086) (w 0x1040e6894701be 0x3bbc0b4407b93c6 0x414020894700f6 0x9840e689e310a2))) (q (q (w 0x73401f804105ba 0x398203dc09113c6 0xf5c29a8f15209e 0x2eec8be837b0742) (w 0x24f448984751b6e 0x270479489b702d2 0x251c4a88dcb11b2 0x37c4f18041039a)) (q (w 0x1ee03d809103c6 0x12c41f18bc31d61 0x128428e857c8123 0x271441791670a66) (w 0x2be47fe87bd1ffe 0x1cf424e8eb10fa2 0x2446e789bf02d2 0x278c0e689ab17be)))) (q (q (q (w 0x1b7c03d80030082 0x2f7c0488d5a81bf 0x1b7c03d80031356 0x37c02089e3039a) (w 0x1ee55188168007 0x373c24e82411c21 0x1f9459c8e108123 0x37c34d809081bf)) (q (w 0xa7410040919b9e 0x81402c412d80b2 0x2004748890882d3 0x42bc56a41cd908e) (w 0xfbc3038059054e 0x3b424e837106e6 0x373c12087cd0baa 0x7b6267804300be))) (q (q (w 0x3b626784b901d9 0xba462c811b0f6d 0x1354864411b863a 0x1e745308467082a) (w 0x441c3a288b10212 0xa9c61d818b031a 0x81618a84ab095a 0xb44148d9307a9)) (q (w 0x9bc7cf878d00e2 0x1d6418a82051352 0x372c35484ad0956 0x81615390c11876) (w 0x11bc35986ef0f5d 0xf6478587b70736 0x222401681bd07aa 0x11bc750426180e2)))))) (q (q (q (q (q (w 0x1bb437786ff0f5e 0x2afc80c87948563 0xac435987b70c56 0x321c26e8b9b0882) (w 0x1f84130874b1f0a 0x9f43c4878d0f1e 0x30ec4d4826f148a 0x33e2130c2a72182)) (q (w 0x79435986ed23a6 0x1e3c76285990fc2 0x62c15391070f12 0x13dc1b742b1831a) (w 0x281c38491190c62 0x1bc4174901b18b2 0xb361538c3b062a 0x6dc13c83cf03e1))) (q (q (w 0xe8416682b10212 0x81415390c11b96 0x1c4a166c18d0316 0x18a47f8901b058a) (w 0x249c4ba8da91262 0xb741b483990742 0x63449281851252 0x1cdc0a2892685af)) (q (w 0xcbc55e8931162e 0x1e7474d81e71466 0x137429980ff0e8a 0x62c0c682d709b2) (w 0x30ec49482dd06d2 0x22247c24145854e 0xb741b481bd19ce 0x35dc22686a2860f)))) (q (q (q (w 0x1cdc4ba86611b02 0x39cc29043238bc6 0x24c455b8a911716 0xc9e494878f0f8e) (w 0x1cdc1b0832f2255 0x2372194c8711aee 0x106c35987b70c6e 0xe6c38d893709a2)) (q (w 0xca449883270dda 0x1e243f08307124e 0x9f4025878f0622 0xda44d4826f148a) (w 0x30ec33c892905ba 0x24c2183c2a72182 0x79c5198abd0646 0x1e746178e9b124e))) (q (q (w 0x1ab4256874505ae 0x62c0c68145124a 0xda42678c3b060e 0xa9c438892905ba) (w 0x2b647a541458796 0x161216bc0cf0bc6 0x1d7406d884301f6 0x24a413e831d0e9e)) (q (w 0xc441538f53031a 0xbfc13790c1224e 0x168a17fc18d054e 0xc1e2b291bb0d7a) (w 0x51c2f784291e96 0xec44388d7717e6 0x17820a3c6610e6e 0xd2435e84f30ba2))))) (q (q (q (q (w 0x2c5c2d1897b0696 0x1b4c3308565077a 0xbfc06943278e6e 0xbfe1a480d39196) (w 0x34e02c86d301a5 0x1c9c06986c11eb1 0xb5c49284cf0da6 0x3d2c59389051aee)) (q (w 0x1cdc1d88147064e 0x241417f88710cc2 0x24941938f4b164e 0x51c1d8805905ae) (w 0x1cdc3698661099e 0x10a069c8711aee 0x2454421832f1302 0x51e1a488cb01a6))) (q (q (w 0x178c1918df104b5 0x1c9c35e80d310e2 0x1cdc33086d3028e 0xb5e0828e1284b7) (w 0x113c350874706b9 0x2c5c4388d7707fe 0x96c39b8661028e 0x1c9c37b8b170ace)) (q (w 0x1cdc33086d3028e 0xa5c12540d381a6 0x1cdc1a28360828f 0xc6528f2e8497) (w 0xbfe2238cc484b7 0x13c193c02b232d 0x7c48089dc8653 0x322a1acc10d0222)))) (q (q (q (w 0x450a1b7c6370836 0x36a21ccc52307be 0x2e342ec89ef0d16 0x175424e87410db2) (w 0xdc40bf8ca306ee 0xfce2f1849c87c7 0xf8e2ea837107c6 0xe5c2948e530ba9)) (q (w 0xf8e02e83e321e2 0xdc41f18cbb0fc5 0x604727849c882b 0x1f8c20a91f902fe) (w 0x222a0c0c37107c6 0x10ac212818112ce 0x39dc24e418186e2 0x5fc1bb91ef0d16))) (q (q (w 0x60424c839706e2 0x12641cb83f30baa 0x10560c083710baa 0x106e1b883f30ba9) (w 0x16444f7866310e9 0x5fc20d849d0b26 0x10542ea874106e2 0x1f9445791fc882b)) (q (w 0xfdc00f8059026e 0xe5c32483cb1cca 0x27442ea84150f9a 0x1f8c1b882150f82) (w 0x8d20c0c18107c6 0x7a11ac49d0bde 0xc4406a81590266 0x8d402c8a1d1ea6)))))))) (q (q (q (q (q (q (q (w 0xa9c1cb842b085e 0x12748fe80df0232 0x1f341b885d50fc6 0x428404487ec8233) (w 0x3ac18887cf072e 0x206c470831d003e 0x175411a80590302 0xdc48fe83790f9a)) (q (w 0x1a941118ca68113 0x1ab404483cb014e 0x23742d482330c6e 0x47f402c818d11c2) (w 0x27442ea85c5046a 0x206c1b883790f82 0x22608c87cd0302 0xff445d80c10099))) (q (q (w 0x146428a821b0586 0x31543148b8b1fe2 0x47f407a8da90dda 0x17542cf85c5093a) (w 0xde41b387c113a2 0x206c21087cf1946 0x1361b880890302 0xf4c67e87a90e39)) (q (w 0x86c4de87b107b2 0x2e2c80d85190a2a 0x1bb41188c550c52 0x47f407a8da900b2) (w 0x1342e2849d046a 0xd9c3e089d10baa 0x1f3c2cf8ca306f2 0x206c04483710842)))) (q (q (q (w 0x181c02c404d8302 0x29e24c82388113 0x218a07ac55f0935 0x3cc1c94119821e) (w 0x4ce1ff8d2081e7 0x3920c0c6d50b11 0xd2c0d040e5a3ca 0x86e1a5838a8343)) (q (w 0x4342111c2d90cd5 0x1b5c1da42338c36 0x8e630c9010846b 0x1852054c00d0151) (w 0x186c51740418082 0xdc630c8cc28587 0x28a1c5c0951fb9 0x1b4c21a40a384a6))) (q (q (w 0xee1a2803a84a7 0xf321a2c4f5187d 0x62c8834393874e 0xf36318867c876b) (w 0x329a005cdcb0015 0x18ec3f843e387f2 0xa46148805887ef 0x162149c29300b1)) (q (w 0x66c02c419d833a 0xa2614480588337 0x16214dc29b00b1 0x17ec02c429d853a) (w 0x106e2f48058882b 0x162210c5ef00b1 0xa7c02c44238bea 0x7d60fa8058853f))))) (q (q (q (q (w 0x162145c28b00b1 0x22c02c41fd83fa 0x23e04780588117 0x162042c08500b1) (w 0x1fc02c40838106 0x72e0e5805880ff 0x1620e7c1cf00b1 0x74c02c41d583aa)) (q (w 0x67e0cf805883a7 0x1620d2c1a500b1 0x7e402c41f783ee 0x7460e8805883f3) (w 0x162101c20300b1 0x81c02c42018402 0x76e0f181da80b3 0x6b20efc1e303bd))) (q (q (w 0x19e430941ad83c6 0x81e30c85fc83c7 0x3e407a8fa90fa1 0xdd41b984ef233e) (w 0x1a215c4cf0802 0x1e7d4896101f2 0xcc40b3833710b9 0x3e5453090c102be)) (q (w 0x3fc20b3c1bd054e 0x307a21ac31b0902 0x17e46c544498a2a 0x20f2229c5d50bc6) (w 0x11fe1b387c102ce 0x10ac00386d50fa1 0x101c23f881b107a 0x1f940de85f90f9e)))) (q (q (q (w 0x10542f187e708a6 0x1e02688d30baa 0x26a2215c1a30b6d 0x6b2229c5131556) (w 0x6b62d985b70486 0x1c02683770086 0x120614e805888ff 0x16da246c1d30bb9)) (q (w 0x10ac7088ad5100a 0xddc026800708fe 0x124e04783ee800f 0x1343e784998112) (w 0x467a24dc3730baa 0x1a741a887210e46 0xd944b787470606 0x277414e874106c6))) (q (q (w 0x10042ea804d11a6 0xd4670882dd000e 0x3bac00f80eb19e1 0x10041ba83511e96) (w 0x126c1e58407081a 0x19643e24351800e 0x129e20a85b68937 0x5fc24e84210405)) (q (w 0x40dc43244b382fa 0x1f3c5dd87e2897b 0x78416e84991c22 0x1f3402685d50426) (w 0x16f40da817d06e6 0x12fc0d987ca897f 0x12fe0be8375009a 0x18a43e884531715)))))) (q (q (q (q (q (w 0x10c0d9868912ea 0x6141bb804d0baa 0x101c206837306ea 0x3064519445382fa) (w 0x1f9c0e987e509ab 0x67c11f819b097e 0x114a0cdc1f5036a 0x1352229c19b03f2)) (q (w 0x68c25f44d584ce 0x61422987e709aa 0x8d20d1c1f5036a 0xfc325873714ba) (w 0xc740be8ff10b96 0xe8431484bd003e 0x12fc3f186890856 0x74c0e587e71b16))) (q (q (w 0x17540cd81a30fca 0x6d4203840d06ee 0x7e41f787cf03ea 0x1340be837303ee) (w 0x68e3698d428337 0x7d61a4873702e5 0x307418887e50dae 0x1f343e584990fe2)) (q (w 0x17540d187e700be 0xdcc1ba8377009a 0xb1c37f87aa8347 0x1f8c5dd8fd9182a) (w 0x9f43f286391b16 0x6347fd8c1d1906 0x16f43e787c106ce 0xd240b941f78b2e)))) (q (q (q (w 0x175418881f482e7 0xd245e741f58dae 0x6d40fcc6d70e6e 0x1f8c70f8bbb0c96) (w 0x1f3c2de85d51b16 0xa745ac43ef8346 0x7c229c7370857 0x34c225ec5d5063a)) (q (w 0x316437789bd228a 0x34b43e083670d66 0x17c46a244bf8b2e 0x64c25f44d58182) (w 0x29140ca84d501aa 0x165c15383e7140e 0xf9c0d3906c87cf 0x7dc1f787e5097a))) (q (q (w 0x165c40d81a30f9e 0x314473c43ef8086 0x1a9c76281a70a76 0x2dbc7ca81672182) (w 0xe8461781bd1632 0xbba25fc2a70eae 0x18a44198707071e 0x129c344819b033e)) (q (w 0xddc02685d5082a 0x3f5462382ce871f 0x1c1c375823489ab 0x18a434786870c82) (w 0x6b426a81850b72 0x362c3f183a1071e 0x68c0fa87cd0f9e 0xddc02685d507de))))) (q (q (q (q (w 0x10341ba85bd0ada 0x132a0fac5c5080e 0x3ac2e28375009a 0x1fb40398d3c846b) (w 0xd6c13a82a103e6 0x1e344ef87a3065e 0x634707849b137a 0x1f041b3859706de)) (q (w 0xdbe376900d0baa 0x1c3e78da10fc5 0xc541b787cd00be 0x144c3848e8f0622) (w 0x1714551801f046a 0x1e0fa87d10dda 0xd941b183030659 0x8d64ee874103eb))) (q (q (w 0xd6c0a9830b0275 0x132c289870d0622 0x206c407801f01d6 0x16404580a1046a) (w 0x18fc1ba840d053a 0x5f40cd819f0c52 0x175420a84a70b66 0x3ff2050c377009a)) (q (w 0xc7c29e854513f2 0x12f400f87d1053a 0x1f9a09dc5d5063a 0xddc2ea83ef1df6) (w 0x144c550415386e6 0x13436c84cb0fc6 0x1c5c6c487e282fb 0x5f42eb864b1da6)))) (q (q (q (w 0x1bb41b9837506ee 0x387c1a887e282fb 0x66e3f387cd0c96 0x1bf480d85eb1fe1) (w 0x66c14e869f0c52 0x1f9c2cb900d0936 0x3bac00f80eb02fa 0xd9c0a987d10dda)) (q (w 0x2843e685d50f82 0x101c2b684010946 0x66e3f684770796 0xc5409d83451379) (w 0x100402687c106ce 0x34b424d8f1d080e 0x1f44376900d0b2e 0x15b405087cd07de))) (q (q (w 0x36846c587e28277 0x126c09d83e70fca 0x165c1f787d10dda 0x1f341e5856d0fce) (w 0x6cc0f4413b8142 0x5f423180b90136 0x22c551801f01d6 0x54c0cd87d1053e)) (q (w 0x1f342ea813b0842 0x12ca050c56d0142 0xa742ea413b853a 0xd245ba87d082a7) (w 0x20f419789810fca 0x3d436a8e2e82fb 0x1f8c70882dd2286 0x1d0411a836302fa))))))) (q (q (q (q (q (q (w 0x1f3c050881b02a6 0x4ec1b984010932 0x1fb2050c04d0baa 0x175413a82a11f4e) (w 0x39b20a9c0a1031a 0x206c266847702da 0x5f602689dd01d6 0x149c297809b1e21)) (q (w 0x139c419817d08e6 0xc743f38361003e 0x1fc426681f70622 0x1cdc41e8c2101aa) (w 0x37c050804d0baa 0x1c6a0bec3cb0fc6 0x206c663819b99e6 0x1e3c00f87e113ba))) (q (q (w 0xc7438186370f1a 0x1fc41fb827d183a 0x1f4437689fb04de 0xd9c0c6815302fa) (w 0x28402689d10f82 0x54e3f180df054e 0x1f3423f83f30359 0xddc02685d502a6)) (q (w 0x3cca0a9c7e30142 0x31ac64b86d91bde 0x307406a87e7099a 0x17c02e87cd1ea6) (w 0x1342ea81530f9e 0x37c15380a106ee 0x14f45b741538fc6 0xd9c00387e5097e)))) (q (q (q (w 0x6b42f187e70f82 0x17c3e78377009a 0x5f60a980a10baa 0xb2466b818b2179) (w 0x132418e80d5059e 0x5f440d89dd003e 0x12743f383750742 0x17c3e781ad0bc6)) (q (w 0x1342ea87c106ce 0x5f60a980a106ee 0x5f43e687f10141 0x1344ee801f063a) (w 0x307400387e4835b 0x6b440d817d0f9a 0x429420840078142 0x118c550417f82fe))) (q (q (w 0x5fc0d1807d0fa2 0x284428985270bda 0x3ac02685d51f22 0xc3413481da809b) (w 0x1b4c6bb85e106c2 0x17543e890b30e6e 0x1034200837306ee 0x18dc66382c280fb)) (q (w 0x2a747b3417f981e 0xf8c0bf8cc50e06 0x8da0bfccfd1da6 0x1b4c33082151996) (w 0x5fc3e8807d0e6e 0x1c3f3804d0f9e 0xc4418e831b003e 0x6b440d87f104fa))))) (q (q (q (q (w 0x17544e887c106ce 0x1f340c68153099e 0x1e02180a102fa 0x7e4c7855f0fa1) (w 0xbba026c6db0919 0x2f748a4407d83a6 0xa72050c1f303de 0xf820a9c2751ee2)) (q (w 0x5f61638c6d0d62 0x5fe04289cd000d 0x40da0d1c6411b51 0x6b60b48e4f033a) (w 0x3e4a0edc6930701 0x74400341f78dba 0xa4c1458224842b 0x221c3718910846b))) (q (q (w 0x25b211bc40907fe 0x74c5b94293801a 0x640098006853f 0x15405a4013803a) (w 0x25c446340198172 0x248a00ec8c9119e 0x18c431740559fe2 0x1f1c3c88521050a)) (q (w 0xe92142c78f0e9e 0xc746858a0701ae 0xc2e5928849109a 0x247c1a2c31d0331) (w 0x2aea1a8c7411206 0x141148633176e 0x29148d6895103fe 0x36406b8331066e)))) (q (q (q (w 0xc74503898101aa 0x255c489895110a2 0xa9c1b483510616 0x1639c87410086) (w 0x8a63a082d905bd 0xd460028739105e 0xe5c359859f0b31 0x1e24217803d0952)) (q (w 0xc4418a8159098e 0x173c062841a807b 0x13ec1ec859b0b6a 0x18c433d8845030a) (w 0x3fc44c28c4f148a 0x19340c18847007a 0x31c1bc844b067e 0x277429580eb13f6))) (q (q (w 0x213441f880d0dda 0xa9c2b68b251092 0x19544fd803c8307 0x3ac5eb81990c9a) (w 0x1bb419d89dd0a56 0x240c420891f103e 0x141a881831236 0xda43a08043054e)) (q (w 0xd4628b8a12800b 0x1c221b3c353130a 0x205c1598ff106a2 0xcf419a86530452) (w 0x10c2a8895f166a 0x236446a88390dda 0x1d041b480051192 0x2146ad40058e72)))))) (q (q (q (q (q (w 0x49c08880068453 0x35487143519f36 0x11c6ca804908ba 0x2a641a880071b96) (w 0x117400340479f3a 0x35e440e436986a2 0x846ad803713ba 0x2474197878906d2)) (q (w 0xdbe7ce855116ea 0x3ff4094803706b1 0x2e6a1acc9dd01d6 0x16e21b9c3a1161e) (w 0x347442643759e46 0x1e221bbcb7517ae 0x1b145a343819582 0x3e417782f5065e))) (q (q (w 0xe3e36d81d321ea 0x1a142c06f0509 0x8a47ce83510092 0x403890e4872f) (w 0x434a1d2c77f1af2 0x444c07c91250caa 0x45fc1d286351e3e 0xb643878551123a)) (q (w 0x1f221f3c2dd0cf2 0x1bb406283b31052 0x26142898046818b 0x11e3768ac11092) (w 0x3141ac8cfd1085 0x11c18e8315101a 0xf9c42486ed1582 0x19e416c82dd072e)))) (q (q (q (w 0x2052023c44b1b96 0x453c29e88eb0a2a 0x212441c830b0306 0x3162258dcb0cf2) (w 0xe9431a86f30701 0x3ff440b41838aa2 0x3e40b290ed0a2e 0xa144144165a226)) (q (w 0x1ebc3828353031e 0x1e246bc81651426 0x60c3768ac10f1a 0x24748bf8b7515ae) (w 0x11c062855117ca 0x11e3878dcb0896 0xd4c0c7836f1209 0x231c6e58a130f5e))) (q (q (w 0x1e3459a8653164a 0x2b042a8891d15ae 0x1362062c90b0dda 0x3142558f37075a) (w 0x2b5c3c486530f52 0x242c560891d166a 0x11c41f86ed0aa2 0x31618e8366808f)) (q (w 0x249c3a18ab30399 0x1b7c062836f104a 0x24fc6e582d90e1e 0x2b0419a833d0896) (w 0x1544484895f0dda 0x211c59288cf0cf2 0x3e45d74047808e 0xe8456f85cb06ee))))) (q (q (q (q (w 0x19e45bd8551107e 0x316023864d0b7a 0x372c42480c71071 0x38ec06280470c9a) (w 0xac0cb4047808e 0xc54154827d0592 0x80a062c7750f0a 0x37400340c7834a)) (q (w 0x4546ba8b511aa6 0x60e0ce820082cb 0x7364bf80f916a1 0x1a142c0490481) (w 0x344c003430b81c2 0x166c135845105d6 0xedc36c8c950bce 0x45440888ca84d7))) (q (q (w 0x35047a542eb81f2 0x286c53c881a86cf 0x28440718f4a86df 0x21621bbcbcb01c7) (w 0x293c4fe8d410a4e 0x55e18881568703 0x4a2071c0eb01c5 0x24b21f3c0eb011e)) (q (w 0x232a1f7c0d30f02 0x1fc460e831116d6 0x3e1c3c0892d10e2 0xf9c1f789270f02) (w 0x13aa1f7c05f124a 0x21c40148f4b0aca 0xe4426640298c0a 0x3a0430243918a5e)))) (q (q (q (w 0x249456a8cbd072a 0xc74069892d1816 0x12c434d911f1042 0x1b045d18b0487e7) (w 0x1b5c6ed89cf036a 0x77c17843ff8692 0x100602f890485e3 0x101e08881d11bb5)) (q (w 0x102650380d503fd 0x232c203911f0251 0xc74047892d0812 0x17c49280431042) (w 0x190c0898028881b 0xd24419834b03c2 0x782014c73701a6 0x3d2c7ac89d30772))) (q (q (w 0x13f41968563060a 0xa41ae823f12de 0x224241805903d2 0x1b540218871011e) (w 0xa639b829d01a6 0x106c2cd81a51525 0xc1616d83ec834b 0x35047a58385098a)) (q (w 0x283a208ca4f0962 0xad465e83b70b3a 0x288c4e289c300be 0x21c44c484110772) (w 0xd9a15ac4b10daa 0xd9e527838507ba 0xdbc1dc805715f1 0xad636a82b506ce))))))))) (q (q (q (q (q (q (q (q (w 0x6b2175c2eb1085 0xa240d98225056e 0x74c02c81690522 0xa440d941ad8846) (w 0xa4c1b3c05902d2 0x4921b7c05f0086 0x12045fd81d1223e 0xf7649680890526)) (q (w 0x4548d081d313c1 0x16415b82348823 0x3ac410442f83ee 0x9ae25c826a88e7) (w 0x36321a8cd5b06a1 0x16c57c447f8962 0x74c0bf405780ae 0xbcc13481de82ff))) (q (q (w 0x45e15c8117139a 0x48c0938049205d 0xbd4131805884d3 0x72c112426385de) (w 0x2fa44ed82b705de 0x1e0c8af9184891b 0xe848078ab707fa 0xb741c9892911c6)) (q (w 0x2dec1ee449ba29e 0x241404788430aa2 0x16f4438914f0936 0x3e7400343dd899e) (w 0x9f413b80211a6e 0x31a40c68f1d0f56 0x241402f89250b2e 0x10c1ee86ed1252)))) (q (q (q (w 0x210c2a88d7884ef 0xe8455b900f0f62 0x24a4471839304ee 0x6e476e89bc8937) (w 0x9f40f783d703e6 0x1e1c3dc818b00e2 0x2adc24d88e31252 0xe4c13b83a1201e)) (q (w 0x24120f9c04307ba 0x17c3a881ef00e2 0x3b144928339157a 0x6f460e87571f2a) (w 0x10c1ee81f31196 0xe3a0f9c92911c6 0x7cc49388430aa2 0xf7638082ee84ef))) (q (q (w 0x7640f7911f10f5 0x9dc021818d036a 0xf7224dc1f3124e 0x154424d83dda1fe) (w 0x126e0f989271086 0x11a1eec3dd124d 0x43042218cc500be 0x2cd4021897d09be)) (q (w 0x9dc2a8891d15ae 0x9de001892f03e6 0xae43c6905b1035 0x3f489282f3044e) (w 0x76413b80f90206 0x2b5c48e832f07ba 0x21c4471855116ea 0x7cc49386db1252))))) (q (q (q (q (w 0x453c421849b124a 0x74c210805881fb 0xbbc0ec85c68207 0xcdc42141f39202) (w 0x16e41ca81f31196 0x106c2cd81eb030a 0x1a04314862b124a 0x24c443880d3125a)) (q (w 0x954128832f01fa 0x100449241f384ba 0x9ee582827a84ef 0x9540f982f3924e) (w 0x95417941f384ba 0xfbc20642f384ba 0x2c0461643dd8086 0x2e42da85b306b6))) (q (q (w 0x1ff42cd829b0116 0x18ac2318479124a 0x241434086830c52 0x34c496887107ba) (w 0x24940c28ecc8803 0x100451c81eb0d02 0x7cc17980d3125a 0xcbc128825504ba)) (q (w 0x10c12680fd1262 0x359c12c8a3883e7 0x44ac465425d84f2 0x6a400342f38692) (w 0x44ec088810d0eaa 0x6d40db88cb1bb6 0x934438818503d6 0x166c069892d04f2)))) (q (q (q (w 0x18a47c780068353 0x376c3408111021a 0x2a2206c1b504b2 0x1d540038097812e) (w 0x376c89d8111021a 0xe5402285b88153 0x447c08f810d000e 0x7c403380a903b2)) (q (w 0x9e41268871081a 0x241410487fd0b36 0x97449281a900be 0x11602180d3125a) (w 0xbcc022911b1195 0x24bc0f980fd1262 0x273a022c0430006 0x1c9c0ef86c10222))) (q (q (w 0x19444968f8703f2 0x1b5c1a4827b0c96 0x249c0dc8a331196 0x93407e8931008a) (w 0xd8a022c1f30086 0x19444968f87053a 0xe8431089048153 0x3e40868adf000e)) (q (w 0x9ec0da8ddb2276 0x3f449884070152 0x28ca054c927008a 0x6a649380430382) (w 0x6a446583490151 0x2a60f980fd1262 0x494044829317f5 0x447c438808f07ba)))))) (q (q (q (q (q (w 0x2140c141a9880e 0xae43aa80070522 0x101c0e986c50d8e 0x28242394183853e) (w 0x1ff20fcc11f01aa 0x23c04589052062 0x28cc4bf80f903f2 0x34c49681831196)) (q (w 0x10c0f980450152 0x3f44988871049a 0xbc01689a8808b 0x19fc62891bc8153) (w 0x298432f81052046 0x1d2479887d91466 0xf5c1cd83a30152 0x1ff423c8b650176))) (q (q (w 0x21404589051036 0x238c0338049011e 0x24b42de80451252 0x3f449882a701a6) (w 0x3e40fc41f38086 0x10120fcc1f30086 0x303480d82f38f0a 0x192c20044058c56)) (q (w 0x1642ec82750512 0x24c4369841b0b36 0x6bc2f5440181fa 0x12ac26f8905168a) (w 0x14c1ee86a90d5a 0x18ac60690271f2e 0x210c1748401124a 0x7e453082e5065e)))) (q (q (q (w 0x16f4022892911c6 0x24c415380d3125a 0x7e60f9804301fa 0x3548178a091041) (w 0x75453080f9023e 0x10c0f981f9036a 0x7e6102826083e7 0x26a450383150769)) (q (w 0x17c0fc89048803 0x22cc0168f0b124a 0x11449488e30096 0x3a6a206c2a71876) (w 0x18c48d589050736 0x406c62e805f0f3a 0x79c49287451f3e 0x10340c6818b076a))) (q (q (w 0x30ec022892911c6 0x9da0f3ca61054e 0x1036494818d059a 0x103413e82610f7d) (w 0x321c25684dd0882 0x24a447181e701ae 0xa9c8608c3b008a 0x12b40ee82b083cf)) (q (w 0x10040f28315190e 0x29840f389a9140e 0xa9c0f990c12252 0x10c022892911c6) (w 0x24c4069892d0b7a 0x474c16041dd81fa 0x359c34081c90f6e 0x10c188830d04ea))))) (q (q (q (q (w 0xc5487941c98efe 0x7ce119902883cf 0x98626e844109b5 0x24341cd862b04ed) (w 0x34c49681af09be 0x24920d7c0fd1262 0x9de482805f0f02 0x18c413e8b9507f9)) (q (w 0x7cc44242c19426 0x43041d182c12036 0x137c35484ad0956 0x19fa0f9c4db12fa) (w 0xbda206c2ed0466 0x11bc1e789bd06d6 0xbde80d9019081a 0x1e2411981c91c35))) (q (q (w 0x24a44718a130f1e 0x72631988cb1262 0xc541548e1b1175 0x474c31586310392) (w 0x24a447184d105ee 0x9dc0ee85bd008a 0x3f449880d3125a 0x1e7c1c141c98086)) (q (w 0xb043d880011c02 0x2212000c62b0c62 0x12ac0008705082e 0x72426e8e41095a) (w 0x238c0d7827703e6 0x16f402180451252 0x3f449880d3125a 0x17642118cfa8003)))) (q (q (q (w 0x19b436086c515da 0x101c0e98213043a 0xd243698183053e 0x206c88f8daa835f) (w 0x376c3fe82b903b2 0x9dc07c8209139e 0x77446581af0002 0x24bc43880d3125a)) (q (w 0x3f449884cf0006 0x367c13b40018086 0x1cbc39385331f0e 0x1b040da827b0c96) (w 0x1b5c1a489cf1bb6 0x249c02180fd1262 0x1ab408d41c98002 0x5143a98c2f125a))) (q (q (w 0x62c1da83270742 0x17c5228a07120a 0x3fc860892518a2 0x3e5461d8c1d020a) (w 0x3e40e488cb054e 0x11407e892911c6 0x46e00089270086 0x249c021837304ed)) (q (w 0xd8a0a2c11b0002 0x5144968f8719b2 0x1b5c438827b0c96 0x232c07e89310692) (w 0x4493811b1f66 0x192c5d841458086 0xe8426f8adf0a66 0x44ec31081d9920a))))))) (q (q (q (q (q (q (w 0x43440d8145036a 0x232c1a481c90222 0x3f4498811b1f66 0x46e00089270086) (w 0x376c0d480f903b1 0x3f449884cf0692 0x51608d8001124e 0x23c1ee808906dd)) (q (w 0x254c7428f7a8393 0x14cc223872b1f0e 0x137c72084ab0c96 0xb941978b9b2326) (w 0x3f4498892911c6 0xe8402182a7008a 0x44a40ecc001124e 0x51446581c9120a))) (q (q (w 0x407e8931099e 0x3f9a0a2c1b50236 0x20840f482a7063a 0xfbc14e80891196) (w 0x241404783dd0352 0x10c07e8931099e 0xb1a0d4c11b0002 0x5140f4818518e6)) (q (w 0x449381a90742 0x1cdc5ac8821063a 0x3f4498811b10e2 0x105478341c98086) (w 0x449381a9028a 0x4341d441dd8236 0x232c08281d883e7 0x124042800703e6)))) (q (q (q (w 0x24c442181dd0392 0x7260d4811b01fa 0x3b147fa8c511e89 0x24a44718a33020a) (w 0x2ee408d804501fa 0x10c3538ac10d5e 0xe842e486ad1736 0x449381a9028a)) (q (w 0x1b5c1a48762808b 0x14cc07c80451196 0x192c356895b1736 0x3f4498827b0b92) (w 0x249c0d483a1028a 0xa740e440018002 0x608d8001125a 0x7c2022c6d70ccd))) (q (q (w 0x31942db40fd9cc6 0x34042cd85e3036a 0x74c20d90cc8237 0x6a61318168828b) (w 0x262c59a8bc723e9 0x1bb42cb8b0d0e32 0x18e40c985a68393 0x7bc034828683b3)) (q (w 0x12c06b90171472 0x3d4c13783190626 0xa9c6719127031a 0x2140da812c80d3) (w 0x3e474082e71f66 0x11fa096c043054e 0x3d2a014c029050a 0x12c43028e1d1c4a))))) (q (q (q (q (w 0x3540c2812d0daa 0x249c1538a07058e 0x4b6021831101a6 0x435c1ff822b1249) (w 0x159411f82470692 0x86c6a582250ac6 0x4544e786c1056e 0x249c438812d1196)) (q (w 0x26a2096c6d501a6 0x2e005818b1112 0xa9c0de8f952182 0x10ac0eec0fb0202) (w 0x249c43889291086 0xa20f7c4cf01a6 0x3e40f7884303ba 0x133c06989271252))) (q (q (w 0xa741ae40298daa 0xa44bf8fb3065e 0xa602180d3124e 0x232a0f7d1011931) (w 0x1b54096802902e6 0x1202014c0d310e2 0x1fe03f808903a2 0x376a069c23f0365)) (q (w 0x19840ef412d9882 0x273c360821b0e4e 0x1b541a48fdf022a 0x6864b781a082e7) (w 0x12c4047862103d9 0x10840e7905c83a3 0x129404b803a83bf 0x21ac25b82230166)))) (q (q (q (w 0xee2af82d9029e 0xd2411481f306d1 0xda434680b283db 0x212c1a481f31592) (w 0x179426080b28413 0x53c0c080128167 0xa04009414f896e 0x42d4181832d0732)) (q (w 0x4ec5ac836506c6 0x4a09dc29d0086 0x4a109d0b50816 0xa740988ad9090e) (w 0x86e3308db50842 0x4a10ed0b50025 0x42d42c684870a46 0xadc178422b8b22))) (q (q (w 0xa7467f800d17aa 0x367ce836306d2 0x87659d8beb0439 0xadc0338caf1c9d) (w 0xda413a8cff1ab6 0x4a13bcf9d06c6 0x5e659d8b3d02f2 0xe5c10189e906c5)) (q (w 0x9ee210829d06ca 0x29a0cfc19f0345 0x84a0d1c58d0a46 0x68c2c8429f8ac2) (w 0x15842ad80128347 0x1a0d1cb2f0346 0x7a2024c049010a 0x85211ec23d0486)))))) (q (q (q (q (q (w 0x12210ac263033a 0x448a42438572 0xae604581e884c7 0x160216cc4650a85) (w 0x6d410142e782d6 0x9401189a88407 0x475a011c0a91822 0x9628a85190e06)) (q (w 0xa44144883323b1 0x1a178c73916b2 0xa6c1ad42f7821e 0xd8c14491d88633) (w 0x79c18d8f3a86df 0x203a1b9ca071352 0x52407b43998c56 0x6a207bc089011e))) (q (q (w 0xc240e9811502fe 0x40a0a4c41b0b36 0x4341a68049046a 0x74c4bb8f391c9e) (w 0x4a11ac6610842 0x198439b83b1060e 0xa2c0e78058860f 0x2b64183428b8842)) (q (w 0xa7439b86610842 0x74c7ef81ae860f 0x321c798434d8692 0x14fc16b83370e9a) (w 0xe8c03543a99302 0x3a747b48a2a80d7 0x65c7dc8a408747 0x281c0f3877b045e)))) (q (q (q (w 0x321c88c87511352 0x10141b94197841e 0x3fa44bf80db1062 0xdce3af877f1f0a) (w 0x94c02d80630351 0x1b4c2cd841b219a 0xe7c1eb405b83a6 0x151a129c46700da)) (q (w 0x6dc0d38279066e 0xafc01d439f854e 0xcdc3c4403b8e72 0xfc2157c2af0662) (w 0x9bc02542bf9d3a 0x7747d9404b854e 0x6f407d800a83bb 0xa9c0dd8f951f66))) (q (q (w 0xda65a883688017 0xeb44f587031219 0x8143d48c1b148a 0x136c3c4878f076a) (w 0x1f7c7d98ac5190e 0x14fc1cf82e90776 0xa9c8608c3b020a 0x30ec7cf8400875b)) (q (w 0x62c03b43b5854e 0xf3e450840080ef 0x99a1eec34906c5 0xcbc530836103ca) (w 0x99e13a8981020a 0x15241198a130d01 0x209439b8a548467 0x1cc0b8858087df))))) (q (q (q (q (w 0x1cdc01443d187a2 0xfc615390c08053 0x33420bec18d02f9 0x1cdc1a481731eb6) (w 0x101e3d1918e87ff 0x230c2778dcf1389 0x102e2588115011e 0x6c0088017000d)) (q (w 0x295c40788168023 0x3d7474b89bc802f 0x82c1b8901a8037 0x43c5ab8006882b) (w 0x1b542588e3109da 0x11064f984c68857 0x35c3c682530ea1 0x12144078c5d23aa))) (q (q (w 0x1a129c31d0a3a 0x3ac04e44438c42 0x119e0778006813b 0xbda237cdcf0252) (w 0x11ba079cffd01e6 0xf6a17bc8f30116 0x14cc17b857b1456 0x447c71243db8856)) (q (w 0x12c414280f307b6 0x15942b180130abe 0x4422943db8856 0x6846b280b688a7) (w 0x3be4142808b08fe 0x1b542bf857b08c6 0x2de183829d0a66 0x3a4405b828505ed)))) (q (q (q (w 0x2de29984530796 0xa1428e82f70af5 0x14cc22980b7101a 0xa205bc3db0856) (w 0xf6c05b842b0abe 0x12c40788e24816f 0x158c00980b701e3 0x24e205bc42b0aca)) (q (w 0x7bc26683112206 0x144c41580eb013a 0x15fc2bd8cef0942 0x158c00985331456) (w 0x2dc1e5842b0aca 0x12c44f988c4813b 0x26ca0f7c42b0aca 0x1e042bb88230a26))) (q (q (w 0x213217bc82b08ea 0xf6e0b5851d043e 0x159425881ef05ed 0x2dc04e83db0ac6) (w 0x61a04ec42b0a66 0x79c23a82ed004a 0x4c04e80f0804b 0x27621585650ac6)) (q (w 0x6dc51983371019 0x39c40b83f110ba 0x1e1c15087d307ba 0x12c44eb88270fd2) (w 0x15942b180130826 0x119423b8cef0cf2 0x2dc2bd85150afe 0x27439b842b0a66)))))))) (q (q (q (q (q (w 0x18a41fb41879b96 0x198409986a11046 0x209c40b8167104a 0x11941b8416782d6) (w 0x1a42bb8d45206a 0x1214407813f07e2 0x20e4424831d0a3a 0xa841ee8167101a)) (q (w 0x12c44eb88f3092e 0x158c00984130a66 0x2dc33c842b0aca 0x372c0c3809d0e6e) (w 0x15942b1801301e2 0x2fc277409d8856 0x3a041f980790072 0x3bc075911f05b6))) (q (q (w 0x78c71284c50ffa 0x24b43c089252202 0x12c436a86df0052 0x158c00980f10796) (w 0x157c04e80b70aca 0x23c24740398856 0x1394182409d8112 0x33ba05bc8c31eda)) (q (w 0xa14079881d0a66 0xe421585650ac6 0x373c05b8006817f 0x3cc05f8385011e) (w 0x158c009855f050a 0x207205bc42b0aca 0x121440e40bf99de 0x12c471280d501d6)))) (q (q (q (w 0x10ac2b285630026 0x33bc41140f38072 0x4c4ea85331816 0x17c21585650ac6) (w 0x4fc18e84ba827f 0x5dc079805f13aa 0x15942b180130072 0x275c05f413f8856)) (q (w 0x158c00985330962 0x2fe01c842b0aca 0x211449981dd1199 0x20920b3c7f1189a) (w 0xc741598823183a 0x275459383ff02ce 0x133c09f80bf00be 0x15942b18013016e))) (q (q (w 0xc2a05bc0110856 0x139413281210132 0x23424883ed0772 0x3cc1c289d511e6) (w 0x10ac2b285630026 0x158c00980f1016e 0x102204cc42b0aca 0x249446580b7863a)) (q (w 0x38c02f840b1042 0x159401c89050daa 0x264215855f125a 0x27448240bf8022) (w 0x4c2af80390132 0x2fc21585650ac6 0x1e04014892c817f 0xe4482805f124a))))) (q (q (q (q (w 0x2fc215855f0132 0xa41bb82b48053 0x159401c8099120a 0x1782014c42b0abe) (w 0x278436284f308b6 0x1b6408a81d303ee 0x27340244099877a 0x2fe21081d3085e)) (q (w 0x38e0b8877107f9 0x403432b839d1655 0x430450e823881e3 0x1e8c1c18c5481e7) (w 0x28743ea818b06e2 0x406c18a80e704fa 0x1464376820b0552 0x4405f413f8a2a))) (q (q (w 0x38434d8006817f 0x284447a41678962 0x335461a8381068e 0x16d20c3c0110962) (w 0x4cc47a41ef8836 0x12540094133819e 0xbc1c1420b8912 0x72c34a8480805f)) (q (w 0x2540418b010172 0x4414e8ab3150a 0x2e63c0893a8107 0x9962ac855d1395) (w 0xef40038e19018d 0x13418489cd0bb2 0x106c36e859b03a6 0x31e605893a809b)))) (w 0xa4481b42a9863a 0x12215ac0111652 0x4a409182db821e 0x5ef)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,249),(2,1157548813655277750),(3,9798992004),(4,140202094755926),(5,262474421341443402777422536735),(6,77380144821912175367274658),(7,594278926820349149864434663557),(8,163),(9,14631420108),(11,72543961711916262636306485),(12,936845489248239751),(13,144295676136037333445750340847532746588188),(14,69521130735124712574599190),(15,68010305569533958764396599),(17,4169401049958079438853),(18,18777495630924891757168401292017868820),(20,17114521721),(23,1459221259950268453),(24,117660025880662),(25,117656200593463),(28,140202161938505),(29,1148549861878800599),(30,20097877855988362422830318955151570084907161337900),(31,17047003262),(32,594283158466672309414565298359),(33,52),(34,9408681751339047633058),(35,7379269653164534194229),(36,9799016488),(37,262463237633904821090702827526),(38,76775645023141755612487720),(39,34088551882759),(40,2150187986168168849249794175631432),(42,1144031960344739900),(43,135254359744647),(44,1044931881714384936),(45,77077544427636639535652904),(46,15101255881),(47,1876169),(52,277330609060684539955396288541),(53,508954591547760647),(58,31133049948873632766033936),(59,178279385437004310549113151494),(61,6715317474197644951605),(62,1040435979809374248),(63,1085478023396909096),(65,72845898023418893182214184),(66,9195003944),(68,132506789158952),(69,9731907624),(71,13490004008),(72,968389377733460022),(73,1207024624592855044),(75,11611021445),(76,1040449725315604520),(78,132504910110760),(79,779209057131184261),(80,277330609060648503460654874632),(81,69825900978223),(82,67626139557933),(83,123709689569481),(84,37936842579973),(87,802219301596277655278585479241),(88,932341889620869256),(89,77380661375804778315612350),(91,508962286921490461),(92,9150611947253259477033),(94,5571511255235857670194),(95,1085494518219202600),(97,1144050659156230199),(98,118780872937270045722378280),(99,74961813071898702105714729),(100,8302003219252859027591),(101,8523427206779433664659),(102,963870386218524806),(103,1085494519158989007),(104,9150287688079015338015),(105,1026924629963341877),(111,968354193227153462),(113,2150158270771006118228082599100432),(114,8302030241950000717958),(115,13429734139950069620777),(116,69825498406943),(118,8523364146483743998084),(120,572013784035090505),(121,2271899769509355743586738420170793),(122,1148541615004549206),(123,1153054010859135016),(126,675621311187591206),(129,8892371075659052679208),(132,4169324478868675223593),(133,9445588750284677685398),(139,74357424376948135702872105),(140,968356941871964223),(141,77077913371533559049035784),(149,36874525164759746403885085),(150,77075773184360162846761033),(152,9408924972660920287408),(153,74962293187207959471120504),(155,123707339964488),(156,9371846795141497995361),(157,9445881516150522036264),(159,2576143347552444617874406421995561),(160,74961296923356459604623382),(162,1040457421293019176),(163,8892393596405767504012),(164,9076838541687533264936),(166,125909182554260),(167,1148544363917926600),(168,2576138398512259912545276376047660),(169,1085464823753777160),(170,963840145554587703),(171,990878240020267069),(173,572010483889201169),(178,14429905053),(179,127008022634628),(180,1044926384022028328),(183,53332622417937),(185,77380661380299579030814761),(186,7895909094915056517173),(187,16107044936),(188,1153054010859249821),(189,963852239645368373),(190,30528587021051370249035817),(191,8523364136588206456872),(192,1148544363515273416),(193,9408879909722786119720),(195,631424382328681600864400679032),(196,1010191112391524742975638306882),(199,67076719624269),(203,2427557503053827429778844791200764103555606577211223621636),(204,8301998665617734443068),(205,551318249168895581599034108214585485525058),(206,95118829854760),(207,1085494519158644776),(208,1148550407875952693),(209,140754602959049),(210,127008962027560),(211,61026586763311),(212,74357498019799896817729576),(213,14161658060),(214,571997214337979086298971283496),(215,9408879926765820330024),(216,1108009218089869462),(217,1026915284114505781),(221,247725470047789063),(225,17614360195764928077464281604348329988),(226,262460819745340580137078677510),(227,81917307691037),(228,2576128494085657147204922440630316),(229,100617059360808),(230,73121684447285),(231,127005338427432),(232,118210989318184),(233,127005875298344),(234,127004801294376),(236,55531914305581),(237,130306155094188),(238,32040334636406665378078751),(239,9076883578784056729640),(240,1035927981531652230),(241,9150616447001911697425),(243,3959857172),(244,1044931881580167208),(246,17114259496),(247,8707903660214080274472),(249,17114259603),(250,1153018273174093877),(251,118209782366374),(252,153825244066535081203488740781307931688988),(253,819740902612017206),(254,128104984256552),(255,81371444584508),(256,792724804889280552),(257,1044931881579380775),(258,2292174754798166323451751269998620),(259,21103969156958340016599167431428489260),(260,140203840512183),(261,123709689569425),(262,15101255837),(263,3579060193707361107997),(264,1806001728584532012),(265,1153061708514468046),(266,4990047221991278904733776944889896),(268,8523472967),(269,9445881516150925041704),(270,140753663434967),(271,508960090515800137),(272,680100172273197097),(273,1080990919061856388),(274,102266259734690),(276,1089576),(277,140753663434974),(278,125908510998661),(280,69822545502228),(281,1405100772086861512697403309083326942324031519),(282,9408924972107942871080),(283,74961592138863465278144584),(284,33853944789819433645621292),(286,1067480666646577192),(288,14429520007),(289,100617327550504),(292,1067474069576982676),(293,9408924948467973193890),(295,9076843046387410673871),(297,153825244086782826369940580348696054702084),(299,30239925592079),(301,968384431340560504),(302,508962286787223593),(304,47834259382294),(305,15034138720),(306,1031448024693047511),(307,77374462436532212495360031),(308,1008892638260887592),(309,9372026980363983839433),(310,100062269603894),(311,247725470450524196),(312,16040190086),(315,77380144826415774994546729),(317,9445877012551297171496),(318,3959857188),(319,508960090381541455),(320,1153061708514468047),(322,14429511720),(323,33853833920188962826453008),(324,11879702568),(325,1085494515534463016),(328,11879686184),(329,8560325195776761331845),(333,11879456808),(334,16174686248),(335,1153061708514468063),(337,9372062948129247764509),(338,9445881516150924697762),(340,74961813071898701635854365),(342,117656200806486),(343,980480549677580994426960003076),(344,84566322315220473482344904067346069020934389115461669),(345,819740898182479925),(346,1153026520249507880),(348,1044931881580240936),(349,9076816011044274528403),(350,16948995738812707946740435164724346884),(351,2150175600420029868130521273597983),(352,153825742729865025734850761737316367220742),(353,277332120254960645426268094510),(357,9408924972660920082594),(358,153825243883971111850101037561571581403164),(360,277331515718223329419927584784),(361,463918595274096659),(362,945822995984080949),(363,423386197419933727),(364,436899746692014111),(365,118207634546728),(367,15100821661),(371,436899746758778909),(372,391845606865674271),(373,8265109701963415289909),(374,62127776047145),(375,104465886920854),(376,1148541610910523432),(377,38085074311363110877102110),(379,14429618216),(380,126458267238583),(382,436896997912944648),(383,33854018585813373099032620),(387,1148550411634532392),(389,10000318596),(390,140200350507184),(391,77380144857964065150337189),(395,314470321470447075263718572076),(396,104466222293032),(399,96765546840156),(400,8855477605105967636676),(401,77077913371533560258298018),(403,166648580919173126),(404,18740379584585983353610261),(406,851282595698409525),(412,14905541226988338339893),(415,572024226576769071),(416,787367949727834877763980214302),(417,140203907276976),(418,68009973068740480557555741),(422,1148544910854733864),(423,1148544910854865071),(424,1499272),(425,69826236555293),(427,65798935919912940940135833984479313924),(428,1013410532345225244),(435,70126110000618417481490472),(436,104465886789778),(437,2150158273491089243907087965470759),(438,1144014371379986460),(439,1153025969084407848),(440,277331515718263861816842534956),(441,297082179395959032016211047244127411589776432919969796),(442,8707894648065009942676),(446,34155733464313029330321437),(448,9408825884121255657629),(449,1459221259950268420),(452,8892371093253386739845),(453,8154253600435433701509),(455,8523219990610918957096),(456,125907839983764),(457,69825901289551),(459,1499176),(460,508962289740062749),(463,4169211887778076631071),(465,980482667179571931618227011616),(466,8052369180830694199088212418568223),(468,16949624555412863758636742565744074756),(469,314468810017930061362114166815),(470,2292174757820628414915716491583519),(471,98531217821736868141146180),(472,1153061708313092311),(473,32038858770779428822024222),(474,2150150836178598302867330175221764),(477,53332152672285),(479,571986292754423846),(480,56629546852399),(482,1117010363385913439),(483,152464114680003253823326610698850307424272),(484,1116962534630023223),(486,11953999126449965547569),(487,2150150836178598311877279081447429),(488,5841574154027289832412287703678985),(494,140754602614960),(495,140202833838299),(496,391858250309730311),(497,314470623812604960263304093740),(498,9371954918370624258196),(499,13490167848),(500,508960090381066257),(501,1116962534630023230),(503,77077913367004668373024796),(504,30240126902313),(507,59380406329385),(509,127008023060615),(510,15053020595190753755202),(511,9408924963313057980457),(512,262469584494457800642984574994),(513,14905455658594747138092),(514,311995045965484584375727538206),(515,14942313103653039841350),(516,508962287257051189),(518,2555863417153749595076360365522985),(519,74960116002972969394937897),(520,1040449724912951336),(522,277328795266180803131297194037),(523,51132458672198),(525,128108608659496),(528,132506789404712),(529,128108608430120),(531,9408956494008477646968),(534,508962286787174429),(536,59378795773981),(537,21103644591356310488466181658297860127),(538,571986292754423816),(539,1144014368158744630),(541,15369732229),(542,8523489359),(543,64987179291709346206105745),(544,1080979373115547796),(545,115462210994310),(546,121504222584861),(548,53332421115935),(549,572019280922140745),(553,140203907063848),(558,104465886683271),(559,117659959017558),(560,9150292208173934755960),(563,10000416902),(564,508963389251969103),(565,436900846203306001),(568,1010191111911868859714204352529),(575,9076834030390317596806),(577,77380661380308926490812592),(578,53329870954516),(582,9408663730892552978472),(585,1044945627757707304),(588,1085478024404041768),(599,1801492083522560018),(604,127008023060627),(617,38387490413867435091746860),(625,436896997912944672),(629,122060220711062),(632,1013428127551529110),(636,123314344747336098625716290),(640,1117010915222388856),(643,118210990080135),(645,905324140952739926),(646,9150287691928849621023),(647,64681700750443066367221789),(666,53332421566544),(682,551278538056528997677131735270465764425760),(700,614061785242710221537623482400),(706,9445579739229950722070),(709,104466222538897),(711,67075779764269),(716,218259904036963),(720,4501496501875354517541),(739,77077876324901582950940804),(746,131951194325124),(749,1071984270166769830),(769,5460483971288075116553),(770,140202431144086),(773,9408956492909435781240),(776,4990044759106894406187790411268144),(779,172881555277430152351164507339966281793580),(784,14094508165),(787,262474118076966323544475885574),(798,13429734148748914294828),(813,13503521126143398363182),(814,13503584177088541343790),(824,77077286110167010842427540),(825,508962287793905705),(826,1144046262788145343),(836,8707908163813708087502),(838,15101173893),(840,172883715414947216320500868356935667630124),(845,127008023134343),(850,2576128493783278118354723858382920),(859,9445881515600766533777),(868,1148544910854635655),(880,69826371051599),(892,125351506649129),(901,139647976980508),(904,1416251145350842234205020179713939033307627524),(909,110621398517234025747955790),(917,1153061708313116862),(930,1751936540138848260),(931,130307430383805),(933,1787965337157812228),(935,1751958533056086060),(937,1842008532686258180),(938,631419243840500862888850063522),(939,56630687752199),(940,2213857015963588902918),(941,3350797),(943,3252501),(947,3350811),(951,3318049),(953,140202833854683),(959,3252519),(960,62129185398825),(962,1769972931565568044),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(969,9150666047628426797232),(975,3252549),(980,3252551),(981,549493036447866899),(983,14942340130748496445506),(984,14610298737421724516418),(985,1824007332880343058),(986,1787978535861379090),(989,3318097),(1007,53332421566486),(1016,55529364168745),(1019,1040435979809554582),(1031,59380137893917),(1034,2576128492272010163367046256451637),(1036,1085481869137510536),(1049,17114325164),(1051,572013781216280623),(1053,16175079629),(1069,1008926177392558213),(1070,2150175606767148711559750597574688),(1071,100615247241329),(1072,6174498869),(1075,140752589652175),(1083,572010484829118496),(1085,1212425),(1086,5963711797206095015914077228802052),(1087,1153061707440586959),(1090,20273019115432268041168146584536784942),(1092,22542538678277),(1097,486444288650321940),(1104,26391030702085),(1110,1031448572636463213),(1114,1026890540740517943),(1116,5756032739169220132951),(1117,2474706541639984282934696663859250),(1121,13490110597),(1136,454900949786730537),(1138,1085494518890438791),(1143,1107986124788383891),(1146,1117012568181407864),(1147,262473514794756239832709087236),(1150,1116972980930379896),(1152,887309742778802308),(1173,4685981958111276490793),(1178,131948576776265),(1189,21103644531929143198848045331077283846),(1193,67073766473773),(1197,463922444504809545),(1199,8523595838),(1200,69825297047583),(1201,22064408967093362268119046),(1203,140202833838288),(1204,8301818554073333604496),(1207,103915594154037),(1208,463922444504735766),(1209,69825498374175),(1210,1148550411634647238),(1211,1071984270166614182),(1212,69826572509246),(1215,34088551882774),(1216,391847256133115935),(1218,8523579452),(1224,140202833854684),(1227,1040449725517078678),(1232,8892267487368790024334),(1235,1153054010859290825),(1236,30240126828564),(1239,8412706204992325353604),(1240,1004356049392238624),(1245,11953999126450435334214),(1246,262470492037476332793191841836),(1250,7933005284632488460420),(1251,10537320584),(1254,118209782268051),(1255,140200014921878),(1259,14094540957),(1262,15101100189),(1263,69825498669118),(1266,1085498367919530129),(1267,8523251549349388402833),(1269,3579082725449527631903),(1270,34155733486834875422384159),(1274,9150157083689620267063),(1275,118207634505758),(1277,69822679785517),(1282,67076719288349),(1283,32989040254996),(1284,30240126771220),(1289,34156176199688194714189870),(1290,13490110609),(1294,454896551270432809),(1296,10537205893),(1299,454914143926263849),(1300,572010484829143110),(1301,508960090515644448),(1304,4685936895723972141087),(1305,34088551882790),(1306,1085497268072390852),(1307,8855482116403384385732),(1308,454892702644117542),(1312,62129185620016),(1313,508960089106333764),(1314,32989040255012),(1315,11990861078954968186946),(1317,69825498636350),(1319,140202162643145),(1322,1153054008040243357),(1323,1080989267109191734),(1324,7181492294),(1326,1148555905367113890),(1327,4169401049959085973521),(1328,30240126844950),(1329,508960090515300369),(1331,1080989268317151304),(1334,1116993323036344440),(1339,56628540219439),(1345,900799097895395409),(1354,1080933737073991735),(1361,69825498357789),(1364,69825498431519),(1368,69824290562056),(1369,1153022120793710737),(1371,69824156344390),(1375,67077793423452),(1376,67077793030189),(1379,436896997308817439),(1380,140202833731767),(1381,1794205),(1385,1013430876867518663),(1386,14430011540),(1387,8523595823),(1389,4685936913317500280854),(1394,572024230469492830),(1397,8117414164280441471121),(1398,631419243840446821342454792354),(1401,1040455223410835663),(1408,103915527094429),(1411,1117016417478754424),(1420,495452588557656105),(1422,1368199),(1426,69824827285535),(1428,1153022121733275805),(1434,8523726942),(1439,140752588611665),(1441,13490167941),(1445,12818833502),(1452,1153061704151875741),(1453,14765072517),(1458,508946894630821896),(1461,1153054008375959714),(1464,1153024870982107281),(1469,69826572509278),(1471,887271255509114888),(1477,8523710556),(1480,1152951744733560852),(1485,463918595878494230),(1486,1080963973643952151),(1494,117659959222405),(1497,5172633493306766826251792895574064),(1499,508966136420106257),(1501,463926292795432998),(1505,14093983877),(1508,100615448461398),(1512,9076883578784258318534),(1513,609136323133309965396133789758),(1515,8523726910),(1516,9408947495606255190178),(1518,6778396717),(1522,572004985123282975),(1525,140752589643991),(1530,14647138180724011745284),(1531,122407650373614628820762655),(1540,66496380738436621734060102),(1541,508962287257034793),(1547,102266460979345),(1550,463926290647785513),(1552,454893802491289620),(1554,47832917008403),(1555,105011816611870),(1565,391843407506776071),(1569,7584178256),(1574,876604),(1575,69826572492860),(1576,38085074311364760144543774),(1579,876636),(1582,6174498845),(1584,508963389318750249),(1585,69827176046639),(1587,486444287844851717),(1589,127008492937417),(1590,30528181174660752589791238),(1592,131954817982561),(1596,1787970838340345860),(1597,6174416941),(1599,56631425687559),(1600,56631627227183),(1601,59380540940324),(1603,51682885427219),(1606,55531578957860),(1607,8523702366),(1613,572024229395554336),(1614,9445881521099398504638),(1626,118203875909655),(1627,819752446477123600),(1628,1144011620587798544),(1631,1157557605855379484),(1634,33854018585804027250196524),(1636,77078097884011393944461478),(1649,454892702778236933),(1651,463901001544704022),(1652,56630687965263),(1657,122408425186410819356295234),(1658,119688342092277903713206338),(1659,436891499952111624),(1661,631424986976031819071848169606),(1662,69825498636335),(1663,132503634845858),(1664,1148550411634647206),(1670,1040453574143320214),(1672,1144032512785285246),(1677,7564070402610823307400),(1691,13490380935),(1698,6174695484),(1702,88859848194340626935234600),(1705,14429905031),(1719,14832099388),(1723,1148550411634221218),(1728,77077913371533560258347208),(1729,69825498177565),(1730,9933299845),(1736,3800452665381587591199),(1738,1212551),(1741,74357424376962982666748052),(1743,463922444504735782),(1745,132506252460233),(1746,69826572492892),(1747,508960090045538321),(1748,1085497268072390820),(1765,67),(1767,14429610120),(1773,140200014823574),(1785,495452590436966473),(1788,123709958094929),(1794,14429905032),(1799,463926291520200745),(1806,1108003719927685270),(1811,1148544913002610895),(1812,140752589668509),(1816,1108007568553951367),(1821,572019281995948063),(1823,1031432070834331698),(1824,67625804152854),(1826,77077913376038260336623788),(1842,132506252288157),(1843,1153061706366836926),(1845,131949919002691),(1847,14765711517),(1849,59379735519302),(1852,20272877106370138091793196425368715270),(1853,77078245444448234050519202),(1856,1008924524165496928),(1858,549501282114150470),(1859,56629546967087),(1863,67076383744045),(1864,436900845800644625),(1867,50581092057133),(1869,11953940559863398596612),(1870,53331481927712),(1871,140752589668557),(1880,1144032512986611838),(1883,62129185718308),(1884,127005875388591),(1885,57430728615622438757785673),(1890,47832447107091),(1891,2150168177011292778917105923964932),(1892,77380661150554418940813350),(1893,633902376145341804362129260566),(1896,572019281996030039),(1897,69826371133527),(1907,1286280),(1909,53331213131793),(1912,139652338819167),(1915,9372062948129247780895),(1918,846773495492517975),(1919,436900847075713041),(1920,74961886858864553395560470),(1921,1144031959606591520),(1925,62129185521700),(1930,62127776063527),(1933,1040455223679312073),(1944,252559716987521837668862312452),(1945,1144037465621504206),(1955,508967237542551600),(1958,4169450601101000327247),(1968,4169401060405856100425),(1970,572024230469533775),(1971,572004986935435337),(1972,119687567288493311217205314),(1973,8523210791),(1974,14765596805),(1976,454892702644117512),(1980,8275485590898055752009130818682912),(1984,110511455912069),(1986,14647106643980540108804),(1988,963883583378350217),(1994,463904850171043881),(1998,1499283),(1999,126112335646474244),(2007,279808000370424893023302664236),(2009,463901001746030614),(2011,127008492937366),(2012,8032114009533614246626035360841756),(2020,1114135),(2024,963850594338021462),(2026,50581561843748),(2028,2150190453584401461496005454520324),(2031,118210252169382),(2038,486445391383273513),(2039,508963389520125993),(2040,8523710524),(2043,495452590168531017),(2046,1286294),(2054,572024229798355023),(2055,572013783632502857),(2059,2150098843603716459575852614696964),(2061,7248240693),(2066,119989097659022580941733892),(2068,67077793497165),(2069,20273019120384028198309662186038214700),(2070,8117414155483945795731),(2075,105015642783906),(2085,1085491217536663709),(2088,628947897750361596845895303334),(2089,1116958684795887703),(2098,311992928684886119410523422742),(2102,495452590436704303),(2109,9408956494009484279928),(2112,50581091942429),(2113,91812912341014),(2117,11811676221),(2127,436889300727111688),(2128,436889300593090577),(2132,1116958684124471319),(2133,1117003218305491064),(2139,8560329707621518287023),(2141,1085495618804056136),(2144,29140413947945),(2145,328789163828887559),(2147,3431418694817707868166),(2164,62127776047141),(2172,423386197420032007),(2174,116004785676310),(2176,125908712800453),(2181,860235361274994719),(2182,75566055071188231870718099),(2185,69825095983126),(2190,571987392802971689),(2192,9150404781666843664404),(2194,1040432130780577942),(2195,454896551404675113),(2199,74961813071869564577792041),(2201,1182078346348020445500741730946190732085747743),(2204,74960780054225079094665238),(2209,139650796011693),(2213,887268506998317097),(2216,1080933737074188343),(2227,1144000075715584033),(2232,28412966742125985145077764),(2234,4685981958111478079561),(2237,82473305383047),(2239,17046528094),(2241,110621398472192531379150926),(2245,436899746759041055),(2247,11953940563712092479558),(2248,17614299425299583302691257629165535298),(2250,554003234219024457),(2261,262471398731841019023376564228),(2263,13429734148748914237484),(2293,51133398310982),(2297,1013431975708008605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2507515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24bc28e8e6f1059 0x8a418543058a26 0xbe48904309850a 0xc7406a80ef02ce) (w 0x872182c30500ba 0xc14263421d8e82 0x5e2182c5130962 0x144c73741798e82)) (q (w 0xc160018305105a 0x4a185c3991275 0x1e221a3c52f0a4e 0x4a1bbc3150636) (w 0x61c52783810a5e 0x26144ac41878022 0x13c40d880128703 0x8960088224870b))) (q (q (w 0x2c021cec01114b9 0x4459443bd8022 0xfce0088b6a87b7 0x305a205c01116e1) (w 0x44480442b8022 0x11960088bd8885f 0x35da237c01119fd 0x4452a44738022)) (q (w 0x12060088aec88f3 0x40da243c0111cf5 0x4489244898022 0x1246008904a891f) (w 0x25a2165c0110595 0x445ac44978022 0x12760088ab28937 0x1d52065c0110195)))) (q (q (q (w 0x4421f44a18022 0xa9600882a4887f 0x42a16fc01105bd 0x444e2410b8022) (w 0x92e008824a8947 0x6ba191c0110645 0x4413b41af8022 0xbc600882f084ef)) (q (w 0x60a11ac0110469 0x441ac41838022 0xdbe008836e86b3 0x6b2006c0110019) (w 0x4424641ad8022 0x1160088044891b 0xfba1a6c0110699 0x9c44f240118022))) (q (q (w 0x9141238019016a 0x127c20583630912 0x19040a340198e82 0x51e0658006816b) (w 0x1402122c0e10091 0x12c423f818110b6 0x59c33841818daa 0x6040d281678a02)) (q (w 0x2a8c4ac830b0962 0x2554497882d050a 0x20b4551892e84e3 0x6044d88e308617) (w 0x5ac25886d5060a 0xfbe416892f109e 0x59c077c0ef0459 0x20b415484b107de))))) (q (q (q (q (w 0x2564488892f08ea 0x59e4aa82710616 0x12c41428dcf0885 0x28c44274271811e) (w 0x10b402f893a8553 0x59c4aa882d04e2 0x8de2b2823682cf 0x53e182814f0701)) (q (w 0xc740a7803b0701 0x1740b3882d060a 0x15c120403b82ce 0xc2c4ac86d50302) (w 0x20b418382a280af 0x51a02ec92f0076 0x12c434d813301de 0x24ec18e91268267))) (q (q (w 0x17401d882d0266 0x24ba02bc8d700ae 0x1cdc0b9405d8546 0x2fc4168d5300ba) (w 0x87402b82f90076 0x17613880578076 0x1744a2840f12b1 0x230c08b88fc8267)) (q (w 0x4cc36e81151aa6 0x31b2099c05d00ae 0x3fb418e86370376 0x20b402f893b109e) (w 0x235c15380570796 0xec02e813307fe 0x23f201dc94500ae 0x12e41fd84b10c42)))) (q (q (q (w 0x4a201dc0570076 0x15e0758ffd05b6 0xbe446b405d8076 0x251402e884f1462) (w 0x374024413392b2 0x24ea06ec1270246 0x366c7f78501045a 0x1b544a280eb0962)) (q (w 0x4cc4aa805d0076 0x51e4b9884e8267 0x53e01d816511ae 0x43c280809f08c9) (w 0x12c44eb8d9b0c16 0x53c4ac86d501d6 0x27e49781330076 0x59446b82a900b9))) (q (q (w 0xea02ec9590076 0xa0c07e809f04b6 0x59446b81bd12aa 0x251404f82710076) (w 0x23421f8d1a81fb 0x23d41c380fd1012 0xf2c01d82370c0a 0x8844a2809f00ba)) (q (w 0x235c4aa8fef1276 0x27c138803b02ca 0x51c4ac405d928a 0xec0b288d7125e) (w 0x17404f803b030e 0x40407d874a80bb 0xec106805c813f 0x2564713844080bb)))))) (q (q (q (q (q (w 0x3ac258884f12e6 0x17401d816511ae 0xec447a40fd925e 0x198439b8e2713ae) (w 0x59446b8ef70962 0x3f4427803b00ba 0x83401d405d925e 0x28c0f8403b80ba)) (q (w 0xe74243405d8372 0x99429480128147 0x10744de40fd8aba 0xee001803a8203) (w 0xf2449040c38186 0x146434841338076 0x53e376853d0a2a 0x1b820b2c31d189d))) (q (q (w 0xec1e241678ca6 0x6062cd81ee82e7 0x166c0e9841b0bb1 0x6f6150835a830f) (w 0x19940eb89771d71 0x190424441ef877a 0x64c0ca8ec6841b 0x8867488808832b)) (q (w 0x8b60d28c4f1275 0x235c53682b50215 0x8b4551882d028e 0x1c3c8ba8743128a) (w 0x24442b6803b1242 0x193c523410b92aa 0x51e34286831376 0x2442116caeb1065)))) (q (q (q (w 0xec11bc9211e02 0x16420d81b28483 0xef419581cf0402 0x88412dc29b0632) (w 0x255410f851d105a 0x56404d822084cb 0x9941a58833077a 0x3ac289811f175a)) (q (w 0xd3410f851d105a 0x996427803b12aa 0x994138c08b0441 0x25644888241109e) (w 0x20b2085c1730216 0x4a40758241901e 0x23c02f893b0c56 0x42e4aa810b04cb))) (q (q (w 0x1984191830f03d1 0x8dc39b829d0842 0xaa404585788553 0x244428e816b0546) (w 0xec490884f0a7e 0x75481688fc82d7 0xa2c02c8bad077a 0x5044a284210206)) (q (w 0x47c427853f053a 0xaa66b7892101d6 0xaa216dc53f1d21 0x256416d88090116) (w 0x213c0b5882d08a6 0x5ae01d89211222 0x3b9c154c50d12b1 0xbe60b5808f109e))))) (q (q (q (q (w 0x1984722823d0d39 0x1442182c737053a 0x4d409284990986 0x78400a806100ca) (w 0x1a741ae83490e46 0x6cc10b823d047e 0x6ac37b83050526 0xec02f809d11ea)) (q (w 0x120c04781e900b2 0x68439b8089053a 0x42c0b582f908a6 0x248429f9138802b) (w 0x3b9c41640618076 0x213c29f821f0a3a 0xec49089551222 0x12d45bf84ca80cb))) (q (q (w 0x202403c80810baa 0x248429f895514c6 0x3ac03280670076 0x87c289851d105a) (w 0x2554488884f0a7e 0x31a032c03b1242 0x3ff4416409d80be 0x255404e8064818f)) (q (w 0xc8c897410b802a 0xec1538ce7128a 0x1a540f78236826b 0x2541c5881902b2) (w 0x11e4150811f14da 0x20b446b880901d6 0x25641518b2505b6 0x2484427853f1222)))) (q (q (q (w 0xa841ee40958076 0x11cc24d80d082d7 0x25439b8061128a 0x25601d8921109e) (w 0x562068c03b0281 0xcac04d81419ade 0x2045368237091e 0x20b446b880901d6)) (q (w 0x25641518b2505b6 0xec490853f1222 0x251415288d68103 0x20439b8061026a) (w 0x3ff2030c095109e 0x235c4168b4314da 0x24844ac8b251b06 0x364449040818076))) (q (q (w 0x18a412040958076 0x1984239869d0936 0x4d639b83cb2176 0x15ec28e84791059) (w 0x235c0b5880902da 0x1cdc09a8945012a 0x5cc030884f0102 0x6841a4800c80c3)) (q (w 0x54030810a8103 0x1868548920802b 0x1244e340958076 0x14744ac882d03e6) (w 0xec490821f22ea 0x1f45a589588217 0x25540858945069a 0x9c408f407d9222))))))) (q (q (q (q (q (q (w 0x3e46c1882d01d6 0x42e01d89210a7e 0x2514085812d12b1 0x41446b853f01f2) (w 0x122085c03b1242 0x40c0e986db11de 0x235c03e829d0216 0x2444427853f020a)) (q (w 0x5407c803b1242 0x123436b821480fb 0x1fc23082a903e6 0x7a4427810511ae) (w 0x9944aa829d0112 0xec490807d011e 0x5203ec01501f2 0x502030c03b00c2))) (q (q (w 0x3ac19583db0476 0x2a8c4a2882d091e 0x15b44ac874322ea 0x24444aa803b1242) (w 0x117401b85c680ff 0x20b4075811f0996 0x1b1c1a485130a3a 0x14fc10f4037939e)) (q (w 0xdc427891112aa 0x248403088d700fe 0xde00a80f90076 0x18629e8b4b1d75) (w 0xcac03fcb4b06b5 0x1844a2848f052e 0x256429e851d105a 0x244401b809511ae)))) (q (q (q (w 0xec490801501f2 0x1864ac86ed0e12 0x32742998d9f1289 0xd2436081b50e52) (w 0x1cdc4e78ddb0dae 0xdc04a88d700c2 0x3e401d89211222 0x14740634037802a)) (q (w 0x28547fe88b880c3 0x24844ac80f900c2 0x18601b80150076 0xdc03e809d12a9) (w 0x11bc24d8080806f 0xd2436082b7193a 0x213c08288d7139e 0x3e403080370e6e))) (q (q (w 0x5601d8921002a 0xec490853d13e9 0xad41af403792b2 0x53c2bd40618e86) (w 0x2024427816d0896 0xc6c3a1882d093a 0x23ec4aa831d062a 0x15b44888015129a)) (q (w 0xec49089590a7a 0xd6a03ec0c311ae 0x206150809b0912 0x3ac0ac884f0442) (w 0x22629e89110a26 0x1fa04ac53d1dfd 0x213c04a88090542 0x1f418e882d0112))))) (q (q (q (q (w 0x256429e80c311ae 0xec49080150622 0x2514239858480fb 0x414c427810501a2) (w 0x1cdc23c88d7054e 0x1f418e882d00ca 0x54188803b1242 0xc7441683e700cb)) (q (w 0x17c05c407d802a 0x1f603e895500ca 0x1fe7ce90ab06a1 0xde032803711ae) (w 0x1a7424183470491 0x42ec33084731c8a 0x3ac49d8c1d128a 0x235c22983cb00be))) (q (q (w 0x20b401b873708f2 0x54032807d063a 0xbd412181a8802b 0xde36d842103a6) (w 0x802032c0e108cd 0x3840328049163a 0x25147d7906c80fb 0x18c450987250da6)) (q (w 0x1c2438686eb0d4e 0x1a22044c8fb18ba 0x131436185b903fa 0x1f411f8832812b) (w 0x24ea03ec36306ca 0x1f413a80951482 0x41ec2128429099a 0x16341ef886708c6)))) (q (q (q (w 0x5449789550b26 0x1c243778088813b 0x11447338833044e 0x14a421c8561084e) (w 0x30c04e8513160e 0x24bc18e8955000a 0x22601d88d7002a 0x256404ec7390345)) (q (w 0x24844278089164a 0x5449788d70076 0xb7c4974089905a 0x31e14888328173) (w 0x22600a80b90111 0x219c0ed91010129 0x256148896707be 0xd8c18191430659))) (q (q (w 0x2243a0829d06ca 0x1d0409d8015125e 0x2e400a892f0112 0x109483d4089802a) (w 0x22205cc58d0b26 0x4340244089872e 0x3863a080f681a3 0x259a07bc13311ad)) (q (w 0x1144583410b892a 0x1ce44c885910e56 0x42e294810a825b 0x20b429580b913b9) (w 0x41ec885812c8173 0xa0c7b8893b029a 0xec490880900e6 0x213c50480d50112)))))) (q (q (q (q (q (w 0x24444aa8015125e 0x41ec3b9820a825b 0x2e2099c10b084e 0x24bc39c8133025a) (w 0x235c07b8959002a 0x20ec83d822a8173 0x54497812d8e6a 0x2e605c80f712b2)) (q (w 0x24841b4832f07d5 0x2e2a01dc0b90076 0x2f0c28986c3115a 0x29b41ca843b006a) (w 0xd44216893b0076 0x255404480b91f3a 0x2d6c47e403592b2 0x14ac7ce81291b2a))) (q (q (w 0x24bc01a882d01d6 0x82a01ac0b9002a 0xee2c685930ab6 0x5449782090069) (w 0x2d2c00640358172 0x8ac1f9853312de 0x24bc01a80b90e82 0x62006c959002a)) (q (w 0x36a44d740198542 0x29b4247823f048e 0x219c2c98b5b0356 0x1d041f983511076) (w 0x5449780350172 0x1d1c0a986a081ef 0x116c22a8bd11276 0x8ac41d8b070b06)))) (q (q (q (w 0xd43a083f30db6 0x3dc00a892f0172 0x2444044880900e6 0x54497800d0032) (w 0xd2006c0350172 0x3400a892f025a 0x5449780350922 0x235c03f800d8172)) (q (w 0x54497809d0186 0x192001c003001a 0x1e0448b400d80f2 0x6635b87ea802b) (w 0xd6489805f1279 0x1eba03cc56f2321 0x1e3428c85151eca 0x1bb418a8da50c56))) (q (q (w 0x194c2a0871680ff 0x2e636d81868113 0xebc13e862b005d 0x1e7c3d4878d110a) (w 0x33d467985370a7a 0x1bb423a8e9d1456 0xe847658970805f 0x18c47dc86848187)) (q (w 0x15c47b488611d2e 0x1db40b8806b032e 0x8c10783a906e6 0x3de23a8dcb054e) (w 0x137483282cd1489 0xed410280ff04c2 0xeb4011810904a6 0x11d41768dcb054e))))) (q (q (q (q (w 0x4ce28a8f60825b 0x32041e68bdd0805 0x1ebc0a388f70f3e 0x9e1eb80270f62) (w 0xf5203ac0750389 0x4d647b87b1204a 0x2f5a0a0c3cb008d 0x51e1d9895f05fe)) (q (w 0x53e0af816112bd 0xac20a9c4b105a9 0x28244d481e7040a 0x447422583f11b96) (w 0x3fc88988ba82bf 0x18c40c58711095a 0x1bb41538ff1148a 0xc7416281f882c3))) (q (q (w 0x302c0b041739b96 0x372c225815f02e6 0x232401488d882bf 0x251c014891882c3) (w 0x61e05f892282e7 0x5420cbc5590025 0x326c38d865b0a6e 0x460a0d0c6ed1d3a)) (q (w 0x68e3da84af07f2 0x6a618d86391fe1 0x1bb46318f6b03e1 0x4fe09f88608357) (w 0x6ce30d8ed31251 0x716420802910a1 0x61e21082cb030d 0x76e48a80291261)))) (q (q (q (w 0x2f5a0f0c18d0141 0x66a0fcc659067a 0x427c1ec821906f6 0x26a20cdc4770dda) (w 0x68a0feca07045e 0x8442cc86b30182 0x67c11282fb0f12 0xca417241a38cf2)) (q (w 0x816153833304fa 0x542108c59703b1 0xe8455b839309a6 0x111c4ad4151a01e) (w 0x1a9c35491ab1be6 0x3a5c4a98191082e 0x1d5c0fe8a4501fe 0x64618d83a1054e))) (q (q (w 0x14641e9841d0e19 0x163c51441fd88da 0x39044a942158dda 0x6461d082a70322) (w 0x1b43ae81ab0e9d 0xaac0168f9f01b6 0x9f416382cf11c2 0x1cc0cd402d831a)) (q (w 0x1dac3ec81a102e2 0x44744b987850f1a 0x63413e8aa31b96 0x318c7b58a3881b7) (w 0x53c0b8419b8dda 0xbf43b584df00e6 0x217466287850432 0x2a8c29e8ed3027e)))))))) (q (q (q (q (q (q (q (w 0xf4a0a7cdcb19fa 0xdc41bc8219087a 0x18a420f8517146a 0x19e418e8353130a) (w 0x33f409f878c8343 0x1cc02e89bc842f 0x17655b83c7082a 0x1740c6827d0391)) (q (w 0xe4c55b87af042e 0x62202ec3a1201e 0xe8411c918f1ce6 0xf420c4c78f0f4a) (w 0xf5c2bb831d0a7e 0x11b428c81fd07a6 0x372c3c6876f0312 0x6fc6cf41c98742))) (q (q (w 0x146428e8079064e 0x372c0f3886104fa 0x33a420340798742 0x47ac07383710faa) (w 0xe84430901b082e 0x85403983c681cf 0x2adc02e8211086a 0x1761d0900f0726)) (q (w 0x1f84384865d2329 0x6243c783f5082e 0x39e02e83a101ce 0x2eec50e837f1fb1) (w 0x28ca073c0e71c1e 0x16841634189857a 0x24f40148916837f 0x247c01489568423)))) (q (q (q (w 0x240c0148912842f 0x20bc014881e8443 0x8de28c84f8845f 0x294747423b9ef2) (w 0x39ac1d58ae4814b 0x19344bc90291582 0x1fa11ec6ed0cf2 0x1bb45608c0b04ba)) (q (w 0x614314837480ff 0x218413e901b0a26 0x320c4ef8100847f 0x51c1d9900d1c1e) (w 0x6340cd81a904fa 0x1aac56041018dda 0x32340be419ba182 0x26020bec18d144e))) (q (q (w 0x90629f82d72266 0x90e2e186a92055 0x24ac7d98cb51631 0x1d0416f81f4848f) (w 0x53415d41f5853a 0x89434d8065000e 0x33c0d2819f0962 0x33e36c859b03be)) (q (w 0x694111855901f9 0x2082067c0cf044b 0x68c7408a091ffa 0x1b642cd81df034a) (w 0xcfc06287d9054e 0x76c4fd859f0dda 0x4432062c0031252 0x34c13d40e581ca))))) (q (q (q (q (w 0xa743a0822906ca 0x246448f800901a7 0x5fc70241a384c6 0x73411141df9aa6) (w 0x235419d89610a66 0x87410b884d03be 0x250a0e6c1a30006 0x68c0e68249843a)) (q (w 0x145c3d98338839b 0x35c4c281bf0312 0x282418e8ce306a6 0xcfc15389291b96) (w 0x62600181db0dda 0x62441082eb04d1 0x249c05f88cb03b6 0x734492892d0006))) (q (q (w 0xb7c40f40bf8346 0x214510418982ca 0x98a042c0dd1792 0x117a06ec9170312) (w 0x2fc06e892303da 0x12c418484c681bb 0x77c4668abf0a26 0xc0410341898dda)) (q (w 0x50c318833b0a2e 0x28241a988450e12 0x2b046e58165063a 0x27a0a1c2a70dda) (w 0x88c1bb897f0042 0x20342998c4f0676 0x50c413836d1046 0x19e40ef80291b96)))) (q (q (q (w 0x15c00186ed067e 0x27e05f80dd0312 0x5960b280571049 0x24ca0c4c397119d) (w 0x37405f809f02ca 0xc241148d10813f 0x374014809f017f 0x674003409f8006)) (q (w 0xa4402082010786 0x123c36286750092 0x2640fb8fdf139a 0xa40e981150822) (w 0x67c0fa40418006 0x27c48c891f0133 0x374067824901bb 0xd1440f40cf813e))) (q (q (w 0x27c02f82df1206 0x89404f40dd819e 0x59606e80cf0cf2 0x209418e81530311) (w 0x3740b280570dda 0x54c112817282a7 0xc067867901ba 0x31449640cf813e)) (q (w 0x249c36c81491196 0x316067809f04c6 0x1c70e80cb0ad1 0x69425882850446) (w 0xbac06286790db2 0x98c0ed89270052 0x27e001809f019e 0x31638780d30001)))))) (q (q (q (q (q (w 0x27c062839711a9 0x4544062809e8197 0x20e2062c0cb013e 0x7541b340cb872e) (w 0x108c114812900ca 0x27c0018047011e 0x1240b440c5818a 0x8d401b803f021a)) (q (w 0x4ea067c42103a6 0x33c46c80dd8e72 0x23540f68956821b 0xa6c5db87f28277) (w 0x231c0ff807d04ea 0x1ce452b809d0566 0xe5c46c88cd05e2 0x4062810d0276))) (q (q (w 0x1cd410d407d813e 0x3340ab40d381a6 0x1c2c2958ffd1b2a 0x255c204831d105e) (w 0x416e84cf127a 0x27c04e8000819b 0x6542098bf6821b 0xcdc0c980b30f1a)) (q (w 0xba44c08a45065e 0x20ac4268b9d063a 0x252449c82f10e72 0x4ee16e8dcb02ee) (w 0x1ce41b280c706bd 0x3cc403587fe818f 0x260406b8a61066e 0x241c4228823020a)))) (q (q (q (w 0x4a404581ff1b96 0x281c52280d50056 0x4ec17880c70622 0x1f406980cd021a) (w 0x1ae04f8001018a 0x115c7c490b700b1 0x74c05c814520a2 0x1662cd841b0db6)) (q (w 0x1aa03ec04711a9 0x2e604f80010132 0x27a03ec07d0005 0x16403e804722a2) (w 0xc267870f0172 0x2e604f806b00be 0x49a02cc05b00b1 0x177202dc123048a))) (q (q (w 0xfa031c1d500c6 0x75403181690da6 0x1642031c065023a 0x3163698561049e) (w 0x244c4ab8b651015 0x131c2918013018a 0x1240458379096a 0x5340948a3700ce)) (q (w 0x16402d800500c6 0x133c02f80b90132 0x166c20d809f0002 0x2d94400405980d6) (w 0x38fc033808b06f2 0x102406a89330252 0x250c1888909140e 0x251c06e80c7013a))))) (q (q (q (q (w 0x233c1538847164a 0x27c0008059072e 0x124c1c680ec8003 0x108c04783b707f6) (w 0x4540bf812480b3 0xb1c19382c880c7 0xa7415c813880d7 0xab410b80390842)) (q (w 0x6140c082110c56 0xc744078fd50c52 0x16f4000813d0a3a 0xca01cc0030442) (w 0x2dc156409980ae 0xe402f80590422 0xe60018099045e 0x47c10080f92105))) (q (q (w 0xe8a02cc08b0536 0x83c23a80f706e6 0x2de0008dcb0752 0x2e63af877f10f9) (w 0x316153810700d5 0xb1c01590f922e1 0x3da2063c2a70592 0x954063853f0682)) (q (w 0x1e5c062897f14c2 0xb24626802b0172 0x83c1538dcb058e 0x8c05b40b98002) (w 0x1bc1ec40b78002 0x80c171406f88ee 0xd6c39b832f007e 0x34e210829d06ca)))) (q (q (q (w 0x37600082a70481 0x2dc41f40ed909a 0xa9c06e80d301da 0x2e418a831b0622) (w 0x24d2069c5bd0072 0x242c4a8882708a6 0x401c820f01a6 0xfc0f440d38b7a)) (q (w 0x4192076c29d060a 0x37615380dd1f92 0xc5406e8ee7104d 0x410780b90636) (w 0xe406980b9811e 0x114c46c40398b7a 0x60c41c40d3819e 0xd6c1af82890e86))) (q (q (w 0x15b400186df184e 0xc6206ec5bd0002 0x87c3f98513045a 0x6bc46388d51d22) (w 0x16f4000853f099e 0x18603088d881ef 0x34c03080f701b9 0xe42b686df01d6)) (q (w 0x18600185bd0002 0x37640b81af105d 0x22c12d8bad023d 0x20e429f8e910fe6) (w 0x133c0d7834b118e 0x22e07585bd0002 0x22c46c874307b5 0x34c03083bd0512))))))) (q (q (q (q (q (q (w 0x16f4000856d0dbe 0x20e2030c0030072 0x4c4231808b85ce 0x33c210829d11b2) (w 0x22a067c5bd0002 0x147446388d508ea 0x3c0a045c5bd0002 0x33c04581af22ce)) (q (w 0xe403080dd0a3a 0x1862de8001099e 0x6b477380ed002d 0x18402f808f0846) (w 0x5e2de80010072 0x61c491804d0081 0xe400b8161069a 0xa743a140178006))) (q (q (w 0xcbc188835b06be 0x1b7c107895f018e 0xc29e870f0ada 0x16f400080170073) (w 0x477e80168083 0x1a8a026c29d0b7a 0x1164226827306aa 0x19940e785db1f12)) (q (w 0x205c02683bd0516 0xa742108041099e 0xdc0688102809b 0x1f201bc29d009a) (w 0x5c29e8037071e 0x2a8c02085bd0002 0xde2de8001002e 0x23c0d68ee703f5)))) (q (q (q (w 0x400b803700be 0x210201bc0410b7a 0x44b9880d00ae 0x281401b80170b7a) (w 0x5c37685bd0002 0x360c042881e8083 0x16f400088c91082 0xde01b8041002e)) (q (w 0x20e46c18057102d 0xdc142806500c6 0x10400b85bd0002 0x69c743825e802f) (w 0xa9c0e0825714ee 0x20942298942806f 0x251c484820f016e 0x1d62020c017127e))) (q (q (w 0x1363ab80c505a6 0x8c40684531739 0xb746e590651f0a 0x1861bb820f054e) (w 0x2a402c806f1015 0x1847c2803f0e16 0x1341bb8ac720ca 0xe8452c80370322)) (q (w 0x83c02082a71b96 0x1f7c19b8242806f 0x260456384db05ae 0x20fc174853f020a) (w 0x243c234890b1b96 0x244c107881d08a6 0x43a2020c041006e 0xc6c0638a450ade))))) (q (q (q (q (w 0x114c48780411d2e 0x83c01b8913103a 0x2544834037854e 0x6440c985131226) (w 0x2ec01581c31d2e 0x1246268a4505f6 0x4a41488311065a 0x3541b7836306be)) (q (w 0x372c4bf8b91065e 0x1402d80f9054e 0xb7401b800104c6 0x63c4de402b8066) (w 0xcc41d381d90d52 0x2b1c19b84db0fbe 0x165c29f81051302 0x83c411880d104e))) (q (q (w 0x27406640379b96 0xac02f826301c2 0x17c77380b9006e 0xae019802b011e) (w 0x114c40b83bb1071 0x172463f80748067 0x1a9c72080ad0782 0x3a1480d868518f6)) (q (w 0xf5c20e85191d3a 0x11d42348a43004e 0x372c01988d50266 0x5c46783a111a2) (w 0x35142898990804f 0x3e44b88b9b0a66 0x98c178805b0566 0x233c46c88c7004e)))) (q (q (q (w 0x9e1cb802b002e 0x98a019c38b001d 0x205c04e80378776 0x3b9c1cb88d91072) (w 0x9e0158027011e 0xac46481ed1245 0x6440a84027804e 0x1df4807878a8057)) (q (w 0xe8432b8ab71a9a 0x233c46888c7166a 0x5c6e5853d0072 0x2124015883e8083) (w 0x32a015cdcb164a 0x3e401588c715b6 0x9c020800100b6 0xe601c81fa8057))) (q (q (w 0x10659281431019 0x5dc0208e3b0195 0xe4000826301c2 0x17c1e580271dce) (w 0xef2000c02b011e 0xae1ad82ef0396 0x16a000c3970001 0x40138229017a)) (q (w 0x144c0414039854e 0xa6c015831f1792 0x2dec3fd832f123e 0x21047788e911552) (w 0x1c3c4818aa3103e 0xc400b8919004e 0x5e00080391192 0x5c0478ee702e9)))))) (q (q (q (q (q (w 0x9c01c88c90062 0x5e0e880018002 0x9e40680570001 0x4e2015caa312e6) (w 0x26401f806500b2 0xa42678017050a 0x5e01580030002 0x1acc73c87b506ed)) (q (w 0x152c30d85c101f6 0x28cc172804f0aa6 0x372c19d896117ae 0x1bb41538837099e) (w 0x35417b402b8002 0xac00080271412 0x2fc00084cf013e 0xc0008029002e))) (q (q (w 0x16c08780de802f 0x400b82850452 0x5e00581c48003 0x3db41f6844f1e65) (w 0x9e1db8c6b071a 0x252c37a83130255 0x6ec172804b01f6 0x46e582a70676)) (q (w 0x1c25c81168057 0xe636e8001010e 0x10604384b9000d 0x249c4658a311085) (w 0x126000800303b6 0x22d2026c0eb0a0d 0x133c024807b183a 0x15e026800100be)))) (q (q (q (w 0x15c1088c1d02c1 0x17c0018001099e 0xac026882480af 0x15c4238947119e) (w 0x44c275853322fe 0x13600180290772 0x3e5460e833b1089 0x19456a40578002)) (q (w 0x15c4668e0f06f2 0x202bc00100be 0x58202cc64d048e 0x25440e2805b83ba) (w 0x401484cf00ae 0x25cc46740578006 0x13402b8847128e 0xc01484cf0092))) (q (q (w 0x1040138006809b 0xa402684b907f6 0x11141b640278006 0x368c3a08533134e) (w 0x9c001802902f2 0x128c35a80e48083 0x3e0427883850192 0x14cc07c91f309d6)) (q (w 0xcec4b0882512fe 0x164423893f0056 0x9c376804102ee 0x8f4467404d8796) (w 0x5dc02688d11072 0x1361e586ed0082 0x25440e2805b128d 0x401484cf009a))))) (q (q (q (q (w 0xe2400f404d8006 0x29c25c8da311ca 0x1b0c5e9401f9e36 0x3e468689970a66) (w 0x1b64519897f036a 0x19cc4224057876e 0xc841bc80570676 0xf2c00f817704d6)) (q (w 0x29c00180010052 0x15e013804d1e36 0xc844668a572295 0x15c376804104d6) (w 0x29c00180010052 0x106013804d1e36 0xc8410883790ce5 0x58400f817704d6))) (q (q (w 0x13478d80a70082 0xa42678001004e 0x24200fc3cb0006 0x12c46a988c30072) (w 0x7e00f811505ba 0x19c1bc8cf70471 0x8dc0908ad51716 0x3ecc60e878f01f2)) (q (w 0x211c07580f1027e 0x25cc4068849107e 0xfc400f8dcb1546 0x122013c001223a) (w 0x19e42678027043a 0x254400b8946804f 0xa426783f1004e 0x2a5200bc0030002)))) (q (q (q (w 0x9e0008f9500b2 0x104c5698acb0025 0xb045c588850a26 0x152c07c80fb09d6) (w 0x25fc02485330aa6 0x25cc4b081bb104a 0x24fc4a1802b0676 0x133c6e58027108e)) (q (w 0x488e8017054e 0x133c0ee40178dda 0x4001802912a2 0x133c00b8947038a) (w 0x10da00bc0030052 0x10d40f083170472 0x3a4468823d1b96 0x3a4459a88cf03f2))) (q (q (w 0x441c8545031e 0xc01488d90dda 0x21ec00f8017118e 0x2364551881701d6) (w 0x9e00b80030052 0x2354013821d1195 0xc01488d9047a 0x5c46788d11072)) (q (w 0x38741f28fb6802f 0x12c434d80650db2 0xae034880c804f 0x3bc422878101b5) (w 0x212441f802713ee 0xc014800112e6 0xe62b685bd003e 0x18dc27f82d91379))))))))) (q (q (q (q (q (q (q (q (w 0x57406086ff0e06 0x449c61083f702c6 0xcc480b8211057e 0x298401080ef066e) (w 0x9c07c8eb112fe 0xe44a88913038a 0x5c00f84cf1b96 0x401483f10ada)) (q (w 0x1e0442640218006 0x3f400988451076 0x14cc4b088430362 0x1b640008e1d1f6e) (w 0xe601084b1002e 0x1e045f587411099 0x3bc34688450026 0x25fc0038af30676))) (q (q (w 0xe407c810f05d6 0x5c258869b0002 0x1e044ab40398042 0x3f400982111076) (w 0x133c0008fb70362 0x2bcc36c80030052 0x1d0410b40418962 0x844009878117d6)) (q (w 0x10475880ef0d1a 0x401c81db15e6 0x5c0018029099e 0x462010c0210962) (w 0x1fcc07580271b0a 0x2aa42a28e91102e 0x236400b856d1546 0x7c46380030052)))) (q (q (q (w 0x88a00fc0211072 0x194077814d032e 0x1e0434d8af3119a 0x235400b80010962) (w 0x7c4658021043a 0x354c03240178042 0x5e00b81150246 0xaac1bf83e11f3d)) (q (w 0x287447082cf0d62 0x2ba00fc001031a 0xddc38189bd0f3e 0x1842010cdcb062a) (w 0x6d40f2879f0706 0x29140358a61055e 0x27ac28c85150042 0x240c1cf84750046))) (q (q (w 0x6ec48b805f0b36 0x2c0b986d3054e 0x25cc491891b07e2 0x8600b80030002) (w 0x240a011c7810001 0x8402f851d13da 0x25cc1568023122e 0x10641ec4021802e)) (q (w 0x8dc5c5863d235e 0x1552011cdcb1562 0x8c03981711d3a 0x1d3c3c7876f0fa6) (w 0x46e5813f0f1a 0x8140f340239546 0x402f8014804f 0x13c0354015802e))))) (q (q (q (q (w 0x2102014c2a712fe 0x2052010c0170042 0xb843ef84df0432 0x1e24200874b1112) (w 0x14f40d98027190e 0x372c88e8aa31496 0xa9c61d856d07e2 0x5b423540398002)) (q (w 0x22840c78287137a 0x321c80b86a90802 0xcdc53087df09b6 0x414174853f075a) (w 0x41f88dcb1302 0x211402f883e8083 0x211c3698cc88093 0x16a42ca8851107e))) (q (q (w 0x3e1451980a9036a 0x9bc1bb906518a2 0x1240c68c1d224e 0x41f882a71b96) (w 0x5dc01080410072 0x22840378286809b 0x3fc7c284010152 0x372c18a837720ca)) (q (w 0x13e00083f1054e 0x14ec43085190829 0xa406387df05e6 0xfc46e5804f018a) (w 0xa602080390002 0x5c474e84e30475 0x9443b481f100e6 0x28cc0c587530e8a)))) (q (q (q (w 0xa40db826f1d8a 0x41538c3b1b96 0x9bc02740298082 0xa9c000818d224e) (w 0x7f426b8576809f 0x1f5c530863d0832 0x3644308753202e 0x147418e880f01ae)) (q (w 0x13402780291412 0xa9c61d83f11b96 0x8402080390002 0xa409680488053) (w 0x8402080390002 0x11ec7628076809b 0x4240db826f03e2 0x41538c3b04f2))) (q (q (w 0x372c18e837c809f 0x101461290c680af 0x6346108f0b1d6e 0xa4096804f009a) (w 0x41538c3b0082 0x24fa014c0210072 0x242c6388df30646 0x18744a886f900be)) (q (w 0x8401c80290c36 0x207a010c001002e 0x245c48f80691cca 0x46e5805f002a) (w 0x5c48d802104c6 0x8ac2998154802b 0x2102014c0170e82 0x2774295803d0016)))))) (q (q (q (q (q (w 0x247c0cc831d103e 0xa9c88e86ed0052 0x246c010826307e2 0x54481800102f6) (w 0x3d4714400b802e 0xc7448b822f0722 0xab439c81990f02 0x54481800b1246)) (q (w 0x98c001800102f6 0xaa005c0170042 0x5dc41f80491cca 0xa1a00ac0011b96) (w 0x228455883d908e2 0xed425580a900e2 0x16643d586b30802 0xa9c01387890f1e))) (q (q (w 0xfc40a886ed223a 0x4d2013cdcb0002 0x180c28b851f1562 0x35406b80d9130a) (w 0x9c504831d0096 0x41538c3b1b96 0x18dc30b801a804f 0x1a41fb827d07c6)) (q (w 0x544013818d224e 0xfc41538dcb002a 0x447400b802104c6 0x2124005800117ca) (w 0x57a00ac00b17ca 0xfc46e5804902a2 0x6e000878117ca 0x310c28985331bf1)))) (q (q (q (w 0x5400d8c57191e 0x2c00b802104c6 0x8ac14f8034802b 0x2fd200dc1770e82) (w 0x1e240828c87079e 0xfc44c0833705d2 0x2cc4a140278002 0x14cc1158e9f12ae)) (q (w 0xf2c0028267004e 0xcbc00a802104c6 0x2c0828fb31302 0x20ba014c0170002) (w 0xa3c24b881d013a 0xc441b082a1052e 0x6c3a0912700d2 0x2604197802902ee))) (q (q (w 0x8413180011b96 0x6e00b80150016 0x2144014c2810425 0xa2015c84d0e82) (w 0x6c4a889490e72 0x5401082630056 0x3ac1c8401b802e 0x5340e3881c8057)) (q (w 0x241c48480b30056 0xae01a8739013a 0x99c013854f0465 0x3ecc01583cb000a) (w 0x414174832f066e 0x2c1f88dcb1302 0x6c3c08679002a 0x5c01082630002))))) (q (q (q (q (w 0x78c2958018804f 0x436f8845101a 0x214439c86790006 0x1d2c1ab40198092) (w 0x18c4218402b9b96 0x1e9474d839b0056 0x35c06c86030ea6 0x282418e804b01aa)) (q (w 0x372c01380490032 0x54153800b1876 0x98c000801b0f02 0x2cfa005c0170042) (w 0x254462b8c430e72 0x98c00a801b0016 0xdaa005c0170042 0x8541df8e8f0a2a))) (q (q (w 0x46e5805d029e 0x11f200accfd0dda 0x3c0c3dd843d02da 0x9f4381878d2316) (w 0x5f40d483f70202 0x63c00a826d031a 0x98c67e8a4b0a7a 0x232446880011b96)) (q (w 0x1bb438780170016 0x43043588f668033 0xe943ed87890cb6 0x2cd456b8dcb00ba) (w 0x6e000895f066a 0x9b473282b30fe1 0x14cc41c801b118e 0x400c87410456)))) (q (q (q (w 0x235400b88c911a2 0x43040e440198016 0x367c12c80790d62 0x3fdc00e895b0043) (w 0x98c46488d10002 0x5c19188cf04da 0x233402f801911b2 0x430200ec00b11aa)) (q (w 0x192c0e48df30d5e 0x30c39581b900f2 0x14cc29f8c271d92 0x17c19188cf003a) (w 0x234400088cd04da 0x6446c87371192 0x5c005826311aa 0x92c04d8818803b))) (q (q (w 0x5b43f98cb7011a 0x14fc2bb857b08c6 0xc4415987031072 0x4463817d07ee) (w 0x6446c88d51192 0x7400b800b04c6 0x1cdc24d8816803b 0x32dc46a801911b2)) (q (w 0x14fc74880370016 0x5c00582631192 0xa40058839003a 0x235400c88d90e6e) (w 0xe943d840198016 0x146460483a10736 0x4cc00ec21f0a26 0x46e5826d08ea))))))) (q (q (q (q (q (q (w 0x98c29f801911a2 0x232401b881701d6 0x43c0800b002e 0x38c01740278032) (w 0x14f47688089031e 0x372c3768aa319fa 0xa600081330336 0x9e00580271071)) (q (w 0x148c009820b10fd 0x1446c803b0216 0x5c4648003008e 0x9b402f81e30fe6) (w 0x640138781119a 0xc00086df0016 0x6ac0ad8022800b 0xab448d8073086a))) (q (q (w 0x258a005c001002e 0x8c421a82ab00da 0xc4402a823901e6 0x63c197833d06b6) (w 0x2437685451552 0x372c00082ad027e 0x247c00587fb0542 0x17c4818841002e)) (q (w 0x48a004c0170b3e 0x1fea005c0eb0a16 0xc44748832f037a 0x40401685451552) (w 0x245c0d4800b1206 0x246c16e8dcb0012 0x207c00282ad123e 0x5c1318001002e)))) (q (q (q (w 0x144c1ce8bb28013 0xcc0078275051a 0x3f4408f8bc9012e 0x1d0c36b81f30692) (w 0x3ac33c86df093a 0x2c48184750006 0x3e00b8263000a 0x964029823f0c4d)) (q (w 0x7c41bc85c3122e 0x428452f8a411e8e 0x3c3fd828300e6 0x2c48184750336) (w 0x1416e800101d6 0x5c131881f1236 0x15b401840098012 0x2600b80050012))) (q (q (w 0xc40048aa30559 0x240a005c017000a 0x302c48b805f0a1e 0x4018851d0016) (w 0x2418e8005002e 0x11644d080a28013 0x25d424581d708aa 0x2e3308d811a02)) (q (w 0xb0c10a85c3077d 0x3a42248877137a 0x3b4c67e8dcb02da 0x1bb4000853d031e) (w 0x244c024800f8012 0x5dc3fc84790e6e 0x17c2cf80051216 0x6639b84788027))))) (q (q (q (q (w 0x200c403801b1016 0x1416e853f1d22 0x63c00a40238012 0x1416e86ed0a7a) (w 0xe8400840158012 0x1cc1bc83d70236 0x400290a108ee 0x6442840278012)) (q (w 0xbe4268005005b 0x8c01781b30029 0x5c13180090026 0x1ac42e186a48027) (w 0x8e40798215077e 0x1bb40c78ed319fa 0x47f880090a7a 0xc419a80488063))) (q (q (w 0xcbc28a835b0622 0x244c525853d063e 0x5dc23c82a10e6e 0x5c13180051216) (w 0xc602f859f0012 0xd6c04080b50911 0x256c35890c08067 0x40048dcb01ce)) (q (w 0x251c2f181ee806f 0xc441de824d006e 0x1401f8cb90066 0x3fda019c0150156) (w 0x44b8895b0042 0x2c00840218012 0x8400280170066 0x43f4250400b8b3e)))) (q (q (q (w 0x279c2c5829501f2 0x141a48009061a 0x1b0467d84808023 0x1fdc1a781d70222) (w 0x4419583bd064a 0x250c36b83490b36 0x54010800b12ae 0x2e2cf8005002e)) (q (w 0x2c8bf80191291 0xb4426400b800a 0xc4005853d0a7e 0x98c00480050026) (w 0x122005c05f002e 0x4600487f91b4e 0xb746e5853f0039 0x240008535000a))) (q (q (w 0x440f187eb0027 0x167c07586df1506 0xc000867918e2 0x217c002401180be) (w 0x98c005801101d6 0x2d0c003400b802e 0x460758f9d1b2a 0x443fc800f1225)) (q (w 0x140bb84790e6e 0x241c0808912801f 0x3c23c80110e6e 0x1416e8dcb02ee) (w 0xba007c0010df2 0x1be40078023002a 0x422c525400f8002 0x1cdc483891302fa)))))) (q (q (q (q (q (w 0x5dc24e82a10022 0x6600480050002 0xa640ac80b1068d 0xd6c03384890136) (w 0x7c13e83110142 0xa8439b893d031a 0x400486f901d6 0x76002849d0156)) (q (w 0xa540f581b50089 0xc443c982750856 0x24e44ab818d003e 0x3c00c8015003a) (w 0x5c13180050dbe 0xc004800b0df2 0x146463c400f8002 0x3adc4498c6706ee))) (q (q (w 0x634605825d1e16 0x14008890714ce 0x4633c80010df2 0x1034356853b1e99) (w 0x9747f7827d0b4e 0x372c0c6807f0c56 0x6623a80090002 0x11d400c80131089)) (q (w 0x2c37c800f0022 0x5c131800101d6 0x34dc04380068017 0x2074003cf9d06a2) (w 0x20ba007c00b000a 0x78c4158015004e 0x209c00180010dbe 0xa841a1882e8023)))) (q (q (q (w 0x209c002882b002a 0xa40c78432803b 0x1bb4525853d02ce 0x4cc0cd8dcb19fa) (w 0x2092010c0010012 0x19401281110d92 0x14fc009821f01aa 0x2400080051b96)) (q (w 0x74010882f08ea 0x209c00780110fd2 0x2034005801704c6 0x32fc1f940118016) (w 0x64188882b002a 0x3c0088823003e 0x5c131800b104e 0x12005c009000a))) (q (q (w 0x84a007c00b06b2 0x6c41780119592 0x1d04115880d0a66 0x209c00482dd1056) (w 0x140058007103a 0x11c4174013801e 0x1c00986790412 0x24002800b001e)) (q (w 0x33a4168400b8006 0x14cc0b785771002 0xd240b58729193a 0xd437586d70e6e) (w 0x2a8c502817d014a 0x5dc18e851d101e 0x240058001000a 0x4bc049814a801f))))) (q (q (q (q (w 0x1d9c3ad85730a7e 0x1b5c1a48bb300a2 0x1bbc13c8c6107fa 0x18c401a86eb0d4e) (w 0xfa46a280d901ae 0x15c626827f10c2 0x12144078aa3140a 0x3c1cc831d0a3a)) (q (w 0x2c00080051b96 0x3e004801704c6 0xe840e481b90b91 0x9e4861802a8027) (w 0x15c13f86311e2a 0x6e40e4401588ea 0x1cdc1a488011d92 0x143ff880b1b52))) (q (q (w 0x31340078eeb1546 0x2184052831d144e 0x42040c2880f0c52 0x400b82630a3a) (w 0x2200cc0090016 0x251a009c0010026 0x5aa00ec93d1b52 0x1400c801d0e6e)) (q (w 0x61440786291546 0x281435380132102 0x147451380a510c2 0x4005831d189a) (w 0x6600b8263001e 0xe54217917b0b8d 0x255c2cd83490b72 0x644a18939100e)))) (q (q (q (w 0x3bac55180050026 0xc745138c4d001e 0x121406a8861014a 0x2814353880f0c52) (w 0x98c28e9081030a 0x540058001002e 0x203c62680d901ae 0x3c18e851d090a)) (q (w 0x24000801704c6 0x4dc002400f8016 0x1c0234013801e 0xc743f88209006a) (w 0x2400280130cf2 0x3c00580030002 0xb742a8801a800f 0x1222009c009000a))) (q (q (w 0x1d0413b81a1044e 0x1c0028dcb108e 0x2c18e800f0fe2 0x372c02e80130002) (w 0x2c18e8c4d000e 0x38fa00ac0090002 0x256c1ea86b106f2 0xc7400480070742)) (q (w 0x83413b40178016 0x14cc00b8947003a 0x1d041a8822b00ce 0x1fc40028015007e) (w 0x4005831d001e 0x24f40098844802b 0x31343f88007002a 0x56000800b063a)))))))) (q (q (q (w 0x1400a87350021 0x10540a34011801e 0x6ac55885170a3e 0x1744c28013086a) (w 0x8241a8895700ce 0xc743f88c4d0022 0x400282dd1b96 0x24003800f0016)) (q (w 0x217c00683508023 0x504003400d9016 0x2600180090022 0x78c00482090019) (w 0x1c00080030dbe 0x3c00280110cf2 0xc104893c8007 0x19e418e87f10012))) (q (w 0x14005800f0022 0x430002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h62 h64 h76 h79 h80 h92 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1036 u92 92),(R u101 Z1890 101),Z2689⟩,⟨⟨(R u76 Z178 76),Z4008,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1198,Z2042,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z529,Z4102,Z529,Z529⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R u62 Z3168 62)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1734 u42 42),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u85 Z1069 85),(R u37 Z1915 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4029,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1228 96),Z2058,Z2909⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4130,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R Z1521 u32 32),(R Z2351 u42 42),Z3255⟩,⟨Z923,Z1773,Z2548,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3971 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2792⟩,⟨⟨(R u1 Z415 1),Z4049,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1293,(R u106 Z2152 106),(R u121 Z2941 121)⟩,⟨⟨Z674,Z4149,Z674,Z674⟩,(R Z1577 u32 32),Z2390,(R u96 Z3310 96)⟩,⟨Z954,Z1810,Z2607,Z3704⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2009,Z2837⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4084,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1358,(R (R Z2196 u59 59) u171 171),Z3083⟩,⟨Z731,(R u96 (R Z1656 u80 80) 96),Z2416,Z3417⟩,⟨Z988,Z1851,Z2646,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1041 u92 92),(R u101 Z1895 101),Z2693⟩,⟨⟨Z183,Z4015,Z183,Z183⟩,(R u96 Z1213 96),Z2046,Z2887⟩,⟨⟨(R Z533 u12 12),Z4107,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1482 85),(R u101 Z2313 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z896,Z1751,(R Z2482 u108 108),Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3956,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),(R u101 Z1934 101),Z2753⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4034,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1242 57),Z2064,(R u57 Z2924 57)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4135,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1538 96),(R u106 Z2366 106),Z3260⟩,⟨Z928,Z1783,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3975 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,(R u96 Z1586 96),Z2395,Z3319⟩,⟨Z962,Z1817,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z147,Z3994,Z147,Z147⟩,(R u85 Z1166 85),Z2019,Z2841⟩,⟨⟨(R u76 Z497 76),Z4088,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2217 u108 108),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),(R Z2432 u79 79),Z3469⟩,⟨Z1001,Z1860,Z2677,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2697⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,(R u96 Z1219 96),Z2050,Z2900⟩,⟨⟨(R u76 Z546 76),Z4111,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1500,Z2325,Z3225⟩,⟨Z900,(R u106 Z1755 106),(R (R Z2486 u80 80) u108 108),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3961 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u62 Z2767 62)⟩,⟨⟨(R Z400 u80 80),Z4040,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),(R u57 Z2928 57)⟩,⟨⟨Z650,Z4140,Z650,Z650⟩,Z1565,(R Z2379 u126 126),Z3296⟩,⟨Z933,Z1796,Z2583,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2813⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1319,Z2181,(R u121 Z3029 121)⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,(R Z1605 u79 79),Z2401,Z3325⟩,⟨Z970,Z1831,Z2629,Z3774⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,(R u85 Z1171 85),Z2024,Z2853⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4092,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R Z1389 u92 92),(R Z2221 u108 108),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 (R u65 Z1692 65) 101),Z2439,Z3475⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1869 u108 108),Z2681,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z286,Z4025,Z286,Z286⟩,Z1224,Z2054,Z2904⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,Z1517,(R u62 Z2343 62),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z908,Z1765,Z2511,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3965 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),Z1958,(R u62 Z2771 62)⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4144,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1571,Z2386,(R u96 Z3300 96)⟩,⟨Z943,Z1800,(R Z2592 u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2824⟩,⟨⟨Z476,Z4064,Z476,Z476⟩,(R Z1339 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨(R Z723 u80 80),Z4166,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1647 96),Z2409,Z3352⟩,⟨Z982,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2642,Z3820⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4004,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1189,Z2030,Z2859⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,Z1393,(R u37 Z2281 37),(R u121 Z3144 121)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R (R Z2457 u44 44) u176 176),Z3493⟩,⟨Z1019,(R u37 Z1879 37),Z2685,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3912,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1037 u92 92),(R u101 Z1891 101),Z2690⟩,⟨⟨Z179,Z4009,Z179,Z179⟩,Z1201,Z2043,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z530,Z4104,Z530,Z530⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u62 Z3178 62)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1737 u42 42),Z2463,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3953,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R Z1931 u166 166),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4030,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,Z2059,Z2910⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4132,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1527 96),(R u106 Z2356 106),Z3257⟩,⟨Z924,Z1774,Z2560,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3972 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2795⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1294,(R u106 Z2161 106),(R u121 Z2942 121)⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,(R u96 Z1580 96),Z2391,(R Z3311 u126 126)⟩,⟨Z956,Z1811,Z2613,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2011,Z2838⟩,⟨⟨(R u106 Z492 106),Z4085,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,(R (R Z3099 u108 108) u122 122)⟩,⟨Z734,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2420,Z3424⟩,⟨Z989,Z1854,Z2674,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1896 101),Z2694⟩,⟨⟨(R u76 Z184 76),Z4016,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1215,Z2047,Z2888⟩,⟨⟨(R Z534 u12 12),Z4108,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1487 85),(R u101 Z2316 101),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z897,(R u106 Z1752 106),(R (R Z2483 u80 80) u108 108),Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3957,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R u62 Z2764 62)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R u96 Z1540 96),(R u106 Z2368 106),Z3261⟩,⟨Z929,Z1785,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R Z1983 u167 167),Z2806⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R u106 Z2168 106) u122 122),(R u121 Z3026 121)⟩,⟨⟨(R Z695 u142 142),Z4155,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u96 Z1588 96),Z2398,Z3321⟩,⟨Z967,Z1818,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z148,Z3997,Z148,Z148⟩,(R u85 Z1168 85),Z2020,Z2849⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4089,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1379,(R Z2218 u108 108),Z3105⟩,⟨Z781,(R u37 (R u1 Z1672 1) 37),(R Z2434 u79 79),Z3470⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1865 u108 108),Z2678,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z1905,Z2698⟩,⟨⟨(R Z270 u5 5),Z4021,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,Z2051,Z2901⟩,⟨⟨(R u76 Z547 76),Z4113,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1506,Z2329,Z3227⟩,⟨Z901,(R u106 Z1756 106),(R (R Z2487 u80 80) u108 108),Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3962 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u62 Z2768 62)⟩,⟨⟨(R Z401 u80 80),Z4041,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z651,Z4141,Z651,Z651⟩,Z1566,Z2382,(R u96 Z3297 96)⟩,⟨Z934,Z1797,(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3981,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2814⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R (R Z1336 u92 92) u122 122),Z2183,(R u121 Z3036 121)⟩,⟨⟨(R Z718 u80 80),Z4161,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1634 96),Z2402,Z3327⟩,⟨Z971,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2630,Z3810⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z1180,Z2025,Z2855⟩,⟨⟨(R u106 Z503 106),Z4093,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1390 u92 92),Z2222,(R u57 Z3117 57)⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2444,Z3488⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1870 u108 108),Z2682,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,(R u96 Z1225 96),Z2055,Z2906⟩,⟨⟨(R Z564 u79 79),Z4127,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u62 Z1518 62),Z2344,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z920,Z1770,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3967 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u62 Z2773 62)⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4145,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1572,Z2387,Z3307⟩,⟨Z944,Z1801,(R Z2593 u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2829⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4079,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z725,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2411,Z3380⟩,⟨Z983,Z1845,Z2643,Z3821⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4005,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1192,Z2031,Z2862⟩,⟨⟨Z524,Z4097,Z524,Z524⟩,Z1447,(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3495⟩,⟨Z1027,(R u37 Z1885 37),Z2686,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1039 u92 92),(R u101 Z1892 101),Z2691⟩,⟨⟨(R u76 Z181 76),Z4010,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1203 u32 32),Z2044,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z531,Z4105,Z531,Z531⟩,(R u85 Z1478 85),(R u101 Z2310 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z883,(R u106 Z1749 106),Z2464,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3954,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z4031,Z333,Z333⟩,Z1235,Z2060,Z2911⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4133,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1529 96),Z2359,Z3258⟩,⟨Z925,Z1775,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨Z87,(R Z3973 u79 79),Z87,Z87⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2798⟩,⟨⟨(R u1 Z420 1),Z4052,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z684,Z4151,Z684,Z684⟩,(R u96 Z1583 96),Z2392,Z3317⟩,⟨Z957,Z1813,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2016,Z2839⟩,⟨⟨(R u106 Z495 106),Z4086,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2214,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z736,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2425,Z3427⟩,⟨Z990,Z1856,Z2675,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3940 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),(R u101 Z1898 101),Z2695⟩,⟨⟨(R u76 Z185 76),Z4017,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 Z1216 96),Z2048,Z2889⟩,⟨⟨(R u76 Z541 76),Z4109,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1488 85),(R u101 Z2317 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z898,(R u106 Z1753 106),(R (R Z2484 u80 80) u108 108),Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),Z2765⟩,⟨⟨Z370,Z4037,Z370,Z370⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R Z1551 u126 126),Z2370,Z3262⟩,⟨Z930,Z1788,Z2577,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3977 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u101 Z1985 101),Z2811⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1313 u58 58) u154 154),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨(R Z696 u142 142),Z4156,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1592,Z2399,Z3322⟩,⟨Z968,Z1819,Z2626,Z3769⟩⟩,⟨⟨⟨Z151,Z3998,Z151,Z151⟩,(R u85 Z1169 85),Z2022,Z2850⟩,⟨⟨(R u76 Z499 76),Z4090,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1384,(R Z2219 u108 108),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),Z2435,Z3471⟩,⟨(R (R Z1012 u52 52) u148 148),(R Z1866 u108 108),Z2679,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z2699⟩,⟨⟨Z284,Z4022,Z284,Z284⟩,(R u96 Z1222 96),Z2052,Z2902⟩,⟨⟨(R u76 Z548 76),Z4124,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u62 Z1507 62),(R u62 Z2332 62),Z3231⟩,⟨Z903,(R u106 Z1758 106),Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3963 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1086 21),(R u101 Z1941 101),Z2769⟩,⟨⟨(R Z403 u80 80),Z4042,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z2935 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4142,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1569,Z2383,Z3298⟩,⟨Z936,Z1798,(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2815⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,(R (R Z1337 u92 92) u122 122),Z2185,(R u121 Z3037 121)⟩,⟨⟨(R Z719 u80 80),Z4162,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1636 96),Z2404,Z3328⟩,⟨Z972,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2639,Z3816⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4002,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1182,Z2028,Z2856⟩,⟨⟨(R u106 Z504 106),Z4094,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1391 u92 92),Z2276,(R u57 Z3118 57)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2450,Z3489⟩,⟨Z1016,(R u37 Z1873 37),Z2683,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,(R u96 Z1226 96),Z2056,Z2907⟩,⟨⟨(R u76 Z593 76),Z4128,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u62 Z1519 62),(R u62 Z2345 62),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z921,Z1771,Z2537,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3968 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2776⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,(R u106 Z2148 106),(R u121 Z2939 121)⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1573,Z2388,(R u96 Z3308 96)⟩,⟨Z945,Z1808,Z2594,Z3701⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z2830⟩,⟨⟨(R u76 Z486 76),Z4080,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z727,(R u96 (R Z1654 u92 92) 96),Z2413,Z3412⟩,⟨Z984,Z1848,Z2644,Z3823⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4006,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1194,Z2034,Z2875⟩,⟨⟨Z525,Z4098,Z525,Z525⟩,(R u21 Z1449 21),(R u37 Z2287 37),(R Z3155 u126 126)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1725,(R (R Z2459 u64 64) u176 176),Z3500⟩,⟨Z1028,(R u37 (R Z1888 u5 5) 37),Z2687,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u101 Z1894 101),Z2692⟩,⟨⟨(R u76 Z182 76),Z4012,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1206 u32 32),Z2045,Z2886⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,(R u85 Z1481 85),(R u101 Z2311 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z894,Z1750,Z2475,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z336,Z4033,Z336,Z336⟩,(R u57 Z1239 57),Z2061,(R u57 Z2923 57)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4134,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1537 96),(R u106 Z2362 106),Z3259⟩,⟨Z927,Z1782,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨Z88,(R Z3974 u79 79),Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R Z2803 u126 126)⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z685,Z4153,Z685,Z685⟩,(R u96 Z1584 96),Z2394,Z3318⟩,⟨Z959,Z1814,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u85 Z1159 85),Z2017,Z2840⟩,⟨⟨(R u76 Z496 76),Z4087,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2216,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z743,Z1659,(R Z2430 u79 79),Z3449⟩,⟨Z992,Z1857,Z2676,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u101 Z1901 101),Z2696⟩,⟨⟨(R u76 Z187 76),Z4018,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u96 Z1217 96),Z2049,Z2896⟩,⟨⟨(R u76 Z542 76),Z4110,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1496,(R u101 Z2320 101),Z3211⟩,⟨Z899,Z1754,(R Z2485 u80 80),Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1938 101),Z2766⟩,⟨⟨Z391,Z4038,Z391,Z391⟩,(R u57 Z1251 57),(R Z2086 u42 42),(R u57 Z2927 57)⟩,⟨⟨(R Z644 u5 5),Z4138,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1553,(R u106 Z2373 106),Z3263⟩,⟨Z932,Z1791,Z2580,Z3663⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3978 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2812⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,(R u121 Z3028 121)⟩,⟨⟨(R Z697 u142 142),Z4157,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1597,Z2400,Z3323⟩,⟨Z969,Z1825,Z2627,Z3773⟩⟩,⟨⟨⟨Z154,Z3999,Z154,Z154⟩,(R u85 Z1170 85),Z2023,Z2852⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4091,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R Z1388 u92 92),(R Z2220 u108 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),Z2437,Z3473⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1868 u108 108),Z2680,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2700⟩,⟨⟨Z285,Z4024,Z285,Z285⟩,(R u96 Z1223 96),Z2053,Z2903⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,(R u62 Z1510 62),(R u62 Z2339 62),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z906,Z1761,(R u57 Z2490 57),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z1957,(R u62 Z2770 62)⟩,⟨⟨(R Z404 u80 80),Z4043,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4143,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1570,Z2385,(R u96 Z3299 96)⟩,⟨Z941,Z1799,(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2823⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,(R (R Z1338 u92 92) u122 122),Z2188,(R u121 Z3038 121)⟩,⟨⟨(R Z720 u80 80),Z4164,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1641 96),Z2406,Z3351⟩,⟨Z980,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2641,Z3817⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4003,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1188,Z2029,Z2858⟩,⟨⟨(R u106 Z505 106),Z4095,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1392 u92 92),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨Z1018,(R u37 Z1878 37),Z2684,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,Z1227,Z2057,Z2908⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4129,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u62 Z1520 62),(R u62 Z2349 62),Z3252⟩,⟨Z922,Z1772,Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3969 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),Z2791⟩,⟨⟨(R u1 Z411 1),Z4047,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R u106 Z2150 106),(R u121 Z2940 121)⟩,⟨⟨Z672,Z4148,Z672,Z672⟩,(R Z1574 u32 32),Z2389,(R u96 Z3309 96)⟩,⟨Z946,Z1809,Z2606,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3989,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1154 u151 151),(R u101 Z2000 101),Z2832⟩,⟨⟨(R u76 Z488 76),Z4083,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨Z730,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2414,Z3415⟩,⟨Z985,Z1850,Z2645,Z3824⟩⟩,⟨⟨⟨Z177,Z4007,Z177,Z177⟩,Z1195,Z2035,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z528,Z4101,Z528,Z528⟩,(R u21 Z1452 21),(R Z2299 u173 173),(R u62 Z3167 62)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1728,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨Z1031,(R u101 Z1889 101),Z2688,Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
