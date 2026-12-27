import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124083) (lf 53332488618016) (lf 15772057652)) (node (lf 3556941843) (lf 680003) (lf 13429788191944845590604) (lf 139653278580836)) (node (lf 29140078370853) (lf 13758931085) (lf 69827176546398) (lf 29140078370853)) (node (lf 1433647) (lf 6376087635) (lf 3285391) (lf 1433647))) (node (node (lf 4630814725) (lf 68723839311917) (lf 486445941139456036) (lf 14227767363)) (node (lf 712727) (lf 1026932878448541828) (lf 16040911055) (lf 712727)) (node (lf 56628003282983) (lf 1712209) (lf 3326211) (lf 56628003282983)) (node (lf 35737416622121) (lf 6510321741) (lf 126453501706256) (lf 35737416622121))) (node (node (lf 2751537159) (lf 69823350956079) (lf 127558852591782) (lf 16913031292)) (node (lf 119859250946194) (lf 7047012361) (lf 1007699) (lf 119859250946194)) (node (lf 468396903785332744) (lf 6107603027) (lf 3178801) (lf 468396903785332744)) (node (lf 12953460909) (lf 53332690034775) (lf 15301640227) (lf 12953460909))) (node (node (lf 13892968591) (lf 35738289143856) (lf 136904835915945) (lf 15772336214)) (node (lf 4362346513) (lf 1794255) (lf 2039929) (lf 4362346513)) (node (lf 1925295) (lf 51682885550102) (lf 3293521) (lf 1925295)) (node (lf 32988905898004) (lf 140202833862863) (lf 125355600674856) (lf 32988905898004)))) (node (node (node (lf 1335429) (lf 12819325083) (lf 8302034753247350751392) (lf 12885450816)) (node (lf 434197) (lf 1613893) (lf 16980484325) (lf 138553901154406)) (node (lf 55528088969221) (lf 5436465223) (lf 17114710238) (lf 55528088969221)) (node (lf 4228243495) (lf 14967087323) (lf 3187075) (lf 4228243495))) (node (node (lf 13221601413) (lf 8389107765) (lf 1892455) (lf 15033172035)) (node (lf 14429642887) (lf 6912925767) (lf 131407143362735) (lf 14429642887)) (node (lf 6912598055) (lf 53331750395921) (lf 3227941) (lf 6912598055)) (node (lf 35737416605713) (lf 8389369941) (lf 139647641436176) (lf 35737416605713))) (node (node (lf 2751537157) (lf 12953575611) (lf 7047274597) (lf 123159530176596)) (node (lf 6241624097) (lf 57179973926920) (lf 679987) (lf 6241624097)) (node (lf 128104984289447) (lf 102157552558725185994768402) (lf 3244351) (lf 128104984289447)) (node (lf 11879653521) (lf 69825498701903) (lf 16643981347) (lf 11879653521))) (node (node (lf 114909770817673) (lf 106115691421873) (lf 1117020816129425576) (lf 125359358771296)) (node (lf 6510092321) (lf 1053962173398220994) (lf 8389615707) (lf 6510092321)) (node (lf 4094042157) (lf 122060287959190) (lf 3277151) (lf 4094042157)) (node (lf 4161159190) (lf 14967070935) (lf 136350717116456) (lf 4161159190)))) (node (node (node (lf 1335443) (lf 68723839311931) (lf 1013430876934635680) (lf 123158187999296)) (node (lf 5704687637) (lf 6778691653) (lf 16980484269) (lf 16912449643)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 140203706269886) (lf 88253503491431971867082756)) (node (lf 7449600047) (lf 68725987057755) (lf 98965710602256) (lf 7449600047))) (node (node (lf 2617434119) (lf 106115557138605) (lf 495453140528414758) (lf 15435874371)) (node (lf 2214764553) (lf 98531217821735768159698950) (lf 15638077617) (lf 2214764553)) (node (lf 783718705347707014) (lf 123709085573265) (lf 3211559) (lf 783718705347707014)) (node (lf 106114751783081) (lf 123709890928845) (lf 12886237248) (lf 106114751783081))) (node (node (lf 2751602697) (lf 17114341567) (lf 7047274537) (lf 15772319828)) (node (lf 14966595727) (lf 647235) (lf 2040021) (lf 14966595727)) (node (lf 8560081976655523119240) (lf 46734747664404) (lf 3342663) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 12913288357932669026382) (lf 17046986878) (lf 3557187603))) (node (node (lf 7674638256168252850312) (lf 869299194305118384) (lf 876643) (lf 136354475212896)) (node (lf 15101075617) (lf 7315529805) (lf 2072701) (lf 15101075617)) (node (lf 7315365933) (lf 136903762043093) (lf 3342691) (lf 7315365933)) (node (lf 136902151184565) (lf 17114587351) (lf 12080144436) (lf 136902151184565)))) (node (node (node (lf 2483101701) (lf 35738221977645) (lf 55531981545509) (lf 15772155968)) (node (lf 188435) (lf 55531042021381) (lf 69826438291503) (lf 138555109113976)) (node (lf 125905692598437) (lf 16040730831) (lf 3227907) (lf 125905692598437)) (node (lf 12819226791) (lf 53332555767885) (lf 116557896908816) (lf 12819226791))) (node (node (lf 11208417415) (lf 4362592315) (lf 131407143297191) (lf 1597547)) (node (lf 2147663880) (lf 1035941177349128326) (lf 130857723101360) (lf 2147663880)) (node (lf 22542605918217) (lf 14027432081) (lf 3195179) (lf 22542605918217)) (node (lf 11879702673) (lf 1135030266232520916) (lf 14228414548) (lf 11879702673))) (node (node (lf 112161729912964) (lf 35738356260913) (lf 8121032745) (lf 123159664394326)) (node (lf 1318945) (lf 1679555) (lf 2072757) (lf 1318945)) (node (lf 385059) (lf 52232641372183) (lf 3260747) (lf 385059)) (node (lf 33538661720085) (lf 15101321435) (lf 13087604776) (lf 33538661720085))) (node (node (lf 10134659219) (lf 869298094524989600) (lf 1941613) (lf 15301697636)) (node (lf 417827) (lf 3984911095072614285324) (lf 68726725247036) (lf 417827)) (node (lf 12684992653) (lf 136354476007636) (lf 3309933) (lf 12684992653)) (node (lf 136351858458792) (lf 53332690051105) (lf 123157382692916) (lf 136351858458792))))) (node (node (node (node (lf 155655) (lf 8254890043) (lf 123709890961617) (lf 136351522422836)) (node (lf 5704425491) (lf 811075) (lf 13429720636300764741676) (lf 15435915366)) (node (lf 55528357437477) (lf 14832738445) (lf 69827176546366) (lf 55528357437477)) (node (lf 3288719399) (lf 8255168603) (lf 3309935) (lf 3288719399))) (node (node (lf 9463472261) (lf 8389140541) (lf 468429893160960036) (lf 14228676692)) (node (lf 5838659603) (lf 1630279) (lf 16040911023) (lf 5838659603)) (node (lf 2751782919) (lf 6510223439) (lf 3350935) (lf 2751782919)) (node (lf 26941189333009) (lf 8389402717) (lf 15771762704) (lf 26941189333009))) (node (node (lf 73735) (lf 8523341883) (lf 130857387475110) (lf 17046683715)) (node (lf 4093911067) (lf 5436383241) (lf 1007667) (lf 4093911067)) (node (lf 468400752277372936) (lf 5704933395) (lf 3211569) (lf 468400752277372936)) (node (lf 11879686289) (lf 69825498701915) (lf 15302156388) (lf 11879686289))) (node (node (lf 1187857) (lf 35738289143840) (lf 16712016101) (lf 136353804124246)) (node (lf 6510092321) (lf 1925327) (lf 16712016057) (lf 6510092321)) (node (lf 1053944579064430754) (lf 122610110881991) (lf 3277139) (lf 1053944579064430754)) (node (lf 846777897163456660) (lf 15101321423) (lf 126455112319016) (lf 846777897163456660)))) (node (node (node (lf 1597573) (lf 1548349) (lf 1013431976714764448) (lf 13087801408)) (node (lf 696341) (lf 5704884293) (lf 15906676941) (lf 139653412798566)) (node (lf 55528894341157) (lf 6376005711) (lf 17114710206) (lf 55528894341157)) (node (lf 3154436111) (lf 122060556427418) (lf 3219847) (lf 3154436111))) (node (node (lf 1543577607) (lf 8389107757) (lf 56631493189671) (lf 15033983072)) (node (lf 2214780949) (lf 5839052807) (lf 9372022478413690945710) (lf 2214780949)) (node (lf 6912532487) (lf 6510223377) (lf 3309861) (lf 6912532487)) (node (lf 35737416572945) (lf 8389369933) (lf 11275624488) (lf 35737416572945))) (node (node (lf 73733) (lf 140200686117051) (lf 57731273498665) (lf 125358553464916)) (node (lf 6241296397) (lf 57179973910536) (lf 67076786634802) (lf 6241296397)) (node (lf 128105521225897) (lf 1744981) (lf 3350935) (lf 128105521225897)) (node (lf 12953460881) (lf 69825364451415) (lf 16644333688) (lf 12953460881))) (node (node (lf 7674566190327676371080) (lf 106115691389105) (lf 1925227) (lf 126458870415456)) (node (lf 53330676293649) (lf 1679437) (lf 8389615675) (lf 53330676293649)) (node (lf 7315267629) (lf 118761685827734) (lf 3293535) (lf 7315267629)) (node (lf 3355754518) (lf 17114587355) (lf 138549740404776) (lf 3355754518)))) (node (node (node (lf 1597587) (lf 4094124085) (lf 6913040483) (lf 125357211287616)) (node (lf 5704687637) (lf 5704818693) (lf 9298226494919463764140) (lf 16913358972)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3162371) (lf 88255274378863047984037892)) (node (lf 4058562945784431820814) (lf 6510321755) (lf 105562780467216) (lf 4058562945784431820814))) (node (node (lf 4764917767) (lf 139101174472885) (lf 468430992672604198) (lf 15436636262)) (node (lf 17593662603272) (lf 127008023109831) (lf 130857723298000) (lf 17593662603272)) (node (lf 1035923583015338118) (lf 14027448465) (lf 3227943) (lf 1035923583015338118)) (node (lf 11879702697) (lf 139103322218709) (lf 548899) (lf 11879702697))) (node (node (lf 335881) (lf 17114325179) (lf 8121032805) (lf 136353669906516)) (node (lf 999887088542466190) (lf 745539) (lf 2039989) (lf 999887088542466190)) (node (lf 8560118009301034123400) (lf 50583239688212) (lf 3162443) (lf 8560118009301034123400)) (node (lf 483379) (lf 12913288357382577635406) (lf 98967321215016) (lf 483379))) (node (node (lf 7674638256168252833928) (lf 869299194305118368) (lf 1007723) (lf 138553498501216)) (node (lf 123708011454609) (lf 6241755205) (lf 68727664902236) (lf 123708011454609)) (node (lf 11879686285) (lf 136904298930391) (lf 3178861) (lf 11879686285)) (node (lf 136902151184553) (lf 17114587343) (lf 13087703092) (lf 136902151184553)))) (node (node (node (lf 4630585349) (lf 4362575925) (lf 57731139018789) (lf 136352327729216)) (node (lf 5838659603) (lf 97926681115943859833552900) (lf 13503516619794991923246) (lf 139654620758136)) (node (lf 125906229502117) (lf 14966972615) (lf 3252619) (lf 125906229502117)) (node (lf 16040583343) (lf 68725987057749) (lf 117657408552976) (lf 16040583343))) (node (node (lf 13355901063) (lf 69823350956091) (lf 130857454854342) (lf 16643981379)) (node (lf 2147647496) (lf 5436399685) (lf 130857454665904) (lf 2147647496)) (node (lf 26940786663433) (lf 15101206673) (lf 3244331) (lf 26940786663433)) (node (lf 106114751766697) (lf 1135028616763703500) (lf 14362001443) (lf 106114751766697))) (node (node (lf 1216014783430647814) (lf 35738356260897) (lf 15638257893) (lf 125358687682646)) (node (lf 270353) (lf 1794253) (lf 1876181) (lf 270353)) (node (lf 483375) (lf 51682885648454) (lf 3293515) (lf 483375)) (node (lf 32988906012708) (lf 123710025162959) (lf 116559507521576) (lf 32988906012708))) (node (node (lf 10403094675) (lf 1597507) (lf 68726792429645) (lf 15772450916)) (node (lf 811043) (lf 14027432133) (lf 139104060407996) (lf 811043)) (node (lf 15906349229) (lf 1794139) (lf 3342701) (lf 15906349229)) (node (lf 136352328261800) (lf 53332622934096) (lf 125356405981236) (lf 136352328261800))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228341787) (lf 123709890896033) (lf 138550545711156)) (node (lf 46732801122323) (lf 1614019) (lf 13429788191944845393964) (lf 15772467302)) (node (lf 29139809902597) (lf 15906480269) (lf 69827176415294) (lf 29139809902597)) (node (lf 4228259887) (lf 6376087579) (lf 3342703) (lf 4228259887))) (node (node (lf 13221568645) (lf 4094074925) (lf 486445941139210276) (lf 14362001475)) (node (lf 5838659591) (lf 5839118407) (lf 17114718415) (lf 5838659591)) (node (lf 6912548903) (lf 5436465169) (lf 3211535) (lf 6912548903)) (node (lf 35737416605737) (lf 68725718556749) (lf 136349106503696) (lf 35737416605737))) (node (node (lf 2751537159) (lf 8523341871) (lf 1908841) (lf 17047249022)) (node (lf 4093911061) (lf 57179973926980) (lf 811091) (lf 4093911061)) (node (lf 468400752277356552) (lf 6107619411) (lf 3326257) (lf 468400752277356552)) (node (lf 106114751733905) (lf 53332690001999) (lf 15436374118) (lf 106114751733905))) (node (node (lf 44533509529617) (lf 35738289045536) (lf 15638241449) (lf 138552827412566)) (node (lf 4362346513) (lf 1794243) (lf 136904768684216) (lf 4362346513)) (node (lf 1417261) (lf 122060287959238) (lf 3211615) (lf 1417261)) (node (lf 4228177943) (lf 17114603743) (lf 11275165736) (lf 4228177943)))) (node (node (node (lf 1335431) (lf 35738222026805) (lf 1013431976714698912) (lf 116561118134336)) (node (lf 3556941829) (lf 6778626117) (lf 15906676909) (lf 16643981419)) (node (lf 55528357404677) (lf 7449747535) (lf 17114579134) (lf 55528357404677)) (node (lf 7449468967) (lf 1810525) (lf 10939924496) (lf 7449468967))) (node (node (lf 2617319431) (lf 106115557187765) (lf 61029808136231) (lf 15301640259)) (node (lf 1543675913) (lf 6912794631) (lf 15906709713) (lf 1543675913)) (node (lf 88859811084653856798556166) (lf 12396644407632502292496) (lf 3326245) (lf 88859811084653856798556166)) (node (lf 11215841098488869093392) (lf 123709890978005) (lf 12080021539) (lf 11215841098488869093392))) (node (node (lf 2751602697) (lf 12953575599) (lf 8121032807) (lf 126458065109076)) (node (lf 10805797015) (lf 630851) (lf 2072825) (lf 10805797015)) (node (lf 128105521160329) (lf 50583239802948) (lf 3342661) (lf 128105521160329)) (node (lf 434227) (lf 69825364418639) (lf 16912449571) (lf 434227))) (node (node (lf 7674638247921714299016) (lf 106115691323553) (lf 893035) (lf 15033262176)) (node (lf 12953329809) (lf 5436448837) (lf 8523833435) (lf 12953329809)) (node (lf 4094009381) (lf 122060220711062) (lf 3318163) (lf 4094009381)) (node (lf 4161060886) (lf 140202699579599) (lf 139649252048936) (lf 4161060886)))) (node (node (node (lf 873787397950718084) (lf 68723570860085) (lf 106993846205060452603936802) (lf 126456722931776)) (node (lf 46732801122309) (lf 6778560517) (lf 1957999) (lf 17046683755)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 3187075) (lf 88255274414894044026257412)) (node (lf 11879702695) (lf 68725718605909) (lf 9664225296) (lf 11879702695))) (node (node (lf 4765048839) (lf 139101174472877) (lf 495453140528185382) (lf 876611)) (node (lf 2147663892) (lf 127008023044231) (lf 130857723297968) (lf 2147663892)) (node (lf 1384489) (lf 15101206733) (lf 3309863) (lf 1384489)) (node (lf 106114751783057) (lf 139103322218701) (lf 1335363) (lf 106114751783057))) (node (node (lf 79174032212100) (lf 17114325167) (lf 66527500738601) (lf 138552693194836)) (node (lf 999903581619568782) (lf 12175328519692063703106) (lf 2072805) (lf 999903581619568782)) (node (lf 8560118009301034107016) (lf 990910679573102740) (lf 3195211) (lf 8560118009301034107016)) (node (lf 417811) (lf 123710025195735) (lf 105564391079976) (lf 417811))) (node (node (lf 1543675923) (lf 869299194305052832) (lf 1941739) (lf 139653010145376)) (node (lf 303139) (lf 7315497029) (lf 68727664902204) (lf 303139)) (node (lf 15906250925) (lf 136904298930389) (lf 3195245) (lf 15906250925)) (node (lf 105565532881064) (lf 1843297) (lf 116560312827956) (lf 105565532881064)))) (node (node (node (lf 2483200005) (lf 68723839311925) (lf 59930162274341) (lf 138551351017536)) (node (lf 188423) (lf 117111747289221) (lf 13503584176538449985582) (lf 139654889193596)) (node (lf 1368103) (lf 16040714439) (lf 3260675) (lf 1368103)) (node (lf 8781505959783715618958) (lf 6510321749) (lf 123154966773776) (lf 8781505959783715618958))) (node (node (lf 13356032135) (lf 4362592303) (lf 130857454854310) (lf 16644595832)) (node (lf 6107389979) (lf 4765294601) (lf 129757943038128) (lf 6107389979)) (node (lf 26940786647049) (lf 1008921229322190992) (lf 3309867) (lf 26940786647049)) (node (lf 11879686313) (lf 1135030266232471756) (lf 14362632278) (lf 11879686313))) (node (node (lf 11745239183) (lf 35738356162593) (lf 16712016103) (lf 126458199326806)) (node (lf 532513) (lf 1925325) (lf 1876149) (lf 532513)) (node (lf 10994736881380318609442) (lf 51682885648406) (lf 3342667) (lf 10994736881380318609442)) (node (lf 32988906012692) (lf 140202833862871) (lf 117659019165736) (lf 32988906012692))) (node (node (lf 1220629) (lf 565315) (lf 68726792429613) (lf 136354743648356)) (node (lf 1368227) (lf 14832771277) (lf 2089087) (lf 1368227)) (node (lf 15906218125) (lf 6376104027) (lf 3211631) (lf 15906218125)) (node (lf 1531963) (lf 53332622934048) (lf 126455917625396) (lf 1531963))))) (node (node (node (node (lf 1106053) (lf 4501284810151336230938) (lf 1013431976714764496) (lf 139650057355316)) (node (lf 172037) (lf 1630403) (lf 110016824868412175078228012) (lf 136354877866086)) (node (lf 55528894308389) (lf 1695823) (lf 69826371108926) (lf 55528894308389)) (node (lf 7449485359) (lf 4501428942933745877018) (lf 3252619) (lf 7449485359))) (node (node (lf 10000375941) (lf 68723570810925) (lf 1062977070777794724) (lf 14362894422)) (node (lf 14429642899) (lf 6912860231) (lf 17114718383) (lf 14429642899)) (node (lf 56627600613383) (lf 6510223437) (lf 3178789) (lf 56627600613383)) (node (lf 26941055115281) (lf 6241820749) (lf 138548129792016) (lf 26941055115281))) (node (node (lf 1140924421) (lf 11732696719620923932718) (lf 66527500755045) (lf 117661971955796)) (node (lf 6241394709) (lf 57179302821896) (lf 811059) (lf 6241394709)) (node (lf 101716705222823) (lf 5839151123) (lf 3211583) (lf 101716705222823)) (node (lf 12953460905) (lf 69825498701911) (lf 1335403) (lf 12953460905))) (node (node (lf 2951623176328392572936) (lf 35738154827808) (lf 16712016041) (lf 139652339056726)) (node (lf 6509830161) (lf 1925339) (lf 8523849851) (lf 6509830161)) (node (lf 3288703013) (lf 999917878962077846) (lf 3244383) (lf 3288703013)) (node (lf 4161159206) (lf 140202699612375) (lf 15771959336) (lf 4161159206)))) (node (node (node (lf 1597575) (lf 4362575931) (lf 1013431976446263456) (lf 117660629778496)) (node (lf 5704425477) (lf 5167947781) (lf 16980484301) (lf 16644923512)) (node (lf 55528894275589) (lf 6375989319) (lf 140203706269886) (lf 55528894275589)) (node (lf 4228243471) (lf 53332555817045) (lf 92368640737296) (lf 4228243471))) (node (node (lf 4764803079) (lf 139101174472891) (lf 495453140528414790) (lf 15302418532)) (node (lf 2214780937) (lf 56630687883271) (lf 15906513073) (lf 2214780937)) (node (lf 127005338443943) (lf 15101206735) (lf 3162407) (lf 127005338443943)) (node (lf 11215908654132681342992) (lf 139103322218715) (lf 12080930868) (lf 11215908654132681342992))) (node (node (lf 139273) (lf 140200686117039) (lf 66527500754985) (lf 14227955796)) (node (lf 12819112087) (lf 745549) (lf 2040037) (lf 12819112087)) (node (lf 8560118009301034123428) (lf 50583239802900) (lf 3211591) (lf 8560118009301034123428)) (node (lf 3959857203) (lf 12913153249393756520526) (lf 16912769148) (lf 3959857203))) (node (node (lf 7674638256168252850316) (lf 7121298999747529801888) (lf 909419) (lf 15772418144)) (node (lf 15100813457) (lf 6241787981) (lf 8523833403) (lf 15100813457)) (node (lf 7315234853) (lf 123709622509781) (lf 3342687) (lf 7315234853)) (node (lf 106115288703145) (lf 14967038159) (lf 105565196386356) (lf 106115288703145)))) (node (node (node (lf 1409359877) (lf 8389107771) (lf 1876069) (lf 12885778496)) (node (lf 1237015) (lf 55531042086981) (lf 69826438291535) (lf 17047576702)) (node (lf 99517413531813) (lf 14966989007) (lf 3195139) (lf 99517413531813)) (node (lf 11879702671) (lf 8389369947) (lf 13087408144) (lf 11879702671))) (node (node (lf 11208302727) (lf 1564735) (lf 128108608413863) (lf 1925187)) (node (lf 1476558856) (lf 963883583311200390) (lf 1071986469257216176) (lf 1476558856)) (node (lf 26940786663461) (lf 123709085556881) (lf 3162411) (lf 26940786663461)) (node (lf 12953460911) (lf 139103053717709) (lf 14227767331) (lf 12953460911))) (node (node (lf 1155085) (lf 1581121) (lf 7047258153) (lf 139652204838996)) (node (lf 999903581619536014) (lf 1695949) (lf 2072789) (lf 999903581619536014)) (node (lf 483373) (lf 1761367) (lf 3244363) (lf 483373)) (node (lf 1482805) (lf 140202833862875) (lf 11274838056) (lf 1482805))) (node (node (lf 3025491222364862709779) (lf 869299194036617376) (lf 1958123) (lf 126459138850916)) (node (lf 319523) (lf 7315628109) (lf 68727664771132) (lf 319523)) (node (lf 15906218149) (lf 136354006221012) (lf 3244397) (lf 15906218149)) (node (lf 136352328261812) (lf 53332690051153) (lf 117659824472116) (lf 136352328261812)))) (node (node (node (lf 4630683653) (lf 4362575917) (lf 486445941139456068) (lf 139650862661696)) (node (lf 5838659591) (lf 954875284410613892) (lf 17114718439) (lf 5838659591)) (node (lf 3154452519) (lf 13893165199) (lf 3293443) (lf 3154452519)) (node (lf 1450033) (lf 68725987057741) (lf 125353990062096) (lf 1450033))) (node (node (lf 1122313) (lf 8523358271) (lf 1071984270166769830) (lf 16912449603)) (node (lf 14698373275) (lf 5436399625) (lf 1007715) (lf 14698373275)) (node (lf 468400752277372964) (lf 5839167571) (lf 3326251) (lf 468400752277372964)) (node (lf 106114751766673) (lf 1826911) (lf 15033720928) (lf 106114751766673))) (node (node (lf 13892722831) (lf 35738221944865) (lf 15638257833) (lf 14362173526)) (node (lf 794657) (lf 1695939) (lf 1745077) (lf 794657)) (node (lf 1433773) (lf 47834259308566) (lf 3178833) (lf 1433773)) (node (lf 29140413874196) (lf 15101321431) (lf 123156577386536) (lf 29140413874196))) (node (node (lf 172051) (lf 581699) (lf 59930162339885) (lf 138553766936676)) (node (lf 1351717) (lf 15906513101) (lf 69826438225983) (lf 1351717)) (node (lf 8707709976289488437388) (lf 8255152219) (lf 3244399) (lf 8707709976289488437388)) (node (lf 4228358203) (lf 53332622835744) (lf 12080472116) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2d234fc2a906b5 0x139c28246a18122 0x1a9619f835c8d47 0x13cc353c4c10699) (w 0x92c12781628d53 0x93e26085048497 0x734355c09103b9 0x1abe1f683648d5b)) (q (w 0x1ac621984c703d5 0x79a359c2a906c1 0x44c0ae8245023e 0x145428d85270a76) (w 0x1ad600285130a32 0x2e235bc0a10169 0x130c0f446b9809e 0xf8c1ec82e88d77))) (q (q (w 0x1afe264835c8d7b 0xd3a360c1cd03d1 0x2240ee46c3867e 0x17ea363c21b0d8b) (w 0x1a62364c6050912 0x1872365c4d309b2 0x58a366c67301e2 0x10ba124c249049a)) (q (w 0x3c430d46cf8826 0xcfc1ad46d18ce2 0x1b562c585548da7 0x143236bc25502c5) (w 0x131421146d984a2 0x1b761ef83688db7 0x141236fc4c10a01 0x6ec0b146e1847e)))) (q (q (q (w 0x63c0c581e68dc7 0x63e0e681de8317 0x134c372c4cd0c09 0x1ba624484fa8dcf) (w 0x1334375c4d70ca5 0x1bbe0e384b48ddb 0x1bc626c84d70be9 0xb5429e856d0ab5)) (q (w 0x148c29f46f382ba 0x18f400a453f82ba 0x123c27d463d8b96 0x1bde23c84fa8deb) (w 0x101a37cc4ed0a09 0x13241a846fb876a 0x14f629e815c8dfb 0x13da37fc21b03b9))) (q (q (w 0x1c0e1d187018452 0x13da382c1cd03b9 0x8fc132470789ce 0x1c2e11f81e68e13) (w 0x79a386c4c309ed 0x1b542be470f846e 0x1c4e24d871185aa 0xffa38ac21b04cd)) (q (w 0x161c28c40eb81d6 0x1c66002853b0e2f 0xb5400287170aad 0x1c6e0e681da8e2f) (w 0xd3238ec4bf0841 0x7340f3471f8522 0x1c8e08384228e43 0x107a290c5230a41))))) (q (q (q (q (w 0x1c961a68523898a 0xd42393c23f0e41 0x24c1a74729898a 0x11e425a472b873a) (w 0x1cbe26181e68e5b 0x1bba398c21d09ed 0xfc428446ef88f2 0x17bc07483fc8e67)) (q (w 0xa8c36985f68e6b 0x1b4e26983f1077e 0x79a39bc2910c25 0x8dc1cd834f0992) (w 0x142c08e86d30122 0x1b4e21c85090872 0x124c25d81750965 0xc6c15b41758966))) (q (q (w 0xd5c01e82870a12 0x6540a381308e73 0x1ce621c8738828f 0x134428483f10c8d) (w 0x1b4e21c86d30e72 0xf1c39cc0a106c1 0x1cf604480ba8e77 0x195c381c4e70e05)) (q (w 0x1b4c26984d10bea 0x1d0622b81408e7f 0x17bc0cf80e90e11 0x139c27986ef0e5a) (w 0x10e421b84d30c0e 0x139c27946ef8736 0x1d0e10e86ac8e5b 0x146400247458c3e)))) (q (q (q (w 0xe6c38045198a36 0x1a40aa451b89ce 0xcf40bd817704f2 0x12d418a82ff0926) (w 0x1a5c27883f50976 0x146c21c81f3038e 0x1d1426784370dde 0xd3a034c6ef0a36)) (q (w 0xa441a941778992 0x146e07e813082f7 0x12ca0bbc17703bd 0xbfc24946ef8642) (w 0x1c060ca84b50976 0x1c023a3c457058d 0x19ec380c13102be 0x179c380474981fa))) (q (q (w 0x1d1a380c4f101fa 0xa44380874780a6 0xa8c26784f10e92 0x1a421c8437007a) (w 0xb1a034c6d30e7e 0xa442fd46d38522 0x161239fc7470e03 0xbd427947498a7e)) (q (w 0x1d3602981428e97 0x63a3a7c09106a5 0x1c640ae47518122 0x1d4e26181dc8e33) (w 0x1cc6398821d0122 0x79a29dc53b02b9 0x130c2794755898e 0x1d6625f841e8eaf)))))) (q (q (q (q (q (w 0xb523adc053058d 0x8b40b145578aae 0x1d7e26084f68ebb 0xa443a74761869a) (w 0x133433f86050e9f 0xfc05d476389a6 0x133c1ce87628ecb 0x1d9e37e81de8ec7)) (q (w 0x163a3b4c09103bd 0xd4a3b5c053009e 0x130c282476d8116 0x1dc602580ba8edf) (w 0x123b9c3990699 0x1d8a289c5150a26 0xe741a7451580d2 0x1dd6050835e8ec7))) (q (q (w 0xff23bbc39d0d85 0x37c1fe4779873a 0x1df619f87748ef7 0x166a3bfc08b069d) (w 0x27405c4781809a 0x51e07e81468f07 0xada3c2c33f06bd 0x8ec3a442b7850e)) (q (w 0x140428281910936 0x1e1e0e681ea8e93 0x146a3a0c1070e81 0x13240f54789807a) (w 0x284151878b86be 0x1e3e02980b88f1b 0x2ea034c0690ca9 0x14540344791811a)))) (q (q (q (w 0x2843c54069899a 0x1e4e19583fe8a2b 0x1e5602980df0e79 0x2ea075c32b01d5) (w 0x14c3a0479780a6 0x1e6e12985108f33 0x1aaa034c4d100d1 0x1ec06946ab8452)) (q (w 0x1e761cd84f680f7 0x1b5616a86d50ac9 0x8c43ae479f87a6 0x1e861f285088ebb) (w 0x1ce432c47a38872 0xa8c28483bf0f46 0x10e4399843900d2 0x1cce3be86568873))) (q (q (w 0x1d1c2f681f30e89 0x1a7434086570522 0x139426684cf09a2 0x1ccc33347398546) (w 0xa8c39c837306ea 0x1ccc26986068e67 0x10dc03484390cea 0x10e62608350886f)) (q (w 0x99a399c3150811 0x13da39cc22301ba 0xea436147458752 0x12ec17f84b48d87) (w 0xd7c262842e85ff 0x9cc0da875c8f47 0x22c36147a584ee 0x1e9e0db82768d87))))) (q (q (q (q (w 0xd3a3d4c05d00e1 0xf541b247ab8752 0x1ebe1f2850c8f5b 0xd423d8c1c104f1) (w 0x139c3a247b38e6e 0x125c24c86f28e8b 0x1ede26284328f6b 0x1ec23dcc45d09c9)) (q (w 0x180435e47b18462 0x70412446bd8be6 0xd423ddc27304f2 0x103a3dec33f0e02) (w 0xf6c20747bf87be 0xc8420847c1865e 0x9240ca82768f87 0x9220cac2310eba))) (q (q (w 0x1f161398279037e 0x9240da805d0339 0x1f14118875d032a 0x1f1e3db835e832b) (w 0x4c23e4c36f06d1 0x1e9a098c1990072 0x127c28447a78496 0x148629080048f97)) (q (w 0x12ea220c45b0881 0x104c21847cd865e 0x1f461ee83688f9f 0xaa43e9c4130865) (w 0x3c412482768fab 0x1e1615487848faf 0x1f6611a822f02c5 0x14323edc4e70a05)))) (q (q (q (w 0x1b5c28647dd846e 0x143236bc49f0f36 0x19fa3efc16304a6 0x3f409847e18522) (w 0x12ae23b84aa8263 0xa7a15cc2870571 0xa14150429f850a 0x4ce07e8132850b)) (q (w 0x1202150c4750925 0x11b4243448188da 0x12162368484890f 0x4b2241c46d0905) (w 0xa041a4412d81ee 0xa6e13e829a8693 0x442158c27f0561 0x11bc24e411181ea))) (q (q (w 0x126e237849a8927 0x44a20ac4710829 0x3d408a411381ea 0x127622487d4822b) (w 0x1ed23e2c0ed0f89 0x3b40ca47b588de 0x1ad607a86b4832b 0x1228fc51f0009)) (q (w 0x147400245178a2e 0x147629b815c800b 0xb520aec53902b9 0x155416a45378aa6) (w 0x154e2ac82d48a73 0xb522aac55b05a9 0x158c1a442d58aba 0x10562b884148693))))))) (q (q (q (q (q (q (w 0x1472297c5890a5d 0x162429b451d8b12 0x15662c585748a6f 0x57228bc58b0a2d) (w 0x162c29c415d8b16 0x14a62c385288a73 0x12299c5870a65 0x16042a940058b02)) (q (w 0x156e2b685608aa7 0x147a2aec56d0ad5 0x15b42aa451f8ada 0x14b62a5852c8aab) (w 0x522a2c54b0a89 0x18e400a42df85be 0x9ee13d80148a97 0x52143c2870029))) (q (q (w 0xb9400a42d985b2 0x15862ec801485cb 0x522b1c62f0029 0x182c00a456b8c46) (w 0x15c632080148adb 0x522bac6450029 0x18cc00a45818c4e 0x162631580148b0f)) (q (w 0x522c5c5f30029 0x4c17440158b2e 0x2e00582e88027 0x152a007c00f05d1) (w 0x16d413d42e98b8e 0x105607d841484f7 0x158a2a5c5ab0ac1 0x16e42b545618b86)))) (q (q (q (w 0x15ae2d8856c8ac7 0x15d22b6c5cf0ae1 0x16f42c045718ba2 0x16062e285868aeb) (w 0x162a2c3c5bf0b11 0x163400a45898b5e 0x7440e78718802b 0x3c009863c839f)) (q (w 0x3a2c5c68f0016 0x1bca2c6c3d707c2 0x108c236816b05ea 0xaa42fe45978842) (w 0xd1c15585188b57 0x1a022dfc35d06c2 0x114c34045c58522 0x173e229864a8b8f))) (q (q (w 0x17ea2ecc32f080d 0x114c33f45f388a6 0x188e1f886d88c17 0x189e1a183410e2d) (w 0x2ea315c39d0ed9 0x3fc211462f8116 0xd3403e84c503c6 0x104313463386a6)) (q (w 0x190637e81dc8c73 0x49e09081270e31 0x6fe0df81b502c5 0x10c2322c0990a31) (w 0xf0c37c47d5824a 0x1f8e04380ba8df3 0x1c5a3f2c1250f9d 0x3d409f47178132))))) (q (q (q (q (w 0x3b42cf47e781ee 0xd3c02486388fd3 0x18e61ce808b0176 0x121a3f5c0ab03d1) (w 0x1482243c5550af2 0x23c04187ed813a 0x2d23f7c0bb0172 0x14823f8c0990106)) (q (w 0x1fc43f780490082 0x1fce0ea81e88fdf 0xf0c1fe47f58132 0x14321c7c38f0fef) (w 0x13240f447f987e2 0x1fde1c987f68ff7 0x2643fec07f0169 0x200609284328fff))) (q (q (w 0xda2401c07f0a3d 0xa441654805812e 0x94413a480780a6 0x3ec21085c09013) (w 0x274322480b81ea 0x2e404387ec8c8b 0x10023f6c0bb0ffe 0x11cc27947ff8736)) (q (w 0x13dc274879e901b 0x204627584f6901f 0x61c2814813842e 0x9f41a64815830a) (w 0x125425c48178502 0x7ec0f148198a06 0x2e401881409037 0x15642a1481d8082)))) (q (q (q (w 0x5ac17881af090a 0x14dc2b984848ab3 0x11b40b582f1103f 0x208e14887249043) (w 0xb2240fc46d103d 0x5ac40f48258546 0x60c3978814904f 0xd4158472f830a)) (q (w 0x59c2cb81410826 0x153c39781af02ae 0xc3c1e185390a86 0x6bc28e854082af) (w 0x157e29b855e8b2f 0x79a414c24303cd 0x107c21284c7026e 0x20b60b584849057))) (q (q (w 0x4dc414c1d31051 0xa0c2b984230a3a 0x207c24285b304fa 0x4ec0f5482f88da) (w 0x7c05d413b8172 0x144c2a081ae9063 0x108413e829502ce 0xa543a34833883e)) (q (w 0xa0c16a81570a42 0x1d404e883308e2 0xc2c02980bb0172 0xc9c39785590786) (w 0x9fc13e874682af 0x20d623884209067 0x125424f87e50c29 0x55a41bc61f0a12)))))) (q (q (q (q (q (w 0x55e2e682570656 0x1fb241cc49b0a05 0x20ac17682d500a6 0x20840ab861d047e) (w 0x1734348830b0786 0x131c21941578c7e 0x74c10782069043 0xa5428f853d0472)) (q (w 0xa8c1c283830e8e 0x25c04e836d0f3e 0xc9c05d80b900ea 0x18740d081a500a6) (w 0x18fc0ab869d0db2 0xc2c26c86910b9a 0x37c20083fd077e 0x6bc2a282d482af))) (q (q (w 0x20540b4846d08f6 0x1c1c1e183c909e6 0x60c0f6438389ce 0x8042654385830a) (w 0x16cc31a82830b2e 0xe0c40a81690502 0x79a1c1c4e70e0e 0x11b44064545830a)) (q (w 0x67c12c88188b67 0x3d40a0463589ce 0xcac1c140f781ee 0x1c1c27984790c6a) (w 0xe0e200832109ce 0x11f431ac16909f1 0x11ec14b8724901b 0x3de02980f69057)))) (q (q (q (w 0x165a408c2111021 0x20ee40685b31026 0x14842a882b10e8d 0x42420e809d0fca) (w 0x14c05c81410132 0x16cc3cf84e909e6 0x3b4404483d8616 0x1654321875d107f)) (q (w 0x20f42da86370c12 0x1d6427945958802 0x16522dac47b05da 0x20ec0c081870306) (w 0x37c20085b5033e 0x88c27b459581ee 0x20cc37984e90eb3 0x10042da830b0b66))) (q (q (w 0x16540d080f71022 0xe0c19580df101a 0x3de0ab80df0802 0x1dea0abc3f10c3d) (w 0xcc21940f781ee 0x61c0c187ce8707 0x145c04e813a8b2b 0x6bc2cb854303a6)) (q (w 0x12404780ba901b 0x20f620984209077 0xd3c1a982970c4d 0xc4c2174841902e) (w 0x1244184843861e 0xe0e01883829063 0x4f426385590841 0x211605c813b070a))))) (q (q (q (q (w 0x202a423c3f10d39 0x12ea0acc1590ab2 0x104c20f4849893e 0x213619185569097) (w 0x1092427c2f7103d 0x1462428c2f305ee 0x145a429c55700fe 0x2e42a1809d0132)) (q (w 0x59c09e8109035e 0x1c5c09d485581ea 0x109426384711062 0x2144413880b0842) (w 0x32c0334717903a 0x26428b852500b6 0x215405c80bb013a 0x1c5c07a813d0212))) (q (q (w 0xfe41fb837d0792 0x15fc186849a80b7 0x12fc41885190a02 0x1084212881d0132) (w 0x56442a8845107a 0xffc195872f0ab2 0x19c397805a80cf 0x1bda02dc0df01ee)) (q (w 0x18fc304841f0466 0xe3402d827d0506 0xbdc413405b81ee 0x8ec2be883880cf) (w 0x12fc23886f30a72 0x32e4288421107a 0x11b4416853f0af5 0x11cc237850082b3)))) (q (q (q (w 0xe4c19186f287f3 0x206c10582630476 0x3d409e80bb00fa 0x68412b813501fe) (w 0x3a41ff82ef034a 0x8ec37c452587f2 0x1d222acc15900ce 0x1564210883d097e)) (q (w 0x564210455987f2 0x141c280823b097e 0x5661778559061a 0x156642980330591) (w 0x2ec2ac82f30595 0x32c09e81090172 0xfdc1be83c900ce 0x1a440d281a101d2))) (q (q (w 0x14940ac40678b9a 0x13642e6806707fe 0x6940d080e901ee 0x20bc20f406780b6) (w 0x9f414182cd05a6 0x6840d2806705a2 0xbdc20f405b80b6 0xe4c1d082d480cf)) (q (w 0x2e404c809d0a42 0x56624f850e8197 0xb3634e8689108e 0x1f92168c157106d) (w 0x944166850f092a 0xb4426c869d108e 0xb4626f8654859b 0x1732166c05b0599)))))))) (q (q (q (q (q (q (q (w 0x136431f42d389b2 0x1496209838287ef 0x8e429d87f90d29 0x78c1058263046e) (w 0x26404e807d0a32 0x4f408480b90176 0x15660d281a101fe 0x173611c820f04c5)) (q (w 0x20b421084710a7a 0x684290851f0af6 0x1f8a38bc851034a 0x26438b880b8092) (w 0x7ec2ac881d0f1e 0x95c02d80f7026a 0xb4c1fb82cd01d2 0xb3602982c880b7))) (q (q (w 0xf241ff830d0a01 0xfde236883485a7 0x156623e816909e9 0xb2a38bc23b04c5) (w 0x1c742ac481b8656 0xe8c02d471d88fa 0x1243f6405b81ee 0x209e020878281ef)) (q (w 0x16c1d184d90cfd 0xb1c418829a905b 0xdb41518053064e 0x20be00e81408537) (w 0x147a418c0970535 0x4ec05c81d50092 0x14fc29e854d1062 0x209c31685c10cf2)))) (q (q (q (w 0x6940d080e90b9a 0x14a408a881c8277 0x173629e853b0a3e 0x132c281834107a5) (w 0x80c09284150936 0x8e40e9826303ce 0x1fbc2e6856f0b0a 0xc2c09d883b0fe2)) (q (w 0x6941fe8401077e 0x19e40eb80e90342 0xa6a09dc62d0b82 0xa6e1df82038a9a) (w 0x18b42e080f70a41 0xb5207bc099104e 0x3dc10143d3864e 0x10043c783bf012e))) (q (q (w 0x3c2b040f787fa 0x3da101c00b0026 0x3de02d882d01be 0xca4275848309e5) (w 0x18d220ac1af0b9a 0x2024340454d82d6 0x68c397875d0fd2 0x19ec2e1819f0302)) (q (w 0x10562a684148347 0x203413a81650491 0xe3c16a83290fd2 0x19fc11986d90d02) (w 0x170c0eb81a3082a 0xefc30986790cf6 0x1fbc2bd84010616 0x18b43f885170a86))))) (q (q (q (q (w 0x67c1fe88270b82 0x4ec07b80df1076 0x51202dc05b105a 0x7aa07bc1090092) (w 0x136416841398272 0x68e08e81428277 0x8ce1ce83a30275 0x1c92168c8050171)) (q (w 0x1b62194c2ed05e2 0x189a1c7c69d108e 0x205c1a6846d0062 0xc8c39280b90286) (w 0x2ec04782cb0652 0x14c148814501ea 0x15be2bf849a882b 0x107a2e6c1ff03d1))) (q (q (w 0x140a31ac46d08e2 0x47c29e47e989de 0x50c3f385b31026 0x1d4081851f0276) (w 0x2ec0a281430062 0x3dc02988330172 0x1f9e119805b0fce 0x1f9c119805b0829)) (q (w 0x17c199806e8467 0x8ce06f8232882b 0x1f9e17682f10d51 0x10041fe830b0c72) (w 0x18b42e086790736 0x100414d83fc8c73 0x26400e85210746 0x14c05d8145104e)))) (q (q (q (w 0x19fc31c878f012e 0xa6e31685c109b2 0x15e62aa85790905 0xa6a31cc5850935) (w 0x116402d823301be 0x8ce27484f680b7 0xcc31380cb0699 0xa441918327058e)) (q (w 0x14c05c883b100e 0x137c32340cb88aa 0x197c31285bb0196 0x1c5a02dc05b0cb6) (w 0x69429e40cb8422 0x904132429b8342 0x2c00785748b77 0xb522bac6610026))) (q (q (w 0x37c02d47178fda 0x88c23d84f880b7 0x10041858223101e 0x13ca3f6c63b0d1a) (w 0xc9c20047ef88f6 0x203602982ca8fe3 0x19f430d83a30fd9 0x8f413247ed80b6)) (q (w 0x205e1d183fc901f 0x1fbc37947ed8fda 0xf0c13281a1034a 0x204411f84e70792) (w 0x1fb427383a30dc2 0x19f431d868d0b92 0xd323f6c05b0c36 0x1fb436547ef8682)))))) (q (q (q (q (q (w 0x1f9434347ed80b6 0x9442878495093e 0x20b6125850c903b 0x2072418c2510a1d) (w 0x207633e845707e2 0x20ce0e0824b0a15 0x16c331881d0d35 0xa5416347ed8fda)) (q (w 0x20d62098422903b 0xe8c20083270e2d 0x1a342e483c90786 0x1fb402d80530c76) (w 0x4940a04717902e 0x20de31786528fdb 0x16e02d87170d95 0x9d238bc2f109e5))) (q (q (w 0x10ca41cc1cb01da 0x104c22587e50622 0xa8c1b34845824a 0x37c02d4847812e) (w 0x214618583fc80b7 0x201a42ac23f0d45 0xe8c3ac480788ae 0xf241e1855490af)) (q (w 0x203e0d0880e90b3 0x216e1e483c30aad 0x1fc242ec1d303cd 0xfc432b43998732) (w 0x215e27388568fe3 0x190a02dc4d300b5 0xe6c1fe485f87e2 0x1e940cd875c90c3)))) (q (q (q (w 0x65607687c5032a 0x58a0cdc25104e1 0x18ba0dbc1c1036e 0x153c15847a580a6) (w 0x25c151836c8a9f 0x18cc105876090c7 0x21960e585a28c67 0x167e33d81950b3d)) (q (w 0x1402433c22304c5 0x12940ba486989ce 0x6e402e806e90d7 0x129c12a850a90db) (w 0x21c61d1840090df 0x206a439c0e70656 0x10c05c481b809e 0x1eae04587aa90eb))) (q (q (w 0x165611e859504c9 0xa3443bc47b083d 0x6f40d9816290f3 0xb123cdc4b70f36) (w 0x210c1ff487b854e 0x1e6e24f879a90fb 0xa5e23d82970d51 0x79a354c8510801)) (q (w 0x21fe11e88518252 0x1914440c12b03d5 0x220e29e853b0a3e 0x22161868309085d) (w 0x117c3cd487d90fa 0x221e2be84928f37 0xd920d4c1a904cd 0x5bc088488987ce))))) (q (q (q (q (w 0xa6404783529117 0x144424a8430911b 0x10f2447c4f7097e 0x10de27e843b086e) (w 0xee2448c21d09e9 0x1e4a16dc3bd05b6 0x8c02c43b981ce 0x1de2011c06f00e2)) (q (w 0xc0c02c43bd81c6 0x1ac0388173004e 0x5ce24f8832804f 0x9ca3c9c49109f5) (w 0x178a449c7b10496 0x1edc34f4895889a 0x10ec034843c8d3f 0x1db6148876c80d3))) (q (q (w 0x14823dbc16f103d 0xb542df809b013e 0xa4421148978aae 0x226e1d4876c9133) (w 0xe4444ec3c107f9 0x8842a68266913f 0xdf41c0834e9143 0xa0413f87749147)) (q (w 0xa040488350914b 0x22c1a848a784fa 0x7aa454c27d0502 0x37c31748ab824a) (w 0x22b606f80b48c5f 0x2d2457c0df0801 0x2d2458c0df0112 0x88c38348b381d2)))) (q (q (q (w 0x18c4223842e916b 0x190c2848495093e 0xa0413f84cb09ce 0x1b12318c62d0506) (w 0xcec20648b78416 0x22ee45385f09173 0x132a45ec06101ad 0xa0e1418281039a)) (q (w 0x143a399c3db0e65 0x1bfa45fc4a507c2 0x23060e686ff8126 0x9fc461c459058d) (w 0x22f213fc05304fa 0xf9428748bd87c6 0x12941f9850e918b 0x231e0e686c487e7))) (q (q (w 0x1882363c1cd0d8d 0x135c31048a99152 0x18be029862e9193 0x982465c8a70c41) (w 0x13c05d48cd847e 0x103a468c08b119f 0xdc41b448d38662 0x235e1b986dc91ab)) (q (w 0x1b1246cc23f04c5 0x23760e688db8452 0x103a46fc1ab04c9 0x2a43e848e181de) (w 0xd9401d836891c7 0x188426988ba8077 0xcd420848bb89a2 0x10de24f843691cb))))))) (q (q (q (q (q (q (w 0x2152473c0a103d1 0xe343bd48e9878e 0x139c42f862491d7 0x7343188283114a) (w 0x136c26b85f10c7e 0x22ec31d88a909be 0x18c606e82628507 0x22a611f885f8446)) (q (w 0x2ea45dc1c70979 0x23be04588ed809a 0x103a478c0e104cd 0xf541c548f387c6) (w 0xc5c18c850e91eb 0x1aae0e686aa91ef 0x7a247cc46709c9 0xf9447048fb847e))) (q (q (w 0x23f607f842691c3 0x109a47fc2b906c9 0xc842064901891a 0x24160c684929207) (w 0x10ba483c3dd0a11 0xcbc4354909889a 0x1afc0f5486b85ae 0x2c00985629217)) (q (w 0x1c62486c651001e 0x21fc0f5823900ea 0x6c4371490f83ce 0xbdc1be82d48363) (w 0x90c12286f28dc7 0x202607888089223 0x1ea489c39b0ec1 0xebc47a407980f2)))) (q (q (q (w 0x23d610480c080f7 0x28435fc6bf03d1 0x73e0e781dc922b 0x205a069c8f501a5) (w 0x3d444c481781c6 0xefc44740fb81f6 0x23d606e80b4911f 0x143236fc6df06b9)) (q (w 0x8dc3fc491787ba 0x246e24f850a9233 0x143a48ec2f50589 0x140248fc495077e) (w 0x18ca490c4e7078e 0x1702319c29108a6 0x134c2e4845309ba 0x3ec26f85b68b93))) (q (q (w 0x3ee2e484dd0b82 0x1d722dbc0db0175 0x170644987b10f4e 0x16b407a808903bd) (w 0xd3a07ac0f901f6 0x129c3ec40f98736 0x16b619083fe81f7 0x99a21bc45d086d)) (q (w 0xc6425545c981d2 0x1efa18cc4b5097a 0x111c3e944ab8676 0x1f3e22387ce8f4f) (w 0x20fa292c4470a49 0x11b437147d38396 0x20fe223883c8dc7 0x21aa14bc3a5052d))))) (q (q (q (q (w 0x11b4243486b85c6 0x167e2e1859e890f 0x1c723f2c44b0fc9 0xe94415471d82ce) (w 0xca617783289057 0x1f9a2dac2ef0b69 0x41c0c747e7874a 0x1c8e20987229127)) (q (w 0x3d410a82270b2d 0x3d404388029247 0x225622c88949007 0x7fc03a83830e31) (w 0x4fc0ef81db030a 0x4940e6872103d6 0x5a40ed41ff81ea 0x4940e681ff027e))) (q (q (w 0x7fc00b81de83ff 0x112c0a08283039a 0x7fe0838413024a 0x1c7a38cc10f03bd) (w 0x37c3c74925867e 0x28402980b6924f 0xd1c04d835e9253 0x102a496c2a91257)) (q (w 0x1d54218492f86ee 0x24c60c381850eab 0x10be20982a9085d 0x80a499c0a1016d) (w 0x26c1ae42038cf6 0x14e42b283d0926b 0x28c0ea81ea926f 0xe943a5834c9273)))) (q (q (q (w 0x24f60b381149277 0x242a49fc5270229 0x7c16549418142 0xa9444b804b016e) (w 0x225e07a80a106c2 0x108c20f816f0909 0x4c00a4485898a 0x250e2d1800f0016)) (q (w 0x1eba4a2c3dd06d9 0xe041a447af84a2 0x6a607281a88693 0xe601c803d06cd) (w 0xff21c0c6bb0a05 0x1d2235dc3ff05de 0x3d43da474981ea 0x49e07a81268f6b))) (q (q (w 0x12289c0f50a25 0x3d428b400581ea 0x189e07a86268a2f 0x1462290c0f50a41) (w 0x3d428f451981ea 0x14f607a853c8a3f 0x14ea29fc0f50a7d 0x3d428e453b81ea)) (q (w 0x57607a815c8a3b 0x21022dfc0f50b7d 0x3d4379484181ea 0xa6e07a829a8de7) (w 0x214a2cbc0f50b2d 0x3d4322485381ea 0x220e07a88828c8b 0x2442487c0f5121d)))))) (q (q (q (q (q (w 0x3d40e7491181ea 0x147c29a812c81eb 0x14d628f853c839f 0x161a4a3c51f0a55) (w 0x19bc009800b001e 0x252e29082d49293 0x98c13382390535 0x7ac2638430929b)) (q (w 0x4a41228720929f 0x254e08381de92a3 0x76a07dc0fb0a15 0x61c24d410b8216) (w 0x255e145894a92ab 0x19ea473c1cd11cd 0xd441488959899e 0x1a24adc33f0122))) (q (q (w 0x19824aec47708ba 0x2574337837312b6 0x256c268865092b7 0x9ac3dc84d30c02) (w 0x2576028886492b7 0x41c229819f028a 0x25860e385e692bf 0x257e4ad868f12be)) (q (w 0x14423b81a30879 0x116c0e385e708b2 0xb8c16e819f1286 0x19ec4ad868f05ce) (w 0x47422141a392be 0x68e0e581a292bf 0x21924b1c45912c1 0x116c21e48658656)))) (q (q (q (w 0x259e26f860092cb 0xf421d49698346 0x19824b5c477087a 0x194415182b50efa) (w 0x2841b585748efb 0x4740a4813103da 0xb7423b877d0886 0x25ac11b82e705c6)) (q (w 0x1df614883508263 0x78c26e807d0406 0x79c09f84c901fe 0x67c08e81490bce) (w 0x180417382e305ba 0xad41bb41e3888a 0x25ac09881e30886 0x4c6328823708ee))) (q (q (w 0xe6c33789030589 0x1a4c1488633071a 0xd8c26e84d90406 0xb9c17182dd056e) (w 0xb120f1c2a3088a 0xe341cd866f0f86 0xa4426c86930c66 0xb7417384dd0406)) (q (w 0x111434782a305c6 0xd8e0a4851a856b 0x58423b82b50886 0xdde0e3851a856b) (w 0x58423b82b5087a 0x25a4328826d04d6 0xad64ad81a30c02 0x11dc21e81e30885))))) (q (q (q (q (w 0x19440b082b506ee 0x9a413689690262 0x1a3c0d1860104d6 0x4940f3413192b6) (w 0x78e09281428347 0x1a4a0d1c1cd0345 0x113c4b0426989ae 0xad64ae814284db)) (q (w 0x4c4342819f024a 0x9b41bbc1c70bce 0x2582319c1310d0a 0x4c434283770896) (w 0x4c6319868f12b2 0x179c0cf805103c5 0xb9c17181cb1286 0x133c347826d05ba))) (q (q (w 0x9b604880b680a3 0x2502028c0510cf5 0x112c0f14377824a 0x18cc4ae85e68c67) (w 0x14602885e7033e 0x1c12319c4ff03d9 0x71c02847c3842a 0x51e0a384e480a3)) (q (w 0x240e028845d0d09 0xadc3378373028d 0x10f421d896b00d2 0x1a1417184771206) (w 0xa8c21f414780a2 0x13c0e285a29207 0x258c16682c90bce 0x1a120a3c1470d1e)))) (q (q (q (w 0x71623b80510876 0x11dc23a86ef028d 0x1d342f346ef8546 0x71637781c492b3) (w 0x13c377c0db0171 0x4740a4895892b7 0x144342819f0886 0x25660e2844508ee)) (q (w 0x4740a482b50bcd 0x1bba0a4c445033e 0x19441b786610142 0x80c02787470522) (w 0x71c22d89430bce 0xb9c17182dd0396 0x219433780510d0a 0x7144ac82a3028e))) (q (q (w 0xecc3968692856b 0x259c3284959871a 0x1d1c0a28291020e 0x250c2f38203009e) (w 0x67c0e581c708b6 0x71422280510d0a 0x80e16e82e305ce 0x14fc31c495d8546)) (q (w 0x1c1c36f81710c73 0x25641d9838d0d26 0x90c12286510822 0xefc48a86a501e2) (w 0x1046050869708d6 0x3cc05c804f1285 0xb9c17182dd01b2 0x1a94208840e8d4b))))))))) (q (q (q (q (q (q (q (q (w 0x142c15284b10142 0x4c623b813100a2 0xf7c221803906c5 0x257410181310aea) (w 0x11dc028868502c2 0xb7417182e7038a 0x21940a34039856a 0x1a1423b84430546)) (q (w 0xe44a4814900a2 0x71416e82e305ce 0x10ec08e878c8073 0x13643494051887a) (w 0x1c5411186010263 0xe430c819f04ce 0x526185894a828f 0x79a0b0c0e904c9))) (q (q (w 0x1fec3ba41c58ede 0xd640f642038142 0xb9e00e8110856b 0xd660b681710841) (w 0x1c2a1b1c477120d 0x1bca208c1251042 0xaa434f44438442 0xabc05287c68963)) (q (w 0x444294853a814b 0x13a41ca84f2855f 0x1a9611b88c48d3f 0x20840f3471588ee) (w 0x14c0a2476f824a 0x186406e81468f1b 0xaa410140398072 0x104415a81c4828f)))) (q (q (q (w 0x16120e2c125047e 0x139c27a42b58a7e 0x11d423b84b48823 0x87438d47c78072) (w 0x208622e87c68ff7 0x119c14887230bcd 0x208434287c7088a 0x134c26886010ca2)) (q (w 0x1c8c231867a8e47 0x24432044638f8e 0x42414a84228e47 0x2086128850a8f8f) (w 0x2443be486588ee 0xe343a786509287 0x1d3e45b84fb09ae 0x19bc4a4c0df10e1))) (q (q (w 0xaa433049598642 0xcf402783630592 0xc8417182dd0b46 0xfec1c8889686c7) (w 0x11ac098805b078e 0x14c165828d0c6e 0x248c13448978cf6 0x1d040ed8145023e)) (q (w 0x225c3008107039a 0x201c328805308d6 0x18644328697088a 0x19ec22f85e70642) (w 0xcf4031866f08b6 0x12d416e84b905c6 0x9a623a84770072 0xd9a098c9590261))))) (q (q (q (q (w 0x28433083df06de 0x19443778661812e 0xb34151867b100e 0x11142f380530642) (w 0x12e419d85a3096a 0x9a401c847508ee 0x11dc25a845b08be 0x1d3a134c03908ea)) (q (w 0x12c322474f88ea 0x10b442d82c9112f 0x1c843ed824f03d2 0x248e0e6863708d6) (w 0x42c04680811105 0x90c13a820b03ba 0x132c0768923046e 0x1a4c273887912a2))) (q (q (w 0x4c430081cd0e9e 0x11ac232867b0826 0x111419e83210c6e 0x1a1433788650d2e) (w 0x11dc25c82e3096a 0x42e16e803908ea 0x150c12187f50a2d 0x24c40d780210b2e)) (q (w 0x50416582ad02ce 0x49402982cd0286 0xcf4031810b0bce 0x18dc23582e305ba) (w 0x111434284b90642 0x11d423b8039096a 0x18e30c88650d2e 0xa44085c6610ca1)))) (q (q (q (w 0xb2c232867b0dde 0x13c19082c90546 0x111425c833b0b46 0x11d423b8039096a) (w 0x4c426e84688263 0x11d423b84b508c6 0xd2428041318072 0x20421684cb000a)) (q (w 0x1a4c05b81eb09ce 0xa5432884d70cc2 0xa8c31b84130522 0x160e682a9055a) (w 0x4140d7c6450a75 0x7ac49881a70486 0x4940f181a30282 0x1433d84650bce))) (q (q (w 0xb2c0988601039a 0x1a5c31b846b0592 0xc8425a844510ca 0xcec2d1804f0d0a) (w 0xe423a84770972 0x4c610581dc800b 0x1864134800500c5 0x18e04c80b4800b)) (q (w 0x69e211888b083d 0x1902134c8290b2d 0x102216ec0910522 0x42a171c3df06de) (w 0xb2c16482910546 0x1c7429a410b8172 0x1f6c13287f50932 0x32c31b846b047e)))))) (q (q (q (q (q (w 0x42e085804b0086 0x1fba19ec52b0221 0x14d21a4c291072a 0xd4120801d00ea) (w 0x32c05c80bb0442 0x99c3a68265028a 0xb342d181ab01ca 0x18dc23583210676)) (q (w 0x14c231868f08b2 0x132e28e857288d3 0x165e08181a50289 0x2da2afc55f0659) (w 0xa6421146018106 0xcec2d146198212 0x198607480e50cde 0x1a5c0d5871504c9))) (q (q (w 0x198419d84690b46 0xe423a84770972 0xe7c187855688d3 0x19bc20083ff0722) (w 0x1d400f851908d2 0xb2c05c80bb0066 0x18dc23582cd00a6 0x198419084b5088a)) (q (w 0xe423a84770972 0xd8c085869688d3 0x111433083210676 0x119433d845f0d0a) (w 0x12d425c84690bce 0x42e23a84770072 0x198408588710cdd 0x11d423b84b90642)))) (q (q (q (w 0x1002085c0050072 0xd8e19382cb05e6 0x135c33d88070ca1 0x179c25c832109aa) (w 0x1a4c01c847508ee 0x18c28c44698216 0x7421145e790a6 0x149403a8519052a)) (q (w 0x1a3c31b80b90176 0x1912231c41308c6 0x10c28c87fd0c6e 0x11ac42d84630096) (w 0x19c200468f8c6e 0x1b82377c327051a 0x2d21bfc3fd06fe 0x10c2f347158c8a))) (q (q (w 0xdfc2ab84630096 0x104c43e86ef0d1e 0xdfe074863708d6 0x12c02185170a85) (w 0x135c3284463835a 0x168c02782cb0522 0x1422235c3210676 0xdfc1ff8697077e)) (q (w 0x1a1433d846b0cde 0x117c23283210cc2 0x11a425a84b9088a 0x11dc002810b0d26) (w 0x1fa2002c03908ea 0xe9427940398476 0x126024851e8217 0xdfe29d81230a31))))) (q (q (q (q (w 0x26e04d809f0a41 0x7a2234c3a30ef5 0xb43c5446b8c8a 0x14c223ac0a1005e) (w 0x14f223bc12d02ba 0x7b2298c2410476 0xcec25c4543823a 0x179e25f84308b47)) (q (w 0x18de13081370e41 0x76a052c12b0149 0x7341308721026e 0x1c7c14886da826f) (w 0x1bfc264872a8ca3 0x13140ec84228cc3 0x5120ecc71f02f6 0xc4443444238042))) (q (q (w 0x19ee1f288b88cdf 0x13d2342c3950465 0xcfc3be468f88fa 0x10602080b68d27) (w 0x91a34bc2370fb5 0x13ac27a45478a8e 0x1bbe11f85028db7 0x1c760a0893d0285)) (q (w 0xd441af82bd016d 0x7b2395c0a1067e 0x22c395474f885a 0x1e2e10d81e08e57) (w 0x1a3a3f4c0e90801 0x13542fd468f8442 0x1b6a414c6050ffb 0x6c21146db8422)))) (q (q (q (w 0x20be00b882e8847 0x214e00b801d0289 0x1a42432c55f0595 0xb52438c46d0e5a) (w 0x40435a488b89da 0x10ea35ac107039a 0x155a491c45b093e 0x63a49ec3a5072a)) (q (w 0x15da04ac095020a 0x28c03b45778a32 0x254624f896480ef 0x25661558045058d) (w 0x1fca4aec1250869 0x25442fe40a38146 0x1a223f9c5fb0c0e 0x258608e812512a2))) (q (q (w 0x1254263870f0a1d 0x1c3e092895d0866 0x58a125c0050495 0x141244163800a) (w 0x1d76002875c8493 0x1eea0bac00502e9 0x1436b47bb800a 0x1f1600287c48daf)) (q (w 0x1f623ebc0050fad 0x143ef47d9800a 0x2e002800a8fbf 0x3a0dfc005037d) (w 0x14009400f800a 0x1636002858c8027 0x20b2419c0051065 0x143cd482d800a))))))) (q (q (q (q (q (q (w 0x65600281948f37 0x17020dbc005036d 0x140b945c1800a 0x6c600281b082e7) (w 0x1a42002c00501f5 0x5c424140fb8b66 0x25964a8866a92c7 0x14f24b3c00b0b11)) (q (w 0xea427c4969847a 0x25b607788b892d7 0x1f5a3bfc33f0efd 0x259a4b7c1c70f62) (w 0x24024b8c013001e 0x152a480c4650232 0x1f7a2a5c00b0026 0x9540b1486f90de))) (q (q (w 0x34e06980d684ab 0x76a06bc21d09f1 0x86429e49738986 0x2443024975841a) (w 0x25e604885f892ef 0x25ce20e897309ed 0x241636789050f4d 0x143a4bdc489084d)) (q (w 0x71c13a497d892a 0x2606274838692ff 0x152a4c1c3e50f95 0x624096454b801e) (w 0x261649c80a3025b 0x1f5a0ddc1bb0491 0x6c611a822f0362 0x12d24c3c3950e25)))) (q (q (q (w 0x26262fd86c908ca 0x14824abc29312ad 0x99a4c5c083011e 0x64424d498d82ce) (w 0x140c4aa8260931f 0x264e197840c9323 0xb12089c16d0225 0x3c44b742ef85de)) (q (w 0x128c21e496f83de 0x265e1f18992932b 0x1c24ccc0e50d71 0x16420a5c14d0296) (w 0x1244124499b8676 0x267e02782c8933b 0x26861d783b512e1 0x2da4d1c1cd11f5))) (q (q (w 0x125421f49a58086 0x252e155894a934f 0x1bca4d4c11d03d5 0xd424d5c3a5072a) (w 0x132c24144198832 0x26b606c80b48997 0x269a230c46109c9 0xed42c549a78546)) (q (w 0x8e44b449af875e 0x26c600c81e092d3 0x1dda0ddc1bb04e5 0x6ec13c42738122) (w 0x1ad20d8c0f10362 0x39c47641bb820a 0x1dde08387508d6b 0xb1a13ec27d12ad))))) (q (q (q (q (w 0x75c0fc48ed8546 0x19f24d9c13512af 0x44c35649b589aa 0x6e43d449b78ea2) (w 0x1ea6225883c8373 0x77a38dc1070e35 0x4744d341d183a2 0x94e1298254907b)) (q (w 0x107a12ac0dd0175 0x2ea20fc38d0dee 0x25d237bc04d01ca 0x4040ed49a78a3e) (w 0x116022814283b7 0x189a33dc0ef0cf5 0x113c0f142818502 0x1de0ea807683c7))) (q (q (w 0x2612313c1291261 0xfe43a449318006 0x10be224842e8e93 0x207a03bc34700ed) (w 0x394467481f864e 0x26e613e8350930b 0x2362082c10503bd 0x4c4b348d981c6)) (q (w 0x16361f083d70b1a 0x259e22c84530bc1 0xe2a12dc25b0ea5 0x113433b40bf817e) (w 0x26ee22685fc8ea7 0x10f23a9c4530ea5 0x174607e85d1093e 0x26f62e984570bf5)))) (q (q (q (w 0x14f22ddc1a10b75 0xe1a4dfc20f043e 0xe1e1e5834509da 0x270610982250a79) (w 0xe0424a89030405 0x150e05085430142 0x12c0e780c300ed 0x2d438281890086)) (q (w 0x73447381eb1266 0x17e2481c0a10506 0x240c37849c381be 0x271609a84290e56) (w 0x1cec485883d0dbd 0x63c09c8902907b 0x174a09cc0a1039a 0x271449981391252))) (q (q (w 0x26340f041398852 0x28441e42198432 0xa344a5483d878e 0x15ba485c2cb0592) (w 0xd8436f85bf0622 0x16fe06c80b88adf 0x21d24a5c2ed058d 0x644127409f813e)) (q (w 0x93e2b786df06ba 0x249a09cc0890271 0x4e4378456f8142 0x9403541398e56) (w 0xd72035c2850052 0x21d61e586df868a 0x21321a3c3471269 0x213635d83ff0fee)))))) (q (q (q (q (q (w 0x249e122811f0e41 0x1f6249ac51f1381 0x263613b82790332 0x22aa35bc0890d6d) (w 0xc6c15b48ab839a 0x271e0448796938b 0x272608384570289 0x124e5c04f0b49)) (q (w 0x254a125c2350496 0xf5c3e549cd8112 0x27461df8376939f 0x231a3e3c4570f8d) (w 0x9441f948c78416 0x494154851487e7 0x1e8c11b897c8a2b 0x1cf24bec0a10406))) (q (q (w 0xefc1b0473d81ba 0x23ce19788f293a7 0x25f605089d312f9 0x1bca4e9c237123d) (w 0x21c05a49d5831a 0x25364df894c93af 0xe8619383a10801 0x124a407c80f1299)) (q (w 0x25362be87e5108a 0x8e03781790045 0x12e23adc2a90eb5 0x4944a745ad8b5a) (w 0xfe61fc869493b3 0xff24c7c98f0a01 0x1a0a1c9c3c10726 0x221a341c46f085e)))) (q (q (q (w 0x10bc24e8539031a 0xaa44be46838d06 0x676030819c910f 0x240a4edc4530c25) (w 0x26c405d49038112 0x277607885d49363 0x20724efc803137d 0x79421a481d8096)) (q (w 0x13fc1b049e18f46 0x278e05082030f46 0x145c147804b058d 0xc4c1e889370aca) (w 0x1e8c1b0834508de 0x28405287750506 0xada052c92d0552 0xa3e21d843d007a))) (q (q (w 0xf4640187710a3d 0x15022b2c4530b85 0x4e23b8c1ad0a3a 0x90c282413989b2) (w 0x41c1fb493789de 0xdbc1b243f78cf2 0x11bc227843093cb 0xa4431a49e788e2)) (q (w 0x11c4237890893d3 0xdfe08f837e9213 0x10f621e87890875 0x1eec3eb822d036d) (w 0x3341b441b78f62 0x1bac395866300f6 0x212a116c3af0816 0x8b23c4c2910892))))) (q (q (q (q (w 0xa94485422d899a 0x2ec03f80870592 0x1354027864b0b9e 0x135c32785990c42) (w 0x1ec6190837b0e56 0x1ec066882506cd 0x1664323804f0b9e 0x1ec419084d709aa)) (q (w 0x102c06c80ef045a 0x166a3ebc3af080e 0xe2c066836911a2 0x3bc11687b10fae) (w 0xebc20580d9080e 0x8b601d82b8819b 0xb221c5c4d70c19 0x191a3d8c0b910c6))) (q (q (w 0x36449747d789ae 0x1f5c26b85f50d6e 0x13c409d84e1075e 0x143411f86568277) (w 0x1bc235bc263046e 0x22e235bc6b70436 0x2ec027859901e6 0x183426c85f50112)) (q (w 0xcec2cc46b78d6e 0x1adc06c80db081a 0x3341d7813b06de 0x1ade01580ba8277) (w 0x17da378c2350f25 0x1f5e2fa87938e56 0x4ea412c72b0dd9 0x60c0a248d187b2)))) (q (q (q (w 0x51608380530e82 0x16da3a0c2911095 0xf7c206492f8116 0x27b640a814293d7) (w 0x13ec1a884790a45 0x196a291c7230416 0x27be2ee866308aa 0x27c62ba872b1219)) (q (w 0x234a4f9c33512e1 0xf5406648d387b6 0x436086842093eb 0x27de45088110a75) (w 0xf6491803d12a1 0xa020edc22703b5 0xd4c1a7802b0036 0x10ca4fcc0b50176))) (q (q (w 0x149405c802d005e 0x1d84408844293f7 0xe161c282648887 0x2e40e9802d0a69) (w 0xe140f481ed13ae 0x1cac30747618fea 0x23e21c5c38b13fb 0x22447a48f986e6)) (q (w 0x1cac26b864893ff 0x280e02d85dc9403 0x1c042e989bd1019 0x135c3eb49bd8bea) (w 0x1ea40b5813e940b 0xbcc17741038206 0x1b5636a83ce85df 0x1aca1c0c23f0701)))))))) (q (q (q (q (q (q (q (w 0x221443d47a983ca 0x22161a1834e90f7 0xc5415c4085810a 0x1d7e3af834e940f) (w 0x1efa504c3dd0f91 0xbf42054a0b81e2 0x283e1d6840a941b 0x147a508c37306c9)) (q (w 0xea509c083011e 0xf5401d4a1587b6 0x1bfc04986fc942f 0x1bfe228875a8dfb) (w 0xd823adc0a113fd 0x14c3f649ff878a 0x286606f86748fdb 0x1ca50dc3bf08d1))) (q (q (w 0x2392036c06d01a2 0x135c34e40d18762 0x5c40b58266943b 0x1e0e0218782943f) (w 0x1bca371c53f0dc5 0xe4c40b88110616 0xe4e1d184010742 0xda2478c22311e1)) (q (w 0x59c0f04a2187aa 0x13344da4a2382d2 0xe6c3f38400936b 0x16ec42c853c8fcf) (w 0x122c23284bc8b77 0x88c3e985ee8917 0xbf44b848598416 0x25c218bc389062e)))) (q (q (q (w 0xcc44b84a25875a 0x21ac15c4331866e 0x138c1b287cb0076 0x289e26b8604866f) (w 0x1c02317c62f0be9 0x1db43fe4a2989aa 0x11442194a2b873a 0x23944b84a2d8826)) (q (w 0x23964fa87c11342 0x103a4f9c32f13e5 0xf6c50a8a11140e 0xf7c2054a1586e6) (w 0xf742678336945f 0x17d219bc6e509e2 0x1b941d48a3189a2 0x181c11187071467))) (q (q (w 0xcde37285ef066e 0x28d651089f31415 0x36406d84ab0b21 0x14c51a80970172) (w 0xcde19b81f30ba6 0x282a230c1f308c1 0x36c2c884ab8676 0x174c04580530176)) (q (w 0x17d4271837311f2 0xcdc27244e389a2 0x2892271c37309c6 0xdbc51787c101a2) (w 0x289615682c691f3 0x36407988ef0b21 0x28d6148862a945f 0xdfa51bc0ed04ed))))) (q (q (q (q (w 0x1b0c2fa4a3983a6 0x28ee37286c389a2 0x1cfa3bfc77f0be9 0x28b239fc5fb0546) (w 0x133c3014a2d8546 0x28fe2688602947b 0x17ec51f8a350be9 0x138c2fc4a35947a)) (q (w 0x17da271c603146a 0x180c37284e30d86 0x1cac1f885f689c7 0x223c43046c38c0e) (w 0x28bc30285f90736 0x9dc105800501b2 0x7e4092825104e2 0x4d422786070b5e))) (q (q (w 0x1627185fd09c2 0x140e086c31059 0x181a002c6070b5e 0x1b0c418486187e2) (w 0x163038005093e 0x1622361c4db0be5 0x10c28c4589814e 0x101447248318096)) (q (w 0x270c20044058806 0x223e1fa838d0642 0x281444784050bf1 0x239626a85f2880b) (w 0xb6a4d4c4c91351 0xf415b42db880a 0x28405942b79246 0x164404580db009e)))) (q (q (q (w 0x17d42fb82db0676 0xda404b895a880b 0x100c19d8591080a 0xb6e361831705b6) (w 0xd94202c2a3133d 0xeb42fa872b0bee 0x100c19d89f30b22 0xb6e16d83170642)) (q (w 0x22ba4cfc7e90bdd 0x223c2fc4a2f8642 0xa2c1a942db85b6 0xe3419087e8911f) (w 0x1dfe1d6877e8fd3 0x1b94273838d0eb1 0xb6c27185ef0c06 0x17e41c6877e8eb3))) (q (q (w 0x1aba3bfc5f913e6 0x10dc50346af862a 0x1abc4b8803b1112 0x1d64303877f0bee) (w 0xbf418b85f90806 0x1ffa01dc2db0c06 0x1fa42f742fd81d2 0xee16d803b09c6)) (q (w 0x88c16dc08b0ebd 0x3744fc43178752 0x2202201c5ff0116 0xfbc4b843838706) (w 0x17401143ef87d2 0x1422011c1b501da 0xd421f6c4a507da 0x45608a8293003a)))))) (q (q (q (q (q (w 0x1412357c28b0ee5 0x27cc2034505931e 0xf2419183fa8eb3 0x1660bc80588ee7) (w 0x5e6207803b0815 0xd3604782810699 0xdaa205c1cb0b45 0x103e1aa828911da)) (q (w 0x138427188570bdd 0x138427187348b47 0x1dfe1df88ea8e6b 0xf6c3f4c3b112e1) (w 0xe261c4877f0bf2 0x174a054c0a90b11 0xfc029806d0392 0x206c2c880a9081e))) (q (q (w 0xa2417d8301053a 0x1b636185f906aa 0xfba17dc16d0849 0x180c1c483df00da) (w 0x88c2f7406d89a2 0x16ec1fe438981da 0x17bc2e981fd01d2 0x70c0e581c902c6)) (q (w 0xe240358073032e 0xa142c880250052 0x16bc2ff85f11036 0x5c423d87070512) (w 0xe8c2fd87070e5a 0x181415182c50642 0xa2426b84db06ca 0x180c03685f90d86)))) (q (q (q (w 0x74c4ea402589a2 0x24443ed81e903da 0xf24035c77b0786 0x25c0b8847b0ef6) (w 0x18142fd87070e5a 0x135c26d838d06d2 0x17c42fc802506aa 0x17ba012c06d0bfe)) (q (w 0x181438382231416 0x941c6803b09ae 0x16440778408832f 0xb1c162804f0642) (w 0xd541b282890546 0x180c3618025032e 0x2a2012c06d09a2 0x1b41b48355053a))) (q (q (w 0x8ac0354197804a 0x17e447587070792 0x25c0cb838d0762 0xbac26b83690c0a) (w 0x17fc2f8806d004a 0x17c404b806a804b 0xb4c1df83690bfe 0x37c383822b07fa)) (q (w 0xedc2fc860509ce 0x1b6175838d0762 0xe8c3bd83bf06d1 0x65e36e8a270bf2) (w 0x26b4036833505c5 0x940cb809700fa 0x1b445685f880db 0x9403e8197012e))))) (q (q (q (q (w 0x12c322855680db 0x37c40280b4832f 0x1b41f7802500fa 0xf541ed89708387) (w 0x17c01382e283fb 0x36c01f85910662 0x1f405a80b701b2 0x3bc0138732850b)) (q (w 0xc5401f804f0b22 0x1e40694027863e 0xc7c01380bb01b2 0x1f4142809706ce) (w 0x17e40fe802512e2 0xb22013c06d0386 0x36c02780b3108e 0x101c190833b0b22))) (q (q (w 0x180c3618027075a 0x7f4012807d09a2 0x9603681c30bf2 0xc84165804f1335) (w 0xffc44b885a804f 0x37c05a83a10176 0xdbc2fc85ff0be2 0x65c05d406d804a)) (q (w 0x17c406f87f7016a 0x1b419183270bfe 0x1b6012836f0bf2 0x1d8446c816904c9) (w 0x1ae203cc0e9047e 0x216c426407d81ce 0x1fc1d085190167 0x37c4eb80b90086)))) (q (q (q (w 0x17e403685ff0be2 0x216a069c02506de 0xd8c2ff85f10c8a 0x1b406980ab015a) (w 0x180c361836f0bf2 0x289a069c02506e2 0x941b785f908d2 0x96036808701a6)) (q (w 0x1b606c88f91385 0x1012069c3a3144d 0x101c07985910642 0xdbc1ee89e502f2) (w 0x138c36180250c0e 0x34e06985f8832f 0x21820cbc38d032e 0xdbc3ac41c3804a))) (q (q (w 0x219a142c1c3071a 0x37406686050fba 0x34c1b781970bde 0xa1401286070386) (w 0xeb43f440cd81a6 0xa4180829e81a7 0x23400c818e8053 0x1dac05b41c38f22)) (q (w 0xa7604485f6850b 0x18fa14fc4290d05 0x88c30642d39192 0xc0602988c285c7) (w 0xc56329872b0cc5 0xc7e1a083951301 0xcc61d683b10a95 0x1bca0d5c1ab11e1))))))) (q (q (q (q (q (q (w 0x98c27c818505e2 0xd56450881104ce 0x1524123820500ed 0x100429980e90162) (w 0x62449682bf025a 0xd1c1e389390146 0x28e07988d280ef 0x1c42058c0890b6d)) (q (w 0x1c1c27a899105ee 0x139c27b837d09ce 0x8163ed86a30626 0xa441a9838d0a45) (w 0x13542d785c30aca 0x135c2dc808b09b2 0x7a409681ea848f 0x284c1a1877c825b))) (q (q (w 0x12c293852b0a26 0xd341a943638086 0x255439782b4869b 0x63405081ec856b) (w 0x81410882210c72 0xc4c11f85f10bfe 0x18142fb84e70dc2 0x5ac27a4389940a)) (q (w 0x24721dbc22104c2 0xbbe177872d05e2 0xf56351819110d1 0xeb61d683b10b15) (w 0x1b4a1d8c0fd1319 0x11bc31c43ef88a6 0x103e227895c880b 0x27fa081c44b0205)))) (q (q (q (w 0x11443f64425854a 0x20604081d08897 0x27da0e8c23d0709 0x111c4fd43858b66) (w 0xd562d9835488a3 0x104227cc44d0d11 0x6a2291c20b08f2 0xf2c28241a98442)) (q (w 0xf2e445858505aa 0x13da2a4c1c712cd 0x192a2b2c4e906fa 0x16de32d85898e56) (w 0x2ec05c809d1315 0x14844c580628b77 0x16ee2dd804b0086 0x1832210c1670841))) (q (q (w 0x151409f45c393fa 0x80610085cc8a8b 0x1efa070c0e111bd 0x17622e6c3df141a) (w 0xc3c33745d987b6 0x31406387068c73 0xc341858868818f 0x1a0e26a87528cdf)) (q (w 0x1ae62f584d70bb5 0x6260c481910869 0x19521ecc3d9141d 0x133c268867f05ba) (w 0x1b7606c86a08da7 0x1432369c21b0da5 0x28841dd46e1819e 0xe3a1ddc37311aa))))) (q (q (q (q (w 0x1b4c373438f89fa 0x28921c7c38f0c3a 0x21ec2ab82811062 0x25da369c3410686) (w 0x134432a84e10d96 0xf7c11683648d97 0xdcc2148a15045b 0x134432a87850cca)) (q (w 0x134432a86e70dba 0x1a744d186e68dbb 0x118430e438f871e 0x19921c7c373071e) (w 0x133c33f838f0d26 0x1b7434484d10caa 0x19921c7c5eb0d96 0xe3c04b80a111ae))) (q (q (w 0x74c2cb837e871f 0x118622b81e903da 0x1b9c349c7770cfd 0xe3c2688655099e) (w 0x113c09286b0871f 0x1a624f80688d63 0x1002037c30300dd 0x9f2365c823103e)) (q (w 0xd4c1a783410686 0x18e40180628dbb 0x374405880f0a3e 0x2ec02381ac8dcf) (w 0x147c4018541008f 0x1c2439789bf0a3a 0x83c10f809d0132 0x1b9c07488d900f2)))) (q (q (q (w 0x1e61418079013a 0x262a10fc4471095 0x39437b80b90066 0x201c18482d50abe) (w 0x115c180882b0692 0x1d32019c0530522 0x952373c29b06fe 0x1b9a12ac0530116)) (q (w 0x7c03a809d0a3e 0xdb415183010f2e 0x228440883fd077e 0x17c42ff86030d86) (w 0x17d4066809701d2 0xa8203ac5f509a2 0x10420bec17d060a 0x1c1a150c47d06b2))) (q (q (w 0xe441c383fd0186 0xf1c1ea4305878e 0xe1e128815886b3 0x16443cf88590465) (w 0x17c42ff83270656 0xc2c012860706ae 0x65c036840107fa 0x252c164406d944e)) (q (w 0x15f42bf85391062 0x16340bc41978926 0xae43d6423381a2 0x3342fa432b92e2) (w 0x14542fb45398736 0x10dc27285fd06e6 0x180c271813503ea 0xdcc516836483eb)))))) (q (q (q (q (q (w 0x49428a85f707ba 0x1c0437f458d8c06 0x16342fe46c3882e 0x7d630181f508ba) (w 0x6ae07781ab0b21 0x6ac0bc80d10d79 0x180c36185f506ea 0x28420d5c4e30bde)) (q (w 0x1c043a382a307be 0x6ac2fb80250bea 0x7d43038603082e 0xdcc19b87b88357) (w 0x17c44c587bc866f 0x17c42ff83cb082e 0x11ec08543758556 0x1c041ba87468217))) (q (q (w 0x42e273810b082e 0x17dc08582a50e8d 0x13442fa8701066e 0x7d430381ab0bfa) (w 0x40a085c4170c06 0x21a428287b5085a 0x139c2c18569079e 0xc2400285550aa6)) (q (w 0xa5c1a488070bde 0x17fc019872b07de 0x42c1fa80530be2 0x8cc04b85be800b) (w 0x941b786070fa2 0x127c21785fc8217 0x17dc3d081ab892a 0x181c0fac0530216)))) (q (q (q (w 0x207415081268467 0x16ac209892d093a 0x115c2f885ff0bfa 0x31e06380b8824f) (w 0xbbc1e5809b016e 0x242a177c5f10bfe 0x14841e582cf0b6a 0xa342da82ca86eb)) (q (w 0x26c03f80b6885f 0xaac14a837586ea 0x10bc1e582cd101a 0xbba166c45700a6) (w 0xf2a177c2bb052a 0x17c42ff842f06ea 0x20542ac853e86eb 0xbbc4ac837501ee))) (q (q (w 0x49c21483cb059a 0x17c42ff823309ce 0x17d408585f7085e 0x49e22b8053000a) (w 0x19bc2c8867b0c0d 0xa9406982c9064a 0x42c2fb8127060e 0x14c22b80050bea)) (q (w 0x4244af8140800b 0x15bc2fc410988ae 0xcdc1954005800a 0x17dc1b98971142e) (w 0x1b8430341279476 0xe3411183bb0e0e 0x13c40fe8179080e 0x138427185ef0dca))))) (q (q (q (q (w 0x5e651d85f706e6 0x17dc1b983370459 0x5e60bc82d71476 0x5e419a832f024d) (w 0x2a60548368824f 0x49c2fc85a30dc9 0xb5c252817482f3 0xd9415c8a07099e)) (q (w 0x10dc00386e509e2 0x5e430383f108ce 0x17e429c86e4800f 0x1c0544175824e) (w 0x17e40ba8734800f 0x1c054c3bf024e 0x3a402982d0800f 0x174c27084e30bde))) (q (q (w 0x49c2fc80a9000e 0x1c3c98a30800f 0x23a40348606800f 0x49c2fc86e50bee) (w 0x117427084e30bde 0x2a61f887ca80d3 0x138427188b50bdd 0x1b94054860702ea)) (q (w 0x20740d3406980d2 0x14b422484130dfe 0x17fc354887705aa 0x227422484130be2) (w 0x138c2f786e501d2 0x5e609385f909c2 0x2e20fec3c507f9 0x26c496822d9062)))) (q (q (q (w 0xa540fe82d50aae 0x17fc44e8179051a 0x49c2fc80e90be2 0x26e27084e30bde) (w 0x17fc1a680431449 0x3a422486a9052e 0x138427185ef0dca 0x17d438081270bf2)) (q (w 0x17ec003837102ea 0x26a003c0690bfa 0x1c2fb85ab1466 0x133c2fd80690bfa) (w 0xb54241869e800f 0x287c20840698af6 0x49e4a3871c8137 0x5d6276837d0e91))) (q (q (w 0x15542af853101c1 0xcec20440e182ea 0x154418482b082eb 0x2b44c582c70596) (w 0xd8c26281a682f3 0x7f605d877d0096 0x7d42fc80e90725 0x14c2cb800502b6)) (q (w 0x11543eb85f10bfe 0x1c3018a050c0a 0x1d43c740058bee 0x17e403685ef01d2) (w 0x1d6029834b0216 0x464085c02902fd 0x100a0fac48d1202 0x2684183808b111e)))))))))) (q (q (q (q (q (w 0x1c0410f4233871a 0x1ba427d85fb08f2 0x8ce00386030466 0xe8c11183550801) (w 0x16ac4f285f6851b 0x1c5c1fd42958546 0xe742fa42b1873e 0xb3631785d28573)) (q (w 0xd4a168c0d90f49 0x191403540c5818a 0x1dec1e185f10aae 0x17c42bc888d0bfe) (w 0x17fc3bd83c90786 0x1f9a035c5f50736 0xb342fc42d781be 0x7ac4318432859b))) (q (q (w 0x1472177c4c9098a 0x12542074325847a 0xadc28785fd0b56 0x180c1df83f304a2) (w 0x16aa195c5f7000e 0xada19bc2a31246 0x131440085fd07e6 0x174c195833706b6)) (q (w 0x17ec03685f70c0e 0xcac0d588208657 0x17e4166806d0bee 0x14303406d8c0e) (w 0x1b42f782cd00ea 0x2842fb40058ba6 0xd7c4d487f280db 0x17ec19b806d0d62)))) (q (q (q (w 0xb3403a85f7000a 0x181c00385d30c06 0x1b631c8712800b 0xd641e3873b06ee) (w 0x49408140759242 0x1d20d5c9110e26 0xf1c15885f10bfe 0xc1427380250bee)) (q (w 0x142e980250bee 0x181422c82cd0bf2 0x180c2e982cd09ae 0x30c18f4005800e) (w 0xfec18682450de6 0xac449b88690d46 0x5c42f885ff07fa 0x139c3ce839b0e5a))) (q (q (w 0x1f9c17a80c480eb 0x5c42f885ff1222 0x139c3ce839b0e5a 0x1d603a83c90786) (w 0x94396817100d5 0x17d416b84e709ee 0x1b2a035c5f9004a 0x1c7c0b784c90fd6)) (q (w 0x17ec2f9817b0ca2 0x30e00386030be2 0x7a424380ab0731 0x71c4c440c58992) (w 0x5ac0b888cd0bde 0xc424a86dd018a 0x13040f381e90a06 0x142f885ff0992))))) (q (q (w 0x1be403580c3082e 0x17e401285f50ee6 0x14dc2b98480818b 0x30c20b80c50d5e) (w 0x1dcc2fa85f10bfe 0x1ac2fc80250df2 0x17d438f87fc8187 0x5c14040c58c0a)) (w 0x5e16282c7064e 0xa8c21684410bf9 0x2b1823a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123157383282740),(3,16711581748),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(11,17614380554934975447240953757431930886),(17,7674764375102714142865),(18,968391029953650740),(19,8301976184454445039668),(20,14228693133),(25,2535600813986226759502792359419945),(28,69826370871355),(29,121510062096436),(30,140203236565127),(32,22541464928263),(34,468400752277372935),(35,752682354924100121503320932357),(36,14942159959821339664390),(40,130857454854231),(44,112162870763652),(45,1026920227353051177),(49,1823994135116406790),(51,3837377684776262672452),(52,8275532635339926829490472726577196),(53,67707778809088689195155508),(54,21104030009140724960266295978515513390),(55,66800826302577616448790670),(58,54406347918656320527917108),(59,240188176125268156191961325574),(60,69826102698049),(61,1139534415481462938),(62,6509740049),(64,3557064723),(66,50583239565331),(74,46732801286149),(77,4686035980413802225696),(79,5838733319),(81,8302007728900203356305),(82,567510734566326359),(84,17114652887),(88,3556909064),(89,119688342092277902438055968),(95,122060556427451),(97,554662124004054533090620981300),(98,7822230203361672183860),(99,572025873629356040),(101,572025876515348512),(102,968391029953372212),(104,1013428677710028960),(105,8302030245798761365556),(107,563009333223759925),(112,1416241616779873335256985453993273710690533417),(117,53332622712849),(122,2150098844208105591415719610859524),(123,468429889805295621),(124,563003285440184340),(125,16912310364),(129,463926289976598566),(130,238718270792957957),(132,71939609554600744015953925),(133,71334445664062866655125668),(134,3984965149814423920645),(136,10773132750418941878276),(137,10773348932546904498180),(138,88255274563533723457126437),(147,17281992349588074248921233700893540356),(150,10847144909993683369990),(152,103907406004244),(153,126455515504774),(155,292768064666509353),(156,16980435031),(157,9335065933273679994964),(162,468429890140889129),(163,6912925758),(164,2150170653798360943369593620054020),(165,70427603671345663134802062),(171,1004420927289540672),(172,140203236507838),(174,1769972931565568044),(176,53330676531248),(177,102266259734690),(185,1148544911525945506),(186,8302034753247350358161),(187,414377898519330836),(188,2109623164542829316154711523631110),(189,55531511914516),(190,138554371768461),(196,468430990793498671),(197,3355828239),(199,3557064724),(202,869295895300292753),(203,20937592543553154054227870507455594514),(205,1148524020469530800),(206,8781582528674029494438),(209,56629010014249),(211,722988418740655753939327975428),(212,68723839180817),(213,172881887584463764225852528366752813662249),(215,32038969451239472898433028),(216,9335065917328412975266),(219,8301904129064598519968),(220,936844940499099784),(221,2576128482901506729126833940480006),(223,869296994543485073),(225,3557031941),(226,4685941425714160476201),(231,252559716987521837668862312452),(232,35737282281494),(236,31435797966661147397955637),(237,562979093835259945),(241,544992182982221832),(250,8449563652245882773673),(254,2109620688359892092177103611756564),(255,477438192128532521),(256,4094124054),(257,5839044670),(258,314474552821518694062750154812),(268,292763115857379348),(271,544994935452770372),(278,1787965338097467410),(281,626465668892542218268305793076),(291,16979878009),(292,106115691282594),(293,1148557006153949346),(295,38387158331941711203450884),(297,140200551743650),(298,5704785961),(301,4538191810746502094868),(308,314468808874110320605791567888),(310,46732801130504),(313,53332153114677),(317,80273342496835),(318,32039855016569794759639046),(319,8120721449),(320,32039670540121858879045636),(321,67),(322,92368640589844),(323,896305396087570564),(326,37782510936674313209126944),(327,1071984270166900942),(330,69521536662590574188617780),(331,68726255427661),(333,14905446628855839596585),(334,117659824472085),(335,311992023466418580665611681858),(336,4686036001857030864941),(343,262460819671553603842240454660),(344,8449419494719561826343),(346,314470321581150049457238581292),(347,1148544913942167758),(348,954862083559366708),(360,10805223465),(361,8322187331),(362,15053020595190753755202),(364,923326993851793540),(365,68725651447868),(366,55531041947701),(367,932334193106534532),(369,954868682508107837),(370,986377388634980484),(371,10773132750418941878293),(372,80273342496875),(375,8191322699828443111462),(381,3984965149812410785837),(382,563003285440168001),(383,130857454641328),(384,66525151658025),(394,136353804877944),(395,8389304385),(396,9372008966515296960686),(402,14352044306644888666156),(404,468429892288651341),(408,8302030245798761267240),(414,14905203422929881440260),(419,6308945939),(420,68726255476821),(422,32039928803546090068017158),(433,1319610221861552137),(447,262463237744544753136515039236),(448,69826370871318),(449,468430992672440327),(450,14610384306913283522592),(451,140203236507841),(452,64684172749267378702393396),(453,139102583783488),(455,138555177050236),(460,53332018831392),(464,6510190624),(470,9150598491986426708088),(472,9334921797191997907104),(475,563017027993190445),(476,6510329873),(478,53332622876737),(488,1823994135116398598),(489,123314344747334449559617602),(490,69827377741871),(492,1013430327178862752),(502,17114521807),(503,544991085953859592),(507,1026879545892315177),(508,17046528094),(514,4095636594410358423596),(517,1071986468787331217),(520,69827377856572),(522,932341890627543180),(524,3726688205987186515988),(527,76471494534826903252738116),(528,3984965149814423953453),(529,468412297619251205),(530,53332153065494),(540,67625669918740),(542,1071984270166573224),(545,170158797597617920302580027809389938745390),(549,6912548900),(552,4464575992131244785671),(560,17614319630947836652508121052410347524),(561,163422896224259110650398244873),(564,8389402718),(565,1787965340110962692),(570,5838544903),(571,262474118076930293647676858374),(577,1639370194458083372),(578,110016824845891427021455428),(581,1031438677635891369),(585,1648386740299874350),(589,1648378493358686254),(597,1013428677844148369),(600,468430992404308006),(613,32947139744644019507281964),(636,1135033558257049705),(649,1751936540138848260),(650,6912925737),(651,1769950938648330244),(652,1787965337157812228),(653,95668787273862),(654,1751958533056086060),(655,1823994134176776196),(656,1842008532686258180),(657,130304812507261),(658,544992186538844167),(660,3252517),(662,3350821),(663,3186983),(664,14905541226988472623148),(665,3252519),(666,262463237744553761983627837444),(669,1783483730447679532),(670,1819512527466643500),(671,1842030525603495980),(673,1044962115666501694),(674,3837147973154230288420),(675,14462814842529937571886),(676,1026926829791813737),(677,981897982156013608),(678,68725651152941),(679,14462706768234515324934),(682,14942340130748496445506),(683,14610298737421724516418),(685,3318097),(686,3318111),(687,262472305868950137102397882384),(688,1026900988382969956),(689,954843394345042004),(690,68725852823612),(693,864771401797632064),(694,1134987379439861884),(696,1143994578694602878),(698,981902380337037398),(699,1643850149081956356),(700,269902968788186869195566759980),(704,1035908187637710950),(707,1008886589873487968),(708,125358553464919),(709,1117012568181407864),(714,3837386693622905561120),(715,3837377666631099293704),(719,8412584593506855321616),(726,8781713125361339580448),(729,8389484636),(731,125358688600164),(733,224855832674336),(736,9408708773487171616928),(737,117661972824128),(738,1144039658134085701),(739,1144039658134380649),(740,53330676514864),(742,1013428677844246688),(743,1026937271394050132),(744,127558852305022),(748,1013430876934693071),(755,554003234286264358),(761,1026919679208005684),(768,46730720731144),(773,1135032458745421929),(780,3837377684775725506565),(785,17114521793),(787,57181517258799),(789,6510256196),(792,4362584124),(793,572018181947047958),(794,58830852235332),(795,2398355985748044619813),(796,69827377619015),(798,1116972980930379896),(800,382843355748802580),(802,218257487486980),(808,468429892758446116),(816,53332018733109),(823,69827377635407),(829,140202833838225),(833,139103656943721),(834,68725584339004),(839,563017030409134125),(841,9298185902040080097321),(843,105011884302446),(847,68726725238869),(848,46732801212438),(849,69827377741886),(850,140203706294335),(851,67626139820100),(852,53332488609824),(853,8389304373),(854,5704745013),(856,544992184458616854),(857,56631157776406),(858,53329065574417),(859,17593729712135),(860,92367298920488),(861,53332622811168),(862,1013432525396541492),(863,51682885484566),(864,4161183766),(866,4026966066),(867,532533),(868,1067452076055625780),(870,1134995625105686592),(871,495453140528439366),(872,1116981226327769152),(873,17614380569794185001388762192549527556),(874,262472306053458114634320543810),(875,1148544913472061602),(876,17114579137),(877,68726725025851),(878,3911124121526621863942),(879,51683154124822),(881,2211045118801780238390740591689772),(885,139104864895060),(886,16979525716),(887,69827176546369),(888,139102986444973),(889,262470492037476332793191841836),(890,139102986543292),(892,69825498669118),(893,9335065933273479381197),(894,46733808115765),(896,1026919676791791668),(897,69827377766453),(898,4026966036),(900,69823350833184),(901,69823350849574),(902,68725651243059),(903,9408839333890665005097),(905,274854729019115366590001463342),(906,1787965338097451012),(908,454892702778163205),(909,55529364168745),(910,722988418703555085364703068164),(912,4161183782),(913,46733808074805),(914,3984965149814021595204),(915,69823350874150),(916,54431530385428),(917,712789),(918,69827377856604),(919,8523227183),(920,563000536660975669),(923,1026926273861558336),(924,8389140528),(926,4362510344),(927,8412611612899153444905),(928,486445941273698389),(929,68725181521973),(930,69827377668156),(933,563017029805252677),(935,499956188252192790),(936,5704687652),(937,126459139006569),(938,495453140528119846),(939,68726725247027),(941,5839003701),(942,869298644079460514),(943,563000536660934676),(944,32038969482773466383122454),(945,53332018872340),(946,9194176532),(947,382843355278901268),(948,46732801359908),(950,6778749013),(951,468430990793490473),(952,32038674262801896899411984),(953,69825498677327),(954,5839142982),(955,55531041890345),(956,53332622876704),(958,55531042127892),(960,963849490866184201),(961,262151),(962,56630687997974),(963,3557081110),(964,59380540940373),(965,35737684967444),(966,57177826205732),(967,2751725590),(970,6509994025),(971,2751725588),(972,55528894308390),(973,77077728904088974469177506),(974,563017030140862524),(975,311992929939422362203222278210),(977,4058752127208035762198),(979,544992186539229222),(980,463922444504653863),(981,8389304402),(983,17114603713),(984,8191322699826899189768),(985,8412580035474758303764),(987,37480722203628425615786021),(989,869298094524874912),(992,1013428677844263072),(993,68723436593172),(994,869298094524874897),(995,55531914207237),(996,1013431976379195542),(997,17114652894),(998,1071984269764190384),(999,544996034964398118),(1001,140200686092433),(1002,495453140528414761),(1004,1139516821281816738),(1005,69827377872958),(1006,17114579007),(1007,1148539962448511138),(1008,1135032458745126981),(1009,2147549189),(1010,60480052568105),(1011,563003285440143392),(1015,50583642480708),(1016,1004420928631717972),(1018,507923),(1019,69825498669088),(1020,17114521790),(1021,68723839246372),(1024,468430992672604201),(1025,222655533981702),(1027,55531042111529),(1028,1148541612991152304),(1029,2751725573),(1030,57179973910569),(1031,1819512527936364576),(1032,68725651284027),(1033,8389361723),(1034,69827176046639),(1035,68725987065921),(1036,8707800048278948495422),(1040,17114710209),(1041,486445941139406933),(1042,16979525719),(1043,2751725575),(1044,98964368818228),(1045,563007134804648013),(1046,1148539963723579554),(1047,468396903785209861),(1048,218257487446025),(1049,1148548759816642722),(1050,468430992873914404),(1051,1117009263873753096),(1052,106115624304785),(1053,46731995906053),(1054,1044962115666583639),(1055,544994935452770340),(1056,262473817100029646078455365636),(1057,468430992672809039),(1058,56631627472937),(1060,1148545463832150192),(1063,37480722217145821701881900),(1064,56629009989679),(1065,468400752277233669),(1066,69827377741889),(1069,119688342092277903713206338),(1070,4161232934),(1071,8389140542),(1074,17614380552460606341468262458105921544),(1075,68723839320096),(1076,69827377872990),(1077,9408974512256620175567),(1078,936844940499099788),(1079,140202632118434),(1080,138546988802140),(1081,8389402641),(1082,69825095983126),(1084,563007134804754509),(1085,468430992672677956),(1086,3837386691975785865248),(1087,56629211316271),(1089,2150190453584585924434242635448324),(1090,50583239294995),(1091,140194712707159),(1094,55531511914501),(1096,563017030878896181),(1097,55528894308372),(1098,126455112474729),(1100,468429893161099300),(1101,8389435477),(1103,563003285842878496),(1104,563000535318634528),(1105,52232909922324),(1106,712771),(1107,5704802357),(1108,8523849793),(1109,56628405936150),(1111,6510313552),(1112,6509994006),(1113,53330676203540),(1115,12684009522),(1116,1013431976714305681),(1117,1062977069368484009),(1118,8301967182757513920662),(1119,140202833731774),(1120,5704785973),(1122,140203706294462),(1123,1548341),(1125,14227628085),(1127,2147647505),(1128,1139534415480692820),(1133,8389042226),(1134,1024053),(1136,1148541614534819985),(1137,1148541614534877319),(1138,1139509669892268084),(1139,5838979125),(1143,46731995906065),(1145,123709555335328),(1146,4362256404),(1147,140201759989950),(1149,69823350849558),(1150,1062977070777794597),(1151,8486502191785355886726),(1153,56080931921960),(1154,906210194384796718875747663942),(1155,140203706294487),(1156,66527634972742),(1158,981901280825409620),(1159,17614360195767043513140630773060124676),(1160,314468809833471633322033012780),(1161,563003285440069692),(1162,6308945982),(1163,140202833797310),(1164,17114521663),(1165,17114652862),(1167,140200484135007),(1169,140203236565190),(1170,55531511930965),(1171,69822545518633),(1172,5838807060),(1173,5839044627),(1174,6912925715),(1175,5704392712),(1176,1324114371378741267),(1177,5838635016),(1178,262463237855265752722788368388),(1181,563017029335531597),(1182,119688268305299409180672066),(1183,14315123789751604518916),(1184,6308945958),(1185,55531042127925),(1186,1148541614467629206),(1188,8389402704),(1190,14462814863972964352041),(1191,495453140527923222),(1192,140203236565158),(1193,454892702778335252),(1195,136351858360373),(1197,180241),(1200,9408974510600371904551),(1201,1639370194458083389),(1202,9408870925062982385760),(1203,125355600846953),(1204,1819512527936544812),(1205,68726725189692),(1206,123709958094993),(1207,1013416031178530978),(1209,37782953708079374922121269),(1210,14905446628856040955950),(1212,1008905279020638229),(1213,1139538264443093156),(1214,1148475086497046598),(1215,869299194304995488),(1217,17114652897),(1218,4362240017),(1219,20771439044079435217917081348699865134),(1220,71937727887663422805671988),(1221,1842018981268070406),(1225,1013431976714690720),(1226,127558852403366),(1227,123709823770784),(1228,4362256401),(1230,1139541010806202530),(1231,7084360425569883127860),(1232,9335065932723052249140),(1233,69823350874134),(1234,1476558855),(1235,2150098845719558045365482201071620),(1237,2535563671855448907461402672087084),(1239,9335169517714511872120),(1240,270245116848013317),(1241,136351857418281),(1242,16979525732),(1243,10773348945741916471300),(1244,262470492295757778017409187846),(1245,1035926878462746676),(1246,8412670159699879526452),(1247,1819512527936528430),(1248,1819512527668027438),(1250,122609909424262),(1251,3557105696),(1252,454892702644117512),(1253,136349106503689),(1254,55528894382121),(1255,140203236532443),(1256,122602459422761),(1257,140195182403647),(1259,2147663877),(1260,495453140527947798),(1261,1026926276277772352),(1262,1013402285940146216),(1263,32038969482772916761436166),(1264,4058752127208035762239),(1265,572014334193623110),(1266,1013431976379195590),(1267,544994385696464934),(1268,58830852235349),(1269,1013430876867526816),(1270,38387896246718663949074440),(1271,9150611998933997396054),(1272,981902380739707084),(1273,1013429776953016372),(1274,1139534415481471191),(1276,32039928803546090067722260),(1280,139103254085719),(1281,8412679167448890220630),(1282,139102583685172),(1284,1148541614467752086),(1289,1824004582758588422),(1292,139653010145313),(1293,14966300769),(1294,139652271947900),(1295,59927746158624),(1297,29140346839060),(1300,1139509667476054068),(1301,1139509668281491508),(1303,14026547292),(1307,869299194036617361),(1308,262463237486290336104581316612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1600388e50c05 0x208c00b82b10bf5 0xc413e86dd058a 0xd0c0f381e90a06) (w 0x17fc06284c90982 0x9437c87730bea 0x30c03586050bf2 0x119451788ba802f)) (q (w 0x142fc85fb0d92 0x22340b782ae80d7 0x17fc03588230ca2 0x9141218005026a) (w 0x17e403a823f0bde 0x30c229806a8187 0x5c11f80750bde 0x180c01285f50bf2))) (q (q (w 0x942fc82b9000e 0x1ae3d484b0802f 0x142fe845f1079 0x281430286a300d6) (w 0x17e400b85f7078e 0x111441e89ba80d7 0x17e400b85f700d6 0xd8200bc0070c06)) (q (w 0x17e41e280a1054a 0x148403b892a80d7 0x28405c847513ae 0x4d42f885ff07a6) (w 0x17e444f806b000a 0x37c1ab8a050c0a 0xe8c2fc88af0bf2 0x17e41ab8a050c0a)))) (q (q (q (w 0x1d6071828c80d7 0x17dc00b86230c0d 0x3341fe407780d6 0x17bc07483bd0bea) (w 0x1ac2fb85f900ee 0x30c11185648187 0x17c42ff83270f3e 0x30c4cf830b002e)) (q (w 0x17dc06684d70c0a 0x17d42fc85ef00d6 0x1a42638450818b 0xe1429f88830a32) (w 0x20c04788a11022 0x113431340cd93f2 0x17f4066823d04ca 0x1e7c34f84790f36))) (q (q (w 0x1f9c17e83210616 0x17c42ff85af0736 0x1ac00b8607000a 0x31407480c3077e) (w 0x1c30185f90bde 0x181451585f8800b 0x1603b80c5000a 0x1f6c0f681250711)) (q (w 0x17dc50280a10c0a 0x5e2f7823f004a 0x116c20281810879 0x17ec24a83130422) (w 0x1f6c1db86a3040a 0x17c42ff84e70066 0x17f42f7823f07ea 0x180c2e980170bea))))) (q (q (q (q (w 0xd32019c005000e 0x118404e830d01c2 0x8fc3fa84950212 0x1a9c281406b80a6) (w 0x165c035830901c2 0x1cfc4de83ef0652 0x181426a85fb0e02 0x17c42ff85fd0066)) (q (w 0x17d4002823f07ea 0x180c22c85ef002e 0xce2e98053000e 0x149c32286190229) (w 0x13240e9851d0a76 0x7b40b381a1098e 0x49422581e30e16 0x17fc22c80530066))) (q (q (w 0x5c2fa823f0be2 0x1c30185ef0ba6 0xf7448a85f6802f 0x181c3e58005077e) (w 0x1a940024033802e 0x181c24f803300d7 0xa8c4a24033802e 0x28440080778bee)) (q (w 0x79c0f684c7012e 0x1c301844f00d6 0x1da035c005024a 0x253c21a80970142) (w 0x494002806b092a 0x17f40038603089e 0x174c00b86070066 0xce06e81fc802f)))) (q (q (q (w 0x111c2fa808b0e02 0x181441484d7082e 0x1c30185ef0be2 0x17d2035c017026a) (w 0xf743678295062e 0x180c4dd85ef000a 0x1f7a03bc5fd000e 0x30e00283dd0b5e)) (q (w 0x53c0aa80370265 0xde0de84650232 0x30c01b80770bf5 0x125400b800703ee) (w 0xde2fe806b094e 0x141fa89bb0149 0x1c30185f70bfa 0xde27e803700d7))) (q (q (w 0xdc48384fd00d5 0x9c25c4037800a 0x17ec380874108f2 0x1b6c4d5406b800a) (w 0xedc24c84970e5a 0x12d427387db08f2 0x1ac20b84651312 0x17f400b85f10bfe)) (q (w 0xdc30385f5047e 0x1c30189bb0bde 0x1c24072859080d7 0x17bc00b819f0392) (w 0x30e1a4806880ef 0x181c012807700d5 0x1d3c101406b806e 0x281405086050fb6)))))) (q (q (q (q (q (w 0x2ac1a840c58bee 0x140c10584c104c6 0x181451482330702 0x1ac2fa84950fb6) (w 0x181c11f80c5004a 0x17bc00285fd006e 0x2740bc8438806f 0x1ae11f83810a06)) (q (w 0x1ac24a80270975 0x17d4514807711ca 0x17c409c8a05004a 0xdc22f8429000a) (w 0x1c30185ef002e 0x27445189b8804f 0x1c2c0f680ab0992 0x101415a818d0e12))) (q (q (w 0x1ae189823f0fea 0x56c40883a5130d 0xedc351831300d6 0x17dc01285f50fb6) (w 0x9c30284e70a86 0x17bc2f885ff047e 0x5c01b845f0852 0x5c4c18606802f)) (q (w 0x1ebc00bc005006e 0x3c42064027800a 0x9e0138606806f 0xf7c0028037002d) (w 0xd140364037800a 0x21a435983d505d6 0xefc35e835d06c2 0x28430280f1081a)))) (q (q (q (w 0x17fc01b85f7140a 0x9c00280170be2 0x1ae35e8004806f 0x1c3018a290275) (w 0x19144ad406d800a 0x17fc14582930aae 0x2844ad40778be2 0x17d401285f7018b)) (q (w 0x1b4302863900ee 0x13c03582cb0592 0xcd44f9859106f6 0x1401b83210676) (w 0xcd42454037804e 0x11642e981c70d7a 0x180c00280170be6 0x164201bc037000e))) (q (q (w 0x3c4206833b12b6 0x5c01b85f70142 0x13c497406b800a 0x3c4206833b0b22) (w 0x9c01285f5006e 0xde0358005002e 0x1b74035c09d1349 0x2684183808b00db)) (q (w 0xdc1c680050bfe 0x125434b40778bea 0x11e40e384b904ea 0x82c3dd872d03f2) (w 0x1dc30284e709ee 0x1400b85af01e2 0xdc01d838d004e 0x52c25e4077800e))))) (q (q (q (q (w 0x11e40fc81c900be 0x256c39687bb0b22 0x139c27b820b01e2 0x34c2fb86050142) (w 0xec03b80250766 0x16bc0138037071a 0x160028017000e 0x1e05086331281)) (q (w 0x151200bc28106a1 0x27140ac4025823e 0x10f2013c923007a 0x78a01bc49f08b6) (w 0xee0cf81cb0f02 0x196a03bc75d0009 0x7342ee84d5139a 0x16f44ce84fa819b))) (q (q (w 0x33446381c704ea 0x1b0404e884081a7 0x24432f8177021e 0x135432d40e1860e) (w 0xebc1da89f101c2 0x8dc32380d3071a 0x33446381c704ea 0x246c32e40d389ae)) (q (w 0x42626e800481c3 0x1c1208ac2f30e95 0x16f43ae8005053a 0xf842ba41338416) (w 0xea416d413b87ae 0x56e04c88828297 0x13bc0e98243040d 0x5e61ce865482ef)))) (q (q (q (w 0x10120c0c4d70b11 0x75451c41f9831a 0x19943958654840b 0x8ce3bb8676840f) (w 0x924126848d0631 0x2b40a0426b84d6 0x26404e81bb031e 0x49439088ab0486)) (q (w 0x4a431381928377 0x62e122818b0932 0x5220c9c1c30c89 0xd0400d82ed013a) (w 0x2d420080bb0686 0x22c3b1862b0ef2 0x1c320a4c0df073a 0x9f646d82290746))) (q (q (w 0x166a145c9ab069d 0xa3632385dd11de 0xa4e333872b0cad 0x193214ac28911f9) (w 0x102a14ec65d0e56 0x1d7a157c8390a46 0x136400242298452 0xad626f82068563)) (q (w 0x196a15cca010cb1 0x14c39e41818302 0xb361c78672858b 0x183216bc2210a7d) (w 0x1216dc6130eee 0x1ddc340405b80b6 0x1284159843e85d7 0x146449e892485db))))))) (q (q (q (q (q (q (w 0x23c04182a50556 0x12041c9290eea 0x1d940a942a589a6 0xaae10e870482a7) (w 0x7b2179c3c10dbd 0x81614181e9040a 0x17aa182c2910bb5 0xc662ea830d8446)) (q (w 0x196218fc2230c1d 0xc4c36a432b9406 0xd3e46e82a4866f 0x2ec1a982c30801) (w 0x37c1a78655073a 0xd3e1528089099a 0x13341a788db0599 0xd3e26882a5039a))) (q (q (w 0x196a1aac0891251 0x8e4192435987be 0x2fe1f480be864b 0x121adc1f10b81) (w 0x23cc2a541f183e2 0x95c4ee83d901a2 0x17ac50d86d881a3 0x5221aec5ed09ae)) (q (w 0xd742ed85e50bae 0xdc0cc802686bb 0x9e44a896712a2 0x17b41afc49f1041) (w 0xd9444385e286cb 0x17a41b785dd004e 0x17b41ae85df069e 0x9e1ae85df01a2)))) (q (q (q (w 0x176c39586230bb9 0x1da2013c5ed004e 0x24426384c50832 0x26e04d853081a3) (w 0x17a21aec72b0d71 0xcd437d4365869e 0xdce1f8886e86d3 0xdd634884d70c9d)) (q (w 0xdde154844d13c5 0xdee06e80890431 0x1208bc1170009 0x137c00242318462) (w 0x7be0f7800486fb 0x7da08dc11b0009 0x65400241f783ae 0xe162cf8004832b))) (q (q (w 0x25e21c4c5c10009 0x25bc00241d783ae 0x6de0db8004871f 0x1215ac2b50009) (w 0xd6c002432b8656 0x1cbc4df8630800b 0xd6e06e823f0e12 0x6e00d80190ecd)) (q (w 0x20221c9c34f0ca5 0x7040af89b300ee 0x57e1ee85b9105a 0x7ea1cfc2510c19) (w 0x19720afc13502be 0x2740204037806e 0x166c06d828c8083 0x3c406982b083f7))))) (q (q (q (q (w 0x196c14b86f2851b 0x7d40c683131146 0x92439085030d46 0x197c0e38275046e) (w 0x139c32386250b7a 0x854105809101e2 0xa3410386ad044e 0x9444bf41f58c8e)) (q (w 0x1ab410581f50526 0x16f41c7864701e2 0x140c19b86a283eb 0xea4103422789ce) (w 0x11aa19bc647051a 0xd4c2648567011e 0xb3c08a893b079e 0x89c1a087aa871f))) (q (q (w 0x189432f83f5071e 0x140c3518313066e 0xa3410384e70c8e 0x9d40e581fa871f) (w 0x7d4078838f046e 0x139c19b84f70416 0xb220fac28d040e 0xa4a0fdc66f0c72)) (q (w 0x19720fac1f50f5e 0x1b5201dc1730076 0x13c05841739146 0x4ca146c59b0163) (w 0x3c413b8279049a 0x236c33242c9838e 0x7bc0e680d3066f 0x34e07885dd0592)))) (q (q (q (w 0x4d40e680cd066d 0x59410240cd81a6 0xe3e267865a8593 0xe3a1ddc08903e1) (w 0x7341dd838f92a6 0xeee0f985dd03e2 0xe3a082c08d0209 0xa321c7c1cd0112)) (q (w 0x37c0a983b101da 0x236c33281b10cb2 0xeec0e381cd0b7a 0x2241c785dd08ce) (w 0x6c646e866482a7 0x1da146c0990a3d 0x84416b40238046 0xdfc022851e85af))) (q (q (w 0x95c1718630808b 0x494003894e871f 0x191c09c864c800f 0x5ae0b584208273) (w 0x195c2dc87f11059 0xeee1f385088763 0xdf426b88dd0c39 0x224417b8482877b)) (q (w 0x27ba17bc21d09ee 0x1774270844f006e 0xa061408942806f 0x2d41098225035d) (w 0x22406c81cd03ba 0x189432f80d90386 0x6bc0998274835f 0x1dc0cd41af84a2)))))) (q (q (q (q (q (w 0x71c2de81af03de 0x125430787cf0252 0x4a624f865d094e 0x66e0e684d5066d) (w 0x4a6094865b0212 0x6be47b83eb0ae9 0xcde28784bb05fe 0x4ca0d7c339035d)) (q (w 0x9dc13a814d0372 0x15fa099c1c701b2 0xb0c48280b90c8a 0x20fc010887d0576) (w 0x18942298413043e 0x6bc25c847909fa 0xefc1ff83b90b36 0x119432d414d8a1e))) (q (q (w 0x19740d78133029a 0xee42cd833708be 0x1964128850f077e 0x4d40e3812901a6) (w 0x22dc13841298c1e 0x1912099c4e112ae 0x1e5c1918557003a 0x19741c8844b0f1e)) (q (w 0xcac158845b0cca 0xfd42ee86250cbe 0x740e68132803b 0xefc1ff86bb07fa) (w 0x12ec12880df0a1e 0x744628658803b 0xee42cd401d84a2 0x4ea099c3bf035e)))) (q (q (q (w 0x143c0998659066a 0x16f401d413384a2 0x4cc00e403b8bba 0x134093401d8076) (w 0x1f4c06c859b1016 0x196c0cd807704ea 0x27404c82510fca 0x197401b8125129e)) (q (w 0x7424a849f094e 0x16f409485dd0076 0xa9200ec60f0c4a 0x7433184cd0362) (w 0xde07881b6803b 0xee246811b084d 0x1e050844f000d 0x8c0da805d00dd))) (q (q (w 0x1b8a011c0ed00ee 0x37427b8411143e 0x13c42eb85e5061a 0x18c411d824109ce) (w 0xd7427883cd061a 0x17604d8262809b 0x25a40d4867b0b1d 0x1742f688bf0662)) (q (w 0x98c04f823707a2 0x175c2f280dd0446 0xd7423485df068e 0x1be062858e80bb) (w 0x1a8c24a8237055e 0x1742ea802710d2 0x1761ae84690bbe 0x2d414280d902e9))))) (q (q (q (q (w 0x28c47a85d48137 0xdbc142809b0662 0x26c044837c8137 0xf7c3e483df012e) (w 0x225415489e08137 0x143c24a849f0bc6 0x1741df804d0bda 0xc6406e8263046e)) (q (w 0x175404d85dd09ae 0x1f6c0fc81ec809b 0x8ac1e68839046e 0x804105805d00de) (w 0x17741bb835d0142 0x27e02680270136 0xe341df88b900dd 0x139c27b89dd00ba))) (q (q (w 0x17741ae8027013e 0x13602682570136 0x1e0c41887e30a31 0x216c0b889110fea) (w 0xe8439684f70ee6 0xe8c06f84690fee 0x9c27385d70bca 0x205a013c04d0bbe)) (q (w 0x13a420080750616 0x1be1d1805d89ee 0x9c2ea80e90632 0x13c402685df0bae) (w 0x9c26b85ea804f 0x9c26885e8804f 0x1360488984804f 0x42426a86ab0bd5)))) (q (q (q (w 0xd6a03ac0270bb6 0xe204dc0dd07a2 0xe62bc84cb0626 0x27e40a81830bcd) (w 0x1b02051c4990fb5 0x244a018c7210062 0xe6c10e80d712e6 0x49e15183ee8237)) (q (w 0xd92094c17105f5 0xcf2099c07512ce 0x149409dc08f1426 0x21920a6c999130a) (w 0x7f41a880af0682 0x21ec41a85250276 0x64369413b8826 0xfba05bc351016e))) (q (q (w 0x4420bac2cb0612 0x1c642bb411186c6 0x13241a184850562 0x1db4035877d074e) (w 0x17ac18285d70116 0x1d42f081331136 0xca013c0270bb6 0x1bd2019c6fd0116)) (q (w 0x1cac0fa4075876a 0x265a0c1c34b0267 0x264a0cdc0f10766 0x117c17641a9871a) (w 0x9d411b81e7023a 0xfd436881cd0fb2 0x9c2e581c704ae 0x66c18a86530eee)))))))) (q (q (q (q (q (q (q (w 0x9340ce41af936a 0x71c0d784a9025e 0x66c3298777004e 0x29c060419d936a) (w 0x1f6403088bd01aa 0xf6c1708275045e 0x1b4418a8061838e 0x9c2e5825707ea)) (q (w 0x26d40cd86530eee 0x264c1c686dc814f 0x8dc0f3812b060e 0x1b440ce8687014e) (w 0x1a340e6825707ea 0x194c048831507b6 0x24d2053c4cd0336 0x193c04486c50e32))) (q (q (w 0x104c1c182830132 0x66c31186570316 0x3060e680a708a6 0x304360823700c1) (w 0x306078819b0b72 0xddc154897d0525 0x114c0cd80c103ea 0x3c403040c1814e)) (q (w 0x1b0404b836c80c3 0x4e41598061046e 0xf8c2dc80c10c9a 0x273401340618336) (w 0x192a030c1cd00c2 0x1860cd806109aa 0x76431a80670501 0x19e14880d1021e)))) (q (q (q (w 0x19c33c81a900d9 0x7340ee818f00d6 0x135407883db0122 0x1860308183060e) (w 0x1d4c2a484a10f99 0x29c26a8061088a 0x20940a9866280c3 0x1b605885a480d7)) (q (w 0x1844d783df12da 0x13ea035c4cd00d6 0x29e1da848f118e 0x19e2060c8d11219) (w 0x13542b040d593d2 0x2c009800f0522 0x43e1c683af06a6 0x3407e805502a1))) (q (q (w 0x9d44ab82490012 0x22e425684af04f2 0x43c37884fb081a 0x82c07f80f107be) (w 0x18435680910ea2 0x3040c1806b09c2 0x135c0358061014e 0x24ba030c2b100ab)) (q (w 0x11429e406b80a6 0x1fd404d40458506 0x26e11f80dd0f06 0x198a053c4cd0c35) (w 0x21ec03340c1899a 0xe0c14882dd0ea2 0xfba033c1cd0826 0xe2a07ec02d006a))))) (q (q (q (q (w 0x73436280610436 0x8e4022410f8562 0x2742894045847a 0xb4096412b8132) (w 0x14bc095878704da 0x5e2016c9b70a4e 0x734016412d8746 0x12c32280b2805b)) (q (w 0x4e605d80b50742 0x199a0a9c1bf146d 0x5540134179803a 0x60e0e3802682ab) (w 0xff20cdc8730b51 0x9a0cec3990f3e 0xfc41c341a988ce 0x14624f8050835f))) (q (q (w 0x3d20bfc1c102fd 0xac131837b030a 0x86c05d80b504ce 0xb3c1e7402b8112) (w 0x6c60ff805a81eb 0x172a0dac2470ad9 0x6d62b681b5099a 0x37c0dbc0890271)) (q (w 0x22c449805a8373 0x71e26b856c837f 0xa1c1b580971161 0xb7c16c82e513e2) (w 0xfd40e38379036a 0x23042b541d989c2 0x158c0ec858700c2 0x162a0e3c56d038e)))) (q (q (q (w 0x15b417281c7099a 0x71e0da82df05b2 0xdd20ecc72b05a5 0x440da41f58e56) (w 0x51622b8144836b 0x208a0fcc46d0995 0x11bc38941fd88a6 0x8ee2368578843f)) (q (w 0x5d204fc187013d 0x23c00d417588a6 0x23e0de80268037 0x9a08bc117004d) (w 0x117c013418788ca 0x7ce0f98026837b 0x9a0f7c1ef004d 0x6cc01341c98392))) (q (q (w 0x4be09780268367 0x9a08cc119004d 0x544013414f829e 0x4d609a851a804f) (w 0xac20a8c46f032d 0x1aac0cbc56d038e 0x71e26d81090ac6 0x158209ac1990269)) (q (w 0xa1c21d419988a6 0x6f42b8849f0ba2 0x93646e8196848f 0x158a133c63d054a) (w 0x25c05d87c90116 0x1dc2136c0b907be 0xa9c2aa4277902a 0x1b3c29e88790692)))))) (q (q (q (q (q (w 0x204420985950ac6 0x16041b784951142 0x91c47084b9071a 0xba413d84fd0cf6) (w 0x5f413381990ac2 0xcec01f80ef00e6 0x13c402780150392 0x9b40298109032e)) (q (w 0x1a3c13b4199849a 0x15c427387090196 0x65c174856b0332 0x14c0848561009e) (w 0x162065c24d04da 0x103413c80730606 0x93406581ef01e6 0x540e4833b007e))) (q (q (w 0xf7c1368053009e 0x1db40e3856080b3 0x52065c1970752 0x37406d856b0956) (w 0x164065856306de 0x1660be84b8802b 0x158a079c9d303d9 0x5f612680cb06fa)) (q (w 0x22410d89b10055 0x1a440cbc0dd0057 0x7bc13841998c7e 0x23c0d98162838f) (w 0x35e1cd80d68367 0x2843ba842b0f0d 0x1b344f54247898a 0xd7c308424d87ea)))) (q (q (q (w 0x9b611b815884cf 0x63a13bc4590285 0x151a00fc021003e 0x25a442e402182ba) (w 0x259213dc1a50536 0x28a142c11d024a 0x6bc33540a38482 0x145a0d7c6750c22)) (q (w 0x15f406c89d7104e 0x8dc419849304ea 0x1254188819103aa 0x1ac44ec81eb03da) (w 0xac433941d5824a 0xa1e26a86688483 0x1924049878b020e 0x19cc308824109ae))) (q (q (w 0xa4e36386108483 0x6d6004800d0369 0x1eda14dc9d90c99 0x104c3c4883510f6) (w 0xaa44e8870e854b 0x6f40978994855f 0xace0928754825f 0x2c00780130029)) (q (w 0x183215dc3b5075e 0x4a442742d380c2 0x1e241a9834110f6 0x1cdc3d9841305ba) (w 0x13c404884d50c26 0x12f2094c44d0c12 0xb660c3848d011e 0x169c02780e50f61))))) (q (q (q (q (w 0xb2a072c3210676 0xa94194880d0222 0x1c9444687ef02de 0x18fc33f87e10ca2) (w 0xf7447188fe8223 0x3f415687a6854b 0x104c415887b069a 0x113430b87370c26)) (q (w 0xb86349865485bf 0x2794287831d0549 0x2512152c3dd06de 0x1c3c0f682a3012e) (w 0x5f2172c3dd024a 0x2e009800f0016 0x60c42482ff065e 0x3e24f89cf037a))) (q (q (w 0x2a009c3dd0f95 0xba62e683d90f82 0xba217dc36f01e2 0x4bc03b42e986de) (w 0x4be0f7818304f2 0x56a17fc6610561 0x1a440a442198432 0x672182c2830607)) (q (w 0xa0c39585bb0186 0xc2c45087e70b66 0x30e1cd840107fa 0xee0c3803b06e5) (w 0x13f418280e90185 0x1a0c27c40c385fe 0xe8c171805c833b 0x5ac4b4405d8c42)))) (q (q (q (w 0x193c01582b082d7 0x1952015c0e90c42 0x30c074802b00ba 0x185c0a4860c8057) (w 0x2da015c02b0c12 0xb5409d852d05ce 0x226443d847d029a 0xa5c1a484130f12)) (q (w 0x19cc08486690522 0x184422682930562 0x18a433686490cd6 0xaec27d402b8056) (w 0x1ea05bc3ed0922 0x129c00581630412 0x241c1f68075016e 0x5342d3407b922e))) (q (q (w 0x1f841c688350cf6 0x39416c81110cfe 0x6d41b9816507ba 0x67414182b10d12) (w 0xea05bc8c10056 0x45c047848d0216 0x88c0a580b68077 0x3400a408f816e)) (q (w 0x52a00ac0110012 0x23c0878207063e 0xac2047c02b0e56 0x6b205bc07b118e) (w 0x1e0c2a08803130a 0x1ce411e8969064a 0xdcc0b2838f01ba 0x16e401580b70caa))))))) (q (q (q (q (q (q (w 0xae04786210c9e 0x113401588870c8d 0xac2015c08f0c9a 0xb7a047c60d0252) (w 0x52c1d4820b0076 0x23c30e86ab06e6 0x16c430685c30c2a 0x7c1a9402b8056)) (q (w 0x23e311802a8077 0x5600a824b00f5 0xac12b872b0039 0x11344be402b811e) (w 0xac32686470552 0x185c0a4402b811e 0xa0c0c980b480f7 0x1834071805c811f))) (q (q (w 0x2de18f896a80bb 0x44004800d0195 0xa0c18186728187 0x17602e86548197) (w 0xaa061c0c30b71 0xccc14740e58152 0x3ac2cd81c90976 0x1cac32c8509077e)) (q (w 0x39401581bd093e 0x1844139860e81d7 0x81a075c0e501d6 0x3ac009810f0e86) (w 0x3ac00985c30056 0xd7c01540eb8056 0xc5c30840eb81d6 0x32e15880ca8217)))) (q (q (q (w 0x12dc0cf826d02c1 0xc2c3cf869f08f2 0xff43f38321077e 0xa0c27e80e905fa) (w 0xe6c07d81bd093e 0x32c15883570223 0xac14180eb00f6 0xac4085867280f7)) (q (w 0x81a03dc07b01d6 0x32e03d80eb0562 0xac278872b0221 0x32e03d85c30196) (w 0x6f406580510cb1 0xac1af802b00f6 0x11e439580b680f7 0x21ac00583350966))) (q (q (w 0x4c15882070212 0xac24f81bd139e 0x1ec007807b01d6 0x24c428c400f8056) (w 0x144323407b8a66 0xac0de800f01ca 0xae158805c801f 0x68a028c1bd00a1)) (q (w 0xa541a9405d8fba 0x13ac3ce40cb83be 0x284c3cb40e5842a 0x149c38e40eb904e) (w 0x42e417812b015a 0x3a088c91b0cd5 0xbd40fc411788b2 0x46c06b891303b6))))) (q (q (q (q (w 0x24fa06bc21d039a 0x4040ad411b864a 0x8e414181cd1156 0x49409f8019047a) (w 0x46a09dc1e3089e 0x8f411c815d129a 0x52c0b685c88297 0x49409f80190276)) (q (w 0x38432f844f03c6 0x3c11b84fd0e56 0x1fe400e413b9232 0x53611b872b0297) (w 0x214c1a9413b8276 0x7fc143415b8846 0x3c33981110562 0x1f5433541118cda))) (q (q (w 0x12fc2888159092a 0x13d41d281f882bb 0x6408d416389ee 0xbdc1428277027e) (w 0xc942b9800f0cd2 0x284c1a841938cda 0x11414880030686 0x64c33689690506)) (q (w 0x4ec08883f102ba 0x4ec32c800f046e 0x186442987288007 0x5740c980030846) (w 0xfc411b8111001e 0x3c22c813b0cb2 0xa1409f40038e56 0x1a3c27a866902de)))) (q (q (q (w 0x1cac32c83f102ba 0xc0888221001e 0x1cac32c86230c22 0xe11b813b022e) (w 0x135408d82ab040d 0x131c32d8019121e 0x10c43f2813f005e 0xa740f181250e1e)) (q (w 0xf944628495093e 0xa0c11b89170cbe 0x245c00e4019801e 0x1cac00c802f8e56) (w 0x81a00cc2370006 0x4fc26a816f016e 0xa743f281250cb6 0xf9446286d7092a))) (q (q (w 0x640b289170266 0x8dc001872b022e 0x584001c00f0186 0x394042837e8033) (w 0xe6c07d82830e42 0x68c0d7804589e2 0xf409a4085812a 0x2bc0f6403d92a2)) (q (w 0x50a05bc1e3024a 0x3dc1bf8205015e 0x19ac01e86690fea 0x99414187f9016e) (w 0x95c12082110cda 0x64001800f04c2 0x68c31186148033 0x1872054c0a9001e)))))) (q (q (q (q (q (w 0x3c02d84d504a2 0x2de01e805a815f 0x2a639580a9015d 0x3e2057c2510c29) (w 0x78c09280ad05de 0x2b405b80ae815b 0x3c00180a90e56 0x2b41288156815b)) (q (w 0x21407d815b040a 0x13f405484f10736 0x6400787f90006 0x2b60d182b0810b) (w 0x6404286230c21 0x740b086588033 0x6639580030032 0x98411081610481))) (q (q (w 0x64001800f04ae 0x7405487f8810b 0x5c427940a98e56 0x94c0a540b789ee) (w 0x21400c81650186 0x37413240198e56 0xb6c15840858006 0x2ba00ac01509aa)) (q (w 0x3c172802f0f96 0x21400e83dd0006 0x7e2001c0190e56 0xa00cc7571276) (w 0x2644594003822e 0x216141851f1426 0x2144b0869104f5 0x135407488271076)))) (q (q (q (w 0x172042c00f0006 0x3e6007823307e2 0x1cac007808500b6 0x13540d8865a810b) (w 0x21432e865f040e 0x1cac00782570482 0x2140a680a8810b 0x19cc11b80ac810b)) (q (w 0x3c042866b0222 0x61406b8020810b 0x3ec04a80e5008a 0x1161cd854d09e2) (w 0x130c26481d30031 0x3ec14181488033 0x57204ac4f10736 0x8e412c816307e2))) (q (q (w 0x2b630881a5046e 0xc440e989ab0031 0x2b4159876f03ce 0x189c092866d0506) (w 0x155200cc611034a 0x6414b88450692 0x188c092861104f6 0x254336866b0cb2)) (q (w 0xa0c001872b010a 0x13543444019801e 0x6608b8018810b 0x64007803d1235) (w 0x123c12f85ac812b 0x8dc1df800b026e 0x246c15885090776 0x35e24f819f07da))))) (q (q (q (q (w 0x25406b81bf0cfd 0x3c39580190006 0x16dc3bb82b0812b 0x2540708207007a) (w 0x3c39580190852 0x2a411b891a807b 0x90201ec019007a 0x64007803d06be)) (q (w 0x13f40228108807b 0x16c0078003007a 0xc00784fd008a 0xf2022c03d0e56) (w 0x4f40ba40958752 0xa4432883490886 0x18da054c2970342 0x1fec10e8777015a))) (q (q (w 0xc0d0803d0c46 0x6421484fd035e 0x114007872b0cb2 0x19a404a80a8815b) (w 0x19640d780ad0212 0xf402286290cda 0xc00784fd0e56 0x3c22c80190852)) (q (w 0x135407c82b08033 0x9ec12e80ea807b 0x1a24348812505ca 0x640018283007a) (w 0xf600c8013001e 0x115400980850ced 0x3c00c803d089e 0xf40878206807b)))) (q (q (q (w 0x1b3413a403d8032 0xb9402e82370462 0x20b41fa8003033e 0x741ee80150c3a) (w 0x64061872b007a 0x4c344844f001e 0x3c01e801d002a 0xe18b80190e56)) (q (w 0x741728237005d 0x3c00c872b0006 0x54057802e802b 0x7200ac0190006) (w 0x6439580030026 0xc22c80148007 0x8dc1594003801e 0x3c284850d092a))) (q (q (w 0x193400184fd0fe2 0xabc32640158006 0xc00a8647001e 0x8dc10d8136802b) (w 0xac00780151236 0x56001864904ae 0x245a00cc9830c99 0x3c00a82e5046e)) (q (w 0x7b424a86a4803b 0x7432380a113b2 0x3c00a8003024a 0x116400a80030032) (w 0x1fc402e4015801e 0x1f4c2cc401989fa 0x105c0ea810b0d6a 0xec400c805b0462))))))))) (q (q (q (q (q (q (q (q (w 0x188406184fd06ae 0xc00a860d089e 0x247a00ec00f024a 0x2844a089d904a2) (w 0x113c092801d0c8e 0x3c00a860d0c9a 0xe7a00ec0030c92 0x127c2858003002a)) (q (w 0x704138401d803a 0xec40af8231046e 0x13f4270801905ca 0x193422780150c1a) (w 0xa6a00cc00f0006 0x191c050894101e6 0x193422781250032 0x3e001801d001e))) (q (q (w 0x3c24f82511189 0xc00a860d003a 0x21fc10c88b28007 0x118a007c0e9039a) (w 0x88c0374015809e 0x1c14106800e8033 0xa007c0e90386 0xae363801d86fa)) (q (w 0x44004800d02f9 0x360cc861c8013 0x1842008c0e30031 0x9f430e40198056) (w 0xc26b80190056 0x135c00640198c46 0xae03183d0801b 0xaa00cc0190039)))) (q (q (q (w 0x33c152401d8f06 0x4e00982e91412 0x195a00cc0030032 0x44c040402f873a) (w 0x216c14085291062 0x6e021801b0792 0xffc19182c3002d 0x24244f4802c802f)) (q (w 0xd9c38282a30036 0x25c1cc88a7077e 0x24405d804b0d42 0x6c1fc80168037) (w 0xbc35486dc802f 0x10c1cc80170d2a 0x2241bc80bb0096 0x5e1fa801909c2))) (q (q (w 0x195c3278621036d 0x1bba00bc019002e 0x141a00dc47308de 0x5a017c50104b6) (w 0xa4213401781be 0xa6246811902fe 0x1aac065848909f1 0x11143a9839d0126)) (q (w 0x18ac20d8678807b 0xea022c2830292 0x105c26a802d025a 0x10a40448769008a) (w 0x5c0e68283007a 0x1c0c26a86548077 0x5c01d86570b9e 0xc44d340178032))))) (q (q (q (q (w 0xc6493823f026e 0x52406a84d501f5 0xee00b827f073a 0xa2407f818712f5) (w 0xb7432081e10cfa 0xe74375403d8122 0x19141164045899a 0x18e1d1869880bb)) (q (w 0x1344096406f808a 0x19a2022c04500de 0x4c34d406f8eee 0x27d42ec800a810b) (w 0x22a434d409386d2 0x1a641d486530026 0x11433883df0126 0x1a62009c38d069e))) (q (q (w 0xdbc32983a9007a 0x19c410d82c50026 0x24a009c34f008a 0x39c467404587be) (w 0x13440968648812b 0xe6c30e40a9899a 0x7cc27240ad8c22 0xe6c03740af8352)) (q (w 0x2b426780af05c2 0x4c26680a90696 0x19241d482cc80df 0x1bc1b884cd025a) (w 0x92441c806c80df 0x22409880090de2 0x4c30d838d039a 0x1bc338806300de)))) (q (q (q (w 0xea417d865280c7 0x186c03180610d32 0x4e2009c34f0026 0x22406f863b0d1a) (w 0x18c311869a80c7 0x1b1c30d40638ce2 0x24124406380c6 0x1be004807680db)) (q (w 0x1f1203bc0090f75 0x241c440a98012 0x2be004826a815b 0x12061c00906e5) (w 0x240ca40058012 0xde00480368197 0x54a011c0090045 0x2409740cf8012))) (q (q (w 0x2600481b281ab 0x186a06bc8dd0d31 0x8a2070c06305f6 0x186c03086990026) (w 0x384329809100c6 0x38e398865281c3 0xf626d803d0ca5 0x18c04288a901c1)) (q (w 0xf434c80e300c7 0xf6070821b0026 0x194c37680630d31 0x4c01e867d0eda) (w 0xf61d980448027 0x4e00982c501c1 0x116090809f0285 0x18e32481d702f5)))))) (q (q (q (q (q (w 0x195a009c34f0025 0x22c4338408585d6 0x28406b861b00c2 0x198c3ad80130cc6) (w 0x87c43440138026 0x1a64030861a813f 0x4e1a7801281af 0x3861e083c5053d)) (q (w 0x38e14180df0271 0x33a072c2830371 0x2a4117823500da 0x1bbc03086168153) (w 0x11cc23786950d22 0x39e030860e819f 0xc64d180990061 0x1992075c2d30ca9))) (q (q (w 0x39433940e781ce 0x1e42ce40f389ae 0x37c30840798b26 0x47401f870b0176) (w 0x1e40e4814f02aa 0x7340c780ff0162 0x5c32e4079837a 0x191a07cc0130cd6)) (q (w 0x3ee0098649002e 0x4c2ce80170b35 0x18c1c686f08223 0x135441c866900da) (w 0x3ec04880e30ce6 0x7dc03c40638416 0x1ab4058811100c6 0x3cc07c80fb0122)))) (q (q (q (w 0x34a031c01309c2 0x43c332407985f6 0x18c03c800c81e7 0x1544608614801b) (w 0x49a07cc6890c9a 0x19fc013836d007e 0x1c840148097023a 0x9d411b806d03d2)) (q (w 0x1d441ef820b01fe 0x15407586cd0d5a 0xfd400982570306 0x107a013c1bd039a) (w 0x1cdc309835301a2 0x2fc004402981d6 0xbb40a782bb0016 0x1354014870b023a))) (q (q (w 0x9c0de81cd00ea 0x63c07f87050416 0x4740e4814e8013 0x1874026870b0b4e) (w 0x63c07f80090caa 0x22401381bd039a 0x3407c802703ee 0x18c00984e101e6)) (q (w 0x1a2c00c865c8013 0x4c00c8a1c8017 0x187a006c25702f2 0x4c00c8027832e) (w 0x1340cb860e809b 0xec333400d801a 0x4c00186570cea 0x9a006c283001a))))) (q (q (q (q (w 0x3cc00c869d00aa 0xa0c004800d0026 0x1c8c10580288013 0x3607587370122) (w 0x33c33684d7002d 0x2432f86910032 0x136c30540098026 0x276a00bc01309ae)) (q (w 0x4c02a86ad0436 0x9e00984d50b9e 0x70c00f80c906a5 0x232c229802d0d5a) (w 0x9c32a80910026 0x5e0048063002e 0x248a013c4d50b8d 0x196c3e582b70636))) (q (q (w 0x1992013c0270032 0x9c014c69d0032 0x4c005801308a6 0x1a4426a8678804f) (w 0x242298027002e 0x14d2004c9030026 0x234055820102d2 0x1c6c4e481230102)) (q (w 0x1e640838893028a 0x9fc3ca89c70cd2 0x4c22c83f700a6 0x3200bc4d50012) (w 0x73402a81050062 0x135c26a801304fe 0x4c27e80cf08b2 0x19ca006c009002e)))) (q (q (q (w 0x9e00680090f2a 0xbec10586ad0ca9 0xc430e86cd00ee 0x13844d981cd020a) (w 0x9c1fa86910026 0x2413f800d0cca 0x5c014400d8026 0x21200bc013001a)) (q (w 0x4c00c84d509ae 0x34014801701e6 0x22006c0090026 0x2646e800d06aa) (w 0x183a006c0cd0c1d 0x19d200bc61f0032 0x2ba013c6590032 0x191438c8669030e))) (q (q (w 0x20e429d823703d2 0x82c11282130152 0x22405881dd0b3a 0x19cc3088283039a) (w 0x62c27e842901ca 0x4c00481cd089a 0x10c40f288b0805b 0x11bc238866d0a06)) (q (w 0x24226802d08e6 0x2bc13c402d8026 0x19fc105818704ea 0x1b3432a80670d5a) (w 0x1134214805500f2 0x60c1fa84fd0026 0x24a018c02d0012 0x3aa01dc36f0766))))))) (q (q (q (q (q (q (w 0x4c1ef803b0252 0xb400680310c3a 0x21444e0400d8012 0x147c0768275046e) (w 0x73438280990416 0x10c02586950c86 0x25405a80bb0b52 0x18433a808901be)) (q (w 0x5c0bc81830032 0x4c004800d0052 0x3d4017400d91ba 0xb1c153842d065a) (w 0x23c418801f0596 0x14ec441855b0aba 0x5b41068975001e 0x1c1439382830fea))) (q (q (w 0x7340c5823f031e 0x4c4c2801b089a 0x3e0448009001a 0x7e32f80190d29) (w 0x4c006800f032e 0x189400c8642801b 0x36009800f001a 0x542007c3770025)) (q (w 0x1e8c0c483451086 0x239c12387750d66 0x24b4154844d0142 0x34452800f0026) (w 0x279c0dd400d8012 0x1e32007c013024a 0x3a016c1011446 0x3e009844d04fe)))) (q (q (q (w 0x6400b80611431 0x8200bc01302f2 0x4c0d181e30c4e 0x14c00b80290f86) (w 0x7c226802d0f2e 0x7c0cb8013001e 0x4c13f8009001e 0x3428a8089001a)) (q (w 0x1adc05a40098012 0x3e0738658801b 0x196a009c0eb0c91 0x3aa00bc6810032) (w 0xae4007872b09ae 0xb600186568043 0xbe32c80d30c1d 0x196a018c72b0c91))) (q (q (w 0x17c15d404388a6 0x1560048108809b 0x278449682f302a1 0x11341548203047a) (w 0x26a02fc0a1084a 0x24158406384fe 0xde004803680cf 0x9a203ac44d0149)) (q (w 0x78c02289e702ce 0x14c22c81250896 0x2840638932808b 0xbc408a880c80ef) (w 0x139c39680b70476 0x14c03b407988b2 0x13cc4b184f68103 0x2264c586dc810b))))) (q (q (q (q (w 0x8c2046c00903e1 0x241be408f8012 0x1be004806e8123 0xe1202dc00900b5) (w 0x2405640938012 0x25e00481a6812b 0x12052c0090569 0x2406540058012)) (q (w 0x8e00480228153 0x71a055c00903dd 0x2406a40ad8012 0x26004810a815f) (w 0xe2046c08d006d 0x1a416b84110d0a 0x74c004828a8073 0x260f381ed0992))) (q (q (w 0x14f40fc855d01e9 0x194a034c3b709e6 0x6c04d40b184aa 0x2ac01b40bf8506) (w 0x1f6c2378226818f 0x1ae03580448193 0xcec41c802312d9 0x262c1d281728047)) (q (w 0x47c24d85850112 0x59c00440898246 0x2240a181410e5e 0x14c0fd87db0d46) (w 0x198a004c7db08de 0x204403440898a2a 0x1b5404f4069874a 0x1e204fc3a5072a)))) (q (q (q (w 0x1a8a03cc2cf074a 0xe627383b70072 0x15ec16a83950109 0x32e1668698810b) (w 0x194a04cc0990c01 0x9c33840cd805a 0x198c0018666819f 0x15044ef804681a3)) (q (w 0x14ec28e809d0c8a 0x6c0b4820f0ec2 0x8fc38482630e5e 0x2e400086448037) (w 0x26fc00a853b07a2 0x1c240b487f50e5e 0x611f8263041e 0xe84043805d0165))) (q (q (w 0x56071807f01c6 0xa0c05f80df0c2e 0x19b40318000808f 0x11c338861101ba) (w 0x37400d40018506 0x1a4400a40478506 0x17614184d701be 0x193c31080df0029)) (q (w 0x11b400a405d80ba 0xe8c06f82830e5a 0x244324401580ba 0x9142024015802a) (w 0x5da02ec6a310d2 0x14f42ab8217017a 0x36c4ad802b0c8a 0x11424c88790f8e)))))) (q (q (q (q (q (w 0x4943f281030826 0xab4029845503f6 0xae22a84131002 0xa0c09688710291) (w 0x11600a80670696 0x9bc29d80d90e29 0x60c0648237048a 0x82c115888d0682)) (q (w 0x1d141d487ab1026 0x19a433982970116 0x2ac022866d0c52 0x19c02a8001002a) (w 0x18e02a805a8003 0x147c20e80250a79 0x8ac44684f30992 0x204c020888506a6))) (q (q (w 0x22c3a283a90f56 0x19b4314867309ce 0x154031866908aa 0xa643948618804b) (w 0x4033802480c7 0x1db43294001802a 0x1a6433e83a30122 0x19c00080550ce2)) (q (w 0x135c30e4001869e 0x64414181aa802b 0x1540c0867e804b 0x40488030813b) (w 0x1244074001808a 0x37400680bb0036 0xd6401d864b0116 0x8fc33c862d0fea)))) (q (q (q (w 0x196c00080610c26 0x3602a867f00aa 0x3600683570139 0x404d82fb0c25) (w 0x6e02a86790c5a 0x28c18980690071 0xfd411f88550dde 0x427386790c5a)) (q (w 0x196c00d864b001a 0x1ac063403180aa 0x6c32580310c26 0x6e02a80010cb6) (w 0x2018c8a90019 0x2dc29f403985f6 0x9141218085013e 0x11640fd800900f2))) (q (q (w 0x192c07880af00a6 0x19dc01886130072 0x18b400083f50036 0x196c00684e70cf2) (w 0xd3c33e400980aa 0x712004c0550012 0x204055401b889e 0x184c0068009006e)) (q (w 0x2602a80010062 0xdbc174803d0d99 0x3600083f50026 0x15ec2c980db0b75) (w 0xe341d3848512da 0xa0c045876d0f66 0x4e02a83df0522 0x7f432887ef0f6d))))) (q (q (q (q (w 0xc84194824d071a 0x31c029880702ea 0x34148801300c2 0x2414180bf0002) (w 0x4e141801c801b 0x31c00ec3bd0c19 0x1b5443440318002 0xeac1cb80c9004a)) (q (w 0x24141800107ea 0x14f41bf89ec804b 0x202c3cb801300fe 0x206201cc0530506) (w 0xcec0e58023046e 0xe406d8599007b 0x1cb405b881308f2 0xf7c00e82fb004a))) (q (q (w 0xc402981fb09ce 0x7600680bf0002 0x7432782fb0c2d 0x2200ec0bf0002) (w 0x114c006801d1136 0x3cc000400d8012 0xc7c318401d801a 0x3400e860f047e)) (q (w 0x36c01e859a803b 0x11e402e8039077e 0x9439680b71026 0xbc02981fb0056) (w 0x95c00784e70086 0x2400083f5003a 0x154006865f0c4a 0x25b40268070801b)))) (q (q (q (w 0x272c19d81c901de 0x2ec1ef84cd007e 0xec06e86530116 0xfd406584cd07be) (w 0xec12a8392801f 0x34065800f07be 0x184053800107ea 0x41fa800d0196)) (q (w 0x41fa80cb0182 0x76454800f801a 0x50c28b81250a9d 0x1b2012c28301ee) (w 0x194a015c2370592 0x7430d82fb1136 0x3c00680090002 0x234307401d869e))) (q (q (w 0x34331800f1152 0x11da006c01d0002 0x13fc0f582a113c2 0x91412184c9098a) (w 0x24101877506c2 0xbe2007c00d0142 0x155c02b847b0756 0xcec0e480ef00e6)) (q (w 0xaf415f859300f6 0x18e41bb895b0096 0x1dc01f8475001e 0x54007c0a110ea) (w 0x402385c30c2e 0xa0c004800d06ae 0x11c4ed401d8156 0x7602a80ab003a)))))))) (q (q (q (q (q (q (w 0xd5c1fa80210149 0x340078000805f 0x11c30b86090012 0xdc4ed8001006e) (w 0xbc02a80470002 0x34000801d008e 0xfd408780ca801f 0x7645483570002)) (q (w 0x3c02380c70c35 0x43428b400f8002 0x126c202857d08fe 0x63426381d3043e) (w 0x21d40f6830f006a 0x80c1c086bf11f6 0x28400d823f0fea 0x34004845503b2))) (q (q (w 0x8a004c00f1152 0x169c12783bf0056 0x1c494895b010e 0x3ac01080150142) (w 0xd5c1fa81f503b2 0x3400780010e56 0x20400640078012 0x74003c00f000e)) (q (w 0x24540064009801a 0x105425080588037 0xcec0e5896d075a 0x6c1df80c50b4a) (w 0x3c4044868700c2 0x3c00080090c36 0x154003800d06ae 0x128c02c886c8037)))) (q (q (q (w 0xcec0e5883900de 0x169200ec05501e2 0x6c11b801d12b6 0x3c1ab80890d0e) (w 0x186c030800d0142 0x600080070012 0x34000872b0ca5 0xca000c34f000e)) (q (w 0x4403a40078522 0x2740008055002e 0xa0c33e86810032 0xa2004c00100aa) (w 0x3e000800d80ce 0x3c00bc05f00e9 0x1a62007c0010506 0x217a007c00f00ce))) (q (q (w 0x37439c801302d6 0x242098447003e 0x149a009c001001e 0x12c05a80970256) (w 0xa4406e88370116 0x4c2248091019a 0x400484130506 0x414180168027)) (q (w 0xf1440b40178026 0xf0443c829e8037 0x112420988170036 0x22fc1d6401b8002) (w 0x19c4000869b0cf6 0x3340a382370036 0x2844cc85a50f0a 0xa0c004800f0026))))) (q (q (q (q (w 0x1a004c001002e 0x24406686810b8e 0x1e14180550002 0x3600080110019) (w 0xa0c0068983004d 0x4004800b000e 0x25c02886768017 0x13243ba82c1057a)) (q (w 0x73c29581eb098e 0x275c03f84751006 0x37447a80b903a2 0x2c14180090142) (w 0x562003c055000e 0x219c1fe8237077e 0x1a1c03386990746 0x3a4003869b0012))) (q (q (w 0x260c343400b8002 0x2c338869b0012 0x1e1a78001000e 0x19c34e80a90335) (w 0x4003861f0156 0x1c063861e8013 0x400486750002 0x185419380e08013)) (q (w 0x54028894908d2 0x640bc82830c26 0x15400080070012 0x2e402780928017) (w 0x640bc80a101be 0x1682006c00100aa 0x2ac02888870152 0x3422980a100fa)))) (q (q (q (w 0x640bc800b0156 0x2e0008009000e 0x944061808f0159 0x1c30d80090306) (w 0x2844e580b8801b 0x3433180d901da 0x3630d80ab012a 0x33400480070016)) (q (w 0x14430a400b8002 0x15400389db110e 0x1c004801902f2 0x221c335400f8002) (w 0x154334826708a6 0x1c00c8179018e 0x2c00780010012 0x2ac3688094801f))) (q (q (w 0x24003800f0c36 0x1c006400b8016 0x24005834b0006 0xb41c94007869e) (w 0x33a004c0910002 0x1c02a800100b6 0x374146880e8017 0x22c03188f50082)) (q (w 0x1a0422a86430d2a 0x1540008009000e 0x36000869b0c3e 0x186a005c72b0015) (w 0x24400680030162 0x22006c34f000e 0x19f2007c00704aa 0x15404886810006)))))) (q (q (q (w 0x1cac02d40118002 0x1c00480010cea 0x2c004401380aa 0x2c16880048017) (w 0x3400380090026 0x50c07e8024800b 0x5d404c872b0602 0x14c00885c508ae)) (q (w 0x400380090d36 0x1942af400b80aa 0x5d416a85bb0016 0x14c4158349101a) (w 0x171434e869b08ae 0x1841fa82830d2a 0x1c0048011000a 0x2e00680550002))) (q (q (w 0x36c2d282510045 0x14c00283dd106e 0x244006800b0006 0xcfc0414013800e) (w 0x35c346801301a2 0xa0c008800b0006 0x1c0048091000a 0x14046800f0002)) (w 0x1a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1452 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4045⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1677 1) 37),(R Z2774 u56 56),Z4147⟩,⟨Z894,(R u101 Z1938 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z894⟩,⟨Z1129,(R u37 Z2287 37),Z3823,Z1129⟩⟩,⟨⟨(R u1 Z45 1),Z1515,(R (R Z2563 u58 58) u178 178),Z4081⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1761 u100 100),(R u120 Z2838 120),(R u27 (R u12 Z522 12) 27)⟩,⟨Z943,Z2011,Z3327,Z943⟩,⟨Z1187,(R u14 Z2344 14),Z3911,Z1187⟩⟩,⟨⟨(R u12 Z149 12),Z1562,(R (R Z2644 u113 113) u123 123),Z4100⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1828 36),(R u57 Z2924 57),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2070 57),Z3545,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2383,Z4001,(R u120 Z1223 120)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2682,Z4128⟩,⟨(R u14 Z791 14),(R u101 Z1895 101),Z3052,(R u14 Z791 14)⟩,⟨(R u85 Z1068 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3694,(R u85 Z1068 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2416,Z4026,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1487 85),Z2483,Z4065⟩,⟨(R u14 (R u12 Z471 12) 14),Z1712,(R u120 Z2790 120),Z4152⟩,⟨Z899,(R u37 Z1959 37),(R (R (R Z3258 u123 123) u125 125) u128 128),Z899⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3866,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u14 Z1519 14),Z2594,Z4085⟩,⟨(R u79 Z556 79),(R u36 Z1773 36),Z2851,(R u79 Z556 79)⟩,⟨(R u27 Z954 27),Z2026,Z3491,(R u27 Z954 27)⟩,⟨Z1196,(R u14 Z2348 14),Z3917,Z1196⟩⟩,⟨⟨(R u12 Z155 12),(R u79 Z1582 79),(R u36 Z2650 36),Z4115⟩,⟨(R u14 Z687 14),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2928 57),(R u14 Z687 14)⟩,⟨Z1022,Z2086,Z3609,Z1022⟩,⟨(R u120 Z1227 120),Z2390,Z4011,(R u120 Z1227 120)⟩⟩,⟨⟨Z397,Z1634,(R Z2697 u100 100),Z4133⟩,⟨(R u12 Z796 12),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R u12 Z796 12)⟩,⟨(R u21 Z1078 21),(R (R Z2219 u105 105) u123 123),Z3754,(R u21 Z1078 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u79 Z2421 79),Z4031,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1504,(R Z2487 u128 128),Z4070⟩,⟨(R u12 Z475 12),(R u36 Z1726 36),(R u120 Z2794 120),Z4158⟩,⟨Z904,(R u37 Z1970 37),(R (R Z3263 u123 123) u125 125),Z904⟩,⟨(R u21 Z1144 21),Z2332,Z3901,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1537,(R (R Z2616 u59 59) u179 179),Z4089⟩,⟨(R u12 Z576 12),Z1791,(R u120 Z2904 120),(R u12 Z576 12)⟩,⟨(R Z983 u91 91),Z2046,Z3500,(R Z983 u91 91)⟩,⟨Z1213,Z2366,Z3988,Z1213⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1589 79),(R u36 Z2657 36),Z4119⟩,⟨(R u79 Z759 79),(R u37 Z1878 37),(R u122 (R u121 Z2975 121) 122),(R u79 Z759 79)⟩,⟨Z1038,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3651,Z1038⟩,⟨(R u57 Z1245 57),(R Z2406 u15 15),Z4016,(R u57 Z1245 57)⟩⟩,⟨⟨Z404,(R Z1654 u128 128),(R u37 (R u21 Z2719 21) 37),Z4138⟩,⟨(R u79 Z813 79),(R u37 Z1908 37),Z3158,(R u79 Z813 79)⟩,⟨(R u21 Z1085 21),Z2252,Z3774,(R u21 Z1085 21)⟩,⟨Z1433,(R u79 Z2427 79),Z4036,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1511,Z2551,Z4074⟩,⟨(R u27 (R u12 Z515 12) 27),Z1732,Z2824,Z4165⟩,⟨Z922,(R u101 Z1987 101),Z3321,Z922⟩,⟨(R u85 Z1166 85),Z2340,Z3907,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1554 27),Z2639,Z4093⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1814 u100 100),(R (R u120 Z2909 120) u128 128),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z992,(R u120 Z2053 120),Z3519,Z992⟩,⟨(R u120 Z1218 120),(R Z2378 u78 78),Z3996,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1608,(R u36 Z2667 36),Z4124⟩,⟨Z777,(R u101 Z1890 101),(R u122 (R u121 Z2979 121) 122),Z777⟩,⟨(R u21 Z1049 21),Z2188,Z3666,(R u21 Z1049 21)⟩,⟨Z1305,(R u79 Z2412 79),Z4021,Z1305⟩⟩,⟨⟨(R u65 Z434 65),(R Z1658 u128 128),Z2753,Z4142⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1931 u166 166),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1110 85),(R (R Z2275 u76 76) u100 100),Z3816,(R u85 Z1110 85)⟩,⟨(R (R Z1444 u76 76) u91 91),Z2439,Z4041,(R (R Z1444 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1456 21),Z2472,Z4047⟩,⟨(R u12 Z463 12),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),Z4148⟩,⟨Z896,(R u101 Z1940 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z896⟩,⟨(R u21 Z1130 21),(R u37 Z2290 37),Z3824,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u14 Z1516 14),(R (R Z2565 u58 58) u178 178),Z4082⟩,⟨(R u27 Z528 27),Z1765,(R u120 Z2839 120),(R u27 Z528 27)⟩,⟨(R u27 Z944 27),(R u36 Z2016 36),Z3328,(R u27 Z944 27)⟩,⟨Z1188,(R u14 Z2345 14),Z3913,Z1188⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u27 Z1566 27),(R (R Z2646 u113 113) u123 123),Z4101⟩,⟨(R u14 Z674 14),(R u36 Z1831 36),(R u57 Z2925 57),(R u14 Z674 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2074 57),Z3546,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2385,Z4002,(R u120 Z1224 120)⟩⟩,⟨⟨Z353,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2684 120),Z4130⟩,⟨(R u14 Z793 14),(R u101 Z1896 101),(R u122 Z3093 122),(R u14 Z793 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2201,Z3703,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1335 u89 89),(R u79 Z2417 79),Z4027,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1500,(R Z2484 u128 128),Z4066⟩,⟨(R u14 (R u12 Z472 12) 14),(R u36 Z1723 36),(R u120 Z2791 120),Z4153⟩,⟨Z901,(R u37 Z1960 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z901⟩,⟨(R u21 Z1141 21),(R (R Z2325 u105 105) u125 125),Z3868,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1520 14),Z2610,Z4086⟩,⟨(R u12 Z566 12),(R u36 Z1774 36),Z2858,(R u12 Z566 12)⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),Z3495,(R u27 Z956 27)⟩,⟨Z1199,(R u14 Z2349 14),Z3982,Z1199⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1583,Z2651,Z4116⟩,⟨(R u14 Z689 14),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z689 14)⟩,⟨Z1033,Z2117,Z3613,Z1033⟩,⟨(R u120 Z1228 120),Z2394,Z4012,(R u120 Z1228 120)⟩⟩,⟨⟨Z401,Z1637,Z2700,Z4134⟩,⟨Z797,Z1905,(R u57 Z3112 57),Z797⟩,⟨(R u21 Z1080 21),(R (R Z2220 u105 105) u123 123),Z3755,(R u21 Z1080 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z4032,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u14 Z1506 14),(R u57 Z2490 57),Z4071⟩,⟨(R u14 Z478 14),(R u36 Z1727 36),Z2804,Z4159⟩,⟨Z906,(R u37 Z1972 37),Z3317,Z906⟩,⟨(R Z1154 u151 151),(R u14 Z2333 14),Z3903,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z103 1),Z1539,(R (R Z2618 u59 59) u179 179),Z4090⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1808,(R (R u120 Z2906 120) u128 128),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨(R Z988 u91 91),(R u120 Z2047 120),Z3501,(R Z988 u91 91)⟩,⟨(R u120 Z1215 120),Z2367,Z3989,(R u120 Z1215 120)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u79 Z1595 79),(R u36 Z2661 36),Z4121⟩,⟨(R u79 Z772 79),(R u37 Z1882 37),(R u122 (R u121 Z2976 121) 122),(R u79 Z772 79)⟩,⟨Z1040,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3661,Z1040⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2408 u15 15),Z4017,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z405,(R Z1655 u128 128),(R u37 (R u21 Z2720 21) 37),Z4139⟩,⟨Z823,(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z823⟩,⟨(R u85 Z1105 85),Z2255,Z3810,(R u85 Z1105 85)⟩,⟨Z1438,(R u79 Z2428 79),Z4037,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1512 14),Z2557,Z4076⟩,⟨(R u12 Z516 12),Z1737,(R Z2829 u56 56),Z4166⟩,⟨Z927,(R u101 Z1995 101),Z3322,Z927⟩,⟨(R u85 Z1170 85),Z2341,Z3908,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1557,(R (R Z2641 u113 113) u123 123),Z4097⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1819 36),(R (R u120 Z2910 120) u128 128),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z995,(R u120 Z2057 120),Z3521,Z995⟩,⟨Z1219,(R Z2380 u78 78),Z3997,Z1219⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1609,(R u120 Z2674 120),Z4125⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 Z1891 101),(R u122 (R u121 Z2980 121) 122),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,(R u21 Z1050 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z4023,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z437 65),Z1659,Z2770,Z4143⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R (R Z3208 u125 125) u128 128),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),Z2276,Z3817,(R u85 Z1111 85)⟩,⟨(R (R Z1445 u76 76) u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4042,(R (R Z1445 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1461 21),Z2476,Z4048⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),(R Z2777 u56 56),Z4149⟩,⟨Z897,(R u101 Z1941 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z897⟩,⟨(R u21 Z1131 21),(R u37 Z2291 37),Z3825,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1517 14),(R (R Z2567 u58 58) u178 178),Z4083⟩,⟨(R u27 Z532 27),(R u36 Z1770 36),(R u120 Z2840 120),(R u27 Z532 27)⟩,⟨(R u27 Z945 27),(R u36 Z2018 36),Z3384,(R u27 Z945 27)⟩,⟨Z1193,Z2346,Z3915,Z1193⟩⟩,⟨⟨(R u36 Z151 36),(R u27 Z1571 27),Z2647,Z4102⟩,⟨(R u14 Z683 14),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2926 57),(R u14 Z683 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2076 57),Z3551,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1225,Z2387,Z4004,Z1225⟩⟩,⟨⟨Z373,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z4131⟩,⟨(R u12 Z794 12),(R u101 Z1898 101),(R (R Z3103 u123 123) u128 128),(R u12 Z794 12)⟩,⟨Z1076,(R (R Z2217 u105 105) u123 123),Z3752,Z1076⟩,⟨(R u27 Z1358 27),(R u79 Z2418 79),Z4028,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1501,(R Z2485 u128 128),Z4068⟩,⟨(R u12 Z473 12),(R u36 Z1724 36),(R u120 Z2792 120),Z4156⟩,⟨Z902,(R u37 Z1961 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z902⟩,⟨(R u21 Z1142 21),Z2329,Z3899,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1527,Z2613,Z4087⟩,⟨(R u12 Z567 12),(R u36 Z1775 36),(R u120 Z2897 120),(R u12 Z567 12)⟩,⟨Z959,(R Z2035 u56 56),Z3496,Z959⟩,⟨(R Z1205 u56 56),Z2356,Z3983,(R Z1205 u56 56)⟩⟩,⟨⟨(R u12 Z158 12),(R u79 Z1587 79),(R u36 Z2655 36),Z4117⟩,⟨(R u79 Z751 79),(R u37 Z1874 37),(R u122 (R u121 Z2973 121) 122),(R u79 Z751 79)⟩,⟨Z1035,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3641,Z1035⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2399,Z4013,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z402,Z1640,(R u37 (R u21 Z2710 21) 37),Z4135⟩,⟨(R u79 Z811 79),(R u37 Z1906 37),(R u57 Z3117 57),(R u79 Z811 79)⟩,⟨(R u21 Z1081 21),(R (R Z2222 u105 105) u123 123),Z3756,(R u21 Z1081 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2425,Z4033,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1507,Z2511,Z4072⟩,⟨Z479,(R u36 Z1728 36),Z2806,Z4160⟩,⟨Z908,(R u101 Z1985 101),Z3318,Z908⟩,⟨(R u85 Z1156 85),Z2335,Z3904,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1541,(R (R Z2619 u59 59) u179 179),Z4091⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1811,(R (R u120 Z2907 120) u128 128),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z989,(R u120 Z2051 120),Z3505,Z989⟩,⟨Z1216,Z2369,Z3991,Z1216⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u79 Z1599 79),Z2662,Z4122⟩,⟨(R u79 Z774 79),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2977 121) 122),(R u79 Z774 79)⟩,⟨Z1041,(R Z2165 u105 105),Z3663,Z1041⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2409,Z4019,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1656 u128 128),(R u101 (R u85 Z2736 85) 101),Z4140⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),Z2261,Z3811,(R u85 Z1106 85)⟩,⟨(R (R Z1441 u76 76) u91 91),Z2435,Z4039,(R (R Z1441 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1513,Z2560,Z4077⟩,⟨(R u27 (R u12 Z520 12) 27),Z1756,(R Z2830 u56 56),Z4167⟩,⟨Z936,(R u101 Z1996 101),Z3323,Z936⟩,⟨Z1180,(R u14 Z2342 14),Z3909,Z1180⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1558 27),(R (R Z2642 u113 113) u123 123),Z4098⟩,⟨(R u14 Z628 14),(R u36 Z1822 36),(R (R u120 Z2911 120) u128 128),(R u14 Z628 14)⟩,⟨Z1001,(R Z2059 u100 100),Z3524,Z1001⟩,⟨(R u120 Z1221 120),(R Z2381 u78 78),Z3998,(R u120 Z1221 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1614,(R u120 Z2678 120),Z4126⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 Z1892 101),(R u122 (R u121 Z2981 121) 122),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2414,Z4024,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,(R u37 (R u1 Z1666 1) 37),Z2771,Z4145⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z3211,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),Z3820,(R u85 Z1112 85)⟩,⟨Z1447,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4043,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1470 u157 157),(R Z2482 u128 128),Z4049⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 (R u65 Z1698 65) 101),Z2778,Z4151⟩,⟨Z898,Z1958,(R (R (R Z3236 u59 59) u64 64) u191 191),Z898⟩,⟨(R u21 Z1133 21),(R Z2299 u173 173),Z3854,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1518,(R Z2590 u113 113),Z4084⟩,⟨(R u79 Z551 79),(R u36 Z1771 36),(R u120 Z2841 120),(R u79 Z551 79)⟩,⟨Z946,(R u36 Z2022 36),Z3488,Z946⟩,⟨Z1194,(R u14 Z2347 14),Z3916,Z1194⟩⟩,⟨⟨(R u12 Z152 12),(R Z1577 u15 15),Z2649,Z4114⟩,⟨(R u14 Z684 14),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2927 57),(R u14 Z684 14)⟩,⟨Z1020,(R u57 Z2080 57),Z3608,Z1020⟩,⟨(R u120 Z1226 120),Z2388,Z4007,(R u120 Z1226 120)⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2691 120),Z4132⟩,⟨(R u12 Z795 12),(R u101 Z1901 101),(R u57 Z3106 57),(R u12 Z795 12)⟩,⟨(R u21 Z1077 21),(R Z2218 u105 105),Z3753,(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2420,Z4029,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u14 Z1503 14),(R Z2486 u128 128),Z4069⟩,⟨(R u12 Z474 12),(R u36 Z1725 36),(R u120 Z2793 120),Z4157⟩,⟨Z903,(R u37 Z1969 37),(R (R Z3261 u125 125) u128 128),Z903⟩,⟨(R u21 Z1143 21),Z2330,Z3900,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1530,(R (R Z2615 u59 59) u179 179),Z4088⟩,⟨(R u12 Z570 12),Z1785,(R u120 Z2901 120),(R u12 Z570 12)⟩,⟨Z969,(R u120 Z2045 120),Z3498,Z969⟩,⟨(R Z1206 u56 56),Z2358,Z3984,(R Z1206 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1588,Z2656,Z4118⟩,⟨(R u79 Z756 79),(R u37 Z1875 37),(R u122 (R u121 Z2974 121) 122),(R u79 Z756 79)⟩,⟨Z1037,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3644,Z1037⟩,⟨(R u57 Z1242 57),(R Z2404 u15 15),Z4014,(R u57 Z1242 57)⟩⟩,⟨⟨Z403,Z1653,(R u37 (R u21 Z2716 21) 37),Z4136⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R u57 Z3118 57),(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),Z2250,Z3757,(R u21 Z1083 21)⟩,⟨Z1431,(R u79 Z2426 79),Z4035,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1510 14),Z2541,Z4073⟩,⟨Z512,Z1729,Z2823,Z4161⟩,⟨Z920,(R u101 Z1986 101),Z3319,Z920⟩,⟨(R u85 Z1158 85),(R u14 Z2339 14),Z3905,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,Z2630,Z4092⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1813 u100 100),(R u120 Z2908 120),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z990,Z2052,Z3517,Z990⟩,⟨(R u120 Z1217 120),Z2372,Z3995,(R u120 Z1217 120)⟩⟩,⟨⟨Z247,Z1606,(R u36 Z2663 36),Z4123⟩,⟨(R u79 Z775 79),(R u101 Z1889 101),(R u122 (R u121 Z2978 121) 122),(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),Z2170,Z3665,(R u21 Z1046 21)⟩,⟨Z1288,Z2411,Z4020,Z1288⟩⟩,⟨⟨(R Z429 u137 137),(R Z1657 u128 128),(R u101 (R u85 Z2742 85) 101),Z4141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1109 85),(R (R Z2273 u76 76) u100 100),Z3813,(R u85 Z1109 85)⟩,⟨(R (R Z1443 u76 76) u91 91),Z2437,Z4040,(R (R Z1443 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u14 Z1514 14),(R (R Z2562 u58 58) u178 178),Z4078⟩,⟨(R u12 Z521 12),(R Z1760 u100 100),(R u120 Z2837 120),(R u12 Z521 12)⟩,⟨(R u27 Z941 27),(R u101 Z1997 101),Z3325,(R u27 Z941 27)⟩,⟨Z1182,Z2343,Z3910,Z1182⟩⟩,⟨⟨Z141,(R u27 Z1560 27),(R Z2643 u113 113),Z4099⟩,⟨(R u79 Z660 79),(R u36 Z1825 36),(R u57 Z2923 57),(R u79 Z660 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2067 57),Z3525,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1222,Z2382,Z4000,Z1222⟩⟩,⟨⟨(R u79 Z335 79),Z1620,(R u120 Z2680 120),Z4127⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z1894 101),(R u122 (R u121 Z2982 121) 122),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3689,(R u85 Z1060 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z4025,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 (R u1 Z1672 1) 37),Z2772,Z4146⟩,⟨Z883,(R u101 Z1934 101),Z3231,Z883⟩,⟨Z1128,(R u37 Z2284 37),Z3821,Z1128⟩,⟨(R u21 Z1449 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4044,(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
