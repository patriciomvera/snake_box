import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 15101305051) (lf 9664495632)) (node (lf 92918464454789) (lf 12282282134) (lf 127558852591782) (lf 100066832859176)) (node (lf 87421443301511) (lf 963883583311200390) (lf 68727732019293) (lf 15435915366)) (node (lf 1351717) (lf 7583965261) (lf 3244337) (lf 1351717))) (node (node (lf 1409359877) (lf 12819226791) (lf 123710025195735) (lf 10201366552)) (node (lf 96217938911367) (lf 1548475) (lf 68727060930637) (lf 819252)) (node (lf 13745439023113) (lf 12175328519692063703106) (lf 17248952545) (lf 13745439023113)) (node (lf 56628540153895) (lf 1008921229322190992) (lf 3293509) (lf 56628540153895))) (node (node (lf 2617434119) (lf 11879686313) (lf 53332622835744) (lf 15436333158)) (node (lf 5570207763) (lf 17248542897) (lf 132507192058063) (lf 14362001475)) (node (lf 155037179789339) (lf 7315497029) (lf 3162391) (lf 155037179789339)) (node (lf 8486285992611741450374) (lf 51682885648406) (lf 3342675) (lf 8486285992611741450374))) (node (node (lf 1140924423) (lf 29140480991253) (lf 59380406698052) (lf 14362632278)) (node (lf 10268876933) (lf 6778560517) (lf 8892402629997261095088) (lf 126458199326806)) (node (lf 122608365592731) (lf 4058707078566841466894) (lf 3227941) (lf 122608365592731)) (node (lf 385069) (lf 6241869907) (lf 3211631) (lf 385069)))) (node (node (node (lf 286739) (lf 3288719399) (lf 1843421) (lf 131951059927056)) (node (lf 756688309476966532) (lf 4094124083) (lf 16108036264) (lf 123156577386536)) (node (lf 118207768879239) (lf 5436383241) (lf 68727664902236) (lf 16107044971)) (node (lf 55528894308389) (lf 6510223377) (lf 3277117) (lf 55528894308389))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 123710025097375) (lf 131951596797976)) (node (lf 1187857) (lf 4228309039) (lf 68726792429613) (lf 16107044916)) (node (lf 13745371906056) (lf 1925325) (lf 3195139) (lf 13745371906056)) (node (lf 88858040197222780681601030) (lf 6107586579) (lf 3227975) (lf 88858040197222780681601030))) (node (node (lf 10134560903) (lf 132503030833297) (lf 9445746397716005191888) (lf 1294460)) (node (lf 10134659219) (lf 17181425840) (lf 1974385) (lf 819267)) (node (lf 981886983952621714) (lf 14832738501) (lf 3293463) (lf 981886983952621714)) (node (lf 26391030841380) (lf 122060287959238) (lf 3342685) (lf 26391030841380))) (node (node (lf 1140924421) (lf 29140413874196) (lf 1892455) (lf 1335396)) (node (lf 47830433718291) (lf 1630279) (lf 1007715) (lf 14362312790)) (node (lf 999903581552459918) (lf 14027448463) (lf 3211559) (lf 999903581552459918)) (node (lf 876603) (lf 6376087579) (lf 3342703) (lf 876603)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 53332690034775) (lf 10939990040)) (node (lf 112711552868493) (lf 4501284810151336230938) (lf 876643) (lf 15771959336)) (node (lf 118209782145171) (lf 5369282568) (lf 68726725247036) (lf 16107143280)) (node (lf 55528894275589) (lf 132506252353743) (lf 3211583) (lf 55528894275589))) (node (node (lf 13221568645) (lf 62125695639569) (lf 1008928926708908190) (lf 11275583528)) (node (lf 792713258540826760) (lf 12819292335) (lf 7584211047) (lf 117659958689846)) (node (lf 972861642219094152) (lf 1794243) (lf 3293443) (lf 972861642219094152)) (node (lf 96218610196615) (lf 14564237461) (lf 3244363) (lf 96218610196615))) (node (node (lf 11208351879) (lf 16174686353) (lf 1153045214564909264) (lf 1335348)) (node (lf 29138736029701) (lf 581699) (lf 62129789829200) (lf 1597547)) (node (lf 103364428988556) (lf 5436465223) (lf 3178785) (lf 103364428988556)) (node (lf 97318121824393) (lf 122060220711062) (lf 3342687) (lf 97318121824393))) (node (node (lf 22541666230281) (lf 34638307581975) (lf 61029808136231) (lf 1925155)) (node (lf 47832446984211) (lf 5839052807) (lf 811059) (lf 15772418144)) (node (lf 158336117121040) (lf 16040845519) (lf 3162411) (lf 158336117121040)) (node (lf 1925293) (lf 122060556427418) (lf 83572547584016) (lf 1925293)))) (node (node (node (lf 1335443) (lf 4058562945784431820814) (lf 6510338127) (lf 10201096216)) (node (lf 87420906365063) (lf 68723570860085) (lf 1941613) (lf 548916)) (node (lf 118209782145159) (lf 876621) (lf 8188182622) (lf 118209782145159)) (node (lf 30239724216359) (lf 123709085556881) (lf 3350935) (lf 30239724216359))) (node (node (lf 1105927) (lf 132503030849705) (lf 53332689952801) (lf 1597598)) (node (lf 936845489248239752) (lf 105015642808479) (lf 7584210991) (lf 12214689846)) (node (lf 118757524668552) (lf 5436448837) (lf 3178773) (lf 118757524668552)) (node (lf 127004935774343) (lf 52232641470487) (lf 3178833) (lf 127004935774343))) (node (node (lf 13356032135) (lf 3959873587) (lf 59930162520133) (lf 1597475)) (node (lf 10268876947) (lf 1630403) (lf 62129655382064) (lf 1015875)) (node (lf 120958896734348) (lf 7449731143) (lf 3293473) (lf 120958896734348)) (node (lf 1044931881915957412) (lf 15101272217) (lf 3342691) (lf 1044931881915957412))) (node (node (lf 84122371432583) (lf 34088551759894) (lf 60480052314150) (lf 16107462768)) (node (lf 10256777044238822162438) (lf 98531217821735768159698950) (lf 8389615707) (lf 876644)) (node (lf 417827) (lf 6510223439) (lf 3309867) (lf 417827)) (node (lf 4094042157) (lf 1567305453124927564) (lf 9664102416) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 12685025453) (lf 15101305051) (lf 126453501706256)) (node (lf 92919001325701) (lf 104465886920854) (lf 130857387475110) (lf 11274838056)) (node (lf 100615985504407) (lf 1035941177349128326) (lf 68727732019261) (lf 15772467302)) (node (lf 29140078370853) (lf 5436448785) (lf 3309873) (lf 29140078370853))) (node (node (lf 2483101701) (lf 11745419407) (lf 123710025195679) (lf 126454038577176)) (node (lf 927828394321764486) (lf 1548461) (lf 68727060930605) (lf 15435874356)) (node (lf 18143619768329) (lf 1695949) (lf 17248944352) (lf 18143619768329)) (node (lf 56627600613383) (lf 1080978823360118928) (lf 3342661) (lf 56627600613383))) (node (node (lf 4764917767) (lf 97318390276241) (lf 53332488618016) (lf 1294443)) (node (lf 3422740499) (lf 12752224432) (lf 132507192058031) (lf 14362894422)) (node (lf 10671579283) (lf 7315628109) (lf 3211543) (lf 10671579283)) (node (lf 1384489) (lf 47834259308566) (lf 3178845) (lf 1384489))) (node (node (lf 22541666164743) (lf 33538661720085) (lf 59380406698020) (lf 15033172003)) (node (lf 1220741) (lf 11953940561512599404548) (lf 9445818464107209818288) (lf 14362173526)) (node (lf 855771350710796430) (lf 14027448519) (lf 3309861) (lf 855771350710796430)) (node (lf 483373) (lf 8255152219) (lf 3244399) (lf 483373)))) (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 15101305037) (lf 9664692240)) (node (lf 9731940485) (lf 4094124059) (lf 1925227) (lf 11275108392)) (node (lf 118209782161559) (lf 5369282628) (lf 68727664902204) (lf 16108052592)) (node (lf 55528088969221) (lf 7583965201) (lf 3309885) (lf 55528088969221))) (node (node (lf 4630814725) (lf 1450033) (lf 122610245099679) (lf 10201563160)) (node (lf 26940249612297) (lf 1432179320012849198) (lf 110016382146554406048989228) (lf 1015860)) (node (lf 17593863946248) (lf 1695939) (lf 3227907) (lf 17593863946248)) (node (lf 88859811084653856798556166) (lf 12470404365078690807826) (lf 3342663) (lf 88859811084653856798556166))) (node (node (lf 11208302727) (lf 11879653521) (lf 1013431976714764496) (lf 11274616867)) (node (lf 84672462880915) (lf 17181409456) (lf 62129856946257) (lf 1597540)) (node (lf 12684845197) (lf 13758931085) (lf 3195163) (lf 12684845197)) (node (lf 22542538801160) (lf 999917878962077846) (lf 3211615) (lf 22542538801160))) (node (node (lf 22541666164741) (lf 32988905898004) (lf 61029808365639) (lf 15435874339)) (node (lf 30238247673863) (lf 5839118407) (lf 1007699) (lf 15033204832)) (node (lf 999903581552427150) (lf 14966972615) (lf 3227943) (lf 999903581552427150)) (node (lf 10994736881380318609442) (lf 4501428942933745877018) (lf 3252619) (lf 10994736881380318609442)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 6510338139) (lf 92369177608216)) (node (lf 11610988677) (lf 12819341499) (lf 1007723) (lf 131952670539816)) (node (lf 100615985488007) (lf 5369266184) (lf 8255299679) (lf 100615985488007)) (node (lf 88255274378863047984037892) (lf 123709085573265) (lf 3277119) (lf 88255274378863047984037892))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 1843297) (lf 1294388)) (node (lf 936828446616682632) (lf 12819292319) (lf 62129856897103) (lf 123157516910646)) (node (lf 118757524684948) (lf 1925339) (lf 3318163) (lf 118757524684948)) (node (lf 127005338443943) (lf 120960776175764) (lf 3260747) (lf 127005338443943))) (node (node (lf 13355835527) (lf 3691421747) (lf 1153045214430691536) (lf 12214255651)) (node (lf 1243006692703223812) (lf 680003) (lf 62129789829168) (lf 1925315)) (node (lf 120956615032972) (lf 6376005711) (lf 3211553) (lf 120956615032972)) (node (lf 128104984289447) (lf 15101272279) (lf 3162467) (lf 128104984289447))) (node (node (lf 1677860873) (lf 34088551858214) (lf 60480052543558) (lf 1335403)) (node (lf 47832446984199) (lf 6912794631) (lf 679987) (lf 131956428636256)) (node (lf 1335331) (lf 14966972559) (lf 3195179) (lf 1335331)) (node (lf 1433763) (lf 1810525) (lf 10604380176) (lf 1433763)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 6376087639) (lf 13087473688)) (node (lf 113809185431687) (lf 68723570810925) (lf 68727060930661) (lf 1597492)) (node (lf 7896026202252887867526) (lf 745551) (lf 8188182590) (lf 7896026202252887867526)) (node (lf 25841275035655) (lf 132505178579089) (lf 3178821) (lf 25841275035655))) (node (node (lf 1543577607) (lf 11879702673) (lf 53332555735073) (lf 14362591318)) (node (lf 1204243) (lf 860289795624386718) (lf 7449927759) (lf 15772074038)) (node (lf 1269787) (lf 6241787981) (lf 3227925) (lf 1269787)) (node (lf 127005875364007) (lf 47834326425623) (lf 3162451) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 59930162520101) (lf 1335363)) (node (lf 1220755) (lf 1613893) (lf 141303419314353) (lf 1597564)) (node (lf 87421577519247) (lf 5302181903) (lf 3326241) (lf 87421577519247)) (node (lf 8560081976655523119240) (lf 123159866687640) (lf 3178861) (lf 8560081976655523119240))) (node (node (lf 92918464454791) (lf 104465886920854) (lf 130857454854342) (lf 1015843)) (node (lf 87421443301523) (lf 127008023109831) (lf 8389615675) (lf 1925220)) (node (lf 811043) (lf 7583965263) (lf 3326251) (lf 811043)) (node (lf 7315267629) (lf 1567320846489067610) (lf 100065222246416) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 1810651) (lf 9664552976)) (node (lf 92919001391241) (lf 1531963) (lf 132506789404841) (lf 13087604776)) (node (lf 118208171548823) (lf 5436399685) (lf 68727731888189) (lf 131956831289446)) (node (lf 24741763391493) (lf 62128917192781) (lf 3326257) (lf 24741763391493))) (node (node (lf 4630585349) (lf 16040452263) (lf 123710025162959) (lf 10201423896)) (node (lf 927837190414786694) (lf 1564735) (lf 62129722466349) (lf 876596)) (node (lf 18143619751945) (lf 1679555) (lf 3162371) (lf 18143619751945)) (node (lf 56628540203047) (lf 6107619411) (lf 3162439) (lf 56628540203047))) (node (node (lf 4765048839) (lf 11879686289) (lf 123709890961617) (lf 1925278)) (node (lf 5570224147) (lf 17181425852) (lf 1080995317913796782) (lf 15033172035)) (node (lf 12550660251) (lf 14027432133) (lf 3227927) (lf 12550660251)) (node (lf 26940786647049) (lf 51682885550102) (lf 3244381) (lf 26940786647049))) (node (node (lf 1677795335) (lf 32988906012708) (lf 55531914428452) (lf 15033720928)) (node (lf 1237015) (lf 13758931077) (lf 9445818464106941382832) (lf 15772336214)) (node (lf 999886538786652302) (lf 14966989007) (lf 3326245) (lf 999886538786652302)) (node (lf 483375) (lf 6241869851) (lf 3285391) (lf 483375)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 1810637) (lf 10604445720)) (node (lf 11611021453) (lf 8254890043) (lf 893035) (lf 126455112319016)) (node (lf 100615985488019) (lf 43985163288584) (lf 68727664771132) (lf 1015915)) (node (lf 29140078338053) (lf 62128917192721) (lf 3326269) (lf 29140078338053))) (node (node (lf 10000343173) (lf 62125695688745) (lf 122609976598687) (lf 1294371)) (node (lf 44533509529617) (lf 12819325111) (lf 110016824868412175078228012) (lf 12214362166)) (node (lf 17593863929864) (lf 1794255) (lf 3252619) (lf 17593863929864)) (node (lf 88859811120685952352403462) (lf 1810649) (lf 3162443) (lf 88859811120685952352403462))) (node (node (lf 13355786375) (lf 16174686377) (lf 1153045214564942040) (lf 11275624488)) (node (lf 1220629) (lf 1597507) (lf 62129856946225) (lf 15436636262)) (node (lf 14832328845) (lf 8707854109071898083468) (lf 3244315) (lf 14832328845)) (node (lf 26391030841352) (lf 122060287959190) (lf 3293535) (lf 26391030841352))) (node (node (lf 1677795333) (lf 1499191) (lf 61029808365607) (lf 15436374118)) (node (lf 47830433718279) (lf 6912860231) (lf 1007667) (lf 126458870415456)) (node (lf 53328528744465) (lf 16040714439) (lf 3309863) (lf 53328528744465)) (node (lf 1417379) (lf 14967087323) (lf 3187075) (lf 1417379)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 53332690001999) (lf 10200973336)) (node (lf 13758734477) (lf 12685107355) (lf 1941739) (lf 11275305000)) (node (lf 118208171532423) (lf 647245) (lf 8255168575) (lf 118208171532423)) (node (lf 94569074278532) (lf 132505178595473) (lf 3309887) (lf 94569074278532))) (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 53332690051153) (lf 12215107638)) (node (lf 936845489248256140) (lf 12819226783) (lf 62129856897071) (lf 12214632502)) (node (lf 972861642219094152) (lf 1053962173398220994) (lf 3326211) (lf 972861642219094152)) (node (lf 100616656707719) (lf 1761367) (lf 3293515) (lf 100616656707719))) (node (node (lf 11208417415) (lf 3959857203) (lf 6913040483) (lf 12215148598)) (node (lf 1243022085866012676) (lf 811075) (lf 508967238280806448) (lf 16107044931)) (node (lf 120958896783508) (lf 7449747535) (lf 3244321) (lf 120958896783508)) (node (lf 128104984289417) (lf 14564384921) (lf 3228003) (lf 128104984289417))) (node (node (lf 2751602697) (lf 34088551858198) (lf 60480052543526) (lf 1925283)) (node (lf 10256632912558071889926) (lf 56630687948871) (lf 67076786634802) (lf 15033401440)) (node (lf 303139) (lf 8781650092566125265038) (lf 3244331) (lf 303139)) (node (lf 1053944579064430754) (lf 68725987057755) (lf 10939924496) (lf 1053944579064430754)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 6376054863) (lf 117657945423896)) (node (lf 96217938927759) (lf 1423171021246464044) (lf 62129722662989) (lf 14362001460)) (node (lf 1253401) (lf 876623) (lf 8188051518) (lf 1253401)) (node (lf 56628003282983) (lf 132506252353681) (lf 3195205) (lf 56628003282983))) (node (node (lf 2617319431) (lf 16174686383) (lf 53332622934096) (lf 15033679968)) (node (lf 1543675923) (lf 12819341489) (lf 7449927727) (lf 131953610063926)) (node (lf 155035032051730) (lf 7315529805) (lf 3277077) (lf 155035032051730)) (node (lf 127005875298439) (lf 52232641372183) (lf 3227987) (lf 127005875298439))) (node (node (lf 1122313) (lf 33538661834789) (lf 55531981545509) (lf 1597603)) (node (lf 10268876933) (lf 6778626117) (lf 9445818464107210014928) (lf 123159664394326)) (node (lf 105014032031887) (lf 7449862223) (lf 3178789) (lf 105014032031887)) (node (lf 1044931881915957384) (lf 1794139) (lf 3309933) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 12752183462) (lf 130857454854310) (lf 1335420)) (node (lf 100615582834835) (lf 118211393151111) (lf 1007707) (lf 16107044964)) (node (lf 1351843) (lf 62128917192783) (lf 3178801) (lf 1351843)) (node (lf 4094009381) (lf 1567320846287716428) (lf 13087408144) (lf 4094009381))))) (node (node (node (node (lf 548871) (lf 1433647) (lf 15101305037) (lf 15771762704)) (node (lf 756683911430455428) (lf 4228358203) (lf 15638249640) (lf 117659019165736)) (node (lf 100615582834823) (lf 5436399625) (lf 68726792364093) (lf 15436054630)) (node (lf 29139809902597) (lf 7584096337) (lf 3178813) (lf 29139809902597))) (node (node (lf 2483200005) (lf 16040583343) (lf 123710025162911) (lf 15771828248)) (node (lf 927837191354310790) (lf 4228341815) (lf 68726792429645) (lf 1925172)) (node (lf 17593863946260) (lf 1794253) (lf 3187075) (lf 17593863946260)) (node (lf 56628540137479) (lf 5839151123) (lf 3211591) (lf 56628540137479))) (node (node (lf 9597689991) (lf 16174686381) (lf 141302345474257) (lf 16107421808)) (node (lf 3025491222364862709779) (lf 140750240579760) (lf 1080995317913600174) (lf 15033983072)) (node (lf 14698143899) (lf 14832771277) (lf 3277079) (lf 14698143899)) (node (lf 216195324652584968) (lf 119311441649815) (lf 3293533) (lf 216195324652584968))) (node (node (lf 2751537159) (lf 32988906012692) (lf 59380406452260) (lf 819235)) (node (lf 30238247673875) (lf 112163408068740) (lf 9445818463007429755056) (lf 131955757547606)) (node (lf 999903581552459926) (lf 16040730831) (lf 3162407) (lf 999903581552459926)) (node (lf 876591) (lf 6376087635) (lf 3309935) (lf 876591)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 1826911) (lf 10200834072)) (node (lf 13758505101) (lf 4228341811) (lf 909419) (lf 11275165736)) (node (lf 118208171532435) (lf 4698177544) (lf 563017030879117372) (lf 1925244)) (node (lf 55528894341157) (lf 101553901350691461298487312) (lf 3162431) (lf 55528894341157))) (node (node (lf 11074084997) (lf 62125695672361) (lf 1008928926708973774) (lf 1335454)) (node (lf 97316511015053) (lf 12819325087) (lf 1957999) (lf 13087719478)) (node (lf 84122707067016) (lf 1925327) (lf 3260675) (lf 84122707067016)) (node (lf 100617059377319) (lf 14832836757) (lf 3195211) (lf 100617059377319))) (node (node (lf 10134610055) (lf 132503030800529) (lf 1153045214564942032) (lf 426019)) (node (lf 29138736029715) (lf 565315) (lf 62129722499121) (lf 1925187)) (node (lf 14832279693) (lf 1695823) (lf 3293467) (lf 14832279693)) (node (lf 26391030824968) (lf 118761685827734) (lf 3318163) (lf 26391030824968))) (node (node (lf 2751537157) (lf 34638307680279) (lf 56631493189671) (lf 876579)) (node (lf 47832447000599) (lf 6912925767) (lf 811091) (lf 15033262176)) (node (lf 158331889188880) (lf 13893165199) (lf 3326247) (lf 158331889188880)) (node (lf 1532077) (lf 14967070875) (lf 3219847) (lf 1532077)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 6510338135) (lf 100065759117336)) (node (lf 918828891648401540) (lf 1548349) (lf 1958123) (lf 12214255668)) (node (lf 118209782210711) (lf 745549) (lf 7449862207) (lf 118209782210711)) (node (lf 1368103) (lf 132506252353741) (lf 3326271) (lf 1368103))) (node (node (lf 13221798021) (lf 11879702697) (lf 53332690051105) (lf 1294403)) (node (lf 936845489248256136) (lf 105015911309471) (lf 7584211023) (lf 126456051843126)) (node (lf 118757524684936) (lf 1679437) (lf 3350935) (lf 118757524684936)) (node (lf 127005875314855) (lf 52232641470535) (lf 3342667) (lf 127005875314855))) (node (node (lf 13355901063) (lf 3557187603) (lf 106993846205060452603936802) (lf 548899)) (node (lf 10268876947) (lf 1614019) (lf 62129789599792) (lf 16107724912)) (node (lf 120958896783500) (lf 6375989319) (lf 3277089) (lf 120958896783500)) (node (lf 792726454291169416) (lf 123709622509721) (lf 3309923) (lf 792726454291169416))) (node (node (lf 2751668233) (lf 30239925518358) (lf 56631426072614) (lf 16107044899)) (node (lf 10256777027746147745798) (lf 56630687883271) (lf 1024123) (lf 15435874404)) (node (lf 319523) (lf 1712209) (lf 3260715) (lf 319523)) (node (lf 3288703013) (lf 68725987057741) (lf 92368640737296) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 12913153249393756520526) (lf 123155503644696)) (node (lf 113810124972175) (lf 1423205656064114732) (lf 62129722662957) (lf 15033172020)) (node (lf 18143619768341) (lf 876635) (lf 7382745150) (lf 18143619768341)) (node (lf 30239321546759) (lf 1080987069898670284) (lf 3227973) (lf 30239321546759))) (node (node (lf 4764803079) (lf 132503030849681) (lf 53332622934048) (lf 1294436)) (node (lf 3422724115) (lf 17248542909) (lf 110620845065368920025317422) (lf 12214829110)) (node (lf 155037179535378) (lf 6241755205) (lf 3293461) (lf 155037179535378)) (node (lf 6715398561535624495238) (lf 51682885648454) (lf 3277139) (lf 6715398561535624495238))) (node (node (lf 13745036271623) (lf 33538661834773) (lf 59930162274341) (lf 14362001443)) (node (lf 1253525) (lf 5167947781) (lf 9445818464107210014896) (lf 14362116182)) (node (lf 122606218076303) (lf 7449731087) (lf 3195173) (lf 122606218076303)) (node (lf 1044931881915941000) (lf 6376104027) (lf 3342701) (lf 1044931881915941000))) (node (node (lf 84122371432581) (lf 12752183446) (lf 1071984270166769830) (lf 11274715176)) (node (lf 118207768879251) (lf 127008023044231) (lf 1007675) (lf 1015908)) (node (lf 1368227) (lf 6510223437) (lf 3211569) (lf 1368227)) (node (lf 7315234853) (lf 1567320846489067596) (lf 117657408552976) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa389c2ef077d 0x13dc28e4715882a 0x1c66275851c8e2f 0xf1238dc34b012d) (w 0x664139471d85de 0x15d40c981eb0552 0x14ac293852d0aba 0x146a38fc00b0a4a)) (q (w 0xa540a447218962 0x9d214ac15302b2 0x108c19a472389da 0x13cc1e047258852) (w 0x1ca612982748e4f 0x1cae07d81010039 0x1cb615782b503e9 0x16ba397c45508e5))) (q (q (w 0x13dc28c47318bde 0x1cd601082688e67 0x146239bc4270799 0x1cee1df873989d6) (w 0x152a39ec4f70a35 0x150c07a454b8bde 0x1cfe12081f481eb 0x843a0c25304d1)) (q (w 0x84413947438046 0x9341654211842a 0x14ce2998548842b 0x16d22a4c4b109ad) (w 0x7ac19085790b9e 0xd6c1af873a8e8b 0x7ac29b857a86b7 0x15ee06f813086bf)))) (q (q (q (w 0x1cee15981b504f5 0x15123a3c4f108c9 0x12c426845458bd6 0x1d2e27e851c8e93) (w 0x18c23a6c4ed0a39 0x15e40f5474f884e 0xa4c11082ba8af3 0x1d460a381648577)) (q (w 0x18e631786390039 0x1d4e082810901fe 0x1984361872b0c75 0xa0432a472b8ea6) (w 0x13dc286475582fe 0x1d6627b850a8eaf 0x10ba3adc0dd0271 0x5ac0b1836b07de))) (q (q (w 0x1d7e20b83be8ebb 0x12fc19087310bc1 0x1d8e03a85f08ec3 0x2c2ba85eb0a55) (w 0x1d9e01581ca8ecb 0x118a3b4c25304c9 0x51c1f8476b89d2 0x1dbe27882728edb)) (q (w 0x11923b8c25304e5 0x14dc29a47738312 0x14de159860c8a6b 0x14223bac1890391) (w 0xe1c21e477789ee 0x1dee0c484668ef3 0xb1a3bec2ad0589 0x126c35e477f852e))))) (q (q (q (q (w 0xe1c22147818d6a 0x1e1607783c48f07 0x1dc1884787882e 0xb24151872c8f13) (w 0x14ac005478b8596 0x5140b3452b8a5a 0x1e36038812a8a5b 0xc3a3c7c4170c75)) (q (w 0xd04284479180ee 0x1e561bb84e08f27 0x1dc3cbc3870621 0x1e6e0a281568f33) (w 0x7aa3cec24b0585 0xe1c18547658eca 0x15d62ba81ea8f3f 0xc823d0c4e908c1))) (q (q (w 0x1cc2fb45b18b62 0x149400547a380ee 0x1dc09645258a4e 0x1e9614b82c28a4f) (w 0xf123d3c0ef0785 0x126c28447a981ca 0x4aa3d6c4f70f57 0x164415547af81d6)) (q (w 0x1ece0a383348f63 0x9da180c2d90601 0xe1c22047b584a6 0xf0c27982768f6f) (w 0x1eee03b812a8f73 0x72a3dec0d10259 0xa9416147bf8312 0xc023e1c2970f83)))) (q (q (q (w 0x50c0aa405980b2 0x1f1e04680b48f8b 0xc423e4c4ed0a19 0x10f23e5c3c50246) (w 0xba43d447cd882e 0x1f3e03b87be8f53 0x32a3e8c4170d0d 0x1f4e06d80cb8286)) (q (w 0x4ba287c4f70a1d 0x51c0aa47d581ca 0x128c14d850a8faf 0x39402e812e8fb3) (w 0xc8439885ca8fb7 0x1f7611180a48e63 0x1f7e15082a303e9 0x5ac0b3836f0f65))) (q (q (w 0xeca3d9c2d90e4a 0x13c423147e185b6 0x88c05347e384d2 0x1f9e03b81cc8fcb) (w 0x1fa61e184ef08e5 0x14623f5c38b0621 0x10941e447ed8962 0x1fc621083c88fdf)) (q (w 0x14223f9c111079d 0x1fde23087f589d2 0x16723fcc45508e9 0x12f43a2459d8bde) (w 0x13bc23b47fb8976 0x1ffe0d084788ffb 0x11ca400c04b026d 0xac43ef48038962)))))) (q (q (q (q (q (w 0x1df2402c2c90596 0x91c11e81f50fbe 0x12c4269477d900a 0x20262748472900f) (w 0x1a6c35387250c65 0xb2c123872c8e4b 0x109c228480b858a 0x203e0858754901b)) (q (w 0x20461c8842508a1 0x1084409c4030899 0x205e24d850a902b 0x1c5a40cc2e90905) (w 0x126c233481b854a 0x4dc0168132903b 0x20861f983b2903f 0x1d4411c38b0625))) (q (q (w 0xb2c122872c904b 0x2741144827858a 0x20ae3fe83c29053 0xf32416c2ad03e9) (w 0xbbc373482f87a6 0x20ce17783c29063 0x1cca41ac04d0901 0x14d400548378962)) (q (w 0x20e603a83128a6b 0x191241dc72d0c69 0xbbc23c483d8206 0x210604e816a907f) (w 0x9ea2a4c38b0a91 0x5aa421c197054a 0x88e15c827b0446 0x11da422c21b04f5)))) (q (q (q (w 0x2126177884788aa 0x17c62f882310c51 0x1c42425c2ef061d 0x1802426c60b0462) (w 0x203a427c6fd0462 0x2114164480f84da 0xacc13d48458562 0x214e081813290a3)) (q (w 0x1f9238dc0330e35 0x1443ee47e580a2 0x131624b84c48fbb 0xb9a181c2d90605) (w 0x5fc0df42e785ae 0x7060bf81c0837f 0x652263c497098d 0x1234256419582fa))) (q (q (w 0x12ae24684aa895b 0x6b20d4c1770351 0x5dc0d541ad82ee 0xeae16983aa8357) (w 0xbe2171c2cf05c5 0x123c25f42f985a2 0x115e2488456897f 0x1cea0c9c1750325)) (q (w 0x10741ad473b8226 0x1fee24787fa86b7 0x1c7a41dc6bb1075 0x14c4005471f82ea) (w 0x14a6294800a8a63 0x7aa005c52f0015 0x15cc0f5452f8ae2 0x7ae2bb81ea8ae3))))) (q (q (q (q (w 0xc822b9c5ad0641 0x16cc19045778b5e 0x16be2da83208b5b 0xeaa190c5b70641) (w 0x16fc1d545b38b7a 0x16de2e083aa8b6b 0x115a1d5c5bb0755 0x176422b45bb8baa)) (q (w 0x16fe2eb84568b7b 0x163a22bc5d308ad 0x17b42a0458f8bda 0x159e2f685668a83) (w 0x14ba2d2c5ed0b49 0x17b42b9452f8bda 0xeae2f683aa8ae7 0x157a22bc5ed08ad))) (q (q (w 0x17bc294455f8bde 0x15c62f785708a53 0x14ea2bbc5ef0aed 0x17ac2b0453b8bd6) (w 0x15ae2f5856a8ac3 0x16a22cfc5eb0b3d 0x17ac2d945a98bd6 0x16ee2f585ba8b67)) (q (w 0x7aa005c5e50015 0x17942d641eb8bca 0x14fe2e7853e8b5b 0x15622a7c5cf0a9d) (w 0x173c2d045598b9e 0x17062e785c68b43 0x14c22e3c5cf0b99 0x173c2d745318b9e)))) (q (q (q (w 0x165e2cc85968b5f 0x15ba2b2c5990ac9 0x16642c6456f8b32 0x156e2cc855a8b1b) (w 0x722c2c5990b09 0xcac00e45998da6 0xb5e16b801c8657 0x722e6c6590039)) (q (w 0xb3400e45cf8da2 0xb6616c801c859b 0x72192c3250039 0x1a1400e43318662) (w 0x1756365801c8ba7 0x722ebc6db0039 0x1b0c00e45d98dae 0x17ae357801c8bcb))) (q (q (w 0x722f6c6cd0039 0x1b1c00e45ef8c36 0x196634d801c8c37 0xcd200ec5fd0039) (w 0x197419a401b8036 0x4e00983348bfb 0x17f200bc0170669 0x19d42cc43358cea)) (q (w 0x17360b985cc8b33 0xb322e7c6730b9d 0x5ec2de42cd8cb6 0x16fe0bd85be8b7b) (w 0x16ea22bc17b08ad 0x19342e945bb82f6 0x175633485d48ba7 0x17622ebc67d0bad))))))) (q (q (q (q (q (q (w 0x19842f245d98cf2 0x17ae32a85ea8bcb 0x17ba2f6c66d0bd9 0x199430d45ef8c22) (w 0x186e32886588bfb 0x20ea00ec5f50039 0x6243f145f58caa 0x6243a382648cab)) (q (w 0x95c12a87648cb3 0x9ac13381870cbb 0x41c07e82d68cd3 0x1a160db84808ceb) (w 0x1a8a34dc25304cd 0xbc429546af85de 0x1b0e1e083c5074e 0x1b1e35484b10d45))) (q (q (w 0x11f2365c38b09b1 0x62413246cd836e 0x8ec122882c8da3 0x1b42369c2cb058a) (w 0x118a36bc81709da 0xe1c18946db8fea 0x6740d187648fc7 0x91411d81f48feb)) (q (w 0x20ee073852a905b 0xc823a5c4130e95 0xfaa1bec37d070a 0x127426843eb89fa) (w 0x215e0d087f890ab 0x2166246848f09a5 0x216e0bb81750391 0x151e07c800b0a8d)))) (q (q (q (w 0x12b62d785dd0959 0x39c42ec25b04e9 0x2186159827e90bf 0x9d2431c45d09e9) (w 0x2c29e486589e6 0x15cc2e183fc90cf 0x73a435c3df10d3 0x1154401486d80ee)) (q (w 0x21c622f84d890df 0x9da439c4ed04e5 0x2340584875833e 0x123c26848778132) (w 0x118c3334879891a 0x20ea43dc17502f6 0x126c230483b81d6 0xb2a43fc6d910fb))) (q (q (w 0x1b22440c5230456 0x1b2616782d510fe 0x1234249850b0e19 0x220e27b881690ff) (w 0x14bc442c5870539 0x14442848493051a 0x7160e28312910f 0xb9a444c2a5058d)) (q (w 0x1422445c34b0066 0x96427a488d8926 0x224621683ca911f 0x146a449c4fb0a19) (w 0x147a44ac20b041a 0x138a44bc20b041a 0xba41884899895e 0x82443988949137))))) (q (q (q (q (w 0x14bc2be48738416 0xa4233489d846a 0x16e62b985b8913f 0x1e42414c2b91051) (w 0x118a450c2d1059e 0x161419048a38922 0x229e1058272914b 0x72a446c48d1119)) (q (w 0x1fda454c17702ea 0x160a3fbc4a70672 0x219c06a48ab8b42 0x22b6021847690cf) (w 0x11ca457c45508c5 0x22b2458c35706ba 0xa423248ad8082 0x22d622a84609167))) (q (q (w 0x119a44fc18b113d 0x146a45bc33f0686 0x3041d548b98556 0x123c28c48bb87c2) (w 0x1dc45448bd8926 0x230627f851c917f 0x22b2461c34308c1 0xd5428c48c588aa)) (q (w 0x228a463c4190882 0x7e428548a3891a 0x116c27a48c98952 0x1e84285445b8a02) (w 0x1e861bc83108a03 0xb5a465c0bd10cd 0xe2418948cd806e 0x12a43b588c8919f)))) (q (q (q (w 0x234e01381ca91a3 0x4c00d80170ba9 0x62c03581ce91ab 0x2366207871691af) (w 0x236e20c83790881 0xa9428e48dd8b62 0x23360be88cc91bf 0xf2a470c1170505)) (q (w 0x238e07282e9081e 0x146a472c5e3097d 0xe5405a48e789fe 0xbec1ba48e9813e) (w 0x10b404f83950982 0x16bc2ee84aa91d7 0x23be2f484be91db 0x6c00980170bc9))) (q (q (w 0xb8418748f18dca 0x23d622a846491e7 0xb1a44cc4991131 0x22c05a48f784a2) (w 0x106420985ae91f3 0x106420985b091f7 0x23fe174830e91fb 0xe7a480c49b09b1)) (q (w 0x8f40fa439f86c6 0xe242204247848e 0x241617483d09207 0x9bc27a490781ca) (w 0x206e40d82c284df 0x1902484c4f90a11 0x23c0ac490b8962 0x8fc04e80b4921b)))))) (q (q (q (q (q (w 0x244604c80b0921f 0x233a1b3c367098d 0xd5c22048cf80e6 0xb7425384609227) (w 0x22c64588440922b 0x9da48bc5a10bb9 0x14c441d8919834e 0x11ca48dc5790aea)) (q (w 0x22c448ec35506a2 0x14bc2ed84aa9163 0x240e0b68902923f 0x134a0a7c14f0165) (w 0x13418149218936 0xf5c08287369247 0x20d60258834924b 0x58a493c10b0799))) (q (q (w 0x42c1e74929813a 0x24b61c684d89257 0x11ca497c36b0605 0x24ce259893185da) (w 0x24d609980490271 0x65c49bc7fd0e25 0x1c7415280e504f6 0x24ee17787171273)) (q (w 0x1fe06e807f025d 0x24f608681130ba5 0x24fe150882d0f15 0x14d24a0c4b70a31) (w 0xc8436180e901da 0xd6c1b049438b62 0xd8625b82eb06b7 0x209a43ec45510f9)))) (q (q (q (w 0x1cc4114827927e 0x1fae03987ea927f 0x9ca4a2c119079d 0x1e9a4a3c17702f2) (w 0x1b624a4c2d305a2 0x13dc27a494b89ee 0xb3c168830e929b 0x25463af86c0929f)) (q (w 0xb54169894b09e9 0xb3c168879e9297 0x254e1ce844e8f3f 0x112a1a6c39b0699) (w 0x174187495586ee 0xb4c16883c292af 0xb3c168895692b3 0xf544a886c492af))) (q (q (w 0x254616982d107b2 0xf3a39bc0e50e6d 0x4ba1b5c3cd06d6 0x94c27a495b810a) (w 0xf2402b83cc92bb 0x17412781da92bf 0x258608a83d083b7 0x200e16a82d11005)) (q (w 0x25724b1c0730255 0x15ea4aec2d505a6 0x12c439e495792ae 0x259e290845292cb) (w 0x1a6435682531295 0xfc620183f08d5b 0x252e16982d1077d 0x25a61cd808f0171))))) (q (q (q (q (w 0x7320efc18103bd 0x40c31b496b832e 0x25be1f6843092db 0xa02401c8030da9) (w 0x1344954971836e 0x10c6193843092e7 0x1ab44b6895112ad 0x2544450861892a3)) (q (w 0x255e39382769143 0x1cfa10fc21f098d 0xf7c190473f846e 0xaa43a2496d8686) (w 0x84c0d44975854e 0xc2a4bbc47308ee 0x12841c08509067e 0x7ac2c4829e92f3))) (q (q (w 0x11022c4c217050e 0x17ba4bdc3110246 0x189c00980170036 0x3bc393827492fb) (w 0x9c29a896c92ff 0x99428682670a16 0x13c08180a29303 0x99a027c7dd04f6)) (q (w 0x40409840a38cba 0xd541af88ee8cbb 0x147428c82a9054e 0x261614d850c9307) (w 0x29417d837307a1 0x2626182843c930f 0xd0c22d81ff123d 0x64a48fc50d0a16)))) (q (q (q (w 0x14c42b080f310ea 0x14424c5c5790aea 0x144614d826503fe 0x3cc13b80450785) (w 0x71e0e3864a931b 0x5ec0bb82ef08ed 0x199c24d887a931f 0x24ee20b893a9323)) (q (w 0x18b24c9c3f30ead 0x126c36d49958206 0x105c0b68440932f 0x1ce639c83c09333) (w 0x4da038c0710259 0x5dc13b497392e6 0x2676329899b82f2 0x4c00b801b0b99))) (q (q (w 0x267e11582c68b9b 0x3bc4cd49a1854a 0x26961a0830a9347 0xb0a4d3c5ad0b69) (w 0x105c28c49a98456 0xf541e449ab89ee 0x268e4d18652935b 0xdb623e836d0601)) (q (w 0x148c115824d038d 0x251c15282c50586 0x4cc09783d900ba 0x5d40bb899b01ca) (w 0x1740e5864a838f 0x5d40bb812f12e2 0x194c4c7866b132a 0x37c1328297038e)))))))) (q (q (q (q (q (q (q (w 0x71e0bc864f02ea 0x199c43d849b0ced 0x103420285cc932b 0xdb434245cd8ce2) (w 0x9340ee883506db 0x1a160db89910cee 0x11f241ac4851329 0x19de4c886770982)) (q (w 0x192c33588350d09 0x183c1da88bf131e 0x71c30789a3038e 0x17362e687e0838f) (w 0x193c0ba817904d1 0x105c17787848d0b 0x1f8606687e08f0b 0x19ea4c7c36508a5))) (q (q (w 0x167c47e41c7838e 0x394085899c9323 0x267a4cdc1c70cbe 0xeca4cec2a5052e) (w 0x1df2445c1591116 0x216a0b9c67102e6 0x5cc3298947133a 0x99414b82150c96)) (q (w 0x2654327817502f2 0xa5c44541738cf6 0x104c2d988fc842b 0x71c33786570012) (w 0x10f425787948013 0x126428380090a32 0x20d4333887b122a 0x934331817504ca)))) (q (q (q (w 0x13d40e3865f07a6 0x5ec0bc867b09ee 0x195e32788bf0c96 0x119400485071311) (w 0x5ec0ba8915115e 0x19ac23b86670cdf 0x13dc27a86570ce3 0x9940bd81770cf6)) (q (w 0xf4c331817502f2 0x148c0e3865f0c9e 0x5cc0e3865f07a6 0x195c1ea860e8caf) (w 0x119232bc1c70cbe 0x5ec0ba86770b9a 0x19c40db86670cae 0x1a1406684f504ca))) (q (q (w 0x5e40bb85210cc6 0x193c0b9817b02ea 0x173633d899509ee 0x13d4132866f08ed) (w 0x148c242866b0cce 0x5d40bc81770866 0x13dc0b9864f02f6 0x14844ca46678cf6)) (q (w 0x199c331867b02e6 0x1cdc31641738b9a 0x195c0bc817704ee 0x5cc32981c70cbe) (w 0x194c0ba8740838f 0x222e6c64f02e6 0xfcc21f844306fe 0x13d413282971116))))) (q (q (q (q (w 0x183c08f867b09ee 0x5dc13b80e50266 0x195c0bd817502f2 0x198c32781730ca6) (w 0x262e680cd038e 0x22fc307899b0261 0x334454805d0cae 0x5e4004864b04d2)) (q (w 0x1862004c1750c9e 0xb542df417392a2 0x5de16a85ba82eb 0x115a0bcc2d50b79) (w 0x25240b9417b85aa 0x115e246896c838f 0x2342256c48d0959 0x10741b045bb83ee))) (q (q (w 0x16f619d87f686c3 0x1d021b0c37b06c1 0x11543b945bf8312 0xa6414d889c8b9b) (w 0x1dc3b1460f8012 0x2f445687648c33 0x9a4132820b050e 0x94c3b882770392)) (q (w 0x992316c0090342 0x94c31681c903f2 0x1ab412987350342 0x72c42b848f04da) (w 0x13d2316c4550342 0x644134464b82f2 0x68c03181ca8c9f 0x195e0d082768ca7)))) (q (q (q (w 0x197e07780770251 0x198e1d380e90785 0xa24139466785de 0x1dbc23a466b850e) (w 0x11ca337c20d0416 0x19de22a867185de 0x235233dc0ef0251 0x3a41e046858df6)) (q (w 0xb7424e84608e6b 0x96c13b446189de 0x3bc4ab473781e2 0x1d961ec81388ec7) (w 0x13dc20b88df0585 0x126c3b588168edf 0x4c00d801c8ed7 0x11323b9c607002e))) (q (q (w 0x102c2274795931e 0xf9c21e47f7872e 0x84c26b483587c2 0x13ac4a048578412) (w 0x21ee1f385b490b7 0x22a6213810f0799 0xfdc26c85bb0e89 0x2424d838707ea)) (q (w 0x13f420d8518917f 0x1c8e391851a91a3 0x2420d841d0e89 0x110419d843e91ab) (w 0x1fee00487fa91bf 0x1fd2334c0090cd1 0x2429247f58012 0x2e004800a8a4b)))))) (q (q (q (q (q (w 0x14d2294c0090a51 0x2429545358012 0x14c600485308a57 0xd7a2bcc0090af1) (w 0x242ba435f8012 0x14be004852e8aeb 0x7aa2b8c0090ae1 0x2436141eb8012)) (q (w 0x221e00488868d87 0x1d122a3c0090a8d 0x2444e47458012 0x219e0048866913b) (w 0x20ea465c0091195 0x2448d483b8012 0x250600489429237 0x16224a1c0091305))) (q (q (w 0x244ba45898012 0x28e00480a2928f 0x247a4a4c0091301 0x244c5491f8012) (w 0x25461bc87448013 0x6aa4b6c0db0ba5 0x15e24bac5310ada 0xe2430549818a62)) (q (w 0x64c29885629307 0x15d42b581a89313 0x262e1c384d68353 0x6c00980170bf9) (w 0x14d4190498f8de2 0xde4175830a932b 0x9dc27884749337 0x6941548770933b)))) (q (q (q (w 0x268e0c48268933f 0xfe24d7c3d708a5 0xf944d8c5730b86 0x99c013898887cb) (w 0xd4c268498984ca 0xefa4d9c4b70a32 0x3d24dac41d05d6 0x63c13240f58a52)) (q (w 0x94c0778274936f 0x26ee15986449373 0x6240e749bd8d76 0x120a4e0c077137f) (w 0x105c38b49c3836e 0x1c2a4e3c2a5138b 0xe241c3860704a2 0x3941e6840f087a))) (q (q (w 0x16624e4c25304ea 0x222c07189cb81b6 0x1dc40cb848305fe 0x26ec35d89c907e6) (w 0xa9424b89c711e2 0xca4197898f057a 0x113215ec70f0666 0xa9446c89c98812)) (q (w 0x273e0268300939b 0xb0438789cd0579 0x273624d86fa857b 0x92c3b9822b0d96) (w 0x1c2c1948333065e 0x263a4e8c70f049a 0xf541ec86e5138e 0x274e199832f0652))))) (q (q (q (q (w 0x73c4eac1890df5 0xca44e9897d00ee 0x1a124e9c333065e 0x1c3a4ebc075137e) (w 0xaf44e8869113a6 0x258215ec6a70456 0x11b4139496185fe 0x94c0d0827293a3)) (q (w 0x26f615289bd13a7 0x9343b985490e15 0xca411585498496 0x4e24ecc333065e) (w 0x1662064c1370192 0x1c0a4edc0fd020e 0x15243538691137a 0xccc19783290456))) (q (q (w 0x73215ec2bd0e06 0x45c32245498342 0x2776115898a937b 0x19124efc4a30e89) (w 0x1dc34849e1820a 0x279628b827893c7 0x9ec4f1883d0c4d 0x8ac0e481cf032e)) (q (w 0x1a4437d8189057a 0x3843b249e38d4e 0x1aec0d081c893cf 0x8ac353818913c6) (w 0x1a6a4f1c6910df6 0x27644f149e98532 0x278e177830a93b3 0x11ea4f5c2e908fd)))) (q (q (q (w 0x92c30349ed892e 0x1e24188869100e6 0x27c63f3869093df 0x1f9c4f9c19708f9) (w 0x181c12589f58d22 0xddc26e870b0716 0x1c0c24a822b13de 0x11ec174849713b2)) (q (w 0x25f424b89d90e06 0x1376194832f0666 0x8ac0cb81d313e1 0x181c125848893e3) (w 0x13744f7870b0716 0xca4197833312fa 0x73c0c486a693ef 0x1dcc348868500e6))) (q (q (w 0x8ac4fb8251049a 0xd7c25088ee93ef 0x1ea63d4828293f3 0x27da4fdc38b13dd) (w 0x13744f8848305d2 0xca4197833312fa 0x13764ec8703092e 0xca412589fb0ee5)) (q (w 0x12224f8c333065e 0x27c24fbc4dd09b6 0x1c2c4fb81d31032 0x25f426e849709b6) (w 0x1c0c194832f0666 0xba423d44db93b2 0x1dcc385838b13de 0x136c24b824b049a))))))) (q (q (q (q (q (q (w 0xccc4be89d90e06 0x73226ec329065e 0x13744fa49ef93e6 0xccc4be84970456) (w 0x27643818329065e 0x1d44df44db89b6 0xcbc19489d689bb 0x1d44f7497d8666)) (q (w 0x1a4412887730456 0xccc4ec8703049a 0x275e24b8329065e 0xe2c26c849b0e1d) (w 0x1a14115824b0ee6 0xca419989d70e16 0x1dd437d49d7865e 0x275c23e8691032e))) (q (q (w 0x276438184970456 0x27be1d384f493af 0x8ac128897d0ee5 0x1224199832f0652) (w 0x9fa4bec9d70d22 0x162413a49db93b6 0x994066812f01ca 0xf022c4c2530e82)) (q (w 0x206418549f181e2 0x122c24b858908be 0x126c24f838b0e06 0x135c0ea81d309b6) (w 0x92c3b9838b09b2 0x1a14126870b0456 0xca419989d712fa 0xc020eac9d9065e)))) (q (q (q (w 0x9ec241810b020e 0x25f40e981d50d76 0xaf4197849713ae 0x1a9c26d89d90e06) (w 0x15602a880083ab 0x1b3215ec409089d 0x1d3413944db892e 0x3bc43287a684e7)) (q (w 0x1b3624b89c28b13 0x118a3b9c10304f5 0x1c4a400c1fd0402 0x95c3fa48198e32) (w 0xbbc49b497d84aa 0xbdc079882a926f 0x270e2b085749057 0x275e1e789230261))) (q (q (w 0x12e02581d10381 0x1d120e8c35f0bd1 0x62445749d9896a 0xe1c26849f38936) (w 0x27de298856c93eb 0xfd43fd49fb92ee 0x27fe20b877893fb 0xb22437c2ef10dd)) (q (w 0x68449b4a0183aa 0x1aec4dd8a009407 0x1c4c2778670940b 0x282615988e0940f) (w 0x1362505c0df0265 0x14c1814a0d8702 0x65c3df86a6941f 0xba403b86fb0906))))) (q (q (q (q (w 0x1a4427183770f12 0x125c0ea84df090a 0x2846313870b092a 0x23f4188806d1075) (w 0x1cf438c827508e2 0x94c367848b0ee2 0x344067891a9427 0xa5c13389b7142b)) (q (w 0x284c15282a7058e 0x13dc48a899f09ea 0x115435382530e1e 0xddc367848b0df6) (w 0x125c27187030de2 0x281438581d5092a 0xf2415288d8940b 0x1b941e9870f1402))) (q (q (w 0x1cc18882e905de 0x1c0c502839d0c0e 0x125c27183771422 0x189c38581d5092a) (w 0x99c0fe85748c0f 0x1b4090883b0e82 0x236612986cf0916 0x9dc15482a70622)) (q (w 0x94c23e81970ee2 0xba41bb84970d4e 0x125c0ea84e113da 0xfd421e49ed892a) (w 0x122c47e85b11403 0xa6c4db4a058d9e 0x1d143fd8930936f 0x20d450982a7136e)))) (q (q (q (w 0x122c22a84f5122a 0x13dc4cf82530d9e 0x4844f488d89263 0x1a9c49886fa91b3) (w 0x125c0ea84e106ee 0x27a64f68703092a 0x1a4423d80771135 0x9aa26dc49709b6)) (q (w 0xb8422f852b019e 0x119402e81de93db 0x65c3fc41df8626 0x99412a827d0ff6) (w 0x115425481df08be 0xfdc37d81d50d9e 0xa5c3ab850b07ea 0x13dc0ea86a70586))) (q (q (w 0x77e26d87031376 0x674502860f13d9 0x1efc16e88af039e 0xc4c367848b0312) (w 0x1e2417682f300ee 0x1a4405486a70df6 0xca419783a103be 0x13841bb84db0e06)) (q (w 0x1aec24a849703aa 0x1484378870f13d2 0x31427a41df8e16 0x14ac06782570252) (w 0x99a24ac31305c2 0x33c12b84db8f4a 0x281424a806d0a56 0x75436782f305da)))))) (q (q (q (q (q (w 0x1c0c22a891509ee 0x25dc2b58a04892b 0xc4423980650976 0x1c0c22a8915092a) (w 0x16ca24ac6bb1376 0xa3c13384f5019e 0x1c5c28c85b10ff6 0x142c21a83f50952)) (q (w 0xde416182970eae 0x1aec4dd893b092a 0x13dc0ea86cf0916 0x1c0c22a89150386) (w 0x138629a85b6892b 0x1a6c3ab80cf07ea 0xa9442f47f98d9e 0xa5c14c82c31236))) (q (q (w 0xc1423281910ff2 0x754367848b05e6 0x26dc4cf89310f0a 0x115427b825309ea) (w 0x1a6c06887f893d3 0x1d14152874a8ff3 0x1fe414b82990586 0x122c4f48847034e)) (q (w 0x1e1448a81d50d9e 0x26dc4988379133e 0x115427b825309ea 0x1bec3538703092a) (w 0x1484378870f090a 0x1e160678994892b 0x1c2c24a8469090d 0x1fe612a8264890f)))) (q (q (q (w 0xbe2307c60f113a 0x105c47e80430b52 0x1e24463812b05ba 0xe240b688cf1206) (w 0x73c44a85bb0c1e 0x1a9c24386fb0312 0x1c3c27b86cf0916 0x1a4403b85210de2)) (q (w 0x77e38581df092a 0x121e20c84bb0a31 0x77e31381df0c0d 0xb8a24ac0291195) (w 0x112a303c5350b46 0x2602307c42707a6 0x1024307470b8b76 0x26de20d89949263))) (q (q (w 0xbbc1d2841b077d 0x27b629785da93d3 0xe3a502c9b10ead 0x4343e9438f8b72) (w 0xc4c19f8442821b 0x230c22145b986fe 0x206a3e9c37f05ba 0x205c40dc29703aa)) (q (w 0x230e0ef870f09ee 0x16f446183df1361 0x26cc367848b09b2 0x1c3c27b849b0a12) (w 0x15640b848c383be 0xa1c509c5791423 0x13dc40b848b0e2e 0x8bc11682310e1e))))) (q (q (q (q (w 0x285e0ef86911186 0x2866190855b02e1 0x1a9a50dc6cf0916 0x26cc50d833f0ef6) (w 0x126c28483df0462 0x285c0ef870f09ee 0x230e37d86911186 0x1e2250bc3570f11)) (q (w 0x12dc26b4a1b85de 0x27340ef4a1d86a6 0x9c13188ca939b 0x4ac09681cf0082) (w 0x273428587e700ee 0x1a4438784f70d9e 0x1e22461c8c30c4e 0x286c0ba84f5076e))) (q (q (w 0x1d142e5828f083e 0x1d5c1ef85af0aee 0x8bc11686cf0916 0x1cf424d84a1099e) (w 0x13dc46184cd0a32 0x77c34886270e1e 0x1cf415281d50f4a 0x77c38788c3099a)) (q (w 0x13342678519142e 0x189c0ef870f09ee 0xc4a266c6911186 0x206c28545cb80ee) (w 0x26c240dc70f09ee 0x172a461c6cf0916 0xf7c461833f0676 0x13344d985091036)))) (q (q (q (w 0x189c348870f09ee 0x83c0e644cd83be 0x15d40cf852a9037 0x75444487169187) (w 0xa5c26484330a46 0x13dc0ef89cd0a16 0x1d1414c86a69113 0x10d426c822d045e)) (q (w 0x142c1fa83f71112 0x13dc4e685091366 0x1b3c24584cd0e1e 0x1422266c69103be) (w 0x14d2444c4f907be 0x142a4e6c0e901da 0x1d1450bc4fb0532 0x287e25c85749437))) (q (q (w 0xc02510c1f90e89 0x6dc366827b00ae 0x20dc38146cd865e 0x77c38784cd0d9a) (w 0x118437d4a23876a 0x216c0d585690aee 0x77c367848b0fda 0xe9427584cd0386)) (q (w 0xf141e0820f008a 0x288c35d80ef12ae 0x1c3a42dc627054a 0x216e42d8a238e2e) (w 0x13dc512c8170df5 0x28a6071888a944f 0x166451382970812 0x77c1e988a912be))))))))) (q (q (q (q (q (q (q (q (w 0x1b943788645084e 0x1a9a42dc70f10b6 0x20bc072827504a6 0x3940cb88509153) (w 0x135c0fd84d0944f 0x142414388be9457 0x12dc37d849b102e 0x122c27b85190972)) (q (w 0x77c42d870f0d9e 0x14aa37dc70f0e2e 0xb74185485b85e2 0x28b62b88568917f) (w 0x1d5c517c4a11361 0xacc16182970a16 0x142419d84d09463 0x1f644a34a338942))) (q (q (w 0x107420d85171466 0x1bec367848b09ee 0x189c4dc81df0e1e 0x28c43224a358d76) (w 0x122c27b841d0836 0x1b9437d81d50d9e 0x1a9c51a81df0e1e 0x26f44174a318dca)) (q (w 0x28b651681aa937b 0x28960ef8a250e1d 0x26f251ac0a90745 0x26f637886fb081e) (w 0x135c2be8a350465 0xca415485170a5e 0x70c264848b065e 0xddc0ef86fb099a)))) (q (q (q (w 0xa64204844b1152 0x1f644de86bb144a 0x1bec20784f707a6 0x28c437881df0e1e) (w 0x148c16443298d4e 0x77c26484cd83aa 0x1bee19482a50866 0x120a454c2b30591)) (q (w 0x9d40cb88d91136 0x22a435d82530ee2 0x191425c8703070e 0x13dc28d89650a46) (w 0x10cc26481d5092e 0x77c38786a70df6 0x4ca0efc6270652 0xe2c42b432987b2))) (q (q (w 0x189e01883b2892f 0x272a37dc3d903bd 0x9ec40f813300aa 0x26ec37d883d03be) (w 0x20c2cc483d83be 0x4cc49a813901f6 0x33437d89d50d22 0x94c0ef869b04ca)) (q (w 0x20f435d86a70c8a 0x1e603c865c907b 0x50c019871b0b32 0x37c1d9815502b2) (w 0x1bec0ef81f10812 0x1bc4322883d052e 0x16660cb827883e3 0x1fb432ec4e908e9))))) (q (q (q (q (w 0x24dc38146f18962 0xed43b986cd032e 0x1fc4ed46cd83be 0xacc081816b009e) (w 0xa7a027c1df065e 0xb1a03fc52f0b0e 0x10cc0ea82970a46 0x1bee26482a503e2)) (q (w 0x242ba80f10d85 0x99401381890306 0x105c367848b0d36 0xaa4153825303e2) (w 0x1c0e03a83108d9f 0x12fc22082eb02de 0x77c08e848b1286 0x17a450181f1082e))) (q (q (w 0xa6c2bc835f0ab2 0x1bec38784f71356 0x122c15382a90d9e 0x288c35381f1082e) (w 0x10cc217804f0d76 0x105c1da8333065e 0x13e322869103e2 0x7c420b82b30d99)) (q (w 0x7c421984cc865f 0x271c38743338992 0x34a199c1f10666 0x7fc1d385750a76) (w 0x9c27b850b123e 0xa5c34d82650e1e 0xa9415382a90586 0x77c08e81d50916)))) (q (q (q (w 0x1aec1998a2304a6 0x1a9c0f88417065e 0x14aa027c645009e 0x69c41541d581e6) (w 0x83c10b847483e3 0xcce10084d8865f 0xf5409980df03bd 0x122e1ea8a0a885f)) (q (w 0x77c027842f0dc9 0x77c02786e513c2 0x18c0768128809f 0x14d417b83c283bf) (w 0xf8c27a442f939a 0x13361ac873287c7 0x1332322c41d077e 0x8240d644cd86ae))) (q (q (w 0x1cf2348c1cb039e 0x1140e546a7854a 0x1b3627d850a8d77 0x1362367c4d10e11) (w 0x5140b146e583f2 0xc8417885348df7 0x1dce0fc807e8e1f 0x1c5c14382170555)) (q (w 0xbac190482b8e66 0x13d241ec2d1139a 0x6f424048d9851a 0xac40bf81f4923f) (w 0x13c13f8281055a 0x234e01088d2926b 0x250e0108027039d 0x26ee249849109e9)))))) (q (q (q (q (q (w 0x13424dec5690d21 0x1c324e3c35106b2 0xc824e5c48d0eee 0x7ec0e749d589fa) (w 0x278615982c493b7 0x1c7a460c2a71181 0x1c7e0c482530306 0x1472511c09900b5)) (q (w 0x1352512c4ff050e 0x135611681cd0426 0xe741cb80170149 0x13c227816b0722) (w 0x28c62d78174814b 0x15d251ac17509e9 0x1fe251bc22f045a 0x15bc0d647f98532))) (q (q (w 0x15be17582ef0642 0x72a35dc03f0d75 0x1aec1e180410076 0xc841a084d88d77) (w 0xd042564a3986fa 0x28f607880c69477 0x6844e9851708f1 0x68428a864a947f)) (q (w 0xc4228ac27704ea 0x12c451a464b8076 0x3c442e45138a26 0x7d602781f490bb) (w 0x1e2a396c04f0e59 0x13c3ef478b809e 0x1ece02787b28fbf 0x202a402c04f1009)))) (q (q (q (w 0x13c009480b809e 0x1b4e02786d28027 0x5a416c04f1059 0x13c00d4017809e) (w 0x91e02782468037 0x209a3bec04f0ef9 0x13c39f4827809e 0xcee19d830a809f)) (q (w 0x3d239fc25911b1 0xf0a07ac173017a 0x175a51ac0f305e2 0x13ec4474a4181f6) (w 0x290e009861a911f 0x1cf2089c11304f5 0x2212522c213041e 0x6c2eb48858a5e))) (q (q (w 0x22a612688a8948f 0x290a4c6c2531319 0x292600d8a43802e 0x174a525c0610621) (w 0x13a526c0130036 0x293e16582c5055a 0x9924bbc8ad12ed 0x5c5234a5189da)) (q (w 0x29442864a478026 0x6400885ea94a7 0x7d404985ea94ab 0x5640aa81450286) (w 0x2740584a5594aa 0x17e02f812a94af 0x35e06b80dd0bf9 0x7d206ec14503e9))))) (q (q (q (q (w 0x16a15bc2b9056e 0x291a02dc1b10142 0x2932050c3930732 0xab40fa41b1802e) (w 0x12d625a84d6948f 0x2174526c20f0355 0xac45234a598e6e 0x291e25c851a8563)) (q (w 0x296e21184291491 0x1df252ec1ff04c9 0x14b40fa477d8a42 0x12e4269452d856e) (w 0x22a629088a894bf 0x26a2530c7110c92 0x11d43804a63854a 0x12442478197036e))) (q (q (w 0x201411b87de94cb 0x94c4dd4a4f949e 0x29a6081863294cf 0x85c535c2011109) (w 0x29be19e830a94db 0x202243bc07b10ed 0x3ec2f548098962 0x297e44a8a5e94e3)) (q (w 0x277a121c24310ed 0x102c00d48778942 0x215c4ba49df8806 0x100c4ef8a4294e7) (w 0x277e13084648807 0x2902521c0650251 0x12bc23f4a418202 0x29c60808a7094eb)))) (q (q (q (w 0x12aa53bc05d0251 0xe3422149ed93da 0xb0413e4a7982da 0xae615c82828583) (w 0x54a229c39708a5 0x5fc0ec4a7b828e 0x69c4c04a7d82fa 0x29d61748a7494ff)) (q (w 0x1fa4e1c9c30325 0x2a0e1438a8183fa 0x1c7a542c3890621 0x28fc1df471f830e) (w 0xc060298300947f 0x118a41cc3891071 0x1d43cb4a878312 0x1e360b6878c8f2f))) (q (q (w 0x2112038c16d00e1 0x65c53a4a898206 0x2a2e081813694eb 0x6b2031c0630255) (w 0x6ec15c49f793ee 0x12ce25989d88573 0x5224ecc18304c9 0x19c0e6414987de)) (q (w 0x12e10d804a87df 0x29c210dc3d5124d 0x96c51e4a718206 0x21de2468876947b) (w 0x19ba259c48f0965 0x1452c466f834a 0x2a3615388e694b3 0x15ba316c1890c59))))))) (q (q (q (q (q (q (w 0xb3c51c456f85e2 0x28e61d38a3c859f 0xb3a2b7c2d10add 0x1bc4ca42cf90b2) (w 0x8042694a3d8702 0xadc420852c951f 0xc2c51e830e9083 0x2a460a38166947b)) (q (w 0x147a549c18704d1 0x105c3af827314ea 0x1d7c174848084e7 0x2a5e12b8268952b) (w 0x112a54cc0ed0781 0x130c2724a9b8726 0xd601a83b2953b 0x159c348c1870d21))) (q (q (w 0x159e2a985510a52 0x2a7e04580e302b1 0x2a86214809f02d5 0x13622b3c56702e1) (w 0x7d2551c1ff03ee 0x6dc1b6421d843a 0x2a961c084d086db 0xa9425787a908fd)) (q (w 0x2a5427587190a32 0xe941f547a9882e 0x127455243eb8836 0x1d1a54ac8d10642) (w 0x1d1e0c8864f05c2 0x1b0c1d284610b61 0xb9a552c3610782 0x152c0a04aa7868a)))) (q (q (q (w 0x99a2a5c3c107d2 0x12bc2414aa984aa 0x2aae1e2873905d2 0x1c8c25789eb0b11) (w 0x1666077859901de 0xe9c51c854b0ad1 0x1b414389750356 0x19ec34d820f00ca)) (q (w 0x1ab412989b904ee 0x25d22a5c0ef04da 0x29d439c467b874e 0x28e63c3895713d7) (w 0x1f12556c0db0c35 0xaa433d47c581b6 0x1ab44bf89570782 0x28e233dc0ef04da))) (q (q (w 0x9ca51cc41701de 0xf12139c4170e32 0x3cc13b8aaf808a 0xc4416e870e9563) (w 0x4844ac470f8626 0xd64472494f929e 0x23961e287390d86 0x26f2559c0650255)) (q (w 0x49418949bd8a52 0x2ade2cd82e2956b 0x18a421c0e51085 0x3b4559406381da) (w 0xf0410b87189567 0x219a472c8e50e72 0x60c0044ab9833e 0x2abc33d40098312))))) (q (q (q (q (w 0xb6233dc0ef12ae 0x94c0044aaf866a 0x18d2004c26d0d5a 0xe2c5254abb81de) (w 0x2af61d283c09497 0x14e40694abf8836 0x2b060b985250a73 0x136426b84a5143d)) (q (w 0x12962d88a370702 0x287e560802704c9 0xf024f8c3a713e1 0x3d656080f5074e) (w 0x1dc2561c0bd1581 0x25c2562c2a90332 0x264059497181fa 0x1454107835e958f))) (q (q (w 0x3c439b885d13e2 0x94c2df871f074e 0x14563a0869b03fa 0x145439bc0f310e9) (w 0xee4289451584a6 0x13fc47382750a3a 0x1cdc38f8531054e 0x1f84135451384a6)) (q (w 0xd7c47748758cb2 0x287e50f869a91df 0x195a564c2530da1 0x13bc1df465784a6) (w 0x22fe1bf88be9597 0x2272566c3a50641 0x1cc5424acf8412 0x2b4e16d877a95a3)))) (q (q (q (w 0x119256ac3970361 0x11420c5c18b05c2 0x28fa232c3910852 0x1ff60d082ef0ffa) (w 0x14c251fc2a70af1 0x9c438c4ad78d76 0x2b6649b871d0e26 0x2b6e56087731285)) (q (w 0x7d256ec2130e89 0x27c4560423f847e 0x2b86081885095bf 0x2b8e3f684eb0e25) (w 0x2672378c1a10de1 0x1f8a4cec4b10342 0x2732572c06f05c2 0x1ac3de4ae780d6))) (q (q (w 0x2ba627986d080d7 0x2bae28c8217097d 0xeca38cc4eb0e32 0x37c0974aed81be) (w 0x14ac2aa4aef80ba 0x2bce292859a95e3 0xbbc27789770789 0x3c40ea4af58e26)) (q (w 0x123424786ce83ab 0xc2c01282e28d9f 0x33c29a4af78622 0x94c50f4af981a2) (w 0x8c0128466943f 0x2bee1778790804b 0x20ca57ec3d90895 0x7dc403486590ca)))))) (q (q (q (q (q (w 0x23ce03688f295ff 0x2c0607682f70789 0x27ea39ac3a70e69 0x1fa24fdc2ef0cce) (w 0x11e217bc0ed05ee 0x11e2581c7e904e2 0x145c3f44a27944e 0x3bc2c48b058e3a)) (q (w 0x11ec02c847c960f 0x6b610981ac80b3 0x2b8a584c1bd0225 0x14bc2be4b0b882e) (w 0x2a1e54386f8961b 0x1b3e38483870d9d 0x122a587c3d30791 0x11d2588c6b90216))) (q (q (w 0x298a589c491091e 0x14842274a63852e 0xaac2cb85d0962b 0x79c0f4831d083e) (w 0x124c28d88bd063e 0x11ca18ec433091e 0x2142249c491091e 0x1746321811714ca)) (q (w 0x22f43c484351395 0x45c2e8868f120a 0x189445e840f0c86 0x1b8c588831d0dde) (w 0x344295431d8d72 0x21460cc88c28ba3 0x230e21184010895 0x12aa4e5c4291535)))) (q (q (q (w 0xd4c5654a658682 0x9240fa4a9b923a 0xf3c21683029597 0x20ec13b4b11879a) (w 0x94c06780d110a2 0x2c66039812c962f 0xc4258dc95f0605 0x2c7e0958b1d920e)) (q (w 0x1dc3df8209039d 0x29dc0eb4b218312 0x18e253bc17f02fa 0x5c1814b23884e) (w 0x249431c4b2586c6 0x106425b851e964f 0x46408882d68a3f 0x128c24d89889653))) (q (q (w 0x276614d89d89657 0xf0207acadf01e9 0x15d41f0817704de 0x230425b821710ee) (w 0x13dc39987170fda 0xee413a426f8946 0x5dc2bc8259111e 0x16c42d78a4712ca)) (q (w 0x9bc20e83df128e 0x9be251834309ee 0x11da56fc3f50641 0x2314095803d007e) (w 0x2cbe16c83c8965b 0x2152598c41d1361 0x1f7c0ac4385870a 0x2cce3ef82c490ab))))) (q (q (q (q (w 0x112a53ec24d14f9 0xf7c1df4b358812 0xcfc19d4b37874a 0x1cc6398841e8677) (w 0x143e1d983f30a1d 0xf3a59cc2710e39 0xf54085821b125e 0xb6c22f850e925f)) (q (w 0x2474176830a8a1f 0x2cee1ab8744923b 0x2cf60d382f308f1 0x1794395848b0c21) (w 0x184400a80110032 0x7402e8a84967f 0x4400c895b025e 0xb6c425495b802a))) (q (q (w 0x102409883b300ba 0xbbc4ad484b87b2 0x1ff42e9495b8c22 0x37c425866512b6) (w 0x184400a80110032 0x9d41778b048ffb 0x2cfc3fe80e504a6 0x212e1818b0e8ffb)) (q (w 0x18e24adc3630605 0xacc31c4b0594e2 0x540088019167f 0x2d04582827a9683) (w 0x4400c87fd0bd6 0x1944308817f002a 0x11cc27484868ffb 0x18e2582c4bb05da)))) (q (q (q (w 0x2d161418b43822e 0x2cfc5a3c17f04f9 0x5400880190bd6 0x2ac0e18232967f) (w 0x15fc23e83110912 0x1d142b8866d06b2 0x8342578a170966 0x126c26c84d10b76)) (q (w 0x19f430d83f707ea 0x19cc32d817f0992 0x4400c85d5070e 0x2c341194b49802a) (w 0x1364268820d161b 0x10f25a5c49b0532 0x2d261c387b71692 0xfdc3a28a170ca1))) (q (q (w 0x2224339865b0eee 0x4400c85d50936 0x16ec1ae820d002a 0x175424d84d909a2) (w 0xe1c00a80110032 0x186a5a4c67d1692 0xfd44844b4d8d36 0x34406789809213)) (q (w 0x268c4ec819f0532 0x196c59087bf0ed2 0x94c03b81890ce6 0x260620483b28f7f) (w 0x212a5a7c3470899 0x2a62425c32d0842 0xfe429883a50836 0x2a662e080d1019e)))))))) (q (q (q (q (q (q (q (w 0x2cfa5a0cb41168d 0x205c286850b04de 0x19f427b86730cb6 0x1c6c4e5833484df) (w 0x51c1ec83b30696 0x2c5c0ac81550c22 0x2b1428a8575019a 0x1024339865b03da)) (q (w 0x21438d45158c5e 0xf643b281590766 0x21620481ed01be 0x19ec46a85171465) (w 0x26e42a582a901a2 0x145432680850bde 0x19cc32d8b410bd6 0xa6414d829709ee))) (q (q (w 0x5433e861b04de 0x2d2433280110032 0x2354107883e810b 0x12c44b288371466) (w 0x9bc14d8299010a 0x186c339865b09ee 0x5400c80110cfa 0x19945938610810b)) (q (w 0x4404285e51692 0x205a0f6c0150032 0x1efc18880731696 0x12c4336848305d2) (w 0x5fc2ea849b09a2 0xddc27b87d90ce6 0x2d24332893106ce 0x179430d81ed0c5e)))) (q (q (q (w 0x5400c8011010a 0x7b633e84c903e6 0x9be09380e50ea9 0x7b42f58a090c71) (w 0x4404285e502fe 0x2102042c0150032 0x120c2f641ed822e 0x9e425784b1032e)) (q (w 0x39408b85eb0e46 0xd9e04282d907a2 0xb641e8840f0f6d 0x12842844515810a) (w 0xb6439583d08cb7 0xb641e74673876a 0x1c6e1ea8753010a 0x115a391c3d50795))) (q (q (w 0x115e4818a790832 0x1dc2e587671075 0x115c119899d0342 0x15d42b8835f0afe) (w 0xe1c4c584d103f6 0x109c58747538962 0x173c3a98767931e 0xcc419582d9059a)) (q (w 0x1c6c2f78085064a 0x20fe31c82a9054e 0xcc419582d90ecd 0x1d9e31c8085064a) (w 0x120423d8225098d 0x21063e785d2844b 0x7241178b17146d 0xa9c30d81890b7e))))) (q (q (q (q (w 0x6ec0d985eb0ba6 0x1c6c2f782cd0b9e 0x14524cec1970baa 0x94c13b80e5023e) (w 0xa5c5a645158c36 0x74c3b385150586 0x17bc15285eb037e 0xb6419582250e36)) (q (w 0x26740cb84c9010a 0x74e2448224837f 0x132404282d90656 0x2d120dfc1bf036e) (w 0x8ca28ac1bf054a 0x15c41af857f08ae 0xe1c4c584d103f6 0xb342e781c30ece))) (q (q (w 0x120c2638207095e 0x1c6c2f782a7037e 0x132404282d90656 0x1b4222bc5150bd6) (w 0xa9422b85d30f4a 0x17540df8483043e 0x132404282d90656 0x186c28a85eb04a6)) (q (w 0x20fc5a185ea837f 0xb64399840f07a2 0x6fc2f684b1010a 0x2743ef41bf8bae) (w 0xd9e1b38638843f 0x6fc20787170bad 0x20820dfc1bf06ce 0x10543a24367819a)))) (q (q (q (w 0x110410683f707ea 0x115e26884d90886 0x1f6414d818f14a1 0x1c6e25886708a2b) (w 0xe041bd8acd1319 0x12bc0e184d10356 0x17b424084830912 0xb6416685cf0992)) (q (w 0x175c2ea849b0c36 0xc9419581bf11e2 0x1d9e0cb80850662 0xbbc33388f31235) (w 0x15d41af856b0ece 0x94c4dc8277041e 0x145416685cf01de 0x175424d8a170bde))) (q (q (w 0x6fc47885d70c36 0x21419883250656 0x12cc4448b008ecf 0x115447982dd13f6) (w 0xbbc4f988b50cee 0x122233bc49b142e 0x120e241847b036e 0x1e960cb81b71081)) (q (w 0x20861d28889077d 0x2c342648207098d 0x1e9424084890386 0x12bc26884d30716) (w 0x17ac33b85ed0906 0x126c28a8a170ece 0x13242f7861b0baa 0x175c16c82cd0b9e)))))) (q (q (q (q (q (w 0xc9419581bf11e2 0x2bb2263c0850662 0xfd428ac98f07b2 0x1eac342467787e6) (w 0x175c16b84f90cee 0x21419883250656 0x27fc4784685898e 0xcc4192832b037e)) (q (w 0x7542f54767810a 0x266c24183c505c2 0x1d142f6843705d6 0x83425984570aea) (w 0x134426c8a17095e 0x186c3ec85d50936 0x13241c3876707ee 0x175c16c82cd0b9e))) (q (q (w 0xc9419581bf11e2 0x6fe34280850662 0xc9419584c70a2a 0x102404282d70662) (w 0xc9419581bf131e 0x26020dfc0850662 0x13dc0df433187b2 0x13ac1e141bf8bae)) (q (w 0x4ac24a812c88af 0x1f404185e48907 0x12ce0678528892b 0x16ba263c7c90da1) (w 0xfdc221451585d6 0xdc01a468586fe 0x2e41b480b0806b 0xda611d87de806f)))) (q (q (q (w 0x1e723b3c42b0799 0x33c4ba479d8fbe 0x11ec1b883c88f4b 0x194020812a86e3) (w 0x174606785d08f93 0x4a41fc077163d 0x21062068405006e 0x23c620684050025)) (q (w 0x4a3f7c2fb0fdd 0xd601a84070802 0x1eba229c40708a5 0xa6442847af80ca) (w 0x276406780d110a3 0x94c13b87410ed2 0x260619c82e291e7 0xcc24c6c4210799))) (q (q (w 0x7dc135433181be 0xd1c524498f83f2 0x100a1b2c3ed06ca 0x18ca1f6c3970722) (w 0x109c319499d820a 0x4540878b2e9397 0xe5c52449fb879a 0x100c2264a518722)) (q (w 0x17e253cc8110fee 0xddc1ce86af0e06 0x264e4c9844e8e07 0x2b3643b83f90a11) (w 0x283a576c117105d 0x7dc4574a0f86de 0x20a20fbc49f100e 0x2512414c7df0376))))) (q (q (q (q (w 0x1f7c163494585fe 0x2cbe27c8940964f 0x2cfe15382a91109 0x13625a1c1150c65) (w 0x43c1954b45845e 0x2cfe1008b3e968f 0x29225a4c14702d1 0x8f43ef4b4b828e)) (q (w 0x1b4a11ec78b1016 0xa0a1b4c80506d2 0x45c1e842ad855a 0x1b4032852a8da7) (w 0x5a25a8cb1f169b 0xf2210fc2c3043e 0xd1c1b2839f075a 0x9d42b48a4c875b))) (q (q (w 0x1fbc2014b5384ee 0xeb61a383ad088a 0x1a7420489ff0d3d 0xeb635483f3075a) (w 0x5b430a43ed87da 0xd8c47589ad0bf2 0x110c31984051492 0xd1c1b283f306ee)) (q (w 0xeb61f6869f075a 0xddc1d687cd0d39 0xeb61f6869f07e6 0xfb61ca84051491) (w 0x110c1a3816d0bf2 0xfb2201c3f306ee 0x41439143ed868e 0xfb41d083630c66)))) (q (q (q (w 0xd9421984030c2a 0x111453c43a1868e 0xe8434f844706ca 0xa5c4d084d68743) (w 0x111c3ab86c712ca 0xe8435483f306ee 0xfb635583ad0d46 0x1d244b28b3f0d2d)) (q (w 0xe7c1e444038eae 0xe841a3836507da 0x18cc369840287db 0x1aa41f68445073e) (w 0xfcc1bb86a50742 0x1a8c355834706ca 0x102434f4347875a 0xddc1a3869d0f9a))) (q (q (w 0x167c57b434787e6 0xe7e17383b286cb 0x29221d0c8ad1231 0x186a1d6c42b085a) (w 0x12e42bc43ed821e 0x10c619184308807 0x18ca222c41910d1 0x2bac28e4447875a)) (q (w 0x14641ac830a8e47 0xbe21acc41906f2 0x24661858313007e 0x268620c83790879) (w 0xa1c2848a6d0e65 0x26b627b87170eae 0x29b61ec80df0271 0x29e622883470899))))))) (q (q (q (q (q (q (w 0x2bae1f380c1134d 0x1d4259fc2ff079d 0x2dc1cd8a49075a 0x1cb23a8c9030bf2) (w 0x1944058816b011a 0x2d5456885f896ab 0x14c174840f0c66 0x18ca5aac057009a)) (q (w 0xbf41268b550ea2 0x1d4602b804d00a6 0x11e454688570ea5 0xe1c319873b0d2e) (w 0x1a643a886a90d8e 0xbfc35182e90d4a 0x17e412880b68e77 0x1e641bb83890d52))) (q (q (w 0x1cec33f80770622 0x1cee026805305d2 0x189a3a8c1110501 0xeb41e6462781c2) (w 0x2674319840d07aa 0xb6c47f83ce8ea7 0x1d4c06f88ff8766 0x1d4e4ce805d07aa)) (q (w 0x15ea5aac2510171 0x15ee1ea899d0ea6 0x111a3a9c0e31559 0x4541f6499d881a) (w 0xe1c12786a887db 0xc2c556c0b90cfe 0x23fc174805d00ee 0x233c2fc83ed079e)))) (q (q (q (w 0x10c41a2834b05ca 0x185434f83b305b6 0x26744e584470af6 0x17e41bb8aac888f) (w 0xcc467830b0f22 0xf3417483ed0062 0x1a7c16d83c90c66 0x23fe223857b0c2a)) (q (w 0x9d413c825915b9 0x26b420989470e7a 0x45c34b89ad0832 0x39410084a70c66) (w 0x1aac35087570eee 0x23fc1d983f3079a 0x111c35286990d3e 0x2676197851a91ff))) (q (q (w 0xc2a556c40911fd 0xf2416d82e912aa 0x111c47f8aad0766 0x16bc2ca882a888f) (w 0xf3c39d87529057 0x1a7c2bd8615088e 0x23fe29084528e77 0x1eac49983df0e61)) (q (w 0x1a6447f86a9106e 0x10cc19b83b50d4a 0x1a8459f86a308aa 0x1d4c39d86ab09ee) (w 0x2d0c3a9473b888e 0x1db239dc4470e76 0xbf43b6ca49080a 0x18cc1d681150796))))) (q (q (q (q (w 0x111e39d84470ea6 0x90c02d80dd02c9 0x2c202dc1150132 0x22c0a9824b02b6) (w 0x16c3a983d107da 0x101453d405b8ca2 0xd1c1b1805a81bb 0x374524809f0166)) (q (w 0x18cc03985f900ba 0x16a121c57b0c2a 0x50c0a6861b05fa 0xfb402e809f02ca) (w 0x185403985f90116 0x18cc121876d0af6 0xbf45a58164829b 0x1d4c02d81150132))) (q (q (w 0x1cc2fc814d075e 0x15ec30a863300ba 0x2c74094405b888e 0x16e2bd861500b6) (w 0x1dc3c489070251 0x15ec30a805b0cfe 0x22c02e80b280b7 0x2ce07283ed0252)) (q (w 0x22c47c890f1595 0x50c0a282fd0c36 0x27c059816507a2 0x1db42bd86150ca2) (w 0x17e41c386a906ee 0xf4c34f805b0712 0x23f202dc633088e 0xdc52440b396a2)))) (q (q (q (w 0x334125808b01ba 0x16c31983ed0102 0x5360b68962806f 0x90e13c885f1571) (w 0x51441688e90a45 0x27c12182a502d2 0x22c06e88271492 0x5342fc80370cfe)) (q (w 0x1b4c1f68697003e 0x1a6407283c70c66 0x3342bd86150ca2 0x111c1e9869f00b6) (w 0x59c04f8b4a806f 0xd1c05a416982d6 0xa8c0a8815902ba 0xabc396882d011a))) (q (q (w 0x17e4328863302d2 0x1a7c0668037029a 0x15ec30a844707a6 0x10c241415180b6) (w 0x5761c488cf0622 0xde4152874b0b61 0x18cc188853b02d2 0x1a64000804301aa)) (q (w 0x35605e81210d4a 0x3542418905061d 0x47c2dc815d0bf2 0x16c01b81510242) (w 0x1a7c2bd86150d32 0x1aa201bc44707a6 0x142c40b8499069a 0x186c17286ab09ee)))))) (q (q (q (q (q (w 0x54c0ac8143052e 0x16e3a9808f081a 0xdc17f86a10c66 0x5940a2882c81ab) (w 0x14c02686330162 0x19441e380d50606 0xdc0478323088e 0xf4408a805a81ab)) (q (w 0xdc06a86330d42 0x1cc1c48b1e806f 0x185401b85f902da 0x111c1e9869f0af6) (w 0x56448787de806f 0x16e3288753011e 0x16e02d80990169 0x17e41f98251011e))) (q (q (w 0x15ec20786151206 0xddc01b8633075a 0xf4c34f83870d52 0x26b435540d5888e) (w 0xdc20786a501aa 0xe6c128805a81ab 0x1f7c3cd405b811e 0xb0a0a8c23b105a)) (q (w 0x19440a8815702c2 0x13dc40b86a082bb 0x1aa40ae82970d56 0x10f41f9808f00b6) (w 0x17e431983ad01aa 0x1a7c01b840f1206 0x15ec30a844707a6 0x16e03a816e806f)))) (q (q (q (w 0x2a6a06ac0d10965 0x80c10e415d86a2 0x248c1e741618526 0xe9c51e416586d6) (w 0x8c3a04169874a 0x1bea101c7bd01a2 0x58a10ec82d055e 0x514141823b8fba)) (q (w 0x9e63d181288487 0xa4e3bb88211361 0x117c53289171301 0x742157c02b03fe) (w 0x1c5c3918a25042e 0x74627b841b11a2 0xf141df84ef12ed 0xffc18b83fa868f))) (q (q (w 0x1cd421b812a869b 0x6fc2ec435181d2 0xebe17f891e875b 0x1a9a042c0850cf1) (w 0x101c0d843c7895e 0xa1c53543ed8802 0xfc01e87b887f7 0xb84012831287ff)) (q (w 0x111e2798a34804b 0x10fc22083f512a1 0x293413b448391be 0xb7c53744b384ea) (w 0x15e419d85310eee 0x223a16fc4bd0ff6 0xb7c1dc825913a2 0x1c5c42e88650836))))) (q (q (q (q (w 0xbbc13686ad091e 0xe9416f453b83e2 0xa9c28b89f10e26 0x123c17781f10a76) (w 0xc2a29dc26d0d5a 0xd841aa84ab05c2 0x27e22ecc48f0b5e 0x177c2bc85d9062a)) (q (w 0x2bda18ac48f06be 0xcec2d78355004a 0x168429883150eee 0xb7c38b82a90af2) (w 0x1ab424780f30772 0x2692012c3a704da 0xb7e19d8777067a 0x17641aa864b0a55))) (q (q (w 0xefc1d283a70e8a 0x23542ef8733078a 0xc562bc835f0aea 0xee638b82170e65) (w 0x2bb22ecca7d0109 0x45c430464b884e 0xdc617d83708cf3 0xfea353c10712e5)) (q (w 0x123c47743fb891a 0x1b0e4a586c28df7 0x275a339c40f0ce5 0x252c552473b86d6) (w 0x1db645e882a8ea7 0x50c3cdc0130759 0x4f41f547b9828e 0x26ec51884f4827b)))) (q (q (q (w 0xc8420d87228f7b 0x1da23eec9d50bd2 0x20ae14d875903fe 0x15cc2e184f71599) (w 0x23be4d8877690cb 0x241616c892b0bd5 0x241e27c83df0a19 0x9d2453c8a70391)) (q (w 0x55a48bc289050e 0xad439687df011a 0x109c5a7880c923f 0xdd411384c4901b) (w 0x89e08a82fd02d6 0x13161c984250895 0x1cca32dc33f0cb5 0x11e21a9c35506a6))) (q (q (w 0xc3a491c20f042e 0x204a495c3111302 0x2c6c1e448138846 0xfc60a383f08793) (w 0x1ce24a5c16d0c15 0x1c74472473988e2 0xffe01d83fe92a3 0xbbc20b89391031)) (q (w 0x49c573812c9273 0x25ce01b869c92c7 0x25de25488010eb1 0x269620b83f51359) (w 0x26724ddc4170771 0x26624e8c4550ff6 0xe3634e85f9071a 0x18c4b189430a69)))))))))) (q (q (q (q (w 0x1cd426c843b06fa 0x269420b8877135a 0x19fc4ee84b9096e 0x1a94142838d0496) (w 0x8ac355869d0d32 0x250c433438d8c2a 0x1e3403880ed01d2 0x13c416867f0bf2)) (q (w 0x1a643288615071a 0x2812027c22b0d3a 0xb7c58384bb0eda 0xe9435586990d4a) (w 0xe3627782ef08e6 0xba4183896b08fd 0x1a6403188ca8f1b 0x1dc095849b113e))) (q (q (w 0x20b64b986ab0a4e 0xbac44383510e1d 0x1e645728b4509aa 0x1a643528077070e) (w 0x1a74355849b1212 0x2cbc3d54351806e 0x7342b681ac89ab 0x10c09180ef0a62)) (q (w 0x26c41f088210782 0x13642de835509aa 0x1a6435288d71242 0x1aac39a83510936) (w 0x6b641680370d3a 0x8bc4418a251109 0x1aac35281ad045a 0x196c0e241ad8c2a)))) (q (q (q (w 0x10744d888b70b7a 0x1a6435284f70eee 0x1a74355849b1112 0x6b430a8351006e) (w 0x12243c68292838b 0x248425784c90386 0x287424d84d90b7a 0x1a741a881ad038a)) (q (w 0x1a643528615006e 0x26520d6c6ab0d46 0x16f438741c59042 0xa4e29a87dd062e) (w 0xd4616e85bd0625 0x26c427a84590eed 0xe9c094841b017e 0xb8414989cd0e6a))) (q (q (w 0x13dc3c485cb05e2 0x2fe03b83510fba 0xeca149c2eb0f41 0x92411f42e585ca) (w 0x8961b88224847f 0x1d621aacab30a69 0x26ac3b687230996 0xfdc1fa841709ee)) (w 0x110446385af0bce 0x11a413686990d4a 0xfdc1fa841709ee 0xdc620b843f0d56)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,17614035657403322253988199937570127876),(5,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,20771439004460820119958911227395407895),(26,1013428677239939205),(27,1761332),(37,126455716831369),(39,7896003684252200476724),(42,118758464233607),(44,1071984270166900942),(45,1297059234885861385),(47,144128933447737351),(49,391835709717291015),(53,238713322386694149),(56,436871705521192977),(60,7969709596305851031687),(63,4575269945379467411500),(66,1966243),(80,1013429776952729724),(81,2150098844208105591415719610859524),(82,42540184482971909164453014456585412758),(89,302206466978355682239199407134988411543570),(95,1393949039022884526800227135634704505478914073),(100,118757524660360),(101,87421241950355),(106,14499438108649850052614),(107,1008890439170834528),(110,120407194763404),(122,3468379712220525805572),(134,12282224787),(137,855784545655709831),(158,10404378038771523207186),(164,1004404982089474194),(166,53327991848977),(167,8154397711225463095432),(168,8117364618637360636044),(174,56630687965263),(176,105016045478050),(178,1035946675980648585),(180,18777495591306578706251749383349805062),(185,548888),(186,222108194734179),(187,218259904036963),(188,224307217989731),(189,213861857525859),(197,55531914207237),(201,10773348923201055662084),(202,11544076420),(212,262460819745340580137078677510),(213,10847144907794660253702),(214,5608319161247467995177),(216,981897982156013608),(223,80273342496881),(224,1035923583082487942),(226,170159130188563171226741929090170740588548),(227,5839020087),(232,2535578531065556493629093774336044),(233,1080990917987975336),(234,14647106643980540108804),(237,72846340682231216505757705),(239,391835709247488007),(245,1806001728584532012),(246,67103315912816914985115793),(248,56630687752199),(250,102266259734690),(251,62129320009773),(257,247727118711201797),(264,30239925592079),(266,120960775782461),(269,122060220588185),(270,6530877072654057218190),(271,67102393544082534356435089),(273,999899734335545494),(274,8855482117502225014982),(275,4868347824397788202099940827185287),(285,62266690225089971408257168),(286,140753662918815),(287,1085469776657268881),(289,62266690315175158430744720),(291,132503634845858),(311,734116428223029268),(313,8560329635047307460663),(316,756683903913345044),(329,53332153065480),(330,8117549264022321381516),(342,102816619479190),(343,504463087085592613),(344,105015642783906),(347,860288145685758111),(348,1040432130981879958),(349,860291444891771038),(350,140752589668560),(352,141299526541478),(358,80273342496835),(359,123314603001751481291939888),(363,887298196832829572),(364,896305396087570564),(367,8389238854),(369,1459221259950268420),(370,990910679035838597),(371,13691822212),(379,495452589698260999),(380,12027736550504854511622),(384,117661570228367),(385,126457663250566),(394,20771398479255693815495819495978942508),(398,7181353014),(400,15053020595190753755202),(402,923326993851793540),(404,123705327009940),(405,932334193106534532),(407,56631426015279),(408,15101100185),(409,508950742452011053),(410,119860593524899),(413,6241755206),(419,88859848194340626935234600),(422,191323345518685),(424,68726255362056),(425,8389271631),(426,123615875086319827846053892),(428,67076719501380),(429,4058707082415199346758),(431,1842030525603495980),(432,7584014415),(434,1787984033016807494),(435,118760409899029),(436,140749770604689),(437,118761685901462),(438,8560329699375181013126),(440,8523219974117774491680),(446,123314603042287727034376258),(450,508967237811183693),(454,31133382053325052781690905),(455,2271892347914856037619194541916176),(463,990910678968729732),(464,463924641380319239),(469,1751949738842415122),(470,131951194325124),(471,1044962121572868231),(476,8389378095),(483,16040583293),(484,1035949974583173326),(497,441403896880578610),(498,32040076413527476763377691),(501,50583642497050),(502,1013431426019033128),(503,26391030841351),(504,123709958086815),(509,490926998093725742),(511,47832446869511),(513,14905478179345219928108),(535,1012666085185398941849200246788),(536,123160269267102),(546,307041169856090339245696843842),(547,47832447213575),(553,1153054010859258061),(555,67625804152854),(557,37782953708079925550268453),(560,62129185644621),(562,9445818456959042052255),(577,2535563673064706714421764238442528),(579,67077122302031),(581,14429659286),(585,7181492294),(586,7895967656007152246870),(587,62125561405457),(594,980482667179540401472563265577),(597,13429734148748914294828),(598,307042076661112988414421516332),(601,88859811125191751070040070),(602,508963388110798895),(607,13503521126143398363182),(610,8302025743849005637777),(611,4612140932571314167849),(614,8389255239),(621,855780689780817940),(622,454892702644117521),(624,27204004155144888637243396),(640,563009333827764284),(647,65287455058441276850929701),(648,563000534513369133),(649,153825244147664717502069400768077677871108),(650,122407650351096630683951170),(655,62128917176382),(658,1751936540138848260),(659,22542136057876),(660,1769950938648330244),(661,1787965337157812228),(662,67102135280663800927477910),(663,1751958533056086060),(664,1823994134176776196),(665,3318039),(666,1842008532686258180),(667,105015642619928),(668,1747409850968719364),(669,4612185974616713781292),(671,3318037),(672,3186967),(674,3252503),(675,25994340335139282386731012),(676,463901001410486280),(677,30830818381368988665061396),(679,3318043),(684,3318049),(685,3350817),(687,3219749),(688,3252517),(690,3350821),(691,138851157778465059468564646103657614475270),(693,3252519),(695,262470492369517728868474404903),(696,1769972931565568044),(697,14352044320389790793794),(698,1783483730447679532),(699,14499618272979467206722),(700,1819512527466643500),(701,14429659188),(706,3350833),(708,391851654649405465),(710,3350845),(711,3187007),(715,3350847),(716,8560329629548071542809),(718,3219781),(719,3252549),(720,3318085),(722,3187015),(724,3252551),(726,14794766178158820032578),(727,14942340130748496445506),(728,14610298737421724516418),(729,1787978535861379090),(730,1801489334743490578),(731,1837518131762454546),(732,53331481591816),(733,68726255132717),(735,454893802491289620),(736,3318109),(739,3318111),(741,43985028849689),(742,463926291520200745),(743,80273342496875),(744,14647012061239526465542),(745,756685010740740136),(746,80273342496868),(747,80273342496892),(748,15570641059),(754,963850593599782998),(757,819735405523927094),(758,1035908187637710950),(759,684627416702812184),(760,8855121781692070961176),(762,105015575674934),(766,1008886589873487968),(771,30225949706249592599789572),(775,1013430876867526815),(780,83572547723273),(781,80273342496820),(787,990910675546087557),(790,463926290647785513),(796,86871217586308),(802,68725315878991),(805,123709488029855),(807,454892702778163205),(809,463893304023654407),(810,486444288650321940),(811,463901001746030614),(812,454900949786730537),(813,563017031214538821),(814,67627347927078),(815,391843406902665236),(817,47833453633555),(819,56630687506451),(820,2150098844208105591415721020260358),(821,33539064520742),(823,56628540219439),(824,60480052543575),(825,64985740238497216365363295),(826,7268841412844082880644),(827,539804124335290324980006101083),(828,14429905055),(829,30831076779902308186267652),(834,68725986926624),(840,727939572700690847966047551493),(845,32989040254996),(851,972895729294188679),(854,1491011),(855,126449676247092),(861,391858250309730311),(865,1787980734951243780),(867,131956831281204),(868,925763),(869,62129655119889),(870,68726724984891),(871,16107004001),(872,454896551270432809),(873,999917328065290399),(875,4612194980714644938793),(877,563009333827960868),(882,508966136889974829),(888,508963389050380329),(893,33854018585804027250196524),(897,72846267147480135132151849),(901,20771337619641134942900394858547036164),(903,17614319690375608294463698737041571844),(905,56631157776466),(906,436896998114320454),(907,8389378110),(908,13503521121195059208270),(909,62129319985239),(910,56631157776406),(911,2150098843603716500108249126813702),(912,67077793439806),(913,13503566162689428013134),(914,123710025072692),(915,51682885394454),(916,34088551882774),(917,84122774044758),(918,105014904504479),(919,60480052568134),(920,262472306053458114634320543810),(921,8389509214),(922,51682885181459),(923,391843407506776071),(924,3800452665382661316630),(925,8486475169633674641556),(926,8389509182),(927,441397847553171511),(928,30240126828564),(929,30240126607365),(930,262470492037476332793191841836),(931,55528894136325),(932,62129655570512),(933,6510305342),(934,6308741171),(935,1013432526134640680),(936,118209782268051),(937,34156065568772145859969028),(938,10939973686),(939,8389361724),(940,8389492796),(941,118757524570245),(942,67707742001203571594543246),(943,53332153090118),(944,2271904730338006202848682145497134),(945,423386197419933721),(946,123705326993544),(947,986407080079646870),(948,32989040255012),(949,563012082606768164),(950,309513422898871268334912380982),(951,846773495358300247),(952,34088551882790),(953,4575269945379467436078),(954,454892702644117542),(955,8389492828),(956,62128917299292),(957,486444289657053225),(958,132506252140706),(959,140750240481341),(960,1080963974516547638),(961,62128917282848),(962,17614096554156082120614521895129235460),(963,436896997308817433),(964,43985163067417),(965,140749300842655),(967,117658348167263),(968,38487470710809),(969,563017029805252677),(970,1153045214430691535),(971,508960088904769553),(972,508960088904769561),(973,8855419053362740609158),(974,855779598054736017),(975,7584096323),(977,92368640614409),(978,16948995716527066676862577939511820292),(979,391858252256043033),(980,8560329682331609342039),(981,563017031214735452),(982,68727060865116),(983,30238717452295),(984,1765445692438265902),(985,8301953676907440758934),(986,30240126844950),(987,62128917299232),(988,8855365009064680710278),(989,22542136057878),(990,2474706541639984282934696663859250),(991,49268339290208368748470297),(992,12617908287),(993,11811676221),(994,120958896824467),(995,936845491127328910),(996,21442624430087),(997,3468379743010139938841),(998,53332488675408),(999,454892702174330905),(1000,963862685744357416),(1001,454917444944371744),(1002,84122572750871),(1003,990912327162519700),(1004,563017031214342189),(1005,84122571825161),(1006,1010192925890988672556984795202),(1007,12685000866),(1008,120960775135253),(1009,62128917086216),(1010,113260906135695),(1011,26391030841369),(1012,495452589698629654),(1013,62127104794641),(1014,67077793439838),(1015,1040455223477985487),(1016,1013430327178879174),(1017,972895730301067411),(1018,2150190453584585897409895756611588),(1019,1153054010859307213),(1020,68723436593188),(1021,33551491928950896100589612),(1022,10939588632),(1023,495452588557656105),(1024,55531914371117),(1025,16106971203),(1026,140749770719394),(1027,62129655570480),(1028,67627549253702),(1029,1153054008375787679),(1030,9445746394417134674079),(1031,118209782243481),(1032,9445818456959042117839),(1033,1153045214363582623),(1034,1153045214363582679),(1035,563017031214735420),(1036,56631157776446),(1037,283753167957860360),(1038,563012082606833700),(1039,118757524684933),(1041,62126970511368),(1042,62126970707985),(1043,140748361293969),(1044,589329281139617271048737906833),(1045,68723168157741),(1047,123709958054038),(1048,1080981565830127687),(1049,56630687973398),(1050,53332421533776),(1051,68727060881502),(1052,53330877685777),(1053,14647012062339038109700),(1054,262470492369517728866528059396),(1055,8191322686630142410777),(1056,8154253593838028390533),(1057,100609542119447),(1058,140749770711190),(1059,56631627399206),(1060,56631627538470),(1061,1035951624051941510),(1062,1080943083728019497),(1063,1080943082117406761),(1064,170158797070203461017491916287379673071620),(1065,972878135497531540),(1066,990887586405974156),(1067,62127776063527),(1068,7584178224),(1069,14647106646730057334788),(1070,47832917008403),(1071,34088551653395),(1072,12282224790),(1073,4501460462632102674469),(1074,20771479608896829021816516559608692782),(1076,37480611536681379444654146),(1077,37480611545690227966836802),(1078,26391030824985),(1079,62129320009815),(1080,4169419068205819101221),(1081,3691388975),(1082,66498889527140998405496868),(1083,309519165997544756919495245870),(1084,7584178256),(1085,1801492083522560018),(1086,563012082741321796),(1087,876604),(1088,131956429258801),(1089,68727060865084),(1090,3910984495093021786156),(1092,68726725271643),(1093,120960776110228),(1094,8389484636),(1095,563003834994483255),(1096,7969961827575153287318),(1097,68725651243067),(1098,8187682863),(1099,6308634671),(1100,9445818447610508075117),(1101,13355319304),(1102,33853833920188962826453008),(1103,486444287844851717),(1104,548905),(1105,7181475876),(1106,11252991316006586122306),(1107,2029367053930694230052),(1108,1085491217536721055),(1109,2662705),(1110,56631425687559),(1111,59380540940324),(1112,463924644199129120),(1113,454917440850272261),(1114,59380540940356),(1115,55531578957860),(1116,11732678730510846312494),(1117,1751951388109856789),(1118,876638),(1119,55531847393350),(1120,6308716599),(1121,1013430327178821791),(1122,56631627014151),(1123,67076719501344),(1124,563017030409003053),(1126,108312969494662),(1127,53330877554705),(1128,7382720599),(1129,22542538678277),(1130,262472003526792244406432153644),(1132,441397847553171506),(1133,6510207008),(1134,119687567288490561699856416),(1135,53332622811168),(1136,968378385771577503),(1137,972895723387936791),(1138,33853686508386851798302724),(1139,7382483003),(1140,8892262985418564313228),(1141,8892371093253319286929),(1142,2271899778577775274351287710793772),(1143,309517654729616802386408996930),(1144,14832746629),(1145,2535563663694092707814497113546774),(1146,56631627382820),(1147,1153054008510218385),(1148,936845489248256133),(1149,14942340134597927993410),(1150,14610298741271156064322),(1151,132506252411085),(1152,563012082606932016),(1153,53332622385169),(1154,534855082711522775972787028022),(1155,68725852823612),(1156,68726725288027),(1157,126454441320559),(1158,990904630581035153),(1159,8892267488468435869836),(1160,6493970066010503446663),(1161,436893149622231072),(1162,68726255534157),(1163,33539064520726),(1164,12027736550504988786756),(1165,144296838723706290810476723457673614475268),(1166,56631426146372),(1167,8117427669032143896721),(1168,563012083211083824),(1169,56629546967087),(1170,123709487833241),(1171,999917878961954969),(1172,7010550965365929853073),(1173,1459221259547115524),(1174,508966138030718993),(1175,1035946124077375622),(1176,123709488234655),(1177,62129319985231),(1178,12282331286),(1179,56631157776422),(1180,100612226949207),(1181,824227458198544471),(1182,6752265023136403062824),(1183,62126970576913),(1184,2150168177918503742550628370685956),(1185,26391030702085),(1186,1040450275608289415),(1187,262470492037476332793527459884),(1188,170161456337575601869779096912309474443270),(1189,648586522572103705),(1190,68726054076466),(1191,47833252306965),(1192,4132494058709097562116),(1193,9445818456959444811921),(1194,1013431976714764369),(1195,423386197419933718),(1196,5839020054),(1197,126457864577158),(1198,67074706038837),(1199,122060287959175),(1200,1040453574142976135),(1201,123615875086324776118198292),(1202,68727060881470),(1203,1085491220020134096),(1204,1085480221950484616),(1206,756686660008181800),(1207,1008928926910234782),(1208,1040432130579177619),(1209,704564),(1210,252559716987521837668862312452),(1211,68726255534125),(1212,563017031214538822),(1213,3579091732649788776471),(1214,2150190453584401461496005454520324),(1215,423386197889835033),(1216,1459221260285812740),(1217,79173159493713),(1218,563017029805056045),(1219,69823398966405338145874054),(1220,2028404386586195586886435954900998),(1221,62129789739056),(1222,1013430327178879126),(1223,29140346839060),(1224,11990861082804399734850),(1225,9445746397715199139900),(1227,563012082607030308),(1229,53332153065540),(1230,549499634591744047),(1231,56628540252207),(1232,6510313551),(1233,454892702778335252),(1234,4612163453320310743092),(1235,262470492332655769768214151186),(1236,12752224305),(1237,68726859505751),(1239,9445746396616157954201),(1240,32040076413534073967444034),(1241,67077793480783),(1242,5839142991),(1243,2150170652891555898194179481714692),(1244,391847256133115929),(1245,68725987008559),(1246,2068969203979667413389927084244996),(1247,454892702644117512),(1248,454892702644117529),(1249,262473513614020486333089488900),(1250,68725987008574),(1251,62129655373895),(1252,140752589668568),(1253,123710025162804),(1254,15089828501747556081668),(1255,117661570228361),(1256,2474709017822294281570707713679404),(1257,463904850171043881),(1260,562979093835259945),(1261,490917101146767368),(1263,3726683693039764267029),(1264,140750106321055),(1265,56630687957060),(1266,499951789131743254),(1267,123705326895237),(1268,6912958551),(1269,70126220356796744439488534),(1270,277331515939669825596911108140),(1271,549493036447842323),(1272,51682885427219),(1273,4612194981816908029993),(1274,62129789829217),(1275,252559717282696764445979361284),(1277,8191327264454925869188),(1278,2535576054278599099717986134999084),(1279,62128917282903),(1280,563003286044237904),(1281,463922444504588329),(1283,60480052510807),(1284,118209782268063),(1285,14496768150),(1286,62129655357488),(1287,15436669071),(1288,222657547345936),(1289,32040076255883895471611920),(1290,144296838723706290810587421937615168020501),(1291,68726724976693),(1292,262472305868936625203332784144),(1293,20771378196846996932004104412875571244),(1295,2213857015963320467462),(1296,2150158270771006118243477641109550),(1297,59847953106111429574983815),(1298,6308732987),(1299,6752224463798500114455),(1300,120960776110213),(1301,62129789599789),(1302,262474118076930293647676858374),(1303,2535581007852477025574502607208514),(1305,563017031214809165),(1307,14610330271413866733609),(1308,8560329635047307403289),(1309,307042076661112988413951754284),(1310,18777495598732707489532599266479063046),(1311,14905446627756126617644),(1312,716156463525953660),(1313,13745371906055),(1314,8388993063),(1315,67077793103919),(1317,62127104729095),(1318,10847144917140509089798),(1319,140749770662050),(1320,1085491219885858868),(1321,563000534983155748),(1322,544750443514487765113372721206),(1323,6494042131301458346120),(1324,10847144930335655264275),(1325,1013432525396369460),(1326,490925348289396781),(1327,67077793480751),(1328,1013410532814717040),(1329,4228358193),(1330,13429734148748914237484),(1331,58829375463477),(1332,100615582834740),(1334,15100747912),(1336,716156463525953590),(1337,2292164849161604518157858751168516),(1338,1044962114592628775),(1339,6494015111894663348244),(1340,1153045214564909108),(1343,17614360195764928077432756408097587204),(1344,4575269945379467411493),(1345,4575269946479180365861),(1346,53331011706888),(1347,486447590205202473),(1348,1153022121666142361),(1349,972878135497531528),(1350,7382458423),(1351,508967235126427693),(1352,999919526551478422),(1353,238718270792957957),(1354,1010193228270035550899649757250),(1355,29139474219027),(1356,8214613602077204696530230297436181),(1358,77380144830941916288123055),(1359,120958896709765),(1360,8301967182756440096913),(1361,62127776047141),(1363,14027366532),(1364,32989308690452),(1365,1040422779696635926),(1367,65894058146399393546289284),(1368,423386197420032007),(1370,360325355799781397),(1371,1747451636101980164),(1373,819741999438700567),(1374,51683154124822),(1375,6107619350),(1376,108097937136992260),(1377,108099036849946628),(1378,30240126918697),(1379,7674561686727914750087),(1380,454896551404675113),(1383,33853833920188962692194320),(1384,53331011772433),(1385,887268506998317097),(1386,72846082648514208631947304),(1387,1002757728983297929059017834500),(1388,56631157776439),(1389,20605184021130399021559869065257959430),(1391,1010196854899879905402200621122),(1392,100616455315609),(1393,62129319952471),(1396,454909196123938857),(1397,262472003489930288054682533909),(1399,10268885001),(1400,1301576577401798660),(1401,1463706163987136516),(1402,10847149437785720930344),(1403,1459221260218761286),(1404,15089733919008555704326),(1405,463918594938707993),(1406,1013431976714698905),(1407,508966138433347621),(1408,463922444504342535),(1409,4058747614811174461495),(1410,6913007695),(1411,463918595073040409),(1412,1040435979809448071),(1413,62129319977047),(1414,32038674262801896899411984),(1415,123709958054086),(1416,8486475169634077294726),(1417,7181492262),(1418,1085491220154384592),(1419,65965089389670053909351535265074847765),(1420,17593863929873),(1423,8191322686629538373640),(1424,454892702577008665),(1425,8302039254093500825732),(1426,1035947775090065607),(1427,1153025970024071330),(1428,7932987261437885997188),(1429,20771479616315401206964439781539463174),(1430,3800484196624749502471),(1432,262472306053471627632829890626),(1433,140750240465058),(1434,123709958062288),(1435,51133398310982),(1436,3800452665382124576807),(1437,2150170653798176453410861072367660),(1438,60480052191239),(1439,1040450275608019079),(1440,1499299),(1442,508966136889843753),(1443,64987400486003394837790852),(1444,999919526551478414),(1446,1787965337627672585),(1449,118478493705750165850341382),(1450,1085481869137510536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc3bb83fb0a19 0x10ec26687ca87f7 0x105c4dd871707f6 0xb1a26ac6ab06e2) (w 0x132402785231052 0xacc21983b50ca2 0x13e35589ab095e 0xfdc02784d50ec1)) (q (w 0x26ec38b83fb07ea 0x5b42fc86331356 0x1a64352841706e2 0x13e08e86ab08d2) (w 0xa0a1b8c7890cfd 0xf140728371036e 0x1c5c2668353054a 0x18ca141c41d0d56))) (q (q (w 0x135635483719152 0x138c3b083dd14a1 0x91c3ab84990686 0xaac14282870d9a) (w 0x1ccc2f484af0b2e 0x1a9432887230772 0x1aa429084f70d32 0xddc05f86a08b7b)) (q (w 0x1aac23486990d4a 0x16f438b40bf8cfe 0x148405f844f081e 0x1aac34f86a908d2) (w 0x9b434f828309aa 0x18ca05fc69f0812 0x293c16082c30566 0x19443508817052e)))) (q (q (q (w 0x2fc35581b709ee 0x6b43504283809e 0x47423482830cfe 0x13e4b9804f017e) (w 0x186a05fc39d0895 0x207c13d80d9037a 0xf6408182b310a6 0x1a7c02786150c66)) (q (w 0xa0e1a9838e835b 0x26843ab8a250df5 0x1c5c152827e8583 0x1aac0d6869d082e) (w 0x29a402786150af6 0x1422027c04f0c2a 0x6b61fb843d067a 0x1aac027893b0d45))) (q (q (w 0x9ea26ac0370d3a 0x40c09b82c90096 0x1a7a025c2b307b2 0x21b21b8c4d506e2) (w 0x142416382af0456 0x113c4c983f3052e 0xe3438942af89ee 0x2bec3c482af081e)) (q (w 0xacc38184c905de 0x1aac351804b0c2a 0x1a7c29083710cfe 0x12e319804f09aa) (w 0x42c0b2c165026d 0xabe34f804f07ae 0x91c0e681970559 0xfc452842ad8456))))) (q (q (q (q (w 0xab416382971326 0x109c08b867f00ee 0x194431982b31152 0x185434f86ab0a42) (w 0x1354025869d055e 0x1fa451386328097 0xdc363869d0d5e 0x12e02786a30096)) (q (w 0x2d12027c8fb0e65 0x27c457942ad8946 0x105457b83ff00de 0x1d82157c2eb0526) (w 0xab44a34371899a 0xaba1c6c387096e 0x13bc1e2802512ee 0x1d844da82eb06f2))) (q (q (w 0x23040d6838d1406 0x26ec4d589a50e2e 0xdc27b869d082e 0x1a7c34b86990d4a) (w 0x96355804b0cfe 0x12c34b8a390c29 0xe362098876855f 0x21dc4a386e50eb1)) (q (w 0xa9c1548361035a 0x1aa41c38717134a 0x13dc20b86990d4a 0x24da20ac04b0d2e) (w 0x2bbc14944d59672 0x943518485055e 0x1d8417583c501ca 0x269420a84c909aa)))) (q (q (q (w 0xaa44d584f7035a 0x1a5c35286990e2e 0x1a7420b86ab0096 0xf12012c69f006e) (w 0xeec27a42af8fb6 0x15ee1ec8024882b 0x944e58b150049 0xcdc1d283708b7b)) (q (w 0xf14399871d0772 0x113c2078a5b0782 0x1a7407786ab0c66 0x132434c86a50b7a) (w 0x12c34b80250a42 0x16f6392802486e3 0x29442de83f10c65 0xdc60128371072e))) (q (q (w 0x202a1f8c0eb1485 0x1aac27b850d052e 0x9429086510c66 0x1c921b8c37107e6) (w 0x14842bd8a7911fe 0xdc61b88615004a 0x3bc30a857b1415 0xe941e0857b81ca)) (q (w 0x296c460833710ca 0x10cc34c86a5081e 0x18cc01284b70972 0xdc34e804b0d2e) (w 0x16f635583710d52 0x1d8a2fcc0d90265 0x1e9a30dc0ef13ca 0x13bc26c8467060a)))))) (q (q (q (q (q (w 0x22144bb85bb03fa 0xf6430a80ef122e 0x1a9424d8883004a 0x12c34b83710d52) (w 0x22142bd8916860b 0x112c1bb84d91192 0x126c3d583f3060a 0x1a942de86a11106)) (q (w 0x1aac27b804b0d2e 0x1a741b886a90972 0x23ba182c025006e 0x2354468841d0946) (w 0xaa439980370d3a 0xc1439e8a33054e 0x12c34b86990d4a 0xdc435480250866))) (q (q (w 0x229a012c6ab09ee 0xad431d40378332 0xc1619f87928097 0x2c1a1b8c6610fbd) (w 0x14ac252444b85de 0x16f627e87228af7 0xa4230ac3d31029 0x96627f8259054e)) (q (w 0x3d2223c4470e6d 0x54452b46339562 0x10143eb467f8fbe 0x52c49487de8d2f) (w 0x1a6618287448297 0xeb215ac2b50fbd 0x20243f6469d967e 0x1a8620382e48d3f)))) (q (q (q (w 0xeb2351c109167d 0x72a352c0e301b6 0x3ac38f87410242 0x1dc432b82a701ce) (w 0x6b44a346a98342 0x1aae27b882b0e2e 0x12f40d2866f0431 0x20ea0d2c2a90422)) (q (w 0x21cc10c46af8406 0x1b1e14c88928433 0x2a02372c18911e5 0x9dc13a8917041e) (w 0x141c56983b28e07 0x83c53f472587e6 0x1e36129872904ee 0x58a3c9c8451665))) (q (q (w 0x27ba1b9c16706e6 0x235438b47a184ae 0x46408883ac8f97 0xa5c24c87588faf) (w 0x1d640ff826a8fb7 0x1f0c3ab48098536 0xfdc4fe47c38e2e 0x1ec62b887b09043)) (q (w 0x3443c248298e2e 0x99c06789888f0b 0x2a7c3e281be905b 0x3440678354908b) (w 0x1954066872486ab 0x2cfa32ac1890db6 0x24943234725822a 0x21ce45b89b090cf))))) (q (q (q (q (w 0x131a43ac18910e9 0x258a263c87507e6 0x1f5c34e435586aa 0x126c32a86d68d3b) (w 0x44e159811290eb 0xc52443c7c91379 0xbec23f489385d6 0x104455e44c18982)) (q (w 0x4c47882e4914f 0x103404a815885cb 0x3cc17883c4812b 0x22a63ec8a1a81e7) (w 0xa42464c1050c79 0xd7437d876107d2 0x1ab414d885087d3 0x232e132885184da))) (q (q (w 0x224246bc0d9037d 0x235c0994891820a 0x1c960828725103e 0x1daa46bc23d0c75) (w 0x140624d85010a1e 0x18ea3b5c86b0881 0x5c3cd486b81de 0x22c1d1479b8036)) (q (w 0x3600687b902a6 0xc821d1c35d0e61 0xb8423347b98706 0x10462088a0085c3) (w 0x21da479cb4d11f9 0x5b40964929896e 0x25ae47e88c092c7 0x232e12988cb04ed)))) (q (q (q (w 0x25ce4a3883b0e51 0x197a4c4c0d516a5 0x9b43568575162e 0x94c07782770332) (w 0x264e2b98ab68333 0x142a4cac3f91119 0x662285c29b14ba 0x15d20ccc25313b2)) (q (w 0x1ab44ec869b162e 0x1b7a4ccc25304da 0x6c24d2c63f084e 0x8fc47c49ad8722) (w 0x17dc3d18a849397 0x23fc23281b093ab 0x2bda232c6311026 0x21f24ebc49b0942))) (q (q (w 0xa4a43ec68b05b6 0x4a2157c2eb055e 0x174a4eec06d01a2 0x28943a249e5821e) (w 0x1a1c3e889bb035a 0x1434100868f0d06 0x1db24f7c4f70a12 0x25a4fcc717128e)) (q (w 0xc9c34b80dd0546 0x27f64d887ac812f 0x280e34989650d19 0x28cc20e82a910c9) (w 0x2344399873d151a 0x225c26b4a0589ee 0x9a401248978972 0xba41858af708ba))))))) (q (q (q (q (q (q (w 0x21a427b84f50da6 0x106420783870886 0x3142cf86310826 0x20ec3408b4d0186) (w 0x1a3c47e812d00da 0x286e3e881270d06 0x6c42e980e301b9 0x2e4058839b0132)) (q (w 0x286c349824911d2 0x2ec34081ed011a 0x1b45a687a31076 0x1934096812700ba) (w 0x23f431887d1081e 0x272a124c68f0d06 0x4340f685d303de 0xd8c1b789d50c9a))) (q (q (w 0x10b436982e905fa 0x2dc47c808883db 0x2c4026895a83df 0x2c6507808d0f8e) (w 0x7be507895b03dd 0x18c4396814702c5 0x15c05b839b164a 0x94405881ef009a)) (q (w 0x4743268a0f13aa 0x15c0f7404d85d2 0x262c507822b02d6 0x18c4207811d13aa) (w 0x13a428d82a50d3e 0x1a4c25882e908e6 0xb02026c68d009a 0x104c3a58733042e)))) (q (q (q (w 0x174c2068a9e80af 0x59c0a3810d0362 0xa944a38681022e 0x2a7a058c68f0d06) (w 0x1a0408685d311e2 0x84c14b829d0ee2 0x2c439e876103ca 0xa5c4ea863105fe)) (q (w 0x27e420783210b1a 0x1a0c347846900ae 0xb7c3bb87570402 0xbec02682e91342) (w 0x2684234805713de 0x1ddc3ab8201009a 0x275c4c8843c80af 0xb7c3bb8057070e))) (q (q (w 0x1a54174868f0d06 0x148c413863080af 0x2754219864d0992 0xd4c4bd40b185d2) (w 0x26ac4dd83c50ec2 0x1a3c34186870fa2 0x15dc2f0872283df 0x174a14ec379086a)) (q (w 0x52a160ca9f0f8a 0x19fc15a808b13ca 0x174318864d0582 0x7bc17f829d0622) (w 0x1a5427b83f50162 0x275402b83f30676 0x1a3c341804d08d2 0x38c4b6404d85d2))))) (q (q (q (q (w 0xc1c33181c480af 0x2bd2058c06d00ca 0x7162bb87610ad2 0x6c20f7c0df0c25) (w 0xfd421f429d885a 0x11ce279850a85fb 0x1636047864d10a9 0x5140ab816102c5)) (q (w 0x2b1c05a8049047e 0x38c06d85d30132 0x23c326890f0b1a 0xf6407086a08093) (w 0xacc2118a9082af 0x26b20b0c0e50c62 0x58e2908b150fee 0xd843a9841b13f9))) (q (q (w 0x58c2078950847f 0x163620486830d26 0x196c178823f0c0d 0x13dc1c5893f0622) (w 0xb7c4fe892a847f 0x35436182f10836 0x5c42a985550b3a 0x33c2c68361047e)) (q (w 0x1a3c341812901a2 0xa64201423f8866 0x13dc3ec8817152a 0x106c51983208807) (w 0x1fe42bc83b90972 0x14c42b184030326 0x1f6407680e9139a 0x154c0b8440389ee)))) (q (q (q (w 0x135c2bb838b0ac7 0x12e444a841b1466 0x167627b83610772 0x1c5c1de82df11a9) (w 0x174e0f585930556 0xa6436682551655 0x1b4096859d0ba6 0x13dc1b087d90806)) (q (w 0x34407680e901de 0x1a3c34180250806 0x198c4db440386c2 0x135a2cec2df078a) (w 0x20b22e9c4b9112a 0x1f6414c82551106 0x504063460789ee 0x106c1db8257019e))) (q (q (w 0x15e4361852b0a9e 0xc1c2e986070aea 0x19427b87d90b3a 0x201a0a0c36112b2) (w 0xe1c156454f83fe 0xc4a2cec74510ca 0xf0a32dc3050702 0x248c0b487bd0186)) (q (w 0x248418383090a56 0x291c2e984a51466 0x13dc0f384b9112a 0x5cc037806706c2) (w 0x2bf437740c380ee 0x22f43678377081e 0x1dc264862510f2 0x1dec0bc87a082d3)))))) (q (q (q (q (q (w 0x12c45a2888506be 0x14ac1828a330702 0xfcc0b484a50b3a 0x30c43b87590eee) (w 0x1bc033836109ee 0xaaa061c07702e6 0x15d40f581d50b26 0xee41e08307055a)) (q (w 0xe9420d83bf0e2e 0x5cc03780c3063e 0x30429c40c380ee 0xe8c38b41699176) (w 0xc420f3c4f70a36 0x4a2184c353099a 0x60c13543a39076 0x1b9c330877c877f))) (q (q (w 0xb2c02583708a73 0x1b9c12685210592 0x198446b404b8d0e 0x10343cd43718a42) (w 0xa9c38f459d880a 0x198e0688a928cc3 0x1b844b8849514d9 0x9224ac5390962)) (q (w 0x1b7c24d88830caa 0xf6429c84950d0e 0x27f224ac6dd0dd2 0x13dc24d89b31112) (w 0xa1c44a8a208a73 0x1d644d984d31112 0x13dc51987330e7a 0x36402385e489a7)))) (q (q (q (w 0x2a2c429816b103e 0x103c31d83d90206 0x125439e8733054a 0xf1224ac6dd0dd2) (w 0x281234fc95713d6 0x251c39e471f9356 0x7240fd87588ef7 0x16c20e4c1830536)) (q (w 0x34408f852b11be 0x6f406c85d683f7 0x1afc538827b0652 0x9ec40f80550382) (w 0x1afc31583d90206 0x1afa02ac6f50c92 0x1bd432486e90c96 0xca63f38694837b))) (q (q (w 0x135c1c5879d0c15 0xca402a479d8cfa 0x152194c79d00ab 0x1afc37a832914c2) (w 0xaa4105820f042e 0x276a02ac2a5040e 0xd0c255420b8306 0x1e7647d84828653)) (q (w 0x268421e85d30719 0xe1c3ab82990eee 0x85c3b8438d89ee 0x8b426b843d8426) (w 0x285c0c483288f8f 0x12d2194c1e30ff2 0x1d0435f44b5845a 0x2aec43586b08fef))))) (q (q (q (q (w 0x205e4a5862a900f 0x23f421b820312e5 0x214e13686ad0832 0x1d8c3c387390cf5) (w 0x34433dc41701de 0x2156512807e8e73 0x9e2435c9250c61 0x1cc14140bf817e)) (q (w 0xecc16d830f0616 0x1a5416f80bf019a 0xf7421087f105d2 0x184c21986830d1e) (w 0x1fbc1f684c910d6 0x148422440bf87a6 0x1d3c141c39707a6 0x1fbc1f680bf0362))) (q (q (w 0x18c205fc0e507a6 0x6c2224c3911262 0x1d3c22483ed0506 0xcb421083c88507) (w 0x20bc1e980bf0506 0x257c02b40bf8e9e 0x15e318842707a6 0x1a5434582150a01)) (q (w 0x1a4c1e983ed00ae 0x21f41d94057817e 0x27c1138b468507 0x280c15286311542) (w 0x89e1c984250c9a 0x1a4c34a84090505 0x15c3f7868d017e 0x1ecc1e5432d87a6)))) (q (q (q (w 0x53a13cc27901ca 0xe4c113809f005a 0xa943188279098a 0x33421283231406) (w 0x1fbc05f886b0c26 0x1a54196805707a6 0x18c42148b34805b 0x1743b240578726)) (q (w 0x37c19882db1046 0x24fc3f08128817f 0x2fc30987a30806 0x10cc3ca85210d26) (w 0x17dc01686870d2a 0x119202bc40900ae 0x50401240bf8a42 0x1a3c201812900da))) (q (q (w 0x1a5405f86930866 0x7bc066802d0d0e 0xba40e9868c829f 0xecc16d830b13c6) (w 0x15c1f68377029e 0x53e0168687017e 0x126c02c84af09a5 0xa0c346868b0912)) (q (w 0x1a5434986830d1e 0xb405f805707da 0x37c201861280b3 0x27f429c83a50782) (w 0xd8421986830d1e 0x1a1c34a80bf0d26 0xcdc3458059005a 0x1e6c461863080b3)))))))) (q (q (q (q (q (q (q (w 0x53c05f805700b2 0xe04058812a80af 0x156436584d902e2 0x28b42b681f90946) (w 0x281425c861b0356 0x3bc48b844b06c2 0x1a4c290880a80b3 0x1a0c326868f00b2)) (q (w 0x1a0434a82970866 0xf64309802d0d0e 0x804477405980ae 0x162420d841d128e) (w 0x16417880f305be 0x10cc341868f0d02 0x1a5402b83d90c26 0x4aa02cc02d0d0e))) (q (q (w 0x1a3c2c68141047e 0x59a058c69513ba 0x1a5c0a380e3127a 0x90c12340bf8846) (w 0x58c47b82c70852 0x39420186930a42 0x102401280bf0162 0x1a1c34a84330c9a)) (q (w 0x15c1ec8613005a 0x18c414b80590566 0xf0407782aa80b3 0x1d843ee83a50b2e) (w 0x100c55e88648163 0x1a0c34a87330162 0x2fe17782eb0d1e 0x2fc0a7c9071361)))) (q (q (q (w 0x1d6427b850d0686 0x1a541ec861300b2 0xbac34786830866 0x2fe016868700ae) (w 0x10cc341868f029d 0x58e27b850d0686 0x942f38a9904cd 0x74e21986830e46)) (q (w 0x74c0f7c8830d15 0x14341a1828f02c6 0x184c02c875909ee 0xbbc175869507b2) (w 0x58e02b802d0d0e 0x58c05f814f0771 0x13dc286834305d6 0x1a1c34a80590eb2))) (q (q (w 0x1a3c3418433005a 0x1a0c3478b30817f 0x163c2e1414f8866 0x3bc1fc81638556) (w 0xd0c0a783b9078a 0x10cc1ec86130eb2 0x16428680bf166e 0x1a1c34a805709ee)) (q (w 0xd844d84057805a 0xd0c21986830d1e 0x1642868b370eb2 0xb4343869509ee) (w 0xd3c56a84e283a7 0x1a044d8824702c2 0x23041e28285095e 0x14840a780570e66))))) (q (q (q (q (w 0x2fc59b81d30d26 0x14341a184990c9a 0x1a5402c875909ee 0x1a0c219802d0d0e) (w 0x241c0a740578d1e 0x14341a180570e2e 0x1a5427b80590eb2 0x92016c02d0d0e)) (q (w 0x1d8c01582ab0ff2 0x2d342c88a4d0fc6 0x16c42bb89410ad6 0x1a0c34789ff07ea) (w 0x6b438b87351376 0xb4344841709ee 0xa6428640578d2a 0x1d841fa80b107f6))) (q (q (w 0x1a3c17782f100ae 0x1c5c4dd89ab0d06 0x133420b84f7035a 0x15e01686890d2a) (w 0x1663b681fb04cd 0x9402c837912f5 0xf1427983a501da 0x6b402b87870ebe)) (q (w 0x1a3c27b84170e6a 0xb434486950d06 0x10341cd804880af 0x1a0408187928093) (w 0x13241b085230d56 0x184c341864d0d1e 0xed43e88717054a 0x71202cc6950d12)))) (q (q (q (w 0xabc058c76109aa 0xe243e683f500b2 0x37c01286830d1e 0x26ec4d580570c26) (w 0x1f4427b81ad0e2e 0x1a540168689076a 0x374072814a817f 0xbac0d883c50d2e)) (q (w 0x184c06f864d069e 0xa2c37d40dd80ae 0xfac38989850a1a 0x37405883a507ea) (w 0x1a0c34786930092 0x6b44dd89ab004a 0x1a2438b82a509ee 0x162058c695005a))) (q (q (w 0x1a5405889ff07ea 0xed43e8802500ae 0x2fc2fb802d0d12 0x2344c340578c62) (w 0x5ac0ac8053141e 0x9241e8852d019a 0x1ccc3188117081e 0xa944a382170d02)) (q (w 0xfdc1f986830d1e 0x193410387df07ea 0x1a0402686d280a7 0x1c5c20788530c62) (w 0xc841af805380a6 0x1a0c27b88c707ee 0x1a2a02cc68f07ea 0x1d6428680590952)))))) (q (q (q (q (q (w 0x1a2427b80570d0e 0x1a3c0294059805a 0xa6c27b88c70d0e 0x12447581b080a7) (w 0x17dc06686970d1a 0x12ac1c4824913a2 0x110c21f86310d26 0x176c02987830eee)) (q (w 0x1a0c34785730e8a 0x13dc46380570d0e 0xa6c14b802d0d12 0x2c620982fc80a7) (w 0x164058868500a5 0x1ca2029c02d0d12 0x1b4c09186810f82 0x1a4c128804d0626))) (q (q (w 0xdfc182840f071a 0x15c34381ad07ee 0x17dc318868309ee 0x166016868902da) (w 0xd3c0b5842b0361 0x27e408a8099054a 0xfd421b82c10e2e 0x1a24341868f07e6)) (q (w 0x18c402b8687005a 0x9443e140b1852e 0xb4344816d0bee 0x37621e851a817f) (w 0x1b4c3a28681128e 0x268405f840f0826 0x1a0c34780490162 0x18c427b80570d0e)))) (q (q (q (w 0x13414d816d0bee 0x1d12058c02d0d12 0x174c1fa85071366 0x2c4349838d070e) (w 0xb434486830d1e 0xa5c02c829b09ee 0x10ac14e405980a6 0xe5402683748163)) (q (w 0xb434481b1013e 0x13602b86870162 0x2c40268147043d 0x24a4349804904a2) (w 0x1c5c25782a5042e 0x14341fa84370e66 0x18c42fb80590eb2 0x1a1c326805302da))) (q (q (w 0xb434484f700ae 0x247c10f404d8d06 0x6c40f6868080a7 0x14c09d814704b2) (w 0xb434480490162 0xa1412380570d0e 0x7bc34940498c9a 0xa6448185f70092)) (q (w 0x12601686890c62 0x2bac2b0845b0325 0x344024841911fa 0x143413383f307ee) (w 0xa6436682550ff2 0x1a0c347804d03c6 0x13dc02b802d0d12 0x5a422d868a8093))))) (q (q (q (q (w 0x1fe42868267004e 0x13dc14c86cd04aa 0x116a026c04900ae 0x14e132819102d2) (w 0xb6c02984f113bd 0x37c1f9868b0766 0x15c343861307aa 0x85c1ac876080a7)) (q (w 0x103c39987170ff6 0x14c34d8681124e 0x1a3c3ac88830952 0xfdc02684f70d06) (w 0x1a2c1d982db07ea 0xb434480df07e6 0x1a1c024861307aa 0xf541f9821500ae))) (q (q (w 0x184c06f80570d0e 0x4141b5402d8092 0x103420281b10c62 0xb428682971116) (w 0x12430983d501be 0xb627b80570d0e 0x92024c40d1219 0x103c58f402d805a)) (q (w 0x16e42098444809b 0xb6016869480a7 0x197202bc5a71231 0x16625885d310ae) (w 0x2c644a82090cb9 0x2fe3b880410e51 0x16c202bc57700ad 0x114525413b86b2)))) (q (q (q (w 0x37615480dc828f 0x53e2d8838f06c9 0xd4c25d841d06b5 0x5a616f88fa82c3) (w 0x6c607380eb0a49 0x716154882b147d 0x151a0e9c3730475 0x42450541ed8086)) (q (w 0x8263fe866c83df 0x26ba03ec07d0059 0x251a10bc40b072e 0x203c482421f883a) (w 0xeec51e42278bd6 0x166c3da837b1302 0x2429288510f8e 0x94c39b81870312))) (q (q (w 0x8ee14c83a5074e 0xa432d8515061d 0xdc560857900de 0x287c14c823b0e82) (w 0x5cc27583a7074a 0x8ee12989d90e6e 0xe0427a84f90b5d 0xc4c40e817905d6)) (q (w 0x234c01481a1061e 0x2224439423f80de 0x13d40bc849b0f56 0xf0c419835709ee) (w 0x8fc29581d513e2 0x1fe42ba857906be 0x276439b8741006e 0x5dc4a6423f84a6))))))) (q (q (q (q (q (q (w 0x90e0c482530aea 0x1bea124c28711cd 0x154523427986ba 0xa1625087488507) (w 0x2fc147c0271585 0xabe33a8330853b 0xb0625383051169 0x920a0c06d0281)) (q (w 0x1efc012432d8b9a 0xd3e16b802d0baa 0x2a9c16b89310c5d 0x103c29080a486af) (w 0x12142cc869f054a 0x3bc225811b0cda 0x17ac0f983ad023a 0xf644b340a58bca))) (q (q (w 0x2941a7411b8c22 0xc9c2f5862f0236 0xd5c2eb83450692 0xb5c5a083ad05ae) (w 0x19f416b40a585ce 0xb40ed830e8237 0x233c174801d0f22 0x233416d83ad0902)) (q (w 0x2942fe82d702fe 0x2c84100889c83b7 0x196443684670ff2 0xb401288cf0312) (w 0x6fc1d681db090a 0x46c2ea82db0b9e 0x2c4208dc0a50bfa 0x3341d88a7701ca)))) (q (q (q (w 0x57c0ad83d083b7 0x2d405381db02a6 0xd2c1a482d703e6 0xeb412783230606) (w 0x56e48382fc814f 0x741738aa7014d 0x2942fe82db119e 0x46c2f6832d005a)) (q (w 0x29e2f285d505b6 0x46e10484850bb1 0x268c14b80cd02b1 0xd2c08d802d0da2) (w 0x89c12982e70692 0x29c308865107aa 0x175416b83ad0bca 0x20e4024801c814f))) (q (q (w 0x196406f829705ce 0x46c01680a50bfa 0x194416d85d5075a 0x7208dc2d70c22) (w 0x2241a588cf16aa 0xeb40e182e7154e 0x47405285fd05b6 0x28e42f540898236)) (q (w 0xbbc336848506da 0xb5c05c805d061e 0xeb4044802d049a 0x233c00e834b154e) (w 0x2942fe811b05b6 0x22605383b505ce 0x27b2052c0e305c9 0xb4c57540a7891a))))) (q (q (q (q (w 0x57e24787608237 0x21020edc48d11d9 0xad40a541f38116 0x8061ea87248297) (w 0x24a2058c20d0161 0xf7433b420d8972 0x58617a816085a7 0x2cb2004c1870011)) (q (w 0xc6c0e842d788aa 0xb9632a84c683a3 0xb2120c2410059 0x92c0164237846e) (w 0x936126802c8497 0xb2173c4850059 0x8e4016424f849e 0x20e041802c8473))) (q (q (w 0xb2040c0810059 0x6bc016407b80f6 0x6ce0d9802c835f 0xb20dcc1b90059) (w 0x6d401641b7836e 0x7660ec802c836b 0xb20ebc1d70059 0x70c0e0402d83ba)) (q (w 0x7760e184888383 0xfa2043c1c3010d 0x1b4c31c41c3891e 0x82c3ac42f585b2) (w 0x93401642fd8536 0xc8e04483308607 0xaaa193c4bd1339 0x13d42c883a91236)))) (q (q (q (w 0xa6412e816f0ae2 0x1c5c1fa8757087e 0xc9c2ac88fb0b5e 0xb9c0ec425d89ee) (w 0x4740be817f0412 0x99428187a082fb 0x1794424897d0fea 0x1fe42f584a9125e)) (q (w 0x6240c5862d115e 0x11a42eb85cf059a 0xa3c34d417f88aa 0x143c48e418b8ed2) (w 0x179427c83d50e8a 0xb3441984f5111e 0x175c22a89150b9e 0xa3e0608ac08413))) (q (q (w 0x3340c7818b0411 0x1a6c3b48191051e 0x47422a82530742 0x5fe0bf85d48317) (w 0x105c2f2872b0915 0xeb42eb824d0f86 0x146433985e48413 0xb6423d84af1356)) (q (w 0x1d12147c5d709ee 0xb3414c820905a6 0xcac19280890b9e 0x115448a832712ee) (w 0x17542eb84f7090e 0x24ec49785e48413 0xc9c104818b0bd6 0x175c2f6845509ee)))))) (q (q (q (q (q (w 0xb9c147418b8baa 0x5f20c5c3ad0316 0xcc42fe417d849a 0x2241d6817d0316) (w 0x62e47d872282fb 0x17a419885fd1342 0x141c253857906be 0x131c17287f90c5a)) (q (w 0x62427b882b006e 0x2240df85cf059a 0x89c129817d0bae 0xde2ea85e507aa) (w 0x95c01486bb1581 0x1b4432c826b09e6 0x5f2104c11d0312 0x26840af417f82fe))) (q (q (w 0x118a0afc6db094e 0x1bec28389b509de 0x26ec4d581d102be 0x8243fc829b02fe) (w 0x173c16683230bfa 0x62401b85d7037e 0xde012817d0baa 0x26fc3fc80410e15)) (q (w 0x1dc0c487cf1642 0x1eec06785d502bf 0x1ac2e782cd0a4e 0x5f601b85ef0bae) (w 0x17b415981b704f5 0x20ec46286390bd6 0xb3419085b10a6a 0x39401b85ef0b9e)))) (q (q (q (w 0xde4489831082ff 0x33c131815b02fe 0x5f4096812b0b72 0x64401b85ef0bae) (w 0x2d340ad88dc844f 0x173c16680cf04c6 0xa3e2eb80370bde 0x39c2f5826f05e9)) (q (w 0x103c47980370bde 0xdc2f785cf059a 0x5fc073876c84df 0xb34137843f07ea) (w 0xdc2f785d7024e 0x56c12b817e84df 0x49c46d826f04ce 0x17bc2eb817d051e))) (q (q (w 0x89e1138191006e 0x9ac278850708c5 0x33c059428f84d2 0x110c220840f051e) (w 0x1a1411385cf059a 0x2ce2eb80370bde 0x33c5a6817f0255 0xa3c2d8817f81a2)) (q (w 0x5f42e782cd07ea 0xdc2f78685044e 0xa3e05983790bae 0x16c401b817f0bdd) (w 0x9ba0bfc5cf059a 0x104c0bf812d0e8e 0xde4147843f14a6 0x175c34282270166))))) (q (q (q (q (w 0x17540be80370bde 0x16fc08f86e48167 0x72c2dd8ace82fb 0x6243fc8077039e) (w 0x5b42eb81bf0b9e 0x175401b85ef0166 0x1d0433c85ea82ff 0xb0c0d787de839f)) (q (w 0xacc0eb8755044f 0x972137c26d022e 0x28b41608455090e 0xf414c857909ee) (w 0x1ca43da869b041e 0x174091826f0bd6 0x7412885cf059a 0x6440c083ad02da))) (q (q (w 0x5fc2eb81cf031e 0xdc2f780b30c72 0x71439e403d8baa 0x14c414c8575087a) (w 0x3ac073869b1076 0x63c0c885cf059a 0xf40948639039e 0xdc2f785d70baa)) (q (w 0x1d54113827a81d7 0x3ac2f581818566 0x18e401e812901ca 0x2cc0b6801d04a2) (w 0xdc2f7817f075a 0x9b408b8180807b 0x12bc21b873281d7 0xb9c23e87570303)))) (q (q (q (w 0x16d20e7c3ad0bae 0x223c005850d07c2 0x11543c681a709f6 0x1da40c781cf0bda) (w 0x3441da85cf059a 0x17ac3da8197019e 0x5b400e825101d6 0xf408f8639075a)) (q (w 0x175c2ea817f0166 0x12020d3c0370bde 0x17b417384c1155e 0xa6434b80490f1a) (w 0x65c0d382970536 0x47c07585eb0f6a 0xf406680d1019e 0x7431c825102fe))) (q (q (w 0x173c16680b302da 0xdc2f785d7075a 0x148459189c8807b 0xeb401e85fd07a6) (w 0x12612682c8807b 0x9ac2f581890566 0x17aa059c3ad0d36 0x17bc15282b31372)) (q (w 0x5fe01e85e5006e 0xb1c11589c10499 0x17bc1d680b3052e 0x14842ea817f006e) (w 0x1cca059c639075a 0x103c14b87591132 0xe74128895311ee 0x69e1d685210bae))))))))) (q (q (q (q (q (q (q (q (w 0x73e16387db09c5 0x89e11589bf0499 0x103c39984af039d 0xeb429085d7089e) (w 0x178425f88d0839f 0x1f7c38780d5040e 0xcd417782eb05e2 0xddc1c883970622)) (q (w 0x1cc11382c7039e 0x5fc0d3801d012e 0x173c16685d50c72 0x34401e85e5037e) (w 0xeb429080cd019e 0x102401b85ef0166 0xaac58b8740803b 0x25e2ba85710b22))) (q (q (w 0x3442798ad70b29 0x20ac404850b0556 0x1c5c39a89bb012e 0xdc2f784f7082e) (w 0x175c3fc82cd0b9e 0x742fe803d0bca 0x3b4393850a812f 0xaac2c880d50ae2)) (q (w 0x26ec27b80d10cf6 0x1ec2059c4170e2e 0x25c05987411012 0x105c38b89bb0ff2) (w 0xf42f2801d0bfa 0x173c2eb80370bde 0x3b43934097859a 0xeca051c2670146)))) (q (q (q (w 0xfcc05180cd07b6 0x64416182970eae 0xeb412685d5031e 0x1c5c15289bb0112) (w 0x173c01e85e5082e 0x742fe85d7059a 0x175200ec0370bde 0x7604b801d0312)) (q (w 0x1484024403d804a 0x21b411787228093 0xbbc4a38a4d030a 0xf144bf86c309d6) (w 0x15ac1e080f312ae 0x1ab42bb85e10b62 0x2260778abf04da 0x11417789dd12e9))) (q (q (w 0xbc3a8803c812f 0x5fe2d1892a8167 0x16c42d1837b15ed 0x1b40328b4d0a6a) (w 0x2e402380b4830b 0x25041db892a808f 0x167c03b86630f7a 0x11bc3da40b98b62)) (q (w 0x69e27780ef0f4e 0xfe411984a11419 0xd7c29785c90afa 0x7e40a08884837f) (w 0x1d6426c85cb122e 0x12841c0833f0cb6 0x12e425b84f71362 0x8320e7cabf0e3e))))) (q (q (q (q (w 0x73c3ab8777122e 0x190c323871f157e 0x10cc31a86ad0c92 0x73e403863b0a42) (w 0x854106c8830c7d 0x191c1ec840901be 0x148430682158c92 0x20c4f341cf839e)) (q (w 0x4dc083803c844f 0x3f42fc40c98192 0x4e401882ae81fb 0xf6419880df1416) (w 0x73c29080850063 0x13c414c8948820f 0x134c17b8a33062a 0x20dc177871b0fb2))) (q (q (w 0x199c27b81610962 0x183432486430c8e 0x242c32341cf9006 0xbbc491425d8e7a) (w 0x9be29081cf0e7a 0x41c32484b10c76 0x12f4137428f8c82 0xa3c3738705039e)) (q (w 0x41e08385210c92 0x406886690c0d 0xe9427a426f8532 0x128454c89b102ea) (w 0x1d5c13788830146 0x1ec414c8255142e 0x13dc3ec83b90e2e 0xef403b81408147)))) (q (q (q (w 0x50627b82df0cb6 0x1fe413780b90325 0x1f640e788d504aa 0xed43c789fd09ee) (w 0x19240a083210aca 0x190c1b084c90c1a 0x9f205cc41b0c6e 0x92c1648107036e)) (q (w 0x83c1c587e70be6 0x291c2e98635054a 0x18f405c80dd112a 0x13dc30683b50f1e) (w 0x9bc3a240b98c92 0x41e27b87d91282 0x285c03b8073037d 0x12840d6865b0a12))) (q (q (w 0x13dc3ec8361020e 0x1f643d841078772 0x28c2658a008283 0xc5c0448141142e) (w 0x1ccc1dc8717020e 0x13dc1b080b915c6 0x183432486430c6e 0x2aac07282808113)) (q (w 0x1f401e40a3836e 0xf6411380fd0192 0x28c3c7863d0173 0x196c3e540c9876a) (w 0x3f627b80c30f62 0x18f2083c20d0c91 0xa6407e80311376 0x190c27b87d9020e)))))) (q (q (q (q (q (w 0x21413680c90c92 0x21608e81730992 0x105c4ff83f50d55 0x190c31a82150c7a) (w 0x4740b984c90c92 0x214064c3610112 0x972042c6410112 0xbbc3f484791086)) (q (w 0x12c423484c90c92 0x64a042c0c9010a 0x9543fc8267004e 0x2262af85710532) (w 0x95c4be80411379 0x6244d187470252 0x1e22020c7cf00ee 0x118c4de84cf008a))) (q (q (w 0x1f3c03b84f112fa 0x8bc02080d1019e 0x1c5a064c18910da 0x26cc45482a51112) (w 0x13dc24d865b058e 0x1b4414b86f50a46 0x2c84436822b0192 0x1bcc37786c500ee)) (q (w 0x33c54b40c98312 0xfc021812881fb 0x41e14b8154807f 0x40608080fb0079) (w 0x5aa0a0c07d026d 0x7020aac3cb141e 0x4443a8827f0442 0x4dc03e80d6837f)))) (q (q (q (w 0x2c0c39e40d78266 0x1acc41582ef0a76 0x1baa0e7c0250dea 0x40c13d8197108e) (w 0x73c177863d0566 0x18f40818860839f 0x14c40c882e0841b 0x73c36286eb14b2)) (q (w 0x3742ba856b0af2 0x1acc41586ef09ee 0x3d210ac6f5041a 0x62444f88b711aa) (w 0x47428482150b7e 0x20ac37784f701ba 0x1acc37a86eb0d8a 0x235439140f5841a))) (q (q (w 0x17a427b84a70936 0x8dc0fa421586be 0xa940a280930586 0x1f1408381590bfa) (w 0xe405f873701be 0x1d641f9829701ea 0x1bbc33282150a12 0x94c41586eb0c7a)) (q (w 0x73c36284f701ba 0x24e10686b30dea 0x75432781911165 0x107426684ef078a) (w 0x1bbc2ba80930c8a 0x374129882b0dd6 0x83435986c509ee 0x2fc4a440938dea))))) (q (q (q (q (w 0xa9c14c841d10ba 0x1b1412980931182 0x83435984f70dde 0x1dd2049c0250dea) (w 0x3d611689210426 0xa601580290e81 0x22083c23b047d 0x5663a0869b0532)) (q (w 0xb8a0e7c2991551 0x7543a941f58b3e 0x85603d8910841b 0x2cea110c6671699) (w 0x146c3978733065e 0x8be27b84550ff6 0x8fe254818f08c5 0x65212ec4171601))) (q (q (w 0x5c00e4195840a 0xf2102c0130036 0x4e00d80170026 0xf6422840178722) (w 0xa0622980128037 0x11341c884010025 0x6e1ec801b08a6 0x203440988110025)) (q (w 0x1854140428f87a6 0x2502140c3d31022 0x1c4c27983a50cc6 0x204c2148012855f) (w 0x205410b80128583 0xaec16442179022 0x93416580b903b2 0x6c22982c105ce)))) (q (q (q (w 0x20c00e42bb87b2 0x24c36e407d80fa 0xb4e0fc8332859b 0x1e6a16cc3e107c5) (w 0x11c05b808f0136 0xe641c9879a808f 0x1a44114047808e 0xa43a187e280d3)) (q (w 0x1ab435781268137 0x8dc59940b784da 0xa6c4e142c98592 0xb8634d8741039e) (w 0x1ab404d838714e5 0x3ec03e42eb84da 0xb209cc13901f7 0x8e617382390366))) (q (q (w 0x6e403d81151445 0xbc4525411585fe 0x15ac52c852a8373 0x1ed406f87d485eb) (w 0x68c1f742ff832e 0x135c0ee8a748347 0x8c41c587e70f12 0x126c4e388a88463)) (q (w 0x10442b7431581ea 0x562191c38710ae 0xc9612987371582 0xcae4e389b10a11) (w 0x9da028c0510381 0x276205ec25b017a 0xe8c2ba41c184a6 0x1ec04083ac84b7))))))) (q (q (q (q (q (q (w 0x54c0a1801c865b 0x1034047807b0102 0xf200ec24f12d2 0x4600c8011002a) (w 0x217c3b880bf05d5 0x26c42888744802b 0x1ee5a6830e8033 0x1ed2047c76b0885)) (q (w 0x76c50b424f9076 0x38401b42eb83c6 0x1d04540869a806f 0xcce12580ea81c3) (w 0x2a3415384b10029 0x5160a281d2866b 0x262a0e9c24900fd 0x9a219fc4b9045a))) (q (q (w 0xd621a2c2671506 0x61c0ed85a105c6 0xca43fc86d10bba 0x78c12a8a170532) (w 0x76e1fa83f709ee 0xd260e481971411 0x9fa1a5c8ad01f1 0x188a13fc011056e)) (q (w 0x41406b42b781be 0xe6400940d78c7a 0x1440b5434f8726 0x14608b827b0446) (w 0xccc32442238566 0xa6c1df4333902e 0xbb4179878486af 0xd7601582e286b7)))) (q (q (q (w 0x50c3e282b502cd 0x8f215ac011021e 0x20433f423d8022 0x2060088a9f0116) (w 0x50c3e2814b02a5 0x54a06dc01101b6 0x2a7c04582a10292 0x9a2007c0e3001e)) (q (w 0x22e171835d01a2 0x9f2071c0110ef9 0x52600881b70562 0x4440282410561) (w 0x54e29082808297 0x85e1eb8521042d 0xaa410888570431 0x45c120827e8423))) (q (q (w 0x1014009421981d6 0xa6c2ba427f881a 0x16740a842818532 0x4410e80af013e) (w 0x2be44e81cc813f 0x1b4a0a8c0450621 0x44396421d941e 0xac6008878a8543)) (q (w 0x91a171c0110fbd 0x4441342478022 0xd960088b2886bb 0x27ea1b4c01106d1) (w 0x44018436d8022 0xb2600882c88063 0x8f2008c011164d 0x8740b543738a42))))) (q (q (q (q (w 0x87606c807c82d7 0x90417182a10589 0x4ca11bc2b1046e 0x21da10ec137043a) (w 0x86432042418532 0x86432342b18d6e 0x18f21bdc6bd06eb 0x7321c6c6b30432)) (q (w 0x19020cec19d0162 0xe3e37686b70c96 0x4a0a5c14b0591 0xd043a242c9880e) (w 0x23ec1be82848723 0x12f43d8437d8826 0xe56159827c8727 0x34434d81cf0555))) (q (q (w 0x164c1dc87171282 0xee43d843978b5a 0x1c821ccc41b0e2e 0xb0a1cdc4f70f62) (w 0x5b402f439d85c6 0x148454e801080bf 0xe8e33188e48023 0xc063ae836f0601)) (q (w 0x136425c80ab1619 0x2ae0c7845f09a2 0xeb64f08a8905c5 0x1fa097c07d025d) (w 0x51412343b185a6 0x40c13d82c304a2 0x36401b41458566 0x40c086812e806f)))) (q (q (q (w 0xdc09940d981be 0x37c44541038282 0x50611b8646825f 0x1a6a09cc1390439) (w 0x104c20c88a90482 0x13dc4cf8387050a 0x167c4eb4241906e 0x104c47e835b0e92)) (q (w 0x90441b8387050a 0xf40da81128483 0xcb40f94113821a 0x434089824b0102) (w 0x1f641ad8668821b 0xe1c25a84f70826 0x37c09c41b585e6 0x7ce15489c28273))) (q (q (w 0x1bac19a80151056 0x1bfc43f86210dfa 0x94c3b48267004e 0x14ac0a88276848f) (w 0xaa42ba883b169a 0x94c19a8387002a 0x1c440a8c26d0d5a 0x16cc09d427b8d9e)) (q (w 0xfdc1fa845b08be 0x94c3ab875909ee 0x4ee3b4826d0d5a 0x33c013827b0d9e) (w 0x1da40c7825304ce 0x94c13380270cf6 0x1bd213dc769048e 0x91c13d86f31106)))))) (q (q (q (q (q (w 0xaa6441862a84f7 0x91e13d8629048e 0x5404d833503e5 0xe1c1698150802b) (w 0x9a20a8c0cf01a2 0xe1c0a882d3002a 0x7ce39c854a802b 0x5213dc0451255)) (q (w 0x5612986fd0df2 0x1baa1dfc24b058d 0x6ac3354015802a 0x14a414f856903ca) (w 0x1c0c0d880e70b0e 0x6ae0fe826d0d5a 0xa040d8ca2d049d 0x6ac27b829901ba))) (q (q (w 0xfc4134864f03fa 0x79613686ad04a6 0x17c15283bf0c11 0xa04295883b017e) (w 0x148c38884f701ba 0x79406880cf02a2 0x1ab400a86cf052e 0x6c42ba405f84da)) (q (w 0x5c20a8c26d0d5a 0x155c3d78277028e 0xa040f581511076 0x20ac27b829901ba) (w 0x1bbc0f280d10dea 0x94c00a805f0de6 0x84200ac26d0d5a 0x16ba02fc253087a)))) (q (q (q (w 0x15e41fb83f51366 0x13dc14c87ad0936 0x188402f862b028f 0x189430f838705a6) (w 0x1ab412380150c52 0x1ebc0a8401584da 0x12c4515891a8363 0x9b43568387066a)) (q (w 0x33c3b48027034a 0x1532108c25304ce 0x104c394813f1076 0x13fc46082a70522) (w 0x1da4013826d0d5a 0x4fe1298267019e 0x246c123c82b0e21 0x9c0678211027e))) (q (q (w 0x9b4356876904ce 0x84612981a50d9e 0x9041c383350761 0x94c0d2826d0d5a) (w 0x1cf423881688483 0xb1c15287710e2e 0x5b429186090496 0x15d42bc8a81016e)) (q (w 0xa5c0d2826d0d5a 0x94c13486cf0422 0x9de0398962849f 0x90412782990e21) (w 0x23f2127c6cf0422 0x47c148c83b0b72 0x246c48b8a250242 0x1ab412780d1019e))))) (q (q (q (q (w 0x94c0d286cf04da 0x84412082470422 0x19bc4c542118d9e 0x7fc57f4241887a) (w 0x99c01380cf1236 0x9b435682530ed2 0x94c0d280e083ff 0x24fa123c4b1151a)) (q (w 0x5c4519849b0116 0x2dc12384f709a6 0x15d42cf826d0d5a 0x12c454685790ab2) (w 0x15d42e88253034a 0x94c0d2826d0d5a 0x91e2588a8d167a 0x91c127c1f9151d))) (q (q (w 0x12c40d28a8d03fe 0x94c10886f30dde 0xaa40c941ff802a 0xdf441b42118ed2) (w 0x26c03f82108553 0xe1c51585750ac2 0xd7c1548625151a 0x9045158a8d0af2)) (q (w 0x189430f83870962 0x1ab400a81ff0c52 0xfc07c401584da 0x2d3420b81290622) (w 0x1e7c13382570e9a 0xb3a0ffc545070e 0x1f8c0b682118466 0x7fc0678b4d0b72)))) (q (q (q (w 0x15f43a5851f0b5e 0x15e41af852f0f62 0x13620ffc79f0aea 0x151c22f814d0466) (w 0x169c2bf83871232 0x28c38342418a52 0x20b2154c4170d7e 0x994013879f0482)) (q (w 0xeaa167c267019e 0x15740bd84f5106a 0x20d4452417b8326 0x117426c84f50466) (w 0x10c0a682dd08be 0xb3c03287e30622 0x9c067817b0f3e 0x13fc12a826504ce))) (q (q (w 0x14620a6c38703fe 0xe5a167c4b70832 0x27fc1548a0107ee 0x13fc167814d082e) (w 0x5361c3879f03fe 0x14d441683850641 0x99c0678265004e 0x1f8c22f8a3a859f)) (q (w 0x13dc13282cf00ca 0x27d4209841909da 0x53425c88970ba6 0x1e0a0a6c3870f3e) (w 0xc4419081250676 0x169c15582f90e96 0xe1c29485350b22 0x1b7c19986be8557)))))))) (q (q (q (q (q (q (w 0xccc24f84628667 0x19418880430256 0x3443ec82a90556 0x99413584ed09e2) (w 0x28ac25b8aa301fa 0x1e7c0a681e303c2 0x16942ae414d870e 0x1b419d819305f2)) (q (w 0x1e7c0968783011e 0xac3f142ab870e 0x84448c402b80da 0xaac2d2858102da) (w 0x142ae85650ac2 0x12e41c3817b0326 0x16134802b096e 0xbe411985850b55))) (q (q (w 0x23c24e88bf09b2 0x12e41c3879f1632 0x3144314211896e 0x2462155c1290fc6) (w 0x160c2d4823310e2 0x31c23085af0b62 0x8440b682ab0246 0x12e41c3879f0482)) (q (w 0x31e134802b096e 0xfe032803f0621 0xa2c3a580c70009 0x1fc27f82870512) (w 0xfc0a682d30552 0x2462002c4b9070e 0x16a43a589c50d32 0x13dc14c82810f62)))) (q (q (q (w 0x1e7c25c84b7000a 0x161c3814d05a6 0xd042ae85a51231 0x15a01fc4ad0326) (w 0xac01f838508be 0x104c20c84ed04d2 0xaa403f88970ba6 0x27d41c382d30f3e)) (q (w 0x174c3d8402b8492 0xac01fc4f70e7a 0x53416980050492 0x16041194005870e) (w 0xd0c0398b4d09b2 0x1e7c3c1808f0b72 0x116426c402b870e 0x46c2c184f50466))) (q (q (w 0xccc3f182dd0b5e 0x1d2c015812502da 0x1fc27f8287144a 0xe1c169879f0552) (w 0x534002825f019e 0x1d12015c4b70972 0x1ec45a6874b0cb6 0xac27b82990502)) (q (w 0xb4c3cf84b9096e 0x140678387029a 0x16941a08918800b 0x161c2c5841911f6) (w 0xaa403f829f112e 0xfc1c382d30f3e 0xb4c00289f50492 0x502002c387029a))))) (q (q (q (q (w 0x1b3c00a80050a46 0xbcc0328310800b 0x121c20982ce8057 0x7fc27f82550fda) (w 0xac2588a2b00b2 0xe6c03f403f870e 0x164515803f0492 0x1b9a01fc3870962)) (q (w 0xfc35e893906ea 0x5400288030d9e 0x148c11b863c800b 0x14dc13e4005800a) (w 0x1401fc617036e 0x15e0028623002a 0x187430b86790c19 0x18a430f80571616))) (q (q (w 0x1eda002c015000a 0x1dc45087bb0522 0x19241ae8816802b 0x1b3c04d80150a46) (w 0x4fc4cc4057800a 0x31c0fa8280818f 0x15c27b865b02fa 0x1b3c450809b002a)) (q (w 0x1419f80770fc6 0xd7411885fa802b 0x5435b86350a46 0x14c3c14015800a) (w 0x14e03b88a10f6e 0x27c16382b905c5 0x1a9202bc2b3022e 0x27fc1f983b31612)))) (q (q (q (w 0xacc02b83db0dd2 0x148c3248707102e 0x1f8c16d86cf00a6 0x14e00a800500ee) (w 0xc5402bc26f1325 0x1de438b83f50f62 0xab419f87e31142 0x13dc03b865b070e)) (q (w 0x1d1204dc799099a 0x26c209831500ae 0x13dc156865b099a 0x228400a826d00a6) (w 0x1f8c1c387990d9e 0x56002833f00ee 0x11041fe83790b79 0x17242f488fd087e))) (q (q (w 0x1ebc2dc8af91076 0x228403b85270f76 0x1c2029c2530cc6 0xa641408609162e) (w 0x2b1441580c706ba 0x57c37e40578d7a 0x1ac29387bb019e 0x8a2038c6cf1142)) (q (w 0x1d5c04e81bb0302 0xacc163829705c6 0x1b9c20b88e48137 0x21b40728117030e) (w 0x182404d822b013e 0x191c02b807102da 0x5438287110a46 0x5600286cf1142)))))) (q (q (q (w 0x1fb43bc84fd10d1 0xd04450879905da 0x1dc3f184b113ea 0x95412486d080af) (w 0x15c2098745095a 0x12c44fa8a2b0682 0xe1c25a87e31142 0x1b3c3cc82ed00ee)) (q (w 0x1ec414381b480af 0x1aa44b28837050a 0xe1c15684b50f32 0x5436780571142) (w 0x76c3d84057800a 0x1c5c14b84bd0eae 0x27c20782c70e66 0x11a408b834902d6))) (q (w 0x191c15988a10d9e 0xb7c157409b8d7a 0x26c3738831082e 0x1c44038816d0c12) (w 0x15c58286a90a46 0x1445086cf002a 0x2bc6f5002b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1080987066072211496),(4,2150150837085366486082543937691666),(5,1805979735667294212),(6,594277717488728213050876919941),(7,1004423673787064453),(8,72846340961486831948906672),(9,14631420108),(10,8855446045266509471769),(11,1085491219885859020),(12,170158797678747556601492693161788345565230),(13,1153054010859307161),(14,72845344513005343035793448),(18,52),(20,37936842579973),(21,56630217744391),(22,1044931881714384936),(24,15100993689),(26,1013428677239939205),(27,10268876934),(30,9798992004),(31,1040415080430501912),(32,2150185501824281222470252531752980),(35,72543851193592405302509703),(36,132506252197928),(37,1013427571419430952),(38,7932527837642320191496),(39,122408351417453870964113474),(40,69521425950588290358042665),(41,20605305827015924532913360268026970137),(42,68176163889199),(43,8855446045268321411097),(44,62129319837743),(45,1297059234885861385),(47,508950742049398831),(49,391835709717291015),(52,62126970511365),(53,238713322386694149),(60,7969709596305851031687),(61,14647030083887124652050),(62,689131016530862120),(63,4575269945379467411500),(64,990879338927792168),(65,84121834528808),(66,86869002608693),(67,648593671881523241),(68,973058653721331985961728704552),(69,97926681079911213450018841),(71,307041169856022777004009472032),(73,123155570753623),(74,112712559730836),(75,14456794668666924536489712367167520786),(80,1013429776952729724),(81,1040432125545472040),(82,119861264629893),(83,33853944789819433645621292),(85,153825244167929796851976121043040724066313),(87,2271892336428437271148201213296648),(88,6912614447),(89,7932924201697455186054),(91,14646962521644095184916),(92,123707340300328),(94,30239120072723),(95,34088551882759),(97,4612194973017929228297),(100,594278922429555629329291223065),(101,87421241950355),(106,14499438108649850052614),(107,8265114240749159579688),(108,824246153251299368),(109,990879339263451281),(110,67073900716079),(112,37480611379036149355233300),(113,16175079607),(117,968374537011060776),(121,51682885427207),(122,4612194980714175127593),(125,5866753749204947345448),(126,29139474259987),(128,87421443301508),(129,118757524684840),(131,170159960956082822439583722504833359708184),(134,1080964526554357800),(137,100615985332264),(138,8523364123394603802664),(151,120960776110233),(156,972864940954525736),(157,2535563674273743304573928333549586),(158,10404378038771523207186),(159,3578938598716579684377),(162,1085470876571525273),(163,20771479608898340437291400435272630316),(164,127005875339304),(165,17181368360),(167,18611342124023834695230299157373141008),(168,144296672407940112621933042039261132537860),(169,16175079639),(170,69521425955105634350522518),(171,123708816695429),(172,2535563670040953260794049395326994),(173,563003285842657312),(174,56630687965263),(175,20771337619641134758396913779896107012),(176,68726389661775),(177,1571790908461334574),(178,1035946675980673174),(180,122408351399434524518039618),(185,548888),(186,222108194734179),(187,218259904036963),(188,224307217989731),(189,1360484308933389308519641613150380963592814596),(190,2535563674272599466825920662478873),(191,1837523628246237188),(194,18777495623495135274068984734681284617),(197,67299590950617525996881557932907003970),(201,10773348923201055662084),(202,12684927108),(204,309517049565559564241887109145),(206,56628003282952),(209,56628070391815),(210,56628540227631),(211,3800475183379724541977),(212,262460819745340580137078677510),(213,168797668332686452894987854638712916852740),(214,563017030140936269),(215,100617059360808),(216,144296672407940112621933042039261602455556),(217,127005338427432),(219,127005875298344),(220,62128245579783),(222,68176164077622),(223,8486470648441458442281),(224,562980193548214313),(225,1360497922055856074592170103423649145459949612),(226,14905532219789083598901),(227,5839020087),(228,562979093499682854),(231,68723436593172),(232,309518863655463439163707596844),(233,4575287984517189845036),(234,14647106643980540108804),(235,792724804889280552),(236,1044931881714614312),(237,309518863323381499694514872361),(238,16108036137),(239,391835709247488007),(242,2150187988282718978287986532360212),(243,309517049897745089800708833342),(245,1806001728584532012),(246,25994524856640257776566276),(247,118761685459079),(248,56630687752199),(249,30831187460366751316115481),(251,62129320009773),(253,1182071540700742911100902374766373612128714758),(256,1040449722094133361),(257,247727118711201797),(258,119860593524789),(260,5645158597950269988905),(261,490921499461754888),(262,8052396419138852539725946580033540),(266,6493970066010503438376),(267,132506252402841),(268,118209782210600),(269,122060220588185),(270,972861642218315816),(271,2150170653798582304298481154973740),(272,14647178713120188342281),(273,8486502191233452204073),(274,8855482117502225014982),(275,123705326870568),(279,2535563674878353806357027938058284),(280,8855477549019665997841),(283,17181171752),(284,1085494515534463016),(285,2535581006945081626021041403142168),(286,17181843615),(287,563005485335617581),(289,170158797800422201137370229743438962958373),(291,279806489213177384788853882905),(292,7382474811),(293,11879456808),(294,16174686248),(295,62129789444141),(300,32989308706842),(301,17613609726801645310645864016870703108),(302,463924093771784199),(313,8560329635047307460663),(315,53327991832593),(316,33854018585813373099032620),(317,11953940541167540166660),(319,1810638),(320,14610384314609596538926),(321,558513431587323951),(327,1153054010859249823),(329,53332153065480),(330,8117549264022321381516),(334,18740379584585983085174805),(336,12819202207),(343,17614360265098335838291605338993270809),(344,1035946118640746536),(346,999920077985013907),(347,126453837250584),(349,77380144826435015172890664),(350,140752589668560),(352,9445746398265492471967),(356,123709890969806),(358,123159664861280),(363,463926289104052231),(364,53882311630898),(367,8389238854),(368,2535563673969962174541594146013188),(369,1548462),(370,7969556449176353939497),(371,132506789404712),(373,2535578529251724983796537707946037),(378,982955222011022847953982242820),(379,495452589698260999),(382,562979093499682824),(383,752185259537653813),(384,8265105224756295360662),(385,1085495064686297128),(386,68727664648261),(388,8389255176),(394,170161456479579710728414046813134543822889),(398,7181353014),(400,15053020595190753755202),(401,2535581006945450578928460183814183),(402,20771337584975489112424852646787170308),(403,67077122310191),(404,110016861775403971802210345),(405,20771662167918049804681382670233034818),(406,1080944184649654312),(407,56631426015279),(408,15101100185),(418,37480611401553047779131412),(419,88859848194340626935234600),(421,84024144933895957916082194),(422,191323345518685),(423,123709689569425),(424,68726255362056),(425,8389271631),(426,123615875086331373792002073),(427,562979093499682836),(428,67076719501380),(429,2150190460838805019495259122638869),(430,17181171857),(431,1842030525603495980),(432,7584014415),(434,968382234062151812),(435,118760409899029),(436,17181368465),(437,118761685901462),(438,999917878961758340),(440,132506252394582),(441,16175079583),(445,1080982115585540136),(454,1008924520473870376),(455,1035946118641090614),(456,2211045117290069521017846190424108),(457,33551602667954986151231532),(458,12282282143),(460,37782842982576186873790508),(462,12752126126),(463,990910678968729732),(464,463924641380319239),(465,18611260979527418648473587329595023382),(470,140749770580121),(471,1044962121572868231),(476,8389378095),(483,16040583293),(498,32040076413527476763377691),(504,30238247649287),(511,47832446869511),(522,4501446954582133850135),(535,1012666085185398941849200246788),(536,123160269267102),(547,47832447131655),(549,56630687752217),(555,67625804152854),(557,37782953708079925550268453),(569,563017029201076269),(577,2535563673064706714421764238442528),(579,67077122302031),(581,14429659286),(585,7181492294),(586,963870935839670358),(587,62125561405457),(594,980482667179540401472563265577),(597,13429734148748914294828),(601,88859811125191751070040070),(607,13503521126143398363182),(614,8389255239),(617,4612194985665668923458),(621,855780689780817940),(622,454892702644117521),(624,27204004155144888637243396),(645,563017027187785773),(648,563000534513369133),(649,153825244147664717502069400768077677871108),(658,1751936540138848260),(659,22542136057876),(661,1787965337157812228),(663,1751958533056086060),(664,1823994134176776196),(665,3318039),(667,105015642619928),(669,4612185974616713781292),(671,3318037),(672,3186967),(675,25994340335139282386731012),(676,463901001410486280),(677,30830818381368988665061396),(679,508963385963290661),(684,3318049),(685,3350817),(687,3219749),(688,3252517),(689,215510721765392),(691,138851157778465059468564646103657614475270),(693,3252519),(695,262470492369517728868474404903),(696,1769972931565568044),(698,1783483730447679532),(699,14499618272979467206722),(700,1819512527466643500),(701,18777495598732707341913596935089995780),(706,3350833),(719,3252549),(720,3318085),(724,3252551),(727,14942340130748496445506),(728,14610298737421724516418),(729,1787978535861379090),(731,1837518131762454546),(732,53331481591816),(736,3318109),(739,3318111),(742,463926291520200745),(743,80273342496875),(745,67077793251375),(760,8855121781692070961176),(762,105015575674934),(771,309519164410985141246384873478),(775,1013430876867526815),(778,140752589643991),(780,83572547723273),(787,990910675546087557),(790,463926290647785513),(793,28412966742138079974432772),(807,454892702778163205),(809,463893304023654407),(811,463901001746030614),(812,454900949786730537),(813,563017031214538760),(815,391843406902665236),(816,2150098845114873774626535595196422),(817,238718270792998917),(819,56630687506451),(820,2150098844208105591415721020260358),(824,60480052543575),(828,14429905055),(834,68725986926624),(840,727939572700690847966047551493),(843,120409141010580),(845,32989040254996),(846,72544072545535533589348484),(848,1013428677172691077),(849,1040450275608043655),(850,16107348102),(851,972895729294188679),(852,32040334546334672830668825),(853,2535563673064706822519151753879605),(854,1491011),(867,68725651234869),(868,925763),(869,62129655119889),(872,454896551270432809),(875,4612194980714644938793),(888,508963389050380329),(893,33854018585804027250196524),(903,17614319690375608294463698737041571844),(906,436896998114320454),(907,8389378110),(908,13503521121195059208270),(909,62129319985239),(910,56631157776406),(911,37783101322572059034271799),(913,13503566162689428013134),(916,34088551882774),(917,84122774044758),(920,262472306053458114634320543810),(921,8389509214),(922,51682885181459),(923,391843407506776071),(925,8486475169633674641556),(926,8389509182),(927,441397847553171511),(928,30240126828564),(930,262470492037476332793191841836),(931,55528894136325),(933,6510305342),(936,118209782268051),(937,34156065568772145859969028),(939,8389361724),(940,8389492796),(941,118757524570245),(943,53332153090118),(946,123705326993544),(947,986407080079646870),(948,32989040255012),(951,846773495358300247),(952,34088551882790),(953,4575269945379467436078),(954,454892702644117542),(955,8389492828),(957,2535573579304956571697381873475628),(959,140750240481341),(960,1080963974516547638),(964,43985163067417),(966,17614360195764928077464281604348329988),(968,38487470710809),(971,508960088904769553),(974,67294702850284430108386867537387028512),(976,549493036447866899),(978,16948995716527066676862577939511820292),(979,391858252256043033),(980,8560329682331609342039),(981,563017031214735452),(982,68727060865116),(983,30238717452295),(984,3910993502292410744876),(986,30240126844950),(988,123314344715804304164274193),(989,22542136057878),(990,2474706541639984282934696663859250),(992,12617908287),(994,120958896824467),(996,21442624430087),(999,454892702174330905),(1001,454917444944371744),(1003,1080982120351064196),(1004,563017031214342189),(1010,113260906135695),(1011,26391030841369),(1012,495452589698629654),(1013,62127104794641),(1015,1040455223477985487),(1016,1013430327178879174),(1017,972895730301067411),(1018,2150190453584585897409895756611588),(1019,819723305459417108),(1020,68723436593188),(1021,33551491928950896100589612),(1023,495452588557656105),(1024,55531914371117),(1025,16106971203),(1028,68723033874452),(1035,684626316519809057),(1036,56631157776446),(1037,283753167957860360),(1038,563012082606833700),(1039,118757524684933),(1040,309518561313305554164122075180),(1042,62126970707985),(1044,37782842996071042568798252),(1045,68723168157741),(1047,123709958054038),(1051,68727060881502),(1053,14647012062339038109700),(1054,262470492369517728866528059396),(1055,8191322686630142410777),(1058,8117414156583054655601),(1061,1035951624051941510),(1062,1080943083728019497),(1063,1080943082117406761),(1066,4575269963521610596396),(1068,7584178224),(1069,14647106646730057334788),(1071,34088551653395),(1075,1080987620056703088),(1078,26391030824985),(1079,62129320009815),(1082,7969556451925133008937),(1083,309519165997544756919495245870),(1084,7584178256),(1085,1801492083522560018),(1087,876604),(1088,131956429258801),(1089,68727060865084),(1091,138846172930059760117774951260976761077764),(1092,68726725271643),(1093,120960776110228),(1094,8389484636),(1096,7969961827575153287321),(1097,20771398479255693926203305536000475180),(1098,8187682863),(1101,13355319304),(1102,33853833920188962826453008),(1104,548905),(1105,7181475876),(1107,53332421566486),(1108,170161456479584663999728471862468642512942),(1109,2662705),(1110,56631425687559),(1111,59380540940324),(1112,463924644199129120),(1115,55531578957860),(1116,11732678730510846312494),(1118,876638),(1120,6308716599),(1121,1013430327178821791),(1123,67076719501344),(1124,1008924524299870304),(1125,2535563660369472862852026797801476),(1129,22542538678277),(1130,262472003526792244406432153644),(1132,441397847553171506),(1136,968378385771577503),(1137,972895723387936791),(1138,33853686508386851798302724),(1141,8892371093253319286929),(1146,56631627382820),(1149,14942340134597927993410),(1150,14610298741271156064322),(1151,132506252411085),(1152,563012082606932016),(1153,53332622385169),(1155,68725852823612),(1156,68726725288027),(1162,68726255534157),(1163,33539064520726),(1164,12027736550504988786756),(1165,144296838723706290810476723457673614475268),(1166,56631426146372),(1169,56629546967087),(1173,1459221259547115524),(1174,508966138030718993),(1176,123709488234655),(1177,62129319985231),(1178,12282331286),(1179,56631157776422),(1180,100612226949207),(1181,824227458198544471),(1183,62126970576913),(1185,26391030702085),(1186,1040450275608289415),(1187,262470492037476332793527459884),(1188,170161456337575601869779096912309474443270),(1191,47833252306965),(1194,1013431976714764369),(1196,5839020054),(1198,67074706038837),(1200,1040453574142976135),(1202,68727060881470),(1205,119687567288482864447316023),(1207,1008928926910234782),(1210,252559716987521837668862312452),(1212,563017031214538822),(1216,1459221260285812740),(1217,79173159493713),(1218,563017029805056045),(1220,16948995721480942823127809714049687558),(1222,1013430327178879126),(1223,29140346839060),(1225,262473514794756239832709087236),(1226,12839496884085584511052),(1227,563012082607030308),(1229,53332153065540),(1231,56628540252207),(1234,123710024220758),(1235,262470492332655769768214151186),(1236,12752224305),(1237,68726859505751),(1240,32040076413534073967444034),(1244,391847256133115929),(1245,68725987008559),(1246,2068969203979667413389927084244996),(1247,454892702644117512),(1250,68725987008574),(1255,117661570228361),(1257,463904850171043881),(1260,562979093835259945),(1262,29138736037893),(1268,6912958551),(1272,51682885427219),(1273,4612194981816908029993),(1275,252559717282696764445979361284),(1278,2535581006945598193421143557898306),(1283,60480052510807),(1284,118209782268063),(1288,222657547345936),(1289,32040076255883895471611920),(1290,144296838723706290810587421937615168020501),(1291,68726724976693),(1292,262472305868936625203332784144),(1298,6308732987),(1300,120960776110213),(1302,262474118076930293647676858374),(1303,2535581007852477025574502607208514),(1305,563017031214809165),(1307,14610330271413866733609),(1312,716156463525953660),(1314,8388993063),(1315,67077793103919),(1317,62127104729095),(1322,544750443514487765113372721206),(1327,67077793480751),(1329,4228358193),(1330,13429734148748914237484),(1331,58829375463477),(1336,716156463525953590),(1346,53331011706888),(1347,486447590205202473),(1350,7382458423),(1356,8214613602077204696530230297436181),(1368,423386197420032007),(1370,360325355799781397),(1375,6107619350),(1376,108097937136992260),(1378,30240126918697),(1380,454896551404675113),(1384,53331011772433),(1388,56631157776439),(1389,20605184021130399021559869065257959430),(1391,1010196854899879905402200621122),(1392,100616455315609),(1396,454909196123938857),(1400,1301576577401798660),(1404,15089733919008555704326),(1405,463918594938707993),(1410,6913007695),(1415,123709958054086),(1417,7181492262),(1420,17593863929873),(1424,454892702577008665),(1434,123709958062288),(1438,60480052191239),(1439,1040450275608019079),(1444,999919526551478414),(1446,1787965337627672585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac067815f0dd5 0x2284038c06b0a4e 0x1baa04dc6ef00ee 0x26c37788a102fa) (w 0x26c06486ea8137 0x14c413d81ca8137 0x14342bc82630b42 0x291a04ec8a10d8e)) (q (w 0x15a04fc22d1036 0x5600280150136 0x240431040578c56 0x26e31483870be2) (w 0x148c04d835d0c19 0x54002861f00ae 0x560868602800b 0x15e0e783670d8d))) (q (q (w 0x26e00180f913b9 0x152c07787af1311 0x2bc40b840c784a6 0x1f644bc89468193) (w 0x1e9c22b8933074a 0xbbc07789b9034e 0x49c3d287b481f3 0x1924213882f01ca)) (q (w 0x17e3d7820300be 0xecc35083650d7d 0x4c0938407019a 0x2c3c1e7842501ca) (w 0x75a08dc3d30fe2 0x92c3a8869d006a 0x1afc30587ef036e 0x1fac188805d0e0e)))) (q (q (q (w 0xf4c02f811b05d2 0x183c46182c8806b 0xf4c38387ef0c92 0xd408dc37700bf) (w 0x4940558740806b 0xc2c13a8311054e 0x2c3c37f80e505d2 0x94c3248427105e)) (q (w 0x222c15181488157 0x1afc4a284090d4a 0x2aa0a0c3d30e0e 0xd400281410236) (w 0xd637486d9000a 0x1fc2055c2e9079d 0xddc050878905d2 0x8c430583d300be))) (q (q (w 0x1c3401a87070dd2 0x181c0a84035800a 0x1f643d7820301ba 0x101c007405f89ee) (w 0x109c009803d0be6 0x20bc4c68b3f0176 0x19403680e50a8e 0x1fbc58c812d024e)) (q (w 0x103c59a400f87a6 0x12e42e9873306ee 0x5243c0406d89ee 0x222c14b82a30eb2) (w 0xe3c00780cd0812 0x3e21983d300be 0x3a006c6a10019 0x1a40b8400f8d92))))) (q (q (q (q (w 0x15e40a885590052 0x37441581cf07e2 0x292c508406989ee 0x9d44ba81c5008a) (w 0x344067811f0f6a 0x94c27b80dd00d2 0x2c3a050c43300d3 0x5c420787eb05d2)) (q (w 0x15e43d885590e2e 0x24fc2b1411b8866 0x15c44182db0112 0x1f64036811b0532) (w 0x10cc00780a109ee 0xa6c0a8400f87a6 0x9f202bc69b07e2 0x1b24007406d857e))) (q (q (w 0xa5c4d486ca801f 0xacc441849b0bfe 0x18ec35886df021a 0x3c360805f0143) (w 0x1b0403480a080bf 0x14219800f00be 0x2ac3c8400f806a 0x96a02fc3b305b6)) (q (w 0x67c33040a1839e 0x47c3da82751196 0x94c33180a1019e 0x1bdc17482248143) (w 0xecc16d879103ba 0x334067809d07e6 0x2ae03b89dd0252 0x2ac07289a5105d)))) (q (q (q (w 0x1dc27b809f0fb2 0x3c00283d310ea 0x98416c40ab806a 0x24ac02283f90396) (w 0x167c0bb852b0b82 0x1dc45085750af2 0x196c3ec809d019e 0x1b7a08dc0cf00ee)) (q (w 0x149c09580cf02be 0x50603b88a100d6 0x1b7a0a4c7d91425 0x8c40a482990dae) (w 0x1dc27b809f0282 0x10cc00780ab0dc2 0x1cf2007c035000a 0x123c43f885914c6))) (q (q (w 0x9aa007c035001e 0x1bfa01ac98f0a9e 0x91c0de40ab83ee 0x3c00280ab0866) (w 0xd612780348157 0x1ec402c83071245 0x25940e7812d048e 0xc420a0c4f70fb2)) (q (w 0x1cc41ad8353030a 0x126c27b8a33106e 0x52606784b109a6 0xbcc18385470255) (w 0xa643d880591246 0x33c1238149120e 0x20dc4b2814101a2 0x64a0a0c4f70fb2)))))) (q (q (q (q (q (w 0x157c2a0809b8136 0x5c413485530aa2 0x248c1c584f105e6 0x91c3d88059065e) (w 0x126c27b87d912ca 0x73c0a084b109a6 0xe2c17980c8829b 0xa643d880591246)) (q (w 0x3440678149120e 0x1f640a08247029a 0x200c4b2883709ee 0xf2c1bb889a80b3) (w 0x32621383d31262 0x1421980590155 0x12c401a4059801e 0x5060e787b0806b))) (q (q (w 0x33c0a483df0139 0x1f6404f814101a2 0x259441b86a909ee 0x2ac4f980771142) (w 0x3c002843300b2 0xddc4988642801f 0x1400786e310f2 0x1660db8394801f)) (q (w 0x214383854b0d7e 0x1a4429540ab801e 0x8c42b341418ad6 0x197c0ef812901d2) (w 0x1c1c05580770a4e 0x3c36c80050866 0x146c12487b08157 0x13c427482670506)))) (q (q (q (w 0x112c258871b006a 0x14219870d0156 0x28bc3ac4035801e 0x20f2055c3610eae) (w 0x1fac00f81290cb6 0xe6400a811300e6 0x73c35b84f71012 0x21dc19540158a96)) (q (w 0x1cc3f585d30cb6 0x2d220a4c4f70716 0x11c04684230bea 0x21141968099042a) (w 0x10243e285fb0496 0x2ac14b814900b2 0x10cc1b088090732 0x152c00a86c9039e))) (q (q (w 0x16435c4015810a 0x152c04280150e02 0x5c424b87e6802b 0x11e2aa8575146e) (w 0x23618c831f1329 0x3a40a085c5008e 0xd5c32f81df0252 0x5445080770a4e)) (q (w 0x3e200ac1cf0866 0xbbc24980ef12b2 0x202449187b0808f 0xbbc24981cf12ca) (w 0x1401a8015008e 0xe0450c4015801e 0x25d404b83110372 0x2afc3da8055024a))))) (q (q (q (q (w 0x34407789b9018e 0xd8436c870d019e 0x1cc20d870e806b 0x1bfc30580a30716) (w 0x34401a86bf021a 0xd8436c870d019e 0x15ea01ac707010a 0x26e42238abf054e)) (q (w 0xd8406780d101de 0x24ac14b8ae8808f 0x3b417888450786 0x3442cf81410072) (w 0x129202ac077019e 0x105204cc54d027a 0x168c0c4892b02f2 0x4ac27f8255137a))) (q (q (w 0xd3404c806306aa 0x1542aa85c502e2 0x1dc02382310c16 0x1c3406780d1006a) (w 0x1c1c04283610db2 0x1400a84330812 0x4840bf4035801e 0x21bc17b87e915f2)) (q (w 0x1b6401a82ef0962 0xd600a80d1001e 0xc3a023c069018d 0x1564c985b110b6) (w 0x2afc1cc80ed0c0d 0x152031c4f70fb2 0x128452f40698cb6 0x2d3430385b10aea)))) (q (q (q (w 0x26627b87d900ca 0x26432d89fd00d1 0xd8427b804700c6 0x9540ba82d8808f) (w 0x274034811b1532 0x1f641b080cf01a2 0x13dc03b865b013e 0x1d4c44488a880c7)) (q (w 0x196c031849b02be 0x3440238077013e 0x253c1b084f7019e 0x211401c8524808f) (w 0xfcc14b85c30c0a 0x223443f808d0716 0x344042804710f2 0x14219894f019e))) (q (q (w 0x11e0078015006a 0x27a416f818500d1 0x124c27b836110de 0xd44a7804705de) (w 0x3c00a80d1019e 0x563a389bc801f 0xf201ac00f0e21 0xa940b3814312c2)) (q (w 0x7c4ee877101ca 0x191c0a88a2d084e 0x1c1438483f101ba 0x1a94036888a808f) (w 0x52c1e98409128a 0x11a031c6bd036e 0x18c41584f7039e 0x341b640478e0a))))))) (q (q (q (q (q (q (w 0xf4c20489310fde 0x191c2138047019a 0x3c00280350e0a 0xd656280a0801b) (w 0x1ec438b82790e79 0xd402086fc808f 0x1c2436a852706ae 0x1bf2031c71100ee)) (q (w 0x222c16d82970cb2 0x3341e984090766 0x3c002800d00c6 0x6dc1ca8646801b) (w 0x1c142a580638d7a 0x5c41c1830c80d3 0x2662ac806d860a 0x142c0e282a711aa))) (q (q (w 0xf1422b80650f92 0x1ed4107809712ea 0x10cc12980ef1372 0x34438887090daa) (w 0x1c140318069019e 0x3c00686e7000a 0x1b1c2ef832880c7 0x197c223819915f2)) (q (w 0xef416f85b080d3 0x15d41cc83b9083a 0xd5c09480e90282 0x1a403b81df039e) (w 0x28636a87090e22 0x98c130819b1291 0x225420e886d039a 0x13dc06780770772)))) (q (q (q (w 0xd0c54c85dc8157 0x2740238a170652 0x33c068806900ee 0x239204ec0ab09ee) (w 0x57c1a887f911aa 0x2ac17e809d0312 0x27606780d100ee 0x1c2438884330142)) (q (w 0x3437380630daa 0x322006c00f000a 0x5c4039812901ca 0x15e432380b70ab2) (w 0x10cc12981a50aea 0x1c4440481cf0e12 0x26c2050c37b00c7 0x23d448e826105b2))) (q (q (w 0x1d6437e834308aa 0x222c16d82970eae 0x3341e984090766 0x1b5421987110142) (w 0x3c00286e70e12 0x248c39e40a1801a 0xb7c40487fb0e8a 0x73c177816113d2)) (q (w 0x1b1c288822e8157 0x10bc4d8805509e6 0x16c419080d10442 0x5844f482df0156) (w 0x1c4402ac66705de 0x1b5400284330142 0x286006800f0e12 0x1af432384270445))))) (q (q (q (q (w 0x1b9a031c46900c6 0x1c2436a80630156 0x212c14a40638e22 0x45c08c81110066) (w 0x17c1d986bd0fae 0x1c2436a83d30d52 0x18c20480cd08d2 0xcc02a86e68067)) (q (w 0x1c4438486d50866 0x14007800d0142 0xf4c514836c801b 0x14007c4270812) (w 0x3434d82970c3a 0x188c01f800d0c1a 0xeec1874033801a 0xa401184f50966))) (q (q (w 0x94c17081770002 0x1a6c140856b0e82 0x1d4c28b827480bf 0xa0402f874703aa) (w 0x94c38f869b01ba 0x16430b406389ee 0xcc042806300b3 0x188c312862902e6)) (q (w 0x3a019c00d0c56 0x34310400f852e 0x18c007888280c7 0x18a4002862b0c3a) (w 0x3e006860d001a 0x22dc01488d50419 0xa64131828108ce 0x18c441849b0f5a)))) (q (q (q (w 0xcc312817301ba 0x3c31584f70fb2 0x21402c800d0c52 0x3400786230c52) (w 0x166006862a8067 0x5cc269849b0c41 0x3431484b10c4a 0xce019805900c7)) (q (w 0x1d040e7823b0485 0x1ef2050cac50382 0x144c1d380f1157e 0x1d643b484a1030e) (w 0x41a063c4f704a6 0x31a064c17304c6 0xd8405080c90dae 0x10cc30b80a182e6))) (q (q (w 0x1401986250c52 0x16006800f0c56 0x196c04f88d51051 0x27e27b87d90186) (w 0x27c14c86d70c41 0xcc312862902e6 0x14136800f0c56 0x1602c8063001a)) (q (w 0x1cc096816d0de9 0x7c3e2803c801b 0x23ac08a81ab04fe 0x3430586e90c92) (w 0x1a6c3a083f1052e 0x134481400d84a6 0x1bd43748983102e 0xad2007c0730152)))))) (q (q (q (q (q (w 0x204009803d0856 0x23ac08a827f003a 0x3c30586e90c92 0x14383800d019a) (w 0xa3c324400d8d7e 0x3e26485210096 0x2ca006c005001a 0x93418181d9075e)) (q (w 0xc3a00ec1b705ce 0x1c1a00fc12b03da 0x1ba40068005003a 0x6dc3d4400d8e1a) (w 0xce38381f30d7e 0x1bd43248521046d 0x1438382e70066 0x245c3b9400d801a))) (q (q (w 0x12445434033823e 0x1ac443404b891a 0x3f43e780771142 0xcc564404d8312) (w 0x132435f87f700a6 0x2c840c4870d000a 0xce0068077137e 0x65c0198a090c91)) (q (w 0x3437a86ff0f9e 0x148414740338dd2 0x1ba4019864900a7 0x3bc1d14033800a) (w 0x239202cc8a104a6 0x47c00a406393ba 0x624026806301da 0x105c39a80590dfe)))) (q (q (q (w 0x5603b88a10992 0x1bd400283730c91 0xcc0068005002a 0x12fc209877a801b) (w 0x13dc34288c70e46 0x33c21d817a802b 0x1a6c3b4875701a2 0xce415825309ee)) (q (w 0x16cc43d831b0e31 0xc0678056809b 0x7ac0bb84f5009a 0x5401982990502) (w 0x20ac12980890bc2 0x2da019c4f701ba 0x1ebc2f085e301aa 0x13dc06e882b002a))) (q (q (w 0x47c0f2813a80b3 0xd4c391406b81ce 0x11416f831111f6 0x15c0a885e9024a) (w 0x1ed415381c506be 0x16403589dd0e52 0x20ac06e803300d7 0x13dc38086ed0d6e)) (q (w 0x1be401940898d5a 0x173c04086048067 0x98c4b082b504ee 0x190c45183f3081e) (w 0x1b8c446887f117a 0x374415803300d6 0xce04486ad09ee 0x230425383df03cd))))) (q (q (q (q (w 0x1ae50b86c7054e 0x15a04fc2030361 0xf7c39140578e8e 0x11641a987770642) (w 0x13d416f8311061e 0x54402687b5008a 0x15c06880cf023e 0x154c04f817100e6)) (q (w 0x15c40f585750bd2 0x94c375806b06be 0x13dc06e86ad1056 0x3426480330dde) (w 0x269c22d4033800a 0x1b1c0ad80cf008b 0x9540e787f9142e 0x13627b88c70532))) (q (q (w 0x15e14d84a90eb1 0x9fc05d80810079 0xec08a88eb0a8e 0x49c09687470bf6) (w 0x18d435a86ad04ee 0x23f4391403b8d62 0x23ac2fd406b8bc6 0x10c52a8ad104fe)) (q (w 0x2d34295812b0072 0x33406880cf00d6 0x11c10382e30076 0x13dc34288c7009a) (w 0x18d435a8057063a 0xe635884c90d5a 0x20401e810f01b5 0x17ec08a88eb04fe)))) (q (q (q (w 0x1acc31a803902da 0x132404480330d62 0x1b82019c00d000a 0xbc08940398562) (w 0x18ec126830303b2 0xe40db82e7003a 0xbe002803304da 0xbf4450803500b1)) (q (w 0x10d441f403380ee 0x223445e840f086e 0x11a019c0330dc6 0xbf40c48b210ff2) (w 0xc7435a803980ee 0x3400284c90066 0xd40384033805e 0x228401986ef0d66))) (q (q (w 0xbc006807705fa 0x225452281cc8067 0x76c363403589ee 0xbf445080470077) (w 0x1baa021c077006a 0xe626480430072 0xc74002800d04da 0xbe017803304da)) (q (w 0xce0a983710009 0x42017c02f000a 0x4629084e5078e 0x251c2ac806500d9) (w 0x14c43e48097083a 0x2afc3da8063038a 0x37437780d1019e 0x152c41580ef1372)))))))) (q (q (q (q (q (q (q (w 0xe72021c4f703e6 0x394180847f0366 0x1c5c03184af054a 0xb9c20b89ab049a) (w 0x10c35b86b30c6a 0xed400680050992 0x251a021c6ad005e 0x20ac27b81c50132)) (q (w 0x1484126877e809b 0x1943e4804d10fe 0xa944ba8097083a 0x33c55f87b500c6) (w 0x3bc4dc80dd01a2 0x10cc26484f70a96 0x20240e78046809b 0x1341b9863480b3))) (q (q (w 0x3400286ad0086 0x105c0514043805e 0xe740d7827c809b 0x13432040638566) (w 0x13612680630c7a 0x19624789ab0ddd 0x10c002804d005d 0x10e002804301c6)) (q (w 0x132403280690071 0x172404640399142 0x111c034865f15f2 0x27402c404d9142) (w 0x13403b80351142 0x2340b1873c80b3 0x13402c81e9091e 0x1dc01a80390866)))) (q (q (q (w 0x1324017800d0086 0x2dc4b5400d800a 0xbe13686ad01c2 0xc8447e82d9087d) (w 0xbc0678af90a56 0x69410188b10fa6 0x11541d0826d0d5a 0x138439f402f84a6)) (q (w 0x99c3a3885f0e96 0x1ab412980e1068a 0x20043b4403584da 0x1ca4153891b031e) (w 0xd406880cf023e 0x69422a802f0742 0x1bfc13686ad04a6 0x1afa017c6f5001a))) (q (q (w 0xbc32486e90432 0x38c35f402f8e1a 0xbc0078004806b 0xbe14c813e801f) (w 0x8ba01cc2531429 0x245427a80438752 0x27743c682e108aa 0x20ac27b895d0072)) (q (w 0x1dda026c253034a 0xc4c1bf843b014e 0x20ec09180290c9e 0x15d401c80b7009a) (w 0x25744158253034a 0x16da017c02f09ee 0x9c409380cf15f2 0x1cf459e8475086e))))) (q (q (q (q (w 0x124444688bd14ce 0x2574017831f091e 0x11ac16c402f89ee 0x29c44487770e66) (w 0xc4c17683830b5e 0x5c4014864f061e 0x156405b883b0246 0x73c2bc8575009a)) (q (w 0x25744158253034a 0x12ec1f2404d89ee 0x1b1c54682590686 0x13401c8299142e) (w 0x20ac4ae802f0dde 0xbe27b8253034a 0xdfc253802b0135 0x1c5c41088fb0eee))) (q (q (w 0x1ec429985610e7a 0x73c18e85790aea 0xd2c094402b9012 0x15e42ba8533169a) (w 0x3f413484f1064e 0xa9426d4039863a 0x12f4193873d09e2 0x93427b80390056)) (q (w 0x73c00284c9005e 0xae007800d1012 0xb5423b83270351 0x202401582d1000e) (w 0xbc18e84f7039e 0x14264800d001e 0x1c5c17981688057 0xe62bc87b10a62)))) (q (q (q (w 0xdfc34283051569 0x248c209835a809b 0x13425e873d0e66 0x114175405989ee) (w 0x1fe450b86c707ea 0x264c03d404584aa 0x26141fa835b0b62 0x33c068848700ae)) (q (w 0x11401c84f7009a 0x344243831d00b2 0xe627b804d019e 0xe435680630c6d) (w 0x3c017824d0056 0xae00284c9001a 0xbc015838d0db9 0x14007800d0992))) (q (q (w 0x24aa007c0050066 0x14c45a682f305ae 0x24aa015c5750b42 0x1684298802f85e6) (w 0xae01585788067 0x2064279820f0689 0x2ac20b875f126e 0x1bd2022c2ef0926)) (q (w 0x2ac0228035806a 0x11622582ef0926 0x281c38e84bb03f5 0x124c333841704ba) (w 0xd2026c9e905de 0x124c022804d00aa 0x6a201ac44b05de 0x11dc0e782131012)))))) (q (q (q (q (q (w 0x71c36c894f0ce2 0x124c01a800705aa 0x34002800f05de 0x68458986a8800f) (w 0x2c44c7807e801f 0x198c436826b04aa 0x11ac46c4035830e 0x99c0c181d300fe)) (q (w 0x151c12b80fd018a 0x3c18e8129006a 0xbcc03b819d1142 0x734238873c806b) (w 0x73c1ab889d0f62 0x2284007831d006a 0x11613b8077033a 0x22742788a2504cd))) (q (q (w 0x19a2026c1a3115a 0x21b2026c04d10aa 0x20a202cc183131e 0x1e2421c804d039e) (w 0x4a42938277008a 0x2284007831d00b2 0x22b2022c077033a 0x136334826709e2)) (q (w 0x11b40b880ad0399 0xf9c2d184f50ab6 0x289433187311302 0x1fc25d8255051a) (w 0x114020852703a6 0x3c18e819d009a 0x228403b812900b2 0xd43c887890672)))) (q (q (q (w 0xc5c0538888806b 0x146c2e384bb083e 0x13dc2bc87b10a3a 0x11402680350532) (w 0x3c18e819d0082 0x16403b81291142 0x1c00680050992 0x22c4558234806b)) (q (w 0x7c1c481a305ae 0x16e412a808f0a8e 0x1dc0ce87bb0056 0x2c14450800f063a) (w 0xae3fa80ae803f 0x11bc28c887b09e9 0x15fc11a81cd08e2 0x95417980d50016))) (q (q (w 0x3c18e802b09fe 0x1dc06880cf033a 0x8d40d1400b9142 0x166c2d185250b0a) (w 0x10e451286d11256 0xac12a800b0f12 0x34401c801f02da 0xc7403b819d019e)) (q (w 0xca005c8a1001e 0x22843fa85790f9e 0x7e06780d100ee 0x3c264800b0379) (w 0x1684017400b9142 0xca42ed85dd0a4a 0x2c14c86c70da2 0x344264801f04aa))))) (q (q (q (q (w 0xc7403b819d019e 0x22e2005c8a1001e 0x1644276892b08e2 0x2be406a82650b46) (w 0x194c0e588af03f2 0x78c0c1820b10da 0x228400780d10016 0x1401a8077033a)) (q (w 0xaf2005c007001a 0x105c02a86f50a42 0xce4157840f06ee 0x1e240ae88a115f6) (w 0x1c00582ef0926 0x18ac003c005001a 0x133416e818a8017 0xe2427b8a850626))) (q (q (w 0x11741ac8918801b 0x12cc29580c509ea 0x5bc1c4800d00c2 0x17a431080150e8e) (w 0xd7c2b585a90ab2 0x13dc06e82810af2 0x5cc264800b039e 0x1d0434d82530c4a)) (q (w 0x188c30e801d0c2e 0x187a007c007000a 0x1874007801f82a6 0x1d02007c005000e) (w 0x3c015c69b03fa 0x188c002801d0c2e 0x2f2007c0070c3a 0x8403080d3145a)))) (q (q (q (w 0x17a400a816f001a 0x15e41af853f0ab2 0xfdc0e1402f82e6 0x2a3446086c70532) (w 0x1324310802f054e 0x94c007862502e6 0x185c00584f701ba 0x14311861d003a)) (q (w 0x1430e801f000e 0x20ac315400f800e 0x1400e80070c2e 0x1c30e8623001e) (w 0x2fc1a8821e801f 0x74417a83ff01e6 0x1a6c02f81910aea 0x13dc06e8741039e))) (q (q (w 0x2b04014899a803b 0x27c44608ab10df6 0x37412984171356 0xedc185402f89ee) (w 0xddc22d845f0e66 0x137c2738621095e 0x1d5c3b487590932 0x18ac002862305ce)) (q (w 0xce129800f000e 0x4434b8095002d 0xcc14b82c70542 0x334017861f0a42) (w 0x5cc264860d003a 0x18ac31182e70c4a 0x1c0078005049a 0x20ac0038623007e))))))) (q (q (q (q (q (q (w 0x1c3158623007e 0x11c41bf804e801f 0x3dc18783130f6a 0x401480230023) (w 0x14c200bc1730006 0xe8448a84f50086 0x150c00b82e108aa 0x1d040e785710af2)) (q (w 0x13dc4cf825302e6 0xa40108010802f 0x1cca001c1730006 0x13d4236846f02d2) (w 0x94c27b80bd0182 0x34c00080028023 0x7ac2bc853d0022 0x9d2000c99f02e6))) (q (q (w 0x94c15387f9053a 0x15c42a180008007 0x1894008c0170006 0x5e0078007133e) (w 0x5c30f81530009 0x5e00580070c3a 0x1412680eb0c19 0x187400b80070c2e)) (q (w 0x44449a4017800e 0x8e22a823e8043 0x1c007800b0c42 0x14ec3bd4017802e) (w 0x27a417782df02c2 0x24e4024861e805f 0x1401786170a6e 0x5c315862502e6)))) (q (q (q (w 0x1882007c007001e 0x1c315800f00ae 0x3c40c68ac0801f 0xa6c0f8802b0ed2) (w 0x13dc239875e802f 0x5c22b850a8057 0x3200bc2ef04a6 0x178400a816f00ea)) (q (w 0x2b142b885790aa6 0x360c487f902e6 0x13dc44a8a450ee9 0x1fe40068047002b) (w 0x1426486210312 0x1c005800f0c4a 0x1411e860c8067 0x187c0028521000e))) (q (q (w 0x1522019c0070066 0xb0c11582510c32 0x14cc000869b052e 0x274c15282a7038a) (w 0x2c0198625000a 0x1c5a000c007001e 0x14420787330726 0x14dc23486250c1a)) (q (w 0x1324000803b0c2e 0xcc0078173000a 0x7c003861d0016 0x6003861d000a) (w 0x65c29b88e10c19 0x2c0e081c90c2e 0x3c003861d0002 0xa4c2a9805a8003))))) (q (q (q (q (w 0xec24186fb0ae2 0x5cc4dd84171356 0x19c03789f68017 0xbf40e081c904ae) (w 0x13dc019850b03c2 0x1c007862b02e6 0x26ec01d8578803f 0x1d40ce87448067)) (q (w 0xd616f814f05d6 0xd40c487f9045d 0x58416f85af0066 0x53a019c2ef13d2) (w 0x8c17e802b00ea 0x27a40b082df0066 0x18ac00f802385de 0x5cc312800f0002))) (q (q (w 0x600284c9000e 0x51a002c3f715bd 0x13dc3ec86d701ea 0x22bc3a58390800f) (w 0x11c3d884870b9a 0x62400a80570ff2 0x13b43ec400f89ee 0x238c3ff401593b2)) (q (w 0xf200fc6f10cae 0x3fc084807d0eb6 0x65415d4033843a 0x93429082270596) (w 0xb3437086e7006b 0x85c00040398002 0xfe01c800110ce 0x41ea80d70001)))) (q (q (q (w 0x4ba01cc039007e 0x220c1f9829707b2 0x1ba400084f70f56 0xe436f8001059a) (w 0x41eb8032807f 0x80431e4041807e 0x232400040438002 0x10402186ec808b)) (q (w 0x201cc039007e 0xd404940338066 0x2e435e40358002 0xe40008093006a) (w 0x23fc160801a807f 0xd401c401b8a42 0x1d9407d8132806b 0x191c415801d019a))) (q (q (w 0xf6401a87090e22 0xe4049811d02e6 0x200ec03f0002 0x29c408140358172) (w 0xf6401a8635044e 0xf6409c403f8002 0x21400080390126 0x200ec01d0072)) (q (w 0x4043204041843a 0x741ec82270082 0x7600080390126 0xe635880d90c75) (w 0xca021c3d50799 0x474319403387aa 0x99c13280270002 0x934291402784a6)))))) (q (q (q (q (q (w 0xa9414b82c3058a 0x105c2198717004e 0x9343e08272808f 0x8dc14b852305ce) (w 0x192420b8433004e 0x9e234801d008e 0x934234876f0039 0x8a415f84e48093)) (q (w 0x11fc4e7836f06c6 0xb8c11c84c30366 0x93417383b50092 0x1af411b80848093) (w 0x10cc02485230146 0x9c234801d082e 0x12405186be8093 0x11a400e8417004e))) (q (q (w 0x122c065863a804f 0x9c041807d0e56 0xb2024c00101be 0xb9c000804905fe) (w 0xcc31d402d849a 0xb42918001046e 0x9c234801d0866 0x6dc570863a805b)) (q (w 0x4013802d0d62 0x1902013c0010066 0x9c00086b701b2 0x406c8648805b) (w 0x5e00b802e8093 0xd1c2b489e90aed 0x1ccc17784bb05be 0x105c02386b70d72)))) (q (q (q (w 0x9c000811d02e6 0x5cc3218016808f 0x40401f8001023a 0xb341ec82270082) (w 0x5e0008047003a 0x10200ec41715b1 0xb341ec82271482 0x1c1c35f8649003a)) (q (w 0x5e0138001002e 0x7600b826d0059 0x7449d80350599 0x5c0248001002e) (w 0x408e8010802f 0x1b84415899f0dc6 0x102008c027002e 0x1b741ec82270e56))) (q (q (w 0xe400080170022 0x5c37480170002 0x18fa008c0010066 0x4200bc0110c5a) (w 0x1bfa00ec4b1003e 0x7e00887070c5a 0x29a00bc0170c81 0x141028777066e)) (q (w 0x5541af842d0856 0x121c58982a5054e 0x5cc0d089d30c5a 0x4456281c1023a) (w 0x9e000810509ee 0x47401382b70e75 0x1baa013c001020a 0x18b41528155084e))))) (q (q (q (q (w 0x4082801113a6 0x14c376402d804e 0xf542648027005a 0x5e00f8001002e) (w 0x1bf200fc01d0c8d 0x1c1c008862d003a 0x7c3204027802e 0x74016401f802e)) (q (w 0x4443a86f6803b 0x9c00f801d0e0a 0x18d400083d5002e 0x5c0828164802f) (w 0x5e00083d50002 0x1bfc5648773137d 0x103c02e88bd1182 0x192408280430262))) (q (q (w 0x1a8c01b8011158a 0x7600083d5002e 0x190c31f88750019 0xf542348011023a) (w 0x740e080170002 0x36c043401d8022 0x4c4052827f007a 0x4143b3836b003f)) (q (w 0xdc008801d004f 0x41ea80170d46 0x23fc43a8646803b 0x18f44c682050c7e) (w 0x41ea801106d6 0x191a016c649003a 0x4c43a86150a42 0xf43f781570c7e)))) (q (q (q (w 0x4401680ff008a 0x41ea80170d46 0xdc0138649003a 0x4400083d50d46) (w 0xbec4484013802e 0x4e0098634803b 0x7435180df003d 0x5c00883d50ece)) (q (w 0x4e0008013020a 0xdc1cf86270269 0x7bc1b5843112de 0x10cc08583d50436) (w 0x5e31e80130002 0x1f9410280910169 0x843a882fb048a 0xf41a787f3037e))) (q (q (w 0x207c09b86a7010e 0x4400b83d7131a 0x19e400080130216 0x2b6c3a040138026) (w 0x23044f880090ed2 0x408e8737082e 0x4456282530e1a 0x2635f80130dd2)) (q (w 0x1bfa00bc3d90035 0x1e442282971592 0x102416d88250c16 0x41ec80df0662) (w 0x192400b87110022 0x240098001059a 0x82400040098d7e 0xcf4189401b8022))))))))) (q (q (q (q (q (w 0x143bb84ab14ca 0x408e81730612 0x5bc342879c800b 0x15642ed800500ea) (w 0xec2bc852f06be 0x44000811d02e6 0x47400181ce800b 0x18b400640038002)) (q (w 0x704000811d000a 0x1b7a002c011158a 0x4740b98005000e 0x4c37180110002) (w 0xf1426686aa800b 0x14ac4698271114e 0xc4f8857502b2 0x2b144e2841700ca))) (q (q (w 0x704000811d02e6 0x4412987370866 0x5c31d4005800a 0x1b7a003c0130002) (w 0xf6400386e710ea 0x40088005059a 0x1ee444e40078026 0x1bc4a183090626)) (q (w 0x56419283a50052 0xd7c0bb87a109ea 0x2b1412980030aea 0x440e0802f09ee) (w 0xe000811d02e6 0x74425388930031 0x62456482e50ff2 0x4740b9802f0006)))) (q (q (q (w 0xb341ec81c104a6 0x2b140008013000a 0x1c22001c0070022 0xb340018643002e) (w 0xe0008013000a 0x4740b9802f0141 0x3600080110382 0x21e41f9840f12a9)) (q (w 0xc006888d117a 0x4c00282cd07b2 0xe00480070002 0x7244c283f50add) (w 0x5cc011800b0056 0x13dc0088001023a 0x1620b81ad1376 0x1ac435c8001059a))) (q (q (w 0x2427b80130006 0x1c00b8634800f 0x1e00186bd0002 0x1d12005c0030d69) (w 0x141418a84ef0e2a 0x1fe4484846305ba 0x126c07a881d132e 0xb3400581890dae)) (q (w 0x1ae4000811d02e6 0x1c00a80030d62 0x2e00880130012 0x2c1ec88750d69) (w 0x40048003000e 0x4c37440038022 0x5cc00786de800f 0x1c371826d023a))))) (q (q (q (w 0x4400980010006 0x1e0008013059a 0x18ea004c52306d1 0x1c2648523075a) (w 0x1e00980030002 0x400384330929 0x12003c0130006 0x1c001826d09ee)) (q (w 0x260048002800b 0x6c14b81450c91 0x400387110dfe 0x4c16680050006) (w 0x16008804b0002 0x213430584dd0dfd 0xc8c0e6400b8022 0x24b43cb80750942))) (q (q (w 0xc1368601109e 0x4400384c90096 0x240414b8880800f 0x4400580070dae) (w 0x4c16683870992 0x1426480090002 0x140188002800b 0x250002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R u106 Z2356 106),(R Z3910 u114 114)⟩,⟨Z179,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z4018⟩,⟨Z543,(R Z1813 u100 100),Z3166,Z4148⟩,⟨Z883,(R u36 Z2023 36),Z3547,Z883⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2409,(R Z3932 u114 114)⟩,⟨Z343,(R u96 (R u78 Z1529 78) 96),Z2767,(R (R Z4042 u90 90) u114 114)⟩,⟨Z567,(R u37 (R Z1888 u5 5) 37),(R u96 Z3310 96),Z567⟩,⟨Z945,(R Z2059 u100 100),Z3639,Z945⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1219 96),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3974 u15 15)⟩,⟨(R u1 Z415 1),(R u96 Z1641 96),Z2838,Z4083⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1911 37),Z3422,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z985,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3706,Z985⟩⟩,⟨⟨(R u36 Z148 36),Z1296,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3998⟩,⟨(R u106 Z500 106),(R u36 Z1728 36),Z2908,Z4126⟩,⟨Z766,(R Z1983 u167 167),Z3491,Z766⟩,⟨(R u21 Z1044 21),(R u37 Z2281 37),Z3820,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1130 21),(R u106 (R u78 Z2368 78) 106),Z3914⟩,⟨(R Z191 u100 100),(R u21 Z1452 21),(R (R (R Z2699 u100 100) u114 114) u124 124),Z4025⟩,⟨Z547,(R u36 Z1831 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4154⟩,⟨Z898,(R u36 Z2029 36),Z3602,Z898⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2417,Z3936⟩,⟨Z353,(R u63 Z1571 63),Z2771,(R Z4046 u90 90)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1892 101),Z3319,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z957,(R u57 Z2083 57),Z3645,Z957⟩⟩,⟨⟨(R u65 Z116 65),Z1224,Z2482,(R (R Z3979 u15 15) u126 126)⟩,⟨(R u65 Z434 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2859,(R Z4087 u114 114)⟩,⟨(R Z670 u69 69),(R u101 Z1936 101),Z3428,(R Z670 u69 69)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2217 u105 105) u123 123),Z3749,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2594,(R Z4002 u114 114)⟩,⟨Z516,Z1765,(R u57 Z2923 57),(R Z4131 u126 126)⟩,⟨(R Z774 u80 80),(R u101 Z1988 101),Z3500,(R Z774 u80 80)⟩,⟨(R u21 Z1057 21),(R u37 Z2291 37),Z3825,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),Z2383,Z3921⟩,⟨Z289,(R Z1470 u157 157),(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨Z554,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4163 u126 126)⟩,⟨Z903,Z2045,Z3608,Z903⟩⟩,⟨⟨(R u65 Z65 65),Z1201,(R Z2432 u127 127),(R Z3963 u15 15)⟩,⟨(R Z400 u80 80),(R u96 Z1584 96),(R u63 Z2811 63),Z4055⟩,⟨(R Z613 u80 80),(R u101 Z1898 101),Z3325,(R Z613 u80 80)⟩,⟨Z968,(R u106 Z2158 106),Z3665,Z968⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1228 96),(R Z2486 u80 80),(R Z3984 u90 90)⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4093⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1959 37),Z3469,(R (R u78 Z718 78) u80 80)⟩,⟨Z1021,(R (R Z2222 u105 105) u123 123),Z3757,Z1021⟩⟩,⟨⟨Z158,Z1358,Z2613,Z4006⟩,⟨Z528,(R u36 Z1774 36),(R u57 Z2927 57),Z4136⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1998 101),Z3517,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1064 85),(R (R Z2325 u105 105) u125 125),Z3895,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u151 151),(R u63 Z2390 63),Z3926⟩,⟨Z331,Z1507,Z2753,(R Z4036 u90 90)⟩,⟨Z558,(R u37 Z1876 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z558⟩,⟨Z941,Z2052,Z3613,Z941⟩⟩,⟨⟨Z88,Z1215,Z2444,(R Z3968 u15 15)⟩,⟨(R Z405 u80 80),Z1596,(R u63 Z2815 63),Z4059⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1906 37),Z3412,(R (R Z617 u80 80) u92 92)⟩,⟨Z972,Z2183,Z3689,Z972⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2547,Z3990⟩,⟨(R u106 Z489 106),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4099 u126 126)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1970 37),Z3473,(R (R u78 Z723 78) u80 80)⟩,⟨(R Z1037 u92 92),(R u106 Z2262 106),Z3774,(R Z1037 u92 92)⟩⟩,⟨⟨Z172,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4010⟩,⟨(R Z538 u15 15),Z1791,(R u57 Z3111 57),(R Z4142 u114 114)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2016 36),Z3524,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1078 21),(R (R Z2351 u14 14) u42 42),(R Z3901 u90 90),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1104 85),(R u78 Z2359 78),Z3911⟩,⟨Z181,(R (R Z1393 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z4020⟩,⟨Z544,(R Z1814 u100 100),Z3167,Z4149⟩,⟨Z894,(R u36 Z2024 36),Z3550,Z894⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2412,Z3933⟩,⟨(R Z348 u69 69),(R u96 (R u78 Z1540 78) 96),Z2768,(R Z4043 u90 90)⟩,⟨Z570,(R u101 Z1889 101),(R (R (R Z3311 u124 124) u126 126) u127 127),Z570⟩,⟨Z946,(R Z2060 u100 100),Z3641,Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1220,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3975 u15 15)⟩,⟨(R u1 Z420 1),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2839,Z4084⟩,⟨(R u78 Z645 78),(R u37 Z1913 37),Z3424,(R u78 Z645 78)⟩,⟨Z989,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3742,Z989⟩⟩,⟨⟨Z149,Z1305,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3999⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1737 u42 42),Z2909,Z4127⟩,⟨(R Z771 u80 80),(R u101 Z1985 101),Z3495,(R Z771 u80 80)⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3821,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1131 21),(R u78 Z2370 78),(R Z3916 u126 126)⟩,⟨(R u78 Z284 78),(R u21 Z1455 21),Z2700,(R Z4026 u114 114)⟩,⟨Z548,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4155⟩,⟨Z899,(R u36 Z2030 36),Z3603,Z899⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2421,(R Z3938 u126 126)⟩,⟨Z370,(R (R Z1574 u15 15) u32 32),Z2776,(R (R Z4048 u90 90) u126 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1894 101),Z3321,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z959,(R Z2086 u42 42),Z3651,Z959⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1225 96),(R Z2483 u80 80),Z3981⟩,⟨(R (R Z455 u89 89) u105 105),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2862,(R Z4088 u114 114)⟩,⟨(R u78 Z705 78),(R u101 Z1938 101),Z3443,(R u78 Z705 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2218 u105 105),Z3752,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2606,Z4003⟩,⟨Z520,(R u36 Z1770 36),(R u57 Z2924 57),(R Z4133 u114 114)⟩,⟨(R Z775 u80 80),(R u101 Z1995 101),Z3501,(R Z775 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2299 u173 173),Z3854,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R u63 Z2385 63),Z3922⟩,⟨(R u78 Z290 78),(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z4030⟩,⟨Z555,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z3225 63),Z555⟩,⟨Z906,Z2046,Z3610,Z906⟩⟩,⟨⟨(R u65 Z68 65),(R Z1203 u32 32),Z2435,(R (R Z3964 u15 15) u90 90)⟩,⟨(R Z401 u80 80),(R u96 Z1585 96),Z2812,Z4056⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1901 101),Z3326,(R (R Z614 u80 80) u92 92)⟩,⟨Z969,(R u106 (R Z2165 u105 105) 106),Z3666,Z969⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),(R Z2487 u80 80),Z3985⟩,⟨(R (R Z481 u14 14) u42 42),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1960 37),Z3470,(R (R u78 Z719 78) u80 80)⟩,⟨Z1022,(R u106 Z2250 106),Z3765,Z1022⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4007⟩,⟨Z532,(R u36 Z1775 36),(R u57 Z2928 57),Z4137⟩,⟨Z830,(R u101 Z1999 101),Z3519,Z830⟩,⟨(R u85 Z1065 85),Z2329,(R Z3897 u15 15),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u63 Z2394 63),Z3927⟩,⟨Z333,Z1518,Z2764,(R Z4037 u90 90)⟩,⟨Z562,(R u37 Z1879 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z562⟩,⟨Z942,Z2053,Z3632,Z942⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1216 96),Z2450,(R Z3971 u15 15)⟩,⟨Z406,(R Z1605 u127 127),(R u63 Z2823 63),Z4060⟩,⟨Z618,(R u37 Z1907 37),Z3415,Z618⟩,⟨Z980,Z2185,Z3697,Z980⟩⟩,⟨⟨Z139,(R u57 Z1251 57),Z2548,Z3991⟩,⟨(R u106 (R u78 Z492 78) 106),Z1712,Z2903,(R Z4100 u126 126)⟩,⟨Z761,(R u37 Z1971 37),Z3475,Z761⟩,⟨Z1038,(R (R Z2274 u100 100) u124 124),Z3810,Z1038⟩⟩,⟨⟨Z173,(R (R Z1388 u89 89) u92 92),(R (R Z2641 u113 113) u123 123),(R Z4013 u126 126)⟩,⟨Z539,Z1808,(R u57 Z3112 57),(R Z4143 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2017 36),Z3525,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1080 21),(R (R Z2352 u14 14) u42 42),Z3902,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),(R u106 (R u78 Z2362 78) 106),Z3912⟩,⟨Z184,Z1447,Z2680,Z4021⟩,⟨Z545,(R u36 Z1819 36),Z3168,Z4150⟩,⟨Z895,Z2025,Z3551,Z895⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2413,Z3934⟩,⟨(R Z349 u69 69),Z1553,Z2769,(R Z4044 u90 90)⟩,⟨Z576,(R u101 Z1890 101),Z3317,Z576⟩,⟨Z954,(R u57 Z2076 57),Z3642,Z954⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1222 96),Z2472,(R Z3976 u15 15)⟩,⟨(R u1 Z421 1),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2854 u127 127),Z4085⟩,⟨(R u78 Z647 78),(R u101 Z1932 101),Z3425,(R u78 Z647 78)⟩,⟨Z1001,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3745,Z1001⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4000⟩,⟨Z512,(R u106 Z1756 106),Z2910,Z4128⟩,⟨(R Z772 u80 80),(R u101 Z1986 101),Z3496,(R Z772 u80 80)⟩,⟨(R u21 Z1050 21),(R u37 Z2285 37),Z3823,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R u106 (R u78 Z2373 78) 106),(R Z3919 u15 15)⟩,⟨(R u78 Z287 78),(R u21 Z1456 21),(R u37 (R u21 Z2710 21) 37),Z4027⟩,⟨Z550,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4158 u126 126)⟩,⟨Z900,Z2031,Z3604,Z900⟩⟩,⟨⟨(R u65 Z63 65),Z1189,Z2426,(R Z3961 u15 15)⟩,⟨Z373,(R u96 Z1580 96),Z2778,Z4051⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3322,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z962,(R u122 (R u106 Z2155 106) 122),Z3661,Z962⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1226 96),(R Z2484 u80 80),Z3982⟩,⟨Z459,Z1659,Z2863,Z4090⟩,⟨(R u78 Z706 78),Z1957,Z3445,(R u78 Z706 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2219 u105 105) u123 123),Z3755,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),Z1341,Z2607,Z4004⟩,⟨Z521,(R u36 Z1771 36),(R u57 Z2925 57),Z4134⟩,⟨Z795,(R u101 Z1996 101),Z3505,Z795⟩,⟨(R u85 Z1061 85),(R u101 Z2304 101),Z3866,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),Z2387,(R Z3923 u90 90)⟩,⟨(R u78 Z293 78),(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),(R Z4032 u126 126)⟩,⟨Z556,(R u37 Z1873 37),(R u63 Z3227 63),Z556⟩,⟨(R (R Z934 u90 90) u114 114),Z2047,Z3611,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u32 32),Z2437,(R Z3965 u15 15)⟩,⟨(R Z403 u80 80),(R u96 Z1587 96),Z2813,(R Z4057 u114 114)⟩,⟨(R Z615 u92 92),(R u101 (R Z1904 u69 69) 101),Z3327,(R Z615 u92 92)⟩,⟨Z970,Z2170,Z3668,Z970⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),(R u57 Z2490 57),Z3986⟩,⟨(R (R Z484 u14 14) u42 42),(R u37 (R u1 Z1678 1) 37),(R (R Z2882 u52 52) u184 184),Z4095⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1961 37),Z3471,(R (R u78 Z720 78) u80 80)⟩,⟨Z1034,(R u106 Z2253 106),Z3769,Z1034⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4008⟩,⟨(R Z533 u15 15),Z1782,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4139 u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2332,Z3899,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R u63 Z2399 63),Z3930⟩,⟨Z334,(R (R Z1521 u14 14) u32 32),Z2765,(R Z4040 u90 90)⟩,⟨Z565,(R u37 Z1880 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z565⟩,⟨Z943,Z2057,Z3633,Z943⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1217 96),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3972 u15 15)⟩,⟨(R u1 Z408 1),(R u96 Z1634 96),(R u63 Z2824 63),Z4061⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1908 37),Z3417,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z982,Z2188,Z3701,Z982⟩⟩,⟨⟨Z141,Z1293,Z2551,Z3992⟩,⟨(R u78 Z496 78),(R u36 Z1724 36),Z2906,Z4124⟩,⟨Z764,(R u37 Z1972 37),Z3488,Z764⟩,⟨(R Z1040 u92 92),Z2276,Z3816,(R Z1040 u92 92)⟩⟩,⟨⟨Z175,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2642 u113 113) u123 123),(R Z4014 u126 126)⟩,⟨Z541,Z1809,(R u63 (R u57 Z3117 57) 63),(R Z4144 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2019,Z3545,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1081 21),(R (R Z2354 u14 14) u42 42),Z3905,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1129,(R u106 Z2366 106),Z3913⟩,⟨(R Z190 u100 100),(R u21 Z1449 21),(R (R (R Z2697 u100 100) u114 114) u124 124),Z4024⟩,⟨Z546,(R u36 Z1825 36),Z3178,(R Z4152 u126 126)⟩,⟨Z897,(R u36 Z2028 36),Z3598,Z897⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2415,Z3935⟩,⟨(R Z352 u69 69),(R u63 Z1566 63),Z2770,(R Z4045 u90 90)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1891 101),Z3318,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z956,(R u57 Z2080 57),Z3644,Z956⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1223 96),Z2475,(R Z3977 u15 15)⟩,⟨(R Z429 u137 137),(R u96 (R Z1656 u80 80) 96),(R Z2856 u127 127),Z4086⟩,⟨(R u78 Z648 78),(R u101 Z1933 101),Z3427,(R u78 Z648 78)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2205,Z3747,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4001 u114 114)⟩,⟨Z515,(R (R Z1761 u100 100) u114 114),Z2911,Z4129⟩,⟨(R Z773 u80 80),(R u101 Z1987 101),Z3498,(R Z773 u80 80)⟩,⟨(R u21 Z1052 21),(R u37 Z2287 37),Z3824,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z2382,Z3920⟩,⟨(R u78 Z288 78),(R u21 Z1458 21),(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨Z551,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z3182 u64 64) u190 190),(R Z4159 u126 126)⟩,⟨Z901,Z2035,Z3606,Z901⟩⟩,⟨⟨(R u65 Z64 65),Z1195,(R Z2429 u127 127),(R Z3962 u15 15)⟩,⟨Z382,(R u96 Z1582 96),Z2806,Z4052⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1896 101),Z3323,(R (R Z612 u80 80) u92 92)⟩,⟨Z967,(R u106 Z2156 106),Z3663,Z967⟩⟩,⟨⟨(R u65 Z125 65),Z1227,(R Z2485 u80 80),(R Z3983 u90 90)⟩,⟨Z462,(R u37 (R u1 Z1666 1) 37),Z2875,Z4092⟩,⟨(R u78 Z715 78),Z1958,Z3447,(R u78 Z715 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2220 u105 105) u123 123),Z3756,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),Z1353,Z2610,Z4005⟩,⟨Z522,(R u36 Z1773 36),(R u57 Z2926 57),Z4135⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1997 101),Z3506,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1062 85),(R u101 Z2317 101),Z3868,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u63 Z2388 63),Z3924⟩,⟨(R Z296 u69 69),Z1500,(R u101 (R u85 Z2742 85) 101),(R Z4034 u90 90)⟩,⟨Z557,(R u37 Z1875 37),(R u63 Z3231 63),Z557⟩,⟨Z936,Z2051,Z3612,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1213 96),Z2439,(R Z3967 u15 15)⟩,⟨(R Z404 u80 80),Z1591,(R u63 Z2814 63),Z4058⟩,⟨(R (R Z616 u80 80) u92 92),Z1905,Z3328,(R (R Z616 u80 80) u92 92)⟩,⟨Z971,Z2181,Z3670,Z971⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2511,Z3989⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1969 37),Z3472,(R (R u78 Z721 78) u80 80)⟩,⟨(R Z1036 u92 92),Z2256,Z3773,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4009⟩,⟨(R Z534 u15 15),Z1785,(R u63 (R u57 Z3106 57) 63),(R Z4141 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3522,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1077 21),Z2343,Z3900,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R Z2404 u15 15),Z3931⟩,⟨Z335,(R (R Z1524 u14 14) u32 32),Z2766,(R Z4041 u90 90)⟩,⟨Z566,(R u37 Z1885 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z566⟩,⟨Z944,(R Z2058 u100 100),Z3635,Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1218,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3973 u15 15) u114 114)⟩,⟨(R u1 Z414 1),(R u96 Z1636 96),Z2829,(R Z4063 u126 126)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1910 37),Z3418,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z983,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3703,Z983⟩⟩,⟨⟨Z146,Z1294,Z2560,Z3997⟩,⟨(R u106 (R u78 Z498 78) 106),(R u36 Z1725 36),Z2907,(R Z4125 u114 114)⟩,⟨Z765,(R u37 Z1974 37),Z3489,Z765⟩,⟨(R Z1041 u92 92),(R u37 Z2278 37),Z3817,(R Z1041 u92 92)⟩⟩,⟨⟨Z178,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2643 u113 113),(R Z4017 u90 90)⟩,⟨Z542,Z1811,(R u63 (R u57 Z3118 57) 63),(R (R Z4146 u114 114) u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2022 36),Z3546,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1083 21),(R (R Z2355 u14 14) u42 42),Z3908,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
