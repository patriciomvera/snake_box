import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2675448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772336214) (lf 57349) (lf 57349)) (lf 15100813469) (lf 1794255) (lf 3326211)) (node (lf 756683911430455428) (lf 1532077) (lf 1540282755446358086) (lf 3490121)) (node (lf 47830433718291) (lf 12282388627) (lf 193520556818464) (lf 3441023)) (node (lf 120407060603027) (lf 4228243487) (lf 15906676909) (lf 12214255651))) (node (node (lf 1409359877) (lf 55528894308389) (lf 14832738445) (lf 3375385)) (node (lf 87420906365063) (lf 15906218149) (lf 136904298930329) (lf 3490135)) (node (lf 100615582834835) (lf 1098981675319459988) (lf 15504023779) (lf 9664552976)) (node (lf 8117414157133615890572) (lf 17248526497) (lf 17248919729) (lf 16644333688))) (node (node (lf 13221798021) (lf 1368103) (lf 8781650092566125265038) (lf 3227943)) (node (lf 1812111379) (lf 16040452263) (lf 123709890863261) (lf 3359079)) (node (lf 7896026202252887867526) (lf 4094124083) (lf 7449927751) (lf 15771828248)) (node (lf 8191075032088930599054) (lf 1613893) (lf 1728691) (lf 123157382692916))) (node (node (lf 1122313) (lf 127005338427527) (lf 712787) (lf 3359031)) (node (lf 3556974613) (lf 11879686313) (lf 6376054815) (lf 3408249)) (node (lf 119307280490633) (lf 4094074909) (lf 8120999977) (lf 10940039198)) (node (lf 10625756950164884652048) (lf 963883583311200390) (lf 25502253116) (lf 14362894422)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033262176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 1679437) (lf 3514795)) (node (lf 86321394720901) (lf 1925307) (lf 122610110882003) (lf 3260747)) (node (lf 30238247673863) (lf 33538661834773) (lf 123710025179345) (lf 85771570872336)) (node (lf 981886983952621714) (lf 12819292335) (lf 7449927759) (lf 14362001443))) (node (node (lf 4630618117) (lf 99517413531813) (lf 7449747535) (lf 3522841)) (node (lf 927837190414786694) (lf 8707709976289488437388) (lf 136354476007576) (lf 3244383)) (node (lf 118208171548823) (lf 1396149973036711958) (lf 7315693637) (lf 10200834072)) (node (lf 34636831121431) (lf 1153025970829394080) (lf 1153052362329948336) (lf 13087604776))) (node (node (lf 4764917767) (lf 56627600613383) (lf 5436448785) (lf 3457321)) (node (lf 14161207443) (lf 8781505959783715618958) (lf 1826911) (lf 3211631)) (node (lf 18143619768341) (lf 12685107355) (lf 130857387704518) (lf 10940022812)) (node (lf 8191210140077751713934) (lf 6778626117) (lf 16443547829) (lf 15772057652))) (node (node (lf 22541666230281) (lf 8486322024707295297670) (lf 5839151123) (lf 3506487)) (node (lf 83417800140907063963435012) (lf 1450153) (lf 123710025195679) (lf 3539321)) (node (lf 972865490711134356) (lf 12685107357) (lf 893035) (lf 10603749406)) (node (lf 123705863954589) (lf 663623) (lf 210014103650366) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 15301697636) (lf 1597573) (lf 1597573)) (lf 811043) (lf 7315496973) (lf 3244301)) (node (lf 112711552868493) (lf 7315234853) (lf 999917878962176198) (lf 3391829)) (node (lf 47832446984211) (lf 11363464594523139899412) (lf 123709622460577) (lf 92368640737296)) (node (lf 33537319477269) (lf 105015642808479) (lf 16040911023) (lf 15301640227))) (node (node (lf 9463472261) (lf 125906229469349) (lf 14027448519) (lf 3522845)) (node (lf 82209907429036952849072136) (lf 7449468967) (lf 1558297154224275482) (lf 3440993)) (node (lf 100615985488019) (lf 105015642841255) (lf 1099008066820260036) (lf 100065759117336)) (node (lf 52228882915351) (lf 565315) (lf 679987) (lf 126455112319016))) (node (node (lf 11208302727) (lf 88859811084653856798556166) (lf 123709085573265) (lf 3309867)) (node (lf 29138736029715) (lf 11879702697) (lf 6510338135) (lf 3342703)) (node (lf 1261021641035644936) (lf 12550824091) (lf 1071983720075411622) (lf 117658213859356)) (node (lf 53328528793629) (lf 125357547602052) (lf 140754200461528) (lf 117659958689846))) (node (node (lf 84122371432583) (lf 792726454291169416) (lf 22817685572) (lf 3277117)) (node (lf 86321931657349) (lf 3691421747) (lf 122610245099679) (lf 3391869)) (node (lf 1269787) (lf 12684992669) (lf 1958123) (lf 125354929586206)) (node (lf 10805829777) (lf 745549) (lf 2105569) (lf 1597547)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 14832738501) (lf 3227925)) (node (lf 918828892453707908) (lf 12685025453) (lf 999917328870719638) (lf 3539285)) (node (lf 47832446984199) (lf 1098981675319574692) (lf 9445746397715736690848) (lf 117657408552976)) (node (lf 10478020867438799912972) (lf 12819243169) (lf 17248936145) (lf 1925155))) (node (node (lf 11074117765) (lf 125906229436549) (lf 16040714439) (lf 3195173)) (node (lf 7674638256168252850316) (lf 11879702695) (lf 14967070931) (lf 3228003)) (node (lf 118208171532423) (lf 104465886920854) (lf 9003074083391570215076) (lf 123155503644696)) (node (lf 122606218076303) (lf 1614019) (lf 2007251) (lf 100067638165556))) (node (node (lf 13355835527) (lf 100616656707719) (lf 14027432081) (lf 3391797)) (node (lf 29139004497941) (lf 1450159) (lf 6376087639) (lf 3506547)) (node (lf 88520954929289) (lf 33539064504349) (lf 991335) (lf 10469859356)) (node (lf 18143888220177) (lf 5839052807) (lf 138004414546106) (lf 12214689846))) (node (node (lf 92918464454789) (lf 96768365985928) (lf 22817570836) (lf 3326271)) (node (lf 810733704834072708) (lf 12282405043) (lf 1843297) (lf 3539325)) (node (lf 87421711769747) (lf 4228341815) (lf 7315693645) (lf 11274616867)) (node (lf 10805813401) (lf 1679555) (lf 3227907) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 136353804124246) (lf 155653) (lf 155653)) (lf 10805780625) (lf 1925327) (lf 3350935)) (node (lf 756688309476966532) (lf 1532079) (lf 1540282755446358038) (lf 3162443)) (node (lf 17044108140551) (lf 12550824083) (lf 1585320401457250336) (lf 3506559)) (node (lf 120409073885339) (lf 11732412989545260630046) (lf 15906480301) (lf 12215148598))) (node (node (lf 2483101701) (lf 55528894341157) (lf 1695823) (lf 3408153)) (node (lf 96217938927759) (lf 12684992653) (lf 136354476007638) (lf 3539287)) (node (lf 118207768879251) (lf 1499191) (lf 1876069) (lf 136349106503696)) (node (lf 1302559) (lf 104466222547104) (lf 140753462198480) (lf 98967321215016))) (node (node (lf 1105927) (lf 30239724216359) (lf 1712209) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 12819226767) (lf 123160135155916) (lf 3178861)) (node (lf 7896026205551489900678) (lf 4228341787) (lf 61029808136231) (lf 136349643374616)) (node (lf 8191210140627843104918) (lf 630853) (lf 1126034062429536434) (lf 125356405981236))) (node (node (lf 1677795335) (lf 127005875298439) (lf 745555) (lf 3408183)) (node (lf 1946329093) (lf 11879686289) (lf 6375989279) (lf 3424633)) (node (lf 119307817394313) (lf 4094009373) (lf 827433) (lf 92369580261406)) (node (lf 88521357631641) (lf 1035941177349128326) (lf 25636487262) (lf 15033172035)))) (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 303139) (lf 5436448837) (lf 3547567)) (node (lf 95117487743109) (lf 1053944579064430754) (lf 119311441748119) (lf 3293515)) (node (lf 47830433718279) (lf 1387141674136125476) (lf 123709890961617) (lf 86871082516496)) (node (lf 1286173) (lf 12819292319) (lf 7449927727) (lf 14362632278))) (node (node (lf 2483200005) (lf 95119098552453) (lf 6375989319) (lf 3195163)) (node (lf 927837191354310790) (lf 1433647) (lf 1794139) (lf 3318163)) (node (lf 100615582834823) (lf 1396146124410372118) (lf 6778560549) (lf 10939990040)) (node (lf 52229017165847) (lf 140750240481440) (lf 140753461969072) (lf 117659019165736))) (node (node (lf 4765048839) (lf 30239724199943) (lf 53331750395921) (lf 3162411)) (node (lf 12013756563) (lf 1450033) (lf 53332690034775) (lf 3244399)) (node (lf 13745439023113) (lf 16845873339) (lf 130857387704486) (lf 92369446043676)) (node (lf 1318945) (lf 6778560517) (lf 2039929) (lf 136351522422836))) (node (node (lf 1677860873) (lf 1384489) (lf 14698602707) (lf 3522871)) (node (lf 86321931657363) (lf 11879653521) (lf 123710025162959) (lf 3187075)) (node (lf 972861642219094152) (lf 103916399665309) (lf 909419) (lf 13087522846)) (node (lf 88521357598865) (lf 663621) (lf 17249018081) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 15772450916) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 14027432133) (lf 3522833)) (node (lf 95118293049477) (lf 7315365933) (lf 999917878962176150) (lf 3424597)) (node (lf 30238650327047) (lf 1387141674136010772) (lf 8302034753247350751392) (lf 98965710602256)) (node (lf 33537050976269) (lf 860289795624386718) (lf 1076488969238724782) (lf 15302156388))) (node (node (lf 10000343173) (lf 125905424130181) (lf 14966989007) (lf 3490079)) (node (lf 114908697059469) (lf 7449600047) (lf 14967087323) (lf 3490145)) (node (lf 118208171532435) (lf 104465887019174) (lf 1099008066820260004) (lf 10201096216)) (node (lf 52231030431767) (lf 581699) (lf 203416228479026) (lf 11275165736))) (node (node (lf 13355786375) (lf 100617059377319) (lf 14027448465) (lf 3326251)) (node (lf 1677893651) (lf 97318524493969) (lf 53332690001951) (lf 3482023)) (node (lf 1261025489527685128) (lf 16845856923) (lf 8121016421) (lf 123155772080156)) (node (lf 18144022437905) (lf 1630279) (lf 16712106200) (lf 123157516910646))) (node (node (lf 92918464454791) (lf 96768366002340) (lf 186922480205844) (lf 3309885)) (node (lf 99516339658901) (lf 3959857203) (lf 122609976598687) (lf 3416479)) (node (lf 32437673631771) (lf 103915996946589) (lf 1925347) (lf 126454441230366)) (node (lf 123705863954577) (lf 745551) (lf 3162371) (lf 1925315)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 15906480325) (lf 3211543)) (node (lf 17043571204103) (lf 15906250925) (lf 136904298930391) (lf 3359063)) (node (lf 84022336846697872777953286) (lf 1098981675319574676) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 17248542897) (lf 17248936113) (lf 1335403))) (node (node (lf 13221601413) (lf 6641602578041397330052) (lf 13893165199) (lf 3227941)) (node (lf 7674638256168252850312) (lf 12819243183) (lf 14967070875) (lf 3309923)) (node (lf 118209782210711) (lf 855784546461073558) (lf 1099008066820014244) (lf 125354526933016)) (node (lf 105014031999119) (lf 1630403) (lf 2007219) (lf 12080144436))) (node (node (lf 11208417415) (lf 127005875314855) (lf 15101206673) (lf 3424565)) (node (lf 1946361877) (lf 11879702673) (lf 52232909938719) (lf 3539315)) (node (lf 119307817394327) (lf 4094124085) (lf 8121016361) (lf 15771861020)) (node (lf 53328528777241) (lf 127008023109831) (lf 3113068) (lf 15772074038))) (node (node (lf 92919001325701) (lf 483375) (lf 1761367) (lf 3350935)) (node (lf 1237015) (lf 12550840499) (lf 53332689952801) (lf 3359103)) (node (lf 102815008792731) (lf 4228341791) (lf 7315693613) (lf 11275624488)) (node (lf 123705863938201) (lf 1794253) (lf 3252619) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 125359358771296) (lf 155655) (lf 155655)) (lf 15100813465) (lf 1794243) (lf 3416479)) (node (lf 9887797121270329483268) (lf 1925295) (lf 1540278906820018198) (lf 3195211)) (node (lf 30238650343447) (lf 6863008549520194945170) (lf 1585320401457250336) (lf 3539327)) (node (lf 120407194820755) (lf 12819325111) (lf 1067481769849749676) (lf 1597475))) (node (node (lf 4630585349) (lf 55528894275589) (lf 5436465223) (lf 3424537)) (node (lf 113810124972175) (lf 15906349229) (lf 123159866687640) (lf 3391835)) (node (lf 87421443301511) (lf 34638307680279) (lf 7315693667) (lf 85772107743256)) (node (lf 18144022454295) (lf 140750240579760) (lf 140753462198448) (lf 100066832859176))) (node (node (lf 2617319431) (lf 30239321546759) (lf 6510223439) (lf 3326247)) (node (lf 10134659219) (lf 16040583343) (lf 123160135155868) (lf 3309933)) (node (lf 7896026205551422750854) (lf 11584834534455804051482) (lf 13208364209366475784230) (lf 86871887822876)) (node (lf 8191210140627843104910) (lf 827461) (lf 16712114405) (lf 126455917625396))) (node (node (lf 22541666164741) (lf 6715398561535624495238) (lf 679955) (lf 3424567)) (node (lf 3557007381) (lf 1450157) (lf 105784551419033653416149022) (lf 3449251)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 991273) (lf 98966650126366)) (node (lf 88521357631633) (lf 581701) (lf 25636487230) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (lf 319523) (lf 7315529805) (lf 3383707)) (node (lf 95118293082253) (lf 1417261) (lf 122610110881991) (lf 3342667)) (node (lf 47832447000599) (lf 1387141674136125460) (lf 141302345474257) (lf 9663963152)) (node (lf 33537319477275) (lf 12819226783) (lf 13503516619794991923246) (lf 15033172003))) (node (node (lf 4630683653) (lf 125905692598437) (lf 7449731143) (lf 3244315)) (node (lf 1187857) (lf 7449485359) (lf 6376087635) (lf 3375457)) (node (lf 118207768879239) (lf 1396149973036613654) (lf 59930162274341) (lf 92369177608216)) (node (lf 52231030448159) (lf 140750106263712) (lf 140753327751344) (lf 123156577386536))) (node (node (lf 9597689991) (lf 56628540203047) (lf 6510223377) (lf 3195179)) (node (lf 7748434236364146507923) (lf 26941189333009) (lf 6510338139) (lf 3285391)) (node (lf 10330320810210796666888) (lf 12819325083) (lf 127008761233574) (lf 98966515908636)) (node (lf 18144022470681) (lf 125907840311429) (lf 3080313) (lf 12214362166))) (node (node (lf 2751602697) (lf 10920688686960707141640) (lf 14430134419) (lf 3359035)) (node (lf 99516071190675) (lf 1450129) (lf 123710025162911) (lf 3219847)) (node (lf 972865490711134344) (lf 12685058221) (lf 876643) (lf 117658348077086)) (node (lf 10805829785) (lf 663561) (lf 2105593) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 14832771277) (lf 3490067)) (node (lf 112711552966797) (lf 7315234829) (lf 972895731106496662) (lf 3473749)) (node (lf 47830836371463) (lf 103915996881045) (lf 9445746397716005191840) (lf 100065222246416)) (node (lf 10478020867438799962132) (lf 12819341473) (lf 17248936173) (lf 15435874339))) (node (node (lf 11074084997) (lf 99517413499013) (lf 14027448463) (lf 3293473)) (node (lf 114910844559503) (lf 7449468943) (lf 14832853203) (lf 3514795)) (node (lf 118209782145171) (lf 104465887019158) (lf 1062975421309026468) (lf 13087473688)) (node (lf 86441664369572064459407374) (lf 680003) (lf 2056437) (lf 15771959336))) (node (node (lf 10134610055) (lf 96218610196615) (lf 15101206733) (lf 3440943)) (node (lf 1946329107) (lf 11879702697) (lf 6510338127) (lf 3359091)) (node (lf 1261025489527668744) (lf 9224227824150620029082) (lf 843877) (lf 125354795368476)) (node (lf 53328528793625) (lf 5839118407) (lf 17181909208) (lf 125356540198966))) (node (node (lf 92919001325703) (lf 92919873962120) (lf 22817685524) (lf 3211583)) (node (lf 99516071190661) (lf 3557187603) (lf 1008928926708973774) (lf 3441021)) (node (lf 10404369013426501156891) (lf 851282596235411612) (lf 2056427) (lf 10604077086)) (node (lf 15100813471) (lf 12175328519692063703106) (lf 3187075) (lf 16643981379)))) (node (node (node (node (lf 873787397950718084) (lf 16643981419) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 13758931085) (lf 3227927)) (node (lf 25840603766799) (lf 12684992677) (lf 123709622509721) (lf 3408215)) (node (lf 84023517438318590189256710) (lf 1098977826827436180) (lf 1859683) (lf 125353990062096)) (node (lf 8117414157133615939732) (lf 17248542881) (lf 16040730801) (lf 1925283))) (node (node (lf 11074183301) (lf 8412490009117514285188) (lf 14966972559) (lf 3162407)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 9224371956933029675162) (lf 3342691)) (node (lf 118209782145159) (lf 1531963) (lf 1892455) (lf 126454038577176)) (node (lf 122608365592719) (lf 1728707) (lf 1859795) (lf 13087703092))) (node (node (lf 13355901063) (lf 127004935774343) (lf 1008921229322190992) (lf 3506485)) (node (lf 29138736029701) (lf 11879686313) (lf 6376087583) (lf 3252619)) (node (lf 119307280507017) (lf 4094124061) (lf 843817) (lf 136349911810076)) (node (lf 53328528777233) (lf 118211393151111) (lf 25502253116) (lf 136351656640566))) (node (node (lf 92919001391241) (lf 10994736881380318609442) (lf 52232641470487) (lf 3547567)) (node (lf 17044108140563) (lf 12148170899) (lf 193520556818512) (lf 3383707)) (node (lf 120407194837147) (lf 4228309039) (lf 13429720636300764741676) (lf 12080021539)) (node (lf 10805813393) (lf 1925325) (lf 3260675) (lf 126458199326806))))) (node (node (node (node (node (lf 548871) (lf 126458870415456) (lf 548871) (lf 548871)) (lf 15100813457) (lf 1053962173398220994) (lf 3449251)) (node (lf 9887797121271134789636) (lf 1532067) (lf 1540282755446259734) (lf 3244363)) (node (lf 47830836387863) (lf 1482805) (lf 193520556703776) (lf 83572547584016)) (node (lf 981886983818403986) (lf 12819325087) (lf 1957999) (lf 1335363))) (node (node (lf 1409392645) (lf 88255274378863047984037892) (lf 6376005711) (lf 3490073)) (node (lf 96217938911367) (lf 15906218125) (lf 136354006220952) (lf 3490139)) (node (lf 100615985504407) (lf 1396149973036711974) (lf 59930162520101) (lf 86871619387416)) (node (lf 34636831121435) (lf 140750240579744) (lf 130857723101360) (lf 11274838056))) (node (node (lf 2617434119) (lf 56628540153895) (lf 6510223437) (lf 3408169)) (node (lf 14161191059) (lf 16040452239) (lf 123160135041180) (lf 3342701)) (node (lf 1253401) (lf 12819341499) (lf 131407143297191) (lf 10469269532)) (node (lf 8191210140627843072142) (lf 565253) (lf 16712114357) (lf 12080472116))) (node (node (lf 1677795333) (lf 8486285992611741450374) (lf 6107619411) (lf 3473719)) (node (lf 3556941829) (lf 11879653521) (lf 123710025195735) (lf 3506553)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 1925227) (lf 100066161770526)) (node (lf 10805829789) (lf 4765294601) (lf 25636356158) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 417827) (lf 7315497029) (lf 3178765)) (node (lf 112710479126669) (lf 4094009381) (lf 119311441649815) (lf 3375445)) (node (lf 47830836371475) (lf 1387137825643986964) (lf 123709890896033) (lf 10939924496)) (node (lf 33537051025429) (lf 105015911309471) (lf 16040911055) (lf 15033720928))) (node (node (lf 4630814725) (lf 99517145063557) (lf 7449862223) (lf 3490077)) (node (lf 82209907356971112272592904) (lf 4228243495) (lf 6376087579) (lf 3408225)) (node (lf 118209782161559) (lf 11437260579116744491030) (lf 13134568224772871192612) (lf 98966247473176)) (node (lf 34636696870935) (lf 1597507) (lf 811059) (lf 125355600674856))) (node (node (lf 10134560903) (lf 56628540137479) (lf 15101206735) (lf 3244331)) (node (lf 1220629) (lf 26941055115281) (lf 53332690001999) (lf 3309935)) (node (lf 1261025489527685140) (lf 16845889723) (lf 130857387475110) (lf 100066027552796)) (node (lf 18144022470673) (lf 112163408068740) (lf 17181909236) (lf 13087719478))) (node (node (lf 2751668233) (lf 97318121824393) (lf 981902380672499858) (lf 3178813)) (node (lf 99516339626131) (lf 1466419) (lf 123710025097375) (lf 3375485)) (node (lf 972865490711117960) (lf 12685058205) (lf 1941739) (lf 123155906297886)) (node (lf 123705863954585) (lf 1477224662940811272) (lf 17249018081) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 15906513101) (lf 3178773)) (node (lf 918828891648401540) (lf 11879686309) (lf 999917878962077846) (lf 3490133)) (node (lf 47832447049751) (lf 846776247694688404) (lf 9445746397716005126304) (lf 13087408144)) (node (lf 10478020865789331144716) (lf 17248542909) (lf 16040960177) (lf 15436374118))) (node (node (lf 13221568645) (lf 125906229502117) (lf 14966972615) (lf 3178789)) (node (lf 6493974569610265067656) (lf 91277957943850287122137102) (lf 14832853147) (lf 3539297)) (node (lf 100615985488007) (lf 100617260679318) (lf 1099004218327990436) (lf 117657945423896)) (node (lf 105014032031895) (lf 811075) (lf 2007267) (lf 136350717116456))) (node (node (lf 11208351879) (lf 127005338443943) (lf 123709085556881) (lf 3375413)) (node (lf 3556941843) (lf 11879702673) (lf 6510338079) (lf 3391859)) (node (lf 88520954929301) (lf 1548349) (lf 6913040425) (lf 126454307012636)) (node (lf 53328528793617) (lf 6912925767) (lf 16846119099) (lf 126456051843126))) (node (node (lf 84122371432581) (lf 96768366002312) (lf 186922480205844) (lf 3309887)) (node (lf 99516339626117) (lf 3691405331) (lf 1008928926708908190) (lf 3506557)) (node (lf 10404369013426366930962) (lf 1564735) (lf 1941613) (lf 136350046027806)) (node (lf 88521223381137) (lf 1695949) (lf 3195139) (lf 16644595832)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 15906611405) (lf 3277079)) (node (lf 43432789811215) (lf 11611185293) (lf 136903762043033) (lf 3424599)) (node (lf 87421443301523) (lf 9002857884217955877012) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 12685025441) (lf 17248919761) (lf 16643981347))) (node (node (lf 13221666949) (lf 8412526040113556504708) (lf 16040714383) (lf 3211559)) (node (lf 1543675923) (lf 11745419407) (lf 123709890977949) (lf 3457381)) (node (lf 7896026205551489900690) (lf 4228358203) (lf 6913024039) (lf 10201423896)) (node (lf 7010483411371519295630) (lf 1859779) (lf 1859763) (lf 117659824472116))) (node (node (lf 13356032135) (lf 127005875364007) (lf 1728595) (lf 3522869)) (node (lf 1677893637) (lf 97318390276241) (lf 6376054863) (lf 3375481)) (node (lf 119307817394325) (lf 4094074925) (lf 991333) (lf 10603487262)) (node (lf 53328528744465) (lf 127008023044231) (lf 3113020) (lf 14362001475))) (node (node (lf 684626317392527492) (lf 1433773) (lf 47834326425623) (lf 3424585)) (node (lf 30238247673875) (lf 12550856883) (lf 1585320401457250336) (lf 3408255)) (node (lf 102814874558611) (lf 4228309023) (lf 15906676941) (lf 12080930868)) (node (lf 123705863938193) (lf 1695939) (lf 3293443) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ac2410c3d70901 0x1404411c6250dca 0xc5c2dd8320904b 0x3dc11a8373062f) (w 0xc8617c8334846b 0xdce07b822f062d 0x120a413c37f0bcd 0xa7c0cd482988c2)) (q (w 0x384186482b853a 0xdbc18d482d85e2 0x20c637e869a905f 0x1884419c6fd0cc1) (w 0x53c41bc329106b 0x209a41cc0e105e2 0x1bcc378483b89ae 0x176c41fc6af107b))) (q (q (w 0x15e4421c5011083 0x14d42db853a908b 0x14ee2df854a8a6b 0x120c423c8310c41) (w 0x181c38085e69093 0x101a426c69f1097 0x120a427c4ef09d2 0xbc419448518b62)) (q (w 0x11d242ac11710a7 0x1bf437d485788c2 0x177c2f386ef10b3 0x47c092801c90b7) (w 0x1384426848290bb 0xc3242fc461022e 0x7bc0b6486181b2 0xe1c1c6828a90c7)))) (q (q (q (w 0x21960f6816c870f 0x173437d86fd0dbd 0x1a6c37e868e90cf 0x1184240847310d3) (w 0x20340fa877688e7 0x1a16376868490d7 0x21b610281ed0edd 0x1bec437c6fd0d59)) (q (w 0x183436a85b290e3 0x21ce372865a8dab 0x1a4243ac8330cad 0x21e635788778de6) (w 0x21ee30386e30b99 0x13fc437c86f0d35 0x21fe437848090fb 0xc3a359c6b50d65))) (q (q (w 0x1a4a440c6050cb2 0x1abc28348838dca 0x1ac2442c6910c0a 0x204c145487b90f6) (w 0x221e10982290462 0x222630286e10b99 0x154c402488b8d22 0x18ae376862a911b)) (q (w 0x46a447c1f90e89 0xb74145411b8c36 0x222644486589123 0x22561788893861e) (w 0x70244bc2e90759 0xbc4187489983c6 0xcd42dd85d29137 0x1826304862e913b))))) (q (q (q (q (w 0x1a2a317c2e90b49 0x9f41fa86510d56 0x228612c8336913f 0x194a451c229062d) (w 0x209a329c27d0c06 0x1872281c50310e2 0x16ec19b461d8dba 0xbe418d48a58ba6)) (q (w 0x22a614b828a914f 0x72455c6f30cb1 0x19723fbc7a10fee 0x13da456c6970d6a) (w 0x221423c48af8976 0xb741148278910b 0x1a5e35a86969163 0x1fe2459c2050f81))) (q (q (w 0xba413c48b5840a 0x84c10a8274916f 0x22ee37286e29173 0x173423b88770dc1) (w 0x125a45fc461117b 0x1bf436048c189da 0x230e2e083368d83 0x16aa328c65104f9)) (q (w 0x3cc0b748c58be2 0x1dac00e48c783f2 0x4b409187618ec2 0x21743b6476b8252) (w 0x21763b5878b0fc2 0x85410b83370f05 0x232e17482769193 0xc34439c8730de9)))) (q (q (q (w 0x3641b088cd8bbe 0x234637286f4919f 0xc4c469c8730bbd 0x235e2bb85dc91ab) (w 0x236615e82b90745 0x13d246dc0f102dd 0x71c0df84370976 0x237e2eb85c291bb)) (q (w 0x23861b088d30615 0x1a6c471c4d10901 0x16c418648e58c1a 0xfd434286c891cf) (w 0x212c33246858b1a 0x1b9434f484b864e 0x1b9433f48e98e02 0x1c04372866491d7))) (q (q (w 0x23b636e85f88ccb 0x1a1a477c0090c9e 0x23b61fa800911da 0x177a420c84109f9) (w 0x177a478c6050de2 0x23ce283883f907e 0xc7247ac2f10615 0x239434748f785f2)) (q (w 0x1cec1e2847111f3 0x12942e984610b8a 0x23ee27c83d308f6 0x1c9a47ec2f1064d) (w 0x21c42f348ff89ae 0x180630186009203 0x13f2301c2fd0199 0x135c481c7030d66)))))) (q (q (q (q (q (w 0x20c437749059076 0x242635a86a0920f 0xbfc145490b8cd2 0x243e0728474921b) (w 0x212a488c5c70b9d 0x1cea489c4d706fe 0x17b42e749158ac6 0x71c17380a8922f)) (q (w 0x1c9c19383770756 0x1cc4247848d1076 0x1cb412d82570baa 0x183433086fb0ac6) (w 0x17b402f82410dde 0x1cec47d873707b6 0xe9a246c9170b8a 0x99414588fb870a))) (q (q (w 0x169415c82e905ca 0x177c2ed83570aee 0x11c248cc741042a 0x123430385b10d26) (w 0x151c02f89190dea 0x171439d83c50bda 0x15dc2d1448d922e 0x1bd428385db0886)) (q (w 0x1a4c30286070d5e 0x158c39649198d22 0x2414398825b1237 0x7f43938707089a) (w 0x11e4072872503ce 0xf1424681cb1232 0x171c2e2872f0e76 0x12362f68547122e)))) (q (q (q (w 0xea243fc87f0a01 0x1184240491986ae 0x247e41f8500923b 0xa6e2d5829b0b45) (w 0x121a437c86f0a01 0xa6c2c249219216 0x1ad4340429b8b46 0x18a630586288d03)) (q (w 0xeb41d58371070d 0xda41d3492383ce 0x249616e828b070e 0x18ba493c3c508f1) (w 0x79c492462f8aee 0x183437d883b0eca 0xfba492c7c90dde 0x110c389806b078a))) (q (q (w 0x176c2bb85a305d6 0x1692492c3d3124a 0x248c3b249298aee 0x1bbc30686fb1076) (w 0x85449289290bb6 0x96c3dc82570a8e 0x11c237dc5c70f92 0x19fc37d4925878a)) (q (w 0x18be31785da8cff 0x36c3a646fb8dea 0x1a4c33f89271253 0x151c2e386fb0c0e) (w 0x1bee22185068cff 0x173a33fc67f0b9d 0x19fc3e1892b8b8a 0x24b644186f48cff))))) (q (q (q (q (w 0xf042ed892f88f2 0x24c629985370aee 0x89a499c9270fa9 0x17cc2fa8637078a) (w 0x24cc19581090012 0xc3c1af820b005e 0xec42d88465061a 0x196c349847908ea)) (q (w 0x1bd430686070cc2 0x2232dc0e10dde 0x18ba2fcc5fb0bf2 0x9ac2a382410cb6) (w 0x19fc2e785c504b6 0x1a4c23a45fb9222 0xc3437a85b10c0e 0x14c2317c8d30bbe))) (q (q (w 0x23e423a465b8b8a 0x12942ea467f88c2 0xeb2499c4f911f3 0x24de176893583fa) (w 0x24e615e82b90749 0x24ee18785b108e9 0xeb249ec6590d22 0x55413681cb0596)) (q (w 0xae41d4493f8482 0x1bc49f4941857a 0x24f430286230c8e 0x1234070862f06ae) (w 0x209641281548c8f 0x1bc3b881d509ae 0x171424783350716 0x24f62e785d50b76)))) (q (q (q (w 0x88449e893904c9 0x18bc1ab89330c8e 0x3842fd805f042a 0x77c2834221891a) (w 0x168c17684430e22 0x1bd42ed85770b4a 0x1a4c30286070d5e 0x3841e284790d22)) (q (w 0x181c49587ae8c0f 0x12342fd85470442 0x181e2b187c28443 0x105c2c246478f46) (w 0x191a20bc5a50b56 0x17ec2e785c70b8a 0x176a110c221091a 0x1db2246c4710a52))) (q (q (w 0x237a2c2c4d109ae 0xf143e145fb88d6 0x237e32986d08d27 0xcd249cc40f0bb5) (w 0x243610a825f121a 0x11e249ec04107a1 0xbe418c493f819e 0x251622687129287)) (q (w 0xa2a335c60b0cd5 0x38444d494784ae 0x182e305865e9293 0x88232fc8ef04f9) (w 0x15dc2ed42218bda 0x252e11b894291df 0x176a327c64f04f9 0x1a1c1fa494d8dde))))))) (q (q (q (q (q (q (w 0x253e1b3828a8d0f 0x196632c86f30c45 0xc3a4a8c29d0635 0xdfc41c495381c2) (w 0x3844944955820a 0x32e06583049253 0x11e2182c1d512a9 0x1c424abc6050d22)) (q (w 0x141a4acc06f00d6 0x11da4adc1551046 0x414196495d8782 0x258643b862292bf) (w 0x17ce2fa85f30011 0x257a2fac2ed1245 0xe2c1d1495f86fe 0x1814348847492c7))) (q (q (w 0x1b4c32446918c46 0x238e23088e28c93 0x19fa4b2c1db0a01 0x3ec243496781c2) (w 0x25ae305895292d3 0x25b623a8961029d 0x25be105820f12a5 0x18924b8c17d080d)) (q (w 0xbfc1aa46258dca 0x25d6268887e92e7 0xf824bbc1070ecd 0xbc419549798776) (w 0x25f6037815292f7 0x181630286f10bb5 0x183630686610655 0x198607d84c90925)))) (q (q (q (w 0x121a378c08d0171 0x158c3aa497f90fa 0x260e03781549303 0x1eaa4c2c5630ff5) (w 0x39433f498789a2 0x217e1bf885e9313 0xcaa4c5c17d0339 0x394466498d81f6)) (q (w 0x24bc2ef48cd86c2 0x179a497c36101ca 0x394317498f8992 0xd840e8891e9323) (w 0x265648085009327 0xd844c849978396 0x163410888de9333 0xc2421482b30b66))) (q (q (w 0x179c2b4829306b6 0x176c2ef84fd0bc6 0x1bbc35687010db2 0x1a8437e86e50d6a) (w 0x238c33f869b0d3e 0xd442e1469b88c2 0x134434d435386a6 0x1a7e15f80a88d37)) (q (w 0x1a86197890b0909 0x253a372c5c70ba5 0x10c414d470186da 0x127c1f0840307ee) (w 0xeec2e785d50b8a 0x17b4110854700be 0xf8643a830c8443 0x71c0e1843b12e1))))) (q (q (q (q (w 0x14ca427c3bb109e 0xcd243ac5370836 0x24b42ef48df824e 0x242e1b080e510ae) (w 0x1a861bf81170d41 0x121a4a7c2bf0155 0x1c024b8c3d709c2 0x266e1d583a705ae)) (q (w 0x17424cec0db10ad 0x25840a6499f8936 0x268e2f585ce9343 0x11da4d2c5210a99) (w 0x26860e680db1342 0x171c4cfc5ef133d 0x26a62758490934f 0x11d24d5c0fb0299))) (q (q (w 0xa2a4d6c82910d2 0x5321b4c36906e2 0x8041d649af8d22 0x17402f83369363) (w 0x16242c5889e9367 0x26de290854a936b 0x209a4dcc05102d9 0xe241b449bb89c2)) (q (w 0x23ea4dec3ab075a 0xb9416c828b06d2 0x24b42f048fb937a 0xeb41728386937f) (w 0x13b428c49c1874e 0x113c27585189387 0x139c25f8514938b 0xae40958266938f)))) (q (q (q (w 0x27261998335042a 0x5a235fc6d30d7d 0x174a369c16d0066 0x17ac2ea49cb8b8a) (w 0x273e15c83aa939b 0x27461b68701070e 0xe9c1d682e3070d 0xb5c05182c893a7)) (q (w 0xdb438089d1070e 0xb9414542c993a6 0xe9c1d683850712 0x275612f833293a3) (w 0x1b8e2ef88d10dc5 0x1b7a468c5f10b49 0xe1414549d79062 0xd560bd835493b3))) (q (q (w 0x276e0198035062d 0x1532454c2bb1151 0x1bfc2f249dd80a6 0x278649685da93bf) (w 0x278e2db85bf0631 0x27962db85bf0639 0x1c02300c6010011 0x98c19b49e785b2)) (q (w 0xeac1c4870093d3 0x217c3bb49eb875a 0x172411c831c93db 0x27c6160833293df) (w 0x170a4a8c9510639 0x17bc2e849f38696 0x4c09f49f58b8e 0xe1c1d5413f8286)))))) (q (q (q (q (q (w 0x16c199414383ea 0x9fc141837493ef 0x27ee290854893f3 0xce24d6c4611359) (w 0x279c4e849fd8716 0xb941d649e793d6 0xbf40a249eb86da 0xa7c11e414585f2)) (q (w 0x15c4a749ff8072 0x15e02b869e929f 0x176234fc21313fd 0x15c42c945758aea) (w 0xf8e1dd83e28b27 0xf3a237c3bd08dd 0xee41e843cf8772 0x99610a826487a3))) (q (q (w 0x99a134c21504d1 0x84c11e4267842a 0x8ee109823a847b 0x24f211fc213047d) (w 0x171c47b45d98772 0x32e1a880ca91ef 0x20ba1a8c2131151 0x15a42be482f81e6)) (q (w 0x94610682508afb 0x147a2c6c56b0b19 0x82c113451f8ada 0x22a60838970844f) (w 0x274a427c1e9109d 0x15ac4da493d83e2 0xb260f882c892e3 0x222ffc5ff0011)))) (q (q (q (w 0x17f400445f78bee 0x30e30a80c28013 0x9f22fec64b04f9 0x195415b427d8c9a) (w 0xd163368344856f 0xfd230ac68307e9 0x1a2c1fa464b8d12 0xfd634683f48c9b)) (q (w 0x12c232ac6a50961 0x1ae428f44b18d4e 0x1a0e35e851e8cdb 0x16ca28fc6bb0a3d) (w 0x1b6c2d946898dae 0x16ce36c85b28d17 0x19521a2c6fd0689 0x1bcc34446558de6))) (q (q (w 0x189e35a86268d13 0x30a319c6b50c65 0x1ad425840c38d6a 0x18c633e86308963) (w 0x18f2309c67d0c25 0x1bac2fe463d8dd6 0x185637586148bfb 0x17da31cc6ed0c71)) (q (w 0x1bb413e45f78dda 0x186636e861884fb 0x190231dc6dd0c75 0x1b7433646418dba) (w 0x2636680088cdb 0x18d2325c6cd0c95 0x1aac2ff46358d56 0x1936355864c8bff))))) (q (q (q (q (w 0x191233cc67b0cf1 0x1fcc00e46458cf6 0xffe1ff801c8cf7 0x721dec3bd0039) (w 0x1e1400e43b98772 0x1a363f8801c8cfb 0x721d7c3af0039 0xefc00e43bb8776)) (q (w 0xfe61fc801c877f 0x72202c4050039 0x1fa400e46a58f52 0x1aae3f0801c8d4f) (w 0x7235ac7cf0039 0x1cd400e46b98fda 0x1af63f2801c8d77 0x72366c7bd0039))) (q (q (w 0x6c203401d8e2e 0x4600884068037 0x19ea00bc017080d 0x85c06544078f3a) (w 0x19ee104867c8197 0xeba33ec79b0d19 0x8641df43af8f0e 0x1a0e1088682877f)) (q (w 0x19b228fc2110a3d 0x1dec352466d8422 0x1a963c986a68d1b 0x1ad2353c78b0d55) (w 0x1e5c35c46ab8f06 0x1ae639586ba8d6b 0x1b3235dc78f0d79 0x1c3c00e46bd8efe)))) (q (q (q (w 0x1b364868338803b 0x87c17a82f30cbd 0x8f232fc313061a 0x1b5e18e8951006a) (w 0x4400b801b0fed 0x4843fb46d9903e 0x96c2a646db8256 0x1c1433583288dbb)) (q (w 0xbc41bf89bb0dd7 0xbf418e46ed822e 0xf642fc46f38462 0x1bf6241848708d2) (w 0x1f52387c55f0ee1 0x157c3e147178abe 0x4ac09086bc8e6b 0x1e1e12d854a8f0b))) (q (q (w 0xe9c16b82e313b1 0xf418c479d875a 0x119423188ec8f53 0x1f3e06d84788f7b) (w 0x11e23f0c0db1109 0x1fa60aa87e592c2 0xb8e17182d70515 0xe8a3f6c0ff0bf1)) (q (w 0x13342f347f186ee 0x11b409980cc8fe7 0x3bc0bc82fd11db 0x207c1718722921b) (w 0x52419449b58f42 0x276617b832893a7 0xe2c19a49ff81fe 0xbe4501c13b1403)))))))) (q (q (q (q (q (q (q (w 0x281e3ee8777140b 0x1402504c0cf08ed 0x16c41944a0b899a 0x188443b883308ea) (w 0x2836082814f0c46 0x1b624c7c98f0925 0xcaa507c4f309e2 0x23405b4a11848a)) (q (w 0x28561bd85e69427 0xca23f6c1090fd9 0x15a42ee4a17820a 0x19be33783649433) (w 0x177a50dc3770751 0x4e43fb435d86ba 0xec42384a1d8266 0x15a42ed4a1f876a))) (q (q (w 0x288e31486e89443 0x1402512c56b0bc5 0x5c3524a2789ae 0x176a514c0110036) (w 0x3ec24b4a2b8afa 0x28be09d833a945b 0x179a518c6cb0b19 0x114c05c4a3389aa)) (q (w 0xf6c2204a35814a 0x13cc05284530b1e 0x103620685da8883 0x114e32686c50af9) (w 0x1b442c64a378526 0x176c2bb85ac9473 0x164412f854a9477 0x4400b86a6947b)))) (q (q (q (w 0x177a51fc8010036 0x158c40a4a4186ae 0x125a522c5651487 0xea2523ca1d141e) (w 0x1942524c2ed03e2 0x20f42464a4b86fa 0x158c3ea448d90ee 0x293e26b891e949b)) (q (w 0x294626a84cd0c99 0x294e26a84cd0d0d 0x13fa52ac8590bc9 0xb143804a57888e) (w 0x7c449e82c91336 0xb9416c828a8593 0x29662e389169337 0xdbc18b4a45948a))) (q (q (w 0x29760be819a94b7 0x297e280887908e9 0xef23d4c7a90635 0x21c42f14a6188da) (w 0x28c05c4a638a02 0x1db216dc2db14cb 0x15e42ed4a67820a 0xc405c4a69907a)) (q (w 0x94c1994a6b8176 0x29be4458a1e94db 0xf2e1e580df08f1 0x1312538c49f0ba1) (w 0x15f2262c4c707f6 0x17b42ea44c78d86 0x2ec018809894e7 0x4bc0b44a758172))))) (q (q (q (q (w 0x5c008808094ef 0x277253cc45b08aa 0x15fc29a49dd80a2 0x1ab4418848294f7) (w 0xcdc028816a94fb 0x29f653e850094ff 0x264a540c12f0925 0x23c437f499389ae)) (q (w 0x2a161b0885a9507 0x17c160854704cd 0x2a1e03b816e8a8f 0x2a2609788c30929) (w 0x5b2545c0770d19 0x2a3603881eb024a 0x1ec2547c1171051 0x13c0b74a918ab2))) (q (q (w 0x13443d64a9382d2 0x160411b8532952b 0x3ac078868c952f 0x1524110854a9533) (w 0x208443489249537 0x2a76290853290d3 0x2a7e078807702c9 0x27c232dc5210cb5)) (q (w 0x4dc34649f1858a 0x3bc34641378262 0xbe44fb83209543 0x2a8e1e287ce93ef) (w 0x1a1a552c5211535 0xb8c1d14aa78c76 0x3dc5504aa983e2 0x132c2338a7c9543)))) (q (q (q (w 0x2aae43385e48997 0xc9a256c4ad08e9 0x1212556c20d041e 0x275c2e64aaf821a) (w 0xed407088bc93af 0x21dc50f48bd8762 0x173441986de943f 0x2ace178830c9563)) (q (w 0x23ca3f2c7e5029d 0x1ec46d4ab5889a 0x2ae606c814e956f 0x1b7a456c8ad0619) (w 0x1b82472c5cd11ca 0xedc1da85cd0d12 0x157c3f34abb85e2 0x2afe36f85cc957b))) (q (q (w 0x1faa560ca6f0fe9 0x183c0424ac38ab2 0x2b1611883168c1f 0x23961da83b311c9) (w 0x1a3a563c5650f4d 0x3941864ac98daa 0x1bce2e486f29597 0x1212566c6e70b99)) (q (w 0x2b3e07d89d793ae 0x1732568c1ed02d1 0x222c23a46e38dc6 0x1a3c41888e29117) (w 0xecc24f84710fbe 0x1462569c3b1076a 0x10dc24a445188a2 0x195c1864ad58926)))))) (q (q (q (q (q (w 0xbc450b46578daa 0x7ac03e816495af 0x2b6e2e3831a95b3 0x1a2256ec4a11399) (w 0x24443dd4adf85e2 0x2b5e1bf8ad695c3 0xedc1da82f10b65 0x287e50f869c95c7)) (q (w 0x2b8a1eec3dd092d 0xed407084770d2e 0x4e424c4ae38762 0x2b9e1e7853695cb) (w 0x1f9a574c06b02a5 0x2bae2aa85cf0b8a 0xc32576c3870745 0x23943ef4aef86c2))) (q (q (w 0x2bce22184fc95e3 0x2bba57ac1d50a01 0x219c2f34aef85e2 0x16741d44af786fe) (w 0x2b363138acc95f3 0xc7257dc06b02a6 0x1eec17785c90462 0x1b840678abb0d12)) (q (w 0xec41da85cd117e 0x1e9c2af87e7076e 0x11b40664abb8aca 0x2bf609180ed05fa) (w 0x2bfe13982bd0755 0x14da1eec12d07b9 0x17543fa4b018a42 0x29bc3fa85eb14de)))) (q (q (q (w 0xed450f8aae9607 0x1ccc24d87df0766 0x1fd458187cd0942 0x2b4c3f14a6f94de) (w 0x2f2537ca7314de 0x2c1622c8b03811e 0x1ccc3e68ae315c1 0x14c23e6c5ed14de)) (q (w 0x1ec1d74a6f8a42 0x1f3456043af80ea 0x2b06132854a8f9b 0xd42570c46b0925) (w 0x9dc19b833905fe 0x1fac3d3825b04ea 0x1f343f785590aca 0x272c3fa812f15c7))) (q (q (w 0xc0419b4b078f9a 0x1e9c12d83af1613 0x2c2e2ac85650fd6 0x1f32586c7cd025e) (w 0x2c345834b0b9616 0x2bc4583c9cb0fea 0xebc5634af18fc6 0xed41d98ace875f)) (q (w 0x20c42708480958f 0x2b1c4318769157e 0x2c1c3ef83b50766 0x28240b4486395e2) (w 0xec4270876903de 0x1204370887715e2 0x1f7c1d986df1062 0x1da62e683b5160e))))) (q (q (q (q (w 0x218c3b48121075d 0x96c13a43af8f9a 0xebc4e587f48ed3 0x218e0958a7e875f) (w 0xed41d98a1f0909 0x1f3409787df01f6 0x173c2ca8a9a9413 0x1714250865b0fc6)) (q (w 0x2b8a1d7c521075e 0x196e3fa8a091616 0x282656183af875e 0x1fd450fc5ed15d5) (w 0xebe1d787eb1412 0x23943fa8ad314e5 0xebe1d78abc91cb 0x127c3e6812f1139))) (q (q (w 0x26cc11083e2913b 0x16e42498495086e 0x1f34198849f025e 0x1f7c1d787f5113a) (w 0x1fd424f85d311ca 0x229447287df075e 0x1fd424f87cd025e 0xcc647287df075e)) (q (w 0xcc61988add0fc5 0xcc619883af0fe9 0x5aa1d7c25b066d 0x2a222e9c037007e) (w 0x13da3f1c05100a6 0x16fc19b489d87f6 0xdc3b487a6914b 0x1f9c1e885d90ac6)))) (q (q (q (w 0x287c3f583310f9a 0x17662e289168663 0x172418e43318662 0x196a472c2f90ed3) (w 0x3b418e43318662 0x8ea32dc5c90462 0x604066429f853e 0x239611888e48303)) (q (w 0x2982504c8510655 0x287e24b849307be 0xc624e5c49f1395 0x2242530c23105f6) (w 0xb5413b489185a2 0x11844eb42d584ae 0xde41be889e93af 0x2a26020823a94ff))) (q (q (w 0x180255ec5210db9 0xca2561c0d701ce 0x20c4419810d10a2 0x2ae60e68ab8958f) (w 0x177a567c3610bbd 0x75c2824ad386be 0x10f424c4ae3889a 0x5a2054c0a907b6)) (q (w 0x28441134aeb8946 0x193c2ff863b0232 0x12c2424a118ca2 0x1b7c33588310656) (w 0x19ea578c1190dd2 0x2c1e0b486d301d6 0x2652043c411010d 0x3d44f7441186ee))))))) (q (q (q (q (q (q (w 0x29b61c48a6c9617 0x552450c13d1141 0x2c362e68a239446 0x26da566cacd029d) (w 0x7444ca49b784be 0x2c463f1816c961f 0xe9a589c5c10639 0x17343cf4b1583da)) (q (w 0x2c661bb8aac962f 0x29c258dc22904e5 0x19942f24a718b8e 0x106e20d83ce963b) (w 0xeaa58fc0cf1261 0x11843444b21840a 0x178a591c211041e 0x29841454b2589a2))) (q (q (w 0x14cc12b85810e02 0x1724290823104e6 0x15943c8877905d2 0x1e7c3cc82090abe) (w 0x2c8c370420994b2 0x7b457647998b9a 0x17241b38a6095db 0x2c8e0ec815494c3)) (q (w 0x1e5452c85590f3d 0x10e44bc42098412 0x1d40b24b278a96 0xc0433d4b298256) (w 0x2ca40b2833700f6 0xcac3c0467b84b6 0x1d7c4c987469657 0x8140f681f90f1a)))) (q (q (q (w 0x2492596c2090efa 0x173c2e287911592 0x2b262308211041e 0x1df4105820f11c1) (w 0x17b456448e18412 0x25ba3ccc7990f3e 0x83c449496f9112 0x8243be88938416)) (q (w 0x2cbe26884fc9593 0x2212598c49b0ba9 0xeb42d681cb0886 0xc4429783570aee) (w 0x1a6434a860b0d7e 0x1ca41e280e1124e 0x126c24f87910f1a 0xba42e785d50b8a))) (q (q (w 0x1df4108820b041e 0x17b43cc87890412 0x17142b187908423 0x8443bc85ed0b9e) (w 0x14be03d816e8423 0x2caa34ac211162d 0x83c10680fb025e 0x1afe55887990f12)) (q (w 0x1e7a3c8c041079d 0x8243be821112de 0xeb2558c72912df 0x1afc3cf4b1786ae) (w 0x15d42e146bf8422 0x32e1a980cb02fa 0xba43c08b190745 0x15943ca87790cf6))))) (q (q (q (q (w 0xd5c108879f0ab2 0x1ba4335860b0616 0x83c56485cd019e 0x1df4108879f0416) (w 0x82e39486bf0412 0x7dc10545758396 0x15d4283844d0e1a 0x23843a3878d0e52)) (q (w 0x1ac445d86948417 0x25bc394849d0416 0x1d1a105c7990f12 0x5b43f18b0711c2) (w 0x1e24097820b165a 0x1e7a2bacab10f32 0x8243be82111126 0x1d7c5688ab08413))) (q (q (w 0x2ab4195837f01f6 0x82c107820d1066 0x82406785750f02 0x826108879f157e) (w 0x147a105c3310e65 0xedc336420d876e 0x8461db8682841f 0x29e2198c8bd0415)) (q (w 0xb4457f43b7889e 0x15d60ed87e08a3f 0x196a336c1db1329 0x10740cf465b85fa) (w 0x1594548467b8832 0x193c4b8820e8d07 0x178c14982b3067e 0x1c0c51085db0bce)))) (q (q (q (w 0x242441e86890caa 0x44406088290d3a 0x118419187cd05ee 0xcfc32740c18412) (w 0x179c2f182930566 0x20f43818a210bb6 0x464242869d1212 0x185c30c85f307b2)) (q (w 0x186610483230f9a 0x179c149833f1495 0x20f43818a210bb6 0x1a56104869d1212) (w 0x28942ed82930c9d 0x1a2436a86ff0dde 0x824192833f06fa 0x3a40c784b08d63))) (q (q (w 0x1a24510830907ea 0x179c37f8703107a 0xf541eb82110d62 0x17fc30086950902) (w 0x1f3408c810d0bf2 0x63e10486190646 0xcfc1be85fd098d 0x28842ed85e70526)) (q (w 0x1a74484883d0e06 0x1184060818f1052 0x8241e183c7078a 0x180410886d48183) (w 0xf641eb8111064a 0x216424084830bce 0x82419187cd1062 0x177c0608474831f)))))) (q (q (q (q (q (w 0xf1c0c786ef0d1e 0x28e2060c461078a 0xcfc1be82930ca6 0x176c2ef83d507ae) (w 0x12042f385e3144a 0x1a5c41888590dee 0x118406084710d1e 0x89418740c18412)) (q (w 0x20cc4188a08831f 0x53c4238828844b 0xcfc1a08326864b 0x1a5608681508c33) (w 0x28a2358c4d10905 0x40424146bf9026 0x1d412c82748e1b 0x124c21b88ae8e53))) (q (q (w 0xf5c2424437892a 0x7240f181868e67 0xbdc19541c9838e 0x24e423847478222) (w 0x3a23afc83d10ee 0x3a610485f30c2e 0x5a230bc0f5150d 0x1db23bcc12301da)) (q (w 0x156440c477d949e 0x1e2622689048f03 0x201a3c6c55f1009 0x7743a247958ab2) (w 0x75c384470b8e16 0xeba384c70b03a2 0x130428b470b8b76 0x11c08e479988aa)))) (q (q (q (w 0x125a3cfc329064e 0x178a3f0c04f00a6 0x136c24147e389b2 0x8244b844db820e) (w 0x197e104865e908f 0x222f9c2090be5 0x8242fb40098412 0x1ef610487bc8bef)) (q (w 0x17e2300c2090c01 0x8242ff45f98412 0x194610486508bff 0x193a329c2090ca5) (w 0x8242fe464f8412 0x9f6104827c8bfb 0x227a37ec2090df9 0x8243f648938412))) (q (q (w 0x227e1048a7e8fdb 0x2842457c2091585 0x96413b42098412 0x3c43fb48bb80ea) (w 0x190c12848bd81d6 0x17fc32846438bfe 0x16342fc86ca91c3 0x25c629d833692df)) (q (w 0x169a504c5210f0d 0xa5c2d34a118b26 0x5c35d42a18542 0x28a6405801b0022) (w 0x26c2525c60107e9 0x7f41d449b186d2 0xdf458e88fc94f3 0x124a126c24d0b16))))) (q (q (q (q (w 0x224a53fc46d026a 0xd41394a878af2 0x127428d4a9184ee 0x8544a34aad840a) (w 0x1202558c54f128f 0x46a55fc4df07aa 0x2fc074411b8bee 0x2b0e1e18a4a81d3)) (q (w 0xf3c01b803f02dd 0xbc408683289593 0x1384083848295ff 0x182c43b893a960f) (w 0x14ca49dc6e90dc2 0x1ed23c8c5310f22 0x207c1748b198aca 0x15bc1fe8790963b))) (q (q (w 0x14c4bc47918ae6 0x152c02f85489657 0x2cce2b98571165b 0xcda572c3df15c9) (w 0x13440604b35825e 0x156c17487b4966f 0x74c0aa455b903e 0x1e462e287909673)) (q (w 0x54259dc1d302a5 0x1e442ad4b3d81c2 0xba43da85571026 0x1e462f78b308ab7) (w 0x2ccc54d89791016 0x15cc20185710a92 0x8922adc55b1032 0x15c42a44819821a)))) (q (q (q (w 0x4342434b338ae6 0xcec1e98968967f 0xfe01f83ce92d3 0x14c22adc55b1639) (w 0x592544c5331512 0x16c4dc4b1d81e2 0x2b061ef8ac09373 0x14ca525c4271495)) (q (w 0xa241428813110e 0x1e1a144c5730ade 0x25e23c3c5730ae2 0xbe419948878936) (w 0x204c2e482889683 0x2d0e09481648513 0xcea5a2c2b31125 0x101a5a3c37701f6))) (q (q (w 0x91c1934b4981d6 0x14413782669697 0x2d3632986d084df 0x16925a7c05f07c5) (w 0x2d462b785710ab6 0x21443754b538bda 0x24b449246eb909a 0x1b4c50f484d8bb6)) (q (w 0xf8a5aac1ef0252 0xf143f44b5780b2 0x2d6e1e2847696b3 0x2d4c40f855f0511) (w 0x2cfe2688b3e96bb 0x15bc29a821b1291 0xc34147864e96bf 0x19c0a587ed112a))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c40f87ef0ace 0x2d7c409414b85e2 0x52c1f7855f0782 0x23f4195837d06f2) (w 0x1f24178854b0482 0x110c2b9857116ba 0x1a04374860b0cd6 0x2d4c40f85cd0dce)) (q (w 0x2cfc4008ac107a6 0x15cc1428b3307a6 0x15bc2b8855b0b4e 0x173436f88310646) (w 0x53a0a5cb53103e 0x52c3c0428581fe 0x1ed20a5cb53103e 0x1e1c58c42898512))) (q (q (w 0x1f6c3c08b53103e 0x207c2f8880b0296 0xbcc185414b96a6 0x13542c485e28acf) (w 0x1d040a58b508ae7 0x16262fe86c28297 0x1d065a98565103d 0x1e0632782450bf1)) (q (w 0x406080810b0c01 0xca23c3c05d12f1 0x9f431f47ef8fda 0xe2c1d54ac184a2) (w 0x2cce230875e9633 0xa225a8c45b0b51 0x2d4c40f85650abe 0x15bc2b888d08513)))) (q (q (q (w 0x2c72405c80b0ab6 0x4642fc48d180f6 0x1e7c004861e963b 0x187e1b0875a8013) (w 0x2d260a580f11691 0x17e25aec3c5044d 0x86c44a4b5f81ce 0x1d445d82790fb6)) (q (w 0x207c2ad80cf1692 0x169a3edc14b16a6 0x1f6c0b2807d08ba 0x15c40fc82890f92) (w 0x156c2b7840307fa 0x1d043da880b09f2 0x187c4c843fd8296 0xff43ad82890f92))) (q (q (w 0x1b7c41886b08513 0x118414480fb0b9a 0xff64058b53103e 0x9e4119855f1025) (w 0x48c3da840700f6 0xff44008741025a 0x2d4c40f855b0512 0x10b42f1414b8296)) (q (w 0xff626f84810513 0x2aaa144c42b0511 0x11845ad440386ee 0x79c100876e880f) (w 0x12141f381508857 0x11de23083e788ee 0xa2a2adc2630a99 0xcdc1c28389042a))))) (q (q (q (q (w 0x1b522b7c14b066a 0xb3432745718ada 0x187e1bc85e6859b 0x832358c33f0bcd) (w 0xb3c16647418c9a 0xb3e1ad8566859b 0x30a14fc039053d 0x4444ec40c38222)) (q (w 0xa2e0a5828a8acf 0x1b321c3c14b070d 0x52c49146cd8296 0x105e0a584168eb7) (w 0xda2380c14b0e01 0x52c42743698296 0xa6e0a5829a8f6b 0x27023e4c14b1379))) (q (q (w 0x52c4f347db8296 0xd460a583509003 0x24f2405c14b13a1 0x52c0a148138296) (w 0x460a580108287 0xb8a3cec14b0f39 0x52c00b42e38296 0x6e0a5801a802f)) (q (w 0xb221dbc14b076d 0x52c4cd42c98296 0x213e0a588fa903f 0x17d245dc14b1551) (w 0x52c44845f58296 0x23ee0a58aec9123 0x2ac2491c14b1361 0x52c4a3493d8296)))) (q (q (q (w 0x82c05f811a8297 0x251e149857c8237 0x1c9a4c8c86d02c9 0x266e436873903ea) (w 0x26c60fc82050ea5 0x1af24dec5f11001 0x172441749c18022 0x19be2fe866e93a3)) (q (w 0x2766008801b0d55 0x4400d80170d69 0x2aa61748b1893cf 0x2ac645782f115e1) (w 0x10ac3a981f50e89 0x270600b89c08857 0x16042994aed8036 0x1da43c94af1845a))) (q (q (w 0x14d23b4c2170426 0x2d4e1168b498b02 0x147e118851f0e01 0x2d861e7807b04f1) (w 0x2d8e1c388910745 0x2d96008801b0d19 0x223a5b3c8910755 0x384398488f83da)) (q (w 0x11845584b698f72 0x2dae32982109563 0x2db639c80e10f81 0x1cba242c3d90909) (w 0x2dbe494872501ca 0x9da08cc1190909 0x8c458042eb85d6 0x4542424b018b92)))))) (q (q (q (q (q (w 0x17241188942890b 0xe441c7828a9287 0x46e073811a8723 0x23f21aac5bb06a9) (w 0x196c00e4b7186ee 0x1d403e807b0e3a 0x2dce18083ae8e3b 0x27625b2c01716c9)) (q (w 0xe1414549d9802e 0x2dde17c83ae96eb 0x2de61d785bf0db9 0x159c5bdc2af04a1) (w 0x10941fa45678e8e 0x14145058a570202 0xecc268814901be 0x10960bd8b628203))) (q (q (w 0x6723a3c5bf0665 0xb9c04b4a57884a 0x295c0cd83a30842 0x59204bc425070e) (w 0xe1a212c075024a 0x2c541d68b6385ba 0x2dd61c48b74962b 0x1802561c3c71585)) (q (w 0x1a225bec0d301be 0x17c44274b7f8422 0x17c4174875a9703 0xa3e14782269707) (w 0xf1c1e2860116fd 0x243c1b089be96ff 0x1dfc47b87a0937f 0x2c9c2a64b858426)))) (q (q (q (w 0x1d7406d8742964f 0x20a40808480970f 0x40623089090d66 0x254617c89510add) (w 0x1c025c4c2930cdd 0x26b25c5c2f914da 0x2cac13b4b8d89a2 0xb1421c828b05c2)) (q (w 0x16fc19c853b0dba 0x1c8a170c33705fe 0x4943fb4b8f80d6 0x228c04b4b91823e) (w 0x152a04bc36f06e6 0x12fc36c43738b22 0x14543cc844f1147 0x155440d4b938a32))) (q (q (w 0x2e5e03a87f6972b 0xe8a23bc90908ed 0x106c2994b9983fa 0x2e6e2c3854a8837) (w 0x29f25cec8791249 0xa741d64b9f83aa 0x8fa5d0c1f50286 0x9dc14b8b270016)) (q (w 0x6a5d1c5b704ea 0x2e7a5d2c4bf0982 0xac42f24b9f89a6 0x27d625089f4974f) (w 0x2c7a451c4c11145 0x2ea61188ac513c6 0x270625f8ba51381 0x2e96145814b06e5))))) (q (q (q (q (w 0x542170c25b05c1 0x161c2a74bab80c6 0x2ebe12d8b26975b 0x241e2ef89071051) (w 0x11844344bb189a2 0x2ece485875290d3 0x15f23f8c3570fe1 0x10e459545898b12)) (q (w 0x27b64f687dc976b 0x21e623a887909f9 0x228c5dbc4550a35 0x2e4c27484ef0db2) (w 0x2ebc4ee8ba29727 0x24ac2e785b704b6 0x2ee60868b8c9747 0x2eee0fc83690759))) (q (q (w 0x2ef6109821504e5 0x164a11fca91047d 0x16942d689f1089e 0x2efe0e583ac93e3) (w 0x20145e0cadd0e75 0x2eb61e98bac9787 0x2d9a4b5c96b0d31 0xddc48c4b67870e)) (q (w 0x2f1e0bc819e978b 0xe9a0bbc1770369 0x79c3ad81b596c6 0x7d40da83ac96c7) (w 0x2f2602c8978836b 0x2b0a5cecb9d09f9 0x7341924ac38762 0x2b7a192c10709c2)))) (q (q (q (w 0x7d43b1453f8a7e 0x16962c385a49797 0x9da5e6c2ff0665 0x13f245cc8b91122) (w 0x262443b83e90d5e 0x26262688461121e 0x2ef24aec0cf12b9 0xa3c4164bcf85d2)) (q (w 0x2b7c3e3428f9292 0x2f4e2ae881a97a3 0xa5e54482970a65 0xa2a5eac2411759) (w 0xe443664bd7947a 0xc2e10e830a97b3 0x9ba25dc4bb0311 0xbe4585426f8572))) (q (q (w 0x1ef61da87bc9617 0x3a226dc46709b5 0xbdc06140e98416 0x2e061008b808187) (w 0x2e8208dc0e10235 0x13b45aa4ba18426 0x2c560f68b1496ab 0x159a5d4c5c91751)) (q (w 0x79c52b4005800a 0xec61d88b7e8acf 0x23c2061c4690185 0x12745aa4a5786c2) (w 0x25e0f3809696ab 0x2e7a192c0db0649 0x1bc34a4b7f820e 0x155e2ab8804973f))))))) (q (q (q (q (q (q (w 0x1e1a5edc5550e75 0x282455e82e10872 0x2f762b187b68f0f 0x20525efcbd30f6d) (w 0x18825f0c81b0aaa 0x5f40e1460d8c1a 0x2f9610f830e97c7 0x20145f3c555100d)) (q (w 0x2fae2aa875497d3 0x1eba5f6c563101d 0x1dc0b34bef8aaa 0x1cb406d874a82cf) (w 0x2fce072874e97e3 0x1f0a5fac1790335 0x2fac3ab4bf78aaa 0x2fe62b086a497d7))) (q (q (w 0x2fee2b2855f0f5d 0x201a5fec413079d 0x3ec170488d911a 0x30062ac880e97ff) (w 0x120237dc6fb0b59 0x15643e245418a82 0x30162ac87d69807 0x154e39d85530e79)) (q (w 0x3002603c55f0d49 0x157c39d4c018abe 0xb54595893c9813 0x1e4a141c2830b22) (w 0x158c40247938abe 0x1cb2595c7ad127b 0x21240a74c0b922a 0x208e411814e9093)))) (q (q (q (w 0xcda606c5910b55 0x2e210bc217042a 0xbbc19d4c0f85c6 0x2d162168b449823) (w 0x2f62609c5650f45 0x2940e34bd9842e 0x17436e44ef89de 0xaec1454c15975e)) (q (w 0x305e2c385e28577 0x25a260cc87b0a01 0xddc2c3854f0a76 0x20c426885e70bc6) (w 0xeec36e496990b2 0x18ac0ba46dd877e 0xbfc19d4175895e 0x18ae179830c895f))) (q (q (w 0x161c1bb87470aa1 0x121c2f185e707a6 0x5d22a8c83110b2 0x18fc24181a7031a) (w 0x190c12884690186 0xabc0318067067e 0xcac34a814f1566 0x18a4305883115fe)) (q (w 0x1ba436f86e70cd6 0xc8c3e682f10b9a 0x11a432140c3821a 0x9465ea85e282eb) (w 0x894241837d02e9 0xc8c3e68831158e 0x12c2434175821a 0x1a5617685aa855f))))) (q (q (q (q (w 0xece1d983b50901 0x178c37e842d1461 0x15944064a31890e 0xacc2f34bd58f5a) (w 0x28c65188c1b8bc6 0x43411282af02e9 0x76438941759062 0x30764c0874a855f)) (q (w 0x28c641888591461 0x120a4bbc10d12ed 0x1bf260fc4d908ce 0x23f208ac5f9022a) (w 0x2dca610c37d0486 0x1ec5cb4b738242 0x194e3298a38972f 0x2aca51ccb750d99))) (q (q (w 0xe92611c14f0cb2 0x21441864c2585d2 0x188c31088ab1062 0x309e08380d91572) (w 0xdfc08b892110a9 0x45c086872690ab 0x309e2708c269243 0x212627081cd1091)) (q (w 0x2152614c0d91565 0x20c4454485589c2 0xf861f08afe9153 0x1942615c0cf02a1) (w 0x111c2834c2d86f2 0x2e41518a74985f 0x27f609389fc94eb 0x43e37e810f0229)))) (q (q (q (w 0x163208ac07102c9 0xeaa618c5e30566 0x44458e4c338396 0x2c762af87548223) (w 0x2f3261ac5590e79 0x145a5e6c8b9070a 0x11a43864c3783e6 0x1c361c2897288d3)) (q (w 0x1aea4b9c25b1681 0x158c3d64b4180ea 0x30ee25b84c29873 0x6840cd84150a16) (w 0x7fc28b4c3d817a 0x122e24588c283ff 0x96c461c5650f65 0x72261fc12f0672))) (q (q (w 0x30fc5a784010876 0x127440484d70eea 0xce426484930932 0xcd417f83010b82) (w 0x219c51241c9825e 0x1f642b584030392 0x219e24f8a728393 0x72643381c91039)) (q (w 0x53a4fdc58f13f5 0x28820d6c1ad0366 0x20742e686e1107a 0x205a0d9c7ff0f22) (w 0x174261fc25b0ab2 0x4ec19a45d18b8e 0x179426b83770eea 0x2532620c56b144a)))))) (q (q (q (q (q (w 0xbe42b48c4110b2 0x124a620c7ff1012 0x30fc19d85c10952 0x15ac2f283770b96) (w 0x135c3ba813b0992 0x173436f8859144a 0x7240d988c31012 0x210a461c7d90ffe)) (q (w 0x15a409d877503aa 0x310e2b48842987f 0xbfc45d83570c5d 0x1dd4390838b066a) (w 0x30fc62181d503be 0x22ee3e380e10f36 0x4ec24c85c11401 0x22ec26484d70eea))) (q (q (w 0x8842a288169177 0x1b041c583390482 0x15b42b58569129a 0x239c23a454587a6) (w 0x1dd409d85448d83 0x29aa2a2cc4309ae 0x19f4171843b0862 0xbfc110805f169e)) (q (w 0xe2c50083390602 0x77c3ba87210276 0x22ec2a281cb03aa 0x53a110c81d0f36) (w 0x230c110454581c2 0x1cfc0d988091882 0x6ce3ec87ff0392 0x1e020e4c361123d)))) (q (q (q (w 0x103c2be42218486 0x1c862f88aa88cfb 0xf8a3bac4bd0035 0x124e249849509e6) (w 0x163c24789b312f1 0x13ce2a5854d066e 0x9921aac5b506a9 0x17e2a5854900be)) (q (w 0x39418688730bc1 0x1384547478186c2 0x22ee1b3881e8f37 0x230e4f587db0286) (w 0x11de313869708ed 0x189e07288ad121d 0x1fea456c2bd139d 0x304c3e548e78abe))) (q (q (w 0x21260838848929b 0x1eac3fd85611005 0x2a3e2b287aa939f 0x1142554c0691675) (w 0xb44138445189d6 0x2d3e1bf88fc9677 0x125c24a84b909ed 0x55401284788973)) (q (w 0x21dc35b862901be 0xd846144c3f8d5e 0x2b460948ad09853 0x2eb62f18bad0901) (w 0x1242185c35f0615 0xef424845c18b82 0x2040b244918776 0x229645289dc9883))))) (q (q (q (q (w 0x97c36682c512e1 0x17b442746cd84fe 0x8ac138497183f2 0x8041b483a69887) (w 0x311e4888ba2988b 0xf82390c1f50e41 0x1ec36e43e185e2 0x2dcc12d82750e52)) (q (w 0x2d0603d8b408e53 0x312610a82190a99 0x86410a8015164d 0x35c0738008964f) (w 0x35c5af400985e2 0x35c232847496bf 0x313621883e29897 0x1dec627c2e904e5))) (q (q (w 0x314610a82130aba 0x86610c821310e9 0x21d62e686050dc1 0x296a629c4150a29) (w 0x296e109872b01e6 0x230624e81291181 0x315606980df0bfd 0x1a9262bc06f1679)) (q (w 0x28c1b44c598ac6 0xe9c1a883ac98b7 0x317e5c5894298bb 0x318607680f50d4d) (w 0x318e090812b0d4d 0x319603a807b0d4d 0x27ea313c3610c4d 0x10d405b4c6787b6)))) (q (q (q (w 0x2b8221ac1fd017a 0x11144bf4c6989e2 0xbfc14544cf899e 0x11c0a9497f8ade) (w 0xf6c4d44c6b80c6 0x3641b083129353 0x62625b818898db 0x2b82637c35b0441)) (q (w 0x127c3724c7189ce 0x8ee415823a8dcb 0x1034415c87b0a0d 0x31ce2e687ca90f7) (w 0x2bb263ac4d1123d 0x31de2598433082a 0xe4a163c2c70155 0xb141454c79868e))) (q (q (w 0x4e4099849098f7 0x11545764133943e 0x270428a4491889e 0x28324e0c9c50f32) (w 0x17145fb4a0d86fe 0x1f2a576c9a30f8a 0xa9463d4bf79806 0x31ee1a385ad0b56)) (q (w 0x164e2d182d90b25 0x277a157c45b055d 0xeac1ab837711e2 0x1abc37d49df875a) (w 0x11c442688770aee 0x25142ba46fb878a 0x127c3b2872f03e2 0x118453187bf09ae)))))))) (q (q (q (q (q (q (q (w 0x161c4ef81cb0df6 0x16dc3e18a9b078a 0x175417485cf0bb2 0x295434746fb8bda) (w 0x173c2db8a9a928b 0x297e2308a5e94ab 0xea241fc83f09f9 0xdf43374c7d86d2)) (q (w 0x164c2d64c7f86f2 0x32062f68a548b27 0x1d940e584d714c5 0x1d342c3875b13be) (w 0x15543e286fb1902 0xba43bf85d90f86 0x31d237dc7cb0bda 0x164420b47c586ae))) (q (q (w 0x179a640c36906e2 0x5f40e246eb8dd6 0x1f6c16c83689907 0x321e3ad81e7190b) (w 0x1bec3e585d90c8d 0x134408686ea8df7 0x2e8c49586469913 0x2bb42f780c10f72)) (q (w 0x1f2c37d87c108f6 0x1bec3c887c08c8f 0xabc3f24aed8f96 0x1d344948c7b021a) (w 0x2c645c183ab0f72 0x181c3d181b505d2 0x2b74397877f0d26 0x191c270876503ea)))) (q (q (q (w 0x1f2c2f78aed0f7e 0x2e7a0dac6fb0f82 0x215a157c99d12c2 0x6d2323cb9f12c2) (w 0x1bec3e085ef1256 0xe1425741b58f96 0x1a4e18180cc895f 0x141a4b0c57f14dd)) (q (w 0x4ec24c48239046 0xb1e21f82c6933b 0x1e8c2b286fb0f81 0x110c415443f80fa) (w 0x316c0e246fb8f82 0x8cc09941c58746 0x12a460187350552 0x234268859f0f7e))) (q (q (w 0x17d40e28387072e 0xb9c3e085cb0efe 0x173437386b309fa 0x77c38981d50eca) (w 0x12dc37d81cb0e5e 0x31dc26284150986 0x71660987c10886 0x20a4016804901d1)) (q (w 0x20c423a84710902 0x13f435786ad10ee 0x1b72074c46109a2 0x7dc3d188d116e6) (w 0x117460183df0aca 0x3a43df812f0932 0x1f0463b84430efe 0xe5e20a81470316))))) (q (q (q (q (w 0x3ac06683030515 0x1dfc1e786bd16a6 0xc0e1ab86e2819b 0x2b8406680f1187a) (w 0x2cc05a80a10f46 0x117439a843f0aca 0x12dc0e181c10586 0x3a43df812918ee)) (q (w 0x1d940f1818b028e 0x1ee43e08443120a 0x130c20084b5072e 0x28626281c5082a) (w 0xeac1a38b5306e9 0x1e8c17483ad1592 0x1ee41c581c28167 0x3ec083810d0eca))) (q (q (w 0x2dbc0ec806b135e 0x12dc3a680b30e5e 0x1cd42b28491097e 0x142c286841518ee) (w 0x28422d87130a1e 0x2bea05ac7bf08c2 0x1cba066c0fb03b2 0x2b843a680cd0166)) (q (w 0x1cd42b284911382 0x143c22d8713016a 0x31dc050850d0a16 0x88419540a1882a) (w 0x140a059c5b108ca 0x2840da40b589ae 0x33612d84f28143 0xb5c0f880a314e9)))) (q (q (q (w 0x71626b8af681d3 0x29e21bac3f71139 0xf0c238439785da 0x117661885e6887f) (w 0x124626a844509f9 0x12d628c80a10a29 0x140e06f87bd08e1 0x14361808135066d)) (q (w 0x2d42287c46116fd 0x2bd228cc2ed0be2 0x1ac41c145f589ae 0x19dc2f385e30566) (w 0x77c57446778c9a 0xb0e16180aa8df7 0xf3a389c1ed15d5 0xaea01dc03b083a))) (q (q (w 0x2e6a14cc3470532 0x15c0df42bb8482 0x107617f817b0676 0x2d32415c95902a1) (w 0x179c22e86b10566 0xbaa358c4d90fc6 0x40c2fc42eb80fa 0x148454b40fd81fa)) (q (w 0xb1419d47e38b92 0xc6a19dc25f136e 0xc821a3c2f9068e 0x172406383470192) (w 0x32609a8978818f 0xd3c45380c50641 0x148406385c30696 0xc7a063c5c905f2)))))) (q (q (q (q (q (w 0x8dc29982a5163e 0x148412f828b068f 0x31c00c85c905f2 0xbe406283368697) (w 0xa9418f40c58696 0xd3e2e482370a66 0xd3c14580c90675 0x15342a58439018a)) (q (w 0x4c00c80c70696 0x27ba062c2f90a42 0x31e2e48239163e 0xc7c145846f13e5) (w 0x25e458f85810802 0x172400582390a66 0x26dc10a82630776 0xbe4290854b0a92))) (q (q (w 0x14841a340c9818a 0x153219dc5c905f2 0xbe429082631366 0xd2e2b287f6868f) (w 0xee429885951222 0x14841a386dd0d1a 0x31c06480c50b92 0x275a063c2f90a42)) (q (w 0x24443d08aab168e 0x3124299859507a6 0x31c10982150f16 0xbe429080c90b0e) (w 0x172454b40c78b92 0xd1e1a5868c8193 0x421a5c3df0ab5 0xd3e1dc83cd0b1e)))) (q (q (q (w 0x8e42ca8911068d 0x17ec1a785370a62 0x312412f833b0516 0xbe42a68abd0a92) (w 0x31c1a580c50b92 0x17ec5eb425f8a42 0x8e429b83cd0022 0x172417c833b0776)) (q (w 0xf6c290834b018a 0x2b9a062c0c704be 0x31400782130432 0x252a062c5c90a42) (w 0x31e2e48b750e02 0x14e212fc13d13d1 0x23343a8433b8076 0xd3e2308626868f))) (q (q (w 0xd421e6c4630ca9 0xcfc5c4440185fe 0x1146103845088df 0x13d22adc0d91645) (w 0xe8a1fdc3f707f6 0x49408a44f583da 0x49622d81fe822b 0x7fe1948b7b0655)) (q (w 0x22841d783e30929 0x140e2818478892b 0x318a2cac2b30bc5 0x7cc27745c3825e) (w 0x31e1c480c683e7 0x2c4214cc29918f5 0x15a423744ef8256 0x194e2b5865288df))))) (q (q (q (q (w 0x133a32ac5f11185 0xecc37e44cf87aa 0xa0e13f82828dbb 0x22087c3b3021d) (w 0xed405940098416 0xece51286768167 0xe145ba88911635 0x19de5e7825b12e6)) (q (w 0x1bf61168b6116a5 0x22762b68bd10fb1 0x8c4530814b189d 0x1a22064c5210192) (w 0x1b841bb80fb1822 0x11842e68aab13ae 0xda40c1870c9187 0x10ac28b41838bae))) (q (q (w 0x17a2ebc4f90be2 0xae62d3854b0572 0x8c4472895d0a69 0x1c341ab88d68e1b) (w 0x15042f1470d9286 0x23362ac87568a83 0x15c62b887410d11 0x172458082310835)) (q (w 0x161c461441b8a42 0x1d0655e8a0907a6 0xfd456188af117d 0xff426c8741113a) (w 0x16bc2308bad1666 0x20c4370833105ea 0x10c2e686df10b2 0xbd6005841b04ba)))) (q (q (q (w 0x19322d7c47b0f0d 0x83455f8bad09b2 0x230e344883110b2 0x173437086df1666) (w 0xbd42d787cd0fb2 0x148c00a853d08c2 0x227446142f584ba 0x173437086df1666)) (q (w 0x16be3e6853d08c2 0x2ac400283b1117d 0xc8c3e682f10c8a 0x1734374866b0dc2) (w 0x148c2d743b188c2 0xbc4005841b04ba 0x11c217ac2f50646 0x1ee417b85af9586))) (q (q (w 0x19342b8820d0e82 0x21645d68abf09b2 0x1b7c43b8b331062 0x1f1c3dd85cd0dc2) (w 0x118412e841b05ea 0x148c021800b0a7a 0x1e8c5e58654841b 0x15c417885650ec6)) (q (w 0x5429e8bad09b2 0xff43708b330a46 0x173436f883110b2 0x83455d885f08c2) (w 0x2df44c8872c85eb 0x1d063d980cf07ea 0x15943a084d90181 0x1b84599804309f2))))))) (q (q (q (q (q (q (w 0x1b7c418885907fa 0x2aec42f84610b9a 0x83417a805100b6 0x1734370887708ea) (w 0x3143d1405b88c2 0x222a17ac5650f4a 0x28641fa474188c2 0x117434484d90612)) (q (w 0xcc445786d10422 0xff402d82f50e82 0x20f4599883110b2 0x11842e686e10dbe) (w 0x83429180430a7a 0x8363908bfa80b7 0x1d5439d81e90849 0x22fc07180df019e))) (q (q (w 0x1c5c17b8ac30bf2 0x1f9c3438571041a 0x10c29e855f1022 0x13641fe86e11666) (w 0x20c45d684e10e1e 0x11842e686df10b2 0x16e02d8bfb04ba 0x120405f84d90b5d)) (q (w 0x157c408846113ae 0x7a61f28470817f 0xff43708877017e 0x173436f883110b2) (w 0x2b4c2be40bf88c2 0x83645786c70bb6 0x1b8c2f98293098d 0x20f407180d50bb6)))) (q (q (q (w 0x215a06ac5cd0dc2 0x136422e40e390ee 0x38a17bc6d107ea 0x2fe2e686e1017e) (w 0x4644eb8bff0e2d 0x1b7c41880bf07b2 0x11ec5fd87930b9a 0xc2437140bf88c2)) (q (w 0x59403d841b0f72 0x1cc40f78475019e 0x16c23d8baf0ece 0x275c07d88770a42) (w 0xff424084d90ae2 0x1b7c59988591062 0x148c29e85cd0dc2 0x1d2a071c461017e))) (q (q (w 0xbd43d289991702 0x159405f80e30ef6 0x11841ec8119090a 0x173436f8831000e) (w 0x42c1ec89d6800f 0x2ebc3ec4007800e 0x2df417b40e38f66 0x38417a8baf0f9a)) (q (w 0x14f423d80e30e82 0x20c41fe85650a42 0x2ccc23086df10b2 0x2aba071c5cd0dc2) (w 0x16c23080e303d2 0x1b8443b8007017e 0x38e2e686df1062 0xbd45d780c90f71))))) (q (q (q (q (w 0x148c23d8741041a 0x2ccc41e820b0a42 0x1d92085c5cd0dc2 0x354106874d1706) (w 0x3241748bbd0e82 0x2ccc41e820b0a46 0x42c42f85cd0dc2 0x16c05f800701c6)) (q (w 0x83432a87a283d3 0x7a43bd87630e82 0x2ccc085885f1336 0x148c02d84f90aca) (w 0x1b8441e820b000e 0x1e05f80e30b9a 0x196c0fd84250d69 0x300c00f87570e7a))) (q (q (w 0x180406780d516fa 0x143b987410762 0x1594341885f0232 0x1ba4335855f1802) (w 0x2ccc3f582f70c8a 0x21641fe88170dc2 0x11842e686df1062 0x2e0202dc559000e)) (q (w 0x300c4cc87570f2e 0x21dc02d8c050e1a 0x1734370883d0d06 0x1c2ac84611802) (w 0x16e0708740800f 0xd7c2ee829111e9 0x1b8441e86e90c16 0x54c0848b7c817f)))) (q (q (q (w 0x2df414240d582aa 0x35403380630c02 0x38e5ba833281ab 0x42e0a3885f1335) (w 0xca20a9c36110c1 0xc5a0f4c341067e 0x2ff415c41ef81ea 0x2a7429082390462)) (q (w 0x542106c5c914de 0x270a032c06501be 0x178a142c4ed18a6 0x1732184c429084e) (w 0x2bc414540bf817e 0x194a1d8c5bf05fe 0x78c5f143d9867e 0x106e2e289a287fb))) (q (q (w 0x10960be84bf0979 0x2cba213c5430bc5 0x17b43ed448187d2 0x131e1c588de890b) (w 0x1abc47183e909fd 0x134434788771062 0xfac43e88e289b3 0x118426c847107ca)) (q (w 0x17b447c43e589a2 0x108621080b889b3 0x4522b8c5b11695 0x16e458941eb83d6) (w 0x118c2328ac28b5f 0xcda300c47908ea 0x96c5e6464585f2 0x2dd44488c428da3)))))) (q (q (q (q (q (w 0x1bc412470d870a 0x1d062688c1a8e43 0x267a0dac5cb0369 0x135c4ca47938b8a) (w 0x21862308470904b 0x28aa06ac0d507e9 0x6d463946c78d8e 0x6d460c87ca90fb)) (q (w 0x11bc2ef489189a2 0x1d042f3889d8bb6 0x13440ed86df10b2 0x224443e86e1107a) (w 0x22460da894c90fb 0x1f040da80070f95 0xf7c5bc487d90fa 0x143454886bd027a))) (q (q (w 0x21f43df825b05d2 0x1f2c19182f48d7b 0x158435e87c3036a 0x6d43e586bd0f46) (w 0xc8c17a86068d7b 0x181e0da87cb04d6 0x1f2c3c282330e69 0x1af43978729036a)) (q (w 0x1af630387a30efe 0xebc36683b10e69 0x181c3d186bd0e16 0xebe0da87cb0efe) (w 0x2fda0b3c0f102cd 0x13f21d7c3af036a 0x41c24343b1881a 0x181e0c88478881b)))) (q (q (q (w 0x20f443b887b0786 0x11e463f89d28d7b 0x1d7c20781db0b62 0xebc3dc87c710f6) (w 0x20f443b81b50f96 0x6341e646cd8526 0x10a41be889d1126 0x187c2f185e709fa)) (q (w 0x1eec3e38c190762 0x1b9c35986df10b2 0x1b8441e85db0526 0xebc3dc86e30b9a) (w 0x181a0c6c1b50f96 0x227444f887b081e 0x21dc3dd87c706fa 0x1b8441e85db0526))) (q (q (w 0xebc3dc86e30b9a 0x135426681b50f96 0x157c229418d831a 0x1acc24887bb0f8e) (w 0x20f42ed82930dce 0x1f2c37185cd0dc2 0x1bf42b3440f836a 0x1cbc3a680cf0812)) (q (w 0x1b3435e87c308f2 0x2842078a690786 0x22443bf82e90b4e 0xd5c43b86e90cd6) (w 0x1b8441e85db0aee 0x1ee441d87650dc6 0x173436f8859075e 0x161c0da87cb0f82))))) (q (q (q (q (w 0x1b7c42c87f31556 0x6d43e587c10b9a 0x1efa050c7c1031a 0x6d43e5849d000e) (w 0x144134418d8142 0x13b457b8764881f 0x93c34244298f7e 0x137423883c31586)) (q (w 0x179415885b109c6 0x257c4ff8a170bce 0x1b7c335887710b2 0xdfc2e686e90dc2) (w 0xebc3dc87bb0f8e 0x2eaa127c1b50f96 0x137630082b18212 0x1f6a201c5870805))) (q (q (w 0x1d940fa86e306ae 0x2842f8877f049e 0x10a2127c1b50f96 0x13241d787b9000e) (w 0x1f2c2f8818d096a 0x28427c88b3036a 0x2d5a050c24f0e5e 0x3b4353418d8876)) (q (w 0x185c546885d15d6 0x1cdc38c84a30eda 0x72c0ed81dd03a2 0x1d442e586b30a02) (w 0x3b456d41b58ff2 0x22ec1d5424f85fa 0x200a1d7c5ed074e 0x16144ca44298abe)))) (q (q (q (w 0x22d40e58377096b 0x1e2c6128897162a 0x7b43be88b48acf 0x181e2b383570396) (w 0xdb4174851f082d 0x1c0430383ab058a 0xb16174878b0ace 0xb1616285ed0851)) (q (w 0x196c1188c6504f1 0xb1617482c50ff6 0x282214c0e515dd 0x8dc18b451f8e02) (w 0x159e1c683870e02 0x1802303c8891059 0xe341b446bd8922 0xc5e18b80a08d9b))) (q (q (w 0xa4c0c98027010d 0x21e4c98750804f 0xd8447941938eda 0x56c0af89508dfb) (w 0x57e2f688010b8e 0xc82380cc850eb5 0xe741d08adb02ae 0x11ba0abc5d105f2)) (q (w 0x1bac2ed85df0e82 0x26b408086f70e06 0x150c59f410189a2 0x21dc35785f48a87) (w 0x1bae070862e8ba3 0xa5a385c0e11771 0x19642ad42978b2e 0x21cc569465982a6)))))))))) (q (q (q (q (q (q (w 0x149432b47298616 0x3844d645258f02 0x1cbe2d8896c8caf 0x25b431185b11101) (w 0x297a2a2c0e10a8a 0x124470473589a2 0x26541af835b0566 0x298c53e80d701ce)) (q (w 0x134439a897518ea 0x13a4212474d88c2 0x2b5c3328826884b 0x10a41b088d289d3) (w 0x102c0848a4a8853 0x5542328463004a 0x1f3c280814f0a0e 0x18a40ed80db08ea))) (q (q (w 0x1acc37088770dd2 0x1b8a012c5cd0dce 0x10f40df466586c2 0x1a451147658386) (w 0x1d4438c85cd01b6 0x38449d40698f56 0x1dfe07081548efb 0x28fa3c2c0070ea1)) (q (w 0xd8461347a3800e 0x1eee14486528f73 0xe8a3dfc92d159d 0xe2c0938bd905ca) (w 0x60618081808f83 0xd7c2ee82910625 0x9f433a83828523 0x19d642c8b248bbb)))) (q (q (q (w 0x215a3e1c05d038d 0x26fc3a547c781c2 0x200621c88868f97 0x1d3a437c86f090d) (w 0x293a439c9bf1246 0xe244ea487d86ae 0x220652280a08713 0x24f20c4c1890335)) (q (w 0x16ec06648898bb2 0x245c53980cd8b6e 0x22263e988890f5a 0xa6a448ca590141) (w 0xa6e44383f7089e 0x27342f585d90a92 0x2602443c9a30b6e 0x17645c080a11332))) (q (q (w 0x225e2f58911001e 0xa6e2f588010535 0x200626084bf0021 0x225e2ec88971499) (w 0x15dc44ec2ed0b59 0x132428b88010f96 0x20ac41481cb08b6 0x1a3c3148831029e)) (q (w 0x38420384610d32 0x311c3d7872d0f56 0x2734443849b0b1e 0x176448880a115ba) (w 0x225c00580fb0bd6 0x2b743c881408f97 0x506005800d0f96 0xa6a3bac50b0ee9))))) (q (q (q (q (w 0x11543ba405d80ba 0x17ac2db85ce8537 0x6dc14d47759112 0xeac35584c90b5a) (w 0x9742c786570aee 0x15242a689bf05d2 0x16d42dc874f0f4a 0x268c380856300ba)) (q (w 0x24440fa80a1139a 0x1f4409f84610eea 0x17ac3c1814101f6 0x1cc42ec87d51112) (w 0x2b7444485eb1662 0x21243b8413f9112 0x38423085631302 0x1d8c192874a836f))) (q (q (w 0x4da0dbcb81036e 0x302c0db813118b2 0x4c44c287aa8263 0x3054593854d04c6) (w 0x268c02e849b0b6e 0x24440508add139a 0x17ac2ec8141027e 0x28040db405d9112)) (q (w 0xb844c289a30b76 0x1744e6849b042e 0x22242f589110142 0x176456e89150bb2) (w 0x251420341319112 0x1eac39687af01c2 0x221c1bb85870262 0x16ec17089e9066a)))) (q (q (q (w 0x27344d182170936 0x28402e8add0bb2 0x17644485eb1222 0x1d3c22d81d90e29) (w 0xeac1d68c810532 0x652098c7830396 0x248c25e874f02e2 0x142c284828313b2)) (q (w 0xba43c1844f08aa 0x16442bb8872826f 0x4fe3c185ab0b5a 0x4fc2888b17026d) (w 0x1a6431882e90262 0x16e43e88461080e 0x27344d187910b6a 0x2845b485630f4a))) (q (q (w 0x1740a385d90faa 0x17ac48888890bd6 0x2b7439841319112 0x176444805d0262) (w 0x4c623084d11739 0x1d3a09bc5d91499 0x16443e88bbb1216 0x296452a849f0142)) (q (w 0x1cc42f685d505d2 0x4dc3d2878300ba 0x1d3c1ab8b62827f 0x17d456785df0ece) (w 0x21dc34b86af0dee 0x2841e280e108f2 0x1f543c185ed14b2 0x4fc09b87a50bb2)))))) (q (w 0x3342ea413780ba 0x172066c1370b9e 0x123437f413f9266 0x242c59284610eaa) (w 0x4fc26389710326 0x4dc48880a10bb2 0x16dc54d85870b76 0x9fcb2700ba))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,15100485719),(4,6287759921559154501413065342492678),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,36573917189971610389684249),(19,1207024627612819469),(29,1613965),(31,13691822229),(43,113260906021007),(45,66526292385817),(46,136904700592182),(47,8781690634856698331304),(50,1261030437330010117),(52,529889117454599307952109387801),(67,7895909078421643632671),(75,6678482552090996744340),(80,1474612),(84,571993285661066193087746924678),(89,6287809445507697159080203708973060),(90,436893148011298847),(95,66524144902189),(96,6308945975),(97,299612320325443395514253123604),(98,127008962437301),(99,1031429330310701218),(100,127008962420905),(101,604183051228526065756054724763),(102,1153058409308037174),(106,5679337159514505195038023350485017),(113,824256599887757474),(116,62871669742819338093822097),(126,14647012049144898576388),(128,262472607989607468430249893910),(133,725163659089338423),(135,14648255077280829923332),(136,14647106643980540108804),(138,5903674260050381250695),(140,1540278906819895303),(141,1992487067235100303366),(146,9445746397716004708497),(152,55531847475280),(153,69823657410009289765150852),(155,136904701296694),(159,9445854496752183984182),(161,9445746372424016085151),(162,7896021713497137275014),(165,1040433780048076967),(169,1387137825643929625),(171,9187451426844330696857),(175,9187455930443958075545),(179,65287897924442826694860933),(186,1022569303526504009374862876676),(187,389329884951174371177438964367626783047694),(192,66196437080656958865965203),(193,8080516178032094101661),(196,4482878044082744748514611005898892),(198,15436669071),(199,11363649242107861958661),(214,10330604557878645956628),(217,7181353014),(218,1062220261448776395947502190678),(226,66526963490847),(228,436900844458475549),(244,1396149423549374486),(245,716156463324733575),(247,846776246755074181),(249,8301967182756440096913),(255,767611684168060962188527058950),(260,28317776298909169624835092882556359134184931999748),(261,548888),(262,8781713155606768435381),(263,218259904036963),(264,224307217989731),(267,12282257558),(268,134155788198051),(272,2150098843603716459575852614696964),(274,15237433991081509568534),(275,10773348923201055662084),(282,99517413433477),(285,445709195115306919975552450692),(286,1026915284316102788),(287,68915413338628502156787877),(294,56628540252207),(295,1121499673456222355),(296,1720502057557352487),(303,1040449723704950919),(306,819750800968704134),(307,1035923583082487942),(308,1035927981531652230),(311,126455716831369),(318,1769972931565568044),(322,77379554463065167250063519),(324,25636233287),(325,102266259734690),(327,762659319474222659128772468740),(328,1711537186748604436),(331,73753293571608184385577128),(335,98967322140813),(336,130855843766437),(343,3209981189346902089748),(344,1261038133911388167),(347,126941269622481847775969294),(348,71939794170728999500038312),(349,127008760520743),(353,927846537203146886),(354,963869837402251350),(355,131402243891334),(356,1153021021282099345),(358,14610298719827592028177),(359,169328750534692),(362,127005338443912),(365,7674633752569565028492),(369,102266460979345),(373,92919873872017),(378,8523427178735578038324),(379,1010274528383812660026277462082),(385,1548409),(386,436879403981725721),(388,25636249679),(389,1387137825644060713),(395,103365100077108),(400,104465887043734),(402,47830836420633),(408,8120721461),(413,9003074083391569952909),(418,15237289861050295271450),(419,963856087936049202),(421,1040455773166428295),(423,47832312987677),(424,105015844151461),(425,1099002567986733211),(426,9039760383413524357277),(430,25501851677),(436,103915527094429),(441,127008761045158),(442,123160269267102),(451,105014904504479),(452,127005875388591),(456,860288145685758111),(459,1153025970829238417),(471,1121500772967923872),(472,1711561378957606989),(473,7748113228526032729154045805510686),(475,1013429776952918153),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(485,186923754921989),(486,229254483370010),(487,13691822212),(488,15302434948),(492,33551454981412405991817260),(494,8191327264457945718919),(496,26296424243129542303227924),(497,126457663250566),(498,6510272544),(499,846853755896435891037435772948),(506,15053020595190753755202),(508,923326993851793540),(509,123160269340877),(510,67103463518287554891948182),(511,932334193106534532),(512,860288146155643045),(513,16040583289),(514,986377388634980484),(515,186923755429908),(518,12617996332615759814681),(519,1035927981531652233),(520,105009870782496),(523,1153052361792815276),(525,16711983329),(526,4178646852091206847815849136537744),(528,66800826302577616448790670),(530,9224385467181551575197),(531,1720431688813174823),(532,3691421725),(533,88517128732700),(538,7637744766371566289032),(539,67707815860248455519887510),(543,22817685581),(544,1040449725315408017),(552,9445746394417134690449),(553,269902968788186869195566759980),(558,1720576275129286734),(564,1540282755445891091),(567,4021673968383801278492),(569,423386198426812436),(571,1932092070575652884),(576,193520556761159),(578,1121499672181211295),(581,977399330800853158),(584,23623114831),(585,69521204589670399349014662),(586,534855084482648918173072826518),(598,186923352809492),(599,102816619479190),(600,1932095923296026650),(602,963857188185948192),(604,67707815860246259181011094),(605,1004404982089474194),(610,15034196124),(611,100617260621977),(613,436899197472735254),(615,436896997912608790),(620,136904231796888),(621,1540281106178498585),(622,102769025321349202344878100),(628,423368605099614233),(631,7969961814378463568007),(633,8523413694878892572838),(634,855787295105867929),(641,102762605728309663215329286),(646,118209782268051),(647,53332152672281),(652,130857723240593),(655,103915527094324),(658,30528402481542593083842580),(663,7969754636150751002757),(666,129757741613220),(669,130857387319462),(671,15385048473319053369383),(672,14094852760017815920722),(673,846784538363160590171068751897),(674,238710573607624726),(675,131404995559591),(680,124830114095222513684111382),(681,1035953268822319128),(683,1026943867255783465),(685,10330415388002196004872),(691,8449469072804477657236),(695,100617260728470),(696,11437445242095434915881),(697,210013633912911),(698,436893148883689497),(702,1639370194458083372),(706,117658348167263),(708,32947139744644019507281964),(710,1648378493358686254),(713,1153051262415667406),(714,210013029654575),(722,140753327489135),(727,116010624778388),(729,235302065684530),(736,999917878962077875),(737,824242854582845526),(744,187473242349593),(745,972885831676248197),(747,8302034753246812422172),(748,2040037),(750,32038858770779428822024222),(761,1751936540138848260),(762,193520556302361),(763,1769950938648330244),(764,1787965337157812228),(765,9003029041897000100018),(766,1751958533056086060),(767,1823994134176776196),(768,1531282152656896006),(769,7748447747163028619411),(770,3416172),(771,544968543952085017),(772,3514653),(773,3547445),(774,1265541735216627734),(775,14315015698960621871108),(777,3547409),(778,14352044320389790793794),(779,7969808679346279424133),(780,1396149423549374502),(782,3252503),(783,210013029621815),(786,3449113),(787,45083533918237),(788,3547417),(789,1387141674538803220),(791,4026966036),(792,3547421),(793,3514655),(794,3318049),(796,3219749),(797,3252517),(798,3186983),(800,3252519),(801,252559716987521837668862312452),(802,100617462005910),(803,391843406902665236),(804,3481897),(805,14794766178158820032578),(806,14942340130748496445506),(807,1783483730447679532),(808,1819512527466643500),(809,4095636594410358423596),(810,1013409432833622175),(811,423386197285609494),(812,1955580067739177459720),(813,1031423831812808851),(815,51177427936563469212387987541813526534),(816,972895731105652759),(818,8120606749),(821,3547447),(822,436900845062430745),(823,32038784983802034472189980),(826,227056533905495),(827,127005875413161),(828,3350847),(829,7564052382712339865754),(830,1639370194458026028),(831,53332152991764),(832,3514697),(833,15436415097),(834,274854729019115366590001463342),(835,14610298737421724516418),(836,229254751731762),(837,237501088940082),(838,756685010740740136),(840,18858262548),(841,7748474768760792842387),(842,140753461969041),(843,3514709),(845,459420494144782389),(847,125355601207437),(848,26297162157928486757777439),(850,1026900988382969956),(851,963850593599782998),(853,819735405523927094),(856,945818230311795984132890665004),(857,3514721),(858,1035908187637710950),(860,684627416702812184),(861,1008886589873487968),(862,12988039110045456302086),(863,1026940575633997924),(864,1531393202123612180),(867,1837677561887948844),(870,860291443549528221),(872,127005875314824),(873,972865490711134341),(874,227055728476210),(875,73752887527039391577047177),(876,1117012568181407864),(877,9150409303414520447096),(878,14648255077280829849604),(881,991292),(882,136903627546777),(885,4026966041),(886,47832447229983),(888,62870636653085369849487502),(889,1031423831812767891),(893,1261061223655587857),(894,436893147877081117),(896,1153010575787417757),(900,711654512695975969),(901,436896996302168089),(902,57732960156129128151580805),(903,125354929758238),(905,74961665921309772411486356),(907,125356540370998),(910,6678482547141717557264),(912,3579091711206761898004),(916,29140413947945),(919,229701174859841556),(921,1540287703248683030),(922,53332152680468),(928,210013231177775),(931,124807321936038),(934,3911146640623465308192),(941,1153018272503029917),(943,27985068109),(944,711649014467035166),(946,7637807818416556556438),(948,99516742271076),(949,968358042658701342),(956,7969961813278951940243),(958,207261498900505),(959,1261037034869563400),(960,59377185079325),(962,1013427574372507676),(963,8523427204028507168930),(964,53330005188625),(966,125359358943328),(968,16711950551),(969,136904567431383),(970,126458870571104),(972,9445746397714998100125),(973,188022327271455),(974,9445579743085422968977),(975,6288235297788053268561628361850898),(977,8302016735549635264633),(980,1098981675319574661),(986,68009604521225754697244822),(988,391842306719981593),(989,115456511409787648252166188),(990,3911083585281550499844),(991,22884556829),(992,8523242539399811162265),(993,67102725648525156399825031),(994,103910359097376),(995,186922815627289),(996,9445557221238995419293),(998,1491011),(999,186921540362265),(1005,1153024869572804767),(1008,999917878961578119),(1009,127008962420909),(1010,306262368525139988),(1012,306262368525123592),(1014,14647012062339038109700),(1015,983018085378861543177427558404),(1016,96767761178685),(1017,210013231210558),(1019,1116972980930379896),(1029,1153024870982107296),(1033,1153024869572796561),(1036,15237433991081509568537),(1039,12483698850),(1040,1540287703718486098),(1041,3579028655863706599444),(1042,53330474958879),(1043,210013029589023),(1044,188022797295638),(1045,10330933365181262250004),(1046,1387141674270367769),(1047,1098977826827378841),(1048,3383639),(1049,3383607),(1050,2547993),(1051,1265545583842967574),(1052,2287643992258695602198),(1053,210013230915615),(1054,3416445),(1055,53332622835772),(1056,59380138229840),(1057,59380138229792),(1058,454916894987231264),(1059,33551491928950896100589612),(1061,423372453524684838),(1062,7248584786),(1063,1153022120793735325),(1064,1540282755446104086),(1065,1396149973036736534),(1066,391851654179627039),(1067,22817726484),(1068,3383679),(1069,6308741180),(1070,689133764974657566),(1071,5838921759),(1072,22817726532),(1073,7969817696441138839687),(1074,972864940955320456),(1075,16711868569),(1076,56631627595863),(1077,1116981226327769118),(1078,88520954478622),(1079,3579091736498079531030),(1080,3137889),(1082,991340),(1083,3416405),(1084,436900846405025812),(1085,1711434385364459552),(1086,103910358646815),(1087,3579091736498885148704),(1088,15301247017),(1089,3449173),(1090,436893148883714068),(1093,8120844308),(1094,1035953273654157408),(1095,88520953937948),(1096,2039860),(1097,262470492037476332793191841836),(1098,544965795038658580),(1100,67101249760377172994998414),(1101,1387138925356941332),(1102,140753327751313),(1103,262470492037476332793527459884),(1104,968374537145360519),(1105,9150598491985956544632),(1106,8523220012055154204807),(1107,1098981675453816980),(1108,1860043276791570457),(1109,3416373),(1110,140749233774752),(1111,1842008535035191302),(1112,99517413531784),(1115,11342741640),(1116,102265924141192),(1118,9150292209824074612856),(1120,1013428126947205273),(1122,130856984903856),(1123,972877035851686024),(1124,10939973686),(1125,11342758024),(1126,126454307168284),(1127,29140413816857),(1129,2531388),(1130,32988905898004),(1132,103365838430368),(1133,7969714102104837128325),(1134,554661822473859659052858130574),(1137,188022998622278),(1138,1031424932129874068),(1139,125358687854678),(1140,3137879),(1141,3449161),(1142,7932901679850289528979),(1143,3113197),(1144,3416124),(1145,53331683147808),(1147,1121496924677243028),(1149,6936768499818081542297),(1150,1396149973036736550),(1151,711652310518587416),(1152,23690199102),(1153,210562987049040),(1154,53331683106847),(1155,51682885468182),(1156,3514711),(1157,5838905373),(1158,968373436358566035),(1159,186922480082973),(1160,17181909173),(1161,436879403780456479),(1162,125354526449688),(1164,1153025970023956541),(1165,92369178107928),(1166,188022797295686),(1167,53332622671904),(1168,711652309847171095),(1169,9445746372424150302877),(1170,22817841234),(1171,22817841172),(1172,98966515687445),(1173,17181909221),(1175,4563836957),(1176,1099004218327728148),(1178,1153024870512304273),(1179,140750106108049),(1180,25501999173),(1183,22818234436),(1184,1153024870445277344),(1185,1031427681043259561),(1187,1639370194458083389),(1188,1387138925356941337),(1191,113260906135695),(1193,1387137825643986969),(1194,247727118711250969),(1195,27984953364),(1196,92368640614409),(1197,3579028655863706583048),(1199,1396146123605008409),(1200,1099005318041018564),(1201,846777347072065695),(1202,1585320401456832537),(1203,436896997308801049),(1204,15238051037014467027031),(1205,1535756613347213337),(1207,274853519207743932435632537604),(1208,1121496923402117273),(1209,1040435979809628329),(1211,819741999438700567),(1212,117661570228358),(1213,1396146124611698710),(1214,1261030437799796758),(1215,824254400864469142),(1217,1261030437799796756),(1218,125358687567913),(1219,963862685744357416),(1220,53332152852509),(1221,66499000599473590939918484),(1222,1396198901304148006),(1223,14094285368045203537982),(1225,53329870970909),(1226,53332622688288),(1227,88517196365886),(1228,434205),(1229,88517128732696),(1230,8191322758108935544991),(1231,136905574064343),(1232,24785488198921455625486344),(1234,127008962560166),(1235,136904298913973),(1236,8523409190731657134287),(1237,10330856742414945779720),(1239,3025410157021814226952),(1240,88520954478620),(1242,1116994974048518160),(1243,1071983720276615343),(1244,972869339471618183),(1245,210012559826975),(1246,1013410533620334752),(1247,59379131260957),(1249,77379554463065167451390111),(1250,9445746394417134690464),(1251,77379554476576516559077533),(1252,69520245214845787398537369),(1253,136904567349401),(1254,16711950552),(1255,1117018066276122710),(1256,1031423832416821401),(1257,93694038664124370534998037),(1258,1040435979809603759),(1261,103366240837765),(1262,127008760733831),(1263,140749300826222),(1264,2793580),(1265,124807187701924),(1266,124806717800596),(1267,1035947774888738918),(1269,140749636477088),(1270,1116992773750194263),(1271,1031423832416747653),(1272,77379960354490679725277360),(1274,136904298635417),(1275,104465887043719),(1276,103915929854108),(1277,127008962633926),(1278,100616455315609),(1279,1396149973036507155),(1281,118209782366367),(1282,118209782390943),(1283,9150553433993678077982),(1285,193520556793888),(1286,247715573772001300),(1287,9150589481488032718968),(1288,8707899145068238733486),(1289,53199119357155448965939336),(1290,210013029621791),(1291,11437260579116744433689),(1292,25502244924),(1293,1153024870512328767),(1294,9150553421901131186296),(1295,69823657410009289765077124),(1296,3113067),(1298,25636462686),(1299,193520556310559),(1300,1008926177124515936),(1302,999917878962077719),(1303,7932955736241568268447),(1304,124825354434387697194942468),(1305,210013231112254),(1306,7637744768021773295756),(1307,269902968788186869195566759997),(1308,1040432130780577942),(1309,208924390850736),(1310,127008761110703),(1312,3113149),(1313,136354743648297),(1315,614083549412826601206813065336),(1316,1153025970829254801),(1319,53330340741151),(1320,14942340134597927993410),(1321,14610298741271156064322),(1322,1153058409778307169),(1323,27984830493),(1324,2039989),(1325,99516742344728),(1326,66195625320336024197562508),(1327,436900846740176916),(1329,60479649857568),(1330,62870636662092569238446220),(1331,7895918079571503816727),(1332,27985223757),(1333,7674638256168252850309),(1334,100617260753065),(1335,1099008066954502340),(1336,1153058408234393753),(1337,2040024),(1339,7969961814378463568020),(1341,125907840303268),(1342,3579091736498884837398),(1343,999917878961954963),(1344,8191327264458147291289),(1345,3137596),(1346,51681207689245),(1347,2211045120615058287348242096439340),(1348,73753182891143742128226472),(1349,50780529785106249844572200),(1351,117659019452502),(1353,972865490711117959),(1354,1008898681883779112),(1356,6198813158030546354216),(1357,1121527164602957921),(1358,1099008066954502308),(1359,5903665252851260727429),(1360,6678478045741919027240),(1361,186923754954777),(1362,1121527164602982497),(1363,10810269458237556883522),(1364,10330361345906179227665),(1365,8121073726),(1366,9445746396616157954201),(1369,1387141674270367764),(1370,53330340741137),(1371,7969754636151019479173),(1372,10330415389101976133654),(1376,262474118076930293647676858374),(1377,3911115110478472429574),(1378,1031427680908943508),(1379,15237433991081979469849),(1381,1387141674136125469),(1382,544953148775776276),(1383,25501802525),(1384,972895727683575956),(1385,25501802541),(1386,972895731106570390),(1387,1396146124611641369),(1388,6235715653377287422097),(1389,1121499673456427156),(1390,16711950489),(1391,1878054926186635317),(1392,999919528296767638),(1393,1585320401456848913),(1394,8523395679382683246727),(1397,74961665921310322167300244),(1401,193528073035870),(1404,9445809440961949302944),(1406,968373436022988947),(1407,11437373172956055117849),(1409,62871706577752443885592712),(1410,7563957791726800871560),(1411,1540278906819698713),(1412,100616455241875),(1413,1031424932129742981),(1414,544953148775759880),(1415,436900845062447133),(1422,125354795540508),(1423,1099004218327728277),(1424,1153045212417097881),(1426,210014103674967),(1428,6752269527285920596103),(1429,125359359328352),(1430,130857387704455),(1431,193520556761168),(1434,968374537145335961),(1435,6510272567),(1436,10330316306611035054088),(1437,788222854663798920),(1438,1261037034399776776),(1439,12618009843414642122777),(1440,8264902537481343279200),(1441,7932820615056929751176),(1442,2251609936497299083896645445173292),(1444,125907236135076),(1447,1396146124611698719),(1450,8523409190178344132761),(1452,454881156228349960),(1453,186923755388948),(1454,10773209311612607176708),(1455,1787965339506745350),(1457,9445579735388841566365),(1458,981897982156013608),(1459,77378115418843742647615647),(1461,32040297805993102333558828),(1462,1008905282778824725),(1463,98966516727829),(1464,1396220891536728102),(1466,105015642783906),(1467,1040432131384615062),(1470,1842008533156143110),(1472,123707340374173),(1474,824248351939559476),(1475,1116978479696379925),(1477,851280947035054242),(1478,53332152598548),(1479,1116971880478351369),(1480,9150301217023463555192),(1481,633900261816938506417595457656),(1482,136354877866085),(1483,9150346253019401756792),(1484,855787295105851537),(1487,10330568524684251570196),(1488,1153045211477483679),(1490,8523413677835724071074),(1491,210010882039847),(1492,125906699329705),(1496,53332152909846),(1497,1008892084881121333),(1498,131406002446473),(1499,9445746396616225038496),(1501,9445525694942092173465),(1502,11812544675),(1503,140750106263585),(1504,1121521666641133592),(1505,1121521658252492824),(1506,1153018272368025661),(1507,66497856775239681491230860),(1508,117661570228367),(1509,1013402285939949598),(1511,1384611),(1513,136354877866025),(1514,136354475606112),(1517,125354526957592),(1518,136350717116517),(1519,136354878259320),(1520,136354878750840),(1522,11363433067675876753413),(1523,126458870407264),(1524,126459139850336),(1525,126459139293212),(1526,126459138850857),(1527,125355600699432),(1528,756690509506084885),(1529,819740897712709653),(1530,56825417196149820615712908),(1532,8412372896833290051625),(1533,15302197369),(1534,14027366532),(1536,15436906617),(1538,126456051998774),(1539,1026900988382969977),(1540,125354527105048),(1541,125355601100824),(1542,1153048512159940783),(1543,62871005538427247334113420),(1547,25637544030),(1549,25636356143),(1550,125355601133596),(1551,188022595969046),(1552,1396146124611772457),(1553,18135916674775919785852948),(1556,1387138925356883993),(1557,1261089810957910024),(1558,14905446627756126617644),(1559,193520556679200),(1561,140750240481313),(1562,126454038732824),(1563,77379554490089513994674321),(1564,123156577427552),(1565,123160135041179),(1566,4401748402645823513273701432918152),(1567,194065949990917),(1568,415996215878051665405847584900),(1570,9445746380120731697309),(1573,22817447955),(1574,126457864577158),(1576,1335399),(1578,1823994134646661126),(1579,1261037035473543190),(1582,1153024871183458464),(1583,1031424932129874082),(1584,7896021699202881994838),(1587,127008962699471),(1588,986407080079646870),(1589,1261029338288168967),(1590,1387137824704405529),(1591,17613609734229285804612571495567343620),(1592,1013430327178879126),(1594,53332152909856),(1596,860291444891828382),(1598,77378263010813479612579997),(1599,32038858784290777862602780),(1600,77379775878022951695827101),(1601,67103463518288104782012558),(1603,140748361293981),(1604,436896996771946521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675448,get4 s2675448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c3f4893712b1 0x5060708563078a 0x1ebc3b884d70e41 0xd5c40581cb0282) (w 0x302c07086eb1332 0x127c27982151406 0x28402e85d90baa 0x16ec06681371222)) (q (w 0x1762e7813f0b6e 0x2c9460d83d90bbd 0x1a5c42c86f70bce 0x2134492857b0d1e) (w 0x13440988461088a 0x1762f6805c819b 0x191a024c0490235 0x30ec0cd411b81c2))) (q (q (w 0x95c16882728263 0x16445528416826f 0x2cdc39b413f84fe 0x2cdc02e414180ba) (w 0x1d441e2892e82e3 0x28409f8bbb0ff6 0x29642f682e90bb2 0x2f3c02e8141166e)) (q (w 0x1cdc56e87f8827f 0x1d4c07285248283 0x2f0c17883571902 0xba42ec80a1075a) (w 0x2b740858a590bda 0x64e02e8461179e 0x182c36a85270621 0xd844df86990d1e)))) (q (q (q (w 0x11845b78725080e 0x32041d641b78142 0x2f0c17881b70402 0x296417485d90142) (w 0x2f3c0c987390bde 0x4fe09f814100ba 0xca419380470011 0x113437e400985e2)) (q (w 0x1d6c0f887250e0e 0x72c53184d70e4e 0x29542c389df0e56 0x29642f682e90142) (w 0x50609f87910e72 0x1bfc1978661104d 0x5020c9c37f0cc6 0x30e409fc13f10ce))) (q (q (w 0x5042ec88048283 0x246a0dbc9cd0283 0x5040db84a1027e 0x8444578600836f) (w 0xc8c3e6887715be 0x6dc20d8bc08423 0xd7c63741418282 0x5020dbc3230f9a)) (q (w 0xdfc587417182e2 0x17644c2428389ae 0x5c4433813f0f56 0x79c47f8a6282e3) (w 0x32c1c942998396 0xa7c58f40cb86a6 0x8420cec19d033e 0x23f4248845f008e))))) (q (q (q (q (w 0x19ac35980cb0652 0x1c1437f8703033a 0xa641d483770bca 0x16444cc872506d2) (w 0x148455282970b0e 0xc8c29e85230b8a 0xbc409f872b0e7e 0x17b402e8a590142)) (q (w 0x1cb448a814102e2 0x6da065c171027e 0x180206bc0d701ce 0x23f406b8491048a) (w 0x19ac43b88f10d66 0x179438286ff0e06 0xa641b483a906ee 0x2a9414b85870b22))) (q (q (w 0x158c39d85c50a42 0x1cb439f84f9098a 0x50402e813f0e56 0x5c452c80a10bda) (w 0x2b6c05040cb8196 0x4fe0868a6681cf 0xaba0a0c45f1351 0xfb4442417181b6)) (q (w 0x315a0cec3c50fd2 0x8843f6832b106a 0xbc419187cd0c9e 0xa66348882a836f) (w 0x224402e82f1119d 0x17b4380429b8196 0xdf4543429f83ce 0x178c2f285db099a)))) (q (q (q (w 0x1f3454d85870922 0x214a157c05d0646 0x118c343889f0fda 0x12442ed85b30af2) (w 0x1abc33583230f9a 0x63c34b86f710ee 0x182c4a4822305e2 0x88e07089270d32)) (q (w 0xc2c23a835b0165 0x22ac43b8833105a 0xbc462b86230c42 0x8fc09b42e181c2) (w 0x4de13f825705a2 0x18bc0ce8357177d 0x8fe18389290eaa 0x1dc40e580e10339))) (q (q (w 0x8fc1b4875b075a 0x2f3c09b85ed05d2 0x32c4488305060e 0x1474157419d80ba) (w 0x88c42c86af0dee 0x1ecc34788770d2e 0xd7c0708563124e 0x32c02e86eb06b6)) (q (w 0x25ac23c42239122 0x87e07083c7043e 0x212c43b84d50c01 0x884610837d0cc6) (w 0xb8407f8109036e 0x88c40887af043e 0x384375835f06b6 0xbc419187cd033a)))))) (q (q (q (q (q (w 0x1764065889100ba 0x10c435f419d8536 0x13b414289c3092e 0x6de07d81050ee2) (w 0x26a4228845f0531 0xa1456b8770843f 0x1884419821f0d7e 0x1742b181b718ae)) (q (w 0x271c065889101c2 0x6de100849b0bde 0x87a111c4c1176d 0x2d9427583db145a) (w 0x8044e381b70446 0x126c065889101c2 0x6de5958c1d0bde 0x255210fc2e71269))) (q (q (w 0x1dbc10f871b03a6 0x1d4c1b485ed16c6 0x6dc3c88bcf026e 0x32c448805d060e) (w 0x79c52e41b78bb2 0xa6c0ce81b6843f 0x4dc1748922833b 0x1e2c18389850f56)) (q (w 0x22442f7829b0ea2 0x4de2f7892b033a 0x2244182829f0ed9 0xa6c3a8878b00ba) (w 0x67406581370ff2 0x6760e68c22826f 0x18a434e869707cd 0x118434586890b66)))) (q (q (q (w 0x434178856d01c2 0x32c09b889100ba 0xdf41af8ac0836f 0x2bfc195882d06f2) (w 0x18c23b86690cba 0xbc429e8b9f02a2 0x4dc448805d021a 0x224407081b70196)) (q (w 0x137c10842238196 0x11845ad88290232 0x188443b883101c2 0x224429e82230c46) (w 0x6dc065805d021a 0x21642a0405d826e 0x113c5b240cb9062 0x4de2738b648233))) (q (q (w 0x2820dbc2e314d5 0x17645f7422386de 0x1a3211fc05d0f62 0x231c07989db1526) (w 0x7f41768b02850b 0xdbc30380a083fb 0x1ea4050429986ae 0x19c06e81508537)) (q (w 0xabe1e6889280cf 0xa4c1c081a70612 0x1b8c28084fd0762 0x1b8441e85db0bce) (w 0x216450a86e70d66 0xb8626b85cd0dbe 0x14b4338877d06c9 0x20f449c84530c96))))) (q (q (q (q (w 0x11e2185c2930dc2 0x1b8443b830b01c2 0x179c44f83b28617 0x2dc0298c4c8623) (w 0xc9e0c6808d0de2 0xcbe3d8805d0f6d 0x5bc54981231515 0xd121b7c20302d2)) (q (w 0x3cc050434582e6 0xc8619080a081e7 0x2821c9c6e50141 0x1e6408c42fd85fa) (w 0x8040c585f10bae 0x25cc12d870c8233 0x8a611480a08767 0x2821e6c82f0141))) (q (q (w 0xc7405043198632 0x8d611a80a0863b 0x28218dc31b0141 0xdb4050436786ce) (w 0xc7e18f80a086db 0x3e207bc0f70141 0x3bc05040f9860e 0x3b607680a081df)) (q (w 0x28207ac0f50141 0x172405043d98b8e 0x8be11780a087cf 0x28217cc2f90141) (w 0xdac05042fb85f6 0x8c611880a086d7 0x28211bc2370141 0xc5405042398472)))) (q (q (q (w 0xfb645880a0862b 0x282203c8f70141 0x27ac05044319222 0x11464ed80a0889f) (w 0x282246c9ef0141 0x279405044a193c6 0x13ce18389f8897b 0x282284ca070141)) (q (w 0x514050450b921a 0x147637980a0828b 0x282292c6d70141 0x28140504527914e) (w 0xb2616480a08a5b 0x2822a0c9f70141 0x2b14050456d9542 0x16ce57e80a08b1f))) (q (q (w 0x2822e3ca710141 0x239405045c98c06 0x175e32d80a08bab 0x2822f7c7790141) (w 0x2c2c05046038c2e 0x185e1838b6c8c0f 0x282323cb8b0141 0xc1c5b7464b93a2)) (q (w 0x19865bb80a08cb7 0x282338c9430141 0x1c74050468b937a 0x25e04b80a08d1b) (w 0x2a2235fc7690141 0x2ea405046d5860e 0x195632a80a08daf 0x282372ca5b0141))))))) (q (q (q (q (q (q (w 0xc1c11d46f3934e 0x31e06380a08477 0x282064c0c90141 0x19dc050470198be) (w 0x31606280a08cef 0x282386c9f50141 0x1914050420d841a 0x16be2d780a08c8b)) (q (w 0x2820f7c1ef0141 0x55c05041b5836a 0xebe1d780a082af 0x28238ecc610141) (w 0x159c05042c5858a 0xa5e18382968acf 0x282127c24f0141 0x1f8c050415f82be))) (q (q (w 0xa1614280a0860f 0x2b32050c3b30141 0x4fe40187d1027e 0x200a161c1bb0585) (w 0xbc456543b393da 0x73406d813e8ed3 0x764034413f8eda 0x15643fe40698e32)) (q (w 0xe5428f89d50eeb 0x172c09f82f90f16 0x2664102873703ea 0x239a1cac2010f0a) (w 0x4fc10380690ce2 0x81439b81f50b96 0xe5410087851332 0xba452083ac80d3)))) (q (q (q (w 0x1b8441e80690be2 0x1fba034ca8f0b9a 0x11e42d886a901be 0xfc449c875f09ca) (w 0xc4a06fc83d10ee 0x734566413f843a 0x1ac2ad40db81b6 0x16b420985348627)) (q (w 0x3745f243958afe 0x104e2ec87fa87e3 0x3102074c0e90a3d 0x1b6416c81ed146a) (w 0x5e40c2828b0132 0x1e845c885c90692 0x105436c40998fee 0x121a20ac4b3030b))) (q (q (w 0x2164418822504a2 0x121e3c2875c84a3 0x2a4c090807d1515 0x11ca259caeb02de) (w 0x118443c83eb07d2 0x7455b871087d3 0x3ec0908a7d03ae 0x7e40b48a930966)) (q (w 0x1d5200ec4d308f6 0x1d24466874b0f0e 0xf960e883e48967 0x1cec39687870e79) (w 0x128c259801d0e56 0xfa406783e508f6 0x1c230850f09a6 0x762ac855f0aca))))) (q (q (q (q (w 0x1eb44028787100d 0x1c23d801d0f1e 0x762ac855f0aca 0x1f343ec82e10fa5) (w 0x205200ec007003a 0x206c3c380cd819a 0x13f21f2c7a108f6 0x21dc356886107d6)) (q (w 0x1184410869d1062 0x1b6c0b443e587ca 0xbb445e859914d6 0x1c8c131894f0f3a) (w 0x27ec4d2854906d2 0x1d740e581d70e86 0x264c3a6850f07a6 0x14840628a3d0d36))) (q (q (w 0x1e843fa881d0346 0x13e425180cd1036 0x74443e40cd88f6 0xf9c32585270eba) (w 0x157406643e985f2 0x33626983e50f6e 0xf9640687a11701 0x242c3ae44b3819a)) (q (w 0x1e8434584b38966 0x1396066880d040a 0x156e5c089a10eb9 0x1e84380867717c1) (w 0x11841e2855a8b93 0x33440681070f42 0x12cc2e487b700de 0x149a066c4e50e86)))) (q (q (q (w 0x5440678b870446 0x206c39986a30c52 0x33440a80c507ce 0x12cc2e487b700de) (w 0x1f742728743020e 0x2f7a00ec461003a 0x1f743d080c50e02 0x11440508b94819b)) (q (w 0x19845ca40a18f42 0x228405087f7026a 0x1edc3d0864705f2 0x1f7400e88031486) (w 0x289a050c0cd102a 0x24460740cd83a2 0x125436c808108ae 0x31c40b68ad50156))) (q (q (w 0x11b43d08205093a 0xc042b7828104fe 0x1d72048c12f0fee 0xddc0b488bd161e) (w 0x24440684d7066a 0x4bc3fb83010346 0x115e26b8b0e82a3 0x9fc05581850de1)) (q (w 0x10cc21e86f08157 0x68405583db0932 0x5840408181011a 0x2ae3fb846d025e) (w 0xdc405588bd02c9 0xcd41bb84570eba 0x5440d18091101a 0x15bc13f850d04ce)))))) (q (q (q (q (q (w 0x2ae09787f70602 0x26d40a8c90115c5 0xddc2b782810156 0x24440684d7066a) (w 0x4bc3fb83010346 0x1f40a887228157 0x115c3ae88bd02ca 0x135c19a83770156)) (q (w 0xc040d18091101a 0x135c4cb812f0fee 0xcd41bb8091101a 0x4bc0d187f70602) (w 0xdec1ac83448123 0x27c2fc80b1059a 0x18042d88465078e 0x184c43b890f08f2))) (q (q (w 0x13fc35b86af0d5a 0x1b4072844d09ae 0x2ae4c9875c813f 0x2c610281f9101a) (w 0x1edc038809f0e45 0x74407c8b2902ca 0x10c00987f50316 0xa9c29c8a42813f)) (q (w 0xdd411d819b079e 0x58402984990976 0x12743db80130346 0x54626b815081f3) (w 0x126425d8415033d 0x2dc05e843500b2 0x54439189b5011a 0x16ec2df837101f2)))) (q (q (q (w 0xce419b837716ea 0x4bc0d184af0916 0x13bc24e880d0026 0x284a02cc7a10122) (w 0x3e61408723136a 0x1d7402c826317a5 0x13bc24e880d013e 0x1edc09780910162)) (q (w 0x2e5c17f88b880b3 0x4c02c88a104b2 0x6240d040598122 0x2362048c28106e2) (w 0x2dd44bf833910fa 0x1c8c01881d70122 0x68c45e8a9f02ca 0x2ac005800d0f42))) (q (q (w 0x4bc369849d101a 0x249c40a400b80b2 0x2c4005403190ee 0x22ac43b86c08017) (w 0x1f74005880280b3 0x23f2005c81d003a 0x5cc11080b3035e 0x6640ca82950052)) (q (w 0x1da432e860901ca 0x69c194401d88ca 0x44c1954029834a 0x17e43084091848a) (w 0x65c0488295010a 0xf1c1e181cf0052 0x11942f08479003a 0x39402c86630c4e))))) (q (q (q (q (w 0x197434b860905e2 0x763b4860b0df2 0x5bc09680f50fed 0xa62f78b9702da) (w 0x104c02e85550ff9 0x1bf2048c803010b 0x181c2e1409f83ba 0x2c60af81568157)) (q (w 0xc6a059ca831075 0x128458f411385fa 0x1c4251816c82a3 0x1a42e58aeb0e3a) (w 0x180a0afc2030122 0x6d426b885d0946 0x24403487f90b96 0x173404841738406))) (q (q (w 0x8e441d885c8303 0x5cc0798223062e 0x60436f86e710b2 0x1fe40af80ab0fa2) (w 0x2a4a055c09100d2 0xc5c11c86a70946 0x3cc1e6822305fa 0x24403483e70b96)) (q (w 0x176c51b85de82bf 0x135426685070896 0x1ffc3a881b503ba 0x20f43fc80910fbe) (w 0x5ce37386b30dc2 0x244034852302be 0x2442e680ab0e32 0x148c0b985cc82bf)))) (q (q (q (w 0x2ac38c809100d2 0x1952055c15f03f2 0x774283415f83ea 0x60660b85a682e7) (w 0xdca0c2c10d1845 0x109c0ba418984c2 0x20c42688819167e 0x32220bac0dd10b2)) (q (w 0x28c210419786ee 0x7c428f80e905ae 0x120c0868382833f 0x1a1417b84670cf2) (w 0x29442ca87f2834b 0x1b0c36284530bfa 0x28520d3c57d0922 0x116c61b41b589ae))) (q (q (w 0x8fc34187b68443 0x271422a81368477 0x81424e8aad0a2a 0x15643db41378be2) (w 0xa4c0d34263847e 0x1b8c43a83b1067e 0x3dc0d042678bce 0x1acc13342958112)) (q (w 0x1b7c373883d10b2 0x1e9c3d985cd0dc2 0xa9e02e87b70a46 0x178c2c385f10b45) (w 0x11542e686df10b2 0x1eac2738b650afe 0x1dfc17a42cd800e 0x71c3b1882703a6)))))))) (q (q (q (q (q (q (q (w 0x15242a5848f00ae 0x179c2f183770b0e 0x18a442c871112b2 0x145c37486df08b6) (w 0x14842f885cd0a2a 0x1c3d58c67059a 0x1edc39682a70f5a 0xb3613187b100ba)) (q (w 0x8044ac8bf102a9 0x18a416681cb040e 0xa9c3d685cd0dd2 0x1ec402e87b70e5a) (w 0x4dc3d542a784c6 0x1ec402e87b7000e 0x1eb209bc2a704c6 0x2164359813704ce))) (q (q (w 0x1b8436f86e7107a 0x148c3d387b30b9a 0x98c3d8805d0f6e 0x16c44c681c6826f) (w 0x224c43d843f0396 0xe3415f87a50c32 0x1e9c3d982ab136e 0x19ac43a86e30526)) (q (w 0x1b8441e88770dd2 0x90402e87b70b9a 0x79c3e0872c84c7 0x26641ad874b0616) (w 0x17343d387b3018a 0x1edc371835710ea 0x98c02f42a780ba 0x17e15385210a96)))) (q (q (q (w 0x6445b2898b0e95 0x72c23c8c67019e 0x227c204887b0786 0x1e9402f85871556) (w 0xa4c43b883d054e 0x1d8c37186e106ae 0x173426684d510ea 0x13243d387b309ae)) (q (w 0x17e02e87b7026e 0x1edc0c8c57710e9 0xa8436a426380ba 0x1045fe82b9018a) (w 0x148413185310a66 0xa8624e8a8084c7 0x17c3d6877b1701 0x98c1f389990e96))) (q (q (w 0x8040e38762854f 0x25ec47e80fb06fe 0xaf415f86e90cd6 0xa9c3d282650b9a) (w 0x98c1f389990e96 0x1324596854b0482 0x1743db8521026e 0x462131c05f0f5a)) (q (w 0x1e941bf8763084a 0x17c3d681370992 0x26643a585b90b6a 0x98c2c38aab07ce) (w 0x28ba08cc05d0f6e 0x6b43b1899d0a8e 0x464150872d01c2 0x2aac37483770c52))))) (q (q (q (q (w 0x1edc09b84c90b9a 0x161c02f87ad00ba 0xf9c2dd85b904c6 0x144c2cc85148233) (w 0x31f20fdc49d03f6 0x2f2c2c885f1052e 0x7ec39680e1035a 0x2aac37483770c52)) (q (w 0x1dec4cc874b0b9a 0x1edc29081370992 0x161c02f87ad00ba 0x145a08cc11904c6) (w 0x16442f8851f15f2 0x2aac1bb837f1796 0x1edc09b84c90ef6 0x161c02f87ad00ba))) (q (q (w 0x46406287a504c6 0x1c4096816480bf 0x6b607080088233 0x8ea004c0090f49) (w 0xbbc18f405f80be 0x4dc0038a9483f7 0x1eda02fc05f0f56 0x10c202fc05f047e)) (q (w 0x1e4c2f587ab1216 0x29bc34141378e96 0x21dc23c83c10aee 0xf9c43a85cd0dc2) (w 0x4dc3db874b1332 0x2a4c11c80808477 0xc5c102836f02de 0x33c3a5899906ae)))) (q (q (q (w 0x1eac11d8bf1093a 0x1b8c09b87b7000e 0x180209bc1370f6e 0x33c2b6823b8086) (w 0xf9c29382638f66 0x1edc2e686e110ee 0xf0c5534297847e 0x11e4017822708c6)) (q (w 0x21dc070877d08ea 0x92c33742a18dc2 0x7a608481e9065a 0xd0450b80df0d8d) (w 0x31545be867306ca 0x31fc2f384dd03d2 0x1ecc15082970f4a 0xd5c0c585230f4e))) (q (q (w 0x19ac43a86e30526 0x20f443b86e90c52 0x173436f88590dc2 0xa1206fc23f0f6e) (w 0x92e396864b05fa 0x9343d881410421 0x1ecc3008b5f0c9e 0x21dc21185230f4e)) (q (w 0x23f402388528283 0x230409487b4808f 0x11c1bb837f0ec6 0x1e94125835b0282) (w 0x12741ee8a9914ee 0x13ac33580df0e5a 0xd5c14986e90dc2 0x1b8c2e687ab10ea)))))) (q (q (q (q (q (w 0x8fc10087b7000e 0x130425f8b650846 0x37e02f84f9026e 0xff41bb838b0011) (w 0xf0c09484c308f2 0x132426889870812 0x21643598267034e 0x1d8c3358877107a)) (q (w 0x1ba437086df0dce 0x1734170829306b6 0x1e9c3d986e310ea 0x1edc02f84c50a46) (w 0x1cb406f87ad047e 0xec20c81308013 0x207c47d4131898a 0xb8417d82370ec6))) (q (q (w 0x3cc111864b062e 0x1dec3d9872d0012 0x1edc02f84c50f4e 0x2606f87ad047e) (w 0x140c2d889d310f5 0x7a43f98ac308e2 0x1e9426e8c7f01a6 0xa4c1ab87b30a4e)) (q (w 0x18a433588750dc6 0x1b8441e88770dd2 0x1acc24886df10b2 0x8fc3db85cd0dce) (w 0x124415083e704c6 0x1b8437388770d66 0x1b8c43a85cd0526 0x62c29187a70f66)))) (q (q (q (w 0x8fc3db805f098a 0x2600480df0f5a 0xcba02fc93f063d 0x243d78bfb0aaa) (w 0x279a069c5650013 0x1b6206fc6d900ba 0x8bc18b413789ce 0x69e0e68a0c8283)) (q (w 0x20cc42c8ba711f9 0x157c3a1421186fa 0x92e6048742847f 0x1d0a131c5d90e85) (w 0xb843a142858ab2 0x1cfc10585d9052f 0x2aaa153c38b0e4e 0x17c440f85810b4a))) (q (q (w 0xddc1c2872b16ea 0x98e13182a70e72 0x1cdc27083d708e5 0x196c02e873d0f22) (w 0x1cac5c08891078a 0x8fe39d823f0e76 0x72c0e8884f0e49 0x135c39585ed132a)) (q (w 0x98c11f8739052e 0x1cfc105838b0e4e 0x19c400441d186ee 0x3fc08485f2847f) (w 0x2cf402281fe81ff 0x18dc31e80ff12f6 0x2fc6164045851e 0x4c40d040ff86fa))))) (q (q (q (q (w 0x18a430580448263 0x1162e686e90cd6 0x6863e980070fa1 0x98e24e82050a5d) (w 0x273a022c2f10089 0x2ac04885cb058a 0x171c2af880c8157 0x3d40b783170742)) (q (w 0xa3c1178b2a851f 0x9e4004428f900a 0x171c4068565052f 0x8e418b839f0742) (w 0xa3e07a816f051e 0x177c177883d0325 0x201c18e87d3048e 0x203402e83d9080e))) (q (q (w 0x241ab85af0aca 0xa3c5a0803508a2 0x3d40068ad10ede 0xc5c11c878c801b) (w 0xb4413c419381ea 0x2014004823900f6 0x64c28f855f0aca 0x2ac006849f101a)) (q (w 0xf9c29b400d801e 0x1bcc2b28563102a 0xd425e80370012 0x98c102849d02de) (w 0x3605580f5001a 0x1ad400480c90d49 0xde2ac85650abe 0x17bc37980c98fee)))) (q (q (q (w 0x20120c9c49d040a 0x15942af80090a3a 0x98e1118316848f 0x64c35d80ed048d) (w 0x17ba123c0ab001a 0x127c2e3824f0742 0x64c35d8247101a 0x1e32006c0ab001a)) (q (w 0x1e541ef84b918ce 0x4b41c9880d03da 0x20120c9c0ab001a 0x15942af80090dae) (w 0xe4c3ca880c848f 0x16dc2df831a849f 0x2416a851e851f 0x58c1278565048e))) (q (q (w 0xe4c40680150326 0x34a0c9c0ab001a 0x20340b2824f80ea 0xe4c123880c854f) (w 0x2f5403a8b3a848f 0x91c28f831504c2 0x4b41c98015054e 0x91e1c9880d0f2a)) (q (w 0x91a130c2310011 0x64e055800d0326 0x91e2f882d90759 0x158c2c989a51029) (w 0x17c41db851b083e 0x2402989b90de6 0x1f8427384eb002e 0x1274096816d00ea))))))) (q (q (q (q (q (q (w 0x93c0b64053840a 0x14c102849d025a 0x36055800d0326 0x98a029cc510f2d) (w 0x7b45a1419381e6 0x7be11c81ee849f 0x22da063c0c70641 0xa0c58e4263845e)) (q (w 0x1c5c1b388fb0e1e 0x8c460086d10296 0x2ef41f6827904ee 0x52e00680d305d2) (w 0x594091812d180d 0x3cc11181f90b1e 0x2ac06982630296 0x11b421b85b28297))) (q (q (w 0x7b40ac8163006e 0x98e03d807509f2 0xd34153cba51801 0xc5c14783a30452) (w 0x14742d9801905d2 0x8a415342b981da 0x1b940798096854f 0x11343464097828e)) (q (w 0xae41ab88f30abe 0x2ac006803704c6 0x34c0a5807b00ea 0x1d540ee868c84c7) (w 0xdc076851d0abe 0xae603d8075012e 0x64c0bf828f054d 0x3b42d9851d0446)))) (q (q (q (w 0xae401b87090032 0x1f403d807504c6 0x2ac00680d30296 0x128419d82a8806f) (w 0x46416380ba8297 0x113439185a700fa 0x181448285770886 0x1ddc050883b0dfe)) (q (w 0xba407981f9012e 0xa0c05040979122 0xc5c0b083ec8143 0x1ddc3d088fb0452) (w 0x11340b942638142 0x249c0678ad90e46 0x177c35786f51106 0x1ddc131835711e2))) (q (q (w 0x2e5c13c41738142 0xa2118c5d70462 0x1ddc09481ed02e6 0x1d7411888150142) (w 0x2ac1748891012e 0x1dda014c00d006e 0x5ce3ae80978142 0xeb41d382fb06a1)) (q (w 0x7e40c9864b0463 0x31e09780c68327 0x1bfc221883d1475 0xe643bb883b016a) (w 0x25a05ac1cb03da 0x64c3ae80b50fb6 0x2d63d080c70fba 0x1dda089c0ed0225))))) (q (q (q (q (w 0x4642b387230f12 0x4663d080c70fba 0xe1c11b85810295 0x3cc3ae80a10eee) (w 0x2d41ce839b0232 0xf9c08987f70f42 0x8345e940b583de 0x31c1d1859b0b42)) (q (w 0x7b404b41198f42 0xe9a04bc0f30eba 0x25e05a80970232 0xe8c27a81f902e5) (w 0x25c18d82fb103e 0x2400680ab016a 0x20541f387a10052 0x2cc3bb4097806e))) (q (q (w 0x15fc0c040b383da 0x71c04c84c908b2 0x59404080a305c6 0xd9c3fb80ed08da) (w 0xdb43d083870a3e 0x6fc27881868133 0x26400980a7038e 0x1dac377838710b2)) (q (w 0xdb405085df0eee 0x1d74059851f06ce 0x31c3ee83570446 0x77455a40138f42) (w 0x1de12780770e46 0x3d403b82830eed 0xd5c111875d0026 0x205406387dd012e)))) (q (q (q (w 0x1e84014800d0156 0xdc5ee400d806e 0xf1422688848027 0xa4009800c806f) (w 0x48c09687f6801b 0x2ac1c9800c8027 0x10b415982ae801b 0x1abc149837b035e)) (q (w 0x21fc63a88450eee 0x210c4ca8a6314fa 0x20740e581ed0a02 0xa626884610fea) (w 0x6dc1fd8b91038d 0x88c006847b01d2 0x1e8428f80a306ce 0x7743e2407783da))) (q (q (w 0x25e111800d0eba 0x1c8c03b8443107d 0xd5c1b68387012e 0x3426884f90f42) (w 0x7b45c88aea80ef 0x25e5fd800d08f6 0x84c11482e911f5 0xbec40f4099862e)) (q (w 0xf9c11b831b11f6 0x26418b8213012e 0x266251816e812f 0x11ec0f6809708a2) (w 0x1c1d94097801a 0x29e00680a188f6 0x121404b40ab81ce 0x1f4a04bc3170426)))))) (q (q (q (q (q (w 0x128a059c76f10be 0x1c5a05ac00d08f6 0xecc063c70f10be 0x324089812107ce) (w 0x11ec05a8a9302d2 0xc5c01a8097001a 0x39c2f68230812f 0x2d404b8098816b)) (q (w 0x25e18b800d08f6 0x1f743bb82830eb9 0x5140c4828a8133 0x5ac2c782370d06) (w 0x11ec1d984a3018e 0xc5c109828f001a 0xbe417d809703da 0x20340148814816b))) (q (q (w 0x3240a08bfa8053 0xa406388630242 0xc6c25183e702d6 0x25c0f6847b016a) (w 0x8a40404029801a 0xd417c88630ade 0x277434140b5862e 0x80c147858f0102)) (q (w 0xc5c0148035012e 0x2d400681ed018e 0x80c014816302b2 0x2644064081812e) (w 0x2d40f681f90102 0x80c014816302b2 0x42c3e94029812e 0x207c1d28377096a)))) (q (q (q (w 0x39c05885ed05f6 0x25c0e581ed0052 0xc5c109800d08f6 0x206059800c8053) (w 0x57c62e82fb0155 0xa410285f10d16 0x29a014c3170426 0x1e840af409795ba)) (q (w 0x3456e8097000e 0x1d4c0e7871a812f 0x216a053c7090ede 0xddc059847b0b0a) (w 0xa41ab82ed0756 0x2ae0068203012e 0x1740048bf90f41 0x1afc3cb82eb0a46))) (q (q (w 0x64007821518a2 0x80c05582c9022a 0x1de03b880c8157 0x1740298387075d) (w 0x245e78b668167 0xdb405980770aca 0x7b404b802906ce 0x3463a80808167)) (q (w 0x2ac05980a706ae 0x2ae0148223012e 0x262040c0970101 0x2ac01482230bda) (w 0xa41ab86e30102 0x1c4c07d89068103 0x20404b835708f6 0x3401485cb09a2))))) (q (q (q (q (w 0x2cc2f680768167 0x20401480ab012e 0x2ae2f680aa8103 0x20405586e31019) (w 0x2060148357012e 0x2435d86070aad 0xc842a086470242 0x147c5ba8389100e)) (q (w 0xbe4014836d0f1e 0x2c41d740978102 0x2c60ad81568157 0x2c405b80a718e9) (w 0x38c4e4869f057e 0x131c20383210a4a 0x2dd4111835707b2 0xbe428f838906da))) (q (q (w 0x25c00680290102 0x2e1428f838917a6 0x2404082f90052 0xfa403b8776814f) (w 0x2ac01480970102 0xdb45c28b75014e 0x147c53680810052 0x20417c8029170a)) (q (w 0x175433b8c008053 0xa601480d30102 0xa41028b850d15 0x3401480070102) (w 0x57c34580a08053 0x31440068add00ef 0x113c1c34081840a 0x13843b7886d075e)))) (q (q (q (w 0x215c34788311042 0x314401480cf0cfe 0x341eb808108c2 0x134406540978bda) (w 0x33c42b868f08c2 0x2032053c00d0052 0x25c05380ab8ab2 0x33c44540818102)) (q (w 0x25e00684610052 0x1da03ac0750011 0x25c3d0800d040a 0x2034240867e80ef) (w 0x215c43b86af00ee 0x3401480cf012e 0x131a04bc70d00ef 0x3343eb877305f2))) (q (q (w 0x215c43b86af166e 0xa40798757019e 0x20404b8807001a 0x1d4a006c07700ba) (w 0x14c56e87d312e2 0x1d042c4402980ba 0x1c0c0da85db15a6 0x24243b3883d0ebe)) (q (w 0x21a44108c870d3a 0x134423087d70fb2 0x174029800d12e2 0x17643aa40778052) (w 0x1743ab84d110d2 0x242c2f6802900ee 0x1de59b8029801a 0x1e6c350853f0d39))))))))) (q (q (q (q (q (q (q (q (w 0x2061eb82f108c2 0x2043b7829f1765 0x1740298add100e 0xa603b800d0052) (w 0x2ab200ec3610039 0x242029c4c108aa 0xa62e5802910ce 0x2203bc5810b51)) (q (w 0x232c004408184ea 0x29e17282a8812f 0x1acc45e80430d79 0x1bfc381875d10ee) (w 0x20741bf883b150a 0x3406784d70052 0x2c600680290016 0x1ff2059c42f0ca5))) (q (q (w 0x7dc54f40b580ba 0x3262ac86b4818f 0x1ad2066c219079d 0x332069c05d0aaa) (w 0x34c35240cd8b8a 0xf4406683b881a7 0x39e5e78008819b 0xee406687f70aca)) (q (w 0x15602a82c2819b 0x59a074c2870305 0x11640fe40ed83ee 0x38e17c80e281e7) (w 0x25fa07ac1ed0f81 0x15a42c4410b842e 0x4562b586848227 0x67a08cc56908a5)))) (q (q (q (w 0xe3c20e412d8446 0x5161f986b08283 0x220a5c2dd0011 0x8ac004415785be) (w 0x56e114800882b3 0x220b1c2d10011 0xba4004416785ce 0x5ce169800882d7)) (q (w 0x2203ec07d0011 0x1e4004407b80f6 0x1ce039800880f3 0x220c0c22f0011) (w 0x954004418384a6 0x62612b8008830f 0x220c9c25d0011 0x8b4004419f84b6))) (q (q (w 0x6de1198008836b 0x220dfc2590011 0x9c400441cf84e6 0x2613b800883bb) (w 0x8f20f7c26b04c9 0x9ac04141fd84d6 0x80e51283108107 0x8561f382610a6d)) (q (w 0x1df41ab88fb0d71 0x1b8410d81b511e2 0x23bc29a421782d6 0x1734370883d042e) (w 0x15941df80cd042a 0x17643fb42178ec2 0x3ec2a24217842e 0x13dc1de83bb0932))))) (q (q (q (q (w 0x1aac1bf8aaa8433 0x15342a4819f0b0e 0x85c1dd80c9077e 0x86410a40c98aca) (w 0x37c35c81d50aba 0xffc20287931452 0x171429b821b07f2 0x68c06687f7077e)) (q (w 0x8563fb89cb042e 0x85210bc19f0a99 0x85660380c98192 0x134406082170d55) (w 0x85435385590d6a 0x159407383bb077e 0x1aec10a87a28183 0xfe420283ff0182))) (q (q (w 0x1fda060c56501ce 0x14d2073c0c10052 0x14dc2e287f70322 0xefc06680c90426) (w 0x34a066cc070193 0x32606687f70192 0xda2066c19f0671 0x232419c83a30306)) (q (w 0x34e191813b0716 0x1a920c8c16b0755 0x17435a85d90aaa 0x39c02d86b88427) (w 0x1fda02dc0c90d4e 0x16e02d80c98426 0x692060c0c10191 0x2cfc1d8861f085a)))) (q (q (q (w 0x13446448741164a 0x19c32140e79376 0x73a025c04b07ae 0x6960b58a39036a) (w 0xd4109c50d0181 0x84e03d82128433 0x22c0ab80790179 0x174014873c8117)) (q (w 0x52c0b1828a82af 0x200c1eb840c8453 0x4de27581368457 0x15fc0b585f10b59) (w 0x5cc532422d88aa 0x2f402680b882e7 0x8be0198082809b 0x3ec19c83770bcd))) (q (q (w 0x8c642c819f0aa2 0xb3c186802b044d 0x18e413e835b05e6 0x13bc07580c08057) (w 0x4bc0fc8a770da6 0x6fc09e83388467 0x6bc0d885e6846f 0x5fc3494195832a)) (q (w 0x22340cf809682ff 0x8a20d7c8050ac2 0x6c659a800905fe 0x2f9a114c19f0425) (w 0x1004004423d80ba 0x2aa129c339066e 0x6dc04040ab8052 0x4ac09086bb035e)))))) (q (q (q (q (q (w 0x201c0cf8029101a 0x52c00441af8156 0x67c3c781af1472 0x2c220d7c0ab100e) (w 0x1d403d80c10242 0x2ac403819f035e 0x486014880d0aca 0x2dac0d7c35b0bbd)) (q (w 0x3405f821115be 0x2ac404852308c2 0x173436f86e1107a 0xa440681210fa6) (w 0x2ae014880d0f1a 0x22090c07d02c9 0xb444d4255833e 0xd6c315402d805e))) (q (q (w 0x95e0cf89a4805f 0x38a040c2530101 0x38e1b6851f0306 0x144145815b052d) (w 0x6241b94187830e 0x5c00d80c084a7 0x106428b40118022 0x6e10283ac802f)) (q (w 0x31f212cc2010f31 0x61c0e7425b8402 0x271c0298010830f 0x94a029c205138a) (w 0x8160b5825b0a42 0x16441298521082d 0x5ac22783ad0a3e 0x1d403d805a84bb)))) (q (q (q (w 0x1912131c30100b7 0x48209ec1bf027a 0x2ac3fc4121819e 0xd5c067813084cb) (w 0xf0401d88f108f2 0x294008413190ee 0x9c60fc88da84d7 0x14cc1e085bf00bd)) (q (w 0x17e2bb83e70a6a 0x6400780150181 0x560b38b98801f 0x311200cc35700bd) (w 0x17e10083ab02c6 0x152c2a683df058d 0x99439c4273929e 0x4bc114808084eb))) (q (q (w 0x8a6290834b033e 0x47e0b7811f00b5 0x1ae38a806b1671 0x2c7c14582fb0639) (w 0xc1c13083e704a6 0xc620b7c00f0a42 0x624004427785f6 0xbec2fd427982c6)) (q (w 0xa1e00687308507 0xa3e2c0808d014d 0xa9e37182930bb5 0x176a157c00d0e75) (w 0x6e40cd42b38226 0xae6332874e8373 0xaf60c687c307c5 0x8da0fbc1f71609))))) (q (q (q (q (w 0x143402d42bf8716 0x6c60cf81b10587 0x592162c0f10429 0x9ac05d42c9825e) (w 0x8520f2c1e5160a 0x1f406382c901d6 0x3c41644215801e 0xcd4180805b0182)) (q (w 0x85438f426b846e 0xb1210ac19f037e 0x1c9a162c00f01d6 0x58c0eb810b0276) (w 0x541d187070296 0xb360e5873103a2 0x186c23c802d0bed 0x82c023879f035a))) (q (q (w 0xa5a167cc4b05e2 0x8a43b942d1836a 0xb12169c7670e1e 0x6fe04082c9037e) (w 0x14d2162c55905a5 0x16040da80a70076 0xb140dac8fb0077 0xe8c1bb899509ae)) (q (w 0x14840fc825306d2 0x3c38b8c0502d6 0xe2c41282c48593 0x4bc0fc826b06ee) (w 0x8640e742c98592 0x8dc0b5819f04aa 0x1cc4169c1d1186a 0x1acc57942c98592)))) (q (q (q (w 0x1c54381807d0176 0x9cc26b81d70bce 0x148463381cb058a 0xddc0da8717180a) (w 0x148412983690746 0x72c38b8c0502d6 0x156410a40bb801e 0x84c1c582c503ae)) (q (w 0x4bc0df826b00ea 0x2ee16481cb0176 0x148451e83690599 0x2ec3988c351812) (w 0xb4205dc00f0592 0x60c600810b02d6 0x3ec0308081033e 0x6d60708acd161a))) (q (q (w 0x2b4c2af84910541 0x1b84373883d0d66 0x6cc05d85cd0662 0x27c38a40bb88f6) (w 0x11e414b83eb00fa 0x235437a821b1106 0x1cc40b58acf06c2 0xa5a04fc74f17e6)) (q (w 0xb1410d8a0304c6 0x3944c9836111aa 0x952072c16b119a 0x5ac072819f0586) (w 0x27e05d809f05a6 0x1d140cf813b0349 0x7540ed8b1d119a 0x2ec04f82b9036a))))))) (q (q (q (q (q (q (w 0x1fc4167409f801e 0x30d40fc883b0dc6 0x21dc374860b0cd6 0x173436f88590dc2) (w 0x7e41d140bb82d6 0x4cc0db853481cb 0x99c0f384c90262 0x12a460487270abe)) (q (w 0xd5c2bb837701ca 0x20ec3718875059e 0x172c0b580bb1442 0xc8c3e684f908f6) (w 0x21dc374860b0cd6 0x1b7c42c86e1107a 0x27c2e686e70d66 0xb423c40bb801e))) (q (q (w 0x384370887701cb 0x6962e686e90c16 0xc8c3e685590089 0x2ec0d2c1a50abe) (w 0x295c46640bb813e 0x5ac1d141b38dc2 0x1c94447835706ee 0x2b3c41d86e3059e)) (q (w 0x1ba4305866b08f6 0x2164370883d10ee 0x27c2e680bb0dbe 0x1f3c2958810836b) (w 0xc8c3e68b1d004a 0x148c0728044837f 0x6d40708953037e 0x21dc05d81b30a7a)))) (q (q (q (w 0x1f3437486e10c16 0x27c19182f10b9a 0x27e00781b0808b 0xcd205dc2ad0ca5) (w 0x3c1c8828b05fe 0x1f5c182877281cb 0x4fe1af813e8363 0x34a0d9c00f190d)) (q (w 0x3cc5c740d383ce 0x3c5c041b580c2 0x211c1c082b6837f 0x1f240a58b7483af) (w 0x17c40294213801e 0x1e421a4053893a 0x2940e38a1d0112 0x392052c16703ce))) (q (q (w 0x34c09d814b02c6 0xbc4467875c81a7 0x1854307819881cb 0x13543188447089a) (w 0x72437c88f3099a 0x1fd440e8361159e 0x324145801f051a 0xce418082ff0306)) (q (w 0x4ec15f838b1406 0x264c3bb40c9801e 0x3943ee81db0192 0x1d0c3ae80d9101a) (w 0x4ee4698ab28193 0x29443f68c3f185d 0x194432789951072 0x52e09d835b06be))))) (q (q (q (q (w 0x125c03c805501f1 0xe1c0f38a0f148e 0x256a02ac00f0e46 0x3e63918b8f089a) (w 0x7c2a28b5d0fc9 0xaf424b8a4701f6 0x7e0f38a0f014a 0x1fa42aa867d1085)) (q (w 0x7c20481b514a2 0x1fd40a580f906ee 0x17f4361863b0ca2 0x206c126835f0c9e) (w 0x7e40e813b06b6 0x66c134803d03b9 0x4e404480790146 0x125c5238c8302fa))) (q (q (w 0x283c05282bd0022 0x2f1a051c1e702d6 0x5cc50880c1083e 0x23c22c807300f2) (w 0x5ac05183f701e6 0x160c508407383ce 0x23451a805508b2 0x1cc1c68387064e)) (q (w 0x12a400f81df0e46 0xd5c0f3832302d6 0x1d0c40680c90276 0x110c411401f801e) (w 0x22403c80fb017a 0x283c008813315c2 0x8441594055801e 0x188c31083c5107a)))) (q (q (q (w 0x10240da81550fd2 0x79c0b584a900aa 0x110409d835f06b6 0x1d0c40680c901f2) (w 0xc43314055803e 0x9042cf832b0a6a 0xf40dd81dd0752 0x3ec05b80bd007e)) (q (w 0x2b8404480790336 0x283c008813302fa 0x3c22081e702d6 0x4cc0de83a28063) (w 0x3cc04780b900f2 0x1c8c254803108b2 0xbc40b5805503be 0x32409d835703ce))) (q (q (w 0x3c00f8743101a 0xd6c1af864e803f 0x1d0c070801e8063 0x7c1828776803f) (w 0xaa200fc80d0e86 0x42c060809302b2 0xce419a81830602 0x53407d8411046e)) (q (w 0xd5c2bb86b70c52 0x135c52788410a0a 0x34c3bb81d502d6 0xf63918b8f089a) (w 0x1ddc26b84110029 0xd5c01e801581a6 0x34c3bb81d5149e 0x9c04e80ae807b)))))) (q (q (q (q (q (w 0x1bec07e86110062 0x1fd440e8b8f089a 0xf406e872303aa 0x1adc3148613002a) (w 0x293c2fa884306ae 0x34c3bb84d703aa 0x1d0c064801f0fba 0x295c3114015901a)) (q (w 0x76c00a806f02aa 0x7e3a180d9101a 0x176a013c00f1025 0x11144a9821d0232) (w 0x11d425685070b62 0x22ac43b883d0d6e 0x1fa431186290786 0x3843fa89830e42))) (q (q (w 0x46201ec56300de 0x124401fc4630786 0x1adc23a84790bb6 0x188c3148877107a) (w 0x11e401f85da80ab 0xfe43b883d08ea 0xd40bd80a70515 0xb6c11780830336)) (q (w 0x1164047857f009a 0x1ce00782ed01e6 0x23451a8c690021 0x3ec03983a3070e) (w 0xd7c1ab805518ae 0x1ddc39182ed0dd6 0xf40e581d503be 0x1fd42548563102a)))) (q (q (q (w 0x1d0c070880d002a 0x56007801f0eba 0x282c20584d50231 0x11e42ed85010a0e) (w 0x18a443b883d0d6e 0x65455c401f8c46 0x1c8c5c78b38807b 0x315c1bb883680ab)) (q (w 0x1f741788105074e 0xd5c02c40798e86 0x315c100862300f2 0x1f7400e81050eba) (w 0x1d0c07087f5103a 0x1e6007828a803b 0x1d6a049c00f070d 0x3c28f409d801e))) (q (q (w 0x29600783688147 0x1e72053c00f0285 0x3c40f40af801e 0x3260078a1e816f) (w 0x248a069c00f11f5 0x3c5aa40f3801e 0x3f60078b7481f3 0x4ca085c00f1471)) (q (w 0x3c3664133801e 0x50e007829e8277 0x4b20a5c00f02bd 0x3c102412d801e) (w 0x17e007805e82ab 0x9720acc00f04b5 0x3c0c3415f801e 0x3e00780e282c7))))) (q (q (q (q (w 0xc2071c0e50e85 0x27fc158818f0bf2 0x19ac314860b0422 0xf1423c86990d1e) (w 0x396070862f05e2 0x13a433184e3007d 0xec049877715ae 0x1fd440e80e5102a)) (q (w 0x384317835f06ae 0x18bc1ab83a906ee 0x17c4071820101c2 0x38e3a1816b002a) (w 0x280c3bb81cd0079 0x1d0c06c830d05de 0x1be4318860b0c52 0xd842ef86ef10b2))) (q (q (w 0x38c3ee81bf0eba 0xb1c28c403d802a 0xa94026c04d0172 0xeac1c580fd0546) (w 0x17c422d8207015e 0x38e22d889c815f 0x19643c087230aee 0x743bb81b30eba)) (q (w 0x542f887dd05e2 0x763a1803d00de 0x1e4008829d0729 0x70c2798349096e) (w 0xe2c013851703e6 0x1ddc22d82ed09da 0x3ec0e581cd0e46 0x188c62b89830626)))) (q (q (q (w 0x17c40c5836100b2 0x2054070801d002a 0x9e01e87430ac6 0x1d74072c5f10365) (w 0x3f20b3c015004e 0x8042f883a91692 0x26c12481d682e7 0x319c3de88931036)) (q (w 0xb6407486d90846 0x9640b982cb016e 0x118c2f887f5103a 0x26c53d81368137) (w 0xd5c2d889530436 0x16409f802f08ea 0xf1c1e188ab10ee 0x1fa431186250782))) (q (q (w 0x1bc05681d300aa 0x158c40a80e1003a 0x9c3ae803d0e86 0x1560b38777002a) (w 0x254c07e821b051d 0x11d41ab85b1072e 0x384455887700b2 0x4fc2c5865e8137)) (q (w 0x206c34c860b0bd2 0x20742118c670c02 0x23c02640ad8fea 0xbb422d82010afe) (w 0x3f42c38076809b 0x2b41ab83970bd2 0x13409b81251146 0x260c08181ab0352)))))))) (q (q (q (q (q (q (w 0x26c31186ff18ae 0x154391845b05da 0x38400e80150be2 0xf43a18563102a) (w 0x59c3bb80270eba 0x260c02c8622802b 0x9e4cc875c803b 0x14da01ec00b0eed)) (q (w 0x16e42de85d3036e 0xf7456a8a7f0182 0x13624e812f09d6 0x5e424c818d1131) (w 0x22f202ac12908da 0x16640e80cf0476 0x5b40b480eb00b5 0x4c02d827080ef))) (q (q (w 0x205204dc0770246 0xd5c2bc80d30076 0x6bc2ed8ad3108e 0x1bdc2f287f30bbe) (w 0x1fd4347869710b2 0x21c424840ad82d6 0x240c2f340d38ae6 0x15439184c9089a)) (q (w 0x164127805b00fa 0x5401380d3015a 0x113441f40ad9036 0x1f402a87230992) (w 0x220c02c824f00b6 0xe8c1ab85df0dea 0x5ac0fc80ad06ee 0x206c00a802701a6)))) (q (q (q (w 0x594044801280ab 0x1134391807d017a 0x2c05889050886 0x5ac0fc80550eee) (w 0x26a02ac015004e 0x16600a802703f2 0x22650783fd0db1 0x1fda02acbd300a9)) (q (w 0x203204dc1eb018e 0x127402c405580aa 0x206c2ae8055002a 0x22f40c9800880ab) (w 0x254507400982c2 0x1e4054819b0382 0x23b42df8253014a 0x1134482877702f2))) (q (q (w 0x1f4236817f0e46 0x1f740b2805b00ea 0x5ac00481f9013e 0x54013805500b2) (w 0x113461e872280b7 0xa5c48280a50072 0x4c0ae877704f2 0x5ac004805b0252)) (q (w 0x1f74013805903f2 0x203402a8015013e 0x9b405d85e48013 0x19ac26a86490e0a) (w 0x35c0d6884b0cce 0x15dc29a821b061e 0x4c42ef81af0bb6 0xbc439488ab107a))))) (q (q (q (q (w 0x23f415d85e48027 0x148400986630dfe 0x4a404440138a7a 0x44c52888408073) (w 0xde432880390812 0x319c009837706fa 0x1b42268563102a 0x15440e87f508f6)) (q (w 0x9c0f181a3101a 0x241788729002a 0x23445e821e8027 0x11ac09d809315ca) (w 0xe650786d90072 0xb6c04d80a517e9 0x7dc22c808f02c2 0x78c22082ed0072))) (q (q (w 0x28f405240598252 0x1f7202dc52101ea 0x158c40a805b0026 0x15400a80590e46) (w 0x6e202cc0270012 0xb6c05c88bd014a 0x7dc22c808f00e2 0xbb407680390192)) (q (w 0xe609481e30882 0x1f7401c80130e45 0x15401380590466 0x35c2ef4013802a) (w 0x1bfc43b883d0c02 0x241441d8245088a 0x2c40e82f11226 0x240098777002a)))) (q (q (q (w 0x9c00a8053101a 0x135c0ea8a628013 0xf141af803e8027 0x141c44288f30d5e) (w 0x804109805e802b 0x162c22381128073 0x156421835b06be 0x233c0d881430ead)) (q (w 0xbc4191805d02ae 0x1dc40a1875480b3 0xbc439d8305119e 0x17e3df892680b7) (w 0x176402c855500b5 0x17443b940598012 0x16ec0708a03124e 0x203c3eb85ed0b9e))) (q (q (w 0x1d3a02dc05d02ae 0x2743ea865b00be 0x154527405f9406 0x135c00980d3002a) (w 0x1f9c3b880e103aa 0x16ec02f85550e76 0x16c0b585ed0b9e 0x4e00485d900b2)) (q (w 0x174539849b17d1 0x4e00480130bb2 0x560e7840f052d 0x17642ae805d17d9) (w 0x2401480090026 0x2e3c0ec814c8013 0x3640ce40138e46 0x14840cf854a8053)))))) (q (q (q (q (w 0x67c3a3821680ab 0x17c40b58bc480b3 0x21ac08d8aff105a 0x1c2c334865d101a) (w 0x1d0c07087dd08ee 0x2e3202dc0091006 0x24401874301c2 0x6443488c5680bf)) (q (w 0x17c406886b0be2 0x384230805b0716 0x1d0c00481a31006 0x79c05283a280b7) (w 0x5ec3b2814080bf 0x79c1c582ed016e 0xf5c4b3874280db 0x642038c0091006))) (q (q (w 0x203443585f10aba 0xe2c0d1881b00e2 0x1d0c02d810d0fba 0x80a038c0091006) (w 0x21641af8145088e 0x1a3c1ea86eb10f2 0x3843e3869b09a2 0x38c391407588c2)) (q (w 0x26fc00e857703b2 0x11843a180e106c2 0x762f880091006 0x743ae806d02b1) (w 0x28f403a880d0be2 0x3342b188150a42 0x1f741c580710a7a 0x1fd402d80fb021a)))) (q (w 0x1d0c0048803103a 0x30340ac401d8346 0x21543bb405b8be2 0x2440183d7003a) (w 0x1a7443b87c680db 0x134c3a1881b0456 0x24401801d0eee 0xe3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,15100485719),(4,14429388853),(5,9150274177277247266847),(6,1253428),(7,103916130172968),(8,14631420108),(9,693321380713831802080573177876),(10,8486322025807276703784),(11,77379554490082916723892384),(12,12544817384604431786036),(13,1153045212282880153),(14,1116980128963821621),(15,84930728613627892125138964),(18,36573917189971610389684249),(19,136349911810101),(20,18135916674775370298499094),(21,973113962077579355246471512104),(22,1387146622072692741),(23,169328750534676),(24,1783483730649063470),(27,454916890826014737),(28,1153045211947180072),(29,125906699264040),(30,9150296713421755170869),(31,15385034960321886126100),(34,968340446848131112),(35,1396149973036736519),(36,2619680881985705926677),(37,381130707746119746003516050035947564351506),(38,69219305176158421170462760),(41,123709487816857),(42,1071983720276615208),(43,113260906021007),(44,1040440378325917736),(45,8523409186331932623005),(46,2040039),(47,855780697901883549),(50,1261030437330010117),(51,1261037034399776773),(52,123709420413014),(53,84631522636414907742101524),(54,9150269673680908247093),(56,9150620972045170384949),(57,4645179411477756729146450069561385),(59,65287897924442826694107176),(60,12483674284),(61,84121834528808),(64,824250001341349928),(65,684622468900487209),(66,16711860310),(67,7895909078421643632671),(69,7674624745369370665000),(72,14362280022),(73,12819202207),(75,11141185576),(76,9150404802564007592033),(79,8523364136589279535144),(80,1117016414861115479),(81,12685000756),(82,12685000861),(83,1153045211477541023),(85,123155570753623),(87,123707340488849),(89,4095636603756207259692),(90,136903559790678),(91,1523889),(95,66524144902189),(96,9798992004),(97,299612320325443395514253123604),(98,127008962437172),(100,8523395679932774531204),(101,1860043277261791314),(106,5679337159514505195038023350485017),(109,544952599288422422),(111,981897982155620454),(114,15100797085),(115,520014602125248719188556312804275515744281),(119,86321663205428),(121,1153045211477557405),(122,1040434880297820313),(123,86321663090740),(124,1040455223410417817),(127,14905514205390574116917),(128,262472607989607468430249893910),(133,127005875339414),(135,14648255077280829923332),(136,14647106643980540108804),(137,4021840609816753848364),(138,33551455035463848864268334),(140,32946918338680239438708780),(143,534838459870822613129095454760),(144,5903647236803147399189),(150,8154397733216635199540),(153,8523395679932774604932),(155,9150598493086072537208),(157,105016045330589),(158,968374534258720808),(165,15100796980),(168,9003042535650029117492),(169,1387137825643929625),(170,77379775882546343471980584),(171,16710942744),(173,95118829191208),(175,1153048508937699368),(177,6862981519123384008744),(181,1450024),(183,127008961364008),(184,391843406902698009),(186,1022567792110830957768873287701),(187,389329884951174371177438964367626783047694),(192,90718635196456),(193,100617059360808),(194,26296350433634148407255060),(196,127005338427432),(203,860240860980633625),(207,127005875298344),(208,963870383936372790),(210,544965795038691353),(211,247715023881969684),(215,25501851701),(223,15100993693),(226,66526963490847),(231,96768164659240),(232,105015642619928),(242,65894131807252909323853960),(244,51509734925606480171599798656714350599),(247,819750800901324841),(253,9002857874870092857395),(254,1026915284114505769),(255,767611684168060962188527058950),(260,28317776298909169624835092882556359134184931999748),(261,548888),(262,8781713155606768435252),(263,218259904036963),(264,227052842557487),(268,7932924201697455186054),(272,9445746397716004724881),(273,12684861492),(274,15237433991081509568534),(275,10773348923201055662084),(276,8523427204578262851624),(278,125909182554152),(280,15238051037009635106856),(282,95118292983860),(284,125905155432500),(286,136904230871136),(287,1031427681042202664),(291,123707676024992),(293,136354743910424),(296,15238050988080897646614),(297,127008761045032),(298,1040432131048800296),(299,1040457421293019176),(300,1153045214564819101),(303,1040449723704950919),(304,125905154768936),(305,6752314559432829083688),(306,123159664861280),(307,7748821409414731706546521004294210),(311,126455716831369),(314,123159664394264),(315,1098981675722113076),(318,1769972931565568044),(321,9003029041897000099892),(322,136349643235352),(323,100059182432280),(324,25636233287),(328,1711537186748604436),(330,66497856775238581174181940),(331,96768030212136),(332,851266649356427289),(333,1098981675117879348),(339,25502359597),(343,125351036878872),(344,1261038133911388167),(348,819740902209011765),(368,544993835538202655),(380,12282388532),(381,12550823988),(385,1548409),(386,436879403981725721),(387,127008962355252),(388,25636249679),(393,1261037034668236817),(395,103365100077108),(402,47830836420633),(419,963856087936049202),(421,1040455773166428295),(423,47832312987677),(425,1099002567986733211),(426,9039760383413524357277),(430,25501851677),(437,103916399468596),(441,127008761045158),(472,1711561378957606989),(485,186923754921989),(496,26296424243129542303227924),(498,1116993323438899296),(499,16443547700),(504,11363433067675876794373),(506,15053020595190753755202),(513,16040583289),(525,16711983329),(532,3691421725),(533,88517128732700),(536,17181909044),(558,1720576275129286734),(564,1540282755445891091),(567,4021673968383801278492),(579,1117016417008582684),(582,1031422181135917108),(584,23623114831),(585,69521204589670399349014662),(600,1932095923296026650),(613,436899197472735254),(615,436896997912608790),(620,136904231796888),(621,1540281106178498585),(644,9150553400454144229406),(645,968361341596360756),(647,53332152672281),(662,118209782210612),(669,130857387319462),(673,846784538363160590171068751897),(681,1035953268822319128),(695,100617260728470),(696,11437445242095434915881),(698,436893148883689497),(710,1648378493358686254),(736,999917878962077875),(737,824242854582845526),(748,2040037),(750,32038858770779428822024222),(762,193520556302361),(764,1787965337157812228),(767,1823994134176776196),(768,1531282152656896006),(773,3547445),(774,1265541735216627734),(779,1008889885857587221),(782,3252503),(783,210013029621815),(788,3547417),(793,3514655),(794,3318049),(797,3252517),(800,3252519),(801,252559716987521837668862312452),(806,14942340130748496445506),(807,1783483730447679532),(811,423386197285609494),(813,85772107948053),(821,3547447),(822,436900845062430745),(826,227056533905495),(829,7564052382712339865754),(832,3514697),(835,14610298737421724516418),(836,229254751731762),(842,140753461969041),(843,3514709),(845,459420494144782389),(857,3514721),(878,14648255077280829849604),(881,991292),(886,47832447229983),(903,125354929758238),(907,125356540370998),(919,229701174859841556),(922,53332152680468),(928,210013231177775),(943,27985068109),(954,126458199482454),(966,125359358943328),(968,16711950551),(969,136904567431383),(988,391842306719981593),(989,115456511409787648252166188),(998,1491011),(999,186921540362265),(1008,999917878961578119),(1017,210013231210558),(1043,210013029589023),(1044,188022797295638),(1046,1387141674270367769),(1048,3383639),(1053,210013230915615),(1054,3416445),(1057,59380138229792),(1058,454916894987231264),(1059,33551491928950896100589612),(1064,1540282755446104086),(1066,391851654179627039),(1067,22817726484),(1068,3383679),(1070,689133764974657566),(1074,972864940955320456),(1076,56631627595863),(1077,1116981226327769118),(1079,3579091736498079531030),(1083,3416405),(1088,15301247017),(1089,3449173),(1095,88520953937948),(1096,2039860),(1098,544965795038658580),(1103,262470492037476332793527459884),(1105,9150598491985956544632),(1106,8523220012055154204807),(1108,1860043276791570457),(1109,3416373),(1110,140749233774752),(1122,130856984903856),(1126,126454307168284),(1133,7969714102104837128325),(1134,554661822473859659052858130574),(1137,188022998622278),(1139,125358687854678),(1140,3137879),(1141,3449161),(1144,3416124),(1150,1396149973036736550),(1156,3514711),(1164,1153025970023956541),(1166,188022797295686),(1167,53332622671904),(1168,711652309847171095),(1171,22817841172),(1176,1099004218327728148),(1180,25501999173),(1184,1153024870445277344),(1187,1639370194458083389),(1195,27984953364),(1199,1396146123605008409),(1200,1099005318041018564),(1201,846777347072065695),(1202,1585320401456832537),(1204,15238051037014467027031),(1207,274853519207743932435632537604),(1211,819741999438700567),(1212,117661570228358),(1213,1396146124611698710),(1214,1261030437799796758),(1217,1261030437799796756),(1220,53332152852509),(1223,14094285368045203537982),(1226,53332622688288),(1228,434205),(1229,88517128732696),(1231,136905574064343),(1234,127008962560166),(1237,10330856742414945779720),(1239,3025410157021814226952),(1240,88520954478620),(1247,59379131260957),(1264,2793580),(1272,77379960354490679725277360),(1278,100616455315609),(1279,1396149973036507155),(1285,193520556793888),(1287,9150589481488032718968),(1292,25502244924),(1293,1153024870512328767),(1294,9150553421901131186296),(1296,3113067),(1304,124825354434387697194942468),(1305,210013231112254),(1316,1153025970829254801),(1319,53330340741151),(1320,14942340134597927993410),(1321,14610298741271156064322),(1327,436900846740176916),(1329,60479649857568),(1332,27985223757),(1335,1099008066954502340),(1337,2040024),(1358,1099008066954502308),(1361,186923754954777),(1364,10330361345906179227665),(1365,8121073726),(1369,1387141674270367764),(1376,262474118076930293647676858374),(1379,15237433991081979469849),(1383,25501802525),(1385,25501802541),(1387,1396146124611641369),(1390,16711950489),(1407,11437373172956055117849),(1411,1540278906819698713),(1422,125354795540508),(1424,1153045212417097881),(1426,210014103674967),(1430,130857387704455),(1431,193520556761168),(1435,6510272567),(1442,2251609936497299083896645445173292),(1447,1396146124611698719),(1452,454881156228349960),(1464,1396220891536728102),(1470,1842008533156143110),(1475,1116978479696379925),(1479,1116971880478351369),(1481,633900261816938506417595457656),(1488,1153045211477483679),(1496,53332152909846),(1498,131406002446473),(1508,117661570228367),(1513,136354877866025),(1517,125354526957592),(1525,126459139293212),(1526,126459138850857),(1536,15436906617),(1538,126456051998774),(1540,125354527105048),(1549,25636356143),(1551,188022595969046),(1556,1387138925356883993),(1557,1261089810957910024),(1559,193520556679200),(1561,140750240481313),(1562,126454038732824),(1574,126457864577158),(1587,127008962699471),(1589,1261029338288168967),(1590,1387137824704405529),(1592,1013430327178879126),(1596,860291444891828382),(1599,32038858784290777862602780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ddc3a183050fb9 0x23a422e4075803a 0x1a1c06e86cf0dba 0x1ab41d8814d0c9a) (w 0x133c26586ef0c42 0x67c12a806112d2 0x20743fa816b00ea 0x134c3a181d5020e)) (q (w 0x1c429e801d0eee 0x28c203ac0091006 0x22ac418885107e2 0x1d44be86230c42) (w 0x41c3fa80710a7a 0x1ddc269874303aa 0x1c60048803003a 0x1882014c3610051))) (q (q (w 0x1d7406c80131152 0x1b43ee81bf015e 0x743bb81071036 0x20343a180091006) (w 0x5da009c16b00e2 0x1b2c2c6827b056a 0x11a42f4810f0c5a 0x2424382806709b6)) (q (w 0x19a433586210c66 0xdfc56b83d5158e 0x138408388550052 0x1fc02788a48053) (w 0x95405781cf006a 0x14f401487dd033e 0x24401816b0026 0x203400e87770e86)))) (q (q (q (w 0x1574014401380e2 0x200c00e87770fba 0x4e00987430012 0x200c00e87b90eed) (w 0xf9200ec7430012 0x743ae801300e2 0x7623089be8027 0xa646e843b1791)) (q (w 0xd60048bb11005 0x113418681210e45 0x1bdc30586b309fa 0xbc426885df0df2) (w 0x4c0f680091006 0x1d72027c03501f6 0x60c0b5805f1312 0x13c3ee838b0672))) (q (q (w 0x24401803501f6 0x4c08b800a809f 0x13c3bb80091006 0x2cdc401400b806a) (w 0xd0c13e404f8012 0x119c25886c9051a 0x206c08a858d0216 0x2cbc24884470aba)) (q (w 0x1acc2f385e31836 0x177c37786f710b2 0x3ec40e87f509a2 0x13c3ee80091006) (w 0x2192005c0350016 0xce41d184a304de 0x13e41c5812701ea 0xd843ae803d03f2))))) (q (q (q (q (w 0x2c1ab804f0fba 0x202005c0090026 0x4e0cf833704c6 0xd3c3ae80e50141) (w 0x1f74178800b101a 0x9a01ac0091006 0xd4005880d037e 0x9e17781528017)) (q (w 0xd60f1811f00ed 0x2e84053827f0029 0x2c0048084807b 0x19d42a18224809f) (w 0x30ca036c4d11062 0x1c61f0818506ee 0xeb41d281970855 0x1bb4038835706c2))) (q (q (w 0x138432b407181c2 0x17401e876712ee 0x240a38a73094a 0x13c0b5800b00e2) (w 0x15dc00e8bea80e3 0x17642e785bb13e2 0x13c02e80710072 0x51c53984a502d6)) (q (w 0x2c2f6800b0012 0x1742ec8bec803b 0x742ae801d0016 0x176c3a08112803b) (w 0x1d7c38181af15a6 0x238c34e8909107a 0xe6004809108c2 0xf5c01c84d110d1)))) (q (q (q (w 0x74048800b02ae 0xf449040398012 0x106c13a403d8646 0x2c004801d0072) (w 0x17456e873d17b6 0x2400e803904ea 0x5d406140098016 0x2e00485cd0dbe)) (q (w 0x1c7a00ec5590011 0x2201cc7570626 0x11241f7404f8aca 0x18d4038c93903c2) (w 0xd2c2df825e80eb 0x5ac04b81cf0432 0x67c4b4407d833e 0x19e0338a308103))) (q (q (w 0x22042c30908b9 0x1143e84089834a 0x22604487d30012 0xa442488927007d) (w 0x21dc374860b01c2 0x1b8441e86e70d66 0x1f7a01fc0090b9a 0xfe01f87eb00fa)) (q (w 0xfc403807d0ff1 0xfe00485650112 0x2261d48ac116e1 0x38414c802f0562) (w 0x24a046c5f102d6 0x23e0aa813b0076 0xbc15883570111 0x20b42f8816b0856)))))) (q (q (q (q (q (w 0x30a427c86290cb6 0x19ac56b80bf0c16 0x173436f82110dd2 0x18a404640898012) (w 0x1ba433580bf0c16 0x242e686df0422 0x22601f80890402 0x286a046c0690011)) (q (w 0x2aac2f8816b0856 0x2242b587590532 0x182c3358c2915ae 0x13e400485cd0dd2) (w 0x23c38b4089807e 0x242f889990e9e 0x16a047c7670fae 0x16e2f885ab0806))) (q (q (w 0x1d3c02d845b00d5 0x18a40b580e11332 0x23c00485cd0dd2 0x16e01f80890fae) (w 0x6fc03e80af0071 0x1ba4314808d02d6 0x16c01f80090b9a 0x1c201fc0090aca)) (q (w 0x137c44f863500c6 0x3fc2ff8c6b0096 0x34460f897b00ce 0x2bfc108880901ba) (w 0x30a406180bf021a 0x182c314866b0016 0x20c4370883d0dd2 0x173437386810dbe)))) (q (q (q (w 0x62402f400b8012 0xddc07d80290a9e 0x79c2f380670b0e 0x1d9c2688b2502d6) (w 0x2c3eb82b90fa6 0x1b7c42c86e90c52 0xfc23d80090b9a 0x1384033400b8f9a)) (q (w 0x1ba431486df020e 0x227a014c0090b9a 0x2405f80ff00ea 0x17c40b5891880b7) (w 0x31ac0e5805b1432 0x190c02584df00c6 0x307c4bd806706ee 0x2bfc10880dd01a2))) (q (q (w 0x19ac61480c3021a 0x20f4374860b0c52 0x1a0436f88310dc2 0xa400485cd0dce) (w 0x2cc2f3404b89f2 0xa4401785dd1556 0x1b8441e86e90c16 0x242e686df10b2)) (q (w 0x13e402581a080b7 0x243e680290016 0x1dca005c03f08f6 0xcca025c76f0102) (w 0x201c3a9819f004e 0xe2c155874100be 0x15ac5928808804f 0x9c070805a80bf))))) (q (q (q (q (w 0xc8c374860b0096 0x1b7c42c805f02d6 0xa2013c0090b9a 0x1b7c4188b07076a) (w 0x9c014c0090b9a 0x1d12013c00b007e 0x73c10d8ba118da 0x6fc0578039033e)) (q (w 0x2c01385f102d6 0x1734374860b0c52 0x159401f80290012 0x2e00485590012) (w 0x7fc5608b4f0239 0x190411380030002 0x844018861d0c76 0x19ac3058ab3005e))) (q (q (w 0x173444a86e90dbe 0x1cc417880090e7e 0x1f4004855f0016 0xe005873d0e6e) (w 0x1cc400180bf0011 0x2c39b873d00fa 0x179c19e80b28007 0xec1bb80791556)) (q (w 0x185c05285f102aa 0x216410880450cb6 0x1cc400185cd0dbe 0x1cf4290825300fa) (w 0x302400580090e6e 0x1cc405f800b0012 0x2439b873d00fa 0x2ed429d40038016)))) (q (q (q (w 0x74412a833300b2 0x9e0b58731033e 0x11fc23e808507dd 0xb4011868903fe) (w 0x193c104820f0002 0x1b841788895005e 0x1b24373868110b2 0x182c015863f000a)) (q (w 0x1ba433586df0422 0xfba000c0090b9a 0xa24184802d0042 0x94422e864f0222) (w 0x2164374860b0c3e 0x1b7c10886e70d02 0xea2002c0090b9a 0xddc2f8816b0606))) (q (q (w 0x163439c899b1556 0x400284df09a2 0x157c108802b0d92 0x182c39f820b0dda) (w 0x9c2e686df0dd2 0xc005873d08f6 0x1cf401380bf0012 0x2c001800908f6)) (q (w 0x4d4180856e8003 0x242ac80008007 0x2312000c0090aca 0x27c473400582d6) (w 0x2460080010012 0x4c09589788017 0x15412b82290872 0x8b400840138002))))))) (q (q (q (q (q (q (w 0x4bc24e804d18e2 0x2c00988070ffa 0x14c58e400b8002 0x2438b80010852) (w 0x1e3400488e70016 0x1a413240118012 0x6a009c0010012 0x5ac2f88b2118f2)) (q (w 0x1484000825301f2 0x11c56088fc8037 0xe8c03c8377067a 0x1d4c4d880a50076) (w 0x19ac108816b1332 0x2fc12986e90dbe 0x6c40487d30b9a 0x4c00885210002))) (q (q (w 0x2332005c00b0012 0x24000899900a6 0x2e00588070ffa 0x1dc2e1807b11b5) (w 0x1c05540118002 0x4e004800b0002 0x2c9430f87bb1239 0x2164418801309a2)) (q (w 0x173436f8211017e 0x3c442e401b8012 0xd1c3b68077006a 0x2b3c41d888f0036) (w 0x1b8441e800105e2 0x128c2e686df10b2 0x4c27c80090b96 0x14f400980450a7a)))) (q (q (q (w 0x148c13340218012 0x8c4359805f0e2e 0x1b7c373883d10b2 0x51c10585cd0dc2) (w 0x400484f90042 0x8e29e801309a2 0x20c442b80491051 0xb8437086df10ee)) (q (w 0x51c10580090b9a 0x42013c4d10002 0x128c043800103f2 0x1f440cf89fd0eda) (w 0x13e42e580010046 0x84004853d0026 0x2429e8013008a 0x4600e80128003))) (q (q (w 0x4e00480010ee9 0x173400d80cb0dbd 0x242688461180a 0x1a6a00dc0110002) (w 0x42ac8817004e 0x4400d83230012 0x2402280018026 0x442ac800a8023)) (q (w 0x13c000847b0012 0x39a004c2830003 0x20f419187cd00da 0x1b7c42c88310dc2) (w 0x4342e686e70d66 0x1b7c42c84f900be 0x642ed400b8b9a 0x32008c0010dc6))))) (q (q (q (q (w 0x5bc61a80138002 0x1cda00cc5650002 0x1d0a00dc001001a 0x360008019001a) (w 0x1b8443b883d0021 0x4600082610b9a 0x282c06a40198aca 0x88c0a88316803b)) (q (w 0x86000826107ce 0x8e2ed89470bbd 0x402013c623107a 0xa6000881d021a) (w 0x294400e86c5004d 0x762488501185e 0x1bbc42c855d08b9 0x193436286cf0046))) (q (q (w 0x1f8414a8082804f 0x9c25581e50986 0x148c27e8443088e 0x4248814709f2) (w 0x2a740208132804f 0x2f4c00083e714de 0x2692015c5db0aee 0xf4c195881b0482)) (q (w 0xfbc2d881490aba 0x220c475847108f2 0xac37c86f50cd6 0x1802015c06f0786) (w 0x8e40fd402d96fa 0x9140608c2b0656 0x220c01680430212 0x1be437a866b0c52)))) (q (q (q (w 0x29441fa86c50046 0x9c26684fb0056 0x1c8c1768073141e 0x1bc248801d03be) (w 0xa4401850b0952 0x148c2fa877703ce 0x20740a384f907ce 0x411180210316)) (q (w 0x1d7c2b8881a803b 0x28cc2c38119041a 0xa4c63f87f30bca 0x148c2ed85df0aee) (w 0x1adc335818b103a 0x1ab442c86af107a 0x643ee8021003a 0x7600087cd001a))) (q (q (w 0x188c00f836311e1 0x26ac249401f83b6 0x16f4290806100a2 0x5ac4988297039e) (w 0x260c00083e704c2 0x200c2548099003e 0x76c27c85230e6a 0x743ae8147170e)) (q (w 0x3600c87cd001a 0x760a7872f0c19 0x3600088910019 0x7e000836b04ed) (w 0x8d2011c0011121 0x418b40278002 0xb600083e68057 0xbea017c00105f1)))))) (q (q (q (q (q (w 0x405140318002 0xe60008430806b 0x142201dc0010919 0x4285403f8002) (w 0x10e00088808083 0x31fa022c0010535 0x423740478002 0x12e00080c48093)) (q (w 0x3ba026c001060d 0x4296404f8002 0x156000822280a7 0x52a02cc00101ed) (w 0x4096405b8002 0x18e00081e880bf 0x602033c00104c1 0x40ad406b8002))) (q (q (w 0x1be000823e80db 0x58a038c00102bd 0x409e40738002 0x3e000800e80eb) (w 0xa1a03bc001055d 0x40b7407b8002 0xb44cf82848003 0x206009800d0e72)) (q (w 0x1cdc003841b0e85 0x3400987390102 0x20e2b280008103 0x152c596894103dd) (w 0x1740418742810b 0x17604080130e7a 0x3400c80231019 0x15fc00480de8103)))) (q (q (q (w 0x319c1298a9d00f2 0xb440d8521009a 0x164060408380ce 0x5416081ce80b3) (w 0xea002c16b000a 0x1fc28885c10066 0x144456845b189a 0xa5c00a8137000a)) (q (w 0x5ac116853d039e 0x19c00880830be2 0x2043c9805d028e 0x90c271896e800b) (w 0x1942f289ff048a 0x4141bf895f104e 0x216437486290cd6 0x882008c5cd0dbe))) (q (q (w 0x5622d8a4900be 0x29ba019c5650009 0x15740024017802e 0x19ec24483528077) (w 0x11544b082590a36 0x164403c800901be 0x15410088a3010a 0x13429085f1005a)) (q (w 0x1463c9881b18ce 0x165c2ce801701bd 0xd403c83a90012 0x17c401683730a96) (w 0x206c633804d0a42 0x17c400a40098f26 0x71c07d801c802b 0x54391805703b2))))) (q (q (q (q (w 0x13b404980090482 0x2e1c0d3877710d6 0x13463380510eba 0x51c006803b1036) (w 0x1e4c019805d000a 0x1c03440058102 0x1840e689ae8013 0x121c5c384610eee)) (q (w 0x200c02d803d052e 0x19c20d816b0042 0x600085f1028e 0x1c8c2c3845b0d29) (w 0x18843818aa90bd2 0x13845838ac71212 0x5608685f106fe 0x80400a8b930eed))) (q (q (w 0x129c2308171090e 0x8c2f881471006 0x20400280090002 0xcc3ee400180ba) (w 0x400687d30f26 0x68420d87dc800b 0x3400087d3000a 0x1622f898e8003)) (q (w 0x206a004c7910e85 0x2d4401400d8f22 0x4007806e802b 0x4025881b0aba) (w 0x239c000c5d90032 0x2034000878c802f 0x7602281fc8033 0x7a010c0010e1d)))) (q (q (q (w 0x760008031003a 0x11c52980630bf1 0x943718a69054e 0xf2c41e86e90cd6) (w 0x7e2e686e110ee 0xa9c00f804713fd 0x1ba433580250dc6 0x7e2e686e1107a)) (q (w 0x1540f380930745 0xc60098c08805b 0xce00081c50e1d 0x1b403580030181) (w 0x1cc060400380ea 0xb4140806d004e 0x14a44ab40358082 0xee28088430d5e))) (q (q (w 0x179a018c0010061 0x1b8c00f82a7008e 0x1b8441e83230f9a 0x7e2e686df10b2) (w 0x1f3440880250ea9 0x11d201ec0010646 0x3040678139000a 0x1b401383770056)) (q (w 0x1040b5802d0746 0x4c254805503ce 0x2884012801e800b 0xc8c3e68005007a) (w 0x2164370883d10ee 0xc401985cd0dbe 0xccc0cf8552800b 0x4c03d802f03a2)))))))) (q (q (q (q (q (w 0xe04024401f8002 0x135c4ca8a4f1086 0x162012c76703aa 0x1d4001802b009e) (w 0x960c58055004a 0xe041e183630225 0x1f3c1ae85db0bbe 0x1d5443b883d0cda)) (q (w 0x135c2fa855f0d5e 0x400f80250042 0x40298716803f 0x43c68005003e) (w 0x7e0008042800b 0x2652002c017000a 0x1d0c0ea84d706fe 0xd43bb40178026))) (q (q (w 0x5e0b5880d002e 0xf242bc89e10f9d 0x206c50e80c88043 0x179404988470116) (w 0x15ec1ab889f0746 0xd742ed85df0992 0x1abc37b89651416 0x110c22281f110b2)) (q (w 0x1c8c34788770d2e 0xf1401b8aa30aea 0x76c5c380210952 0x5ac00b875d0132) (w 0x4c3a1881d0fea 0x4191880d102a 0xac067803a802f 0xc0ea84d7001e)))) (q (q (q (w 0x1d0c00b87dd007e 0x440688150026 0x400288030086 0x162aa80148007) (w 0x92a001c0230005 0x2d12007c0010026 0x298c437833f06c6 0x132c48f8845132a)) (q (w 0x205401484d103b6 0x43400587cd103a 0x297a005c0010646 0xe2c387401583b6) (w 0x203c0cf850f0666 0x15642af8001005e 0x5e00087170aca 0x563ae8b870029))) (q (q (w 0x2dc17283550039 0x1540f3896302d6 0x143c3bb838b002a 0x3c00580170fba) (w 0x2e009800309a2 0x2c009847b09b1 0x8f400c80038006 0xe0008003100a)) (q (w 0x1d52005c00100ed 0x4406d80710402 0x17c440787e7020a 0x1c2008c0010006) (w 0x443b881f50aca 0xc2ac880f0be2 0x2052005c0010016 0xc00580118f22))))) (q (q (q (w 0x1f2005c0010ff6 0x1fec00587d50aca 0x440008559101e 0x2e00080030ff6) (w 0x1e00580070005 0x2052005c5eb0071 0x600080070046 0x4c00440078abe)) (q (w 0x26001801b0062 0x80402a824701e5 0x2d62008c16b0be2 0x42009c147170e) (w 0x5600080030ac6 0x1c41038b8f0025 0x17c40e68555001a 0x158c001875d0eee))) (q (q (w 0x24001801500b6 0xc3c88001000e 0x60038001000a 0x16c3ae83250eed) (w 0xc00780070022 0xc005801f0002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h92 h96 h100 h106 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4128,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z819 96),(R u101 Z1895 101),Z3327⟩,⟨(R Z190 u100 100),(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),Z3658⟩,⟨Z516,(R u121 Z1277 121),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3883⟩,⟨Z651,(R u63 Z1573 63),(R u120 Z2792 120),Z3985⟩⟩,⟨⟨(R u1 Z37 1),Z898,(R u101 Z1940 101),Z3432⟩,⟨Z331,(R u85 Z1109 85),Z2268,Z3722⟩,⟨Z541,(R Z1340 u92 92),(R u121 Z2516 121),Z3912⟩,⟨Z723,(R u96 Z1648 96),(R u120 Z2900 120),Z4012⟩⟩,⟨⟨(R u65 Z71 65),Z936,Z2009,Z3501⟩,⟨(R u1 Z411 1),(R u85 Z1168 85),Z2370,Z3784⟩,⟨Z562,(R u21 Z1452 21),(R u52 Z2600 52),Z3935⟩,⟨Z772,Z1712,(R u121 Z2944 121),Z4041⟩⟩,⟨⟨Z141,Z981,(R u57 (R u42 Z2067 42) 57),Z3572⟩,⟨(R u42 Z475 42),(R u120 Z1221 120),(R u63 Z2401 63),Z3859⟩,⟨Z606,(R u62 Z1519 62),(R u52 Z2662 52),Z3962⟩,⟨(R Z801 u32 32),(R Z1813 u100 100),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,Z1905,Z3337⟩,⟨Z284,(R u85 Z1073 85),Z2197,Z3666⟩,⟨Z520,Z1294,Z2466,Z3896⟩,⟨(R Z670 u69 69),(R u96 Z1584 96),(R u63 Z2823 63),Z3997⟩⟩,⟨⟨(R u1 Z42 1),Z920,(R u37 Z1961 37),Z3439⟩,⟨(R Z349 u69 69),Z1128,(R (R Z2275 u100 100) u106 106),Z3753⟩,⟨Z545,(R (R Z1364 u28 28) u59 59),(R u52 Z2553 52),Z3920⟩,⟨Z730,(R u96 Z1656 96),(R u120 Z2909 120),Z4021⟩⟩,⟨⟨(R u1 Z103 1),Z946,(R u36 Z2024 36),Z3512⟩,⟨(R u65 Z447 65),Z1180,Z2382,Z3820⟩,⟨Z566,(R u85 Z1481 85),(R (R Z2641 u116 116) u123 123),Z3942⟩,⟨Z776,(R u42 Z1729 42),(R u121 Z2981 121),Z4045⟩⟩,⟨⟨Z158,Z988,(R u57 Z2080 57),Z3578⟩,⟨Z480,(R u120 (R u96 Z1226 96) 120),Z2412,Z3864⟩,⟨(R Z614 u92 92),(R u96 Z1529 96),(R u37 (R u21 Z2710 21) 37),Z3967⟩,⟨Z807,(R u52 (R u36 Z1824 36) 52),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1915 37),Z3375⟩,⟨Z289,(R u21 Z1083 21),(R Z2217 u123 123),Z3708⟩,⟨Z528,(R Z1313 u58 58),Z2479,Z3900⟩,⟨Z683,Z1596,(R u120 Z2839 120),Z4001⟩⟩,⟨⟨(R u65 Z62 65),Z924,(R u101 Z1985 101),Z3458⟩,⟨Z378,(R u21 Z1142 21),(R (R Z2299 u46 46) u61 61),Z3760⟩,⟨Z550,Z1378,(R Z2588 u116 116),Z3924⟩,⟨Z737,(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z4027⟩⟩,⟨⟨(R u65 Z117 65),Z959,Z2046,Z3524⟩,⟨Z462,(R u96 Z1213 96),(R u63 Z2388 63),Z3825⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1490 85),(R Z2646 u123 123),Z3951⟩,⟨Z781,(R (R Z1762 u100 100) u106 106),(R (R Z3101 u92 92) u123 123),Z4055⟩⟩,⟨⟨Z172,(R Z1036 u92 92),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3602⟩,⟨Z496,(R u57 Z1239 57),Z2421,Z3874⟩,⟨Z618,(R u96 Z1540 96),(R u101 (R u85 Z2742 85) 101),Z3973⟩,⟨(R u96 Z811 96),(R u37 Z1875 37),(R u120 (R u96 Z3310 96) 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z3415⟩,⟨(R Z298 u69 69),(R u85 Z1104 85),(R Z2222 u123 123),Z3715⟩,⟨Z532,(R Z1336 u92 92),Z2486,Z3908⟩,⟨(R Z697 u46 46),(R u96 Z1640 96),(R u120 Z2893 120),Z4006⟩⟩,⟨⟨(R u65 Z67 65),Z929,(R u101 Z1996 101),Z3489⟩,⟨Z403,(R u85 Z1156 85),(R u101 Z2313 101),Z3769⟩,⟨Z556,(R (R Z1392 u92 92) u123 123),Z2592,Z3931⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),(R u121 Z2933 121),Z4034⟩⟩,⟨⟨(R u65 Z127 65),Z970,(R u120 Z2053 120),Z3564⟩,⟨Z471,(R u120 (R u96 Z1217 96) 120),(R u63 Z2394 63),Z3840⟩,⟨Z596,Z1506,(R u52 (R u36 Z2655 36) 52),Z3955⟩,⟨Z788,(R u36 Z1774 36),(R (R Z3155 u126 126) u127 127),Z4059⟩⟩,⟨⟨Z179,(R (R Z1041 u92 92) u116 116),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3612⟩,⟨(R Z510 u106 106),(R u121 Z1265 121),Z2435,Z3879⟩,⟨Z645,(R u63 Z1566 63),(R u62 Z2770 62),Z3981⟩,⟨(R u96 Z815 96),(R u101 Z1890 101),Z3321,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z820 96),(R u101 Z1896 101),Z3328⟩,⟨(R Z191 u100 100),(R u85 Z1066 85),(R (R Z2193 u44 44) u59 59),Z3661⟩,⟨Z517,(R u121 Z1280 121),(R (R Z2459 u46 46) u64 64),Z3885⟩,⟨Z654,(R Z1574 u32 32),(R u120 Z2795 120),Z3986⟩⟩,⟨⟨(R u1 Z38 1),Z901,Z1958,Z3433⟩,⟨Z334,(R u85 Z1110 85),(R (R Z2270 u100 100) u106 106),Z3724⟩,⟨Z542,Z1341,Z2541,Z3915⟩,⟨Z724,(R u96 (R Z1653 u92 92) 96),(R u120 (R Z2906 u116 116) 120),Z4017⟩⟩,⟨⟨Z88,Z941,Z2011,Z3505⟩,⟨Z429,(R u85 Z1169 85),(R (R Z2376 u106 106) u126 126),Z3810⟩,⟨Z563,(R u21 Z1461 21),Z2613,Z3937⟩,⟨Z773,(R u42 (R u36 Z1723 36) 42),(R (R u121 Z2945 121) u123 123),Z4042⟩⟩,⟨⟨(R u36 Z150 36),Z982,(R u57 (R u42 Z2070 42) 57),Z3574⟩,⟨(R u42 Z477 42),(R u96 Z1222 96),(R u63 Z2402 63),Z3860⟩,⟨Z609,(R u62 Z1520 62),(R u52 (R u36 Z2663 36) 52),Z3963⟩,⟨Z804,(R Z1814 u100 100),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z3339⟩,⟨Z285,(R u85 (R Z1075 u69 69) 85),Z2200,Z3668⟩,⟨Z521,(R (R Z1310 u28 28) u58 58),Z2472,Z3897⟩,⟨Z671,(R u96 Z1585 96),(R u63 Z2824 63),Z3998⟩⟩,⟨⟨(R u1 Z43 1),Z921,(R u37 Z1969 37),Z3443⟩,⟨(R Z352 u69 69),Z1129,Z2276,Z3756⟩,⟨Z546,(R (R Z1365 u28 28) u59 59),(R u52 Z2557 52),Z3921⟩,⟨Z731,(R u96 (R Z1657 u92 92) 96),(R u120 (R Z2910 u116 116) 120),Z4024⟩⟩,⟨⟨(R u1 Z104 1),Z953,Z2026,Z3517⟩,⟨(R u65 Z449 65),Z1182,Z2383,Z3821⟩,⟨Z567,(R u85 Z1482 85),(R (R Z2642 u116 116) u123 123),Z3943⟩,⟨Z777,(R u42 Z1732 42),Z3052,Z4047⟩⟩,⟨⟨(R u36 Z159 36),Z989,(R u121 Z2102 121),Z3579⟩,⟨Z486,(R u120 Z1227 120),Z2413,Z3866⟩,⟨(R Z615 u92 92),Z1532,(R u37 (R u21 Z2716 21) 37),Z3968⟩,⟨Z808,(R u52 (R u36 Z1830 36) 52),(R u120 Z3307 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3399⟩,⟨Z290,(R u21 Z1085 21),(R Z2219 u123 123),Z3710⟩,⟨Z529,(R (R Z1314 u28 28) u58 58),Z2483,Z3901⟩,⟨Z688,(R Z1605 u127 127),(R Z2858 u127 127),Z4002⟩⟩,⟨⟨(R u65 Z63 65),Z925,(R u101 Z1986 101),Z3465⟩,⟨Z383,(R u21 Z1144 21),(R u101 Z2304 101),Z3762⟩,⟨Z551,(R (R Z1389 u92 92) u123 123),(R Z2589 u116 116),Z3926⟩,⟨Z743,(R u37 (R u1 Z1672 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4028⟩⟩,⟨⟨(R u65 Z118 65),Z967,(R u120 Z2047 120),Z3525⟩,⟨(R u42 Z463 42),Z1214,Z2389,Z3830⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1493 85),(R u52 Z2649 52),Z3952⟩,⟨Z782,Z1765,(R (R (R Z3102 u92 92) u116 116) u123 123),Z4056⟩⟩,⟨⟨Z173,(R (R Z1037 u92 92) u116 116),(R (R (R u42 Z2139 42) u44 44) u46 46),Z3603⟩,⟨Z497,(R u57 Z1242 57),Z2426,Z3875⟩,⟨Z621,Z1543,(R u101 (R u85 Z2745 85) 101),Z3974⟩,⟨Z812,(R u37 Z1879 37),Z3317,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u101 Z1937 101),Z3424⟩,⟨Z305,(R u85 Z1106 85),Z2255,Z3716⟩,⟨Z533,(R Z1337 u92 92),Z2487,Z3909⟩,⟨Z718,(R u96 Z1641 96),(R u120 Z2894 120),Z4007⟩⟩,⟨⟨(R u65 Z68 65),Z930,(R u101 Z1997 101),Z3491⟩,⟨Z404,(R u85 Z1157 85),(R u101 Z2317 101),Z3773⟩,⟨Z557,(R Z1393 u123 123),(R Z2593 u116 116),Z3932⟩,⟨Z767,(R u101 (R u65 Z1698 65) 101),(R u121 Z2934 121),Z4036⟩⟩,⟨⟨(R u65 Z128 65),Z971,(R u120 Z2057 120),Z3566⟩,⟨(R u42 Z472 42),(R u120 Z1218 120),Z2395,Z3841⟩,⟨Z598,(R u62 Z1507 62),(R u52 Z2656 52),Z3956⟩,⟨Z790,Z1808,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨Z181,(R u21 Z1050 21),Z2170,Z3613⟩,⟨Z512,(R u121 Z1268 121),Z2444,Z3880⟩,⟨Z647,(R u63 Z1569 63),(R u62 Z2771 62),Z3982⟩,⟨Z816,(R u101 Z1891 101),Z3322,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4133,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z822 96),(R u101 Z1898 101),Z3331⟩,⟨(R Z270 u5 5),(R u85 Z1068 85),(R (R Z2194 u44 44) u59 59),Z3663⟩,⟨Z518,Z1282,(R (R Z2460 u44 44) u64 64),Z3886⟩,⟨Z657,(R u96 Z1580 96),(R Z2804 u126 126),Z3990⟩⟩,⟨⟨(R u1 Z39 1),Z903,(R u37 Z1959 37),Z3434⟩,⟨Z335,(R u85 Z1111 85),(R (R Z2271 u100 100) u106 106),Z3735⟩,⟨Z543,Z1353,(R u52 Z2542 52),Z3918⟩,⟨Z725,(R u96 (R Z1654 u92 92) 96),(R u120 (R Z2907 u116 116) 120),Z4018⟩⟩,⟨⟨(R u1 Z91 1),Z944,(R u36 Z2016 36),Z3506⟩,⟨(R u65 Z434 65),(R u85 Z1170 85),(R (R Z2378 u106 106) u126 126),Z3816⟩,⟨Z564,(R Z1470 u61 61),(R Z2620 u59 59),Z3940⟩,⟨Z774,(R u42 (R u36 Z1726 36) 42),(R u121 Z2974 121),Z4043⟩⟩,⟨⟨Z155,Z983,(R u57 (R u42 Z2074 42) 57),Z3575⟩,⟨(R u42 Z478 42),(R u120 (R u96 Z1223 96) 120),Z2404,Z3861⟩,⟨(R Z612 u92 92),(R Z1521 u32 32),(R u52 (R u36 Z2667 36) 52),Z3964⟩,⟨Z805,(R u52 (R u36 Z1821 36) 52),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z3341⟩,⟨Z287,Z1076,Z2201,Z3670⟩,⟨Z522,(R (R Z1311 u28 28) u58 58),Z2475,Z3898⟩,⟨Z674,(R u96 Z1587 96),(R Z2829 u56 56),Z3999⟩⟩,⟨⟨(R u1 Z44 1),Z922,(R u37 Z1970 37),Z3445⟩,⟨Z353,(R u21 Z1133 21),(R u37 Z2287 37),Z3758⟩,⟨Z547,(R (R Z1366 u28 28) u59 59),Z2560,Z3922⟩,⟨Z734,(R u96 (R Z1658 u92 92) 96),(R u120 (R Z2911 u116 116) 120),Z4025⟩⟩,⟨⟨(R u65 Z115 65),Z954,(R u36 Z2029 36),Z3519⟩,⟨Z455,Z1188,(R u63 Z2385 63),Z3823⟩,⟨(R Z587 u44 44),(R u85 Z1487 85),(R (R Z2644 u116 116) u123 123),Z3944⟩,⟨Z778,Z1757,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4051⟩⟩,⟨⟨(R u36 Z160 36),(R Z1010 u28 28),(R u121 Z2106 121),Z3589⟩,⟨Z488,(R u120 (R u96 Z1228 96) 120),Z2415,Z3868⟩,⟨(R Z616 u92 92),(R u96 Z1537 96),(R u37 (R u21 Z2719 21) 37),Z3971⟩,⟨(R u96 Z809 96),(R u52 (R u36 Z1837 36) 52),(R u120 (R u96 Z3308 96) 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z3408⟩,⟨Z293,(R u21 Z1086 21),(R Z2220 u123 123),Z3712⟩,⟨Z530,Z1331,Z2484,Z3902⟩,⟨(R Z694 u46 46),(R u96 Z1635 96),(R u120 Z2887 120),Z4003⟩⟩,⟨⟨(R u65 Z64 65),Z926,(R u101 Z1988 101),Z3473⟩,⟨Z389,(R u21 Z1145 21),(R u101 Z2307 101),Z3763⟩,⟨Z554,(R (R Z1390 u92 92) u123 123),(R Z2590 u116 116),Z3927⟩,⟨Z750,(R u37 (R u1 Z1677 1) 37),(R u121 Z2931 121),Z4029⟩⟩,⟨⟨(R u65 Z125 65),Z968,(R u120 Z2051 120),Z3539⟩,⟨(R u42 Z466 42),(R u120 Z1215 120),(R u63 Z2390 63),Z3833⟩,⟨(R (R Z591 u28 28) u44 44),Z1496,(R u52 (R u36 Z2650 36) 52),Z3953⟩,⟨Z784,(R u36 Z1770 36),(R (R (R Z3103 u92 92) u116 116) u123 123),Z4057⟩⟩,⟨⟨Z175,(R (R Z1039 u92 92) u116 116),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3608⟩,⟨Z499,(R u57 Z1245 57),(R Z2429 u127 127),Z3876⟩,⟨(R Z642 u5 5),(R Z1551 u126 126),(R u101 (R u85 Z2746 85) 101),Z3975⟩,⟨(R u96 Z813 96),(R u37 (R Z1888 u5 5) 37),Z3318,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u101 Z1938 101),Z3425⟩,⟨Z308,(R u85 Z1107 85),Z2256,Z3718⟩,⟨Z534,(R Z1338 u92 92),Z2488,Z3910⟩,⟨Z720,(R u96 Z1642 96),(R u120 Z2895 120),Z4008⟩⟩,⟨⟨(R u65 Z69 65),Z932,(R u101 Z1999 101),Z3498⟩,⟨Z405,(R u85 Z1166 85),Z2325,Z3774⟩,⟨Z558,Z1447,Z2594,Z3933⟩,⟨Z770,(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),Z4037⟩⟩,⟨⟨(R u65 Z129 65),Z972,(R Z2059 u100 100),Z3569⟩,⟨Z473,(R u96 Z1219 96),(R u63 Z2398 63),Z3854⟩,⟨Z600,(R u62 Z1510 62),(R u52 (R u36 Z2657 36) 52),Z3958⟩,⟨Z792,Z1809,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨Z184,(R u21 (R Z1059 u5 5) 21),Z2183,Z3620⟩,⟨Z513,(R u121 Z1271 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3881⟩,⟨Z648,(R u63 Z1571 63),(R Z2776 u56 56),Z3983⟩,⟨(R u96 Z817 96),(R u101 Z1892 101),Z3323,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4134,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u96 Z823 96),(R u101 (R Z1904 u69 69) 101),Z3333⟩,⟨(R Z272 u5 5),(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3665⟩,⟨Z519,Z1288,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3895⟩,⟨(R Z669 u69 69),(R u96 Z1582 96),Z2806,Z3991⟩⟩,⟨⟨(R u1 Z40 1),Z906,(R u37 Z1960 37),Z3437⟩,⟨Z343,(R u85 Z1112 85),(R (R Z2273 u100 100) u106 106),Z3739⟩,⟨Z544,(R (R Z1363 u28 28) u59 59),Z2548,Z3919⟩,⟨Z727,(R u96 (R Z1655 u92 92) 96),(R u120 (R Z2908 u116 116) 120),Z4020⟩⟩,⟨⟨(R u1 Z102 1),Z945,(R u36 Z2022 36),Z3509⟩,⟨(R u65 Z441 65),(R u85 Z1171 85),(R (R Z2381 u106 106) u126 126),Z3817⟩,⟨Z565,(R u85 Z1475 85),Z2639,Z3941⟩,⟨Z775,(R u42 (R u36 Z1727 36) 42),(R u121 Z2976 121),Z4044⟩⟩,⟨⟨(R u36 Z156 36),Z985,(R u57 Z2076 57),Z3577⟩,⟨(R u42 Z479 42),(R u96 Z1225 96),Z2409,Z3863⟩,⟨Z613,(R u96 Z1527 96),Z2700,Z3965⟩,⟨(R u96 Z806 96),(R u36 Z1822 36),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z3372⟩,⟨Z288,(R u21 Z1081 21),Z2205,Z3707⟩,⟨Z525,(R (R Z1312 u28 28) u58 58),Z2476,Z3899⟩,⟨Z677,Z1591,(R u120 Z2838 120),Z4000⟩⟩,⟨⟨(R u1 Z45 1),Z923,(R u37 Z1972 37),Z3456⟩,⟨Z375,(R u21 Z1140 21),(R u37 Z2291 37),Z3759⟩,⟨Z548,(R Z1367 u59 59),(R Z2566 u58 58),Z3923⟩,⟨Z736,Z1659,(R u57 Z2927 57),Z4026⟩⟩,⟨⟨(R u65 Z116 65),Z956,(R u120 Z2045 120),Z3521⟩,⟨Z459,Z1194,Z2387,Z3824⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1488 85),(R (R Z2645 u116 116) u123 123),Z3945⟩,⟨Z779,(R (R Z1760 u100 100) u106 106),(R (R (R Z3100 u92 92) u116 116) u123 123),Z4052⟩⟩,⟨⟨(R u36 Z161 36),Z1021,(R Z2112 u106 106),Z3598⟩,⟨Z491,Z1235,Z2417,Z3873⟩,⟨(R Z617 u92 92),(R u96 Z1538 96),(R u101 (R u85 Z2736 85) 101),Z3972⟩,⟨Z810,(R (R u36 Z1840 36) u44 44),(R u96 Z3309 96),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z3412⟩,⟨(R Z296 u69 69),(R u85 Z1103 85),(R Z2221 u123 123),Z3713⟩,⟨Z531,(R Z1335 u92 92),Z2485,Z3905⟩,⟨(R Z696 u46 46),(R u96 Z1636 96),(R u120 Z2889 120),Z4004⟩⟩,⟨⟨(R u65 Z65 65),Z927,(R u101 Z1995 101),Z3488⟩,⟨Z400,Z1154,(R u101 Z2311 101),Z3764⟩,⟨Z555,(R (R Z1391 u92 92) u123 123),(R Z2591 u116 116),Z3930⟩,⟨Z762,(R u37 (R u1 Z1678 1) 37),(R u121 Z2932 121),Z4031⟩⟩,⟨⟨(R u65 Z126 65),Z969,Z2052,Z3563⟩,⟨(R u42 Z469 42),(R u96 Z1216 96),(R u63 Z2392 63),Z3835⟩,⟨Z592,Z1500,(R u52 Z2651 52),Z3954⟩,⟨Z786,(R u36 Z1773 36),(R u121 Z3150 121),Z4058⟩⟩,⟨⟨Z178,(R (R Z1040 u92 92) u116 116),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3611⟩,⟨Z502,(R u57 Z1251 57),(R Z2432 u127 127),Z3878⟩,⟨(R Z643 u5 5),Z1553,Z2753,Z3978⟩,⟨Z814,(R u101 Z1889 101),Z3319,Z4098⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,Z897,(R u101 Z1939 101),Z3427⟩,⟨Z309,(R u85 Z1108 85),Z2259,Z3719⟩,⟨Z539,Z1339,Z2511,Z3911⟩,⟨Z721,(R u96 Z1646 96),(R u120 Z2899 120),Z4011⟩⟩,⟨⟨(R u65 Z70 65),Z934,(R u101 Z2000 101),Z3500⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),Z2359,Z3780⟩,⟨Z561,(R u21 Z1449 21),(R u52 Z2598 52),Z3934⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z980,Z2064,Z3570⟩,⟨(R u42 Z474 42),Z1220,(R u63 Z2399 63),Z3858⟩,⟨Z604,(R u62 Z1518 62),(R u52 (R u36 Z2661 36) 52),Z3961⟩,⟨Z795,Z1811,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z4083⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1060 85),Z2185,Z3654⟩,⟨Z515,(R u121 Z1274 121),(R (R Z2457 u44 44) u46 46),Z3882⟩,⟨Z650,(R u63 Z1572 63),(R u120 Z2791 120),Z3984⟩,⟨Z818,(R u101 Z1894 101),Z3325,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
