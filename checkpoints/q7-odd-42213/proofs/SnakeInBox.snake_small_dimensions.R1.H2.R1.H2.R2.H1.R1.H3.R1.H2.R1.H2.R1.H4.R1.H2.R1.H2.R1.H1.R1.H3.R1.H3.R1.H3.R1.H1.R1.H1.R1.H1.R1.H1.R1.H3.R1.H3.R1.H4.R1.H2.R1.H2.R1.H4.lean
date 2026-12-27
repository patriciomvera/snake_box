import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2720782 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560081976655523119240) (lf 14966972559) (lf 3309863)) (node (lf 95117487743109) (lf 97318390276241) (lf 121510666338508) (lf 10200834072)) (node (lf 47832447000599) (lf 35738356244535) (lf 136904835915945) (lf 12080472116)) (node (lf 999903581619536014) (lf 117111747289221) (lf 8255283293) (lf 139654620758136))) (node (node (lf 2483101701) (lf 1532067) (lf 50583239802900) (lf 3277119)) (node (lf 1187857) (lf 32988906012692) (lf 17114587343) (lf 1376419)) (node (lf 14429642899) (lf 12953575599) (lf 893005) (lf 116561118134336)) (node (lf 12953329809) (lf 127008023044231) (lf 141304358887615) (lf 12953329809))) (node (node (lf 2617319431) (lf 15906218125) (lf 122609976533143) (lf 3293515)) (node (lf 3025491222364862709779) (lf 12752183462) (lf 468429893160960036) (lf 15302156388)) (node (lf 119307280507017) (lf 35738289143856) (lf 131407143362735) (lf 1597547)) (node (lf 125905692598437) (lf 1794243) (lf 3260675) (lf 125905692598437))) (node (node (lf 1140924423) (lf 16040452263) (lf 6376087635) (lf 3187075)) (node (lf 117108257235091) (lf 4362575931) (lf 130857454854310) (lf 14228455508)) (node (lf 846764701211852940) (lf 565315) (lf 2040037) (lf 15772336214)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 3195163) (lf 127005875314855)))) (node (node (node (lf 9518817198302440767492) (lf 385069) (lf 14027423888) (lf 3260715)) (node (lf 11610988677) (lf 797232803100295312) (lf 6376054863) (lf 100065759117336)) (node (lf 10256777027746147745798) (lf 69823350956079) (lf 136355080077480) (lf 105565330604086)) (node (lf 2214797329) (lf 5839118407) (lf 8188166236) (lf 2214797329))) (node (node (lf 4630814725) (lf 3288703013) (lf 121510599237781) (lf 3178821)) (node (lf 114909770817673) (lf 103366241058964) (lf 6308986912) (lf 12215148598)) (node (lf 14429905047) (lf 140200551866551) (lf 130307833036972) (lf 12885778496)) (node (lf 417827) (lf 6979895364) (lf 140754602934462) (lf 417827))) (node (node (lf 4765048839) (lf 4228259887) (lf 118761685827734) (lf 3277139)) (node (lf 1220629) (lf 1531963) (lf 61029808365639) (lf 1925155)) (node (lf 972865490711134356) (lf 35738154827808) (lf 7315726385) (lf 17046683715)) (node (lf 99517413499013) (lf 6241755205) (lf 3178761) (lf 99517413499013))) (node (node (lf 1677860873) (lf 8781505959783715618958) (lf 14967070875) (lf 11275468816)) (node (lf 12147957909) (lf 4362575917) (lf 1908841) (lf 1376363)) (node (lf 990895282853150860) (lf 1614019) (lf 1876149) (lf 15301697636)) (node (lf 6715398561535624495238) (lf 5302181903) (lf 3293473) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 876603) (lf 6107619411) (lf 3211569)) (node (lf 9731956871) (lf 3557187603) (lf 69825364418639) (lf 117657945423896)) (node (lf 118207768879251) (lf 11732696719620923932718) (lf 876643) (lf 125356540198966)) (node (lf 1319065) (lf 5839052807) (lf 2089087) (lf 1319065))) (node (node (lf 13221568645) (lf 7315234853) (lf 52232641470487) (lf 3342661)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 106993846205060452603936802) (lf 1597475)) (node (lf 13745439023113) (lf 17114325175) (lf 7449927727) (lf 14227767363)) (node (lf 1351717) (lf 6979878920) (lf 17249059064) (lf 1351717))) (node (node (lf 10134610055) (lf 7449468967) (lf 136903762043033) (lf 3162467)) (node (lf 29138736029701) (lf 4228341787) (lf 495453140528414790) (lf 16644333688)) (node (lf 155037179789339) (lf 141300197630113) (lf 7248609328) (lf 126458065109076)) (node (lf 56628540203047) (lf 14027432133) (lf 3178773) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 4362477613) (lf 761947) (lf 13087408144)) (node (lf 12147925125) (lf 12953559227) (lf 8121032807) (lf 100067638165556)) (node (lf 12819062927) (lf 6778626117) (lf 141303956185305) (lf 15435915366)) (node (lf 128104447402149) (lf 14027448519) (lf 3227941) (lf 128104447402149)))) (node (node (node (lf 1597587) (lf 1925293) (lf 1744981) (lf 3277107)) (node (lf 11745222791) (lf 1482805) (lf 17114587355) (lf 15771828248)) (node (lf 100615582834823) (lf 140200686117051) (lf 1941613) (lf 136351656640566)) (node (lf 12953329817) (lf 56630687883271) (lf 69827176546366) (lf 12953329817))) (node (node (lf 13221666949) (lf 15906250925) (lf 47834259308566) (lf 3162443)) (node (lf 5570207763) (lf 34088551759894) (lf 55531981545509) (lf 14228414548)) (node (lf 13745371906056) (lf 35738356260913) (lf 69826438291503) (lf 15301640259)) (node (lf 10773132750418740527108) (lf 1925325) (lf 3187075) (lf 10773132750418740527108))) (node (node (lf 13355901063) (lf 11879702695) (lf 136354006220952) (lf 3244399)) (node (lf 10182836929063844724740) (lf 12819325083) (lf 131407277777095) (lf 12215189558)) (node (lf 12684845205) (lf 9445602264933595480224) (lf 811091) (lf 139652204838996)) (node (lf 100617059377319) (lf 14832738501) (lf 3326229) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 761933) (lf 126453501706256)) (node (lf 30238247673875) (lf 12953559213) (lf 860261) (lf 116560312827956)) (node (lf 855771900466610318) (lf 6778560517) (lf 1007675) (lf 16643981419)) (node (lf 128104984289445) (lf 14966972615) (lf 3162407) (lf 128104984289445))))) (node (node (node (node (lf 155655) (lf 1044928033423917192) (lf 16040714383) (lf 3162411)) (node (lf 112709673787525) (lf 106114751766673) (lf 1826911) (lf 10939990040)) (node (lf 47832446984211) (lf 69823350956091) (lf 136904835899561) (lf 15772057652)) (node (lf 999903581216882830) (lf 954875284410613892) (lf 8255283261) (lf 999903581216882830))) (node (node (lf 4630585349) (lf 1925307) (lf 46734747664404) (lf 3309887)) (node (lf 26940249612297) (lf 29140413874196) (lf 1144036915530088654) (lf 12080021539)) (node (lf 118209782145171) (lf 140200686117039) (lf 892973) (lf 117660629778496)) (node (lf 1335331) (lf 963883583311200390) (lf 141304358756543) (lf 1335331))) (node (node (lf 4764803079) (lf 8707709976289488437388) (lf 122060287959238) (lf 3342667)) (node (lf 10134659219) (lf 12752183446) (lf 486445941139210276) (lf 15435874339)) (node (lf 119307280490633) (lf 35738289143840) (lf 1076488969238724782) (lf 1925315)) (node (lf 99517145063557) (lf 1925339) (lf 3293443) (lf 99517145063557))) (node (node (lf 1677795335) (lf 12819226767) (lf 6376087579) (lf 3219847)) (node (lf 12147925139) (lf 4094124085) (lf 1071984270166769830) (lf 14362673238)) (node (lf 990879889287708812) (lf 581699) (lf 2040021) (lf 136353804124246)) (node (lf 127004935774343) (lf 1695823) (lf 3326235) (lf 127004935774343)))) (node (node (node (lf 1106053) (lf 483373) (lf 5839167571) (lf 3309867)) (node (lf 13758472325) (lf 864788446912544912) (lf 8523604055) (lf 105563317338136)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 1925227) (lf 13087719478)) (node (lf 4362346521) (lf 6912860231) (lf 8188166204) (lf 4362346521))) (node (node (lf 9463472261) (lf 4094042157) (lf 990910679573102740) (lf 3227973)) (node (lf 6493974569610265067656) (lf 1499191) (lf 770080) (lf 12885426211)) (node (lf 118209782145159) (lf 17114325179) (lf 1957999) (lf 15772155968)) (node (lf 811043) (lf 4698177544) (lf 1153061708313116862) (lf 811043))) (node (node (lf 10134560903) (lf 7449485359) (lf 122060220711062) (lf 3211615)) (node (lf 29138736029715) (lf 4228358203) (lf 61029808365607) (lf 1335403)) (node (lf 972861642219094152) (lf 141300197744817) (lf 7382859880) (lf 17047249022)) (node (lf 125905692565637) (lf 7315497029) (lf 3211529) (lf 125905692565637))) (node (node (lf 9739988966106397196292) (lf 1450033) (lf 122060556427418) (lf 98965710602256)) (node (lf 14295441557) (lf 4094074925) (lf 7047274597) (lf 1925288)) (node (lf 12819112087) (lf 1630403) (lf 1745077) (lf 15772450916)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 3326241) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 5839151123) (lf 3244337)) (node (lf 113809185431687) (lf 3959873587) (lf 12913288357382577635406) (lf 125354526933016)) (node (lf 10268893319) (lf 11732696719070832541742) (lf 1007723) (lf 126456051843126)) (node (lf 1319057) (lf 6912794631) (lf 69827243532351) (lf 1319057))) (node (node (lf 10000375941) (lf 7315365933) (lf 52232641372183) (lf 3211591)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 1876069) (lf 1335363)) (node (lf 18143619768329) (lf 17114325167) (lf 8523735119) (lf 14228676692)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 17249059008) (lf 29140078338053))) (node (node (lf 11208351879) (lf 4228243471) (lf 136903762026649) (lf 3195235)) (node (lf 46730922074117) (lf 4501284810151336230938) (lf 495453140528414758) (lf 17046683683)) (node (lf 1269907) (lf 869299194305052832) (lf 1007715) (lf 14227955796)) (node (lf 56628540137479) (lf 14832771277) (lf 3227925) (lf 56628540137479))) (node (node (lf 84122371432581) (lf 3288702993) (lf 6241869909) (lf 116557896908816)) (node (lf 14295408773) (lf 12685107381) (lf 860263) (lf 105565196386356)) (node (lf 14966546575) (lf 5167947781) (lf 140754200363224) (lf 15772467302)) (node (lf 97318121824393) (lf 14966989007) (lf 3260709) (lf 97318121824393)))) (node (node (node (lf 873787397950718084) (lf 1433763) (lf 51132995624981) (lf 3178813)) (node (lf 13892706439) (lf 33538661834773) (lf 140202699579599) (lf 136349643374616)) (node (lf 118207768879239) (lf 106115691372719) (lf 893029) (lf 139650191573046)) (node (lf 12953329809) (lf 98531217821735768159698950) (lf 69827176415294) (lf 12953329809))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 51682885550102) (lf 3195211)) (node (lf 1812127763) (lf 279253416822489110) (lf 59930162274341) (lf 14362001443)) (node (lf 17593863946248) (lf 35738356260897) (lf 110621361574202983892762670) (lf 15302418532)) (node (lf 10773348923200854310916) (lf 1695939) (lf 3195139) (lf 10773348923200854310916))) (node (node (lf 13356032135) (lf 16040468655) (lf 136354006204568) (lf 3285391)) (node (lf 10182981044251920580612) (lf 104466222637210) (lf 128108608413863) (lf 12886278208)) (node (lf 12684845197) (lf 1153027620231053472) (lf 811059) (lf 125358687682646)) (node (lf 96218610196615) (lf 13758931085) (lf 3211543) (lf 96218610196615))) (node (node (lf 684626317392527492) (lf 97318524493969) (lf 6241820749) (lf 15771762704)) (node (lf 47830433718291) (lf 12685058221) (lf 8121032805) (lf 117659824472116)) (node (lf 999887088542466190) (lf 55531042086981) (lf 8523833435) (lf 16644923512)) (node (lf 128104984289417) (lf 16040714439) (lf 3211559) (lf 128104984289417))))) (node (node (node (node (lf 286727) (lf 1044931881915957384) (lf 14027440332) (lf 3195179)) (node (lf 11611021453) (lf 106114751733905) (lf 6376087639) (lf 11275534360)) (node (lf 47832446984199) (lf 35738356211759) (lf 136355080093924) (lf 136351522422836)) (node (lf 1318945) (lf 1026932878448541828) (lf 8255152189) (lf 1318945))) (node (node (lf 2483200005) (lf 1053944579064430754) (lf 50583239688212) (lf 3326271)) (node (lf 97316511015053) (lf 270245118056103956) (lf 6376103969) (lf 12080930868)) (node (lf 12282159239) (lf 17114341567) (lf 7315693645) (lf 125357211287616)) (node (lf 303139) (lf 1035941177349128326) (lf 140754603065566) (lf 303139))) (node (node (lf 2617434119) (lf 1433647) (lf 999917878962077846) (lf 3162451)) (node (lf 10403094675) (lf 12282282134) (lf 1062977070777794724) (lf 15436374118)) (node (lf 720660063086346376) (lf 292768064666468384) (lf 1144045712696787118) (lf 16643981379)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 3326211) (lf 125906229469349))) (node (node (lf 1140924421) (lf 16040583343) (lf 14967087323) (lf 83572547584016)) (node (lf 14295408787) (lf 35738221977645) (lf 127558852591782) (lf 15302197348)) (node (lf 990895282853200020) (lf 680003) (lf 2039989) (lf 139652339056726)) (node (lf 127005875364007) (lf 6375989319) (lf 3211553) (lf 127005875364007)))) (node (node (node (lf 1335429) (lf 385059) (lf 6107603027) (lf 3326251)) (node (lf 13758734477) (lf 3691421747) (lf 8523604047) (lf 13087473688)) (node (lf 10268893331) (lf 69823216672815) (lf 893035) (lf 116560447045686)) (node (lf 4362346513) (lf 5302181895) (lf 8188035132) (lf 4362346513))) (node (node (lf 10000343173) (lf 7315267629) (lf 1761367) (lf 3260741)) (node (lf 7674566190327676371080) (lf 34638307680295) (lf 753696) (lf 12886237248)) (node (lf 1253401) (lf 12819292335) (lf 8523735143) (lf 136352327729216)) (node (lf 1351843) (lf 57179302821896) (lf 140203706269886) (lf 1351843))) (node (node (lf 11208302727) (lf 4228243495) (lf 136903762043093) (lf 3318163)) (node (lf 46730922074131) (lf 4094124083) (lf 56631493189671) (lf 1925283)) (node (lf 972865490711134344) (lf 141300197744801) (lf 60480388137008) (lf 117661971955796)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 3293449) (lf 8412526040113556504708))) (node (node (lf 84122371432583) (lf 4362477615) (lf 1810525) (lf 100065222246416)) (node (lf 99516071190661) (lf 11658630518499585720364) (lf 66527500755045) (lf 16644374648)) (node (lf 10403111055) (lf 1613893) (lf 2039929) (lf 136354743648356)) (node (lf 8486322024707295297670) (lf 7449731087) (lf 3178789) (lf 8486322024707295297670)))) (node (node (node (lf 1597575) (lf 1433773) (lf 6107586579) (lf 3309873)) (node (lf 11745239183) (lf 3691405331) (lf 140202699612375) (lf 126454038577176)) (node (lf 12282175639) (lf 106115691405495) (lf 1941739) (lf 12214689846)) (node (lf 1581217) (lf 56630687948871) (lf 69826438225983) (lf 1581217))) (node (node (lf 13221601413) (lf 11879686309) (lf 51682885648454) (lf 3227975)) (node (lf 1204243) (lf 34088551858198) (lf 59930162520133) (lf 1597603)) (node (lf 18143619751945) (lf 9371810785588751548590) (lf 8523735087) (lf 14362001475)) (node (lf 55528894341157) (lf 1695949) (lf 17249009856) (lf 55528894341157))) (node (node (lf 13355835527) (lf 7449600047) (lf 136354006221012) (lf 3309923)) (node (lf 46732801155093) (lf 12819341499) (lf 468430992672604198) (lf 17046986878)) (node (lf 1532059) (lf 1153027620231151792) (lf 1007699) (lf 15772319828)) (node (lf 10846928735012479320070) (lf 15906513101) (lf 3277077) (lf 10846928735012479320070))) (node (node (lf 92918464454789) (lf 4362477585) (lf 6241820749) (lf 117657408552976)) (node (lf 14295670933) (lf 106115557138605) (lf 8121032807) (lf 12080144436)) (node (lf 14966841499) (lf 6778691653) (lf 1040507) (lf 136354877866086)) (node (lf 128104984289447) (lf 16040730831) (lf 3309861) (lf 128104984289447)))) (node (node (node (lf 1089541) (lf 1532079) (lf 51132995510293) (lf 3211583)) (node (lf 13892968591) (lf 33538661720085) (lf 14967038159) (lf 139648178307096)) (node (lf 118209782161559) (lf 12953575607) (lf 7315693645) (lf 12885450816)) (node (lf 10805780625) (lf 127008023109831) (lf 69826371108926) (lf 10805780625))) (node (node (lf 1105927) (lf 12684992653) (lf 122610110881991) (lf 3244363)) (node (lf 3422740499) (lf 105015642742935) (lf 486445941139456068) (lf 14362632278)) (node (lf 17593863929864) (lf 35738356162593) (lf 140203773452495) (lf 15436636262)) (node (lf 99517413531813) (lf 1794255) (lf 3227907) (lf 99517413531813))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 6376104027) (lf 3342703)) (node (lf 10182981059645083369476) (lf 1548349) (lf 131407143297191) (lf 1376323)) (node (lf 14832328845) (lf 1153027620096835744) (lf 679987) (lf 126458199326806)) (node (lf 127005338443943) (lf 14832738445) (lf 3227927) (lf 127005338443943))) (node (node (lf 1206988890464952324) (lf 106114751783057) (lf 14832853205) (lf 136349106503696)) (node (lf 30238247673863) (lf 864795044787683500) (lf 991337) (lf 125356405981236)) (node (lf 999903581619568790) (lf 55531042021381) (lf 8523833403) (lf 17046683755)) (node (lf 792726454291169416) (lf 13893165199) (lf 3227943) (lf 792726454291169416))))) (node (node (node (node (lf 286739) (lf 1044931881915941000) (lf 14027440272) (lf 3244331)) (node (lf 13758505101) (lf 864788446912544936) (lf 8523604059) (lf 98966247473176)) (node (lf 10256632912558071889926) (lf 69823350956087) (lf 136355080093864) (lf 139650057355316)) (node (lf 35736342700049) (lf 1630279) (lf 7315628093) (lf 35736342700049))) (node (node (lf 4630683653) (lf 1417261) (lf 121510599237829) (lf 3350935)) (node (lf 114908697059465) (lf 32988905898004) (lf 770140) (lf 12214255651)) (node (lf 14429642887) (lf 12819325111) (lf 7315693613) (lf 126456722931776)) (node (lf 319523) (lf 1035945575395639430) (lf 140754603065534) (lf 319523))) (node (node (lf 4764917767) (lf 3288719399) (lf 122060287959190) (lf 3227987)) (node (lf 84672462880915) (lf 104465886920854) (lf 1892455) (lf 876579)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 7449976881) (lf 16644595832)) (node (lf 125905424130181) (lf 1679437) (lf 3350935) (lf 125905424130181))) (node (node (lf 1677795333) (lf 16040452239) (lf 14832853147) (lf 10939924496)) (node (lf 10268876933) (lf 4362575925) (lf 130857387475110) (lf 15436415078)) (node (lf 990895282853200012) (lf 811075) (lf 1876181) (lf 126459138850916)) (node (lf 127005875298439) (lf 7449731143) (lf 3244321) (lf 127005875298439)))) (node (node (node (lf 1597573) (lf 483363) (lf 5704933395) (lf 3178801)) (node (lf 918828891648401540) (lf 3959857203) (lf 69825364451415) (lf 116558433779736)) (node (lf 100615582834835) (lf 11732417495893935570990) (lf 909419) (lf 117659958689846)) (node (lf 1297071879269580816) (lf 6912925767) (lf 7248511036) (lf 1297071879269580816))) (node (node (lf 11074084997) (lf 4094009381) (lf 52232641470535) (lf 3293509)) (node (lf 7674638256168252850316) (lf 34638307680279) (lf 6913040483) (lf 548899)) (node (lf 18143619768341) (lf 140200551833775) (lf 7449927759) (lf 139650862661696)) (node (lf 1368227) (lf 6979895304) (lf 141304358969537) (lf 1368227))) (node (node (lf 13355786375) (lf 3154436111) (lf 119311441764505) (lf 3342687)) (node (lf 46732801122323) (lf 4228341811) (lf 61029808136231) (lf 16643981347)) (node (lf 972865490711117960) (lf 141300197728433) (lf 7382827056) (lf 125358553464916)) (node (lf 1368103) (lf 486439342458830860) (lf 3178765) (lf 1368103))) (node (node (lf 92918464454791) (lf 3288719377) (lf 6241869909) (lf 105562780467216)) (node (lf 117108257235077) (lf 106115557187765) (lf 7047274597) (lf 17047027838)) (node (lf 12819062935) (lf 5704884293) (lf 17249018073) (lf 139653278580836)) (node (lf 97318121824421) (lf 495447641359433742) (lf 3195173) (lf 97318121824421)))) (node (node (node (lf 1335443) (lf 1417379) (lf 102157552558725185994768402) (lf 3326257)) (node (lf 13892722831) (lf 92484965266054652776169490) (lf 14967070935) (lf 10201423896)) (node (lf 14429659287) (lf 12953575611) (lf 1958123) (lf 15772074038)) (node (lf 10805780625) (lf 56630151012359) (lf 69827176546398) (lf 10805780625))) (node (node (lf 11074183301) (lf 12685025453) (lf 51682885648406) (lf 3293511)) (node (lf 1543675923) (lf 30239925518358) (lf 59930162520101) (lf 14227767331)) (node (lf 17593863946260) (lf 1581121) (lf 69826438291535) (lf 14362894422)) (node (lf 55528894275589) (lf 1679555) (lf 3162371) (lf 55528894275589))) (node (node (lf 11208417415) (lf 4058562945784431820814) (lf 119311374647448) (lf 3342691)) (node (lf 46732801122309) (lf 12685107355) (lf 495453140528185382) (lf 12080971828)) (node (lf 1794203) (lf 1153027620231151776) (lf 1007667) (lf 136353669906516)) (node (lf 10847144907794593103878) (lf 14027432077) (lf 3293461) (lf 10847144907794593103878))) (node (node (lf 92919001325701) (lf 11215908654132681342992) (lf 761941) (lf 125353990062096)) (node (lf 1237015) (lf 12953559221) (lf 8121032805) (lf 13087703092)) (node (lf 12819030159) (lf 5704818693) (lf 1007707) (lf 139653412798566)) (node (lf 97318121808009) (lf 14027448463) (lf 3326245) (lf 97318121808009)))) (node (node (node (lf 1409359877) (lf 1925295) (lf 50583239802948) (lf 3244351)) (node (lf 927837190414786694) (lf 32988906012708) (lf 17114587351) (lf 1376291)) (node (lf 12282159251) (lf 140200686117047) (lf 7315693613) (lf 13087801408)) (node (lf 12953329817) (lf 118211393151111) (lf 141304358887647) (lf 12953329817))) (node (node (lf 1543577607) (lf 15906349229) (lf 119311441649815) (lf 3260747)) (node (lf 5570224147) (lf 104465886920854) (lf 486445941139456036) (lf 15301640227)) (node (lf 119307280507029) (lf 35738221944865) (lf 140203773452463) (lf 1925187)) (node (lf 95119098552453) (lf 1925327) (lf 3252619) (lf 95119098552453))) (node (node (lf 1122313) (lf 11745419407) (lf 6241869907) (lf 3252619)) (node (lf 10268876947) (lf 35738222026805) (lf 130857454854342) (lf 1597608)) (node (lf 14832607387) (lf 1597507) (lf 67076786634802) (lf 14362173526)) (node (lf 100616656707719) (lf 15906480269) (lf 3277079) (lf 100616656707719))) (node (node (lf 9731940485) (lf 106114751766697) (lf 14832804045) (lf 139647641436176)) (node (lf 47830433718279) (lf 1564735) (lf 128108608659625) (lf 126455917625396)) (node (lf 999903581619568782) (lf 97926681115943859833552900) (lf 8255135803) (lf 17047576702)) (node (lf 1044931881915957412) (lf 16040845519) (lf 3260711) (lf 1044931881915957412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d23c1c38f0869 0x1e1e1ca87858912 0xaa23c4c4f10e25 0x72607881c905f6) (w 0x1e2e07881c30551 0x10da3c6c5750b35 0x155420f478f8816 0x13e426147918b12)) (q (w 0x8923c9c51b06ea 0x166a18cc3190646 0x35415047958aaa 0xada3ccc28d0f2f) (w 0x6ea3cdc4d50ab6 0x242db85b90bda 0x1e7e0f983528f3b 0x4da3d0c267013d))) (q (q (w 0x14b42cc47a38202 0x1e9e034813a8f4b 0x10da3d4c5570569 0xa3415a47ab8aba) (w 0x1ebe20584208f5b 0x6a3d8c117088d 0x17fa3d9c10d0226 0xc8411245ff8cb6)) (q (w 0x6640a647b5862e 0x1ee625784d08f6f 0x10d23ddc6630c75 0x13c42a747bd8816) (w 0xc9418e871a8f7f 0x1f0e19882be8f83 0xb0a3e2c5590981 0x15d42cb47c78662)))) (q (q (q (w 0x1f2e2aa85968f93 0x102c21147cd886a 0x1f462ba85988f9f 0x15d43e9c3070b35) (w 0x178633185e08fab 0x41a3ebc1910299 0x6440bc41078bb6 0x1f6e2ed81088fb3)) (q (w 0x8923eec1910289 0xa3415147df84fe 0x94c12782b28fc3 0x94e0c8817a849f) (w 0x19023f1c49f0889 0x84c1d9860b0c9a 0x1f9e0ef82c48fcb 0x1f323f4c5650dad))) (q (q (w 0xaa21f4c3e907da 0x171c30643ed837a 0x77c15f460d8426 0x127c3d847cd863a) (w 0x177632f85dc8fd7 0x3ac37c461f8c3e 0x14b42ce47ed81d2 0x1b443a3801a8fdf)) (q (w 0x1fc627b86928e8f 0x3943f9c153018d 0x1fde0ec82be8feb 0xb0a194c3290449) (w 0x6bc10147f9863a 0xc1c1a347fb835a 0x1ffe2bd859a8ffb 0x84a400c55d0845))))) (q (q (q (q (w 0x1cdc3d9460b8c16 0x1aa2401c1170d7a 0x163a402c1af058a 0x1fc05548078a36) (w 0x202e2ba858c9013 0x1d3a406c3070565 0x16342c584770a36 0x97412c8352901f)) (q (w 0x39c06f801a9023 0x1c842d787589027 0xb740cf8810902b 0x205e073814e9023) (w 0x128a40cc1e10dc1 0x6040bc83f908d2 0x206e2ae82a088d3 0x203440ec5570fa5))) (q (q (w 0x16f240fc48b101b 0x2430388218cbe 0x20960c284aa9047 0xecc00488210c79) (w 0x209e23c84a69043 0xa7a414c2e70b15 0x197c31e482b851a 0x20be2a984be905b)) (q (w 0x107a418c48b0869 0x20d623b883386ea 0xaca235c15708d5 0xa3415948378ab6) (w 0x5ec16c83349073 0x171c2e242d98302 0x158427c86928b8b 0x107c2ac84bc8b8f)))) (q (q (q (w 0x20f61ba83a89077 0xe1c2e385610d26 0x16222e3c5630d1e 0xc1c41c483f8aea) (w 0x210e173858c9083 0x1692422c31506ad 0xdd43924847893e 0x212e17f88389093)) (q (w 0xe8a426c18b0951 0x127c1fc884f86d6 0x146c388485180b6 0x21560c584ac90a7) (w 0x214626e88510b49 0xe8a40cc8190e19 0xb9c1a4485787f2 0x122c080843a90b3))) (q (q (w 0x2176291858a90b7 0x1b840f088410e19 0xbe43da485f839e 0x21860ca835d06b6) (w 0x8943da82f106ad 0x654430886384fe 0x1d540d781dd10cb 0x21a607b813a90cf)) (q (w 0x217c39088670dc1 0x1d642b185650df2 0x109242fc8510ac6 0x654431486786ea) (w 0x21ae28d858890c7 0x1594383886d8aea 0x158437e486f88ee 0xb9c3cc486f90de)))))) (q (q (q (q (q (w 0x15d423b884290e3 0x21d6433871090e7 0x219a43bc19506ad 0x219243cc47701aa) (w 0x22432c7250ed6 0x21922dec5bf0b7a 0x21cc0ee81af10f2 0x16242aa84208b7f)) (q (w 0x1dba43dc47710cb 0x159443785bf10f2 0x6540c045bf8ac2 0xa8c2ae842090df) (w 0x21fe0c484ac90fb 0x21e4440c5610dc9 0x171c428885f0b7e 0x220e0aa817c90f3))) (q (q (w 0x214442f85bf0fd1 0x1bf22dfc8790b8e 0xdd438847e986ea 0x217e1e5858890a3) (w 0x1bf243cc26b068d 0x146c37248858a36 0x15d42b08589110f 0x59a444c47703c2)) (q (w 0x3543f0488b82aa 0xc34246859a911b 0x180c31c82130766 0x17b40dd887c911f) (w 0x1afc3b4888f0b72 0x10341bb837506de 0xbac212842106c2 0x3542ba858d05c6)))) (q (q (q (w 0x208c109488f88ee 0x224642484249047 0x11dc06a888f10e9 0x2216442858890eb) (w 0x15d4444856110ea 0xa8243ac5c708ee 0x210c17380d50aae 0x222642a86f29087)) (q (w 0x2242447c8670edd 0x210c43a888f0b5e 0x11dc2e3829901aa 0x84a447c5610b7e) (w 0x11dc25646078c0e 0x12f244ac18b1127 0x18f41d948978aa6 0xbbe17782248c7b))) (q (q (w 0x20f243ac56510e9 0xbcc112489989f2 0x201c3b542f385f6 0x22762aa858c9137) (w 0x16bc444489f883e 0x223c43a85650e0e 0x21d62e385bf08ee 0x2262447c49908d5)) (q (w 0x9d41a348a1870e 0x229606a82a29147 0x12aa0b9c1730155 0x55416d48a78316) (w 0x22a6034866885b7 0x107a455c5570b35 0x16dc00448ad88ea 0x54c0be45b78b72))))) (q (q (q (q (w 0x22be18e83528b73 0x169a458c1010871 0x16bc37748b3863e 0x11dc06a87ae916b) (w 0x22e624587bc916f 0x229245dc4770951 0x1d6a45ec1a50352 0xd4a45fc8070ac2)) (q (w 0x78436d48c18336 0x231614682b69187 0x12aa463c8410e1d 0x157415b48c98916) (w 0x10e2466c4391197 0x40446648cf8aba 0x234e0ca816891a3 0x4f246ac3310b59))) (q (q (w 0x234440c48d781a2 0x21d42e381cf070e 0x127c42585ac91a3 0x59a425c74d0eb2) (w 0x2ac20283d302e2 0xd4c3da80850166 0xa140ca880f05ba 0x212c2c885750b66)) (q (w 0xebc02f80690ce6 0x1c342b0874f09f2 0x1d341ce86e103c2 0x1d5437c85bf11a2) (w 0x13740e781af070e 0x16ce2b288750b8e 0x11a22dfc05b109d 0xacc15b82ff01ee)))) (q (q (q (w 0x171e0a9816488d3 0xd0a425c3fd0745 0x9d41a4487585fe 0x236604280ae91a3) (w 0x236e15085570b19 0x1bba46ec48b094d 0x16b246fc6e30916 0x230c38448e18656)) (q (w 0x16ce2b185b29187 0x2ac05880870809 0x239645c870c91c7 0x2392473c0730159) (w 0x231c1c381cf103e 0xa3423448c7839e 0x54c0bc44698e36 0x23a60e7884091cb))) (q (q (w 0x204c475c1910291 0x6bc21c80f711db 0x102c02d836b070e 0x1dc37148ef8ade) (w 0x644476814f1006 0xdac0d788ef1026 0x23be2b785b300b6 0x7a440981f3029d)) (q (w 0x203c16e881106a6 0x166c39082ff0332 0xdac0d781cf103e 0x15d42b7856100b6) (w 0x158c3a687590916 0xeba407c5b311de 0x45c476481180be 0x207e02d836b035e))))))) (q (q (q (q (q (q (w 0x203e2d9880f0ade 0x11dc2b088530b11 0x1c6c2ba85630e1a 0x324210480f901e) (w 0x23c623b858c91df 0x4541b5856f11d9 0x16cc02d81af101e 0xdac2208856901f)) (q (w 0x148c175858a91db 0x23d602f814491e7 0x124c1d987bb0c95 0x1eee03f88e68c97) (w 0x11dc39182e7117d 0xb5e16b82fc917f 0x5140a980770035 0x7a421c80f702f6))) (q (q (w 0x204c1c3825d0662 0x204e0d7836b00b6 0x604473c0f70871 0xe8c1fc83fd1026) (w 0x102c02d836b070e 0x204e0c285af117e 0x1ecc45fc15302f5 0xfc41fe87bb0036)) (q (w 0x204c40747b387f2 0xdac3d948138b66 0x204e40988928f67 0x16bc47bc5630e41) (w 0x212a47cc813101e 0x19ca425c05b06d6 0x23ee0c2818d0f66 0x23f60cb88d10ce5)))) (q (q (q (w 0x23f40c080f71199 0xe8c47d883905fe 0xe1c0d781cf0ac6 0x212c173805b06d6) (w 0x212e47c88130b66 0x204c42585631031 0x212e2b1874c9033 0xdac42b88131032)) (q (w 0x11443f5481380b6 0x203e2d9880f1026 0x204e2d98451103d 0x11dc40cc18d0959) (w 0x6bc3d983a2903f 0x1ece0cb805b06d6 0x1be43d9881f0cd5 0x203c40985b30ac6))) (q (q (w 0x16bc41887068f67 0x1be420587b30de6 0x204c40783870df6 0xbd417747b38ac6) (w 0xbd6419876e85df 0x1bea3d9c5650f65 0x203e1c388b9118e 0x11a4409c1850959)) (q (w 0xff40e7880f0e0e 0x11dc02d836b0746 0x1cbc45c872288d3 0x1d62234c38708d2) (w 0x11a437c8721118e 0xbc417c822488d3 0xd7240fc3bf101f 0x11a440f819f10c6))))) (q (q (q (q (w 0xe8c1df83f90b4a 0x15942b1857308a2 0x16c1b581af03d2 0x1ecc2d984dd09b6) (w 0xe1c45c86e288d3 0x1b8440fc6ef08a2 0x11441d183f90b4a 0xdac0f085630ae6)) (q (w 0x16cc26e84db00b6 0x158c37043a38f66 0x215c40f857290af 0x11a40ee825d0b4e) (w 0x13742d987b30746 0x102c21c43a389b6 0x16ce08a82c288d3 0x115a3d9c55b097d))) (q (q (w 0x1564268481f873a 0x5fa463c43910c7 0x14b42cb48cd813a 0x23ee042816891f3) (w 0x108a47ec53f0449 0x12bc26948ff9092 0x240e0d882a89203 0x1f92482c3fb0a89)) (q (w 0x1352483c5370a72 0x1340a649098ab2 0x243629689009217 0xd6c1ae831b101d) (w 0x24462a984d0921f 0x162a489c11d1009 0xe1c27349158a36 0x246617f878c922f)))) (q (q (q (w 0x246e0a6802d0291 0xd5c1ae82830f69 0x247e04a8268923b 0x10ea490c9090871) (w 0xc541124923871e 0x249e18f82c0924b 0x24a6016802f0551 0x10e2495c52d0ea1)) (q (w 0x13c272492d871e 0x17162e28008925f 0x24c616e82ff06ad 0xca2499c0950301) (w 0x9741624329865e 0x14b42a7432f8586 0x73c17f82be926b 0x240e16e8902926f))) (q (q (w 0x60249cc52b0b59 0x24ee19682bf04be 0xb0a49ec259057d 0x12bc26a493f8652) (w 0x2aa4a1c38f1283 0x11a24a2c04d00a6 0xaac4894469871e 0xc6c49e835a9227)) (q (w 0x251e29584e6927b 0x16a24a4c31d057d 0x155c15a894b85fe 0xecc416862a929b) (w 0x253e08a87c6905b 0x2546112832b0b51 0x150a3d0c4030f41 0xdac1d245438a2e)))))) (q (q (q (q (q (w 0xe0e1b48382874b 0x7a21b4c3690709 0x6bc0f641e9835e 0x7ae0d781ea83db) (w 0x15121c2c36b074d 0x145429443a78a2e 0x7360d681cc8a53 0x7522a2c5171209)) (q (w 0x69c0eb41d5834e 0xa5e0d4829683af 0xdfa20bc365082d 0xd8c1cd437f86c2) (w 0x6e60d281b88737 0x12c229dc50f0a75 0x6940dd44b18a22 0x1f3609287cc8377))) (q (q (w 0x250a3ddc19d0f75 0x66c48e490589de 0x250e275890c923b 0x241a1f4c49107d1) (w 0x13cc49a49078a1e 0x1e760d2879c926b 0x222e1c5c30011 0x170400445bb8b76)) (q (w 0x170630182128013 0x84a301c6050425 0x186414b42138c12 0x181631c83b2852f) (w 0xeca304c63b0765 0x19041d946198c7e 0xece32183b28c73 0x105a31dc647082d)))) (q (q (q (w 0x191420b463f8c92 0x190632b84b0882f 0x12c2321c6530961 0x194425846458caa) (w 0x17e633085f88963 0x18122e0c6610b81 0x198420b46058cc2 0x12c633084b0882f)) (q (w 0x16ea2f7c6630bdd 0x198c30145bb8cc6 0x182633186088c07 0x174a321c6630c85) (w 0x197c2f845d38cbe 0x17f632f85fc8be3 0x18d2315c65f0c55 0x197c31d46358cbe))) (q (q (w 0x17ce32d85f28c77 0x22316c65b0c59 0x196c10940098cb6 0x186632d86188427) (w 0x175a2e6c64d0b99 0x19342f445d78c9a 0x18be326862e8bd3 0x170a31bc64d0c6d)) (q (w 0x193431c45c38c9a 0x189631386248c73 0x178a2fbc6270bed 0x189c2ec45e38c4e) (w 0x17ae31385ea8bb3 0x6a30bc6270c2d 0xeec00d46278e86 0x191e358801a8777))))) (q (q (q (q (w 0x6a324c7410035 0xdac00d435f86be 0xede1db801a86d7 0x6a1e0c3c10035) (w 0x1cec00d464d8dbe 0x194e399801a8ca3 0x6a32ac71f0035 0x1cdc00d46578e96)) (q (w 0x197e385801a8cb7 0x6a330c73d0035 0x1bdc00d46638d1a 0x6e338801a8d1b) (w 0xf1200cc0190789 0x3c1e246718d6a 0x5600a83c4801f 0x189a1e2c6cd0ce1))) (q (q (w 0x68c32346278d9a 0x192636586488c8f 0x19021afc6b306bd 0x6ac32246418356) (w 0x12c60d584b08c8b 0x1932321c1ab0c85 0x1b04328464d8d42 0x194e35c86528ca3)) (q (w 0x195a32ac6ad0ca9 0x1af432d46578daa 0x197e354865e8cb7 0x198a330c6c50cc1) (w 0x1a9434646638d06 0x6e333801a8ce3 0x199e148828f1045 0x3c00a80190e8d)))) (q (q (q (w 0x784272468d8ef6 0x1ac614682a08d53 0x9d435ac51b0aa1 0x1bde1c786fe8dbf) (w 0x10ec20983910b79 0x14b437f470b886e 0x1cce27b86fc8e3f 0x1c4239bc4f70edd)) (q (w 0x13ec3a7473b89ee 0x1d0627e85508e7b 0x24923a1c1e109c1 0xd741ab827d0506) (w 0x24964a282c48e97 0x251625f85530b11 0x2086207840d1041 0x156415481b10981))) (q (q (w 0x254e212841f0192 0x8924aac8010541 0x16f24abc28304fa 0x121c3ff495981f2) (w 0x256e28e854a8fff 0x15324aec4830b49 0x31a4afc50d0a1e 0x31e07181530242)) (q (w 0x258608580090bbd 0x3e44b1c2950569 0x259e09487f892cb 0x107a25ac4b50abd) (w 0x127c2d4496988de 0x25b62ae82b492d7 0x17524b7c0910301 0x64c33749718012)))))))) (q (q (q (q (q (q (q (w 0x25d629684d092e7 0x6432a4977895e 0x2ca4bcc00f002a 0x155c159497b80fe) (w 0x25fe07b844692fb 0x2aa4c0c32506b1 0x26160488983810a 0x261e286850f0a95)) (q (w 0x6940d584bf0d7d 0x262e1f5854a9313 0x152a4acc0fd12b1 0x146c25e498d8a5a) (w 0xd841b38739131f 0x1434289858a9323 0x26562ba89149327 0x186c17649978e9e))) (q (q (w 0xd4c18f85b085db 0x11dc4a2461b86ba 0x181417649998a36 0xc4410986209337) (w 0xd41b4499d8596 0x144c2c4436987b6 0x2686149855e933f 0x16b24d1c5790b19)) (q (w 0x49c3a349a5864a 0x92c2cc49a78242 0xd8420f49a98492 0x92c2ce49ab86ca) (w 0x6544c049ad8492 0x26be1c383ae9303 0x924123897d1351 0x247e196891e92fb)))) (q (q (q (w 0xeca4d8c3310b51 0x91c15c49b38c2e 0x14344cf49b58492 0x26de115858e933f) (w 0x14944dcc37b1075 0x26f617089a29377 0x1cba4b8c97101b9 0x11c26a49bf893e)) (q (w 0x92c12389009383 0xf941f584d09387 0x270602289c0938b 0xad24e3c33112d5) (w 0x12bc25e49c98ab6 0x117c05c84169397 0x143c2cb441b8836 0x15f42cd49cd8a26))) (q (q (w 0x12bc4e049cf8606 0x274e24684aa93a3 0x2756293822b0b15 0x157a4ebc3030685) (w 0x162a25bc581096e 0x2dc4b84897912e 0x149c41789d493b3 0x6400a865093ab)) (q (w 0xf2c1d949db801e 0x26de11689b693bb 0xb1a4efc5b50b51 0x120c22249e18252) (w 0x25e6395897893c7 0x12f24f1c38713c5 0x16624f2c50d0a22 0xaf422549e78afa))))) (q (q (q (q (w 0xba441142bd8b5a 0x275e17089d693d3 0x6400780150cb5 0x188418949eb8ec2) (w 0x207640e82b48627 0x18e24f6c3870889 0x18f24f7c48d090e 0x25a24f8c48d090e)) (q (w 0x127c3ac4969881a 0x27d609487c693e7 0x10124fbc3fb0b59 0x11d425649f987e2) (w 0x27f61c3844a93f7 0xb7444f49ff81ee 0x146c41d495392a6 0xbdc1544a0188ee))) (q (q (w 0x28162bb85889407 0x12aa40ec3071039 0x15d43d24a078906 0x282e04381689413) (w 0xec2506c0910155 0xf942554a0f80d2 0x149425e4a118752 0x127c2d64a1386e2)) (q (w 0x285e25789c4942b 0x80250cc38b0751 0x7441594a1b80be 0x74c15b4a1d860a) (w 0x181c2e18959143f 0xe1c1d44a218c16 0x254e1ba89529447 0x2896058802b015d)))) (q (q (q (w 0xe5e1cb81d309a9 0x6e2513c5770b19 0xe8c2704a298462 0xfec1d24a2b89be) (w 0x1644764a2d89b2 0x28be0c484aa91db 0x1932518c52d0f91 0x7aa519c10d0226)) (q (w 0xdd41d64a35809a 0x28e628c84c4946f 0x201a497c04d125d 0x4742234a3b85ce) (w 0x28fe27b86e4947b 0x5e2520c073029d 0x4742244a43812a 0x291e24184a6948b))) (q (q (w 0x112422383f90749 0x65c089814c9493 0xe2c2684a4b80da 0x12c0a74a4d8a5e) (w 0x45c0a44a4f8292 0x2426484878294a3 0xbfc07b82bf039e 0xe3c27a878d1246)) (q (w 0x295627d895294a7 0x51252bc40b0f05 0x193252cc0e700e6 0x241252dc11f024a) (w 0xffc2a14a5d839e 0x298613586b494bf 0x298e178895710c1 0x165a532c26b0a99)))))) (q (q (q (q (q (w 0x3fc2e24a678a66 0x18f41d9870b01f6 0xfa61f483ee8e17 0x18f21f7c5330712) (w 0x26cc13b4a698be2 0x2476531891c94d7 0xd5c2d5825b101d 0x298e4308195064a)) (q (w 0xd4a536c3750981 0x152a537c19b12ae 0x16bc2d44a718a36 0x29d61ba842294e7) (w 0x12fa53bc2750a9d 0x12a253cc4af09d6 0x12b253dc471090a 0x26dc1a44a7d88f2))) (q (q (w 0x11842104a7f85d2 0x6a41594a8188ba 0x13dc4c84a83834e 0x1dc40b47398e72) (w 0x2a1623b89aa9323 0x1cc2543c18b026d 0x602542c563150a 0xea2544c5ab04ce)) (q (w 0xd841b18a8b89fa 0x2a3e0e282a8951b 0x13823f5c44f0fd5 0x6640a44a9183de) (w 0x2a562f881ba9527 0x4f254bc3070681 0x6641ab4a9980d2 0x65c03c81449537)))) (q (q (q (w 0x2a7e1838342953b 0x111a550c2e70685 0x112a551c44300b2 0x15c2244aa5824e) (w 0xd941b18434954f 0x2aae24587d49553 0x1d12556c0c90541 0xe7c2254aaf951a)) (q (w 0x2ace3da83529563 0x14a255ac1130289 0xfd42d542418482 0xba442e452987e6) (w 0x2ae618382b4956f 0x2aba55dc2e7053d 0x6c42624a85950a 0x2af623b841e955f))) (q (q (w 0x80a55fc1e10589 0x6341a44ac183c2 0x2b1618f82be9587 0x2912563c2e71329) (w 0x9ac1a04a45809e 0x2b2e0c2814c9593 0xd8e1b3836312e9 0xada4bac4f509a1)) (q (w 0xcac16d4acd8f56 0x37c0738652959f 0xc0405b882295a3 0x208e1598a1d056e) (w 0x1f7a12dc25b074d 0x11741d947df84f2 0xc343f24ad3879a 0x9440ea4ad58616))))) (q (q (q (q (w 0xea256bc4d109aa 0x14842c48ad98792 0xebc09984aa95b7 0x29362798a4c95bb) (w 0x2b7e06780d70b89 0x198a570c477113d 0x1a6400780150032 0x4043d582b495c7)) (q (w 0xb5616a822495cb 0x162c01285c515a5 0x2b9e14f858d0542 0x7f2574c115057d) (w 0xa82575c037005a 0xbac2c646678cce 0xe74200844a95db 0x11540a44aef813e))) (q (q (w 0x2bce27f86a895e3 0x163a54aca950c0d 0x100c2a14af58462 0x2bd414f4af784ce) (w 0x87417e4af585d6 0x12421c421d842a 0x2aea57cc105056e 0x157a55dc1a50352)) (q (w 0x2aec3514afb8816 0x6a40d382b69577 0x3dc08a86a7034f 0x2bfe0f082c095fb) (w 0x2622580c3870875 0x2c0e35f89898a36 0xb123f3c12b0fcd 0xcb415f4b058252)))) (q (q (q (w 0x1f2e3e58436960f 0x18fa584c3cb0751 0x6f40ff4b0b8c32 0x6ac0d48afa961b) (w 0x15d424588f88357 0x15d4245859695f7 0x2c4623b87ae961f 0x2622323c0770c8d)) (q (w 0x1b3c4c4c6bf09ee 0x6645594b138aca 0x2c4e2b48b129567 0x213a58ac40d0abd) (w 0x51258bc4e107f6 0x2afa58cc11900e2 0x2c642168385022a 0x2c6e2c885b0870b))) (q (q (w 0x152a58ecabf0d3d 0x2c4c55d4b1f8a56 0x13f42b38b029577 0x1adc2b186cf1643) (w 0x2c960ca835c9647 0x1e12593c31f0585 0x18841b786190712 0x15dc2c28311083e)) (q (w 0x6ac55d829f0aea 0x8340d281a91506 0x1a8c36386af041e 0x6ae591840b1626) (w 0x1a8c0d281a90549 0x45435342a59626 0x2c9c36946af8356 0x2afc3618a570916))))))) (q (q (q (q (q (q (w 0x2c8c0d586a70d5e 0x6943c946af8d3e 0x54c32346c79646 0xcc408a817d028a) (w 0x295c45c84830da6 0x2c6457986c3071e 0x32434f8191070a 0x2c4c35182e7054a)) (q (w 0x1afc59186af0d56 0x6ae0d586a70d8e 0x1a0458988bd0d45 0x1a020d5cb230356) (w 0x21143ef42a5917a 0x191e06a8420870b 0x2132357c57b0abd 0x62c1a446c38916))) (q (q (w 0x1e1623b88da8d8f 0x158435f84f91605 0x211608b88ea8d7f 0xda2426c077029d) (w 0xda60b4842b0ace 0x24f4487880f0709 0xa7a0d1c6c90346 0x68c3538a831262)) (q (w 0x2c4c35181a50352 0x1aac57e819f0d3e 0x2c4c35182a51576 0x68c2b386b68347) (w 0x68e35f86cf1312 0x1ada152c32506a5 0x1afc36788bd1642 0x2c6a1c2cb130d46)))) (q (q (q (w 0x28d234fc1a30d7e 0x51415f82590f3e 0xb7418f861b163a 0x6a415180c9053e) (w 0x1aac0d28b130d46 0xc420d2c6bf1576 0x69c54181090c3e 0x1455d81a50d4e)) (q (w 0x6ac107820d000e 0x1b4c0c2868115fa 0x11dc256869f000b 0xe14340844f0d6e) (w 0xb0a003c1ab0d76 0x1a0408e84470b46 0x68c0d586bb070a 0x68e34f86d3000e))) (q (q (w 0x140d2ca07088d 0x1c0d3838501ee 0x1aec0d186a70d3e 0xd9c32240058356) (w 0x68e1b38640800f 0x190a0d3c3670961 0xf7c12041a986ce 0x83627689408357)) (q (w 0x2b4a107c4ed13a1 0x13ac4bb42418a1a 0xe1627c86de86cf 0x2752008c0111491) (w 0x12441f743df8452 0x10241da840687df 0x102623d89ba880f 0xeca258c48b0f05))))) (q (q (q (q (w 0x1c222d1c46f08ea 0x68c2af461f8252 0xe3c08182af0b8a 0x10d421b878d0722) (w 0xdd41bb8005150a 0xabe205841f0816 0x20ca320c1b70545 0x2b7c2d146438816)) (q (w 0x191600288330846 0x1a0620980fb0871 0xb34159469f871e 0x20dc26946a38596) (w 0x1342353c24b0492 0x1ade25786ab871e 0x276a35dc1010271 0x156421046bf8ed6))) (q (q (w 0x1b3e02081d48d93 0x80a369c0fb086d 0x12b236fc07103be 0x1564509483788da) (w 0x23ae0c88180917b 0x24c60818295056d 0x217e23d885f083d 0x107c2c6802713d1)) (q (w 0x3624a0c0050842 0x25de00285b70ba2 0x29e24c4c0ed1481 0x14fc2d649bb8a36) (w 0x275628d874093a3 0x20be28d882f1229 0x23f24edc51b1319 0x6a47ec4e70a2e)))) (q (q (q (w 0x19ec00a800f0032 0x28d623b84a693d3 0x404081810512ed 0x117c23084a69483) (w 0x91c128854e9493 0x299e2aa8a6694af 0x233253cc1e1124d 0x8f416a48cd8666)) (q (w 0x94c0b1816504c6 0x114084423d82fa 0x1f92131c2b50566 0x11c423c855107be) (w 0x1f9216ac0050a36 0x130425f83cb0a3e 0x1ea42cc4a83800a 0x123c24887e49577))) (q (q (w 0xa3c3cb4ad3800a 0x2bf6276883a8f2f 0x16da483c005120d 0x1400445b7800a) (w 0x16ee00285ba8013 0x1712410c0051041 0x142de45c5800a 0x170e00285c28b7b)) (q (w 0x1832305c0050c15 0x14303460d800a 0x170600285c08c0f 0x84a301c0050c05) (w 0x144b04213800a 0x1f9600287e492c3 0x27624b8c00512e1 0x144ce49d9800a)))))) (q (q (q (q (q (w 0x25660028958933b 0x1c2a510c0051441 0x14411470b800a 0x2b560028ad49047) (w 0x2b9a333c0050ccd 0x1456f4ae7800a 0x160028a9495bf 0x2a5634d844f0ec5)) (q (w 0x2a5422684530d21 0x14042818766952b 0x1f941b884bc9607 0x1d34228868e9627) (w 0x37c07387469633 0x170c30081d69637 0x2c862e1860a963b 0x2c62591c5ed0375))) (q (q (w 0x138258cc56d152a 0x7f2594c1e109fe 0x73c0fe4b2b80f2 0x2cbe56f83b2965b) (w 0x5322e4c5b70b91 0x2cce0ce8b3180f2 0x75630385fd03a9 0xea259ac5c50765)) (q (w 0x156c2694b378712 0xc3441c4b39856e 0x14943f24b3b83a2 0x16342c785790aee) (w 0x81401781fe967b 0xa84012879c967f 0x72c2624b41853e 0x2d0e299854a8397)))) (q (q (q (w 0x12445a2c3890869 0xe4456f81a2968f 0x16ec08341a3871e 0x2d260da829e820f) (w 0x2d2e0f183a109c9 0x18f24bbc0b712ed 0x2cd25a6c489090a 0x14043754b4f86de)) (q (w 0xa3408082b496a3 0x145c5a88a2a96a7 0x2d560f084e696a3 0x13825abc3250efd) (w 0x122c3c64b59839e 0x2d76027884e96b7 0x1c5a5afc4c50ed5 0x138459481cf1072))) (q (q (w 0x154428d876b09fe 0x1daa5b0c2ff0a2e 0x9ac5b04b638ace 0x1bac5a8877b09fa) (w 0x2d962b5870296c3 0x7e45484b6796c2 0x16c26f41f98a2e 0x1baa548c51709c2)) (q (w 0x3a40a24b6983ea 0x295623b8a5496d7 0xee41e185690d7e 0x1c0c5b38755077e) (w 0x2d465a8877b16c2 0x2a925b0c0e90d31 0x213c2734aa58742 0x2db608e82c496cf))))) (q (q (q (q (w 0xaba5b7c5690ed5 0x2d5a157c5750916 0x1c5a5abc38f1172 0x30c0a74b718f5a) (w 0x46431340c3829a 0x2d5c3b04119821e 0x2d5e22984510eaa 0x2576253895d0efd)) (q (w 0x2dce28b854f0a5a 0x2dd63b982ff1411 0x2d46192877f16a2 0x1c5a5bbc0d50271) (w 0x148c3f24b798582 0x2df62d785a696f7 0x2df43bd84f114c1 0x169a5bfc51716a2))) (q (q (w 0x2d043814b818a2e 0x1d543f2856b0526 0x41423b84710b0e 0x142c49184a70206) (w 0xb8c3584b838e7e 0x2e1e24185ac970b 0x148c298852f1706 0x1dec2a887bf0a42)) (q (w 0x28525c1c51716fa 0x3ac0a24b898a2e 0x25243aa879f1717 0x120c253811508ee) (w 0x1d845c187170b5a 0x12aa3cfc5171712 0x2b8c0c48b83970e 0x2e041a783510f3e)))) (q (q (q (w 0xefc14289e904d6 0x13c437583b90786 0x145c5a88b7d0ef6 0x9ac49a435196fe) (w 0xea21a8c3510efe 0xe1c271479f871e 0x27a60808acc926b 0x22c25a8c38709bd)) (q (w 0x13125bfc2b70aba 0x1dea5c3c51503f2 0x1dcc5158b8d89fa 0xea25c7c51706a2) (w 0x145c5c3836d16a2 0x1afa5a8c3510ee6 0xf0c5c78b5114c2 0x298637583bf0772))) (q (q (w 0xb0a5a8c0e70289 0x40c21b41198232 0x9ac27486b4970f 0x298437584ff0d7e) (w 0x1dcc1df83b90786 0x2da426f435186a2 0xdd43b54a6189ce 0x298628b8a60971f)) (q (w 0x1d52485c0571215 0x2e4e2058b918ad6 0x14541b6837516bd 0x1d8422787b096bf) (w 0x120c0c5848b0d32 0x23f4245877e8f63 0x44c08b884f0ec2 0x1b3410c81f5028a))))))))) (q (q (q (q (q (q (q (q (w 0x2e5637583bf0446 0x137c3f58a91109d 0x3ac5ca87b10efe 0x62c33d869900f2) (w 0xefc28b8185031a 0x1ec637583510e56 0x21e61a888790e55 0x1ec428b85ad05fe)) (q (w 0x13fc35a876a9523 0x2e56375826b09d2 0x13840f087fd0e2d 0x1ec4548877f172a) (w 0xd44395826b0a2e 0x2d7c54547b18dd6 0x1dec0fc84df070e 0x2a2e37585171456))) (q (q (w 0x1dac28b88a109cd 0x1d5454584ff03ea 0x1d0a3d8c6eb0f62 0x2e5427047438a2e) (w 0x22ac15948a18a2e 0xc1c45081cf1517 0x1d0c38b87b10efe 0xd443958b950dd6)) (q (w 0x1c0c5b082a88f63 0xd1c41c82dd0316 0x138417f81cf0682 0x1c5c3d885ad03f2) (w 0x9ac28b8b950e86 0x7e637583510e56 0x1ec6080896d1161 0xc1c450c5ad0efd)))) (q (q (q (w 0x1baa548c51705fe 0x3ac54e4b61957e 0x2d8438b81010d32 0x10d421d840b0eaa) (w 0xd4410f82190516 0x23b41c384830dd6 0x2d861d0876103f2 0x2a0c2fd822f0c05)) (q (w 0x14d42a9857b03ae 0x16743e980450a66 0x2a2c40e8a97139e 0x9ac39f850b060e) (w 0x13a40fc8483098e 0xd4439584ff0ed6 0x127c3bf4a838dd6 0x7e2541c1f91506))) (q (q (w 0x20343bf4b95893e 0x120c1a8872b172a 0x145c27081cf03f2 0x62c34c480d9506) (w 0xd1c0c2814d1507 0x1d0c0fd82bf05fe 0x10f4406871703c2 0xefc4768b61109e)) (q (w 0x1bac1a8872b04d6 0x145c5aa41f983f2 0x7e60fc8a60901b 0x10dc1ca84a51679) (w 0x74c2de84130872 0x142c303873f056e 0x414158882291db 0xc040da81b711da))))) (q (q (q (q (w 0xd041a4829f0542 0x2874135873f0a16 0x1cac0fc8773051a 0xa345bc482386a2) (w 0x1d52476c1b1053e 0x13142b3836d15c2 0x14541a082ff11da 0xb9c1a8872b04d6)) (q (w 0x1d5228ac3510e56 0xb9c39548ed96be 0x1dfa59ec35114c3 0x2d861838b55942a) (w 0x62c34c8ae90e2e 0xd041a482ff0a2e 0xd44395826b167a 0x2e56173834096f3))) (q (q (w 0x2e5e1a8872b04d6 0x62c38b8ae90d31 0xbfc59e83491046 0x1dac5bc8761172e) (w 0xd44395826b0a2a 0x208e0e186268a2b 0x2a741018113021a 0x63433d80e900f2)) (q (w 0xd44395826b0692 0x2de4363869896f3 0x1c0c1a8872b04d6 0x4943134b798a2a) (w 0x2e5e162878b023e 0x1f4c3e8853915a5 0x15d45cb8717060e 0xd44395873f0a16)))) (q (q (q (w 0xae23e9c1f90ee6 0x2502569c20d0866 0x142c2af829508ee 0x7441a8872b0e7e) (w 0x25060fc877303a6 0x2bf425f837d0371 0x17c44a085830b0a 0x142c56981d10c0e)) (q (w 0x7e43b984ed095e 0xd4439582e105d2 0x16160fc87730f06 0xcec2d684831175) (w 0x1cac28b858505fe 0x2e5c38b877f06a2 0xba417084090fa6 0x1cac2b58b930eaa))) (q (q (w 0x1dcc276870306a2 0x1d845bc82dd03f2 0x161628a870316de 0x1f4e28b82ff16c1) (w 0x25061178233097d 0x3a4569c1170289 0xd443958a8315fb 0x1f4c1a381850e06)) (q (w 0x2a0e1a8872b04d6 0x48c3f388230405 0x1c0c5418717058a 0x19ea411c5850a2a) (w 0x189c34c806f030e 0x24a415480e301d2 0x1f4c1a0834705ba 0x208c0fb8b050e2e)))))) (q (q (q (q (q (w 0x9ac28a87030b0a 0xafa0fbc3510e56 0xbfc5ca4515823a 0x145c2b285a70e06) (w 0x16161a8872b04d6 0x11dc1a888550e55 0x7dc3bd85630eaa 0x1e4e3c98b6e9047)) (q (w 0x236c064856f029d 0x6143c9870305ce 0x1e410181b11126 0x1d5423b88230d32) (w 0x8642c2828b0ac6 0x1dec1a8872b043e 0xcc4574458583ee 0x2a0e0c583468f27))) (q (q (w 0x2c1616f82e50c19 0x5925b0c7950f05 0x2a5a019c1670066 0x4541624b6f85ce) (w 0x15945b7870296f3 0x1c5c1a8872b04d6 0x1dec411869916f2 0x7de2c2877f03ee)) (q (w 0x1f922c2c4771085 0x1f6a411c2e105d2 0xe3c48447db8b76 0xe6408289209087) (w 0x7de0fb86ea8733 0xd042a8858716e5 0x1cac1358b8105fe 0x13a40fc877306a2)))) (q (q (q (w 0x37c313490983ee 0x292c4c8862696df 0x43454e4b738186 0x15c42da4b8181be) (w 0x6140c5869916e6 0x145c5c145718e56 0x7ec2b8887905fe 0x86410f828b050e)) (q (w 0x7ee1a881f71212 0x14b4274826b0a9d 0x1dcc0fd877f03ee 0x7cc0f541f783f2) (w 0x16c55341fb809a 0xe9424f82bc80b7 0x87c28b805b03da 0x16e0fc81f7077e))) (q (q (w 0x62c1a482e716c9 0x9ac02d844f0d32 0x2d8a02dc3510e56 0x1dcc0fb81cf120a) (w 0x16e02d876103f2 0x73c2b3890d0ed5 0x7e43b984f503ee 0x197202dc05b0efe)) (q (w 0x2da40fb42878c1a 0x2d7c0d8829e857b 0xb9c2c68ae10aae 0xaf42b4870308ee) (w 0xd44395805b0eaa 0x15c629887e4857b 0x172c0c6818b00d5 0x2cf42dd83490762))))) (q (q (q (q (w 0x130432281b7081e 0x1cfc28583750726 0x12bc02d875504d6 0x13b4106890107ce) (w 0xaf43b583510e56 0x7dc0e781f90ee6 0x7bc02d88ec841b 0x219a322c1f703ea)) (q (w 0x1d5415480c908ee 0x1c0c15e876b00b6 0x8360fb81ef041a 0x83416e864515c1) (w 0x16e375805b0eaa 0x83602d85650ef5 0xd44395826b10b1 0x6142b7890a857b))) (q (q (w 0x87c15581ed057a 0x7dc02d877b03f2 0x1dea15ec20d0e06 0x189a322c05b0ade) (w 0x19140a780c301ce 0x77c10f81f903f6 0x6140fb82bd0e2e 0xb0c17f83448187)) (q (w 0x1c5c17380c304d6 0x1cac1068703057a 0xaf438b811506a2 0x102c5af841e8187) (w 0x11443aa876108ee 0x1dec061857308a6 0x7dc0f781f500b6 0x7be2c287548187)))) (q (q (q (w 0x1c0c06186990ac6 0x1dec1a8872b041a 0x162a02dc6eb00b6 0x20c43bf40c38aea) (w 0x2d5c205838f16fa 0x11443b987550ec2 0x15cc28b8a2b08a6 0x14b408088c683ef)) (q (w 0x236c16e8b2483f3 0x158c3aa80d508ee 0x1a6402d85650e06 0x35453a41f783ee) (w 0x1dcc258895c83f7 0x1d8451584770816 0x145c22984510eaa 0x7bc381420d8ae6))) (q (q (w 0x83434c85650ac6 0x1f3a0f7c1f70e56 0x13ac2a541f786ea 0x10ea106c76b0a36) (w 0xe3c27982bd95ba 0x14b42b0820c868b 0x1dfc28b8a2b0ee6 0x226a0f7c1ef0b5e)) (q (w 0x7bc39582e70ac2 0x158c3aa84770e06 0x11dc40341ef8aca 0xd461c78366841b) (w 0x1d541b3c3750979 0x1dcc25784e90ac6 0x140c3b5851b0a02 0xdd450041ef83de))))))) (q (q (q (q (q (q (w 0x7be0f786ea8963 0x236a322c0eb0291 0x1541d2465d81aa 0x21e603389588f9f) (w 0xd6a44dc0cb1441 0x8bc30348ed863a 0x4c44ac87e10542 0xa3439f850b00ce)) (q (w 0x242623884a69203 0x24060988b851201 0x12f2485c48b14a5 0x2cd2260c4c11452) (w 0xa3c14f490d8196 0x123429b859692bb 0x276601389d89403 0x10d2514c37512d1))) (q (q (w 0x294e1c78411091e 0x1fd2553c29112c1 0xf242564b3d823e 0xc0c4f34b578762) (w 0x2d8e52b82b896bf 0x2d962bb845d0b11 0x2da63c7812f0f5d 0x22ec5b48a150ec1)) (q (w 0x17125b4c51708ee 0x162a07dc0fb01fe 0x1f925b9c57905c6 0xe1c4064b7d88f2) (w 0x1d0c3b94b838ee6 0x7bc3bd84e909e2 0x16442747438dd6 0xefc0f0880d057e)))) (q (q (q (w 0x182445e876a970b 0x138c2fd84e909fe 0x23e4533877303ae 0x1bac39f850b0a2e) (w 0x1dca533c555039e 0x1dfc47e8b939246 0x1241c3841114ce 0x10ec21b81cf049a)) (q (w 0xd02533c101159a 0x2e5e1748b9584e2 0x1bac40683870579 0x152a15ec6990e86) (w 0x2e323a1c54f045a 0xb2c16a480d83de 0x1dac28d89150b12 0x1dcc29a85331652))) (q (q (w 0x145c2ba8a310b2e 0xb56375873f0a16 0x2e145c6c3450ee5 0x1bac17f86990ec2) (w 0xb543bf85ad093e 0x2e3216ac51705fe 0xaf634c8761057a 0x2da40c5831f0e55)) (q (w 0x62c5504b699176 0x1cac18f8a14971b 0x1d542b58703171a 0x1e343bf82bd16d2) (w 0xaf634c851705aa 0x1b3410c8a6715c9 0xaf438b86990446 0x2b5416e885c85ab))))) (q (q (q (q (w 0x614238847906b2 0x165c29984ab094e 0x142c2c885750b62 0xbfc0f7805b0e7e) (w 0xaf438b87d30e56 0xbfc5aa82d50ec2 0xaf616a87610a2e 0x12ac0c583250e55)) (q (w 0xaf43c6877f1712 0x203434c82d50ec2 0xb561c883ae857b 0x2dfa42ec26d0fc9) (w 0x299e08080430082 0x5425aac2ff0b59 0x180c2fd42d185a2 0xa429181ba96d3))) (q (q (w 0x2dfe15389150b16 0xea25c4c5210a95 0x2da40eb4b9987ca 0x2afc5ba82c296d3) (w 0xd525bac6eb0252 0xbfc3e9872b05ee 0x7bc2c885b100b6 0xd5615e848b0ec2)) (q (w 0x2adc42a89d716f9 0x1a6439f850b0316 0xaf424684870aea 0x1cac17b8b249737) (w 0xd542cc85351736 0x16c43b08b750e2e 0x16c2c885750916 0x16d21aac1ef057a)))) (q (q (q (w 0x1dfc2d285ad064a 0xaf4241851706aa 0xc0c305435583de 0x6541ad4b258612) (w 0x2e244f78b250e56 0x15d42ca85b111e6 0x16c39f850b0b22 0x228417f81ef057a)) (q (w 0xaf4241851705fe 0x139a450c3550e06 0xad40e78901135e 0x23b438b828d1072) (w 0x16c429a8773032a 0x16442ba85991412 0x2e34395805b0a2e 0x7bc1aa87031142))) (q (q (w 0x26943bf49018d32 0x22845c6872b1202 0x1a6428b83550e06 0x1dec27e82bd0906) (w 0x24443d242bd83de 0x16ce2d982bc86ab 0x27a34cc40b10bd 0x87c54e814500e2)) (q (w 0xb6407482bd077e 0xd4a16cc21f057a 0x3a415e485f85ee 0xebc1c787729143) (w 0x189c06f82bc9203 0x45415e491180e2 0x2dd60e782b8935f 0x1dcc2d982ff16c1)))))) (q (q (q (q (q (w 0x122c37589af157e 0x209416c45b38efe 0x16cc38b881d01ee 0xf0c1df84a3066e) (w 0x1bac3bf848b085a 0x67c0748af085b3 0x15ac3aa878f01ee 0x10b415e82d90e56)) (q (w 0xb660f7877f0916 0x23e41e1c55309a5 0x210c3b945b38a5a 0x10b45748b85039e) (w 0x1e0c5c14825857a 0x209417f87951062 0x6cc14f49af8916 0x17ec30185bb05ca))) (q (q (w 0x20c412884cf03ae 0x40c08287950b3a 0xa3440e8841060e 0x122c4e7873f0a16) (w 0x20744d78716903b 0xb64381877f0dd6 0x122c18e8824903b 0x16c2d8835a904b)) (q (w 0x207439582bd0332 0x245c3b949af83de 0x1e543f781cf1062 0x145c4d782ff1072) (w 0x1cac37588250e2e 0x122c16c8703103a 0x253c15e42d98efe 0x1dc5a8477385b2)))) (q (q (q (w 0xac458088fc8eff 0x88c3668219039e 0x207623681648f2b 0x189c03f84050165) (w 0x2e0403c8a9d0226 0xee40c2818d0cf6 0x209615e805b077e 0x145c1a182ff0b4d)) (q (w 0x2e4248bc72b05b2 0xaa43b581b11332 0x209448b82dd151e 0x1c0c2da88a10dd6) (w 0x153a412c1ef0e56 0x66442f491784aa 0x209415e805b064a 0x16f2412c2d90e06))) (q (q (w 0x24c456689af820a 0x4b423b80da9603 0x16dc2e884a7057a 0x1cfc4988acd020a) (w 0x2e0e180860696a3 0xb6415887951725 0x1542158c7730e2e 0x181c3cac2710462)) (q (w 0xc0418282b11602 0xa7c012873f0a16 0x1dcc38b828d0542 0xdec1e742b1904a) (w 0x15fc31e85a30a3a 0x12bc205855f0f0e 0x182c0eb807d01b6 0x16f42fd85cf0ba2))))) (q (q (q (q (w 0x16ec2db85c50b86 0x9b408281031682 0x20e415a827104ea 0x1cfc28582b10682) (w 0xa7c01282bd025a 0x1dcc38b828d0542 0x1f641282e7104a 0x17c5ae88fd1201)) (q (w 0x8645a881cf03fa 0x16c1df82230d9a 0x6c437582d9085a 0xa34150829f004a) (w 0x88e41287730e2e 0xb74158c19f06a5 0x1f439583250446 0x1f616c82bd00b6))) (q (q (w 0x2a42111c1d30731 0x1c5c03e872b0906 0x26e406d43998ee6 0x2d045a685d10a3a) (w 0x41408185bd0b6e 0xe641a182b5094a 0x4b439f850b0f2a 0x94395807d057a)) (q (w 0x1c5c14682a1053e 0x1cac17388250ee6 0x9542694399904a 0x8a42a843cf849a) (w 0x26941cc450b8462 0x145c16c807d0906 0xaf408e82c280fb 0xb6617f807d0ec2)))) (q (q (q (w 0x2e0407387e70c4d 0xd0c0c6867b153a 0xaf403e8761023a 0x1cac16c86eb0733) (w 0x98c00485de8a2f 0x11405b802504c7 0x1ac43d68839053e 0x2bf4381857f851a)) (q (w 0x6140c6867b00f2 0xaf4096873f0686 0x173e03e87610fa6 0x1cac28b87170dd6) (w 0x16c0c2885e8a2f 0x177e28b82ff0956 0x1c404f88e50c4d 0x6140a2807700f2))) (q (q (w 0x32415e83bf043e 0x1dc0fe421f8956 0x44415b8627039e 0xaf402d80f70236) (w 0x1ac414f81b1043e 0xbfc16c8717051a 0x1c0c375807d0ec2 0x67c15e421f8bbe)) (q (w 0x15a45c783b085b3 0xb645b583bf80be 0x45c15e856b0eaa 0x145c03e8761057a) (w 0xaf407381188bbf 0xb640a246cd863a 0xc7415e811900ee 0x15fc38b46cd8d9a)))))))) (q (q (q (q (q (q (q (w 0x1f4096873f0d9a 0x1bac2ef8703043e 0x2dc228bc517057a 0xaf428b80f7023a) (w 0x1c0c10f807d0ec2 0x29543aa421f8bbe 0x1dac0f7877b0ad6 0x87c16e88a1151e)) (q (w 0x145e38181ef8dd6 0x11b406b83770849 0x54c2ed81650b76 0xaf4096873f0212) (w 0x298410f457f816a 0x8cc2a845178a2e 0x16c16c88ae8bbf 0x1b3628b821f05ba))) (q (q (w 0x1f840d8891103f9 0xaf402d80c915d6 0x1c42bf86268e7f 0x11439f814500ee) (w 0xbfc41c82b5039e 0xaf402d82d906a6 0x1f43668717051a 0x7bc381821f05ba)) (q (w 0x19122bfc5170dd6 0x19162278627833e 0x1f43b0857f0eaa 0xd4a2bfc517057a) (w 0x16c15a82ff05b2 0x3dc28b821f05ba 0x15fc08e8717051a 0x1c0c03e8761057a)))) (q (q (q (w 0xdd43e241ef83de 0xaf40738b6e843f 0x3a41df87dc85b3 0x1f9c16c43bf857a) (w 0x15fe0c688368a2f 0x1e4047867b02d2 0xee410c814500ee 0x64415e4219857a)) (q (w 0xe6417f81188773 0x51410c807705ba 0x1d8415e85170772 0x228a08cc6eb00fa) (w 0x29842e74219831a 0x1bac39581190e2e 0x20e208cc3bf0e06 0xd4c0fe82ff039e))) (q (q (w 0xa843f082dd0362 0x1c43e68717051a 0x67c02d80c905b2 0x27f41d7405b857a) (w 0x1c0c02d814500be 0x1f43b0819f077e 0xaf408c81ef0906 0x113c223405b8dd6)) (q (w 0x1d8415e805b0eaa 0x45c0f7848300fa 0x16e15e807d0ec2 0x16a03ec0d70b79) (w 0xfac2a7405b901a 0x7be02389768233 0x157a15ec1050b89 0xa5e2898211052e))))) (q (q (q (q (w 0xa5a16cc3e70f91 0x11cc51342978a22 0x12242d184ac8733 0x3ec00482970956) (w 0x3fe0c5840b01fe 0xa5e2e28a290765 0x168c1d9837b083d 0x10c24484850b8a)) (q (w 0x3fc09d878f0872 0x33436e86e90316 0xa6420581f701a6 0x17142d1883281ff) (w 0x102c45883e5150a 0x33406981010f1e 0xe4407f86e903ee 0x3fe20580ff1162))) (q (q (w 0x122409b80fb0b45 0xee62058421094a 0x1fe21dfc61d0621 0x3fc36d878f01ee) (w 0xdf41dc45178db2 0x145c374840b0846 0x6c44cc43b98dba 0xee406482f70552)) (q (w 0x21aa07fc0ff0db6 0xa5c57c855708ee 0x33420588b107ca 0x1b7437481f701a6) (w 0x3fc20481010f1e 0x7de2bc858a81ff 0x154214bcb1f0b59 0x2adc3f243b98456)))) (q (q (q (w 0x5e60aa81788813 0x1b9228bc2750aa1 0xa9a07fc0ff0ad2 0x10822e7c2e5036a) (w 0x1b3606a867b88ee 0x3fe20580ff0dae 0x7da375c4c90abd 0xe2459a470385c2)) (q (w 0x24dc3f7471786ee 0x6bc112472b8b66 0xb0c16283150636 0x14442af473f80b6) (w 0xf9c2a547558a26 0x1dae1b783b28ec3 0xdbc38b81a30d5d 0x68e067840b06ea))) (q (q (w 0x166a357c09100b9 0x1a3b9c57d0596 0x11cc31e477b8c72 0xb8c4ae478788f6) (w 0x1f161e5858e8f2b 0x107c21a802703dd 0x7be542840b0f1e 0xeba3e9c05303d5)) (q (w 0xe4438b47dd807e 0x100c2d6471786de 0x5a2406c1810ff3 0xf2c2a84825811a) (w 0x6bc16048378766 0x30608180c090bf 0x16a2450c1030871 0x40c4b148a3863e)))))) (q (q (q (q (q (w 0x22c600f83b0915f 0x89218cc05b0631 0x16c3da422580b6 0x218602d88608f6b) (w 0xbba179c05b05e5 0x16c40742ef80b6 0x239602d890e901f 0x2542194c05b0651)) (q (w 0x16c49f490180b6 0x3e02d800e921f 0x255a3a5c05b0e95 0x16c00a491180b6) (w 0x6602d8018802b 0x247249bc05b14dd 0x16c531491d80b6 0x1f7e02d87de927f))) (q (q (w 0x2aca11ec05b0479 0xab42af405b80b6 0x2a1405b8106855b 0x254617782a8820f) (w 0x3624abc5791341 0xecc2ec892d016e 0x5122ecc027150a 0x9ac1a9495d9022)) (q (w 0x25de007867092c7 0x182a4ccc125057d 0x240c2c749a1860a 0x160425a4903928a) (w 0xbb62e082ec896b 0x251600780190cbd 0x25ca4dcc0ff0d09 0x2be45974973832a)))) (q (q (q (w 0x2af4588828d06f6 0x289e542840b0d0e 0x28a637986470d15 0x298638386470d39) (w 0x2be2481c51b1205 0x29be56f8a63851a 0xeba473c38711cd 0xd8406681350e2e)) (q (w 0x2a462b48692951f 0x2af424284ad151e 0x190c20584210816 0x2ade2bc82ec9567) (w 0x186c575c2db0fbd 0x2dea30dc195064a 0x163c12285790796 0x2bf616e880f0b1a))) (q (q (w 0x9ac3448a6f106d 0x26e42b683530c36 0x102c55e8683150a 0x2af457e8195064a) (w 0x102c54286830d0e 0x2af454784ac8c37 0x102c24484850c36 0x6400a89768c37)) (q (w 0xb741cc8afc92ef 0xd7413f8318951f 0x186c5304afd86ae 0x186e3d7840b1566) (w 0x43432682f71251 0x11540a4814f149e 0x15b421684190332 0x24a620584210192))))) (q (q (q (q (w 0x63c030c061075d 0x20dc2f58adf0e2e 0x258c530c0cf150a 0x2a3c2568ab3864a) (w 0x1a845428489090a 0x67c2058421083e 0x4b437789290dae 0x11544c849298c36)) (q (w 0x106408681130ca2 0x15a40c2856d085a 0x1064256818515e2 0x2a3e064856d085a) (w 0x19c2580caf51681 0x53c527810d00ee 0x32420c84550292 0x4b45594a4f830a))) (q (q (w 0x102c20f84ad030a 0x2cbe137818e9567 0xf2c1d987e50bd6 0x16342c789b70af2) (w 0x107c2568a8514c2 0x45448745eb8816 0x2acc16e85ea966b 0x12142568a4f025a)) (q (w 0x2a3c2b6842d0912 0x24a6321861b1252 0xd5a527c26b0231 0x9ac4304a8f864a) (w 0x15a43838a611567 0x122424285b1095a 0x1b543b7812d0ada 0x24a4321861b083e)))) (q (q (q (w 0x28a230dc7af0816 0x186c392840b0ad2 0x2b7c3b549298c86 0x102c59a870914c6) (w 0x15a437986ad0e3a 0x2cbc303476b8e4a 0x253c3844a298bce 0xb8c51485bd14c6)) (q (w 0x89c2568a610bd6 0x15a437980cf0ed6 0x12242428abd004e 0x4b4392871d0816) (w 0x24a4321861b0e5e 0x1f7c1a945eb8f5e 0x193238ec7b50c37 0x1f7a3b5c00f0032))) (q (q (w 0x24a61ae8357062a 0x1a22530c3330449 0x29ba55ec6f101aa 0xa345804a6f8816) (w 0x1a1c1738a63019e 0x122455e8855144e 0x26ac20587af090a 0x2af619b85b4944f)) (q (w 0x270456b4b2f8ada 0xc142ec81d6966b 0x36400188af1262 0x12245a685d30bfa) (w 0xea06cc027090a 0x70e0e185d980fe 0x6ea597cb2f0bd5 0xa7c57a85f10976))))))) (q (q (q (q (q (q (w 0x16341e58557169a 0x2d4636b82e70b1e 0x19b403c8455029d 0x3625aec0c90832) (w 0x10b41d98b5d14de 0x26ac24284890ada 0x614096840b083e 0xb9c2c74b5d831a)) (q (w 0x1ea25b7c6f116d7 0x290434c858f0676 0x107c1e580271356 0x29043d44b718816) (w 0x1a64256858f0676 0x253c36c80d90796 0x9c4d580ff1372 0x17ac3d7840b083e))) (q (q (w 0x1714021843881ff 0x62c06680fb0276 0x36434440fb8816 0x121424483b301f6) (w 0x102c20f80271356 0xdec42a8a9081f7 0x26e44d880fa9373 0x1ebc205841f0906)) (q (w 0x3ee14c8b2f0bd6 0x44c03c81c30cbd 0x634578866d021a 0x10b420c84ad030a) (w 0xdb43d780c90ada 0x26ac06c840b083e 0x17ac3d7840b083e 0x3ec096829901fe)))) (q (q (q (w 0x253c205841f06de 0x155c14f40fb81f6 0x9c5ae8b5081ff 0x70e205841f1356) (w 0xf2c5b78b6b16e1 0x3ec51384ad0386 0x17ac205841f0f5e 0x3ee59784831362)) (q (w 0x3641bd85690edd 0x102c20f89ab0532 0x29bc4ee8b6a81b3 0x3ec38d80d90e0e) (w 0x26ac205841f0f5e 0x17ac244848510aa 0x70e0c88af081b3 0x106407d869d022a))) (q (q (w 0x1ebc064856d085a 0x36606c85eb10aa 0x3ee16f82e50c15 0x10e21bdc0ff0b19) (w 0x6022f5c1050722 0xccc54447af95ee 0x26e619989d09357 0x16aa4eec1051259)) (q (w 0x26ac4804a278a56 0x36623b80d89483 0x2a2632f808b1289 0x2aa548c2e10685) (w 0xb440604b2f812a 0x108c01485bd115e 0x298c1468a6f0546 0x892168c5e30816))))) (q (q (q (q (w 0xc9c11245e382aa 0x55430d4327865a 0x186e06b8106865b 0x169206cc0d91469) (w 0x26402e4a6f87f6 0x63425541db83b6 0x2d760a9823c96a3 0x1c45b7c1530ce1)) (q (w 0x1a940a2823d00ee 0x2d261728b4896e3 0x186e02380d50c35 0x1daa5c0c9b90449) (w 0x544a2476b802a 0x2e1618a8224928b 0x2e3e182826d068d 0x22bc5c8c24d03ad))) (q (q (w 0x4bc2554b939262 0x7ba5cec48b1737 0x1e3c5ce848b08ee 0x7be58880d90916) (w 0x1c725cec32d02c9 0x2e7e0b2871d82aa 0xd4c1ee8285011d 0x1c743da8b9f02c2)) (q (w 0x316062817c811f 0x12d42af84c9000d 0x165c3b981f7059e 0x73c2d940078aea) (w 0xf760388ab4859f 0x1ed225ac10d16b9 0x2a6c1ae84c984fe 0x16ce24580d886bb)))) (q (q (q (w 0x2d3a18dc31b1709 0x8a41a4471d86ee 0x1c761b0871c9537 0x12d255ac5350b31) (w 0x151459444b5802e 0x8c414f4b4f95e6 0x16642a3834096bb 0x2e1647a83b08a8f)) (q (w 0x2e7e19388830449 0xd02196c80f0659 0x3240e14ba19352 0x2dfe1738b7e8387) (w 0x33c06b85bd0f0d 0xc3a5d1c423083e 0x17c430e800716fe 0x11cc3c386090c72))) (q (q (w 0x9542ba8699083a 0x11c3e483e71746 0x1e2058a85086a 0x1dcc06780d71641) (w 0x1c405842115da 0x10d43e4804704aa 0x15d43c68a850f1e 0x16cc0f780d90816)) (q (w 0x180c30e830e800f 0x2cfc0e681fe8d33 0x2e8e2fe863c96ff 0x18f25d2c22f0375) (w 0x168c23a846f05a2 0x364542840b168e 0x1ef2168c00703de 0x107c21085b30346)))))) (q (q (q (q (q (w 0x102c531828d05a2 0x1c0f780d9150a 0x7842698770800f 0x366288850f039e) (w 0x2bcc0d1c3670ed1 0x143c28686ab0ee2 0x7be00386e90a22 0xdd4168c5690ed1)) (q (w 0x27941684367800e 0xb46003870106ce 0x3640f788e70589 0x144c2af828d0e2a) (w 0x1ba416885110816 0x3dc1624007800e 0x7be13c880e81b3 0xb460cf892911ca))) (q (q (w 0x1d1a1b3c5650da1 0x13922d9c125023e 0xea3dec501162e 0x23220d5c4c50356) (w 0x8cc17648e78316 0x24e24f2c2551253 0x2bdc0bf4b178906 0x2260448160968f)) (q (w 0x19f24d8c4831361 0x44c3a34ba780d2 0xfb40474ba9821a 0x163a1f6c2f70f16) (w 0x2b3c1124bab88da 0x254e23b8952959f 0x19f25d6c4990d19 0x15a43b64baf8312)))) (q (q (q (w 0x26124a9c00712a6 0x43432f498580de 0xabe23b82ae9763 0x2ece280853f1455) (w 0x254a567c2f3159d 0xbcc15449538aca 0x3dc46342a981d2 0x2ede23b8642976b)) (q (w 0x1dda4c2c2811309 0x134a5dcc7270b5e 0x2dea269c53103a2 0x4343384b7b8a42) (w 0x254c5db86fc9777 0x1ef400581cc977b 0x8d61018205046a 0x11dc5dfc40b083d))) (q (q (w 0x2f0e5a684a69783 0x254c38285611779 0xc945394953800e 0x2ef60c387a694e7) (w 0xeba5d6c4a11759 0xc245d04bc580d2 0x146c1ba88968613 0x4e25d0c95305ce)) (q (w 0x14ac2714bc780c6 0x28e61b68a3889c7 0x16b25e4c53d109d 0x1d1a5e5c18115ee) (w 0x1c5c44f4bcd82a6 0x1ef238bc0070e8a 0xb9c358489f83c2 0x2ec60898bb0979f))))) (q (q (q (q (w 0x2c02106c2e70419 0x236c06784390722 0x2a145d08711051a 0x254c17380f708ee) (w 0x2f4608a8b018816 0x32454e88190ced 0x254c1738ba111b6 0x2f465e88a9d88ee)) (q (w 0x2f442c28ba10d25 0x6443bf4bd192a6 0x2af42b08bd08eff 0x80c12c81ec957b) (w 0x37c32a4259840e 0x2b025e8c0710292 0x12e42114ac189fe 0x6644c88ba897a7))) (q (q (w 0x1c216841908aa 0x2af4396869b17ab 0x9344ce4bd7800e 0x2d4c5edc2b717b3) (w 0x102c3238bd697bb 0x2bc25ebc95308ee 0x10b420c819911de 0x1cb4477c4770816)) (q (w 0x1c34d8abd17ae 0x26425ebc953116e 0x43432a81910ade 0x21222b7c68b0226) (w 0x51402f83b10ac2 0x15bc58880c90322 0x191c55e8bd70d16 0x15be4a9840b08ee)))) (q (q (q (w 0xbd2323c48b1469 0x11dc205848b0ac2 0x2f5c2b785af146a 0x15be0738ba885eb) (w 0x1c5a441c32b1105 0x33c21c878f090a 0xb9c20580f711b6 0x236a38bc47712a6)) (q (w 0x10b420c87170386 0x1c34d895305ce 0x70e003872d08ee 0x2d3a38bc18711a1) (w 0x70a468c1e1160e 0x1c4a9872d0b0a 0x1a6c5ea88ee8387 0x102c36680070386))) (q (q (w 0x49444f41c392a6 0x23fe20588fe91df 0x8d24c8c5010ae5 0x14040f0889f125e) (w 0x227e0ab8162846b 0x1dba11ac5610469 0x2edc3498873129e 0x24be0e1856112a6)) (q (w 0x102c49788350e49 0x254a41ac1c30ac2 0x158447f492f8b0a 0x254c41a80d5125e) (w 0x2c0454e48358386 0x24be2b0869291ff 0x2e84497856111fd 0x20d44a985850386)))))))))) (q (q (q (q (q (w 0x23fe2b08724906b 0x20d641a81c3176e 0x2a760cf880f15f9 0xd6a55ec5fd1699) (w 0xd6e54e832304f2 0x228c45981d914bd 0xbac4ce48a3924e 0x297e57d8b029167)) (q (w 0x158438886c105a1 0xabc52f857308ae 0x20d417a842d0832 0x24fa168cbb70386) (w 0x102c3c184578906 0x2ecc54e4a5f8d82 0x1b043b78a5f0ece 0x2edc168892f106a))) (q (q (w 0x70c2b082f50386 0x70e4a9840b0d9a 0x2c82168c19f06b5 0xe1c27142f583a6) (w 0xa3407b82b486b7 0xb940dd44e3860e 0x892366c2a10546 0x172a41ac28104f6)) (q (w 0xc044d04a5f8bde 0x2a7616e81689343 0x251624c84a11289 0x65443084c906ad) (w 0x169c1ff85a88993 0x2c0604c822495fb 0x812581c4f90ed9 0x1a3fdc7fb0fbe)))) (q (q (q (w 0x13d40034b0789fa 0x22345d28798969f 0x2e9618e885e9743 0x1c9a5dbc4f10ecd) (w 0x73c1ad4bd589ea 0xcae1958a6086b7 0x5322d3c5430b4d 0x170c07d4a61822a)) (q (w 0x2f7e24c876a97af 0x153a2d3cafd0b4d 0x9b407d4afd8b2a 0x15c6297857097c3) (w 0xcc408a87af11a9 0x2641338b668f5f 0x3ac568409d813a 0x2f8e24a844a95a3))) (q (q (w 0x2ec251ec44f1479 0x12844664bb1822a 0x22f627c88bc919b 0x3021b2c3651041) (w 0x6641ae40c1852a 0x20862868b7a86bb 0x2722b8c50f0ae1 0x64411e409d84be)) (q (w 0x97e0e886a6847b 0x2e4a196c1950659 0xc2c4f346a78006 0x2e4e0ca8b9c96f7) (w 0x20da047c195011d 0x6445b8436186c2 0x1ade27786b6906f 0x2612060c4130181))))) (q (q (q (w 0x37c25a49858326 0xfb60ca83ec896b 0x240a1b0c95f06c1 0x6740a7490389ee) (w 0x61e0c38a9896e3 0x24ce1938933173d 0x5f2143c2870a75 0x5643ec4b9d82ae)) (q (w 0x2f9e039814697cb 0x68a5f4c4a112ed 0x18320d1c50d0a22 0x1bfa5f5c27104da) (w 0x13ec5db4bed89ea 0x78419482c0976f 0x2eee0898bba97df 0x199a5f8c2910545))) (q (q (w 0x173e2e782a7036e 0x19c2333c9b10955 0x6bc16249b1823e 0xd0c5f0834697e7) (w 0x5a25facb2517c3 0x6025fbc07f01e6 0x84c1894bf9812e 0x2fee29587ca8627)) (q (w 0x1aa25fec2711649 0x3ec2e74bff86d6 0xd0c5fe83488b9f 0x256e4ad83b297fb) (w 0x3ea600c31d0581 0x8265fa8bfd0412 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,66527433515093),(4,1805979735667294212),(7,119860593524869),(8,1035946675980648595),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,990895282853200005),(45,7121289985950399873177),(48,57179302404103),(62,119989023840511190087385094),(68,6936754982421592703109),(71,58337607546889627984101508),(78,127007955738767),(96,391843405895991315),(97,8523710524),(98,8191210140627239084179),(99,14429888659),(108,12282282007),(125,14905446628856040955950),(127,67623992074276),(131,1992356458997481521156),(140,57180980633648),(185,67404108418090684514402440),(188,855786744276238478),(195,35735805788177),(209,125351507066965),(210,118761685434400),(211,213861857525859),(212,216060880781411),(213,70126147029229947958919301),(220,1315079681447600132),(221,1315106069726666756),(225,761166618121920597),(228,12148121733),(229,8707908163811694452869),(230,1026919682631049348),(234,32038674285319895036256262),(235,1324114368627269638),(237,7305698876042572267655),(244,819750800968704134),(245,1035923583082487942),(246,1035927981531652230),(247,869298643810984098),(251,7248248891),(252,38387232159450402956697625),(253,454910297111961625),(260,14905541226988472541216),(262,55531041988661),(263,544992186538844167),(265,1806001728584532012),(268,4362584081),(270,105565801316527),(271,468429892288667684),(273,468430991934283783),(274,102266259734690),(282,9187518997881305858217),(286,67103500285672163697148052),(288,15053034108739421585474),(295,30239925592079),(297,999883789940473998),(300,70126183859670450447646854),(301,139654017433777),(303,468430989786751023),(305,1744450652739608897723787269685252),(323,311994441502579288907440308268),(331,1148539963521728616),(338,1148524020469465248),(340,815247201072857241),(342,4501446951832817950759),(343,69824827531319),(344,869299194305052825),(350,123615875086332472095555588),(359,752170963739402334),(360,9445881489758484709529),(362,57180443181063),(363,864795044384964763),(364,69825297244231),(365,12752224443),(374,32038895677780574549164076),(375,869298644079460514),(377,103915996954786),(378,17614360195764928077432756408097587204),(388,572024227247915055),(393,38085074311363111413989420),(396,1148524020670759074),(397,869299743725289634),(403,105015642783906),(404,1148522920622260386),(405,140200551743650),(406,7121298992049941659803),(407,12282355862),(418,56631157776409),(424,69825901404247),(426,4685968447862754295870),(429,1044962114592628775),(430,9445602263832808669337),(431,80273342496835),(432,15053011587991498956848),(433,69825968529475),(434,32039670540121858879045636),(435,12148039800),(436,8117540287062320873620),(437,896305396087570564),(445,50581561843748),(447,11953940565911115702276),(449,116561924366468),(450,6778527761),(459,3837386691974577709063),(460,6107603004),(461,12027736550504854511622),(465,136904701436071),(466,126457663250566),(467,139654017433774),(473,15053020595190753755202),(475,923326993851793540),(476,59380607721517),(477,932334193106534532),(479,14462814842529937571886),(480,986377388634980484),(481,554003234286264358),(482,119860593524899),(487,468430992672546863),(494,761196308224704647),(495,57181383041069),(500,4685968442364122488902),(502,869294245227544724),(503,8523538511),(515,1712272),(516,2474716442137541268054358318596142),(523,14351972260597132320786),(525,1751951388109856789),(555,1153061705292726367),(564,56630687997974),(565,14899970267),(600,6980149333),(602,999920074293977235),(603,4021845122763840700453),(608,88255422209552704338296836),(612,1153027620096778402),(617,468430992672481327),(625,680113367083835445),(645,6979690533),(650,968378385771577497),(651,59380607754257),(660,1153061706366836926),(669,13503584176538181550126),(673,131407076245678),(674,139654017376430),(675,4686022493804511608892),(695,1116976830362067064),(696,33551491928950896100589612),(703,14831591441),(706,46733606690841),(721,15053020596840490975298),(723,1153061707775983790),(729,1116993323036344440),(731,1751936540138848260),(732,999903581619536019),(733,1769950938648330244),(734,1787965337157812228),(735,117661570228391),(736,1751958533056086060),(737,1823994134176776196),(738,1842008532686258180),(739,990895282853150867),(740,1193490186344906756),(742,3318025),(743,8194355953691415560143200380420102),(745,3252501),(747,3318037),(748,7231862348606625349765),(750,3252503),(751,57178698678317),(752,3219739),(753,95669055668379),(756,3318049),(757,47834259185671),(759,3219749),(760,3252517),(761,3285285),(763,3350821),(764,3186983),(766,3252519),(767,3285287),(769,1769972931565568044),(770,14352044320389790793794),(771,1783483730447679532),(772,14499618272979467206722),(773,1819512527466643500),(774,1842030525603495980),(779,3350833),(780,14794766178158820032578),(781,3136266277794537988117),(783,968379483134885942),(786,3350847),(787,972894630453649558),(789,3252549),(790,3285317),(791,3318085),(794,3252551),(795,3318087),(796,14942340130748496445506),(797,14647120165776485146642),(798,14610298737421724516418),(799,14757800630218742456338),(800,454892702778163205),(801,55531511930965),(802,968391030826279062),(803,8523538517),(804,80273342496875),(805,311992929939422362203222278210),(806,92368775725188),(808,1026900988382969956),(809,954843394345042004),(810,864771401797632064),(811,1143994578694602878),(813,963850593599782998),(814,414377898989232153),(815,819735405523927094),(816,1035908187637710950),(817,684627416702812184),(819,140754602614816),(824,810728206269186100),(829,5704925204),(832,47833453633555),(838,1117012568181407864),(844,32038895686787773938122796),(847,56630687506451),(849,33539064520742),(851,1324114371378864147),(852,1044962120432017577),(853,495453140528414807),(855,7305658333200229924999),(856,32989040254996),(858,6980149296),(859,60480052568151),(861,391843405828882440),(863,1026940575633997924),(865,572007736049934361),(867,35738154827801),(868,54432000286740),(870,88255274473445787856699396),(871,1324087980348203017),(873,423386199231766547),(879,8560113501852780404871),(885,4501505510174121058354),(891,1035926876180766772),(897,7248289851),(901,2150168177918503742550628370685956),(907,35738154639377),(910,32039855016569794759639046),(911,1035926878865449012),(917,6752183940747769995358),(921,1026919679208005684),(923,1144039658134380649),(924,15301812291),(925,1026920778719633462),(926,1026937271394050132),(927,106115154411670),(928,8121057328),(929,7382827053),(931,1116972980930379896),(933,77378373745326065200660625),(938,7181320242),(944,59380607868999),(949,119860593524904),(953,69825297096763),(957,262474119626695511910847709250),(959,92919001432197),(961,56631157776466),(962,46733271146516),(963,14610298739071461736514),(964,1035927977974374454),(965,103366241099909),(966,8523595838),(967,51682885672982),(968,59379802611780),(969,140200014823577),(970,3959857188),(971,382838957635182617),(972,382838957366747161),(973,3837386676579804168214),(974,30225580658762184805892100),(975,57181517570116),(976,131401304367238),(977,391843406298685460),(978,69827176489022),(979,17593863946257),(980,67624126308374),(981,51682885394454),(982,34088551882774),(983,9408875427564239454361),(984,391851654649405465),(985,486445941139071012),(986,106115691282594),(987,972883632652992648),(988,495453140528439366),(989,936832844864536709),(990,9187518997880366219398),(991,66527836299312),(992,106115690905654),(993,140200014823574),(994,50582702825532),(995,17114259606),(996,8523726942),(997,572017632124526614),(998,106115154387079),(999,126457663250575),(1000,8523726910),(1001,1035923583082487951),(1002,69825297129527),(1003,118757524684936),(1004,855768601864618126),(1005,25994340200031293565616132),(1006,57179302453255),(1007,869296994543542434),(1008,30240126828564),(1009,1148536666665304214),(1010,262470492037476332793191841836),(1011,118209782292615),(1012,1026919676791791668),(1013,140202162692249),(1014,84122639433780),(1015,69825901346878),(1016,1026904286045216792),(1017,10067542163),(1018,14295416979),(1019,855784546259771542),(1020,1148539964663251087),(1021,8560158547195238596744),(1022,571992890495336480),(1023,8523571262),(1024,46733808001044),(1025,84122774044758),(1026,10939973686),(1027,6778748988),(1028,6493974569610265034885),(1029,8523579452),(1030,9408839390521353044118),(1031,106115557081250),(1032,9194766406),(1033,1319004),(1034,9482747966750613733440),(1035,972865490711019653),(1036,6174547985),(1037,45633759518740),(1038,846764701211852893),(1039,8523373159735077953688),(1040,4021795574920528740398),(1041,262470492037476332793661726766),(1042,8117490733721517818004),(1043,770125),(1044,67077457584181),(1045,32989040255012),(1046,11990861078954968186946),(1047,57181383131172),(1048,69824827506758),(1049,55531511914578),(1050,837766848812695697),(1051,549711875004376705654991257652),(1052,34088551882790),(1053,3984965149814021595204),(1054,57181383336006),(1055,8523710556),(1056,571992890495377446),(1057,468430992404308006),(1058,118761685459092),(1059,140754603065559),(1060,1026926273861558336),(1061,136903559659604),(1062,7969754636150751002757),(1063,117661570228358),(1064,1026920776303419446),(1065,125356540272694),(1066,6174547993),(1067,16711483476),(1068,35737685065760),(1069,572004986129932313),(1070,2150158270771006118245676664365100),(1071,12752183459),(1072,140750441808034),(1073,495453140528291910),(1074,59379802611732),(1075,55531511914516),(1076,83015275585544),(1077,8188108892),(1078,8523653212),(1079,999905232900243598),(1080,382841706145816601),(1081,69824693149749),(1082,105007723020320),(1083,140750441922748),(1084,14647012062339038109705),(1085,7248453652),(1086,414377898519330836),(1087,6174220305),(1088,16711483492),(1089,1148539963320828054),(1090,1026919679275008052),(1091,15302197357),(1092,864790090676076569),(1093,990895284665188492),(1094,382836208453320729),(1095,17114562779),(1096,8412580039323250327572),(1097,696352),(1098,5704785945),(1099,486445941139210300),(1100,6778691654),(1101,1182079702824601934320332160512943456423944196),(1102,6174695484),(1103,990912325283381388),(1104,391858252256043027),(1105,9445881510101060608169),(1106,382835108740366361),(1107,6308765721),(1108,92368640614409),(1109,69825297104947),(1110,46734747738180),(1111,47832917008403),(1112,57179168219141),(1113,38085074315869460290248750),(1114,1157562006385262718),(1115,47834460495897),(1116,69824827531334),(1117,6308929568),(1118,6778675277),(1119,999887088274006158),(1120,869299194305052817),(1121,1040437078246555702),(1122,30240126844950),(1123,4058752127208035762198),(1124,8523538464),(1125,45633423851542),(1126,1148531716178313370),(1127,47833453846550),(1128,9371986446864738492566),(1129,990898033511268492),(1130,140203706269879),(1131,238708374114467845),(1132,7674638263316085088398),(1133,50581561843732),(1134,8523579479),(1135,139652339400799),(1136,140203706269883),(1137,7600851279873414643848),(1138,9445602261084499361952),(1139,69824827367449),(1140,752170961121763381),(1141,999903581149773966),(1142,1153027619761291424),(1143,9187518997881305768087),(1144,8187977788),(1145,8187715629),(1146,720660063086346249),(1147,136902083248192),(1148,69827176489054),(1149,8117414164280642797713),(1150,77077544288009656045191330),(1151,136902083379264),(1152,9445881505701738938530),(1153,815232904535515228),(1154,56631627538470),(1155,314470321470415540720478142508),(1156,770139),(1157,824228558918180951),(1158,17614096554156082120614521895129235460),(1159,1148518521837469846),(1160,869296994543485073),(1161,118209782243481),(1162,8188108860),(1163,57178832896047),(1164,12818833502),(1165,972865490711134341),(1166,140750441693329),(1167,8781474434586324025489),(1168,3837386685926659637270),(1169,56631157776406),(1170,55314850221941643988271239),(1171,140200686051494),(1172,32947139582506186584784942),(1173,1035944471051493460),(1174,56630687973398),(1175,136899399024664),(1176,47832447107091),(1177,67102135271651103980306577),(1178,1071984270166507591),(1179,7121298999747663904913),(1180,140202632265839),(1181,999899734335553686),(1182,9445602261084432236694),(1183,1153061707239137442),(1184,468429893160902701),(1185,69825901404198),(1186,1148540514217672758),(1187,127006881923183),(1188,106115154362518),(1189,140754602934335),(1190,9445881505698315427862),(1191,17114259609),(1192,7121258459652959781012),(1193,57180443811892),(1194,382843355748802580),(1195,53881573171255),(1196,14647012062339038109700),(1197,1010192321428087880139038900290),(1198,5903647236803349250118),(1199,7181500464),(1200,25994340335139282386731012),(1201,869299194304921649),(1202,34088551653395),(1203,14429986999),(1204,6107603012),(1205,140754602877118),(1206,45633893752854),(1207,8191210140627239051399),(1208,25389877416323669033009156),(1209,10805051408),(1210,544996034964373574),(1211,981897982156111924),(1212,981897982156210240),(1213,7674638256168252801157),(1214,69822679752751),(1215,122060287959063),(1216,1153061705292939440),(1217,6494033124651959435400),(1218,95119098388615),(1219,876648),(1220,7969808679346279424133),(1221,59380608000079),(1222,69826236973159),(1223,57181383442500),(1224,1153058409308422313),(1225,876604),(1226,8523653180),(1227,1026937271796531260),(1228,104465886920839),(1229,17614096554156082120664081284723015724),(1230,38085074315869460290191404),(1231,876636),(1232,14905446628856175190060),(1233,6174507067),(1234,140203706269889),(1235,1117010915222388856),(1236,69827176046639),(1237,9445881505701805949078),(1238,69825296998447),(1239,119989097627488584571437060),(1240,6752319061932744146996),(1241,11252991316006586122306),(1242,30239858483222),(1243,6174416941),(1244,140203236507823),(1245,6913040420),(1246,6174548027),(1247,1004420927289540672),(1248,468430992672219143),(1249,468430992873758767),(1250,468430992672809039),(1251,140754602877111),(1252,54429986775062),(1253,486445941273698372),(1254,8523702366),(1255,69825297129531),(1256,1148544913472209071),(1257,8523472928),(1258,8120999984),(1259,69823350923296),(1260,25389988159855548839403526),(1261,69825968529509),(1262,463918595878346759),(1263,1148554259321061566),(1264,118210252169382),(1265,972895727079120967),(1266,274855635860936928313903366196),(1267,69826370846779),(1268,423386197419933721),(1269,981902380337037398),(1270,999917878961684551),(1271,14942434715137905098818),(1272,14610393321811133169730),(1273,1004420928631717972),(1274,17114521783),(1275,1148539964663324862),(1276,14027423943),(1277,5704884256),(1278,122060220317767),(1279,122060219670551),(1280,69827176489039),(1281,106115020128404),(1282,7248511067),(1283,1826848),(1284,8523669566),(1285,8117490733720645304465),(1286,6493974569610130817159),(1287,57179168251921),(1288,57179906801696),(1289,57181383442509),(1290,140203706212542),(1291,468430992874135631),(1292,57181517504580),(1293,8560081976655523119113),(1294,463906499438460975),(1295,463901001544548359),(1296,144296838723706290810476723457673614475268),(1297,13355515972),(1298,7674638256168252850309),(1299,1153061707239112815),(1300,980480550009685442547434135576),(1301,136905171468519),(1302,131407277514886),(1303,6308438033),(1304,8523669598),(1305,92369245626500),(1306,770133),(1307,468429892288561160),(1308,1044961018638082117),(1309,55531511750709),(1310,999917329071923353),(1311,125355600846953),(1312,77380661294707545201705110),(1313,7010550965915685666961),(1314,7969961814377993674887),(1315,1826908),(1316,745555),(1317,118757524643975),(1318,6913015887),(1319,97313759158351),(1320,972895727750684820),(1321,69825901322327),(1322,99513923313749),(1323,6979706919),(1324,720660063086321797),(1325,100616589467780),(1326,91816133959767),(1327,2400521),(1328,972878135564640392),(1329,391858251249393671),(1330,97314161918056),(1331,391843405828792327),(1332,10810269458237556883522),(1333,17614096554156082120664074686847877136),(1334,468429893161099300),(1335,1153061707239252167),(1336,7382827109),(1337,140204444467393),(1338,55531042127892),(1339,60480119382033),(1340,1148544911525994665),(1341,6107619360),(1342,630816),(1343,50581897322528),(1344,52232909922324),(1345,35738289045529),(1346,67),(1347,35735805804564),(1348,65894058047291064350457910),(1349,572008833883758630),(1350,991299),(1351,1153061705292939424),(1352,35738289135648),(1353,972883632652992660),(1354,977398225181523992),(1355,571992890830938160),(1356,17593863929873),(1357,292766964148117536),(1358,990879888884990013),(1359,571992890830938144),(1360,35738289086496),(1361,122060287959175),(1362,127008492937351),(1363,212945636025596127444004290564),(1364,6308945987),(1365,69824827367479),(1366,81917643235378),(1367,1062977070777794597),(1368,999917328668999815),(1369,140750441693233),(1370,69827176153135),(1371,37178379951157388293554220),(1372,571992890495352854),(1373,572017629976780822),(1374,10884056437281778139202),(1375,127005875314838),(1376,8523427186985137373320),(1377,35738154827793),(1378,1148524020133838998),(1379,69825766891573),(1380,97311141642300),(1381,972861642218995745),(1382,423386197419933718),(1383,1148517422460141730),(1384,84122639843412),(1385,968361891083747464),(1386,2576128490155799620174094440783916),(1387,88859885128367218314625030),(1388,57180846399558),(1389,67077189247046),(1390,468426042990862359),(1391,15089819494550180372486),(1392,5704810556),(1393,981897982155882520),(1394,423386197889835033),(1395,20272877106370138091793196425368715270),(1396,104465886920857),(1397,7121298999747059982498),(1398,67076383744045),(1399,69823398966405338145874054),(1400,74961296977421648721526932),(1401,1040457421293019305),(1402,50581092057133),(1403,16040902799),(1404,391858251249369095),(1405,8523669591),(1406,572014333656555568),(1407,127006345191593),(1408,837764099563708551),(1409,136354743648361),(1410,15089914069593136472110),(1411,8120885333),(1412,59930363666502),(1413,2150158273189152981948456065581074),(1414,8560104498502420471974),(1415,8523726935),(1416,5839167508),(1417,147019596890410258641206522568857549652012),(1418,549493036716564530),(1419,140200484135007),(1420,1121515609998917656),(1421,1116976830227726456),(1422,30830043577577798159613956),(1423,16039903336),(1424,262463237744553761983627837444),(1425,1747451633954234372),(1426,14905541226988472623148),(1427,140200686051478),(1428,1071983720276615337),(1429,6494015113553259995281),(1430,792726454156722215),(1431,6494042131851214160008),(1432,7969754636150751019153),(1433,972870438513459345),(1434,88859885128367218314625047),(1435,57180443762756),(1436,4058752127205888016406),(1437,572013781216305199),(1438,14295687315),(1439,1044931881915957381),(1440,247607957346947703477347958790),(1441,69826236973135),(1442,51682885648463),(1443,8818579617206003564698),(1444,454899300049502253),(1445,1044962121572753543),(1446,14610298740171107565634),(1447,66527366406229),(1448,6308765713),(1449,391847256133115929),(1450,140203706269759),(1451,57179772289032),(1452,130857454854183),(1453,8523538494),(1454,490925348289396781),(1455,69826370871355),(1456,572013783833829438),(1457,468408449798365206),(1458,7248535643),(1459,8781690628261239111814),(1460,32040297616812779986280454),(1461,59379802447925),(1462,118209782268057),(1463,810733154071511092),(1464,972861642084851848),(1465,7248240693),(1466,91813382119446),(1467,382835107062530056),(1468,12282282137),(1469,69826370822199),(1470,262471399174571908733356851244),(1471,70126110063690805182537894),(1472,9408879931164068249762),(1473,119687567144360528807575596),(1474,5903647236803349250116),(1475,423386199232012307),(1476,7382827085),(1477,959354691829022856),(1478,35738289086489),(1479,35737819275296),(1480,1324114369768120326),(1481,66498041377804351131893908),(1482,35738289143853),(1483,4362584109),(1484,57180980633668),(1485,51678724415509),(1486,999919526551486614),(1487,67102135280663800927486102),(1488,88255274563518880117104644),(1489,10884056434532395089986),(1490,12953510051),(1491,1116971880478351369),(1492,1116976830361927800),(1493,14831943740),(1494,1148554259388268664),(1495,1116971880478416921),(1496,84122774044726),(1497,1148554809680715945),(1498,5571412163400812912710),(1499,126459139006569),(1500,9482747976646218530880),(1501,810732055700734004),(1502,35735805804561),(1503,50583374045252),(1504,5839167556),(1505,14610298738521840123970),(1506,57179302469649),(1507,13745371906055),(1508,9408915964910768808070),(1509,9408875427564709216406),(1510,1116977928732704888),(1511,35737819324436),(1512,4381475894446865923553052784099392),(1513,3726688205987186515988),(1514,1035933475532513344),(1515,2150098845719558045365482201071620),(1516,38085074315869460290175015),(1517,2555846072693576652372803670343702),(1518,171519926963825246001728762837231802195990),(1519,1148540514352070824),(1520,14905446628856108064800),(1521,1148538315932745878),(1522,7010614012461909713038),(1523,65287897906426778783719557),(1524,9408843900169234055220),(1525,1842030526073356337),(1526,1035926878462746676),(1527,9408879909722651959458),(1528,29139474219027),(1529,12282257558),(1531,8117526762517664243845),(1532,8191286718314249896081),(1533,1076430136238858262),(1535,574474000446768720772995268740),(1536,12953510054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720782,get4 s2720782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc23185e102a1 0x118e03786ae82a3 0x251a2f0c28f0541 0x251e21d87cb070e) (w 0x2aec29589350f61 0x24d60808b750202 0x104c06081510bf5 0x19c1658b1d03ae)) (q (w 0x1aec358824d00c6 0x2a141468b53056e 0x104c58e40c18202 0xd6e1ad87ca82a3) (w 0x19c25bac85b159a 0x3942e34bf581ca 0x10dc18681508b8f 0x4045428ae5159a))) (q (q (w 0xb9454d82a682a3 0x122c0808b749537 0xadc024843a96eb 0xe1c1d64bfd820a) (w 0x300e27e854a875b 0xdfa602c18b0685 0x54c3294c078c52 0x5960b2816900fe)) (q (w 0x2b340a8804910b5 0x18c58e41518202 0x174406d4c098276 0x303654285b71817) (w 0x303e6068025053d 0x10da5c3c413170d 0x41e60681070826 0x2b2608c10f157d)))) (q (q (q (w 0x303c3584c138122 0x15743c14c0f851a 0x231c17f8a26982b 0x305e08087b1144f) (w 0x10ea60cc4f30dcd 0x305e0808c170906 0x1f925efc4a117bd 0x2e1c6064c1b84a2)) (q (w 0x307e08a8948983b 0x26820f3c1e70581 0x30861a4834304e2 0xaf2611c06d0289) (w 0x1ee215ecaa9170e 0x19c2554c52f072a 0x2cac00d4c2581de 0x3400981ad035e))) (q (q (w 0x40c4d74b2b802e 0xc141808b68935f 0xdfa613c7ad056e 0x30a61d783a90046) (w 0x30ae614862b1699 0x232a616c3a90792 0x22822f5c5eb0082 0x1ac2e585bb0826)) (q (w 0x88c1d483af0046 0x305a450ca85071e 0x32c2e248cb871e 0x10bc2684c1781a2) (w 0x24e4268442f8ab2 0x30be27a87769273 0xab655d85930559 0x1b4a2c9c96d1259))))) (q (q (q (q (w 0x73c57446d38826 0xa14460496d89ae 0x137c2df84e09863 0x30ce0368a0c8b7f) (w 0x2d8261ac0b71819 0xc0c3f24b61860e 0x30e60cb8148986f 0x30ee2be830b0b35)) (q (w 0x6dc30182df053d 0x2d240eb8b1d0bf6 0x20e445782b5020a 0x122c5b04c3d851a) (w 0x12c627c84b096c3 0x261a233c4670901 0x13e44c34c3f89fa 0x1de2620c5610ed2))) (q (q (w 0x1ca2620cc41187e 0x1112621c7011052 0x4a41614c458252 0x14442878974988f) (w 0x206e40d84208a23 0x2a142de87871819 0x112424e83a48f0f 0x15844a1874e92eb)) (q (w 0x1f1c1628759039e 0x250e08a8abf0ea2 0xabc32d8a47088d 0x2a4c56880df08ee) (w 0xabc35e4c498efe 0x23c36886b908a2 0xabc32d408f8286 0x2b4458d80df08a2)))) (q (q (q (w 0x1dfc624808f028a 0xbfc0cc835304fe 0x11441578722811f 0x31245e887d69893) (w 0x1c8439681910efe 0x11242514bd1860e 0x27c10d83c106d6 0x5640be87d90802)) (q (w 0xbfc2c8808f01be 0x2f440cc891b1526 0x23e3eb807100f2 0x10061ba84ef1395) (w 0xeba251caa30749 0x2f4609d89ff93fe 0xfc033828d154d 0x2a9e09b813d0542))) (q (q (w 0x112a624c0690ce5 0x244c35e4c4b8252 0x1234299859c989b 0x31461fa8404989f) (w 0x11f44474c538b5a 0x1e7e279879e98ab 0x315e291851b1681 0x316609d801f026d)) (q (w 0x316e53f89bd0c0d 0x41a62ec0670761 0x11c41d94107983a 0x317e4da8346983b) (w 0x4ec14980411641 0x317c15a82b918b2 0xdac2214b2192ca 0x318e2b5865298c3)))))) (q (q (q (q (q (w 0x2adc2c44c6588ee 0x1c3914ab78b1e 0x8d62b2823498cf 0x20824a1c9430dc1) (w 0x152a634c5790aee 0x203c1ab4c6b8ae2 0x1d4411a86e098db 0x18c56b4235885a)) (q (w 0xe3c27784af075e 0x12ac1b88b4d0bfa 0x20540c5851b097a 0x1a3c15587530e62) (w 0x13bc25785911286 0x199e0c5866695af 0x1a3c37088a30e42 0x8d456b84c71286))) (q (q (w 0x2bec3ac48a38e9e 0x284c3f248a39146 0x8d645182349287 0x80c36f807717fd) (w 0x139a36fcc1103c2 0x1e414548a3835e 0x4c10b81ff04b2 0x96610d81af035a)) (q (w 0x2caa56bc4f914ed 0x13e428d8ad714ca 0x2ffe2b086c094cb 0x4c006864d14ca) (w 0x13cc2a84a65802e 0x9d45954c118a36 0x140c3604b2b84d6 0x2cac2638c1104b2)))) (q (q (q (w 0x5c32a89130d42 0x1382489c013001a 0x1a8448986c50a02 0x19540d78a650a56) (w 0x244e00b8013001a 0x5c32f8bb117e5 0x1af2532c013001a 0x1954532891316c2)) (q (w 0x5c00680130da2 0x2d862b1865294cb 0x13a428186b50ca1 0xaac3508b2b04b2) (w 0x5c34184c70caa 0x966368800d0026 0x195c12c894f0cbd 0x5c006801314ca))) (q (q (w 0x4c3de42598d06 0x964362864d035e 0x5c34186d11226 0x1b0212cc013001a) (w 0x12c42a583a91472 0x286c35047bd835a 0x6b42a783af04d6 0xe1c29584fd035e)) (q (w 0x1b140d784e509c2 0x286e27f864c9227 0xb9c51cc56b0d49 0x4c00b800d0ca6) (w 0xacc123882094cb 0xbfc1a088d50cbe 0x163c2ab85770b5a 0x195c35989bd0b1a))))) (q (q (q (q (w 0x2fce0068013002e 0x3046208845d0869 0x13fc32883df10b9 0x4c00680170d42) (w 0x217636586b309d2 0x7dc637c51b1851 0x1c532834110ba 0x1acc56c863d0c56)) (q (w 0x1b1427383871822 0x31c636584e9035e 0x5c1808b790cbd 0x2de60d78013001a) (w 0x23ac07b84a50875 0xbfc5bc885d0692 0x2fcc6088ad918e2 0x139c1c383f907fa))) (q (q (w 0x1c53286c5035e 0xb1a42ec3e309d2 0xc1c32f82c79762 0x6bc42e8b5b05fe) (w 0x3400b86551226 0x6bc35e8b670026 0x111a42ec0130d8a 0x10b43c684831006)) (q (w 0x5c0068653089e 0x1fac32b4b678026 0x343298b6716f3 0x2de25b3c013002e) (w 0xbfc28a865f060e 0x19540d7865316ce 0x2d9e009800d002e 0xe1c44c8a1b0d81)))) (q (q (q (w 0x244c36288a316ce 0x217400680170026 0x153c59586a090bb 0x13a400b800d0caa) (w 0x244c42e80130a56 0x228e5d5842a90bb 0x18f430089af1669 0x24b421a83eb0c72)) (q (w 0x162c1bc85550aee 0x1adc509851b1396 0xe3c36586b3095e 0x244e27a800714ca) (w 0x244c360c5670d81 0x4c27a80070ca6 0x194a489c00d002e 0x244c32a4b2b8d82))) (q (q (w 0x2174009800d002e 0x28f2489c2590d06 0x25d6227811d12ea 0x228e1b684bb1145) (w 0x18fc00483970c31 0x1acc25b845f0172 0x1f92004c4af0d96 0x26f42c685771432)) (q (w 0x228c0db89cb0012 0x20ac35881b50192 0x1b2c3598a651426 0x13b450e84af089e) (w 0x194c4ba865f051a 0x4c00684c70cb6 0x5c0068655002e 0x194c360885d0026))))))) (q (q (q (q (q (q (w 0x28e4009800d002e 0x4c00680170ca6 0x15a452a86508013 0xe5e009800d002e) (w 0x96435289130012 0x126c1e2445f8d06 0x35c13144ed892a 0x112a131c28d019e)) (q (w 0xed442e84c7074a 0x88419a849f022e 0x244c32d821b189a 0x4c006801704b2) (w 0xf943f243358d06 0x154c2bd84d10c7f 0xc1c3d2852d0fde 0x195a268c6cb0d66))) (q (q (w 0x150c268857b942a 0x86c35882df05ca 0x28741e383b5098e 0x3432f828d09ea) (w 0x15ea268c0170026 0x170c0e985431082 0x4c006801701f6 0x131c36586b30436)) (q (w 0x83c15b457b876a 0x17c42de81bb03a6 0x83e36586b30c0e 0x200c360c49f1795) (w 0x3432d8349030a 0x98a4bac013002e 0xc044e5c83903a6 0x20ac3598229041e)))) (q (q (q (w 0x134406780d70af6 0x217419a828d143a 0x197c00486550cb6 0x964489845f189a) (w 0x5c009800d0d06 0x2a5c4ba8656841f 0x35c2bd84c7041e 0xa3450e84d1019e)) (q (w 0x313432f83350012 0x2174489865b08be 0x5c32a868304b2 0x2f8a107c013001a) (w 0xcd600983c5074a 0x13b419a87f911d5 0x5c17f83070cae 0x1ac219ac013001a))) (q (q (w 0xcd400486b31396 0x313432f820f1006 0x131c489865b08be 0x5c32a825910ba) (w 0x263418013001a 0x2203ec0cf00f9 0x5c32a845f05ce 0x1a0a004c013001a)) (q (w 0xe4c26b420f970a 0x324107425983a6 0x103c2104335884a 0x1c74268c0cf08bf) (w 0x16542438259066a 0x13d423b86cb094e 0x66424e880d0daa 0xcd617f80090d06))))) (q (q (q (q (w 0xcd41e284971739 0xbfc00486830332 0x10341e787e4866b 0x19ec36586b30ab2) (w 0x1ac415182cb045e 0x107410743c5851a 0x291c0c0420f8192 0x13b610d8013013e)) (q (w 0x74c1c987dd056d 0x12b40c785e50b76 0x1acc10784ed0142 0xed417f8199051a) (w 0x13d41e280d7019e 0x1a0c4018335078e 0x4c00b800d0cb6 0x1932050c009066e))) (q (q (w 0x5c34180131666 0x127404f420f801a 0x86c00987d902fa 0x1b540478288813f) (w 0x5641a983570b5e 0x11440a4820f013e 0x85c17f80a10da2 0x196c00481990436)) (q (w 0x344018013002e 0xeba047c4190d06 0x117c084409f89ea 0xbac17186030bb6) (w 0x7440e9847711b6 0x20e40e982630d96 0xa34359808f056a 0x1a0c3228008811f)))) (q (q (q (w 0x196c401808f0ca6 0x1a0c009800d002e 0x51402f809e811f 0x664009838f15a2) (w 0x28600484190d06 0x52420c801315a1 0x284368868308a6 0x28600486830332)) (q (w 0x104c2ca88b315cd 0x24b4463843b0aaa 0xadc11181d1071e 0xcdc36586b3056a) (w 0x23c05080f7051a 0x2042050c4e90012 0x13d435087fb071e 0x4260048221035e))) (q (q (w 0x28408485630da1 0x190c5ff40a1811e 0x28435c808f08ee 0x28435c8b4f0da2) (w 0xfc41d2408f811e 0x197c18e82c68143 0x4c0068017011e 0x23e0048683035e)) (q (w 0x1a942b583970d71 0x23c3528367011e 0x1944277883c811f 0x5c2b186b90ac2) (w 0x23c1c58013001a 0x9ac29787be8213 0x19340d781ad03fa 0x4243a3809f00be)))))) (q (q (q (q (q (w 0xe2c009800d002e 0x16b436a408f811e 0xbfc241852b0b2a 0x11dc28d8b2a813f) (w 0x62c255809f0a96 0x13f419b800910aa 0x4c00b800d0e8e 0x161c4c587e4813f)) (q (w 0x1b2c3598a9108f2 0x9c422e818b0686 0xcdc0048a8304da 0x4dc43c813c8213) (w 0x12ac0848854841f 0xcdc004818b09fa 0x12b423b8b608213 0x3419b80090316))) (q (q (w 0x1b4410bc013002e 0x85c04f41098212 0xe2421d409f8212 0x5c5d2865e8213) (w 0x27c3568013001a 0x86e58f84e6842f 0x5c00685670ca5 0x9da110ca350026)) (q (w 0x1942144c6030c22 0x5c11082c78962 0x9da19ac013001a 0x18441b3c3af0146) (w 0x2dcc3f2860307ce 0x15442a583df0496 0x19c423c84710a36 0x27c36586b30ad6)))) (q (q (q (w 0x4c00680170ca2 0x12ac25383350ca6 0x5c00684fd0442 0x12c45b043358026) (w 0xcd436882210ca2 0x886009800d002e 0x120c04f89a50d59 0x13e42a582210a56)) (q (w 0x2dcc51c43358a36 0x1acc41f84790fca 0x194428d8b650d96 0xe5e009800d002e) (w 0x92c1cb83350da9 0x15442a583df07d6 0x5c32884f90a36 0x159c1108013001a))) (q (q (w 0x3400b82c6866b 0xb1e19a86b90026 0xe5e19a84770d71 0x1b142958a1b09c1) (w 0x148456a8a090b32 0x5c41f85750a46 0x1acc0d78013001a 0x14843c841af8d96)) (q (w 0x6bc32543c586de 0xf1400386cb0d66 0x200c22d41af89fa 0x28b4276c4430896) (w 0x1ef436a83250b5a 0x1ab41f583e5091a 0x196c1108483013e 0xcd435c84fd000e))))) (q (q (q (q (w 0x4c00b800d0e8e 0x16b4516844a89df 0xc9426286831006 0x1b5428c836d026a) (w 0x121c5b289691502 0x12b432d84ef035e 0x5c3a384fd000e 0x1ab40d68013001a)) (q (w 0x8842418217013e 0xe5c16383350d72 0x1d1a04fc2c70ac2 0x3400b8561160e) (w 0xb1c19a86b90026 0x196c24184ec835f 0xcd41d78387035e 0x343a384fd013e))) (q (q (w 0x15841108013002e 0x1ac4338400d858e 0x5e2388a048027 0x27e0db87b30c81) (w 0x1a0c00480e91405 0x4a449941ad835a 0x73c2738660835f 0x2aec15c852b0a5a)) (q (w 0x112c07b81290cbe 0x195a0dbc00d06d6 0x112c241849f0f1a 0x2b8c401800d06d6) (w 0xedc1dd83c10316 0x194a10bc42d001a 0x2b8c110c44f146a 0x112c22484830316)))) (q (q (q (w 0x195c183865f0252 0xedc1dd836b0782 0x112a10bc217001a 0x2b8c40182c7893e) (w 0x163219ac42d0316 0x148c63487e508e6 0xf0419a8216872f 0x341db83bb06d6)) (q (w 0xcd6401844a842f 0xdac239ca070895 0x319425644ed801a 0x85c1a182e70ce2) (w 0x198c2c2865289df 0x21522bdc451089a 0x112c08b866318ca 0x1796006836b093e))) (q (q (w 0x277a321c5210b11 0xcdc24f8c610af6 0x19c427782ff001a 0x4a423944ef8bca) (w 0x15ee10b800d06d6 0x9c459080f708e5 0xd7c3248307068e 0x195c10b800d06d6)) (q (w 0x11ec1e2447389de 0x11cc2bd865e878b 0x120c10b84aa88e7 0x10b41b58334842f) (w 0x11cc5718217066b 0x341e083bb076e 0x8862418220842f 0x1122239c42d1005)))))))) (q (q (q (q (q (q (q (w 0x884239800d06d6 0x341b584730896 0x33406985c28443 0x21fc2468240819b) (w 0x18343088277145e 0x153c2a5822d0c06 0xe9a23dc52d08e7 0x98627284df04c2)) (q (w 0x13b2277c1dd0c99 0xa3415b80f7025e 0x13b44a8867089db 0xeec10b89790192) (w 0x13b600683b70782 0x30c40c28a990035 0xbbc009457b86a6 0x7d4276857b05ba))) (q (q (w 0x25e432f81e903e2 0xbfc1db83c1042e 0x164413082210cc6 0x73c006836b0776) (w 0x784326401389de 0x4a43fb40138026 0x139c1d382ff0c9a 0xeec2c8836b0026)) (q (w 0x192423941e9801a 0x914295821706be 0xc2c00984e7074e 0x98427482210cc6) (w 0x341b583bb0b22 0x276a009c1e90cbe 0x7c632881e989e6 0x19440fac47710d9)))) (q (q (q (w 0x8862b585690ca6 0x112c56a81290cbd 0x2e245008483090e 0x19242ba88f30f92) (w 0x14b4006836b06be 0x198427882210ce2 0x15840f842218026 0xeec1e082210d1a)) (q (w 0x4c330800d076e 0x7c604a880e8027 0x4c3c68483036d 0x6de24f8a728027) (w 0x85c4bc80130cae 0x341db83c10776 0x4c24f86568443 0x8842b3845a85df))) (q (q (w 0x341b582ef0886 0x200c5714473825a 0xf041dd842d08e6 0xdac177844b076e) (w 0x14ac4d24473801a 0x1d1c27b84ed8a96 0x195c177851b0442 0xeec10b89790026)) (q (w 0x194400683b70782 0x12243f2401388e6 0x12ac125847908e2 0x8862a58551095a) (w 0x23cc17581b501fd 0x11ce1928c3085df 0xf0427c85690d7d 0x13be00683b70776))))) (q (q (q (q (w 0x13bc14c895318c5 0xedc1dd801313d6 0x1afa277c00d0782 0x179628d857b8ac2) (w 0x29d4261829d112d 0x13bc33884f906ea 0x4c4f585e50816 0x341e083bb076e)) (q (w 0xf041db83bb0af6 0x1422261cb61001a 0x13be27384df03c2 0x14262388485094d) (w 0xedc1dd801313d6 0x1afa2bdc00d0782 0x194c43585e58ace 0x4c4f584fd000e))) (q (q (w 0x341e083b70776 0x197a322c4c30e8e 0x13bc21d8379135e 0x19842528389166e) (w 0x15c411086070fca 0x15445b9852b0496 0x159c328851b0a96 0x11e42b5867111e6)) (q (w 0xdac1af86490c8a 0x27ac27e80070ca6 0xf041db83bb0026 0x15ec2618747001a) (w 0x163c28d85e486d7 0x1d1c27e80070ca6 0xeec00989eb0986 0x13be00683c1076e)))) (q (q (q (w 0x15444bc826b0549 0x13bc16e858305ce 0x195c27e84ad030a 0x130c3a3836b0aea) (w 0x341e083b70776 0x92c19f8ab689df 0x160c2a58551136e 0x13bc2b586708b07)) (q (w 0x1d1c27e80070ca6 0xeec00989eb0986 0x13be00683c1076e 0x8843f284a51689) (w 0x152c2a881b50496 0x159c3288479097e 0x154c2bd835f0c92 0xdac2c085790aaa))) (q (q (w 0x194c277856b0ce2 0x130c3a384fd000e 0xedc1dd801313d6 0x10e2110c00d0782) (w 0x276409e435f8aaa 0x14cc3e4436b8276 0x16242aa88328783 0xa8406b81ba8987)) (q (w 0x13be16f828f053e 0x15ee03880770cb5 0x25c22c0c0cb0b75 0x179654288af16a6) (w 0x19163538abd170d 0x1d6210fc21f083d 0xfdc055441f8ac6 0x19460d086498166)))))) (q (q (q (q (q (w 0x10ea329c27d101d 0x7bc264465f8912 0x2f6c3d641ef90c2 0x198e0658b1c8cc3) (w 0x2082341c2e71055 0xffc22144d389a6 0x16c448e46ad89be 0x11f4328800e8d67)) (q (w 0x11f400746b988fe 0x8b41a446bf88fe 0x3f409d46cb8466 0x9242a746d180c6) (w 0x1e4652b8b1c8dab 0x299c35d86a701b9 0x175c2fd8b910002 0xc0415b89a10c06))) (q (q (w 0x37608082b5060a 0x5a225ac1910969 0xad216bc16305ae 0x16c41ab46bb97b6) (w 0x8ac11482a68f67 0xfcc1e98976854f 0x15d444243f388ca 0x46c088867088cb)) (q (w 0x1f6602f88688f7b 0x111c093812118c1 0xab626682ac8fef 0x29c20e6c27f0399) (w 0x79448f47f98a56 0xc9443b41e5901e 0x1b5a3fdc7050b5e 0x1fec407886104f2)))) (q (q (q (w 0x1fee38285af0d4a 0x9142c78c690b19 0x1b5a408c2dd101e 0x1584382483d8fbe) (w 0x21a610a8b7e90bb 0x217642e84f90df9 0x146c2808b1f1455 0x1c7c2a548778dfa)) (q (w 0x1c1c37e851b10ee 0x217436b87050ff6 0x25da3fdc7050ac2 0x11dc2c4485d82ae) (w 0x21e61fe886e90ef 0x194e47286530e95 0x1d2e03380630b79 0x1b43388bbb117d))) (q (q (w 0xfcc05380730152 0x2a603c86d6814f 0x110a459c1170895 0x7c40bf48bf889e) (w 0xf4c20248c786a6 0x1fc03a865091cb 0x1b5c1dd86f3050a 0x112c093812110aa)) (q (w 0x1a9420289f9080e 0x23ae1e983f308da 0xadc15a85fb1721 0x23ae47586869227) (w 0x204419288e1126d 0xf8c1fa86f30e0e 0x1014203885511ba 0x1a9437a88eb0df6))))) (q (q (q (q (w 0x1a1c1e983f308da 0x9bc13989429023 0x15442a985770af2 0x5ea137c51b10d6) (w 0x67403f815d1776 0x24442da85a484e7 0x1c1c47082730156 0x15b423686a511ba)) (q (w 0x67405483f707ea 0x20441e98405080e 0x22fc37d40a987e6 0x27e41de84810152) (w 0x20441e983f3080a 0x9ce5a385ac8153 0x23921f9c38b0e39 0x29c0a743bd877a))) (q (q (w 0x64424080eb08a6 0x2a438283d3077a 0x1fec2bf86f2814f 0x29c33543bd8152) (w 0x11b442a8687077a 0x29e05487fb0de6 0x1aa054c52d06a9 0xea41d780230b92)) (q (w 0xef64e08a1e86ab 0x101e24b849d12ed 0x3112240c1210ce1 0x127c38344978906) (w 0x15fe1b788ac893b 0x12342cb83e70751 0xec4021839a8b93 0x64c0d748118752)))) (q (q (q (w 0x22b624684a6835f 0xb2c2c489e50f91 0x23962ba878d1016 0xd72475c07512f5) (w 0xfca48fc6a5101e 0x109426a840f081a 0x2fb423b86c90842 0x67c0a280c90fda)) (q (w 0x73c038803d0e02 0x1fec0f186ff00ae 0x247c13c886080af 0x2f9402d43f38d4a) (w 0x2eec1ee83210132 0x2c352821504f2 0x2bac1a9405b833e 0x16c352880f033e))) (q (q (w 0x7f40e087b480b7 0x15c038805b0696 0x80a02dc6a507e6 0xf720e6c205039a) (w 0x14140e642058fda 0x1c4005856d00b6 0x2d2a005c7fb00ae 0x12c437e405789fe)) (q (w 0x13f44a986fb00ae 0x67c102800b0ff6 0x16e27e87fa8017 0x73623080b91615) (w 0xf437a836b141d 0x314a102c41900d2 0x2ac1eb80850632 0x112a18cc1a10162))))))) (q (q (q (q (q (q (w 0x1bc18c805500a2 0x120c102866b050a 0x2c34386a50956 0x1fec2b6845b00b6) (w 0xc944b7405b8016 0x624335849f024e 0xe1c0544205830a 0x118c36b43198dfe)) (q (w 0x28bc545866b039e 0xc6618c84450906 0x2a7a190c3a10891 0x15c36b434b8316) (w 0x239202bcbed0e66 0xb3c23143dd8316 0x120c37f8a2f0cd6 0x1b5c09384450642))) (q (q (w 0x295c23d42cf80ae 0x1f3437884d716f6 0x15c38086f50e3e 0x1bcc1d086ff070e) (w 0x48c16240578dae 0x1ef403b86d687e7 0x113c203844688c3 0x1122231c46108fe)) (q (w 0x1fb4215836d075a 0x113c20c84fd08c6 0x158c38243ad80be 0x52a1d6c461075a) (w 0x113c1d684190fda 0x3cc5fa43ad822e 0x118e23f840688c3 0x112223dc1270901)))) (q (q (q (w 0xdb41c0847b1446 0x118c20384fd0856 0x110a231c5630e0a 0x118c27e836d1446) (w 0x2392240c5630e0a 0xa4c60d47d58faa 0x2b543e882b50572 0x1f5424687d5090e)) (q (w 0x8cc29281290de2 0x1bf4405883f01ee 0x10ac2b3846d088e 0x118c38086f50902) (w 0xc64183805688c7 0x118c2308321059e 0x1a1c2b1870509fa 0xf7425442cf875a))) (q (q (w 0x1f94174830e8633 0x166c3e482550ee6 0xf7631c86230aea 0x162c0c586cb1649) (w 0x18e423083dd00ae 0x120c2cd831908e2 0x1bd416784470892 0x15d41e384630e02)) (q (w 0x158c38283ad0d0e 0x1bfc190846080af 0x118c2ba80571402 0x15c093846080af) (w 0x11f4235405788c6 0x11141cf82cf92ee 0x118c2308407024e 0x178c0bd405780ae))))) (q (q (q (q (w 0x49c048898503b6 0x5b405541db8326 0x1fc3798163050a 0x112c07b847b150e) (w 0x11840c983ad0d0e 0xea0edc6a503b6 0x11843388319837e 0x4a43fa8985010a)) (q (w 0x227a231c6a5035e 0xfc40ed448188fa 0x25dc04b80ad014e 0x19ac0c9805f0902) (w 0xfc61d6868700d2 0x574338839f03b5 0x17c04b817b02a6 0x19ac03f847b0326))) (q (q (w 0xb3c1d6868700d2 0x21740bd415d87e2 0x76c0938091073e 0x64c0ae842908c2) (w 0x1a1c02f80690cd6 0x4e20aec057075a 0x1a1c27e815d13fe 0x15c2268705075a)) (q (w 0x21e41d2415d8dae 0x252418e87cd03c2 0x1204328897683b7 0x324142819b00fe) (w 0xb3e0ae847b00ea 0xd2c1cfc22b068d 0xd2e0c583071642 0x1b5a1f8c1890f4d)))) (q (q (q (w 0x1bcc1f8866b059e 0x10fc62586f10696 0x1a1c38086f501ee 0x2172167c057075a) (w 0xd2e0c0817d012e 0x5a40b880a7015d 0x244404282f902c2 0x1bcc1a583170f6a)) (q (w 0x10a635281850316 0x109c0428a9d1809 0xc7423181af0de6 0xd2c17f89650de2) (w 0x25c402f86d70d4a 0x4ec03184190dea 0xfc4335842918b2 0x1a1c02b80c9059e))) (q (q (w 0x19ac0c9815d075a 0xb3e1d6868707e2 0x109e0988047075d 0x4bc213836b0761) (w 0x1bd40ae82cf0262 0x13f41d686870832 0x4be02b844d0e0a 0x25433883190449)) (q (w 0x2cc05583d10122 0x64c0b18155106a 0x2d4098c0870d4a 0xb3e16e899482bb) (w 0x21c23f819302d2 0xe8437e831988c2 0x1b5a1b5c12f0ace 0x2ac0bd8155106a)))))) (q (q (q (q (q (w 0xe9402a804f0326 0x15c352843f06d6 0x5ee0978087076a 0x1bf422581270631) (w 0x4be097817b0ace 0x19ac0c4806917a1 0x13f41d68687025e 0x15e02b844d0e0a)) (q (w 0x222a097c091015d 0x5ee13e8911101e 0x5ec0b3817506a5 0x159c37e41758d4a) (w 0xb742ba891504fb 0x11b4379808702ea 0x12ac25381850316 0x120c517866b080e))) (q (q (w 0x15e1d6868700ae 0x19c405580750dad 0x58c4078153012a 0x5ec23086a502d2) (w 0x15c38382050d4a 0x5d61d68687030a 0x21c03f847b0851 0x814230849f02ea)) (q (w 0x15c38383ad0d0e 0xeb434381890cd6 0x192c1f1897682eb 0x1c0437a8c550956) (w 0x5d402b842d0e0e 0x2a8c02d86d68633 0x29aa02dc0570e0e 0x1a412583df07d6)))) (q (q (q (w 0x12ac1d785510a96 0xcdc38086f50a36 0x159c37e817509fa 0xe1c3fd83ad0d0e) (w 0x25c40ae866a86d7 0x31641f8805f0dae 0x1bc436881370276 0x312c34380f70dea)) (q (w 0x16c230836b0896 0x5d41d684190632 0x1c1c23c8471093e 0x127202dc46d00ae) (w 0x2c7c2d2415d80ae 0x2ac218cc51b0b6a 0xc6437e436b824e 0x1c1c02d84fd0ace))) (q (q (w 0x5742b1870500ae 0xc663a5863c82bb 0xd761ae84730b61 0x152a203c43d0b59) (w 0xe9a213c51b09f2 0xf6c1c1426584ca 0x3442c04035806a 0x10a608b87b68707)) (q (w 0x235c06880210fc1 0x244418b8178887b 0x4a422341798326 0x10d42ac8b34862f) (w 0xfe44fb444d8876 0x20c1f043f9909e 0xfcc00940838702 0xf86078803a8027))))) (q (q (q (q (w 0x38e07180f10441 0x1bea230c4fd0dd9 0x118e37c8705000e 0x20a2239c3751075) (w 0x120617385750a8e 0xeee07080ef0775 0x24a224ec2e7112d 0x44c61145478596)) (q (w 0x10e41c3821a8b03 0x179210dc4bf0ab2 0x1e8c15c8c590092 0xada15cc1010f62) (w 0x24e221cc2b51722 0xdcc1d444bf8aa6 0x14e4483860b0b86 0x255c26582b286e7))) (q (q (w 0x123c1b984310526 0x143c3c688af0b26 0x10c6111838f150a 0x2e1c3c1841106e5) (w 0x88c218830b0b2a 0xdce542850f071e 0x10c656c8b09107d 0x164e3c682550f91)) (q (w 0x29822cdc15502fd 0x13ec51b45e58332 0x1ec6250880c8f4f 0x151a356c39d0d59) (w 0x3452045478a1a 0x1f560c989328f9b 0x87a32fc3890cbd 0x6840bd421f86ea)))) (q (q (q (w 0x1fd60658bf082f7 0x317a0b2c19302c9 0x120c19a480d860a 0x20ee4cf8c5a866b) (w 0x98a2a4c54918dd 0x27341ee4263950a 0x160e4c3858287bb 0xc5418d87df1619)) (q (w 0xc5600681e115fe 0x2dac1bd8519155d 0xc6e173836d083a 0x88220ec50d1885) (w 0x1dec2af450d801e 0x8c441547558eaa 0x1632118c2eb0186 0xea3bdc57708ba))) (q (q (w 0xf4416b81690476 0x2c1c391423b87a6 0xb2c15a484f8e42 0xf9416c42cd859a) (w 0x190e1e4864285b3 0xb3411985211335 0x135a42ec58d0b12 0x110a43cc24d04aa)) (q (w 0x45c0a644a38946 0x1f2e26787ca9117 0x84410583011641 0xfe61fc88fc8423) (w 0x17aa139c15704e5 0x65c2c045eb807e 0x1034207871c8b03 0xd9244fc4250842))))))))) (q (q (q (q (q (q (q (q (w 0xdd42128a75079a 0x121453e83b291af 0x239247ec4ab0912 0x164a472c48b08e2) (w 0x2444512491f8916 0xd2c04b847b0b36 0x19ac24f832512ee 0x624053847f08fa)) (q (w 0x1a1c352818502ea 0x12b402b8707075a 0x2c5c2a7405b80b6 0x1443d04175894e) (w 0x6540bf817d11c2 0x122c3838155064a 0x19ac0c484ab0906 0xa1436b40518df6))) (q (q (w 0x1a9441e868700a2 0x11dc0ae86f880a3 0x20f61c483ae8697 0x10aa467c8cf0569) (w 0x11ec22349298702 0x1a1c08b877e9267 0x15b43fd86f30316 0x24cc3bfc34b095a)) (q (w 0x1a1c598866a9267 0x12a40c2818b031a 0x15b43fd86f30882 0x24ce49984830696) (w 0x1dfc499847b0891 0x1fa437c477f8dae 0x1be2499c5630ac2 0x158c499c9331782)))) (q (q (q (w 0x1dfe3bf86fb1273 0x114422989330df5 0x229c379477f8efe 0x15b43fd88889267) (w 0xd2e3bf86870696 0x1a1a3bfc4890955 0xd2c37d47fb90aa 0x150c2d6434b9272)) (q (w 0x20fc2a3858c8a87 0x7941ac45478aea 0xd2c35280510b62 0x2c3c295831d085a) (w 0x6140c4866b0e0e 0x4b447386f31192 0x4a446840518e0e 0x116c24b88a683cb))) (q (q (w 0x288c1a58057025a 0x252437981e50fd2 0x15c37c84fd0252 0x1c1438380510df6) (w 0x14636b81e10696 0x79624589190581 0x16642958b2908c9 0x1be415f847705fe)) (q (w 0x79437d83ad023a 0x78402886870aea 0x1b7a028c7070dae 0x1420f2c4ff0382) (w 0x72a232c1e10f86 0xa0411c807b0062 0x7040f281ff1582 0x2bcc27f805917de))))) (q (q (q (q (w 0x29e4028403183c2 0x1a1c3358bbd0de6 0x119407b807700ea 0x7f413589d480f7) (w 0x119401886fd03c2 0xd2c38286a500a2 0x12c03d89b08383 0x86a025c4650382)) (q (w 0x85a03dc6fb0a36 0x3dc03d83f30256 0x1ec53c86f280f7 0x78402581b1037e) (w 0x119401887330dfa 0xd2c38286a500a2 0xc602886a517de 0x1b5a025c53f04d1))) (q (q (w 0x13c44b640318062 0x1c7c37f834b0e0a 0x120c39540518062 0x1bfc38284f1022a) (w 0x118a03dc34b0062 0x1bfc20c84f11896 0x1ec1a587050062 0x2a417f805080f7)) (q (w 0x1c14278807b070e 0x1461a580310dfe 0x65c2958a770cd5 0x1c1c24f87af11aa) (w 0x1c14278846300a2 0x106401886ff0696 0x1ee0738be680a3 0x1a1c0c5845b0349)))) (q (q (q (w 0x2fb4231812900a2 0xd2c20c87050062 0xb1452e86fc80a3 0x1bec01886ff0ace) (w 0x45402886f9075a 0x57442a41a58d0e 0x69402886f90df6 0xebc3a58b4c80a3)) (q (w 0x70634f885508f2 0x13d42558051071e 0x1bd438081a50316 0xc437f834b0e0a) (w 0x91c12584d680a3 0x3dc0e78ac4834b 0x47459341cb8e0e 0x1440ca86f283cb))) (q (q (w 0x86e4b1854e842f 0x1bcc02d84770df1 0x944367423980a2 0x18ac61486b7120a) (w 0x1c045a683af0bfa 0x2b6400382ab0dea 0xc437f84f50dee 0x1bec255834b0e0a)) (q (w 0x7aa11cc4ad0472 0x24ec225805303b6 0x4a418e8181057e 0x76e22d844680a7) (w 0x144379803100a5 0x119610b8a4703d7 0x12fc43586431855 0x120c24583a90e0e)))))) (q (q (q (q (q (w 0x1bec00386f7094e 0xc7437a870108ca 0x1c1427a80510de6 0x119601886ff0696) (w 0x210c57d81cb0875 0x13d402886f30dee 0xc437f834b0e0a 0x14611c8465094a)) (q (w 0x7ac24f872b0e0d 0x85c02886fb0252 0x1bfc1a5870509ea 0x8e423284a50062) (w 0x2b4053817a8063 0x1702028c6a50156 0xc342a340ad860a 0xc43788477060e))) (q (q (w 0x13fc5ac86a28397 0x1c7c44285351042 0x163441f87d10a56 0x22b436b86f50aea) (w 0x72c01886f10ffe 0x20820e5c0570df2 0x13f438241eb890e 0x11dc0e542178696)) (q (w 0x30a02bc0570df2 0x209c4108ad50772 0x2394185830d07de 0x1bd438084fd0f1a) (w 0xc43788aab0916 0x15c37d834b0e0a 0x72e24484a680af 0x3dc0a2805f1079)))) (q (q (q (w 0x67c27e83890876 0x1c140e584770fda 0x58a11cc4890696 0x1e4043813102a6) (w 0x63462a866b12ee 0x11dc25586f90fda 0x1c1c36b81cb08da 0x12240c883e300ae)) (q (w 0x422098c2390de6 0x122409886870202 0x153a098c0310de2 0x624188820b04ee) (w 0x316427884cf0316 0x180431185c51722 0x181431c83b30c1e 0x9340248411104e))) (q (q (w 0x2b945c3843b086e 0x15c37a8701159a 0x1bc434381010262 0x72e1a587050062) (w 0x9342a58c690abd 0x1a0427884cf099a 0x104c3538931052a 0x316430085eb12e2)) (q (w 0x18e415c813b026e 0x1c0423b8479094a 0x1a1c08081310dea 0xd2c38280310de2) (w 0x10e2105c1cb090a 0x18842c185ff09e2 0x93463483110b1e 0x15e43d48af9056e))))) (q (q (q (q (w 0x62c42e85570aaa 0x15c37a8701095a 0x1bc434381010262 0x12141a587050062) (w 0x19120e5c20b0396 0x26bc2e28413125a 0x8e627d837e8417 0x18e45c788231841)) (q (w 0xeba15cc47108f2 0x82c188c3910bd6 0xd7c48a8c288773 0x11945c086f688cb) (w 0xb7417c82f101ee 0x120c1928b93106e 0xae437984fd0956 0x1b5c01886f10d4a))) (q (q (w 0x1fb423680570e0e 0x181431481cb08ee 0x11c438086f508f2 0xae6098834b0e0a) (w 0x18e430087ab0871 0xae425280310de2 0x4c4380847108f2 0x7741fc44658dea)) (q (w 0x2e4c17c880f05e2 0x1a94379800b064a 0x11dc3f6846d0dae 0x15c38381cb085a) (w 0x1f340438be885e3 0x2dbc0b143f985ae 0x19ac1fc8085130a 0xbc419b818d0b6a)))) (q (q (q (w 0x1c1c36b80f718aa 0x1fb437c846d00ae 0x6140e5834b08ee 0x171400e84650572) (w 0xecc37b8391071e 0x4c437a847108f2 0xc43788b870e02 0xaf2178c2b9094a)) (q (w 0x10ec1d483af0046 0xc437884fd05e2 0x1c1423884790766 0x4c437a87010696) (w 0x208215cc2b9094a 0x16342c4833b16c6 0xd5215ec9bd129a 0xaf408281030866))) (q (q (w 0x129c2568483090a 0xcdc2da84fd1032 0x1c1c01886f10dea 0x4c41a5870500ae) (w 0xaf615c81cb025a 0x17c0a280e11849 0x118c2538433075e 0xd2c382842d09fa)) (q (w 0x2c15c819901ee 0x1b5c0e582bd0de6 0xd562dc867085e3 0x1bd4380826f04f9) (w 0x10b427e84630262 0x9be1a587050572 0x5d452b82490575 0x16342c7855718d2))))))) (q (q (q (q (q (q (w 0x9bc335835d05ba 0x1a9427e82f1064a 0x1c1c01886f10dea 0x4c41a5870500ae) (w 0x1b5c15e86f30572 0x3140a240318396 0x1be2062cbbb0ce2 0x1bec1d68131946a)) (q (w 0x11ec1aa41cb8062 0x1bec02d813084df 0x72c34389330062 0x1bec0ae87fa8263) (w 0x57637c86f30062 0x1bcc0ae88950d0d 0x72e44986f882bb 0xc437d815d00b6))) (q (q (w 0x163c27e858284fb 0x16c37c84770b12 0x1c140ae80310df6 0x1bea15cc27d0696) (w 0x4c4241803104de 0x90c2f1816684df 0x29c0288095101e 0x1d40e388eb00fe)) (q (w 0x146428d86fd04de 0x61410283250572 0x21fc335828504fa 0x15c38386d70d4a) (w 0x16c37c84770d0e 0x1460ae80310df6 0x72a02dc9fd1131 0xc437d8051075a)))) (q (q (q (w 0x19c4073823a82bb 0x29c1fb84b5080a 0x2144c280b30156 0x1e41a585b50f9a) (w 0x1bec08b8883106a 0x4c424180510062 0x19ac02b8707030a 0x1a940ae86f3031a)) (q (w 0x39c06240a78dae 0x120c08b8325028a 0x2c09880310df6 0x1440ae8185014e) (w 0x2e36b80570e0e 0x1dc1d787bd13f9 0x1b5c10b800b00be 0xc437d80510906))) (q (q (w 0x3f45e3400b8262 0x153c11682888063 0xff43e740518a96 0x5840aa893680af) (w 0x3162b4800a814f 0x2882098c6bd101d 0xc2c169415d81f2 0x2e0a0e5c57d0526)) (q (w 0x175c06d88af060a 0x940dd85f50be2 0x85e5fe8106840b 0x9be407817b165d) (w 0x203a13ec0a502f1 0xa260c9815b1486 0x1f9215cc6430fc9 0x1e342cc83eb156a))))) (q (q (q (q (w 0xa0c3da859a8577 0x46c19042839222 0xb4e0868220857b 0x39607980e50441) (w 0x7b2178c0d50f09 0x22dc37041ed84ba 0x209c56a425d8dc6 0x95a190c2310f1a)) (q (w 0xb8c4d1434b92fa 0xadc12682f486ab 0x2eda17ac28d0f5a 0xc562748a3f062a) (w 0x21f21aec5f50981 0x2dcc3f243ad81aa 0xfe62b5800a87ef 0x1e5a1fec0d11219))) (q (q (w 0x32c5a0446385be 0xb9c56144658542 0x125e23b8b6a88f7 0x15ca24cc4991739) (w 0x23bc132843f0b42 0x1aa42708abf07f6 0x9960f085010582 0x1c442b184b10e19)) (q (w 0x171c11044cf8ac2 0x99426744d797ee 0x130e28d84c284cb 0x27e27c80d1013d) (w 0x3142267c9ef0411 0x12c437043d787ae 0x15a625886e48a8f 0x175e2b0858390ae)))) (q (q (q (w 0x12c4349426584ca 0x17fe18e89988bc7 0x1d32300c5650015 0x119c0b04235846a) (w 0x12c42b0876e88cf 0x424385441f883e 0x188e28d809f0213 0x159400588b711ed)) (q (w 0x3c35f89288c8b 0xc1460482b6801f 0x62c0808a8516a6 0x131c06880cb051a) (w 0x404543864504ca 0x2a42322c64504ca 0x1914300466b8602 0x132640784c88c8b))) (q (q (w 0x3432285af1766 0x16bc2644645883e 0x522264cbb3001a 0x30f410242d385a6) (w 0x4141c8843a8ce3 0x1a8e2b1868e8d0f 0x109a352c49f0fed 0x1d3c354ca2b0a56)) (q (w 0x1ade28085630ac2 0x107a1fbc8f307ed 0x1adc13284c9055e 0x1584258875a8993) (w 0x132635b84c90d7f 0xdec0dd85f11785 0xb9c46d80d7150a 0x148c28d852108ee)))))) (q (q (q (q (q (w 0xb9c23b899f0b1e 0x23fa367c6010d6e 0x11dc26486cf0986 0x132635b86bf0d6e) (w 0x1ada367c04504c5 0x1b3c15946d788ee 0x24ba367c28d056a 0x2c36b8b6b0a36)) (q (w 0x2dc414546d78aca 0x2cfc10181bf006e 0xe8c088822100ee 0x2ecc2cf8443088e) (w 0x15cc19b841f1456 0x80e2808b4b08a2 0x151412d84dd10d1 0x96c47484e084b7))) (q (q (w 0x14042b0800b04c2 0x1ab410182650b22 0x14042b286d708a2 0x15842f142038992) (w 0x96c130428b8d6e 0x986258872484b7 0x1adc515825b0b5e 0x80c2b085730aca)) (q (w 0x140414584510d5a 0xc1414342038992 0x2504589428b860e 0x80c2b085688747) (w 0x80e10185630dc2 0x146c44b88a3105d 0x292c4c482d28993 0x268415a4197832e)))) (q (q (q (w 0x254199817e85a7 0x5840428ace89bb 0x221c2c7454589ba 0x6400a850c8ad3) (w 0x66179800a802b 0x1d3a179c5331041 0x1ab412d450d8ac2 0x1ab64ac87ac8ae7)) (q (w 0x158444846b795aa 0x80c06a84770b0a 0x1b7e47b86d78c02 0x13e414bc51b052d) (w 0xbfc183841f13e6 0x2e3410146f184ca 0x158c3a786f10c02 0x1b5e36b86df0ac2))) (q (q (w 0x264451585af0ae5 0x180414c85830a02 0xbfc19681828ae7 0x73c15b883901ee) (w 0xffc201854109ca 0xa64096825b103e 0x80c132800d051a 0x14042b985630c02)) (q (w 0x1b920c1c5011456 0x107c0c186e103ea 0x25ca0c1c1b70ac6 0xcdc0c2813d00d2) (w 0x1b5c2b0818284b7 0x62c1738a9e8307 0x107c0fa884a865b 0xffe0c185610eb6))))) (q (q (q (q (w 0x1802201c30d1569 0x12aa2a0c265118a 0x196412a853b07d6 0x146c04f8a8512b2) (w 0x131c2a088390a96 0x13e41ff85910a36 0x18040c185610eb6 0xa9a29dc2650406)) (q (w 0x2a145b48b1d0196 0x198c35845418da2 0x1b44542854105c6 0x131c29d855114ae) (w 0x146c04f84f90ebe 0x180413285610eb6 0x247204fc1830406 0x1c8c33a853b8b5e))) (q (q (w 0x1af404f818b0312 0x27e1ff81830406 0x4dc03183831225 0x4041468a850276) (w 0x994101809f098e 0x2dd432241838c02 0x27c10182650a02 0x181460343839102)) (q (w 0x1506354838287ff 0x80a2b9c4790c45 0x129a2c1c1830316 0x15ce284848b0ae6) (w 0x19a42b9853b083d 0x1ba42c186db0312 0x40454285410a02 0x60c300800d04ca)))) (q (q (q (w 0x27e1c18203013e 0x60e1758b5d0b15 0x80e2218a6f0945 0x99609081270ca9) (w 0x1daa056c3010159 0x22a41d74383810e 0x128e17b800a883f 0x282456a89670db1)) (q (w 0x1484518848d090e 0x13cc371898d0a46 0x1b9c37486dd15f6 0x26a42a74501813e) (w 0x146c2908c288a77 0x28bc48e86688a83 0x140437785af0d42 0x115c37084530d0a))) (q (q (w 0x140437785af0d42 0x1bbc2d784568ae7 0x102c3c186a10a02 0x115e2b9809f0dce) (w 0xb74192825b06ad 0x159400580d505e2 0x114434285730b5e 0x140437784570dc6)) (q (w 0x14844f78a3084b7 0x15d459d860b10ee 0x1b7412e81b70dde 0x106404f86e70dd2) (w 0x97617882e305d6 0x1b6418e82db126d 0x1a8417882dd04ba 0x9760c486010cd2)))))))) (q (q (q (q (q (q (w 0x27743c184850e39 0x1b64205883d177e 0x306408b81150dc6 0x33c549814f00be) (w 0x1ba416e88db0192 0x11dc12d809f0dce 0x1a142b2800b030a 0xabc45a42db84ba)) (q (w 0x5bc37186d906ae 0xac0b08117022a 0x96c073891b029e 0x324588402b830a) (w 0xb6c0158a330292 0x974342825b030a 0xbc422486e285e3 0x52406f8221009e))) (q (q (w 0xac51987d7030a 0x974342825b05b6 0x2a4a015c8571126 0x25fc3d6425b822e) (w 0x127c09085b884bb 0xbc60ca82db864a 0x1b842b382970dc9 0xb742b4429788ee)) (q (w 0x112623f8bf70ace 0xb7417b87990015 0x6540bd835285ef 0x2cc527864a88af) (w 0x29c064802d1502 0x1b8417b845707a6 0x1a8437486dd0892 0x129c0ca808b085a)))) (q (q (q (w 0x1934192849f052e 0x1bbc27e83c705e2 0x19a2016c02b0dda 0x127c14b802d10fe) (w 0xac37684fd064a 0x154225402d8dde 0x65409380a78302 0x1bbc0168325093e)) (q (w 0x2bc1fa85ac805b 0x19a404b807f0506 0x3dc24d86a107e2 0x1ec409382db0c9a) (w 0xfd63b58325032a 0x157429186610f31 0x38c33d88650016 0x1e8403f81610192))) (q (q (w 0x49c0bf82f70c9a 0x1b8423682db01ee 0x65424c81570b5a 0x12541928c55111e) (w 0xcdc374802d07ea 0x13f410d402d8dde 0x16b42958267101e 0xc9408b81810d42)) (q (w 0xb4342819f093e 0xb601586ed0dde 0x1eb4005856b0dc1 0xadc146885c81c7) (w 0x1624119899d049a 0xcdc37486dd0b1a 0x5864da891682af 0x1a141d780eb11e9))))) (q (q (q (q (w 0x1b8407b81010866 0x86e01586ed000e 0x163c2a889b71339 0x38c0b0815718d2) (w 0x1b7427e80070436 0xac37683370dd2 0x1b8c2428489032a 0x20e2071c4a7005a)) (q (w 0x15c41258b69133a 0xb8c175854b0aa2 0x15ac0058c0f0b0e 0x2e8a0abc337025a) (w 0x10ec3d584390712 0x55c3428101068a 0x1b745c3868709fa 0x1b8c01586ed0dd2))) (q (q (w 0x1b8423c8471005a 0x82a0abc0e308ee 0x40462c813b0bd6 0xee411c83aa8437) (w 0x18ac00085eb0722 0x894412876a8473 0x220c04c809b101e 0x743268a330302)) (q (w 0x3ac25a82390416 0x2d341d9821b0d0a 0x55c2418489094a 0x11dc23c86e118aa) (w 0x654071846d08e2 0x1b7401686e3064a 0xac37686a10dd2 0x13f414b402d8dde)))) (q (q (q (w 0x38e01586ed063e 0x5ea0abc6d90906 0x135c4c0812504fa 0x296c144420b832a) (w 0xd3c04a80af144a 0x8e60ca86a1101e 0x5e405784a10705 0x135c09280910302)) (q (w 0x65418f86a10472 0x74084423998aa 0x3dc08a8a5b0d0a 0x55c59386e90dba) (w 0x42623c84710db2 0x424371849f01c5 0x11240ed40e38db2 0x21fc33480910c9a))) (q (q (w 0x79424c86850ed6 0x4a417881810f62 0xc7c0158195093e 0x1a084c0e30db2) (w 0xac37686e308c2 0x45459341578212 0x2fe20edc6d90d0a 0x7c410542678942)) (q (w 0x5ec0ca8239015e 0x2be23f86a1010e 0x3cc3268a5b12dd 0x2bc1e884590856) (w 0xc7c23f84a70906 0x2be59e81950056 0x296c0f8cc531449 0x128404b82670506)))))) (q (q (q (q (q (w 0x21fc33480af0ed6 0x76c096819518aa 0x38c08481570dc2 0x1a8401686d9063e) (w 0xab459c402d8dde 0x14b447c81f9085e 0x2f4c45240af8202 0x38e06a855b0ab2)) (q (w 0x42629a89ad0a9d 0x12e42b582a30015 0x312c1c383a91852 0x15d423b855f0dc2) (w 0x18ac24184fd095a 0x1b643a580bd017e 0x27c409e806712b2 0x237c09b86dd0dd2))) (q (q (w 0x13c05040678b22 0x15c04288d90156 0x164435086b2809f 0xac0168387083e) (w 0x2f607a800a8143 0xc6205fc8a70db5 0x2d3425540f58d3e 0x3a6074800a82af)) (q (w 0x12a20edc2e711b5 0xbfc550420b88e2 0x9f634f874a8473 0x236404180910c99) (w 0x203c17e8237047e 0x58c0b4815302aa 0x14ea041c0870d42 0x2bf41a3423f8a6a)))) (q (q (q (w 0xe3c27a81f88513 0x20a411480fe83f3 0x3fe17286cb0692 0x15d43a9882707ed) (w 0xfbc3b984111042 0xe8c3a780c50e62 0x1cc42ac84111042 0x1dcc29a83ef0ea6)) (q (w 0xbec005429789fa 0x6f60de800a855b 0x2a0e4c1c90015 0x3c400542db8f16) (w 0x3b6076800a81e3 0x2a0e2c1c50015 0xa6410e40c7818e 0xbee52a800a843b))) (q (q (w 0x2a17ec9030015 0xfb40054319959e 0xaa6154800a868f 0x2a16bc29905ad) (w 0xa6420e41ad835a 0xe261f0800a8707 0x2a11dc2990475 0x65c0054315862a)) (q (w 0x2e2a2800a832f 0x1902041c2990105 0x229214cc37d1002 0x8c01084230aba) (w 0x106c05c8c0a86fb 0x1d5c04f87508773 0xfb649e8c6c87c3 0x196a1fac0e70bb1))))) (q (q (w 0x5220dc125023e 0x90220ec47d08fe 0x25c404441f960a 0x6447d83188847) (w 0x2440a983b6885f 0x99c0c0817d0d1a 0x3419885b304e6 0x2c26e801884e7)) (w 0xede0da89ba8017 0x11263bb886d0ecd 0xd6e566835b0875 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,66527433515093),(4,12886237208),(5,631416521395998292612352188468),(6,163),(7,8043753310768690528389),(8,1035946675980648595),(9,968374536339767428),(10,14631420108),(11,884827),(12,103915527094324),(13,657604719426961424),(21,16711688360),(22,12953387134),(24,30238247649287),(25,990895282853200005),(26,14228693133),(37,77077544251975361669415054),(39,8486398587000874860689),(40,33249371217555478240673808),(41,8486502191234123489440),(43,15436669071),(45,999917324843393109),(48,57179302404103),(51,415986241059200486428303892500),(61,7969714099905612619909),(62,14647097636781151133702),(65,36558090552375784521852069384658493493),(68,6936754982421592703109),(71,10939588632),(78,127007955738767),(79,2040039),(80,896322439993950233),(83,8191322747111268860039),(84,572014334193483838),(86,14352044306644888641580),(87,38387896246749453361799193),(94,14295408692),(95,105564391325721),(96,3763527634444456501268),(97,8523710524),(98,1876020),(99,14429610036),(102,14942245541958624911366),(108,12282282007),(110,17614339965356664462551217365867397145),(113,454917993894682649),(114,14295408774),(116,10268876852),(118,84122639835188),(120,10000310324),(122,2150190460839210879395576554921993),(125,14905446628856040955950),(127,35737685041184),(131,28412966872728175315566596),(132,69825968455727),(140,57180980633648),(151,7674638256168252833927),(152,963876435814367318),(168,38387158331941710465277956),(171,14610298735772322775072),(174,144296838723706290810476723457673614516228),(176,468408999554179094),(178,66498742345049960996716628),(185,67404108418090684514402440),(186,1148522365564190768),(188,7121240438656440869006),(189,8117436684477937098892),(193,67073766473773),(195,35735805788177),(203,972861642084851764),(209,125351507066965),(210,468430990793383983),(211,213861857525859),(212,216060880781411),(213,70126147029229947958919301),(214,10939170840),(215,8191322743263783567505),(219,140204444410049),(220,1315079681447600132),(221,1315106069726666756),(222,95119098552372),(224,2150192940648593552337948635570201),(225,761166618121920597),(226,125905424130100),(228,11610923060),(229,571990141984759834),(230,2150170652589545835751205056823317),(234,32038674285319895036256262),(235,1324114368627269638),(237,50581897388052),(242,1148536115432972441),(243,127006345191559),(244,8523669605),(245,38387416590857394962513966),(246,1035932929870848134),(247,140750441750690),(248,5172564155970846022764206908096645),(250,8523653205),(251,7248248891),(252,4686017986907825692697),(253,454910297111961625),(257,9445881510103007035607),(258,17614299400537457159210365072445734933),(260,14905541226988472541216),(261,6308978720),(262,55531041988661),(263,14647012062339507888148),(264,19949674366113580356673558),(265,1806001728584532012),(267,232759024621528839717696741380),(268,4362584081),(269,8296488484324470090899053527433241),(270,105565801275445),(271,468429892758446116),(272,9798992004),(273,468430991934283783),(274,102266259734690),(280,69822679785517),(282,9187505487084369928276),(284,105007722962976),(285,4239531220613649090733191394795573),(286,67103500285672163697148052),(287,69827176497199),(288,15053034108739421585474),(295,30239925592079),(297,999883789940473998),(300,495453140528062471),(301,972895729965277332),(302,8191327264448214130741),(303,468430989786751023),(304,125357211164736),(305,212951378718396210410770571270),(306,968379483135443008),(307,9408771827179080302737),(311,544751954929962657785800917128),(313,5172628536712087313179506100961400),(318,14647178713120188342281),(321,67102504229050576308150414),(323,311994441502579288907440308268),(324,4685941421314637430816),(325,2251609940124150302693580440264748),(331,4300185309318234260379737071968317),(332,454910295165534213),(338,1148524020469465248),(339,29140346839060),(340,783716505988833332),(342,12684992564),(343,69824827531319),(344,869299194305052825),(348,2474716442137541236529160457142316),(349,2576168109073202752659176873738284),(350,1040450275608043655),(355,140202162569366),(358,33539064520726),(359,12684615781),(360,9445881489758484709529),(361,122105418783585388774916118),(362,57180443181063),(363,66498004403236015847866421),(364,8523472967),(365,103365435498548),(374,32038895677780574549164076),(375,6778429485),(376,140202162528403),(377,38387490440890681653674030),(378,17614360195764928077464281604348329988),(379,869298637636034585),(381,66527232172084),(382,666599272083062836),(388,572024227247915055),(392,57180443566087),(393,38085074311363111413989420),(394,8412584592953073016884),(395,122060287959223),(396,1148513574035144756),(397,70126146529278156947759125),(400,314468809981099630206749433909),(403,105015642783906),(404,1148522920622260386),(405,140200551743650),(406,571992890495377433),(407,12282355862),(410,64985740238497216365363295),(418,56631157776409),(419,869287647687901236),(421,38387453335714109019439118),(424,69825901404247),(426,6174498869),(429,70126220505419381507285014),(430,122105345158762321230069764),(431,67625804152854),(432,15053011587991498956848),(433,69825968529475),(434,32039670540121858879045636),(435,752698978539653615133821075489),(436,8117540287062320873620),(437,122060220784775),(441,38387490418379831751663660),(445,50581561843748),(446,3136185197056112009221),(447,11953940565911115702276),(449,105561304424501),(450,6778527761),(452,7231862344207974834228),(459,2211045115778912278024757247950894),(460,6107603004),(461,12027736550504854511622),(463,292768064733552672),(465,147019596890410258641206522568857751076910),(466,126457663250566),(467,139654017433774),(470,414377898519330841),(473,15053020595190753755202),(475,56631627259949),(476,28110698524368806397255684),(477,7859245309593845407878),(478,3837386691972967055367),(479,14462814842529937571886),(480,8523595855),(481,554003234286264358),(482,696397),(487,468430992672546863),(491,16040730765),(494,314465183056012789434508877878),(495,57181383041069),(496,116556286443604),(500,4685968442364122488902),(502,77378373754333264455401622),(503,8523538511),(504,1677901841),(505,118209782268051),(506,7231862351355404419205),(507,2474721398733844418904440523104302),(508,1744948),(510,2150158270771006118239077379776518),(511,2150183033198864486649485104529412),(512,59380540940373),(513,69827176095791),(515,9408911453614627152062),(516,2474716442137541268054358318596142),(523,14351972260597132320786),(525,963870935705747542),(526,14832804046),(527,18112881613224183712896950776420016174),(529,7637744768020833697925),(531,901221),(532,972895729965277320),(535,631415917375819353564583698484),(536,69825968316486),(540,10847144912743133528070),(542,247727118711201797),(548,1144040764490956892),(550,88859885128365020432351286),(559,50583239294995),(561,382841706414252057),(562,247607957346947703477348016134),(563,66800973872033203567624332),(564,56630687997974),(565,14899970267),(569,486445941139406933),(573,35737685065745),(576,69823350947893),(587,59379332685877),(590,3984965149812410818613),(593,12953559092),(600,827477),(602,122060555886739),(603,4021845122763840700453),(607,77077212210552893074104390),(608,88255422209552704338296836),(609,6778749013),(612,7969952787933996818492),(615,314468810017930061362248458272),(616,50583239565331),(617,2211040169459659257589429575303223),(619,8117526762517664243846),(625,680113367083835445),(630,1148539963723055208),(631,88255274563524378078126124),(644,745559),(645,6979690533),(646,136903425556564),(648,66527634972742),(650,968378385771577497),(651,59380607754257),(660,1153061706366836926),(672,1459226209631764550),(673,9408875427565783204014),(675,14228455525),(676,11953981098307762044977),(695,1116976830362067064),(696,33551491928950896100589612),(701,7895967656007152246870),(703,5704925261),(704,84122572824711),(706,46733606690841),(713,8523595823),(717,999903583431557262),(721,15053020596840490975298),(723,1153061707775983790),(729,1116993323036344440),(731,1751936540138848260),(732,999903581619536019),(733,1769950938648330244),(734,1787965337157812228),(735,1071984270166900942),(736,1751958533056086060),(737,1823994134176776196),(738,1842008532686258180),(739,990909028627644563),(740,572024229865316420),(742,3318025),(743,8194355953691415560143200380420102),(745,3252501),(747,2039976),(750,3252503),(751,57178698678317),(752,32989308690452),(753,125354526810136),(754,972883634666283144),(756,3318049),(759,3219749),(760,3252517),(761,3285285),(763,3350821),(764,3186983),(766,3252519),(767,106115154362503),(768,2039860),(769,1769972931565568044),(770,14352044320389790793794),(771,1783483730447679532),(772,14499618272979467206722),(773,1819512527466643500),(774,1842030525603495980),(779,3350833),(780,14794766178158820032578),(781,3136266277794537988117),(783,968379483134885942),(786,3350847),(787,972894630453649558),(789,3252549),(790,3285317),(791,3318085),(794,3252551),(795,3318087),(796,14942340130748496445506),(797,14647120165776485146642),(798,14610298737421724516418),(799,2150170653798176453410861072367660),(800,454892702778163205),(801,8187912261),(803,8523538517),(804,7637744768020833730696),(805,311992929939422362203222278210),(806,92368775725188),(808,7637821338010592051336),(809,9445602261083559821457),(811,1143994578694602878),(814,414377898989232153),(815,5839118358),(819,1153061704620843033),(821,35738087776288),(824,79327934904357509661670949083496984078199522272149525),(829,5704925204),(832,47833453633555),(833,35737819324452),(835,51682885427207),(838,1117012568181407864),(844,32038895686787773938122796),(849,136899398893592),(850,1148536666665009284),(851,1324114371378864147),(853,495453140528414807),(854,119988322846223092274110468),(855,7305658333200229924999),(856,32989040254996),(858,6980149296),(859,4426870802964821084490361592044819586278957060),(860,547233879785268486219259510917),(861,311992928795593608199726792726),(863,136903559659605),(864,9408875423716418519190),(865,572007736049934361),(867,35738154827801),(868,54432000286740),(869,59927746158624),(870,88255274473445787856699396),(871,25995041347460474903658517),(872,30238717452295),(873,51682885181459),(874,60480119365679),(885,4501505510174121058354),(897,7248289851),(901,2150168177918503742550628370685956),(907,35738154639377),(923,1144039658134380649),(924,15301812291),(925,1026920778719633462),(926,1026937271394050132),(927,106115154411670),(928,8121057328),(929,7382827053),(931,1116972980930379896),(933,1787965337627672585),(938,2474706541639984282934696663859250),(944,59380607868999),(953,69825297096763),(957,6376087612),(959,5839118368),(961,56631157776466),(963,262471398731606831842753298436),(964,1035927977974374454),(966,8523595838),(967,51682885672982),(968,31435834743030412382093316),(969,140200014823577),(970,3959857188),(971,382838957635182617),(972,382838957366747161),(973,3837386676579804168214),(974,30225580658762184805892100),(975,6912925764),(976,131401304367238),(977,391843406298685460),(978,69827176489022),(979,544991085953859592),(982,34088551882774),(984,1148531717184946326),(985,9372062988267664408736),(986,106115691282594),(987,972883632652992648),(988,495453140528439366),(989,936832844864536709),(991,66527836299312),(992,106115690905654),(993,140200014823574),(994,50582702825532),(995,17114259606),(996,8523726942),(997,38387195225429858958237718),(998,9445881505701604622486),(1000,8523726910),(1001,1035923583082487951),(1002,8191178622027722571921),(1004,83022322073625),(1005,25994340200031293565616132),(1006,57179302453255),(1007,869296994543542434),(1008,30240126828564),(1009,1148536666665304214),(1010,262470492037476332793191841836),(1011,118209782292615),(1013,140202162692249),(1014,84122639433780),(1015,69825901346878),(1016,1026904286045216792),(1017,10067542163),(1018,29139474259987),(1019,999917878961782916),(1020,16039870565),(1022,571992890495336480),(1023,8523571262),(1025,84122774044758),(1026,10939973686),(1027,6778748988),(1029,8523579452),(1030,292764215503224854),(1031,106115557081250),(1032,12027745566500739203140),(1033,1319004),(1034,9482747966750613733440),(1035,972865490711019653),(1036,6174547985),(1037,414377898989232148),(1038,846764701211852893),(1040,4021795574920528740398),(1043,770125),(1044,67077457584181),(1045,32989040255012),(1046,11990861078954968186946),(1048,69824827506758),(1049,55531511914578),(1052,34088551882790),(1053,1783476034336047136),(1055,8523710556),(1056,571992890495377446),(1057,468430992404308006),(1058,118761685459092),(1059,140754603065559),(1060,1026926273861558336),(1062,7969754636150751002757),(1063,963886881375723584),(1064,1026920776303419446),(1065,125356540272694),(1066,6174547993),(1068,35737685065760),(1069,572004986129932313),(1071,12752183459),(1072,140750441808034),(1073,495453140528291910),(1074,59379802611732),(1075,55531511914516),(1078,8523653212),(1079,999905232900243598),(1080,382841706145816601),(1081,69824693149749),(1082,105007723020320),(1084,468430990793498671),(1085,7248453652),(1087,6174220305),(1093,972895727750684808),(1094,382836208453320729),(1096,8412580039323250327572),(1097,696352),(1098,5704785945),(1100,6778691654),(1101,1182079702824601934320332160512943456423944196),(1102,6174695484),(1103,3911124121526621863942),(1104,3837386685925652889616),(1109,69825297104947),(1110,8523579471),(1112,57179168219141),(1113,122060220711065),(1115,47834460495897),(1116,69824827531334),(1117,6308929568),(1118,6778675277),(1119,999917329072046233),(1120,869299194305052817),(1121,1040437078246555702),(1122,30240126844950),(1123,549703715124060718528118079633),(1125,77380660763244850986803225),(1126,1148531716178313370),(1127,391851654649405462),(1129,990898033511268492),(1131,269902968825057839341090422788),(1132,7674638263316085088398),(1133,50581561843732),(1134,8523579479),(1135,139652339400799),(1136,140203706269883),(1137,7600851279873414643848),(1139,69824827367449),(1142,1153027619761291424),(1144,8187977788),(1145,8187715629),(1148,69827176489054),(1150,1837526927922446368),(1152,9445881505701738938530),(1155,314470321470415540720478142508),(1156,770139),(1157,824228558918180951),(1159,1148518521837469846),(1162,8188108860),(1165,972865490711134341),(1166,140750441693329),(1167,8523538479),(1168,3837386685926659637270),(1169,56631157776406),(1170,55314850221941643988271239),(1171,140200686051494),(1173,1035944471051493460),(1174,56630687973398),(1175,136899399024664),(1178,70126220505415531538866201),(1181,999899734335553686),(1183,1153061707239137442),(1186,1148540514217672758),(1187,8523143429417253658646),(1189,140754602934335),(1191,17114259609),(1194,382843355748802580),(1196,14647012062339038109700),(1197,1010192321428087880139038900290),(1198,5903647236803349250118),(1199,7181500464),(1200,25994340335139282386731012),(1202,34088551653395),(1203,14429986999),(1204,6107603012),(1205,140754602877118),(1208,25389877416323669033009156),(1209,10805051408),(1214,69822679752751),(1217,6494033124651959435400),(1219,876648),(1222,69826236973159),(1223,57181383442500),(1225,876604),(1226,8523653180),(1227,1026937271796531260),(1230,38085074315869460290191404),(1231,876636),(1232,14905446628856175190060),(1235,1117010915222388856),(1236,69827176046639),(1237,9445881505701805949078),(1239,14647106643980540108804),(1241,11252991316006586122306),(1242,30239858483222),(1243,6174416941),(1244,140203236507823),(1246,6174548027),(1247,1004420927289540672),(1248,468430992672219143),(1249,468430992873758767),(1250,468430992672809039),(1251,140754602877111),(1252,54429986775062),(1254,8523702366),(1255,69825297129531),(1256,1148544913472209071),(1257,8523472928),(1259,69823350923296),(1263,1148554259321061566),(1264,118210252169382),(1265,972895727079120967),(1267,69826370846779),(1268,423386197419933721),(1270,999917878961684551),(1271,14942434715137905098818),(1272,14610393321811133169730),(1273,1004420928631717972),(1274,17114521783),(1275,1148539964663324862),(1277,5704884256),(1280,69827176489039),(1284,8523669566),(1285,8117490733720645304465),(1286,6493974569610130817159),(1288,57179906801696),(1289,57181383442509),(1291,468430992874135631),(1292,57181517504580),(1294,463906499438460975),(1296,144296838723706290810476723457673614475268),(1299,5192928275054083547768540738609174),(1300,980480550009685442547434135576),(1303,6308438033),(1304,8523669598),(1305,92369245626500),(1306,770133),(1309,55531511750709),(1314,7969961814377993674887),(1316,745555),(1318,6913015887),(1320,972895727750684820),(1321,69825901322327),(1323,6979706919),(1324,720660063086321797),(1327,2400521),(1329,391858251249393671),(1331,391843405828792327),(1332,10810269458237556883522),(1334,468429893161099300),(1338,55531042127892),(1339,60480119382033),(1341,6107619360),(1342,630816),(1343,50581897322528),(1344,52232909922324),(1345,35738289045529),(1346,67),(1347,35735805804564),(1348,65894058047291064350457910),(1350,991299),(1351,1153061705292939424),(1354,977398225181523992),(1357,292763115857379348),(1360,35738289086496),(1362,127008492937351),(1363,25994340362177373765050388),(1364,468430992874070095),(1365,69824827367479),(1366,81917643235378),(1369,140750441693233),(1370,69827176153135),(1372,571992890495352854),(1379,69825766891573),(1380,97311141642300),(1381,972861642218995745),(1384,84122639843412),(1385,968361891083747464),(1386,2576128490155799620174094440783916),(1387,60479918055441),(1389,67077189247046),(1390,468426042990862359),(1391,15089819494550180372486),(1392,5704810556),(1396,104465886920857),(1398,67076383744045),(1399,69823398966405338145874054),(1400,74961296977421648721526932),(1402,50581092057133),(1403,16040902799),(1405,8523669591),(1407,127006345191593),(1408,837764099563708551),(1409,136354743648361),(1411,8120885333),(1415,8523726935),(1416,5839167508),(1418,549493036716564530),(1420,1121515609998917656),(1421,1116976830227726456),(1422,30830043577577798159613956),(1425,1747451633954234372),(1427,140200686051478),(1430,792726454156722215),(1431,6494042131851214160008),(1437,572013781216305199),(1438,14295687315),(1441,69826236973135),(1444,454899300049502253),(1446,14610298740171107565634),(1448,6308765713),(1449,391847256133115929),(1450,140203706269759),(1451,57179772289032),(1453,8523538494),(1455,69826370871355),(1458,7248535643),(1460,32040297616812779986280454),(1461,59379802447925),(1462,118209782268057),(1465,7248240693),(1467,382835107062530056),(1469,69826370822199),(1470,262471399174571908733356851244),(1475,51682885427219),(1477,959354691829022856),(1478,35738289086489),(1479,35737819275296),(1480,1324114369768120326),(1482,35738289143853),(1483,4362584109),(1484,57180980633668),(1485,51678724415509),(1487,67102135280663800927486102),(1488,88255274563518880117104644),(1491,1116971880478351369),(1492,1116976830361927800),(1494,1148554259388268664),(1495,1116971880478416921),(1498,5571412163400812912710),(1500,9482747976646218530880),(1503,50583374045252),(1506,57179302469649),(1508,9408915964910768808070),(1509,9408875427564709216406),(1510,1116977928732704888),(1511,35737819324436),(1512,8191322699823677906952),(1514,1035933475532513344),(1515,2150098845719558045365482201071620),(1516,38085074315869460290175015),(1518,171519926963825246001728762837231802195990),(1519,140202699489448),(1520,14905446628856108064800),(1521,1148538315932745878),(1525,1842030526073356337),(1531,8117526762517664243845),(1533,1076430136238858262),(1534,423386197420032007),(1536,12953510054),(1537,8121073772),(1538,35738289143833),(1542,3099161102320341663748),(1543,25389656068923175989297158),(1545,7674566190327542120583),(1546,56631157776435),(1547,15089733919008555704326),(1550,15053020596840021196866),(1551,106115154362521),(1552,14905446628855973863456),(1555,2150187977402165231818591191613446),(1556,11953958589106255134790),(1557,2150192939741899187634674007064642),(1558,2150192939741899214657921575600194),(1559,1144040757646008425),(1561,6493974574008512905351),(1562,3099161103420054618116),(1563,21103644591356310488466182758950354988),(1564,972861642219094161),(1565,69825297080375),(1567,991339),(1568,107),(1571,14429962423),(1572,954842291477094409),(1573,122060220711095),(1575,8523472958),(1578,17114554581),(1579,32945663824961492727513094),(1580,17593863946245),(1582,57179168251909),(1587,7896071221203576725568),(1588,554002682785316910),(1589,267426484357386764673255686188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a057c4f1015d 0xd6e08089350b2a 0x123c2ca89c90745 0xa5c21b43a3859a) (w 0x1d3c4cb851b0746 0x14d4299835b09fe 0x1b8408087310ea6 0x15d40578751161e)) (q (w 0x4ea057c74d09fa 0xd342d642979892 0x21244c7434d8b4a 0x27bc255435b8e4a) (w 0x10de4e987e48747 0x22b4253823f03d5 0x13f440582e3107e 0x2b459141eb8aea))) (q (q (w 0x35c367882b08af 0x125c23ec52308c3 0x12c43a6448f83b6 0x125e56a8a08892b) (w 0x125224cc5610ec5 0x1d8c24c875b0ac6 0xb9c18d8ae0892b 0x60218dc47703b6)) (q (w 0x45415f893b0fa6 0x94412a88388933 0x31a452486ea84a3 0x14841f38639050e) (w 0x5d224dc5230c16 0x18bc24d854108ee 0x31414682510c16 0x146c291875b0a9e)))) (q (q (q (w 0x1d9439a875f0e82 0xd4c13587df0592 0x1d9435e83250262 0x21344014131892a) (w 0x12542b6845515e2 0x15e428d80048937 0x12a62c68af50b1e 0x2dc2bd8b2d1189)) (q (w 0x24540dd44dd816a 0x30a2280c5c10af2 0x18b41c68501036a 0x17442ea86050be6) (w 0x11e426e8c0f01b6 0x126c20c84a908e2 0xa7c55681b1004a 0x1cd43af828d0d62))) (q (q (w 0xd4c25182dd025a 0xc94098824504f2 0x1b8c24a84fd0eca 0x7ee1b281fa8263) (w 0x27c4252843d0d6d 0x5421b2ca85091a 0x4044f4885b0f96 0x126e06881518916)) (q (w 0x10d226ec82707b9 0x1224297839510c6 0x14062b386e4886b 0xa4187879507f1) (w 0x18745c883b113d2 0x182438585fd0e96 0x13f446e84710c7a 0x1b4c48f86dd0dd2))))) (q (q (q (q (w 0xcdc24588270f1a 0x14ee16c838f0722 0x1b0c4e784710811 0x1ba416c853b0db6) (w 0x122c413891f0dba 0x2e6c15044098aea 0x13a42df43dd87ba 0xf8c5008add0dce)) (q (w 0x157420883f907ba 0x102442d88310876 0x15d4245852b104e 0xf7621686dd161e) (w 0xb436d818b0efd 0x1f1c36c440987ba 0x171221dc0f70202 0xb405f453b8086))) (q (q (w 0x9040fb40bf87ba 0x16f42e283131076 0x3fc42c80cb0492 0x1ba41fc8b8d05ce) (w 0x4dc05f84090dba 0x62c09d806318b2 0x15161ee802d0db6 0x3fc0658a2116d1)) (q (w 0x2034108828d118a 0x3761c780dc8423 0x11e45a6821b0765 0xa5434080dd14fe) (w 0x18c2a2821112e2 0x1ba409b8c590276 0x1b6c0c584190dba 0x121420483dd005a)))) (q (q (q (w 0xf74377843b017e 0xbfc56488d8817f 0x1eec51982670f9a 0x164401686db0322) (w 0x19c434140dd812e 0x1b6445086b104da 0xcc427e8b970682 0x2f7c06e852905fe)) (q (w 0x1a1436e86e9002a 0x164401686db05ce 0x1cc11d40dd8cd2 0x30cc3264211810e) (w 0x8dc0a980830422 0x5a40b182d7043a 0x19a406e847f010e 0x64407583f90832))) (q (q (w 0x16d462a80bf0d0a 0x20e2b68591005a 0x1b6c041827508f5 0x20e1fc8591005a) (w 0xc8436c811507d9 0x1a8437483ef0b62 0x1a140c8856d0dba 0x10b446f878d05fe)) (q (w 0x237423886db0dde 0x2fe37783f9017e 0x273c414847105e5 0x247c05f82e71016) (w 0x1bbc46f8b0f0aea 0xfe421686dd0106 0x20c3f586e28107 0x12ac24189de817f)))))) (q (q (q (q (q (w 0x2e3417f86ef0ada 0x1a1401686db0316 0x10da05fc6ef017e 0x11e4238822d13ae) (w 0x20a40c583090692 0x3762ba82e71016 0x15402b808515dd 0x2e7c064818102d2)) (q (w 0x120c03381950896 0x95436c87c90252 0x1b7437482ff15aa 0x203c238847908da) (w 0xaec02ac6a1048a 0x274c23c83b30c1a 0x1ba423886dd0aea 0x86c29385008437))) (q (q (w 0x20c37180c30b1a 0x1ba436e80dd0db6 0x28210dc0bf0aea 0xa6c625875509f6) (w 0x19c0e685390db2 0x1e342cc848306ca 0x1b8c36e86e900aa 0x12b4175857513a6)) (q (w 0x106436e86e90fca 0x15617589d30106 0x152033c4870415 0x1b6c10d806714fa) (w 0x1ba436e80bf01ba 0x2fc23c81ea80ab 0x9442cc40678dba 0x161c5a187e48143)))) (q (q (q (w 0x1ba40f5823f08e2 0x13f417585750dba 0xbca033c0bf00ce 0x12943e4878d04aa) (w 0x19c061858d08e2 0x1b7405f857500aa 0x19e4ca850080ab 0x15602a80bf05c6)) (q (w 0xda2033c067017d 0xb7417386db033e 0x1b8c227846d00ce 0x15434280eb0106) (w 0xfe405f86dd03d6 0x1542b186ec80ab 0x19e2eb86ec80ab 0x20e02a8a350dc1))) (q (q (w 0x31205fc3970185 0x1b6c02a86e10636 0x1b740f580c481bb 0x27c376802d08ee) (w 0x37606e80550dc2 0x1ac44ef82ff0d9d 0x1b6406282e70f32 0x1b8421680830906)) (q (w 0x1b6c377809f00aa 0x253c34241cd805a 0x1b6c02a86e1112a 0x7360e6802d0dde) (w 0x15437088730db5 0x112a10dc0c5039a 0x120c18e82bf09b6 0x374041821b0252))))) (q (q (q (q (w 0x148c23b883e81bb 0x2ad419b86e905da 0xa4c02a86e10aea 0x1b6414980bf0436) (w 0x20c3e883eb01ba 0x7341e28575156a 0x1ba436e80550dc2 0x6a458a8608817f)) (q (w 0xad402281d70bf6 0xa3405f41a98566 0x1f4455a83eb0352 0x1b7437483c50aea) (w 0x1b8426380830966 0x37436c81cd00aa 0x6a606a86ce817f 0x12340ebc8211805))) (q (q (w 0x1654186830b090e 0x73406e86d9017e 0x20c36e809f0dda 0x1b740eb86ec817f) (w 0x12342eb86e70a5a 0x37605f8083090e 0xc5c22d819100a5 0x2d7c5bd86db0db2)) (q (w 0x2d7c36d405380aa 0x14b424180530056 0x295c1e1402b8dce 0x14b42798053847e) (w 0x14b402941cd8dce 0xac0e680dc80a7 0xd0a015c083017e 0x91c1e14083873e)))) (q (q (q (w 0x11d432540dd9352 0x1584283831a839b 0x1b6c02a86e1018a 0xae01580bf005a) (w 0x1b840158b070dc5 0x227a015c06700aa 0x48c225402d807a 0x10341b78a6880cf)) (q (w 0x108421280290376 0x1eb205fc0d5075a 0x123a091c839008a 0x9b408c41d785ce) (w 0x17b42e08605094e 0xdec2bf84e90376 0x15542bb85790636 0x35c17384b311e2))) (q (q (w 0x155c57a421b83b6 0x86e17388f10436 0x87601a83d908cd 0x1aa116c5c90c79) (w 0x172c5cc823b96a2 0x33c03e85bb0c7a 0x284419f854e848b 0xea446b895507ce)) (q (w 0x354122424789f2 0x147427c8969048e 0x91627c83a90086 0x151a123c0d70531) (w 0xae01586e500aa 0x4010839b0f4d 0x18242fb86330982 0x1564536840d0766))))))) (q (q (q (q (q (q (w 0x15613c802a8003 0x2da212ac9230ec5 0x2dc61342678246 0x24b213cc28d0006) (w 0x12d43a342938826 0x28618680a08533 0x1a3a14dc0c50fe1 0xa6e14d800707f2)) (q (w 0xfa2159caff0055 0x1e9215dc5370922 0x1a3a176c52d0786 0x10c44f74317946a) (w 0x1c0c5b28b7c8683 0x2e5c349851b10da 0xfac29a8481018a 0x1a5c542878d0fa2))) (q (q (w 0xd9618e868b05fe 0xd961b283310d39 0x14ea0f0c1e10055 0xda61d883a9003e) (w 0x16da1bdc3070901 0x10e21cbc0f901fa 0xe5c4628b770082 0x1065d085ed0bf2)) (q (w 0x182a1cbc4770e19 0x2f24272439b96e6 0x14ac2a7439f89c2 0x87610e81688787) (w 0xf663868b070e1d 0xaa1eec28d0081 0x81c015407980f2 0x6f60de802a840f)))) (q (q (q (w 0x5341f4c0710055 0x140c01544098236 0x10260cc84088827 0xaa0f1c1e30055) (w 0x23c36241c5838a 0x10de0cc8ad2811f 0x22743b788330eb1 0x3a41a344399016)) (q (w 0x6b6015812d035a 0xd1e3ac892b0a9d 0x1c648d80710441 0x10ee088811b0e8d) (w 0xaa0fec1fd0055 0xabc38841dd83ba 0x24ac58744678ede 0x1e04617800688f7))) (q (q (w 0x23c168802a891f 0x124604f85af025a 0x27c04781ef0055 0x1f0424c41ef825a) (w 0x1e0c27984830386 0x191c5dc877d0e36 0x7bc0cf840b066e 0xaa0f7c09f0922)) (q (w 0x2bec3be84f30386 0xabc3bb41c38922 0x7bc248809f0386 0x10a400880708387) (w 0x114404f8199022e 0x27c088801080e3 0x1c4015401188a2 0x70e2b681c3092a))))) (q (q (q (q (w 0x23c57d82d10eb1 0xf84015812d013e 0x1252047c1c30ada 0xac047807180e2) (w 0x11ec038408f8ada 0x20542b6802b013e 0x1c619b81c3011e 0x44c110884d0055)) (q (w 0x189c075808f821a 0x1c60cc807108a6 0x2f320e1c2cb13cd 0x14844c641ef8122) (w 0xb460128c348597 0x114e3d684298246 0x11ee27984fd0ee9 0x217c16081d90031))) (q (q (w 0x6416d82208033 0x49408f802b0662 0xcc415940198f8e 0x13602682c4823f) (w 0x514017832f0551 0x4b4004818501da 0xaa017c115066e 0xcd43c640ed8fce)) (q (w 0xb0c17f87f30cae 0x4b4004806d15e2 0x6a004c601028a 0xfe4004804d0fe6) (w 0x6140c680e9028a 0xbc08a83370032 0x6614d86908013 0xd9200dc18b0cc9)))) (q (q (q (w 0x2409482c30316 0xbc0c58018805f 0x180434d40198012 0x2600480190316) (w 0x16b200cc1df0055 0x1f04262844309b2 0x7ac1b684830e36 0x14640d88425094e)) (q (w 0x31406a8865075a 0x1c3c54284b10e22 0x1c2438684fd000e 0x2fa017c39710aa) (w 0x219c364822f149a 0x2a1406a83ad1036 0x1d2c4e08138809b 0x103c1b7863d113e))) (q (q (w 0x10842128a81149a 0xec2036c4fd0d92 0x1b409a80c510a2 0x2a1425684a7009a) (w 0x1c4a0efc4fd0e2a 0xe5c38681df005e 0xbe38c812d08b6 0x17dc56f85cf09dd)) (q (w 0x1d842d186390fca 0x11d41d883a90086 0x9c42a5824b08de 0x67452c41df8aa2) (w 0x1b3c091889e83d7 0x806100802a8537 0xb1a105c77b0415 0x4a420d42b3822e)))))) (q (q (q (q (q (w 0x6e0c6801a85b7 0xe0a197c4eb1551 0x67403d43358a26 0x3e079800e80f7) (w 0x194a039c07307e9 0x143c14343838342 0xfd604f89de850f 0x135a20dc4fb08e5)) (q (w 0x1fc35c44218326 0xa0e0ca82828887 0x372145c50f0515 0x14d417940dd8496) (w 0xc262ba830885e7 0x2a137c19b04dd 0x64c217400b8326 0x11ce27d83b0885f))) (q (q (w 0x152215dc3950575 0x66c46343958a42 0xdce27a83728923 0x1f6a069c0d306f9) (w 0x354131437d950a 0x9fe13f802a84c7 0xaa140c2810055 0xa1401541bf837e)) (q (w 0x126627f802a850b 0xaa13dc27b0055 0x1dc01541f383e6 0x1d603a802a80ef) (w 0xaa037c06f0055 0x71c01541d983b2 0xae0ff802a838f 0x219a0ffc0b91819)))) (q (q (q (w 0x11dc10f8ae1053a 0x76440744c186ea 0xc7440282bf06a6 0x4a0ecc2ab0252) (w 0xa140ec401380ee 0x16ec14886cc898b 0x1d405944d78bde 0x22226dc0810502)) (q (w 0x5ac195816f055a 0x12342d1408981e2 0x1f92078c4ad0956 0x15d423c848d047e) (w 0x64408b86c082d7 0xab60f0892682df 0x152a277cba7075d 0x3644a344f98a5e))) (q (q (w 0x11c419040d983c2 0x140601281ba89ff 0xb8c14787950542 0x882281c5ef0c06) (w 0x4ac15f450781be 0xb945ca412b8032 0x5245228506857f 0x141e48d811d029a)) (q (w 0x10e02180470271 0x802287c1e116d9 0x324264420184d6 0x278c05445138d62) (w 0x78400940a98fde 0x55458082208027 0x14660be818102a6 0x307a294c4f90c79))))) (q (q (q (q (w 0x9c3f0453983c2 0x180c1df40278052 0x146c1778b730053 0x14ee17185e0877f) (w 0x1392087c10f164d 0x1bc50645458932 0x152614080850a8f 0x1ee43e483cf0c7d)) (q (w 0x15d425789070b32 0x156618f812a879f 0xaa2aec3770f39 0xf5c05545658362) (w 0x2bdc3df826b0162 0x1dc11045698a56 0xbc344407787d2 0x170c5f0402f8ada))) (q (q (w 0x15ce2b685b48ad7 0x86433680790ad1 0x25ac423819105fe 0x15e62b987090e26) (w 0x243c10a83310b4d 0x15cc0068579023a 0x83410d875a842b 0x1c8210dc00708ee)) (q (w 0x1c387457998ce 0x8544a7857b8e1a 0x15cc4e3421589fa 0x160e10a802f0aff) (w 0x162639a821b0e99 0x1d441c781c10689 0x162400387310d1e 0x70627e8579130e)))) (q (q (q (w 0xeca2c4c2150b06 0x73c490458b97d6 0x1d3416080f7071e 0x224c19887c70ea2) (w 0x160c2bc800909fa 0x13f410a802f0b12 0x8ae11585de842b 0x75e106847703ad)) (q (w 0x13f44c3842d025a 0x162617f816e8b07 0x160c3418bcf08a6 0x1b245264583825a) (w 0x5bc17f81a90536 0x160c390872708ee 0x85427e812d130e 0x841d84583885a))) (q (q (w 0x15e4542821a8b1f 0xd2210dc4fd130e 0x2d4428b8819083e 0x2874450818d04ea) (w 0x86c3a8874d086a 0xa340968a85130e 0x8542c184fd0af2 0x107e0de82a88437)) (q (w 0x45c2c1c7cd1356 0x28d42568483030a 0xaa22ccc477001a 0x16d42cc42a99356) (w 0x841ae45998ada 0x29344b483b10c72 0x10041ba8a6d0a3a 0x1d74062875b095e)))))))) (q (q (q (q (q (q (q (w 0x1c4c38a850b32 0xf944ae435d89fa 0x117432587ed0322 0x147625584ad14fa) (w 0x16d428e81850b05 0x15b421689f3022e 0x261c542800d0b22 0x147610d835d09fa)) (q (w 0x121411983010ae1 0x29dc10c83cb0692 0x63413a8b510a2e 0x14743a688a10f3e) (w 0x2a1427e835d0ea2 0x8ce10d812d042a 0xaa21aec0c50e49 0x12b43928185038a))) (q (q (w 0x45c2da847705f6 0x8cc3908579137e 0x13f400685910ada 0xf0c2d641c58436) (w 0x261c43881d68437 0x1c5a119c42d09fa 0xa5c33980f917ae 0x1f642b440f9950a)) (q (w 0x15aa14bc5ad1796 0xa5a154ca8512ca 0x3e40c982a905fe 0x1b4421e8a1d13e6) (w 0x8cc34787510316 0x13f44c3828d0b22 0x1a2c23b804c81f3 0x261c07c87210e4e)))) (q (q (q (w 0x85427e81c50382 0x2f2c027832a809b 0x3e624f800d088a 0x225425880c50d25) (w 0x3082026c1c5009a 0x13e41ca85870c5e 0x232c325811907ca 0x12ac22e84790b6a)) (q (w 0x1a3c3a888550316 0x13f42c88987009a 0x15b40e28215150a 0x70603a8264809b) (w 0x15e44df85b50405 0x116c27e8591009a 0x572026c56d038a 0x32410e415d9536))) (q (q (w 0xd4570842505ba 0x1f920e2c47706da 0xc0422b84ab142e 0x2a8407f8a7d0416) (w 0x941468a1d05ce 0x80e27a8bcf0d06 0x120c07b89ed075d 0x82e51783f100d2)) (q (w 0x1b2210ac5530779 0x8ce52684f90b0e 0x2c404380930029 0x3341074093825e) (w 0x1b444af89a10c0e 0x2a14182833b0672 0x33620f83188163 0x14a2097c1d30f35))))) (q (q (q (q (w 0x1ac4067807d18ae 0x23c203ec28d0732 0x1f6146807d042a 0x83e1a9826b02e9) (w 0x13410ac32502dd 0x1344b3802e852f 0x15418c42a9852e 0xc940ca835304fe)) (q (w 0x1b451a43058946 0x2a0411984d280db 0x11dc542887b0d92 0x267412882588467) (w 0x35c0d482f506fa 0x1f41718233019e 0x261c5428317078a 0x1f6146847715ea))) (q (q (w 0x2fc36489c5094d 0x130457a807d01aa 0xa34542898708ee 0x33e006830480fb) (w 0x10b419b859100fa 0xa1417b82a480fb 0x21fc2568679030a 0xaa403e869508ee)) (q (w 0x1f602684fd052e 0x86e1a9826b0435 0xec4010801f0fc1 0x1dc0fe401f804e) (w 0x303446280b5039e 0x20ac35881b105a2 0x2d609682dd069e 0x9bc119c0750441)))) (q (q (q (w 0x12440af815b0a8e 0x56e0d0828506a6 0x11c423c858718d5 0x1d42b485ac82bf) (w 0xbc407c81270442 0xa140d089f3064a 0x116c347820b0ce6 0x1342c8856d052e)) (q (w 0x1f603e875109ea 0x179207cc19f102d 0x1b2087c10f00ee 0x1b606a875f08ee) (w 0x13408782598d22 0x13f4003875d150a 0x67c098410f80fa 0x43c2bd8259052f))) (q (q (w 0x164427e80070eba 0x2a142b68455009a 0x44c568410f80fa 0x17c0cc87b7029e) (w 0x96627a838f075e 0x12b413b8135054d 0x2d341b083c9034a 0x18c24285c50c26)) (q (w 0xd14340806904fa 0xebc01182590d1e 0x1d4c19b84350f3e 0x1d3427a838f0e62) (w 0x15b422a810f0ea2 0x134067807d009a 0xebc32180f4809b 0x1f61c784350f3e)))))) (q (q (q (q (q (w 0x3d6106831b0e21 0x20e414081cf03f9 0x43e00682ff0656 0x1ac418082711135) (w 0x2e3c1468c050d8e 0x2bd20d2c18b087a 0x2daa0fec0ff094a 0x7f410b420d8a4a)) (q (w 0x1a0c012828d040a 0x227433d41fd979e 0xa14460420588ee 0x15c412f854c84b3) (w 0x34417585871442 0x1f843fa8795053e 0x12152c4f1051a 0x1ac43f0853b05d6))) (q (q (w 0x2dcc4b28a20854f 0xaa6146851b077e 0xec412281df0835 0x1c44428824703bf) (w 0x91654287150e12 0x192412183d50809 0xa2a121c0850166 0x1c92123c1190602)) (q (w 0x1364159405b80b6 0x77a159c573108e 0x1a4c0efc01f06ea 0xacc17ac1a30d16) (w 0x126412284e90932 0x1c22122ca8509d2 0x295c15340f581ea 0x16a417f81a91072)))) (q (q (q (w 0x12cc2b6801f0b6a 0x3d4216849f130e 0xace27e804d048a 0x10b427e81a303ad) (w 0x127c17a811700b6 0x3d454282b309fa 0x1a9202dc04d048a 0x127c12e40f5803a)) (q (w 0x1e6411784630162 0x116c27e80d50fc2 0x13f41ad856d025a 0x3d41ee84b301c6) (w 0x16c096845b005e 0x134263800d0ada 0x126418d405b950a 0x1d6a071c04d0163))) (q (q (w 0x13f40d1800703be 0x16c1ec8a8501c6 0x1f0a02dc05b109e 0x4a43f140e3823a) (w 0x116c3498899070e 0x7842b680b101c6 0x2db434540b1809a 0x13402d81e10162)) (q (w 0x153c0d882008163 0xfc02f810b0fea 0x2a1406984d70bb6 0xaac09e8137007e) (w 0x14ac25980d5085a 0x1340f0849909c2 0x90a071c4fd0316 0x19dc3ea81930502))))) (q (q (q (q (w 0x12ac0c38a750906 0x3dc09e805f001a 0xa8416e818b026e 0x1fd420781b101aa) (w 0xaac21689610522 0x4dc01f80d3150a 0x38c06a818b027a 0x26fc30f8446807f)) (q (w 0x2c4096845b007e 0x16c15585910ada 0xe7c02c82c4807f 0x2c60f0849909ca) (w 0x13f400387930d21 0xfc427858503c2 0x53201fc04d00b6 0x7844f0405b80ee))) (q (q (w 0x1c4207ac31f01c7 0x61e23b88530836 0x2a3c2cf85a10435 0x134006853f101e) (w 0x11040a641d7833e 0xd4c0f985ad080e 0x138426f81dd101e 0x126419281d7033e)) (q (w 0x3427e802f030e 0x13407a803f009a 0x7c3c840f5807e 0x9240ba4187950a) (w 0x81441581a90952 0xa34216821b05ba 0x28d4241801f133e 0x11dc27e84ad030a)))) (q (q (q (w 0x98c22f81868353 0x75e27e88390246 0x131c0eb82ff0351 0x11dc216803f009a) (w 0x9c02040f581ea 0x35443d84250a36 0xf62020c28d08ee 0x3d401f804d055a)) (q (w 0x23e04781488353 0xa5c58881990192 0x1a420ebc56d08aa 0x2c1c020ca850082) (w 0x164407a81a903ae 0xfe01f804d098e 0xb0411081c90651 0x3d60f083f301da))) (q (q (w 0x2b5c0dc8a5f00d5 0x1d841c683e70a3e 0xdd423980211132 0x20cc10f88bd0002) (w 0x2ca000c37510aa 0x860c980850502 0x19dc03c819d15a5 0x11dc40c80e905fa)) (q (w 0x1ac42a85e280d7 0x1ae01f80c508ee 0xfc03584b106b9 0x68c000875a80d7) (w 0x2a1406284fd000e 0x13423b84c7109e 0xfc067806b007e 0x1bc09386ae8003))))))) (q (q (q (q (q (q (w 0x13201fc3a103c6 0x91c53b406b823e 0x47e13a821916a2 0x36c22980ad0ba1) (w 0x170c61040ad804a 0x9e4056818b0da2 0x27cc4dc8901044e 0x134263800d0b22)) (q (w 0x2f3c01287310ea6 0x16d44e3870d0d06 0x439082e70ada 0x1340f087928347) (w 0xc04365828a8353 0x145c53b84ab0232 0x6e60c682750432 0x14020ebc54715a1))) (q (q (w 0x1c0c3ca853b0a36 0x3fc13685f70c1a 0xb9c0c586c711fa 0x7ce13c80ac83bf) (w 0x1ac4100c1fd036a 0x1a3c0d4870d0d06 0x68c3a682e703be 0x1d4c02684c70e42)) (q (w 0x5120d1c0010e62 0x86c0be807702b2 0x27cc192811705e2 0x9da0d4c19f0b22) (w 0x1ad4177854b0496 0x1854408837f0a36 0x18f431c862b0c6a 0x68c27e81a8840b)))) (q (q (q (w 0xe4403041a98002 0x17f435385bc80c3 0x55e53e8156843f 0x8bc0dd8a290d69) (w 0x1f84358853b0bea 0x41e5c381070b86 0x129449f80b5041d 0x87c0ab81070906)) (q (w 0x7c0cf812d066e 0x13f4188832509fa 0x1c343988753098e 0x4006804d055a) (w 0x5841df82a6816b 0x26bc35387ad01b6 0x1d32107c5d30bfa 0x68c00081a9016a))) (q (q (w 0x6a6156804c816b 0xdc0aa82430449 0xf4c407816502ce 0x2cc0558405012a) (w 0x1a9403f80750ca2 0x19cc14281a1007e 0x342b6845b0416 0x2d434781a3009a)) (q (w 0x2f6201bc4fd0002 0x1554252858d15da 0x299c5318bfd0276 0x32c462824d163a) (w 0x3040808b5301a2 0x1c3414680370e9a 0x164405a868f0352 0x1cc43a9804d098e))))) (q (q (q (q (w 0xde0d183370002 0x2d63418201179d 0xdc026800d01e9 0x27cc4dc80cc81eb) (w 0xdc026800d0b22 0xe421740cd8002 0x19cc03a807f0712 0x215408f87f708da)) (q (w 0x131c2b6845b09fa 0x89c000868f009a 0xdc0068319037a 0x1c3406689f31372) (w 0x4026859101ea 0xe418287208073 0xe60008037001a 0x55a066c7ed032d))) (q (q (w 0x62c62c86d1043e 0x19cc066868f0202 0x15b422a84fd0372 0x3363a687310ea6) (w 0xccc04a827b04d1 0x33207ac53f03ba 0xe401b804d098e 0x336000806b0e1a)) (q (w 0x184430182cd03ed 0x1ad44da83df04ee 0x13f41f8874f0a36 0x6b43478753018a) (w 0x6b434781010e42 0x1ac38680cd0e42 0xdc00080390e9a 0xde0ce8a0a8003)))) (q (q (q (w 0x16d201cc22b1339 0xada035c9c703ca 0x1a4a05bc295016e 0x1a0a066c725035a) (w 0x1fac000411f88a6 0x28740ae8a8682cb 0xfe20aec18b051a 0x16aa0b3c0010406)) (q (w 0x65e17f833d0786 0x8ca08fc11f179d 0xa044c1419d80de 0x15a42d5832b02e2) (w 0x2f4063800b033a 0x61400d8197023e 0x1a54344849f02ce 0x2a1400680010832))) (q (q (w 0x13f40b289870ae6 0x64c2b485aa8017 0xfe43898b8d05fe 0x1a402f85730cda) (w 0x4255848317a2 0x2f600584fd0316 0x1d2c13682e10c0d 0x25946028a830106)) (q (w 0x2f4405e894b0316 0x15cc54284ab0906 0x2c0c584fd130e 0x6c408785aa8017) (w 0x29f44b982a50ad2 0x1c9c3948573150a 0x17c256845d0e12 0x120c5e880690cde)))))) (q (q (q (q (q (w 0x59434584fd0956 0x20e00083f90016 0x2bdc2b481c10301 0x22205ec7270b56) (w 0x112c07b82650f5a 0xbfc1958281009e 0x6244df866f017a 0x1c243458083030a)) (q (w 0x342c885730016 0x151a005c57f02ca 0xb7c0ae4083810e 0x2260c5843d0d62) (w 0x113c45f84090749 0x1ac429d815e817b 0x157c2578692821f 0x23cc08783b90ace))) (q (q (w 0x420c842d097e 0x57600f828d150a 0x1640ae88130301 0x1a541c38057074a) (w 0x59e2b3869282bf 0x23143d681d1077e 0x57c0cbc2c701ee 0x1a2434a8697064a)) (q (w 0xcdc0008591017a 0x53a05ec4fd0016 0xeec0888077069a 0x22fc204844707f6) (w 0x57e0068689089e 0x3e603b80f90441 0x113c20484470222 0xb7410d41a38002)))) (q (q (q (w 0x574256858d030a 0x65c1928387097e 0x57c0d186950d2e 0xcdc0008591017a) (w 0x312a05ec4fd0016 0x2f40058559074a 0x5744fb8c4a82bb 0x2f605e800b063e)) (q (w 0x57602a83250a85 0x2f600580bd019d 0x21ba067c19b11c5 0xe9402c8057064a) (w 0x674544826e80b3 0x4840938c550842 0x107407b83f10cda 0x20aa0afc00d0002))) (q (q (w 0x5a428282dd0aca 0x54079808b0ace 0x49c0ca8c550442 0x57c46281cf0242) (w 0x112c07b856d083a 0x2f4005815d00b2 0x67421140598002 0x3dc1f8866d050a)) (q (w 0x65417887b10442 0x3ce2c887c106d6 0xecc10281d30b89 0x32c254847908e2) (w 0xefc01c82a71056 0xfc43d688c502c2 0xa3400084190b22 0x6543d84121803e))))) (q (q (q (q (w 0x10b44c3812101ee 0x2a1427e80bd066e 0x3cc005832507c6 0x1660058059017a) (w 0x164005831f188d 0x2e006800b060a 0x26e4480822703e5 0x1a2c34182e70d62)) (q (w 0x420c86970d12 0x342b685b5098e 0x2f617f83f480b3 0x2c02c8709171a) (w 0x48c0c3412182ca 0x2f4093c9651072 0x48400580bd898e 0x13f40b2800b00b2))) (q (q (w 0x1082090c1a300b3 0x1a433680f5101e 0x112c1c383a1075e 0x1a24079815f083a) (w 0x484000800b00b2 0x146c0b34069801a 0x12aa079c00109da 0xfac3b0861106ce)) (q (w 0x152c12882870c06 0x57628d86b516e6 0x112c07b8b550f59 0x520afc53d073a) (w 0x107462a88d3011a 0xb24064822505f2 0x92401c80290d62 0x26e429587430a9e)))) (q (q (q (w 0xc9419b85910b5a 0x261c093800d0002 0x2e00584c702be 0x184407e83f104ed) (w 0x92401c850308ca 0x148c28d852b0a9e 0xcdc2c884ed0b5a 0x23609382ff051a)) (q (w 0x164034800b01e5 0x1c42005c4fd0242 0x1663848853093a 0x41fc89f50015) (w 0x1a0c0f98bce8017 0x3ce4ac88c480d3 0x6bc0c9804f1895 0x4860b08028809f))) (q (q (w 0x88201bc0eb006d 0x127c00540ef81de 0x120c236846a8017 0xd1a0afc4ab095a) (w 0x16c425684771566 0x14520b0c00d0ada 0x195a0b2c1e1063a 0x19a0cbc0df01ce)) (q (w 0x17c03b83af070e 0x10b40e6875880bf 0x19e005845d07c6 0xf3426781610e41) (w 0x19c449892b1806 0x2c25584ad130e 0x120c4594067950a 0x19e033839d0956))))))))) (q (q (q (q (q (q (q (q (w 0x5403388930d1d 0x224c3ac406782be 0x6ec3fa419b8016 0x18c115874b03f6) (w 0x2a9c4f885f701a6 0x3544fd80f1027a 0x34e255848d151a 0x185c267820b04ed)) (q (w 0x300c3a18241079a 0xd1c3a8892b01ba 0x12342568a8d0016 0x37621680d30956) (w 0x32c03181871189 0x4a409b813b005e 0x131c1ce844501ee 0x120c0af801501ba))) (q (q (w 0x15b4096845b0956 0xbe033819b130e 0x1c32033c31d0255 0x5140b280c90d62) (w 0x5ac03b82e302c2 0x45c25a857511e6 0x224c34787210322 0x121c2368987099e)) (q (w 0x66c25584ad0906 0x2a1401783c70016 0x82c00e820481e3 0x123426784c70fee) (w 0x11740cd80dd01a6 0x2a3425584ad0906 0x116c01783c7085a 0x3c44c3856d025a)))) (q (q (q (w 0x4740a2401d801a 0xcec23e8550805f 0xbc38d829b067a 0x103454088330192) (w 0x12943be8185085a 0x1a740c6867f00f2 0xda421240d38016 0x192c249836f0c9e)) (q (w 0x1df4542842d01a6 0x34e25284d10016 0x1184064802f0e35 0xcfc13888991036) (w 0x1e4069811907ca 0x614216818d0cfe 0x1294005869d0efa 0xbc033819681a7))) (q (q (w 0xb40cb406780be 0x54c03b84370192 0x1c6c14d82ff02fa 0x1df4216811700ce) (w 0xb6005869d0906 0x46413585b110c1 0x15b4069872f005a 0x34252800b030a)) (q (w 0xf4110402d946a 0x32406f80e7113e 0x74439802c80cf 0xc34128859c81a7) (w 0x17e02f802e81bb 0x45c078c7f300ed 0x120c02f8709086e 0x310403384a7030a))))) (q (q (q (q (w 0xec202fc02d115a 0x14456a80a306de 0xc2c18687430a9e 0x19e243829b0b2a) (w 0x129c4568a85085a 0x51202fc02d00be 0x261c02f411980ee 0x17e069801d08ee)) (q (w 0xd4c13f81290e7d 0x1a2c0c28689063a 0x4de16e880a8257 0x22b45428067094d) (w 0x1a5c23b81370256 0x10b401680d300be 0x131438d402d803a 0x1e5a02fc72f0cfe))) (q (q (w 0x22ac15040678ee6 0x18943f2830f0456 0x11bc54280d50b46 0x14cc084806708ea) (w 0x1294033810900a2 0x2c0c2805f1882 0x2fa033c18b0312 0xeb440d8867045e)) (q (w 0x2a1406a8067115a 0x62c0c4805f1882 0xb400e800b030a 0x1094433855c80bf) (w 0x8bc23b8a8509a2 0x17c3cc888d0062 0x1c82016c02d01aa 0x75c017405f863a)))) (q (q (q (w 0xc9c03c80850502 0x340c2818d0ce6 0xbe08e82c300be 0xc8202fc2bf16d1) (w 0x1d4c25284710782 0x19e00587590e62 0x72c3d280bb030d 0x114183857d05be)) (q (w 0x2ee1468ab91082 0x20fc1aa80a11041 0x22b439884870aea 0xbc3868067094e) (w 0xb43ac801d0d1e 0x14cc27f402f8016 0x30ec398875300a2 0x1294005875901ba))) (q (q (w 0x19cc14281d90e1a 0x6140c587210312 0x2fe296812680cf 0x2fa069cb7b0616) (w 0x25f402840bf8b2a 0x1d4c06980bf0a9e 0x19cc14281d90e1a 0x6140c587210312)) (q (w 0x19c253800b0eb2 0x13f400e802d005e 0x1144008805a803b 0x1462016c191022e) (w 0x3403f80850656 0x1460c8888a805f 0x13c33e405b80f2 0x153c53b848304d6)))))) (q (q (q (q (q (w 0x343ba852d0b3a 0x1a3c58c805a809f 0x10b40c6818b0ce6 0x19e2c5834880b7) (w 0x159c3b68b030991 0x10b434d8a9501d6 0x109c3b640bf85ce 0x8e42d5852b0ace)) (q (w 0x37624f80bf0316 0x162a071c87501c5 0x1b1c47c8303091a 0x38c3ba847b009e) (w 0x1e042ba832d0e32 0x1de405f818b01ba 0x16d43ab82e70e8a 0xcdc23b847908e2))) (q (q (w 0x9c4012889a809f 0x28744158bcf0602 0xa341738b8d0692 0xd0c2c4868e817f) (w 0x1d644fa8397017e 0x1d4c1f082e7013e 0x158c23b805b0e62 0x7a4286405b809e)) (q (w 0x158c23b83e100b6 0x127c4dc404f809e 0x16040f5822080b7 0xc1c27180a8817f) (w 0x47428340a98e32 0x38e23b872081bb 0x38a084c27b165d 0x4ae02780e38ac6)))) (q (q (q (w 0xfb209bc1e90d25 0x3418e8129032a 0x4f623b87508277 0x4f20afc4770d1d) (w 0x2e7a0b0c09f1462 0x6540ec893b04fe 0x340b084830252 0x81c03781ec82cb)) (q (w 0xb740d882590056 0xae1428799111a 0x1ac429d82eb0fc9 0x2cec25286d1182e) (w 0x123424384790766 0xe5c0b084770ea6 0x4f40af8165150a 0x1be0958563013e))) (q (q (w 0xff2095c4770eb1 0x24fa0b0c38b0726 0x11dc095800d13e6 0x38c2b1812b0b5e) (w 0xfda037c06f009e 0x159c3b6851b0806 0x11e4246857508e2 0x11dc3ab87790e8a)) (q (w 0x38c09d871881c7 0x1d5a071c04f0e5a 0x108209dc4770ace 0x1dd20b2c03f059e) (w 0x4ec3b6816503d2 0x1d5c2368a2f0cfa 0x1a6c2d880e308ee 0x9ba071c59100de))))) (q (q (q (q (w 0x6545fb807f00ea 0x2c0c2774075801a 0x10b403a864b07ca 0x4ee2b387450ef2) (w 0x4ec0b2ca2f0cf9 0x1a6c027872d00ea 0x1d5c071847108f2 0x4ee236806f08ee)) (q (w 0x6544d380a70441 0x4ec24f832505e2 0x13c39680e30f02 0xddc62e406f80de) (w 0x2641d384e6814f 0x78c1d0805d0136 0x2c6a02ecb1b0286 0x146028825b07d2))) (q (q (w 0x3ac0cf8a5100dd 0x10b423b8757152a 0x13c396806f025a 0xd2a016c06f005a) (w 0x13e186824f14ae 0x19f2037c02d0959 0x16c42568189123a 0x3434d802d0b22)) (q (w 0xc94178815a8133 0x1bc0c4867d093e 0x3434d80990f02 0xb8c175860680df) (w 0x1cb401688548133 0x5ea037c06f0d36 0x5e40528097083a 0x1241d7409b801a)))) (q (q (q (w 0x29600682248093 0x2182071c00d0f69 0x34407413b801a 0x56e00689008287) (w 0xc9a0bcc00d0479 0x345cf417b801a 0x65e00681ae830f 0xcaa0cdc00d0705)) (q (w 0x3435241a3801a 0x6be00682828353 0x1a32006c00d0a31 0x2cc02b83d317c6) (w 0x15c12940b38156 0x15e08b81530896 0x50c071c0e306ad 0x16c409d805504fe))) (q (q (w 0x6c6396806f033e 0x113c3ab88730f01 0x37405441b980de 0x13cc03781910372) (w 0x2a60d887750f02 0x5340a480df00ed 0x1bc10a872c81bf 0x5c40bc41498152)) (q (w 0x151c05980ab1636 0x19f401782810c92 0x68c02b80770432 0x5bc08b849f05fe) (w 0x524054806f0322 0x146028806e80af 0x1cb2054c0eb1089 0x9fc158405180a2))))))) (q (q (q (q (q (q (w 0x10dc0738159001a 0xc94178817d00ee 0x36037819f093e 0x78c25885450ed9) (w 0x3439640b38742 0x50c10e400d8362 0x137c0d5853f006a 0x1db201ac499038e)) (q (w 0x10ec21f80350986 0x6c4006813f0282 0x1440cf844f0eae 0x15c037802d0e5a) (w 0x1c641838218801b 0xfa403c80130cfa 0x51201ac05700de 0x1bc0c8805700ba))) (q (q (w 0x1460068781006a 0xc1c10c803f0cf9 0x3740a387191636 0x1e040288191006a) (w 0xd6006805700de 0xa6201fc19100dd 0x1924202821107a6 0x2c6c140802f0042)) (q (w 0x201c22b829e8043 0xbe14682e70432 0xbc33e80790041 0x1c6411381db01ae) (w 0x16c24f806b02b6 0xfc01a8779005a 0x2cc00683370b6a 0x15c037844f0eae)))) (q (q (q (w 0x64448d81a8801b 0x45c0378035001a 0xb8c410400d80de 0x65413f80e2805f) (w 0x215434740358276 0x259c24b870c807f 0x28c45008523090e 0x13cc2ba82cb131a)) (q (w 0x1d4439087310ea6 0x259c015871280a3 0x104c44981890cf2 0x27c39381f50ece) (w 0x15e0f4892e8057 0x2e8459d85f10131 0x158c028875880b7 0x1dda028c09f066e))) (q (q (w 0x14419b809f0056 0x16c358402b801a 0x1dbc3b489670e22 0x13cc06a80a70962) (w 0x342b080510056 0x1a5409b869c8057 0x3404f85610056 0x27c42a87268057)) (q (w 0x16e2b0800c80a3 0x17606a88551121 0xfa035c1e90e49 0x1cba01fc06b0ac6) (w 0xfa035c76f1476 0x1442b0806b00ba 0xae015800d005a 0xac34a80570d39))))) (q (q (q (q (w 0x32015c00d013e 0x1c82015c02b036e 0xac2b1885504c2 0xae006802d00b6) (w 0xac02d85e30d45 0x45c565402b801a 0x4403b8451095a 0x36006802b005a)) (q (w 0x9a2008c2cb13dd 0x50c0ee809517f6 0x65433e828506b2 0x4043c682ff145e) (w 0x1d8c57d87750916 0x36438c402b801a 0x122c3ba85b10056 0x343b1878115f6))) (q (q (w 0xca015c72d0d36 0x61c05285b302aa 0xc740a1835304fe 0xfe1e68828805b) (w 0x14631c818b0411 0x14201fc575007d 0x1de43a2803f08e2 0xfbc3c0802b0d36)) (q (w 0xfe00687630f02 0x344358853b061d 0x18842c9878d0e16 0xfc2c640518c32) (w 0x1a643d2403f8aea 0xb9c01f40578aea 0xb52015c02b0f02 0xecc0658c170e96)))) (q (q (q (w 0x129432f8b4d0f46 0xf41cf403f8202 0x1e8c1d984e9182e 0x1d14252865f007e) (w 0x343b181010ef2 0xa343ba82b7039e 0x343b187190202 0x197c1d9403d88f2)) (q (w 0x4043588687182e 0x1c643bc874500b7 0x11e400687630d36 0xf634d802b007a) (w 0xbac080828d17b9 0x16443b1877900bb 0x3438c869b0056 0xb201ec03d00d7))) (q (q (w 0xb60ca831f13a2 0xf439682ad0055 0x1a3201ec4710eea 0x50c29e816907b6) (w 0xc9421589b90b5a 0x16b2037c19518aa 0x1bc04ac41d0a7a 0x236c19284830192)) (q (w 0xac22c84a70e5a 0x1be006803d0eea 0xf4037865d0ead 0xb2035c06b0d36) (w 0x120c015831f012a 0x1db2016c4a70eea 0xb43ab84c30162 0x34396802b00d6)))))) (q (q (q (q (q (w 0xfa016c03d0eea 0xeba01ec48508f2 0xe3c25686b1026a 0x174279800d0ec6) (w 0x1d8c3bc8745007a 0xb438c84f3001a 0x95434d802b0b22 0x1c6400687630202)) (q (w 0x9ca01ec02d0d36 0xebc0ca8ba700ea 0x13cc1c784c708da 0x6bc0f8406b8906) (w 0x9cc00783b5012e 0x1be62a8195063e 0x19f40c4806b0959 0x1d8c24184c700de))) (q (q (w 0x2494110406b801a 0x2eb404d800f010e 0x95403780f70942 0x131c0158b3d18aa) (w 0x340b281a108b2 0x3422c806b0d36 0x1cb4016802b0d36 0x22dc3ab402d807a)) (q (w 0x1a6c0068763005a 0x29f432f8066805b 0x19ac53d81010316 0x62c3bc874505ce) (w 0x1d8c34d8719005a 0x199c015403d801a 0xb419b85b5007a 0x50c1a9402b8d36)))) (q (q (q (w 0x1540a1402d832a 0x16c401ac13b006a 0x1db2033c591007b 0x11ec2b385ad0ff2) (w 0x774025406b8906 0x9fc052404b80aa 0x5b40aa804b005a 0x2384052404b864a)) (q (w 0xb412c827f0f42 0x12c0bf89b90286 0x120c07581450226 0x1cb4192802b0332) (w 0x4342dc402d8f02 0xb4037c02b00ee 0xc940cc848300d6 0x1cb401580670f02))) (q (q (w 0x5342b7814e805b 0x664241845500de 0xb400683250056 0xb639680670f02) (w 0x153c2a0852f1059 0x248c3ba406b8aa2 0x1a32037c00d0ec6 0x58c0a1808b119a)) (q (w 0x6640258ba90066 0x12e07881448067 0x3ac0cc8c550066 0x1bc253846d0056) (w 0x1d5a019c0670f02 0xb4019806f946a 0x1dc5c5402d8e5a 0x5f406f815308aa))))) (q (q (q (q (w 0xc9401581990906 0x12a019c00d007a 0x66423b875701d6 0xcc253404b8056) (w 0xb439680f70096 0xce06c8774805b 0x6040be807b03dd 0xde20e80368097)) (q (w 0x1d8c3c08aab0059 0x3840774077801a 0x64459e811880f7 0x1d5c045c0eb022a) (w 0x1d8c3c0838f1172 0xac03b8719001a 0x1c643c0848b0066 0xce006876300ee))) (q (q (w 0x192401d83810809 0xa0426d8081037e 0xe3c5da81808077 0x6443ba847b15ee) (w 0x343b184830056 0xcc2d583f50a56 0xb419b85b50906 0x29203bc02d0472)) (q (w 0x2ea401d807f0212 0x1e40c8859b0302 0xfd457b407f81d6 0x1fe2da85ab00fe) (w 0x2ea40e381c500e5 0x1154258804b0eda 0x64419b807f0eae 0xb4006802b0066)))) (q (q (q (w 0x2ac0bb80208097 0x68c04282810a8e 0x19f403c80218096 0xcdc2418077031a) (w 0xac01681910066 0x82039c4ab0097 0x19f403c8191066e 0xb40198073031a)) (q (w 0x8dc0b940218056 0x11fc01b816305ae 0xde043819101d6 0x845d684a100de) (w 0x1cc0c6867d00f2 0xcc19b802b0096 0x26bc3034021805a 0x1a4c03887248057))) (q (q (w 0x1a3c0388720805b 0x12e2b180208067 0x42404983d704d1 0x68c2cd80a504f6) (w 0x64c2a480910326 0x1c60c8808e80df 0x1ac2039c5610469 0x121c24683f7005e)) (q (w 0x15d459d84f30596 0x18ac2a0402f9462 0x121c4f88161131a 0xbc51884f30596) (w 0x88400c85fe805f 0x6742214019967a 0x6203bc28500ea 0x1dc00c407580ea)))))))) (q (q (q (q (q (q (w 0xe3c6154019967a 0x1fe2908b6a80ef 0x30aa03bca7d00ed 0xe3c03b84a500fe) (w 0x10d43024077950a 0x1d3203fcc290c52 0x12c00680210d7e 0x21645b87588103)) (q (w 0x842b088b70e9d 0x1122047c0810096 0x12cc2c88351027a 0x25e25887508127) (w 0x11a439088150069 0x1cc38640358202 0x146c00680350802 0x20404780970126))) (q (q (w 0xd6010809f0096 0xcc25885610059 0xb60258021006a 0x25c3b384130635) (w 0x12c010809f0ea2 0x13cc03b4033805a 0x242423c807e806b 0x13cc5428035094e)) (q (w 0x1f744964035871e 0x12241d98b1115be 0x2efc3c1836f090a 0xcd401a840b08ee) (w 0x2a1419b84f3071e 0xcc0068495005a 0x26bc1db82d2806b 0x1c3431e8639051a)))) (q (q (q (w 0x142411a837906e2 0x34258832f097a 0x146c259804b0042 0xcdc2758335095e) (w 0x2a140168033006a 0x1c2006c00d092a 0x289c46740218192 0x161868004805b)) (q (w 0x13f406981270462 0x264c0b385670ede 0xa3441582a1004a 0x12415b4033801a) (w 0x181c4ac874b0b7a 0xa340698127061a 0x18ec1164035950a 0x11e423884b70976))) (q (q (w 0xa3440580c30aea 0x6d40ae882b150a 0x32c20c89871056 0x3427e828d0542) (w 0x1240a8815c8093 0xa341508025130e 0x20ac01981b509fa 0x26540194049801a)) (q (w 0x12019c0490d3a 0x16093801f01a6 0x32c068822b0069 0x8ac00282a2806b) (w 0x126c0604005806a 0x1dbc3b480048093 0x34146856709fa 0x12e5b480f2800b))))) (q (q (q (q (w 0x15d417180a10132 0xc41518641045e 0x261c01a8a85051a 0xc6006800509f6) (w 0x49c01c82510da9 0x1427d89870062 0x12c3034005801a 0x9440274031950a)) (q (w 0x2d0c31c4035851a 0x146c305847908e2 0x59c01a82e310da 0x13f434b869d0456) (w 0x345428033000a 0x124020874c800b 0x1d92019c00d003a 0x3400e8033010a))) (q (q (w 0x743484033800a 0xcc27e868f000e 0xc2002c00d000a 0xc1c180877d0da2) (w 0x20ac1a182290492 0x99a019c43d0692 0x210462087fd12fa 0xc201cc18b060e)) (q (w 0xe43be86d1171e 0x10f401982e505be 0x48c02f40318316 0xc1c05d8841006a) (w 0xc427e86970d3a 0xba002c00d000a 0x13d44c38419150a 0x1b43a6402f801a)))) (q (q (q (w 0x2a140fc802f003a 0x3f4097402f801a 0x148462b847102c2 0x2a145108b7306aa) (w 0xa8406584f5003e 0x153a018c00d051a 0x3427a825104be 0x20ac28580308067)) (q (w 0xc6019800d09ea 0x8ac35d89590131 0xbc00f80330062 0x13d44c38a85051a) (w 0x3ec0d2402f801a 0x34406586d10b86 0xbc0448a1d0316 0x13d4542828d130e))) (q (q (w 0x28c2017c005001a 0x2dec008c60b0022 0x1a7429680330e86 0x1427a802f0d2e) (w 0x42a002c00d150a 0x122c09c83af0086 0xa8414888ab0e96 0xbe2ee800d151a)) (q (w 0xec40c4827706c1 0xbc065874b16ae 0x183c3ff8c4f0c72 0x182c30685c10d32) (w 0xbe0068a8d0c0e 0x12ec1f882770aa1 0x18cc308881112c2 0x9454684650b76)))))) (q (q (q (w 0x3415080cb053e 0x157c52484168063 0xd60dd85ed034e 0x157c13b8a491365) (w 0xdc425d84b90aa2 0xec41d7804707e2 0xd4546803100c6 0xa7c15080250196)) (q (w 0xbc2be828f0f2e 0x12342cb4031801a 0x11e402840358a66 0xc424588dd1212) (w 0x2a34017857d006a 0x256c2324031801a 0x32c14f80250b8a 0x15d411f40398542))) (q (q (w 0x155c47940318062 0xc6018850b053e 0x1ffc5ad82b91021 0xb8c04c86990c6a) (w 0x2a3429a85330aea 0x10600680310456 0x15d43e8823f0d31 0xc411580410386)) (q (w 0xf62b6803c8063 0x13f44c380050061 0xf244084031801a 0x824267848d0c6e) (w 0x2a3442a88e70956 0x13f44c3818b001a 0x18c00d0062 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(2,139648177725493),(3,66527433515093),(4,100609676443681),(5,17114521721),(6,983093),(7,981903480318443653),(8,314468810350093051878489571372),(9,8523364136589280223366),(10,14631420108),(11,884827),(12,117110941868177),(13,83572547919905),(14,118211728056373),(15,57178296066053),(16,14496768021),(19,37936842579973),(20,38085074315869460088864812),(21,2150150839503328814783444000366596),(22,5192928275054083547768540738543638),(23,172881056776309962815539888540096139722777),(24,9371630606413646438425),(25,56628540252207),(26,8523825231),(27,4523504766338301816536218303791157),(28,1226685282924548305899803592307829370597351430),(29,64381683188585821029597317),(30,17047232633),(31,144297005465482308813075371156814623580185),(38,140203169316985),(41,69825968529455),(42,12953460911),(43,314468810313023918947288072236),(44,68915856087470478775992373),(45,17614177713508382585142732025026224153),(46,311992929644157349688118779929),(48,57180443254791),(51,16644579455),(52,262474119036246559921679990808),(53,2150192940648409071389711461269552),(55,77077212336677324892209287),(56,14496768148),(58,990909028963377297),(60,10268844169),(61,117108257235078),(62,302089409957239262325584183321),(65,923334691372802183),(69,14295687321),(70,42373645538453099655401710901566808089),(74,9408879931166417395902),(76,1783483730649063470),(78,127007955738767),(82,12483674284),(84,118761685950617),(86,17613974827505671848963242545253621778),(87,64685353340893592463794201),(90,262474119147012598254549770264),(91,30239120072723),(94,631419243692845802067184754713),(95,689133216293077137),(98,1876020),(99,14429610036),(102,1026875694917255192),(103,7600927849863172964488),(108,1040432127760121943),(111,118757994471574),(114,14295408774),(116,10268876852),(118,14429905031),(122,140203236122769),(124,972883632652959878),(127,35737685041184),(131,296332063580229256654079622832125025515494733655359492),(135,257522661442605839405776470036),(143,3099345772447535636504),(144,2555846084782871751016091694235670),(147,3837382168582130409497),(149,139652204839005),(152,64684652513255174208929847),(161,12953559214),(171,1783483732394000416),(175,116558433853464),(176,2150190460838805019495259122638869),(181,2576128494387667254698190683193388),(186,1148522365564190768),(189,12819292332),(193,67073766473773),(203,999917327058567313),(205,140750441865361),(206,9799082121),(214,12953264180),(225,69826370838587),(228,11610923060),(234,32038674285319895036256262),(238,15503581351),(239,3911101593082252402713),(240,15503646887),(241,15503515783),(243,127006345191559),(251,7248248891),(254,262473514684102790939962417176),(255,3099426816347825291268),(258,9683608124917716688693468688223845584491205754884),(262,454914145067212853),(263,36264914467517541694631165606026042110851755999236),(265,1806001728584532012),(267,232759024621528839717696741380),(271,119989651124392437494104068),(272,9798992004),(273,468430991934283783),(280,69822679785517),(285,79792572375198553448955908),(295,30239925592079),(296,61026586763311),(303,468430989786751023),(318,14647178713120188342281),(319,12953460909),(322,12953460881),(324,4685941421314637430816),(329,56630687481875),(331,7896075742396866543671),(338,164714279949996839678653563534398464491545),(339,32040223816329534690721796),(340,1405091244346862868353449432524326951589191684),(342,140203236270263),(343,69824827531319),(344,869299194305052825),(349,69825901289551),(350,1040450275608043655),(360,3099219650765100589062),(364,8523472967),(365,100615448461398),(374,572014334193418278),(377,4685972954210288287802),(381,66527232172084),(388,69823350931503),(393,38085074311363111413989420),(394,8412584592953073016884),(397,1044961013336121397),(410,12885778485),(416,122408425186414667646943298),(418,56631157776409),(426,6174498869),(431,67625804152854),(433,69825968529475),(434,105015642619928),(441,38387859384786503334289452),(445,69823350890549),(450,6778527761),(458,1459226208289472561),(459,116560447119414),(461,14905455658594747138092),(465,14942434715136629948448),(478,3837386691972967055367),(487,21103644626026188297274718012517597228),(495,57181383041069),(504,1677901841),(506,1148544913472225470),(508,1744948),(511,2150183033198864486649485104529412),(513,69827176095791),(526,14832804046),(528,990909028627521670),(532,207992666979528472166138044437),(536,69825968316486),(538,57181517570127),(540,1144039663905505340),(550,88859885128365020432351286),(555,262473513872351470606270898180),(562,247607957346947703477348016134),(563,9371972910221762420821),(576,69823350947893),(583,9372063008604333727829),(588,15638257893),(600,827477),(603,4021845122763840700453),(615,314468810017930061362248458272),(622,38386863166017185539137590),(636,59380608065615),(644,745559),(645,6979690533),(647,127008022913177),(648,66527634972742),(649,65289853040595266313838645),(668,127006546518169),(669,3959857172),(706,46733606690841),(709,262470492037476332793661702193),(711,57179168350213),(737,1823994134176776196),(739,990909028627644563),(742,3318025),(756,3318049),(768,2039860),(771,1783483730447679532),(772,14499618272979467206722),(773,1819512527466643500),(774,1842030525603495980),(781,3136266277794537988117),(789,3252549),(796,14942340130748496445506),(798,14610298737421724516418),(805,311992929939422362203222278210),(833,35737819324452),(853,495453140528414807),(854,119988322846223092274110468),(856,32989040254996),(861,311992928795593608199726792726),(897,7248289851),(907,35738154639377),(923,1144039658134380649),(924,15301812291),(925,1026920778719633462),(926,1026937271394050132),(929,7382827053),(959,5839118368),(961,56631157776466),(963,262471398731606831842753298436),(964,1035927977974374454),(966,8523595838),(967,51682885672982),(969,140200014823577),(970,3959857188),(975,6912925764),(985,9372062988267664408736),(988,495453140528439366),(992,106115690905654),(993,140200014823574),(994,50582702825532),(996,8523726942),(1000,8523726910),(1006,57179302453255),(1008,30240126828564),(1010,262470492037476332793191841836),(1016,1026904286045216792),(1023,8523571262),(1025,84122774044758),(1029,8523579452),(1036,6174547985),(1038,846764701211852893),(1043,770125),(1044,67077457584181),(1045,32989040255012),(1049,55531511914578),(1055,8523710556),(1057,468430992404308006),(1058,118761685459092),(1063,963886881375723584),(1065,125356540272694),(1066,6174547993),(1068,35737685065760),(1078,8523653212),(1081,69824693149749),(1084,468430990793498671),(1098,5704785945),(1102,6174695484),(1104,3837386685925652889616),(1112,57179168219141),(1116,69824827531334),(1117,6308929568),(1121,1040437078246555702),(1134,8523579479),(1142,1153027619761291424),(1145,8187715629),(1148,69827176489054),(1157,824228558918180951),(1167,8523538479),(1169,56631157776406),(1174,56630687973398),(1186,1148540514217672758),(1189,140754602934335),(1203,14429986999),(1219,876648),(1226,8523653180),(1232,14905446628856175190060),(1239,14647106643980540108804),(1243,6174416941),(1246,6174548027),(1249,468430992873758767),(1250,468430992672809039),(1254,8523702366),(1255,69825297129531),(1259,69823350923296),(1280,69827176489039),(1289,57181383442509),(1292,57181517504580),(1294,463906499438460975),(1300,980480550009685442547434135576),(1318,6913015887),(1321,69825901322327),(1342,630816),(1346,67),(1350,991299),(1362,127008492937351),(1363,25994340362177373765050388),(1365,69824827367479),(1379,69825766891573),(1389,67077189247046),(1396,104465886920857),(1402,50581092057133),(1405,8523669591),(1411,8120885333),(1415,8523726935),(1416,5839167508),(1437,572013781216305199),(1438,14295687315),(1441,69826236973135),(1444,454899300049502253),(1446,14610298740171107565634),(1448,6308765713),(1455,69826370871355),(1461,59379802447925),(1475,51682885427219),(1478,35738289086489),(1483,4362584109),(1495,1116971880478416921),(1506,57179302469649),(1511,35737819324436),(1514,1035933475532513344),(1520,14905446628856108064800),(1534,423386197420032007),(1536,12953510054),(1537,8121073772),(1543,25389656068923175989297158),(1545,7674566190327542120583),(1546,56631157776435),(1547,15089733919008555704326),(1550,15053020596840021196866),(1557,2150192939741899187634674007064642),(1558,2150192939741899214657921575600194),(1563,21103644591356310488466182758950354988),(1564,972861642219094161),(1565,69825297080375),(1567,991339),(1568,107),(1578,17114554581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720782 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xea020c03d0019 0x65c0ce822101ca 0x19fc5528b3d0326 0x77c09587170eca) (w 0x2154255848305ce 0x1c6c020872f0316 0xc43bb877d0e92 0x18c1d74031800a)) (q (w 0x121c01c403b8726 0x15f414788f91402 0x14b43a18053005e 0xbe00684f50076) (w 0x1d0c01781c300ad 0x3427a852d00a6 0x3427a8363130e 0x300c1e684ce805f))) (q (q (w 0x3429688550956 0x261c1b1802f0316 0xe52017c00d09ea 0x305c0b087030c62) (w 0x29f455382490626 0x16145c681df10b2 0x12ac22e82e701fe 0x104397818b10aa)) (q (w 0x261c01787490076 0x34002803109ea 0x784600868a805f 0xc6002802f0d12) (w 0xc244798035186d 0x15d4240847908e2 0x1a5401882e71016 0xbc34e8697150a)))) (q (q (q (w 0x1a244b3868a8063 0xd45af8010806b 0x14b402986910e86 0x1a5c34e803115f6) (w 0x140178a8509fa 0x23405e4005801a 0x2a34005875d0e1e 0x12ac24184fd130e)) (q (w 0x13f401f4011801a 0x11c42558a7d151a 0x2f12017c00d095a 0x1ba018c3f10866) (w 0x171c210819d03c6 0x19b407a8143006b 0x1c4c0ca8c550062 0x440ef802f0e12))) (q (q (w 0x13f44c38a8d0002 0x11b42558483000a 0x232008c00d095a 0x1c8c54684fd0906) (w 0xbe0c5800d0016 0x67404883e3019d 0x11c42e38421040a 0xbc253846d08f2)) (q (w 0x7c07a82850286 0x1d7438786750e46 0x2a3400084190016 0x61400684fd130e) (w 0x482017c1890316 0xa34093810115ea 0x341aa818b09fa 0xd662a80348073))))) (q (q (q (q (w 0xc9407a8143012a 0xe438487130cda 0x42c88483094a 0x61400684fd130e) (w 0x4401781890316 0x17402d4039800a 0x129c2388479151a 0x20c4a2403f801a)) (q (w 0x3d40a180350842 0x1c24389866d050a 0xe4253846d007e 0x261c0008591005e) (w 0x614006800509fa 0x4600881890316 0xf8c00782db0589 0x1d7432581e118aa))) (q (q (w 0xbe006800b0b22 0xd639380750cf1 0xc401a82ad07e9 0x4198802f03be) (w 0x15b4002800b08b2 0x4427e8987151a 0x11b4255848314fa 0xbe00684ad08e2)) (q (w 0xc639380190cf1 0x3c11081250f85 0x315415683f50942 0xcc401881e1167a) (w 0x1400584590002 0x62c008800d0ada 0x392008c02f0312 0x1192017c42b03ce)))) (q (q (q (w 0x1d0c3dc855b0b0e 0xe2c2978a4d09f2 0x12ac25684710c96 0x13d401d898714fa) (w 0xa43564031801a 0xa341aa8af50c0e 0xaa414e84648053 0x11c4152850b021e)) (q (w 0xcc00f802908f2 0x19d400c870f051a 0xc40c581890e46 0x13d44c387350076) (w 0x4cc1af4019801a 0x121413e807d02ae 0x13d45468345075e 0x164400c838f001a))) (q (q (w 0x261c00280010016 0x46006801109ea 0xbc11083d11825 0x7c1074019810e) (w 0x164434582ad0d12 0x2a1453e8b4d0d2a 0x1a4427e84ab0d2e 0x1400084190016)) (q (w 0x252a014c011001a 0xa419b8be10b6a 0x1dfc24184850c72 0x2a142b68a7d0956) (w 0x3400586910d2e 0x1542014c0050022 0xd5457a85211452 0x18408384a5169a)))))) (q (q (q (q (q (w 0x7c10785e7031e 0x1a22017ca85051a 0x1a5c2c8802f055a 0x2c34880010832) (w 0x1a5400684fd000a 0xc6008868b0052 0xb9c20c851303f9 0x3c00c8014806b)) (q (w 0x6741fa84a1083a 0xd43448365167a 0xc419b801b18aa 0x15b422c8029030a) (w 0x2c34880010d2e 0x1a5400684fd000a 0xf7c1cd400f8022 0xffc31589c3072a))) (q (q (w 0x8c31e863900d6 0x22840ea4015875e 0x26dc05184d5008a 0x15442a9835f0a62) (w 0x29f456d83550a96 0xebc00a84790a42 0x10d41c780158f3e 0x1a5c3488509001e)) (q (w 0x10640088a8509fa 0x3400280010016 0x1ddc005875c800b 0x1c3c005871a801f) (w 0x1cbc00587228023 0x6e20a83ce8033 0x8e3af800b0ef9 0xa6358822f0fc1)))) (q (q (q (w 0x3427a80270b1d 0x157c00d85c28063 0xa9c25783bd1426 0x1f8429d860b0062) (w 0x15d459d828d150a 0x22c200dc00d09ea 0xc600684f5004e 0x132c26683410f91)) (q (w 0x15d405b80b90abe 0xd600684f5051a 0x175401a803101b5 0x2cec54282130c16) (w 0x1e5421482b48063 0x6c018828d0616 0x1aac1f587828037 0x6cc2a985550f0e))) (q (q (w 0x20ac0818af50306 0x13d414682230052 0x2272014c2eb001a 0xe3c491892d185a) (w 0xc600684f5000e 0xea201acc2b1829 0x60a01cc4790f8a 0xe3c146802906be)) (q (w 0x1dbc005875a8053 0xbcc0b5883e8017 0xee3e8878d0ffe 0x307201fc0010eb1) (w 0x46c07c404188f2 0x12021c0df0222 0x78457440458a1e 0xdec240870f05fe))))) (q (q (q (q (w 0x12023c75d000a 0x3ac00240438086 0x12e045870e8093 0x4c0a5404f800a) (w 0x30e43364013823a 0x45c223848316a2 0x113c15e807b0026 0x2512009c005009e)) (q (w 0x1e42d283e3006e 0xf24336858b0a56 0x7dc5b585510a96 0x16d402c83850a12) (w 0xcdc19a856d10a6 0x1454282e70e22 0x4c2b3873b001a 0x1201bc71b001a))) (q (q (w 0xde01b80518116 0x122c06c8ac70e21 0x4e0098567006e 0xde002812d0169) (w 0xcdc20c84c7066a 0x4b403440538026 0x159c0058b49000a 0x106426380530046)) (q (w 0x2e0068013051a 0x4b414f82d10541 0xdec0054023800a 0x113c021400b8026) (w 0x64002819f0262 0x55a009c00d0016 0x2a1427e802f041e 0xbe0068005025a)))) (q (q (q (w 0x10e14681050045 0x94002812d042d 0x14e14682a1053e 0x3401784fd003d) (w 0x10640058013005f 0x4e0068c3f098e 0x1cbc46187930e11 0x15e002800b0026)) (q (w 0x13f40aa881d02e9 0x15413f85b1014a 0x1f04158835704d6 0x140cf800d0ada) (w 0x15c002801301d6 0xc8c04e826880b3 0x10b429f805503ba 0x1c6c2d888ec80b7))) (q (q (w 0x1640a1805500b6 0x14009856d033e 0x1d9202ac057001a 0x4400c82ad008a) (w 0x2c006801300aa 0xeac16c80408023 0x12ac0c7806511ba 0x1834002812d150a)) (q (w 0x273448f860b0bd2 0x9c2458c3b0462 0x247c0298099043e 0xa345fe8419150a) (w 0x1eca009c48b139a 0x14c0cc82ff05ba 0x122c2c8856d0f1a 0xf200cc005001a))))))) (q (q (q (q (q (q (w 0x42022c00d0b22 0x4e263800b0026 0x4424580d90e11 0x42009c00b0026) (w 0x4e0098011808a 0x113c15e807b1089 0x4c00580050e46 0x14e4387400b8022)) (q (w 0x2aac15787208023 0xc6c41984668027 0x1d64095872f0816 0x3415580010026) (w 0x11e0238722808b 0x131c00080450eca 0x10e2022c00d0016 0xdec17384990256))) (q (q (w 0x2c4278001008a 0x34005801d001a 0x1d940108b10808b 0x115400280010eb2) (w 0x86005800d0ada 0x37c03880e71005 0x114000803c80ab 0x1201ec00d0016)) (q (w 0xc6c39b404580aa 0x1cbc3b2800709d2 0x15600680010eb2 0x1c2402bc8730e19) (w 0x122c005803d01b2 0x154023800b00aa 0x2372023c4c70016 0x122c01e80d9072e)))) (q (q (q (w 0x1e3a010c00b0042 0x22e42458b110c36 0x11c010801080ab 0x2c00e803d000a) (w 0xdc393400b801a 0x10410640118016 0x1224242860d0c72 0x47c02983011342)) (q (w 0x28740fe8b4905ce 0xa34002812d150a 0xcc015802c8043 0x2a142b685b5003e) (w 0x4b401480210e5e 0xcd4008838f000a 0x7e2418419001a 0x940ff84b71855))) (q (q (w 0x1e5429d83550072 0x2a1400f82e303ee 0x88c1468005025a 0x106419a8011071e) (w 0x170c0138a18803f 0xb8c413860b0fca 0x2e1c029841103a2 0xa400f87831086)) (q (w 0x2a140108bd50446 0x440058005025a 0x4620c800d066a 0x97c128887904ad) (w 0x7e14681d1049e 0xcdc0058771005d 0x26bc01383a88043 0xa3454280990d76))))) (q (q (q (q (w 0xa4c6074027866e 0x88c002812d0086 0xa4013800d09ea 0x13d41c78511003e) (w 0x10640108005025a 0xeba008c011001a 0x1f941c589c50476 0x12bc509855f0aee)) (q (w 0x115c2e680030172 0xa3450e860b015a 0xc045e78683004a 0x140968a85023e) (w 0x1a0c285800d09ea 0x3c27a875f0832 0x1c8c006800b0022 0x1400882970022))) (q (q (w 0x1404587128007 0xd4011400f8016 0xe3c01880390fba 0x10d400a4011950a) (w 0x140968a850a12 0x2c389838f0e2a 0xc20c800b0f12 0x13a00ac051001a)) (q (w 0xdca001c0150006 0x2c3c39387090462 0x294c3f24015801a 0x1e2400882bb0a4e) (w 0xb9c0078829139e 0x247c41380151556 0x2c542848b066a 0xc2ba800d0832)))) (q (q (q (w 0x17ec52986088023 0xe3c29b8431089a 0x1c4c38a87890f92 0x2a14006848b0032) (w 0xc20c80198016 0xaac00740118022 0x242c006400f8022 0x3e0088003001e)) (q (w 0x1064002812d0035 0x1d7400182310ebe 0x14025800b001e 0x123c3ac4003801e) (w 0x545558056801f 0xc2b6804d001e 0x62008c00d0016 0x3c008800d160e))) (q (q (w 0x2c001804d0ada 0x15b40074011801a 0x340058003009a 0x2c02a8750801f) (w 0x3c00882ab0006 0x3c48580108017 0x112005c00d0016 0x2c2b6819108aa)) (q (w 0xe00680050006 0x1422780491089 0x113c05440058006 0x3400e80028017) (w 0x160628003800a 0x2fa006c00307f1 0x206433680c701d2 0x3e0018117072e)))))) (q (q (q (q (q (w 0x20fc3e889bd05e5 0xc0e4401188ee 0x660018600802b 0xbea00dc003018d) (w 0xc18a401d8006 0x8600181ac803f 0x332004c0030011 0xfc3ab40038006)) (q (w 0x96005869a8047 0x9e53e83a30c15 0x146c5cb87030075 0x1fc434983070053) (w 0x1454286890d2e 0x275c013400b8016 0xa24138826d1882 0x2c0c584fd0956))) (q (q (w 0xba4013400b950a 0x15d41a1840305c2 0x1de418380250316 0x2e542800b0e32) (w 0x1cf41838a850051 0x143a787530e1a 0xa2005c00b0eae 0xc1c3ad84f70ebe)) (q (w 0x2c3878763000a 0x34390400b950a 0xbb43a8400b8016 0xb1417f81cf03c2) (w 0x1d5c39e81290586 0x2e002800b001a 0x2e005800d0e99 0x42007c00f0d11)))) (q (q (q (w 0x2c54283070ffe 0x22540058419001e 0x74392400f8016 0x3c005872d000a) (w 0x88400a817a801f 0x3b4094801b0586 0x743ad400f801e 0x3c3b1800b000a)) (q (w 0x1372005c01900ce 0x13dc5a18995002e 0x1428d848b0e72 0x2600488ba801f) (w 0x4639687570e32 0x1c943a780090e21 0x2600280130916 0x4c004800f0021))) (q (q (w 0x64005848b001a 0xc0af886c8013 0xe0028021066e 0x10b415780af0ead) (w 0x1c4400f80068023 0x1e002876d0e9e 0x1c6445d819b175d 0x44003800f0eae)) (q (w 0xc24585910b62 0x640058009001a 0xc00680228007 0xc3b784b1000f) (w 0x12c43b64003800a 0x1c00184190002 0x19000a 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h62 h64 h78 h79 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720782 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1038,(R u101 Z1999 101),Z3505⟩,⟨Z285,Z1220,(R (R Z2376 u112 112) u126 126),Z3920⟩,⟨Z522,Z1554,Z2682,Z4044⟩,⟨(R u79 Z775 79),Z1756,(R u62 Z3166 62),Z4166⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1069 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3610⟩,⟨Z353,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2428 79),(R Z3982 u20 20)⟩,⟨(R u79 Z551 79),(R u79 Z1587 79),(R u62 (R u56 Z2767 56) 62),Z4068⟩,⟨(R u78 Z817 78),Z1811,Z3246,(R u78 Z817 78)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),Z2214,Z3668⟩,⟨(R Z429 u137 137),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2565 u58 58) u178 178),Z4002⟩,⟨Z600,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2851,Z4093⟩,⟨Z922,(R u101 Z1898 101),Z3323,Z922⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1168 85),(R u37 Z2287 37),Z3866⟩,⟨Z489,(R u62 Z1504 62),(R (R Z2642 u113 113) u123 123),(R Z4023 u20 20)⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2974 121) 122),Z4128⟩,⟨Z971,Z1957,Z3443,Z971⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1044 21),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3522⟩,⟨(R u78 Z290 78),(R Z1231 u120 120),(R u48 Z2387 48),Z3924⟩,⟨(R Z534 u15 15),Z1562,(R (R Z2699 u100 100) u120 120),Z4050⟩,⟨(R u48 Z795 48),(R u36 Z1770 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u48 Z795 48)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),Z2156,Z3632⟩,⟨Z397,(R (R Z1335 u89 89) u92 92),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3986⟩,⟨(R u79 Z557 79),Z1592,(R (R Z2803 u120 120) u126 126),Z4073⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R (R Z3260 u123 123) u125 125),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R (R Z2220 u105 105) u123 123),Z3703⟩,⟨Z459,Z1447,Z2606,Z4006⟩,⟨(R Z614 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2872 56),Z4101⟩,⟨Z926,(R u37 Z1910 37),Z3351,Z926⟩⟩,⟨⟨(R u36 Z159 36),Z1180,(R u101 Z2317 101),(R Z3900 u20 20)⟩,⟨(R u78 Z497 78),(R u62 Z1515 62),Z2647,(R Z4028 u20 20)⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2981 121) 122),Z4142⟩,⟨Z983,(R u37 Z1971 37),Z3473,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1057 21),(R u57 Z2076 57),Z3546⟩,⟨(R u79 Z331 79),(R u57 Z1245 57),Z2399,Z3930⟩,⟨Z542,(R Z1577 u15 15),(R u37 (R u21 Z2719 21) 37),Z4057⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1774 36),Z3211,(R u79 (R u78 Z804 78) 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1083 21),Z2183,Z3641⟩,⟨Z404,Z1358,Z2511,Z3990⟩,⟨Z567,(R u79 Z1598 79),(R u56 Z2813 56),Z4081⟩,⟨Z883,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R (R (R Z3311 u112 112) u120 120) u126 126),Z883⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1142 21),Z2259,Z3765⟩,⟨Z473,(R u21 Z1461 21),(R (R Z2615 u59 59) u179 179),Z4012⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1652,(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4117⟩,⟨Z954,(R u101 Z1932 101),Z3412,Z954⟩⟩,⟨⟨Z175,(R u56 Z1197 56),(R u62 (R u48 Z2332 48) 62),Z3905⟩,⟨(R u78 Z502 78),(R u78 Z1529 78),(R u56 Z2652 56),Z4034⟩,⟨(R u79 Z764 79),(R u36 Z1724 36),Z3095,Z4148⟩,⟨Z1019,(R u101 Z1985 101),Z3491,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1064 85),Z2117,Z3559⟩,⟨(R u79 Z343 79),Z1288,(R u79 Z2424 79),Z3935⟩,⟨Z546,Z1583,Z2753,Z4062⟩,⟨(R u79 Z809 79),Z1785,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3661⟩,⟨(R u1 Z415 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2551,Z3996⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1608,Z2824,Z4087⟩,⟨(R Z904 u20 20),(R u101 Z1892 101),Z3318,(R Z904 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),(R (R Z2274 u100 100) u112 112),Z3821⟩,⟨(R Z480 u14 14),(R u85 Z1487 85),Z2626,(R Z4018 u20 20)⟩,⟨(R u78 Z703 78),Z1656,(R u57 Z2926 57),Z4123⟩,⟨Z967,(R u101 Z1936 101),Z3420,Z967⟩⟩,⟨⟨Z184,Z1213,(R u62 (R u48 Z2343 48) 62),Z3911⟩,⟨Z515,(R u78 Z1540 78),(R u56 (R u36 Z2659 36) 56),Z4039⟩,⟨(R u79 Z771 79),(R u36 Z1728 36),(R u62 (R u57 Z3112 57) 62),Z4156⟩,⟨Z1028,(R u101 Z1995 101),Z3498,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1039 u92 92),(R u101 Z2000 101),Z3517⟩,⟨Z286,Z1222,Z2382,Z3921⟩,⟨Z528,Z1557,Z2688,Z4045⟩,⟨(R u79 Z776 79),(R Z1760 u100 100),(R u62 Z3167 62),(R u79 Z776 79)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1073 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3611⟩,⟨Z370,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2429 u112 112),Z3983⟩,⟨Z554,Z1588,(R u62 (R u56 Z2768 56) 62),Z4069⟩,⟨Z830,(R Z1813 u100 100),Z3247,Z830⟩⟩,⟨⟨(R u1 Z92 1),Z1128,(R (R Z2217 u105 105) u123 123),Z3670⟩,⟨(R u65 Z434 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2567 u58 58) u178 178),Z4003⟩,⟨Z606,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2855 u120 120),Z4094⟩,⟨Z923,(R u101 Z1901 101),Z3325,Z923⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1169 85),(R u37 Z2291 37),Z3868⟩,⟨(R u78 Z491 78),(R u62 Z1507 62),(R Z2643 u113 113),(R Z4024 u20 20)⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2975 121) 122),Z4130⟩,⟨Z972,Z1958,Z3449,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1046 21),(R u57 Z2067 57),Z3524⟩,⟨(R u78 Z291 78),(R Z1232 u120 120),(R u48 Z2388 48),Z3925⟩,⟨(R Z538 u15 15),Z1566,Z2700,Z4052⟩,⟨(R u48 Z796 48),(R u36 Z1771 36),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1078 21),(R Z2165 u105 105),Z3635⟩,⟨Z400,Z1341,(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3987⟩,⟨Z558,(R u79 Z1595 79),Z2806,Z4074⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R Z3261 u125 125),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),(R (R Z2222 u105 105) u123 123),Z3752⟩,⟨Z462,(R u21 Z1449 21),Z2607,Z4007⟩,⟨(R Z615 u92 92),Z1641,(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4102⟩,⟨Z928,(R u37 Z1911 37),Z3352,Z928⟩⟩,⟨⟨(R Z162 u20 20),Z1182,(R (R Z2325 u105 105) u125 125),Z3901⟩,⟨(R u78 Z498 78),(R u62 Z1518 62),(R u56 Z2648 56),(R Z4029 u20 20)⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2982 121) 122),Z4143⟩,⟨Z985,(R u37 Z1972 37),Z3475,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3547⟩,⟨Z333,(R u57 Z1248 57),(R Z2408 u15 15),Z3932⟩,⟨(R u79 Z543 79),(R Z1579 u15 15),(R u37 (R u21 Z2720 21) 37),Z4058⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1775 36),Z3227,(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1085 21),Z2188,Z3644⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2541,Z3991⟩,⟨Z570,(R u79 Z1599 79),(R u56 Z2814 56),Z4082⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3314 u112 112) u120 120) u126 126),Z900⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1143 21),Z2265,Z3767⟩,⟨Z474,(R Z1470 u157 157),(R (R Z2616 u59 59) u179 179),Z4015⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1653 u92 92),(R u57 Z2923 57),Z4118⟩,⟨Z956,(R u101 Z1933 101),Z3415,Z956⟩⟩,⟨⟨Z178,(R u56 Z1198 56),(R u62 Z2335 62),Z3907⟩,⟨(R u78 Z503 78),(R u78 Z1532 78),(R u56 (R u36 Z2653 36) 56),Z4035⟩,⟨(R u79 Z765 79),(R u36 Z1725 36),(R (R Z3103 u92 92) u123 123),Z4149⟩,⟨Z1021,(R u101 Z1986 101),Z3493,Z1021⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1065 85),Z2124,Z3598⟩,⟨(R u79 Z344 79),Z1294,Z2425,Z3937⟩,⟨Z547,Z1584,(R u62 (R u56 Z2764 56) 62),Z4064⟩,⟨(R u79 Z811 79),Z1791,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z811 79)⟩⟩,⟨⟨Z87,(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3663⟩,⟨(R u1 Z417 1),(R (R Z1367 u59 59) u155 155),Z2560,Z3997⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1609,Z2832,Z4088⟩,⟨(R Z906 u20 20),(R u101 Z1894 101),Z3319,(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R (R Z2275 u100 100) u112 112),Z3823⟩,⟨(R Z481 u14 14),(R (R Z1496 u89 89) u125 125),Z2630,(R Z4019 u20 20)⟩,⟨(R u78 Z705 78),(R Z1657 u92 92),(R u57 Z2927 57),Z4125⟩,⟨Z968,(R u101 Z1938 101),Z3424,Z968⟩⟩,⟨⟨(R Z189 u100 100),Z1214,(R u62 Z2346 62),Z3913⟩,⟨Z516,(R u78 Z1543 78),(R u36 Z2661 36),Z4040⟩,⟨(R u79 Z772 79),Z1729,(R u57 Z3117 57),Z4157⟩,⟨Z1034,(R u101 Z1996 101),Z3500,Z1034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1040 u92 92),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3519⟩,⟨(R u78 Z287 78),Z1225,(R u48 Z2383 48),(R Z3922 u20 20)⟩,⟨Z532,Z1558,(R (R Z2694 u100 100) u120 120),Z4047⟩,⟨Z777,(R Z1761 u100 100),(R u62 Z3168 62),Z777⟩⟩,⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3612⟩,⟨Z382,(R (R Z1313 u58 58) u154 154),(R u48 Z2439 48),Z3984⟩,⟨(R u79 Z555 79),(R u79 Z1589 79),(R u62 Z2770 62),Z4071⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R (R Z3258 u123 123) u125 125),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1129,(R Z2218 u105 105),Z3697⟩,⟨(R u65 Z437 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2590 u113 113),Z4004⟩,⟨(R Z612 u92 92),(R (R Z1630 u64 64) u160 160),(R Z2856 u120 120),Z4097⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z3327,Z924⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1170 85),(R u101 Z2304 101),Z3895⟩,⟨(R u78 Z492 78),Z1511,(R (R Z2644 u113 113) u123 123),(R Z4026 u20 20)⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2976 121) 122),Z4132⟩,⟨Z980,(R u37 Z1969 37),Z3470,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1049 21),(R u57 Z2070 57),Z3525⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),(R u48 Z2390 48),Z3927⟩,⟨(R u79 Z539 79),Z1571,(R u37 (R u21 Z2710 21) 37),Z4054⟩,⟨(R u48 Z797 48),(R u36 Z1772 36),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u48 Z797 48)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1080 21),Z2170,Z3637⟩,⟨Z401,Z1352,(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3988⟩,⟨Z565,(R u79 Z1596 79),(R u56 Z2811 56),Z4076⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3263 u123 123) u125 125),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),Z2252,Z3756⟩,⟨Z463,(R u21 Z1452 21),Z2610,Z4008⟩,⟨(R Z616 u92 92),Z1642,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4114⟩,⟨Z934,(R u37 Z1913 37),Z3357,Z934⟩⟩,⟨⟨Z172,(R u56 Z1191 56),Z2329,Z3902⟩,⟨Z499,(R Z1521 u14 14),Z2649,(R Z4031 u20 20)⟩,⟨(R u79 Z761 79),Z1712,Z3052,Z4145⟩,⟨Z988,(R u37 Z1974 37),Z3488,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R u57 Z2083 57),Z3550⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),Z2420,Z3933⟩,⟨(R u79 Z544 79),Z1580,(R u101 (R u85 Z2736 85) 101),Z4059⟩,⟨(R u79 (R u78 Z806 78) 79),Z1782,Z3231,(R u79 (R u78 Z806 78) 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3645⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2547,Z3992⟩,⟨Z576,Z1601,(R u56 Z2815 56),Z4083⟩,⟨Z901,(R u101 Z1889 101),(R (R (R Z3316 u112 112) u120 120) u126 126),Z901⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1144 21),(R (R Z2270 u100 100) u112 112),Z3773⟩,⟨Z475,(R u85 Z1475 85),(R (R Z2618 u59 59) u179 179),Z4016⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1654 u92 92),(R u57 Z2924 57),Z4119⟩,⟨(R Z957 u20 20),(R u101 Z1934 101),Z3417,(R Z957 u20 20)⟩⟩,⟨⟨Z179,(R u56 Z1202 56),(R u48 Z2340 48),Z3908⟩,⟨(R u78 Z504 78),Z1537,(R u36 Z2655 36),Z4036⟩,⟨(R u79 Z766 79),(R u36 Z1726 36),(R u62 (R u57 Z3106 57) 62),Z4151⟩,⟨Z1022,(R u101 Z1987 101),Z3495,Z1022⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1066 85),Z2135,Z3608⟩,⟨(R u79 Z346 79),Z1305,(R u79 Z2426 79),Z3939⟩,⟨Z548,(R u79 Z1585 79),(R u56 Z2765 56),Z4065⟩,⟨(R u78 Z814 78),Z1808,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z814 78)⟩⟩,⟨⟨Z88,(R u85 Z1110 85),Z2201,Z3665⟩,⟨(R u1 Z420 1),Z1384,(R (R Z2562 u58 58) u178 178),Z3998⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1614,Z2849,Z4090⟩,⟨Z920,(R u101 Z1895 101),Z3321,Z920⟩⟩,⟨⟨Z139,(R u85 Z1166 85),(R u37 Z2278 37),Z3825⟩,⟨(R Z484 u14 14),Z1500,Z2639,(R Z4020 u20 20)⟩,⟨(R u78 Z706 78),(R Z1658 u92 92),(R u57 Z2928 57),Z4126⟩,⟨Z969,(R u101 Z1940 101),Z3425,Z969⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1216,(R u78 Z2362 78),Z3915⟩,⟨Z520,(R Z1548 u126 126),(R u56 (R u36 Z2664 36) 56),Z4042⟩,⟨(R u79 Z773 79),Z1732,(R u57 Z3118 57),Z4160⟩,⟨(R Z1036 u92 92),(R u101 Z1997 101),Z3501,(R Z1036 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1041 u92 92),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3521⟩,⟨(R u78 Z288 78),(R Z1230 u120 120),(R u48 Z2385 48),Z3923⟩,⟨(R Z533 u15 15),Z1560,(R (R Z2698 u100 100) u120 120),Z4049⟩,⟨Z794,Z1765,(R u62 Z3178 62),Z794⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2154,Z3613⟩,⟨Z386,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3985⟩,⟨(R u79 Z556 79),(R u79 Z1591 79),(R u62 Z2771 62),Z4072⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),(R (R Z3259 u123 123) u125 125),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),(R (R Z2219 u105 105) u123 123),Z3701⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1393 u89 89) u123 123),Z2594,Z4005⟩,⟨Z613,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2863 56),Z4098⟩,⟨Z925,Z1905,Z3328,Z925⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1171 85),(R u101 Z2311 101),Z3899⟩,⟨(R u78 Z496 78),(R u62 Z1513 62),(R (R Z2646 u113 113) u123 123),(R Z4027 u20 20)⟩,⟨(R u78 Z721 78),(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2980 121) 122),Z4141⟩,⟨Z982,(R u37 Z1970 37),Z3471,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1053 21),(R u57 Z2074 57),Z3545⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2394,Z3929⟩,⟨Z541,(R Z1574 u15 15),(R u37 (R u21 Z2716 21) 37),Z4055⟩,⟨(R (R Z798 u14 14) u15 15),(R u36 Z1773 36),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R Z798 u14 14) u15 15)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),Z2181,Z3639⟩,⟨Z403,Z1353,(R u57 Z2490 57),Z3989⟩,⟨Z566,Z1597,(R u56 Z2812 56),Z4078⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3297,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1141 21),Z2253,Z3757⟩,⟨Z469,(R u21 Z1458 21),Z2613,Z4011⟩,⟨(R Z617 u92 92),Z1647,(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4116⟩,⟨Z936,(R (R Z1931 u40 40) u166 166),Z3372,Z936⟩⟩,⟨⟨Z173,(R u56 Z1192 56),(R u48 Z2330 48),Z3903⟩,⟨Z500,Z1527,(R u36 Z2650 36),(R Z4033 u20 20)⟩,⟨(R u79 Z762 79),(R u36 Z1723 36),(R u122 Z3090 122),Z4147⟩,⟨Z1016,(R (R Z1983 u40 40) u167 167),Z3489,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1061 85),Z2086,Z3551⟩,⟨(R u79 Z335 79),Z1256,(R u79 Z2421 79),Z3934⟩,⟨(R u79 Z545 79),(R u79 Z1582 79),(R u101 (R u85 Z2742 85) 101),Z4060⟩,⟨(R u79 Z808 79),Z1784,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3649⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2548,Z3995⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1606,Z2823,Z4084⟩,⟨Z903,(R u101 Z1890 101),Z3317,Z903⟩⟩,⟨⟨(R u65 Z128 65),(R Z1154 u151 151),(R (R Z2271 u100 100) u112 112),Z3774⟩,⟨Z479,(R u85 Z1481 85),(R (R Z2619 u59 59) u179 179),(R Z4017 u20 20)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1655 u92 92),(R u57 Z2925 57),Z4121⟩,⟨(R Z959 u20 20),(R u101 Z1935 101),Z3418,(R Z959 u20 20)⟩⟩,⟨⟨Z181,(R Z1203 u20 20),(R u62 (R u48 Z2341 48) 62),Z3910⟩,⟨Z512,(R u78 Z1538 78),(R u56 Z2658 56),Z4037⟩,⟨(R u79 Z767 79),(R u36 Z1727 36),(R u62 (R u57 Z3111 57) 62),Z4153⟩,⟨Z1027,(R u101 Z1988 101),Z3496,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3609⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2427 79),(R Z3981 u20 20)⟩,⟨(R u79 Z550 79),Z1586,(R u56 Z2766 56),Z4066⟩,⟨(R u78 Z815 78),Z1809,Z3245,(R u78 Z815 78)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1111 85),Z2205,Z3666⟩,⟨(R u1 Z421 1),(R (R Z1388 u89 89) u92 92),(R (R Z2563 u58 58) u178 178),Z4001⟩,⟨Z595,Z1620,Z2850,Z4092⟩,⟨Z921,(R u101 Z1896 101),Z3322,Z921⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u37 Z2281 37),Z3854⟩,⟨(R u78 Z486 78),Z1501,(R (R Z2641 u113 113) u123 123),(R Z4021 u20 20)⟩,⟨(R u78 Z707 78),Z1659,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩,⟨Z970,(R u101 Z1941 101),Z3427,Z970⟩⟩,⟨⟨(R u78 Z284 78),Z1219,(R u78 Z2373 78),Z3917⟩,⟨Z521,Z1553,Z2677,Z4043⟩,⟨(R u79 Z774 79),Z1737,(R u57 Z3124 57),Z4161⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),Z3503,(R Z1037 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
