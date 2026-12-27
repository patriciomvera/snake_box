import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 33538661720085) (lf 9371954918371161194702) (lf 3285391)) (node (lf 927837190414786694) (lf 178126521466949) (lf 139104127393965) (lf 927837190414786694)) (node (lf 1794203) (lf 16040845519) (lf 16980599003) (lf 1794203)) (node (lf 8560081976655523119240) (lf 15101272217) (lf 3277083) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 135252682408114) (lf 9445746396616225063072) (lf 123157382692916)) (node (lf 1220629) (lf 15503843527) (lf 7449976881) (lf 1220629)) (node (lf 1318945) (lf 6107603027) (lf 1153060609606910172) (lf 1318945)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3326247) (lf 11879686309))) (node (node (lf 1122313) (lf 8254906427) (lf 495453140528414758) (lf 138552693194836)) (node (lf 12147957909) (lf 1044953874766004360) (lf 2023603) (lf 12147957909)) (node (lf 99517413531813) (lf 50583239688212) (lf 9445881521099733975230) (lf 99517413531813)) (node (lf 7449600047) (lf 123709890928845) (lf 3326271) (lf 7449600047))) (node (node (lf 92919001391241) (lf 12685058221) (lf 1908967) (lf 92919001391241)) (node (lf 18143619751945) (lf 15906480325) (lf 2023655) (lf 18143619751945)) (node (lf 15503532199) (lf 1108007568621101266) (lf 3252619) (lf 15503532199)) (node (lf 3288670225) (lf 69825364418639) (lf 3342667) (lf 3288670225)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 53332689952801) (lf 3342715)) (node (lf 7674566190327676371080) (lf 13758931077) (lf 7449927759) (lf 7674566190327676371080)) (node (lf 14832378011) (lf 6510223439) (lf 1144052860663316666) (lf 14832378011)) (node (lf 385069) (lf 1794139) (lf 3244321) (lf 385069))) (node (node (lf 7231862348606289805445) (lf 12416622761) (lf 15906414757) (lf 139650057355316)) (node (lf 29138736029701) (lf 118211393151111) (lf 60480119504944) (lf 29138736029701)) (node (lf 1319057) (lf 14430150867) (lf 1153060608667254972) (lf 1319057)) (node (lf 11611185293) (lf 68725718605909) (lf 3260715) (lf 11611185293))) (node (node (lf 9739988966106397196292) (lf 16845889723) (lf 127008828350631) (lf 138552827412566)) (node (lf 12147925125) (lf 181425459019852) (lf 1859795) (lf 12147925125)) (node (lf 12148121765) (lf 972894631594852500) (lf 141304359002361) (lf 12148121765)) (node (lf 12819226791) (lf 16980386013) (lf 3260741) (lf 12819226791))) (node (node (lf 1207006484530069517) (lf 1564735) (lf 15638257833) (lf 1207006484530069517)) (node (lf 17593863929864) (lf 1695823) (lf 141303956054201) (lf 17593863929864)) (node (lf 15503515783) (lf 14564384981) (lf 3350935) (lf 15503515783)) (node (lf 1466419) (lf 15101321435) (lf 3244381) (lf 1466419)))) (node (node (node (lf 2483134469) (lf 846777897163571348) (lf 53332622934048) (lf 123155503644696)) (node (lf 1204243) (lf 14295867589) (lf 69826438291535) (lf 1204243)) (node (lf 990895282853200020) (lf 15101206735) (lf 68726792364093) (lf 990895282853200020)) (node (lf 1532077) (lf 6376087635) (lf 3227941) (lf 1532077))) (node (node (lf 2617434119) (lf 16711622825) (lf 129757540286628) (lf 1884262)) (node (lf 10182836929063844724740) (lf 14564253893) (lf 1007667) (lf 10182836929063844724740)) (node (lf 15100813457) (lf 14430134419) (lf 69827176415294) (lf 15100813457)) (node (lf 15906218125) (lf 68725718556749) (lf 3178813) (lf 15906218125))) (node (node (lf 9731907719) (lf 1548349) (lf 9076843046387410583718) (lf 138553498501216)) (node (lf 47830433718291) (lf 5436448837) (lf 17114800375) (lf 47830433718291)) (node (lf 56628003282983) (lf 52232641470535) (lf 141304291885304) (lf 56628003282983)) (node (lf 16040583343) (lf 16980353229) (lf 3211591) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 1564859) (lf 16712016041) (lf 918828891648401540)) (node (lf 972878684850651272) (lf 6375989319) (lf 2056315) (lf 972878684850651272)) (node (lf 468400752277372964) (lf 123709622509721) (lf 3211535) (lf 468400752277372964)) (node (lf 12550840499) (lf 140202833862863) (lf 3211615) (lf 12550840499)))) (node (node (node (lf 4630814725) (lf 12416606375) (lf 141302345441489) (lf 1376296)) (node (lf 3025491222364862709779) (lf 56630687883271) (lf 131407143362735) (lf 3025491222364862709779)) (node (lf 122058542678170) (lf 14027432081) (lf 563017030879117372) (lf 122058542678170)) (node (lf 7315267629) (lf 16846135515) (lf 3211559) (lf 7315267629))) (node (node (lf 13355786375) (lf 1116994424494424216) (lf 61029808365639) (lf 117661971955796)) (node (lf 12147925139) (lf 972891882010476680) (lf 67076786634802) (lf 12147925139)) (node (lf 29140078370853) (lf 51132995510293) (lf 141304358887615) (lf 29140078370853)) (node (lf 7449485359) (lf 123709890978005) (lf 3326269) (lf 7449485359))) (node (node (lf 92918464454789) (lf 1423205656064114732) (lf 7047274537) (lf 139654620758136)) (node (lf 1253401) (lf 7315497029) (lf 17114783975) (lf 1253401)) (node (lf 11745435815) (lf 47834259308566) (lf 3162371) (lf 11745435815)) (node (lf 3288719401) (lf 53332690001999) (lf 3195211) (lf 3288719401))) (node (node (lf 113809185431687) (lf 17114325167) (lf 1639378441399271468) (lf 113809185431687)) (node (lf 155037179535378) (lf 14966989007) (lf 8523833435) (lf 155037179535378)) (node (lf 101716168335497) (lf 136904298930389) (lf 3227927) (lf 101716168335497)) (node (lf 12550824083) (lf 17114587355) (lf 3228003) (lf 12550824083))))) (node (node (node (node (lf 155653) (lf 32988906012708) (lf 1843297) (lf 3252619)) (node (lf 2951623176328392572936) (lf 178125984538628) (lf 138554371571884) (lf 2951623176328392572936)) (node (lf 10805797013) (lf 16040714383) (lf 16980598971) (lf 10805797013)) (node (lf 8560118005452542083208) (lf 136904298930329) (lf 3293467) (lf 8560118005452542083208))) (node (node (lf 11074183301) (lf 135252279705766) (lf 1859683) (lf 126455917625396)) (node (lf 29138736029715) (lf 15503909063) (lf 60480388137040) (lf 29138736029715)) (node (lf 53328528744465) (lf 5704933395) (lf 1153060609606910140) (lf 53328528744465)) (node (lf 12685025453) (lf 1810525) (lf 3162411) (lf 12685025453))) (node (node (lf 22541666164743) (lf 4501284810151336230938) (lf 468430992672604198) (lf 139652204838996)) (node (lf 14295441557) (lf 647245) (lf 2056419) (lf 14295441557)) (node (lf 11611218085) (lf 117112149942421) (lf 9445881521099197104318) (lf 11611218085)) (node (lf 11879702695) (lf 139103322218709) (lf 3350935) (lf 11879702695))) (node (node (lf 10268844169) (lf 139100905971885) (lf 15638257833) (lf 10268844169)) (node (lf 17593863946260) (lf 15906611405) (lf 2023639) (lf 17593863946260)) (node (lf 127004935774343) (lf 1108004270019068102) (lf 3260675) (lf 127004935774343)) (node (lf 11215841098488869093392) (lf 12913153249393756520526) (lf 3178833) (lf 11215841098488869093392)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 53332555735073) (lf 1179664)) (node (lf 7674638256168252850316) (lf 1745093) (lf 7449927727) (lf 7674638256168252850316)) (node (lf 12684845205) (lf 6510223437) (lf 2072701) (lf 12684845205)) (node (lf 483375) (lf 6376104027) (lf 3326241) (lf 483375))) (node (node (lf 1543577607) (lf 12416622745) (lf 129757943185604) (lf 1736788)) (node (lf 46730922074117) (lf 127008023044231) (lf 59380607877168) (lf 46730922074117)) (node (lf 1843361) (lf 14698586323) (lf 2089087) (lf 1843361)) (node (lf 15906218149) (lf 53332555767885) (lf 3309867) (lf 15906218149))) (node (node (lf 9740061023700435124228) (lf 12550824091) (lf 131407143297191) (lf 139652339056726)) (node (lf 14295408773) (lf 1794255) (lf 1859763) (lf 14295408773)) (node (lf 12148056197) (lf 990909030104334484) (lf 141304359002337) (lf 12148056197)) (node (lf 11745419407) (lf 139103053717709) (lf 3293509) (lf 11745419407))) (node (node (lf 9731940485) (lf 174826577149998) (lf 2040041) (lf 9731940485)) (node (lf 828750302635262088) (lf 5436465223) (lf 1153058410315186392) (lf 828750302635262088)) (node (lf 1035923583082487942) (lf 136903762043093) (lf 3178761) (lf 1035923583082487942)) (node (lf 3959857203) (lf 123710025162959) (lf 3277149) (lf 3959857203)))) (node (node (node (lf 4630618117) (lf 828761849185206420) (lf 53332622835744) (lf 126454038577176)) (node (lf 1543675923) (lf 14295801989) (lf 69826438291503) (lf 1543675923)) (node (lf 990895282853150860) (lf 14027448465) (lf 68727664902236) (lf 990895282853150860)) (node (lf 12483674284) (lf 4501428942933745877018) (lf 3260709) (lf 12483674284))) (node (node (lf 4764917767) (lf 16711622809) (lf 129757942939812) (lf 2031736)) (node (lf 10182981059645083369476) (lf 14564253833) (lf 811091) (lf 10182981059645083369476)) (node (lf 10805780625) (lf 14698569875) (lf 69826371108926) (lf 10805780625)) (node (lf 1433647) (lf 12839366271999406669900) (lf 3244349) (lf 1433647))) (node (node (lf 92919001325703) (lf 68723570860085) (lf 9076870068535266164902) (lf 139653010145376)) (node (lf 47830433718279) (lf 6241787981) (lf 16712130791) (lf 47830433718279)) (node (lf 56627600613383) (lf 52232641372183) (lf 141304291885280) (lf 56627600613383)) (node (lf 16040452239) (lf 1826911) (lf 3227975) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 17114325179) (lf 1941613) (lf 1216014783430647814)) (node (lf 972878685320454280) (lf 7449731143) (lf 8523849851) (lf 972878685320454280)) (node (lf 468396903785332744) (lf 16711885015) (lf 3178773) (lf 468396903785332744)) (node (lf 12148170899) (lf 15101321423) (lf 3318163) (lf 12148170899)))) (node (node (node (lf 2508919334607006007301) (lf 12819308711) (lf 9445746397716005191888) (lf 123156577386536)) (node (lf 14161191059) (lf 1468220762757849094) (lf 140203773255855) (lf 14161191059)) (node (lf 999903581619568782) (lf 15101206673) (lf 68726725247036) (lf 999903581619568782)) (node (lf 4094009381) (lf 16846151899) (lf 3227943) (lf 4094009381))) (node (node (lf 11208351879) (lf 4228358203) (lf 56631493189671) (lf 123159530176596)) (node (lf 14295408787) (lf 1044949476048404616) (lf 2056439) (lf 14295408787)) (node (lf 29139809902597) (lf 50583239802948) (lf 140204578824383) (lf 29139809902597)) (node (lf 4228243495) (lf 139103053766869) (lf 3211583) (lf 4228243495))) (node (node (lf 9731907717) (lf 12685107381) (lf 66527500754985) (lf 9731907717)) (node (lf 18143619768341) (lf 5167947789) (lf 17114783959) (lf 18143619768341)) (node (lf 96218610196615) (lf 51682885550102) (lf 3187075) (lf 96218610196615)) (node (lf 3288719377) (lf 69825498701911) (lf 3244363) (lf 3288719377))) (node (node (lf 11745239183) (lf 2089151) (lf 16980484301) (lf 11745239183)) (node (lf 155037179789339) (lf 14966972615) (lf 8523833403) (lf 155037179789339)) (node (lf 128105521160359) (lf 16711885013) (lf 3277079) (lf 128105521160359)) (node (lf 1482805) (lf 14967038159) (lf 3309923) (lf 1482805))))) (node (node (node (node (lf 141838207991812) (lf 32988906012692) (lf 53332690051153) (lf 3187075)) (node (lf 2951695233922430500872) (lf 14295867589) (lf 1957999) (lf 2951695233922430500872)) (node (lf 10805797005) (lf 8781650092566125265038) (lf 17114816731) (lf 10805797005)) (node (lf 8560118009301034123400) (lf 16711884953) (lf 3326235) (lf 8560118009301034123400))) (node (node (lf 13221666949) (lf 135252682408102) (lf 23757373539) (lf 136351522422836)) (node (lf 46730922074131) (lf 14430036103) (lf 60480388137008) (lf 46730922074131)) (node (lf 158336117121040) (lf 6107619411) (lf 1153060609606779068) (lf 158336117121040)) (node (lf 15906250925) (lf 53332555817045) (lf 3195179) (lf 15906250925))) (node (node (lf 22541666164741) (lf 12819341499) (lf 495453140528185382) (lf 123159664394326)) (node (lf 117108257235077) (lf 745549) (lf 2056403) (lf 117108257235077)) (node (lf 12148088997) (lf 990910679573217476) (lf 9445881518900173848766) (lf 12148088997)) (node (lf 12819243183) (lf 15101305045) (lf 3178821) (lf 12819243183))) (node (node (lf 11342585993) (lf 16980091061) (lf 16712016103) (lf 11342585993)) (node (lf 13745371906056) (lf 15906480269) (lf 2039929) (lf 13745371906056)) (node (lf 11745419399) (lf 1108007568621101254) (lf 3293443) (lf 11745419399)) (node (lf 97318524493969) (lf 12913288357932669026382) (lf 3211601) (lf 97318524493969)))) (node (node (node (lf 2483101701) (lf 101716973625493) (lf 53332622934096) (lf 92369177608216)) (node (lf 7674638256168252850312) (lf 14295801989) (lf 8523735119) (lf 7674638256168252850312)) (node (lf 14832279693) (lf 6510223377) (lf 68727732019293) (lf 14832279693)) (node (lf 163831125229612) (lf 6241869907) (lf 3178789) (lf 163831125229612))) (node (node (lf 2617319431) (lf 16711622837) (lf 129757943185572) (lf 1753174)) (node (lf 46732801155093) (lf 1035945575865442438) (lf 1007715) (lf 46732801155093)) (node (lf 10805780625) (lf 14295916691) (lf 69827176546398) (lf 10805780625)) (node (lf 12684992653) (lf 68725987057749) (lf 3326251) (lf 12684992653))) (node (node (lf 84122371432583) (lf 16845856923) (lf 9076870068535266394310) (lf 126458870415456)) (node (lf 14295670933) (lf 14631420108) (lf 1728691) (lf 14295670933)) (node (lf 810742502202318980) (lf 990910679573102740) (lf 141304358969569) (lf 810742502202318980)) (node (lf 16040452263) (lf 14832804045) (lf 3342661) (lf 16040452263))) (node (node (lf 11611021453) (lf 174830805049402) (lf 16712016041) (lf 11611021453)) (node (lf 972865490711117960) (lf 6376005711) (lf 1153058410315186360) (lf 972865490711117960)) (node (lf 1384489) (lf 15101272279) (lf 3227913) (lf 1384489)) (node (lf 3557187603) (lf 140202833862871) (lf 3293533) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 846776247694688404) (lf 53332488618016) (lf 138548666662936)) (node (lf 3422740499) (lf 1630279) (lf 140203773452495) (lf 3422740499)) (node (lf 104464343318670) (lf 123709085573265) (lf 68727664902204) (lf 104464343318670)) (node (lf 3288703013) (lf 14967087323) (lf 3309861) (lf 3288703013))) (node (node (lf 4765048839) (lf 136901614280873) (lf 1892455) (lf 2064508)) (node (lf 10268876947) (lf 14564237449) (lf 811059) (lf 10268876947)) (node (lf 15100813465) (lf 981902380739747986) (lf 141304358985967) (lf 15100813465)) (node (lf 3288719399) (lf 12839492374438441861196) (lf 3277117) (lf 3288719399))) (node (node (lf 10268778631) (lf 68723570810925) (lf 1908841) (lf 138553901154406)) (node (lf 1252013892092182534) (lf 7315529805) (lf 16712130775) (lf 1252013892092182534)) (node (lf 1324083581899038726) (lf 51682885648454) (lf 141304291852512) (lf 1324083581899038726)) (node (lf 1450033) (lf 53332690034775) (lf 3342663) (lf 1450033))) (node (node (lf 9731956871) (lf 17114325179) (lf 8389501005) (lf 9731956871)) (node (lf 7969822190145161560200) (lf 7449862223) (lf 8389615707) (lf 7969822190145161560200)) (node (lf 468400752277372936) (lf 14564384921) (lf 3277077) (lf 468400752277372936)) (node (lf 1532083) (lf 17114603743) (lf 3342687) (lf 1532083)))) (node (node (node (lf 11074084997) (lf 104465954128038) (lf 8302034753247350751392) (lf 1474612)) (node (lf 14161240211) (lf 1468229558850871302) (lf 131407076245678) (lf 14161240211)) (node (lf 122058542678158) (lf 1728595) (lf 141304224653533) (lf 122058542678158)) (node (lf 7315234853) (lf 14967070875) (lf 3260711) (lf 7315234853))) (node (node (lf 13356032135) (lf 8254890043) (lf 61029808136231) (lf 126458065109076)) (node (lf 117110136283283) (lf 1044953874094915720) (lf 2023651) (lf 117110136283283)) (node (lf 1315075283132653572) (lf 50583239802900) (lf 9445881521099734106334) (lf 1315075283132653572)) (node (lf 7449468967) (lf 14832853205) (lf 3244351) (lf 7449468967))) (node (node (lf 10268778629) (lf 139100906021045) (lf 8121032745) (lf 10268778629)) (node (lf 13745439023113) (lf 7315628109) (lf 2089207) (lf 13745439023113)) (node (lf 127005338443943) (lf 9076798002144061571270) (lf 3195139) (lf 127005338443943)) (node (lf 26941055115281) (lf 69825498701903) (lf 3260747) (lf 26941055115281))) (node (node (lf 13892722831) (lf 17114325167) (lf 16980484269) (lf 13892722831)) (node (lf 1269907) (lf 16040714439) (lf 13946306041455445753914) (lf 1269907)) (node (lf 6789194545579406164104) (lf 14564368537) (lf 3326231) (lf 6789194545579406164104)) (node (lf 33538661834773) (lf 17114587351) (lf 3342691) (lf 33538661834773))))) (node (node (node (node (lf 9798992004) (lf 29140413874196) (lf 53332690051105) (lf 3219847)) (node (lf 2951695242168969035784) (lf 1679557) (lf 8523735143) (lf 2951695242168969035784)) (node (lf 12684894363) (lf 1712209) (lf 17114816699) (lf 12684894363)) (node (lf 8560118009301034107016) (lf 9150593986187843240088) (lf 3178785) (lf 8560118009301034107016))) (node (node (lf 13221798021) (lf 135252682358950) (lf 1892579) (lf 138550545711156)) (node (lf 46732801122323) (lf 15503777927) (lf 60480387940400) (lf 46732801122323)) (node (lf 1319065) (lf 5839151123) (lf 1139548160517701820) (lf 1319065)) (node (lf 12684992677) (lf 68725987057755) (lf 3244331) (lf 12684992677))) (node (node (lf 22541666230281) (lf 12819325107) (lf 128108608413863) (lf 126458199326806)) (node (lf 117110136316053) (lf 745551) (lf 2056371) (lf 117110136316053)) (node (lf 11342749829) (lf 990910679573217428) (lf 9408965512754617893054) (lf 11342749829)) (node (lf 16040468655) (lf 15101305037) (lf 3227973) (lf 16040468655))) (node (node (lf 11342651529) (lf 16980091053) (lf 136904835915945) (lf 11342651529)) (node (lf 17593863946248) (lf 8707854109071898083468) (lf 141303956185273) (lf 17593863946248)) (node (lf 15503581351) (lf 1108007568553951430) (lf 3326211) (lf 15503581351)) (node (lf 97318457409704) (lf 123710025195735) (lf 3178845) (lf 97318457409704)))) (node (node (node (lf 4630585349) (lf 846777897163571364) (lf 436900847076114464) (lf 1245208)) (node (lf 7674638256168252833928) (lf 1613957) (lf 8523735087) (lf 7674638256168252833928)) (node (lf 990879889287708812) (lf 12396644407632502292496) (lf 68727731888189) (lf 990879889287708812)) (node (lf 1433773) (lf 8255152219) (lf 3195173) (lf 1433773))) (node (node (lf 4764803079) (lf 12416524441) (lf 127558517031076) (lf 1835104)) (node (lf 46732801122309) (lf 14027382981) (lf 1007699) (lf 46732801122309)) (node (lf 15100813465) (lf 14698602707) (lf 69827176546366) (lf 15100813465)) (node (lf 15906349229) (lf 68725987057741) (lf 3178801) (lf 15906349229))) (node (node (lf 92918464454791) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 136354475212896)) (node (lf 117110136283269) (lf 1679437) (lf 1126035161941164210) (lf 117110136283269)) (node (lf 1368103) (lf 1761367) (lf 141304224751841) (lf 1368103)) (node (lf 12819226767) (lf 16980353237) (lf 3162439) (lf 12819226767))) (node (node (lf 13758505101) (lf 174830805049390) (lf 1908905) (lf 13758505101)) (node (lf 972878685320454292) (lf 7449747535) (lf 1121531562716496056) (lf 972878685320454292)) (node (lf 26940786647049) (lf 136904298930391) (lf 3260685) (lf 26940786647049)) (node (lf 1482931) (lf 15101321431) (lf 3342685) (lf 1482931)))) (node (node (node (lf 4630683653) (lf 846777897163456660) (lf 141302345490649) (lf 139648178307096)) (node (lf 5570224147) (lf 56630687948871) (lf 140203773452463) (lf 5570224147)) (node (lf 122056529363086) (lf 15101206733) (lf 68727664771132) (lf 122056529363086)) (node (lf 4094042157) (lf 14832853203) (lf 3326245) (lf 4094042157))) (node (node (lf 11208302727) (lf 136901614182553) (lf 61029942616135) (lf 2080894)) (node (lf 117108257235091) (lf 1044953874766020804) (lf 679987) (lf 117108257235091)) (node (lf 1351717) (lf 1744981) (lf 141304358887647) (lf 1351717)) (node (lf 4228259887) (lf 12839492372788973043788) (lf 3309885) (lf 4228259887))) (node (node (lf 11342520455) (lf 1423171021246464044) (lf 8121032807) (lf 139653412798566)) (node (lf 1252047976952643590) (lf 6241755205) (lf 2040055) (lf 1252047976952643590)) (node (lf 1324114368627269638) (lf 51682885648406) (lf 141304157634784) (lf 1324114368627269638)) (node (lf 26941189333009) (lf 69825498701915) (lf 3162443) (lf 26941189333009))) (node (node (lf 96216999387271) (lf 1564847) (lf 8389500973) (lf 96216999387271)) (node (lf 155035032051730) (lf 6375989263) (lf 8389615675) (lf 155035032051730)) (node (lf 468400752277356552) (lf 15101272277) (lf 3211543) (lf 468400752277356552)) (node (lf 1466515) (lf 14967070935) (lf 3162467) (lf 1466515)))) (node (node (node (lf 13221568645) (lf 1107989974287270054) (lf 9445746397716005191840) (lf 116560312827956)) (node (lf 945853788618653843) (lf 14430101703) (lf 139654017433774) (lf 945853788618653843)) (node (lf 122058542629006) (lf 5839167571) (lf 141304224653501) (lf 122058542629006)) (node (lf 7315365933) (lf 14698569883) (lf 3309863) (lf 7315365933))) (node (node (lf 891803995215036551) (lf 4228341811) (lf 495453140528414790) (lf 136353669906516)) (node (lf 10268876933) (lf 1044953874766020744) (lf 2023635) (lf 10268876933)) (node (lf 1315079681447600132) (lf 46734747664404) (lf 9445881521099734106302) (lf 1315079681447600132)) (node (lf 4228243471) (lf 16980353243) (lf 3277119) (lf 4228243471))) (node (node (lf 11342520453) (lf 16980091067) (lf 16712016103) (lf 11342520453)) (node (lf 18143619768329) (lf 15906513101) (lf 16577781975) (lf 18143619768329)) (node (lf 11342766215) (lf 999917878962176198) (lf 3227907) (lf 11342766215)) (node (lf 3288703017) (lf 69825364451415) (lf 3293515) (lf 3288703017))) (node (node (lf 13892968591) (lf 1613893) (lf 15906480301) (lf 13892968591)) (node (lf 1532059) (lf 13893165199) (lf 17114833147) (lf 1532059)) (node (lf 8560118009301034123428) (lf 16711950553) (lf 3244315) (lf 8560118009301034123428)) (node (lf 29140480991253) (lf 17114587343) (lf 3309933) (lf 29140480991253))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196e14b83d906a9 0x89232ec3cf0a4d 0x38a10ec21d0982 0x7bc1104225815a) (w 0x198627985308cbf 0x14c2331c31f06ad 0x2b41024665895e 0x19a60e980808ccf)) (q (w 0x19ae26084cb089d 0x19b61f983e90599 0xd1c01280bb000d 0x13141a3466f868a) (w 0x19ce27f85208ce3 0xd9233ac31f0679 0xa7c1afc35f097e 0x18042ce436587d6))) (q (q (w 0x18cc11b861887d7 0x19de2a7862e8b3b 0x4bc07946798c6a 0x18941bd861e8cf7) (w 0x18dc2a486348cfb 0x1a0630385d88cff 0x12a2341c54909d5 0x4bc317468588ae)) (q (w 0x1a26152803e8d0f 0x872345c67f0c65 0x9ec110468d84f6 0x11bc30c468f89ba) (w 0x1a4e1be862a8d23 0x183c34ac22f0c31 0x137c0b084508d2f 0x18b430c86310546)))) (q (q (q (w 0x1a6e15184508d33 0x186434c84690c61 0x1a7634786368d33 0x183a34fc2a306c5) (w 0x12bc296459d8b3a 0xd12351c3550d43 0xe0431746a5850a 0x1aa627f85228d4f)) (q (w 0xd7a355c1ef0d1d 0x49c07946ad854a 0x1ac62bb80d48d5f 0x177a08bc127022d) (w 0x63416485ab0be6 0x11c623884ee8d67 0x16b235ac2a5000d 0x8822d6c18d0ad2))) (q (q (w 0x57c10e46b789ba 0x1aee13285248d73 0xd1a2bcc6030af1 0xf3416646bd879e) (w 0x15a42be46bf877a 0x1b060d081928afb 0xd8a361c31f067d 0x138422946c5854a)) (q (w 0x1b1e132821088a7 0xd2a139c2730325 0x5141458215099a 0x13442a484ec8d93) (w 0x1b3611a84ec8d97 0x88a367c4f90a61 0xb32368c4bf099a 0x12dc19f46d3877e))))) (q (q (q (q (w 0x16ae2d5818c8dab 0x1b1a36bc27b0239 0x1afc33746c783de 0xe661cc84ce8cdf) (w 0xf3414280cb0699 0xcac19682cd000e 0xa2c1a442858cde 0x1b6603180ec8cdf)) (q (w 0x10aa36dc4f30a2d 0xe7420046dd85be 0xe7608e811505f6 0x1a200c28b085d) (w 0x12dc10246df8196 0xa841bd82848dc3 0xf2c3524285807a 0x14f627f853c8d4b))) (q (q (w 0x169c371c6030abd 0x6ac24146e5800a 0x64a373c42b085e 0x176a131c25d04c6) (w 0x1b8e16480050dc6 0x84a374c2930dcd 0xf6c1aa421383de 0x1bb608083a08dd7)) (q (w 0xe8608083bf0741 0x64a377c47b0855 0x1b4a12fc25f04ce 0x15a42b346d387a2) (w 0x15a60f9809e8acf 0x133a378c0b9000d 0x16c16046f383ea 0x156c2e282828deb)))) (q (q (q (w 0x1be616485d70def 0x144a37dc1f50325 0x12040c946fd89e6 0x14942808503059a) (w 0x1bfe369825f0a52 0x1c0605684b7040d 0x64a381c37b09d5 0xc3420947058a0e)) (q (w 0x15842af80048e0f 0x81c25b833c8abf 0x1c2607f81188ac3 0x39a385c31f0dd5) (w 0xb64289470d808e 0x1c4601186f08e1f 0x1c4e0b386fb0441 0x64a38ac1ef041d))) (q (q (w 0x1b940c6415d82ba 0x1c5e0a487148dcb 0x8122b0c0ad0ac1 0x169c0c647198962) (w 0xcf425785128b4f 0x176e2ed82c88e37 0x96e130825b0325 0x1c7635d84c70429)) (q (w 0x1c7e28283f90dd9 0x81a390c6d5040d 0x8b438a4723815a 0x1c9e23e85268e4b) (w 0x10b2394c22d0cbd 0x9fc19f472b88fa 0x156c2ac80048e5b 0x1c9438882108ab7)))))) (q (q (q (q (q (w 0x1c460f7822d04b6 0x156600286f70ab1 0x1bde18f86eb0cfd 0x1cbe1d680ad0ce9) (w 0x1cc60f7822d0d1d 0xf40b387110c39 0x183c151862d0e5e 0x142c37b47118c6a)) (q (w 0xa5438882a30c5a 0x1cce2dd826a8def 0xd6239ac1010599 0x13fc29f4737863e) (w 0xa840b386fe8e73 0x10aa37bc7110dee 0x1bdc31546ff850e 0x1c461bd84ee8def))) (q (q (w 0x47a39dc293085d 0x9ec2a3473d820e 0x1d0607e81108e7f 0x145a142c2850ded) (w 0xd3237bc2050962 0xa2c1a247438526 0xcb40fb84ce8e8b 0x2ec07e809e8e8f)) (q (w 0x151a3a4c32d03ee 0x58430c474b84ea 0x8cc1c284ee8e9b 0xa162698447050a) (w 0x92e126824b099d 0x93623b82550a29 0x1a0616486810be1 0x202283c5070e95)))) (q (q (q (w 0x19c07a40818396 0x1d2e11984ee81eb 0x13aa3a7c30d0829 0x11fc215475186fe) (w 0xbec27582cd0562 0x14fc2a285050e0a 0x111c26981670436 0x134c276844b0892)) (q (w 0x1d4432942fb888e 0xa1422384d305f6 0x46417f873485f7 0x53229fc66d023a) (w 0x10ac217801d08fe 0xdfc18b82870582 0x1d4e05686c28e6b 0x1b9c13f828b0c86))) (q (q (w 0x111c151864b0e6a 0x194c2a781fb0892 0x1cd60b082fb050a 0x1cd430b83830e95) (w 0xa14329844709a6 0x18a411684ee8707 0xdfc26984470706 0x1bfa1c1c2850ca6)) (q (w 0x64c28282cd08fe 0x111c26985070a8e 0xa841c1844b0892 0x74160450782ce) (w 0x11fc389814d09d2 0xa1c217842b05be 0x111c26983f9059a 0x141c150816d0892))))) (q (q (q (q (w 0xe0c13d82fb0706 0x186a223c3830e62 0x1534142844702c2 0x13ba17dc2fb0706) (w 0x111e1bf838388d6 0xd64224c4b3087d 0x13a603d808c88ff 0x1142283c4870a59)) (q (w 0x18a6269845f084e 0xd7237fc4970325 0x127a398c32f07ce 0x124c359473585fa) (w 0x109c22744938922 0x108618b84208eab 0x13ba3abc4f30a59 0x87a3acc4d308be))) (q (q (w 0x3fc127475b82ce 0x1d7e243863c8ebb 0x1142360c1c50d81 0x132c10747618072) (w 0x1d9626c84508ec7 0xd7a2b3c5670009 0x1ec08e476787da 0x9ce13c82728ed3)) (q (w 0x7bc32f81c90445 0x1dae270865e8393 0x1db60a782690439 0x79a3b7c4870949) (w 0x1f418241e78342 0x1dc61e18346860b 0x14ba3b9c1e10c15 0x11d437c477589e6)))) (q (q (q (w 0x150c25d85448eef 0x151618186688a87 0xd92040c03b0101 0x135c394436586da) (w 0x1ca611586aa8cd3 0x14fa389c4e10e25 0x1594002453f8256 0x15762ae80048acb)) (q (w 0x632002c5630009 0x16940c645638b46 0x6362d4818c8b47 0xb222d2c5d70591) (w 0x177416445a98bb2 0x17662ef82c88baf 0x1092164c5e10591 0x17f421245dd8bf2))) (q (q (w 0x17862fd84248bbf 0x13f2212c5f70849 0x18142e744fd8c12 0x158e30285628b9f) (w 0x10922d2c6050b49 0x181c2c744258c0a 0x1576303855c8b1f 0x16a22d1c6070b45)) (q (w 0x180c2b645a98c0e 0x164630185908adb 0x171a2cdc6030b35 0x180c2e945c78c06) (w 0x177630185dc8ba7 0x17222c9c6010b25 0x18042b745c98c02 0x1630080048adf))))))) (q (q (q (q (q (q (w 0x175a0c6c6010319 0x17cc2c145d78c02 0x172e2f985ca8b07 0x15922f6c5f30bd9) (w 0x17cc2ec45658be6 0x17062e185c08bb3 0x16122cbc5c30b2d 0x170c2d045858b86)) (q (w 0x16e62e185b88b43 0x8722c5c5c30b15 0x12d410345c38e26 0x17de14680068be7) (w 0x7ac37245f9865a 0x824102813b03da 0x17f627084508bf7 0x6bc292460182c2))) (q (q (w 0x181613986b68c07 0x181e0f0804702ed 0x1b92304c6d50409 0x150236ac15102a6) (w 0xf5c367471389fe 0xc2418582c88d9f 0x1dee26283628ef3 0xe823bec1f10eb9)) (q (w 0xe8628083f7065e 0x3f40f98331013d 0x142bd41f38172 0x17fc23c477f81ae) (w 0xe9419d47818bb2 0xe941eb84108f07 0x9b40c5826e8f0b 0x9be24284a884db)))) (q (q (q (w 0x182a2bac0050ae9 0xb8c29247878252 0xfec1fb82cc8f13 0x1ac02d808e8f17) (w 0x1e3e1d1833c8f1b 0x17062e084fb04d5 0xd7a3c8c30b0829 0x13dc28b479387f6)) (q (w 0x1e5e26d85468f2b 0x1e6624581510881 0x1e6e0db81b90a5d 0x6de0db81b90a65) (w 0x178a3cec1ef0429 0xda41b045e38b4a 0x9ec389479f8652 0x2ce2ba80b28e27))) (q (q (w 0x3a22bac0330885 0x10fa3d0c0450156 0x15d23d1c2f105ea 0xa8c22645758062) (w 0x1e9e23985208f4b 0x89a3d4c027000d 0xda434f47ab82ce 0x9a4298469f8652)) (q (w 0x1ebe27d852e8f5b 0xd823d8c2650f39 0x138c36247b389c6 0x1ed60a781728d8b) (w 0x149a3dbc3210675 0x121429647b98a06 0x1ef6035808a8f77 0x1efe1ee83d70bb1))))) (q (q (q (q (w 0x1f061ee83d70bb5 0x1aa23c1c3210f05 0xa7c16647c38a92 0x1f1e05e80068f8b) (w 0xd723e4c2890581 0xada14fc29f07f6 0xd223e5c2bf003e 0x94428d47cd817a)) (q (w 0x1e263c487c28f9f 0x16c14483190571 0x1f0e19880068513 0x1d6a137c26f0a85) (w 0x33410a475b84ee 0x1e8e3d184128fa3 0x17fa3e9c0350535 0x10fa2ffc2830b96))) (q (q (w 0x1e8c3eac2ef05d6 0x1d403580068f47 0x1a047c08d011e 0x113a02cc04f00b2) (w 0x1344295844d05f6 0x1f5e243875685f7 0xd32086c10d0111 0x11cc21947d98786)) (q (w 0x1d8601b87608fb7 0x1a1b1c6d106c5 0x121c29946d180aa 0x15162a285468fbb) (w 0x151225ec4bd085d 0x10a41a54545898e 0x1134142844e8fbf 0x117c213842a850b)))) (q (q (q (w 0x1f8e145834c8fc3 0x5a431447e586f6 0x117c21382848fcf 0x2b419e47e989a6) (w 0x1fb6246852c8fd7 0x13ba3f7c3290689 0xddc3a247f186e6 0x1fce1bb87e28e8b)) (q (w 0x1bc23fac2610e2d 0xe4419e46f18192 0x109c26743918716 0xd1401283468fef) (w 0x1fe623584ea804b 0x1d0a3fdc1d30239 0xa2c1a547438196 0x1ffe150844c8ffb))) (q (q (w 0x85a400c4d9092a 0xdf40764217828a 0x20161ba80ec9007 0x1e92403c3110839) (w 0xaf23d2c42709be 0x164409e48098546 0x202e14584328b23 0x1b6211bc23708e1)) (q (w 0x18407546d9825a 0x117c2754061825a 0x20361e0834c825b 0x8da096c4d30259) (w 0xda43524237870a 0x48c383480f8652 0xaa615483668e0f 0x1d92408c4c50a49)))))) (q (q (q (q (q (w 0x58e153842702c6 0x1ab61f7836d0d59 0x10723b2c3c50fe5 0x121c3ba4813862e) (w 0x31e06387e2902b 0x120a3f1c32d068d 0xcb433741b18362 0x2066213842e902f)) (q (w 0x107240dc3f30839 0x134c3fb481d8256 0x31e1be80c68fef 0xd823f7c28b0fdd) (w 0xd821fbc32f07ee 0x2dc40b432f865e 0x205e13d8226816f 0x1cfa40fc4e3044d))) (q (q (w 0x208627f873f89ba 0x19ca411c3c30689 0x88a412c3c30a96 0x11ac3a5482782c2) (w 0x1d2a414c38509ae 0x19c079474b89ae 0x20b62cd81569057 0x205a417c1a90299)) (q (w 0x514109481789ba 0x9d43be48318452 0xd8415587c284eb 0x1a3bec4df06be) (w 0x127a3e1c0b5017e 0x7c41074833838e 0x138410f41f1828a 0x1a7e26f869e906b)))) (q (q (q (w 0x532379c4e10de5 0x6f40aa4027804e 0x180241bc43f0886 0xc4c1824839884e) (w 0x64c12f87b8860b 0x29c05785668f73 0xc4418b82cc9077 0x20f61228192862f)) (q (w 0x20e241fc2550a2d 0xc0c24e483988c6 0xf6c331484183a6 0x211613f84329087) (w 0xd5a3aac1670ea9 0x11c07446a18d42 0x212623684ec908f 0x212e19483690cdd))) (q (q (w 0xd9a426c3a30819 0x141a427c547098a 0xf6c283485187a6 0xf6c296485389e6) (w 0x49c075485589e6 0x21661d6867490af 0x128a029c05301d5 0xb7c160485b890a)) (q (w 0x135c11884ee90bb 0x3d61c080f490bf 0x19c0754861845e 0x1e461d5879090c7) (w 0x96414185c90b69 0x135c118884890cb 0x13fc1e785249093 0x7960f284e890cf))))) (q (q (q (q (w 0x472274c2d3076d 0x1d5203bc07704ee 0x7d43ae475589c2 0x6c617281b08ebb) (w 0x2da172c3690fdd 0x134c14240b786fa 0x1d6e270875a850b 0xd8a029c22f00a5)) (q (w 0x13fc3c4436389c6 0x23e094808e8f13 0xb223c4c5490f11 0x1f7a3f7c3a50756) (w 0x1494294871d098a 0x1f7e0668265079e 0x13b626b823109d9 0xd5a389c4dd0e25))) (q (q (w 0xa5c371486981a2 0x198c1aa80d110d7 0x16a42f883e490db 0x33e06787c690df) (w 0x1f1e16483a90675 0xcea438c5670ab2 0x2c2439c3b10e1e 0x4fa058c55b0ae6)) (q (w 0x152429e4573832a 0x6d40de84a88a7b 0x1fb625787ec90eb 0x128c25481990f01) (w 0x73c0d6883c8333 0x46408b810f0222 0x137c1518730821f 0x13e41ef852c822f)))) (q (q (q (w 0x73e2ea829c835b 0x1cc61ef83e10d65 0x1c4a333c1eb0ccd 0x13241a5483d8a96) (w 0x104c169841090ef 0x21ee2eb85ea90f3 0x118c22744e989d2 0x21fe213816110fb)) (q (w 0x12c2b5c55b0ad5 0x4f42b285949103 0x169c2cd81549107 0x14f6268853c910b) (w 0x1eca443c4b50881 0x130443e47b38662 0x179c1d9487d8996 0x5444148898b4a))) (q (q (w 0x1ac2441c203040a 0x8a438a46b18aba 0x2c604980b08e2b 0x88437dc1590df5) (w 0x222e11884d7043a 0x181610e86fb0c09 0x209a37dc2730a8d 0xdf41a6482789c2)) (q (w 0x21fa062c28d018a 0xeb419e488d89c2 0x22461ed8660911f 0xa72449c4630859) (w 0x176a44ac5db0ba6 0x178c18748978bba 0x11de23b86b28bc7 0x211244cc30d0951)))))))) (q (q (q (q (q (q (q (w 0x159c0e74845826e 0x10b4013842a839f 0x227619384b89137 0x3ba44fc0bf01d5) (w 0xfa077c0c10456 0x228e02888a180ea 0x122452c13b02ed 0x130410740498ad6)) (q (w 0x15ae05386b0841f 0x1452453c48b0d65 0x138c3cf48a989e6 0x22b60f582029157) (w 0x12461ee84910a59 0x1822457c43d02e5 0x1fb41aa4609815a 0x3840bb48b185d6))) (q (q (w 0x1cce2d187329167 0x5d2187c047061d 0xf3c17248b58376 0x104c1d38778916f) (w 0x34c2b348b98822 0x94c28a48bb81a2 0x22fe35988bd89ee 0x23062eb85eb0769)) (q (w 0x230207cc0f90485 0xb4c255424385ae 0x231616984a29187 0x128a463c4750a26) (w 0x1112464c77908ea 0xc7c43948cb890e 0x233e0a78444919b 0x141c468c4ad0881)))) (q (q (q (w 0x16c412c48d3890e 0x70422048d58ac6 0x34c07248d78376 0xd40ba48d98086) (w 0x237614e802f11b7 0x237e17a82ed0951 0xd54470c0330161 0x20f2471c31f0cc6)) (q (w 0xbc41ac483d87ea 0x159c14c835891cb 0x11d425548e79176 0xa0c1c587b691d3) (w 0x5aa3dbc5cd0592 0x9ec08e803b0396 0x1f1a01dc12b102e 0x12e20e5c5cd0506))) (q (q (w 0xfd401d47c7871e 0x23ae17987568077 0x22ec1c885ef0769 0xcfc16b835906aa) (w 0xed2476c31f067a 0x6ec0b848ef858e 0xd6402188da91e3 0x145a479c8bb0ace)) (q (w 0x18da47ac3a909ea 0x1ed440b48f78a62 0x1e7431b81ef026e 0x18bc41e86368f3b) (w 0x5dc0da81568f6b 0xbc42d248f982e6 0xe441da88ed0bce 0xc7c19e833f05ae))))) (q (q (q (q (w 0x38c45d87ee8b4b 0xc7c19e840707b2 0x23b601a81728bcf 0x23ee069804306b2) (w 0x23f628581ad1181 0x23fe0038051011d 0x1fbc29685c10a65 0x10f440b863711fa)) (q (w 0x640b9814f02a2 0x34414b8559001e 0xcfc16b835501a6 0x2406331831f067a) (w 0x34c481c0d10ab1 0x1142483c2d7120b 0x640b98461029e 0x13842138907001e))) (q (q (w 0xc7c1aa82950c62 0x24240f789009213 0x198c18f833d067e 0x149c278852c9203) (w 0x24043ab86349217 0x53c21e88170c6e 0x1564007801902e6 0x34c06881ef1212)) (q (w 0xcfc16b83550cc6 0x205a480c31f067a 0x231447e490983de 0xe8c3f7890b08e6) (w 0x44407e88fe918b 0x182c3c383c90636 0xb6c20780830c5e 0x231419d855905a2)))) (q (q (q (w 0x10f414b81d500e6 0x5cc47c817702a2 0x99409b814b0f3a 0x15742cc85710f62) (w 0x18da039c31f06aa 0x103c37e862f0076 0xec419d82d105b2 0xd5421a829710e2)) (q (w 0x6240ab4083863e 0x23e42b9813f02ea 0x7bc0418634827f 0x15942ca813f00e6) (w 0x22ec0fd855d0b32 0x28405580db01ba 0x198c06980d11202 0x162c0f0812480e7))) (q (q (w 0xec31b83e10592 0x10d4203862f03de 0x1e84007801902ee 0xe4446c82d71206) (w 0x1cc18f833d067e 0x20e48486368077 0x23e42cc85a907c2 0x640b9814f0076)) (q (w 0xcf416b8903001e 0xcfc039839111b2 0x11437c403b863e 0xec1ac80e505e2) (w 0xcf419f839105ae 0x20a01dc073063e 0xbd41f08445029e 0x165409f85670f6e)))))) (q (q (q (q (q (w 0x2942ae85990aca 0x3740fd80d30156 0x1dc038408386a6 0x3f407f80070326) (w 0x1ec408880210352 0x18d409582650226 0xec41d580718c5e 0xf4c1d18083059e)) (q (w 0x1de01d80a100e6 0x18bc03883c90c69 0xf94041c6fd00e3 0x15742f880a107a6) (w 0xb4416c841501a6 0x241416182c5059e 0x1cc18f80770676 0xec06d80a50156))) (q (q (w 0x159c2b988fa80ef 0x1c206ec59711e6 0xf4c16482cf0762 0x2ac05280dd0142) (w 0x1dc1ac82f103f6 0xec039838b063e 0x1cc1ac82f10fde 0x2ac052807701ba)) (q (w 0x1c618f81fb0076 0xb2416782d90105 0x1eda041c3d307be 0x28404183e5058a) (w 0x17d4039835905e2 0x2ac052807701ba 0x1c419d81fb0076 0x216c2a34083863e)))) (q (q (q (w 0x5da088c4dd09fe 0x13dc12b819b032e 0x44431a88730a36 0xb6416883d303f6) (w 0x38420a41118676 0x23ec2b988dc827f 0x16d42ad85930532 0x55e06e85d50b62)) (q (w 0x4fc0ab827b0221 0xbc431b82c905a2 0x29403b80dd06b2 0xcec0fd803b0156) (w 0xf541ed831f00e2 0x156201dc08300e6 0x3c2ac407185ae 0xbc400786f880e7))) (q (q (w 0x3a203bc35901ca 0xcf42f38407001e 0x1da041c31f067e 0xcfc16b86630722) (w 0x186206ec31f067a 0x1444104403b8076 0xcfc48386628223 0x14ca09fc31f067a)) (q (w 0x9a447b4157887a 0x1c8c10e868d0962 0x640b9814f0c3a 0xc7c19f813f001e) (w 0x4fc056861c827f 0x139406c803b0472 0x23644818076827f 0xcf419f82d70722))))) (q (q (q (q (w 0xb2203bc13f063e 0xf7c1f084f3119a 0x103e01d861c85b7 0x1a7203bc077015a) (w 0x10d606c82390e62 0xbd42cc843f11f1 0x5dc0da86b30b46 0x65c21a455d82e6)) (q (w 0x1c8c10481e903d6 0x5cc0bb81b5081e 0xcf419f82d70032 0x4fc03b80ab008a) (w 0xee272803b063e 0x9f439c40778c32 0x3ba09fc4d9092e 0x12e2077c6a7025e))) (q (q (w 0xe3c0d6829d0872 0x173c2f483b5058e 0xa0c04a85c50b8e 0xd5401982d70ab2) (w 0x225204ac663063e 0x1be40078019115e 0xa761d4875705e6 0x306060822b0d8d)) (q (w 0x9a427081570c61 0x8ac0f7821d0446 0xc7c1aa861d029e 0x3c00c815782e6) (w 0xcc16b829d012a 0x256331831f06aa 0x187414ec7290c6d 0xc7c19e833f012a)))) (q (q (q (w 0xa0a04ac0770c1e 0x18d2163c5950b96 0x54435940c18182 0x20b42d3438f852e) (w 0xeb4060861c881f 0xcf404a80770c1e 0x1db43ee4095863e 0x304307443591a6)) (q (w 0x15c60b484508183 0x12ec27887ad0441 0x2c00a81568ae7 0xc7c1aa80330162) (w 0x1dc04a860f0cc6 0x2c00a81768163 0x1d4026803e82af 0x53c00381e10c16))) (q (q (w 0x55c087817301fa 0x238c004800b002a 0x183c31b812f07ea 0xa541d180a10c5e) (w 0x1dc058831f06aa 0x1ac2005c1fb012a 0x198c18f83550066 0xfe0eb85a6802b)) (q (w 0xcec1aa801711c1 0x25403b831f0cc6 0x2e00581fb002f 0x18720abc0af0ad5) (w 0x65c104400b8016 0x118421741d78272 0x1be22b5c27f084e 0x164e14b8487035a))))))) (q (q (q (q (q (q (w 0x4dc2c9856b0c61 0xd5400a81ed040e 0xc7c19e833f05ae 0x164e28388f88ad7) (w 0x65c0da85a70b36 0x5dc0b984b103d6 0x4ec00782070412 0xd54019833f0ad6)) (q (w 0x2c0ab8663063e 0xc7c1aa803300ee 0x2bc358456b8cc6 0x2bc00a45978066) (w 0x1d5c12c4599814e 0x166c2d888f9087a 0x6d40eb85a70ac6 0x8240b9817703d6))) (q (q (w 0xcc09d800f040e 0xc7c19f866306aa 0x306060861c887b 0x169c1c7859b11f1) (w 0x196c37c438f82e6 0x13ec11d85308b6b 0x7b410288650b9f 0xcfc09d8139002a)) (q (w 0xc7c19e83ad0756 0x7b421e80148bcf 0xcc0ab85e7040e 0x2c4331831f06aa) (w 0x156200ac56b00ee 0x10f616b80b18276 0x1c619e8071067d 0x198c18f83550066)))) (q (q (q (w 0x16c41d482588ad7 0x75c0da8563071e 0x15ac007817302ee 0x10f4103820903d6) (w 0xcc19e833f05ae 0x10f6331831f06aa 0xed42f585c90505 0xa5c21243b585ae)) (q (w 0x12e414186f90b8a 0xed616b83b50a1e 0xea42b5c7b50c69 0x7b4102831f076a) (w 0xcf419f843d0006 0x5404a831f06aa 0x25626e8226802b 0x10f60ef81d90b4d))) (q (q (w 0x16c61d883a90bb5 0xfa2f3c2730129 0xf24317403f83ba 0x6d4024817283bb) (w 0xfe2af85a7007e 0x23ba024c2531159 0x24c2cb45e98586 0x1b5401f81708b2f)) (q (w 0x12e421d8170807f 0x95412c84fd032e 0xfe2af85b3007e 0x16620b8c59706a9) (w 0x2e005801500ee 0xcec00ac2d90a35 0x10ee2af85b110e2 0x229227ec4b10a25))))) (q (q (q (q (w 0x17822cbc55900e6 0x96411e84b90b6a 0x17342e581390b72 0x7b41418205040e) (w 0x6d41c7423d8006 0x75c103817303d6 0x156403985970276 0xd540198339047a)) (q (w 0xeac1d28663063e 0x75c2cc833e83af 0xb4420641d7863e 0xcec04980af0ab2) (w 0xd5401981d7067a 0x1dc0058663063e 0xbac16881ca8127 0xcec20680af1076))) (q (q (w 0xcc04983ad067a 0x2c18f866306aa 0x24c03b80c08127 0x5a005c00b075a) (w 0x23b2005c00b0126 0xac0b94017805e 0x5e00b83590062 0x24e46082dd1185)) (q (w 0x194a060c83d0c2d 0x8441741cb8e26 0x149c08984c30862 0x237c1c580928043) (w 0x18dc2a5862e8127 0xf4c410863683af 0x101431a8199090a 0xf44010423d8756)))) (q (q (q (w 0x97c0c982cd08fa 0x40407f81d30606 0x183c0938119023a 0x18dc38988210a72) (w 0x28413f863507a6 0xf5411e833d0676 0x1dc18f856b07b2 0xcfa010c1fb0016)) (q (w 0xf8418f833d0486 0x8400583db07be 0xf841ef86f881ff 0x201a175c0af047b) (w 0xbac16782cd0d4e 0xf6c317812f07a6 0x1ef4026800685d7 0x182c18a807d011e))) (q (q (w 0xb3c0ea81e1059a 0xbac19d88c10126 0x4bc087810101fa 0xc7c317860f03ba) (w 0xf841ef83db07a6 0x2c03b80ff0142 0x1562010c6350042 0x124c222404d83da)) (q (w 0x17742f8815107ca 0x23e2ed85a90d66 0x1112049c5cd0505 0xa0c2e2842502a2) (w 0x23c17a80930b5a 0x94c28783b50972 0x13410382050272 0xe4419e83b1075a)))))) (q (q (q (q (q (w 0x10f2026c31f067e 0xc40ba82830b8e 0x1be417883590056 0x172c2f0408f83d6) (w 0xbd401884450506 0xed437c84b906b2 0x13404782050a1e 0xe4419e83b1075a)) (q (w 0x1572026c31f067e 0x7ac12a81b5071e 0x8240b98177096a 0x409d800f040e) (w 0xcfc1c883b1009a 0x1562026c31f067a 0x12c419c851905b2 0xc7c0ff801703fa))) (q (q (w 0x2392047c0a7015e 0x5c2af85b10d62 0x24e05380af063e 0xc7c0ff808f0676) (w 0xfc0e7408f809a 0x10ec1ac820104a6 0xa0c16182c50d62 0x2bc41d85cd05b6)) (q (w 0x13418f808f014e 0x12e427b843c807f 0xa0c2e285c7084a 0xac0188175088a) (w 0x21bc17882f506b2 0x23d400a831f015e 0xfc00b82010db6 0x13418f808f0672)))) (q (q (q (w 0x5603b800b0042 0xf5428d82d90df1 0x5c100801507b2 0x1340578339007e) (w 0xc7c03b800b0042 0xbc406a8358802b 0x20ec00282c90af6 0x1605380af063e)) (q (w 0x17740a982991195 0x17c41f284f30972 0xeb418f85b10b52 0x3e200bc3b10716) (w 0x16f42bf85a704da 0x76428684b90bba 0xc40ba84450946 0xbd41f083590056))) (q (q (w 0x1400b82f105da 0xec404981390402 0x23c00a833b0716 0x2c03b804d014e) (w 0xa0a002c31f0042 0x75c0e540158586 0xf4c1ec83e10ca2 0x187414e860e802f)) (q (w 0xfe23e814c8043 0xf6c002803b0041 0x18ba005c16d0016 0xec30e860f01de) (w 0x16005816d000a 0x2e0de81bb0ee9 0x8600280770c19 0xee30e87eb0c1d))))) (q (q (q (q (w 0x852026c7db0949 0x10cc26584730f9e 0xcec13f8691085e 0x18640a286350142) (w 0x19d418f803b000a 0x23e13d860480ef 0x9ec34784c70a81 0x100c2ab869709ba)) (q (w 0x36400283d309ca 0x1842a2811c8127 0x1374029827b0d1e 0x1a1c07a862e80a7) (w 0x24c00286190142 0x1434b80770c6e 0x18633a807701b2 0x18640508265042d))) (q (q (w 0x8a418f803b000a 0xec00286190cea 0x14a030c061063e 0x1430c80a1024e) (w 0x1434b86750c6e 0x18603080d907a6 0x1de26e82730a81 0x20da049c2290041)) (q (w 0x1ac01440d58aea 0x24e115809281df 0x188207ac4631031 0x4f207cc611015a) (w 0x56c0c140ff858e 0x56e420811c82a7 0x1aaa0dec1450e29 0x144425241cb8126)))) (q (q (q (w 0x77618b841c839f 0x43e08781010702 0x18ba0e5c1cb0c39 0x6620fec061075a) (w 0x9ec27f8547090a 0xf4c05681998c2a 0xeac1ec84dd080a 0x7fe0e580610716)) (q (w 0xf641e980830331 0x10141d581ff09ba 0x2302041c0610716 0xcfc16b838b002e) (w 0x18404180f9063e 0x5e0fe81cb03f6 0x1a5409380530c31 0x1c13d86b880a7))) (q (q (w 0x14c05a80bf0c32 0x5c00280538d2a 0x20ec19f401787a6 0x21bc1f282d70bea) (w 0x5ec21940838716 0x7a409b868f102e 0x11cc28882050412 0x21bc17a82ed0946)) (q (w 0xcfc13f84030716 0x72c18f860f015a 0x1841d88021002e 0x6742c6813c81f3) (w 0x12c400c85150ab6 0x34430482050412 0x66600280ad01a6 0x7ac042819704b1))))))))) (q (q (q (q (q (q (q (q (w 0x8242dc858b024a 0x4c2f780e9040e 0xbdc2f4800f0032 0x4041833f05da) (w 0x18418f80ad0b4a 0x4e00b84030396 0x3e400980c10c29 0x100c2b54013802e)) (q (w 0x18641c8630802f 0x14a041c6a71055 0x4e009800507a6 0x14e13b82710325) (w 0x1aba009c0130c6d 0x24c30e40c180ce 0x7ec18f803a8127 0x18c400c886c8077))) (q (q (w 0x1a340f481610e46 0x198c069833f0d3a 0x8418f860f015a 0x72c01d83ab074a) (w 0x48c305403b8026 0xaf4020806501d2 0xd5413f82950d22 0xec34b80ad067e)) (q (w 0x840098005063e 0xcdc272834f070e 0x186201dc1cb0806 0x48443140f9800a) (w 0x3e433a80a10822 0x72e06c80050d2e 0x4cc209830d0c15 0x6940be41338242)))) (q (q (q (w 0x1c0af85270356 0x99c07580bf016a 0x13fc047813300ce 0xe8c1d686190c6a) (w 0x36400286970396 0x1c201dc0130076 0xffc166408f8032 0x99c393413387f2)) (q (w 0x6960a0871482fb 0x1a720d3c1a70a51 0x72e049861d03de 0x18ba0fec47b0599) (w 0x23c10341ff8076 0x2b4307408f867e 0x81c00c83b4842f 0x10642a1422b840a))) (q (q (w 0x1d3415e82bb1082 0x9ec40b811d02f2 0x9fc348812b07ea 0xea411581e90d3a) (w 0xcf414a803b000a 0x8410b831f067e 0x7fc00b81cb03fe 0x4e009831f06aa)) (q (w 0x5e01980ad02ad 0x1a5409a80830c31 0x4c0ff803b000a 0xe0411780f28027) (w 0x4c31b403b80ce 0x209c26586008027 0x504107408388d2 0x9dc138825b0326))))) (q (q (q (q (w 0x1c0af8223043a 0x7bc41880b90192 0x24e049861d01f2 0x8fc25c84390bc1) (w 0x14ba079c4f30a5a 0x13e446040f9891e 0x21fa09ac2970a0e 0x50627088390e6a)) (q (w 0x19c19f80a110ad 0xcfa0abc22f063e 0x55c049831f042e 0x121c446861282af) (w 0x43a0bcc4a3090a 0xcfc19d80a10746 0x55c010861b025e 0xf6c1e98005063e))) (q (q (w 0x1c240c940218026 0x4bc01d410f80a6 0xee00983db0c5e 0xf6c1f083df0485) (w 0x123c25241578026 0x1444398879b0397 0x3740cc825504a6 0x13cc19c88cd0c1e)) (q (w 0x4c04980210076 0x1bf4057877681bb 0xf841ef80dd0cea 0x37604980130042) (w 0x37606e81570041 0x19d4057823d0041 0x55e049801301ba 0x55c16882d902f1)))) (q (q (q (w 0x3743f580130042 0x8601d831f0126 0x113c39a82770ff5 0x8430c403b8c02) (w 0x3cc1354021800a 0xea42d485d90b76 0xbcc0e084f3119a 0x37618f83550eae)) (q (w 0x173c05380af0dc9 0x37436d833d107e 0xd543ab80330382 0xc7c27986610cc6) (w 0x29e01080930026 0x198c19f801706a9 0x2be0108093063e 0xc7c1aa829500c1))) (q (q (w 0xb5c009813500c3 0x37618f83550806 0x141c16481bb0b81 0x1843ee829711a6) (w 0xd5405782d70026 0x372009c021063e 0x18605780a70042 0x18431783a50025)) (q (w 0x1862cd85da8027 0x1fac01081710cc5 0x24c009831f067a 0x4f2002c0050c32) (w 0x197a009c2050336 0x6c4014402180a6 0x29e0e887348127 0x20c413887d043a)))))) (q (q (q (q (q (w 0x96c0d2408382c2 0x56410f827700a6 0x6f426b81ef04b6 0x3760028632815f) (w 0x210408d40af815e 0x19ac053860081e7 0x88c265821d08ce 0x2bc30e40a789ae)) (q (w 0x46e0a1872a815f 0x2bc11882290c49 0x1c1413a40af800a 0xfcc16641358326) (w 0x5c623e819282af 0x7c43b1872b0325 0x60c0c381c304c6 0x61e242844e82f3))) (q (q (w 0x54a0bcc14502f1 0x11d423b405780ae 0x66624d854682a7 0x133438f82cd07fe) (w 0x153427541a58982 0x125416641b189a2 0x29e0b080a683e3 0x11bc0a3828f0865)) (q (w 0x24e0a3828f0126 0x7fe236837f10bd 0x110a107c0531115 0x1cb4219402d805a) (w 0x3061c280c0842f 0x1aca049c05f0125 0x372115c3b10752 0x10320ffc62f03fe)))) (q (q (q (w 0x304307422f8ef2 0x1fac0b680050b3a 0xeb406e80af063e 0x1d3a060c1ff0c6a) (w 0x9dc11341ff8246 0x8fe0b08141047b 0x58430082b30309 0x9b614c886a8487)) (q (w 0x20d40fa86ff0cd5 0x58e237816284e3 0x1ca11fc4e1047d 0x196213ac0d301a2) (w 0xa761e983db0e26 0x85e0a1847d042d 0x1102161c20f08da 0x132c2118223029e))) (q (q (w 0x19340a184870e56 0x135c23680a7041e 0x153c2a486530462 0x185a0a1c0dd0182) (w 0xf6c2a484d7046e 0x2b418f82c2846f 0x30406e8143046e 0x8c405340af815e)) (q (w 0x50e21a8630814f 0x1a2c2a48231014e 0x304057850b000a 0xa6423f40a781ba) (w 0x29c42440af81a6 0x3063dd8284814f 0x3760e9839d0c51 0xe5c2a08247099d))))) (q (q (q (q (w 0x11f41668193072a 0x13fc35487890a4a 0x183a11bc25f09a2 0xe141c142338466) (w 0x91e26b82330c1e 0x211a161c1230e19 0x11943a842c58246 0x1c8c0f5843c858f)) (q (w 0xdfc3fc42d182ee 0xb6e0e6821c85b3 0x1e3a175c5070c61 0x23fa179c0ad063e) (w 0x45417c80fd0f7a 0x182c0e18787023a 0xb34383822700fe 0x11f423d80530326))) (q (q (w 0x140428182f30a52 0xa1203fc3db098e 0x14b42738631090a 0x131c27885730a0e) (w 0x164a0e1c3db0986 0xb44391859b0962 0xcfc1d582750162 0x34406980ad067a)) (q (w 0x186418f83db1086 0x8da053c0a7048e 0x109c3f48495092e 0x11ec36985208163) (w 0x13fc38983ff0266 0x142c053867f0c6e 0x18bc33b82d8814f 0x98c38b40a7814e)))) (q (q (q (w 0x8b433481c900a6 0x29e26b80a70c3a 0x12640e4c301021d 0x149429186d308fa) (w 0x37203fc7e900fe 0x97c13b80dd82ce 0x1fa4383878700fe 0xf6c2958403069e)) (q (w 0x22a03fc2470c62 0xc4c01381e70352 0x1f8421684990606 0x9e213851d0da6) (w 0x14c06e81c9093d 0x1fa40e1802702fa 0xd3c383860b0f0e 0x14ac20180a708aa))) (q (q (w 0x90a013c3db03f6 0x8c442f8141038e 0x29c22a84270fd2 0x18c403f80270a56) (w 0x116430c4027848e 0xc7c10b820e80ff 0x186412380ad08aa 0x9e053802708b2)) (q (w 0x98c39281490041 0x187411681ef0eb6 0x1d8a010c631004e 0xad421784330a3e) (w 0x8d40a2817909de 0x8422c86190d9a 0x29c22a80270c3a 0x18c4424807e8043))))))) (q (q (q (q (q (q (w 0x8433f86370162 0x18ba010c0a70a16 0x19dc275802786fe 0x135c05384550042) (w 0x1fe0e9839c8043 0x10ba053c05d113d 0x10ba01fc42b007e 0x113a058c28f0296)) (q (w 0x51c07a40dd892e 0x1fc22840f5851e 0x7d410c866b0326 0x1c60f6807080ff) (w 0x13640c9815d01b9 0x57614386ee81bb 0x7e42678333059a 0x1c0fb822682f3))) (q (q (w 0x50427082a703a2 0x14ac3a68839111a 0x186422b863101ea 0x5f6319800508ba) (w 0x200406e8179000d 0x18dc27f84d902c6 0x109c07a811b02fa 0x117422b86190c62)) (q (w 0x84319800508aa 0x58e1df85248043 0x64a0bcc05d0da1 0xc4c044417d8eba) (w 0x70e02987aa8353 0x30626184f10181 0x106a0e3c4d3058d 0x170a0e4c31107e6)))) (q (q (q (w 0x132c03f41e780a6 0x5c203fc1e700a6 0x14c0be41718a06 0x80a0bec52708fa) (w 0x10c07341398272 0x80e0cf84a483f3 0x97c29281710a51 0x83e0b3823c82e3)) (q (w 0x69e23e81a70e55 0x1cfa10bc489114d 0xb9a0adc27b02b6 0xa1c1e8831900de) (w 0x1fc0e1423588f6 0x138421381a702e2 0x14c3d587b880ff 0x138410741c389c2))) (q (q (w 0x2741cf8334841f 0x7d4379824f013b 0x45e1b68116846f 0x1bea11ec4570edd) (w 0x96c09a424389ba 0x93e17688b0826b 0x1ca0d2c4c70349 0x9f40d24073805e)) (q (w 0x5f612f817c834b 0xea0e3c54f038d 0x89a01dc16109c2 0x43a131c4bb098e) (w 0xc12087c0530ed2 0x46213ac3ff092a 0x4ec10341198202 0xffc13e8198856b))))) (q (q (q (q (w 0x6a603e81a88333 0x206a13ec4d10d05 0xa9c00342c78622 0x89c134853285a3) (w 0x114422984cb090a 0xf6c27086eb052a 0xbce21b835485cf 0x50217ac4c30a49)) (q (w 0x115c31142f783a2 0xcd60f68206862b 0x18ea19cc0d306ad 0x1f920e3c63f038e) (w 0x10ac01f851d0046 0xcee14584010e06 0x117c2698427038e 0xfc01187d8838f))) (q (q (w 0x1184145840106ee 0xf2c1664383884e 0xa9c45143858776 0xcec315438782d2) (w 0x134c010842708be 0x1cec011834c8677 0xcec31940238526 0x13fc30186728677)) (q (w 0x109c23081a68717 0x18ac11c83cf03ce 0x69e19d84e50042 0x8840c784c702f9) (w 0x139411c84e10b86 0xe5613d8554871f 0x18ac1e78403071e 0xcec0d384e50042)))) (q (q (q (w 0xcee3a486de834f 0x5c21c7c3830c5d 0x4ec47c417182ce 0x69c1c7862a872f) (w 0x32c08941a78042 0x1f408e406b80d6 0x109c23084008227 0x11ec1488430873b)) (q (w 0x8c43658082873f 0x20e010863f08ce 0xa741d5c46709d9 0x8c42988658853b) (w 0x584131882704d2 0xa7427f84f1098e 0x8c4388429d8a4a 0xefe27083b588ce))) (q (q (w 0x4cc2a3871f03e1 0x15520f8c4810aaa 0x7c40c9839f034a 0x7d42938207026e) (w 0x98c0f484cb099a 0x5841ca84e1044e 0x20c1e783bf053a 0x20cc0c041a5834e)) (q (w 0x7c61d586328303 0x224a0e2c1c50325 0x4dc0f8851f084e 0x69c0d282510412) (w 0x6941da864e834b 0x20e0d384e10106 0x1894233867d10bd 0x20e0d380210106)))))) (q (q (q (q (q (w 0xb320d2c54f0755 0x7c626285010d4a 0x133430086a50a7d 0x6bc02982270996) (w 0x7240f885250a42 0xf0c0b084e106ee 0x180410787348393 0x149417a84c7089e)) (q (w 0x18fa0f8c16109c2 0x118c01081a50392 0x180401282d0841f 0x9626584cd03ee) (w 0x18fc1e18377047e 0x118c2a58021034a 0x20e0d38083041e 0xb9a107c0210c55))) (q (q (w 0x187431786370dc2 0x1de442682f4853b 0x121424785ad089e 0xc94103852d0336) (w 0xb9c2e784b7095e 0x138431b829d07b6 0x83c433861d0c5e 0xf3c1c585e68337)) (q (w 0x94414e820503d2 0x584107861d0336 0x7d408d80dc8337 0x3760b088170996) (w 0x46e21381470e75 0x66c27280dd0aa9 0x89a041c1a70106 0x14b413484850cd6)))) (q (q (q (w 0xf6c17384af0cca 0xbf40c040dd89c2 0x19ac1038601026e 0x6060b081e90996) (w 0x6043b0805f000d 0x8fc27084cb03ee 0x66e17b888c8303 0x8fa0c0c83d0301)) (q (w 0xb84411429d907a 0x149c01d84170cda 0xa7426384cb099a 0xa76095883d0786) (w 0x105c08a810b0ee1 0x1334335803b03a6 0x97c02981c30996 0x4ac14e851f04ce))) (q (q (w 0x72441e83c302c2 0x69c01081810c3e 0xee0d384630106 0x1d02041c1eb0409) (w 0x1194381410b8176 0xf0c3f9418189a6 0x70e01d81a78142 0x72630082b10695)) (q (w 0x74c0f8873d00fd 0x118c44681410336 0xd3c1e981c3079e 0x1214351407f8a56) (w 0x1fc41c888d052a 0x1fe010862b071e 0xf3c230817101b9 0x1fe010862b00fe))))) (q (q (q (q (w 0x1fc29581a70aa9 0x1fe010862b0076 0x1bb20b8c0d303f1 0x66e1e785010656) (w 0x18ea0d3c3bf00fd 0x69c0d2816101ba 0x69603f84670042 0x1fc2728021038d)) (q (w 0xf3c0be41a5834a 0x117c06e80c102ce 0xa9c2fc40c187b6 0xdec15f82c1068e) (w 0x1d8400340dd88ca 0xd3400f84c9065a 0x11941bd80dd068e 0x30403f401f89a6))) (q (q (w 0x1fe010862b034a 0x1a060c1630599 0x132419682af0ae2 0xd341a3801f051a) (w 0x9200fc46509a6 0x205c26584cd0392 0x18da012c16108d2 0xf3c01240dd80fe)) (q (w 0x17dc1a540258142 0x1adc10e84cd02d2 0x8e413d83cf0e92 0x37401d80a1004a) (w 0xdec00f4025841e 0xec0508025079e 0x12541ff853c803f 0x97c3c480c08077)))) (q (q (q (w 0x152427f813f0076 0x1fc010801f0c86 0xc941ab401f804a 0x22201dc3df004b) (w 0xcac1a2407f80ea 0x4409e40898776 0xddc188841a8183 0x20941f881fc81bb)) (q (w 0x3b419686d0827f 0x30c1be80c5068e 0x4cc03b4163824e 0x696132861c80ef) (w 0x11ec1c584ff00ed 0x1de1e786370ce6 0x1f74283824104d5 0x70e27887a6834f))) (q (q (w 0x7ec00f82390285 0x58a0a1c45d09ca 0xf6c0a18163879e 0x1b620a1c0770c32) (w 0x50c0d241c78d26 0x121423087fe8287 0x141c29682cd0c62 0x11ec25d84f10a02)) (q (w 0x726294852505ea 0x7220e9c4110746 0x4340e341c987b6 0xc34305806300fa) (w 0xf2c20682cd060e 0x840e483a30776 0x18e1ed81d30242 0x149400f84f105d5)))))))) (q (q (q (q (q (q (q (w 0xf6c03183cf0fbe 0x16fa031c0770286 0x70c11e4077831a 0x18c317410d8a0e) (w 0x50e43d83b680c7 0x69a0e1c0451175 0x69e46987dd0376 0xa2c06380c5007d)) (q (w 0x1f43c386d6807f 0x182c11a82cd07fe 0xc3427483890aaa 0x1394010850b0612) (w 0x30c1a640c58806 0x31420940c786fa 0x31620180630822 0x1f408e85391041))) (q (q (w 0x182c3c38235059a 0x183c0a1819b03fe 0xf641ea81630aaa 0x8428580c507a6) (w 0x1f6201806309ca 0x128c24288210aa9 0xf4c185841505ba 0x18c272807d10f2)) (q (w 0x1f630c845d0806 0x31618c83130599 0x13fc410849b02f9 0xf3c099819b059a) (w 0x48c30582350aaa 0x18c27281630c1e 0x186203ec07d0806 0x121c0d641c788ba)))) (q (q (q (w 0x128c16e81428393 0x2a405185668287 0x33413286c883a7 0x50c20a41f1879e) (w 0x7e60b1860e8287 0x7fe237828b0575 0x83e2598351087d 0x2202120c4ff02b5)) (q (w 0x38c07383270152 0x99e1ad829906ae 0x1d24305805903fd 0x18406a4059852a) (w 0x1641aa84b3064a 0xc1c184830d04ce 0x1f40b6841310f2 0x16a202cc61d03f2))) (q (q (w 0x69c24385bb035a 0x7c02c863080c3 0x17cc06a405982c6 0x3a41a988bb001a) (w 0xf640a141ff81c6 0x16840ff414387aa 0x2a405188e683ff 0x1de40a141ff83fe)) (q (w 0x121410781ff07aa 0x5b4010850b1042 0x18dc0fc83d300fa 0x18c402c83db0c3a) (w 0x99402cc163003e 0x7fe23784008287 0x50c0ff84cb0fa1 0x16603e8059028a))))) (q (q (q (q (w 0xc6416681330335 0x19427f81e50332 0x13741e7860b02fa 0x48c090807d09fe) (w 0x552032c1f900b2 0x6dc2df803107d6 0x4340d388d30d42 0x18dc2aa83cf090e)) (q (w 0x5b420184e500ca 0x484120403180fa 0x1961e983db0c6e 0x7c03280310c61) (w 0x1f40f8805902c6 0xa2c16882bc8063 0x46c1be8067016e 0x19622b863080b3))) (q (q (w 0x51400f411b8062 0x46c02cc39d00b2 0xc603e803108aa 0x54427d81df00ed) (w 0x234c283810d034e 0x1794187817680ef 0x93c3c085a9033a 0x6b411e84a905aa)) (q (w 0xc4317407d890e 0x46e195871e821b 0x4ce1608039056d 0xc1c20d83d300ed) (w 0x1de31b84870946 0xf0c14580c70c1d 0x4fc06e82cc818f 0x11ec1bb828b0112)))) (q (q (q (w 0xf0c3a284c50a42 0x115c290847300ee 0xf0c3a284c506ee 0xb3c14b806080ef) (w 0xb1c1e982cd06aa 0x182c18d8131083a 0x1dc0eb807d03c2 0x115c018850b018e)) (q (w 0xc741bb828b0112 0x186408683c30e8a 0xa641ad40318c62 0xc9c434406181a6) (w 0xb3409582c680ef 0x1d1404484c902ba 0xf0c1bb828b08de 0x852018c031021a))) (q (q (w 0x1474031407d8852 0x10ac00f8383007e 0x118402c84270516 0xa9c15b403f8062) (w 0x22405e8007062e 0x4341e183770fe6 0xa2c230803f0296 0x1272018c031073a)) (q (w 0x734225803f85fa 0x150c262826306ce 0x1a3a02cc4dd0a82 0x1b8419e4063899a) (w 0x31e018862c817b 0x12ec3bd40dd8c56 0xf742468532821b 0x46e1de811a8263)))))) (q (q (q (q (q (w 0x14a429384ff0aa9 0x4e612a8138827f 0x27a0a1c3a70591 0x18b204fc33103ee) (w 0x117c2174155800a 0x66610b84a282c7 0x66e01080310c75 0xf8a0d3c2dd1111)) (q (w 0xf1c40941ad8d02 0xbfc181884e836f 0xcf20ebc11d09b6 0xf0421041df8646) (w 0x11043e9843e83cb 0x113c0d8873483e3 0x6c6269845f0c52 0x107a0fcc3c5083d))) (q (q (w 0xf7c19c41ff8772 0x28c1d98565064a 0x9062f680a9015a 0x93e1e283290e89) (w 0x29605280ab0ac9 0x9962ed85d303e1 0xd12133c46b0dcd 0x12bc1ac426b86f6)) (q (w 0xa7636e86e6851b 0x105203fc05100fd 0xc041af42b1875e 0xcb43e642bb85fa) (w 0x49c0618802857f 0xb1e1f3832e8187 0x3ba0b1c42702c5 0x65410440ef8526)))) (q (q (q (w 0xa444064195832e 0x3b605f80ec8523 0x141a115c48d0455 0x174c2d487c109f2) (w 0x1e8c13242cf8ba2 0x3cc2a342658f22 0xdac194835c81e7 0x132413342d189aa)) (q (w 0x99e1bd866f0516 0x203c14587c5056d 0x13341b342dd86d2 0x11840e6845085cf) (w 0x73626f82a3084e 0xc12132c78504c9 0x4a408742eb8576 0xcb405d87fc821f))) (q (q (w 0x22e03a808a85eb 0x71217bc1d1093d 0x1fa0d1c2450346 0x53c0c3407f8632) (w 0x89a0a7c175094a 0xd7c2668295119e 0x12cc06a418786c2 0x15c206ac35b06aa)) (q (w 0xe620e2c4e1054e 0xbdc22742ff8666 0x8dc108821b04e6 0x89a182c1ef09c2) (w 0x13840b3875503a2 0xbf4122830483a3 0x109c27085fd044e 0xcb4262819103de))))) (q (q (q (q (w 0x842182c09b0662 0x8460f782450436 0x10bc21682e10905 0x1dac12e820b048b) (w 0x13140c88427046e 0x113a105c331065a 0x26c1058211060a 0x912105c42709c2)) (q (w 0x9242b4876b041a 0x82c267824b0a06 0x7bc21384e10322 0x6bc05c82148417) (w 0x59c0c98149085a 0x2e610581ef084e 0x89c267853b05ed 0x17f417e81ef0136))) (q (q (w 0x138421380b9089e 0x10b40d782148137 0x7440c940b98292 0x109c105809b0172) (w 0x109c0e2409b83de 0x109c058809b000e 0x52c39d80068137 0xaac2b840b1800e)) (q (w 0x118404d40b989c2 0x1424165849e8137 0x64e0fa86c082cf 0x6be33081c10ead) (w 0x3ba0ebc3ff03ad 0x109c0d840cb8196 0x6c6051833481df 0x1cda0fac4570ca9)))) (q (q (q (w 0xcf416b80e500e6 0x1be2039c6c3063e 0x1cc331800305e2 0x2b431340738e6e) (w 0x71c002420b8c2a 0x192106c861038f 0x1c13f82bd054e 0x28405a80bf0d86)) (q (w 0xe040028455041a 0x4be09781c700ce 0x14010809b03e9 0x84640b823e841b) (w 0x344047c08f03d2 0x58414a835901a6 0x834313820b1072 0xc7c002861503ea))) (q (q (w 0x1d3404741e98042 0x183c03980d301a2 0x1b0c19e82d70752 0x502039c16d063e) (w 0x1c0fb81d1102e 0x24c2138161038a 0x1422a80730142 0x840e3812f03d2)) (q (w 0x1bc2032c00500ca 0x8a4418825b00ae 0x115418a8145037a 0x1ce0b0821080af) (w 0x23e0fb80f5000d 0x15c21381c500e6 0x1940e3800508aa 0x196179875680af))))))) (q (q (q (q (q (q (w 0x18b2039c8970971 0x18cc315809380ae 0x109c230869a81eb 0x1bc03f412f89be) (w 0x2ee05d87e280ff 0x50601080310c79 0x23aa0b0c3910359 0xbb43ab41c785e2)) (q (w 0x16e416441d185de 0x6ec0e0844483d3 0x7061f481fe8377 0x7d62a684d505b1) (w 0x3b20ffc2e30fc1 0x153416c405d80ba 0xcac1dc874481db 0x141408080f28417))) (q (q (w 0x40609d856681e7 0x70e07181c301d1 0xf5416487790561 0x6ba106c8b907b2) (w 0x17c3e4421187b6 0x27e07e809e80bf 0x89e26e83fd0f3d 0xebc20682d50a25)) (q (w 0x8fe16b870e846f 0x18d2122c09b0c39 0x2b4124c02110b2 0x97612987948497) (w 0xae2153c1ed1139 0x211201bc03d006e 0xddc148403d88e6 0x22a40ce82088523)))) (q (q (q (w 0x50432342ab84aa 0x66e0cd86448283 0x8c374829303fd 0x220a011c45f084e) (w 0x1a0ffc2050146 0x109c26987470046 0xa4e241889a8047 0x1fda158c3731011)) (q (w 0x2e43d481f70662 0x154a05cc45f084e 0xdec0c080230a6a 0x60622f8427038a) (w 0x117c21382850806 0xaf604d80d9003e 0x18aa08cc3f90231 0x7c31a82bd0e5e))) (q (q (w 0x91c04d861d01b2 0x3641b9862c81b3 0xaec29b849e857b 0x4b40e682a306be) (w 0x18b42138285057a 0xac206cc45f01b2 0x58c0d5814d003a 0x73622f809b0fc2)) (q (w 0x1cd2142c45f0f49 0x2e40c7810d0a6a 0x117c213842d1136 0xb3205cc12d0136) (w 0xaec05c82e107ee 0x134c0e6828506e6 0x133c04e811e8173 0x86c18083030046))))) (q (q (q (q (w 0x127c0b387e70432 0x63c0c8873501de 0x134c2a782930047 0x26c22f8759084e) (w 0x7c2a9409d825a 0xb8404e40ef8c8a 0x274011889a813b 0x109c26980ef0a9e)) (q (w 0x117c3a58759025a 0x60431d40238136 0x153430886450ea6 0x117c3a5802304fa) (w 0x8e096809b0c3a 0x117c213885d0dcd 0x1f840d5814d003a 0x191204ec1630136))) (q (q (w 0x20720b1c01f0a9e 0xccc17f87f70736 0xa841578007059a 0x109c2698287051e) (w 0xbec0b4821901de 0x9fc011844f089a 0x4b43ac8163013a 0x117c21384d30e96)) (q (w 0x36405c80270136 0x209c0e2808e8047 0x109c22f80230462 0x1ac08580068047) (w 0x1d0c05d8006804f 0x961ea802480d7 0x9d2047c24d117d 0xc5c3e5409b8542)))) (q (q (q (w 0x13341a1807c813b 0x18ac010862c80fb 0x2ee24681528173 0x129425582d3042d) (w 0x1f141fd82ea81b3 0x42e1e7874281df 0x772089c3ff0225 0x1872096c20b06ee)) (q (w 0x154c3fc40cd819a 0x59e334861c82c7 0x40e08f81030239 0xfdc16687c50f25) (w 0x60646382c882d3 0x646247879b0951 0x93412981eb03fd 0x115c21a41cd89e6))) (q (q (w 0x6760ce823c83ff 0x187210bc2610c39 0x85430e4219845a 0x326064861c842b) (w 0x187210dc2290c39 0x51430e41ef83de 0x5260a4861c828b 0x8e20a5c14b0c39)) (q (w 0x7ec0a6422983f6 0x8b635d861c829b 0x187211cc25b0c39 0x1c7430e41f383e6) (w 0x96e3fa861c847b 0x1872109c2130c39 0x4d430e40cf819e 0x6f60de861c826b)))))) (q (q (q (q (q (w 0x187200fc1fb003d 0x2c430e41fb857e 0x986378861c8163 0xcfa03ec07d0c39) (w 0x3e007800d0e02 0x9d631f80230c79 0xad213ec6070249 0x8432342858152)) (q (w 0x1324337427584ea 0xb0401c80cf0162 0xd7a01cc1fb056e 0xd3c06e40b187fa) (w 0x1944127864883f7 0x93c06e42938c82 0x22dc31d42a18c56 0xa4e14982a10c8a))) (q (q (w 0xa4e14981fb0c69 0x17a150c0210c69 0x207c110816b02f6 0xc5c16682a3099a) (w 0xcbc1af8361000e 0xdb435683650f66 0x2e431783ef09c6 0x6cc14983370c6a)) (q (w 0xdb41af405f84d2 0x20120bdc3ef0546 0x5e4061422180aa 0x3343f940b7816e) (w 0x70c0b881d28187 0x11241aa4179841a 0x70e1ec8489052e 0x4ac1e283f50259)))) (q (q (q (w 0x5260a48214825b 0x2212149c3e10a0d 0xdd40b44297806a 0x2b4088856082d3) (w 0x64443a88d08223 0x138c0c342af890e 0x12b42e881f0830f 0x7c63d7852f0b46)) (q (w 0xac63cd81b511a1 0xad6271833106cd 0x207a132c48704c9 0x186215bc16504ee) (w 0x6f430c42bb911a 0xaf61d6871a837b 0xae20a2c1450c31 0x186215cc2e105be))) (q (q (w 0x117400242bf88e2 0xb4e22b80048597 0x186216cc46d0c31 0x8ec3d741838306) (w 0xb8602f80f885bf 0x9d2061c3c50185 0x130417342758282 0x1fe094807e85c7)) (q (w 0x1e620f2c37703c9 0x4a401342e788b2 0x4a60dc82b0804f 0x3ca05dc48f0175) (w 0x2ac00740f387f2 0x2ae2318618801f 0x18620dcc2310c31 0x13c30c406780ce))))) (q (q (q (q (w 0x86e10d8618809f 0x18620acc1590c31 0x57c30c4147828e 0x5fe0bf861882bf) (w 0x5aa0c2c1850c31 0x5b40a6416b82da 0x5b60b68228829b 0x10bc21581ab0299)) (q (w 0x6ae0af8006829b 0x81a114c2ab0e65 0x8c605480e5001a 0xa0a038c4b700e1) (w 0x60a141c33f05ae 0x1592158c69500ce 0x1aca052c0a503be 0xebc1ee84050322))) (q (q (w 0x8c31841df89e6 0xa940af836285d7 0x19c1ba80f10f86 0xfbc31c40f18d2a) (w 0x1d603a816a854b 0x10c2176c15f0439 0xc413a42ef90ee 0x39213ac34f003e)) (q (w 0x1d0a178c02f0066 0x212c31d42f38d7e 0x1cea17bc0a1015a 0x51e0558427028e) (w 0x1fe217dc3d30fad 0xafa17ec4d50cf2 0x13240a642bf8372 0x88c0c9818485ff)))) (q (q (q (w 0x5141094193843a 0x9e35f80268427 0xb22041c2530105 0x54c23a80490202) (w 0x60e0c981828203 0x5fe10f81a302fd 0x64e26b837b057d 0x11ac14582ff04d5)) (q (w 0x87e1ed80608347 0x55a03ac07b00e9 0xddc0fc41578382 0xe8c12f85268383) (w 0x56e1fe815a83f3 0x1620aac1550c55 0xb3202cc3fd04f6 0x8e208cc1d70232))) (q (q (w 0x5660de817f02b2 0xd0212fc38d0f8d 0x2b42b082bd007a 0x5140ac403d875a) (w 0x1bc03c82cc82b3 0x662037c08b011a 0x1e61d383af0a22 0x1a045c55700b1)) (q (w 0x41401481ab0d12 0x4dc19f827f0206 0x1dfc04881b10646 0x47c020800f0056) (w 0x484420822501d2 0x155c27f815b0e7e 0x2b41fe805904f6 0x3c41a784e50c1e)))))))))) (w 0x4fc24d81fc8053 0xe84084810702fa 0x47c27f83fd0e7e 0x20c73f1082))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(5,69827377356839),(7,382835107062423557),(9,88253540411941717050294276),(10,178126185865220),(11,382845004546236437),(15,1139537709519003701),(16,16979255381),(17,2040039),(18,53332421566486),(19,959379982945230982),(20,631418941535281466844020908072),(22,3837386691973973352455),(24,139102516093015),(27,972891881876021383),(28,8560262144832692584500),(29,69825095983126),(30,8559852253486671896601),(31,131407076188334),(32,42374274434318898851443555442550620321),(36,68723436593188),(38,8560172045895532871728),(39,79723788034088),(41,1564844),(43,123703179010133),(46,118757994471557),(47,558512880690389039),(48,463922444504342535),(49,17114489016),(50,38388006931717495716503634),(51,10268778536),(53,120960776315014),(55,65894131807253458274287751),(56,3136185211349763145732),(57,36876001039406278252265522),(58,1035919733248090153),(59,51682885181459),(60,2535558723118049104396336234971180),(62,8744716073670656098356),(63,13758505095),(64,113260906021007),(65,68723436593172),(68,1139531116745236676),(69,1148556460089409751),(71,309521886043745401688390279214),(73,123709420413013),(74,140200484683942),(77,140203236384913),(78,8560302679978654875781),(79,14429618323),(82,14942277077601376845828),(83,101165808427141),(85,15638257704),(87,4058752127208035393543),(88,140202229817542),(89,3099287203109908037636),(91,1745049),(92,16980295892),(93,4686036005705858367546),(94,414377898989232148),(96,1315075283132653581),(97,15101239348),(98,14631444625),(99,139102583955577),(100,10000310324),(101,959356890315292805),(102,14295408692),(103,117107988676660),(106,88859885128365020432351272),(108,267426484357400283168182239276),(110,139102583201876),(118,140204444664033),(119,8043753311868269723793),(120,14429659176),(121,9408947489558740058272),(122,136354543091924),(124,69827176153135),(127,2804215871770080878596),(128,2535571098588731888014061310459910),(133,139102718173317),(134,138003206561990),(135,14899576977),(136,4612176957519572533273),(137,1148531717184946321),(139,127008694296791),(140,1148536116171227296),(141,17114554581),(148,572014334193311791),(150,17114603733),(151,15503909030),(152,69825498570814),(153,1044953874766004359),(154,140199410892852),(156,562979093835259945),(159,9335169523762027266236),(160,1139537163924217958),(161,15053106167432971141196),(162,11073388584),(163,127007888285736),(164,846774598091571252),(165,11074052148),(166,8560307171478016008233),(167,4990047236500343838250666148831240),(169,4612176960270029504558),(170,117661972242536),(171,77379554494590914934702240),(172,9076843020545664909352),(173,1148555359369748640),(174,139103792021709),(175,11208286248),(176,29017724939481407440912404),(177,9372081033456257859800),(179,16711663668),(180,135254360293529),(181,1035923583015108649),(182,1116994422614433833),(184,391835709717291015),(188,37782510923149768753676313),(189,15503990999),(191,609136623999642763803825045544),(192,123315045836210237866721358),(193,9076843020544860291112),(194,8560118009300832550952),(195,67103352950430142594613351),(198,220455974060076),(200,572024229865324591),(201,16711852072),(202,29140346839060),(205,1139533865389334624),(206,4686017986905208365093),(209,9187469457732225376297),(210,16980090932),(211,4021822604766240997454),(212,932333093527847048),(213,91819019894824),(214,3542202753600629358668),(215,69827377741871),(219,1013431976446238880),(220,16711622696),(221,468430990793498671),(222,12616892456),(224,1153045214564884640),(225,468430992605634639),(226,127558852821127),(227,69827377619015),(228,69825901322327),(229,572016533283668015),(230,38388006724524421442379782),(231,4612181471567244927024),(232,69827377635407),(233,1842001386330562566),(235,1148536116372553888),(238,8302034753247485034656),(239,2576175536109233895133781820915756),(242,1153045213960839328),(243,15503655084),(244,174278633439308),(247,1466420),(248,2576138397908276654113774499119148),(249,14429610036),(250,140204444491991),(252,1139548160517324893),(253,139096341798996),(255,828732158545551454),(257,495453137709432877),(261,15101288661),(262,1837537373954170912),(263,4058752127208572772435),(264,572025878663061551),(265,101165002293288),(266,846774597487591476),(267,12684992564),(268,16711622708),(269,12415565864),(270,12752191654),(271,4685936918815997894663),(272,968361891083747463),(275,17114521813),(276,38388006742541569603518484),(277,314474553005945612848089907244),(278,1153060609606778932),(279,1837521980590096474),(280,238718269719232517),(281,16711622680),(282,16980222097),(283,563017030140936269),(284,12685000756),(286,77380587498732847335899188),(287,68727664648261),(288,8214690355266556165292223898001429),(289,1148555359906676908),(290,1892404),(291,2039832),(292,53332153114644),(293,436896998315434009),(294,68727664451629),(295,15101255893),(301,12349448244),(302,68725651234869),(303,53882311630898),(304,10000318516),(305,16845881510),(306,314468205850267255462655860768),(307,1135044009590882452),(310,31133160660864922755940356),(311,77380661294717436913385520),(312,77077581330118790996132006),(313,17114325164),(314,9334737114967692730421),(318,87046496367388738797707289),(321,11953909041263882174468),(322,238718270792998917),(324,972890232742617221),(326,67625804152854),(328,123709353992340),(329,572024229798273103),(331,2619698892536864374823),(334,1135034664614502596),(335,1108004270019068111),(336,8322211925),(338,1013432525932642388),(339,549493036447866899),(340,9076798001593970188423),(341,572025875709927444),(343,572014334193565743),(344,1044926384022167592),(346,122060220711059),(347,118209446797447),(348,1067471872701546632),(349,15973802024),(350,563009333559468052),(351,136905708208168),(353,436871705521209361),(354,436871705521192977),(355,1108009218089877719),(356,224306412503116),(357,66526292647977),(359,12064742637990081839180),(360,1121518367436087494),(361,66527366406229),(364,16712015912),(365,131404391710895),(366,9335097456271780651216),(367,69826370838587),(368,4686031508154350305327),(369,122060220711091),(370,14765711573),(371,56631425884201),(373,2039910),(374,104465953775656),(375,8707854111820072910996),(376,39034340671495),(377,118761551675525),(378,14765695123),(379,8265109671721878888469),(381,122604070346855),(382,1121515068900474976),(395,15101280465),(413,14295408774),(434,15101255887),(450,139103053717710),(451,15503335559),(456,52232909922324),(459,727940178934488086356751859717),(462,15503892644),(464,16980336855),(519,3763397025106856566790),(542,217707195015209),(547,136905708282040),(575,4058752127208035762198),(584,572024229798355023),(606,135805256892580),(638,68726725247027),(643,69827176489054),(685,213856219611140),(687,218254266122244),(688,414377898519330841),(689,213858904293420),(690,222652312633348),(691,224851335888900),(694,3252489),(695,3285261),(700,3252503),(702,3350807),(705,3318043),(706,3350811),(711,3219749),(712,1787953244006555652),(717,3252519),(720,3350823),(721,216057927548972),(723,217707194990636),(725,222105241501740),(726,224854020571180),(740,3285317),(741,3318085),(745,3252551),(747,220458121805900),(748,222657145061452),(749,217709342736460),(751,27381252195),(752,27112816739),(753,3542180230654153293840),(765,18135842856281025699545094),(767,200665972908036),(771,468396903651024913),(772,382843355748802585),(814,1139548160517644476),(816,69827377741886),(817,51682885672982),(819,382838957635182617),(824,1130524467246309524),(829,1013428675763445896),(834,544996034964226096),(840,1908776),(842,12416393256),(844,124251659747368),(847,15503909077),(850,1139529467276443853),(854,15101255815),(858,118210855846020),(859,140200484733106),(862,1139529467276443796),(863,14832804046),(866,118761685926023),(871,69825498669118),(873,16980353230),(874,31131979875570177766735876),(877,69827377725500),(881,3320765255821304053764),(890,8560262142083107790981),(891,563000534983155732),(892,405366852517666820),(894,69827377856604),(901,572010484829167686),(908,67623992074260),(912,382843355278901268),(913,382835108740366361),(921,34638508965932),(927,140204511707358),(929,120960776315013),(930,123709823819986),(932,1745043),(934,15503515688),(939,69827377872990),(943,1035944471051493460),(946,15101239444),(947,1148541614534877382),(953,9664077865),(954,69827377872958),(956,224306882363473),(958,1040453574210543748),(960,4575283472122610548780),(961,53332421550148),(963,1318928),(965,14967038156),(966,936845490254913669),(968,53332018831392),(971,9408965508355497582782),(973,69827176046639),(985,122060287959187),(991,1824027674583752780),(992,1783495277937418316),(993,10268876934),(994,119861197504711),(1002,468430992672694351),(1003,69827377815646),(1014,69825297277007),(1016,1121531562716487864),(1017,123709823819924),(1024,1148545463832297679),(1029,129757943079076),(1032,1153060607593439420),(1034,69827377815614),(1035,17114218662),(1044,2039961),(1051,88859885128367218314510342),(1064,122604070322279),(1065,572025879065796695),(1066,572025879535558743),(1082,57179973738535),(1088,1475820599486753849348),(1091,495453140528029734),(1095,563003285440184340),(1096,572025878663061566),(1100,495453140125351953),(1104,891803995416363143),(1108,69827377856572),(1109,14899929301),(1113,31433842382078812805603349),(1114,3837206520499544596488),(1115,16980304085),(1117,1842020078028251140),(1118,68726724976693),(1123,563017031013433421),(1124,123315045782163743333630029),(1128,554003234286264358),(1130,558479892791279660),(1131,468430992672546863),(1132,391835709247488007),(1133,3837242549296160636935),(1139,123616465476733266517180420),(1140,563007133395296304),(1144,3837206520499544596516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4ac13d81b70231 0x18ac014836d07da 0x29c05a81aa8053 0x1a5413d80eb043a) (w 0x183a02cc12700ce 0x115431a8059007a 0x3d40aa80b90c5e 0xa6315802909ca)) (q (w 0x86c0f7869102b1 0x4ba014c02909ba 0x23601480598e9a 0x6140d0827304e1) (w 0x2ac03386950562 0x18d401e860f0e9a 0x2ac046862f0172 0xa8c3b3403d8052))) (q (q (w 0x139401e80f506da 0x2b415e403d8052 0xf41228028811b 0xb6c121403d8c56) (w 0xb8a048c18f04f2 0x24435b8797007e 0x1394045403f82da 0x61c1ba803e8123)) (q (w 0xff439f827b090a 0xf422e84ff09ca 0x86010862d0c62 0x84272808b0c59) (w 0x1eca010c03d0596 0x14400382b50566 0x1ec0b5403f80b6 0x98c03a808080f7)))) (q (q (q (w 0x9ec0ad81d7023a 0x2061f6812b00eb 0x82045c021007a 0x2c2010c08b0126) (w 0x22e01082a306ea 0x1364151806306cd 0x22c0b6802107fa 0x572010c4e5007a)) (q (w 0x18b2031c42708c2 0x8401e808b8596 0x11e42ff87828043 0x1294184819f0f02) (w 0x1ad41b340938d0a 0x2c610b8148814f 0x102075c0750079 0x3ac27284ff04f6))) (q (q (w 0x84122809107fa 0xf412280808083 0xf404580210082 0x205c03d81148043) (w 0xa2400381f701fa 0x44c166807f055a 0x18aa01ec4dd01e6 0x67c28940218042)) (q (w 0x22ac01040418a2e 0xfec087407b87fa 0x11ec23e83a1059a 0x20616f88d480ff) (w 0x138c16c81b90fe1 0x13c0af88a08117 0x8d407782cc809f 0x1d2048c3730742))))) (q (q (q (q (w 0xe840ee407587fa 0x18d2075c3ef0256 0x3be315862f075a 0x12a2079c2c50c15) (w 0x123c11540fd83b6 0xb0400e804c8207 0xc1c254401d851e 0x761b7846b003a)) (q (w 0x13612982550b4d 0x1b1414f82f3000d 0xda419484e30e92 0xd9416382cc820b) (w 0xdb4075410786da 0x4a40ba40eb8792 0xbe4168410982a2 0x2241c282dd0f8a))) (q (q (w 0xca4352828b05ca 0x22c319408986e6 0x11ac04486348117 0x24604880f28113) (w 0x244079c0ad0c55 0x58a044c0890c6a 0x142c201837309aa 0xbf2044c60f0112)) (q (w 0x1bd2048c08906e6 0xa3c00e87730636 0x76235845906e6 0x53426482fb06c1) (w 0x18bc00e8107050e 0x121c1b984d508d6 0x224048863705d6 0x61a00ec08b0c66)))) (q (q (q (w 0x1d2044c48710a2 0x18ac05682c50f0e 0x18ba03ac023044e 0x74307807503ea) (w 0x226200ec6330116 0x7203ac60b0ee6 0x178200ec6331052 0x13cc047408b8482)) (q (w 0x12341f08756811f 0x6240ec80d88123 0x23e22c808f0316 0x8240f6813b0abd) (w 0x23640478511040a 0xec41d485db015a 0x19840d78732811f 0xe1c01340d987be))) (q (q (w 0x9411740278136 0xe04033867a8137 0x44e0c9862a821f 0xafa08ac0b70c1d) (w 0x74316411989ae 0x4661bf8118823b 0x18cc31682a10225 0x42c0d14113803a)) (q (w 0x18d4319837b079e 0x18b4150862b0226 0x64c319410b803a 0x105418381328227) (w 0xdec14582670676 0x4be3a181a2823f 0xe8c1e6846b023d 0xa14069855e823f)))))) (q (q (q (q (q (w 0x54c28984fd051a 0x5e4203825d0b4e 0x47c097413387aa 0xf208fc37b0a16) (w 0xf631b860b04f6 0xdec011801d07b6 0x47408f81230242 0xbaa0a4c6330216)) (q (w 0x740a4803d0fae 0x48c090837b0046 0x18cc0858113023e 0x44a00ec1150c5e) (w 0xf143198379025e 0x13c003401d803a 0x190c12586528047 0x101c03b826c807b))) (q (q (w 0x92c315404f875e 0xcf2089c11d003a 0xc7c2798293011e 0x91c089862e811f) (w 0x102413741138c66 0x74315411f87a6 0x44c08c8632803b 0x23e056808e8233)) (q (w 0xbac04780ed0c6d 0x46400e810b09ae 0x7608e81130c66 0x7426b8233088d) (w 0x80a00ec1130c66 0xf74296408f832e 0x22d407c40ed891a 0xfec154410b83b2)))) (q (q (q (w 0x4660a086548227 0x740ca819d0411 0x10fc14b8440823b 0x20410284b503d6) (w 0x23e047811c825f 0x47612a87190499 0x23a0a0c0810bf5 0xe5c2af408f890e)) (q (w 0x6ec39941498b36 0x53604188150556 0xec06c80d30399 0x191a01dc4f3049a) (w 0x5d2069c65700f6 0x2e279879b0016 0x56645e81a704b9 0x1ee31b807b0c59))) (q (q (w 0x12aa0adc0d70461 0xac074415d8ef2 0xc3407e402b81c6 0x58e00180d681fb) (w 0x12c42db82590409 0x4c407c86cf0bb2 0xac02541318316 0x1f04204856d01d2)) (q (w 0x18c421386988097 0x56e001815a82d7 0x7140a382f5000d 0x200435f4147884e) (w 0x51e0558427028e 0x740b582750c69 0x7e00f862c82d7 0xe9412c80ed03d1))))) (q (q (q (q (w 0x1e2c01f81a882fb 0x79c0368063059a 0xb1430583a10f0e 0x13940b6862b015a) (w 0x5ec317403f803a 0x5ac318869f007e 0xc34043403f8c6a 0x18e023812303c2)) (q (w 0x12c40f582d702f9 0x81c2b087210412 0x7c08c406d815a 0x7e31a801d007e) (w 0x7422b808f025d 0xbc414d403f890e 0xc2409882cf0376 0x23c01f82af0616))) (q (q (w 0x7c079801d08ae 0x18b400e807b116e 0xd3c15080dc810f 0x18b2043c01d010e) (w 0xc600e8031116e 0x24c10240dd8c56 0x1e4407484b502de 0x121c00e845b04ca)) (q (w 0x24a097c13b015a 0x2040ec82af0616 0x141a049c48708b6 0x81405e84b1080e) (w 0x1b409d812f0126 0x116c06e80ad011e 0x7c043834f003a 0x55400e834f00f6)))) (q (q (q (w 0x74043845b0062 0x4c3914031803e 0x72009c0ad00e2 0x25c141406d88ae) (w 0x16542ad85cb014a 0x3c05680130b1a 0x2b407180e90056 0x1f5416a81608027)) (q (w 0xabc0e58533095a 0xfc094805f05c2 0x1b41a7801d090e 0xfe45b862b015a) (w 0x66c316805703f5 0xfe00e803f00bf 0x1ccc2e5801503e1 0x234417040158b56))) (q (q (w 0x4240a0406d82a2 0x23c2438001008a 0x1822038c01d08b6 0x1b200ac081002a) (w 0x52036c48708b6 0x1c403680810cce 0x116c0568487011e 0xd3c01f88b70c56)) (q (w 0xd3c03d801d00be 0x7c018801d00be 0x7940ab40158c6a 0x7e2a883770382) (w 0x1e34003805100dd 0x18c434f862c8063 0x2ec0ef86fc807f 0x1463ba86610d9e))))))) (q (q (q (q (q (q (w 0xac071857902c5 0x3f420487c10096 0x123c0c888c70eae 0x20c27980510e66) (w 0xf743f6404b8556 0xd0411f80190df2 0xeb404681110642 0x13cc01f862b111e)) (q (w 0xfc3154019802a 0x6600c80ad00bf 0x122036c0830451 0xec39985db0b22) (w 0x13cc11b824d01da 0xf6c330806d0152 0x6600a80190422 0x16432581470041))) (q (q (w 0xee00e801901a6 0x6431881470c6d 0x1be010864280b3 0x6401d824b00b2) (w 0x1a444054019803a 0x7422b804a8077 0x39a025c0150032 0x6ec2048033005e)) (q (w 0x4f40248733055e 0x1efc3e085950abe 0x2054283824d118e 0x13cc00e8457090e) (w 0x6402580a90146 0xbe00e807b002a 0xb2402683a70db5 0x1b405481d30abe)))) (q (q (q (w 0xf6c03b8661046e 0x13cc10f84910422 0x10440da81ce8067 0x20dc24583530882) (w 0x81c12a84b50b5a 0x168445d800d0412 0x83407180e90056 0x3600e808308ae)) (q (w 0x3da015c3af0285 0xc9427a839300ee 0x54c0ae404b87aa 0x16bc0f1802b0096) (w 0x16b42d585630b06 0x21d44438204809b 0x20c22b840b00f2 0x220202cc48b003a))) (q (q (w 0x12d411880e50132 0x21d4222844106a6 0x2bc0918409041e 0x1c600e84570916) (w 0x2430587490045 0x1dc06a855f052a 0x167c2c080fb00e2 0x1bc2ec85d70bb6)) (q (w 0x2bc09181c30496 0x2600e84570916 0xa0400d81370075 0x11cc2b785c900d2) (w 0x144c2c0857f0abe 0x13d4025807701be 0x1bc00483d5004a 0x122c057824b0066))))) (q (q (q (q (w 0x20c091804d00b2 0x7400684570386 0x11d418584a28013 0x70c026848b0012) (w 0x48c00e808308ae 0x5400c802f001a 0xb2004c015023a 0x239c07382990966)) (q (w 0x115c10688bb03a6 0x3605180a9003a 0x94203804f06b5 0x74c464826c8037) (w 0x2a422b80af08fe 0x3406d80250146 0x95428d4023803a 0x8c245804d02a6))) (q (q (w 0x36c012801b04ba 0x24054800d0246 0xbc22b81c3002a 0x17a004c01d0032) (w 0x2743be400d8026 0x21406081108027 0xe441f181d1094e 0x3e40928757037e)) (q (w 0x17d42c4879b091e 0x15f42bc858f0b46 0x3c07280d70aee 0x47427980030002) (w 0x127c15d40018106 0x6b403682e90366 0x40c1d887750eae 0x20c08e852b0752)))) (q (q (q (w 0xe318801d00f6 0x15841a0847501fd 0x18ac00080030dfa 0x1ec00a811d007e) (w 0x6006801d0012 0xe323824f0c79 0x1934322869f0c75 0xdb41528012801b)) (q (w 0x3e12781170546 0x2ac00787650c71 0x2b4004800d0006 0x4f2000c0010142) (w 0x81c2c7857d02b6 0xa6c25a85d10baa 0x1b40e382f111ae 0x115c40a811d029a))) (q (q (w 0xe00e807b003a 0x3cc316824f05ed 0x400a80090006 0x4ac00f80f48003) (w 0x142c272852b0c5e 0x18da001c01d069e 0x18bc02b806f025a 0x24000801d0006)) (q (w 0x74c0c04001802a 0x4ac0db81068007 0x18b4271836d07de 0x25c0a680728013) (w 0x157c071829b03da 0xf5c3e084090ba6 0x1140218757118e 0x1ccc005848f0322)))))) (q (q (q (q (q (w 0x1174041811d00a2 0x2e00e84f301da 0x142006c1050c59 0x11cc177400f8e66) (w 0x12445e83a3026e 0x3cc005401384ba 0x54000800d0c5e 0x1140a440098012)) (q (w 0x20542ef82a70aca 0x1b42d585ad0b4e 0x93446c808308ba 0x178a005c01d09e6) (w 0x6441f08047118e 0x2c0d7810b091e 0x93422e808301b2 0x3e2005c4f3003a))) (q (q (w 0x54c10081d911e2 0x36417486db0dfa 0x1fcc00982cd0746 0x284148828b0416) (w 0x13cc22e824d0016 0x53a00cc403003a 0x109c230812503c2 0x2ec021817109c2)) (q (w 0x1dd42c3855f0ebe 0x36439985630b4e 0x6e22e80570806 0x11d40e4808b04bd) (w 0x7ac12e88bd02b2 0x7404880570806 0x10c46386e2803f 0x36400d810b091e)))) (q (q (q (w 0x2c05480a3003e 0x13cc126845d0806 0x6600e80190122 0x22a40b8820104f9) (w 0x169c0a985870abe 0x13cc126845d0ac6 0x28c054801d0122 0x123c02180028037)) (q (w 0xe06c801b0216 0x5400080190011 0xa2c00980028033 0x244279824d08ba) (w 0x7405082cb0c76 0x128446d40038016 0x22f4012835b0202 0x3c03b80db01c2))) (q (q (w 0x21541ed889100da 0x117400181790422 0x7404884f3049a 0x400a80090032) (w 0x2600e807b0007 0x2e09c84b10499 0x133401b816d0445 0xf143a2806b097e)) (q (w 0x1394145820b062e 0x15c037800106ee 0x3e00e80030012 0x4e00e80210079) (w 0x82200cc0c50061 0x36c04d401b9166 0x1842b3802b0dee 0x4ec1ce86310386))))) (q (q (q (q (w 0x47c03b801b026e 0x9ec3a4801903aa 0x182c090811b08ba 0x155c00e81790246) (w 0x18bc00e850b09ca 0x2400786370026 0x6600a80010006 0x1604289804b02a5)) (q (w 0xb9c2d6818d0056 0x70c00584b1096a 0x5d200dc01d08ba 0x3442af86d5087a) (w 0x7446c845d01ca 0xb243bc88e8803f 0x3ec19380988047 0x9401185850ace))) (q (q (w 0x81c00f816f01be 0x6e0e1801b050a 0xd41ad83d90265 0x5cc0ec86d5081e) (w 0x80406d80e102ee 0x18c200fc0a90146 0x6c091860b004e 0x5e4005845d11b2)) (q (w 0x11740bc801f003a 0x2c12982510c6e 0x4c00e862f0032 0x40048003001e) (w 0xc7c0324001802a 0x6000860e8007 0x13840c14009816e 0x403386950e9a)))) (q (q (q (w 0x5c331400b8156 0x3e38583db0492 0xa432182d30cad 0x4e00e800b0012) (w 0x552007c00f0c79 0xf6c00e862b0006 0x4c004800b001e 0xc087862e8007)) (q (w 0x7fa001c0010d2a 0x4c000869507b6 0x74001800b0232 0x2c087819a8017) (w 0x1a5400e80030c6a 0x2001c62d0002 0x1a001c00301e2 0x49c02e8221013e))) (q (q (w 0x18d2007c0010017 0xadc447833d03f2 0x43415c84cd063a 0x1f0c35a80550d8a) (w 0x138c0b480b5017e 0x18ac00780a10002 0x41ba862f0012 0x3c1b8800a801f)) (q (w 0x1ab4003400b8002 0x3c00580b5017e 0x18aa000c62d0002 0x7400080050012) (w 0x600e800308ba 0xe00081a50cb9 0xa2c34884bd02fd 0x6f410d81ef028a)))))))) (q (q (q (q (q (w 0x22dc31a40058002 0x2406386348013 0x1f41a640098c66 0x3340d286bd0006) (w 0x3343388001079e 0xd22001c001079e 0xe414e84c9019a 0xa005c28b08d6)) (q (w 0xe31a800906f6 0x26000814b0195 0x84c067815f0009 0x30a002c0010436) (w 0x44059400f8002 0x181c162817101a2 0x409182c300c6 0x7bc0b280948023))) (q (q (w 0x16c00440138002 0x1d2409a8013000e 0x14c429860b0c6e 0x18c4007862f0022) (w 0x91419b80cd0162 0x3408a800503de 0x1422e80010006 0x142c00540058c66)) (q (w 0xdec00080050006 0xfec0534003800a 0x12ec23d80c9059a 0x8b409f8811047a) (w 0x40f983a1034a 0x1600180b90aaa 0x7cc25d878b014d 0x1494408847b0296)))) (q (q (q (w 0x2e42aa813f000a 0x1600081a50006 0x852004c00103e5 0x412b400b8002) (w 0x3e00081ee801b 0x692008c0010295 0x40b340138002 0x5e0008238802b)) (q (w 0x91200cc00104b5 0x410c401b8002 0x7e0008260803b 0x86a011c0010191) (w 0x40de40258002 0x60008212804f 0xbb2006c5b70019 0x400b801f04ee))) (q (q (w 0x222000c027004a 0x8c005401786da 0x64029400b8022 0x2a008c01d002a) (w 0x116c0aa400b801e 0xc1a786310c66 0x44a007c0010036 0x148c3698007098a)) (q (w 0x4c03f80050016 0x162aa84e30012 0x231c11d87bf0019 0x20543eb86db0082) (w 0x1431a80ef09e6 0xc317848700ea 0x18c422d862d0a56 0x5a002c0010036))))) (q (w 0x18d4279881504d2 0x18b422d800501d6 0x18dc000801b0c62 0x3c00186330042) (w 0x22 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1305,Z2429,Z3823⟩,⟨(R Z349 u69 69),(R (R (R Z1733 u33 33) u36 36) u50 50),Z2799,(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1998 101),(R u121 Z3137 121),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1038,(R u100 Z2267 100),Z3446,Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R u91 (R Z1390 u75 75) 91),Z2487,Z4041⟩,⟨Z459,(R u100 Z1797 100),(R u56 Z2863 56),Z459⟩,⟨Z777,(R u57 Z2070 57),(R Z3205 u122 122),Z777⟩,⟨(R u85 Z1103 85),Z2325,Z3506,(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R u21 Z1462 21),(R (R Z2616 u59 59) u179 179),Z4122⟩,⟨(R u78 Z497 78),(R u100 Z1870 100),(R u121 Z2938 121),(R u78 Z497 78)⟩,⟨Z920,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3260,Z920⟩,⟨(R u21 Z1144 21),Z2366,Z3612,(R u21 Z1144 21)⟩⟩,⟨⟨Z184,(R u78 Z1543 78),(R u114 (R u100 Z2676 100) 114),Z184⟩,⟨Z576,(R u101 Z1937 101),(R u121 (R u91 Z3040 91) 121),Z576⟩,⟨(R u91 Z971 91),(R Z2219 u75 75),Z3322,(R u91 Z971 91)⟩,⟨(R u56 Z1201 56),Z2399,Z3670,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2444,Z3872⟩,⟨Z401,(R u100 Z1751 100),(R u56 Z2812 56),Z401⟩,⟨(R u78 Z701 78),(R u56 Z2019 56),(R Z3155 u117 117),(R u78 Z701 78)⟩,⟨(R u21 Z1044 21),Z2276,Z3471,(R u21 Z1044 21)⟩⟩,⟨⟨Z87,(R u91 Z1422 91),(R u114 Z2586 114),Z4049⟩,⟨Z473,Z1809,(R (R (R u56 Z2884 56) u64 64) u184 184),Z473⟩,⟨(R u79 (R u78 Z805 78) 79),(R u121 Z2093 121),(R Z3210 u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1108 85),Z2335,Z3522,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1488 85),Z2636,Z4131⟩,⟨(R u78 Z502 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),(R u78 Z502 78)⟩,⟨(R u114 Z927 114),(R Z2167 u122 122),Z3291,(R u114 Z927 114)⟩,⟨(R u85 Z1166 85),(R u78 Z2371 78),Z3637,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1553,(R u100 Z2683 100),(R (R Z271 u5 5) u14 14)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1958,Z3097,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z982 91),(R u100 Z2251 100),Z3328,(R u91 Z982 91)⟩,⟨Z1235,(R u79 Z2412 79),Z3745,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1337 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3931⟩,⟨Z406,(R u114 Z1755 114),Z2823,Z406⟩,⟨(R u78 Z720 78),(R u100 Z2042 100),Z3178,(R u78 Z720 78)⟩,⟨(R u85 Z1062 85),(R u37 Z2287 37),Z3491,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1429 91),(R (R u114 Z2592 114) u122 122),(R (R Z4072 u32 32) u96 96)⟩,⟨(R Z480 u14 14),(R u100 Z1846 100),(R u57 Z2925 57),(R Z480 u14 14)⟩,⟨(R u79 Z812 79),(R u121 Z2106 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z812 79)⟩,⟨(R u85 Z1112 85),Z2346,Z3598,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1500,Z2644,Z4139⟩,⟨Z516,(R u37 Z1906 37),(R u121 Z3026 121),Z516⟩,⟨Z943,Z2181,(R (R Z3312 u96 96) u120 120),Z943⟩,⟨(R u85 Z1170 85),(R u78 Z2375 78),Z3644,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u91 (R u79 Z1591 79) 91),(R u100 Z2693 100),(R Z296 u69 69)⟩,⟨(R Z615 u75 75),(R u37 Z1969 37),Z3105,(R Z615 u75 75)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2256,Z3384,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),Z2416,Z3752,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1369 91),Z2478,(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z429 u137 137),Z1785,Z2851,(R Z429 u137 137)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z2050 100),(R (R Z3183 u58 58) u190 190),(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),Z3500,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1446 u96 96),Z2606,Z4114⟩,⟨(R u78 Z491 78),(R u100 Z1866 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z491 78)⟩,⟨Z894,Z2135,Z3246,Z894⟩,⟨(R u21 Z1133 21),Z2356,Z3604,(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R (R Z1524 u14 14) u32 32),(R u56 Z2654 56),Z4166⟩,⟨Z565,(R u37 Z1911 37),(R u121 Z3036 121),Z565⟩,⟨(R u91 Z967 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317,(R u91 Z967 91)⟩,⟨(R u56 Z1189 56),Z2387,Z3663,(R u56 Z1189 56)⟩⟩,⟨⟨Z333,(R u91 Z1597 91),(R (R Z2778 u50 50) u53 53),Z333⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1986 101),(R u57 Z3117 57),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1023,Z2261,Z3425,Z1023⟩,⟨(R u121 Z1280 121),(R u79 Z2424 79),Z3769,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2435,Z3854⟩,⟨(R Z375 u136 136),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z2803 u117 117) u120 120),(R Z375 u136 136)⟩,⟨(R u78 Z698 78),(R u101 Z2000 101),(R u121 Z3138 121),(R u78 Z698 78)⟩,⟨Z1039,Z2268,Z3447,Z1039⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R Z1391 u75 75) 91),Z2488,Z4043⟩,⟨Z462,(R u100 Z1799 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z462⟩,⟨Z795,(R u57 Z2074 57),(R Z3206 u122 122),Z795⟩,⟨(R u85 Z1104 85),Z2329,Z3517,(R u85 Z1104 85)⟩⟩,⟨⟨Z149,(R Z1470 u157 157),(R (R Z2618 u59 59) u179 179),Z4123⟩,⟨(R u78 Z498 78),(R u37 Z1873 37),(R u121 Z2939 121),(R u78 Z498 78)⟩,⟨(R u114 Z922 114),Z2152,Z3261,(R u114 Z922 114)⟩,⟨(R u85 Z1156 85),Z2367,Z3613,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1544,(R u114 Z2677 114),(R u100 Z185 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1939 101),(R u121 (R u91 Z3041 91) 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z972,(R Z2220 u75 75),Z3323,Z972⟩,⟨(R Z1203 u32 32),(R Z2404 u15 15),Z3689,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,Z2450,(R (R Z3903 u32 32) u96 96)⟩,⟨Z403,(R u114 (R u100 Z1752 100) 114),(R u56 Z2813 56),Z403⟩,⟨(R u78 Z703 78),(R u56 Z2025 56),Z3158,(R u78 Z703 78)⟩,⟨(R u21 Z1050 21),(R u37 Z2278 37),Z3475,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1423 91),(R (R u114 Z2588 114) u122 122),(R (R Z4068 u32 32) u96 96)⟩,⟨Z474,Z1811,(R (R (R u56 Z2885 56) u64 64) u184 184),Z474⟩,⟨(R u79 (R u78 Z807 78) 79),(R u121 Z2096 121),Z3211,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1109 85),Z2340,Z3524,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1490 85),Z2639,Z4132⟩,⟨(R u78 Z503 78),(R u101 Z1895 101),(R u121 Z2943 121),(R u78 Z503 78)⟩,⟨(R u114 Z929 114),(R Z2168 u122 122),Z3293,(R u114 Z929 114)⟩,⟨(R u85 Z1167 85),Z2372,Z3639,(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1574 u15 15) u27 27) u32 32),(R u114 (R u100 Z2687 100) 114),(R u78 Z284 78)⟩,⟨(R Z612 u75 75),(R u37 Z1959 37),(R Z3099 u122 122),(R Z612 u75 75)⟩,⟨(R Z985 u81 81),Z2252,Z3351,(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2413,Z3746,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1338 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3933⟩,⟨(R u1 Z408 1),(R u114 Z1758 114),Z2824,(R u1 Z408 1)⟩,⟨(R u78 Z723 78),(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z723 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2299 u173 173),Z3493,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1430 91),(R (R u114 Z2593 114) u122 122),(R (R Z4076 u32 32) u96 96)⟩,⟨(R Z484 u14 14),(R u100 Z1853 100),(R u57 Z2926 57),(R Z484 u14 14)⟩,⟨(R u78 Z814 78),(R u121 Z2109 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z814 78)⟩,⟨Z1129,(R Z2351 u14 14),Z3601,Z1129⟩⟩,⟨⟨Z175,Z1507,Z2645,Z4140⟩,⟨Z521,(R u37 Z1907 37),(R u121 Z3027 121),Z521⟩,⟨Z946,Z2188,(R (R Z3314 u96 96) u120 120),Z946⟩,⟨(R u85 Z1171 85),Z2382,Z3645,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u91 Z1592 91),Z2753,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z616 u75 75),(R u37 Z1970 37),(R u57 Z3106 57),(R Z616 u75 75)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2257 100),Z3412,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),(R u79 Z2417 79),Z3756,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u91 Z1372 91),Z2482,Z4025⟩,⟨(R u65 Z441 65),(R (R Z1787 u33 33) u36 36),Z2852,(R u65 Z441 65)⟩,⟨(R u79 Z774 79),(R u100 Z2055 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z774 79)⟩,⟨(R u21 Z1081 21),(R u101 Z2316 101),Z3501,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),Z2610,Z4115⟩,⟨(R u78 Z492 78),(R u100 Z1867 100),(R u121 Z2935 121),(R u78 Z492 78)⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3252,Z897⟩,⟨(R u21 Z1140 21),Z2361,Z3608,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1532 78),Z2656,(R u100 Z180 100)⟩,⟨Z566,(R u37 Z1912 37),(R u121 Z3037 121),Z566⟩,⟨Z968,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318,Z968⟩,⟨(R u56 Z1192 56),Z2388,Z3665,(R u56 Z1192 56)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 (R u79 Z1598 79) 91),(R u114 Z2796 114),(R u79 Z334 79)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1995 101),(R u57 Z3118 57),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1024,(R u100 Z2263 100),Z3427,Z1024⟩,⟨Z1288,(R u79 Z2426 79),Z3773,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2437,Z3866⟩,⟨(R Z376 u136 136),(R u100 Z1749 100),Z2806,(R Z376 u136 136)⟩,⟨(R u78 Z699 78),Z2009,(R u121 Z3143 121),(R u78 Z699 78)⟩,⟨Z1040,(R u100 Z2269 100),Z3449,Z1040⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R Z1392 u75 75) 91),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4047⟩,⟨Z463,(R u100 Z1800 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z463⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u57 Z2076 57),(R Z3207 u122 122),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1106 85),Z2330,Z3519,(R u85 Z1106 85)⟩⟩,⟨⟨Z155,(R u85 Z1475 85),(R (R Z2619 u59 59) u179 179),Z4124⟩,⟨Z500,(R u37 Z1875 37),(R u121 Z2940 121),Z500⟩,⟨(R u114 Z924 114),(R Z2164 u122 122),Z3262,(R u114 Z924 114)⟩,⟨(R u85 Z1157 85),(R u78 Z2368 78),Z3632,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u78 Z1545 78),(R u100 Z2681 100),(R u100 Z186 100)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1941 101),Z3052,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z979 91),(R Z2221 u75 75),Z3325,(R u91 Z979 91)⟩,⟨Z1214,(R Z2406 u15 15),Z3690,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1328,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3922⟩,⟨Z404,(R u100 Z1753 100),(R u56 Z2814 56),Z404⟩,⟨(R u78 Z715 78),(R u56 Z2031 56),Z3166,(R u78 Z715 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2281 37),Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1424 91),(R (R u114 Z2589 114) u122 122),(R (R Z4069 u32 32) u96 96)⟩,⟨Z475,(R Z1817 u97 97),(R u57 Z2923 57),Z475⟩,⟨(R u79 Z808 79),(R u121 Z2100 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z808 79)⟩,⟨(R u85 Z1110 85),Z2341,Z3525,(R u85 Z1110 85)⟩⟩,⟨⟨Z172,(R u85 Z1493 85),Z2641,Z4134⟩,⟨(R u78 Z504 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2944 121),(R u78 Z504 78)⟩,⟨(R Z930 u81 81),(R Z2169 u122 122),Z3296,(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),(R u78 Z2373 78),Z3641,(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1576 u15 15) u27 27) u32 32),(R u114 Z2688 114),(R u78 Z287 78)⟩,⟨(R Z613 u75 75),(R u37 Z1960 37),(R Z3100 u122 122),(R Z613 u75 75)⟩,⟨Z989,(R u100 Z2254 100),Z3353,Z989⟩,⟨(R u57 Z1245 57),Z2414,Z3747,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1339 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3938⟩,⟨(R u1 Z420 1),Z1765,Z2849,(R u1 Z420 1)⟩,⟨(R u79 (R Z771 u75 75) 79),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3495,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1435,Z2594,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u78 Z486 78),(R u100 Z1859 100),(R u57 Z2927 57),(R u78 Z486 78)⟩,⟨(R u78 Z816 78),(R Z2112 u97 97),Z3239,(R u78 Z816 78)⟩,⟨(R u21 Z1130 21),(R Z2353 u14 14),Z3602,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1518,Z2647,Z4152⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1908 37),(R u121 Z3028 121),(R (R Z533 u15 15) u27 27)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u120 120),(R (R Z957 u17 17) u27 27)⟩,⟨Z1182,Z2383,Z3651,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1595 79),(R u56 Z2767 56),(R u79 Z331 79)⟩,⟨Z617,(R u37 Z1972 37),(R u57 Z3111 57),Z617⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2258 100),Z3417,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u79 Z2418 79),Z3757,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 (R Z1388 u75 75) 91),Z2483,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z450 65),(R (R Z1788 u33 33) u36 36),(R (R Z2855 u117 117) u120 120),(R u65 Z450 65)⟩,⟨(R u79 (R Z775 u75 75) 79),Z2064,Z3198,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3503,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1456 21),Z2613,Z4117⟩,⟨Z495,(R u100 Z1868 100),(R u121 Z2936 121),Z495⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3258,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1142 21),(R u78 Z2362 78),Z3609,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1533,(R u56 Z2665 56),(R u100 Z182 100)⟩,⟨Z567,(R u37 Z1913 37),(R u121 (R u91 Z3038 91) 121),Z567⟩,⟨Z969,Z2217,Z3319,Z969⟩,⟨Z1194,Z2390,Z3666,Z1194⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1599 79),(R u114 Z2797 114),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1996 101),(R Z3129 u53 53),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1036,(R u100 Z2264 100),Z3430,Z1036⟩,⟨Z1294,(R u79 Z2427 79),Z3774,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3868⟩,⟨(R Z379 u136 136),(R u114 (R u100 Z1750 100) 114),(R u56 Z2811 56),(R Z379 u136 136)⟩,⟨(R u78 Z700 78),Z2011,(R u121 Z3144 121),(R u78 Z700 78)⟩,⟨Z1041,Z2272,Z3469,Z1041⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R Z1393 u75 75) 91),(R u121 (R u114 Z2516 114) 121),Z4048⟩,⟨Z469,(R u100 Z1801 100),(R (R (R u56 Z2883 56) u64 64) u184 184),Z469⟩,⟨(R u79 (R u78 Z804 78) 79),(R u57 Z2080 57),(R Z3209 u122 122),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1107 85),Z2332,Z3521,(R u85 Z1107 85)⟩⟩,⟨⟨Z158,(R u85 Z1484 85),Z2630,Z4126⟩,⟨Z501,(R u37 Z1879 37),(R u121 Z2941 121),Z501⟩,⟨(R u114 Z925 114),(R Z2166 u122 122),Z3263,(R u114 Z925 114)⟩,⟨(R u85 Z1159 85),(R u78 Z2370 78),Z3635,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u78 Z1546 78),Z2682,(R u100 Z187 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1957,Z3096,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z980 91),(R Z2222 u75 75),Z3327,(R u91 Z980 91)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2409,Z3742,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1336 u122 122),(R (R Z2457 u44 44) u176 176),(R (R Z3925 u32 32) u96 96)⟩,⟨Z405,(R u114 (R u100 Z1754 100) 114),(R u56 Z2815 56),Z405⟩,⟨(R u78 Z719 78),(R Z2033 u36 36),Z3168,(R u78 Z719 78)⟩,⟨(R u85 Z1060 85),(R u37 Z2284 37),Z3489,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1428 91),(R (R u114 Z2591 114) u122 122),(R (R Z4070 u32 32) u96 96)⟩,⟨Z479,(R u100 Z1845 100),(R u57 Z2924 57),Z479⟩,⟨(R u79 Z810 79),(R u121 Z2102 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z810 79)⟩,⟨(R u85 Z1111 85),Z2343,Z3545,(R u85 Z1111 85)⟩⟩,⟨⟨Z173,Z1496,Z2642,Z4138⟩,⟨Z505,Z1905,(R (R u121 Z2945 121) u122 122),Z505⟩,⟨Z936,Z2170,Z3302,Z936⟩,⟨(R u85 Z1169 85),(R u78 Z2374 78),Z3642,(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1578 u15 15) u27 27) u32 32),(R u114 (R u100 Z2689 100) 114),(R u78 Z288 78)⟩,⟨(R Z614 u75 75),(R u37 Z1961 37),(R Z3102 u122 122),(R Z614 u75 75)⟩,⟨Z1001,Z2255,Z3376,Z1001⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u79 Z2415 79),Z3749,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1340 u122 122),Z2467,Z3939⟩,⟨(R u1 Z421 1),Z1782,Z2850,(R u1 Z421 1)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u100 Z2048 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1078 21),(R u101 Z2307 101),Z3496,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1440,Z2600,(R (R Z4078 u32 32) u96 96)⟩,⟨Z489,(R u100 Z1865 100),(R u57 Z2928 57),Z489⟩,⟨Z883,Z2117,Z3245,Z883⟩,⟨(R u21 Z1131 21),(R Z2354 u14 14),Z3603,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1521 u14 14) u32 32),(R u56 Z2652 56),Z4153⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1910 37),(R u121 (R u91 Z3029 91) 121),(R (R Z538 u15 15) u27 27)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3316 u96 96) u120 120),(R (R Z962 u17 17) u27 27)⟩,⟨Z1188,Z2385,Z3661,Z1188⟩⟩,⟨⟨Z332,(R u91 (R u79 Z1596 79) 91),(R u56 Z2768 56),Z332⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1973 37),(R u57 Z3112 57),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2260 100),Z3424,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u79 Z2421 79),Z3765,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1389 91),Z2484,Z4039⟩,⟨(R Z455 u75 75),(R u100 Z1796 100),(R (R Z2856 u117 117) u120 120),(R Z455 u75 75)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u57 Z2067 57),Z3199,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u21 Z1085 21),(R u101 Z2320 101),Z3505,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1458 21),(R (R Z2615 u59 59) u179 179),Z4121⟩,⟨(R u78 Z496 78),(R u100 Z1869 100),(R u121 Z2937 121),(R u78 Z496 78)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3259,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1143 21),(R u78 Z2365 78),Z3610,(R u21 Z1143 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1536 78),(R u114 Z2675 114),(R u100 Z183 100)⟩,⟨Z570,(R u101 Z1934 101),(R u121 Z3039 121),Z570⟩,⟨(R u91 Z970 91),(R Z2218 u75 75),Z3321,(R u91 Z970 91)⟩,⟨(R u56 Z1195 56),Z2394,Z3668,(R u56 Z1195 56)⟩⟩,⟨⟨(R u79 Z346 79),Z1712,(R u114 Z2798 114),(R u79 Z346 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1997 101),(R u121 Z3132 121),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1037,(R u100 Z2266 100),Z3445,Z1037⟩,⟨Z1296,(R u79 Z2428 79),Z3816,Z1296⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
