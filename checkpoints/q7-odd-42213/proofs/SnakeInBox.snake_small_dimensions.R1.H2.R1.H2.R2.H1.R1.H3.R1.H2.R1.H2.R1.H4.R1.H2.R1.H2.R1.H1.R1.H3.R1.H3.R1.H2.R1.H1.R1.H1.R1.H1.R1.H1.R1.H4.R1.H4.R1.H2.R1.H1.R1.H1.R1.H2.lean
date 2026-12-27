import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2613013 : Store4 := (node (node (node (node (node (lf 57349) (lf 139100905971869) (lf 16980484269) (lf 139652339056726)) (node (lf 117108525670547) (lf 1679555) (lf 16980599003) (lf 117108525670547)) (node (lf 468396903785332744) (lf 50583239688212) (lf 3293521) (lf 468396903785332744)) (node (lf 12148170899) (lf 140202833862875) (lf 138549740404776) (lf 12148170899))) (node (node (lf 11074117765) (lf 106115624304824) (lf 140203773452495) (lf 139654620758136)) (node (lf 14429642899) (lf 14027432133) (lf 2089087) (lf 14429642899)) (node (lf 128655344124076) (lf 999917878962176198) (lf 12080775220) (lf 128655344124076)) (node (lf 9002839869819446395028) (lf 1099008067021586596) (lf 1572936) (lf 9002839869819446395028))) (node (node (lf 13355901063) (lf 46734143692805) (lf 811059) (lf 13355901063)) (node (lf 6375858199) (lf 14027448519) (lf 3326211) (lf 6375858199)) (node (lf 1433647) (lf 14967070931) (lf 14228357204) (lf 1433647)) (node (lf 16711622825) (lf 1071984270166999238) (lf 1835075) (lf 16711622825))) (node (node (lf 3422740499) (lf 98531217785703672605851654) (lf 2072821) (lf 3422740499)) (node (lf 11611185285) (lf 6107603027) (lf 3211569) (lf 11611185285)) (node (lf 167129056133164) (lf 139103322218701) (lf 15435874339) (lf 167129056133164)) (node (lf 1423171021246464044) (lf 2040041) (lf 16912449608) (lf 1423171021246464044)))) (node (node (node (lf 1204357) (lf 8523341883) (lf 15906480301) (lf 16644833400)) (node (lf 117110136348821) (lf 1794255) (lf 16846119099) (lf 117110136348821)) (node (lf 101716168319113) (lf 9003002018649834406036) (lf 3228003) (lf 101716168319113)) (node (lf 33538661720085) (lf 140202699612375) (lf 13087703092) (lf 33538661720085))) (node (node (lf 13221798021) (lf 1597507) (lf 16040960209) (lf 13221798021)) (node (lf 1476558856) (lf 15906480325) (lf 140204511707358) (lf 1476558856)) (node (lf 7315267629) (lf 123709622509781) (lf 14362476630) (lf 7315267629)) (node (lf 12416508055) (lf 1099008067021340836) (lf 15436611686) (lf 12416508055))) (node (node (lf 4899020807) (lf 117111747289221) (lf 2007267) (lf 4899020807)) (node (lf 811043) (lf 16040714439) (lf 3260709) (lf 811043)) (node (lf 4228243495) (lf 1810525) (lf 1278059) (lf 4228243495)) (node (lf 4501284810151336230938) (lf 1071983720075411622) (lf 1597547) (lf 4501284810151336230938))) (node (node (lf 14161191059) (lf 1035941177349128326) (lf 2007221) (lf 14161191059)) (node (lf 56628003282983) (lf 102157552558725185994768402) (lf 3277117) (lf 56628003282983)) (node (lf 12953460911) (lf 121510330736797) (lf 17046683683) (lf 12953460911)) (node (lf 139101174472891) (lf 909419) (lf 126458065109076) (lf 139101174472891)))) (node (node (node (lf 1597587) (lf 12953575599) (lf 13503516619794991923246) (lf 136354877866086)) (node (lf 1237015) (lf 1053962173398220994) (lf 68727664771132) (lf 1237015)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3244399) (lf 8560118009301034123400)) (node (lf 32988905898004) (lf 1013431976714764496) (lf 15033860148) (lf 32988905898004))) (node (node (lf 4764917767) (lf 811075) (lf 1071986469257216176) (lf 4764917767)) (node (lf 119859250946194) (lf 8707854109071898083468) (lf 1148555359906676926) (lf 119859250946194)) (node (lf 12685025453) (lf 123159866687700) (lf 16644178040) (lf 12685025453)) (node (lf 101167016493206) (lf 56631493189671) (lf 16913006716) (lf 101167016493206))) (node (node (lf 95118293082253) (lf 1630279) (lf 2056403) (lf 95118293082253)) (node (lf 10773096719422698307588) (lf 184723389923404) (lf 3326247) (lf 10773096719422698307588)) (node (lf 12819243183) (lf 123709890978005) (lf 11274616867) (lf 12819243183)) (node (lf 12819325083) (lf 57731273269289) (lf 17046683715) (lf 12819325083))) (node (node (lf 7748434236364146507923) (lf 468418346611163204) (lf 136905574121656) (lf 7748434236364146507923)) (node (lf 11745435815) (lf 14698602707) (lf 3342661) (lf 11745435815)) (node (lf 12953460905) (lf 69825364451415) (lf 13087604776) (lf 12953460905)) (node (lf 106115557138605) (lf 1958123) (lf 138552693194836) (lf 106115557138605)))) (node (node (node (lf 10000343173) (lf 17114325167) (lf 16040911023) (lf 16644923512)) (node (lf 712727) (lf 7315529805) (lf 1139548161054703804) (lf 712727)) (node (lf 10994736881380318609442) (lf 47834259308566) (lf 3252619) (lf 10994736881380318609442)) (node (lf 134702322458773) (lf 123709823844560) (lf 138550545711156) (lf 134702322458773))) (node (node (lf 11208302727) (lf 1859779) (lf 1007715) (lf 11208302727)) (node (lf 990895282651824268) (lf 7449747535) (lf 3227907) (lf 990895282651824268)) (node (lf 15906218149) (lf 6376104027) (lf 12080873524) (lf 15906218149)) (node (lf 12416622761) (lf 468430992672604198) (lf 14227767363) (lf 12416622761))) (node (node (lf 113261375774854) (lf 47833655336967) (lf 16980582645) (lf 113261375774854)) (node (lf 99517145063557) (lf 14027432081) (lf 3260715) (lf 99517145063557)) (node (lf 16040452263) (lf 121510733455517) (lf 589859) (lf 16040452263)) (node (lf 9224227824150620029082) (lf 15638257833) (lf 1835080) (lf 9224227824150620029082))) (node (node (lf 3556941829) (lf 745549) (lf 8389615707) (lf 3556941829)) (node (lf 15503581351) (lf 1744981) (lf 3244363) (lf 15503581351)) (node (lf 3959857203) (lf 6376054863) (lf 15033761832) (lf 3959857203)) (node (lf 139101174472877) (lf 2072813) (lf 14362173526) (lf 139101174472877))))) (node (node (node (node (lf 548871) (lf 139100905906333) (lf 15906480301) (lf 15436873830)) (node (lf 117110136283283) (lf 1794253) (lf 16980598971) (lf 117110136283283)) (node (lf 468400752277372936) (lf 121510599237829) (lf 3277139) (lf 468400752277372936)) (node (lf 1532083) (lf 123710025162959) (lf 139649252048936) (lf 1532083))) (node (node (lf 13221601413) (lf 106115624304816) (lf 140203773452463) (lf 139654889193596)) (node (lf 14429642887) (lf 14832771277) (lf 69827176546398) (lf 14429642887)) (node (lf 1417261) (lf 999917878962176150) (lf 1573008) (lf 1417261)) (node (lf 9002857884217955877012) (lf 1062977070576468132) (lf 14228652116) (lf 9002857884217955877012))) (node (node (lf 13356032135) (lf 11953832472922519257092) (lf 679987) (lf 13356032135)) (node (lf 303139) (lf 14966989007) (lf 3350935) (lf 303139)) (node (lf 3288719399) (lf 14967070875) (lf 14362574934) (lf 3288719399)) (node (lf 106115288703145) (lf 1071984270166999206) (lf 1835203) (lf 106115288703145))) (node (node (lf 5570224147) (lf 127008023109831) (lf 16980549845) (lf 5570224147)) (node (lf 12148056197) (lf 5704933395) (lf 3277107) (lf 12148056197)) (node (lf 106114751783081) (lf 123709890863261) (lf 1925155) (lf 106114751783081)) (node (lf 1423205656064114732) (lf 1908905) (lf 17046683720) (lf 1423205656064114732)))) (node (node (node (lf 1597573) (lf 8523341871) (lf 1957999) (lf 16913268860)) (node (lf 117110136283269) (lf 1925327) (lf 2072701) (lf 117110136283269)) (node (lf 8560118009301034123428) (lf 9002984002601856041108) (lf 3178861) (lf 8560118009301034123428)) (node (lf 32988906012708) (lf 140202699579599) (lf 12080185396) (lf 32988906012708))) (node (node (lf 1105927) (lf 565315) (lf 16040927409) (lf 1105927)) (node (lf 1269787) (lf 13758931085) (lf 140204511707326) (lf 1269787)) (node (lf 7315234853) (lf 136903762043093) (lf 1835152) (lf 7315234853)) (node (lf 12819161239) (lf 1892455) (lf 1572971) (lf 12819161239))) (node (node (lf 2751537157) (lf 13758931077) (lf 2007251) (lf 2751537157)) (node (lf 1351717) (lf 16040845519) (lf 3309861) (lf 1351717)) (node (lf 7449468967) (lf 68725718605909) (lf 16644276344) (lf 7449468967)) (node (lf 12819341499) (lf 1908841) (lf 16644595832) (lf 12819341499))) (node (node (lf 10403111059) (lf 1035945575395639430) (lf 16443416757) (lf 10403111059)) (node (lf 56627600613383) (lf 14430150867) (lf 3350935) (lf 56627600613383)) (node (lf 106114751766697) (lf 139103053717661) (lf 98967321215016) (lf 106114751766697)) (node (lf 103916399665309) (lf 876643) (lf 14227955796) (lf 103916399665309)))) (node (node (node (lf 106662426886276) (lf 17114341567) (lf 13503584176538449985582) (lf 138553901154406)) (node (lf 188435) (lf 1679437) (lf 68726725247036) (lf 188435)) (node (lf 8560118009301034107016) (lf 52232641372183) (lf 3285391) (lf 8560118009301034107016)) (node (lf 103916265447589) (lf 123709958095064) (lf 126455917625396) (lf 103916265447589))) (node (node (lf 4765048839) (lf 1614019) (lf 130857723101360) (lf 4765048839)) (node (lf 990878240020267148) (lf 1695823) (lf 3162371) (lf 990878240020267148)) (node (lf 15906250925) (lf 136354006221012) (lf 17046831230) (lf 15906250925)) (node (lf 104465954029718) (lf 61029808136231) (lf 17047224446) (lf 104465954029718))) (node (node (lf 112710479126669) (lf 47834058006599) (lf 2056371) (lf 112710479126669)) (node (lf 10773132750418740527108) (lf 15101206735) (lf 3162411) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 139103322218715) (lf 12080021539) (lf 16040468655)) (node (lf 16845889723) (lf 66527500509225) (lf 17047249022) (lf 16845889723))) (node (node (lf 1220629) (lf 468414498119122952) (lf 136905573990584) (lf 1220629)) (node (lf 127005338443943) (lf 14430134419) (lf 3342663) (lf 127005338443943)) (node (lf 11879653521) (lf 6376087639) (lf 11274879016) (lf 11879653521)) (node (lf 106115557138589) (lf 2056427) (lf 139652204838996) (lf 106115557138589)))) (node (node (node (lf 11074084997) (lf 106115691421873) (lf 17114718415) (lf 17046683755)) (node (lf 5838659591) (lf 6241755205) (lf 1139548161054572732) (lf 5838659591)) (node (lf 1433773) (lf 51682885550102) (lf 3187075) (lf 1433773)) (node (lf 6936804533563976614036) (lf 13060772241828601151522) (lf 139650057355316) (lf 6936804533563976614036))) (node (node (lf 13355786375) (lf 1613893) (lf 1007699) (lf 13355786375)) (node (lf 516119) (lf 6375989319) (lf 3252619) (lf 516119)) (node (lf 15906349229) (lf 6376087635) (lf 1573020) (lf 15906349229)) (node (lf 16711622837) (lf 495453140528185382) (lf 14228676692) (lf 16711622837))) (node (node (lf 936845489248256140) (lf 56629748359175) (lf 2040053) (lf 936845489248256140)) (node (lf 12148088997) (lf 15101206673) (lf 3309867) (lf 12148088997)) (node (lf 16040583343) (lf 123709890928845) (lf 14227767331) (lf 16040583343)) (node (lf 1548349) (lf 16712016103) (lf 15435874376) (lf 1548349))) (node (node (lf 5704425477) (lf 647235) (lf 8389615675) (lf 5704425477)) (node (lf 15503515783) (lf 50583239802948) (lf 3293515) (lf 15503515783)) (node (lf 3557187603) (lf 8523604055) (lf 126455112319016) (lf 3557187603)) (node (lf 139101174472861) (lf 1941709) (lf 15772336214) (lf 139101174472861))))) (node (node (node (node (lf 9518817198302440767492) (lf 9298023808194401697964) (lf 16980484301) (lf 1835115)) (node (lf 99516339626117) (lf 1925325) (lf 17114816731) (lf 99516339626117)) (node (lf 468400752277356552) (lf 9003002018649834406084) (lf 3178845) (lf 468400752277356552)) (node (lf 1466515) (lf 140202833862871) (lf 12886376500) (lf 1466515))) (node (node (lf 11074183301) (lf 106115624272048) (lf 131407143362735) (lf 11074183301)) (node (lf 117657878806662) (lf 15906513101) (lf 69827176546366) (lf 117657878806662)) (node (lf 3288703013) (lf 972895731106496662) (lf 1597584) (lf 3288703013)) (node (lf 9002857885867424645268) (lf 1099005867595432100) (lf 14362869846) (lf 9002857885867424645268))) (node (node (lf 1122313) (lf 11953868503918561476612) (lf 67076786634802) (lf 1122313)) (node (lf 319523) (lf 16040730831) (lf 3178789) (lf 319523)) (node (lf 4228259887) (lf 14698569883) (lf 1835164) (lf 4228259887)) (node (lf 1531963) (lf 1044962122311188646) (lf 15435874371) (lf 1531963))) (node (node (lf 10134659219) (lf 127008023044231) (lf 16980549813) (lf 10134659219)) (node (lf 810742502202318980) (lf 6107619411) (lf 3178813) (lf 810742502202318980)) (node (lf 11879702697) (lf 139103322218653) (lf 16643981347) (lf 11879702697)) (node (lf 106115557187765) (lf 16712016041) (lf 117661971955796) (lf 106115557187765)))) (node (node (node (lf 1204359) (lf 12953575611) (lf 69826438291535) (lf 17047486590)) (node (lf 810733704834072708) (lf 1794243) (lf 68727664902236) (lf 810733704834072708)) (node (lf 8560081976655523119240) (lf 9003002017000365523092) (lf 3342701) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 1144036915530088654) (lf 116560312827956) (lf 32988906012692))) (node (node (lf 4764803079) (lf 581699) (lf 130857723298000) (lf 4764803079)) (node (lf 120407060603027) (lf 15906611405) (lf 140204511576254) (lf 120407060603027)) (node (lf 7315365933) (lf 136904298930391) (lf 15436218470) (lf 7315365933)) (node (lf 104465954128038) (lf 61029942616135) (lf 1925312) (lf 104465954128038))) (node (node (lf 4899020805) (lf 14295801989) (lf 2007219) (lf 4899020805)) (node (lf 29140078370853) (lf 16040714383) (lf 3326245) (lf 29140078370853)) (node (lf 7449600047) (lf 68725718556749) (lf 16912711804) (lf 7449600047)) (node (lf 12685107355) (lf 66527500755017) (lf 16912449603) (lf 12685107355))) (node (node (lf 14161207443) (lf 57729259987013) (lf 2039929) (lf 14161207443)) (node (lf 10846892702916925472774) (lf 14698586323) (lf 3178821) (lf 10846892702916925472774)) (node (lf 11879686313) (lf 139103053652125) (lf 12886278184) (lf 11879686313)) (node (lf 139100906021045) (lf 1007723) (lf 15772319828) (lf 139100906021045)))) (node (node (node (lf 4630585349) (lf 140200686117039) (lf 17114718439) (lf 139653412798566)) (node (lf 5838659603) (lf 5436448837) (lf 139105067180221) (lf 5838659603)) (node (lf 876589) (lf 51682885648454) (lf 3309935) (lf 876589)) (node (lf 101716973625493) (lf 123709958095056) (lf 12080472116) (lf 101716973625493))) (node (node (lf 9597689991) (lf 1630403) (lf 130857454665904) (lf 9597689991)) (node (lf 990895282651873428) (lf 5436465223) (lf 3187075) (lf 990895282651873428)) (node (lf 12684992677) (lf 136354476007636) (lf 1277987) (lf 12684992677)) (node (lf 104465551376534) (lf 495453140528414790) (lf 589891) (lf 104465551376534))) (node (node (lf 112711552966797) (lf 56630151028807) (lf 1859763) (lf 112711552966797)) (node (lf 99517413531813) (lf 123709085573265) (lf 3195179) (lf 99517413531813)) (node (lf 12819226791) (lf 123709890977949) (lf 1572899) (lf 12819226791)) (node (lf 12550824091) (lf 1908967) (lf 14227767368) (lf 12550824091))) (node (node (lf 3556941843) (lf 468418346611163144) (lf 2056315) (lf 3556941843)) (node (lf 11342766215) (lf 14698569875) (lf 3162443) (lf 11342766215)) (node (lf 12953460881) (lf 8523604059) (lf 116559507521576) (lf 12953460881)) (node (lf 139101174472885) (lf 1941613) (lf 15034138710) (lf 139101174472885)))) (node (node (node (lf 13221568645) (lf 106115557171377) (lf 17114718383) (lf 17047576702)) (node (lf 5838659603) (lf 7315497029) (lf 1139548160517701820) (lf 5838659603)) (node (lf 1925293) (lf 122610110881991) (lf 3219847) (lf 1925293)) (node (lf 9002857885867424759972) (lf 1892579) (lf 1572931) (lf 9002857885867424759972))) (node (node (lf 11208351879) (lf 46734412161093) (lf 1007667) (lf 11208351879)) (node (lf 778263) (lf 7449731143) (lf 3260675) (lf 778263)) (node (lf 15906218125) (lf 14967087323) (lf 1597596) (lf 15906218125)) (node (lf 12953526441) (lf 128108608413863) (lf 14362001475) (lf 12953526441))) (node (node (lf 936845489248256136) (lf 56630687948871) (lf 16712114389) (lf 936845489248256136)) (node (lf 99517413499013) (lf 1728595) (lf 3326251) (lf 99517413499013)) (node (lf 16040452239) (lf 139103322218709) (lf 14362001443) (lf 16040452239)) (node (lf 68723570860085) (lf 15638257833) (lf 876616) (lf 68723570860085))) (node (node (lf 5704687637) (lf 12175328519692063703106) (lf 8523833403) (lf 5704687637)) (node (lf 1035923583082487942) (lf 50583239802900) (lf 3342667) (lf 1035923583082487942)) (node (lf 11289668610479358230546) (lf 8523604047) (lf 11275165736) (lf 11289668610479358230546)) (node (lf 103915996946589) (lf 1941677) (lf 136353804124246) (lf 103915996946589))))) (node (node (node (node (lf 1106053) (lf 1564735) (lf 16980484269) (lf 1925344)) (node (lf 117108525670533) (lf 1695939) (lf 17114816699) (lf 117108525670533)) (node (lf 128104984289445) (lf 8117540287063797563540) (lf 3318163) (lf 128104984289445)) (node (lf 1482805) (lf 140202833862863) (lf 12080144436) (lf 1482805))) (node (node (lf 13221666949) (lf 106115490054320) (lf 9372022478413690945710) (lf 13221666949)) (node (lf 1543675913) (lf 14832738501) (lf 69827176415294) (lf 1543675913)) (node (lf 4094042157) (lf 999917328870719638) (lf 1179720) (lf 4094042157)) (node (lf 12819308711) (lf 1099008066618687652) (lf 1835200) (lf 12819308711))) (node (node (lf 2751537159) (lf 14295867589) (lf 2056437) (lf 2751537159)) (node (lf 417827) (lf 14966972615) (lf 3227941) (lf 417827)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 15436316774) (lf 7449485359)) (node (lf 4228358203) (lf 1071984270166769830) (lf 15436636262) (lf 4228358203))) (node (node (lf 10403094675) (lf 963883583311200390) (lf 2007253) (lf 10403094675)) (node (lf 1368103) (lf 5839151123) (lf 3244349) (lf 1368103)) (node (lf 106114751783057) (lf 139103053717709) (lf 16912449571) (lf 106114751783057)) (node (lf 106115557187741) (lf 893035) (lf 15034122324) (lf 106115557187741)))) (node (node (node (lf 1597575) (lf 140200686117051) (lf 69826438291503) (lf 15435915366)) (node (lf 954862087049461892) (lf 1925339) (lf 68727664902204) (lf 954862087049461892)) (node (lf 8560118005452542083208) (lf 9003002018649834291348) (lf 3211631) (lf 8560118005452542083208)) (node (lf 29140413874196) (lf 1013431976714764496) (lf 117659824472116) (lf 29140413874196))) (node (node (lf 2617434119) (lf 680003) (lf 130857723297968) (lf 2617434119)) (node (lf 120409073885339) (lf 15906480269) (lf 140203706269886) (lf 120409073885339)) (node (lf 11879686309) (lf 136904298930389) (lf 1925264) (lf 11879686309)) (node (lf 104465954128022) (lf 61029808365639) (lf 16644571256) (lf 104465954128022))) (node (node (lf 4899282953) (lf 954875284410613892) (lf 2056419) (lf 4899282953)) (node (lf 29139809902597) (lf 1712209) (lf 3227943) (lf 29139809902597)) (node (lf 11879702695) (lf 1567303803656110156) (lf 17046929534) (lf 11879702695)) (node (lf 16845873339) (lf 66527500754985) (lf 16913031292) (lf 16845873339))) (node (node (lf 14161240211) (lf 40136939708425) (lf 136905574121688) (lf 14161240211)) (node (lf 10847144907794593103878) (lf 14295916691) (lf 3293509) (lf 10847144907794593103878)) (node (lf 12953460909) (lf 1826911) (lf 11274838056) (lf 12953460909)) (node (lf 139100906021021) (lf 1941739) (lf 136353669906516) (lf 139100906021021)))) (node (node (node (lf 4630814725) (lf 17114325179) (lf 16040911055) (lf 16643981419)) (node (lf 188423) (lf 6241787981) (lf 1139548161054703836) (lf 188423)) (node (lf 876603) (lf 51682885648406) (lf 3342703) (lf 876603)) (node (lf 103915996881045) (lf 123709958062288) (lf 136351522422836) (lf 103915996881045))) (node (node (lf 10134560903) (lf 1728707) (lf 129757943038128) (lf 10134560903)) (node (lf 990895282651873420) (lf 6376005711) (lf 3195139) (lf 990895282651873420)) (node (lf 11611185293) (lf 1794139) (lf 11275567144) (lf 11611185293)) (node (lf 12953526453) (lf 495453140528414758) (lf 1597512) (lf 12953526453))) (node (node (lf 918828891648401540) (lf 56630687899719) (lf 1126034062429536434) (lf 918828891648401540)) (node (lf 11611218085) (lf 15101206733) (lf 3244331) (lf 11611218085)) (node (lf 11745419407) (lf 139103053766869) (lf 1597475) (lf 11745419407)) (node (lf 16845856923) (lf 16712016103) (lf 14362001480) (lf 16845856923))) (node (node (lf 5704425491) (lf 468418346611146760) (lf 8523849851) (lf 5704425491)) (node (lf 15503532199) (lf 8043744303020015894674) (lf 3195211) (lf 15503532199)) (node (lf 1466419) (lf 69825364418639) (lf 117659019165736) (lf 1466419)) (node (lf 106115557073053) (lf 1639370194860736556) (lf 126458199326806) (lf 106115557073053)))) (node (node (node (lf 10000375941) (lf 869299194305118384) (lf 16040714415) (lf 138555109113976)) (node (lf 5838659591) (lf 7315628109) (lf 1139544861982818492) (lf 5838659591)) (node (lf 1532079) (lf 122610110881943) (lf 11275468840) (lf 1532079)) (node (lf 9002857885867424759956) (lf 1099008067021586628) (lf 1597632) (lf 9002857885867424759956))) (node (node (lf 11208417415) (lf 42336097181701) (lf 811091) (lf 11208417415)) (node (lf 778303) (lf 7449862223) (lf 3293443) (lf 778303)) (node (lf 8707709976289488437388) (lf 14832853203) (lf 1278024) (lf 8707709976289488437388)) (node (lf 16711688377) (lf 131407143297191) (lf 14362894422) (lf 16711688377))) (node (node (lf 936845489248239752) (lf 56630687883271) (lf 16712114357) (lf 936845489248239752)) (node (lf 12148121765) (lf 5839167571) (lf 3178801) (lf 12148121765)) (node (lf 1450033) (lf 123709890928797) (lf 1835043) (lf 1450033)) (node (lf 68723570810925) (lf 136904835915945) (lf 16643981384) (lf 68723570810925))) (node (node (lf 99516339626131) (lf 1695949) (lf 17114833147) (lf 99516339626131)) (node (lf 1384489) (lf 46734747664404) (lf 3178833) (lf 1384489)) (node (lf 1482931) (lf 123710025195735) (lf 136350717116456) (lf 1482931)) (node (lf 139100905971885) (lf 16980484301) (lf 138552827412566) (lf 139100905971885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x692312c2570629 0x7f40cdc19b089a 0x6ba0d2c08501ba 0x3640cd462782fe) (w 0x11dc2534629810a 0x18b616f83168c57 0x18be246843b05f5 0x83e10782150241)) (q (w 0x15a318c43b094d 0x111c24e46338556 0x1f40c6449d893e 0x18d61c58320893f) (w 0xe8e1d184490751 0x12a21d4c4550785 0x110c18b444988a2 0xc3c22583068c6f))) (q (q (w 0x118c23f8496860f 0x18e616f82fc861f 0x126a31dc4770921 0x147427b463d88fe) (w 0x190622e846e8c7f 0x128a321c0f70789 0x191e18a86458876 0x482324c47f0931)) (q (w 0xfe424e464b82d6 0x136c28384fa8c9b 0x10ba327c11904fa 0x130c26e4651883a) (w 0xbac18444dd8232 0x195624181208ca7 0x195e1b584630611 0x4a32cc12f0241)))) (q (q (q (w 0xffc24e45cb8b96 0x85c090465b86da 0x197616f82fe842f 0xbfa32fc3f90859) (w 0x136c08c46618886 0xa84152839e89b7 0x198e24484568543 0x143a332c4430319)) (q (w 0x18fe208827d0c7e 0x12e2333c47f0951 0x1426b86698a32 0x7b40ff81208cd7) (w 0x1433484f883db 0x37c0ce466984fa 0x7bc10181208cdb 0x55e0ab805883df))) (q (q (w 0x1c2260c4c30981 0x60c22b44c38302 0x90a338c4890cdf 0x13d4121c4b509da) (w 0x60c09044ed84fa 0x19d623b848c8ce7 0xa4233bc20d0441 0x10d421782c10806)) (q (w 0x4cc2164679846a 0x116c238467b886a 0xc74223846e8cfb 0x11ba18ec4af0956) (w 0x482195c45d0656 0x12e4002467f890e 0x116c1cf44b98976 0x63c22182fc8977))))) (q (q (q (q (w 0x5540a782228d03 0x117c0dd84708d07 0x198e17886628d0b 0xfda343c29d0919) (w 0x9f427a84b50a16 0x3e433981ae8a17 0x1a260bf819c8ce7 0x19cc0c181d308ad)) (q (w 0x482339c0f90242 0x19ac08c40f381e6 0x1a2e06f86888cd7 0x123226bc4d70231) (w 0x9ca346c2fd0876 0x13e413e468f809e 0x1a460f2812089f3 0x14ec0fe81eb0241))) (q (q (w 0xfe41d041eb8b5a 0x1986330818e8d27 0x63a34ac025033d 0x1f429c469780fa) (w 0x1a6e0dd86888d33 0x189a34ec04f0a3d 0x101c1d0469f8376 0x1a8e11d82fe8d43)) (q (w 0x12352c43d094d 0x12ca25ac4b50966 0x19fa121c0050486 0x31c34b43f387e6) (w 0x60c0ec44b38186 0x1a9e23f84aa8cff 0x99a354c1bf0b49 0xb0421a46ab846a)))) (q (q (q (w 0x1abe12683a48d5b 0xc1a358c05100b5 0x3dc2b646b3849a 0x1ade17583228d6b) (w 0x7560eb81d508ad 0x1a420e6c1cd0409 0x38c0d041d783e2 0x12bc16382668d23)) (q (w 0x10c11a81a7063a 0xef433e83bf077a 0xc76065819084cf 0x99c33e81bf0b65) (w 0xa942174267877a 0x13c08142a5886a 0x95c1bd831a877b 0xc6421f83b48cfb))) (q (q (w 0x1aee06f81208d73 0x29600480070149 0x1a6a35ec3830641 0xc8234ac17f0d2a) (w 0x172a34dc2f106fe 0xe1425646bf8142 0x13c29346c18426 0x79c0fb81208d87)) (q (w 0x7de10686ba83cf 0x1aee02080430361 0x1a2403280250b95 0x193a362c17f033e) (w 0xf0a363c40d081e 0x8440f346c9873a 0x19da365c225044e 0x5bc0b4812103ce)))))) (q (q (q (q (q (w 0xe0c1cb46778d96 0xdec31146cd85a6 0x53c11246cf8bfe 0x8440b781208da3) (w 0x1b4e1108227041a 0x6b236ac2570635 0xca435b46d78426 0x1b6620583c08d6f)) (q (w 0x1b6e1e983cf0bb5 0x126236ec3f5074d 0xdec31546df87f2 0x19660a886588dc3) (w 0x18b2371c03b0789 0x130400246e586f6 0xe741ea83c48983 0x1ba60b481d68dcf))) (q (q (w 0x1b4610886d10359 0x89c112821103ad 0x1a4623486908dd7 0x6b210bc219042d) (w 0x5540d846ed82b2 0x10ca0aac17f0c4e 0xfec21946ef87ea 0x1bce0e784568de3)) (q (w 0x189a37ac2170c4d 0xfcc25546f78426 0x1bee1f084708df3 0x48237ec03f0359) (w 0x1b6237fc1f903d2 0x54c35346d984a2 0xe741e047018dfe 0x1c1623b84a48e07)))) (q (q (q (w 0x12bc256841d07e5 0x1bac37486d28e0f 0x1bae22783a68dd3 0x8c3194709892e) (w 0xf601e81568047 0x9a20abc3f1084d 0x8dc17b4269846a 0x93e119824e85ef)) (q (w 0x1bda135c23504d5 0xf9c1fb4427836e 0x3b606280ec87ef 0x5f2077c0c501dd) (w 0x8bc174417d818e 0x916115824485d3 0x104a130c22d04c1 0xfa4208441387d2))) (q (q (w 0xe6e1f5839a8823 0x34a068c0c301a1 0x118435040d38186 0x1a560dd86948c67) (w 0x19f2350c4670d5d 0x1184384467d8132 0x47608e86788d5f 0x1233cc3e90d8d)) (q (w 0x12dc00244bf897e 0x1625e8004896f 0x46225ec4d30231 0x136408c44d389aa) (w 0x5f6271817c8233 0x9f226ac4f504f9 0x13ec13e44d989ee 0x9f627e827c89c7))))) (q (q (q (q (w 0xe6a174c50305d1 0x146c25e439b8a12 0x135628d84d4897b 0x134a25bc51d096d) (w 0x147426c44d38a3a 0x131e28c84c689b3 0xe6a267c519099d 0x144c264439b8a32)) (q (w 0x1628980048993 0x13ba08cc5130231 0x141c28044ef8a0e 0x12fe28384be89eb) (w 0x1332271c50709c5 0x13ac26844cd89d6 0xa1e143801289a3 0x4a11bc2370025))) (q (q (w 0x155c00942338466 0x13de2e4801289d7 0x4a114c2290025 0x8e40094235846a) (w 0xa0614080128473 0x4a146c28d0025 0x16dc00944fb8ae2 0x14062dd801289fb)) (q (w 0x4a281c59f0025 0x174c00945078b9e 0x144e2df80128a13 0x4a28cc5c70025) (w 0x1624009451b8b86 0x149629280128a3b 0xa42009c53d0025 0x2c14840118022)))) (q (q (q (w 0x3e00782908017 0xe6a148c45f0d29 0x86c380439b8192 0x5ec0bc866a8437) (w 0x14f60c8818d019e 0x2c00780110b95 0x4ec24d45578c32 0x162c12b85928ae3)) (q (w 0xb9c12c84b88b13 0x8922cfc3170636 0x86e37f821b042a 0x8822dbc2110449) (w 0xb84334421b8436 0x4cc32a45bb85c6 0x19aa2dfc49d0936 0x12b22e1c0e901d6))) (q (q (w 0x6dc34445c788fe 0x173e1c485568b93 0x140a2e9c4830935 0x1866005800f0022) (w 0x1874005800f0a11 0x19a61a482fc8cab 0x129a335c1b7035d 0x13940f046958412)) (q (w 0x139623d849083c3 0x129235fc0a30d7d 0x137a0a2c145028e 0x13fa26fc161097a) (w 0x6dc0cf44ff89aa 0x7c438346c782fe 0x1bde0db8213043e 0x1c0606280c30201))))))) (q (q (q (q (q (q (w 0x1532384c0310771 0x1c22385c1f503e6 0x105421a4709805e 0x1c3e02781008e1b) (w 0x6dc23281f50d11 0x1c4e109821e8e23 0x128a38ac4530935 0x12ba38bc3ed07d2)) (q (w 0xbac1864719882a 0x1c7602782748e37 0xbf2335c17f0cd5 0x1862031c07700c6) (w 0x144420846198b5a 0x1c860ba85328e3f 0x18ba391c41b0ccd 0x1042317c2950532))) (q (q (w 0x3e41e147258a2e 0x5bc38347278832 0x144a37bc2130dee 0x17ec008800b001e) (w 0x6dc108821e8bf7 0x1cae10787068e53 0x5bc0b4820f0df1 0x7cc04486c68df3)) (q (w 0x4432a472d88d6 0xb24258461d8c3a 0x5bc0b481208963 0x1cbe23b84a28cab) (w 0xc3a398c41d0955 0x17ea399c3ff06ce 0xad41da47358566 0x3c40d647378572)))) (q (q (q (w 0xf0413383c28e73 0x1ac05842678942 0x86e109821a8163 0x7a437f86550b6d) (w 0x105437c46d38da6 0x1b8e01c86e28e77 0x13e2185c4670615 0xf342bd473d84a6)) (q (w 0x37c1d0473f8ae6 0xe741d0474187fa 0xf5c1ce84ba8e87 0x1bb60ad86ec8e8b) (w 0x13ea045c08b0d21 0x1bf434f474780fe 0xfc07e46fd82fe 0x7ec1b5863c8e93))) (q (q (w 0x1d3603e82fc8e97 0x167c04a809b0981 0x1bea3a7c4f904fa 0x131c27c475188b6) (w 0x1bee22f86fa8ea7 0x12bc25686ed07e5 0x21434846ed842e 0x19b60f8866c8eab)) (q (w 0x1962329c3290ca5 0x2643724757841a 0x1d660a780fc8dcb 0x12723abc7570d11) (w 0x7f4345475b86ba 0x1d1e04287468d17 0x1d7619c833b05f9 0x89c11081d10cb1))))) (q (q (q (q (w 0xc14013830883a3 0x1d7e20e84ae8cb3 0xe523b0c4670611 0x1054254476385b6) (w 0x8bc11683188ecb 0xfe423084968ecf 0x12ba3b5c47f0ed3 0x1dbe20d876d870e)) (q (w 0x8b43b8c3d304e5 0x7ec24e47738456 0x1dde17587608eeb 0x1de606d81c30335) (w 0x12623b9c04f0ee5 0x101c230847f03f2 0x1dee1ed846e8933 0x1df619080410645))) (q (q (w 0x10da3bfc32d08dd 0x8b4139478182e2 0x118436f47838456 0x1d2e231874a8dbf) (w 0x125a3c2c77d0469 0x11fc36f478788a2 0xb64029805e8f13 0x1e2e100864c85b3)) (q (w 0x10ba3b9c7730b69 0x107c217478d858a 0x1e4613483208f1f 0xc123c9c2f10645) (w 0xc3a3cac35d08c6 0x3dc0d8479786ba 0x5fc23481a08f33 0x1c8e1c387228f37)))) (q (q (q (w 0x1c23cec13701c9 0xed2038c2f5015a 0x36c3cd40ad879a 0x4428042f58372) (w 0x17b62f6800f0016 0xc62325c1630c95 0xcbc320479f85be 0x1e8601480e48c83)) (q (w 0x113c1d084bb026a 0x1e8e1fc864d092e 0xed41dc814b01d9 0x1e9e1ce86428f4b) (w 0x4823d4c2170d4d 0x126c24b813b0396 0x1eb60ef84908f57 0xb7c3d7c099062d))) (q (q (w 0x1e9e1ec87a68f63 0x47e08d811f0409 0x81601b83e50221 0x81237dc1bb0df5) (w 0x41e01f81bb020e 0x1c02102c2570771 0x1ece2ac8701809e 0x117c0dd84710796)) (q (w 0x41c3ab81108f6b 0x13ac37e8037007e 0xa440cf819d00ca 0x6ec22f817f0ac6) (w 0x75c1088738820f 0x15543da8551020e 0x41e0dd817f0ac6 0x5542b181d70aa9)))))) (q (q (q (q (q (w 0x1552148c1070376 0x41c0aa869f03ee 0x117c148819d0ac6 0x812083c1bb02fe) (w 0x15420aac0c9018a 0xf2c2ac870107c6 0x7de03f8534833b 0x81627580850a69)) (q (w 0x5fc0d880f503ee 0x6408741f78372 0x1d5c2aa401981b2 0x43c0888199032e) (w 0x6ac00c84eb006e 0x1940dc819d0ac6 0x6b401f82048033 0x5fc0fb80650032))) (q (q (w 0xc5a00cc2f50372 0x3e436440d986de 0x6761e985588333 0x41c2b280190aa2) (w 0x6ae3228316820f 0x41c00c87b30aa1 0x3c00884ea8033 0x37c31941078016)) (q (w 0x81620a86a683ef 0x93a148c29d04e1 0xf4c080429d8552 0x117622e847288bf) (w 0x117622e832f0abd 0x158c1b48359020d 0x105c37186aa820f 0x1e9c0b883c30222)))) (q (q (q (w 0x15842a8839d01ee 0x11ce1e583cd07a6 0x11405a81d1021d 0xc34128823b04e6) (w 0x158c07b84670f4e 0xf0a0e8c56508e6 0x41c1ce87a70592 0x158407b83d903a2)) (q (w 0x11cc38081550aa2 0x111416e83110ab2 0x76c03985550192 0x15940c785350316) (w 0x30c063855b08ba 0x1eca083c0190aa6 0x15440df8565033a 0x41e2aa8107037a))) (q (q (w 0x84c18b836f0959 0x15a421d84750132 0x41e083855508ee 0x154a0aac41504cd) (w 0x41c0cec0190966 0x30c063818e820f 0x1d120e8c0190aa6 0x114418642678606)) (q (w 0x117620e86fe8607 0x14d4239c36b0c99 0xb0e161839889d7 0x19322a8c1bd0aa1) (w 0x31c0c5855983b6 0xd7400c85530186 0x41c2b3819d0ab6 0xf6c0aa41078abe))))) (q (q (q (q (w 0x7060e0847082ab 0xcaa1edc3e108dd 0x15740ce855b07c2 0x76c0c5419d820e) (w 0x11be014824e8657 0x19161ff82d7086d 0x12cc0ed84eb0ab5 0x154c06180c70316)) (q (w 0x1d82275c5670032 0x12cc2ad835f0652 0x154c29a81070aba 0x111416e855f0032) (w 0x31c27584770192 0x88a083c1d100e6 0x31c24386550656 0x642a980c30ac6))) (q (q (w 0x41c2b485550426 0x19dc1e785508033 0x10542b08535076e 0x84c00c84ab0816) (w 0x15540648563018a 0x6742b281070ad2 0x30e1af87768033 0x1a2a062c2310735)) (q (w 0x6dc37440c788d2 0xf8422d87a28193 0x6761a6862e820f 0x1cfa0e8c3650f15) (w 0x11c080432b8db6 0x64121439b81d6 0x12ce1b2853a8487 0x11ba154c2a90939)))) (q (q (q (w 0x14d61d084eb854e 0x95c17380950631 0x154e12b83b48aa3 0x7fe20081ff0939) (w 0xc622aac095062d 0x1a1c17d455b84ae 0x494069455d869a 0x2c00885248abf)) (q (w 0xe4a2b0c52f001e 0xe1419342c38586 0xb5c1b183948ac7 0xba619d82e88acb) (w 0xcee04c837b0355 0xdce04c8373062d 0x127a130c4f304c1 0x6433c449f82f2))) (q (q (w 0x14f600c853c89e7 0x12d22b3c0190b85 0x6400244b58032 0x12de00c84b6800b) (w 0x13022b4c0190b75 0x6425c44c18032 0x12fe00c84be8973 0x137226dc01909b5)) (q (w 0x6426b44dd8032 0x12f600c84bc89af 0x462269c01909a5 0x642cf41198032) (w 0x16ee00c864e8b3f 0x1d3a26fc01909bd 0x12fc26d40198032 0x3dc1ec83c28b87)))))))) (q (q (q (q (q (q (q (w 0x4bc218462f873a 0x133c07644318272 0x3c28d40ed89ae 0x193e30380110016) (w 0xc8a33cc4c104f9 0xaa2191c2f30142 0x117435342a9854e 0x115422686dc88bb)) (q (w 0x44400d810a8d17 0x1b2603e85408d3f 0x4f609e813b0171 0xd3e26a8505069d) (w 0x135609d81330445 0x1a22282c0970971 0x8f433c46dd8372 0x1ba61bd87ae8dc7))) (q (q (w 0xa3c14582850ac1 0xec355428582ea 0xa2e1ea83c28077 0x2a2062c0c509f1) (w 0x1d240d7428f80fa 0x9441e34561835a 0x98626082608dfb 0x1c061d087a1073d)) (q (w 0x19e01380670469 0xd7423182eb0cb1 0xa1614285ac8e7f 0x16b623c834b0919) (w 0x4123a4c35d0ed1 0x11dc247474f809e 0x9601280e48eaf 0x10cc30382db0a5d)))) (q (q (q (w 0xa1614283ef07e2 0xb421f7c1790315 0x13c13b43f189fe 0x25404d84c089ff) (w 0x181e02584b88a5f 0x11ee23d81dd091d 0xbd23bbc0410d55 0xb7c2ae478b80e6)) (q (w 0x1ebe10386e08f47 0x1ece0c880cd0a79 0x1aca3dac3650ee9 0xb6c21946b3810e) (w 0x10e621c83b68f6f 0x2a23dcc1430b75 0x40a3ddc0470136 0x1efe01687bd8066))) (q (q (w 0xfb408b817d0889 0x5f615e872e822f 0xc623e0c377062a 0x1efe29784c10f7e) (w 0x3ba08bc3eb022d 0x3be08081050286 0x1f0e1aa83630c31 0x11c18c80330201)) (q (w 0xadc13e40478136 0x1412181170e3a 0xc4c04a822b0a5e 0x12c2ee84ec8f8b) (w 0xc6405482bb009e 0x1d74115829b0132 0x1ec416f82fd05fe 0x13042af80468f8f))))) (q (q (q (q (w 0x11a3dfc4cd0f7e 0x45c264800501a6 0x80431e4047822a 0x14ec2d885b308d2) (w 0x1efc023827d069a 0x61c03d80770ece 0xce41bd834905be 0x2643d883190576)) (q (w 0x1682023c2df0f8e 0x1efc2d5827d047a 0xdcc17d81870ece 0x1dc03d804705be) (w 0x26418c82bb0f8e 0x1812023c7b105be 0x157c08141158722 0x1bdc2a741178202))) (q (q (w 0x13260f986c68403 0xdbc1bd84690402 0x1ec43e3804700e6 0x541378242808f) (w 0x5413784ec8403 0x5618c80a90576 0xbfc14d862d0eba 0x264137c2df05fa)) (q (w 0x157e2be856f09db 0x11c2b647c7808e 0x1cc26485368f93 0x11c3e484690f8e) (w 0x78c08c84e8808f 0x16543e280148233 0x111200ac22b0f76 0x8041f683eb02f6)))) (q (q (q (w 0x80618c80a904de 0xb3c15b811504f9 0x14bc121871d0666 0xdbc18880950626) (w 0x54100822b0f76 0xd243ae87bb05f2 0xbf417f829b0456 0x1ec4236804705be)) (q (w 0x11dc3d1827c802b 0x161204ac37106ee 0x45600a804700fa 0x8061b283330725) (w 0xde41b9855d04f9 0x166c10984ad08ea 0x1a641008599012a 0x1efc17c831106de))) (q (q (w 0x161c2ca82df00ee 0x164408a846d0f62 0x56023801500fa 0x1ec02580bd0151) (w 0x6d200ac7b1002a 0x118411185bf0d06 0x1f42af4095850a 0x11e02380150ad6)) (q (w 0x48208ac0fb0789 0xa140d7820d0422 0xfb41f584448487 0xde623e86948627) (w 0x1c52082c1290209 0x129a04ac09508c2 0x1c0a094c47d038e 0x1ea223ac3d5082a)))))) (q (q (q (q (q (w 0xa1410b44c9850a 0xd341a584f8842f 0x17641b2853e89d3 0x12ce25985a689f3) (w 0x1aba1f7c1dd07dd 0xfe432681db063a 0x1576010879c863b 0xa2e1ce84150515)) (q (w 0xe7a2afc2130959 0xf541cf4683889e 0x1c5614585928d2b 0x83a34ac39d0d29) (w 0xa14090420f850a 0x19ce14286728243 0x75a0f7c28503dd 0xa140f341d7850a))) (q (q (w 0x1b2e14286ca83cf 0x1bfa064c2850191 0xa140f646ff850a 0x1bd614286f483db) (w 0x16fa005c2850015 0xa1400745bf850a 0x461428010801f 0x1caa37cc2850df1)) (q (w 0xa1432a472b850a 0x1cee142873a8cab 0x86a369c2850da5 0xa1433b421b850a) (w 0x1bb614286ec8cef 0x192a3aec2850f55 0xa14079464b850a 0xa16142845c81e7)))) (q (q (q (w 0x147222ec12d07ed 0x3fc00a479d8016 0x52c0a48704802b 0x78625e81e08293) (w 0x2c008800f0a31 0x7c422385c8897b 0x5fc376855f01aa 0x1d342c247a98386)) (q (w 0x1d363a6859a8f57 0x8840b1c16303cd 0x1efe0de8213044a 0x1a2c24947c58d32) (w 0x36c23481db0342 0x1de2249c1c30ef2 0x8ec249468b8e16 0x1cc02382df05f6))) (q (q (w 0x18e402380730d16 0x124e109822285f7 0x1a2e008800f0f39 0xbec3a687c5008d) (w 0xff41d042fb85be 0x1d361f180d70e17 0xe8a17dc2fb0c71 0x1de61f180d707fa)) (q (w 0x1eac00a878b0ad9 0xbee31c82fb05be 0x13ea31cc2170e0d 0x192a3c5c00b0022) (w 0x89e1138221041a 0x7a437f864b0b6d 0x1c243d245b7844e 0x1e760dc80468c97))))) (q (q (q (q (w 0x1ce236ec0db0db9 0x5fc0fe81eb042e 0x6b406382168e73 0x31e03f850301ea) (w 0x1ac0d680f50a05 0x66c09b86f5042e 0x18a40bf80b9016a 0x1e7439c8629018e)) (q (w 0x11c3d4853b02fe 0x11e1b782fb0692 0x542b587bf0b09 0x482023c0470a72) (w 0x9ba035c16502da 0x11c03e80990ece 0x31e23486dc808f 0x160c2cd854f03e6))) (q (q (w 0x11c2d98047002a 0x174403e84ec85f7 0x18b2023c04705f6 0x107421942fb8122) (w 0x44007801289db 0x11c3d845d18016 0x84c0b58224808f 0x18a6007878a82d7)) (q (w 0x190a36ec20d0241 0x11a321c79908aa 0x1b72023c7b106f6 0x90437146dd8422) (w 0x1dc03d84c08dc7 0x1ce614b82768deb 0xe523c5c12b0315 0xf74321479d85a6)))) (q (q (q (w 0xfe423086828c87 0x632341c76907c6 0xa5c13847a983b6 0x1eae1bd84a2852f) (w 0x11c2a486770b55 0x15240de85aa8a93 0x5600a80470afa 0x11e11381630d95)) (q (w 0x58e1f2845b0381 0x78210cc2190eb9 0xf960a681e1825a 0x6b22a4c2df0ab5) (w 0xec08846cb8f5e 0x18ce06b86328077 0xe623d7c4190785 0x107c21947b185b6))) (q (q (w 0x1f1620381208f7f 0xa723e3c2a7049d 0x1f261d283a1004e 0x1f2e1aa83630021) (w 0xea3aec15b0eb9 0x60c1d482c900d6 0xee07b87990c86 0x16ea3ccc6bb0469)) (q (w 0x10ca2ddc34d0696 0xe623e6c41b07fa 0x6f4023439985ae 0x97c12e8678808f) (w 0x19e6167827084bb 0x1f3e1b281ef0c79 0x126a10cc2190b8d 0x126410747d183de))))))) (q (q (q (q (q (q (w 0x10ae21586f88fa7 0x11fc25582cb0b8d 0x1f5637d85848df3 0x156a371c22b0dc5) (w 0x178c30a87d78132 0x11640df847107ae 0x1f640df821a8fb3 0x1d7210dc6e505be)) (q (w 0xdbc2e386670cd2 0x1f422c82df0c5a 0x86c37285b308fe 0x86e10d87d50132) (w 0x11c2200c401041d 0xcf42ab4471837e 0x1bfc324863d055a 0x171c35386f90846))) (q (q (w 0xab62308499041e 0x1e8412781f90551 0xf541cf83a10052 0x12661ce846107f2) (w 0x10541028401085d 0xaa412742058e76 0x1184349440181c6 0x1bfc21186a68c5b)) (q (w 0x8142f146498fa6 0x1a4e21183c2840b 0x7a437f86550ca1 0x11fc1e583f90dbe) (w 0xf2c10246518c2a 0xe7c0fa8400840b 0xe741fc84990742 0x10061e5832b08c2)))) (q (q (q (w 0x1a8a24cc21b0bbd 0x81432846a380e6 0x81600a83cf0dca 0x44005800f09f9) (w 0x8ec33486828ca3 0x16da334c2df0cba 0x8142b985b7837a 0x1f5c30842058932)) (q (w 0xa12156c2df055a 0xab431042858426 0x81637282050436 0x81400a85b70801) (w 0x105c30c420585f2 0xaa436f842f0902 0x1c041cf8135025e 0x11841fc839d0742))) (q (q (w 0xf2c07f83cf0b52 0x161403e8668825f 0x16bc00a812f0ada 0x1a4a097c2050436) (w 0x1682079c12101e6 0xf342d042a987a6 0x36c1d0839d0b52 0xf2c1fc82a90ada)) (q (w 0x86c10285af002a 0x10ba097c12f08ca 0x10742644205829e 0x812101c1ef0406) (w 0x14d43a2415982b2 0x482102c3e1073a 0x113c241821b8e4e 0xbfc11d831c8553))))) (q (q (q (q (w 0xbfe1ea8742855b 0x1f12200c4230991 0xdb424b44238906 0x113c380436d880a) (w 0x108c24e442f892e 0x7be0f784238936 0x7ba24bc135074d 0x3340c541ef86ca)) (q (w 0x1bc1a282f68933 0x1be0c1866f03b2 0xdb20ecc3290e7d 0x8bc2b4434588c2) (w 0xdce172837286db 0x89a130c22d04c1 0x6f40b54227837a 0x7be23081ee82d7))) (q (q (w 0xea12ec22d04b9 0xb243bb403b87ba 0xee31787a70076 0x178a24ec0cf031d) (w 0x1c02264c58307a6 0x14d61ce82ff026a 0x3ce035811d01e5 0x162a2b4c3ad0629)) (q (w 0x482334c593079a 0x119623281ed0ba6 0xcc22e9c17b031d 0x1dec1fc810704ce) (w 0x99c320820484cf 0x41e1eb83f9020e 0xf541fc85350c99 0x2041778656840b)))) (q (q (q (w 0xcc61b5877484cf 0x10d231ec6490c79 0x59c2df44198832 0x16fe10881678446) (w 0x118c23f8571061d 0x15c60a087b2861f 0x982077c0cf01dd 0x5ec31b83190576)) (q (w 0x13c2d0417b8886 0x9862b680990152 0x264054804f0ba9 0x176218cc12f0aea) (w 0x15e404c80a9009e 0xd7423181668c93 0x195c20386dc8caf 0x6340ed875b0d86))) (q (q (w 0x2a4027804b02f6 0x12e3dd83ab0132 0x264054804f0b15 0x81c0b3404b8096) (w 0x14dc18b81fb0c62 0x160c04c837b0a3e 0xd74231804b0c7a 0x12e13083190c92)) (q (w 0x5ee1ae84630409 0x4820e0c3df0381 0xd942a0415182a2 0xc3c200426186ba) (w 0xc6a18cc35d0f9e 0xcec1bd840b0dfa 0x26429d83190b66 0x12c07b812f0b46)))))) (q (q (q (q (q (w 0x12c1ec84610b4e 0x632025c04b0b6e 0x11540d6431982f2 0x94420582070792) (w 0xc5c18d81ab0c62 0x206040851c8793 0xf7e231836b0fa1 0x18bc128840b0c8d)) (q (w 0x8ca31ec37b0f4e 0x934123800f0022 0x18f40bd85a68c8f 0x1d9a0bdc12f0b46) (w 0x8bc18a463d814e 0xaf438f4649845a 0x195e18d81ab0b3e 0x6f404c837b0791))) (q (q (w 0x98410243c981ee 0x816231812f0a8a 0xf2410281fb08e5 0xccc161420582f6) (w 0x2e41a182af0bda 0x9843da8201016a 0x8142f3854103f6 0x12c039812f0622)) (q (w 0x1b740b3417b82f6 0x7ec05c813d0046 0x4f614a82728047 0x1ed424d80230605) (w 0x18c2011c36b03f6 0x195c0d58317029a 0x5ec22c81c08357 0x116418881068383)))) (q (q (q (w 0xf7a083c1c102f6 0x11fc1b5830f0802 0xffc1c085d082f7 0x11fc3cb87650e46) (w 0x16ca0e0c54f0a8a 0x70423180730046 0xdac3b581070096 0x1832011c1070382)) (q (w 0x41c0e0802302f6 0x17b4101865a8047 0x11fc3b287230702 0x8c2f985410bce) (w 0x167a011c107025e 0x1c92025c4b9013e 0x118417f409f89ba 0x5ee16386aa820f))) (q (q (w 0x7061fc83d50a69 0x87a100c43f0629 0x1e220e1c1710386 0x2341864203850a) (w 0x44005800f046e 0x81623184050c8e 0x1da434184810c8d 0xfe41988544850b)) (q (w 0xc34039831c8587 0xb2c21942ff88c6 0xc32165c2d30f3a 0x1bfa012c3a7004a) (w 0x19541698433083e 0x19543df430383d2 0x1d920f4c1e90dfe 0x8ec347430f8702))))) (q (q (q (q (w 0xbfe12b82ff063b 0x193a198c6ff0845 0xd0e142835706ce 0x18cc035878f0241) (w 0xf8c1fc844f0906 0x1ae1ae8769050a 0x1e52142c3e10c81 0x118c32382050f0e)) (q (w 0x3c11b420586ba 0x99c3598451068a 0xd7432382050f2a 0x99e0de8712840b) (w 0x19e20ffc1ff08c9 0xf2c2b981e904ae 0x10bc2bd823b0c8e 0x7e40fa81c1004a))) (q (q (w 0x193422784510902 0x7a61fc84630ed2 0x118c35781970619 0xb0e16185a6832f) (w 0x12e2cf809d0095 0x104204ec7170c35 0x13021a2c4a3029a 0x178a1b3c07900ea)) (q (w 0x15b21b5c615079a 0x95c34741e983d2 0xf7e1ae81e88793 0x7e401283030c8d) (w 0x113c32683f908c6 0xd743b4848108a2 0x168417f85848607 0xf7c3b484510606)))) (q (q (q (w 0xbfe19582c306ba 0x16840cb82570639 0x1da40f481f508a2 0xd7417f83f90c9a) (w 0x16a20cbc32b0586 0x7a616181970606 0x5a40f481f50e51 0x118c0cb85a90662)) (q (w 0x13c20cbc2c306ba 0x97c18d41e98a5e 0xb9c2aa425f8136 0x1e043c6834285ff) (w 0x169c1f183f902e2 0x19fa035c19700d6 0x8c0354197841a 0xfe40ac87ae841b))) (q (q (w 0x7b4035839d07aa 0xb0c1ae864d041a 0xf0408e812080d7 0x113c24284870e4e) (w 0x84c20a873b0956 0x16ac0acc3d5023b 0x1582106c61b0c1e 0x114c376811b02d6)) (q (w 0xe142d582130d82 0x186c2fc86050756 0xa3c2f5416b841a 0x17740488329009e) (w 0xed412885630642 0x16542be8451079e 0x6dc0de86c10c2e 0xe141f583e9037e))))))))) (q (q (q (q (q (q (q (q (w 0xc82161c6050b56 0x5aa181c2eb0652 0x83430d85f90586 0x83620b870282d7) (w 0x1cba161c44b0641 0xc9a18ec705017e 0x2fc04e433184d2 0x12841f483ed094a)) (q (w 0xfa4056409d82d6 0x199417e40ad87d6 0x1cdc15b820082d7 0x12041a987688403) (w 0xed63be82688687 0x15021efc0430369 0x157a1f5c12f00d6 0x6fc36943ed8702))) (q (q (w 0x7ec2a043ff8bde 0x100623082610936 0x7d406f86dd0441 0x10020fac711036e) (w 0xb2c32342218e92 0x12543688025043a 0x16dc1a181f90dfe 0x7d4229844f088e)) (q (w 0xd74326845106ba 0xfe43da83ea804b 0x96110802507fe 0x15020fcc3830f39) (w 0x7e42f684050f6a 0x942f2834304c2 0xc0c19187848443 0xca40ec82050706)))) (q (q (q (w 0x16fc0f741d985d6 0x11842a1852903f6 0x8841a181d906ba 0x150a012c02503ea) (w 0x766012812f0f6a 0x7be012812f0a85 0xd940fd81670a51 0x118420386dd03de)) (q (w 0x59e012812f03b2 0x76603e85590319 0x1f40ec84430559 0x25405880b483b3) (w 0x4400586dd011e 0x940fa82f90686 0x120c3da8407080a 0x25623081fb0936))) (q (q (w 0x2dc05a801f00ad 0xb5416083270162 0x120c04a8383072a 0x126c202840708a2) (w 0x59c1a181fb0f6a 0x1b0c2b9401f88c2 0x76401240578d3a 0x7e0fa801f0a72)) (q (w 0x256054804f0a7d 0x13e42e882b30dc5 0xbf403182e1012e 0xd0c29b80950602) (w 0x1a641b08349013a 0x16dc0fa801f06ca 0xf0200fc025025e 0x8ca012c42104c6))))) (q (q (q (q (w 0x12ba031c0a30142 0xa2a04ac47502f6 0xc12021c4750086 0x1262058c64706b6) (w 0x22432940b783be 0x8dc190416788d6 0xdc4312417b846a 0x1ac2f341ef85ca)) (q (w 0xfe408341f5825e 0x7ee14d8296820f 0x1ada102c29f069d 0xd441c94221870a) (w 0xd7c0b3426186fe 0xa5e10984ae82cf 0x9a61c282690592 0xa3a156c3290615))) (q (q (w 0xdfc3be42cb809e 0x121c07983c085ab 0x10541ee844f090a 0xfc36b40f38eca) (w 0xfe0bf81b7084e 0x832185c075096d 0x6fc3a8420d84c6 0xc8e1fd839e8643)) (q (w 0xd0e1b483590015 0xe621acc2630d79 0xf4c3a7435d86b6 0x2cc0e680b886e3) (w 0x73614a82448167 0x642122c37f0f25 0x10da1ccc127024a 0x1621f5c3fb07c6)))) (q (q (q (w 0xb5c34543ff82ba 0x19f42c5440185a6 0x2f431544058b26 0x107e0f38222880f) (w 0x165a1edc45b07b5 0x1d442cb41bf837e 0x1b6418a41bf837e 0x166c18ac37b0e5e)) (q (w 0x16641e582df023a 0xf3c2c9839d025e 0x1642211c1bf002a 0x108c2c78427870a) (w 0xa9c24b44238b36 0xb5c1ca8223054f 0x106c34584030b22 0x12bc223844f090a))) (q (q (w 0x84c21186390abe 0x108c395442f8b36 0x108e2cd842f02de 0x10be38280c10e5d) (w 0x2c623380b10d15 0x10ce32383fb0d29 0xffa22cc3290b21 0x12425c42cd859a)) (q (w 0x10c35543ff809a 0xb6c290446588ea 0xb04224863488d7 0x5d411142c5858a) (w 0x106c1c586668893 0x8361ea820c88e7 0x1cba1a2c345094d 0x18ec0e3848d07ca)))))) (q (q (q (q (q (w 0x6c21f2c4770c56 0x1eda241c1850142 0x21c040449582ea 0xe0c1ad868a8103) (w 0xbac3b0833d0b22 0x93403186b6867b 0x1644175833d055a 0x9fc17580b0867b)) (q (w 0xd1a058c5910506 0x1a2a033c30500ce 0x2021a3c37f0706 0x16441a385390efa) (w 0x206175833d0162 0x2c613a81cd04e5 0x1c6a0e6c2470e35 0x1164040433d88ce))) (q (q (w 0x119c126871a8103 0x118c23f8218849b 0xc2e03c830a8433 0x542100c2b50401) (w 0x2a20a8c1cb0262 0xb1c258405780ae 0x24c28242b58d56 0x173403585b8858f)) (q (w 0x67c0d484c288b3 0x56c0da41a982fe 0x1aaa0adc0f90332 0x341ce83c50592) (w 0x69c0cf447f85e6 0xe820cfc17f0396 0x189c0c983a5053a 0x24234839d00de)))) (q (q (q (w 0x1b417982ef08a2 0x67c23f83c28013 0x11a41ce80690012 0xb2405086aa8013) (w 0x341e283c3036a 0x5fc004845703a6 0x1f22034c469073a 0x20c0328627032a)) (q (w 0x73c0e980690352 0xe74004845703aa 0x482004c46902fe 0x11a41ce80f90e82) (w 0x65438540698012 0x1940ad81b10242 0x1a4004846902fe 0x4ec0d1406d873a))) (q (q (w 0x1be23480df0742 0x1b403787af0241 0x5fc1ce800900d2 0x38c3e486908013) (w 0xbdc379406988d2 0xff414481a30242 0x38c1d086ab0f92 0xe7a003c469000e)) (q (w 0xfe4154849b0f8e 0xf14020815b03da 0x7dc234817f01f6 0x4bc289406d873a) (w 0x1b6004806d0a02 0x1f240ad81ed0345 0xe7403680e3014a 0xbea036c46902fe))))) (q (q (q (q (w 0x142406f867306f6 0x17242808513046e 0x1c9c1e281d701f6 0x1a400484690f32) (w 0x169c1ce817f036e 0x3ec0038234814b 0xe741e183c10332 0x1054003c00902fe)) (q (w 0x37c3e4806e8327 0x1be234817f073a 0x93c1cf8429071d 0xbdc1a0833f0506) (w 0xccc05281d308ae 0x1aec02081bb036a 0x5fc1ce80fb078a 0x656003800908d2))) (q (q (w 0x142428384770f55 0x102c00481950a26 0x64c090806d000e 0xcfc1c7406d80de) (w 0x10a422b800b0682 0x29419981cf082e 0x1f240dd824b0346 0x38c03483a50742)) (q (w 0xe74090819300da 0x1bc003846902fe 0x56c3bb83c480d3 0xe7403480f9084a) (w 0x1d02003c00702fe 0xc8c007406988d2 0x74c22b82ed0c8e 0xefc3558041036a)))) (q (q (q (w 0x1a4090846902fe 0x105c003839d0e4e 0x172c1e9870e80db 0x38c052c4fd09f6) (w 0x56e07d80e70196 0x64e1d286a10465 0x64c3d3868502b5 0x2403683c501f6)) (q (w 0x1b6003839d08d2 0x3ec11a80e30325 0x11a41ce83c30782 0x1e03680070012) (w 0x13c342845f0b95 0x8d427e86e701ce 0x32c06d80e309f6 0x11a41ce80090326))) (q (q (w 0x3ee027877080db 0x2a08ac2650229 0x56e119824b082e 0x32c07186850149) (w 0x484331815b074a 0xf0407380f900de 0x11a40bf83c50f4e 0x1c08a806d0012)) (q (w 0x198c10d40a5873a 0x38c1d2824b0016 0x11a40bf806f046a 0xe7408a806d0012) (w 0xf5400380a504c6 0x75c06f85c8800f 0xe7a004c4690dba 0x542c7406d8c8e))))))) (q (q (q (q (q (q (w 0x1b2037c58d0b2e 0xd6c314406d88ce 0x71c0f040a586a2 0x1a54275810681bf) (w 0x3cc2b6415b87f2 0x19d414c829081e7 0x534397419383f6 0x12141f641958c56)) (q (w 0x67e17882d48333 0xb120d4c2eb0559 0x84400441c78716 0x70623081c08013) (w 0x37a0e5c3d10791 0xfa404f40df87ce 0x74e03a85d2813f 0x252025c6490095))) (q (q (w 0x9a413540958086 0x17841e6861283ab 0x94404c879e83c3 0x6f408541ed8f4e) (w 0x2bc0cb41f782e2 0x11d2057c48903ce 0x44007800b046a 0x121418741978c3a)) (q (w 0x1c60c2807083f7 0xe8a108c3550729 0x86e06d82f50d46 0x9a60ed83f50ead) (w 0x1cba10dc0c70436 0x1c32135c37b0ad2 0x53c1e142918e76 0x65a0a7c44f07e6)))) (q (q (q (w 0x7ec33d82d305ae 0x65e25083cb082a 0x43408981a70959 0x2c00e84850702) (w 0x10dc16982d7049e 0x5b41fe877901ae 0x761e581970656 0xb5c1f581710b51)) (q (w 0x25206bc32b097a 0x5c42d04095882a 0xf3432882d707d6 0xe0404a832b01ae) (w 0xc4431c8217070e 0x7617c8015003a 0x25618980c50889 0x3162f083d30b01))) (q (q (w 0x15aa06bc0070b15 0x35e06b83d3000e 0x3141ce83cb0629 0x7b400a82df025e) (w 0x7400a81ed0992 0x25403086e2818b 0xbf4136834b0f3e 0x543d182df0cba)) (q (w 0x1f0423b865d0456 0x1f4137809b05be 0x183c2e2821b0cd2 0xcac1e582df079a) (w 0x3141b5812f03c2 0x176a04ac01d002a 0xdac0f0809504d6 0x4bc16f801d018a))))) (q (q (q (q (w 0xce4248401d802a 0x100c158409588f2 0x284198405580aa 0x1b740d6400d801a) (w 0x742d2409b836e 0x1df2062c5af0b46 0xd6c328410d870a 0xf843bf411386a2)) (q (w 0x4bc03585e8832f 0x78600f85a8834f 0x138a0bec2bb02f9 0x6ac28a82e5047e) (w 0x7b61158345062e 0x85e15c82b70e5d 0x11540c1874d0241 0x160403585748307))) (q (q (w 0xe4c15183968437 0x8fe1da82c28457 0x184c135c0990a91 0xcbc2f8832d0bfe) (w 0xf5c23885b084db 0xf6c2f0845b04da 0x9b400e861e84db 0xb8c371426d8c16)) (q (w 0x9be18082fd05c2 0x9d20d8c17f0361 0x144426c83ff027a 0xc1a09ec4130a1e) (w 0x6fc2c242498492 0x116c0cb41bf88da 0x8fe225823e832f 0x143413e83f70b59)))) (q (q (q (w 0x19d406f8490853b 0xf4c38e40df88ee 0x165c2b5858b0547 0xea40da42a9837e) (w 0x24415483dd01ee 0x85c103840b0636 0x1664315872f02fa 0x60a154c3770046)) (q (w 0xf7422684550f5e 0x6f4365418381ee 0x166407b81830b0a 0x1ce431f41838046) (w 0xcec0ca81ed01be 0x2641bd83730dc2 0x13c23b85870b2a 0x15ac1d5858b07a6))) (q (q (w 0x6fc2cb80230b32 0x37e2cd82a90306 0x147405182650c85 0x6f40b884830d3e) (w 0x163c2c283dd01ee 0x56c326418381be 0x16620adc4610382 0x102c040815b063a)) (q (w 0x60c2cd80df0b1e 0x133410b829c82b7 0x90408380d30b32 0x9cc0658125047a) (w 0x94408081030546 0xf541e183c101ce 0x56c2c580d7009e 0x16342c38595073a)))))) (q (q (q (q (q (w 0x166c06f858f0102 0x6fc0c1856b0b2e 0x37e16d839081a7 0x34a092c21707e1) (w 0x56e1d580f70e2a 0xfcc1fe84310741 0x119407c82b50582 0xa2c02183d508ea)) (q (w 0x1bc23380d3073a 0x6fc0ad859701ae 0x34a021c0d3082a 0x10c06984270e32) (w 0x10c10985848087 0x51c1dd404381a6 0x26418d406f8286 0x165c021866881a7))) (q (q (w 0x10ec06c40d7837e 0xfd409d848f0e56 0x10040ed84370132 0x10142cd819904ce) (w 0x1664021817107c6 0x3662c88585003e 0x80414a837307e1 0x162c2c482a301f6)) (q (w 0x10c2c985870b2a 0x15ac0df859701ae 0xfec24a404381b2 0x1664397840b0a42) (w 0x3662c28591003e 0x3e61a4846b0729 0x165406c834707ca 0x16142c8801f0b32)))) (q (q (q (w 0x13fa06cc0430b1e 0x15ac285819d047a 0x12340ed812d044e 0xdf41ba80f90922) (w 0x161c2ca80d906de 0x7c2cc80d708ee 0x16342c585850b22 0x35e021858f0102)) (q (w 0x1614211874d0ad5 0x364040858c81b3 0xe14223844f0c72 0x163c06b859b0d82) (w 0x10e2c285910086 0xe42040c1c10c99 0xe1c3ce40d786be 0x3e60eb804281b3))) (q (q (w 0x98209dc29b0d0d 0xe2c2e7415b8652 0x6761ce874c8307 0x6fe23384330c31) (w 0x4840df82ed0ce1 0x1c9c233819d073a 0x18bc16483d9073a 0x1e0038042833b)) (q (w 0x17c20e0c35b0491 0x13920ebc5ff04da 0x6dc02141ed83ba 0x9861c28638836f) (w 0x17ca133c07d0d01 0xcea14dc601003a 0x742a0429d8816 0x742f642a98a86))))) (q (q (q (q (w 0x32402142ad8bf6 0xe401b81b2856b 0xe6109876e806f 0x1720d9c6f70085) (w 0x1e43d442b782ea 0x149c12e81750926 0xdcc31b82ff0636 0x10c1b7838d0132)) (q (w 0x17742ed80c9072a 0xa0c149827f0bae 0xe3212ec35b05ae 0xa0c13f839508ca) (w 0x97612e835b05ae 0x8940fb81350db9 0x5c41ee822701ee 0x1b842f14135837a))) (q (q (w 0x27a0fbc2070426 0x18dc18d80b702fa 0xdec1bc833b032a 0x15cc1d585e30132) (w 0x175c0648043026a 0x194204fc01f0bc2 0x40a09ac1990ede 0x2dc26f84d70c0e)) (q (w 0xeb41d980470ae6 0x18dc12f831b0a7e 0xde419d819505fe 0x17742da809906f6) (w 0x27c2ed801f0bc2 0x17840fb81350bc6 0x32402185d7003e 0x56c328409f84ba)))) (q (q (q (w 0x27c19486cd06ba 0x4ec170850a813f 0x124409682fd0602 0x178a05bc4770d1a) (w 0xe541a480b70072 0x16d415982d30706 0x175c00f85e10bba 0xe604f85d5003a)) (q (w 0x84c1c285650269 0x84416d8526826b 0x88a0cac5650ca2 0x149c0ba849504d2) (w 0x6541b7872f0816 0x18ac1b7819483ef 0x4d42f181f7040e 0x324021807d0072))) (q (q (w 0x742eb801f0bc2 0xe629f809f0baa 0x642064c72d0085 0x77c3ab812b8256) (w 0x65601c85d8826b 0x87c0e1873b0eb1 0x69e0d385f68387 0x7de190832f0b4d)) (q (w 0x168c2d986e50b49 0x55419085a7065a 0x116c3bd81f7073a 0xd8c1aa800a82ab) (w 0x105c13183c683ef 0x2c1a182488423 0x89e210876c843f 0x16920aec15d00b5)))))))) (q (q (q (q (q (q (q (w 0x123a124c5a7065a 0xc2212ec1df0f16 0x12041ab846300ce 0x7ce0f9804280cf) (w 0x2a212fc0870499 0x292131c04d00f2 0xf541484269870e 0x15e42c1851f05b6)) (q (w 0xe541b780d28523 0x95c109876f014a 0x147c16d82910af6 0x160c2bc83290aee) (w 0x9a41cb42918ae6 0x160c2bc82db0f62 0x18a2134c2910a3e 0x1354223844f054e))) (q (q (w 0x84c360876f0446 0x1d8c395816f0332 0x15d400e8577070a 0x15e4190857f04d2) (w 0xcaa134c51f0b06 0x542bb4291841a 0x59c02142a78aea 0x226044804282cf)) (q (w 0x10a15cc6fb0085 0x1f2c04741818302 0x1baa047c35f03ee 0x119c21941f7888e) (w 0x7f60fe80428577 0x10a06ec0dd0085 0x68402140d581aa 0x6960d280428343)))) (q (q (q (w 0x10a0ddc1bb0085 0x7c402141e583ca 0x68e0d1804283e3 0x2320cdc19b0085) (w 0x11a4021408d830e 0x21604280428583 0x10a03fc07f0085 0x6e402140838106)) (q (w 0x5fe0bf80428373 0x10a06dc0db0085 0x61c07240e381c6 0xb0e344804281cb) (w 0x10a0f5c1eb0085 0x1a4402142c58d8a 0xb5633580428593 0x10a16fc6c70085))) (q (q (w 0x1d5402142e38e8e 0x47e0c3811e85db 0x10a177c79b0085 0x31c02141d183a2) (w 0x8e0c38022818f 0x2ca0ffc1ff0085 0x61c2ae40b3830e 0xfe01f804285e3)) (q (w 0x10a004c0090085 0x22c021406980d2 0x26e04d80428117 0x10a040c1870101) (w 0x70c02141b18362 0x10e33680428387 0x17a2047c187011d 0x9d20c3c5ef02aa))))) (q (q (q (q (w 0x101a17ac21702fa 0x1ec429442f78176 0xd5439a80b685f7 0xccc17d834906c6) (w 0xaa42de85f908da 0x179403e801f03ae 0x75e05d862a816f 0x6643b783630bf5)) (q (w 0x2dc14d82fb0426 0x11b415a82a90666 0x76c2b881e6816f 0x2a404b85290892) (w 0x25e02785bd0bf2 0xa6e0f3821d09d9 0xa6c111842b0745 0xaae15582af05e2))) (q (q (w 0xaac05c83fb0535 0x17ec16b809700e6 0xd7c109819901b2 0x19dc0238577016e) (w 0x8743778756812f 0xe342b2421d83b6 0x2c213fc27f0506 0x13c428b84110766)) (q (w 0x3342fd84dd0566 0x40c0e280af019e 0x57c32a81690e9e 0x534205821d0446) (w 0xdbc315872f040e 0x17fc17c85f9072a 0x15dc027835f003e 0x25c13f8601008e)))) (q (q (q (w 0x2be05b809f0cee 0xd3c33a87ad0a15 0x17ec0be813b066e 0xb3c16982a309fe) (w 0x180423b827f015e 0x17e40238577012e 0x2dc04f82f90b7a 0x11e2a1801f0bfe)) (q (w 0x17dc2bb81bd0075 0x27c02383cd07a6 0x127201dc2b5016e 0x4bc2fb404780f2) (w 0xd543b14097830e 0xe24254409f8702 0x4bc13640af890a 0x5360ce8302825f))) (q (q (w 0xca41ac837f037d 0xd4430c417d85d6 0xb3c151418786b6 0x61c0a6856d0722) (w 0x16840be830304a2 0x16bc175832906b2 0xaa42a5414d82aa 0x416066810482fb)) (q (w 0x17d20c3c6a90ea1 0x17f20cec5a50076 0x123a0cec19d030e 0x1041ef41bf887a) (w 0x716097821a8083 0xa44103c2bb0c51 0x1940bd421b8656 0x67c1bf86590612)))))) (q (q (q (q (q (w 0x86c23380a5048a 0x19619482eb0522 0x9c206fc0df00ad 0x1cc183823b024a) (w 0x9442c0819301be 0xdfc34d858300ce 0x15f419b81fb033e 0x2942b980650ade)) (q (w 0x196175832906b2 0x1cc18381c100c5 0x19e048832901be 0xbac1ac8065040d) (w 0x14da032c0910652 0x28427d81c1010e 0xca41c186290146 0xb4c06b8536824b))) (q (q (w 0x19c31440d78652 0x19e09280d7014a 0x37c039823f0611 0x19c144835106fe) (w 0xca4175809100ca 0xca41ae40658d6e 0x1941c1837f0c52 0x77c13185c280cb)) (q (w 0x34c12c85370192 0xdec105820905ce 0x15f437080990dd2 0x15dc0e285730ade) (w 0x19e2b6826900ca 0x82c06982530c7d 0xdcc33e833b06f6 0x1d5c248829f0dc2)))) (q (q (q (w 0x15b4134847700ce 0x1942bb81c50ae6 0x68a032c56f0afa 0x15e2033c1fd01ba) (w 0xa142bf406580ca 0xa9a032c57900ca 0x194190857f03f2 0x1bd40308056814b)) (q (w 0xdb413e86e3088a 0x90411e825b075e 0x1a7419b827704ea 0xb3c16b82db0c52) (w 0x1942ba856f0afa 0x125428f40578ae6 0xe541bf862907f6 0x102c20680a500ae))) (q (q (w 0x7c2c084770e5e 0x1941d5832b054e 0x15e42b683210afe 0x15c134856c80af) (w 0x2040a981fe80af 0xf5415086450cbe 0x93c2bc8461073a 0xfe408386950052)) (q (w 0x15c2bd806508c2 0x1cbc205842c8053 0x18a42c183fb05ae 0x742bb837f070a) (w 0x147a030c0650aea 0x184040c39505b6 0x15e400e8577041a 0x15d41ea80290b02))))) (q (q (q (q (w 0x15ec0aa857f00ca 0xdbc040402980ae 0x10e2014c5790052 0x9ba02bc1450286) (w 0x15f403982e30056 0xb0416f80650aea 0x1d4a015c0290692 0x5c06882e1047a)) (q (w 0x1f413382fd0602 0x15bc2be802b00c3 0x11dc248812d03b6 0x9a401483490cea) (w 0xacc2b680650aea 0xd8c1aa85810c52 0x15cc014853706ca 0xdfc2ab40298af2))) (q (q (w 0x19606380288057 0x1692040c0db0051 0x1b7416a40a5803e 0x35e1e78014818f) (w 0x1ab206dc10f0051 0x11d420a84650e76 0xa9432740dd87aa 0x1054057820d07aa)) (q (w 0x4fa057c0dd0e76 0x58c01440df82de 0x141c00f851a821f 0x4bc22c41258a06) (w 0x25e0d38096825f 0xada043c087043d 0xb04021413f85b6 0x50e10a87308087)))) (q (q (q (w 0x3204dc17f0135 0xf9c285400d85e6 0x15e0a3805682a7 0xa20b1c16d0051) (w 0x5c401440d581aa 0x5c61f1802882db 0xa20bdc3d90051 0x5cc014419f837a)) (q (w 0x5960b2802882e7 0xa20d1c1b90051 0x3dc01440f181e2 0x426084802881ef) (w 0xa207ac0f50051 0x444014410b8216 0x3f607f80fc8053 0x4f2072c0ff01c9))) (q (q (w 0xad428140ff87d2 0x4460278091051e 0x13f411b8235064a 0x13f40888500827b) (w 0x6e600482d48223 0xb2c2b181d70a11 0xdbc28181b9066a 0x8dc11a8111064e)) (q (w 0x140409e84fd024a 0x4a088c17107c2 0x4f628181110192 0xca4046808f0609) (w 0x1d5a046c4670352 0x193a047c1df020a 0x8dc119813d011a 0x444143828d0502))))))) (q (q (q (q (q (q (w 0x404073809a811b 0xb041d280cb00d2 0x13c04682330472 0x4e407240698a06) (w 0x116c25d83a5020b 0xa04130864e8223 0x1ee209cc287051a 0x99c1a6834b04aa)) (q (w 0x1c741f7874f0202 0x1b416780cb0a02 0x5bc1fe84370746 0xa3411484f70246) (w 0x8e4119804f050e 0x13cc217406d824a 0x77c1a6834b051e 0x19d43ab850108f6))) (q (q (w 0xe8c284846707ea 0x1b40728139074a 0x1a40928229009e 0x1b611c8233011a) (w 0x4161d28105073d 0xb2a036c06d0a05 0x102c382872f0182 0x146423a83c10a12)) (q (w 0x414233850100da 0x494119823900d2 0xf12034c08d046a 0x2fc251406d81ee) (w 0x30633b8012817f 0x4160348503033e 0x1b2014c16d0051 0xf34082406d8472)))) (q (q (q (w 0x23411a806d0a32 0x1b41e9806880db 0x65c327406989fa 0x172c1408287051a) (w 0xf84088406980d2 0xe140ea830280db 0x4160cf8224811b 0x4fc16681710869)) (q (w 0x13c292816d05b6 0x140c04c80a9008a 0x44627e80690a26 0x8cc23382370619) (w 0x4a088c11100e6 0x4e28d811106be 0x144c088c01d0a35 0x4e009850100d2))) (q (q (w 0x4c2e5806d021d 0xae4009c2390466 0x6dc060406d8b96 0x1b5a060c5030026) (w 0x44403641258386 0x1a2036c0690a26 0x6e00d81090906 0x19a014c19f0051)) (q (w 0x19e2298447010a 0x1a60aa83210b51 0x2160b181650241 0x1682015c3830055) (w 0x5c421b41098072 0x83c257411182da 0x1ae4310836f0816 0x95c04c867d01a6))))) (q (q (q (q (w 0xb5c1fd81108243 0x17c01a805a8223 0xb940238018806b 0x4dc01080e4808f) (w 0xb5c1fd83a70562 0x8c03580968043 0x5342d440238622 0xb401880a880b7)) (q (w 0xc61098104805b 0xfc202fc0af0b4d 0x2041774097852a 0x4160ee831881cb) (w 0x4de30183cd0bb1 0xedc0a082bd0b75 0x39c0f380cd0772 0x6bc0da8545033e))) (q (q (w 0x5ac0c881770882 0x170403e849f031a 0x4e610981db0c0a 0x14f42ec81470779) (w 0x3341dc83b7005a 0x6bc0da819f01ce 0x6340c881770882 0x2bc30186050b82)) (q (w 0xda40e6402d8426 0x111c242838b0c9e 0x15140f381430ebe 0x4e42f3802d00e6) (w 0x84c0ed80af0c06 0x11416c852a805b 0x193c04385e7051e 0x1d7c242838b063e)))) (q (q (q (w 0x15140f381690286 0x24405080a30a36 0x182c15a8213005a 0x5fc01f8124805b) (w 0x14aa043c213036e 0xb4109822302ea 0x3e4078809a805b 0x71c21a409b83e2)) (q (w 0x4406041258836 0xd4c09cc00b001e 0x11cc3b5813d86c2 0x18b4322846e827f) (w 0x73c2278085073e 0x11841fc864d0ed2 0x10fc384414182e2 0x53600f85a2828f))) (q (q (w 0x2a417e814704dd 0x158a0a3c3cd009e 0x3043cc844b0146 0x14ec0f581a50586) (w 0x66a0aac11b02fe 0x14ec0f5815500fe 0xe14086879082ab 0xacc0a3806082c7)) (q (w 0x5ac0ef853b0f86 0x16ac2ce834900fa 0x46e08d815480c3 0x1054386867b029d) (w 0x38412581f6828f 0x3c00940e18812 0x12b4242800b0022 0x1f32005c3850ede)))))) (q (q (q (q (q (w 0xb4c09c400f85a6 0x5ec0b6870d054a 0x158a008c41503f6 0x4c05180418082) (w 0x1144229826101c2 0x4e41c286c1001a 0x4e0cc82130ede 0x3e432a841d0de1)) (q (w 0x82043c08703ca 0x113c223835b048e 0x56c1ae81388043 0x11a070c3290d9a) (w 0x6c2023c6250886 0x53e0d180f50146 0x4f20aac2310f49 0x5020adc1410e46))) (q (q (w 0x52c076413d827a 0x35606a811a8283 0x18408dc7630a45 0x1840d180d480c3) (w 0x16842d4838504c2 0x168c062815b0b62 0xb206ac46d0b4e 0x180c2ec83cd0406)) (q (w 0x444005415b81aa 0x2e06a815b0426 0xe1400581b301a9 0x19dc2a0400b82b6) (w 0x4dc00a415b833e 0x5962f3800b033a 0x6643b781110559 0x2c06a81650426)))) (q (q (q (w 0xf1413282cc8017 0xa2a01ec03d0786 0xb5c09c40d581ee 0x1d942278147004a) (w 0x2a012c1fb070a 0x80c305400b81aa 0x4742d041118b4e 0x5401685f4823b)) (q (w 0x169c0578603079e 0x2be00581110916 0xe142d880130365 0x5961c28706828f) (w 0x122c0b4c02d0b4d 0x84c2d841118222 0xff402880de8337 0x54088819c81bf))) (q (q (w 0x1244096848c8223 0x12b42428138825b 0x51a0d2c3850ede 0xe142e384af082a) (w 0x168209fc13f0336 0x1054030c5a900c2 0x4fc0098385095e 0x51e1c284af082a)) (q (w 0x15403680630081 0x1dbc3e18067001a 0xb5c257841502ca 0x12b42298451034a) (w 0x6740a3853b070a 0x51c0d98111002a 0x44400a819d070a 0x84c1c28060801b))))) (q (q (q (q (w 0xf540124041827e 0x1f0c08d40418082 0x15600a819d070a 0x4cc033824f03ed) (w 0x15420d800f0952 0x159400a819d070a 0xe142d083710196 0x444130800b0082)) (q (w 0x14ec0068015033a 0x16a2006c00d0426 0xf3c1e5811d032a 0x36006800b07a6) (w 0x148a020c041028d 0x1f0c3b140558366 0x9840d9800f0a76 0xe14006815f00aa))) (q (q (w 0x2bc00e819d0082 0xe1420a8296801b 0x7600685e6801f 0x4e416b8013010d) (w 0x4e0cc82130ede 0x804023836f0455 0x179419982570546 0xa4c16b80870026)) (q (w 0x84c0cc876f0272 0x11b42f483cf0072 0x2c2d185b90bd6 0x372005c00d003a) (w 0x168c00e800b001e 0xd5c09c400b801a 0x3639984730432 0x35409b800b02d2)))) (q (q (q (w 0x2140b88124801f 0x58c20d84a9090e 0x92009c32905d6 0x2c007801302f6) (w 0x3c1e98168801f 0x362ec800b001a 0x3c15182cf072d 0x2c18182510652)) (q (w 0x44c32c400f801a 0x84c0468227088e 0x88405080c10d82 0x168419482eb021a) (w 0x36005800d001e 0x169a007c6470679 0xc2009c00d070a 0xb2009c01302da))) (q (q (w 0x2c2d385450e96 0x341c2801307a6 0x3600683850bb2 0x1682009c0d103a5) (w 0x4a424f401d832a 0x45400d810a804b 0xe740cf816d0052 0x63c06681e28037)) (q (w 0xc842d34029831a 0x67c33b402d8c12 0xe62d7854b0063 0xd24020c7630a61) (w 0x5740ab4047805a 0x14c424a817500a6 0xe1401582d707f6 0x16bc2a580470706)))))))))) (q (q (q (w 0x5d42984047805a 0xb5c1fd843700ab 0x11c1ea80410056 0x65c01683490b5e) (w 0x137c081402b805a 0x1060708608805b 0x1a5c36e80cb01bd 0xbf40ed84430892)) (q (w 0x14c4023c07d02d6 0x1042f785af0056 0x15c081402b8a96 0xc84015404181d2) (w 0xc4412483da80af 0xf0a015c02b00ae 0x15e1ce80f702f6 0x177a030c419083d))) (q (w 0x19e01585fd0cfa 0x107c2ab80210285 0x1884109819901b2 0x15242f7835f00ce) (w 0xe4308854b0bbe 0x16bc01585fd0132 0x218c12 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(3,1892404),(4,12953575476),(5,17114497145),(6,17114521721),(7,8117549295362765340820),(8,1148544913673560104),(9,10773137254018569101316),(10,66527433515093),(12,2150168177918503742550628840783876),(13,8560329699925607890984),(14,991304),(15,16980385985),(16,1117019163237220405),(17,1139477233024032821),(18,572008835427295285),(20,95509714803323903571992596),(21,14429388853),(22,262474722539840100962331312136),(24,12953296936),(26,936845489248239751),(27,104465953792135),(28,16643981352),(29,1013427576855535702),(30,8560329705974398566543),(31,140200685658164),(32,4685941425711475925000),(33,869295895099056180),(35,7121150357314151817269),(37,1787980734951661572),(42,136352395305080),(43,15973802024),(45,1013428127954108518),(47,17114652896),(48,70126220870265384063074461),(49,118210721669252),(50,12616892456),(52,2039910),(53,139102516093015),(55,468430990793383983),(56,986374640124461203),(63,86321663205428),(64,11073388584),(65,117107988783156),(68,117108525670452),(69,959367887646138420),(71,38388006927186405009727496),(74,68725852823612),(75,3911115112128344268866),(77,106115556081704),(78,876630),(79,1148541614735728785),(82,139103322161238),(86,544994385696727110),(88,97926828689894800309157892),(89,623988277804234892915739033653),(91,8301998720050741059670),(95,69827176546367),(96,9798992004),(97,8302007728900605714580),(98,1117016417009041600),(99,106114416033844),(100,117110941655092),(104,1315075283132653572),(105,6308945990),(106,17114652712),(107,544992185599828009),(108,140202833838287),(109,8560118003803140194344),(110,140203236442305),(112,15101255893),(113,11074052148),(114,101165002293288),(118,32038674249289998237229062),(119,727940178934488086356751859717),(120,11745419304),(121,1148544913472225320),(122,11208286248),(123,15503515688),(124,106115557081140),(125,544975691784421417),(126,1035923583015108649),(127,20937592538597162213973322438581534738),(130,68723436593172),(131,16980435108),(132,15100485704),(133,8560118009300832780328),(135,2039848),(138,1044962122311327879),(139,88255421988844984502124548),(140,4575269945379467411500),(143,1135012671898640437),(144,614076596502565472700532973641),(148,69825297096763),(149,490925348289355796),(150,68727664771117),(151,68177841807427),(154,572025875709927444),(156,14631420108),(157,68727664648261),(158,1139534415011627048),(160,33551602465282556351012870),(161,140204511338671),(162,69827176046639),(164,69827377356839),(166,139103322144852),(167,118206560108584),(168,12819341489),(169,4021795574921199894572),(170,88859885128351824950394886),(172,17114652865),(173,116561185243176),(179,1013428127953821748),(182,12953460776),(184,1908776),(185,11879456808),(189,15638257704),(190,1117016417009041564),(191,1466420),(192,12013690932),(193,9408956492909435781240),(195,16711860310),(201,4686036001855420047430),(202,12953002056),(206,1753174),(207,12953526312),(208,9002839868169239298100),(209,12415565864),(211,1139537163924217958),(213,314467601055266502029913276420),(217,140202632290356),(219,12953526324),(220,12953239604),(221,16711622708),(223,68726724984883),(229,463918595274473513),(232,139103321694260),(236,139102985560117),(240,139103657795686),(243,106115557081245),(244,1463717712080592900),(246,68725651234869),(247,572013783632502857),(249,106115556941876),(250,139103254290519),(251,138004548583588),(253,140203236532443),(256,468430991934496847),(258,32947139713126520442175554),(262,15503909071),(264,1044962121573064870),(267,69827377635407),(289,869295895099048086),(294,990910129816895621),(302,563017027187785773),(303,990910129816969349),(305,40135731363845),(309,56630687998025),(318,15053020595190753755202),(322,16711950549),(327,46732801130504),(334,16040058967),(337,544979540276461609),(346,1581108),(348,2039860),(352,2007092),(354,614092010897349625797971738676),(355,218257487486980),(356,828760197904244788),(357,382846104058011670),(362,106115623993396),(372,14757823148216879308818),(374,828760198508224564),(378,4686036001855554265096),(379,8523849751),(389,1769950940997263366),(400,2040001),(414,990910129817288852),(435,1842008535035191302),(441,745559),(444,8523595835),(460,29140346839060),(461,468430988847120391),(504,3911115112128344326210),(521,1648386740299874350),(558,200118431744061),(573,68726724976693),(601,16980353216),(602,1751936540138848260),(604,1787965337157812228),(607,1823994134176776196),(608,1842008532686258180),(611,3252517),(614,3350821),(615,3252519),(616,3350823),(617,1769972931565568044),(619,1783483730447679532),(621,1819512527466643500),(622,1842030525603495980),(628,119688268305299409180672066),(631,3318085),(634,3318097),(639,468418346611146793),(670,2150098844208105591415721020260358),(680,56630687899667),(681,4058752127208774099017),(685,463918595878494230),(691,2150190453584585897409895756611588),(798,47833252274185),(805,88859885128367218314510359),(816,382843355278901268),(826,69827377856604),(827,12953518237),(830,69825901289545),(842,134156258173124),(850,69825297104947),(856,7674638263315883761806),(858,127006479278120),(860,4058752127208035762198),(863,1117010915222388856),(868,116558701961237),(871,1144052858179518559),(873,16980123832),(874,463922444504735766),(877,126451958226985),(878,12953575596),(883,15503769766),(884,8523538514),(898,69827377872958),(900,468430992672219143),(912,139650930188414),(915,127558852821167),(926,980480550969046753614878007362),(935,468414496642506788),(936,2039992),(945,123709958094993),(947,5839020054),(953,8120721449),(961,57179504140296),(982,563017029805056045),(990,3837242549296160636935),(1003,56630687973449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613013,get4 s2613013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xf44010816f0241 0xac2fe85af0c22 0x1b72010c0390bbe 0xf54030843707fa) (w 0x1824298803985b6 0x1542a580210b5e 0x1c406040218b5e 0x1ac401a805880ab)) (q (w 0x2cc08f813100a2 0xac0c340358172 0xc84010402b8042 0x166034802080a3) (w 0x14602882850b4d 0x168a030c3210b41 0x14601080510642 0x144015826b00b1))) (q (q (w 0xee2010c02100c2 0xcc058402b8296 0x96c02482748067 0x12fc019810080a3) (w 0x124426d818909de 0x843b983d303da 0x1660d386128067 0x2c2030c14d0be1)) (q (w 0x17fa033c4bf04b6 0xca40614069814a 0x133c07784b880db 0x21631e878280e3) (w 0x632043c1e90161 0x29c043408d837e 0x9040678660810f 0x29e17b80a8814b)))) (q (q (q (w 0x6e07b817b0035 0x2be2fa86030b4e 0x16a059c1e10c25 0x4f205cc0b30036) (w 0x16c40bd80f70422 0x2bc059801b0172 0x17da034c0af00d2 0x17fa05cc615001a)) (q (w 0x15a061c623001a 0x841888059053a 0x33e018854c80af 0x188a02bc05700d1) (w 0x8c02c805701aa 0x15e01080690622 0x1b9a034c0b30c05 0x40407d80e704a2))) (q (q (w 0x41c34a80cb0476 0x13c1e9846107f2 0x1a401080570167 0x17fa065c60b00d3) (w 0x1a9401440d581c2 0x2ec05e84e7004a 0x1f40528773058e 0x35401085f10596)) (q (w 0x9602b80690196 0x9406180b30171 0x6aa012c02100ae 0x264367802984c6) (w 0x8418884a10ee6 0x8401280570046 0x188c0ac85b080af 0xc44011805900ae))))) (q (q (q (q (w 0x40a011c021004a 0x9623b81450292 0xcf4126806300a9 0xf541a48115001e) (w 0x11dc019820d073a 0x1d42a285e700e6 0x17d4053807d00f2 0x23c04e80250c06)) (q (w 0x8c05783d3009e 0xec2d2400f8042 0x6c2a3403b8042 0xe7401e401b8062) (w 0x148c16d817300ba 0x5ec35a8211008a 0xf417b828e807b 0x6c2d4805b0b46))) (q (q (w 0x6e00780230076 0x1c405881610f79 0x134c26b84f109c2 0x843b983d309ba) (w 0x8240e4403d809e 0x2ac01e81dd02f2 0xf5439381e7016a 0x11dc0198349073a)) (q (w 0x1e40398025011e 0x1f42f485a300ea 0x8402783d3014e 0xec05380e10d92) (w 0x6c027800f0046 0xdec014400f813a 0x6e374822f0132 0x9623d820503d9)))) (q (q (q (w 0x1692007c01b001d 0xe200dc5b3001a 0x18342a785330e42 0x6c0ce800d0053) (w 0xce010800f0172 0x16cc01cc0310a9d 0x11602f8602807b 0xc62d480310a8d)) (q (w 0x4e412982930031 0x3cc1b783870636 0x7ec00885ab0b3a 0x98c01e80450062) (w 0xcc00783730132 0x34c149873c8023 0x3641b781390096 0x14b41af809f0ec6))) (q (q (w 0x185430185e90a8e 0x16ca00cc3730c1e 0x14c01a40298052 0xd7c16d80d90272) (w 0x84005853b0a46 0xa402281fb01ba 0x98c05480730032 0x3c011848b0132)) (q (w 0x5402787730622 0xcc010801107a6 0x169c0cf86d2801f 0x7c06740118c16) (w 0x12cc0ec40198022 0x8c07080608047 0x4401d80190b62 0x3400f860c8023)))))) (q (q (q (q (q (w 0x4a00cc01b033a 0x136c26b84bf098e 0x1340248135020a 0x82c3824013814e) (w 0x4e0098023881e 0x1440c9821705a1 0x136c27a84bf04b6 0xa60108023079a)) (q (w 0xde404a837d0049 0x18c19e402583ba 0x5dc1a481af04be 0x48c12e87ad0dba) (w 0x179c2a280250052 0x1cc03e807900ea 0x17d42e0819f0026 0x4423b800f013a))) (q (q (w 0x4c1168154804b 0x29c26b8049099e 0xf3408281350046 0x56a011c09d0042) (w 0xec011807d01c2 0x8e008800f004a 0x4e2ce85ab0025 0x168c29d806d0b4d)) (q (w 0x1694009807300fa 0x46008800f0046 0x67400680390035 0x38430640138042) (w 0x4400940238be6 0x4e27780668023 0x962fc800d0c35 0x16c2014c1f50c15)))) (q (q (q (w 0xa4030806b019e 0x12405840298042 0x131426584b509de 0x156c01781408063) (w 0x110422185530772 0x2b41e680d1031e 0xa2017c02104ae 0xa601083cd002a)) (q (w 0x11042a981410771 0x5c0c8818f03be 0xf34000804d04e6 0x840828257015a) (w 0x77c095808c8003 0x4140008031005e 0x15441e6801504ae 0x3fa000c0290042))) (q (q (w 0x10fc17282bf0056 0xf3436a855b0d72 0x5e010855104ae 0x19f40008079010e) (w 0x841e6801504ae 0x145c09a84128003 0x4140a584d101da 0x2142a983b90c96)) (q (w 0xc118812f0ece 0x95c056800104f6 0x8400783cd0022 0x3341cc874e8003) (w 0x46405e81288007 0x63422087088023 0x27402080110a7a 0x1dcc02780a90006))))) (q (q (q (q (w 0x13c0538021079a 0x6600c80208023 0x11c037825509d1 0x159c29984d70206) (w 0x2942a78093058e 0x41430680e10be6 0x6c00680190186 0x13c0548773033a)) (q (w 0x4401283cd0006 0xe000800f0042 0x1112008c5670059 0xecc1d884a305d2) (w 0x1427081610206 0x5e403e825b0616 0x10404e801108fa 0x1dcc027807900ea))) (q (q (w 0x136a002c021079a 0x843b983cd0026 0x1d403c807d009e 0xa8c04b80fa8023) (w 0xde4002837506fa 0x1043b9809d0022 0x1601083cd009e 0x2c41d980bf0949)) (q (w 0xd9c0c584f1087a 0x1d3c1cd8101024e 0x1e403e8005019a 0x841e6804f0ee6) (w 0x6740068022800b 0xc010800500fa 0xfc2001c001001e 0x1dcc0e5829503de)))) (q (q (q (w 0x2b41e682a30402 0x5a002c02104ae 0x843b980050132 0x600780010006) (w 0xe05081850485 0x162a2801f0a75 0x362a7800d0a85 0x82007c00b0be5)) (q (w 0x600085d90212 0x682008c0b70b49 0x4e00081810106 0x54c14c813b09fd) (w 0xf4c23b8675025a 0x36c0a88036802f 0x407a81a30216 0xb0400980c102e2))) (q (q (w 0x1940bf81a30116 0x169a009c0010102 0x406485a502ce 0x22c05180c08033) (w 0x6dc02180c70006 0x40bf85430a76 0xb743eb40198032 0x72c1af823b061a)) (q (w 0x32404485a90b4e 0x7e00080070582 0x7c00082b50a75 0x4e0098019003a) (w 0x4c2d780c90a95 0x4e00082b90002 0x66246845d0921 0xb0200ec001036d))))))) (q (q (q (q (q (w 0x40bf401f8002 0x8e00080e28043 0xb12012c00101f1 0x416440298002) (w 0xb600082d48057 0xbb2017c0010365 0x40e840318002 0xd600081168067)) (q (w 0x2201bc001007d 0x400340098002 0xe6000807e800f 0x6ea01dc0010085) (w 0x40f9403d8002 0x1060008080807f 0x68a021c0010371 0x403240458002))) (q (q (w 0x12600080e4808f 0x26a025c001029d 0xd3400b40018002 0x3ac01a401784f2) (w 0x6201ac4cd0982 0x66286827d0696 0xd603d80770069 0x1802007c00f0bdd)) (q (w 0x16ba026c5fd0016 0xe4060401b8036 0x11402480210062 0x94078810a8073) (w 0xe429d402582da 0x6023804b0002 0x169c012c0450049 0xe6020804702e2)))) (q (q (q (w 0x5c408780250189 0x402380410026 0xf43a840018072 0x185406b8620804b) (w 0x4c0078001000e 0x3040188540801f 0xec001802d0146 0x168c2f28009003a)) (q (w 0xaa01cc0210026 0x28c05480c100e6 0x654021804f0122 0x8400e803b0006) (w 0x169c2fa803d8002 0xcc00240418c12 0x6401a80a6800b 0xf3c02782f5002e))) (q (q (w 0x16c408484770002 0xf42ce85a9000a 0x2740098011000e 0x1afc018854a800b) (w 0x17f4004801d005a 0xe402080050b5e 0x4c2f340058042 0x4436d80148023)) (q (w 0x143048001000e 0x7433b817c8023 0x141888011018a 0xfec0fb40058026) (w 0x3f401781430306 0x240d68001000e 0x30401580270046 0xec00180430146))))) (q (q (w 0x34310801d0042 0x10c05180c10062 0x6c00e803b0006 0x4c0028021009a) (w 0xa401f854a8003 0x16bc021801d006e 0x14000800f0016 0x128013003e)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h44 h58 h59 h64 h76 h81 h91 h100 h114 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613013 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1545,(R u120 Z2794 120),Z4132⟩,⟨Z492,(R u101 Z1890 101),(R u121 Z3137 121),Z492⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3694,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),Z2411,Z4032,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1655 u80 80) u128 128),Z2849,Z4166⟩,⟨(R u91 Z554 91),(R u101 Z1932 101),Z3211,(R u91 Z554 91)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2217 u123 123),(R Z3901 u8 8),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1338,(R u114 Z2589 114),(R (R Z4067 u32 32) u100 100),Z1338⟩⟩,⟨⟨(R u65 Z129 65),Z1727,(R u57 Z2927 57),(R u65 Z129 65)⟩,⟨(R u15 Z743 15),(R u101 Z1985 101),Z3327,(R u15 Z743 15)⟩,⟨Z1129,(R u101 Z2313 101),(R Z3950 u14 14),Z1129⟩,⟨(R u91 Z1429 91),(R Z2641 u123 123),(R Z4085 u48 48),(R u91 Z1429 91)⟩⟩,⟨⟨(R u1 Z420 1),Z1788,(R u121 (R u114 Z2977 114) 121),(R u1 Z420 1)⟩,⟨(R u114 Z928 114),(R u57 Z2070 57),Z3546,(R u114 Z928 114)⟩,⟨(R (R (R Z1206 u8 8) u32 32) u56 56),Z2369,Z4003,(R (R (R Z1206 u8 8) u32 32) u56 56)⟩,⟨(R (R Z1521 u14 14) u32 32),(R u120 (R u114 Z2684 114) 120),(R Z4112 u100 100),(R (R Z1521 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u15 Z1569 15),(R u114 Z2798 114),(R Z4138 u48 48)⟩,⟨Z504,(R u101 Z1895 101),(R u121 Z3150 121),Z504⟩,⟨Z1029,Z2166,Z3769,Z1029⟩,⟨Z1305,Z2420,Z4037,Z1305⟩⟩,⟨⟨(R u65 Z71 65),Z1659,(R u120 Z2888 120),(R u65 Z71 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1937 101),(R (R Z3258 u123 123) u128 128),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),Z2250,(R Z3908 u8 8),(R u21 Z1080 21)⟩,⟨(R u91 Z1375 91),(R u114 Z2593 114),(R Z4072 u32 32),(R u91 Z1375 91)⟩⟩,⟨⟨(R u12 Z150 12),Z1756,(R u121 Z2932 121),(R u12 Z150 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),Z3493,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1140 21),Z2329,(R Z3955 u14 14),(R u21 Z1140 21)⟩,⟨(R Z1470 u157 157),(R Z2646 u123 123),Z4093,(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1814 u100 100),(R u121 (R u114 Z2981 114) 121),(R u65 Z441 65)⟩,⟨Z943,Z2086,Z3602,Z943⟩,⟨(R u120 Z1217 120),Z2373,Z4015,(R u120 Z1217 120)⟩,⟨Z1530,(R u37 (R u21 Z2716 21) 37),Z4117,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1584 91),(R Z2829 u56 56),Z4151⟩,⟨Z512,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z512⟩,⟨Z1040,Z2170,Z3821,Z1040⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2483 u80 80),(R Z4041 u48 48),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1678 1) 37),(R u120 Z2908 120),(R u1 Z103 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z1957,(R Z3263 u123 123),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),(R (R Z2271 u76 76) u100 100),(R Z3915 u8 8),(R u85 Z1104 85)⟩,⟨(R (R u91 Z1391 91) u123 123),Z2610,(R Z4077 u32 32),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z287,Z1765,(R u121 Z2940 121),Z287⟩,⟨(R Z906 u50 50),(R (R (R Z2035 u8 8) u48 48) u56 56),Z3506,(R Z906 u50 50)⟩,⟨(R u85 Z1157 85),Z2356,Z3981,(R u85 Z1157 85)⟩,⟨(R u85 Z1487 85),Z2657,Z4101,(R u85 Z1487 85)⟩⟩,⟨⟨Z455,(R (R Z1839 u44 44) u164 164),(R (R Z3100 u123 123) u128 128),Z455⟩,⟨(R u91 Z967 91),(R u121 Z2102 121),Z3641,(R u91 Z967 91)⟩,⟨(R u120 Z1226 120),Z2394,Z4021,(R u120 Z1226 120)⟩,⟨Z1537,(R u101 (R u85 Z2742 85) 101),Z4122,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1597 91),(R u120 Z2839 120),Z4157⟩,⟨(R u15 (R u12 Z519 12) 15),(R u37 Z1908 37),(R Z3206 u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3854,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1334,(R (R Z2487 u80 80) u128 128),Z4048,Z1334⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),(R u65 Z117 65)⟩,⟨(R Z723 u80 80),(R u37 Z1961 37),Z3321,(R Z723 u80 80)⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),(R Z3944 u14 14),(R u85 Z1109 85)⟩,⟨(R u91 Z1422 91),(R (R Z2618 u59 59) u179 179),Z4081,(R u91 Z1422 91)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1774,(R u121 Z2973 121),(R (R Z352 u69 69) u79 79)⟩,⟨Z923,(R u120 Z2053 120),Z3522,Z923⟩,⟨(R u85 Z1168 85),Z2362,(R Z3993 u100 100),(R u85 Z1168 85)⟩,⟨Z1496,(R u114 Z2677 114),(R (R Z4105 u48 48) u100 100),Z1496⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1875 37),(R u57 Z3111 57),(R u12 Z473 12)⟩,⟨(R u91 Z980 91),Z2117,Z3665,(R u91 Z980 91)⟩,⟨(R u57 Z1242 57),(R u15 Z2400 15),(R Z4025 u48 48),(R u57 Z1242 57)⟩,⟨Z1541,(R u120 (R u114 Z2790 114) 120),Z4127,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1546,(R u120 Z2795 120),(R Z4134 u48 48)⟩,⟨Z495,(R u101 Z1891 101),(R u121 Z3138 121),Z495⟩,⟨(R (R Z1014 u28 28) u148 148),Z2154,Z3703,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2413,Z4033,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1656 u80 80) u128 128),Z2850,Z4167⟩,⟨(R u91 Z558 91),(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 Z558 91)⟩,⟨Z1076,(R Z2219 u123 123),(R (R Z3903 u8 8) u32 32),Z1076⟩,⟨Z1339,(R u114 Z2590 114),(R Z4068 u32 32),Z1339⟩⟩,⟨⟨(R u65 Z130 65),(R Z1735 u50 50),(R u57 Z2928 57),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3328,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),(R Z3951 u14 14),(R u21 Z1130 21)⟩,⟨Z1431,(R Z2642 u123 123),(R Z4086 u48 48),Z1431⟩⟩,⟨⟨(R u1 Z421 1),Z1808,(R u121 Z2978 121),(R u1 Z421 1)⟩,⟨(R u114 Z929 114),(R u57 Z2074 57),Z3559,(R u114 Z929 114)⟩,⟨Z1213,Z2370,Z4006,Z1213⟩,⟨(R (R Z1524 u14 14) u32 32),(R u120 (R u114 Z2686 114) 120),(R Z4113 u100 100),(R (R Z1524 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u15 Z1573 15),Z2806,(R Z4139 u48 48)⟩,⟨Z505,(R u101 Z1896 101),Z3158,Z505⟩,⟨Z1037,Z2167,Z3810,Z1037⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2425,(R Z4038 u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1666 1) 37),(R u120 Z2892 120),Z88⟩,⟨Z618,(R u101 Z1938 101),(R (R Z3259 u123 123) u128 128),Z618⟩,⟨(R u21 Z1083 21),Z2252,(R (R Z3909 u8 8) u48 48),(R u21 Z1083 21)⟩,⟨(R u91 Z1384 91),Z2594,(R Z4073 u32 32),(R u91 Z1384 91)⟩⟩,⟨⟨(R u12 Z155 12),(R u114 Z1757 114),(R u121 Z2933 121),(R u12 Z155 12)⟩,⟨Z883,(R u101 Z1998 101),Z3495,Z883⟩,⟨(R u21 Z1142 21),Z2335,(R Z3958 u14 14),(R u21 Z1142 21)⟩,⟨(R u85 Z1475 85),Z2647,Z4098,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1815 u100 100),(R u121 Z2982 121),(R u65 Z443 65)⟩,⟨Z946,(R u121 Z2093 121),Z3613,Z946⟩,⟨Z1219,Z2374,Z4017,Z1219⟩,⟨Z1532,(R u37 (R u21 Z2719 21) 37),Z4118,Z1532⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u91 Z1586 91),(R Z2830 u56 56),Z4152⟩,⟨(R u15 (R u12 Z513 12) 15),Z1905,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1041,Z2188,Z3823,Z1041⟩,⟨Z1325,(R (R Z2484 u80 80) u128 128),Z4043,Z1325⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2909 120) u128 128),(R u1 Z104 1)⟩,⟨(R Z719 u80 80),Z1958,Z3317,(R Z719 u80 80)⟩,⟨(R u85 Z1106 85),(R (R Z2273 u76 76) u100 100),(R Z3917 u8 8),(R u85 Z1106 85)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2613,(R Z4078 u32 32),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨Z288,Z1770,(R u121 Z2941 121),Z288⟩,⟨(R Z908 u50 50),(R u120 Z2045 120),Z3517,(R Z908 u50 50)⟩,⟨(R u85 Z1159 85),Z2358,Z3983,(R u85 Z1159 85)⟩,⟨(R u85 Z1488 85),Z2667,Z4102,(R u85 Z1488 85)⟩⟩,⟨⟨Z459,(R (R Z1842 u44 44) u164 164),(R (R Z3101 u123 123) u128 128),Z459⟩,⟨Z969,(R u121 Z2106 121),Z3651,Z969⟩,⟨(R u120 Z1227 120),(R u15 Z2395 15),(R Z4022 u100 100),(R u120 Z1227 120)⟩,⟨Z1538,(R u101 (R u85 Z2746 85) 101),Z4123,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1634,(R u120 Z2840 120),Z4160⟩,⟨(R u12 Z521 12),(R u37 Z1910 37),(R Z3207 u128 128),(R u12 Z521 12)⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3866,(R u85 Z1060 85)⟩,⟨Z1335,(R Z2511 u50 50),Z4049,Z1335⟩⟩,⟨⟨(R u65 Z118 65),Z1712,(R u57 Z2924 57),(R u65 Z118 65)⟩,⟨(R u16 (R u15 Z730 15) 16),(R u37 Z1969 37),Z3322,(R u16 (R u15 Z730 15) 16)⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),(R (R Z3946 u14 14) u32 32),(R u85 Z1111 85)⟩,⟨(R u91 Z1424 91),(R (R Z2619 u59 59) u179 179),Z4082,(R u91 Z1424 91)⟩⟩,⟨⟨(R Z403 u80 80),Z1775,(R u121 (R u114 Z2974 114) 121),(R Z403 u80 80)⟩,⟨(R u114 Z924 114),(R u120 Z2057 120),Z3524,(R u114 Z924 114)⟩,⟨(R u85 Z1170 85),Z2366,Z3995,(R u85 Z1170 85)⟩,⟨Z1500,(R u120 Z2678 120),(R Z4107 u100 100),Z1500⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1878 37),(R u57 Z3112 57),(R u12 Z474 12)⟩,⟨(R u91 Z982 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3668,(R u91 Z982 91)⟩,⟨(R u57 Z1245 57),(R u15 Z2401 15),Z4027,(R u57 Z1245 57)⟩,⟨Z1542,(R u120 (R u114 Z2791 114) 120),Z4128,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1548,(R u114 Z2796 114),(R Z4135 u48 48)⟩,⟨Z502,(R u101 Z1892 101),(R u121 Z3143 121),Z502⟩,⟨(R (R Z1015 u28 28) u148 148),Z2164,Z3742,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2414,(R Z4035 u32 32),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1657 u80 80) u128 128),Z2851,(R u65 Z69 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z560 u76 76) u79 79)⟩,⟨(R u21 Z1077 21),(R Z2220 u123 123),(R Z3905 u8 8),(R u21 Z1077 21)⟩,⟨Z1340,(R u114 Z2591 114),(R Z4069 u32 32),Z1340⟩⟩,⟨⟨Z141,(R Z1737 u50 50),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3488,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),(R (R Z3952 u14 14) u48 48),(R u21 Z1131 21)⟩,⟨Z1447,(R Z2644 u123 123),Z4089,Z1447⟩⟩,⟨⟨(R u65 Z434 65),Z1811,(R u121 Z2979 121),(R u65 Z434 65)⟩,⟨(R Z930 u81 81),(R u57 Z2076 57),Z3598,(R Z930 u81 81)⟩,⟨(R u120 Z1215 120),Z2371,Z4011,(R u120 Z1215 120)⟩,⟨Z1527,(R u114 Z2688 114),Z4114,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1580 91),Z2823,(R Z4140 u48 48)⟩,⟨(R Z506 u76 76),(R u101 Z1898 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z506 u76 76)⟩,⟨Z1038,Z2168,Z3817,Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2434 u79 79),Z4039,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2906 120) u128 128),(R u1 Z92 1)⟩,⟨Z651,(R u101 Z1939 101),(R (R Z3260 u123 123) u128 128),Z651⟩,⟨(R u21 Z1085 21),Z2255,(R Z3911 u8 8),(R u21 Z1085 21)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2600,(R Z4074 u32 32),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u12 Z156 12),(R u114 Z1758 114),(R u121 Z2934 121),(R u12 Z156 12)⟩,⟨Z894,(R u101 Z2000 101),Z3496,Z894⟩,⟨(R u21 Z1144 21),Z2346,(R Z3959 u14 14),(R u21 Z1144 21)⟩,⟨(R u85 Z1481 85),Z2655,Z4099,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1821,Z3052,(R u65 Z447 65)⟩,⟨(R Z957 u27 27),(R u121 Z2096 121),Z3632,(R Z957 u27 27)⟩,⟨(R u120 Z1221 120),Z2375,(R Z4019 u32 32),(R u120 Z1221 120)⟩,⟨Z1533,(R u37 (R u21 Z2720 21) 37),Z4119,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1588,(R u120 Z2837 120),Z4153⟩,⟨(R u12 Z516 12),(R u37 Z1906 37),Z3193,(R u12 Z516 12)⟩,⟨(R u21 Z1048 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3824,(R u21 Z1048 21)⟩,⟨Z1328,(R (R Z2485 u80 80) u128 128),Z4044,Z1328⟩⟩,⟨⟨(R u65 Z115 65),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2910 120) u128 128),(R u65 Z115 65)⟩,⟨(R Z720 u80 80),(R u37 Z1959 37),Z3318,(R Z720 u80 80)⟩,⟨(R u85 Z1107 85),(R (R Z2275 u76 76) u100 100),(R Z3941 u14 14),(R u85 Z1107 85)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z2615 u59 59) u179 179),(R Z4079 u100 100),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨Z293,Z1771,(R u121 Z2943 121),Z293⟩,⟨Z920,Z2046,Z3519,Z920⟩,⟨(R u85 Z1166 85),Z2359,(R Z3987 u32 32),(R u85 Z1166 85)⟩,⟨(R u85 Z1490 85),(R u120 (R u114 Z2674 114) 120),(R Z4103 u100 100),(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z1843 u44 44) u164 164),Z3105,(R u12 Z462 12)⟩,⟨(R u91 Z970 91),(R u121 Z2109 121),Z3661,(R u91 Z970 91)⟩,⟨(R u120 Z1228 120),(R u15 Z2398 15),Z4023,(R u120 Z1228 120)⟩,⟨Z1539,Z2753,(R Z4124 u48 48),Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1643,(R u120 Z2841 120),Z4161⟩,⟨(R u15 Z525 15),(R u37 Z1911 37),(R Z3208 u128 128),(R u15 Z525 15)⟩,⟨(R u85 Z1064 85),Z2201,Z3868,(R u85 Z1064 85)⟩,⟨Z1336,(R u121 (R u114 Z2516 114) 121),(R Z4065 u32 32),Z1336⟩⟩,⟨⟨(R u65 Z126 65),Z1723,(R u57 Z2925 57),(R u65 Z126 65)⟩,⟨(R u16 (R u15 Z731 15) 16),(R u37 Z1970 37),Z3323,(R u16 (R u15 Z731 15) 16)⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),(R Z3948 u14 14),(R u85 Z1112 85)⟩,⟨(R u91 Z1425 91),Z2630,Z4083,(R u91 Z1425 91)⟩⟩,⟨⟨(R Z404 u80 80),Z1782,(R u121 Z2975 121),(R Z404 u80 80)⟩,⟨Z926,Z2064,Z3525,Z926⟩,⟨(R u85 Z1171 85),Z2367,Z3997,(R u85 Z1171 85)⟩,⟨Z1507,(R u120 Z2680 120),(R Z4108 u100 100),Z1507⟩⟩,⟨⟨(R u12 Z475 12),(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),(R u12 Z475 12)⟩,⟨(R Z985 u81 81),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3670,(R Z985 u81 81)⟩,⟨(R Z1256 u27 27),(R u15 Z2402 15),Z4028,(R Z1256 u27 27)⟩,⟨Z1543,(R u120 (R u114 Z2792 114) 120),Z4130,Z1543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1553,(R u114 Z2797 114),(R Z4136 u48 48)⟩,⟨Z503,(R u101 Z1894 101),(R u121 Z3144 121),Z503⟩,⟨Z1028,Z2165,Z3756,Z1028⟩,⟨Z1288,Z2416,Z4036,Z1288⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1658 u80 80) u128 128),Z2858,(R u65 Z70 65)⟩,⟨(R u12 Z567 12),(R u101 Z1936 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u12 Z567 12)⟩,⟨(R u21 Z1078 21),(R Z2222 u123 123),(R (R Z3906 u8 8) u100 100),(R u21 Z1078 21)⟩,⟨(R u91 Z1372 91),(R u114 Z2592 114),(R (R Z4070 u32 32) u48 48),(R u91 Z1372 91)⟩⟩,⟨⟨(R u12 Z149 12),(R u114 Z1755 114),(R u121 Z2931 121),(R u12 Z149 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),Z3491,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),Z2325,(R Z3954 u14 14),(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R Z2645 u123 123),Z4090,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1813 u100 100),(R u121 (R u114 Z2980 114) 121),(R u65 Z437 65)⟩,⟨Z936,(R u57 Z2080 57),Z3601,Z936⟩,⟨Z1216,Z2372,Z4013,Z1216⟩,⟨Z1529,(R u37 (R u21 Z2710 21) 37),(R Z4115 u48 48),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1583,Z2824,Z4148⟩,⟨(R Z509 u76 76),(R u101 Z1901 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z509 u76 76)⟩,⟨Z1039,Z2169,Z3820,Z1039⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2482 u128 128),Z4040,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2907 120) u128 128),(R u1 Z102 1)⟩,⟨Z654,(R u101 Z1941 101),(R (R Z3262 u123 123) u128 128),Z654⟩,⟨(R u85 Z1103 85),Z2261,(R Z3913 u8 8),(R u85 Z1103 85)⟩,⟨(R (R u91 Z1390 91) u123 123),Z2606,(R Z4076 u32 32),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1760 u100 100),(R u121 Z2939 121),(R u12 Z161 12)⟩,⟨Z897,Z2011,Z3501,Z897⟩,⟨(R u85 Z1156 85),(R (R Z2351 u14 14) u48 48),(R Z3960 u14 14),(R u85 Z1156 85)⟩,⟨(R u85 Z1482 85),Z2656,Z4100,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1822,(R (R Z3099 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R Z962 u27 27),(R u121 Z2100 121),Z3639,(R Z962 u27 27)⟩,⟨(R u120 Z1223 120),Z2382,Z4020,(R u120 Z1223 120)⟩,⟨Z1536,(R u101 (R u85 Z2736 85) 101),Z4121,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1592 91),(R u120 Z2838 120),Z4156⟩,⟨(R u15 (R u12 Z517 12) 15),(R u37 Z1907 37),(R Z3205 u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u21 Z1057 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3825,(R u21 Z1057 21)⟩,⟨Z1331,(R (R Z2486 u80 80) u128 128),Z4047,Z1331⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2911 120) u128 128),(R u65 Z116 65)⟩,⟨(R Z721 u80 80),(R u37 Z1960 37),Z3319,(R Z721 u80 80)⟩,⟨(R u85 Z1108 85),Z2276,(R Z3943 u14 14),(R u85 Z1108 85)⟩,⟨(R u91 Z1421 91),(R (R Z2616 u59 59) u179 179),(R Z4080 u100 100),(R u91 Z1421 91)⟩⟩,⟨⟨(R Z296 u69 69),Z1773,(R (R u121 Z2945 121) u123 123),(R Z296 u69 69)⟩,⟨(R u114 Z922 114),(R u120 Z2051 120),Z3521,(R u114 Z922 114)⟩,⟨(R u85 Z1167 85),Z2361,Z3990,(R u85 Z1167 85)⟩,⟨(R u85 Z1493 85),(R u114 Z2675 114),(R Z4104 u100 100),(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z1844 u44 44) u164 164),(R u57 Z3106 57),(R u12 Z463 12)⟩,⟨(R u91 Z971 91),Z2112,Z3663,(R u91 Z971 91)⟩,⟨Z1235,Z2399,Z4024,Z1235⟩,⟨Z1540,(R (R Z2776 u50 50) u56 56),Z4126,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1654 u128 128),(R u120 Z2842 120),Z4165⟩,⟨(R u15 Z530 15),(R u37 Z1913 37),(R Z3210 u128 128),(R u15 Z530 15)⟩,⟨(R u85 Z1066 85),Z2203,(R Z3900 u8 8),(R u85 Z1066 85)⟩,⟨Z1337,(R u114 Z2588 114),(R Z4066 u32 32),Z1337⟩⟩,⟨⟨(R u65 Z128 65),Z1725,(R u57 Z2926 57),(R u65 Z128 65)⟩,⟨(R u16 (R u15 Z734 15) 16),(R u37 Z1972 37),Z3325,(R u16 (R u15 Z734 15) 16)⟩,⟨Z1128,(R u101 Z2307 101),(R (R Z3949 u14 14) u100 100),Z1128⟩,⟨(R u91 Z1427 91),Z2639,Z4084,(R u91 Z1427 91)⟩⟩,⟨⟨(R Z405 u80 80),Z1785,(R u121 Z2976 121),(R Z405 u80 80)⟩,⟨(R u114 Z927 114),(R u57 Z2067 57),Z3545,(R u114 Z927 114)⟩,⟨Z1182,Z2368,(R Z3999 u48 48),Z1182⟩,⟨Z1518,Z2682,(R Z4111 u100 100),Z1518⟩⟩,⟨⟨Z491,(R u101 Z1889 101),(R u121 Z3132 121),Z491⟩,⟨Z989,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3689,Z989⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2409,Z4031,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1544,(R u120 Z2793 120),Z4131,Z1544⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
