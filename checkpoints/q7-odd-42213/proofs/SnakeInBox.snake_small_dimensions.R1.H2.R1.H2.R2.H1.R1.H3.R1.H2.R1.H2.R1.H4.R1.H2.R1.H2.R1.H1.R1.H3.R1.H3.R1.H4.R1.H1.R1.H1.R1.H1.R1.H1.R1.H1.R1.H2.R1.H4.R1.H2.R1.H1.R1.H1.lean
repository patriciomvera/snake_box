import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 57349) (lf 1548349) (lf 56631426072614) (lf 136354475212896)) (node (lf 3025491222364862709779) (lf 5369266184) (lf 131407143362735) (lf 3025491222364862709779)) (node (lf 6509830161) (lf 1761491) (lf 68727732019293) (lf 6509830161)) (node (lf 1433647) (lf 69825498701915) (lf 3277139) (lf 1433647))) (node (node (lf 13221601413) (lf 12685058205) (lf 136905372803301) (lf 13221601413)) (node (lf 12147925125) (lf 14832738501) (lf 1085498367919587536) (lf 12147925125)) (node (lf 99517145063557) (lf 47834259308566) (lf 69826371108926) (lf 99517145063557)) (node (lf 62125695688745) (lf 140202833862875) (lf 85771570872336) (lf 62125695688745))) (node (node (lf 11208417415) (lf 12685090977) (lf 68726792429645) (lf 11208417415)) (node (lf 2147663892) (lf 14966989007) (lf 2056419) (lf 2147663892)) (node (lf 126455515504774) (lf 6376104027) (lf 3350935) (lf 126455515504774)) (node (lf 16174686353) (lf 123710025179297) (lf 98967321215016) (lf 16174686353))) (node (node (lf 86321394720901) (lf 6912860231) (lf 62129856897071) (lf 86321394720901)) (node (lf 8117414157133615939724) (lf 6510223377) (lf 136905708208312) (lf 8117414157133615939724)) (node (lf 12483674284) (lf 12839492372788972978204) (lf 3178813) (lf 12483674284)) (node (lf 846777897163571348) (lf 59380406698020) (lf 1867876) (lf 846777897163571348)))) (node (node (node (lf 1204359) (lf 33538661785629) (lf 9076870068535266394310) (lf 138553766936676)) (node (lf 1220629) (lf 1794255) (lf 1974385) (lf 1220629)) (node (lf 15100813457) (lf 14832836805) (lf 68727664771132) (lf 15100813457)) (node (lf 4228243495) (lf 6510338135) (lf 3318163) (lf 4228243495))) (node (node (lf 1105927) (lf 16980091037) (lf 1117024664621465828) (lf 1105927)) (node (lf 5838659603) (lf 15906480269) (lf 1085497268139327664) (lf 5838659603)) (node (lf 125906229436549) (lf 9076798002144061571270) (lf 1148555360443547838) (lf 125906229436549)) (node (lf 11216124826914795126800) (lf 140202699612375) (lf 125353990062096) (lf 11216124826914795126800))) (node (node (lf 1122313) (lf 104466222547104) (lf 139104396091621) (lf 1122313)) (node (lf 1269787) (lf 16040845519) (lf 1728691) (lf 1269787)) (node (lf 26391030841352) (lf 14967087323) (lf 3309861) (lf 26391030841352)) (node (lf 12550840499) (lf 1013431976714698912) (lf 136350717116456) (lf 12550840499))) (node (node (lf 918828891648401540) (lf 56630687948871) (lf 69826438291503) (lf 918828891648401540)) (node (lf 4228128791) (lf 123709085573265) (lf 8523849851) (lf 4228128791)) (node (lf 7315267629) (lf 16980353243) (lf 3227973) (lf 7315267629)) (node (lf 12416622761) (lf 130307766132901) (lf 2064508) (lf 12416622761)))) (node (node (node (lf 4630585349) (lf 11658617006051033448476) (lf 9076870068535266164902) (lf 139653412798566)) (node (lf 3557007381) (lf 6241787981) (lf 62129789829168) (lf 3557007381)) (node (lf 29139809902597) (lf 120960776290500) (lf 139105000063164) (lf 29139809902597)) (node (lf 12819243183) (lf 69825364451415) (lf 3211631) (lf 12819243183))) (node (node (lf 4765048839) (lf 139100905906333) (lf 1117024664621449384) (lf 4765048839)) (node (lf 5838659603) (lf 7449747535) (lf 811091) (lf 5838659603)) (node (lf 1368103) (lf 9076798002144061472918) (lf 3162371) (lf 1368103)) (node (lf 16174686383) (lf 1843297) (lf 1277980) (lf 16174686383))) (node (node (lf 73733) (lf 6778626117) (lf 139104127590605) (lf 73733)) (node (lf 33537319477275) (lf 6510223439) (lf 16712130775) (lf 33537319477275)) (node (lf 8560081976655523119240) (lf 68725987057755) (lf 3162411) (lf 8560081976655523119240)) (node (lf 29140480991253) (lf 6913040483) (lf 125356405981236) (lf 29140480991253))) (node (node (lf 113809185431687) (lf 118211393151111) (lf 140203907735783) (lf 113809185431687)) (node (lf 1318945) (lf 132505178579089) (lf 8523833403) (lf 1318945)) (node (lf 11879686309) (lf 15101304989) (lf 3227975) (lf 11879686309)) (node (lf 136351858458792) (lf 1062977070778040484) (lf 126458199326806) (lf 136351858458792)))) (node (node (node (lf 4630814725) (lf 16980091067) (lf 128108608659625) (lf 138555109113976)) (node (lf 12147925139) (lf 3984911095072614285324) (lf 132507192107185) (lf 12147925139)) (node (lf 55528894275589) (lf 120960776175764) (lf 2089087) (lf 55528894275589)) (node (lf 16040583343) (lf 6376054863) (lf 3342703) (lf 16040583343))) (node (node (lf 13355786375) (lf 17114325179) (lf 62129722662957) (lf 13355786375)) (node (lf 14362534022) (lf 7449862223) (lf 2056439) (lf 14362534022)) (node (lf 96218610196615) (lf 136904298930391) (lf 3252619) (lf 96218610196615)) (node (lf 16174686381) (lf 53332622835744) (lf 131951865233436) (lf 16174686381))) (node (node (lf 335881) (lf 15369543813) (lf 1135039063399170220) (lf 335881)) (node (lf 51131384602653) (lf 6510223437) (lf 2039929) (lf 51131384602653)) (node (lf 483375) (lf 53332555702301) (lf 3326251) (lf 483375)) (node (lf 29140413874196) (lf 1876069) (lf 138550545711156) (lf 29140413874196))) (node (node (lf 7674638256168252850316) (lf 5436399625) (lf 140203907735727) (lf 7674638256168252850316)) (node (lf 794657) (lf 1728595) (lf 17114816731) (lf 794657)) (node (lf 15906218149) (lf 14832738461) (lf 3260747) (lf 15906218149)) (node (lf 12819341499) (lf 1892455) (lf 139652339056726) (lf 12819341499))))) (node (node (node (node (lf 141838207991812) (lf 33539064504349) (lf 60480052314150) (lf 138553498501216)) (node (lf 10134659219) (lf 181425459019852) (lf 140203773255855) (lf 10134659219)) (node (lf 10805813393) (lf 1794259) (lf 68726792364093) (lf 10805813393)) (node (lf 3288719399) (lf 6510338139) (lf 3178845) (lf 3288719399))) (node (node (lf 11074183301) (lf 16980091061) (lf 132506789388457) (lf 11074183301)) (node (lf 810733704834072708) (lf 15906480325) (lf 1085498367919587504) (lf 810733704834072708)) (node (lf 125906229469349) (lf 51682885550102) (lf 140204578824415) (lf 125906229469349)) (node (lf 62125695688721) (lf 123710025162959) (lf 98965710602256) (lf 62125695688721))) (node (node (lf 13355901063) (lf 855787295642878112) (lf 68726792429613) (lf 13355901063)) (node (lf 1476558856) (lf 16040730831) (lf 2056403) (lf 1476558856)) (node (lf 1384489) (lf 6241869907) (lf 3178773) (lf 1384489)) (node (lf 1466419) (lf 1013431976714764496) (lf 1376296) (lf 1466419))) (node (node (lf 95118293082253) (lf 6912925767) (lf 69826572574799) (lf 95118293082253)) (node (lf 8117414155484147122316) (lf 7583965201) (lf 1121531562716496056) (lf 8117414155484147122316)) (node (lf 1417261) (lf 15101305051) (lf 3277117) (lf 1417261)) (node (lf 828761849185206420) (lf 55531914428452) (lf 1884262) (lf 828761849185206420)))) (node (node (node (lf 9798992004) (lf 68723570810925) (lf 9076870068535266394278) (lf 131956831289446)) (node (lf 1946329107) (lf 14631420108) (lf 62129856716849) (lf 1946329107)) (node (lf 123156108116112) (lf 14832836757) (lf 68726725247036) (lf 123156108116112)) (node (lf 7449468967) (lf 69825498701903) (lf 3228003) (lf 7449468967))) (node (node (lf 4764803079) (lf 103915996946589) (lf 1080992019110461608) (lf 4764803079)) (node (lf 188423) (lf 1695823) (lf 1007715) (lf 188423)) (node (lf 810742502202318980) (lf 8191327264458147414166) (lf 1148555359906676926) (lf 810742502202318980)) (node (lf 11879702697) (lf 140202699579599) (lf 126453501706256) (lf 11879702697))) (node (node (lf 2751537159) (lf 104465954111648) (lf 132507057823917) (lf 2751537159)) (node (lf 102265051635858) (lf 16040714383) (lf 1126035161941164210) (lf 102265051635858)) (node (lf 26391030824968) (lf 14967070875) (lf 3211559) (lf 26391030824968)) (node (lf 12148170899) (lf 1013431976446263456) (lf 139649252048936) (lf 12148170899))) (node (node (lf 1171471) (lf 56630687883271) (lf 13503521126143398363182) (lf 1171471)) (node (lf 6375612439) (lf 132505178595473) (lf 8389615707) (lf 6375612439)) (node (lf 4094009381) (lf 14832853149) (lf 3293509) (lf 4094009381)) (node (lf 16711622837) (lf 128108474179749) (lf 2080894) (lf 16711622837)))) (node (node (node (lf 1409392645) (lf 11658900734477227884572) (lf 9076870067985174806694) (lf 136355548954736)) (node (lf 3556941829) (lf 7315529805) (lf 508967238280806448) (lf 3556941829)) (node (lf 55528894308389) (lf 120960776290452) (lf 139104999932092) (lf 55528894308389)) (node (lf 16040468655) (lf 6376087639) (lf 3244399) (lf 16040468655))) (node (node (lf 9597689991) (lf 1564735) (lf 1941613) (lf 9597689991)) (node (lf 5838659591) (lf 6375989319) (lf 811059) (lf 5838659591)) (node (lf 56627600613383) (lf 9076798001593970114710) (lf 3187075) (lf 56627600613383)) (node (lf 11879686313) (lf 53332555735073) (lf 117658213859356) (lf 11879686313))) (node (node (lf 2751602697) (lf 6778560517) (lf 139104127590573) (lf 2751602697)) (node (lf 33537319477269) (lf 7583965263) (lf 17114783975) (lf 33537319477269)) (node (lf 8560118009301034123400) (lf 53332555816989) (lf 3244331) (lf 8560118009301034123400)) (node (lf 33538661720085) (lf 194620404039779) (lf 126455917625396) (lf 33538661720085))) (node (node (lf 2951623176328392572936) (lf 127007486173319) (lf 132507192058063) (lf 2951623176328392572936)) (node (lf 270365) (lf 132506252353681) (lf 17114833147) (lf 270365)) (node (lf 15906250925) (lf 139103322218701) (lf 3162443) (lf 15906250925)) (node (lf 4228358203) (lf 1044961022799544484) (lf 131955757547606) (lf 4228358203)))) (node (node (node (lf 10000343173) (lf 139100906021045) (lf 136905372803303) (lf 139654620758136)) (node (lf 99516339626117) (lf 14027432133) (lf 132507192074417) (lf 99516339626117)) (node (lf 10773348923201055662084) (lf 1761367) (lf 69827176546398) (lf 10773348923201055662084)) (node (lf 8781505959783715618958) (lf 8523604055) (lf 3252619) (lf 8781505959783715618958))) (node (node (lf 10134610055) (lf 17114325167) (lf 68727060930637) (lf 10134610055)) (node (lf 2214780949) (lf 7449731087) (lf 2023651) (lf 2214780949)) (node (lf 127005338443943) (lf 16711950553) (lf 3260675) (lf 127005338443943)) (node (lf 11879653521) (lf 53332488618016) (lf 136349911810076) (lf 11879653521))) (node (node (lf 92918464454791) (lf 125358017388676) (lf 1135037413527748780) (lf 92918464454791)) (node (lf 88521223397525) (lf 7583965261) (lf 136904835801273) (lf 88521223397525)) (node (lf 163831125229612) (lf 68725987057693) (lf 3178801) (lf 163831125229612)) (node (lf 32988905898004) (lf 59930162520101) (lf 139650057355316) (lf 32988905898004))) (node (node (lf 7674638256168252850312) (lf 5369282628) (lf 132507191861423) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 6107619411) (lf 17114816699) (lf 6509830161)) (node (lf 15906349229) (lf 16980353181) (lf 3293515) (lf 15906349229)) (node (lf 12685107355) (lf 61029808136231) (lf 125359358771296) (lf 12685107355))))) (node (node (node (node (lf 1106053) (lf 68723570860085) (lf 128108608413863) (lf 139653010145376)) (node (lf 10403094675) (lf 1695949) (lf 1080995317645164718) (lf 10403094675)) (node (lf 123705863938193) (lf 1728659) (lf 68727664902236) (lf 123705863938193)) (node (lf 4228259887) (lf 53332690001999) (lf 3277149) (lf 4228259887))) (node (node (lf 13221666949) (lf 12684992669) (lf 136904835899561) (lf 13221666949)) (node (lf 1237015) (lf 13758931085) (lf 1085498367919390896) (lf 1237015)) (node (lf 125905424130181) (lf 122610110881991) (lf 1148555360443678942) (lf 125905424130181)) (node (lf 62125695672361) (lf 140202833862871) (lf 1179664) (lf 62125695672361))) (node (node (lf 13356032135) (lf 104466222612656) (lf 13429734148748914294828) (lf 13356032135)) (node (lf 2147663880) (lf 14966972615) (lf 2056371) (lf 2147663880)) (node (lf 26940786647049) (lf 8255152219) (lf 3277077) (lf 26940786647049)) (node (lf 3959857203) (lf 8302034753247350751392) (lf 123156577386536) (lf 3959857203))) (node (node (lf 112710479126669) (lf 5839052807) (lf 69826572574767) (lf 112710479126669)) (node (lf 8117414157133615890572) (lf 101553901350691461298487312) (lf 136904768684216) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 139103322218715) (lf 3309885) (lf 3288703013)) (node (lf 846776247694688404) (lf 59380406452260) (lf 1966192) (lf 846776247694688404)))) (node (node (node (lf 1409359877) (lf 68723570810909) (lf 8781695141208057757862) (lf 136354877866086)) (node (lf 3556941843) (lf 1679437) (lf 62129722499121) (lf 3556941843)) (node (lf 1351717) (lf 14564237461) (lf 139104127525053) (lf 1351717)) (node (lf 7449600047) (lf 6510338127) (lf 3178861) (lf 7449600047))) (node (node (lf 2617434119) (lf 139100905971885) (lf 1117020816129425576) (lf 2617434119)) (node (lf 712727) (lf 5436465223) (lf 1007699) (lf 712727)) (node (lf 1026915284316102788) (lf 9076798002144061571222) (lf 1148553160883421374) (lf 1026915284316102788)) (node (lf 132503030849705) (lf 1008928926708973774) (lf 138548129792016) (lf 132503030849705))) (node (node (lf 73735) (lf 103366442483872) (lf 139104396091597) (lf 73735)) (node (lf 119859250946194) (lf 8781650092566125265038) (lf 17114800375) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 9224371956933029675162) (lf 3227943) (lf 6789194545579406164104)) (node (lf 102266662445202) (lf 1013430876934635680) (lf 1474612) (lf 102266662445202))) (node (node (lf 5301739535) (lf 12027736550504854511622) (lf 13503584177088541343790) (lf 5301739535)) (node (lf 6375858199) (lf 132506252353741) (lf 8389615675) (lf 6375858199)) (node (lf 7315234853) (lf 15101305037) (lf 3342661) (lf 7315234853)) (node (lf 136901614280873) (lf 130307497435301) (lf 123159664394326) (lf 136901614280873)))) (node (node (node (lf 2483200005) (lf 12685107381) (lf 132506789404901) (lf 138554572243056)) (node (lf 10182836931262867980292) (lf 6241755205) (lf 62129789599792) (lf 10182836931262867980292)) (node (lf 55528088969221) (lf 118761350267028) (lf 1139548160517701820) (lf 55528088969221)) (node (lf 12819226791) (lf 8523604059) (lf 3285391) (lf 12819226791))) (node (node (lf 10134560903) (lf 8523341883) (lf 68727060930661) (lf 10134560903)) (node (lf 10134634630) (lf 7449731143) (lf 679987) (lf 10134634630)) (node (lf 1324083581899038726) (lf 15101272279) (lf 3195139) (lf 1324083581899038726)) (node (lf 132503030833321) (lf 53332622934096) (lf 123155772080156) (lf 132503030833321))) (node (node (lf 139273) (lf 1459221259950268420) (lf 1135039063399366860) (lf 139273)) (node (lf 51129505521685) (lf 62128917192783) (lf 17114783959) (lf 51129505521685)) (node (lf 8560118009301034107016) (lf 68725718605853) (lf 3260715) (lf 8560118009301034107016)) (node (lf 32988906012708) (lf 15504023779) (lf 131953475846196) (lf 32988906012708))) (node (node (lf 6493974569610265067656) (lf 117661570228358) (lf 132507192058031) (lf 6493974569610265067656)) (node (lf 6509830173) (lf 1080987069898670224) (lf 16980599003) (lf 6509830173)) (node (lf 12684992677) (lf 139103322218653) (lf 3195211) (lf 12684992677)) (node (lf 8254890043) (lf 1062975421309026468) (lf 136353804124246) (lf 8254890043)))) (node (node (node (lf 11074084997) (lf 139100906021021) (lf 132506789404841) (lf 11074084997)) (node (lf 10537312389) (lf 14832771277) (lf 132507191877809) (lf 10537312389)) (node (lf 99517413531813) (lf 51682885648454) (lf 69827176546366) (lf 99517413531813)) (node (lf 1450033) (lf 8523604047) (lf 3187075) (lf 1450033))) (node (node (lf 11208351879) (lf 139650796044462) (lf 68727060930605) (lf 11208351879)) (node (lf 1543675913) (lf 4058707078566841466894) (lf 2023635) (lf 1543675913)) (node (lf 127004935774343) (lf 136354476007638) (lf 3293443) (lf 127004935774343)) (node (lf 16174686377) (lf 123710025212065) (lf 138548935098396) (lf 16174686377))) (node (node (lf 92918464454789) (lf 1630279) (lf 1957999) (lf 92918464454789)) (node (lf 103914654638229) (lf 62128917192781) (lf 136905708339416) (lf 103914654638229)) (node (lf 1433773) (lf 68725718491165) (lf 3211569) (lf 1433773)) (node (lf 103916265447573) (lf 59930162274341) (lf 1753174) (lf 103916265447573))) (node (node (lf 7674638256168252833928) (lf 4698177544) (lf 140203773452495) (lf 7674638256168252833928)) (node (lf 2214830097) (lf 5839151123) (lf 16846119099) (lf 2214830097)) (node (lf 15906218125) (lf 1826911) (lf 3342667) (lf 15906218125)) (node (lf 16845873339) (lf 60480052543558) (lf 126458870415456) (lf 16845873339))))) (node (node (node (node (lf 1204357) (lf 68723570860061) (lf 131407143297191) (lf 136354743648356)) (node (lf 12013756563) (lf 1794253) (lf 1144046262788145326) (lf 12013756563)) (node (lf 15100813469) (lf 14698602707) (lf 68727664902204) (lf 15100813469)) (node (lf 7449485359) (lf 69825498701911) (lf 3293533) (lf 7449485359))) (node (node (lf 13221798021) (lf 16980091053) (lf 136905372803241) (lf 13221798021)) (node (lf 188435) (lf 15906611405) (lf 1085498367650955440) (lf 188435)) (node (lf 125906229502117) (lf 122610110881943) (lf 1148555360443678910) (lf 125906229502117)) (node (lf 62125695639569) (lf 140202833862863) (lf 117657408552976) (lf 62125695639569))) (node (node (lf 7305658333200028598407) (lf 104466222612640) (lf 13429788193594314162220) (lf 7305658333200028598407)) (node (lf 2147647496) (lf 16040714439) (lf 1859763) (lf 2147647496)) (node (lf 22542538801160) (lf 4501428942933745877018) (lf 3178789) (lf 22542538801160)) (node (lf 3557187603) (lf 1013431976714764448) (lf 126455112319016) (lf 3557187603))) (node (node (lf 112711552868493) (lf 6912794631) (lf 69826438291535) (lf 112711552868493)) (node (lf 6375612443) (lf 132506252353743) (lf 2056315) (lf 6375612443)) (node (lf 4094042157) (lf 123709890977949) (lf 3178821) (lf 4094042157)) (node (lf 846777897163456660) (lf 130307766132933) (lf 2031736) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 68723570745373) (lf 9076843046387410583718) (lf 138553901154406)) (node (lf 1946329093) (lf 5436448837) (lf 62129789829200) (lf 1946329093)) (node (lf 29140078370853) (lf 14832672917) (lf 139105000063196) (lf 29140078370853)) (node (lf 11879702695) (lf 8523620447) (lf 3309933) (lf 11879702695))) (node (node (lf 4764917767) (lf 139100905971869) (lf 1117024664621465768) (lf 4764917767)) (node (lf 5838659591) (lf 6376005711) (lf 1007667) (lf 5838659591)) (node (lf 1026919682362613892) (lf 9076770979996205891734) (lf 9408965512754617893054) (lf 1026919682362613892)) (node (lf 11879702673) (lf 1144037465621479630) (lf 98966515908636) (lf 11879702673))) (node (node (lf 2751537157) (lf 1613893) (lf 139104396091565) (lf 2751537157)) (node (lf 1286173) (lf 1712209) (lf 16712130791) (lf 1286173)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3309863) (lf 8560118009301034123428)) (node (lf 1482805) (lf 1859683) (lf 123157382692916) (lf 1482805))) (node (node (lf 96216999387271) (lf 127008023109831) (lf 13503584176538181550126) (lf 96216999387271)) (node (lf 423372451578298382) (lf 123709085556881) (lf 8523833435) (lf 423372451578298382)) (node (lf 7315365933) (lf 16980386013) (lf 3211591) (lf 7315365933)) (node (lf 16711622825) (lf 1062977070778040516) (lf 125358687682646) (lf 16711622825)))) (node (node (node (lf 4630683653) (lf 12685107357) (lf 136904835916005) (lf 139654083887216)) (node (lf 10537312403) (lf 7315497029) (lf 62129655382064) (lf 10537312403)) (node (lf 55528894341157) (lf 120960373522580) (lf 139104060407996) (lf 55528894341157)) (node (lf 12819226767) (lf 69825364418639) (lf 3309935) (lf 12819226767))) (node (node (lf 11208302727) (lf 8523341871) (lf 62129722662989) (lf 11208302727)) (node (lf 14362534034) (lf 5302181903) (lf 67076786634802) (lf 14362534034)) (node (lf 1324114368627269638) (lf 16711885015) (lf 3227907) (lf 1324114368627269638)) (node (lf 11879686289) (lf 53332622934048) (lf 126454307012636) (lf 11879686289))) (node (node (lf 2751602697) (lf 15369609413) (lf 1080994217999302828) (lf 2751602697)) (node (lf 33537319477261) (lf 53331750412305) (lf 16577781975) (lf 33537319477261)) (node (lf 483373) (lf 68725987057741) (lf 3309867) (lf 483373)) (node (lf 32988906012692) (lf 15436906723) (lf 136351522422836) (lf 32988906012692))) (node (node (lf 7674638247921714299016) (lf 126457663250566) (lf 140203907735759) (lf 7674638247921714299016)) (node (lf 270353) (lf 1080987069898653840) (lf 16980598971) (lf 270353)) (node (lf 11611185293) (lf 16980353229) (lf 3244363) (lf 11611185293)) (node (lf 4501284810151336230938) (lf 1062977070777794724) (lf 138552827412566) (lf 4501284810151336230938)))) (node (node (node (lf 11074117765) (lf 12685058221) (lf 136904835915945) (lf 11074117765)) (node (lf 12147990677) (lf 15906513101) (lf 132507057856721) (lf 12147990677)) (node (lf 125905692598437) (lf 51682885648406) (lf 69827176415294) (lf 125905692598437)) (node (lf 26941189333009) (lf 123710025195735) (lf 3219847) (lf 26941189333009))) (node (node (lf 13355835527) (lf 12819341497) (lf 62129722466349) (lf 13355835527)) (node (lf 2214764553) (lf 14027448519) (lf 2023603) (lf 2214764553)) (node (lf 95668787273862) (lf 1794139) (lf 3326211) (lf 95668787273862)) (node (lf 132503030800529) (lf 123710025179345) (lf 139648446742556) (lf 132503030800529))) (node (node (lf 79174032212100) (lf 5839118407) (lf 69826572574823) (lf 79174032212100)) (node (lf 8117414157133615939732) (lf 7584096337) (lf 136905708339384) (lf 8117414157133615939732)) (node (lf 1532077) (lf 12839366271999406604316) (lf 3244337) (lf 1532077)) (node (lf 846777897163571364) (lf 59380406698052) (lf 1835104) (lf 846777897163571364))) (node (node (lf 1543675923) (lf 5369282568) (lf 140203773452463) (lf 1543675923)) (node (lf 6509830173) (lf 1522266157846519826) (lf 2072701) (lf 6509830173)) (node (lf 8707709976289488437388) (lf 53332690034775) (lf 3178833) (lf 8707709976289488437388)) (node (lf 12550824091) (lf 60480052543526) (lf 131956428636256) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a30ec2630639 0x8ec0b0461f89d2 0x12b428f42398472 0x1a615280688c43) (w 0xca2311c3890645 0xc8a312c4d50756 0x117c28e462784c6 0x12f426185248c53)) (q (w 0x1124012825a8c57 0x13d428783110626 0x214065462d8606 0x15406240cb81b6) (w 0x18be25a831e81b7 0x18c628784c30625 0x1422319c4f30a1d 0x12f4198463589d2))) (q (q (w 0x2b4311432b8656 0x188e25c850e8663 0x144a31bc3d107f9 0x167c2ba463989e6) (w 0x18f611186388c77 0xc7431fc4ad0a35 0x190e27985108c83 0x1442322c4490a2d)) (q (w 0x16242bd4647898a 0x19260ad82830aae 0x782325c4d109c1 0x2a326c0990396) (w 0xaec320464f8132 0x88c28942b7856e 0x56c2a085588577 0x190618083128ab3)))) (q (q (q (w 0x144a328c4b307c5 0x13dc0b04653845e 0x195e1bd83128cab 0x137a32cc17102c1) (w 0x10cc28b465b899a 0x197e277851e8cbb 0x56a330c3730785 0x133427045578aae)) (q (w 0xd6c10685088cc7 0x193e050864e8ccb 0xcb2333c34f0a11 0x44c0ea46698602) (w 0x13f627e84ca8cd7 0xc72336c4af0a11 0xb7c1dc466f870e 0x1642339c3870ce3))) (q (q (w 0x18ee23582830c76 0x149233ac24f04f5 0x166c29b467789e6 0x58233cc0030aa6) (w 0xd3c18b467b845a 0x19ee10d867a8cfb 0xf8233fc2df04f5 0x8c40b046818956)) (q (w 0xe3c1dc421d843a 0x14fe2a0853e8463 0x15062f084350bc9 0x1282341c2df0775) (w 0x1372342c4a702e6 0x13ec0b04687866e 0x16416f827e8d13 0x1a3602c827e8d17))))) (q (q (q (q (w 0x170c347c25d0d15 0xafc25385e48d23 0x4fc0c7869104ea 0x2b40624691808a) (w 0x101420386908d27 0x1014267868703de 0x1a4605280c4880f 0x1014267840709bd)) (q (w 0x14e429b8002880f 0x129c14f845a8a6f 0xb3c25345398946 0x13f618384fc8d2b) (w 0x141234bc05904f9 0x4ec0b04699852e 0x19e633c815a8d37 0xf7a2a9c55302b5))) (q (q (w 0x15dc141469d8956 0x1a7e10a81608aef 0x732350c17503c1 0x114c1f84087810e) (w 0x1a8e257851e839b 0x14c629985310005 0x1a4a299c0ff076d 0x13cc29346a581f2)) (q (w 0x1aa604980c68d4f 0xc4a355c051018d 0x19c42f246ad869e 0x1ac612c83f28d5f) (w 0x51a359c0590189 0x19b40eb46b58226 0x24410681d68d6f 0x1aee04680c08d73)))) (q (q (q (w 0x1642de8091018d 0x1afe02c80c68d7b 0x1ad2360c38f0c3d 0x82c28346c380b2) (w 0x87c34f46c5887a 0x1b1e232851a8d3f 0x1374364c33b0bbd 0x133c20284070d97)) (q (w 0x1b3626784dc880b 0x522367c33b09b9 0xc0418a46d180b2 0x1b5625983e08da7) (w 0xa7c25146d783b2 0xcdc27146d9894e 0x1b7619d84e08db7 0x1b7e131839b0645))) (q (q (w 0x1b8619084b107f9 0x92c12381af0d3d 0x14441f481de8dc7 0x139427084b9097e) (w 0x9340db823887d3 0xce432546e5848e 0x13140b881de8c97 0x9fa0b8c1730a22)) (q (w 0x117c28d46e785c6 0x1bae03180e48dd3 0x1b4a376c3a30651 0xc0419746ef866a) (w 0x85c11281608de3 0x72409681de842f 0x4340f346f382be 0x119c23486488deb)))))) (q (q (q (q (q (w 0x1be60d8824a8def 0x146a37dc36f0799 0xe8c1e546fd89d2 0xd9c1e346ff85ce) (w 0x10d42834701873e 0x1c1617182808e07 0x19a2383c36f0a2d 0x740f34669866a)) (q (w 0x1124288401b8036 0x1c261cd861e803b 0x1962385c2630be5 0xe420746598322) (w 0x79c0e486588e1b 0x1bf232cc24d03c2 0x1304293470f88be 0x77a388c4d30826))) (q (q (w 0x131c0f14713898e 0x1c5e0c985268e2b 0x141229fc53f0005 0x135c207471989d2) (w 0xa0238dc3d5082a 0x1c242f5471d80ae 0xc8238fc2330472 0x98c201472184c6)) (q (w 0x1a8635081e28e47 0x1bd2392c45f0921 0xb8c24b46f58402 0x1ca600f80e48e4f) (w 0x98c395c3d10801 0x1cbe34485268e5b 0x2de05c8009016d 0x58205cc36f0625)))) (q (q (q (w 0x1022398c2270432 0x13a428e473387aa 0x14a423c86888e6b 0x6e412647378a5a) (w 0x13041fa4739843e 0x1964123473b8a1e 0x12e429646598446 0x5dc096452b8a56)) (q (w 0x84034401f803e 0x14b6268868680d3 0x1b6a043c1ff010d 0x2b436f41ff89a2) (w 0x5c611681708d0f 0x14ca15bc397056d 0x14f4001453386b6 0x14d629a80028a7b))) (q (q (w 0x56a001c53b0005 0x15540ad453b8aa2 0x15462b9828282b7 0xa0a2aac5750505) (w 0x15ec14145738af2 0xa0e2be82828aeb 0xf4a17fc58105fd 0x167429d43d38b16)) (q (w 0x15462ce85508a77 0x155229ac59f0a69 0x166c2a645558b3e 0x15a62cd85688a9b) (w 0xf4a2b8c59b0ae1 0x165400143d38b36 0x56e2ca815a8007 0x15aa2b9c5950ae5))))) (q (q (q (q (w 0x16242c3456b8b12 0x14f62c4853c8af3 0x18b22bac5890ae9 0x44c36b457b850e) (w 0x160608983e48afb 0x161e089865103a9 0x16260e381c50cf1 0x162e0ed81d70222)) (q (w 0x144a2cac6d503a9 0x130c2cdc45702f6 0x18c418983190546 0xa5c324459d86de) (w 0x167e1f083e302d2 0x14da316c2630ba5 0xc8c17e86d584ca 0x117c2e946d7863e))) (q (q (w 0x166c28746db8baa 0xf0e17383c28b37 0x14c0a546df874e 0x93c18b473d834e) (w 0x1c0c257866a8e7f 0x1d0e01181de8e83 0x584379c6f30392 0x93412381710322)) (q (w 0x12ac28241718cb2 0xb7c140465987c2 0x1d1e16e83ba8e8b 0xa9c3a4c17908ad) (w 0x144428981df0e97 0x19523a6c4b9097e 0x195628b851302e6 0x1d3e268833709c1)))) (q (q (q (w 0x5c23a8c4f30a51 0x5e409641718446 0x13140ef81e10046 0x7823a9c5170a26) (w 0x582379c1c90de6 0x197a3aac1b7035e 0xb74141465f8702 0x13bc28d42dd85aa)) (q (w 0x1d5e24582dd0702 0xb7428e84f10ab1 0x31a32fc65f0916 0xe0c1db4759811e) (w 0x11741be85248eb7 0xd3c24883b70ebb 0x13cc32185130866 0x1d542d2475f89aa))) (q (q (w 0x169408185b08ec3 0x1d961c083b68ec7 0x115a3b3c4d50ea1 0x1dae2888769854e) (w 0x7923b6c3a90515 0x15123b7c089021a 0xd4c3b240038006 0xee41c785ea8a8b)) (q (w 0x3e43af80f905be 0x27c189475f8bba 0x1dc615385128ecb 0x144c15383690515) (w 0x14f23b9c4f30c86 0xf7424b47758116 0x16416f82810296 0x1d7e111875e87bb))))))) (q (q (q (q (q (q (w 0x197a3bbc2350a3d 0x8c43ab8559046a 0x93c044867c8463 0xb7c14080c70776) (w 0x19f6180865f80b2 0x18e43abc34f0d05 0x3e433e82310bf2 0x88c3af81a50342)) (q (w 0x19f627487028463 0x84629d85610421 0x156416e456183ea 0x14141dd84eb03ea) (w 0x158428241f58a16 0x8412d45618a16 0x27c0728317054a 0xc0407c865e8043))) (q (q (w 0x7d424683ba8cbf 0x1236276850883eb 0x7d60fa80ff0ac1 0x7c0f284c90041) (w 0x27c110810301ca 0x7d41a7835b0b66 0x69c0d081a50b4e 0x17bc21a8143039e)) (q (w 0x197c2f785f707ba 0x61c28e41f58462 0x61c2904231830a 0x8e43b34185830a) (w 0x51a1eec643089e 0x158602580c5005a 0x111e2a8858d088d 0x12ac1e8846b0a35)))) (q (q (q (w 0x6a40ab81650b3e 0x16362aa855d0b22 0x14ee0d4853b0ab5 0x31a2adc5510afd) (w 0xf742f2457f802e 0x88c1be83dd8bd6 0x3e40fa83b7071e 0x59c285459f8bd2)) (q (w 0xe0c2aa45a78886 0x157427685050882 0xabc2d381a90a76 0x45429b453b8776) (w 0x3140a380a70156 0xabc1c1857700b2 0x1a74282455d8776 0x15722d3c441051e))) (q (q (w 0xeec2d3853b0306 0xf6c25b453b81f2 0xe001809487b7 0x3e41dd82e10a75) (w 0xeda29dc59f03ea 0x14ee29d855d81f2 0xf822cfc02f0801 0x13c2bf45a787a2)) (q (w 0x167e016859e8aff 0xf7a32fc471094d 0xb442bb469d87a2 0xa9c1d5828a8ebf) (w 0x18e432183dd0692 0xd262f485eb0446 0x14dc2c2808b06c1 0x1d8a1eec5770ae6))))) (q (q (q (q (w 0xac4124858d06a6 0x139c28f851b0466 0x6742f482230a26 0xee41488185069e) (w 0x7942628512830b 0xee417081848b1b 0x3e429d81f5071e 0x1de6238852a830b)) (q (w 0x6160fa81850691 0x146a3bdc301062d 0x1df61c583b90562 0x1dfe22181670a0d) (w 0x9fa1edc50107b5 0x150c017855105a2 0x31c03f80950006 0xd5c0e780f9018a))) (q (q (w 0x4540a2835b06a2 0x51603f8002812b 0x1afa280c0270015 0x157a2a1c1cf028a) (w 0x5a409b81a90a9a 0xf8c1f2818307a2 0x150c027857f028e 0xb5c03680728353)) (q (w 0xf4409b854b0aaa 0xc009857f07c6 0x67c0a380c700fe 0x1acc0e781a900a6) (w 0xa02009c0f90ac2 0x1a043bf405385c2 0x254009406d8886 0x6141ab835106b6)))) (q (q (q (w 0x4b2009c1f50a76 0x1dbc0634073889e 0x178204ac04b0ac2 0x540a340138026) (w 0x454027814a802b 0x31c0168144822b 0x1640c2c149018a 0x67e0e7835b022a)) (q (w 0x1640e781150309 0x4543be83dc830b 0x13142738095018e 0x17a41a482230a26) (w 0x6141a9835900b2 0x147a04ac19f069e 0x7d404a4185871e 0x27c18b40958026))) (q (q (w 0x3e404a419f8602 0x6a608683e4812b 0x14720fac59308d5 0xe0c14142d789e2) (w 0x524016807f0a7e 0x16416c80c5018e 0x4541dd83b7055e 0x190a009c0950026)) (q (w 0x256116807f889e 0x1112009c0f90025 0x11aa08ac5750b1e 0x4c2f0422d8b32) (w 0xb441dc40138bba 0xe0e02c86908693 0x93c222c0590501 0x150e18083328a77)))))) (q (q (q (q (q (w 0x1cda2afc24f04f9 0x8e439745618472 0xc422bfc1b90362 0x94c13e458f8986) (w 0xf8e1e883e28d03 0xcaa397c3770515 0xa8412d473784ba 0x2643b7c313062a)) (q (w 0x13dc288477f800e 0x19ec22785108f03 0x10c05a467b82c2 0xa2a3c1c32d0652) (w 0x1e1618983150542 0x1e1e18083370625 0x5823c4c37d0771 0xee23c5c1b90362))) (q (q (w 0x25411c478d85c2 0x1e3e2b7826c812b 0x1e46052825d0665 0x9323c9c22103cd) (w 0x13ac28247958382 0x1d0e3a181e08f2f 0x19dc3ccc1990909 0x1dc432147678ece)) (q (w 0x1e6e23c85268ee3 0x1e7622683770c65 0x7923cfc4cd09b9 0x1cc0ef47a1861e) (w 0x12e425f85110e86 0x121e161848680e7 0x312029c05500a5 0x11041ef4743809a)))) (q (q (q (w 0xa8c12d47a384a2 0xac415683fc8f4b 0x1ea62c8846c8f4f 0xca21c6c38d0771) (w 0x101420547ab8752 0xeda202c4cd0812 0x4043c647ad8712 0x1ebe1f683168f1b)) (q (w 0x143a3d8c36f0631 0x80433347b38892 0x1c3601b870c8ccf 0x1cc412284990c85) (w 0x15da24cc6a708f2 0xb1413b47b584be 0x91a162c32f065a 0x1d32197c7390472))) (q (q (w 0x49c1f8407380e6 0x133c26f47b78896 0x1eee21a87188f73 0x1ef6267841b09bd) (w 0x101e20484070815 0xfc23dfc3890771 0x108426f47c187aa 0x126604a84988f87)) (q (w 0x1f16114837b0c71 0x133c20b83d5080d 0x2a4057853e8f8f 0x15dc14186d70f93) (w 0xade15b82bc8f97 0x1f0a15ec46304be 0x1da311c4490c46 0x6e0cb812d0036))))) (q (q (q (q (w 0x19020cbc26304fd 0x15438247cd866a 0x1f3e19d86628e0b 0xeda373c0550dcd) (w 0xcb23e8c35106fe 0x9418947d3866e 0x3fc1dd40258622 0x7840e585008fab)) (q (w 0x244060450183ce 0x140628083168faf 0xf223ecc09f0442 0x11c429247db85e6) (w 0xe9c29547dd89a6 0xf8e08983e28fbf 0x144a3f0c2290a2d 0x89c28847e38452))) (q (q (w 0xf2a3f2c45309e6 0x13443e943cb85d2 0x1f9e19d80b88fa7 0xc523f4c1eb03c1) (w 0x1f4a3f5c3130542 0xdc41e347ed8756 0x133c20d84dc8fdf 0x1b3620b86cc8fe3)) (q (w 0x10e19480430659 0x10a1a5c34b0199 0x1fce2688301066e 0x13723fac44907e1) (w 0x18c43d884bd07ce 0x1124226825a8c63 0x1fde167827a8f63 0x1e6629287990a51)))) (q (q (q (w 0xc4a3fcc13d0815 0xdc41e447fb86e2 0x1ffe18283128ffb 0xfca3c0c4490f01) (w 0xb0c295480187aa 0x130c28748038582 0x201614d829f0622 0x10a403c17b08b1)) (q (w 0xa744024809860e 0x20161a783ba853b 0x137a405c06500f9 0x50c216480d83d6) (w 0x204613b8328901f 0xcb2401c8030949 0x13cc3d94813860e 0x205e0c5846c902b))) (q (q (w 0xeba40cc36f0621 0xc341f943af850e 0x102626984089037 0xfbc0ba80270255) (w 0x10040c5813482eb 0x7e40b0481d87fa 0x5ee289850f02f6 0x75a0fcc0f30fad)) (q (w 0xc1c3d545898b12 0x82c28447ab89aa 0x7540b6850a903f 0x16435248218416) (w 0x208e21983e08d4b 0x1a9a31fc63f063d 0x209e238882589a6 0xbfa414c29704f5)))))))) (q (q (q (q (q (q (q (w 0xdf429542ff8ae6 0x109c26f482b88ba 0x13a41c3851a905b 0x20c62388538905f) (w 0x1be2419c0fd018d 0xcbc39c869f0472 0x1be607c87ac865f 0x1972202c4710809)) (q (w 0x5f422b465d8402 0x11e4398417d8552 0xb0616083cc8553 0xd8241ac387076d) (w 0x3e41dc48378522 0xab4256866e9073 0x5cc22b466f8efa 0x101620d840488af))) (q (q (w 0x20ee22682ed0951 0x20f618083350171 0x20323e9c3010fa5 0x133c203483f899a) (w 0x1fb618087ec880f 0x1dc22bdc3690af5 0x13543b3477189e6 0x1b60b2806c8ecf)) (q (w 0xbd215ec3970579 0x104217ac2f7050a 0x1dfa17bc40d0976 0xb4c15e4305860a) (w 0x10360478774857b 0x145c2c684c30f5d 0x8bc1bd84118a26 0x9c3d24775813e)))) (q (q (q (w 0x163428b84c3062e 0xdec04f822f0ca6 0x5f60be80e48ca7 0x4640ec477f8a2e) (w 0x210615185168f5f 0xc8234ac45d0d29 0x2a613182fd0152 0x9e01383eb04b5)) (q (w 0xf441f5c26307f9 0x9ec17c873e9087 0x64c2434845863a 0x94421b83de8327) (w 0xc1c19943df8962 0x3d4338448789aa 0xe3c1c485f8908f 0x212e258831e9093))) (q (q (w 0x16821f2c43507c9 0xf1a07dc0f501f6 0x62c24a42c18582 0xcd440c484d8306) (w 0x104022832a909f 0xd401c832a90a3 0x13bc1c8851a90a7 0x2b41cd863e90ab)) (q (w 0x2b41c9831e90af 0xbbc174828a8727 0xee414883b685d3 0x216e2b9858490b3) (w 0x153c09a4837906e 0x38e06680e290bb 0x4d62a9854d0269 0xa0a42fc2df0929))))) (q (q (q (q (w 0x40c12448618a7e 0xa86150884090c7 0x1a9a420c11303b1 0x160c1af42a98552) (w 0x75c2ed45838aa2 0x219628484af09d2 0x118c28d82af091d 0xe141bf857690cf)) (q (w 0x18a6274862886ff 0x21a61cd80ad063d 0x102a435c1130295 0x3dc062486d882a) (w 0x1fcc180881090df 0x10f4324487189a2 0x21d608483cc90e7 0x213a43bc4d30a4d))) (q (q (w 0xc04012484f8602 0x5bc1f0487986de 0x188430e487b82d6 0x21fe25f81de90fb) (w 0x1662440c0590295 0x11413b48838ab2 0x221e08985a6910b 0x153a444c4e90a0d)) (q (w 0x76a2a7c81d0a7a 0x3fc063488b821a 0x187425883ea911b 0x8e011812a911f) (w 0x752448c08d10c1 0x119c28d41d5838a 0x1b433c438b8716 0xbec1c8831c9127)))) (q (q (q (w 0x156c172489584c6 0x4cc135872a85cb 0xa0414a83ba8267 0x6240a4455b85b2) (w 0x13ac1a08504912f 0x226e19e83129133 0x227627682050a0d 0x192244fc4650aa5)) (q (w 0x5a424748a182ce 0x2b40604169892a 0x123a452c0891147 0x229e21d85050522) (w 0xffa1bac3750fc1 0x3ec1dc48a98956 0x6240c683fe81f7 0x12c05780c29157))) (q (q (w 0x5ae0b58556915b 0x1f2429f826b0641 0xd161a284b6915f 0xf7225bc2b50df9) (w 0x60c09b48b18682 0x141a09bc1470296 0x18f42f548b389da 0x56c2b148b58bd2)) (q (w 0x10cc0d4415b8426 0x520d4c5170b1a 0x152c09b4015801a 0x158e2788776826f) (w 0x13c627881f30a3d 0x6840a4818b0925 0x11c41ea84088293 0x8a42d84493882a)))))) (q (q (q (q (q (w 0x6940d085528b1b 0x75610281d48eef 0x17442ec88150ba9 0x222c39d45d98bb6) (w 0x1cee22486450402 0x43e087820903b5 0x21da445c1c70a7d 0x11c4436487788e2)) (q (w 0x1732436c4d307aa 0x10541f748b5916a 0x1bd428548b787aa 0x8e2285c4350cb2) (w 0x167c40e46f5843e 0x200620c88008b3f 0x22e60d681b502c1 0x30245dc0ad03f1))) (q (q (w 0x207245ec0ad01e6 0xeb22a5c54b07a2 0x1a9e3a886a70592 0xa0240ec4650a39) (w 0xb9c1e448bf8522 0x230e23284909183 0x842148c29104f5 0x23160c6821182de)) (q (w 0x73220fc41f0f71 0x11d420541cd823e 0x231e17983cc8f73 0x582464c47b0949) (w 0x40c12148cb88a6 0x230e11888c28487 0xbda439c43b10e5 0x99443048cd88ba)))) (q (q (q (w 0x138e21284e284cb 0x2332430c2ed0799 0x9ac37048cd84ba 0x64432a48cf815e) (w 0xfe01f82748323 0x8e21f0c11307c1 0x234629487e58fca 0x1d4224dc49b0afd)) (q (w 0xb2627985270592 0x6dc27b876b0ca9 0x6be1248755035e 0x1ce0f5822300e5) (w 0x1732087c10f0b15 0x19742be41b783d6 0x113c11c452783b6 0x20922bfc8270c86))) (q (q (w 0x1cc4113823908fe 0x43e0c0810e8b17 0x5820c0c7810f15 0x130427b840708ea) (w 0x113c0b04655889e 0x1d4609888cc8cbb 0x232a3b5c4150f81 0x12c06247c189ee)) (q (w 0xa7e14f859a904b 0x87428987c10a2d 0xa7e14f850e8b37 0x21e2243c3a9090d) (w 0xbec1c947c1866a 0x209e19b88708727 0x1e9232ac41b0ca9 0xc5c1f68501000a))))) (q (q (q (q (w 0x78426285150992 0x8bc04f81e706f6 0xf9c012825a845f 0x12f418882a309ca) (w 0x12e41b7850f0676 0x1dd432943ed8dba 0x145c27b865c8a03 0x87610e86538a26)) (q (w 0x175232ec055018d 0x9323bac5d30f7a 0x124222bc51108ae 0x14f40b547bd82de) (w 0x11be441846e82d7 0x1bca088c11103b1 0x5d43b5421b8436 0x1304289417587aa))) (q (q (w 0x149e089852690e3 0x71c0ec487986de 0x157e12e855e9107 0x1afa397c3690e5d) (w 0x133c36548cb81f2 0x178443c85de8d97 0x1efa43cc8cb0b9a 0x234e16f88cd81f2)) (q (w 0x120427a84510515 0xdec2cd85130a2e 0x31c07f85b10b1a 0x105c36587c700b2) (w 0x1f82228c5c310f2 0x162c31c448186f6 0x1f1e07c88a28b37 0x1cc2228c4510bcd)))) (q (q (q (w 0x43e100858d021e 0x5aa43cc66f0771 0x3920b5c1f3001e 0x228a030c061013a) (w 0x64412648d581e2 0x43c46a8191848e 0x7c42ef88ad06de 0x114426c85c30b9a)) (q (w 0x117431f410f8f8e 0x195632a851288a3 0x107a3e3c2db091d 0x12740c9441f83de) (w 0x9740a883c905ee 0x18bc190804906fa 0xa620a8c4b50186 0x64e21b825105b6))) (q (q (w 0xe4417d84ef068d 0xa0c21b87c68533 0x8242ab42f790aa 0x94c32842038406) (w 0x20208cc1190f5e 0xa0c29f82fd038e 0x35c06881930532 0x119417b408181b2)) (q (w 0x71c08b853f0b12 0x15da068c1d703b6 0xc7c36b82fb07be 0x96a06bc387057a) (w 0x3e433840d98536 0x139c1cd851e822f 0x64e12485130466 0x16940dd80d10402))))))) (q (q (q (q (q (q (w 0x30c0788055009a 0x178420e85e50182 0xdbc2cd85eb0832 0x166c2f582bd015a) (w 0x82620e85e506de 0x17ac14cc7c50b61 0x2b406080d701fe 0x178408c82090bbe)) (q (w 0x35e20e84190bca 0x25c22e87f90015 0x139c0be809d0a3a 0x145c2d882330972) (w 0x2040d788710a26 0x17ac2f080d10402 0x1794078836f0b36 0x1a6c08681508103))) (q (q (w 0x80410c81d703b6 0x7340c980c101e2 0x16940dd808107aa 0x13415e805500a2) (w 0xdbc2cd85eb01ae 0x179406080f10186 0xdf422884a68103 0x16940de87db05e6)) (q (w 0x30c07880550102 0x166c2f580d70182 0x5aa040c0ad06de 0xac0eb81d9031a) (w 0x18bc31f82fd0c42 0x17ac1c3831f0646 0x30c07f85b10f8a 0x2042ef80ad0182)))) (q (q (q (w 0x75a040c10f0b9a 0x3fc45140d1838a 0x43e07c80c081af 0x16c208cc36f0b35) (w 0x20ea0a8c13b043a 0x102c239828b1172 0x12e426084f709ea 0xb1c145416b883a)) (q (w 0x1a6c12b840f0816 0x130c27b84f5062e 0xdbc20c83d50972 0x64e089859482fb) (w 0x9920d7c2570515 0x736140827f04a2 0x18fc36b82b503e9 0x114c0be41f58646))) (q (q (w 0xdd408385130efe 0x16c42ef858d06f6 0xc5c16d853a82fb 0x1b5c17c82fb0aee) (w 0x41c0c84209863e 0x177c2c681f106f6 0x2240be81918b62 0x5aa0bec0810122)) (q (w 0x16341bd851302a2 0x4da0a8c5b10bbe 0x5440c841378a6a 0x546040809102fa) (w 0x144c261833d0cad 0xc6c2d8858d06f6 0x22404881510762 0xd3c37c41518102))))) (q (q (q (q (w 0x2fe05f828082d7 0x9f20bec56704a9 0x2bc4124191851e 0x9960578742843b) (w 0x18fc18f818d0c41 0x5442e642f783ea 0x1672190c41f02a3 0x8221a3c33b0d9a)) (q (w 0xd1c2ef420986f6 0x16c410485c286eb 0xe1c31f8323056a 0x18840c681f506ea) (w 0xe1c1fc831f0c7e 0x24404980ad06ea 0x19543f041f58112 0x1b2c2d8858d06f6))) (q (q (w 0x2440a881f50836 0xd1a0fac3210102 0x19ca104c33b0fe2 0x22410485cf01f2) (w 0xfe40db87748643 0x7d404081510642 0x16fc08c85b482a3 0x7d43e285ea83eb)) (q (w 0x7d6040809102a2 0x216401582ad07b9 0xe4c37c80c50772 0x212405680f90662) (w 0x24427f82990636 0x2060fa80810126 0x2040a881190bb5 0x5442cd85da8233)))) (q (q (q (w 0x4642e7816b0102 0xbec18f40818102 0x10fc44f41198722 0x1ddc16d8497092a) (w 0x2cc36b41518aee 0x15143af40b38a6e 0x11a0fac8590772 0x9ce13984130596)) (q (w 0x143c2fd84330325 0x22439f41938f66 0x8b214cc5270b0e 0x96c40c422d8ab2) (w 0xc8613183308597 0xd1e3e288bb0b71 0x16da1bac58b0afd 0x2442d843dd9176))) (q (q (w 0x103e45d85b087bf 0x93c34e44138f8a 0x200c1d644378866 0xeb629583690a1a) (w 0x5d6224841502e9 0xc7221fc0ad0fad 0xc6c19e431d8962 0x4342d344518762)) (q (w 0x17342f185e103ca 0x10dc1884453897e 0xeb425e85d90c66 0x58411c84790552) (w 0x89c10c85d30f16 0xeb61ba84ff0446 0x114c2d8808901ad 0x10cc279801d06ea)))))) (q (q (q (q (q (w 0x8e435340d78c86 0x190c1b4844f01ae 0xc6c22883ad0c72 0xfd206bc7c50762) (w 0x57c11e43698f42 0x8e4154415d82ba 0xc0c265423d844e 0xdd63d283108553)) (q (w 0xfba1d6c37b0fc5 0xc2622486230612 0x7ac27083e900e5 0x1d2428843e98446) (w 0x127c00d810a886f 0x7c288867b089e 0x9143f481e7098a 0x1d4c406878b0616))) (q (q (w 0x14040b880730436 0x6e11181eb07d2 0x10843e184bb0611 0x6e0f583e90036) (w 0x1fa40f384c5086d 0x7ac3a983770616 0x17f200fc3e90446 0x173c2e285fb110e)) (q (w 0xa64261819280e7 0x64e127858082e3 0x86e2618433062e 0x5c410085130a2e) (w 0x143a0b8c5270112 0x19ac26184b31046 0xa66089836f0532 0x804383821b0a25)))) (q (q (q (w 0xdbc29380890532 0xa66176828a8437 0x9041e682c10af6 0x1a54346443786de) (w 0x10b42e9862d1086 0x16d2216c5d10b82 0x1124240844f9176 0x65c2fe44518b9e)) (q (w 0xc5c044873a832f 0xfd4011831688a7 0x1cc43c588c88047 0xe843ee42198432) (w 0x10541678196893b 0x58423d84a3094a 0xa2c02c8369024e 0x130426284f506ee))) (q (q (w 0x740c087810c8a 0x6a20cbc4490446 0xaec26182230e7e 0x22445e85b08353) (w 0xdde1b785010352 0x1f7a24fc7310ca5 0x3f406d44a38476 0xdbc01282ca81b7)) (q (w 0xb2e41586e081fb 0x18f4286c4130b99 0x120c251450f86de 0x48c26281de8907) (w 0x128e11181e90576 0x28a023c06f008d 0x130c07e406f8106 0x1c1c289844d0a4f))))) (q (q (q (q (w 0xf3221bc36f086e 0x144c14f82418482 0xa7412082a0853f 0xa7c26180fd0622) (w 0x2062120c36f086e 0x144c3d2829d8986 0xdbc0ee80a10e0e 0xcec12083ec853f)) (q (w 0x113625c86ce886f 0xcec1b786310fcd 0x144c1f3829c8acf 0x144c226836f0e0e) (w 0x111a14ec33b06de 0x19ac2d3825110f6 0x9461e8811307c6 0x136420980d70bbd))) (q (q (w 0x172a223c5190912 0x119c128444d8d0e 0x187442184b505f6 0x1136352844c8af7) (w 0x73c35280810b8d 0x222c128444d889a 0xa5c12983910506 0x1cc1f181330af6)) (q (w 0x181404082ab0bfa 0x11342e281710e5e 0x73c223848909fe 0x2841ba40738bc2) (w 0xaec0d485170986 0x3fc2db41338446 0x704040842c82e3 0x4ca0d4c78d0b46)))) (q (q (q (w 0x6a419e86f9069e 0x17ac1c384d90636 0x312039c44700e6 0x1cc2ef413381e6) (w 0xb641ac83ba80e7 0x1ce03985e08353 0x35e24484d901ad 0x6bc10c82630fed)) (q (w 0x5d40118611049e 0x130c27a82270446 0x20543d986450982 0xd3c3d642518892) (w 0x3d42df425384a2 0x94c128837b0826 0x94406b85da84a3 0x17ac0e780d684a3))) (q (q (w 0xbac07d40d784a2 0x6bc2408219059e 0x13d4261844908a6 0x35c1c387b30c8a) (w 0x129431687f681f7 0x5d4011878b049e 0x19142248223044e 0x1ecc27b84c30982)) (q (w 0x139c28d845d01f6 0x8e06b83870f66 0x129207dc2190e5d 0x139c28d845d0302) (w 0xe1c22480fb003a 0x8c1a783b5059e 0x8e03980d7070e 0x1714039819708a1))))))))) (q (q (q (q (q (q (q (q (w 0x3d42d740238046 0x3fc2dc40738452 0x35e040817108be 0x185c11183470ba9) (w 0xe2433840fb8046 0x163207dc0fb02e3 0x144a07dc0fb01fe 0x17ac07d84f302d6)) (q (w 0x22ec1c9883681f7 0x21641db84ff02d7 0x5d61c383b90cde 0x5d404086db10ad) (w 0x2ec0eb41758446 0x35c28d863f095e 0x88c1148201070e 0x3ec0ba822300e6))) (q (q (w 0x12b430e40238046 0x229444d40738dd2 0xedc1a785130986 0x3ec1c384d90636) (w 0x163c28940238046 0x177c07c802281af 0x3ee22f88568047 0x2c636b80b10165)) (q (w 0x1f22059c85b06c1 0x13c3ac4175809e 0x13e02786a8832f 0x86628d818d08d5) (w 0x10ba011c3b10045 0x4341fa83f707aa 0x125c0a5824f0866 0x15e0d380570e3a)))) (q (q (q (w 0x98c258859f0645 0xd4c1db42278c3a 0x94e11b852084a3 0xbec2a6838b0aed) (w 0x89e30e8227095a 0x1cb42aa818b0f51 0x4412a42979086 0x14fa13dc27f04f6)) (q (w 0xd4e0498347811a 0xdfc1dc82790645 0x3404585370352 0xcc413488368117) (w 0xedc42c88bb0726 0x89a1acc4ff0772 0x176c011814310b2 0xf72011c50d06b2))) (q (q (w 0x21e40b542278f8a 0xedc42c82270c22 0x13fc01185d30772 0xbf400140238102) (w 0xc8c006802b0116 0xe06280c1063e 0xa011c3890045 0x3ec2f54003815a)) (q (w 0x8c0e780028057 0xa2a001c0f90712 0xddc2f0402385ce 0x5ae13186968117) (w 0x89e2f580fb0bc9 0x1a02001c0030bbd 0x5c13e42e780a2 0x2bc135832285fb))))) (q (q (q (q (w 0x98c054854e84d7 0xd8607d85fe86b3 0x1a1c001850f0bd5 0x4ca1bbc5e306eb) (w 0xdfe02c8133815a 0xa1bbc08106ed 0x16c2045c3770116 0x1aac29e439186fe)) (q (w 0x3cc35f43dd881a 0xdbc111841087c7 0x1036045800306ee 0x164208c0ad0185) (w 0x103404485c30827 0x10342518376881b 0xe045800306de 0x1ca045c6a50b85))) (q (q (w 0x22c2ef4377870e 0x1f2412882828117 0x181a047c0c7011e 0x10dc2e4421b8436) (w 0xc10d42518006 0x86e0458251086e 0x22c10d84370bad 0x23c062408b8006)) (q (w 0xe241dc82d105b2 0x17242dd805901fe 0x22c28080030c02 0x1efa047c08b0036) (w 0x179210dc2df01fe 0x23c2e185df0d16 0x179a047c5e304c6 0xcec1f442518006)))) (q (q (q (w 0x22e047808b04a2 0x20200dc01b0101 0x22c128801b003e 0x82414f80808037) (w 0x6c045833b07da 0xf2200dc0030bce 0xe94334401f820a 0xc0419a83288117)) (q (w 0x8262398732811f 0xc72128c107078d 0x162214fc7a7055e 0x7ec06542038406) (w 0x13d418180b9069a 0xf1c27a851306ca 0x1e4413f40cb86ca 0x2ac29f41fb818a))) (q (q (w 0x1aa418ec283014e 0x60c0a54329818a 0x52e08980590d6a 0xa2a0c1c2371039) (w 0xe8c1e5434d85de 0x32e1cf80ca8793 0x102205ac0050169 0x3021e5c47d04de)) (q (w 0x21b2006c0c5001a 0x1ac21f4c493008a 0x1f32204c1290e2a 0xd3437d440d813e) (w 0xb8c02b434d8792 0x1b843ae832280af 0x41c10b82468793 0x10b6224876a848f)))))) (q (q (q (q (q (w 0x1922148c2950521 0xe3c08b442f8566 0x111e1068740886f 0xf1a226c3510f2d) (w 0x1032228c39f06c6 0xdc4188440d86e2 0x83404886b688a7 0x83c461864888d7)) (q (w 0x11ce1ae8355040e 0xaa2251c39f0085 0x83c28342a989f2 0x21d2107c55910e6) (w 0x11cc38144ad85e6 0x10d4274871910ce 0x13d6046853488e7 0x9e3f580270629))) (q (q (w 0x13de19d85670b39 0xd66028804d06b1 0xb64280c3570775 0x82613782088a1b) (w 0x2232287c35b0df1 0x7fa28dc0590122 0xe141914027804e 0x13401680c483ff)) (q (w 0xde41b5828a8a9b 0x135c13786ec86f3 0xc041b183128a9f 0x15ee1b688608ab3) (w 0x139212ac28f04a9 0xe7c409457f8842 0x59c0b281da8b03 0x162e3f282c88b0f)))) (q (q (q (w 0x1dba051c0050145 0x1e94240458f80de 0xc041bd8311004a 0x40c3ca4595866e) (w 0x167e0db86628b3b 0x1c3a2d1c4210f3d 0xd7c28245af8736 0x8dc11a820f10e6)) (q (w 0x13a414185730b0a 0x1c940b285a6841f 0x85c12441658872 0x15ce0db874e8873) (w 0x125a2c2c42109b9 0x3b437e41a5834a 0x1cc40c040ed8e6a 0x135c10441818362))) (q (q (w 0x1eac40482768413 0x170602685368b6b 0xfa413a45c580a2 0x18ac31242758926) (w 0xafe16182bf0927 0xb0e144839f104d 0x23422c5c4d50b15 0xe3c41c45c789aa)) (q (w 0xa1614283ae8b93 0x218a1d7c4d50ced 0xeac1d745cb8382 0x105410443af88ee) (w 0x86610c851e8413 0x7cc28288c50df9 0x173e274861f0c6a 0x1fa2e8c4d50ac1))))) (q (q (q (q (w 0x1fe26a85d1047a 0x211a11ec7890659 0xa1412d432d871e 0x1f4c041800a850b) (w 0x3fc2e740838fe6 0x15761c7855c8b9f 0xd6c2e7c5cf076d 0x2600480a28ba7)) (q (w 0x1e62051c5c10aed 0x9643bd45c189f2 0x5ec0cc86768bab 0x1e1a0bdc4f30a52) (w 0xc0419b80250106 0xf1608283c48333 0x13d2168c2d10719 0xab414f44f58126))) (q (q (w 0x29c0558536853f 0x176604c81e48baf 0x2a2edc6b10015 0xa2a094c5db0252) (w 0x22154c47d0552 0xc0c18a831106d6 0xdae1b6828a8607 0x20ca108c1f30421)) (q (w 0x205c31b45db8122 0xbcc00f46078e56 0x22e26a808a803f 0xa4438c82931051) (w 0x187c0c686fc85e7 0x102605084088c43 0x114a183c3070945 0xcd42ac44538676)))) (q (q (q (w 0xafe1d582be8947 0x7fa249c3ab0925 0x23444141ff84be 0x188e02a886e8ab3) (w 0x15a1acc05906b1 0x13e424e40578286 0x1a240c7840a893b 0x14220c7c4d30982)) (q (w 0x10a1a0c4eb0682 0x1ffa205c4d5074a 0xacc25b44eb812e 0x34c06a8634896f) (w 0xac415786fc81a7 0xabe1ba85bc81ab 0x6260c4818d0805 0x95613f825504f9))) (q (q (w 0x31a158c37b033d 0x14020bac0c102ea 0x21ec44442dd85ba 0xe1c31043758886) (w 0x17140c8827e8807 0x11b42c885930aaa 0x11b60f886e48323 0xc8a1f2c24f07c9)) (q (w 0x1a242974323815a 0x8442844485890a 0x212a108c4e90e32 0x66a280c0ad0736) (w 0xd6c3ea419b88fe 0x14122c9c2df0a5f 0xed61ab83b50526 0x692315c19d1101))))))) (q (q (q (q (q (q (w 0xdc0a041a5887a 0xf161b883c48283 0x1e2a21ec2890b81 0x6f411181810de6) (w 0xe9e1d388c08b83 0x1732316c69f0b99 0xa5434c46318446 0x18ce00185e8852b)) (q (w 0x18d61ea84150f6d 0x14a2228c33508a1 0x79a31cc4d309f2 0x58231fc7131036) (w 0xcd407e41fd83fa 0xeac3b640fd8602 0x10f61d4843c8c8b 0x25e04e80970015))) (q (q (w 0x1232328c4b90759 0x41c3f7448d840a 0x140c0c983188ca7 0x1d2c0f34193869e) (w 0x88e11186430c7a 0x1ae4106835b0cd9 0x116e153845a8633 0x2224281c16d03b5)) (q (w 0x20bc2f546558416 0x177440680808cd7 0x1b3420b84cf066e 0x19b636486cc8103) (w 0x1792337c0931121 0x1014335467b91a6 0xcdc2ee85e90cf6 0x101c22e80810d9a)))) (q (q (q (w 0x20620b83d50cda 0x16c2202c3a10c71 0x105e04480910cae 0x170c21a83e10b99) (w 0x2a1f0c5e103d6 0x184145825b0606 0x80439e85a505de 0xb041e684eb0e82)) (q (w 0x111c2d8810706e2 0x17842e681130676 0x15f404481928607 0x19220c9c1130cb2) (w 0x111e15e83870d8e 0x19422382a90bd5 0x39420385dd010e 0x22426d833701be))) (q (q (w 0x64c226834f06ae 0x81410586590afa 0x16c42d287630402 0x177c332873d0e82) (w 0x7ac2e681130606 0x133c1f084ab079e 0x179421a841f0b86 0x1d02043c0810bc2)) (q (w 0x77415040df8326 0x177c27b80fd109e 0x16c207ec5dd0026 0x105c2ca85df111a) (w 0xc0407e85cd0482 0x170c00d80590bba 0x21c2f48081083e 0xcdc00d85dc81fb))))) (q (q (q (q (w 0x20404385e901fa 0x9bc249401b883e 0xbbc1e6408188fa 0x6c26784e0810f) (w 0xcdc46685dc81fb 0x17942ef82df01fa 0x6e267801b0dba 0x141a06fc43501bd)) (q (w 0x64e0eb80fd895e 0xb7c11ec3830479 0x4e00985cc8483 0x1a9400d841b0d95) (w 0x9bc29685dc84df 0x173200dc01b0836 0x107c2e1426f901a 0x153409b401b8036))) (q (q (w 0x8b615a822c826f 0x1e4a154c1cb0bb1 0xcdc18841eb83d6 0x27c0f542b58602) (w 0x14d43c741eb8b9a 0xc0e23e87de85df 0xe0e37286f50dc5 0x19da043c105010d)) (q (w 0x20d21e7c47d0756 0x17321f0c0ff06b6 0x20fc2e6409f813e 0x105e397859a880f) (w 0x5f21a6c1090699 0xe84145417d8aa2 0x21e04383c70582 0x17320f6c1ed0b99)))) (q (q (q (w 0x1c05a42218442 0x2d60d78310800f 0xeac31282c70ced 0x70440543c789aa) (w 0x24c06141038206 0x2b431141c180a2 0x103620685cc8837 0xd2220fc2ed0cc1)) (q (w 0xea42da4349870a 0x72c2e643858512 0x119411884948397 0x5b60b68724888f) (w 0xa0614a82db0501 0x1732115c22b0b99 0x77c2e6411d823a 0x78e0f185cc83bf))) (q (q (w 0x17320f0c1e10b99 0x87c2e64215842a 0x7960f285cc843f 0x17320f3c1e70b99) (w 0x2642e6409b8136 0x7760ee85cc8133 0x1732050c0a10b99 0x4842e641e983d2)) (q (w 0x7260e485cc8243 0x1732091c1230b99 0x73c0f84127824e 0x4ae0e7812a83e3) (w 0x1732097c1cf025d 0x1a842e644658e72 0x124e38985cc88fb 0x1732267c74d0b99)))))) (q (q (q (q (q (w 0x842e6419f833e 0xc1618285cc8043 0x173226dc63d0b99 0xcbc2e644998932) (w 0x25604a85cc865f 0x173215dc2bb0b99 0x193c2e644e18fb2 0x141e0e7886489ef)) (q (w 0x173229ac87f0b99 0x8bc2e6450b8a16 0xda61b485cc845f 0x1ba204c4090b99) (w 0x19342e6406f839e 0x15460e7858e8a9b 0x22094c1290b99 0xac42e64009839e))) (q (q (w 0x73e0e7846c8563 0x1732236c63f0b99 0x17042e642a98552 0x163e31a85cc8afb) (w 0x1732111c2230b99 0x1d942e643838706 0x35425b827e8b37 0x122426c8056896f)) (q (w 0x170602a85da8b6b 0x442069c0d30189 0x8c445041118126 0x219c248889903e6) (w 0x229c37e87351112 0xe74107423189d2 0x724265420f872a 0xc0405a439589f6)))) (q (q (q (w 0x13542a140b5866a 0xe841b3801e873b 0x13e41d4852486cf 0x1ec442743a189aa) (w 0x15da248c7070f82 0x24c05d853710b2 0x6c60d882448177 0x3f60eb80fd0bd1)) (q (w 0x13e62d8820d0bd1 0xd4a2a1c0ad0bb9 0x21620bac175043a 0x229c107421d8712) (w 0x49c0f2420f8e1e 0x1e341be81fa86a7 0x1766266817a8b9b 0x22a2312c0310269))) (q (q (w 0x111e22f8447109a 0x302161c01b0585 0x117416646358a86 0x144c1508526859b) (w 0x144a06bc36f01ae 0x2a150c5110ed2 0x1762e1805d00b6 0x3542338397056d)) (q (w 0x126624c8222856f 0x79a0aac1550b85 0xa9c32145118442 0x170a153c63109b6) (w 0x72c0f141238246 0x149e26281e08a27 0x8e40b087170489 0xd3c1f283168c73))))) (q (q (q (q (w 0x138e27185c287cb 0xe5e1cb80d51089 0x1f7231ec64b0bbd 0xa2c1d583cb0982) (w 0x7ce0f982d68c7f 0x9220dcc1b902fd 0xa5434e42d78472 0x97c1cb44418882)) (q (w 0x190e00185dc872f 0x227405484610cf1 0x200421985e3091e 0x47e0b1811f02fe) (w 0x61c08685a708dd 0x123c44e849702fe 0x47c2f0854108aa 0x1d403580ef0732))) (q (q (w 0xa402d85e5059e 0x2c00f87fd050e 0x214186834b019a 0x18407080e50192) (w 0xdc41128063039e 0x14642d287630ec2 0x57431181c10b62 0x57c11980ad1176)) (q (w 0x17a42ee871f02c6 0x18619d85e70c86 0xe241c9800d0f95 0x170a006c0f9015a) (w 0x7bc416406383d2 0x135421e406b8b86 0x21626983ce80eb 0x40a064c4d50709)))) (q (q (q (w 0x8ec0d840cd85e2 0x3be11d879a81c3 0xd32081c4f30b8d 0x414043411f8196) (w 0x58e18c85d2810f 0xada0bfc0f90439 0x7f4293418784d2 0x170a0d8c4c508fa)) (q (w 0x6cc2e141cf884e 0x6d60da85c28367 0x170a08ec11d0b85 0x6ec2e141ab8356) (w 0x6f60de85c28377 0x170a0f4c4250b85 0x10642e141fd8846 0x8ee20e85c2843b))) (q (q (w 0x170a0f7c1ef0b85 0x6b42e141bf837e 0x16e02d85c2835b 0x170a090c1210b85) (w 0x4ec2e141398272 0x4f609e85c28277 0x170a092c1250b85 0x53c2e141ed83da)) (q (w 0x5360a685c2829f 0x4fa0a9c1530b85 0x50c096413f8286 0x4ae0a1812a825b) (w 0x10c2097c143025d 0x50c21542698286 0x50e0a181f0856f 0x1d6a02bc48900ad)))))))) (q (q (q (q (q (q (q (w 0x175c2bb81f186a2 0x13c062855b05a2 0xd2e09183f2861b 0xfbc1f981790255) (w 0x5e605385c48257 0xd2a09fc195027d 0xb4449419583fa 0x1b0c0a5886b03aa)) (q (w 0xb420a5c0590226 0x16621a6c00d01f2 0xa5c30382fb115e 0x76214bc0a904c6) (w 0x3e04980c3001e 0x5821c2c0630489 0x9520d6c1b5035a 0xb4c13d43998ada))) (q (q (w 0x171429f85770ada 0x1e21e7c051009a 0x1442019c07d0066 0x3c0584079813e) (w 0x18842a980ad0c5e 0xe6c2b184e90d8a 0xd8c145400f8c66 0x117c107862880fb)) (q (w 0xc4346420f89d2 0xfbe0f7874e86c7 0x8741ea81250d61 0x96612c86d2824b) (w 0x1066189866703c1 0x1bc2162c3010589 0x17f220ec0350072 0x814068436186c2)))) (q (q (q (w 0x694237848e81a3 0x108e0e7865a834b 0x10ba212c0a90b89 0x147431b86fd1156) (w 0x109e27483d10dee 0x1dea135c38704d5 0x47411c442b835e 0x58408e8154885f)) (q (w 0x129a218c139006e 0x77a15fc477057e 0x1744262821f023a 0x135423b83ab0a4a) (w 0x10bc0f3443d80c6 0x1ee2217c063070a 0x77a22ac23b0276 0x4c264811d00c6))) (q (q (w 0xb242c583c70472 0x105a164c63109aa 0xd941454085810a 0xe8c1e1436586e6) (w 0xd961b2817a86e7 0x1284252880f0359 0x112c0da84a88787 0x48c1fb41b583fa)) (q (w 0x102c40843f783fa 0xa5a20bc4d5074a 0x1e8c173827f053e 0xa5e1e8826306b2) (w 0x63a040c3350101 0x63e238865f0d0a 0x13ec23f81b302c1 0xb9e294852b0492))))) (q (q (q (q (w 0x14921acc1090705 0xb1c27b84830362 0xcd404784170816 0x6c61d284d50602) (w 0x13dc18987eb00f9 0xc0419a80810816 0xc0c202828a80fb 0xb1e08384388103)) (q (w 0x17a1c1c6230b55 0x10c40a7405f8272 0x197c36c8022880b 0x11c424e823b037a) (w 0x9240a181dc8047 0xc5c18883c10496 0xdb417684a50546 0x130c27d828b0f16))) (q (q (w 0x12743bc88770606 0xa2a176c02308e2 0xcd437f84510af6 0xbec08887ca862f) (w 0xa421e0c61d096a 0x48c214440b84ba 0xd120a9c14d02a6 0x1c414543438686)) (q (w 0xba4019807b00ca 0x1960c581348067 0xc6c15382c90515 0x1ee16a838c80e3) (w 0x162c03a87710515 0x4d60dd824280eb 0x91a03ac63100e9 0x90e083824b0356)))) (q (q (q (w 0x13040c783cb0531 0x63e24e83a50fba 0x1b6423883a10c7d 0x91e0de84710476) (w 0x201a125c3a506c9 0xdf43e542998546 0x26c39481e48593 0xb562a7828a8137)) (q (w 0x922115c22b06a5 0x79411c810d0c56 0x13f2115c2210456 0x9a43a842e98392) (w 0x16d4368868d092a 0x69e26c81a705c6 0x14dc29f82dd0aed 0x314060804b011a))) (q (q (w 0x12e0f8807b009e 0x12a134c3570e8d 0x13c03d81f1063a 0x692025c0f904d2) (w 0x5fc1a641498292 0x21b41f4813e82ff 0x14240b78504827f 0xb44286831c82df)) (q (w 0x69607c81f10d66 0xb7607c80590619 0x175c199840b0aed 0x1a441ce430d814a) (w 0xf3a18ec25d04f2 0x1041994345886a 0xc7417e434d910a 0x31406381fb028a)))))) (q (q (q (q (q (w 0x12120a2c30109aa 0xbf60d981ab0472 0x9dc442803902a5 0xd3401a81528073) (w 0xb3201cc0390666 0x6740dd885f05ea 0x10401d803502a6 0x135426c82710666)) (q (w 0x17a201ac0630602 0xd1c087403b8ece 0x9a40f8830d0506 0x1ec13f80110d06) (w 0x177c16f867f01f2 0x974008c30109aa 0x16c20a9c2770052 0x28a138c5df0632))) (q (q (w 0x1ec0628269011a 0x70407c810f03e2 0x43e05285df0147 0xc0401d81530666) (w 0x1d5a0a9c5e509aa 0x1f140bd85b101ea 0x3d626a85df0bd2 0x1a0c0fd80510619)) (q (w 0x135407c80a303e2 0xaac2ef82df0602 0x54e2f280f502a6 0x29432981f90b61) (w 0x54e0a9808b066a 0x1d4038830b0931 0x135428c85e9116a 0x54c031803b0512)))) (q (q (q (w 0x1c618583c68077 0x1d43b3817b0932 0x180a03ac30109aa 0x18c03a81b10076) (w 0x13842d8403b82a6 0x136417e803900eb 0x54c031830109aa 0x3e41dd835b069e)) (q (w 0xe401a80748073 0x3e41dd834f06b6 0x54c03181b10602 0x6c42ef803b05be) (w 0xd62f2815300c6 0x97413f804d0021 0x17a416f810f0666 0x21418084d50bca))) (q (q (w 0x92a008c5df006a 0xd541a2403989aa 0x1adc07e81c70522 0x13e404886b90186) (w 0x17942f486530b62 0x23c12e808b014a 0xcd42a7803909aa 0x4600880350602)) (q (w 0x19d201cc5c504f9 0x16c42b8819f04da 0x9a41a7835b0aee 0xc6c0f8807b0d06) (w 0xfe401480f905be 0xd3c1ad80748053 0xb7c07c80290776 0x18c18085df0bd2))))) (q (q (q (q (w 0x179401a80850022 0x4601a801100fa 0x178413d82cf0369 0xa624485190c0e) (w 0x7ec05286bb0b89 0xa412e831d0666 0x15dc2aa85690b22 0x3e416881f10a1a)) (q (w 0x4418084d50bc6 0x13542b0807f0bd2 0x42014c5df0022 0xa60148035848e) (w 0x16c23b834d0299 0x284262800b0a4a 0x10bc03c81df0216 0x87c08e84650a9a))) (q (q (w 0x13540de856100c6 0xd401480110602 0xd604e85d48053 0xee0ab81151139) (w 0x7f403ac0070aa1 0xdc427d81ad057e 0x105c23b86df0a4a 0x135419a808b0602)) (q (w 0x1f611d818e80f7 0x1f420b843d00f6 0xc040088029066a 0xa607a85e48023) (w 0x44014804b0bc9 0xb7400840298bbe 0xa403f85e88097 0x17a2014c5df0096)))) (q (q (q (w 0x4418d80130206 0x65c0a2404b8052 0x16407c81a50002 0x177c02580290022) (w 0x30c04486ee8053 0x4434b8059049e 0x23c12e808b014a 0x1aba008c4d50052)) (q (w 0x17a43ce802981f2 0xa2c1d2837d0bbe 0x12e00883ab0752 0xe941be80290bbd) (w 0x12419440298022 0x3e406682d103e2 0x177c3c685a504e2 0xa2c14683a506fa))) (q (q (w 0x12c00883ab0752 0xe942ef40298052 0x441be86ae80f7 0xd6c3b1407d81f2) (w 0x3c41dc83b705c2 0x12c1be807d065e 0x177c01480630022 0x17a2014c011074a)) (q (w 0xeac1d4828b0f3a 0xa403e82dd0022 0xd3c21580128097 0x1afc1db804b0112) (w 0xeac1be831b01f2 0x1ec01480110752 0x8a42e540118022 0x12e0f9815a8053))))))) (q (q (q (q (q (q (w 0x1ee37b82530c91 0x13540bd879d0c89 0x9b427a856e80fb 0x1bc00482c480ff) (w 0x1be10e83f08013 0x22042c1e909bd 0xc0419b8787004a 0xd3c004c4d10036)) (q (w 0x124406e83168117 0x25c189408f907a 0x32c1b9828a812f 0x40432e409d883e) (w 0x16a4170823c8197 0xa1206ec4d11082 0xc0415a80250b0a 0x3d628c84d1069e))) (q (q (w 0x73c07ec1ef09c9 0x66419b80f48207 0xf9c2ca40f5869e 0xad400484810a5a) (w 0x224465410f869e 0x54e1a78787028b 0x17f42f4870f0bfd 0xdf4087801b02a6)) (q (w 0x3d61a780f50332 0x3d40f784e30509 0x66415a8337004a 0x1464268834f0602) (w 0x70c07880dc81eb 0x85c26581b905ae 0x126c25284790a46 0x36415280cd0bd6)))) (q (q (q (w 0x4bc29687a504b6 0xad400d858507ae 0x9400584d1083a 0x1e1c044800909d6) (w 0xc0419b834f0332 0x191408b8616819b 0xad40cc837d04ae 0x37415b852c81bb)) (q (w 0x33600d834f019a 0x37613082670cdd 0x177c07a80cd07dd 0xe8c05a40cd8bce) (w 0x22c2f340b5873e 0xa2c14d82b48117 0x41c16083cd0e02 0xd3c2f383390116))) (q (q (w 0x1cbc03e408b819a 0x2d404e407d875e 0x9ca04ec33506de 0x7bc04240cd827a) (w 0x3d619b85e6810b 0x1bc2087c3ef0bcd 0xc5208bc4d10d1e 0x29406180890a76)) (q (w 0xc0416f8059022e 0x3d42f3810f0bca 0x4be15b84dc822f 0x1f041b780b50105) (w 0x20e18085df0172 0x2e61d1836b0169 0x6641b8846b0b61 0x17a42ef82c30172))))) (q (q (q (q (w 0x45c07a808b0106 0x3d4268812f0bce 0x20e2f3801b021e 0x3d60a7814102a9) (w 0x22e045855d0bd5 0x241de80750fa5 0xcdc1808317020e 0x14b421080098bbe)) (q (w 0x1d604185e70116 0x1dbc3c280070fd9 0x6c19b80c90602 0x134419b8585028a) (w 0x179c0418075021e 0x2419b85a2800f 0x1d404185e7000e 0x14ac23f8216800f))) (q (q (w 0x26269810705ce 0x7d2037c3d500dd 0x4ec0cd40758b8a 0x8fc37540838356) (w 0x6cc11c408b8472 0xfc40d984588193 0xddc2df410f82aa 0x17f208bc5b90b6e)) (q (w 0x3ee2ff860501f6 0x3fc003843f0bb9 0x6c00385dd022e 0x1c2ee80fb0bce) (w 0x176207dc5e70036 0xb7c3c482df100a 0x3fc07d85e70bca 0x13cc26683c8825f)))) (q (q (q (w 0x6c2db80ad04c6 0x4bc2f380070bba 0x17da07dc5df01f6 0x4be00385f30b26) (w 0x4bc10d83190c29 0x5c42d940fb81f6 0x3ec2dc80f9000e 0x1c22785ec81f7)) (q (w 0x1c2ee40fb81f6 0x17a40f783ec825f 0xcec331802a827b 0xae0f7801b0bc6) (w 0x1c02c85430185 0xac2f241418122 0x3ec09785e70282 0xe24097402b8b62))) (q (q (w 0x3ee2ef82df1072 0x182c0a0c70b0661 0x1c2f985e70036 0x139207dc0fb0bfe) (w 0x9406c414583d2 0xf3436e84bd08a6 0xdc419d810703de 0x3ec19d81ef028a)) (q (w 0x178a012c5e70056 0xdf412840d98036 0x36419d837100e6 0x2b443785a481b3) (w 0xdc419d85eb010e 0x1c2ee805901b2 0x179c01280fb0056 0x3fc31a40258bca)))))) (q (q (q (q (q (w 0x1ac25c83ad0b62 0x179c00385e90bbe 0x1944035402b804a 0xac04885e90b62) (w 0x179c09e85e7004a 0x1f441ab866e8057 0x157413281ff0182 0x4bc2ef80ad01f2)) (q (w 0x108c2f5402b8056 0xac2f3802503de 0x1ae19d81028057 0xae01580250bce) (w 0x1aca06cc12f0d4a 0x1e01580070a86 0x16c42d28371118d 0x3c419d80f301ee))) (q (q (w 0x942ef80070057 0x17a2003c0d90bce 0xa2a012c5df07da 0x1f241cc40d985e2) (w 0x40e0c5840081f7 0x1f0c25d830909c9 0x4f60188254825f 0x17920a2c1670f79)) (q (w 0x177c2f58153886e 0x1fe017807e82af 0x13bc08885d702a1 0x147c351856308c6) (w 0x44607480eb0a42 0x51a0a8c09107c5 0x74c2b5853d027a 0x4f624685090aae)))) (q (q (q (w 0x56e0d088971039 0x17a400380110c85 0x150c051416782ae 0x1c0ab801102ce) (w 0x14341a4800c8147 0x18540ab80110be6 0x17cc00180f9000e 0x1c0ab80110146)) (q (w 0x1c00885dc801b 0x3600685de8147 0x55e12f82d30d19 0x59e13182cb0c4d) (w 0x314046804d05dd 0x178a0b8c1c10182 0x1fc063417b89ae 0x1fe169827902e2))) (q (q (w 0x5c641e87fb0b79 0x47c2d2418b8112 0x93c382411f866a 0x17a408fc84f023e) (w 0x1bc20c7c5dd001a 0x30c34b80a504ba 0x20f44278089049e 0x66626b8059066a)) (q (w 0x1c0c378825d079d 0x71c052835d06aa 0x31c283817b095e 0x24410686b903f2) (w 0x3040bc85528337 0x16c20bcc0d1018e 0x1b140bc80890ff6 0x66c18084e90306))))) (q (q (q (q (w 0xca0bcc5eb066a 0x6ec04b830700b6 0xdc418083350b4a 0x3dc079817b0b62) (w 0x342ee817901e2 0xb542db4033831e 0x128c320837106da 0x22404883350602)) (q (w 0x1ab409e40978d7e 0x7040618089011a 0x1b14088830100b2 0x25c02c84e902b6) (w 0xcc006833501be 0xd0a04bc5eb031e 0xc41af814703a2 0xf4c29b857904aa))) (q (q (w 0x1642a985570ad2 0x39c0fb4031811a 0x8140e28563046a 0xc409e40df89d2) (w 0x23402c82810d8a 0x1a5c03f84448063 0x43421983f5049e 0xc41ea81d5113a)) (q (w 0x314046814b0bde 0x17c402c804f0d7e 0x8c4245836280ff 0x1b0c21a886b0a6e) (w 0x30c0188553011a 0x1fc08880df0382 0x13a40a886c502b6 0xcc02c80970bf2)))) (q (q (q (w 0xc60c7800d0762 0x2ac02883dd0405 0x2440fc80c7014e 0x13402885888067) (w 0xcc025818b018e 0xce180833508be 0x1fe2c3816d03b5 0x16b41b880b50789)) (q (w 0x24441e85bd0c12 0xb3c171807f0112 0x117c0b48165028a 0x3740634097866a) (w 0x12ac27783fd04f2 0x117c223818305b6 0x342ee80970066 0x18941ff40338062))) (q (q (w 0x75c25981c507fa 0x1594109404b8096 0x12bc27781d70aea 0x111c0c182d305b6) (w 0x12e22f804b02b2 0x25e19a830102e1 0x117c025814500fd 0x1fe04480968097)) (q (w 0xcc07985dd0096 0xce2f58031001a 0xec4025c20f0bd5 0xce018800d0066) (w 0x22404880970bb9 0x1fc06140978d7e 0x25c07981110bba 0xcc00685eb00b2)))))))))) (q (q (q (q (q (w 0xc400683b10096 0x3c2f540318146 0x1ff2007c031000e 0x73416782db0592) (w 0x15dc36a827c8067 0x1fe140804b82fa 0x13b416d843b0291 0x55c02c807f0096)) (q (w 0x25e319800680ff 0x17042d240a38062 0x103c01840ab8b62 0x169402a8410816b) (w 0x1241df880a81bf 0x18406180090102 0x37c0dd8087015a 0x2d41b881070bc6))) (q (q (w 0xc4007831b001a 0x12620d85a48013 0x11fc041803f0e21 0x18418182c70276) (w 0x178c2d88371010e 0x24418d80490376 0xc4007800d0012 0x16dc0d385a08013)) (q (w 0xcc03f403f800e 0x146401f81070726 0x244049815700b2 0x28c0048413011a) (w 0xce006800f0062 0xbec1a08543063d 0x1b94100874100fe 0x146418d84d90286)))) (q (q (q (w 0x104c0468093000e 0x28c00480330212 0x260068031001e 0x21c056806102cd) (w 0xc6c2d280b506e2 0x98c373800d001e 0x3ea004c0310012 0x242f2400d817a)) (q (w 0x3a4075861e8013 0x1cd2007c0c70186 0x195437b86490312 0x98c0c3889505e6) (w 0x2084213403181a2 0x160c02584b5091a 0x24c0488425115e 0xbcc01885770506))) (q (q (w 0x2a41318187112a 0x40417085cc8067 0x129c23a849e807f 0x17242ae82cf069e) (w 0x1262d281bf0476 0x14c024404b8196 0x16c41bd877b049e 0x178c02580890122)) (q (w 0x242ef85dd0bd2 0xdbc25680aa8093 0x17a4025c335011e 0x12600480490bba) (w 0x1774029c0110bd5 0x18cc003804900c3 0x97438d4049800e 0x93c0a386970262))))) (q (q (q (q (w 0x112421688b7021a 0x8cc0c2407f80b2 0x16341d6824509ce 0x1784435819d0b62) (w 0x50c2ef851b00b2 0x206024800709b2 0x1b0c02c804f026d 0x13e07c81130ab2)) (q (w 0x124004807f0101 0x177203fc5dd0bc6 0x1242f1807f0332 0xb64059855c80ff) (w 0x1a5c222833f055a 0xd4095824f035e 0x8241ea841506f2 0x146c2de860f0012))) (q (q (w 0x12403f85f70c06 0xd40278608806b 0xd603f80490c06 0xc5c07881070d79) (w 0x2403f85f7006a 0x177400380530092 0x1260e082f6806b 0xd600386330069)) (q (w 0xd4406a818d0c75 0x17241da86fd0c3e 0x13e274838f0aba 0x2222029c2ff07b5) (w 0x177a03fc20b0886 0xd40048489009e 0x41c08480aa809f 0x24040c5dd062e)))) (q (q (w 0xe6c024404f809e 0x24244804f015a 0xfe02a803e8093 0x124027c061000d) (w 0x17b400886048107 0x177c01185e2810f 0x12400485eb02fe 0xa343da408f8106)) (w 0xdf414580b10646 0xdc41b3801f074e 0x18442fe85b70706 0xfc0ad0726)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979533911),(3,983093),(4,1966133),(6,3689740666393942204420),(7,69827377135624),(8,17114521721),(9,1026874047126208553),(10,22542538678277),(13,2040039),(14,1139548160853319868),(15,4888630215259805670609427340951556),(16,68916889231285581740482612),(17,1148550411634614312),(18,136901546704992),(19,75263602232839889606713492),(20,1139543209627852945),(21,136905372737569),(24,4686036001306335158292),(25,4686036001306939416629),(26,8322334773),(28,218257756291090),(29,309518863434048459936100737077),(31,1108003719926784017),(33,9076798002144061571207),(35,59848285179029953738506375),(36,8523661365),(37,1139543211977138229),(39,8456421429),(41,170159296240665455230585544269274248683538),(43,1117018609252900881),(45,79723788034088),(46,80274080735272),(47,6457112606110146134056),(48,8456708182),(49,12415565864),(50,4095438417333848432646),(52,108313439240333),(53,136905372737576),(54,68726255132717),(55,1062976521021718568),(56,77078356048347636164059285),(57,572019281996005463),(58,38386973864470735055110153),(60,101166076895284),(61,314467903286734919235539517484),(62,140204713058519),(63,572025878931218477),(64,132506251345973),(65,6845808693),(66,136905708314664),(67,1008875593884500054),(69,631415918003112234862741979281),(71,6845538344),(74,1148557009375191092),(75,8322211893),(76,10000425012),(77,66497856856305024539598900),(78,1139543212245655767),(79,10537312308),(80,10000310324),(84,6912925715),(91,1753239),(92,1031448024693031127),(93,1967626491485306554722645574828038),(95,43985028784149),(100,140200551784488),(102,609136323133350488997291417640),(104,68723436593172),(105,4686035960620042592264),(107,1139536065151566012),(108,1085487370991157393),(109,1946337297),(110,3800434644936837996565),(112,1148550408748597423),(113,544759510679549845812714553484),(118,69827377872919),(119,1148555360443703471),(122,70126183868681498664402984),(126,136904768684072),(129,499956190064197679),(135,41875550220003123967808211619362701352),(138,33853944789827131569438764),(139,76775645018598015891071004),(140,69825095983126),(142,95118829191208),(143,139103322169457),(144,90718635196456),(145,125905154768936),(146,127008962027560),(147,125905692565556),(148,8560320698770512724020),(150,1026915284114505769),(151,9335174030110970650808),(153,5838708744),(154,7010609525905182302248),(156,96218475716648),(159,9408924972111030116393),(160,8855400987280406224983),(161,136351857418281),(166,6789194543930004275240),(167,8560118009300832780328),(169,16107167841),(170,8560118009300698333224),(171,62128246087721),(173,4686022496002326732808),(174,17047216301),(177,572025878663118877),(181,56630687858729),(183,68727664771117),(186,1842020079907446816),(189,16577650790),(190,3689754181594427990020),(191,794711),(192,139104396026033),(195,572025879065714767),(196,56629546967087),(200,311994743918447590107106361362),(201,563009331076177940),(202,8892362092100639424552),(203,22542136090629),(207,990910128676118580),(210,68725986631684),(212,53331481591837),(213,11879702568),(215,125908712800453),(217,11879686184),(219,16711622708),(222,16174686248),(224,3556950021),(228,12550823988),(229,12013690932),(234,68723436593188),(238,103916265185332),(240,846777896961998900),(241,828760198978109492),(242,846774597487591476),(243,846777896022474804),(244,136904835899432),(245,136900204798004),(246,136901613223976),(247,16711622696),(248,68725987041312),(254,132506789388328),(260,1085494519158989007),(263,572025879736934496),(264,38388006873148707509223452),(266,12685107252),(268,110621398517234025747955790),(270,128108608659496),(271,12684992564),(272,12684861492),(273,77078356133923174164365364),(275,139654083698775),(277,631418637606478430221380255785),(278,33854018585800178959499308),(279,139100570230836),(284,17114325164),(285,132506789404712),(288,609131789255712054971575115808),(289,1013414382112317480),(291,1148550411634532392),(298,1459221259547115524),(300,1031443076353261701),(309,572013784035155975),(311,136905708339252),(314,9408924972111030304974),(321,224306412503116),(330,68727664648261),(331,4649142518107792515159),(332,1135039063399112893),(334,1139547610292166844),(335,56630687965263),(336,9335178533160573436076),(339,140204712763444),(340,103365100068916),(343,5755942663878540451868),(344,1139528916379344948),(347,1080992019110461481),(349,139104999931956),(350,69826572378191),(354,9076834030941080043654),(370,33853465129440271045066768),(372,9076816018191838306356),(374,9408956502806114345150),(385,1148544913673674942),(386,125358822285364),(395,132506252402848),(400,6913007703),(401,6308945990),(405,999917878962077846),(406,69826572460061),(407,1148550408479965236),(421,8560320698773867495464),(428,1148541612386820148),(432,8855473106448705912919),(436,584376917884796147473044504628),(442,572025878931587117),(443,572019281996030039),(447,5838807069),(450,855787295104991272),(453,572024229798355023),(456,10469695529),(457,745559),(458,9408947487359112798260),(459,8117233995004431229007),(462,1148539965200187542),(470,16980590749),(474,563017030140936269),(480,31133308234818612279812137),(481,614091106047893552814687387834),(484,77078245480411603684343830),(495,10469416981),(496,572025878663061533),(497,2751701012),(498,63474066329025932306391076),(501,60480052543575),(502,139104932864184),(507,8892393618947298459688),(513,572025878663061551),(514,574460400068223070638363279400),(515,140204444549172),(516,1044961019980455988),(518,123709487816756),(519,10469695541),(524,534853572366017588019130744884),(529,1148554810351878184),(539,8523751521),(544,563017030543646797),(546,5369266217),(550,68726725288027),(554,9076883578784056729640),(555,626473226597592421680805249184),(557,1135037413527888044),(566,70126147123818736689381428),(567,38085258954455229361668140),(569,572025879736918045),(579,1148538315932745878),(582,68725651234869),(584,1139543211977138364),(585,1022420481855488052),(588,77078356160944771928588340),(593,123709756727444),(603,69827377618952),(615,76473671863186975331123252),(621,140204712886324),(632,69825297096763),(634,216057591799814),(635,10000318516),(640,8523636823),(641,490925348289355796),(645,55616048501530842670792756),(646,68725986926624),(647,68725987008541),(649,828752501322965044),(663,68725986951197),(664,213856219611140),(665,68725987065885),(666,1112492474402897972),(668,76171219038349435975631020),(673,1753111),(674,572010485097168925),(677,14462711280079942778886),(678,103366442246196),(686,8523620444),(687,13356277768),(689,8523595835),(691,1139547610292166804),(693,3318085),(697,16711868468),(698,222657145061452),(699,217709342736460),(702,1139543209225363508),(703,1121528813736100024),(704,9076811514592278274198),(705,3542193746400837730332),(706,1121531563320582360),(711,1085494519158644788),(713,68727060832285),(717,990910679371456564),(718,1085470876638617745),(719,140204444418100),(727,572025879736934487),(743,4686035998008270356532),(744,1148550411030552748),(749,29139004432392),(782,56631157776466),(783,69827377741886),(784,69827377741871),(785,180241),(787,56631157776406),(788,572025879736934462),(790,12685000756),(792,16980090932),(793,8322490455),(796,77078245480458339573235884),(797,33854018585810625662386222),(798,136903627571296),(801,16980295801),(802,140202699579596),(803,139104060145843),(804,3320765255823988736044),(810,572025875709927444),(813,140204444549304),(817,140204444418232),(820,1108009218291196054),(824,62128917299232),(825,572019281593294880),(830,572025879736918076),(833,62128917282848),(837,62128917102633),(838,5369282601),(841,5838733320),(843,4698177577),(850,6510272553),(857,2751725590),(863,2751725588),(864,69827377766462),(871,136905708339425),(873,118761685811348),(880,495452589698629654),(883,7583875089),(884,572024230469492830),(887,123709488136340),(894,69827377872990),(900,69827377684542),(902,9076843046387410083975),(908,69827377856604),(911,105014904201303),(912,56630687973398),(913,60480052453414),(915,62129655119889),(919,16980353230),(922,69827377872958),(923,999917878961684551),(930,62128917086216),(935,16711868600),(938,12483698833),(951,1026939476390346884),(953,140204712771772),(957,120960709066900),(958,572024229395554336),(960,1139543212245352635),(961,9076798002144061571218),(966,6510329873),(978,130307430326404),(989,572025879736918108),(994,17114833053),(999,140204444491960),(1018,9335137996365948010660),(1022,1013431975908999325),(1027,1135039063399170237),(1039,563017029805056045),(1047,572025879535558743),(1048,631425591254555267487008948396),(1064,999917878961823879),(1065,999917878961578119),(1067,8523726935),(1070,1819479540909793286),(1075,572024230469533775),(1076,8523538514),(1086,572013783833829438),(1092,69827377856572),(1095,60480052510807),(1098,69825901322327),(1102,68726724976693),(1112,307037845162435875881644769284),(1113,68726724984891),(1117,5838905373),(1119,51132458631176),(1127,60480052453383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x167417682250e3d 0x13640a1840f0b4a 0x7c2f585df000e 0x188c0e080c501e2) (w 0x2445d80ad02fe 0x23c02c8049006a 0x1d42d8401f8106 0x3e406080c7014e)) (q (w 0xa201ac3df071e 0x139c2d2851f0466 0xe3c3c68035075a 0xa62ef85e90012) (w 0x17742f4804b0011 0xa600380610052 0xe3c0f8850d00f5 0xd6274838b01f2))) (q (q (w 0xa400f865501a2 0x143414a80be8093 0x14c01d404b85b2 0x75444e848d06a2) (w 0x5f401c403b838a 0x207c1a880dd0aee 0x234049838b00fe 0xec01a84e90096)) (q (w 0x13a4025808d0716 0x122400f80290092 0x8dc39a40298012 0xa42ef403588d2) (w 0xa602780090102 0x18ca01cc0030c05 0x2ea018c0070062 0x9ac447862708ce)))) (q (q (q (w 0xee44a80a9070e 0xc401d8033012d 0xee32185e88063 0x14c42b5804d04a9) (w 0x192024c5470a92 0xfac2008721005a 0x46c0ec84b3096a 0x194200402d84c6)) (q (w 0x76410584b307d6 0x14413e801903b6 0x606882630002 0xb410585030325) (w 0x34414b80010092 0x122404b80a904c6 0x40c0c840018062 0x1b8425882fb0572))) (q (q (w 0x2a413186270e42 0x3427a854a8033 0x40498019015e 0xa413184890062) (w 0xaba000c01f0012 0xe42ed80f10ffa 0xa0c01982e502ea 0x1642448895070e)) (q (w 0xa3c1e0837d059e 0x98c346829f02d6 0x2b400c4007800e 0x40148489000e) (w 0xc0a000c009003e 0x185a003c275027e 0x16ca004c5f30022 0xba2006c5bf0022))))) (q (q (q (q (w 0x6540d781610002 0xf542c7820908aa 0x2a00cc00109ae 0x55401b84f70a26) (w 0x7f40de8409029e 0x4031801f8246 0x1534386800a8053 0xd2c1518807021e)) (q (w 0xf5410e806f024a 0x4031812309ae 0x145418781e4805b 0x130426386310002) (w 0x11240fe87f507ee 0x177a018c0010246 0x1794030811f086e 0xec2f480030062))) (q (q (w 0x129417585a48063 0xda4093816108f6 0x12e4260872f007e 0x1e0400e86470a2e) (w 0x112418081810c62 0x22c200ec5e90002 0x19c4341802f0566 0x65c0d486bf0d66)) (q (w 0x93c158800d01fe 0x54c004868b0e8a 0x1642f48003003a 0x177a00ec0010062) (w 0xbe2f4801d013a 0x742ef811f0bc9 0x7601d802f0bd2 0x179a017c0a104b1)))) (q (q (q (w 0x42b9801d803a 0x7a40f6812e8063 0x6dc09740338002 0xa7201bc0010842) (w 0x42b383ed03ba 0xe1c03985e48073 0xfc338860a807f 0x14641c3811701fe)) (q (w 0x7b4019822f0bbe 0xe401885dd0036 0xce00085e9003a 0xcc01b86a506c1) (w 0xe401885dd0036 0x17aa019c5e9003a 0x40f681e90cb6 0xc42ee80330d4a))) (q (q (w 0x17a401c85df003a 0x42402f401d803a 0x10240a780f502aa 0x640fe81bd062e) (w 0x6600080630246 0x874037829907e5 0x4091801d09fe 0x5340d5862c8063)) (q (w 0x10c42988510a6a 0x2640f140338002 0x18c03c40378396 0x157c37740398002) (w 0x31c05280890656 0xfe19a805501b6 0x1012017c001005d 0x4a40af817300c6)))))) (q (q (q (q (q (w 0xd2c15182a908b2 0xf5410e806f0062 0x1224091801d09fe 0x401b40318002) (w 0x5bc1498114806f 0xd6c29785450e32 0x2e2021c4e90efa 0x12619a86690b02)) (q (w 0x8841b8808b0491 0x41ac8109013e 0x160c14a88be8097 0x1112027c211009b) (w 0x5bc08a8293052a 0x1c62028c4e90e32 0x1d52029c43b06ba 0x12e025822b0392))) (q (q (w 0xe202fc00106b1 0x10a032c0010246 0x16c41ad80ff0d06 0x741ec806100ca) (w 0x10e2ef817f0bbe 0x5400b83fb0d2d 0x1acc35f80ed034a 0x173c1c08050802b)) (q (w 0x5e0008059096e 0xe3c00a85970431 0x12dc274850d0aea 0x18400b835100b2) (w 0x111200ac01d07b2 0x1dec12780150766 0x17741ec8017069e 0x404f801d00c2)))) (q (q (q (w 0x177c0218061086e 0x14bc16f8016802b 0x18400a85b106b6 0x10c2ef801d07b2) (w 0x179200ac5df02fe 0xca00bc5dd0032 0x178c00586e906fa 0x1224031802d006e)) (q (w 0x13a409184ff002e 0x177419a802f0602 0x4030801d002a 0x233c42e8722802f) (w 0x18a422f85750312 0xc42f1889504c6 0xa42f282bd00a6 0x169200cc5b1003a))) (q (q (w 0x18c02f80ad01b6 0x1942d880190bd6 0x5e00a80170002 0x22401f84a30171) (w 0x3c408483e30b4a 0x177420685b1062e 0x34c06140198002 0x83c0bd8049014a)) (q (w 0x16c402c80190bca 0x7403085dd081a 0x400b80150762 0x16402680508033) (w 0xf641cb839309d2 0x27c067801d0762 0xa6000848906e2 0x12fc26282630791))))) (q (q (q (q (w 0x1c11585e30a86 0xc6c08380290bd6 0x13a003c001013e 0x13a40ad87090726) (w 0x55c02c80cf0762 0x5400b80070bca 0x76000801d0032 0x41400e804b0bd5)) (q (w 0x1c2f280570b4a 0x6400b8015013e 0x6400b83910002 0x56000801e800f) (w 0x1612003c0070bcd 0x42cf401789a2 0x1c19b80168033 0x6ac20240178bba))) (q (q (w 0x3f423682150c5a 0x7a401b84090016 0x4003812303da 0x6dc01381ea803b) (w 0x419b8301013e 0x18f412080ff0b62 0xcdc26885e5036e 0x7400b80070602)) (q (w 0x5200bc5dd0002 0x5c00381b70d4a 0x1a2c04240158002 0x98c1bb85eb099a) (w 0x178c00b80150bca 0x89a00ac0070036 0x177c19d857f0cc6 0x5c2f181b7002a)))) (q (q (q (w 0x1e00080070036 0x78200ac00103c5 0x40db40178002 0x7e000821e803b) (w 0x79a013c00103c9 0x404f40298002 0xbe0008098805b 0x72a018c0010141)) (q (w 0x40e440338002 0xfe0008630806f 0x124a021c0010c59 0x426740498002) (w 0x136000819e8097 0xc12010c0010041 0x426d404f8002 0x4e000801280a3))) (q (q (w 0x252029c001065d 0x415d40578002 0x1be000840680cb 0x1032039c0010a15) (w 0x42a640758002 0x1ee000821080f3 0x88a03fc0010af9 0x42cd40818002)) (q (w 0x216000822e8107 0x882045c00104dd 0x41ca408d8002 0x2460008498811f) (w 0x18a049c001054d 0x409040638002 0x25e000811c812b 0x106204cc0010709))))))) (q (q (q (q (q (q (w 0x4202409d8002 0x6000809a813f 0x180200bc08d002d 0x3241264087810e) (w 0x26e04681070486 0x1de03b82eb01b1 0xbe01780310015 0x5601880950029)) (q (w 0x18c0d980970299 0xfc0de80988143 0xa604a80288147 0xd3c28f84e700c9) (w 0x1794051855d0466 0x2142d8838f065a 0xa2032c0630bd2 0x1692005c00b0062))) (q (q (w 0x8cc09a80298f1a 0x16c41c7808d0d82 0xe3c0b1403180c6 0x5a018c0650062) (w 0x1e40054017805a 0x4c01885de8017 0x4a018c5df000e 0xadc0454065800e)) (q (w 0x22e119887c80f3 0xc418d803b0bcd 0x254264876e814f 0x18c01c802d002e) (w 0x143c2d840a9800e 0xe5c30e863a8157 0x16c4016808305f2 0x1ec1a78351067a)))) (q (q (q (w 0x100c30f8533076a 0x13a41c3831b105e 0x91203dc031014e 0x1fe01f807f0116) (w 0x178a041c0070bc1 0x6c1c385e900fe 0xc403d85e5003a 0x2342ce802880ff)) (q (w 0x741c383e10b62 0xc403d807f0bca 0x192428083748053 0x19f422684f1076a) (w 0x219c30f86fd031a 0x1ee21a84e9070e 0x2142dd80ff0ce5 0xc42f4800300c6))) (q (q (w 0xddc2f1407f8052 0xa4018807f0036 0xfc025807880ff 0x29c00d801d0bd2) (w 0x1c014848900fe 0xc403d808280f3 0xa62ef80790052 0xc600f815d0131)) (q (w 0x1c180804f0f05 0x17a401f849080f3 0x12fc162407b8052 0x1dbc04e823b000a) (w 0x3c22e80890a72 0x188c02a80a501da 0xc5c08480310b4a 0x13fc28c8301066a))))) (q (q (q (q (w 0x6f4031802909d2 0x1a5a002c07b000e 0xc4c12783bd0e6e 0x31404480a50da6) (w 0xcd418b80f10d7e 0x14007c0590602 0x162f285dd0052 0x1922018c0750051)) (q (w 0xdd41cd80350ac6 0x13a41e88441030e 0xd600280830232 0xc8c2b186210459) (w 0x156002839b10ae 0x21a402a84b106e9 0x1d6264802080ab 0x4b203dc6330009))) (q (q (w 0x6000802702ee 0x23407280210992 0x152010c371005a 0x1404180ad006a) (w 0xb400080e4804f 0x9c03d4001800e 0x41c01040278bce 0x1ac0134021800e)) (q (w 0xac34940358052 0xa4013800500b2 0x1d400b4005806a 0x9e003808d06e2) (w 0x35a002c0050bc9 0x17a401f85dd066a 0x16c2015c029000e 0x20c00284730062)))) (q (q (q (w 0x18c01340318056 0x1d40004027820e 0x16cc08380270003 0x22241a7820108e6) (w 0x17bc21a80290e32 0x1c01580050062 0x16c2018c6330057 0xa40418473004e)) (q (w 0x2013c031000a 0xd3c23985b1020e 0x20c33e87bb0402 0xc40028029004e) (w 0x16bc0124001800e 0x179c00d801d0bc6 0xac00280290762 0x5fc2ef40018002))) (q (q (w 0x7600085ea800b 0x132408683e500e5 0x18c00b8039005a 0x440bf85dc804b) (w 0x25c31c4027803a 0x5c0468039098a 0x19c322402980c6 0xf4243839d00ee)) (q (w 0x58405080450082 0x18c00580e100b6 0x91c1eb808f037a 0x1c180801d09aa) (w 0x16c09c80468057 0xc440178325064e 0xf0c3d2845b0ef6 0x1314322801505e2)))))) (q (q (q (q (q (w 0x7c23c80ef0ba2 0xa4085802b0086 0x91c26a83d7011e 0x74029830100fa) (w 0x28a00ac00700c6 0x27c005402b80ae 0x20c40af801f012e 0xac190860d0476)) (q (w 0x18c0de80150bea 0xec400e80270c26 0x1442f44015800e 0x3fc1dd834f06b6) (w 0x17a2006c001001a 0x2a400680030156 0xec400e8011067a 0x38a006c01505be))) (q (q (w 0x13412d8069050e 0x1a0c11c834f026a 0xdc04b809501f2 0x23401c802d0066) (w 0x1c031801d002e 0x1440388772803f 0xc0430c803f0102 0x7c2dd8593000e)) (q (w 0x7e0318489003a 0x42c214805d0199 0x25c024809f016e 0xa8422b815f0366) (w 0x24c3b9800b0096 0x7430c803f09e6 0xcf402780a900c6 0x2a42dd8593000e)))) (q (q (q (w 0x1224006801f067a 0x178a005c3b1002a 0x177c0118083052e 0x400e80110bba) (w 0x177400185e90bca 0x179c005801d0022 0x17a401285fa8007 0x18c00e87c50136)) (q (w 0x4030400d800e 0x7e10388b2802b 0x68c131825f08dd 0x1c9c373848f00da) (w 0x7c02f85a505c6 0x20c21a85b10bbe 0x18c006803b002a 0xc005801d0022))) (q (q (w 0x135403c40038002 0x179a005c335074a 0xc2c04840038006 0x6426681ef00a2) (w 0xa2006c0070006 0x13340f78017006e 0x5042ee40118006 0x6c30585ff0e9e)) (q (w 0xc00e81ef0846 0x7400685e8802f 0x4429785b0801b 0x177c00e800d05be) (w 0x1f3c00e400d802e 0xe001800d03de 0x362ef817f00ca 0x16400781330bf1))))) (q (q (q (w 0xc00080210b7e 0x4cc2d8400f801a 0x4600180590042 0x177200bc0210b61) (w 0x34007800b0022 0x133415b86ce801f 0x4600180070036 0x24010837f0b71)) (q (w 0x3c30b80110c26 0x260018001001a 0x1c0008013010d 0x5c002c0050006) (w 0x5402c81330006 0xdfc001400d8006 0x2c2fa80210b76 0x400680050c36))) (q (w 0xadc03740018006 0x400d80090912 0xe8003000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4138⟩,⟨(R Z429 u137 137),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2851,(R Z429 u137 137)⟩,⟨(R u12 Z795 12),(R u121 (R u106 Z2093 106) 121),Z3166,(R u12 Z795 12)⟩,⟨Z1129,Z2385,Z3703,Z1129⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1538 96),Z2684,(R u65 Z68 65)⟩,⟨(R u106 Z505 106),(R u101 Z1936 101),(R Z2906 u128 128),(R u106 Z505 106)⟩,⟨Z923,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z923⟩,⟨Z1189,Z2411,Z3896,Z1189⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1644 96),Z2770,(R u65 Z128 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1986 101),(R u121 Z2939 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z2278 37),Z3328,(R (R Z988 u81 81) u91 91)⟩,⟨(R u96 Z1228 96),Z2468,Z4017,(R u96 Z1228 96)⟩⟩,⟨⟨Z284,(R u36 Z1771 36),Z2813,Z284⟩,⟨Z721,(R u36 Z2029 36),(R (R Z3101 u122 122) u128 128),Z721⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2354 u42 42),Z3598,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1337 u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z4057 u27 27) u91 91),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1517,Z2641,Z4146⟩,⟨Z459,(R u101 Z1895 101),Z2859,Z459⟩,⟨(R u96 Z823 96),(R u106 Z2154 106),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u96 Z823 96)⟩,⟨(R u21 Z1140 21),(R u15 Z2389 15),Z3756,(R u21 Z1140 21)⟩⟩,⟨⟨Z88,(R u96 Z1542 96),(R Z2694 u100 100),Z88⟩,⟨(R u12 Z516 12),(R u101 Z1941 101),(R Z2911 u128 128),(R u12 Z516 12)⟩,⟨Z929,Z2217,(R Z3260 u128 128),Z929⟩,⟨(R Z1206 u32 32),Z2420,Z3910,(R Z1206 u32 32)⟩⟩,⟨⟨Z141,(R (R u96 Z1656 96) u128 128),Z2790,Z141⟩,⟨Z618,(R u101 Z1998 101),(R u121 Z2944 121),Z618⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3495,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1268 121),(R Z2485 u128 128),Z4031,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z296 u69 69),Z1782,Z2824,(R Z296 u69 69)⟩,⟨(R u15 Z730 15),Z2046,(R u57 Z3106 57),(R u15 Z730 15)⟩,⟨(R u21 Z1080 21),(R u106 Z2361 106),Z3635,(R u21 Z1080 21)⟩,⟨(R u96 Z1431 96),Z2580,(R (R Z4063 u27 27) u91 91),(R u96 Z1431 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1521 u32 32),Z2645,Z4153⟩,⟨(R u12 Z471 12),(R u37 Z1907 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u12 Z471 12)⟩,⟨Z897,(R (R u106 Z2164 106) u122 122),(R (R Z3206 u122 122) u128 128),Z897⟩,⟨(R u85 Z1157 85),Z2394,Z3820,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1546,(R Z2699 u100 100),(R u1 Z104 1)⟩,⟨(R u15 Z525 15),(R u37 Z1961 37),(R u57 Z2926 57),(R u15 Z525 15)⟩,⟨Z936,Z2221,Z3317,Z936⟩,⟨(R u96 Z1217 96),Z2435,(R (R Z3945 u27 27) u91 91),(R u96 Z1217 96)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u36 Z1724 36),Z2796,(R u36 (R u12 Z156 12) 36)⟩,⟨Z674,(R u36 Z2016 36),(R u121 Z3028 121),Z674⟩,⟨Z1038,Z2332,Z3517,Z1038⟩,⟨Z1296,(R u57 Z2490 57),Z4042,Z1296⟩⟩,⟨⟨Z333,Z1809,Z2837,Z333⟩,⟨Z777,Z2053,(R u57 Z3118 57),Z777⟩,⟨(R u85 Z1103 85),(R u106 Z2368 106),Z3645,(R u85 Z1103 85)⟩,⟨(R (R Z1444 u76 76) u91 91),(R Z2589 u122 122),Z4126,(R (R Z1444 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1530 96),Z2677,Z4165⟩,⟨(R u106 Z495 106),(R Z1931 u166 166),Z2889,(R u106 Z495 106)⟩,⟨Z903,(R (R u106 Z2169 106) u122 122),Z3211,Z903⟩,⟨(R u85 Z1170 85),(R u15 Z2400 15),Z3825,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1583 96),Z2766,(R u65 Z118 65)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u37 Z1972 37),(R u121 Z2935 121),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z968,Z2255,Z3322,Z968⟩,⟨(R u96 Z1223 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3957,(R u96 Z1223 96)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u106 Z1758 106),(R Z2803 u117 117),(R u36 (R u12 Z161 12) 36)⟩,⟨Z687,(R u36 Z2022 36),Z3052,Z687⟩,⟨(R u21 Z1050 21),Z2344,Z3525,(R u21 Z1050 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2541,Z4048,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z403,(R u36 Z1825 36),Z2841,Z403⟩,⟨(R u15 (R u12 Z784 12) 15),Z2064,(R u121 Z3143 121),(R u15 (R u12 Z784 12) 15)⟩,⟨(R u85 Z1109 85),(R u106 Z2373 106),Z3666,(R u85 Z1109 85)⟩,⟨(R u85 Z1475 85),Z2594,Z4132,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1506,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4139⟩,⟨(R u65 Z434 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2852,(R u65 Z434 65)⟩,⟨(R u96 Z817 96),(R u121 (R u106 Z2096 106) 121),Z3178,(R u96 Z817 96)⟩,⟨(R u21 Z1130 21),(R u15 Z2386 15),Z3742,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1539 96),Z2686,(R u65 Z69 65)⟩,⟨(R Z506 u76 76),(R u101 Z1937 101),(R Z2907 u128 128),(R Z506 u76 76)⟩,⟨Z924,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3251,Z924⟩,⟨Z1192,Z2413,Z3901,Z1192⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1653 96),Z2771,(R u65 Z129 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1987 101),(R u121 Z2940 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z989,(R u37 Z2281 37),Z3412,Z989⟩,⟨Z1235,(R Z2482 u128 128),(R (R Z4018 u27 27) u91 91),Z1235⟩⟩,⟨⟨Z287,(R u36 Z1773 36),Z2814,Z287⟩,⟨Z722,(R u36 Z2030 36),(R Z3102 u122 122),Z722⟩,⟨Z1076,(R u106 Z2356 106),Z3602,Z1076⟩,⟨(R Z1338 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4058 u27 27) u91 91),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1518,Z2642,Z4150⟩,⟨(R u12 Z460 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2869,(R u12 Z460 12)⟩,⟨(R (R Z825 u76 76) u79 79),(R u106 Z2156 106),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z825 u76 76) u79 79)⟩,⟨(R u21 Z1142 21),Z2390,Z3769,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1543,(R Z2696 u100 100),(R u1 Z92 1)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1958,(R u57 Z2923 57),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z930 u81 81),Z2218,(R Z3261 u128 128),(R Z930 u81 81)⟩,⟨(R u96 Z1213 96),Z2425,Z3911,(R u96 Z1213 96)⟩⟩,⟨⟨(R u12 Z149 12),(R (R u96 Z1657 96) u128 128),Z2792,(R u12 Z149 12)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2317 101),Z3500,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R Z2486 u128 128),Z4033,(R u121 Z1271 121)⟩⟩,⟨⟨Z300,Z1785,(R Z2829 u53 53),Z300⟩,⟨(R u15 Z731 15),Z2047,(R u57 Z3111 57),(R u15 Z731 15)⟩,⟨(R u21 Z1081 21),(R u106 Z2362 106),Z3639,(R u21 Z1081 21)⟩,⟨(R u96 Z1433 96),Z2583,(R (R Z4064 u27 27) u91 91),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1524 u32 32),Z2646,Z4162⟩,⟨(R u12 Z473 12),(R u37 Z1908 37),(R (R Z2882 u52 52) u184 184),(R u12 Z473 12)⟩,⟨Z898,(R (R u106 Z2166 106) u122 122),(R (R Z3207 u122 122) u128 128),Z898⟩,⟨(R u85 Z1159 85),(R u15 Z2395 15),Z3821,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1553,Z2753,(R u65 Z115 65)⟩,⟨(R u15 Z530 15),(R u37 Z1969 37),(R u57 Z2927 57),(R u15 Z530 15)⟩,⟨Z946,Z2222,Z3318,Z946⟩,⟨(R u96 Z1219 96),Z2450,Z3951,(R u96 Z1219 96)⟩⟩,⟨⟨(R u12 Z158 12),(R u36 Z1728 36),Z2797,(R u12 Z158 12)⟩,⟨Z683,(R u36 Z2017 36),(R u121 Z3036 121),Z683⟩,⟨Z1040,Z2333,Z3521,Z1040⟩,⟨Z1305,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4043,Z1305⟩⟩,⟨⟨(R Z375 u136 136),Z1810,Z2838,(R Z375 u136 136)⟩,⟨(R u15 (R u12 Z778 12) 15),Z2057,(R u121 Z3132 121),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u85 Z1106 85),Z2369,Z3661,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R Z2591 u122 122),Z4129,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1533,Z2678,Z4166⟩,⟨Z502,(R u101 Z1932 101),Z2892,Z502⟩,⟨(R Z906 u17 17),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z906 u17 17)⟩,⟨Z1180,(R u15 Z2401 15),Z3854,Z1180⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1588 96),Z2767,(R u65 Z125 65)⟩,⟨(R u12 Z566 12),(R u37 Z1974 37),(R u121 Z2936 121),(R u12 Z566 12)⟩,⟨Z969,(R u106 Z2261 106),Z3323,Z969⟩,⟨(R u96 Z1225 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3958,(R u96 Z1225 96)⟩⟩,⟨⟨Z173,(R (R Z1761 u97 97) u100 100),(R Z2804 u117 117),Z173⟩,⟨Z698,(R u36 Z2023 36),Z3098,Z698⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2345,Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2548,Z4049,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z404,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2842,Z404⟩,⟨(R u15 Z786 15),(R u57 Z2076 57),(R u121 Z3144 121),(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),(R u106 Z2374 106),Z3668,(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),Z2613,Z4133,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1507,Z2630,Z4140⟩,⟨(R u65 Z437 65),(R u101 Z1889 101),(R Z2855 u117 117),(R u65 Z437 65)⟩,⟨Z818,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z818⟩,⟨(R u21 Z1131 21),Z2387,Z3746,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1540 96),Z2688,(R u65 Z70 65)⟩,⟨Z512,(R u101 Z1938 101),(R Z2909 u128 128),Z512⟩,⟨Z925,Z2201,(R Z3258 u128 128),Z925⟩,⟨Z1195,Z2414,(R (R Z3902 u27 27) u91 91),Z1195⟩⟩,⟨⟨(R u65 Z130 65),(R (R u96 Z1654 96) u128 128),(R Z2776 u53 53),(R u65 Z130 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1995 101),(R u121 Z2941 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1001,(R u37 Z2284 37),Z3417,Z1001⟩,⟨(R u57 Z1242 57),Z2483,Z4025,(R u57 Z1242 57)⟩⟩,⟨⟨Z288,(R u36 Z1774 36),Z2815,Z288⟩,⟨Z723,Z2035,(R (R Z3104 u122 122) u128 128),Z723⟩,⟨(R u21 Z1077 21),Z2358,Z3603,(R u21 Z1077 21)⟩,⟨(R Z1339 u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z4061 u27 27) u91 91),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1519,Z2643,Z4151⟩,⟨(R u12 Z462 12),Z1905,Z2875,(R u12 Z462 12)⟩,⟨Z883,(R u106 Z2158 106),Z3204,Z883⟩,⟨(R u21 Z1144 21),(R u15 Z2391 15),Z3810,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1544,(R Z2697 u100 100),(R u1 Z102 1)⟩,⟨(R u15 (R u12 Z519 12) 15),(R u37 Z1959 37),(R u57 Z2924 57),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z932 u81 81),Z2219,(R Z3262 u128 128),(R Z932 u81 81)⟩,⟨Z1215,(R Z2430 u79 79),Z3916,Z1215⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u96 Z1658 96) u128 128),Z2793,(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R Z670 u69 69) u79 79),Z2009,(R u121 Z3026 121),(R (R Z670 u69 69) u79 79)⟩,⟨Z1036,Z2325,Z3501,Z1036⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2487 u128 128),(R (R Z4034 u27 27) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1791 u33 33),(R Z2830 u53 53),(R u15 Z309 15)⟩,⟨(R u15 Z743 15),Z2051,(R u57 Z3112 57),(R u15 Z743 15)⟩,⟨(R u21 Z1083 21),(R u106 Z2366 106),Z3641,(R u21 Z1083 21)⟩,⟨Z1435,Z2586,Z4124,Z1435⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1527 96),Z2674,Z4163⟩,⟨(R Z484 u42 42),(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z484 u42 42)⟩,⟨Z899,(R (R u106 Z2167 106) u122 122),(R Z3209 u122 122),Z899⟩,⟨(R u85 Z1166 85),(R u15 Z2398 15),Z3823,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u15 Z1569 15),Z2764,(R u65 Z116 65)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u37 Z1970 37),(R u57 Z2928 57),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R (R Z957 u17 17) u27 27),(R u106 Z2250 106),Z3319,(R (R Z957 u17 17) u27 27)⟩,⟨Z1221,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952,Z1221⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1737 u33 33) u42 42),(R Z2800 u117 117),(R u36 (R u12 Z159 12) 36)⟩,⟨Z684,Z2019,(R u121 Z3037 121),Z684⟩,⟨Z1041,Z2339,Z3522,Z1041⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z4046,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,(R (R Z1813 u97 97) u100 100),Z2839,Z400⟩,⟨(R u15 Z781 15),(R Z2062 u100 100),(R u121 Z3137 121),(R u15 Z781 15)⟩,⟨(R u85 Z1107 85),Z2371,Z3663,(R u85 Z1107 85)⟩,⟨(R u21 Z1456 21),(R Z2592 u122 122),Z4130,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1536,Z2680,(R u65 Z64 65)⟩,⟨(R u106 Z503 106),(R u101 Z1933 101),Z2895,(R u106 Z503 106)⟩,⟨Z920,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z920⟩,⟨Z1182,(R u15 Z2402 15),Z3866,Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1605 u79 79) u91 91),Z2768,(R u65 Z126 65)⟩,⟨(R u12 Z567 12),(R Z1983 u167 167),(R u121 Z2937 121),(R u12 Z567 12)⟩,⟨Z972,(R (R Z2274 u76 76) u100 100),Z3325,Z972⟩,⟨(R u96 Z1226 96),Z2465,Z3959,(R u96 Z1226 96)⟩⟩,⟨⟨Z179,Z1765,Z2806,Z179⟩,⟨Z709,Z2025,(R (R Z3099 u122 122) u128 128),Z709⟩,⟨(R u85 Z1060 85),Z2349,Z3546,(R u85 Z1060 85)⟩,⟨Z1326,Z2560,(R (R Z4055 u27 27) u91 91),Z1326⟩⟩,⟨⟨Z405,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2849,Z405⟩,⟨(R u12 Z788 12),(R u57 Z2080 57),(R u121 Z3150 121),(R u12 Z788 12)⟩,⟨(R u85 Z1112 85),Z2382,Z3670,(R u85 Z1112 85)⟩,⟨(R u85 Z1482 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4134,(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1510,Z2639,Z4145⟩,⟨(R u65 Z449 65),(R u101 Z1891 101),(R Z2856 u117 117),(R u65 Z449 65)⟩,⟨(R u96 Z819 96),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 Z819 96)⟩,⟨(R u21 Z1133 21),Z2388,Z3747,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1541 96),Z2691,(R u65 Z71 65)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u101 Z1939 101),(R Z2910 u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z927,Z2203,(R Z3259 u128 128),Z927⟩,⟨Z1201,Z2416,Z3908,Z1201⟩⟩,⟨⟨Z139,(R (R u96 Z1655 96) u128 128),(R Z2777 u53 53),Z139⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1996 101),(R u121 Z2943 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2299 u173 173),Z3488,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),(R Z2484 u128 128),Z4027,(R u57 Z1245 57)⟩⟩,⟨⟨Z289,(R u36 Z1775 36),Z2823,Z289⟩,⟨(R u15 Z728 15),Z2045,Z3105,(R u15 Z728 15)⟩,⟨(R u21 Z1078 21),Z2359,Z3632,(R u21 Z1078 21)⟩,⟨(R Z1340 u122 122),Z2579,(R (R Z4062 u27 27) u91 91),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1520,Z2644,Z4152⟩,⟨(R u12 Z470 12),(R u37 Z1906 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u12 Z470 12)⟩,⟨Z894,(R u106 Z2161 106),(R (R Z3205 u122 122) u128 128),Z894⟩,⟨(R u85 Z1156 85),(R u15 Z2392 15),Z3816,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1545,(R Z2698 u100 100),(R u1 Z103 1)⟩,⟨(R u12 Z521 12),(R u37 Z1960 37),(R u57 Z2925 57),(R u12 Z521 12)⟩,⟨(R Z933 u81 81),Z2220,Z3263,(R Z933 u81 81)⟩,⟨(R u96 Z1216 96),(R Z2432 u79 79),Z3944,(R u96 Z1216 96)⟩⟩,⟨⟨(R u12 Z155 12),Z1712,Z2794,(R u12 Z155 12)⟩,⟨Z671,Z2011,(R u121 Z3027 121),Z671⟩,⟨Z1037,Z2329,Z3505,Z1037⟩,⟨Z1288,Z2488,Z4041,Z1288⟩⟩,⟨⟨Z332,Z1808,(R Z2832 u53 53),Z332⟩,⟨(R (R u15 Z750 15) u143 143),Z2052,(R u57 Z3117 57),(R (R u15 Z750 15) u143 143)⟩,⟨(R u21 Z1085 21),(R u106 Z2367 106),Z3644,(R u21 Z1085 21)⟩,⟨(R u96 Z1438 96),(R Z2588 u122 122),Z4125,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1529 96),Z2675,Z4164⟩,⟨(R u106 Z492 106),(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u106 Z492 106)⟩,⟨Z901,(R (R u106 Z2168 106) u122 122),(R (R Z3210 u122 122) u128 128),Z901⟩,⟨(R u85 Z1169 85),Z2399,Z3824,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1573 15),Z2765,(R u65 Z117 65)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R (R Z962 u17 17) u27 27),(R u106 Z2252 106),Z3321,(R (R Z962 u17 17) u27 27)⟩,⟨(R u96 Z1222 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3954,(R u96 Z1222 96)⟩⟩,⟨⟨(R u36 Z160 36),(R u106 Z1755 106),(R Z2802 u117 117),(R u36 Z160 36)⟩,⟨Z685,Z2020,(R u121 Z3039 121),Z685⟩,⟨(R u21 Z1046 21),Z2343,Z3524,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4047,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z402,(R (R Z1814 u97 97) u100 100),Z2840,Z402⟩,⟨(R u15 (R u12 Z782 12) 15),(R Z2063 u100 100),(R u121 Z3138 121),(R u15 (R u12 Z782 12) 15)⟩,⟨(R u85 Z1108 85),(R u106 Z2372 106),Z3665,(R u85 Z1108 85)⟩,⟨(R Z1470 u157 157),(R Z2593 u122 122),Z4131,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1537 96),Z2682,(R u65 Z67 65)⟩,⟨(R u106 Z504 106),(R u101 Z1934 101),Z2897,(R u106 Z504 106)⟩,⟨Z922,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z922⟩,⟨Z1188,Z2409,Z3868,Z1188⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1633 96),Z2769,(R u65 Z127 65)⟩,⟨(R u12 Z576 12),(R u101 Z1985 101),(R u121 Z2938 121),(R u12 Z576 12)⟩,⟨(R (R Z983 u81 81) u91 91),Z2276,Z3327,(R (R Z983 u81 81) u91 91)⟩,⟨Z1227,Z2466,Z3960,Z1227⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u36 Z1770 36),Z2811,(R (R Z189 u76 76) u100 100)⟩,⟨Z720,(R u36 Z2028 36),(R (R Z3100 u122 122) u128 128),Z720⟩,⟨(R u85 Z1062 85),(R Z2351 u42 42),Z3547,(R u85 Z1062 85)⟩,⟨(R Z1336 u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4056 u27 27) u91 91),(R Z1336 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2850,(R u1 Z408 1)⟩,⟨(R u12 Z790 12),(R (R Z2086 u33 33) u42 42),Z3158,(R u12 Z790 12)⟩,⟨Z1128,Z2383,Z3689,Z1128⟩,⟨(R u85 Z1490 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4137,(R u85 Z1490 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
