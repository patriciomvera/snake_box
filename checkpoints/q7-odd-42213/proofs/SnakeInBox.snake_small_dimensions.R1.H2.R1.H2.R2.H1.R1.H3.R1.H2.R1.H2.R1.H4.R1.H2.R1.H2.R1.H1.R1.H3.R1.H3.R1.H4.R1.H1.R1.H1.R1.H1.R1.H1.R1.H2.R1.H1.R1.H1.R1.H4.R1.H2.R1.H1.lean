import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 69825498701903) (lf 3277117)) (node (lf 918828891648401540) (lf 8254873627) (lf 128108608659657) (lf 3252619)) (node (lf 10330320810210796666888) (lf 118211393167559) (lf 9372026984762366017710) (lf 15302156388)) (node (lf 1368227) (lf 62128917192721) (lf 1720444884026638398) (lf 131955757547606))) (node (node (lf 4630683653) (lf 62125695639569) (lf 14967038159) (lf 3293515)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 9150634525732254580904) (lf 3506559)) (node (lf 981886983818403986) (lf 1044949476249747652) (lf 1085498367919390896) (lf 125355600674856)) (node (lf 125905692565637) (lf 6107619411) (lf 3449251) (lf 15435915366))) (node (node (lf 11208302727) (lf 3557187603) (lf 15101313184) (lf 3473761)) (node (lf 29139004497941) (lf 1564847) (lf 68726792429613) (lf 13423018008)) (node (lf 14966595739) (lf 1679437) (lf 137454121795762) (lf 15772057652)) (node (lf 783718705347707014) (lf 1540282755446358086) (lf 3277083) (lf 139654083887216))) (node (node (lf 110511187370119) (lf 170428463464470) (lf 1044961022799544484) (lf 3178861)) (node (lf 1677910035) (lf 1728707) (lf 62129856897071) (lf 125354795368476)) (node (lf 15100813465) (lf 6375989319) (lf 68727732019261) (lf 16913031292)) (node (lf 7315267629) (lf 16846151899) (lf 3326251) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 140202833862875) (lf 3178821)) (node (lf 113809185431687) (lf 33539064504349) (lf 136904835915977) (lf 3375485)) (node (lf 1261025489527668744) (lf 118210990497927) (lf 1974385) (lf 16107044899)) (node (lf 29140078370853) (lf 132506252353743) (lf 140203706269886) (lf 125359358771296))) (node (node (lf 11074117765) (lf 11879702673) (lf 1843297) (lf 3424599)) (node (lf 10134659219) (lf 12684992669) (lf 1007723) (lf 98965710602256)) (node (lf 51129237020685) (lf 1044949476249747592) (lf 1007699) (lf 131952670539816)) (node (lf 1368103) (lf 1794259) (lf 3178761) (lf 138553901154406))) (node (node (lf 11208417415) (lf 12550824083) (lf 6913040483) (lf 3228003)) (node (lf 10268876947) (lf 17114325167) (lf 132507057823949) (lf 126454038577176)) (node (lf 999903581619536014) (lf 6241755205) (lf 8389615707) (lf 139650057355316)) (node (lf 1333091880732508196) (lf 12617996332616565440534) (lf 3227941) (lf 1333091880732508196))) (node (node (lf 110511187370117) (lf 1482905) (lf 1612349146651181126) (lf 3342703)) (node (lf 5838675991) (lf 13758963909) (lf 69826438291503) (lf 138548935098396)) (node (lf 88521223381137) (lf 14966989007) (lf 1711436586065690684) (lf 15436677222)) (node (lf 11879686285) (lf 53332555816989) (lf 3375413) (lf 11879686285)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 15101321431) (lf 3211591)) (node (lf 13892706439) (lf 68723570810909) (lf 132506789388489) (lf 3473789)) (node (lf 720660063086346376) (lf 127008023044231) (lf 1657386792662171696) (lf 16912449571)) (node (lf 55528088969221) (lf 114912724066449) (lf 3195139) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 53332555735073) (lf 3391835)) (node (lf 12013756563) (lf 139100905971885) (lf 2056427) (lf 131951059927056)) (node (lf 88521223397525) (lf 1695949) (lf 679987) (lf 12080144436)) (node (lf 6912548903) (lf 1720516) (lf 3277077) (lf 2031723))) (node (node (lf 1122313) (lf 33538661720085) (lf 1876069) (lf 3457381)) (node (lf 86321931657349) (lf 1548449) (lf 139104127590605) (lf 138548666662936)) (node (lf 53328528777233) (lf 15906513101) (lf 8255135803) (lf 14362894422)) (node (lf 8560081976655523119240) (lf 122060220711062) (lf 3424553) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 2039977) (lf 131407277777095) (lf 3457393)) (node (lf 118207768879251) (lf 125907571875973) (lf 132507192058063) (lf 12080930868)) (node (lf 15100813469) (lf 13893165199) (lf 139105000063164) (lf 2031816)) (node (lf 15906218149) (lf 68725987057693) (lf 3506485) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 140202699612375) (lf 3162443)) (node (lf 6493974569610265067656) (lf 12685107357) (lf 136905372803241) (lf 3383707)) (node (lf 10537361555) (lf 128106595147913) (lf 132507192107217) (lf 13087604776)) (node (lf 125905692598437) (lf 123709085524113) (lf 3293443) (lf 131956697071716))) (node (node (lf 2617434119) (lf 16174686377) (lf 1585320401457250336) (lf 3318163)) (node (lf 15944596496403) (lf 8523341871) (lf 62129722662957) (lf 10939990040)) (node (lf 846764701413228692) (lf 1695939) (lf 2056371) (lf 123157382692916)) (node (lf 88859811084653856798556166) (lf 1605780) (lf 3473689) (lf 17046683755))) (node (node (lf 9740061023700435124228) (lf 1387141674136010772) (lf 1603340847750348836) (lf 3424615)) (node (lf 12147990677) (lf 680003) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 1319069) (lf 1062963875027648652) (lf 17114816731) (lf 15436636262)) (node (lf 1053944579064430754) (lf 6241869907) (lf 3195179) (lf 1053944579064430754))) (node (node (lf 86321394720901) (lf 4228358203) (lf 1044962122311188646) (lf 3359091)) (node (lf 14429642899) (lf 1630279) (lf 132507191861423) (lf 14362001443)) (node (lf 319523) (lf 8781650092566125265038) (lf 2089087) (lf 125358687682646)) (node (lf 1433647) (lf 53332690034775) (lf 3424567) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 3154436111) (lf 69825364451415) (lf 3211583)) (node (lf 918828892453707908) (lf 12550824091) (lf 128108608659625) (lf 3449251)) (node (lf 1261025489527685140) (lf 127007486189767) (lf 8855513644349823500462) (lf 15435874339)) (node (lf 1466531) (lf 123709085573321) (lf 140204511707358) (lf 16644751446))) (node (node (lf 4630814725) (lf 11215841098488869093392) (lf 17114587351) (lf 3342667)) (node (lf 1204243) (lf 12685058221) (lf 893035) (lf 3539327)) (node (lf 1286173) (lf 936859236700815496) (lf 1085498367650955440) (lf 126455112319016)) (node (lf 125906229436549) (lf 5839151123) (lf 3514795) (lf 15772467302))) (node (node (lf 13355786375) (lf 483379) (lf 123709957996704) (lf 3490145)) (node (lf 29138736029701) (lf 17114325167) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 855771900466610318) (lf 5436448837) (lf 2040040) (lf 131953475846196)) (node (lf 1384489) (lf 1540282755446358038) (lf 3293467) (lf 16913465468))) (node (node (lf 110512261111943) (lf 170427658059798) (lf 1062975421309026468) (lf 3309933)) (node (lf 47830433718291) (lf 1859779) (lf 69826572574799) (lf 126454307012636)) (node (lf 1319057) (lf 7449731143) (lf 68727731888189) (lf 14362935382)) (node (lf 4094009381) (lf 14967070875) (lf 3457327) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 91277957943850287122137102) (lf 15101321435) (lf 3227973)) (node (lf 11745239183) (lf 68723570860085) (lf 136904835915945) (lf 3391869)) (node (lf 10268893333) (lf 127007083520135) (lf 62129856946257) (lf 16107462768)) (node (lf 55528357437477) (lf 123709085573265) (lf 1148555359906676926) (lf 126458870415456))) (node (node (lf 11074183301) (lf 16174686383) (lf 53332690051153) (lf 3473751)) (node (lf 10403094675) (lf 16980091053) (lf 1941739) (lf 13422952464)) (node (lf 51131384569877) (lf 1044949476249731208) (lf 1007667) (lf 16644374568)) (node (lf 3154452519) (lf 1728659) (lf 3227913) (lf 139653412798566))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 106993846205060452603936802) (lf 3375461)) (node (lf 99516339626131) (lf 1564849) (lf 139104396091597) (lf 10201423896)) (node (lf 999903581216882830) (lf 7315497029) (lf 8389615675) (lf 1638467)) (node (lf 1333088032240467976) (lf 122060220809414) (lf 3309863) (lf 1333088032240467976))) (node (node (lf 110512261111941) (lf 2039989) (lf 1612349146651181094) (lf 3375473)) (node (lf 5838659603) (lf 125907840344261) (lf 110620845065368920025317422) (lf 11274616867)) (node (lf 10805813401) (lf 16040730831) (lf 1711436586065559612) (lf 1638507)) (node (lf 15906250925) (lf 68725718605853) (lf 3391797) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 140202833862863) (lf 3227975)) (node (lf 13892968591) (lf 68723570745373) (lf 136904835899593) (lf 3506557)) (node (lf 1270046982634954770) (lf 8486430125394151096454) (lf 1657386792661942320) (lf 16912769148)) (node (lf 55528894341157) (lf 132506252353741) (lf 3227907) (lf 126459138850916))) (node (node (lf 1105927) (lf 11879686289) (lf 1585320401457348688) (lf 3178845)) (node (lf 14161240211) (lf 139100905906333) (lf 1941613) (lf 16644177936)) (node (lf 103914386186389) (lf 1679555) (lf 1666398938913718322) (lf 13087703092)) (node (lf 56627600613383) (lf 1720468) (lf 3375385) (lf 2031851))) (node (node (lf 22541666164743) (lf 1387141674136125476) (lf 1603340847750594628) (lf 3539301)) (node (lf 10537345173) (lf 104466222547104) (lf 139104127590573) (lf 139648178307096)) (node (lf 53328528744465) (lf 15906480325) (lf 17114833147) (lf 15301640259)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 3457321) (lf 10994736881380318609442))) (node (node (lf 110512261243017) (lf 2039961) (lf 128108608413863) (lf 3482023)) (node (lf 10268893319) (lf 15369609413) (lf 132507192058031) (lf 1597603)) (node (lf 15100813465) (lf 16040845519) (lf 16980590780) (lf 16913072252)) (node (lf 12684992653) (lf 12839366271999406604316) (lf 3522869) (lf 12684992653)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 14967070935) (lf 3195211)) (node (lf 7674566190327676371080) (lf 16980091067) (lf 132506789159081) (lf 3408255)) (node (lf 12550643867) (lf 128107132035269) (lf 132507057856689) (lf 13423149096)) (node (lf 125906229469349) (lf 132505178546321) (lf 3326211) (lf 16644866148))) (node (node (lf 4764917767) (lf 16174686353) (lf 1585320401323032608) (lf 3375457)) (node (lf 29138736029715) (lf 1432213954964701230) (lf 68727060930637) (lf 92369177608216)) (node (lf 846764701413228684) (lf 1794255) (lf 1859795) (lf 125356405981236)) (node (lf 127005338443943) (lf 1761367) (lf 3490073) (lf 17047576702))) (node (node (lf 84122371432583) (lf 12148056213) (lf 130307766132933) (lf 3457383)) (node (lf 12147925125) (lf 811075) (lf 1957999) (lf 13423050780)) (node (lf 15100813469) (lf 1695823) (lf 17114816699) (lf 16107724912)) (node (lf 1417261) (lf 8255135771) (lf 3244331) (lf 1417261))) (node (node (lf 95118293082253) (lf 4094124083) (lf 1071984270166769830) (lf 3391859)) (node (lf 14429642887) (lf 56630687948871) (lf 140203773452495) (lf 14362632278)) (node (lf 417827) (lf 1712209) (lf 1720444884832075870) (lf 126458199326806)) (node (lf 3288719399) (lf 69825498701915) (lf 3473719) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 7449468967) (lf 69825364418639) (lf 3277119)) (node (lf 9731956871) (lf 9224227824150620029082) (lf 136905372803303) (lf 3187075)) (node (lf 1261021641035644936) (lf 113812943986823) (lf 9372026984762365821102) (lf 15436374118)) (node (lf 1859747) (lf 132505178595529) (lf 140204511707326) (lf 138552827412566))) (node (node (lf 10000343173) (lf 11216124826914795126800) (lf 17114587343) (lf 3359063)) (node (lf 1543675923) (lf 12685058205) (lf 909419) (lf 85771570872336)) (node (lf 33537319477275) (lf 8560226109437932765320) (lf 1085497268139327664) (lf 11275165736)) (node (lf 6641602578041397330052) (lf 6107586579) (lf 3547567) (lf 131956831289446))) (node (node (lf 10134610055) (lf 417811) (lf 15101198496) (lf 3514795)) (node (lf 29139004465157) (lf 2089151) (lf 110016824868412175078228012) (lf 123155503644696)) (node (lf 999903581619568790) (lf 6241787981) (lf 2056315) (lf 16644472884)) (node (lf 26940786663461) (lf 1540278906820018198) (lf 3490077) (lf 17047683198))) (node (node (lf 84122371432581) (lf 170428463366166) (lf 1892455) (lf 3211631)) (node (lf 1677910023) (lf 1613893) (lf 69826572574767) (lf 131951865233436)) (node (lf 15100813457) (lf 7449862223) (lf 68726792364093) (lf 15034024032)) (node (lf 7315234853) (lf 1126021967331868826) (lf 3178801) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 123710025162959) (lf 3293509)) (node (lf 13892722831) (lf 33538661785629) (lf 128108608430249) (lf 3416479)) (node (lf 10805780629) (lf 127008023109831) (lf 62129856946225) (lf 2031651)) (node (lf 29139809902597) (lf 123709085556937) (lf 3162371) (lf 131956428636256))) (node (node (lf 13221666949) (lf 132503030849681) (lf 53332690051105) (lf 3490135)) (node (lf 12013707411) (lf 16980091037) (lf 1958123) (lf 117657408552976)) (node (lf 85837127663781805736280084) (lf 647245) (lf 811091) (lf 138549740404776)) (node (lf 56628003282983) (lf 14698602707) (lf 3457297) (lf 16107044971))) (node (node (lf 13356032135) (lf 1482805) (lf 15504023779) (lf 3391845)) (node (lf 10537312403) (lf 1564833) (lf 139104396091565) (lf 131951596797976)) (node (lf 1318945) (lf 7315628109) (lf 8523833435) (lf 1638595)) (node (lf 1333091880732508168) (lf 122060220809366) (lf 3375401) (lf 1333091880732508168))) (node (node (lf 92919001391241) (lf 16711590041) (lf 1612345298024710182) (lf 3408241)) (node (lf 5838659591) (lf 15369576645) (lf 110621361574202983892762670) (lf 11275624488)) (node (lf 10805813393) (lf 14966972615) (lf 1711436585126035516) (lf 1925320)) (node (lf 12684992677) (lf 68725987057741) (lf 3424565) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 15101321423) (lf 3293511)) (node (lf 82209907429036952849055752) (lf 11658900734477227884572) (lf 128108474212521) (lf 3539325)) (node (lf 1270064576834273307) (lf 8486466157489704943750) (lf 1657386792527724592) (lf 98967321215016)) (node (lf 55528894275589) (lf 123709085556881) (lf 3252619) (lf 15301697636))) (node (node (lf 1543577607) (lf 16174686381) (lf 1585320401457348640) (lf 3277149)) (node (lf 7748434236364146507923) (lf 1564735) (lf 68727060930661) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 1794253) (lf 2056419) (lf 13423247412)) (node (lf 6912598055) (lf 14094467220) (lf 3408153) (lf 16912449643))) (node (node (lf 22541666164741) (lf 1387141674136125460) (lf 1603340847750594596) (lf 3359079)) (node (lf 10268876933) (lf 565315) (lf 8855504637150434525356) (lf 10940022812)) (node (lf 10805813401) (lf 13758931085) (lf 16980599003) (lf 15302418532)) (node (lf 1532079) (lf 1794139) (lf 3522857) (lf 1532079))) (node (node (lf 6198790635083801870468) (lf 16711491737) (lf 1071984270166999238) (lf 3506545)) (node (lf 14429659287) (lf 15369543813) (lf 140203907735759) (lf 1638435)) (node (lf 15100813457) (lf 14966972559) (lf 139105000063164) (lf 17047289982)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3359031) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 62125695688745) (lf 17114587355) (lf 3244363)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 136904835670185) (lf 3441023)) (node (lf 14698127515) (lf 128106595131529) (lf 1085498367919587504) (lf 117659019165736)) (node (lf 125905424130181) (lf 8855378520966094717072) (lf 3350935) (lf 138553766936676))) (node (node (lf 4765048839) (lf 434227) (lf 15101313232) (lf 3408225)) (node (lf 29139004465171) (lf 1564859) (lf 68727060930605) (lf 98966247473176)) (node (lf 846763051944411276) (lf 1794243) (lf 1859763) (lf 126455917625396)) (node (lf 127004935774343) (lf 52232641470535) (lf 3522841) (lf 16644964464))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 1062977070778040516) (lf 3506535)) (node (lf 6641530511650192507012) (lf 1614019) (lf 69826572574823) (lf 117658213859356)) (node (lf 10805780625) (lf 5436465223) (lf 2072701) (lf 2031683)) (node (lf 3288703013) (lf 104576584825608357357961242) (lf 3260715) (lf 3288703013))) (node (node (lf 112710479126669) (lf 4094124059) (lf 1071983720075411622) (lf 3473779)) (node (lf 963853893275631750) (lf 56630687883271) (lf 140203773452463) (lf 15033720928)) (node (lf 811043) (lf 62128917192783) (lf 1720444884832075838) (lf 14362173526)) (node (lf 4228259887) (lf 53332690001999) (lf 3506487) (lf 4228259887))))) (node (node (node (node (lf 1597573) (lf 4228243471) (lf 123710025195735) (lf 3309887)) (node (lf 96216999387271) (lf 1548349) (lf 132506789404873) (lf 3219847)) (node (lf 1261025489527685128) (lf 127008023060679) (lf 9372022478413690945710) (lf 1925283)) (node (lf 1351717) (lf 114912858284177) (lf 140204511576254) (lf 139652339056726))) (node (node (lf 11074084997) (lf 11879702697) (lf 9371954918371161194702) (lf 3408215)) (node (lf 82814444134824463330082835) (lf 16980091061) (lf 876643) (lf 92368640737296)) (node (lf 33537319477269) (lf 1044945627757707400) (lf 1007715) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 1761491) (lf 3383707) (lf 16644882534))) (node (node (lf 13355835527) (lf 12550840499) (lf 1859683) (lf 3539297)) (node (lf 10182836931262867980292) (lf 17114325179) (lf 139104396091621) (lf 125354526933016)) (node (lf 999903581619568782) (lf 7315529805) (lf 8523849851) (lf 138550545711156)) (node (lf 26940786647049) (lf 1540282755446259734) (lf 3178789) (lf 26940786647049))) (node (node (lf 110510650499205) (lf 1482921) (lf 61029808136231) (lf 3285391)) (node (lf 47830433718279) (lf 1459208065340948484) (lf 69826438291535) (lf 16644276252)) (node (lf 1843361) (lf 14027448519) (lf 1711436586065690716) (lf 15302459492)) (node (lf 7315365933) (lf 68725987057755) (lf 3211569) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 140202833862871) (lf 3342661)) (node (lf 11745222791) (lf 68723570810925) (lf 136905372803301) (lf 3441021)) (node (lf 10268876937) (lf 118211393151111) (lf 1657386792662171728) (lf 2031779)) (node (lf 55528894308389) (lf 132505178579145) (lf 3187075) (lf 16644833376))) (node (node (lf 13221798021) (lf 11879686313) (lf 53332689952801) (lf 3539287)) (node (lf 14161191059) (lf 103915996946589) (lf 1925347) (lf 126453501706256)) (node (lf 85837127663781805736230924) (lf 12175328519692063703106) (lf 811059) (lf 139649252048936)) (node (lf 2751782919) (lf 14430134419) (lf 3490067) (lf 16108052592))) (node (node (lf 7305658333200028598407) (lf 33538661834789) (lf 8634112179769926238370) (lf 3424613)) (node (lf 12147925139) (lf 1548465) (lf 132507057627309) (lf 16644243480)) (node (lf 53328528777241) (lf 14027432133) (lf 8523833403) (lf 14362001475)) (node (lf 1333091880732491784) (lf 118211594469526) (lf 3408169) (lf 1333091880732491784))) (node (node (lf 110511187435657) (lf 1384601) (lf 1612349146650951718) (lf 3441009)) (node (lf 10268893331) (lf 13490495621) (lf 140203907735783) (lf 12080021539)) (node (lf 123705863938193) (lf 16040714439) (lf 16980590828) (lf 16107765872)) (node (lf 11611185293) (lf 53332555702301) (lf 3473717) (lf 11611185293)))) (node (node (node (lf 872488965) (lf 16040452239) (lf 17114603743) (lf 3342663)) (node (lf 97316511015053) (lf 12685107381) (lf 136905372803273) (lf 3359103)) (node (lf 1270064576834265106) (lf 128107132035271) (lf 132507192107241) (lf 11274838056)) (node (lf 88255274378863047984037892) (lf 132506252353737) (lf 3260675) (lf 15772450916))) (node (node (lf 4764803079) (lf 11879653521) (lf 12986944728738600452128) (lf 3342685)) (node (lf 1220629) (lf 8523341883) (lf 62129722662989) (lf 10200834072)) (node (lf 720662262378037388) (lf 1925325) (lf 2056403) (lf 117659824472116)) (node (lf 6912532487) (lf 14094467220) (lf 3424537) (lf 16913358972))) (node (node (lf 22541666230281) (lf 1387137825643986964) (lf 1603336999258325028) (lf 3408231)) (node (lf 10537312389) (lf 581699) (lf 9298240007368015970476) (lf 92369446043676)) (node (lf 10805813393) (lf 15906480269) (lf 16980598971) (lf 15435874371)) (node (lf 1532067) (lf 6376104027) (lf 3162411) (lf 1532067))) (node (node (lf 7379454317793297612932) (lf 136351522816152) (lf 1071984270166999206) (lf 3539313)) (node (lf 118207768879239) (lf 8412634141899923931268) (lf 140203907735727) (lf 1638563)) (node (lf 303139) (lf 16040714383) (lf 16980476092) (lf 123159664394326)) (node (lf 15906218125) (lf 1826911) (lf 3408183) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 62125695672361) (lf 140202699579599) (lf 3260747)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 8855486620552901755048) (lf 3473791)) (node (lf 12550627475) (lf 128107132035209) (lf 8892402629997261095088) (lf 123156577386536)) (node (lf 125906229502117) (lf 1728595) (lf 3416479) (lf 139653278580836))) (node (node (lf 10134560903) (lf 3959857203) (lf 123709957996704) (lf 3440993)) (node (lf 15944596496389) (lf 17114325179) (lf 68726792429645) (lf 10201096216)) (node (lf 846764701413179532) (lf 1053962173398220994) (lf 1728691) (lf 12080472116)) (node (lf 127005338427527) (lf 47834326425623) (lf 3244315) (lf 138554572243056))) (node (node (lf 110510650499207) (lf 170428463464486) (lf 1062977070778040484) (lf 3539303)) (node (lf 1237015) (lf 1630403) (lf 62129856897103) (lf 123155772080156)) (node (lf 1319065) (lf 7449747535) (lf 68727732019293) (lf 2031811)) (node (lf 4094042157) (lf 14967070931) (lf 3309867) (lf 4094042157))) (node (node (lf 112711552966797) (lf 8254906427) (lf 136904835916005) (lf 3539315)) (node (lf 1253401) (lf 12027736546106338197510) (lf 140203773255855) (lf 15301640227)) (node (lf 1351843) (lf 62128917192781) (lf 1720444884831944766) (lf 15772336214)) (node (lf 7449485359) (lf 69825498701911) (lf 3522871) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1e17d83fd0781 0x16de2db86830c7d 0x76231fc5470afd 0x15fa15fc2bf0586) (w 0x1a3432642c38a52 0xf1a3e4c66d0c9b 0x1f2e2d985a70c4a 0x18923e6c41f0795)) (q (w 0x1a642fa47cf8d32 0x9843e9c5b30fa3 0x1a2a3eac23d0206 0x1f6631e87d78d1a) (w 0x1f7621a87db8ace 0x97a3efc4bf07da 0x65c0e982b90356 0x163c2ca85c70bb6))) (q (q (w 0x171e000858d0b26 0xbda3f0c4dd0af9 0xec41d984c7005a 0x1f8e1d485550ade) (w 0xf0c3f2c7cf0b65 0x15fc29582608fcf 0x16842d1869d0bfa 0xcfa3f4c6290c5a)) (q (w 0xf0a3f5c4150816 0x14dc1d947ed8a62 0x9823f8c56f0fdf 0x154c2b747f3847a) (w 0x1fde07a83cc8feb 0x1a243fcc6990d2d 0x103418083d08ff7 0x1ffe17783b48ffb)))) (q (q (q (w 0x1f5c336480181b6 0x201628785671007 0x1d22403c0c104a9 0x762404c7470fea) (w 0x15ca405c2bd0582 0x59c3c7480d8aa6 0x2046343861a901f 0x9be139826f0e55)) (q (w 0x18ea409c2a71019 0x205e34b88158d32 0x19e429948198872 0x105c22046798b4e) (w 0x1a0c2f6481b82ce 0xe9c21183cc903b 0x208639b8749103f 0x108c411c2c50b0d))) (q (q (w 0x196c339862a904b 0x1b1c24986ce904f 0xbb419348298d82 0x20b624a845c9057) (w 0x190a40ac8150c49 0xa0408b46438c8a 0x17ac12b411787b6 0xc1c1e742818b3e)) (q (w 0x1aec13886ce87b7 0x10441e6482f84de 0x20ce294857a9063 0x15c241ac2e90761) (w 0xc241e848378aa6 0x20ee34c86889073 0x97a117c22f03b1 0xee2101c2070406))))) (q (q (q (q (w 0x17d412f420785d2 0x20fe1cb8444907b 0x15da420c6990cd5 0x168c2e24843898e) (w 0x1716346866c8b47 0xcbc2ef86390c41 0x33c009484583a6 0x21261848012908f)) (q (w 0x1782425c2a70ae5 0xeca2f0c1d30b3a 0x14bc22b484d874e 0x21462ab81d8909f) (w 0x4423fbc4230fed 0xd3c194485382aa 0x1a342f54855864e 0x1c3c3af801290af))) (q (q (w 0x216632285f08ebf 0xee242dc309079d 0x217e174885d819a 0x15da424c2df1091) (w 0x1a6432a48618966 0x74a432c64b10c7 0x210434b45df8bbe 0x1a5c16183c29083)) (q (w 0x4ba161c5a70c4a 0x17d4131412f87e2 0x1a5e2f486258b4e 0x95440ec81d0d1d) (w 0x3041f882910ad6 0x21a6211877490cf 0x15aa435c6830d1d 0x36c423486d903a)))) (q (q (q (w 0x21be1f8856a908f 0x10da438c06f0221 0xe9c1e6415182a2 0x17ac34685ce90e7) (w 0x21de176846090eb 0xa441f8886d04a5 0x21ee11e825490f3 0x168634785a10bda)) (q (w 0x13ac19788110cc9 0x18a634186288bdb 0x160a408c3c10d3a 0x1a0c2fc487d8aa6) (w 0x1a042c945f98d3a 0x135a43fc0010bb6 0x220622e846103e2 0x1742441c2b103b1))) (q (q (w 0x220a2e8c66f0d06 0x1f6c219429f853e 0x221625d83ed1107 0x10ec443c7d90ad5) (w 0x222e11e82529113 0xf02446c52708a9 0x4741f2488f87fe 0x224e268845c9123)) (q (w 0x76244ac23d04bd 0x115a150c2a10566 0x16742cd42b3831e 0x167632184328b37) (w 0x191431648978d42 0x72244cc5fd0c5b 0x1f6421d489b831e 0x221e44384348fb3)))))) (q (q (q (q (q (w 0x150a44ec8150869 0x156c0ec447388e6 0x226644c8262913f 0x2286074823d078e) (w 0x16f2451c7d70b69 0xe0421c45bd8b4a 0x16542c98000914b 0x16562d3883c8b27)) (q (w 0x836108820d05a5 0x1474291835109b1 0x169e02b81068423 0x17fa2eac5a50ba9) (w 0x46c09d45ff8b4a 0x16962d285f2907b 0x74a2f9c87f03a5 0x14bc12f45db8bb6))) (q (q (w 0x229e293845290ff 0x76230ec61d065d 0xa740ec4297852e 0x19cc33842af855e) (w 0x1454454c6410ce3 0x107444848ab8876 0x1a342da48ad8ab2 0x2c412548af8bd6)) (q (w 0x22c61c086aa8163 0x23e9c7d3020d 0x5122c6c58f0b1a 0x19cc2e9458f8232) (w 0x10d2459c5b90ba7 0x22641e248b5829e 0x227e258889e916f 0x161245cc0e5020d)))) (q (q (q (w 0x8f413148bb8aa6 0x22fe05b83b2917b 0x422460c2f508c1 0x46409c48c38186) (w 0x231e295856a918b 0x17ac34588c984aa 0x216412a459f8b3e 0x205421c45eb8b76)) (q (w 0xbd41dc4859878e 0x1c741ff872e9197 0x1a4c2f888c8919b 0x196032809a9193) (w 0x17d434cc6990b99 0x233e1d583b28beb 0x159a468c11d0271 0xa3c2b448d3896a))) (q (q (w 0x1e403248d5897a 0xa5e151829680cb 0x235e2bd88410a21 0x10fa46cc4e5043a) (w 0xb941dc48db8822 0x237e2ea81c891bb 0x95c470c52f08a9 0x148c1a8851c91c7)) (q (w 0x239e296846891cb 0x15ea474c08b013d 0x1a0c34e48eb89ba 0x21ae435864e91db) (w 0x1aaa090c3a90241 0xaa40ec48ef80ae 0x20ec32a42998532 0x112425a846b0ad2))))) (q (q (q (q (w 0x139c27488449077 0x211e16f884689cf 0x196428886830cdd 0x137441d466f88d6) (w 0x1f2428848f18a8e 0x23d6293846891e7 0x193a47bc38d0889 0x125c3d7464f8d06)) (q (w 0x12cc2b848f98eda 0x23b6476865891f7 0x1fae39987410fd5 0x110a32dc6730cb5) (w 0x1a6432a48fd8712 0x1a6625a85688cab 0xa12328c6730ca1 0x46c09c48ff8236))) (q (q (w 0x240e26385709203 0x1452482c04308f1 0x1112483c5671006 0x166c000490986a2) (w 0x242e20383d08b37 0x27a486c2210d65 0x136c2c2490f810a 0x244e224846a9223)) (q (w 0x171634585c50a21 0x1612345c08d06f1 0x8843554915913e 0x1a0c32c49178ede) (w 0xaac14d81d88cb3 0x246622d856e8d07 0x227a48dc5470af9 0x24762c4858709ee)))) (q (q (q (w 0x161a48fc53508c5 0x248644f81d9058e 0x141a125c1830495 0xb7c18a4507895a) (w 0x140e2568502862b 0xc4a280c4ad0a01 0xb8c227431385be 0xbde16e82f6889f)) (q (w 0x14120e0c1810381 0x12ac26a4505895a 0x135e25584d689ab 0x69a26cc4ab09b1) (w 0x5fc0d241a782fe 0x2c614180b0834b 0x130a141c4a30989 0x5e40dc44c38946))) (q (q (w 0xbfe16b82fe8373 0x13b2173c2d505cd 0x129427544c5894a 0x112e253844a89d7) (w 0x1920cbc177032d 0xcf43f1406582d2 0x129e25284e682d3 0x2273c1770b8d)) (q (w 0x164400044ed8b32 0x62cb80008b23 0x74a053c5af014d 0x17640e945978bae) (w 0x74e2ee81d28b33 0xcba105c5e30415 0x186c19745af8c32 0x175e30f832e8b8f))))))) (q (q (q (q (q (q (w 0xcba2ecc621065d 0x18c41ee432f8c46 0x112e324844a87bb 0x14ca2eec67b0a65) (w 0x19f429945e38cfe 0xf7634683dc8a67 0x16b22eec68d0bb9 0x19cc10545ad8ce6)) (q (w 0x16ee32285ba8417 0x165a053c645014d 0x1a142d745978d0a 0x164634385908b5f) (w 0x171a2ccc6870b31 0x1a042d545c78d0e 0x172634085c88b57 0x184a305c6810c15))) (q (q (w 0x1a0422546138d02 0x633380008897 0x175a0e9c66703a5 0x18e42e145d78cce) (w 0x183631c860c8b87 0x13b230ac6390c29 0x18e42ec44ed8c72 0xce619c80128bb3)) (q (w 0x4a170c2e10025 0xb7c00942dd85ba 0xb8e171801285bf 0x4a199c3330025) (w 0x1c64009433d867a 0x186e3aa80128c33 0x4a30fc74d0025 0x1d6c00946218ec2)))) (q (q (q (w 0x18c63a880128c47 0x4a31cc7590025 0x4419f40138e66 0x1916379833e8023) (w 0xcfa003c007067d 0x1c1c322400d801a 0x113e0c2844e867f 0xb8a058c1830161)) (q (w 0x5f42254183830a 0x112e376861885c7 0x187a30cc7010c35 0x1c4c310461b8dee) (w 0x188638586228c3f 0x18e2311c6fb0c61 0x1bc400946318e0a 0x5a619a81688027))) (q (q (w 0x116231cc18f11c5 0x213c1294645831e 0x8fc2f94649831e 0x96412a818d0482) (w 0x215c32686488ccf 0x34008875e8c93 0x1152339c7b3000e 0x2384129467b8c9a)) (q (w 0x1a5434785a50c9e 0x19f60c784b50ad2 0x19fe35185ff04c1 0x13540fac1f50ae5) (w 0xee41a985370d03 0x1cf2342c7f10766 0x15ba343c74309ba 0x174428a46818d02))))) (q (q (q (q (w 0x15c1c081cf0ba3 0x194422a468d8442 0x19f412985270bde 0x282379c4b5031e) (w 0x14ac37947058722 0x149c2b3467d8cfa 0x1bce32687d708aa 0x15dc2b981eb10a1)) (q (w 0x1c1e2a9858683d7 0x1c66119822903b1 0x11aa399c0e10b25 0x1d3622484dd0362) (w 0x1d461be837f065d 0xf3a3aac4b70a1d 0x2fc08447598a6e 0x1d860d889128eb7))) (q (q (w 0x7223f1c24711fd 0x19da427c17902ee 0x3e405a48518b7a 0x17c3af48e3875e) (w 0x198c141492380ce 0x205c21a42838bb2 0x24962ab85728cc7 0x108c493c2c50e0d)) (q (w 0x16c600085b09253 0x114c22a819105cd 0x24b60d8846c9257 0x1f32497c2c50b11) (w 0x36c1d947cd8602 0x108420d867281b7 0x13b2499c3cd1263 0x36c16f49358172)))) (q (q (q (w 0xf2c1e6830901f2 0xe9c41a89310e1e 0x112426e846881b7 0x24e60d78262926f) (w 0x24ee03c80670141 0xb4a487c05f121d 0x1ec04c493d858a 0x71c084493f810a)) (q (w 0x5f422a86fe9283 0x394399494382ee 0x20e607d88388e67 0x36e3c180db0ee1) (w 0x114a4a2c80d0f89 0x151c34c4947896a 0xaec0e986049293 0xad4169494b84f2))) (q (q (w 0x216e07d885a929b 0x1d7a4a7c54b0ad5 0x1d7a4a8c93b121e 0x24f24a9c0f901f6) (w 0x165c2f2495582b2 0xc1c1e54225844a 0xb9c2cd860e8bcb 0x256616a802112af)) (q (w 0x24f24adc1fd04bd 0x16c4063495d82c6 0xee01d846c818f 0x16c60ff81fb1225) (w 0xd861b0836508d1 0xb9a01dc0390075 0x112422943658686 0x2586266880a92bf)))))) (q (q (q (q (q (w 0x12a625484a50af5 0x1d824b1c4ef0b11 0x15a24b2c58909b6 0x15a24b3c4c103be) (w 0xbc16e4969914e 0x1304446896692d7 0x22e602988b8911b 0x18624b3c01f0395)) (q (w 0x25b60038011001a 0x25be0c88055039d 0x7321edc3a707b5 0x73a4b8c5b90ba6) (w 0x25aa4b9c1091166 0x153c2be496b82fe 0xac4266883692eb 0x25e600882de92ef))) (q (q (w 0x56448e823505a5 0x19a4275497b858a 0xb4c4b0852492fb 0x1c006862292c3) (w 0x2542311c77f0022 0xe9c1e9477f82ae 0x254c49883d092a3 0x260632a81cc92ff)) (q (w 0x8d411582bf1229 0x260e29b83b0922b 0x114a3e9c7d304c9 0x12fc1a1856710d6) (w 0xe6c0b1896090d7 0xd8c23649618476 0x26160d884490ec2 0x245424384ef11c9)))) (q (q (q (w 0xe9c2f248e589de 0x245618083ca8bcb 0x261e1c2838f0ce5 0x15c24c4c3a71069) (w 0x198c31f498b8aae 0x25ae006896a8cc7 0x197a4c6c00705ed 0xb2448e498f8bfe)) (q (w 0x16562ca85cc9323 0x11b24c9c4850a85 0x260622481b11302 0x22ce0e688b3020d) (w 0x7624cac4b50a29 0x10e211ac2350456 0x266608489978b6e 0x3ec4cdc311079d))) (q (q (w 0x36e13580da933b 0x25e6180830912f1 0x1ebc008800d0c41 0x26861d38800933f) (w 0x268e18084210795 0x11e423a82130381 0x260611089808383 0xed2227c4af089d)) (q (w 0x85428140cf819e 0x23ee14388fa934b 0x115448981c50a21 0xebc17049a78ce2) (w 0x10d440b857a875f 0x26a62a3857a902f 0x1fd24d5c07d027d 0xd4c17b49ad8996))))) (q (q (q (q (w 0xd861b08438935f 0x1ccc4d8c1b704c5 0x26ce2ef85db09da 0xd841af835d08d1) (w 0x11d4239847686bf 0x11c41b7831286c3 0x26d61c1844288e7 0x151c40249b7882a)) (q (w 0x151c46b480589ba 0xdb418a48d789ba 0x26ee263856e9373 0x2412418c0f51061) (w 0x14a41e149058082 0x10d440a83c2937b 0xdbc2388502902b 0x11c603082e086df))) (q (q (w 0xf3c1e6836d0625 0x160626e8580937f 0x221c4e0c5291029 0x1f663ec856c9387) (w 0xd824e2c2ad1019 0x15ea1b0c47f089a 0x11244a349c789c6 0x209e413846c928f)) (q (w 0x23ac420c8410a1d 0xe9c1d849c989ba 0x273617683b09397 0x11524e7c8ed0af9) (w 0xe8440a49d18892 0x27561f383f913a7 0xeca4ebc0e90789 0x11024ecc3b1005a)))) (q (q (q (w 0x30408149db82e6 0xd8626d836093bb 0x5224efc4f70b11 0xee24f0c589042e) (w 0x11d24f1c0d705de 0x24c0a449e58606 0x1fde1d387f68127 0x279e16d82d50565)) (q (w 0x15da4f4c1f10349 0xb5c49649eb855a 0xab42b949ed85b6 0x27c617683b493df) (w 0x1622049c4150125 0x15c227ac4f5084a 0x27ce26985530556 0x194a46fc8df0ca5))) (q (q (w 0x124c2a149f58b4a 0xf341b683ce93ef 0x21c60ae887093f3 0x150a4fdc4970a85) (w 0x9cc3ae49fd8912 0x17bc328845693ff 0x1d5c4f687169403 0x281620f83cc9407)) (q (w 0x150a418c3a71061 0x2dc4264a0788fe 0x282e1d383ca9413 0x28361e5804b0799) (w 0xf42507c35309a9 0x2832187c0fb061e 0xeb40064a11874e 0x21541e783d106d2)))))))) (q (q (q (q (q (q (q (w 0x215602080490652 0x11021e9c0fb07a5 0x1f242874a1382b6 0x105421e47c988a6) (w 0x116e22d8542942b 0xbda3f8c7f10772 0x150a50bc4c70996 0x26942c34a198932)) (q (w 0xb5c4eb45838b06 0x54c45249a585b2 0x286e06983b2914b 0x283250ec3850655) (w 0x24242bb4a0d8a6e 0x287e20888389213 0x262a510c2ed0771 0xeac4f8498b898e))) (q (q (w 0xda41b585889447 0xec429b856e944b 0x28a61a78351144f 0x1112515c1610889) (w 0x5c42224a2d82ce 0x12742448a02945f 0x36a501c65b0e96 0x1cc413686bf134a)) (q (w 0x27b432b864d13ce 0x124c38b87570ea6 0x280c315849d0912 0x11e23a9c5430e96) (w 0x122418381c110aa 0x21324d2c44d10ab 0x1d4c3ae49e781a6 0x27b617683208ea7)))) (q (q (q (w 0xf2a501c3030651 0xbb44e54a318626 0xeb61d683cc9467 0x14ec23089e908b9) (w 0x28d60648a2293d3 0x28de2ba84b30a29 0xa120f7c1ef0349 0x19c1914285823e)) (q (w 0x28ee3f682629473 0xeba3f1c2c70fc5 0xebe1e883cd0622 0x2112117c227045d) (w 0x69251ec2b70572 0x117c22e81ed005e 0x131c421856f0a6a 0x1a2e1c3868a805f))) (q (q (w 0x3251fc547102d 0x982520c383071a 0x1f3c3e880e90fda 0x1ebc003899e9487) (w 0x214e07988528f5f 0x21be2a3829110dd 0x8ba4cfc28f0ad5 0x14d40ac82d311fe)) (q (w 0x24e40cb422f8a7a 0x176c27685c901da 0x7942b641978bbe 0x85c1bb85028b93) (w 0xa3c2e4825286ef 0x11522e4c7d710ae 0x108c2c44a45896a 0x20ce41983c2948f))))) (q (q (q (q (w 0x422524c4570dfd 0x3a41314a4b80ae 0x13be27788ba949b 0x15f2527c26b0e19) (w 0x19ec2e74a518bf2 0x5ec0bc8a4c8cf7 0x151c1ff857a82f3 0x294e2ff8262949b)) (q (w 0x292252ac2730e19 0x5dc1da89f105ca 0x9c43754a4982fa 0x2dc52486f48dd7) (w 0x5ec2ee839f04ae 0x293c377817d02ee 0x1bd2524c64d10ae 0x15844a18a578926))) (q (q (w 0x1bbc0bb817b04a6 0x215c3268543149e 0x5e22b0ca490e1a 0x1ada2b0c5610bee) (w 0x21822b0c56114aa 0x7dc26a4861850e 0xa1c12944d586ae 0x292629b83b69287)) (q (w 0x94a46ec0b711b9 0x215c326845510c2 0x9cc35b81790bee 0x1bbc0be817702f6) (w 0x5e62b08711149e 0x150c0bc8a570dfd 0x5f61b4844482f3 0x1c322b0c34507e9)))) (q (q (q (w 0x125c37a417982f2 0x282437c46b78a86 0x5dc0bd825702f2 0x1d820bcca4f0dde) (w 0x1bfc38189d10a1a 0x5dc2a184930912 0x213c37a86b70e12 0x19442e985e910c6)) (q (w 0x5de37581790bde 0x5e626583930a49 0x23aa0bdc5a51285 0x5dc386450d91da) (w 0x1ade4ff86be82ef 0x257216dc2db05c5 0xe9c50242e38476 0xa0e25182828d7f))) (q (q (w 0x2232375c34510d5 0x61411746ef83ba 0xcde19b88e4845f 0x8ba017c48f005d) (w 0x1c4359422f895e 0x18c3af40718e56 0x112415944af8e56 0x5dc05f89348567)) (q (w 0x1be6008896a8deb 0x17ca37fc8ef0d81 0x7f413c80a50076 0x98c0e4825704a6) (w 0x17fc2ea85a5112a 0x17ce0bb81b1047a 0x17cc0e481df04a5 0x6c411e85d50b4a)))))) (q (q (q (q (q (w 0x8242ca81c88be7 0x16563b081b10b62 0x8401d80a509d9 0x1f4412b845704c6) (w 0x173c2e688570c9a 0x63c2248753047a 0x95a010c1770362 0x8f42d285f30032)) (q (w 0xd2c17345b18ea6 0x194c22b8455003a 0x183401081cb0b62 0x165422481b10bbe) (w 0x1d84252818f047a 0xe942f1402182ee 0x182c17343a58aa2 0x16561a585518c3a))) (q (q (w 0x842ca83a512ad 0x115c22a834b03c2 0x26143a985b10ca6 0xdc0e48761094a) (w 0x11240d8846d0396 0x65412b434b82ee 0x6cc02981ca874b 0x16561a985768367)) (q (w 0x16c63e887cf1475 0x95a2f1c3990889 0x9ec12f45f39402 0x21fc235470384f2) (w 0x1c360ff81fd0e13 0x15da388c79712d9 0x2562158c4cd0562 0x5dc0848107014a)))) (q (q (q (w 0x213e07183c2814b 0x21ae075824504c5 0x19ca262c2050989 0x162a43fc425083a) (w 0x12d4402488d89fa 0x24d61c0876e91cb 0x271a0bec17d0881 0x193431c49438a52)) (q (w 0x206640c88ea92af 0x15ea4aec2ef1471 0xbfa4b5c54d0806 0x101442246178c2e) (w 0x1a4b6c1770806 0xeda1c5c3950716 0xd1421a49858a76 0x5dc25349c78872))) (q (q (w 0x199e0bb8666894f 0x22c6c1770b19 0x5dc2c8400182ee 0x166e0bb859a8b23) (w 0x13b22c9c1770b25 0x5dc2ef44ed82ee 0x17860bb85e08bbf 0x165a2edc1770bb5)) (q (w 0x5dc2cc459782ee 0x74e0bb81d28b33 0x892422c1771089 0x5dc4ac422582ee) (w 0x31e0bb80c692b3 0x1cca4a5c1771295 0x5dc4d9473382ee 0x27fe0bb8a3c9367))))) (q (q (q (q (w 0x6e20bbc177032d 0x18d20cbc4ed0b96 0x15862b086358bae 0x1c72500c4ed0bbd) (w 0x16a2502c779031e 0xcba2d4c0590b1a 0x14bc2354a098b36 0x28e62ff886304c6)) (q (w 0x13a415c8a511129 0x50409f4a3d836a 0x63c12b413d827a 0x482527c23d0283) (w 0x18cc1f940b38166 0xfe430e41218b5e 0x3541dc463387fa 0xb143dd42ef85de))) (q (q (w 0x8f4074826094a3 0x12ac258857094ab 0x11dc02684748957 0x187430982fe88ef) (w 0xf4e18883d28c27 0x15f252bc1b11129 0x151c3f044a7894e 0x28441d38a308fc3)) (q (w 0x296625e88449463 0x822cec59d0ce9 0x295c12982b703ce 0x218c3e88857047a) (w 0x173c32684550b9a 0x115233ac449031e 0x19d40e448df91be 0x73c43a825294b7)))) (q (q (q (w 0x16c252ec18f047a 0x3a41e34a5f81d2 0x298e02b81cc94c3 0x144230bc59b0c2d) (w 0xe8c2ee4a65896a 0xb6e16d85dc94cf 0xb7a534c0eb0785 0x2762016c02d0156)) (q (w 0x79c22a4a6b874e 0x8244224a6d83c6 0x6c40c78a5a94df 0x29c6270884494b7) (w 0x195644d86551225 0x63c4e888650041 0x12d433e828f0516 0x29ce17b83b090cb))) (q (q (w 0x12c43dd8a510b09 0x71423544ad895a 0x716326865913a2 0x1a44431864f134d) (w 0x12c622486890d1e 0x21123ddc3ff0865 0x19fa25cc4b9096e 0x23aa33fc7e90fda)) (q (w 0x63c12947e99022 0x204647c85428fdb 0x150c3d184890ed9 0x197c0bd84aa8f47) (w 0x12b4432874d0f6e 0x9c4393818f047a 0x20443d1826b0e82 0x1e5c249876c82f7))))))) (q (q (q (q (q (q (w 0xc4a0bdc54302f6 0x63c52244ab808e 0x1ccc2ed44ad8892 0x1d0601581a48e4f) (w 0x29823b6c28704a9 0x8fc129479787fe 0x1ede06182e68f47 0x10fa330c5970cc1)) (q (w 0x6bc2c943998732 0xf9c3a848118bb6 0x166a47cc4350872 0x164a4d3c0e301ce) (w 0xa2c2b44a4580aa 0x29864228a518a96 0x22d253ac54711d5 0x5ec3d948b587e2))) (q (q (w 0x1ece06b88ca82f7 0x23ac53bc52708d5 0x8242354a7989ba 0x39c0824a7b8402) (w 0x3b42cd4a7d80a6 0x166c17e83c494ff 0x15c0e74a81934e 0x2a1601e81ca9507)) (q (w 0x50a543c6030575 0x74c3004a898236 0xaa448e41d3852a 0x644b3429592f6) (w 0xd741b1850e8c03 0x8f40c484e686bb 0x21402744e7831e 0x153c13c857e923b)))) (q (q (q (w 0x87c10e85da92cf 0x1e8e14587a292f7 0x97e12f827f0cf1 0x2a1213fc52b0acd) (w 0xd40e54679806e 0xd633c83c50072 0xe6231802903dd 0x7be0c4828d04b1)) (q (w 0x11ba33cc0eb014d 0x7f444a446f8362 0x2a3629a845c9517 0x76215fc17b057d) (w 0x5ec40541d982f6 0x8460bd82109017 0xaba150c17b0541 0x5ec44042af82f6))) (q (q (w 0xa5e0bd82969103 0x1a0a14cc17b0531 0x5ec14f468382f6 0x24860bd8920853f) (w 0x7aa003c17b000d 0x5ec38c41eb82f6 0x360bd800c8e33 0x2582008c17b0021)) (q (w 0x5ec4c6496182f6 0x8d60bd8234931b 0x21524bcc17b12f1 0x5ec4d2485582f6) (w 0x29060bd8a40934b 0x1be21c5c17b0715 0x90c12f417b82f6 0x57c0b386c484bf))))) (q (q (q (q (w 0x2a3e00380128df3 0x290400380110c3d 0x1a9230fc38d0706 0x2a3a352c16302b2) (w 0x112a547c011001a 0x277a548c0070022 0x14ac12949df8592 0x278254ac56b1527)) (q (w 0xb2444649e18592 0x27864f08920911b 0x26222cc4b508b1 0x1f3c3e34a978116) (w 0x2a6e1a883249533 0x2a421eec54907b9 0x13842894a91801a 0x6e610081b8953b))) (q (q (w 0x94a022c0450289 0x131c54641e583ca 0x141e1c28506951b 0x29e254fc23505a5) (w 0x18ac316865b0d42 0x15ec1b0873c9543 0x200c34c436191d6 0x3f601f80fc9547)) (q (w 0x2a9607780f30ebd 0x1f8e0ec889f0fc5 0x40a413c82713ad 0x1054339489f81d2) (w 0x13e627c8520954f 0x24fa554c09f0d65 0x137447a493f80ba 0x134e26981d89557)))) (q (q (q (w 0x18ca453c8a711a5 0x27fc2534aad8b26 0x24fe118893e894f 0xff41be82fb10b1) (w 0x13840da846a90b3 0x296625d8a58955f 0x15f2558c2ad0db1 0x11ec3d34ab3840a)) (q (w 0x2ade27f858a956b 0x842490c9911241 0x13de14c82a909ee 0xc524c8c3f71045) (w 0x2ae6193832b06ce 0x40a55dc4db08f5 0x273c4894abd915e 0x273e27188449227))) (q (q (w 0x98c55fc2011295 0x130a561ca551583 0xe0421d44c38cc2 0xe4c222466182a6) (w 0x2b1e1c78524958b 0x284a564c1670881 0x47409b4acb882e 0x2afe1478abe959b)) (q (w 0x282617e82fb1411 0x27a55dc2f91575 0xbf445b4acf811a 0x89c0f54ad1836e) (w 0x16fe2c985be844f 0x9e40f1c1e303a5 0x2b562d9810295a7 0x22a628788a90871)))))) (q (q (q (q (q (w 0x139a56bc8630695 0x22641e144e7831a 0x2b460768ad09133 0x19ba014c0290269) (w 0x2b5a56cc2d30436 0x1154329864b0baa 0x2b5e11e8449031e 0x97a4f9c9f3057d)) (q (w 0xdcc383425f8fa2 0x169a1b9c5530b0a 0x8a40f545a782a6 0x54c52541eb85a6) (w 0x23dc3f584409497 0x218431c47eb82ce 0x13c423d4adb84b2 0x2b7e273825695bb))) (q (q (w 0x692570c8af0209 0x13c42914ae383da 0x2b9e04781d895cb 0x2ba607681af1131) (w 0x1182575c0610ebd 0x1492178c2f10346 0x8d4175817b070a 0x14d422f845d0aaa)) (q (w 0x5ee26389031316 0x29e227ec4fd1175 0x13f24c5c8630ff2 0xaae34182ab057e) (w 0x2a7a0bdc49102f5 0x89c16944fd9016 0x2bb64578258844f 0x224a56ec30315b9)))) (q (q (q (w 0xe14572489385d6 0x2bbe26681d895cb 0x1dc2163c2c703b1 0x23a2578c485090e) (w 0x1fc339422d845a 0x1fe09c813f023a 0x2792474c06915d5 0x6a455d49e589e2)) (q (w 0x23ce47989d09577 0xd250ac3831429 0x273a01ac5cf0c4e 0x155c26949cf89ca) (w 0x2bae268856e89a7 0x2bce52b85f90b01 0x1a0257ac053020d 0x134c2bb4af786a2))) (q (q (w 0x15ba150c2a10ae6 0x7b423144d395ee 0x29c626f8a7083db 0xbac1c8807d06b1) (w 0x6241294af789a2 0x2b762438adc95f3 0x236a57dc34912b1 0x121c4f24afd82b6)) (q (w 0x185e16b861693cb 0x1f8a33cc2450cf1 0xb5c30947e3855e 0x29662518a588c27) (w 0x282225cc4a30971 0x12945384a0985ae 0x1c360da870c94e3 0xd2a14ac2c50529))))) (q (q (q (q (w 0xe8c33c434b831e 0x24fe0ab893e8cf3 0x2bba27bc2ad09ed 0x2bbe2b985770aae) (w 0x2bfe43185d30695 0xca2553c40b154d 0x137430b4b0180c2 0x263c236461789c6)) (q (w 0x109427d868a9607 0x189631285b289f7 0x95a345c11d0289 0x14bc45b4b05831a) (w 0x722413c0e9104e 0x2ada2fac2630bea 0x110255bc4250592 0x24940ec4b078816))) (q (q (w 0x14d42b9429f853e 0x2c262a18770924b 0x63c42b864d15b5 0x1f9e3f3810295b7) (w 0x9040718abd04ad 0xe8c07187e6957b 0x1f2e3e581028fcf 0x255a585c3d90781)) (q (w 0xe8c30b495790ae 0x2c361e383c31066 0x5f45148b070e21 0x2c1c5484711888a) (w 0x2c3e222817d1452 0x1c6a588c5550d01 0x2c563958b1393fa 0x233a015c02b0771)))) (q (q (q (w 0x16dc08148cf819a 0x203258bc4390b6f 0xac46042ab8556 0x2a9c220402b85ea) (w 0x2c663c7880f11ee 0x7d62a981f50fe9 0xe62537c36314dd 0x35c09f415b82b6)) (q (w 0x2340a4439980f2 0x113424088769637 0x5241b4809e963b 0x20d43394b1f811a) (w 0x177a590c5370aaa 0xbda591c289051a 0x7422b4b25869e 0x2ca611f8254964f))) (q (q (w 0x20ca0cbc3a3032d 0x1e5c2d88abb9576 0x231606688c49657 0x65a596c0cd0ebd) (w 0x290c2d883c30572 0x65e07487530f9e 0x3a43e787f91655 0x1a8c2bf4b2b87fe)) (q (w 0x2c643b84b2f8bfe 0x2cce21482711663 0x1d7c49f880b044d 0x1acc1568399118a) (w 0x5340a781530dce 0x1e3c38780e90206 0xe940cb42279666 0x1e5c241803d0f36))))))))) (q (q (q (q (q (q (q (q (w 0x215c3e78b2b0b62 0xffc11385b50b66 0x70c07484650f1e 0x1f12113cb33047a) (w 0x9c438782270556 0x89c1388744844f 0xf0c1d18ade844f 0x6bc3a983ff056e)) (q (w 0x9da241c23d04c6 0x59c587493f844e 0x2b6c0b3871095bf 0x16d449f8adf140e) (w 0x1a6c5864711844e 0x2b6c3ba83f70c4e 0x1d9c3b782ab0882 0x29f402a847f090a))) (q (q (w 0x53458a86f71612 0x3a438881050206 0x1c4649f89fd044e 0x120e1ff84a90905) (w 0x26253ec9fd0ec9 0x186c405808503ee 0x23140f583990596 0x23bc36d82ad13d6)) (q (w 0x53c02889fd0dee 0x3a40828103029a 0x1fe42418a4291df 0x16cc42b87d10f9e) (w 0x3a41ff88ef0b6a 0x1bdc15587748907 0x2c4c53e848313fa 0x89e388893f044e)))) (q (q (q (w 0x1d14155c9fd0e69 0xf41e34227844e 0x1bde11386ce8907 0x1bdc388c9fd0d81) (w 0x4416e4227844e 0xbd4179833f001a 0x4417083b68def 0xcfc0068007131a)) (q (w 0xb5c16c83c091df 0xab43f7857285af 0x2bd23f7c6e705b3 0x6240bb493f81ce) (w 0x3043f74177831e 0x65a3f7c227016e 0x1f3c07485b10906 0x120e3f78744832f))) (q (q (w 0x120c3f7ca070d09 0x120c4c98227016e 0x2dc4c987ee8907 0x1d4c11e81768fdf) (w 0x26361d083c282ef 0xe8c5344a7d8806 0x2b6e24186ce94d3 0x89e56d87ef044d)) (q (w 0x1fbe15c81ab1129 0x26a56dc3ef1089 0x21c04c4adf810a 0xd3c1b5800c810f) (w 0x3b6076893895eb 0x24e617082dd0761 0x340038011067e 0x5f40b483931613))))) (q (q (q (q (w 0x584586c83f088a 0x192446e825882c3 0x23762f0897c8c93 0x15dc2ab84cd09f9) (w 0x31427644cd8ae6 0x1fb205ecb23017a 0x6fc23d44fd847a 0x25f62598ad6837f)) (q (w 0xec2369c2730da5 0x13443fa4b0f8752 0x6c431281029627 0xd2a58ac0e9047a) (w 0x174c32d8141018a 0x8f42fb85fb10ae 0x40c457887a9667 0x2cde172895e966b))) (q (q (w 0x53c06085eb0205 0x9da2f5c23d01d2 0x5642664277849a 0x3040a78b14899b) (w 0x2ce607485a6962b 0x3417080dd076d 0x1bdc19f8011000e 0x2b41254b3b89a2)) (q (w 0xec2125c541076e 0x2cf62b789d9135e 0x50259fcb3314ad 0x194c2ea85a50c02) (w 0x8f40c78ad713a2 0x123c2a146018362 0x180447d87ec95af 0x2bb408448fb847a)))) (q (q (q (w 0x2b562d88ad495db 0x22dc131852d1605 0xee2413c8270a62 0x154c3fa868106a6) (w 0x2c0e00880dc916f 0x2c0a5a0c2e50c89 0x5a41c988ef000e 0xb4441f844502fa)) (q (w 0xeda0b0c161055a 0x13e21c9c4630e82 0xede14d8683046a 0x2bba27cc42513bd) (w 0xab426647418d06 0x23be16284f4899b 0x29ca4efc0e91669 0x3a44134a7393b2))) (q (q (w 0x21a577c1b1104f 0x5f202dc33d00b6 0x2a406e408782e6 0x2c0e1c6843c867b) (w 0x132c5a1c53714e5 0x5860b085770ae6 0x134c5a2c2d10889 0x2d142ca4b478ae6)) (q (w 0x14dc53983b11452 0x1cd20b0c161168e 0x2d0a539c71b0c02 0x2c3a5a1c4d31452) (w 0x289a48cc5551232 0xb82513c6f71676 0x2bac0068b3b867e 0xec446787b30a6e)))))) (q (q (q (q (q (w 0xa7a513c6f7144e 0x11c0a4429f8562 0x13d427c82c68563 0x13d61f7843a858f) (w 0xecc08883ab08e1 0x3bc16e44f985de 0xbbc27c83b901e6 0x2b92079c0d301df)) (q (w 0x53c44f44f9890e 0x2ac61538ab0913f 0x25324c1c9830ae5 0x6c44c5494d8436) (w 0x13d61bf84f495cb 0x55c49d890f0895 0xfd631a83f495d7 0x29fa31ac055134d))) (q (q (w 0x1d6a16bc2d714d2 0x154461475b80aa 0x1ee625487b894ff 0x13ae2bd820909d5) (w 0x2a425a2c0d30771 0x9525a4c391070e 0x5540794b4b9646 0x10d41f4875081e7)) (q (w 0x13744b54b4d8872 0x1cc24a832a969f 0x3a44ee407385da 0x30c05d859a93bb) (w 0x2b3e1c38ace96a3 0xc922e5c6150b95 0x27425a9c49505da 0x654593424f849e)))) (q (q (q (w 0x125443b4b279186 0x2d5e00382e096ab 0x27a20f6c1ed0725 0xea4456439381aa) (w 0xcac0218320915b 0x2d6e0b3883e96b3 0x2d7607382fd078d 0x2a0a1d1c3a3109d)) (q (w 0x75414f484f8442 0x9cc3b841d583ae 0x50405e87ec83af 0x1da453987669507) (w 0x2c544f586da94e7 0x1d9453986c10966 0x1cd40eb871b0ed2 0x75e3b8826b02c2))) (q (q (w 0x89a539c59b1699 0x9cc0eb877104d6 0xadc2bf41d78ee2 0xa44443454f8a9e) (w 0x2042443c14f07e2 0xe4c1d848118356 0x6d448943938772 0x5a41ce49138572)) (q (w 0x134a0b4c3350676 0x15540b48397139a 0x11040b2843d0752 0x5a6326895e82cb) (w 0x26d219dc40d1229 0xb744e5443d881a 0xe2c0068011067e 0x28a41ce433f872a))))) (q (q (q (q (w 0x5f4203833f161a 0xcfe0b98a2b0882 0x2c220b2c40702c9 0xcfc21e816511ee) (w 0x1d642b7433f82e6 0x10f614885ea8717 0x40a269c5eb105d 0x209a2b7c1070032)) (q (w 0x27a3acc1b705fa 0x71434e482782ea 0x29d426e88d70d36 0xa120e2c4b50892) (w 0xec2142c5570536 0xa3c57c48d78dee 0xb7c17083ca922b 0x1d561bf8754936b))) (q (q (w 0x296257cc299027d 0x143a58ac54b0a92 0x61423c4b5f94e2 0x60637d83070302) (w 0x6140bf849110ed 0x1ae4139875e96c3 0x2d8e005800f000a 0x1c045b2c49310ed)) (q (w 0x2d9e148867c8e03 0x165235cc2730d71 0xadc4ba4b69855a 0x2dae30782e692eb) (w 0x1c060c2817f0e01 0x215c32688e10749 0x5fc5b248e1832a 0x21d40e54b65830a)))) (q (q (q (w 0x17a457f85ee90eb 0x27ac36a4aff847a 0x1b5611e82570182 0x60624482270301) (w 0x25f40c78aff0da9 0x18c4138844b0e02 0x3c13580130302 0x60607f800b000a)) (q (w 0x60436a805510e9 0x18040d887130966 0x150c244863110ca 0x1ae41358013031e) (w 0x3c00580050896 0x1430c861b04e2 0x186a0c0c00b001e 0x2c002818116ca))) (q (q (w 0x59c46d4181801e 0x151c55185108c33 0x1d7a35cc4b509ba 0x2c00780050302) (w 0x11d410985048303 0x60449c421388f2 0x196c3518a7888eb 0xf2a23cc5fb0bfe)) (q (w 0x12240e04505881e 0x1b5603d81348383 0x4c30081c10c61 0x60e225818304d6) (w 0x14520e0c4931101 0x2a4a318c3810442 0x1c0646a828f0326 0xf12389c2e10761))))))) (q (q (q (q (q (q (w 0x9c19243c58a52 0x11740f88351034a 0x138c4d440279102 0x236e05d859090eb) (w 0x1ebe3d7800708e9 0x24e61c68a410022 0x11040be84450812 0x29e602f8ade92fb)) (q (w 0x215c3eb88c70fd9 0x215c3eb8a94918f 0x2a56293856a9527 0x2a8e05d818f1579) (w 0x10ea342c7f10d09 0x112446f47f187da 0x6c445e48df8362 0x27a256fc0e9117b))) (q (q (w 0x22bc0834b6585da 0x27c2457c0e91116 0x106c1d64b6596ca 0xf161e2856696db) (w 0x17a42d287cf0d2a 0x2dc622485f296df 0x1a62312c625020d 0x169434882530a56)) (q (w 0x12d44e886530ca2 0x304148825896e7 0x33e1d580ce96eb 0x15b25bbc28b1021) (w 0x9825bcc293097a 0x63c5b84ac19582 0xeb620383ac96e3 0x9625bdc41b0ded)))) (q (q (q (w 0x27b20efc1df03ba 0x2df639d89ed8926 0xc064bc8301000d 0x75a068c0d10221) (w 0x235a4bcc27113f6 0x1d1c38383730832 0x1d1c37889f3074e 0x7d60fa82be96ff)) (q (w 0x2cf25c0c7470de2 0xdcc20c8a8f1312 0xe9c5bf8b810e0e 0x2b5259ec7470aa6) (w 0x3a40d88739029e 0x9cc5a38ab10d7a 0x122439e85530ae6 0x1d1c2a1849d0e2a))) (q (q (w 0x1c1c1fb8b3d0e6e 0x202428b88b7016e 0x1d1c2a188bb0af2 0x1d1c37881f50e6a) (w 0xf7c4e6873483eb 0x27cc3838373151e 0x15e4378880909a2 0x110a0fac74703ea)) (q (w 0xf3a1efc2cd06d6 0x2624439841b0602 0x276423a4517874e 0x1d0c28b885b01f2) (w 0x1cd437883a713f6 0x2a8423c8a3a8a2f 0x2b5c4bc48098362 0x1ce41ff88090e86))))) (q (q (q (q (w 0x1cf40fa87490fd6 0x1d1c38a873513fa 0x1af428b873701d2 0x26d20fac27104e6) (w 0xebe1d780fb01f2 0x1c2228bc00301b9 0x2082384c5ff0cb2 0xb34220474781be)) (q (w 0x208620785890fd7 0x2b2245bc1750881 0x14124bcc1c507ee 0x103c29b8a0d08e6) (w 0x160c1ef8586936b 0x103c4fb8543136a 0x26d43f5858687bf 0x1fae410840f0a86))) (q (q (w 0x209c35480571301 0xbe418c8317041e 0x14dc19d85050a06 0xddc39e82c50b0e) (w 0x150c4fd89fd0e86 0x1cec3f582710e2a 0x208420782730d7a 0x281c56b83de862f)) (q (w 0x1cd218bc821062e 0x25e439d4319892e 0x7d439e83190e86 0x124c39a43198e2a) (w 0x150c13883190677 0x234c1b0873a8633 0x18f431d87d70ff2 0x2df21efc1f50a8e)))) (q (q (q (w 0xf7c219837b11a6 0x1cf21efc1f50a8e 0x140e17c8307126e 0x54c2d38381132d) (w 0x6c4155873c8a0b 0x24aa3f5c63b14be 0x12d4224864b0c12 0xbec39d85b10b5e)) (q (w 0x1cf42498aef0362 0xf9c39a89fd0a86 0x1cfc398843307da 0x1d143f581f501d2) (w 0x163405181828b5f 0xd94191860900be 0x1154229819105ca 0x12d4224895d0c96))) (q (q (w 0x6c439d82f90b62 0x1cf42498aef0eb2 0xdec39a89fd0a86 0x1cc428286a90b5e) (w 0x1af407482710e2a 0x60e3a281f504e6 0x12d4224828715b1 0x124c0d8873b1076)) (q (w 0x7d44fe85430e7a 0x5642c484db0e6a 0xfdc4c88545058a 0x1cdc13887150306) (w 0x28e4344458d8e8a 0x2b2c39c45af8d2a 0x19ec4b7458d8b1a 0x27ec39a41918322)))))) (q (q (q (q (q (w 0x16343f5c7430cf7 0x108c14a458d8e8a 0xb144888760852b 0x1bc414a476190c6) (w 0x291c2c642958b1a 0x150c1b783ca9043 0x83c21185870a6e 0x1d142c682951042)) (q (w 0x4cc426420f8596 0xb4c14c8217028e 0xb1421181590b12 0x4ce107858d0de2) (w 0x151408188a311a5 0x21cc2c1873b01be 0xfdc3e6849313fa 0x7d428484350e6a))) (q (q (w 0x2dc2db8543074e 0xeec2bc8747109a 0x1af40a781f507e2 0x1ce409986d904e6) (w 0x1d143f58745062e 0xa5633d8744841f 0x298a0bac17512f9 0x17340ba86a90442)) (q (w 0x1cec14a87430ec2 0x27f439e81b113ee 0x1c5413986bd0e6a 0x259218bc74504e2) (w 0x110c2e682cd10c6 0x15c2098383039a 0x20d43548a8f0442 0x1cec14a874302ea)))) (q (q (q (w 0x27f439e81b113ee 0x1c5413986bd0e6a 0x156429b874504e2 0x1cea0bac739062e) (w 0x16d43eb88d30676 0x15141d980b7113e 0x60c2a189910a6e 0x5d41f882730d7a)) (q (w 0x83c39b82950e86 0x1d140fa81330db2 0x17fc3148a3a8267 0x136c52686a30d3a) (w 0x1aa411d839b0a46 0x1d0c2d984970b4e 0x1cf40d8880914be 0x9c438a81f513fa))) (q (q (w 0x3a4099874907fe 0x1cd43a282730d7a 0x114c223885482eb 0x1a3c39e864f0e6a) (w 0x151c25a88d3038a 0xc820c1c1f50e2a 0x218c39a85030912 0x1a24172873d06f6)) (q (w 0x234c0c181c51106 0x151c14a8743096a 0x1d14138871503ea 0x5d439b81330e92) (w 0x11bc17c83de8307 0x1cd44d2873d0d0e 0x1a6c34e87d70cb2 0x1cec56b874306c2))))) (q (q (q (q (w 0x1c540fa85470306 0x1cdc099874904e2 0x1cd20c1c74502ea 0x33400983a710b6) (w 0x1b641d3884d13b2 0x1cd2009c1f507e2 0x4c0c183f70bca 0x83e3a281750e6e)) (q (w 0x130425f8703094d 0x1f5c34f85670ad6 0x197c32b865b0bfe 0xbe450542958a8e) (w 0x1cc4224829508da 0x1cf40d881f50e7e 0xfdc1fd8401041e 0x5d439b80130306))) (q (q (w 0x4cc3a482710e2a 0x1c2434e42958e8a 0x1442166c57d0d46 0x1a444ff8671043e) (w 0x2964402856706fe 0x1a1c16682b70572 0xa5439d8ad70e86 0x1004107873d0362)) (q (w 0x1cdc009818307f6 0x1cc4138871502ea 0x4cc3a485470e7e 0x842009c74503ea) (w 0x5d614c82a909e6 0x51a0c1c67f0c7d 0x3a40c1420f823a 0x136c4d4429587fe)))) (q (q (q (w 0x1ce41558318862f 0x4cc3a487450026 0xf341f085408027 0x702056c0a9015a) (w 0x4ce4f882ed0a76 0x26c20a8c38102a1 0x1a4238403b8076 0xaae275857e8383)) (q (w 0x21720f9c1f30105 0x5a4336431985da 0x21cc05482de82d3 0x238a16fca0b1422) (w 0x2428b411f823e 0xec401683e48677 0xd86042809c805b 0x8a438c82991079))) (q (q (w 0x276416f884c8453 0x5a428842df874e 0xdbe06188da82d3 0x2a221e5c39114f1) (w 0xf360ab8719057a 0x1b7201cc03906b1 0xb9a1acc6c30182 0x5bc2f142e7803a)) (q (w 0x118446082dc87bf 0xf9623a862087c3 0x1c2a0d1c3e10346 0x1bdc22e43e18302) (w 0x32406a83388887 0xba41c7832a8673 0xbfc2e581b888db 0xcc419a84268373)))))))) (q (q (q (q (q (q (q (w 0x131c248845e884f 0x604385818502fe 0x18fc10489a882ff 0x61608d81468303) (w 0xf82104c2290141 0x92408f445f96c2 0xa1615e8284823f 0x23720dcc03d0371)) (q (w 0x8f41a54471894a 0x12261f089e08697 0x2af2114c16d0451 0x3a456a44978176) (w 0x12fe1a28560894f 0x1152275c0e91029 0x151c46941dd83ba 0x145e4ad81c88a07))) (q (q (w 0x9822b0c291100d 0x240a13dc27b04f2 0xf2a2bec4c7123e 0x642f9458380fa) (w 0x222c0e58aff003a 0x112411e81b10cea 0x10442204019831e 0xbd44c284608b1b)) (q (w 0x554345419d833a 0x1d642cd4155883a 0x9c439642f5865e 0x1a603480d08b4f) (w 0xd2a068c3a711ad 0x17dc42b81410186 0xd2e2fd865b0ba6 0x98a0fac26b03e9)))) (q (q (q (w 0x7d411e85b78696 0x9cc36889f70f3a 0x169e3b985a70362 0x1e141d6861f0c31) (w 0x1dcc2d380df01d2 0x1ea22d3c2730da2 0x169e3b985a713fa 0x28222e5c3a91399)) (q (w 0x119c41945cd8176 0x18660d886548bc7 0x187e07483ff1011 0x161a0c5c18b11bd) (w 0x9a2acc559083a 0x18862268b1d05da 0x19561758a9b08b9 0x164c2cd86331699))) (q (q (w 0x18d40844659818e 0x1d443f846358206 0x23e41fe83f9065e 0x7dc1ab84d88cf7) (w 0x6061ff818089b3 0xb9a33fc2c512c5 0x256405286350c1e 0x18341b240a5927e)) (q (w 0x6b4235460d8bbe 0xd1c2b341ad89c2 0x243a1a3c3ed0866 0x1882219c23b0736) (w 0xdc425546218902 0x17fc2ea851686e3 0xedc2b844ab8356 0xa5e14b8012876f))))) (q (q (q (q (w 0x128228bca4913dd 0x23f4291836d08fa 0x2a7c31182150712 0x132c2aa822b041a) (w 0x210c492829f03aa 0x1bec2bb883f1096 0x7560098267054e 0xb4a106c2a70025)) (q (w 0x2a5a14fc2a30466 0xa62151c2990452 0x202c0c242a78582 0x23aa0c2c7190466) (w 0x3241f242c19556 0x11f607b899a8713 0x4a233c4670f2d 0x27dc3cc44a184d6))) (q (q (w 0x148e0d882630696 0x207a343c9fd0f49 0x6c41a5826301be 0x892345c729047a) (w 0x72c3f7822580ae 0x296c1a5870303ce 0x6c430080190cea 0x1eb434587c1047a)) (q (w 0x9c43438729031e 0x1ca20f3c9f70f32 0x1a1c074823d0a46 0x9c436681e70f02) (w 0x35c06683e483cf 0x1a1e06b87fe8a47 0x128413981e70edd 0x1a2e0d885b683cf)))) (q (q (q (w 0x7843f787030449 0xd2c00c81cb0946 0x63c3008a5b0cea 0x141a112c1b1047a) (w 0xb2c28e8525042a 0x5d616781748a0f 0x123c3b482250ecd 0x1afc5184485890a)) (q (w 0x98c3ba886901be 0x8f40d8834b090a 0x123c3b4871b0ece 0x1d8c2a189930932) (w 0x267a1a5c1e70942 0x1b02242c915103a 0x3a4345449993f6 0xd2c3b487670e36))) (q (q (w 0x12644c98ad71432 0x9cc25081e7047a 0x1e920f3c1e713f6 0x98c3df81b10906) (w 0x16cc42b87d10ac2 0x4c11e89dd0b6a 0x1a2a1a5c6cd01d2 0x102c4484499847a)) (q (w 0x147607c88728817 0x20e428e868707c9 0x1c34105451d874e 0xae410184e9036a) (w 0x9ec10081e28407 0x40c0a7826304c2 0x9ee0f387bc8417 0x13a62b28b410771)))))) (q (q (q (q (q (w 0x1a4088806107c9 0x1a6182832080c3 0x522292c0b91559 0xe1c405800d0836) (w 0xf3404c809f00f6 0x3ec02f80850b06 0x5141ba81428133 0x19d61208a6686eb)) (q (w 0x10602680410645 0x8ac11a82991201 0x12c0a4404d82b2 0x11fc226802a8097) (w 0x1a1e3fc8a4c846b 0xf1a345c5a70f21 0x231423a469f913a 0x174442746a98732))) (q (q (w 0x2dc27445d18442 0x63c32686f312ae 0x1af646c884489d3 0x1afe4f188cf08e9) (w 0x1f721cac3950889 0x293236cc54907f2 0x215c32446f19082 0x190c33d4649831e)) (q (w 0x166c33d47038b36 0x1c2e31a867a8e13 0x79a06dc0db0025 0xfe44c6470d8a12) (w 0x1cc64fe87748e2b 0x63c0a089f508b1 0x10845054459847a 0x1f5c453430d861a)))) (q (q (q (w 0x4a39ac4b50c9a 0x2afc12a426984d2 0x17f42f88a5504c6 0xca239bc23d01d2) (w 0xca6193847b15ea 0x213446780d708e9 0x11ee21183ae88eb 0x1b3239cc8d514c1)) (q (w 0x2d0c222473b84e6 0x12ac0768a828e7b 0x8f43a985ff0b4a 0xa3c5bb44ab831e) (w 0x1c4239fc2530ea6 0xc0c27d471184e6 0x11ee11a847a8607 0x51e04582c9028d))) (q (q (w 0x51c3f182af0da9 0x2d5a065c0cb0232 0x51e1c683831482 0xca2157c0071675) (w 0x20a024c03f0092 0x20e04f809b03d2 0x26e008800d0f5d 0x14ca0f4c16f0729)) (q (w 0x1ac2164c4530ca2 0x3640094329926a 0xabe00682ae81b3 0xe361fc83e913a5) (w 0x26ba1cacae10281 0x1a144f5898301ae 0x11444c982ad13fa 0x53c4fe86da89f7))))) (q (q (q (q (w 0x22c421c45338e22 0xf8416f83f70a66 0x1dc59282cf0142 0xd5413880ff133a) (w 0x17c432182d105ee 0x26bc2bb828704aa 0x27f41d389d91396 0x2dc11e871108a2)) (q (w 0x79c2508993109a 0x93424189fd0ec6 0x13ec38880ff0942 0x27f40b0876480ef) (w 0x1dc22884a1049a 0x281c4fe876680ef 0xe5203bc07702c3 0x145217bc0c300aa))) (q (q (w 0x98a1a1c6450686 0x8f42ff85a50e7e 0x170408b8866872b 0x38407280170002) (w 0x424081812f025a 0xfc42f885bb0b46 0x8f43a985610522 0x1c440a784a10182)) (q (w 0x264c1f082de8003 0x138c4ff41178822 0x235425d83eb025b 0x15a42b5857f0af6) (w 0xfdc20b87310a8e 0x1e043be87f90ea6 0x17a42d28695022e 0xa44388823d0ac2)))) (q (q (q (w 0x1ab2208c9930942 0x1c74502884f116e 0x10442a1848b08fe 0x174c4c981170f02) (w 0x128411e85610bde 0xb944e541178e22 0x194414884b512d2 0x15842d286950bde)) (q (w 0x128411e80770d16 0x11ec3c444118e22 0x1bf44c9878d0822 0xebc20d8442882f) (w 0x113423f82350966 0xa4420887890ad2 0x151c37e85a50d2a 0x158420b8731061a))) (q (q (w 0x128411e80770d16 0x264c3c642358e22 0x1a2c08b8777046a 0x27f43b9411780ee) (w 0x608b80770002 0x26741f280cd0db5 0x27641d389fd0766 0x60008993074e)) (q (w 0x177a08bc5a10ad1 0x2944287851503fe 0x215c3eb86710e02 0x7fe25a85f70bf6) (w 0x64fe80010ec5 0x1bcc2dd83ed0149 0x194c2fb85fd0c8a 0x2a8c408839504c6))))))) (q (q (q (q (q (q (w 0x3a411e875305ee 0x253452a40a5831e 0xdec2fb866d0a2a 0x1d940b3844509d2) (w 0xa1c147828b014a 0x1dac138871b0cfa 0x27f438884a1096a 0x281c3b340a58002)) (q (w 0x2960528160846b 0x45a0b0c2710e35 0x102404d430d8522 0x7a60f4844102fa) (w 0x2042186c0c10619 0x189c1fb826314d2 0x1d4c2748a130bee 0x3a417b828b051e))) (q (q (w 0x1c44250823d0002 0x252c1ff8a68872b 0x295413181ab1022 0x8f43a985f70c4e) (w 0x14b457441ab81d2 0x115405d842d15f6 0x19344ab86f30c8a 0xbdc1ca87650356)) (q (w 0x43b580e9047a 0xa2c147818f0e22 0x27f425082910db6 0x128405284b50cfa) (w 0x27f40b089fd046a 0x29614389548003 0x27f403b80010ee5 0xa3c0f285688003)))) (q (q (q (w 0x44c9876e80ef 0x1fec4a4400193fa 0x654306416194ea 0x244c4e4895f14a2) (w 0x193426e84b513a2 0x1a6c3eb854711aa 0xeac0a341ab94ea 0xbb42e589cd0656)) (q (w 0x193459b832a83cb 0x29d44e4869b06f6 0x2d9211ac4b50a8e 0x7041368ab90006) (w 0xbb42498001076a 0xb41d9426d946a 0xa94009402d8aaa 0xebe16f871c872b))) (q (q (w 0x26dc58388f71521 0x2c42208c1670e36 0x225c53a4417866a 0x145427082228887) (w 0xaf447f447b8a1e 0xb7a152c2a5048e 0xaf637687dd07ee 0x11fe39084930e35)) (q (w 0x1ca415ec2bd096a 0x29643ed448b8a86 0x3a442c89d50cf6 0x1c5c2f0848b0e3a) (w 0x439187290e4a 0x234c4fb87208917 0x1c8c07485af0e36 0xaf438e44fb8002))))) (q (q (q (q (w 0x122c27081b509f6 0x439185430e52 0x13aa15ec28b051e 0x2094411871d07ee) (w 0xaf42a285290917 0x20bc38684110e3e 0x1c7a15ec26b0026 0x14a42a284110916)) (q (w 0xec4ac448b905e 0x2ec22484b508a6 0x193c4fb82550e42 0x1c6c2ff85a510c6) (w 0xdfc34a86890d1e 0xaf424588890ad6 0x104438f80010e46 0x8f4417870d0e52))) (q (q (w 0xbd201dc26b0026 0x213438e80e910b2 0x95400f80b70176 0x1c8c392871704a6) (w 0x11fa00fc23d0002 0x7c2d286950d32 0xd7c5578738857b 0xbd6323865f0d2a)) (q (w 0x114e0da8a8b0cdd 0x22a41fb83fd075d 0x17fc229884506fa 0xa3c1458a7105ea) (w 0x1c9438b82bd0aca 0xf9c00087230dda 0x112423f42bd87da 0x1c8217ac0010e46)))) (q (q (q (w 0x1bbc17c871b13da 0x10e4288846906f6 0x161c2c283f709b6 0xd7c42281db057e) (w 0x19c43218695155e 0x17c42d288630ca2 0x158c00f85e90bde 0xaf42a2854b0abe)) (q (w 0xec1f383ed05ea 0x1c7c37687250e2e 0x20bc38687290822 0x4c00087230a86) (w 0x694231401f84d6 0x127c1d887b30a76 0x2741c88351069e 0xb4c15482990116))) (q (q (w 0x27a01dc07d0452 0x5240c2809d81fa 0x10940468a2505be 0x1bb4467803b1522) (w 0x9cc2a1870d0002 0x1a9c45682c504d6 0x5340a781530dae 0x104438f882f003e)) (q (w 0x1b5c0a7882e803f 0x19344a387208077 0x1c6c34d82070266 0xee438e82e5149a) (w 0x1c8c26e855d109a 0x2baa07ec7290002 0x12d40b4831b0436 0x17c4668721046a)))))) (q (q (q (q (q (w 0x1c7c376809905da 0x7c39784dd0822 0x1c3439480010e46 0x54c353871b05ca) (w 0x35c225814d105e 0x7c39780fd119e 0x26638684110e3e 0xbe402f8b490645)) (q (w 0x23341cf87e90e36 0x272c58783b10e3a 0x3f406b844b0132 0x233c41781530d4e) (w 0x104438f80010e46 0x1cbc2a3870d0e52 0x104438f803b003e 0xfdc16f88cc8077))) (q (q (w 0x1bb436b83f1102e 0x439184dd0e3e 0x16ca04cc72f0a8e 0x3ec081871d0d0e) (w 0xf34575413381be 0xdec1c086a7010a 0x1bb446688190e36 0x1c3439480010e46)) (q (w 0x5a639784110e3e 0x5a41d3885b0e35 0x439184dd0266 0x34c35d80b70a8e) (w 0x1cbc07e80d70896 0xec04c88cf0e3e 0x1c343948411003e 0xee0ca85f2803f)))) (q (q (q (w 0x262420b89a31521 0x1c34000849f074e 0x26600f872d0a86 0x2464068842105bd) (w 0x1cb404c85430dda 0x24642a14099803e 0xa1c2f540fd882e 0xab426986d68267)) (q (w 0x1c6c1748983050e 0x1c7c38680fd1522 0x1c7413580130822 0x3f600f872d0132) (w 0x16f42d2820b04a9 0xb9435185f30bfe 0x14dc2a283b111d6 0x1c8434080e90892))) (q (q (w 0x8f439289f7105e 0x4391871b07fe 0x1cb434280b70e52 0x4c208871f0e1a) (w 0x7c04c871d04d6 0x1f520b4c0fd0662 0xad407480c1029e 0x27141b9882f0dae)) (q (w 0x1c7407e81690e5e 0x1cb413580130132 0x7e208871f003e 0x163a04cc0d3040d) (w 0x564162842301f2 0x29e05d80a681fb 0x1caa0b4c4251635 0x27fc31f401f803e))))) (q (q (q (q (w 0x2b3415480808417 0x20619a815911a2 0x2482114c2ed0725 0x5c2c942358846) (w 0x4bc07380e30c66 0x168c0818109116a 0x167c46485b50c7a 0x52200bc3f10182)) (q (w 0x1f62071c14b0262 0x4a073c37f0976 0x93406e412f84ba 0x4c612d801281bb) (w 0x4a12dc2670025 0xa740094247848e 0x66e0cd801284bb 0x6920cfc19f0025))) (q (q (w 0x93405841a5849a 0x99e4bb80128163 0x4a135c8010025 0x212c009429d9026) (w 0xbe126802e857b 0x4a17ac24d13d1 0x211c009431b9342 0xd7e3f18012869f)) (q (w 0x120a178c2f10025 0x9341254393849a 0x7b612681ec8497 0x89a1d7c24d144d) (w 0x93419e4227849a 0x9e1268026867b 0x4a208c24d15c5 0x68c00940cf819e)))) (q (q (q (w 0xe612680388347 0x188219dc24d0675 0x9341a5444b849a 0xa7e14f80128697) (w 0x4a065c0cb0025 0x9341144013854a 0x9364c284628453 0x8f413187ef0e4d)) (q (w 0x11842498762854b 0x1e0426e846b088e 0x1c740d881870afa 0x196c000877b04e2) (w 0x5043bc82570bf6 0x9c438e84a1047a 0x114e4068786888f 0x1c74250823d1609))) (q (q (w 0x2a34481446984e2 0x111c152447f891e 0x6c43a7877d0512 0x114c0f780010ef6) (w 0x11a4138871d0942 0x95c4ba81e2888f 0x1df42ff86a304aa 0x7e4091855d047a)) (q (w 0x1e0426e86fb0542 0x12cc300877908fe 0x9c438e84a10aee 0x20343c380010ef6) (w 0x1a343bb41e3855a 0x139c0f580930d5a 0x37c07080e502b2 0x225413182b5056e)))))))))) (q (q (q (q (q (q (w 0x8f43a786fb0efa 0x15dc259880d0f0e 0x2dc28b4093855a 0x1e04311809303c6) (w 0x1de423f82a109a2 0x15cc25985550c02 0x6c425086fb0aee 0x43bd82710e3a)) (q (w 0xb641ac4093855a 0x78e25080ff016e 0x1de4150c45b0aed 0x128411e81e316e2) (w 0x1dec17282710e3a 0x17dc42b876d0002 0x116e250823d03c6 0x2adc2ac83530135))) (q (q (w 0xd4e3c387f50aa6 0x72c10f80550549 0x17bc2e982a58392 0xd4c15b84e704b2) (w 0x1bec3be82870d06 0x38444a82b50e9e 0x6c422d826301ca 0x2dc43bc802f0f02)) (q (w 0xb94250823d03c6 0x9c438e80010ef6 0x78c5b887790542 0x1c74250823d05ca) (w 0xbe000877b04e2 0x2cc2a08b13089d 0xa6c10b81430162 0x203416882ad0d06)))) (q (q (q (w 0xdcc45d85590c46 0x1bec13182c501be 0x1c740d884a1047a 0x154c000877b04e2) (w 0xd643b640b18f0e 0x17dc42b809308a6 0x128411e80ff0162 0xa1c22340b1805e)) (q (w 0x1b741ac82550167 0x3fc2fb88570126 0x78e01784a1047a 0x1b741ac80b304b1) (w 0x139c01780ff0126 0x3840588895056e 0x98c072874f0efa 0x6c4250823d03c6))) (q (q (w 0x43bd82710e3a 0x174c15281e6805f 0x394273802f0bde 0x225413182b701c2) (w 0x1d3c3be80b103c6 0x1c740d884a1047a 0xbe000877b04e2 0x79c25689f70ef1)) (q (w 0x194401787850ec6 0x9c438e84a10bde 0x1d8a049c0010ef6 0x2ce50280b193ee) (w 0x2c12070c0c31365 0x2c43bc40e58186 0x176c27086190163 0x1d3c3be873312f6))))) (q (q (q (q (w 0x43bd81e7122a 0x1e8c138871d01ca 0x8f4049802f0f0a 0x1264058402f8942) (w 0x1284000877b005e 0x9c405982710e3a 0x151c433402f8942 0x24240be809a8127)) (q (w 0x17c4ae875e8163 0x78e1c189388167 0x85e123825d025d 0x1204190830b0345) (w 0x2aa2123c0cf089a 0x1aca12ec37b0702 0x1c3c1c0825d079a 0xb143e242a182b2))) (q (q (w 0xd4e1ff898a854b 0xd66147819316e5 0x118a1b9c9e31659 0xee429d80d50822) (w 0x35446543cd8762 0x111e05c87e68823 0xcce4f180cd0665 0x114e1f289fb0ebd)) (q (w 0xc243fe890b0019 0x1ff41d6801088b7 0x114a008c9890152 0x372054ca1f0636) (w 0xe9c00880a913b2 0xb7407b845a8023 0xbbc0648b630762 0x2a64c483a701fe)))) (q (q (q (w 0x287c1f2839715f9 0x2a400880cd13c6 0xf1a008c3a70766 0x1fe43e785b11576) (w 0xb76297892c8153 0x272a0eec1e103b9 0x442bb8a6b142e 0xc6e20789da83c3)) (q (w 0xbac264849108b9 0xbc13986c285d7 0x72c00e82b2875b 0x103e1d687828567) (w 0x17ec166865b14ed 0xc2166c1b114ae 0xc60d0846303ee 0xc8c18283391441))) (q (q (w 0xbb451a845f0382 0xfc42d0856c8343 0x1f0c1488a2b0f1e 0x2dc25984d10dce) (w 0x9a45108039168a 0xcac24981a1055e 0xea429d82ed00e6 0x1ce51a845f0382)) (q (w 0x1454270821f0ccd 0x1a442d286710a1e 0x3fc35b856d0d2a 0x149c49641a18f62) (w 0x8f42cf88790cae 0x118c0c383f10522 0xa441f881a10966 0x1e3c37387a70f7a)))))) (q (q (w 0x1244019872b0f86 0x35417a82e10926 0xdec29d82ed016e 0xea422f8073028e) (w 0x2abc58a41f7946a 0x167c43c86570a4e 0x61c1f88291047a 0x7dc25982fb08c6)) (q (w 0xfc424087a70342 0x1e3c37387bd0522 0x124c248872b0f86 0x3fc35b82ed0452) (w 0xe9c207837b0a76 0xb840198a21016e 0xea4039814705de 0xd0c45f146a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(3,119860593524869),(6,119860593524871),(8,15101255881),(9,137451504115764),(11,170158797699022537960076779590949470969881),(12,4685936921013209440297),(15,1376296),(16,108202661339683947062591529),(19,343044507402265591544174252189366109904949),(20,56825601668094157741260933),(21,127558718603397),(22,76472749431397802812129414),(23,136903559659545),(24,69219341984059481622904965),(26,15348082927576656674823),(28,584376917884737610024945516597),(29,30528992813381748808384517),(32,936859236566360199),(34,8191210140627507470471),(36,70126220915305778919956615),(37,8191250689517230866567),(38,1085464827848269972),(45,36391186522030295863961056291794813060),(48,594271973283083419918869364882),(50,7674552683927042113669),(52,8560226112736668975239),(56,1117003217700716560),(57,1031440327104864409),(59,114859316620756203868667949),(63,74961001721437225607209108),(64,986374639990210692),(65,515044717463179285298995593348),(67,15101190297),(73,38388006895661207953580057),(76,112713432015001),(77,131956026753228),(78,4340950691436439894696506841768078),(82,140199544987709),(83,1062177338641738441851440119827),(84,124830151204862002740256790),(86,8338914727846705537171),(88,9335133488917291434144),(89,74961075566974058556956809),(94,262463237855265752723526688774),(99,19949194611137382822494212),(101,631416521395998294261552521268),(103,13154541620),(104,125908712874190),(108,10537312308),(109,704564),(110,5756068780064155664437),(112,3456759802610970293228242346074146392454111250),(113,8191210138977971642510),(114,11363433067675876794373),(115,37783101264017566625923104),(118,1396163716596441095),(119,905312596281991316),(121,110511791513753),(126,140202162233491),(139,4612235516959581970452),(143,118210050556051),(144,262472305979671133941301526556),(150,2576145827664243249198766473338924),(151,846774597487591476),(152,11074183220),(153,6973306156858378264601),(158,1004406081533935756),(160,11363649242107862130708),(163,68010121084113462272213138),(168,106389641527148872808505361),(170,9408825870374407446678),(173,1013431975439212689),(176,38388006967746293205286972),(178,139103322202327),(180,9408771827179080302737),(186,623994626140793147029099659421),(187,51509734987502575367690101888523583492),(188,9335137996365679403184),(189,9335137994714801209506),(190,15101190304),(191,139103590490275),(192,14093884498192760496175),(193,4686035996358532907030),(194,67101913865685123478986894),(197,3984960646211441106985),(200,32644723813277031559536645),(203,1022576859608056048776135254020),(205,125905424130100),(206,1044961018973945989),(207,125905692565556),(208,623990998588435911069389758517),(209,594281345004146868788713799732),(210,774711505958502453),(211,1026915284316102788),(213,314474553079791145836574654517),(214,13208377720165357707305),(217,10920936384940078211079),(220,3763487110844574400551),(223,8781695141206178521223),(224,7785431311701242953865),(226,38388006967746293205286953),(233,37480611392548597035008028),(234,626472622171562597210433175604),(235,1139536063473451095),(236,102266259734690),(238,1603336999258169389),(239,1387137825576951828),(240,1139543211977138364),(241,1080987620258488521),(242,8560320698224448127112),(243,2039920),(244,9408920465208237072529),(245,9334908288591199469713),(246,584376917884746612275928170549),(247,11363433064927097757716),(249,918838238302544004),(250,16711122996),(255,1000349550337257283003001471029),(257,128461577598996836237328431),(259,13758963860),(260,62870120085702860753436808),(261,63473212974266446517258737537123893292),(262,16980090932),(263,8191340761509778399374),(264,76171219038349435975631020),(265,76775645027646455489872070),(267,842263300809064500),(274,38387527307363277749952537),(275,1139537709519003701),(278,8892267488468502978696),(279,1022421581635592349),(282,1148550410560438434),(291,594281042772610921781959868468),(293,9224389965832437317685),(294,1062975419295498388),(295,107598382906348208862437427),(301,1384500),(302,614071458125209349542170599505),(303,1860040527677186086),(307,1148557009375043636),(308,1253428),(309,115462210887732),(310,616563358463404093862654976148),(311,1253416),(315,136350717378613),(317,1966192),(319,1711436585126035507),(320,1878030185027371028),(321,307042076661112988414421516332),(322,139100771729555),(330,4686035998007800348697),(331,103915527094324),(332,103915527094429),(334,17114832948),(335,855779047694802996),(336,614065715358631298579399712849),(337,57127722442533372173582472),(338,16644563070),(339,105016045355165),(341,945896811412547764048678862926),(343,981900731069595794),(344,8191250689517230932103),(345,7221270710536817952140875106910213),(350,16980590644),(351,140200551743650),(352,115465624213973144219402310),(353,15237582613719651172374),(355,1148550410023567522),(356,36876222449883555029352498),(358,4685968447310246879273),(363,15090976935049859096580),(364,16979828884),(365,126045163959114853190877234),(366,1612345296145506345),(367,14899929250),(368,950348591616016516),(369,140203907317905),(371,178125984538633),(373,1085493419445952713),(375,13490135173),(376,8560320698774203703348),(378,70126147096801535897665589),(379,30527332525343722908598277),(383,1468229558850871302),(384,8043748802220925706402),(385,1148544912465666193),(390,4612235516959112011801),(391,122060220784775),(393,1035941177416278150),(394,1035945575865442438),(395,1720506457818898526),(396,125907571548307),(397,140202833797273),(404,8855337954478413062225),(407,15053020595190753755202),(409,7564070382816996794502),(411,9408924972109419585698),(413,702645114753835061),(414,5756068781163868618805),(415,139103322169497),(417,7464808181607925262507409217552425),(419,114860939934234693262360653),(421,594257162170590402678549119005),(423,896305396288897076),(425,124826276857168573766492198),(428,4612194981816908029997),(430,1657386792527716423),(431,9408623198495906701364),(432,7674638256168252833927),(434,178126320082948),(439,14499438108649850052614),(440,126457260597391),(441,1117003219043786886),(442,932349587209011350),(443,131957436235919),(452,1080948033208762500),(453,1139540462526840982),(454,3579078225696647258134),(457,9335092916379678318617),(458,12684861492),(460,846764701413154949),(465,1540282755445891091),(466,11363649242107861958661),(470,16711860310),(471,9335083945472294060085),(475,76473782548159416604680354),(482,940937797626638517488289628182),(485,7564070381716679786631),(486,71335072848858322371289141),(489,1040453574143393927),(493,127008023060630),(494,126035128804232467466305562),(495,123708548292753),(496,1966243),(498,131951194325124),(506,307041169708493860410606764060),(517,1126023616599310493),(519,1753174),(520,15369183365),(523,139104328909019),(531,1144037465621446861),(537,1085478021853487239),(542,4612122915423555657753),(545,314474553079777631738687881296),(547,3468379716619109343251),(549,623994323872435733182329192501),(551,15436906723),(553,110510717583492),(556,37783101282018769385103380),(559,15369576611),(563,846789374361613980964590247961),(566,1085495067304075400),(567,1612349146650951721),(568,33854018585804027250196524),(569,1076488417469587590),(570,118208037175409),(571,1071984270166999175),(572,11474446833129337110566),(573,7464679435843839591967667626770448),(574,1040449725516685447),(578,37783433282871452972195881),(580,9408920463559774961814),(587,3209972179399069605907),(588,3800484171886341857302),(592,2039860),(595,3468379719917845553172),(596,210015244607582),(597,130870131137938629264220189),(599,9150490364358582894632),(600,115154353777909426801123369),(604,279807395833728110513388732462),(607,307041169708493862060008423452),(609,277331515939669825596911108140),(610,13503584176538181550119),(614,139104395477149),(618,131957302001805),(619,1135039063399170220),(620,138554371768461),(628,126035128867287808038314025),(630,1823994134176776196),(631,1148557009375518910),(634,12987016787980898795549),(635,631422266376491896438263136413),(636,1085494517682479280),(638,1387164214594281513),(640,1144046262788341934),(641,14020097521898996146268),(642,34155733495824480477560849),(643,76775681939149551442665663),(646,13245334269153927553118),(654,1080985970789654685),(657,131951932645510),(658,144295842390971137499199812168315419279364),(679,210015244501051),(680,32039854985043497856811012),(684,17114554558),(688,11363757328498918924313),(695,1261025489527685125),(704,14093884491596093440062),(705,7564070381717485133959),(710,15101255840),(712,1769950938648330244),(713,1787965337157812228),(714,139101979844796),(715,1751958533056086060),(716,1769972931565568044),(717,1842008532686258180),(718,1661881595122647120),(719,15385147558008749203476),(722,3547445),(723,138555177050236),(724,19948751844240868136501252),(725,3252489),(726,3481873),(727,1715931938080210966),(728,1860038328989302806),(731,255046175425313680353000628246),(733,3514649),(734,3547417),(735,1274554979637575684),(737,3318043),(738,1715933587817988144),(739,14499618272979467206722),(740,15385147558008279416877),(741,15369724105),(742,17614360255194815450199061698120425476),(744,34156139261143708042731537),(745,3481897),(746,3547433),(747,14794766178158820032578),(748,14942340130748496445506),(749,1783483730447679532),(750,1878068121400131634),(751,1819512527466643500),(752,1842030525603495980),(753,7748727257969004527485739950465046),(754,127008492937417),(757,3579060196456140087321),(758,2271904730338006202848682145497134),(762,1844890602695607746582),(764,3137847),(767,3547447),(768,486445391383273513),(773,3252549),(777,32040297760945562395926534),(778,3318087),(779,38387564236863727164506116),(781,109960961769604),(782,14610298737421724516418),(783,38387564200849228427501593),(786,1844845561750659186696),(788,3449175),(790,3514711),(792,13577312604388260651025),(793,119687567288493311217205314),(794,1012719580152844817852717539348),(796,107605761626495690282967060),(799,1720444885033271358),(801,3514721),(802,13134568224770857803817),(804,1878056573977665577),(806,3416421),(807,3449189),(808,3481957),(810,70126147164360480325681288),(812,32154296157679423409373186054131757113508085415940),(813,3481959),(816,12987016787981905371153),(817,38388006895683750760792096),(824,3481969),(825,136354073264332),(826,15385134050510213914643),(828,1932092070642745363),(829,8276094665860639745236720230613024),(830,4612194980714644938793),(831,140203907670238),(833,139100905914530),(834,139104932987028),(837,138555176222816),(843,169877902245910),(847,29319919527919614054105110),(850,10804756496),(852,6936696433976565350513),(860,38388006967746293205008432),(862,11602029745596728857628841806401344117648094756905),(863,110511455780977),(873,139654687866904),(876,37782916796576830470152224),(885,4612235513113841639501),(888,314474553079809162983594713168),(889,15385147566807594008612),(890,14942159953224739758086),(891,125908712800453),(892,10805313560),(895,900803498021822473),(896,114859316620751259287593005),(897,583945313115939300434293363241300890009604),(898,61964864639088881522802824),(899,140204712902846),(900,479138344104290253687573984152316280881156),(901,3925312291963820732886496538083328540830539796),(902,2040049),(905,882794597205459076),(906,1540284404982276118),(908,102266460979345),(922,15385147569556373078084),(923,1059714759403766823952855539732),(924,4237311749177297981555786200275051154778791982),(925,136905304703000),(926,9335133490567028736160),(928,139104395575458),(934,13208440776058035019817),(936,123314603042287727034376258),(937,67),(938,13577312605488041173069),(940,56630687506439),(941,10330361346456203501573),(943,136349240836228),(959,74961075566961964667256977),(971,12618144956902162350105),(977,1387177408666705956),(985,15369216133),(987,11953832471272177737749),(988,210023767433310),(989,12987079838376689066064),(995,12618036870511105556559),(996,34156213174253781957345348),(997,28412966809682178847457300),(999,3383639),(1000,3383607),(1001,2287567419519688425480),(1002,2287634973514098982932),(1003,3416445),(1004,37782916796576829731733536),(1007,37783433323428041827393568),(1008,14093884498193834369086),(1010,2810137),(1014,11363649245956354228265),(1015,1396185707030372393),(1017,170428463489046),(1018,17114833132),(1019,17114521753),(1020,3383679),(1021,3137917),(1025,3121521),(1026,38388006967749042118557776),(1030,17114833084),(1031,16644317280),(1032,262463237744544753136515039236),(1034,29319919527919614859411478),(1035,38387896273767753061204000),(1037,2089185),(1038,3121461),(1041,17114808542),(1044,128103306002456),(1045,1044961021121839240),(1046,8707894651363880632489),(1047,327704),(1048,15101255833),(1049,115465033918161135642271766),(1050,14094541001),(1051,140204713017532),(1055,132506252288160),(1057,139104396026044),(1058,262470492037476332793191841836),(1060,7933005284632488460420),(1062,1761428),(1063,10920981420936351916049),(1064,3023129),(1065,707149264069918855),(1067,3416373),(1068,34155954870289456265691158),(1069,118211594494087),(1071,112713432014995),(1072,16979435581),(1073,3383655),(1074,4612194981816908029993),(1077,170430141087763),(1078,1391681012522254396),(1079,14020097521897922011165),(1080,905307647808536721),(1082,14093884498193834295375),(1083,1044961022799585444),(1085,169328817643540),(1086,140204713033950),(1087,140204377366732),(1088,76171182117838041390874820),(1089,37783433354953239219109968),(1090,37783433377471237355864141),(1091,37783433305411991298613273),(1093,169328817643556),(1094,1148555359436914863),(1095,12618144956902162448454),(1097,9335097462319832735945),(1098,170428463489062),(1100,3468379744108309430294),(1101,10920927384338698674214),(1103,10330613578271906013204),(1104,3468379737511440990233),(1106,12987016787982039588881),(1109,34156139337732942207516704),(1110,17114554525),(1111,26296350424617603303677960),(1112,900799097895395409),(1113,14508622639543973983731720),(1114,12987070831177568067609),(1116,1261030437799796743),(1118,1396172512890789910),(1119,1720341),(1121,10330415389651463372805),(1122,103364831715475),(1123,126035128835757662777286697),(1127,1286291),(1128,986391683225854100),(1129,14020088513050473963612),(1130,14020088513050473570349),(1131,125908712833230),(1132,38387896287284599256899625),(1136,15385071001762416197637),(1138,38388006967746293205270608),(1139,1612349146651058246),(1140,1117003218775326857),(1141,14093884496544566927454),(1142,3137895),(1143,17114734799),(1144,38388006967746293205008422),(1145,34156213174254881670037540),(1146,1612356293946564678),(1147,123708817088672),(1149,93096623288784281955377193),(1150,1085491220154278048),(1154,1044962122310688903),(1155,37783433377477284535599152),(1158,1116971880008785961),(1162,11363757328498919055401),(1163,1080973871395774505),(1165,1720444885033402430),(1166,7305658333200229924999),(1169,1117003218305556617),(1171,17114833118),(1172,17114833111),(1174,1612345298024710185),(1175,17114710238),(1176,136354408882380),(1177,1117010919182401686),(1179,13208440776058035019846),(1181,62871559003799854209179781),(1182,140200350449824),(1183,10330568516987066195975),(1184,84626615338611193600483348),(1185,14093884491595489370191),(1186,139104865452158),(1187,13134644792563942072388),(1188,14020097521898996146236),(1191,1711436584052031547),(1192,122060220711062),(1193,136353871487108),(1194,140200350449821),(1195,15385071001762416369684),(1200,76473450466214450390384785),(1201,1148550411634589886),(1203,1720444882952626235),(1205,1720444884026613847),(1206,2576128491667288936085707345477676),(1208,1265537886321950728),(1209,14508622630536774728974344),(1213,14610330271413866733609),(1215,1117010918779699332),(1217,16980148412),(1218,15235317908),(1219,1117025213370474697),(1220,14430085321),(1223,2941239),(1226,13577366650332836921392),(1228,29319919473846178935898120),(1235,15089828501747556081668),(1236,1720444885033402462),(1237,7564011834922329342097),(1238,140204713058509),(1241,421967749342159459622477478531062644752388),(1243,123708951306400),(1244,1035950524204638342),(1245,139105000104165),(1246,1540298698834763798),(1247,8486470663288422318214),(1248,37178048044889095121666070),(1249,309514329740872988338164072470),(1250,17114833053),(1251,1585320401457225760),(1252,38387896287284599861264464),(1253,1761476),(1254,15369650377),(1255,2576145827664243249198766473297964),(1256,1603340847884836900),(1258,4612122917624860639254),(1259,1540278906820018201),(1260,1720453),(1262,10330568523584135995417),(1263,3210003713942310035476),(1265,13490167941),(1266,1085494518957596873),(1267,14429692057),(1271,16980590749),(1272,125908175888532),(1273,1148557008569884834),(1275,16711983305),(1276,118211594543254),(1277,16712081609),(1279,314468809833471633322033012780),(1280,262463237744553761983627837444),(1281,8560329696078257004680),(1284,262474421489161483201370275844),(1287,1080994217999245484),(1288,14899929223),(1289,15101313181),(1290,15101190345),(1293,14094147737),(1294,8892375592454497796232),(1296,15369576596),(1297,125907571474579),(1300,16980254925),(1302,1843408),(1303,15101198493),(1305,15369691337),(1306,125907571515539),(1307,111230510583050449625677872),(1310,572024229797994543),(1311,38388006954232195318513696),(1313,1860038328989499417),(1314,119988322751631005075972102),(1317,10330613552982870097937),(1318,14093884498193632993367),(1319,1387164214124421140),(1320,1711436585125765173),(1321,238047623168022),(1322,1396163717401845785),(1325,4685936921012739637289),(1326,3726512548007251353608),(1327,1860038328989302809),(1330,13577366650333441073200),(1332,188022797295635),(1333,1761413),(1334,1603336999258267693),(1335,2251609936497299083896645445173292),(1336,279808000370424893023302664236),(1337,479136350120297425260026517543042636890116),(1338,14093884498193834369118),(1341,1612345298024652847),(1342,1540300897656692758),(1343,10330415394599735599109),(1344,8296352310013454361379438493581316),(1346,10920792269752002215943),(1347,1765480327390117934),(1353,15385147558008749203492),(1354,1711436584522055740),(1356,15237474528977861886031),(1358,13577312601638340788271),(1359,8892186430823780860064),(1360,12655038453846748413990),(1362,136349710737540),(1363,136354543165644),(1369,14093884496541143916583),(1370,9150657044827889516646),(1376,93696400077055434808459286),(1377,51510140682745134901314672666249207830),(1378,132506252320928),(1379,8892393620597171101872),(1383,7637857366808617689224),(1384,463918595878305799),(1385,37480611401557445557133340),(1389,17614238568165740544017971682778382365),(1390,1085494517682479270),(1391,11437445244293854076953),(1394,15237582624166085640233),(1395,837764099563708551),(1398,18135842811238431282331656),(1399,463918595072925721),(1400,16175145191),(1401,38387564200847577482436649),(1403,9335083938325132976273),(1404,6420196608762025509004),(1405,418872699906048006),(1407,11400551763843016368132),(1408,8560226109437932413063),(1409,123709957972169),(1411,15101288608),(1412,14631420108),(1413,12617996335915704442950),(1414,139104395993248),(1415,1794244),(1419,29319919473846178935914516),(1420,16644644960),(1422,127008962584740),(1423,62568921720526574835605640),(1424,1139548711078707401),(1425,14905446626656480772125),(1427,881497936505247464562423439365),(1428,1387141674538803220),(1429,124830151204862002941583385),(1431,1400689311288639550),(1432,2031712),(1433,11474338740137854574621),(1434,2213847997219260776468),(1436,10330613578272711319569),(1439,3800484176834949619741),(1442,13154623641),(1445,1000348642941646050462498267156),(1446,8276094662233603991441753449431069),(1447,14093884491596093415511),(1448,15089733919008555704326),(1449,8449545644995675234440),(1450,1031448572972048548),(1452,1044949476249731207),(1453,16175079625),(1454,12618036868861837647879),(1455,61146779985817524438604509915531132972),(1459,4612194980714175078429),(1460,139101979844765),(1461,224305472905220),(1462,14698602646),(1463,93394131737687874263891990),(1464,31133566403653505653219348),(1466,11363757328497979400217),(1468,14020088508101261893661),(1469,1031446924644434117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6644c3835109ad 0xbb45aa8275105a 0x66603983a90a76 0x37c11e81b10be9) (w 0x1ef4110816b00c2 0x214c17040618e56 0x61c23184d70062 0x1acc22587a700c2)) (q (w 0xabc4c3838706ce 0x684069820704da 0x1cc0e0853b05da 0xe9c51a83a908be) (w 0xd9c00340318332 0x18610e8a9c800f 0x66614883f10b3d 0xaba0d0c3e915b5))) (q (q (w 0x20b4193835106ce 0xea429d82ed092a 0x1cc51a845f0382 0xbd4449800683ef) (w 0x15d2003c53b064e 0xabc1a88229879a 0x8a2136c3a90a6e 0x6c41a942298a6e)) (q (w 0x9d443e87c484eb 0x1acc11085150cd6 0x1cac3c787bd0f4e 0xda411484b3081e) (w 0x1204136836b070e 0xc400384930922 0xdec0e083a705da 0xea422f8073028e)))) (q (q (q (w 0x273413481f7146a 0xeac01580dc800f 0xbb41d883b90a76 0x32015c491000e) (w 0xb841758063143a 0x233c29d83a905ea 0xbb422f83b10f66 0x1a2015c02b0922)) (q (w 0x1c4a006c00d070a 0xbb401580cf08be 0x341c78b588063 0xbc429d826a801b) (w 0xbb4006803080d3 0x172c248802b00d2 0xae1ff8998801b 0xc61d583a9055d))) (q (q (w 0x297c3cb85e3032d 0x1fe43e783ff01d2 0x6a40d88ab480d3 0x51e00d89a680e7) (w 0x6141b680b30645 0x2ce1c3808d0efe 0xec435f85830061 0xbb422f83190166)) (q (w 0x1acc0a6800d0f7a 0x2c640a786e702a6 0x20ca059c0070d9e 0xf920e0c7cf0ff2) (w 0x34033805f0632 0xc7c17a83b083ef 0x8a606b80d905da 0x38c10a82c50a01))))) (q (q (q (q (w 0xe044cc40e386f2 0x38c1fb84150f1e 0x1ef417683210902 0x2cc00386cf001a) (w 0x1d7c1828091016e 0xfc11480cd01ae 0x35c257875f0386 0x7dc3598051019a)) (q (w 0x21da01fc2ed0772 0x341768893004e 0x14544288a4a804f 0x1e3a071c2210702) (w 0xe425980e3088a 0x1b3c1768027063e 0x1d7c0318043016e 0x12bc0fb86b30f7a))) (q (q (w 0x364006831901ae 0x26a013c0071442 0xfc1768027161e 0x14ec4e64027801a) (w 0x512013c159004e 0xe61fb83ff054a 0x25cc12c821d1645 0xfa42cd85d9031a)) (q (w 0x10d45a68b5d06fa 0x1d40b180391332 0x215c3d8875d0386 0x191c27a85b30f9e) (w 0x1f0c1c987a70b7a 0x14408485b50332 0x52a01cc6cf0182 0x1f1449789f306ee)))) (q (q (q (w 0xe04452802b07ee 0x28c055803900e2 0x9419d80dd067a 0xe4c2de864708be) (w 0x4242da81990f86 0x1b9c06080510166 0x1b3c00687bd004e 0x288c1f2402b800e)) (q (w 0x3400f806300d6 0xff414185148073 0x1984452822107d2 0x248c359403f8702) (w 0xe40f78a23007e 0x215c3ae84510056 0x191c27a85b90ce2 0x4242da81990b7a))) (q (q (w 0x1b9c06080510166 0x1b3c00687bd004e 0x4a4330402b800e 0xbb40674039812a) (w 0x88401c403f8056 0xf9403386b30702 0x24fc2dc85ad007e 0x1d7427a86590066)) (q (w 0x1ef402880b30f62 0x2fc05c802b001a 0x1c36780270dce 0x16f407481068073) (w 0x14405980390c8e 0x178201cc0070d9e 0xcbc0fe8243043e 0x21643e982631166)))))) (q (q (q (q (q (w 0x1d7a01fc0e90362 0x12041788905019e 0xe3401f87a7089a 0x1ec43ae82ed01d2) (w 0x13d42d987d10056 0xe408485bd0c8e 0x1b9c00386cf00a2 0x343de80b3004e)) (q (w 0xfe12d801e8073 0x1e0a015c02b0072 0xae01580399466 0x3a40d889710201) (w 0x1e9c35982210087 0x12bc1f2824700be 0x117c05b802501ba 0x1c36787bd05da))) (q (q (w 0x78c01380510166 0x443c1800d0b96 0x96510802b0f1e 0xbb401283ab0761) (w 0x13d405c8658804b 0x16cc31d889f0eb6 0x87c02a8042804f 0x181c2cc85910dea)) (q (w 0x90c53d82bb0c06 0x994131886b0a5e 0x6c401387d110c6 0x98a013c7590c3e) (w 0x18ac2ff865b05ba 0xae1fb83c90c5e 0x10e1ff84dd147d 0x1ec43ae80e9004d)))) (q (q (q (w 0x96c013c6cf0e56 0x4c43738b1d0f4e 0x1e0c00380b301b2 0x18e00687bd1466) (w 0x1e0c0598007004d 0x343de87a71466 0x90c522897a804f 0x98c43581c90396)) (q (w 0x1d6407481b1030e 0x1f442e98395025e 0x1ec43ae85b30b72 0x19e39587a70d9e) (w 0xc42c584ff06bd 0x4fc44c807d07ee 0xafc063816d048a 0x40c2b787c50d66))) (q (q (w 0x187c0d88b39033e 0x1d741ca812f01d2 0x1b9c1cf853f0a6e 0x9c3738067127e) (w 0x1b3c059845f0f4e 0x1ef45198783000e 0x18c4f8853f001a 0xdac01840278e56)) (q (w 0xc2c23b83250caa 0xbb422f84810346 0x2d52033c3ab001a 0x261403380270336) (w 0x94176806313e2 0x3a40d8802a804f 0x1cac01887a71606 0x125417c834f060a))))) (q (q (q (q (w 0x7941918247073e 0x172c0f189cd1442 0x28cc3c180270f1e 0x1b3c00682ed08be) (w 0xcea013c025000e 0xae1988315145e 0xc41b6880f087d 0x1c4e68a210056)) (q (w 0x12041918011004e 0x1e3c2e581e30656 0x461768025001a 0x15b42b5850b11e9) (w 0x5e07380168057 0x18e31a893f16a1 0x19e29482f913ad 0x1acc35286a90dcd))) (q (q (w 0x1984143829100eb 0x1f3c3eb863b0ada 0x1ef43e180670c4e 0x1b9c148801680cf) (w 0x1b3c3ae81630412 0x190c33086b30f62 0x1ef403385670d26 0x2be200bc6cf0f86)) (q (w 0x22ba033c88d02b2 0x56415186b300ae 0x1b3c033813d050e 0x18c33d40578e56) (w 0x1f3c2de863b00cf 0x15c3e2888f0c5e 0x27c43958537073e 0xc641f280d7033a)))) (q (q (q (w 0xc2c00b83f10dce 0xd5c1a884b305f2 0x220422e81870caa 0x117c2268481163a) (w 0x2cc3d8875d05da 0x1f0c00687bd004a 0x445198783004e 0x2a0200bc0070d9e)) (q (w 0x18ea02bc0630fca 0x15c33d832f1532 0x1b9c06b89f1073e 0x1d741f883ed07ce) (w 0x1ef43e180b30f62 0x445198783001a 0x1cac00b87a70d9e 0x15e00a8027000e))) (q (q (w 0x1e8c14780611401 0x16945498671127e 0x191c31e86410b7a 0x25624b867b0ea2) (w 0x166c2dc85d30365 0xa1c03a40a380c6 0x17545498887109e 0x191c31e854907f2)) (q (w 0x15c051867b012a 0x1ec43ae8003002a 0x1e9c00687bd0e56 0x1b3c0088497002e) (w 0x28cc3c187c3000e 0x275202bc0b3004e 0x443e180b301d2 0x1c51987830d9e))))))) (q (q (q (q (q (q (w 0x18c53f809480eb 0x82404b8184812b 0xdec1fb83190efe 0x10d437386b30d4a) (w 0x191c5ba884f0876 0x16e42de88570ba6 0x1d7422f80950b6a 0x1f0c01280b30f62)) (q (w 0x1b3c0088a330f06 0x1ef43958027000e 0x1d400b87a7001a 0xa3c10e85e0812b) (w 0x174c12c81cf0f46 0x16e4061805510ae 0x125c031859b0b6a 0x218c47383c0812f))) (q (q (w 0xff426f82fb0f9e 0x19ec197863b0147 0xc641f28033012e 0x2541f883ed0dce) (w 0x1ec43ae805700ea 0x1b3c00887c30166 0x9c0038a330f06 0x1e9c00687bd0e56)) (q (w 0x9444a04033802e 0xfb425d856d1156 0x44a02bc751065e 0x221c1d1827d0b7e) (w 0x15241fc83dd0ad6 0x28c02b83a107ce 0x1f5c3e7893f00c6 0x191c31e863b0b7a)))) (q (q (q (w 0x94439b4057831a 0x17342cf40758f62 0x10ec1bf80750056 0x269c4ea87a70086) (w 0x1ef43ae87b10cf6 0x2dc126402b8fae 0x8fc52882550966 0x14b421583c28087)) (q (w 0x10a03ac1ad00c2 0xac03a85e10516 0x1f5c3e788630ce2 0x16cc2dc85bb10ae) (w 0x19ec03189a70b6a 0x61c0c4818d00ae 0x1d74176872b0066 0x1f0c01380b30f62))) (q (q (w 0x1b3c008800d0f7a 0x1e0c00b87a7000e 0xad4117402b9466 0x3a44ef87d5050e) (w 0x1f0c05981990dce 0x1c3678011004e 0x2dc0158a330f06 0x19ea019c2ed130a)) (q (w 0x18f40848103028e 0x1ec43ae80330b6a 0x343de87c30166 0x1b3c0088a330f06) (w 0x2d544c280b7000e 0xae176802b030e 0x277c2f880c30e05 0x1c22019c4971116))))) (q (q (q (q (w 0x10e2dd86430ade 0x98c12b820101c1 0x10c2fe85f10fe6 0x125c019828b051e) (w 0xa02019c0e9047a 0x98c4f885f7016e 0xcc56881b7073e 0x1ef4015823d01d2)) (q (w 0x2cc3d8875d001a 0x1b3c00880270f86 0x1e0c00b87a7000e 0x30c3e540179466) (w 0x2d4c1bd8b168057 0x94059802b05f2 0x1b3c01380110186 0x1c36780e9000e))) (q (q (w 0x27144b387c48057 0x87410f87f903a6 0x2bb446189730b66 0xac3958055031a) (w 0x157405987b10246 0x9c00687bd0186 0xae00386cf002e 0x191c019c5e11699)) (q (w 0x16f41468289043a 0x6343ad8aed12e6 0x1ec43ae872b00aa 0x2512021c6cf0186) (w 0x14a412a88eb050e 0x2d4c17c83c10a62 0x1fe4323843906f6 0x16cc2de88570f9e)))) (q (q (q (w 0x4401280b30b6a 0xe4c3d3800d0f7a 0x1c3678017004e 0x1b9c02180c313ba) (w 0x9c00886cf0056 0x1c00687bd0166 0x10e49387c48057 0x4401583ff07ee)) (q (w 0x20ca015c039002e 0x20ca01cc3ff09ba 0x1563fc87cf07fe 0x1fe401c8043002d) (w 0x2cc08185b30f9e 0x1e9c00687bd0022 0x9c51987830726 0x37c00386cf002e))) (q (q (w 0x1a844b583f48073 0x205431d862d138e 0xffc26e81c10786 0x27143e2404390b2) (w 0x27c4373839f0086 0x37c01c80b70182 0x157405987b10eba 0x1e9c00687bd0022)) (q (w 0x1b3c00b80270726 0xe65198783000e 0x15e5a689a70205 0x1b3c01380b313b9) (w 0x16cc5198783000e 0xf9404482a080eb 0x5b41ea809b0732 0x1acc1be84bf15ee)))))) (q (q (q (q (q (w 0xffc21a88a50872 0xc644e282ad0f8a 0x1d7431d80750dce 0x157401280b30f62) (w 0x5c00687bd0022 0x28cc3c180070d9e 0x3a40e040398072 0x27143e283ff09ba)) (q (w 0x13740e040758f7a 0x4cc406409587fe 0x3a404a87c5012f 0x1ef400880750dce) (w 0x9c1c987a7001a 0x1e0c00386cf002e 0xe601c80759466 0x271437380c100ad))) (q (q (w 0x5c01387b10eba 0x1d431d85b30056 0x28cc3c1800d0f7a 0xe41fb80070d9e) (w 0x26a015c0b30022 0x48c57b83f507aa 0x27c202bc55d001a 0xc02b803101ba)) (q (w 0x1c4dc836d0012 0x23406f82a08007 0x1b9c1d080570086 0x1cac0318b4d0ea2) (w 0x1f14213800316a6 0x1acc1bd837d0056 0x10d44e388a50872 0xfdc03a85b30c76)))) (q (q (q (w 0x1e0c1c987a70072 0x10a400b855d1466 0x2cc01280270022 0x1ef43ae86cf0f62) (w 0x13a001c00d000e 0x155c00940098122 0x2c3420b809a8023 0x5cc47b8007010e)) (q (w 0x26dc47b809a8027 0x79c28486f9160e 0x4e21480130d9e 0x15740fa84291631) (w 0x9e2e583ae804b 0x2d6c20b81e31459 0x4c07f8a15004e 0x59c0be4013804a))) (q (q (w 0x155437b81ec804b 0x210c4dd85350a6e 0x4c20781d7098e 0x9c43b84027804a) (w 0xe2a013c0270026 0x132c0bc852108e6 0x19cc19d833d1452 0x5941d982ad0456)) (q (w 0x29ac1d381e10e82 0xcfc01280130e1e 0x260a013c70d004e 0xebc39e402b8b2a) (w 0x9c012801305a2 0x2c1a015c02b066a 0x26c2aa857305a2 0xae01380250056))))) (q (q (q (q (w 0x5cc2b985550161 0x16a01cc02b004e 0xc438c83b30192 0x28a41ce81f30136) (w 0x1a0c39e84450822 0x5cc01c829b055a 0x9401383e10056 0x83405840258026)) (q (w 0x940b382bd0aaa 0x12840eb81d4804f 0x96c01381e11086 0x94106801302ce) (w 0x12dc2cd8b6a8027 0x7622b8455003a 0x75a012c50d126d 0x4ea013c06d00de))) (q (q (w 0x155c2ba811b09aa 0x1fe455988948063 0xfca01cc2b90fa2 0xca2021c5e10c6e) (w 0x3dc3af40579162 0xc3cd405b81e2 0x29d4476846e80c7 0x22fc43d406d89ba)) (q (w 0x15b2043c85700eb 0xc02048c29107e2 0xc241d38989005a 0x28e5908572805b) (w 0x2ae25d83ed1009 0x1e6a058cb2f0fe5 0x1ef43e187a7038a 0x107c04d40b38f8a)))) (q (q (q (w 0x114c30d40c78832 0x386138801e819f 0x7a071c2c509dd 0xe5c0f140e78936) (w 0x3de124828481e3 0x5ea080c421061d 0x58c219410982fe 0x4a60ab85828227)) (q (w 0x2b2097c4a30985 0x12942f640ad815e 0x4c616a8550815f 0x612099c1570d51) (w 0x5bc0f4413b82b2 0x32e00780ca827b 0x5da0a3c3e70db1 0x12dc1a1414b831a))) (q (q (w 0x5be274864882cb 0x7a0bbc231003d 0x8e400f4179846e 0x5f624e801e82f7) (w 0x7a0bfc48d003d 0x6ec00f405d80ba 0x6260de801e830b 0x7a035c06b003d)) (q (w 0x70c0d3401f83a2 0x6660e181a4831b 0x9da0cdc1c3093d 0x12a4105419d8386) (w 0x11840f88198833f 0x271c504419988ba 0x41400d82568347 0x15544f7401b8186)))))))) (q (q (q (q (q (q (q (w 0x413986c8834b 0x1a8432e82c0834f 0x35c06680ce8367 0x5be25a816e81af) (w 0x6de05d824104ad 0x12d400086010f15 0x6f64fd878c8377 0x218c34a8a951259)) (q (w 0x1b20e0c5e90b4a 0x3ec1fb83cf05f2 0x1e22036c3a71422 0x14ec0cc41c393ee) (w 0x35e06b884c8333 0x33a0e4c3a7137d 0x52408c811b15ce 0x9cc3c741cf828a))) (q (q (w 0x2994102889a83a3 0x166454341d3843a 0x12d43808a5103ab 0x7861458b2883af) (w 0x124c17681990761 0x78e1ff8b5c8333 0x146427986830ae1 0x7a60738ac683cb)) (q (w 0x2c220f6c1670b19 0x2c220f8cb07082a 0x23dc22084130812 0x1f4044809a83e7) (w 0x33a03ec361013e 0x1600780050016 0xf9c1f6856516bd 0x5540b48b088017)))) (q (q (q (w 0x5e400f400f82ba 0x2260a784f4803f 0x28204dc1d10d89 0x2860ab807b02ee) (w 0x62402e80fb1239 0xd1c504405d8622 0x98c12181d482ab 0xa2c4a7415784ca)) (q (w 0x2e338800a82bb 0x12e1b8804b0625 0x1ac1d983330679 0xc1c1ed83270092) (w 0x12600282e9074e 0x1dbc48b80570a25 0x24543f6812e80af 0x954569825680d7))) (q (q (w 0x1ec15f81ce825f 0x25fa03dc00500f2 0x26244ec8931005a 0x32423e80ce805b) (w 0x113c0564177874e 0x27e44c48a331612 0xcf419d80dd0392 0x286c36740ad874e)) (q (w 0x10845bd40dd874e 0x72611e8b708313 0x6244e541cf8f3e 0x276405641d185be) (w 0x2b600083a7109a 0x2da40d284211611 0x1416f89cb015a 0x18044308018834b))))) (q (q (q (q (w 0x137415a82cc83eb 0x1e94112879883ef 0x2dc4036879c83fb 0x11643c9406d847a) (w 0x6240fe806d0f52 0x272c17282df0002 0x2b44268523016e 0x28cc360406d800a)) (q (w 0x1b4436681c50d8e 0x694000806d0d92 0x1416f83f70e1a 0x77c2e2406d81c2) (w 0x1eaa0d2c4bd11aa 0x140e841c5839e 0x150c174819a839f 0x1c340e781c5018e))) (q (q (w 0x272c42682e5016e 0x31e002800105be 0x40c145800b0b71 0x31c070400b966a) (w 0x14266406d80da 0x22c07b81d8818f 0x7460018770839f 0x1dc400283a70059)) (q (w 0x73a0efc06d005b 0x5e43bf825d0142 0xe043b886b300e2 0x286002815906f6) (w 0x46446282a70289 0x73e28e8770828b 0x7f61fb83f10dce 0x23544d4812d0c7d)))) (q (q (q (w 0x18f431d87d70ff2 0x217c498412d8a8e 0xdec3b8851d0efe 0x8643fc8316840b) (w 0x252404581850d12 0x4cc1438299054e 0x176002817900ba 0x1e6c02e81ab0f4d)) (q (w 0x4b445286b303a2 0xf9c1f6875d0f62 0x7f43de83f10dce 0x3e40a2405d8f86) (w 0x172045c00502b2 0x1e3c0ef86cf033a 0x21241e8405d80da 0x51600289e30116))) (q (q (w 0x24c442f84af08d9 0x278c0738953028a 0xfc437381458ee2 0x1dc20c2c78f0f86) (w 0x8943d341ab93c6 0xe9c0d580cf07a6 0x1b9c0e8879b0a12 0x20d43b841fd87e2)) (q (w 0x6141d381fd1262 0x1b3c0ef87c300ba 0x92a02ec06d0f1e 0x14e429e893106aa) (w 0x47c05a808b026e 0x17406680f90232 0xe9c1f886e702b2 0x1b43c781df0f86)))))) (q (q (q (q (q (w 0xfc40d586e680bb 0x1b43c781df0f86 0x33c15889508117 0xb1407e815912a6) (w 0x1743e2808b0846 0x77c3e183f10dce 0x34202ec06d0f1e 0x1e6a036c407081a)) (q (w 0xdec2e8408b8cfa 0x1760f6805c819b 0x7dc02540d184de 0x4040c4897f0f8a) (w 0x1ef43d3892902be 0x2dc43cd82f3000e 0xb9406787a7047a 0xec405b80c902ee))) (q (q (w 0x1741d383b313b2 0x27e2003c0d10f86 0x27641d886f700b6 0x12e4dd85370aaa) (w 0x5dc17281c90f4d 0xecc4ec83b1016e 0x19ca02dc05d074e 0x16c3cd40f987c6)) (q (w 0x1f0c003826f0096 0x279c373400780ba 0x1e3c00383f10097 0x1b4220400780ba) (w 0x1e9c3e280190f36 0x5cc06a81770636 0xcfc3e1829101a2 0xe9c1d9800700ba)))) (q (q (q (w 0x174139805d0096 0x12d4519879a800f 0x169434a80910ee2 0x1ef414880c110f6) (w 0x1b9c3c7802d0f86 0x12d4031404b8d9e 0x169434a80910ee2 0x16e14880c110f6)) (q (w 0x1c40b83f7039d 0x1763de84dd0a8e 0x21143f087fb02b9 0x12f41fd840113fe) (w 0x81405588050886 0x1740a986b302f2 0x28f43ae87b1000e 0x1e3d385470f7a))) (q (q (w 0x5fc498841b0091 0x12c00387710bca 0x1b3c3c7802d0f86 0x12c21181ce800f) (w 0x2d2a003c0070f8a 0x215c3e888630406 0x8f42da85b30b72 0x133c0f487708093)) (q (w 0x23bc11a85590ce6 0x1f0c04987c5058a 0x8f4373817b005a 0x1c367878f000a) (w 0x12e436887a805b 0x1e0168145000d 0xb6145828f0bb5 0x762003c19d000d))))) (q (q (q (q (w 0x1414b405d800a 0x1b6002829880c7 0x1c62049c0050d05 0x144b040ab800a) (w 0x3f6002833681a3 0x1d02080c00509ed 0x140f5411f800a 0x3ce00280f2826f)) (q (w 0x2a7a077c00501dd 0x140264145800a 0x4ee002813a809b 0x5d20b9c005076d) (w 0x141634175800a 0x1600281e4830b 0x1c214880f0b19 0x235a0c4c26f000f))) (q (q (w 0x6ae1d389f916da 0xe9c1d989d902ed 0x1694148807482ef 0x1a03ac86f0d2a) (w 0x1e6a0e4c7c50fee 0x73e0fa83b105e6 0x1c1d380f51265 0xe9c3d38189039e)) (q (w 0x3d403a87c281eb 0x7243c786e7074e 0x1d40bb800680eb 0x1e6a03ac0071062) (w 0x3fc06e40f5801a 0x2112003c00700ea 0x3840034075835a 0x35c07d81aa81bb)))) (q (q (q (w 0x3ee0cd854281af 0x3ec00380d70159 0x9cc00380dd0002 0x11d405640d7800e) (w 0x242056c3a710b6 0x1a048c561103a 0x9cc06b827b015a 0x1c3400340ad800e)) (q (w 0x30c0cb4007815a 0xa1c4a481170d12 0x151c0c182b505a6 0x1af2056c4b501d2) (w 0x151c1ff83e707da 0x30402489dc81af 0x53c1f783e90bb2 0x1c3c187b10eba))) (q (q (w 0xd341a487c88093 0x177206ec3f5097e 0xf645a7869b047a 0x1c3c187c50a9a) (w 0x12406e40fb8892 0x4c3c787b10eba 0x12622484dd0f86 0x6cc294862d0f8d)) (q (w 0x3761ff82fb004a 0x1e3c06e80fb0091 0x1e0c3e287c30026 0x1e9c001879b000e) (w 0x1e0c36787c3044e 0x2c9c2cd4049800e 0x1d442de864d0cea 0x1a8c34d82fd0862))))))) (q (q (q (q (q (q (w 0x23ac01284491392 0x151c3d8875d0f4e 0x1e0c3e283e707fe 0x2b207dc4b5000e) (w 0x22940ac86b302f2 0x1e6c07d8465025a 0xfb41f886e70006 0x1ec43ae83ff07ce)) (q (w 0x1ef43e280070f06 0x7840d28844815b 0x3ee39c86950b4a 0x1ae20bbc55d002d) (w 0xa4407d88f103f6 0x13742a381210182 0xd143e440fb896a 0x1d7407d41898692))) (q (q (w 0x12d422481890f62 0x9207dc7c509ba 0x962a382fb080a 0x1a6c326824f0bb9) (w 0x100c1ec8b4f02c2 0x12d4224802501f6 0x1c3c181770f36 0xc3207dc7c50a8e)) (q (w 0x5863cd84b50a8e 0xdcc29a830b0425 0xe0c1d480810816 0xfdc21f815b01e2) (w 0xdca0cbc9e302e2 0x20408e820f008a 0x26dc553867302b6 0x1e0c07480b1056a)))) (q (q (q (w 0x278c0b88547000e 0xd04040c197008b 0x1f143d8875d0242 0x476373817f0f1e) (w 0x48652a85f91235 0x16943eb87010085 0x1a8c34d82b9056e 0x138c20289a90162)) (q (w 0x584074811d065a 0x1e0c3d881770f36 0x1e9c3e28547000e 0x1dc402480ad01f6) (w 0xdca021c6cf0f7a 0x114174820716b2 0xfac20180f10dce 0x1e9c0bf804307aa))) (q (q (w 0x1e0c056878f01f6 0x1dc402486cf000e 0x1ce2021c7bd0f8a 0x12c40c488f3043a) (w 0x1124012818f07ae 0x5dc3cd80b3096a 0x1ec43ae87a709ba 0x1ef42ae80070f06)) (q (w 0x2a12012c7c50a8e 0x112029c2ff00a6 0x1ec43ae85d90682 0x14c58586e70f8a) (w 0x177c0ad861107ee 0x213c0e986b30b32 0x5bc2e786270cda 0x1e3c5b386e7031e))))) (q (q (q (q (w 0x19f4145828f01ae 0x1c3c187c5096a 0x1912029c75d0f62 0x182432689570f6e) (w 0x23644d485970d36 0x14c19684e3080a 0x12d433e828b051e 0x9423281770f36)) (q (w 0x1dc402485470086 0x1f143de86cf0f62 0x4ba012c0070f06 0xae404a8b510bd2) (w 0x14ac07487590bd6 0x1ec43ae88eb0b02 0x1f0c009878f07fe 0x962021c0070f06))) (q (q (w 0xe8c5a88593032a 0x1a742d2862903c6 0x1d7402183ff0d46 0x1e0c3e180130f1e) (w 0x192c5364043800e 0x112407489ff012a 0x1ec43ae83ff0b02 0x1f0c009878f01ba)) (q (w 0x2840a786e68093 0x1a8432187bb086a 0x4c3c783ff0092 0xcbc021861f0f86) (w 0x3743d8875d0c3a 0x1e3c3b880030f36 0x1c3c187c30026 0xdfc2ce87548087)))) (q (q (q (w 0x2314055877e8093 0x1eec156803106f6 0x54c32186e70d66 0x205c350814d029e) (w 0x1ef426e854d169e 0xc009878f07fe 0xc3cd80490086 0x4c3c7877107fe)) (q (w 0x1e9c26e80250d9e 0x1c3c187c3044e 0x482018c7c50f7a 0x10144b689ff09ca) (w 0x112021c28f0516 0xadc0c9820712da 0x295444580b70f1e 0x1d7402580391656))) (q (q (w 0x151c00387830f62 0x1b9c2ae80170f36 0x17fc34486cf02c2 0x1e6c46986950b4a) (w 0x1f142a3855d002e 0x5c3cd867d02fe 0x21d40cf40458aba 0x1fe4022828f0086)) (q (w 0x5c3cd88d30d12 0x1e0c36787b10eba 0x1f142a3855d000e 0x1e9c01887bd004a) (w 0x2cac040878e8087 0x1c3c181610dce 0x5c3de87c50d9e 0x1160bf80310aba)))))) (q (q (q (q (q (w 0x12ec2b386890682 0x943e285470f7a 0x1e6c3de867d0062 0x126018855d002e) (w 0x30c29680350b25 0x18e422a81b712f6 0xa2c022818f02ca 0x1d7400b879b0092)) (q (w 0x1c3c186cf0f62 0x1f5c1a087a70aba 0x193c34486950b4a 0x159c34886710d1e) (w 0x1ef43b880430976 0x9401887c50a8e 0x1f3c0748a7c806b 0x10e00387830d12))) (q (q (w 0xae431382db0059 0x8f407480b114fa 0xb61d084030a8e 0x1ec402185030ad6) (w 0x151c3de80250d9e 0x1e0c01a87c50062 0x8c0984035800e 0x23944a389d10dd6)) (q (w 0x5c3cd84b50892 0x10142a3855d0f62 0x1a3c3fc864f14ea 0x10e00387830d12) (w 0x140c022c0170f35 0x1dc42ae80430093 0x1f140128031006a 0x1f5c02440438f7a)))) (q (q (q (w 0x1dc40218b4f0d36 0x940038783006a 0x1ef43e280310aba 0x1b9c04b8782804b) (w 0x4c3c78007138a 0x8f456140318f86 0x206c3c7403581d2 0x12c31389bc8087)) (q (w 0xf12024c0e90b3e 0x17dc2fe87d70c5a 0x7fc01e82628097 0xfb421585d90c26) (w 0x6e452a4053847a 0x19f434a85ff04c6 0x12d4074823d0ada 0x162c26d87548103))) (q (q (w 0x159c01185450262 0x1f5c39a86f30ce2 0xa3c01a85f70bf6 0x3a42bc80530102) (w 0xff41fc83f7096a 0x143c4018a508047 0x295410084c50576 0x181433281ff04c6)) (q (w 0x10ac2eb85c70bb2 0x12d4074823d07da 0x7a029c3fd07f2 0x19840d486b300e2) (w 0x61c2ff864304c6 0x222c34a869302fe 0x3a411e856d0cfa 0x7e25a80070f06))))) (q (q (q (q (w 0x7c147804b0069 0x1d74011805316de 0x3a43d385790f62 0x1c3c182c5096a) (w 0xdc01e86248047 0x4a409940378c26 0x198435983030ce6 0xa3c01a85fd0c86)) (q (w 0x1ef42bc87b1050e 0x12e0038783115a 0x98a011c0230f79 0xdc01e843103fe) (w 0xf9c11e85d90c26 0x8040eb403787da 0x1f5c52f8a43007b 0x19dc336866b0b4a))) (q (q (w 0x12d41ae803680a7 0x15e402980e90eba 0xde3d880070f06 0x16943eb803d14a9) (w 0xf1c31786270bfe 0x15e43d880371142 0xde003878301d2 0x12d42b6881d003d)) (q (w 0x1b9c01180370096 0x5c3cd84b50122 0x8f43e187a70f7a 0x1e3c40d8024803f) (w 0x1dc401286cf003e 0x1c3c187a7044e 0xcbc5a8800a803f 0x3a41fe842d0856)))) (q (q (q (w 0x2e3ac83ed07ce 0x45c011c28b14e1 0xf0c21885290a1e 0x1cdc2dd862d0206) (w 0xf9c25a80e900a6 0xde1ac800b07da 0x1d4419784df0f91 0xdc05d8b5115f6)) (q (w 0x12d41f383ed0eb2 0x203c0f940378892 0x1e6c01b878f007b 0x1ef43d8875d002e) (w 0x7c018855d0af2 0x943b880070f06 0xb9c01d40378d9e 0x18cc2d5860b00b2))) (q (q (w 0xd0456786728077 0x14435981790076 0x16ec32181050cc2 0x8f43d8875d0e6e) (w 0xee003878301d2 0x152c0a98223120d 0xd40da81d50fb2 0x179c0ff826314aa)) (q (w 0x2d441b784ed0ea2 0xfe401d80c30176 0x12d411e87b10eba 0x1d6407484990892) (w 0x1e6c003878306b2 0x1b9c0ac855d002e 0x23842d4403b80b6 0x41453488a50bee))))))))) (q (q (q (q (q (q (q (q (w 0x16ec3168643006a 0x12d407487370092 0x54c4e088828093 0xe84164404b8702) (w 0x11ec3a883650a92 0xdbc30785e70096 0x14c02480c316a2 0x1ec43ae88ad0076)) (q (w 0x112425a823d0af2 0xd643ac80e90932 0x1b9c2ae80170f36 0x1c3c1803100b6) (w 0x1dc400f87bd0086 0x5e01b86cf004a 0x1f1442b83a500d1 0x227c01885b50b66))) (q (q (w 0x1e0c11e80c1087a 0x1dc4d9401f800e 0x17a42ff86750036 0x1a8c34d86890b66) (w 0xa5415b8a4d00aa 0x8443e284db0a8e 0x1b4154810103f2 0x5c3d8875d05a6)) (q (w 0x1e0c36780e9047a 0x1f0c3cd8449000e 0xb1414a87c48037 0x5643e1801b056a) (w 0x1e6c00f86e7018e 0x1b3c0038783001a 0x5ec3b880e70f4e 0x12643cd401b802e)))) (q (q (q (w 0x1dc400b800d0036 0x1c3c186cf01d2 0x20fc00b401b8f4e 0x1dc400d878f101e) (w 0x1f1415a82948037 0x1f0c0ba893d05a6 0x34578817b02b2 0x1f0c21e86e7002e)) (q (w 0x1c3c186cf044e 0x203c41f401f833a 0x5c00d801f0f1e 0x1fc02e40178ee2) (w 0x136428f84f109e6 0x4e409f89870236 0x6e0068af111a2 0x5a004c3050011))) (q (q (w 0x153c408401f84de 0x1f3c3fc85b114d2 0x8840498a36804b 0x1acc0478b210702) (w 0xc2c48e804f0012 0x3bc55280c90ebe 0x2972004c15f05de 0x1e0c0288027121a)) (q (w 0x9e3cd8007002e 0x98c3d381a90012 0x17bc3e88671117a 0x5c11e84fd0bd2) (w 0x1dc4001879b0f7a 0x33a018c01f0f86 0x32410c8073008e 0xbbc07782cf09e6))))) (q (q (q (q (w 0x2b740af80a3023e 0x98413182b50352 0x17a43d387d115e2 0x5c11e84fd0032) (w 0xde3b8800d0f36 0x2ccc3cd800d0ee1 0x38c37387a7117a 0x7c01b87c5138a)) (q (w 0x22a006c7c30062 0x19f402240318006 0x1ef40188770806f 0x1f12018c01f001a) (w 0xee1fb83ff0cfe 0x18ec2b4834700d5 0x1212021c6890bd2 0xd8c057847107da))) (q (q (w 0x1f3c02a8715078e 0x60c15c82b70086 0x3d2021c23d0a8e 0x22f42fb885709fa) (w 0xec022c7a70ee2 0x258a01dc0070f06 0x11e16280fd10fe 0x11423280430f8a)) (q (w 0x142400387830eba 0x7c018803b0ee2 0x6a4004400d801a 0x1e6c00b82211136) (w 0xe4407c40318006 0x27c58f81490286 0x226c44a821b056a 0x1acc042891d0352)))) (q (q (q (w 0x1d343d3830b0062 0xc3cd801702be 0x145425987f48063 0xf2a01dc2210702) (w 0x5a433987f506ae 0xb1420b803b0d66 0x3541f280310f8a 0x1ef401381110192)) (q (w 0x1f44006815f01be 0x19c42e985e910c6 0xc3cd84fd0bde 0x5c00f87c30ee2) (w 0x47c00281be804f 0xc2c58089870aaa 0x44406480d5019e 0x43c077400595e2))) (q (q (w 0x2bfa002c15f000a 0x143d381b10566 0x17bc2e98651004e 0xc3cd818f09fa) (w 0x7c06f87c30ee2 0x1222002c00d002e 0xdc3de40278466 0x1dc4002855d003e)) (q (w 0x1e9c0ba801a806f 0x1e6c0888019063a 0xc5a280d3009a 0x5c0af83f10dce) (w 0x153c0a540198aba 0x16943fc80391116 0x15ac34a86890bfe 0x1ec41ff85470032)))))) (q (q (q (q (q (w 0x19ca00cc0070f06 0xfc43738099115a 0xee0e084fc8073 0x13041df825f0041) (w 0x112401d85e90cae 0x6c427e88c70c02 0xe402387a701ea 0x3ac00c87c511de)) (q (w 0x5c003878301be 0x340028771006e 0x17e43f74005803e 0x20343e1400d8302) (w 0x5bc33640198f8a 0x884001879b132a 0x1dc435980378702 0x9c3824039803e))) (q (q (w 0xb140af800f00f6 0x46c055400f80de 0x2a9403c8955026a 0xe40af800f0216) (w 0x1f1400c82910dce 0x1c3c183f707fe 0x1dc40028287002e 0xfa44e7400f8f7a)) (q (w 0xe040a881650a26 0x174c01840278442 0x17a42f7875f0fa2 0x3bc0a08aa50192) (w 0x57c002812b05de 0x12ac33b865f047a 0x1e6c3d880f30dce 0x1f0c3c1826f0006)))) (q (q (q (w 0xe600b8771000e 0x2a9443880310711 0x3b42ef84ed002a 0x1f442e986790fde) (w 0x5042f485ef0be2 0x197c11e8125024e 0x19dc01386b300de 0x9bc25586470ca6)) (q (w 0x1e6c0028289051a 0x1f0c07986e70006 0x1ef40038783001e 0x1dc400b875d0f62) (w 0xc608580ee802b 0x21402082e90105 0x21c406480d50ebe 0x10dc004837b0062))) (q (q (w 0x1acc0378039002a 0x57c007875d004e 0x1e9c33b86530c8e 0x1ec4255865f0042) (w 0xc3cd828d0f7a 0x1b9c144878304de 0x1f0c3b8801701e6 0xa1c00c8005000e)) (q (w 0x1945524009800a 0x19cc438808d070e 0x26401b88d10d66 0x1dc4143826f01a6) (w 0x1b9c00b815f0f7a 0x2600280090522 0x1e9a007c15f002d 0x5cc52d851b1406))))) (q (q (q (q (w 0x3dc2ab821b11d2 0x1e6c00b814505a6 0x5605183850212 0xb2c27c8b3f0f4d) (w 0x1e6c0518015056a 0xa1c3b887c30212 0x7c3e28009000a 0x34c16c400f801e)) (q (w 0x5400786e6802b 0x1e9a007c0170f86 0x20dc07184b30c02 0x4243cd801f001e) (w 0x1dc400282870f86 0x263c45e400f8012 0x6a452940158042 0x1e9c1558add0d46))) (q (q (w 0xd6c11e8509002a 0x279418e8506802b 0xdd429e84d9076a 0x4641d580b5026a) (w 0x5406f811111d2 0x2643cd88d10ce6 0x5c0b5800301a6 0x243b882870f8a)) (q (w 0xffc14886e70aba 0x342f086690a8e 0x1c3c187c5003e 0x3c14587b1051e) (w 0x13449e4003800a 0x5c0b580d3002b 0x3c14886e70006 0x2cc400282870012)))) (q (q (q (w 0x94c05e82568007 0x2607481a6800b 0x6d42ec8b230bd5 0x1f44323826309ea) (w 0x16cc2de838d10b2 0x53c11e89dd01d2 0x1da43b786c10db6 0xeb4000874b0ed6)) (q (w 0xc1398003000e 0x1c207400f8eca 0x1f4445e80e0802f 0x1eac07489dd0b66) (w 0x661ff86d30002 0x1fe432387b90065 0x1f542d985bd0402 0x2774144828d094e))) (q (q (w 0x1d4c06085eb01d2 0x860d38002803f 0xca013c2730d95 0x18ec15c82b703de) (w 0xc65728af30bd2 0x98c06282d71699 0x11e455080310c76 0x1d4c01386d315ca)) (q (w 0x8441781b1047a 0x9cc36840218006 0xc00c80208063 0x5c0018019003e) (w 0x52c002401984f6 0xae415b80ed10d6 0x2b9457984790bd2 0xffc417823d0362))))))) (q (q (q (q (q (q (w 0x69c13d80270da6 0x5c3a98019029e 0x6c407040058006 0x1f4438382630f52) (w 0x27743ea85b3056a 0xc000823d01d2 0x68200cc3f70182 0x10e41be880d0f6a)) (q (w 0x16f41008647086a 0xa2414684a70faa 0x17ac07489dd050e 0x663a980190182) (w 0xd2c00fc17d0a85 0x6600180ff0032 0x72a010c2730d8d 0x3b432985d3003a))) (q (q (w 0x2ccc25585ef10d6 0x8422488fb031e 0x154c2a1817d0362 0x9ec013803113ee) (w 0x76001823d034e 0x7200cc7530032 0x1d4c0028019029e 0x82002c017001e)) (q (w 0x10f441789f70cfa 0x3c148800304f6 0x1b82002c017000a 0x1b8c24c801993ee) (w 0x19a00ec0e90002 0x7407040278c86 0x1436e82730d6a 0x160078003000e)))) (q (q (q (w 0x16cc3e888bd003d 0x7607480010f16 0xbe43c484931055 0x1e2c0708aef0932) (w 0x41402880e90002 0x1b7c06080e9003a 0x3c002809b0eee 0x1a2a002c003000e)) (q (w 0x1421480030026 0x1f4445e8768801f 0x304074887b0bd2 0xa440018001002e) (w 0x3e001800f01c2 0xc00ec2730d81 0x434015400f801e 0x124c20b80f1088a))) (q (q (w 0x10a434586850a86 0xce00780050006 0x1e4a01bc01f0005 0xe600089f716ce) (w 0x6c443d80e90d2d 0x30401c803b847a 0x27dc01040398522 0x5c01c81a710ca)) (q (w 0x3c13d8003006e 0x6436d400f8066 0x437180e110ca 0xc139802b0dd2) (w 0x1600780050dca 0x1aaa007c0e10005 0x2c428282b5026e 0x1eac1ff81590012))))) (q (q (q (q (w 0xab44f789c50a8a 0x43c587a9034e 0x3c00383ad000a 0x187c3ba40198006) (w 0x143b989c50eca 0xc0078007075a 0xc13986c10032 0x76c01285e88033)) (q (w 0xffc11e8a4f05ee 0x243c98a0f016e 0x15dc4c186850f56 0x150c15689c50926) (w 0x1e843c587a9034e 0xeb400280010eae 0x1e22012c003000e 0x2dc0e2861f03ea))) (q (q (w 0x260c342819905ca 0x415689c513c6 0x1e72015c003000a 0x8f40d880e90b6e) (w 0x64012802b13ee 0x1c00183ad001e 0x1b4c0fa88288057 0xac01889c50a86)) (q (w 0x3c0028273004a 0x6613d80030032 0x662012c3871611 0x4c2d3402b93c6) (w 0x1da2009c0030032 0x29200cc0030002 0x2c02b856b0156 0x16bc2fd88d50ce2)))) (q (q (q (w 0x136c07481b1117a 0xb142a2855b0b12 0xfdc3a5876b1046 0x552005c3ff0eea) (w 0x1a2431d85290742 0x16c444c80c30176 0x8f407481b10076 0xc60058aef0ed6)) (q (w 0xe8432d834700e9 0x1a2431d85290a5a 0x22f452f88990bf6 0xbec11e80e90362) (w 0xa2c005874b0ed6 0x645778031051e 0x3c00b8013000a 0xa3c2fb80348017))) (q (q (w 0x27dc3c9867d02de 0xffc018c0010f42 0x19f401587928067 0x159437840358002) (w 0x4b44ff87bb09c6 0x151c1478751110a 0x1c540b786268073 0x151c0588039005a)) (q (w 0xa3c145800d0bc2 0x1d5c01a80310012 0x2601980010f42 0x2b7a006c5bb004d) (w 0x1d4c004800d0bfa 0x13b408a80a6801b 0x57403085df0b86 0x1f5c2e4867101ca)))))) (q (q (q (q (q (w 0x17dc2fd85fd10ae 0x2bbc3ac8adf077a 0x10bc216823d01d2 0x34004812307f2) (w 0xc0028013002e 0x23541a38022801b 0x18ec32d808708d6 0xe7c29683a10d12)) (q (w 0x297c2fb85fb0a52 0x3a40d88adf1132 0x2c004800d047a 0x14009800f002e) (w 0x21943ca400d8006 0x1d4c00685430926 0x3c00b800b0012 0x2600180050026))) (q (q (w 0x243b281bb0385 0x9ec00780030026 0x1b02005c82f0013 0x3600182730012) (w 0x86432802b0041 0x24005800d034e 0x1cec00180050026 0x284c004c0030012)) (q (w 0x1c017400b800a 0x245c0e640078006 0x29d43ba813d0dfe 0x17ec2ff85d30d46) (w 0x1c00c81b115be 0x14009800b07ee 0x7407f800f0012 0x2e01b80078006)))) (q (q (q (w 0xf7c22280cd0d5d 0x1e4c0b884b5031e 0x1e7a006c02b0002 0x284c0f983f714ea) (w 0x21942ff86a302e2 0x4c00b800d15be 0x24003800b0056 0x7a004c003000a)) (q (w 0xc00981a70042 0x9ec0048007000a 0x15423385b0800b 0x2c22003c3ff0f9e) (w 0x2b1458381f111fa 0xc38680048013 0x160b380088007 0x33a004c3910049))) (q (q (w 0x23dc0f8400b9276 0x44c005400d8882 0x1f2005c1630476 0x2ac49d80cf00be) (w 0xe6c005400f8012 0x4e0b3800c8017 0x5e46889ab1611 0xfa00cc00304d1)) (q (w 0x9a4367401d8006 0xc1ca8016803f 0x7e001801e802f 0x5a409d80cb0139) (w 0x5c0048425011a 0xb1406c816d115a 0x149438540098006 0x22d4044875b127e))))) (q (q (q (q (w 0xc2504017829e 0x42011c1d10043 0xc06c40118006 0x9e001820c804b) (w 0x99a015c00300c5 0xc14e402d8006 0xc600180da805f 0xe52019c003053d)) (q (w 0xc10b40358006 0x87c10e85de8007 0xe6011879a806f 0xe3425380bf0345) (w 0x18ec0a780e9088e 0x1e9c0d8800715de 0x1f0c06387b10dce 0x6436780e907fe))) (q (q (w 0x9c06886b28077 0x2a42d98b390f86 0xffc074803b090e 0x9ec00e80190d9e) (w 0x29ba01dc7710062 0x205c34f82790526 0xe344e187df0cc6 0x151c1ff814f07e2)) (q (w 0x2ce400385b2807f 0x2c00d86b30f4e 0x56407488c5009a 0x1b9c2ae8025006a) (w 0x3a43d8879b007e 0x1ef43b880230ea6 0x7401d8031003e 0xdc0c840078042)))) (q (q (q (w 0x185c29684b90c2a 0x250c15c81af05fe 0x297c3cb83c30a9e 0x1f3c3fc82c300aa) (w 0x1d4c074861f07fe 0x22e42b78a728017 0xe3400585b30c76 0x1d4c07483ff088e)) (q (w 0x2344007400b829e 0x1b9c0128011118a 0x1ec401385090016 0x3a428286b302c6) (w 0x1c3e1877107fe 0x643678039003a 0x632005c0210062 0x2ac001811b0052))) (q (q (w 0x1b9c01a802505a6 0x1acc01f86a50066 0x141415a80390f62 0x3a43a9801d052a) (w 0x1c005801f07fe 0x1e3c01080230062 0x9ec00280038042 0x1dc40068002800b)) (q (w 0x1e0018429101e 0x14242a180130335 0x1c000801d000a 0x249a000c0230006) (w 0xb40c28b09083a 0x9fc5604003935a 0x55a002cb790ada 0x40d8826514f6)))))))) (q (q (q (q (w 0x56400a4007803a 0x7a005c035004a 0x79c3e2400d83ce 0x8b4015400f8002) (w 0x1441cd82e302c6 0x3a459c81070d66 0x27ec00586e7029e 0x2e00e800d001e)) (q (w 0x1c0ee84c10315 0x1f0c02387a70892 0x19343e888630006 0x3a400585b50b66) (w 0x1e6c3d8800d0062 0x8c00e800f13f6 0x6f43c7400384f6 0x79c3b840038006))) (q (q (w 0xf2001c003000f 0x10a4007827b13f6 0x1f0a001c0070006 0x1e00087c5005e) (w 0x7459c88510c61 0xeec00486e68017 0x1acc07f87710f8a 0x7c3cd84b50016)) (q (w 0x2600080230006 0x19c43a881c71329 0x18f4320859b0de6 0x15bc08180170172) (w 0x51c1f88107127e 0x2e00e84b5029e 0x16cc3eb87d10009 0x241f8800b0b6a)))) (q (q (w 0x1ec43cd84b501d2 0xc3a980310f1e 0x8c0008007003e 0x1f14214803c8007) (w 0x843b880010006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h28 h36 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),Z2390,Z3602⟩,⟨(R Z296 u69 69),(R u21 Z1467 21),Z2676,Z3854⟩,⟨(R Z586 u28 28),Z1796,Z2854,Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),Z2031,(R (R Z3236 u59 59) u64 64),Z4129⟩⟩,⟨⟨(R u1 Z44 1),Z1201,(R u79 Z2426 79),Z3668⟩,⟨Z405,Z1536,Z2697,Z3885⟩,⟨(R Z669 u69 69),(R Z1865 u108 108),(R Z2909 u128 128),Z4026⟩,⟨Z928,(R u57 Z2076 57),Z3333,Z4148⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3761⟩,⟨Z471,(R u96 (R u79 Z1587 79) 96),Z2771,(R Z3928 u36 36)⟩,⟨(R u79 Z754 79),Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4045⟩,⟨(R Z983 u91 91),(R (R Z2191 u44 44) u59 59),Z3446,Z4164⟩⟩,⟨⟨Z176,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2591 u122 122),Z3810⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1703 65) 101),Z2813,Z3953⟩,⟨(R u79 Z810 79),(R u37 Z1969 37),Z3167,Z4100⟩,⟨(R u21 Z1080 21),(R u101 Z2316 101),Z3525,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),Z2411,Z3632⟩,⟨Z333,Z1506,Z2681,Z3873⟩,⟨(R (R Z591 u28 28) u44 44),Z1800,Z2859,Z4009⟩,⟨Z894,Z2045,(R (R Z3262 u123 123) u128 128),Z4133⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1216 96),Z2435,Z3719⟩,⟨(R u65 Z434 65),(R u96 Z1540 96),(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z689,(R Z1869 u108 108),(R u57 Z2924 57),Z4030⟩,⟨Z936,(R u121 (R u106 Z2096 106) 121),Z3351,Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),(R u57 Z2490 57),Z3769⟩,⟨(R u106 Z489 106),(R u79 Z1599 79),Z2791,Z3933⟩,⟨(R u79 Z775 79),(R u37 Z1910 37),(R u57 Z3111 57),Z4049⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2196 u59 59),Z3491,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z182,(R u96 (R u92 Z1432 92) 96),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨(R u27 Z522 27),(R u106 Z1749 106),Z2824,Z3959⟩,⟨Z814,(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),(R Z4107 u36 36)⟩,⟨(R u85 Z1105 85),Z2333,Z3563,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R u79 Z2415 79),Z3644⟩,⟨(R u79 Z344 79),Z1519,Z2685,Z3877⟩,⟨(R Z613 u108 108),Z1811,(R (R Z2881 u52 52) u64 64),Z4013⟩,⟨Z899,Z2050,Z3319,Z4139⟩⟩,⟨⟨Z87,Z1220,Z2450,Z3735⟩,⟨(R u65 Z449 65),Z1544,(R u101 (R u85 Z2746 85) 101),Z3914⟩,⟨Z698,(R u101 Z1889 101),(R u57 Z2928 57),Z4036⟩,⟨(R u27 Z945 27),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3417,(R Z4156 u60 60)⟩⟩,⟨⟨Z141,Z1305,Z2541,Z3780⟩,⟨Z496,(R u96 (R u92 Z1644 92) 96),Z2796,Z3938⟩,⟨Z792,(R u101 Z1934 101),(R u57 Z3124 57),Z4084⟩,⟨Z1038,(R (R Z2221 u108 108) u123 123),Z3510,Z1038⟩⟩,⟨⟨Z186,(R u96 (R u92 Z1438 92) 96),Z2626,Z3829⟩,⟨Z542,Z1754,Z2838,Z3984⟩,⟨(R u96 Z819 96),(R u101 Z1997 101),(R (R Z3206 u122 122) u128 128),(R (R Z4111 u36 36) u60 60)⟩,⟨(R u85 Z1109 85),Z2345,Z3569,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,Z2420,Z3661⟩,⟨Z400,(R u96 Z1529 96),Z2691,Z3881⟩,⟨(R u79 Z645 79),Z1854,Z2888,Z4021⟩,⟨Z922,Z2055,Z3325,Z4144⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1226 96),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z460,(R u27 Z1571 27),Z2766,Z3921⟩,⟨(R Z720 u110 110),(R u101 Z1894 101),(R u121 Z2941 121),Z4041⟩,⟨Z959,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3436,Z4160⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1314 u28 28) u58 58),(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨(R u106 Z504 106),(R u37 (R u1 Z1677 1) 37),Z2804,Z3944⟩,⟨(R u96 (R u79 Z806 79) 96),(R Z1957 u110 110),(R u121 Z3143 121),Z4090⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2281 37),Z3519,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),(R Z2644 u123 123),Z3833⟩,⟨(R u79 Z551 79),Z1765,Z2842,Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3211,Z4125⟩,⟨Z1129,Z2383,Z3575,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),Z2394,Z3608⟩,⟨(R Z298 u69 69),(R u85 Z1490 85),Z2677,Z3861⟩,⟨(R (R Z588 u28 28) u44 44),Z1797,Z2855,Z4003⟩,⟨(R u85 (R u65 Z873 65) 85),Z2042,(R (R Z3258 u123 123) u128 128),(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1203 u32 32),(R u79 Z2427 79),Z3670⟩,⟨Z406,(R u96 Z1537 96),(R u37 (R u21 Z2710 21) 37),Z3886⟩,⟨Z671,(R Z1866 u108 108),(R Z2910 u128 128),Z4027⟩,⟨Z929,(R u57 Z2080 57),Z3337,Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1248 27) 57),(R (R Z2486 u108 108) u128 128),Z3762⟩,⟨Z473,(R u96 Z1588 96),Z2776,Z3930⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4046⟩,⟨Z989,(R (R Z2193 u44 44) u59 59),Z3447,(R Z4165 u60 60)⟩⟩,⟨⟨Z177,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2592 u122 122),Z3816⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),Z2814,Z3954⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1970 37),Z3168,(R Z4104 u36 36)⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3540,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1154,(R u79 Z2412 79),Z3635⟩,⟨(R u79 Z334 79),Z1507,Z2682,Z3874⟩,⟨(R u92 Z594 92),Z1801,Z2862,Z4010⟩,⟨Z896,Z2046,(R Z3263 u123 123),Z4134⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1217 96),Z2437,Z3721⟩,⟨(R u65 Z437 65),(R u96 Z1541 96),(R u101 (R u85 Z2736 85) 101),(R Z3906 u36 36)⟩,⟨Z690,(R Z1870 u108 108),(R u57 Z2925 57),(R Z4031 u60 60)⟩,⟨(R u27 Z941 27),(R u121 (R u106 Z2100 106) 121),Z3353,Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),Z2511,Z3775⟩,⟨Z491,(R u96 (R u92 Z1637 92) 96),Z2793,Z3934⟩,⟨(R u79 Z776 79),(R u37 Z1911 37),(R u57 Z3112 57),(R Z4079 u36 36)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2217 u108 108) u123 123),Z3505,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z183,(R u96 (R u92 Z1433 92) 96),(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨(R u27 Z528 27),Z1750,Z2829,Z3981⟩,⟨(R u96 Z815 96),(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64),(R Z4108 u36 36)⟩,⟨(R u85 Z1106 85),Z2339,Z3564,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),Z2416,Z3645⟩,⟨(R u79 Z346 79),Z1520,Z2687,Z3878⟩,⟨(R (R Z639 u5 5) u15 15),Z1814,(R (R Z2884 u52 52) u64 64),Z4014⟩,⟨Z901,Z2051,Z3321,Z4141⟩⟩,⟨⟨Z88,(R u96 Z1222 96),(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R u65 Z450 65),Z1546,Z2753,(R Z3915 u60 60)⟩,⟨Z703,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4037⟩,⟨Z946,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3432,(R Z4157 u60 60)⟩⟩,⟨⟨Z149,(R (R Z1310 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R u106 Z498 106),(R (R u96 Z1656 96) u128 128),Z2797,Z3939⟩,⟨Z795,(R u101 Z1937 101),(R u121 Z3132 121),Z4087⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2222 u123 123),Z3512,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z187,(R u96 (R u92 Z1439 92) 96),Z2630,Z3830⟩,⟨(R u79 Z543 79),(R u106 Z1755 106),Z2839,Z3992⟩,⟨(R u96 Z822 96),(R u101 Z1998 101),(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4112 u36 36)⟩,⟨(R u85 Z1110 85),(R Z2351 u42 42),Z3570,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u79 Z2421 79),Z3663⟩,⟨Z401,(R u96 Z1530 96),Z2692,Z3882⟩,⟨(R u79 Z647 79),Z1856,Z2898,(R Z4022 u36 36)⟩,⟨Z924,Z2056,Z3327,(R Z4145 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1228 96),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z462,(R (R Z1577 u15 15) u32 32),Z2767,Z3922⟩,⟨(R Z721 u110 110),(R u101 Z1895 101),(R u121 Z2942 121),Z4042⟩,⟨Z969,Z2170,Z3437,Z4161⟩⟩,⟨⟨Z172,(R u92 Z1328 92),Z2579,Z3789⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1678 1) 37),Z2806,(R Z3949 u36 36)⟩,⟨(R u79 Z807 79),Z1958,(R u121 Z3144 121),Z4096⟩,⟨Z1076,(R u37 Z2296 37),Z3521,Z1076⟩⟩,⟨⟨Z287,(R u21 Z1452 21),(R Z2645 u123 123),Z3835⟩,⟨(R u79 Z556 79),Z1782,Z2849,Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,(R (R Z3232 u59 59) u64 64),Z4126⟩,⟨(R u21 Z1130 21),Z2385,Z3577,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1142 21),Z2399,Z3610⟩,⟨(R u79 Z331 79),Z1496,Z2678,Z3866⟩,⟨(R (R Z589 u28 28) u44 44),Z1798,Z2856,Z4004⟩,⟨(R u85 (R u65 Z875 65) 85),Z2043,(R (R Z3259 u123 123) u128 128),Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R Z1206 u32 32),(R u79 Z2428 79),Z3716⟩,⟨(R u1 Z408 1),(R u96 Z1538 96),(R u37 (R u21 Z2716 21) 37),Z3896⟩,⟨Z674,Z1867,(R Z2911 u128 128),Z4028⟩,⟨Z930,(R u57 Z2083 57),Z3339,Z4150⟩⟩,⟨⟨(R u65 Z125 65),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3763⟩,⟨Z476,(R u96 (R u79 Z1589 79) 96),Z2778,Z3931⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),Z3105,(R Z4047 u60 60)⟩,⟨Z990,(R (R Z2194 u44 44) u59 59),Z3456,(R Z4166 u60 60)⟩⟩,⟨⟨Z178,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2594,Z3820⟩,⟨(R u27 Z520 27),Z1712,Z2815,Z3957⟩,⟨(R u79 Z812 79),(R u37 Z1972 37),Z3178,(R Z4105 u36 36)⟩,⟨(R u21 Z1083 21),(R Z2325 u110 110),Z3545,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2413,Z3639⟩,⟨(R u79 Z335 79),Z1517,Z2683,Z3875⟩,⟨(R u92 Z603 92),Z1808,Z2863,(R Z4011 u60 60)⟩,⟨Z897,Z2048,Z3317,Z4137⟩⟩,⟨⟨(R u65 Z70 65),Z1218,Z2439,Z3722⟩,⟨(R u65 Z440 65),(R u96 Z1542 96),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z694,(R u37 Z1873 37),(R u57 Z2926 57),Z4032⟩,⟨Z943,(R u121 Z2102 121),Z3395,Z4154⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u121 Z2516 121),Z3776⟩,⟨(R u106 Z492 106),(R u96 (R u92 Z1638 92) 96),Z2794,Z3936⟩,⟨Z777,(R u37 Z1913 37),(R u57 Z3117 57),(R Z4080 u36 36)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2219 u108 108) u123 123),Z3508,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z184,(R u92 Z1436 92),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨(R u27 Z532 27),(R u106 Z1752 106),Z2832,Z3982⟩,⟨(R u96 Z817 96),(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64),(R Z4109 u36 36)⟩,⟨(R u85 Z1107 85),Z2343,Z3566,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),(R u79 Z2417 79),Z3649⟩,⟨Z379,(R Z1524 u32 32),Z2689,Z3879⟩,⟨(R (R Z642 u5 5) u15 15),Z1817,(R (R Z2885 u52 52) u64 64),Z4017⟩,⟨Z903,Z2052,Z3322,Z4142⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1223 96),(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨Z455,Z1553,Z2764,Z3918⟩,⟨Z718,(R u101 Z1891 101),(R u121 Z2939 121),(R Z4038 u36 36)⟩,⟨(R u27 Z954 27),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3433,Z4158⟩⟩,⟨⟨Z155,(R (R Z1311 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u106 Z500 106),(R u37 (R u1 Z1666 1) 37),Z2802,Z3942⟩,⟨(R u79 Z804 79),(R u101 Z1938 101),(R u121 Z3137 121),Z4088⟩,⟨(R u85 Z1066 85),Z2276,Z3515,(R u85 Z1066 85)⟩⟩,⟨⟨Z188,(R u92 Z1440 92),(R Z2641 u123 123),Z3831⟩,⟨(R u79 Z545 79),(R u106 Z1758 106),Z2840,(R Z3993 u36 36)⟩,⟨(R u96 Z823 96),(R u101 Z1999 101),(R (R Z3209 u110 110) u122 122),(R Z4113 u36 36)⟩,⟨(R u85 Z1111 85),(R Z2354 u42 42),Z3572,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1189,(R u79 Z2424 79),Z3665⟩,⟨Z403,Z1532,Z2693,Z3883⟩,⟨(R u79 Z648 79),Z1860,(R Z2907 u128 128),Z4024⟩,⟨Z925,Z2060,Z3328,Z4146⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3759⟩,⟨Z465,(R u96 (R u79 Z1582 79) 96),Z2768,Z3923⟩,⟨(R Z722 u110 110),(R u101 Z1898 101),(R u121 Z2943 121),Z4043⟩,⟨Z972,Z2181,Z3439,(R Z4162 u60 60)⟩⟩,⟨⟨Z173,(R Z1339 u122 122),(R Z2588 u122 122),Z3791⟩,⟨Z506,(R u101 (R u65 Z1692 65) 101),Z2811,Z3951⟩,⟨(R u79 Z808 79),(R u37 Z1959 37),Z3158,(R Z4097 u60 60)⟩,⟨(R u21 Z1077 21),Z2299,Z3522,(R u21 Z1077 21)⟩⟩,⟨⟨Z288,(R u21 Z1455 21),(R Z2646 u123 123),Z3839⟩,⟨(R Z562 u91 91),Z1785,Z2850,Z4000⟩,⟨(R u21 (R u1 Z849 1) 21),Z2019,(R (R Z3233 u59 59) u64 64),Z4127⟩,⟨(R u21 Z1131 21),Z2387,Z3578,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1143 21),Z2409,Z3611⟩,⟨Z332,Z1500,Z2679,Z3868⟩,⟨(R (R Z590 u28 28) u44 44),Z1799,Z2858,Z4008⟩,⟨Z883,Z2044,(R (R Z3260 u123 123) u128 128),Z4132⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1213 96),Z2429,Z3718⟩,⟨Z429,(R u96 Z1539 96),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z683,(R Z1868 u108 108),(R u57 Z2923 57),Z4029⟩,⟨Z932,(R u121 (R u106 Z2093 106) 121),Z3341,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1268 121),Z2488,Z3764⟩,⟨(R Z484 u42 42),(R u79 Z1595 79),Z2790,Z3932⟩,⟨(R u79 Z774 79),(R u37 Z1908 37),(R u57 Z3106 57),Z4048⟩,⟨Z1001,(R (R Z2195 u44 44) u59 59),Z3488,Z1001⟩⟩,⟨⟨Z180,(R u96 (R u92 Z1431 92) 96),Z2613,Z3823⟩,⟨Z521,(R (R Z1734 u36 36) u42 42),Z2823,(R Z3958 u60 60)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),(R Z4106 u36 36)⟩,⟨(R u21 Z1085 21),Z2332,Z3546,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1159 85),Z2414,Z3641⟩,⟨(R u79 Z343 79),Z1518,Z2684,Z3876⟩,⟨(R u92 Z605 92),Z1809,(R (R Z2880 u52 52) u64 64),(R Z4012 u60 60)⟩,⟨Z898,Z2049,Z3318,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1219 96),Z2444,Z3724⟩,⟨(R u65 Z441 65),Z1543,(R u101 (R u85 Z2745 85) 101),Z3911⟩,⟨Z697,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4033⟩,⟨(R u27 Z944 27),(R u121 Z2106 121),Z3408,Z4155⟩⟩,⟨⟨Z139,Z1293,Z2537,Z3778⟩,⟨(R u106 Z495 106),(R u96 (R u92 Z1643 92) 96),Z2795,(R Z3937 u60 60)⟩,⟨Z790,(R u101 Z1932 101),(R u57 Z3118 57),Z4083⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2220 u108 108) u123 123),Z3509,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z185,(R u96 (R u92 Z1437 92) 96),(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨(R u79 Z539 79),(R u106 Z1753 106),Z2837,Z3983⟩,⟨Z818,(R u101 Z1996 101),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z4110 u36 36)⟩,⟨(R u85 Z1108 85),Z2344,Z3568,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1171 85),(R u79 Z2418 79),Z3651⟩,⟨Z382,(R u96 Z1527 96),Z2690,Z3880⟩,⟨(R (R Z644 u5 5) u15 15),Z1850,Z2886,Z4020⟩,⟨Z906,Z2054,Z3323,Z4143⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1225 96),(R Z2459 u64 64),Z3749⟩,⟨Z459,(R u27 Z1566 27),Z2765,Z3920⟩,⟨(R Z719 u110 110),(R u101 Z1892 101),(R u121 Z2940 121),Z4040⟩,⟨(R u27 Z956 27),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3434,Z4159⟩⟩,⟨⟨Z158,(R (R Z1312 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u106 Z503 106),(R u37 (R u1 Z1672 1) 37),Z2803,Z3943⟩,⟨(R u79 Z805 79),(R u101 Z1941 101),(R u121 Z3138 121),Z4089⟩,⟨(R u85 Z1069 85),(R u37 Z2278 37),Z3517,(R u85 Z1069 85)⟩⟩,⟨⟨Z191,(R u92 (R Z1444 u91 91) 92),(R Z2642 u123 123),Z3832⟩,⟨Z547,Z1761,Z2841,(R Z3994 u36 36)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4124⟩,⟨(R u85 Z1112 85),Z2382,Z3574,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1195,Z2425,Z3666⟩,⟨Z404,Z1533,Z2696,Z3884⟩,⟨(R u79 Z656 79),Z1863,Z2908,Z4025⟩,⟨Z927,Z2064,Z3331,Z4147⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R (R Z2483 u108 108) u110 110),Z3760⟩,⟨Z470,(R u96 Z1583 96),Z2770,Z3926⟩,⟨(R Z723 u110 110),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4044⟩,⟨Z981,Z2185,Z3445,Z4163⟩⟩,⟨⟨Z174,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2589 u122 122),Z3792⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2812,Z3952⟩,⟨(R u96 (R u79 Z809 79) 96),(R u37 Z1961 37),Z3166,(R Z4098 u60 60)⟩,⟨(R u21 Z1078 21),(R u101 Z2313 101),Z3524,(R u21 Z1078 21)⟩⟩,⟨⟨Z293,(R u21 Z1462 21),Z2675,Z3841⟩,⟨Z565,(R Z1788 u36 36),Z2852,Z4001⟩,⟨(R u85 (R u65 Z862 65) 85),Z2025,(R (R Z3234 u59 59) u64 64),Z4128⟩,⟨(R u21 Z1133 21),Z2388,Z3579,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
