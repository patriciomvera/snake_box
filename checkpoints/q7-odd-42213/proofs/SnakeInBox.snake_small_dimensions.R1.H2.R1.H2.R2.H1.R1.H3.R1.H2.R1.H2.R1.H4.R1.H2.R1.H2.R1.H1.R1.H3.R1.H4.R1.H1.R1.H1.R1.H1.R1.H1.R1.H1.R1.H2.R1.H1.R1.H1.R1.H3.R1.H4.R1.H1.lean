import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2755337 : Store4 := (node (node (node (node (node (lf 57349) (lf 11215908654132681342992) (lf 14765695172) (lf 3244337)) (node (lf 96216999387271) (lf 68723839311925) (lf 69825364451415) (lf 3178845)) (node (lf 990879889489084556) (lf 869298094524989600) (lf 1621353597059760200) (lf 139649252048936)) (node (lf 127004935774343) (lf 6241787981) (lf 16980476092) (lf 127004935774343))) (node (node (lf 13221798021) (lf 3691421747) (lf 6376104027) (lf 3440955)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 14967038159) (lf 3506533)) (node (lf 999903581619536014) (lf 125908377247941) (lf 1957999) (lf 999903581619536014)) (node (lf 828759099802173604) (lf 5436465223) (lf 3252619) (lf 828759099802173604))) (node (node (lf 2751537159) (lf 34638307680295) (lf 53332555767837) (lf 3227973)) (node (lf 1237015) (lf 69823350956079) (lf 1013431976446263456) (lf 3309935)) (node (lf 55528894308389) (lf 127007486189767) (lf 130857723101360) (lf 55528894308389)) (node (lf 7315234853) (lf 44535388905489) (lf 3277079) (lf 7315234853))) (node (node (lf 110512261111941) (lf 105565532897448) (lf 139103322218709) (lf 3342667)) (node (lf 18790662152) (lf 12819292335) (lf 129757741613220) (lf 3539325)) (node (lf 30239724216359) (lf 12101532530700077023240) (lf 8523849851) (lf 30239724216359)) (node (lf 7449468967) (lf 14027432081) (lf 3309863) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 1540282755446358086) (lf 3375413)) (node (lf 13892706439) (lf 68723570810925) (lf 12913288357382577635406) (lf 3211615)) (node (lf 990895282853224588) (lf 55531042054213) (lf 68726792429613) (lf 1638472)) (node (lf 1035927981128999046) (lf 5167947789) (lf 2089087) (lf 1035927981128999046))) (node (node (lf 4764803079) (lf 3691405331) (lf 8255168603) (lf 3162431)) (node (lf 10335994003) (lf 139101174472861) (lf 1843297) (lf 3424615)) (node (lf 12953329809) (lf 1026932878649892996) (lf 1648378493358686254) (lf 12953329809)) (node (lf 828759099802157192) (lf 7449731143) (lf 3350935) (lf 828759099802157192))) (node (node (lf 2751537157) (lf 1396146124410372118) (lf 68725718556749) (lf 3342663)) (node (lf 5838659591) (lf 11732696719620923932718) (lf 59930430971973) (lf 3391859)) (node (lf 10773132750418941878276) (lf 127008023109831) (lf 1007699) (lf 10773132750418941878276)) (node (lf 15906250925) (lf 12396644407632502292496) (lf 3473689) (lf 15906250925))) (node (node (lf 1155085) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3391829)) (node (lf 12550643867) (lf 1441187619047702576) (lf 57731273252903) (lf 3441023)) (node (lf 56627600613383) (lf 972891882211819716) (lf 8523833403) (lf 56627600613383)) (node (lf 12819226791) (lf 5839167571) (lf 3457321) (lf 12819226791)))) (node (node (node (lf 303109) (lf 97318390276241) (lf 999917878962077846) (lf 3359031)) (node (lf 10035389073414974177288) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3440993)) (node (lf 12819112087) (lf 11953868503918762827780) (lf 16980484325) (lf 1835104)) (node (lf 22542605918217) (lf 14832771277) (lf 1720444884831944766) (lf 22542605918217))) (node (node (lf 10134560903) (lf 4094074917) (lf 1810525) (lf 3375425)) (node (lf 237573) (lf 139100905906333) (lf 193520556818524) (lf 3211625)) (node (lf 123705863938193) (lf 56630687899719) (lf 16040911023) (lf 123705863938193)) (node (lf 1532079) (lf 16040730831) (lf 3547567) (lf 1532079))) (node (node (lf 4899086345) (lf 12416639127) (lf 105181121517887267174711324) (lf 3457353)) (node (lf 10256777044238822162438) (lf 140200686117051) (lf 13134550210374361710628) (lf 3449251)) (node (lf 125906229469349) (lf 963883583378350214) (lf 679987) (lf 125906229469349)) (node (lf 12684992653) (lf 15101206735) (lf 3293467) (lf 12684992653))) (node (node (lf 95118293082253) (lf 1548349) (lf 139103053652125) (lf 3539285)) (node (lf 12550627475) (lf 175926223011888) (lf 13208364209916567371846) (lf 98966515908636)) (node (lf 10846928735012546469894) (lf 972891882211819656) (lf 68726792364093) (lf 10846928735012546469894)) (node (lf 35737416622121) (lf 5839151123) (lf 3195179) (lf 35737416622121)))) (node (node (node (lf 11074084997) (lf 11879686289) (lf 123709622493385) (lf 3506487)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 15101321423) (lf 3375461)) (node (lf 855771900466610318) (lf 125907840344261) (lf 16980484269) (lf 139653412798566)) (node (lf 10920940892388331929608) (lf 13758931085) (lf 3162371) (lf 10920940892388331929608))) (node (node (lf 11208417415) (lf 12349513892) (lf 68725718605909) (lf 3506497)) (node (lf 696325) (lf 35738356244535) (lf 1013431976714764496) (lf 3342701)) (node (lf 29140078370853) (lf 12027664488512367419398) (lf 1144045712428351662) (lf 29140078370853)) (node (lf 4094042157) (lf 53331750412361) (lf 3326223) (lf 4094042157))) (node (node (lf 110510650499207) (lf 106115288719529) (lf 139103053766869) (lf 3195211)) (node (lf 14429642887) (lf 140200686117039) (lf 15839568068) (lf 3391869)) (node (lf 810742502202318980) (lf 57729796874249) (lf 2089143) (lf 810742502202318980)) (node (lf 3288719399) (lf 14027432137) (lf 3309861) (lf 3288719399))) (node (node (lf 918828891648401540) (lf 68723570860085) (lf 69825498701915) (lf 3473751)) (node (lf 6241624093) (lf 869299194305118384) (lf 57731273498697) (lf 117659019165736)) (node (lf 96218610196615) (lf 1794253) (lf 14020088513050138345532) (lf 96218610196615)) (node (lf 26941055115281) (lf 1531274456545771588) (lf 3326251) (lf 26941055115281))))) (node (node (node (node (lf 141838207991812) (lf 106114751783081) (lf 120960776315076) (lf 3309873)) (node (lf 11745239183) (lf 35738221912093) (lf 69825364418639) (lf 3277149)) (node (lf 990895282853224602) (lf 1613893) (lf 1621353597059530792) (lf 1474612)) (node (lf 100617059360903) (lf 7315529805) (lf 16980345020) (lf 100617059360903))) (node (node (lf 882795696314450053) (lf 3959857203) (lf 6241869907) (lf 3178813)) (node (lf 188435) (lf 139101174472885) (lf 17114587351) (lf 3539301)) (node (lf 10805813393) (lf 117111747289221) (lf 69826438291535) (lf 10805813393)) (node (lf 792726454291169416) (lf 6376005711) (lf 3260675) (lf 792726454291169416))) (node (node (lf 4899020807) (lf 34638307581975) (lf 68725987057741) (lf 3293509)) (node (lf 3691175955) (lf 69823216705591) (lf 1013430876934635680) (lf 3342703)) (node (lf 55528088969221) (lf 113812943986823) (lf 15973613744) (lf 55528088969221)) (node (lf 7315365933) (lf 53331750395921) (lf 3375385) (lf 7315365933))) (node (node (lf 110512261177481) (lf 4228358203) (lf 123709890928797) (lf 3391821)) (node (lf 1270046982634954770) (lf 17114325167) (lf 1892455) (lf 3359103)) (node (lf 56628003282983) (lf 12101532530700077006856) (lf 8389615707) (lf 56628003282983)) (node (lf 4228243471) (lf 15101206729) (lf 3375401) (lf 4228243471)))) (node (node (node (lf 73733) (lf 12953460911) (lf 1540282755446358038) (lf 3391797)) (node (lf 13892968591) (lf 68723570810909) (lf 123710025195735) (lf 3318163)) (node (lf 10805797015) (lf 46734143692805) (lf 68726792233005) (lf 1736788)) (node (lf 1035927981531652230) (lf 7315628109) (lf 69826438225983) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 11289668611578937106450) (lf 104576584825608357357961242) (lf 3211583)) (node (lf 237587) (lf 103915996946589) (lf 53332690051153) (lf 3457383)) (node (lf 15100813457) (lf 1026937276964839556) (lf 1648386740299874350) (lf 15100813457)) (node (lf 483375) (lf 7449862223) (lf 3416479) (lf 483375))) (node (node (lf 4899020805) (lf 1396149973036613654) (lf 68725718556701) (lf 3375433)) (node (lf 5838921751) (lf 11732696719070832541742) (lf 59930430971941) (lf 3506547)) (node (lf 10773348927599370608644) (lf 118211393151111) (lf 1007667) (lf 10773348927599370608644)) (node (lf 12684992677) (lf 123709085573321) (lf 3490073) (lf 12684992677))) (node (node (lf 24740957921293) (lf 12819341499) (lf 139103053717709) (lf 3424597)) (node (lf 14698127515) (lf 1441187619047702576) (lf 61029808365639) (lf 3506559)) (node (lf 30239724199943) (lf 7969930299079227113608) (lf 8255135803) (lf 30239724199943)) (node (lf 11745419407) (lf 6107603027) (lf 3506473) (lf 11745419407)))) (node (node (node (lf 565253) (lf 11879686313) (lf 123709622509781) (lf 3408183)) (node (lf 10035389090457605750796) (lf 106115557187765) (lf 140202833862871) (lf 3490145)) (node (lf 12819112079) (lf 11953940561512800755716) (lf 15906676941) (lf 126459138850916)) (node (lf 10920688686960707141640) (lf 15906513101) (lf 1720444884026638398) (lf 10920688686960707141640))) (node (node (lf 11208302727) (lf 1387141674136125476) (lf 53332555817045) (lf 3408193)) (node (lf 434205) (lf 9298023808194401697964) (lf 193520556818512) (lf 3228009)) (node (lf 123708011454621) (lf 47833655336967) (lf 17114718415) (lf 123708011454621)) (node (lf 12483674284) (lf 14966972559) (lf 3383707) (lf 12483674284))) (node (node (lf 40134926016521) (lf 855785096552431766) (lf 123709890978005) (lf 3490121)) (node (lf 12282159251) (lf 106115691372719) (lf 13134568224772871192612) (lf 3187075)) (node (lf 125905424130181) (lf 1646665) (lf 1666398938913718322) (lf 125905424130181)) (node (lf 15906349229) (lf 123709085573265) (lf 3326235) (lf 15906349229))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 9298167940976811278492) (lf 3359063)) (node (lf 14698111123) (lf 106115691389105) (lf 13208364209916567371814) (lf 123155772080156)) (node (lf 10847144907794660253702) (lf 745551) (lf 1711436586065690716) (lf 10847144907794660253702)) (node (lf 26941189333009) (lf 6107586579) (lf 3244331) (lf 26941189333009)))) (node (node (node (lf 13221568645) (lf 12953460905) (lf 123159866687700) (lf 3522871)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 17114603743) (lf 3391845)) (node (lf 999887088542466190) (lf 125908377215173) (lf 15906480301) (lf 2064508)) (node (lf 10920940892388331913224) (lf 14832738445) (lf 3187075) (lf 10920940892388331913224))) (node (node (lf 7305658333200028598407) (lf 12617949348) (lf 68725718605853) (lf 3522881)) (node (lf 696373) (lf 69823350956091) (lf 8302034753247350751392) (lf 3211631)) (node (lf 24741763391493) (lf 12027736546106405347334) (lf 15973843152) (lf 24741763391493)) (node (lf 7315267629) (lf 44535523123217) (lf 3457297) (lf 7315267629))) (node (node (lf 110512261111943) (lf 106115288703145) (lf 121510733455517) (lf 3244363)) (node (lf 14429905047) (lf 17114341567) (lf 15839568036) (lf 3416479)) (node (lf 1026915284316102788) (lf 12101532530700077023300) (lf 1892567) (lf 1026915284316102788)) (node (lf 4228259887) (lf 114912724066449) (lf 3326245) (lf 4228259887))) (node (node (lf 918828892453707908) (lf 68723570860061) (lf 53332690001999) (lf 3490135)) (node (lf 103914386186381) (lf 869299194305118368) (lf 57731273498665) (lf 125355600674856)) (node (lf 127005338443943) (lf 14631420108) (lf 1711436585126035516) (lf 127005338443943)) (node (lf 35737416605713) (lf 120960776315076) (lf 3391789) (lf 35737416605713))))) (node (node (node (node (lf 1204357) (lf 97318524493969) (lf 1761367) (lf 3326257)) (node (lf 13892722831) (lf 68723839311917) (lf 12913153249393756520526) (lf 3293533)) (node (lf 8117414157133615939724) (lf 46734412161093) (lf 1941613) (lf 1490998)) (node (lf 127005338427527) (lf 6241755205) (lf 139104060407996) (lf 127005338427527))) (node (node (lf 1105927) (lf 3557187603) (lf 8255152219) (lf 3277117)) (node (lf 1812127763) (lf 106115557073053) (lf 17114587343) (lf 3359079)) (node (lf 12953329821) (lf 125908377182341) (lf 69826438291503) (lf 12953329821)) (node (lf 828755251310133384) (lf 7449747535) (lf 3293443) (lf 828755251310133384))) (node (node (lf 40134925950983) (lf 1396149973036711974) (lf 53332555702301) (lf 3342661)) (node (lf 5838659603) (lf 69823216672815) (lf 6913040483) (lf 3482023)) (node (lf 55528894341157) (lf 118210990497927) (lf 15839396016) (lf 55528894341157)) (node (lf 90673421238059478307602444) (lf 53331750363153) (lf 3408153) (lf 90673421238059478307602444))) (node (node (lf 900799099506311300) (lf 4094124083) (lf 139103322218701) (lf 3178833)) (node (lf 1270064574820999186) (lf 1581121) (lf 61029942616135) (lf 3383707)) (node (lf 30239321546759) (lf 119310502125765) (lf 8389615675) (lf 30239321546759)) (node (lf 7449600047) (lf 14027399313) (lf 3408169) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 11879702673) (lf 1540278906820018198) (lf 3473717)) (node (lf 44533509398537) (lf 68723570745373) (lf 140202833862875) (lf 3375457)) (node (lf 10805797007) (lf 55530236715013) (lf 1639370194458083372) (lf 138552693194836)) (node (lf 1384489) (lf 100344827939109294114897932) (lf 1720444884832075870) (lf 1384489))) (node (node (lf 4764917767) (lf 1482805) (lf 14967070875) (lf 3277119)) (node (lf 434195) (lf 139100905971885) (lf 1585320401457348688) (lf 3506535)) (node (lf 15101075617) (lf 1630279) (lf 17114718439) (lf 15101075617)) (node (lf 163831125229612) (lf 7449731087) (lf 3449251) (lf 163831125229612))) (node (node (lf 40134925950981) (lf 11437260579116744491030) (lf 68725718491165) (lf 3408201)) (node (lf 47832446984211) (lf 106115691405495) (lf 13134568226422340206660) (lf 3539315)) (node (lf 99517413531813) (lf 127007486173319) (lf 811091) (lf 99517413531813)) (node (lf 11611185293) (lf 14027448521) (lf 3522841) (lf 11611185293))) (node (node (lf 42333143965709) (lf 12685107355) (lf 121510330736797) (lf 3473749)) (node (lf 120407060603027) (lf 175926223028284) (lf 61029808365607) (lf 3539327)) (node (lf 56628540203047) (lf 936859236700815496) (lf 2072701) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 3522857) (lf 8781505959783715618958)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 119311441764553) (lf 3424567)) (node (lf 10035389090457605750792) (lf 106115557187741) (lf 15101321431) (lf 3514795)) (node (lf 14966595727) (lf 11953940565911115702276) (lf 15906676909) (lf 1867876)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 14093884496544365527102) (lf 10920940892388331929636))) (node (node (lf 13355786375) (lf 103366442524836) (lf 68725987057755) (lf 3440961)) (node (lf 696349) (lf 9298023808194401632412) (lf 193520556802128) (lf 3178861)) (node (lf 123708011454609) (lf 56630687948871) (lf 17114718383) (lf 123708011454609)) (node (lf 1417261) (lf 8781650092566125265038) (lf 3211535) (lf 1417261))) (node (node (lf 4899282953) (lf 106115288719541) (lf 139103322218715) (lf 3539273)) (node (lf 14429642899) (lf 12953575607) (lf 13134568226422339960868) (lf 3219847)) (node (lf 125906229502117) (lf 40136939708425) (lf 2089191) (lf 125906229502117)) (node (lf 15906218125) (lf 14027448465) (lf 3178789) (lf 15906218125))) (node (node (lf 95118293049477) (lf 35738222026781) (lf 1826911) (lf 3408215)) (node (lf 14698373275) (lf 106115557171377) (lf 13208337187768711561254) (lf 126454307012636)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 1711436586065690684) (lf 10847144912193109417990)) (node (lf 35737416622097) (lf 1744981) (lf 3260715) (lf 35737416622097)))) (node (node (node (lf 11074117765) (lf 11879653521) (lf 119311374647496) (lf 3359035)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 14967070935) (lf 3424613)) (node (lf 999903581619568790) (lf 117111478853765) (lf 139104127590573) (lf 2080894)) (node (lf 92919941079177) (lf 15906480269) (lf 3195139) (lf 92919941079177))) (node (node (lf 1122313) (lf 103366442524836) (lf 53332555767885) (lf 3547567)) (node (lf 5704687645) (lf 35738356211759) (lf 1013431976714764448) (lf 3244399)) (node (lf 55528357437477) (lf 12027736550504854511622) (lf 15973843120) (lf 55528357437477)) (node (lf 4094009381) (lf 53331750412305) (lf 3522833) (lf 4094009381))) (node (node (lf 92918464454789) (lf 105565532897460) (lf 139103053766813) (lf 3260747)) (node (lf 963870385950048390) (lf 12819325111) (lf 15369535652) (lf 3441021)) (node (lf 1026919682631049348) (lf 12101424440460528091144) (lf 1892535) (lf 1026919682631049348)) (node (lf 7449485359) (lf 15101206733) (lf 3211559) (lf 7449485359))) (node (node (lf 1216014783430647814) (lf 35738221977645) (lf 69825498701911) (lf 3539287)) (node (lf 121506572230797) (lf 869299194305052832) (lf 57731273269289) (lf 126455112319016)) (node (lf 100616656707719) (lf 1679437) (lf 139104127525053) (lf 100616656707719)) (node (lf 35737416572945) (lf 14765719765) (lf 3178801) (lf 35737416572945))))) (node (node (node (node (lf 9798992004) (lf 11879702697) (lf 52232641372183) (lf 3227955)) (node (lf 11745222791) (lf 68723839311901) (lf 12913288357932669026382) (lf 3342685)) (node (lf 990895282651873420) (lf 55530505183301) (lf 68726792429645) (lf 1572928)) (node (lf 127005875298439) (lf 7315497029) (lf 139104060407996) (lf 127005875298439))) (node (node (lf 2617319431) (lf 3959873587) (lf 6376087635) (lf 3309885)) (node (lf 10403111059) (lf 139101174472877) (lf 9371954918371161194702) (lf 3408231)) (node (lf 15100813469) (lf 954875284611965060) (lf 69826438094895) (lf 15100813469)) (node (lf 828759099802173576) (lf 6375989319) (lf 3326211) (lf 828759099802173576))) (node (node (lf 1140924421) (lf 1396149973036711958) (lf 68725987057693) (lf 3227975)) (node (lf 3691175943) (lf 11732417495893935570990) (lf 1876069) (lf 3359091)) (node (lf 55528357404677) (lf 127007083520135) (lf 1007715) (lf 55528357404677)) (node (lf 11879686309) (lf 12396576851988690042896) (lf 3424537) (lf 11879686309))) (node (node (lf 900812293645844612) (lf 4228341811) (lf 123709890863261) (lf 3375445)) (node (lf 10537361555) (lf 35738356260913) (lf 61029942616103) (lf 3408255)) (node (lf 56628540153895) (lf 119310502109321) (lf 8523833435) (lf 56628540153895)) (node (lf 11879702695) (lf 15101206673) (lf 3424553) (lf 11879702695)))) (node (node (node (lf 106501) (lf 106114751766697) (lf 1540282755446259734) (lf 3522869)) (node (lf 10035244958226898321416) (lf 95507501207548606221221916) (lf 15101321435) (lf 3408225)) (node (lf 12819112091) (lf 55531042086981) (lf 1639378441399271468) (lf 1753174)) (node (lf 26940786663461) (lf 14027432133) (lf 1720444884832075838) (lf 26940786663461))) (node (node (lf 4765048839) (lf 3557187621) (lf 122060556427418) (lf 3350935)) (node (lf 696339) (lf 139100905971869) (lf 1585320401457348688) (lf 3539303)) (node (lf 106113677893777) (lf 47834058006599) (lf 16040911055) (lf 106113677893777)) (node (lf 1433773) (lf 14966989007) (lf 3514795) (lf 1433773))) (node (node (lf 2751602697) (lf 12819308727) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 47832446984199) (lf 12953575611) (lf 13134568226422340206628) (lf 3252619)) (node (lf 99517145063557) (lf 127008023044231) (lf 811059) (lf 99517145063557)) (node (lf 15906218149) (lf 114912858284177) (lf 3162395) (lf 15906218149))) (node (node (lf 86321394720901) (lf 104466222637210) (lf 139103053717661) (lf 3490133)) (node (lf 120409073885339) (lf 175926223028272) (lf 61029808136231) (lf 1179664)) (node (lf 56628540137479) (lf 972888033719779464) (lf 68727732019293) (lf 56628540137479)) (node (lf 1450033) (lf 6107619411) (lf 3162411) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 12953460909) (lf 123709622509769) (lf 3473719)) (node (lf 10035389090457605734408) (lf 139101174472891) (lf 140202833862863) (lf 3539297)) (node (lf 12819062927) (lf 117111747322053) (lf 16980484301) (lf 1884262)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 140203706269886) (lf 10920940888539839889416))) (node (node (lf 13355835527) (lf 12617973941) (lf 53332555816989) (lf 3473729)) (node (lf 434181) (lf 1564735) (lf 123709890961569) (lf 3309933)) (node (lf 1351717) (lf 56630687883271) (lf 16040714415) (lf 1351717)) (node (lf 3288703013) (lf 1712209) (lf 3293455) (lf 3288703013))) (node (node (lf 92918464454791) (lf 101717107974313) (lf 123709890977949) (lf 3162443)) (node (lf 12282159239) (lf 12953575599) (lf 130307497435301) (lf 3375485)) (node (lf 125906229436549) (lf 44535120453641) (lf 2089175) (lf 125906229436549)) (node (lf 1433647) (lf 123709085556937) (lf 3227941) (lf 1433647))) (node (node (lf 112711552966797) (lf 68723839311931) (lf 53332690034775) (lf 3424599)) (node (lf 1286173) (lf 7121298999747529801888) (lf 130857387475110) (lf 1277980)) (node (lf 100617059377319) (lf 1695949) (lf 1711436586065559612) (lf 100617059377319)) (node (lf 35737416605737) (lf 6241820741) (lf 3309867) (lf 35737416605737)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 123159866687688) (lf 3391803)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 17114587355) (lf 3457381)) (node (lf 999903581619568782) (lf 125907571875973) (lf 1135037413527748780) (lf 999903581619568782)) (node (lf 101716705222823) (lf 1695823) (lf 3227907) (lf 101716705222823))) (node (node (lf 1140924423) (lf 1499191) (lf 68725987057749) (lf 3178821)) (node (lf 10182981059645553131524) (lf 69823350956087) (lf 1013431976714698912) (lf 3285391)) (node (lf 29139809902597) (lf 118211393167559) (lf 130857723101360) (lf 29139809902597)) (node (lf 3020201997) (lf 53331750395977) (lf 3277077) (lf 3020201997))) (node (node (lf 110510650499205) (lf 101717040857256) (lf 123709890928845) (lf 3293515)) (node (lf 188425) (lf 17114325179) (lf 129757741613220) (lf 3506557)) (node (lf 1368103) (lf 12101532526851584983048) (lf 1761463) (lf 1368103)) (node (lf 4228243495) (lf 123709085556881) (lf 3227943) (lf 4228243495))) (node (node (lf 9731956871) (lf 35738221977629) (lf 69825498701903) (lf 3359067)) (node (lf 846764701413228684) (lf 869299194036617376) (lf 57731139051561) (lf 1376296)) (node (lf 127005875314855) (lf 5436448837) (lf 16980476124) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 14497259716) (lf 3211569) (lf 11215841098488869093392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bda38fc3310811 0x9fc2c2872188de 0x1b44348472384e2 0x53c11e47258b8e) (w 0x1ca62b085908e4f 0xfe2395c3e90815 0x6ca396c5730a92 0x1642168c2d105b2)) (q (w 0x1b6c34d472f8a92 0x16cc339840e8e63 0x19ca399c0e10b86 0x1cde32587358dca) (w 0x170c39cc6e50c21 0x1cf636d86d88e77 0x12c42b9873f8d1e 0x1d0e28384430e83))) (q (q (w 0x1d1602080490005 0x102c3a3c7350b85 0x91a3a4c05101c2 0x18643a5c5910a96) (w 0x19ec2d685af0dd2 0x154420545ad8cee 0x1d3611082468b5f 0x10423a7c6e50dc5)) (q (w 0xffa3a8c491067e 0xb5c0d94753863a 0x13142784755859e 0x19cc37286668eaf) (w 0x1c4409687068eb3 0x1d7636d86328eb7 0x19623afc53503d9 0xf8c25c47618daa)))) (q (q (q (w 0x1d96372868c8ec7 0x1da625987678dc6 0x1b1e2d986c70aa5 0x19e23b5c3450075) (w 0x13423b6c6ab0d8a 0x1b6c334476f8a9a 0x1dce28884d88ee3 0x1a4a3b2c7650ce5)) (q (w 0x1dd631c86938d2a 0x19aa3bbc75d0c15 0x15242c6466b8da2 0x1dee18b83fa8ef3) (w 0x16423bec3450821 0x1b94318477f857e 0x1e0e39c86308f03 0xc023c2c20f0365))) (q (q (w 0x184412247878436 0x88c2c682ca8f13 0x14442c3478b8a96 0x17dc345865e8f1b) (w 0xbe23c7c1ad06ea 0xd1400347918436 0x1e4e1518582868b 0x17e23cac2710b05)) (q (w 0x13422fcc1ad0b52 0xabc2c147978a9e 0x1e6e23783fc8f33 0x1e761b7838f06e1) (w 0x161a3cfc6db0c15 0x19b23d0c4710a2e 0x8da3d1c69f0d8a 0x5dc12947a5855e))))) (q (q (q (q (w 0x1e063c086e28f4f 0x1ddc17847a985de 0x19be34a866e8f57 0x16423d6c6e50d49) (w 0x119425c47af8ace 0x17de2fb81ac8f63 0x1e623d9c4610b05 0x3b421747b588d2)) (q (w 0x1ede397840a81db 0xbb23dcc21b034d 0x184412447bb8f06 0x1b4436e47bd8b66) (w 0x1f0615f82448f7f 0x1eee15f87bb0489 0xbb43aec75d0db1 0x179c36886348f87))) (q (q (w 0x1f1e21684a68f8b 0x1b823e4c31b09b9 0x1aea3e5c5770b62 0x1f3629483750ec2) (w 0x1b4433b47cf8582 0x1f4620486e90cef 0x1a44327c6d10c9d 0x12cc3eac3610fa7)) (q (w 0x1ba436886148faf 0x1f662c882450c2b 0x17cc3edc6cf0b3d 0xab40d947dd8006) (w 0x179e36885e68fbf 0x196a3efc29b0fbd 0x1f6e1ba80030fb6 0x12d43f0c73f0aed)))) (q (q (q (w 0x1f9611082328fc7 0x10223f3c6d90ae9 0x1b6c32647e988fa 0x117421747eb8cd2) (w 0xafc17747ed81d6 0x1fc611082448fdf 0xa7614e82b10365 0x1642158c14109a1)) (q (w 0x16a42d347f38ece 0xfe42a684cc8b4f 0x16a62d586690d36 0x19ea34dc7350dad) (w 0x1fde30c87f58d2a 0x16cc3fcc68d0961 0x1ff620487fb8ce6 0x1fc23ffc43f07d2))) (q (q (w 0xedc2a14801857e 0x20162b085769007 0x15cc39fc73f0969 0x202616682fa900f) (w 0x12c4405c77505d9 0x203e28984d8901b 0xbb2408c7c30aed 0x1f8425847778eee)) (q (w 0x150c0e4853a8fc3 0x15d2409c53b0a3e 0xa0417888158eba 0x20663fb8248902f) (w 0x206e0658221081e 0x194a3f3c5ab0fcd 0x16c42e646538d2a 0x207615287548b9b)))))) (q (q (q (q (q (w 0x207e092830105fe 0x1bc2410c30907f1 0xedc25a46f1816a 0x19ae33586dc9047) (w 0x20962d0859f0005 0x147a3c4c5b30f11 0x209e29e85430726 0x15da414c0e90239)) (q (w 0x11f43ff482b84e2 0x20b602780e08fff 0x17b2417c3870ae5 0x16c430d45ed8b62) (w 0x20c607481048c37 0x6b22d8c5b10c1d 0x14142b9460f8fba 0x20ce0aa82348fbb))) (q (q (w 0x6b241ac7d30969 0x153c12245f38be6 0x20e62a384cc906f 0xdd241dc05506bd) (w 0xa4c0d9465b8cb6 0xaac14c81b2907b 0xfe42a48576907f 0x16ae2d586690db2)) (q (w 0x127c334c0eb085d 0x210628884da8db3 0x182e30586db0b89 0x1792421c7310c99) (w 0x72c11b48458e62 0x19463628650908f 0x2ec37848498b92 0x212e2a5877e8de3)))) (q (q (q (w 0x16cc30886e30f82 0x1b8e31a82ee8c23 0x382426c54b0b21 0x1664001473b8e76) (w 0x170c07045998b36 0x16ce33985b30b37 0x17242f4c6c50bd1 0x214640c840c909f)) (q (w 0x382429c28705d9 0x1d140018855818e 0x171a2cfc5a10b3e 0x171e31a85a18da2) (w 0x1d1623e87fb0fd1 0x92242bc43107f9 0x137242cc40d0aa2 0x171c070485b864a))) (q (q (w 0x15407045c785e2 0x1f2e3e5863a90bb 0x217e2b082bf1021 0x21860a084ff032d) (w 0x272431c0e70205 0x1b4c2e7486580e2 0x1d603a81088b9f 0x219e20787650965)) (q (w 0x272424c84901c1 0x15443048698432 0x1be423e870090d7 0x21b607380a88df3) (w 0xbbc437c7750969 0x21ce37285e290e3 0x8ca43ac0eb0205 0x1d8434447778eee))))) (q (q (q (q (w 0x1226244876186ea 0xbc2136c26d0565 0x1fdc20642b383fa 0x20f2126c24d10ef) (w 0x72c15a483d853e 0xbbc3c1824a90f3 0x21ee24a84ba8f07 0xbc243ec5ed0329)) (q (w 0xe4c29e487f850e 0x1540cc43938a86 0x220e10582fe9103 0x1ba2442c083013d) (w 0x1fac1b148878da2 0x1efe3df869c8fd7 0x21cc33948898aea 0xa5415281b28ce7))) (q (q (w 0x222e10b8300852b 0xc02446c76d0819 0x734084488f8266 0x148c292878e9123) (w 0x1cde39b835e9127 0x153c34a86ad09e9 0xb4c14a467b8cf6 0x202244ac2ff0602)) (q (w 0x85c10581b3052a 0x19ec1264809912a 0xa7c445424d881a 0x222e1eb84c28cf7) (w 0x133234ec6d10d39 0x14142c047a38f46 0x221e44386a8912b 0xbec18082170ea9)))) (q (q (q (w 0x1aae36286aa912f 0x130244cc4950981 0x12f244dc3d10922 0x1a9244ec48b08ae) (w 0x1b1434f46a590e6 0x8dc13588788d3f 0x20c0f648738472 0x227e074826e90f3)) (q (w 0x40a1b5c30306d5 0x14442c048a181d2 0x220e16888829147 0x1c5a2d3c5a70005) (w 0x14c1b148a582ce 0x22a60418120914f 0x8e2455c07f013d 0x131427948ad82ae))) (q (q (w 0x211e4238238915f 0x28231dc63d0c75 0x7408448b187ce 0xcc426284f49167) (w 0x22de04283b4916b 0x8e41ff831b02b5 0x4b43aa82fe9173 0x1aa636886a89177)) (q (w 0x1362368c46107f9 0x6ca45ec5130632 0x163a45fc2a7052e 0xa8c11b48c18ac2) (w 0x740e6815a9187 0x1d4620b8750918b 0x1e2a45ac4f91169 0x1694001478b8442))))))) (q (q (q (q (q (q (w 0x16762ce80028b4b 0x6b2001c5a30005 0x17c40d645a38bde 0x6b62fa81ac8bdf) (w 0x8aa0e2c5fb0389 0x1874134422b8c0e 0x17d630f82688be3 0xdd2134c62104d1)) (q (w 0x19641ba45fb8cae 0x187632e83748c0f 0xdd230fc65f06e9 0x198c1c643758cc2) (w 0x10ae33f842a871b 0x154a310c6c90aa5 0x1b2c2a946578d9a 0x17c637285f08aa7))) (q (q (w 0x712215c6e50855 0x1b6c2fa41c58db6 0xe3636d838c8beb 0x16ea310c6db0c41) (w 0x1a542e545bb8d8a 0x16f631e85bc8b97 0x168a314c6d30c51 0x1b4c2fd45a38da6)) (q (w 0x167636a859c8bf7 0x181a2f7c6d50bdd 0x1b3c2eb46078daa 0x177e36785de8baf) (w 0x191a31ec6cf0c81 0x1b3c35946418d9e 0x8ae367822a8c8f 0x6b2001c6bf0005)))) (q (q (q (w 0x1afc30e41ad8d7e 0x16de34585b68c3b 0x190a2e8c68b0ba1 0x1a2c34246438d16) (w 0x169634585a48cb3 0x16e230fc68b0c3d 0x18bc2ed45b98c5e 0x174e31785d28bb7)) (q (w 0x8ca302c62f0c09 0x1e7c39881410f2e 0x1bb430d82468c5f 0x197e0a882388cbb) (w 0x13440dd83870f1d 0xccc4124661899e 0x198e205840f07e2 0xc1c03683c10719))) (q (q (w 0x8e21c6c507089a 0xf4425c467f829e 0x1a2e2d6872a8d0b 0xbfa34ac7ab0465) (w 0xc0c20046b385a6 0x1b1613882f08d7f 0x422364c63f0621 0x151c2b946cb918a)) (q (w 0x1b36398873d099e 0x1b3e1f683eb0fb5 0x1342369c83506c5 0xfe42a6823d026e) (w 0x1b6e3b887310dab 0x1b9610a82090365 0x1eba3d5c0c31049 0x29407247af88f2))))) (q (q (q (q (w 0x20d60b388ae814b 0x231e17e889f0dc9 0x232607082430331 0x9140a182270c1d) (w 0x12743f648cb832e 0x39c06a80a88fdb 0x17b42e688c8919b 0x34400185c09193)) (q (w 0x170606385a681a3 0x233e07080b9015e 0x234602480410b4d 0x12c2469c0af119e) (w 0x11e43d788d58ece 0x30c12348d78866 0x5842fc85a7044e 0x6640a1813d02ca))) (q (q (w 0x8a412348d98336 0x236246ec0c311b7 0x1c12468c8dd11a2 0x11e425848d98abe) (w 0x91a470c43311bf 0x4dc11d48e38aa2 0xa440d6862491cb 0x2396472819a8c4b)) (q (w 0xc2df48e78bce 0x4405f80c70007 0x2324070819b11ba 0x23a62f685cd0c36) (w 0xdd246fc43711bd 0x17b446848eb91a2 0x11ac3bd48ed8c36 0x128424e837a91df)))) (q (q (q (w 0x23ce05585a491e3 0x91247ac45907f9 0xc241b148f78a96 0x17c05048f980aa) (w 0x16445548fb80de 0x23f616d82fc9157 0x1df23d5c0c70f55 0x10541fe477d81b2)) (q (w 0x38405885c091ff 0x1d3c2e145c18156 0x186c3a7874a9203 0x12d23a5c6970d1a) (w 0x188c1474903887e 0xe6400f8328851f 0x15da311c1090802 0x9ee13d89058aca))) (q (q (w 0x241e47d88ab000d 0x242606a80d9000d 0x242e0ed81dd0b1d 0x23f2486c5210a81) (w 0x1ad4287490f824a 0x6ec1c189118bf6 0x76447b890a9227 0x168c2fe48f783b6)) (q (w 0x135248bc201122b 0x17ec33249198026 0x143a1e3c3c70ccb 0x169c322491b8376) (w 0x247e0098311123b 0x21e2490c255046d 0x8ac2f9487985c2 0x18141ba422b84ce)))))) (q (q (q (q (q (w 0x76c0ec824a84cf 0x24960a181969247 0x16a2493c1b90af5 0x2412494c507061e) (w 0x4a447e490584ee 0xe00180be9257 0x22ba496c02d09e9 0x13c2497c1dd03b2)) (q (w 0x2482498c3a70756 0xac49649338546 0x18064128600925b 0xc4249ac54f048d) (w 0x1314266493786fe 0x24660a189189273 0x8d249dc3b90cb5 0x114249ec2550546))) (q (q (w 0x209434180af0156 0x1d5249fc65b0c3a 0xa8c11d49418a32 0xaec2b485909287) (w 0x251e1c584cc928b 0xd824a4c27105d9 0xe942c6494b80aa 0xbb24a6c47f0966)) (q (w 0x20e42ba494f8576 0x254605180029073 0xd8a4a9c57109a9 0x10543114955878a) (w 0x255e157879b0246 0x65a42ac04110a9 0x11bc4ab49598022 0x249e0dd892692af)))) (q (q (q (w 0x256e0a180490335 0xcaa4aec1910491 0x8ea1ccc36d0732 0x17b447246cb8d96) (w 0x257e09b84d491cb 0x16a61bf83830b51 0x164235ec6bd0a51 0x15a42c7496188fe)) (q (w 0xffc1ca847292c7 0x259e28c858092cb 0x3f404e4969855a 0xdec25083d50236) (w 0x2724b5c0d900fe 0xed24b6c08507aa 0x2141ea852f0692 0x1adc28643498942))) (q (q (w 0x1b0c294496f8c3e 0xbf44a0854492e3 0x253e13b894e9283 0x25ce0f881f70bed) (w 0xd8a4bac1230ddd 0x253a3e9c4b30fa6 0x1d3c2c849778c76 0x48c48349798c62)) (q (w 0xf944bdc8cd120f 0x25f60fe86ef03de 0x25fe382855f0e1d 0x253a165c62d0595) (w 0x662316c9050eba 0x16924c0c2ef0f8a 0x20924c1c9730162 0x90e12185f3124a))))) (q (q (q (q (w 0x1c3c492c5570e39 0x38406180e4930b 0x18c431a85f10b42 0x159415c822705da) (w 0x25cc47640e584ee 0xd8c2e9865501ca 0x11fc255861f06ea 0x10d42218447057e)) (q (w 0x253c4b940e580aa 0xee431d88e90c3e 0x3943bf87d30dda 0x1054181870900aa) (w 0x10d438583fd0802 0x10c421f84470886 0x2092072c561045a 0x1a7446e88551232))) (q (q (w 0x1b8436e861b0b9a 0x17cc3c785070ae6 0xdd22f8c1f103ee 0x15cc46888e98a0e) (w 0x18d439c873d0bce 0x17c417786310c66 0xafc2b0847f08f2 0x23543bf45f18c5a)) (q (w 0x26142b080e50be2 0x1c1c387871512fe 0x10fc47f870a81cb 0x156c38b45f18862) (w 0x1c54476c4fb0c5b 0x22e2072c70f01ca 0x157c1308753108e 0x246631d82ec9173)))) (q (q (q (w 0x1bdc15781230d95 0x18ec36288e48d97 0x1f563ea84b48d8b 0xb04472c2830bed) (w 0x261e17782f10576 0x9d44bcc97905d9 0xaec2b484511313 0x262e2fd878f0d02)) (q (w 0x1f4a4c6c9570ded 0x1bb42c8498f8d7e 0x664015893e9323 0x16842f380e112b6) (w 0x1a0422889870c6a 0x15427f85fb0c3e 0x25164a2878e927f 0xbb24c3c3eb07f1))) (q (q (w 0x9d44c9c5a10c6a 0xdd43c789958b82 0x7dc37786cb088a 0x1c1c0c681fd03e2) (w 0x24fa365c43100aa 0x195447c8363070a 0x1c6c25586cb0d8a 0xafc02a871509fe)) (q (w 0x1b2e23c847f0e0e 0x173432d88dd0b3d 0x1a5c18683070c36 0x15427f84b50da6) (w 0x1b6c2e288d28b3f 0xabc4ab870b0612 0x1bbc3c789950dee 0x13fc0fe81f103ee)))))))) (q (q (q (q (q (q (q (w 0x23e61ba80550e2a 0x18d439c85e711a1 0xdd447c82ef0c62 0x11e4365859f077e) (w 0x1c5427f871b08fe 0xafc0c6823f04c2 0xc2438546cb8e0e 0x234a47cc7d3131e)) (q (w 0xdd44c586ed0b9a 0x24fe0fb81f1128a 0x10cc21b898d0e15 0x1c6c0fe86ef127e) (w 0x23aa49fc5570e3a 0x18d43d787390bce 0x1b1417786ed0c62 0x23e41c083b9127e))) (q (q (w 0x15438a84ff0862 0x1c743658707057e 0x260c31248eb8aae 0x7c40fb877f0ad2) (w 0x1d3c17688dd10aa 0x18ec30d85cd0d8a 0x23ac25886970d1a 0x155c38e82bf0d96)) (q (w 0x1c2427f805512fe 0x1c1c3878715045a 0x2d437b46c581ca 0x23ae3a785928d97) (w 0x23e617787810b25 0x24fe238845d06f5 0x22e24abc97d0ded 0x25f417748b9882a)))) (q (q (q (w 0x1bdc46985a10c6a 0x25f621e844106ea 0x1bbc1f2897b0d95 0xdea4c1c1ef03fa) (w 0x1bdc38b87ed0692 0x16a405a86ef09f6 0x12d41ba837d0786 0x18e42d0869311a6)) (q (w 0x260c17786330c6a 0x11e445c870b12fa 0x1c1c15f818d08fe 0x22e621888fe8b53) (w 0x152c2ad88a50f81 0x1a3430d874f0efe 0x229645c84b10d2e 0x2294385844112ad))) (q (q (w 0x12cc1d283749173 0x18e42d0869311a6 0x22e417788f90c6a 0x229438588d7087a) (w 0x15a431248b9857e 0xbb43bf81f103ee 0x2d431d874f05de 0x22e425886970d1a)) (q (w 0xafc2d488a50e16 0x1c5411686c512fe 0x3942ab871d0e36 0x1042072c7070e1e) (w 0x91a2d4c90911e2 0x1b1639c874f1096 0x212e2e4865106c5 0xa84097846d0c45))))) (q (q (q (q (w 0x133c2a38578914b 0x1cc40dd81b70372 0x49431145798e7a 0x111c38586f70542) (w 0x17e245cc431087e 0xb0c16283750af2 0x12d42cf83070d1e 0x255e02a84ff0da6)) (q (w 0x15e43a788f70401 0x1954326864b0c36 0x1ce4491820092fb 0x3842e285c30af2) (w 0x134442281969307 0xcf4422c4c502ce 0x20940a1830d06be 0x25f44c180c3018e))) (q (q (w 0x196c1ba86410c0a 0x13fc4ab83c5077e 0x232434b460580aa 0x15427f84b50b3e) (w 0xb0c16285f89193 0x17a42b988d10a12 0x170c2e4873d0e72 0x25aa468c5610b8a)) (q (w 0x188c004800708b6 0x254415088cd114a 0x234c2e0870b0dee 0x4a4468885501c2) (w 0xefc3778375043e 0x22e430288c9078a 0x8b423f847911b2 0x13fc07282e50e1e)))) (q (q (q (w 0x261438480550e2a 0x181615089208b83 0x188c1e2812f0ddd 0x1c2c37b898f0542) (w 0x1c24218843f088e 0x7941618242914b 0x163439480c30a12 0x1d3c42a80e10ae6)) (q (w 0x1a342e685ed0e7a 0x229425886970d1e 0x15842e0855f0e0a 0x1c5427f80e50e1e) (w 0x90e4c2870900aa 0xcf22e0c4310b05 0x1eb441a864110aa 0x1a342c5865b0b9a))) (q (q (w 0x12d42cf83070d2e 0x15427f87d50da6 0x65a2cfc47908fe 0x17042cf48a58d4a) (w 0x1c6c151898511b2 0x1c3c07287090486 0x4a44a0459f8e2a 0xedc1e286ef1173)) (q (w 0xa8c38481ef0b3e 0x167e07282430e36 0x11fc38488c90e29 0x259c3aa48c988f2) (w 0x87c094894185fa 0x23244abc3c50dde 0x1c3c46c85c10b3e 0x1c6c15189850e12)))))) (q (q (q (q (q (w 0x65a2cfc0e50486 0x1c5c09b88c982ce 0x1a5c2f6855b0476 0x255c02a84ff095e) (w 0x167c49987050b82 0x1c24121871b0546 0x90e072870f0e2a 0x92a257c5051219)) (q (w 0x169c474459f8e76 0x1a3c39e80ab0ae6 0x13542a7895c8b83 0x1b7430d869d099a) (w 0xe0c1bf85730dc2 0x37c2e084b5078e 0x1241a985610be2 0x1c6a2e0c04f0082))) (q (q (w 0x1cee094821f1282 0xdfc2b987bf0999 0x1cec47685c08f7f 0x27c37b8083107a) (w 0x87c1f2812912f6 0x1c5401e804f0dde 0x1efe28387be8b83 0xce40a188a509e9)) (q (w 0x131406180c70b4e 0xb0c2fb48a582ce 0x1ce42bc89230496 0x3842e285c311a2) (w 0xdd430f8641114a 0x201a2bcc1670cb6 0x13142bc85070f7e 0x15842f8855b0e2e)))) (q (q (q (w 0x20d22bcc3530e1e 0x1ce43d6824b0b16 0x1efe0b380e10b86 0x196c1ba86411149) (w 0x6dc2c588ca900f 0x239c0cb883511ee 0x186c2f687ad0e9e 0x12d434b868d0d22)) (q (w 0x1efc06380c302ce 0x87c09482fc914b 0x22941e186ef1197 0x14643aa87bf100e) (w 0x10c42ad85810e2e 0x15e438d82a30b06 0x236423c847f06a6 0x1c6a2bcc9850e1e))) (q (q (w 0x1efe21885f10f26 0x201e10f83e51171 0x11e42e088ed0af1 0x1c5446c898508fe) (w 0x15e612180e50e1e 0x13ec41a83a909e9 0x17da2e0c167098a 0x169428482c3058a)) (q (w 0x1632452c5730b22 0x1a343a785430a42 0x22e62b085f10962 0x170427a86490671) (w 0x1a342e687ad11a6 0xce60b384c50d2e 0x22e438d82a30e75 0x87c4c2870f0af2))))) (q (q (q (q (w 0x13c37783e501ca 0xcb4208473b8486 0x1eb407084f50182 0x22e634b868d0b9a) (w 0x16a2468c5f10961 0x160c22c837b067e 0x234438d82a311de 0x1c5c26281671172)) (q (w 0x22e620a87530ab6 0x215405780b91149 0x1a342e6873d0e9e 0x17c446886970d1e) (w 0x173442a45f18ac2 0x1efc25886970672 0x22e4385855b0e2e 0x1cec47683530e1e))) (q (q (w 0x394387871511b2 0xdea19cc5790486 0xffa39dc3cd07b2 0x16023dfc415062e) (w 0x17c438d82a30a2e 0x1c5447887bf0e16 0x90c2bc833911b2 0x3964c2870f01ca)) (q (w 0xff41ff83950651 0x1f0c4024005800a 0xce646a87288487 0x1f822bcc99301c1) (w 0x186c35745f18ac2 0x20423e1c2450f7f 0xbb2408c447050e 0x11e430f48a5902a)))) (q (q (q (w 0x11e432d48b988fe 0x1e242f148d188fe 0x239e475868c91ab 0x12c2474c6ed0b25) (w 0x213c07048eb8eea 0x12d2476c199109f 0x111c258490d8786 0x85c10581b29283)) (q (w 0x25764b482d092af 0x1b6e36d82710b55 0x2724b3c33f06f5 0x1ce4123497b841a) (w 0xbb42a5897d8c62 0xbc24c1c2871022 0xcac1b7475d8eba 0xafc362436f8f3a))) (q (q (w 0x1b8e2d086e28d8b 0xdc61b8801b06d1 0xbba4c5c32b06d1 0x263615f86c50c62) (w 0x26024c9c7390495 0x9c444a499582ce 0x12c43b3858c912b 0x265e2b0858c8ecf)) (q (w 0x4224ccc5331025 0x11ac2bf499b80e6 0x20c04e499d8a2e 0x20fc11b499f841a) (w 0x268e03f80989343 0x255219ec6490679 0xd5c070495580a2 0xc1c28384cc934b))))))) (q (q (q (q (q (q (w 0x24c649884b2934f 0x1dc4283830f0e59 0x5b4122472d8e7a 0x5bc12449a9857a) (w 0x17dc2f985a50f56 0xe941d084f09357 0x1aec29549319262 0x27c00b809c935b)) (q (w 0x26c60fd82f0935f 0x12ca4d9c2810ae9 0x5c03d49b5878a 0x130200bc09d013e) (w 0xf2e24c807b8796 0x15fa4dbc6210dcd 0x152420549b98a22 0x12c43b2840a9377))) (q (q (w 0x146628c85868ecb 0xbea4dec0830231 0x1d92168c67b05a2 0xc4a4dfc7e10a92) (w 0x15ea189c5990c7e 0x1c4050463f8e7e 0x14540aa84da8e7f 0x270e198840e9383)) (q (w 0xaa44e2c46f0b05 0x1fce3f984b0938f 0x272606280c90b4d 0x272e32d83750cc6) (w 0x2736207876d09e1 0xff23b6c76d09e9 0x193c37449cf8826 0x221c2c749d186c6)))) (q (q (q (w 0x20ce1558832910f 0x11dc4e9c3ef0ec9 0x249c17849d5886a 0x13024ebc285124f) (w 0x10324ecc41707c6 0x96c3c349db8196 0x2776225885e8f0f 0x277e23e82bf0b59)) (q (w 0x100a4f0c5350b2d 0x20ac11d49e3863a 0x27961f384be9057 0x165a4f3c08b0241) (w 0x161a4f4c533092e 0xaa42c149eb8552 0x54412d823c93db 0x27c6192840093df))) (q (q (w 0x279a1ffc31b07fd 0x12942cb49e78932 0xdc44c549f38a66 0x21f643e86a29317) (w 0x66a4fac6210c25 0x8740d349f78bca 0x25964b283fc93f3 0xbb24fdc5310a7d)) (q (w 0x7f4177497d92fa 0x1dfe2b0877e93fb 0x12fa4ffc28710bd 0x4ac2604a018266) (w 0x3641a584109407 0x28161ee84c28697 0x23ba503c05101c1 0x12543be4a09882a))))) (q (q (q (q (w 0x283623183fc9417 0x283e09982a10205 0x10ba3c3c2a30f0d 0x12342174a118916) (w 0xfee1c783fa9427 0x285623381270975 0x280a50bc2bf048d 0x186c4744a038936)) (q (w 0x28663b4859291d3 0xf8450dc0730141 0x287e157878c943b 0x150a510c2af1145) (w 0x14cc2a14a23879a 0x289e1178620944b 0xcaa514c28105d9 0xda61b48371072e))) (q (q (w 0x26661bb83d11331 0x227a515c5af0491 0x6cc41f8a2d85be 0x28c610c820d145f) (w 0x28ce23380730201 0x14f23c2c2030f09 0x161c14e8531040e 0xcc40c8835e946b)) (q (w 0x10841ba4191916a 0xb143c74a378716 0x840ac4a398586 0x28ee26d84d90396) (w 0x6960d481e70349 0x13c427a81e102e1 0x79e1e788b682e3 0x28f621f85610ecd)))) (q (q (q (w 0x28422d5c43f0b55 0x16bc1234a1188aa 0x28fe39a87390196 0x1eda520c45f0ef5) (w 0x1d923dbc2bf08fa 0xa1c3f04a43887e 0x223427a4a45888e 0x291e20a8752911b)) (q (w 0x102a524c2e104a5 0x206420547798ef2 0x292e065840e9033 0x1632526c6150b1d) (w 0x12d2527c56108fa 0x14b44134a51878a 0x19ec441883c8a5b 0xc6c20042d185a2))) (q (q (w 0x288e2998a229107 0x130a1d7c3af0985 0x1fa2529c3e30832 0x29564a683a10a92) (w 0x1512010c021064d 0x228a52bc51707ba 0x104c3684a598552 0x1e8615487a094b7)) (q (w 0x24aa505c4171415 0xe441fd492b843e 0x28ce0988a3287f7 0x1cb252ec4190da1) (w 0x13ec422472d8892 0x231e09288c6908b 0x20d24b5c12312d5 0x1124494483589f6)))))) (q (q (q (q (q (w 0x231e15488c69253 0x297e37f80630ddd 0x298637f805b000d 0xdd249ec14d1279) (w 0xac2219c433087a 0x2c447942b1898a 0x287e2348a1e91e7 0x183a531c2af1389)) (q (w 0x76c13180a3125a 0x1fc412481950466 0x88430d85ed0b62 0x6e41194a6582ce) (w 0x17b42d88a65032a 0x652532c1670442 0x13ec49781e511aa 0x169246ac83502ce))) (q (q (w 0x924009892d0146 0x178c398873909a2 0x50426282210bca 0x2992497c16709f6) (w 0xfb432b4a658016 0x246c2d283110ac6 0x19840068355070e 0x299435184d1099e)) (q (w 0x24bc0cb81950052 0x17dc2d186430d6a 0x59c27d84f50b82 0x50411088d5098a) (w 0x15ac1f9865687db 0xc44367865687e7 0x196c488863d0aca 0xfac3644643870e)))) (q (q (q (w 0x15ac1f986570b32 0xe1c0dd83ed0c86 0x1a8c26884cf06aa 0xa40ca85c114ca) (w 0x59c27d84f5032e 0x1fac1fc4355898a 0xfae1f48309070f 0xfce0b48041032d)) (q (w 0x15ae46281270211 0x134222ec45d0f31 0x1eb4328869f0322 0xfa441086670cda) (w 0xe5c2c345c1898a 0x1ce439a8a2a8c87 0x19b629088028caf 0x1a7e1f880c50819))) (q (q (w 0xf8c20e46c98662 0x1caa3f5c4bd097e 0x18040ff47478e8e 0x98c13282449007) (w 0x20de41b84f291ab 0x1314488c33109e1 0xf8c20c84b8925f 0x384051891e9457)) (q (w 0x2996062840a8147 0x106423181330985 0x1a242434a6787c6 0xcc420644878c0e) (w 0xdd421c83f88d13 0x922189c5a70626 0xfe2534c0cd0452 0x1cf43b88449105e))))) (q (q (q (q (w 0x52e0db814a94d7 0x12fa1d7c3af0979 0x15da536c3dd08ce 0x12042c64a6f850a) (w 0x192419d4a718ace 0x1204241878e8c93 0x12cc1c084b094e7 0x5ca53ac3750703)) (q (w 0x139c53bc5a50bc2 0x1a0e30e868294f3 0x29ee1e381fb0f1d 0x1bb253ec5390a7d) (w 0xae44b949199232 0x223a53fc2ed05e2 0x29343f8488f852a 0x29360b68525058a))) (q (q (w 0x6821cac3950c85 0x42200cc1a70032 0x113a321c1d503a6 0xbf2540c5fb0d02) (w 0xb2a0e4c1d30392 0x11dc32d41ad835a 0x77429441d388f6 0xc1618287da8597)) (q (w 0x2a0e11080cb048d 0x8626c802109b5 0x2a1632d86410675 0x163a543c1670fe1) (w 0x70c1f64a899126 0x88454382330586 0x178c3d687390f3e 0x5042f28731099e)))) (q (q (q (w 0x133a1f6c4fb098a 0xfb40ca487d90fa 0x19262d38648950f 0x18824b8c5f912e1) (w 0x9c411d462187e2 0x11f4065898c9517 0x11f44ef840e931b 0x2a3e23184be951b)) (q (w 0x522548c8e313b5 0x70c26740118022 0x7943c741bd837a 0x9cc13e85f89527) (w 0x1d3c397871e952b 0x5045434a978e6a 0x1e3a543c4fb02ce 0x17ca54cc277050a))) (q (q (w 0x59c1224a9b8a4a 0x2a7e23089b8953b 0x1702118c23105e1 0x19742c945c189fa) (w 0x32c15f89df0b5e 0x16942f04aa188fa 0x13bc3ec4aa382e2 0x11f44ef8a8d0b5e)) (q (w 0x2a3606582bf1542 0x2442552c4351125 0x19dc354871f0a9a 0x244623e8a4f0dd2) (w 0xd6a553c3e907f1 0xbc21adc4cd1086 0x16bc32e44cd91d6 0x32c3bf865d8b5a))))))))) (q (q (q (q (q (q (q (q (w 0x19ac410477f857e 0x8ca421c5730cd7 0xafc4ca48eb8282 0xbc43e2819a932b) (w 0x2aae3d585f29553 0x1f6a525c47d1495 0x88c1194aad815a 0x91611382448447)) (q (w 0x2abe23f85230b19 0xc244c3c439130d 0xfbc24084089563 0x7dc0cd4ab38662) (w 0x19941e44ab5827a 0x1996069886c8793 0xefc1b183850969 0x12c0218600956f))) (q (q (w 0x105c43d460183fe 0x2ae6224857290f7 0x209255dc05506c5 0x12d255ec5f302ca) (w 0x9c42c4abf887a 0x1352014c0cb0052 0x17bc2ee48598292 0xaec2fb417382e6)) (q (w 0xfa453545dd8582 0x27ae23489ea9583 0x13ca561c1b70465 0xe0c2bd4ac58a8e) (w 0x2436221890c958f 0x77e0ef81e509e5 0x1032279c3090edd 0x1dbe4e485a7066e)))) (q (q (q (w 0x251e187894707f1 0x265a212c4250d8d 0x2b2624184090752 0x15d2565c49b13c9) (w 0x7640ba4acd8a12 0xb220bac1970336 0x11a43f542c98c56 0x7dc2f94acf8266)) (q (w 0x2b4e2b2857495a3 0x66256ac2bf0b1d 0x1faa0a5c1970296 0x2ad42ee4ad78936) (w 0x2b361428acc95b3 0x17da56bc12715ad 0x9dc5694adb844e 0x8ec282895e95a7))) (q (q (w 0x2c4ac495f8b0e 0x7ce0f985f292b3 0x164256ec07f0075 0x196a56fc56904c6) (w 0x7ca570c4490872 0x9e411141f383f2 0x2b8e15482fc8447 0x15ca0f1c1e300f9)) (q (w 0x49c3f54ae58a96 0xccc022835e95cf 0x2ba60e0819a808b 0xcea46dc0cd11b5) (w 0x3e4176433b82ce 0x1b1e11386c681f3 0x28e2575c1c30a19 0x15943634aed8386))))) (q (q (q (q (w 0x2bbe06b82528d8f 0xa3a578c2bd0bed 0x28e4243428f8b46 0x2bce09589e4890f) (w 0x22ea57ac7711041 0x1a2257bc21b0cf6 0x4b43794af98eb2 0x25743c846f3824a)) (q (w 0xb343c247918546 0x1aca57dc30105f6 0x2bec14b88bf0f0a 0x1e1617189e08d67) (w 0x13142674afb8fbe 0x2bfe17181b295fb 0x2c0648289d70bed 0x8a0b8c92d02e1))) (q (q (w 0x152c119402380de 0x9cc13e85f6925b 0x24b649685769607 0x1342582c3330819) (w 0xb8c2cb44d1898a 0x2c160678b04960f 0x26257dcafb0b05 0xfc07040998106)) (q (w 0x81c10981b29613 0x2c3607481b29617 0xa74084810300e2 0xb8416e81b2961f) (w 0x2c2c29a854085bb 0x16041c8829b0fbe 0x2bea588c5170afe 0x5141194b138936)))) (q (q (q (w 0xb340d94b1584fa 0x27241d08374859b 0x2e425988e10702 0xb743d34b1788fa) (w 0xb3616982cc8f4f 0x169a169c30b0609 0x14a2182c0af0172 0x13144a3430b83ca)) (q (w 0x8ca58cc7310ee2 0xb2c17541c18382 0xf4425f42cb8b1e 0xb7441481b29637) (w 0x2c7e48582ea963b 0x2bda404c1271011 0x34c0034b21825a 0x156438e4b2381ae))) (q (q (w 0x211c3d3883e964b 0x1b2c33f8b23046e 0x2c5c204467f8e06 0xfa43fa86930e56) (w 0x2c5e0e1828e8f4f 0x169257bc75b15ed 0x95c3814b278012 0x1bba33fc67f1653)) (q (w 0xdec1f583d300a2 0x10c422b8467076e 0x1dfc23a84bd0982 0x10141fa8127083a) (w 0x19ac4024b2b8e12 0x69a335c2870896 0x3a40538b0b14c2 0x18c4fc4b0b831a)))))) (q (q (q (q (q (w 0x3fc081839b00f2 0x7a408f40639616 0x2bdc383439b83d6 0xfa423e8a4293f3) (w 0x19ac59586f69487 0x15e2335c3e90e12 0x20fc10381a7007a 0x534031457984e2)) (q (w 0x3042bc8727047a 0x18e38282bf024e 0x29c11b839b107d 0x11d4031803901ba) (w 0x101433581270efe 0x1c444fc86cb0e0a 0xe633f80c11486 0xf44031c45706f5))) (q (q (w 0x29e26084bd14da 0x15e40f581e90241 0x1dfc23a8237107e 0x1c1415f81270196) (w 0x1c440658a4281bb 0x19fc38280dd03d3 0x7a201cc6cb0072 0x1c1401c87071642)) (q (w 0x266403140398cfe 0x6ca06ec7eb14da 0x126c06e41e9945a 0x10141fa823d824e) (w 0xe438e856d098e 0x1234233837a8737 0x19ae05384c3092e 0x32c4ed89a50969)))) (q (q (q (w 0x171433a87278d1e 0xfa438483090db6 0x1b6e388843f0e0a 0x24a431c89d70f1d) (w 0x17142e582b90e7a 0x57c070859f134b 0x75c0d281a1007a 0x1db44ed41a5840e)) (q (w 0xdbc0af832d13f3 0x26942bc436f834e 0xdbc01e819d01c2 0xfd410381a5029e) (w 0x20fc0eb84c707d2 0x27542aa8717098a 0x10fc1f4876508f6 0x83c10181e8833b))) (q (q (w 0xa8416d812505ee 0x67411b41a58e0e 0x1c141fa841b0196 0x69436d8711080a) (w 0xe438e867f0736 0x12641bd40398d96 0x6963da871a833b 0x1502101c4991635)) (q (w 0x694365420f8a6e 0xdea1cdc71106df 0x277c3954579893e 0x1e6437b46db88fa) (w 0x1e123ccc4310882 0x1d9415781e908ea 0xfa44b487990d96 0x32c36d871d134b))))) (q (q (q (q (w 0xe6e38d87050736 0x2082516c2af0d95 0x1e1a521c3e915f2 0x1d9257bc7070eb6) (w 0x1e4438e847d0f32 0x1c6c57b870707d2 0xe41cd87918196 0x1c5201cc67f0e0a)) (q (w 0x1b2a01cc0390cbe 0xc141ba439b9442 0x276c01786488cbf 0x1a6430d87350496) (w 0x9323ccc0cb0d46 0x258a126c33702de 0x26de2b48227136e 0x1dbc19b816f0ed9))) (q (q (w 0x288619a88668edb 0x29ca57bc0cb0db5 0x1e8c1fc4af98a12 0x1db6262876c8f47) (w 0x197a01cc0390e05 0xfa4065824d0892 0x1d3c3638a889617 0x1e8c33385090a0e)) (q (w 0x2a262b084c507f2 0x2c2c544830f0cbd 0x93434584810906 0x9361f482bf0196) (w 0x28b42c184690d95 0x1c1c126836e8cbf 0xe433f870504b6 0x2a260f0858e849b)))) (q (q (q (w 0x2d437b8127014d 0x11d420283f5083a 0x29e06582bf0d16 0x2166142857110b1) (w 0x14a4318816b1325 0xb2e15f858f0596 0x19dc125802f13b5 0xbe37686e90c36)) (q (w 0xc143cc88590596 0x120c1f480af0172 0x158406582bf0d16 0x187c2eb86c107ee) (w 0x120c2248ae106ea 0x32c15f868b0902 0x1c6c516858287ef 0x29c1a9843107ee))) (q (q (w 0x96c3838705049a 0xfde33f8039031a 0x29bc0f0850714e5 0x92c2c78573120a) (w 0x19bc30d874f0dbe 0x158415f86710cce 0xcb40cf84f68baf 0x1fd428289db0a7e)) (q (w 0x92c30986190d9a 0x14a4142816b0292 0x6342c782cb0a42 0xbc2b082bf0196) (w 0x187c2ed83050d82 0xfe405c830f06ea 0x120424183e90bae 0x96c38382bf0d16))))))) (q (q (q (q (q (q (w 0x1c5c33f87050196 0xfdc36581a50072 0x1c1c12680a707c6 0xe433f870504b6) (w 0x1b2a017c7110e2a 0x10141fa856d047a 0x1c441b7871d0e22 0x67e075837a814f)) (q (w 0x2c12017c02f014d 0x29e1f488210eb2 0x1db40d2c5550e2d 0x1c540e98375104a) (w 0x2bc4ea86db0e3a 0x10fc3b2847b0172 0x1c1c38280cb07d2 0xbc33f803904b6))) (q (q (w 0x184c49a87a2847b 0x8f44948507061e 0x19fc38280cb07d2 0x8f6017843f0e2a) (w 0xf1c370863b1361 0x1424053863f0af6 0x74c3c78825050a 0x11ec05c80af13aa)) (q (w 0x32c1f4843f0eca 0x74e36f8572814f 0xfe43d1866f0a8e 0x29a126c507061e) (w 0x1c1c11e82b9057a 0x93433f870504b6 0xe438a802f087e 0x10c2d940a787d2)))) (q (q (q (w 0x269438d423d960a 0xbc36d871d014e 0x1c14065825b0e0e 0x2b9a017c67f0072) (w 0x10c4365840507ea 0x1c5a053c71108ea 0x101456b424d89ee 0x10c4053877f0e3a)) (q (w 0x96c38386cb07ea 0x382053c7110e0a 0x152c41542cb8dc6 0x18ec54582ec861f) (w 0xfe418184dc86df 0x5441b7867107ef 0x96c383836f87d2 0x115c299837a8b67))) (q (q (w 0x11d43f58a6d0b2e 0x1c7415b840507ea 0x16922cbc711024e 0x92458080e1004e) (w 0x186c2e6873d061e 0x19d405780b90c76 0xaf42cb872b0cfa 0x32c05385b3057e)) (q (w 0x96c38386cb02a2 0x1cd439340a78e0a 0x19c433387710b9a 0xdbe21f836e8b2f) (w 0x165c1fc823d05a5 0x32c1f4876508f6 0xa44d58648847b 0x3844ed830f13ae))))) (q (q (q (q (w 0x186c2e687350dbe 0x19c4333866f0c76 0xaf411e83f70196 0x2e423d836f0572) (w 0x10fc4ea8765015e 0x96c38383e9014e 0x29e0a887050196 0xbc053839b0e35)) (q (w 0x276a017c0390cfe 0x212c07040398e6e 0x8f609889e4814f 0x18a017c02f0e05) (w 0xc64270406388ce 0x125c1bd430f8a26 0x15e21b7c48d0633 0x14d4413439b894a))) (q (q (w 0x2c7a1fbc295054a 0x148427b45978582 0x120c19a89cc8b67 0xf5e1eb837a8baf) (w 0x11f4402869b0e55 0x12d43ba82f08c93 0x1a2e44388ae8cff 0xdea34dc2df1051)) (q (w 0x12f41d7848f07ba 0x2ec01743af8986 0xf661ec85448db7 0x1f6a371c0eb0201) (w 0x16ca393c337066a 0x67c08e45b3865a 0x1154232837a833f 0xec61d8837a88cb)))) (q (q (q (w 0x1cde15c82bd0c1d 0x2bc23acc221142d 0x11f4592476d8572 0x1e6614e85828eeb) (w 0x3fa3d1c7ad06a9 0xf14453401d803a 0x1a642f687a29057 0x13140a084cf0d46)) (q (w 0xa8c37847a38442 0x12041ba46f18552 0x216629784f69097 0x6ca443c52f0a85) (w 0x1e8401048a7810e 0x55c26e40218a22 0xe5419348af863e 0x144426d84d902ae))) (q (q (w 0xe561a984ff0e2a 0x1c5249ac2a70ea9 0x269627d89939146 0x1ed41a0841b06d1) (w 0x1e8439d837b0b02 0x10141fa86cb08ba 0x1c5c3848993098e 0x1e421b4c0bb0e06)) (q (w 0xda222ec25b0ada 0x2ec38143698de2 0x264e49586ee8f43 0x17dc37781f90329) (w 0x8ec2d288c7026e 0xadc16280b90d96 0x1aac27a824b066e 0x153c11382290c36)))))) (q (q (q (q (q (w 0x206433e86790bc6 0x32c1f4872b0cae 0x2b3c365419582ce 0x11d423e871107ea) (w 0x1e844d28405032a 0x20664908704832b 0x7a20cac7a1032a 0x49417e81c90416)) (q (w 0x1c742c086cb05b6 0x24f41664195832a 0x7243c887048393 0x1c0c12d821b05f2) (w 0x65437f856d0176 0x257a0cac6f106d2 0x1dc439888210862 0x171407041c98612))) (q (q (w 0x32c02a83e90392 0xd4c01086ca8393 0xa8c0e4871507ea 0xe5440c81950f42) (w 0x1e84151819507ea 0x1bfc22e87a08043 0x157438241c98042 0x13e438b81c903d3)) (q (w 0x1bfc36d89ef0e2a 0x1e8415181950042 0x6561a088588043 0x221a010c0210e0d) (w 0x155438e41c9879a 0xd0616f81b2859b 0xdea1b4c20d1109 0x40c08480eb00ee)))) (q (q (q (w 0xe5627d8afc80ef 0x21321e6c5370a75 0xafc3dd82ed0f02 0x16ce0af85b288bb) (w 0x48236dc2df15fd 0xef425946f185ba 0x20660eb878e8f23 0x8ca426c04101c1)) (q (w 0x13ec15848598272 0x221e0958aca8563 0x1e8a359c2590d65 0xb0c4db47a389f6) (w 0x64627c8190918f 0xc4a1aac14106a9 0x13e449743138d9e 0x170618485c09243))) (q (q (w 0xd521fbc2a907ed 0x672497c7ad0bd2 0x1e143cc493d891e 0x26962ae871692bf) (w 0x22a616e88a91639 0x1c1227ac7bf09e9 0x170a3dfc5590196 0x153c42847bd8f7a)) (q (w 0xb2a4dbc0cb13f2 0x10c41f542cb809e 0x7dc56f862493cb 0x27be17782ed03e2) (w 0x1734084882d12e9 0x102c3b2867d0862 0x1c5c27d8ab492eb 0x324412855d0be6))))) (q (q (q (q (w 0x1c54462897501be 0x13a43a248c58dfe 0x25cc2c281930862 0x64e06f80c90b4a) (w 0xfa43b284310b09 0x25cc0cd458588fa 0x37c06481930b4a 0xfa42ae87170b0a)) (q (w 0xaec2f580af0172 0x1bac4f782bf0e0a 0x11f405a87a70c72 0x8428880bb0ada) (w 0xaec1608705118a 0x8ec09b89ef057e 0x18e42f586eb055e 0x2d405787a70e06))) (q (q (w 0x15b436580b90176 0x8423e86ff07d2 0xdb20c9c7110e3a 0x8da2c2c0e1007a) (w 0x1b2c157855904c2 0x64c3d0802105ca 0x28bc1cd8b068327 0x231649f85330e8b)) (q (w 0x11a4157856b0475 0x24fe09384be8ad7 0x1b2c3d0856b0325 0x49c49e84be92eb) (w 0x2ec50f870293df 0x64e4ba81930d96 0x1cd42d0802901c1 0xa631886350e72)))) (q (q (q (w 0xafc29288e91351 0x25a458888c491d3 0x2bdc157871d0b06 0x8412b86cb0e0a) (w 0x863d087110326 0x1e8401087a50d95 0x28d2010c7a10cbe 0x160a0c9c51108d2)) (q (w 0x25343e742578fbe 0x1bb41c0872f0b1a 0xbb232fc5490d2e 0x28ec3c647a18bba) (w 0x16456e47cf8a22 0x61e0c3834701ae 0x422462c3a91525 0x214090497580de))) (q (q (w 0x57250fc49913f3 0x660d08019039e 0x57622c846b06f5 0x23920e7c35109ed) (w 0xc343cb435184ea 0x1e5e0fa82ee88d7 0x195c472c5b30ef1 0x32c39a874f1496)) (q (w 0x186c4c84a2d88fa 0x28ee14b89569323 0x62537c32106f5 0xea435e4019840e) (w 0xea620787790cc6 0x1af602183330e65 0x1af2426c0c91099 0x79439746bd8192)))))))) (q (q (q (q (q (q (q (w 0xea61d487790816 0x62397c46f0cd1 0x64c3cc8a3502f6 0x64e06587b68033) (w 0x1c540a087950465 0x1c4400c86ff0f9e 0x1e7c3fa86ed0326 0x1d6430986190c36)) (q (w 0x1c2c37b870708de 0x32c01082210166 0x7a411f825d0e06 0x1c2c4e386f68033) (w 0x1c0c00c80210166 0x64e23e87f88033 0x5d2118c2310335 0xea212ec14109fe))) (q (q (w 0x166c1d4c7350e9e 0xbb415d89728f6f 0x3b41bd47cf85e2 0x6600c82cc81db) (w 0x8c631d85ed0461 0xca400f801b0135 0x26e1f7840a803f 0x48c58747f98902)) (q (w 0x12cc46f893a946b 0x5843f8493b8702 0x1afc3174a8b858a 0x9fc39085828c5f) (w 0x20c3af427f84e2 0x1d7e05986f68e43 0x27143af42a98552 0x2a4e065882c938b)))) (q (q (q (w 0x1c2216fc2df13e5 0x6ca565c6ef00a2 0x2bec3c2815d05be 0xb7e4ce89690736) (w 0xe5435185ed12b1 0x59c27d81410f46 0x2b3e2a887e88f47 0x1a642d8873511d6)) (q (w 0x22544754adf8d46 0x218244ac2210f46 0xd82352c8b50d4a 0x153427a48499092) (w 0x26dc2a888510492 0x1e54230862e89eb 0x19b44a5485188c2 0x255c107466d9242))) (q (q (w 0x22d2107c297117e 0x12943c2429782ce 0x89c0c78660894b 0x120c24082e90a9e) (w 0x1ce451f8639048e 0x17142e185cb0e62 0x13fc02a80e10b3e 0xafc06584190e12)) (q (w 0x22fc2c1418f8da2 0x198616d89f285d3 0x59c27ac0cb09e9 0x59c19884f48da3) (w 0x91a4a5c70911d7 0xcb454849b79472 0x170c27b87390e6a 0x32c2cf80e102be))))) (q (q (q (q (w 0x2bc627e88ea95cf 0xd02107c3d1041d 0x5a1a0c9f3094a 0xd42252c1af041a) (w 0x187c12b8a7f03ae 0xe041dc8431086e 0x29fa4f9c4b30962 0x111425a4af786a2)) (q (w 0x7c41774afd877e 0x2bde57b82bd15ff 0x13541b189130335 0x1142d28143009a) (w 0x1002022c61f060e 0xb0457f404d863a 0x2740e8801689ab 0x244e10681b2802f))) (q (q (w 0x12ca341c68308a1 0x29563a7873514aa 0x27ea252c0830949 0x7dc17849fb841a) (w 0xc2c2c64aff8506 0x15340b8840e8617 0x16120b8c71f0662 0x196a203c32d080e)) (q (w 0x15241f785df155e 0x1eb439a871f02e2 0x9c41241718e9e 0x181c0f089ac9603) (w 0x169a45ac921116a 0x16924d6c0b7015a 0x2b0c1784b05816e 0x195c274840e9587)))) (q (q (q (w 0xcc441d4b078e6a 0x23be20c88ee9077 0xd42585c0cb0eb1 0x4b45294b0f91e6) (w 0x238e47186889623 0x2c7e0648337081d 0x2a8a532c3f114c9 0x2252551c3310d92)) (q (w 0x1c0c14b86af0b62 0x1c2438a86ff0e2e 0xcc413f8ade852f 0x22562ac870484ff) (w 0xaa638382a91389 0x1eb455149c58e06 0x10c025868d0e6a 0x2a8e19887d70966))) (q (q (w 0x7fa56fc2971129 0xaec1608915922a 0x133c17682f1028a 0x15fc2c1850504e2) (w 0x1a3434c84b10862 0xefc1e281710c62 0x1c0426284f91546 0x101437e86fb0df2)) (q (w 0x1be6237857e82e3 0x9fc1ca86f70a0a 0x1c5438e81410166 0x97431785e484ff) (w 0x75c2d285e11606 0x1edc23787990192 0x2cc05680b70dea 0x1c6427f847d00aa)))))) (q (q (q (q (q (w 0x1c440b8827f0e26 0x5c614b89c515be 0x32402083370e65 0x5c60b8870884bb) (w 0xdd41f784370ff9 0x1c0a13fc0b11392 0x14c4fb417182e2 0x1bbc0a0885103fa)) (q (w 0x82c33642978e2a 0x2144174864d0d4e 0xcc423087150e0e 0x148443c42e989fa) (w 0x66c490879903de 0x179435386f702be 0x214405986a5052e 0x1c5438282e90282))) (q (q (w 0x1bfc27e805511d6 0x1c2438b817108c2 0x9fc39941718e06 0x1dd43eb83b9077e) (w 0x13ec02a86d10e0a 0x1c4438a86ff0dee 0x1c5c0b88a630662 0x2a344ef89ba84ff)) (q (w 0x1c2214bc47d0196 0x23cc56c427f84fe 0x195432585ed152e 0xcc439980c909f6) (w 0x1afc41d42e980aa 0x298c37b84fb05d2 0x2482174c5590e3a 0x18ec3d682ef0b16)))) (q (q (q (w 0x171a1cac6550c96 0x187c1ba83511392 0xe5441d8307061a 0x120457986ef03fa) (w 0x1c1c17484750906 0x1c142ac89330e3a 0x95c0eb80551296 0x298c37b827f08c2)) (q (w 0x1bfc38a84fb02e2 0x640b8c7090e2e 0x32c05887b684ff 0x11f4499870500aa) (w 0x1bfc27185550e3a 0xbb2174ca630dee 0xafc34b863b0f2a 0x25141ab8ab4872b))) (q (q (w 0x1cd43a785e70fd2 0x18d431d865f0772 0x237c25983810c62 0x95c0eb839513e6) (w 0x1121abc47d09fe 0x193c0668af70f5e 0x18ec2f687310e9e 0x1a3c34686910e96)) (q (w 0x574258839f0d2e 0x15b415f83570862 0x11f453186f709fe 0x1c1c16f871d03d2) (w 0x1bfc38a84e305d2 0x1c44384817104fe 0x15740c78704808b 0x95c0eb86ff0e2a))))) (q (q (q (q (w 0xb7c38e870708c2 0x11840b887950032 0x5c400c8793008a 0x1642022c04508c2) (w 0x1f82066c5690586 0x2af20c7c4470516 0x5b4345427f82c2 0xa4c4ab428b858a)) (q (w 0xb7e33d88971176 0x1c2a174c4550ec5 0x14141ad435791ea 0x1c5c18484f9098a) (w 0x156c19687150afe 0x42c38484111372 0x843878a1105d2 0x12f425c83b706ae))) (q (q (w 0xa9c28c410b88aa 0x11845298170854f 0x1acc49980190e16 0x228c288820e82e3) (w 0x5c44dc817108ca 0x296c3874171825a 0x24e20b8c1710e16 0x84387420f8612)) (q (w 0x2ec499870285d3 0x124403d417182e2 0x122c085407b882e 0x125409689d88217) (w 0xd6e22d86d886af 0x13d21cac00b01c1 0x133a22ac16f066e 0xa145544147828e)))) (q (q (q (w 0x9dc539448b83ee 0x23425944b9850a 0x28fc2e1868d01c2 0x2c04070458b8196) (w 0x173446e824b072a 0xdd448686970c36 0x17cc2fc858b08f6 0xbbc142827703ea)) (q (w 0x162e06589d505da 0x38448680270fb5 0x2374125847b072a 0x1ce451f85a10d26) (w 0x162c31886350c72 0x2162013c0cb13aa 0x55c42d458b8512 0x179607882b48bc3))) (q (q (w 0xf1a317c43506e9 0xf143eb465f83ea 0x19ee29089cc8cdb 0x269c34484271169) (w 0xe8c39887350f5a 0x38442485c50b86 0xcc427c84c50e66 0xddc1c78a7c884f)) (q (w 0x1a961c58a808d17 0x148c242c7610909 0x1b6622f888a8d67 0x183237ac2c312c5) (w 0x1bee1108609125e 0x12f237ec0ad0c1d 0x114c25e43918722 0x1c0623189ce897b))))))) (q (q (q (q (q (q (w 0x1db2389c0db1151 0xa044be4719850a 0x2e42d247618442 0x1c407f4763815e) (w 0x1e5621884008eeb 0x190c26f81cb1121 0x137e2a4840c8397 0x9ac0d782d90569)) (q (w 0x7e4574857484d7 0x1db417742b5851a 0x2b42ce42d992e6 0x236c54180028b3b) (w 0x18cc39e857a8007 0x1e7c39e892c8c87 0x131427d89308f6f 0x1cc427983f890a3))) (q (q (w 0x110c25a44f38ee2 0x131443e4859877e 0x182c070487982ce 0x203a305c0cb0fca) (w 0xa043bb487d8642 0xf1443782b28eef 0x11ec1dc886690df 0x5bc3de80e09117)) (q (w 0x15446448918086 0x10c01580e09177 0x15442788608057 0x11b422d837a909f) (w 0x232622f8a0490c3 0x17fc0648b0903fd 0x76c2fb85ef0b4a 0x12ea2ffc2f105da)))) (q (q (q (w 0x9b408448eb8832 0xdfc18a426d8202 0x127624e8a6e9243 0x23aa496c45b07f9) (w 0x146c1ec48eb88c6 0x146e23e85f087b3 0x27d22f8c64310fd 0x24be1148a6907e2)) (q (w 0x14e2498c6930d41 0x29dc46a493392da 0x1aa441b494b818e 0x82c29c48378c36) (w 0xa5417e45398a76 0x26ee113827e92c7 0x215406381650f79 0xb1414747bd8aa2))) (q (q (w 0x14e42a2428f8586 0x1bb441b86e88a73 0x9c428d48378b1e 0xa942988826938b) (w 0x197439449cd852a 0x225c10582948cbb 0x1d9240fc81f024a 0x32c32e49cf8196)) (q (w 0x22fc45149d988fa 0x3a407f49f38416 0x27de1de84ac93eb 0x2092407ca6f101d) (w 0xa3a025c04b0086 0x3c048428f857e 0x20c00b400f808e 0x1642023c2090252))))) (q (q (q (q (w 0x48c38940918616 0x11fc1dc84ac8617 0x2e436783f8895b 0x164609584ba87f3) (w 0x196a334c45b0cd1 0x116c37146cf8f56 0x1c4e468893a8dc7 0x20c2502c07f0139)) (q (w 0x82610486e5052a 0x20e2372c1310975 0x1672418c7310e7a 0x11f452a459d816e) (w 0x3600683109073 0x21fa174c2e90e15 0xe0c3c7431183fa 0xbc4176857b03b6))) (q (q (w 0x2c5a0edc9d7120a 0x21344124a1184c6 0x21643c74a538162 0xbac0dd857494ab) (w 0x7944cb4a5b850a 0x117c1bd4a7d8e52 0x21dc1254a8188a6 0x47a43bc3e90196)) (q (w 0x4ac50f4a8381d2 0x290620c8a40943f 0xd5241dc4fd1075 0x148c2eb43558442) (w 0x22a609188a88baf 0x222a1cbc3970d15 0x13f445d468b865e 0x13ce18484f29117)))) (q (q (q (w 0xb2a104c12f0411 0x13ec43c42cb83fa 0x17c614385f090f3 0x29ea448c0c71121) (w 0x1bcc25f465f8cbe 0x123c49f46f38952 0xa144d848bb88ae 0x29ee1e883b4927f)) (q (w 0x2a362b184210aed 0xc1254bc3bf157d 0x133a021c8cf0086 0xabc08448cf836e) (w 0x98c1234aa388d2 0x1c4082426584ca 0x41616b8755052a 0x1f940cb800b0df5))) (q (q (w 0x2e0a0816707da 0x1bee15f891915a9 0x25cc53f871905dd 0x173431d884d0ec6) (w 0x90452d827e8e33 0x90611482270a96 0x9fe24a83911131 0x1a121c8c3e712f5)) (q (w 0x90412544918922 0xd7a120c2bf048e 0x12f21b0c3611242 0x28fc2cd44bd891e) (w 0xb4e169835e8b37 0x1a1641a85211025 0x1aac2f480b706a9 0x20d612483558c2e)))))) (q (q (q (q (q (w 0x10ba1b0c91d06c1 0x20e244cc0eb08ae 0x24662e185cd0d2e 0x223243cc13d10f1) (w 0x7b2446c337019e 0xde0c284f7006e 0x10020c2c5511539 0xc1419e455188de)) (q (w 0x142432182f0867b 0x147a48ec1f7050a 0x29f228fc1d5073a 0x3243b1492188fa) (w 0x141c224884292f7 0x29fe23e877e9087 0x2a7613b822712f9 0x2a42014c0cb0051))) (q (q (w 0x20ea548c7390e6a 0x8644894aa98606 0x1e3c4bb86ec9227 0x1d745664977928a) (w 0x13523aec28503ee 0x1e044904abd8f02 0x1a4c41c4abf89aa 0x122a41cc6310c72)) (q (w 0x111c33f413b8276 0x10fc553467f850e 0x2b6615f82ec954f 0xdd256fc68f152d) (w 0xcbc3eb4ae98086 0x25de4bb87d78772 0x1ff256fc72d15bd 0x1d8a580c47707de)))) (q (q (q (w 0x1c44344b09818e 0x1f1e3e3811890d3 0x12ca58bc4470969 0x76c25a4b218772) (w 0x22aa595c447050e 0x168a455c21f07ca 0xcc0c54b2d857a 0x125e24b8b1a8317)) (q (w 0x1e4a41ec83d0e05 0x1ac0e24b2f88c2 0x14240de813d03f2 0xa8c381406b8e62) (w 0x6f61c2882e827b 0x15a411382c30be9 0x47c07d899e838b 0x2620fcc0830246))) (q (q (w 0x25f204cc2950412 0x8264ef847d0b5e 0x21d2151c3290801 0x26f414a45af88b6) (w 0x195207dc12301f6 0x8a44dd45f58b7a 0x20be2778a4a8453 0x20d243ac04f122d)) (q (w 0x235443a483582ce 0x2c0cb81bb1516 0x1e8c54383ed06aa 0x2e0b3814109f6) (w 0x23420cbc2f51399 0x224c4b843558f56 0x1d942a487f287db 0x88441a47a388fa))))) (q (q (q (q (w 0x21d62478898906b 0xece08e83b30231 0x188212ac2550e05 0x85c1ec4225844a) (w 0x1816302870287b3 0x2060c1808103d9 0x22820c1c62b058d 0x4941058957052a)) (q (w 0xb1e218888283db 0x2a92310c3810d05 0x17bc0c1462b8886 0x226605b8aac8307) (w 0x16c433b8acf0465 0x8ce52786ed0dd2 0x1f3e26a8b030f9d 0x228625887b70d1d))) (q (q (w 0x294a3fdc7fb081d 0x8c432a48d594ca 0x17e2029c0531056 0x10d44bb4231850a) (w 0x158428d8abf0e86 0x394381491788fa 0x25de16a8aee81cb 0x1ca24ddcb050f9d)) (q (w 0x1c623c0ca290f02 0x11dc04d49bd920a 0x1cf431c89268137 0x249e14285c50b96) (w 0x2b524e6c2b91539 0x4a409049df8e9e 0x91c114824a9497 0x1b5636a87028453)))) (q (q (q (w 0x1dde11081410eed 0x47e04182e3023d 0x47c517883f0ee9 0x1c451742e381ce) (w 0x90207fc11f01fe 0x18c436b861b0172 0x32c4ed8a910cfa 0x8a2120c3e9057e)) (q (w 0xafc3d147758172 0x64e51681928f47 0x1b923d1c0cb0f45 0x16d403e43df87be) (w 0x1b961d5848480fb 0x237442a80b90c1d 0x186c2e6894f09aa 0x1fba307c2bf0c76))) (q (q (w 0x10dc4e94a2d9216 0x158440849d388ee 0x2bc05c8312950f 0x239e47384b08627) (w 0x213a54ec1f50be5 0x1cda427c0c702ca 0x1ddc42780ad0916 0x2dc02a84ff0282)) (q (w 0x14841cf81ce8917 0x7042ba41cf82be 0x158440b41c18512 0x1dde15f87608e6f) (w 0x2cb240bc4611455 0xcb41b542b98572 0x213e48989ae86d7 0x1f8a552c2a10e05)))))))))) (q (q (q (q (q (q (w 0xb3c44f4aad888e 0x186c3f842a18542 0x4bc10f8a1a859f 0x11b420a877a825f) (w 0x8de11b87028ef7 0x92a50dc957121d 0x28ec17d4abf82da 0xa9403c4a3b85fe)) (q (w 0xde409285af0dc6 0xc8c371837a86f3 0x48c430806f0802 0x2a3654681da8647) (w 0x2c023d8c3dd0f61 0x10d43f04acf886a 0xf0c31f4b018ac6 0x2a443184b038a0e))) (q (q (w 0x45c0824b0585da 0x4163aa821510ca 0x1c0a08bc2ab0e05 0x8d4381414d829a) (w 0x8d611c8702842b 0x1c0a11cc2930e05 0x8ec3814293853e 0x96e12d87028477)) (q (w 0x1c0a0a7c14f0e05 0xa6c38142998532 0x5460a887028537 0x1c0a0aac1550e05) (w 0x8b412f415782ae 0x566116815884bf 0x1c0a14fc2af0e05 0x1e9438142ab855a)))) (q (q (q (w 0xabe41f8702855b 0x1c0a3d2c8470e05 0x1f7c381483f90e6 0x211e45687028fbf) (w 0x1c0a432c9690e05 0x268438148739286 0x1ed63da8702915b 0x1c0a168c2d10e05)) (q (w 0x20cc381494392ba 0x257650787029067 0x1c0a3c9c7930e05 0x298c38149699462) (w 0x283e57d87029343 0x1c0a517ca2f0e05 0x15ac38147878f0e 0x28c658987028ad7))) (q (q (w 0x1c0a3a2c7450e05 0x8b400c48af915e 0x95e12b87028033 0x1c0a2f0c5e10e05) (w 0x8b413642df85be 0x9b64618702845b 0x1c0a461c9c10e05 0x2cbc38149c19546)) (q (w 0xb8e171870294c7 0x1c0a07fc0ff0e05 0x73411d42a18542 0x2141798755013a) (w 0x1cb43c7409d943e 0x163c37287288e07 0x2a2c5554aa38ac2 0x1382545c2210492))))) (q (q (q (q (w 0xe3e2898545071e 0x4e43f882c31515 0x1ce42f4888b027e 0x8ea09fc6090c1a) (w 0xf5c26142998532 0x1ec20b8063113a 0x11e023883c80f7 0xaba118c2770461)) (q (w 0x8f207fc0ff023e 0x235208fc48d08ae 0x18c431a87350b42 0xbb457f85dc87af) (w 0x11f430f865b07ae 0x23ca222c445086e 0xbb457f85dd109a 0x111622288391232))) (q (q (w 0x1a5c46f83811289 0x170c2e689190e9e 0x69222bc4d515fe 0xd4c15983c710a2) (w 0x160c38a804504e2 0x1014174818d1372 0x12cc1c08431086e 0x1c744a0871b0962)) (q (w 0x173422b87ad0d2e 0x2ac1eb8a530b86 0xf5e2a48a44808b 0x10de1eb89cf1129) (w 0x1d4222bc41707f9 0x117c229837b01aa 0x1d4c003445788ae 0x115e22b84171416)))) (q (q (q (w 0x117e22684210909 0x29b2242c43b0d65 0x239420744c3824e 0x160e3a787350cae) (w 0x196a306c1bb119d 0x1ace05b88250702 0x13ca3a8c0210e35 0x13ce184873112a6)) (q (w 0xbb43ac82650c49 0x99615f863b0c36 0xafc4be854b0df5 0x28ec49a8896913b) (w 0x59c15f8836912f 0xb7e09682de919f 0x138243fc1ef10fd 0x1d0246ac51502aa))) (q (q (w 0x12be2b08767095e 0x22f413780f508e5 0x1e140d9883d145e 0xc6c46a83ff0832) (w 0x29fc36d871c88e7 0x23943aa870691cb 0x158423e874091cb 0x1c44218870f164a)) (q (w 0x141444184150832 0x24d618d83ff09b2 0x28bc29a88bd0e89 0x29fc38e831b11aa) (w 0x105438789350e0a 0x1d161ff84190e22 0xe54203869f0b49 0x173439a8af710aa)))))) (q (q (q (w 0x15ec37086d70c76 0x10dc14384d90a0a 0x1c7416387450dee 0x54437f80cb14fe) (w 0xc6c49a87050f92 0x106438884150e1e 0x11cc441440787fe 0x15b423a847d0e3a)) (q (w 0x235449a870511ca 0x1c4420a870f0636 0x161221bc3ff0832 0x1fec34b832d0b9a) (w 0x59c0d244738962 0x32c163847289b3 0xc6c2038707086e 0x105438789350e0a))) (q (w 0x101e1ff84190e22 0x9360af81670499 0x20b42e686971045 0x1bfc20383e50dde) (w 0x1c1406587c902a2 0x1c4420a870f126a 0xb1e16383ff0832 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,767549121592844646420557381636),(2,1026939476592099475),(5,38387195256942410892484649),(6,11953868503918762827785),(7,1225023080250851333),(8,1315079681447624741),(11,515044718533180521813973803150),(12,139103723774005),(14,6936718953624775114885),(15,564563529583925776382690467982),(16,16979255381),(17,7231862353554427674757),(19,37782510923156367232917521),(20,176477455179783),(21,153936527155207),(23,761165517469425716),(27,8781690615065086386311),(28,257517825333530544712203034632),(33,1842126184927273015),(34,119989466688488443333648413),(35,62871669760841432983281716),(37,218257957208073),(38,120960574890117),(41,2109610781212800345787967560032273),(49,123709890871453),(53,8458074321168365905515481684746257),(58,8117414164280642871429),(59,8117495237321145188509),(61,1013428127148540061),(62,1765453937969848326),(64,71938096854073946101915783),(72,115465919361883271307444302),(76,544751954929953648937278734472),(77,1540284404982276118),(78,37388756635213832344620619881421873204),(81,84627906768341584163438598),(82,1270064574820999191),(83,3837283095438514372616),(102,1720444882952609847),(104,3173083187703512612868),(110,5172638439628049542548909741834397),(114,1026874047126208553),(118,8191345273908451582099),(124,1441203012411834397),(125,58337681410420518612508813),(127,77077212075463599306448948),(130,66498594793639009963974801),(133,1139534415481471191),(139,103915459944500),(143,1148541614735728785),(151,7674768878700193783944),(157,37782769078483210838540293),(158,139101174472756),(159,765085331473495846561048240166),(163,107598382910851810972770309),(165,6004316231099598000573751083728900),(166,95119098552372),(167,92919806599220),(168,125905424130100),(170,125905692565556),(171,125905155432500),(172,774711505958502453),(174,139103053717710),(184,139103321989303),(185,30829748429675369062522886),(186,6004321182859828938078344638955526),(193,2361467000100808409132),(194,11437445242095434915881),(195,1040442027123286151),(197,1035927981531652233),(199,4612235510914549719069),(200,7261914757906635710466344683380773),(201,8522967772538977574967),(202,127007486189734),(203,76170850058410522416980125),(206,123710025187532),(207,67102983966009075858382998),(210,2089062),(214,4648863265240792809516),(222,1711436586065436741),(224,114859316620756203868667949),(226,15385156547615750807578),(228,127007486189744),(229,8449599685440746815645),(231,69823362190001982730264615),(233,1927609368179474524),(237,7708107968795103873711117114548284),(239,13208337187768711503919),(241,1216014784571498502),(243,8781650092015966797969),(244,1892406),(246,120959232516253),(249,1783457341564592145),(252,67103057689934427164221585),(257,123709823770784),(260,314466089639638481471992684566),(263,107598382910852910686052425),(266,103366442385460),(273,1387177408666705956),(274,15385134050510213914643),(276,93694038664121072536961028),(277,19042574141505591390339090),(278,623988277804234894565610455093),(280,1842040971433844782),(281,2576175537922622588514282166984740),(282,12349374516),(283,12617973812),(284,106115557187636),(285,12617809972),(286,1013431976714281105),(288,314474552120465860267145093161),(289,4686035995257544884284),(290,1396149973305188390),(294,1071965566656651303),(298,106115288719412),(299,139102986289204),(301,106115288604724),(302,463922444504473607),(303,101717040758837),(306,8782597832630250512665342067834902),(307,167681563672652),(308,126941712344346214680379418),(309,9408974489714014150812),(310,139101174431796),(317,1711436584052023325),(319,1013428677844246688),(325,314473646274736963223181254703),(327,38385719337267581029810204),(329,106115557072948),(330,106115557081245),(331,4685936918815998222391),(332,102815344336948),(333,139100906020916),(334,139100905914525),(335,139100905775156),(336,106115422724148),(337,8412706206641257250948),(339,139102986444973),(340,139102515626037),(341,139100905906228),(342,139100570230836),(343,103915527053364),(344,13134545706772720951337),(345,1441187618913329169),(346,63144333702548070753345090521059696648),(348,1751935993403334700),(355,1031441426146107444),(356,14462814842529937571886),(357,292768063391186961),(358,1892478),(359,1950092727203307558),(360,1148524020200898612),(361,54500457420635230185836317093035835398),(364,122113313990050586065993769),(366,12819292332),(367,123708011642932),(369,77077212075463598836686900),(372,16980295892),(386,27448221702),(389,8191322743263783526545),(391,125907840344228),(392,11806479192864413949969),(393,841837009335653207689405202438),(396,1148541615004664012),(401,959379980864856197),(412,4686035998008270356542),(413,807160482324201356930176049158),(414,3763523147339181645830),(416,17114456236),(418,968384434159108228),(420,127008023109777),(421,999917878962151559),(424,1819489987679600669),(426,38386973868998525683163140),(427,123709488177345),(429,140202431127709),(432,54500457445393728555608038809773588484),(436,936844940499099784),(437,7969930299075065339973),(439,140202833862860),(440,972891882211819653),(442,224306412503116),(444,8080633277118822875268),(448,193520556818509),(451,257519336601526065335468851208),(454,126035128835749417312296977),(455,125907840139428),(456,8301823051074750234764),(457,15973589168),(458,18790662149),(459,9371981930071911170222),(460,564564738657323847749649629316),(461,17114587340),(468,1022576859608056048778349821956),(471,123709823844512),(472,131406270963916),(473,932349587209011350),(483,3320778767723590647824),(484,3542180230654153293840),(485,1013428677307343008),(486,129756332417199),(491,4612122919273859915805),(492,112713432309933),(495,68010268698602297154052241),(501,257522056942897136030431387656),(502,314470320990746151607964385324),(505,10920940922624901677063),(507,9408866404422468894877),(508,102762089251001896788328454),(509,118761551700173),(511,125908578640073),(530,15237452008780970213426),(531,311998672632262977016475861000),(533,124826092304153396034289690),(537,1837521980522930254),(546,314466089861098491197576781853),(554,468430991934283783),(555,123709488275657),(558,4685896368825353822246),(559,37782474065712411606368285),(562,139103322218702),(565,107598235323373026097266693),(578,21104030009139818044563183467112267805),(579,237713202851774116047855476780),(580,4649007398023202455628),(581,37782658434058561656365097),(584,1013430876934693071),(587,1148541614803247264),(590,8449613206687674122437),(594,7674764365205163180177),(598,12987079838376689000521),(599,62870636445900541510008924),(604,314474552415622775944287592494),(606,1013430327178862752),(609,123709957972125),(614,3579091739246523285552),(616,13134550211474074664996),(618,1441221704109383721),(620,140191423864871),(623,1540298698364862486),(633,1032479775533247784055673954340),(634,3837386685926659776550),(652,139102986404013),(653,4686035998008136097852),(655,138554371768461),(662,9408974511706863960236),(668,9372008965414309183681),(680,139102516707485),(681,1927607717301207090),(693,9335079445718407290932),(700,140202699505868),(705,124830113842981351662739478),(709,11363757328498919055401),(712,8302034753247350751377),(715,115464222261428487545389103),(716,213856219611140),(717,3468379733113528565768),(718,26374217734),(719,279253416017051656),(720,3449113),(721,213858904293420),(722,222652312633348),(723,224851335888900),(724,972895730703843460),(725,15385147560759206117436),(726,12655038443398636167190),(727,986405429000274077),(728,3547445),(729,127001042673703),(731,3318031),(732,3350799),(733,3481873),(734,3547409),(736,31133566511758590756855849),(739,292766964349321224),(741,3514649),(742,3547417),(743,3186971),(744,3318043),(745,3350811),(747,38387232159456451411697686),(749,3350821),(750,1819524072808636460),(751,3252519),(752,125908376657972),(754,76169411036720840517574803),(755,3449129),(756,3481897),(758,3547433),(759,216057927548972),(760,4612172457769041264669),(761,217707194990636),(762,2695441),(763,222105241501740),(764,224854020571180),(765,213861052039244),(767,53174799121506871477966415013584453636),(768,180754056774254434498985984009),(770,106115154288692),(771,216060075294796),(773,3210003715043231039496),(774,13134550210374361554989),(775,1072094462027980942672472145961),(776,15237582613718174720038),(778,3137847),(781,3547447),(782,220458121805900),(783,222657145061452),(784,7139715218935050295962471324303388),(785,68916889244802979571433629),(786,37478951172067865758367772),(788,3187007),(789,314474553005990655443782287404),(790,1761382),(791,15053106167432971141196),(797,3547457),(798,3252549),(799,4612172460519632535612),(800,3252551),(801,1445724207111176252),(803,3252585),(804,314474552489432276285918773270),(807,3449161),(808,3481929),(809,3514697),(811,15237433991081509568534),(812,3318109),(813,217709342736460),(814,38388006882169101574660118),(815,222853690697250034379781521457),(816,17114456257),(817,119998505593084561550655492),(818,12282208403),(820,122060489269405),(821,9408852906269245440157),(822,31435650401709160040374280),(823,3514709),(825,2810153),(827,3449175),(829,591766774650192435390859231254),(831,4612122911576070422557),(833,37480131907821365579317276),(834,7261726628803544325791146861584425),(836,12618036865013211799574),(837,436896997912944662),(841,3514721),(842,2398346974700297912356),(845,9408839379524223475862),(846,3449189),(847,188022327394323),(850,32946770778245046251143196),(852,3449191),(853,3481959),(857,871539107576426620994839527430),(862,51682885574663),(863,14765695045),(866,15237582613718174720022),(867,15237573608719084118071),(868,1540287703248609299),(869,1278037),(870,126035128867289459990429732),(871,3320765255823787220996),(872,3837386685926659776553),(873,31435650392705809278074888),(874,59157542297215067108546494029210615860),(876,8302007727800557576352),(877,17114325164),(881,986405427121201292),(882,4095609582160590848076),(888,8191178622027588354190),(889,8302034753246813757468),(890,1720444884026351671),(892,139104060350621),(893,4686022494354267406391),(894,2140061028622278901764),(896,123709488275613),(897,8458074320261265653906236120612908),(905,119696643221686663911120925),(908,1072093856163118585756160286761),(911,12618036868861838114889),(912,9408695258289840373905),(913,9335115467911443488821),(914,2892057),(915,31133160660864922755940356),(916,1720444885033271358),(917,1540282755446382614),(918,1878069770868924493),(919,1139532766214004893),(920,3416421),(921,423386198426435592),(922,3383639),(923,4686036004053637832752),(924,3383607),(925,14631444681),(926,3416445),(927,62870636653085369849487496),(928,4612235516962065334364),(929,4612235513113774637133),(931,1265563178176782358),(932,3468379744109852803089),(933,13023973324872827199510),(934,1396149973036736534),(935,3383679),(936,8322211925),(937,118761551634565),(938,12953575596),(939,13208364209916567396422),(940,11437553318590417379350),(941,10805313600),(942,4612235513111626752041),(943,1278005),(944,4611978786491718869014),(945,27179786246),(946,3579091739247999860758),(947,4686022494356415168604),(948,210562987049040),(949,64987179143083960426365063),(950,1819489987813892140),(951,123625283092460846325055492),(952,3416405),(953,16980418756),(954,93694887245879708083363862),(955,4686035980413466746902),(956,115465033918161135642271766),(957,968391031631978653),(958,999917878962102407),(959,4686035996358532931639),(960,4686035996357056512053),(961,2398355982998929981462),(962,17114579119),(963,1139516819939524660),(964,1860020734655873062),(965,945882303675396962261567692846),(966,139103590645948),(967,3320765255823988736044),(968,1585320401457242129),(969,139102986444852),(970,14295793757),(971,1441187619047596049),(972,139102986289309),(973,139102718173341),(974,972890232944377992),(975,3416373),(976,14906410433261427195948),(977,4685909894469454929975),(978,12349448244),(979,15827878425728094232661),(980,210560839303216),(981,218256749289476),(982,3383655),(983,1720444883154198590),(984,1139534415682797773),(985,139103322153148),(986,139103321694260),(987,15385147558008749203492),(988,869295894495019144),(989,4685765761687045423142),(990,45633423876103),(991,17113473047),(992,11437553318590417354790),(993,1616826354777866278),(994,2629929),(995,5152286703870634715870868393869454),(996,125908377215140),(997,1445724208050700348),(998,4095636601008770613294),(999,14906410433261427138601),(1000,1724930340168548422),(1001,31435650401713008532815880),(1002,31435650392705809278091272),(1003,31435650401716857226207240),(1004,38387896201690914952200230),(1005,3320765255821304053764),(1006,1711498158918287452),(1007,139100905914420),(1008,4612235510914550038588),(1009,4612235510914415722556),(1010,1387141674270367780),(1011,1878069772278399036),(1012,12618144956902162448454),(1013,8302034753247216566432),(1014,139102919516317),(1015,1441221704109449264),(1016,1396149973036736550),(1017,4686022487209388245054),(1018,3514711),(1019,2810167),(1020,1540300897656692758),(1021,3579091739247999762454),(1022,3579091739247999860806),(1023,4686035998007800537158),(1024,11437553318590417379366),(1025,121332028120386467543837097988),(1026,1711437685778513980),(1027,1139521219596877969),(1028,1013416031379972253),(1029,194068164886588),(1030,3579091739246523301948),(1031,1031444175731146957),(1032,4612235510912603635741),(1033,1135037963283595468),(1034,1445724208050831420),(1035,1139534415682773193),(1036,6456765792650860642348),(1037,3468379737511575330854),(1038,106115691421853),(1039,12953518237),(1040,12544240884268099321929),(1042,218254266122244),(1043,1135037963283333292),(1044,8191210155471317213334),(1045,99135754568056224505733137),(1047,846789374361613980964590379047),(1048,126035128867289459990233148),(1049,1031425481348718644),(1050,3800484172986658922518),(1051,314473646274736963220564008998),(1052,1445725305884565583),(1053,12101528030948740333609),(1054,106115557081140),(1055,9298023809293778911284),(1056,16980418724),(1057,37783433323421443952320585),(1058,31133566403654604560826376),(1059,125906430500916),(1060,3837283095438648590344),(1061,15053115173532311601228),(1062,153937466695687),(1063,7674683292164526555269),(1064,108211847827263496127111209),(1065,1441220604597878813),(1066,153935319212039),(1067,14497259613),(1068,1585335794821341257),(1069,125908376912005),(1070,153936527171606),(1071,4686035995257544867895),(1072,121510330744989),(1073,990895282853224595),(1074,16979959860),(1075,3579091736498750930966),(1076,7674624745370176069774),(1077,10920927395334150496294),(1078,10537320595),(1079,29319845655362830996938769),(1080,3579082725450198794288),(1081,139101174267956),(1082,15101288605),(1083,3210116313280856645670),(1084,32644797613767974040477737),(1085,8302025743298780012704),(1086,15369674957),(1087,1441249195926757405),(1088,10920940906132697063462),(1089,125908847075529),(1090,7674638264415596716168),(1091,140202833838225),(1092,1607853794636169276),(1093,10920936402533539455012),(1094,257522661627167870578587910151),(1095,8301904129064263073949),(1096,463910897484972039),(1097,38387490413869084560539692),(1098,2089014),(1099,139101174431904),(1100,405366852517535750),(1101,1013428677844263072),(1102,4685968426419391750166),(1103,104466222637213),(1104,37782510954696407897251876),(1105,16980418748),(1106,4612235516959917588540),(1107,102266125279367),(1108,8191178622027387027601),(1109,905329638712156295),(1110,101166747983924),(1111,125907571351604),(1112,8301827554674377588872),(1113,8117414159882596360325),(1114,7261414630130764430353781572075593),(1115,8781650092566125265041),(1116,1824027674583752780),(1117,123709756670109),(1118,15369609417),(1119,139101174472878),(1120,1720444885033402430),(1121,15369347124),(1122,33551012250551835888664620),(1123,4685968444562810036279),(1124,1013428677710028960),(1125,106115624304785),(1126,14429692051),(1127,314473646274736963220765335593),(1128,1783495277937418316),(1129,1842126184927125545),(1131,572010485097603134),(1132,1761334),(1133,1396163717401862163),(1134,170428463505427),(1135,1585336894333083677),(1136,1585336894333083733),(1137,846844682422641374280125177878),(1139,4685968444013859799102),(1140,38387195225417763256680495),(1141,68010268667072701447536797),(1142,3837138962656239206408),(1143,1139534415078727881),(1144,14967038156),(1145,27179327494),(1146,139102919524565),(1147,14094708658021262041135),(1148,4685968442362645954608),(1149,62871559003799854209179781),(1150,1148524020469465248),(1151,120960709206217),(1152,3137817),(1153,1585335794821406800),(1154,1711436584052072507),(1155,7674750854955835474065),(1156,14429642884),(1157,1720444884831576111),(1158,1585335794821341201),(1159,1148524020469465245),(1160,314474552969101674194794111049),(1161,12483698833),(1162,2140043014223769698320),(1163,1416267478572167747479789415536990536415387656),(1164,1265581320789745743),(1165,1639378441399271473),(1166,4612140932571649646633),(1167,3099395317541934088198),(1168,14093884498192760496175),(1169,1396146124343336982),(1170,1761406),(1171,1265580220942393389),(1172,15385147564608570695757),(1173,140200686092433),(1174,120411020501149),(1175,4501446954581060010003),(1176,2924897),(1177,628945781760990156851004973196),(1179,11953868506667541897220),(1180,13134568226422474448964),(1181,119696643221686665119080477),(1182,15101321420),(1183,1441220604597739537),(1184,1585335794821480477),(1185,1148557006153965620),(1187,881516070503235683983752314957),(1188,175934544551998),(1189,51509653793491581023410511206200524804),(1190,14094897809210108289103),(1191,1441221708136063035),(1192,3099287206958534279172),(1194,12101532540045925842961),(1195,12953534641),(1196,1333122667058085893),(1197,10920940921525859852293),(1198,8302025731200729169972),(1199,1148557008100360349),(1200,14093884496543492988990),(1201,7121298993149788815517),(1202,9298167939327409692828),(1203,981902929958609095),(1204,1148515222295814196),(1205,547235391754325861582085693575),(1206,932341890627543180),(1207,4021840617514677665836),(1208,4095636594410358423596),(1209,1819489987478298665),(1210,8117414157133615865989),(1211,869295895434543239),(1212,4686022485558174400572),(1213,222656943792151),(1214,2398355985748178911254),(1215,704566),(1216,31434469665959508711882760),(1217,37782510824075525693349910),(1218,1032278),(1219,1531292598890307652),(1220,38387896201692564689477661),(1221,68916741666351189388239046),(1222,4685909891719199383600),(1223,544757996422821468137025249288),(1224,1400689311288639550),(1225,140200686092304),(1226,314468205850118613582657953800),(1227,1720444885033402462),(1228,1148556458747240655),(1229,8117490733720645378193),(1230,16980287693),(1231,936844940499099788),(1232,139102516387892),(1233,6493974569610130817159),(1234,1499238),(1235,107599010100150317097787465),(1236,11437445232199360462895),(1237,6287802010311564371225781291073540),(1238,27447959558),(1239,7674638256168252850309),(1240,1441187618913361937),(1241,14020088513050138124341),(1242,1585320401457192977),(1243,6287861441105705293721939002884118),(1244,16980418780),(1245,96718751334928171791433734),(1246,8783224230593356638304708596260905),(1247,37782510954696409709248534),(1248,9335065899184658939956),(1249,12618036868861838041110),(1250,6973441285740873613399),(1251,139102516682909),(1252,224855966539780),(1253,846779399948766841137961443332),(1254,562985691509088278),(1255,3579091739247999860791),(1256,14130674378808127684616),(1257,436899197472710678),(1258,563003285842878486),(1259,14020966716625669070893),(1260,4686035998007800348727),(1261,1540278906820018231),(1262,38388006841624610166202397),(1263,15237582629114357489719),(1264,140202632265903),(1265,990910679573143685),(1266,547200933162082224655479414792),(1267,8301967182757513920662),(1268,140202833731774),(1269,1139540463197888669),(1270,139102986444957),(1271,1013430876397731997),(1272,125908847075461),(1273,139103590424753),(1274,846779545021554828),(1275,12986944728738600443921),(1276,8191286718314249896081),(1277,1062976519612522641),(1278,1441187619047546897),(1279,4686035995257544826909),(1280,8302034753246813757597),(1281,1148541614534819985),(1282,7674638256168252833927),(1283,153936527015953),(1284,1139528917520589001),(1285,123709488177287),(1286,123709555384477),(1287,1148557008100360244),(1288,32945590051500394952376348),(1289,1148541614803345562),(1290,8302034751047790600349),(1291,11437553318590417354774),(1292,4685968444013859700798),(1293,1148524020469547165),(1294,7563957791726800871560),(1295,1013423728363749521),(1296,31133418946813199999688726),(1297,140201625723056),(1298,140201692881072),(1299,15385134050509878370341),(1300,1441220604597878837),(1301,1013431976714739913),(1302,115464222261428487545348143),(1303,1148513574035103796),(1304,1148557008301686836),(1305,1013422626637562001),(1306,1139531663682019473),(1307,1837528577726980174),(1308,38386715538020300621275180),(1310,4686036005155297280085),(1311,1860038328989499447),(1312,123709353992393),(1313,31133566511758590756855830),(1314,4612235510914549817373),(1315,118211795820677),(1316,828762948495523990),(1317,8191223667918795579534),(1318,4686022490505305563183),(1319,14093884498193632993367),(1320,1585320401322975249),(1321,14647975850252555231250),(1322,7139717694814981225207089441652780),(1323,139103322087600),(1324,139103590424733),(1325,114859759342613973703311405),(1326,139103322153161),(1327,110510112833552),(1328,905303798645293096),(1329,1139534415078629428),(1330,188022797295635),(1331,1013427027637182621),(1332,1396163716931960851),(1333,15385147574503101579341),(1334,1013431975707672733),(1335,1031444175731146949),(1336,1720444884026613847),(1337,38386900045993434027507756),(1338,15054128484548451450958),(1339,30829305680793252013326340),(1340,274854424721399925251499933700),(1341,8781663611061588770958),(1342,1720444885033271343),(1343,4686035998007800373303),(1344,123709890928846),(1345,8191210155471317213326),(1346,30830929165428868883472390),(1347,4686035998006323953693),(1348,14093884496541143916583),(1350,7708107968795214563182758626598972),(1351,8302034749398522790045),(1352,15237402456538739040278),(1353,1261055728110870545),(1354,1842007985816510510),(1355,1585320400853246025),(1356,37782252628212986168188974),(1357,14610393324560448962604),(1358,14610114072242869862417),(1359,139103590686933),(1360,4685968444013389815863),(1361,945824578020921707974638534718),(1362,106115556941876),(1363,12544348973408069525572),(1364,12101951378110745747497),(1366,4612235510913610252317),(1367,14093884496543895789647),(1368,12544348975607361216585),(1369,12618144960200965808201),(1370,89464348029149190027550728),(1371,106397573658627413568462856),(1372,14020088513050138288205),(1373,12101532530700077006889),(1374,1724948480633724969),(1375,11437445230550092996630),(1376,15385147574503235821645),(1377,96725429056286703745384493),(1378,13208422760010325221414),(1379,14020088496555651866684),(1380,115465033918169381509677135),(1381,13422952457),(1382,14020088513049668362285),(1383,563003285842878534),(1384,14610114072242869878825),(1385,1711436585125814331),(1386,14093884496544365289527),(1387,9408852908468671774877),(1388,1441221704109490231),(1389,1819484489450373164),(1390,7305658333200229924999),(1391,4612140935321771155529),(1392,1783494178157273166),(1393,9334921800490532733085),(1394,1711436585126035507),(1395,8781690558432586162184),(1396,84628128169806164329570359),(1397,1639370194458083389),(1398,314469716527836344293712699447),(1399,855785096552431751),(1400,463918595274367017),(1401,123709958094993),(1402,15385039471619370270793),(1404,2576175537620538743601358491303982),(1406,1585320400316342301),(1407,1441187617906696221),(1408,563003286044237884),(1409,37782658542159797596684305),(1410,26296719413556568553611286),(1411,124825465155388385798840342),(1412,222656809328663),(1413,11437553330685716389941),(1414,95669055627419),(1415,292767513970974726),(1416,1013430876733251777),(1418,11363649248705133297709),(1419,1585335794821365789),(1420,126034354081518715711144013),(1421,1013431976714690720),(1422,67102135280663800793243798),(1423,1540287703718486023),(1424,1585320401457242185),(1425,12282159236),(1426,1499262),(1427,222660030251014),(1428,101717107875892),(1429,7708187255893969360900892949749789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755337,get4 s2755337 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755337 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a1e6c3cd0fbd 0xb1e18d82c70ee6 0xc6e163846f0ebd 0x1cd458f80ad164d) (w 0x7944b885f702b2 0x9e4144821b0d1a 0x12bc25887f30ece 0x1cec23e85610a36)) (q (w 0x12ba0acc37b073e 0x11b439d8159038e 0x11f40c786f708b6 0x566218871d0ac2) (w 0xdea0e3c45b0ebd 0x71c3af846d0cc2 0x1c3c20c871102b2 0xc6c38d82c7082a))) (q (q (w 0x1bba0acc7c907fe 0x1c144868665120e 0x88c3f286f70cbe 0x76c37085b10166) (w 0xbc425a81ef076e 0x18cc347847b08ee 0x1c1c14087b71142 0x1c6c3e4813702b2)) (q (w 0x1c441a984310636 0xffc20a870f0832 0x294a0acc883058e 0x1de20e3c5a10156) (w 0x76e3a7873508fa 0x8ea163c3e311d5 0x26ac0b9431b82aa 0xffe236899a82e7)))) (q (q (q (w 0x2b12203c15710e5 0xea21bc90b03b2 0xa0454640898112 0xa7c2c344738746) (w 0x4b42308202895f 0x1c244e1870e8407 0x161e05d870a8b0b 0x2b8c3af42038406)) (q (w 0x80c23282a70eaa 0x225c10d825e8407 0x12a411f875b0406 0x1c2c531820385ca) (w 0x1d161018792854f 0x1d14096889b08c9 0x80c09687868e8b 0x15ae2b586ca8ee7))) (q (q (w 0xe740ea840700f1 0x15ac36589c113d6 0x75610182a70ee6 0x15ac0ea84b70f19) (w 0x1dcc3a282a7027a 0x4f42c041d58406 0x55c484809c873b 0x14743aa82fb0476)) (q (w 0x4d409e83d3073a 0x1e3204ec20303aa 0x80c09e809d08ca 0x1dcc15382030ad6) (w 0x27615383f505d2 0x1c720eac7b305d1 0xafc17484611462 0x1184518420385da))))) (q (q (q (q (w 0x238c2418528854f 0x1c7415f86c5113a 0x9c43ef81d7054e 0x1c2c39a87390196) (w 0x18c401488f30d82 0x1bdc01082710406 0x27438381d5053e 0xdbc3c241d58e1e)) (q (w 0x11d45794203933a 0x1fd4503840f0dde 0x2c2c54886190b86 0x1e64101871d057e) (w 0x32c05983310dee 0x1c3c23080190e2e 0xba404e870703aa 0x1d3c54487f083ab))) (q (q (w 0x1a101c2c50e72 0xa9e37f805d00ae 0x1662107c4f9041d 0x34217dc0c3018e) (w 0xfcc4dd402d805a 0x1bfa1e9c63b0bda 0x2a9410a41a98352 0x86e10d86fe87e7)) (q (w 0xc020a8c1510dfd 0x5843c1420b8416 0x101e55387508603 0xda44b4873f145d) (w 0x18cc2a587e6881f 0x1bfa25bc2ed12fa 0x23d44b3451d8f72 0x7dc2fc456b9412)))) (q (q (q (w 0x2a5417682f10576 0x26443a6458189aa 0x17b620c8a0c8b33 0x24f239fca651049) (w 0x7e4041839100e6 0x46603f81188723 0xd2a3a2c64d1075 0x1ffc3a8434b8942)) (q (w 0x1dce09488aa8e9b 0x1b623bcc377101d 0x119c1ef46d98832 0x4be1f0812e87bf) (w 0xda233cac10ea1 0x149414540378a62 0x5be0b7888c8517 0x1f5a104c2bf0411))) (q (q (w 0x207407d478388f6 0x10de0ee843681f7 0x1e9a023caa5008d 0x15842cb478788fa) (w 0x26609480988b2f 0xf3207fc12301fd 0x6ec4b743cd8afa 0x14e0fe80528afb)) (q (w 0x290c107856f144d 0x64437f802f098a 0x134433c86ab0ca2 0xfa434486750e62) (w 0xbe184875109f2 0x1bfa0c8c2110dfd 0x53437f42118426 0x84e12c86fe829b)))))) (q (q (q (q (q (w 0x1bfa12cc25b0dfd 0x81c37f421d843a 0x81610286fe840f 0x1bfa02ec05d0dfd) (w 0x16c37f405780ae 0x53e0a786fe80b7 0x1bfa12dcb290dfd 0x5e437f417782ee)) (q (w 0x5ee0bd86fe82f3 0x1bfa0c0c1810dfd 0x54c37f417f82fe 0x18603086fe82a7) (w 0x1bfa0bec17d0dfd 0x69c37f41a18342 0x68e0d186fe834f 0x56a0c4c18d0311))) (q (q (w 0x634130415b831a 0x19e0c6806684c3 0x245a0c6c18d04bd 0x54426e425f89fe) (w 0x15be140885e89bb 0x94c17b81770529 0x1aae10980db05aa 0xbfe10d821305fd)) (q (w 0x18fa37fc93f0f41 0x1db41df84430a16 0x24523c9c5a506ea 0x147c2a047999216) (w 0x87409888b08a83 0x1c9a3d3c06f0f43 0x84c28e47b38702 0x1ee612c82f88a3b)))) (q (q (q (w 0x6ca3abc5230ead 0x13823e4c211040e 0x15123ebc5130642 0x1f961ee85130436) (w 0x66c0b4801506c1 0x19dc2f386c91102 0x193c41d80550662 0x66e0308a60802b)) (q (w 0xc8623683210805 0x27721b0c15310b5 0x1ea42c747e7850e 0x3a445380068b1f) (w 0x1ea608e812101ce 0x69a3f8c1510469 0x17bc16447ff82fe 0x10341d3840a8593))) (q (q (w 0x102e264857a874f 0x7dc4b9876d0489 0x132602b89a2848b 0x208e16085251181) (w 0x133a364c6c90095 0x14244448509028a 0x11f458f41458512 0x16c0be851c905b)) (q (w 0x6cc0a681a880b7 0x100242dc1790066 0x228a439ca6f08da 0x8442a243cd879a) (w 0x4cc53642118a2a 0x220e1e88a249103 0x192444c13312c5 0x123425f488d82f2))))) (q (q (q (q (w 0x226c1bd445388a6 0x4b413fc27f097a 0x104c13f448d8826 0xfbc05b89ca84ff) (w 0x12f40ce471f8e3e 0x114c18c84c0833b 0xc6620c86d907c6 0x676464819d0981)) (q (w 0x96c155814d0429 0x114e54a83748557 0xdea211c4230849 0x220c1bd4425810a) (w 0x21ea1c7c151071e 0xc7c01144bd87c6 0x27841c985788db3 0x288c41e826b0a6a))) (q (q (w 0x282135caa5027a 0x64609180710322 0x60402b80d915b9 0x22cc11d4181869e) (w 0x45e08b831a869f 0xc6e0ab805f0db1 0xbec06f85d50295 0x3ac07f40df92b2)) (q (w 0x89c16442fb893e 0x162a164c24b0492 0x11ec3c843938442 0x15e602886008a6b) (w 0x17408080e7000d 0x2874236807300ae 0x1cc264458b843a 0xc8e191837b000e)))) (q (q (q (w 0xc8a264c1510345 0x29bc20043238246 0x2874212809e8c03 0x109610e809f8246) (w 0x287404f83d506f5 0x5dc45f46d9843a 0x21a425086f08f23 0x48c06d83d5010a)) (q (w 0xefc2c0837481b7 0x7940c1458188f2 0x79607483b28307 0x1bc03886db0f51) (w 0x1b6609186d88db7 0x23e437681d9059d 0xafc23f85270b26 0xee42918a18859f))) (q (q (w 0x1e3438a452788fe 0x10943774593853a 0x200a212c73b14be 0x26d413e86f1816e) (w 0x18ec34982ed05de 0x166437686eb0186 0x11e42b387af11d2 0x1c241108891057e)) (q (w 0x2c542bc8ab69007 0x1a4c17789a911ba 0x18ec30d85b10ca6 0x88449c86a30d42) (w 0x18ec39182ec8d43 0xf5437789550caa 0x1fb41bd85370a7e 0x1c542888593040e))))))) (q (q (q (q (q (q (w 0xdf41c2838b0d42 0x1c5c29388030d06 0xafc38480f70ada 0x2ec38585570e3a) (w 0x2a54405438b8862 0xee416786870966 0xafc341845108fe 0x9f40ec86f0859f)) (q (w 0x1a4c17682ef136a 0x1bac06180c70c76 0x1ebc2cc87d90dda 0x88438484790ace) (w 0x156c1c540c3857e 0x87406d83228717 0xf144c740db8cca 0xc8e38486ef1596))) (q (q (w 0x2b0a1c5c38b11b1 0xb042ee878b152a 0x16c431d85270a46 0x12cc346874f0d2e) (w 0x18a44d283b908fe 0x1c1434086870cb2 0xb3e167868308a2 0x13a431a864f06b9)) (q (w 0x1c8c15f87bb05da 0x14dc29f83d51596 0x1c542c98511040e 0x155c38e871709f2) (w 0xdec11088ff0e12 0xefc46c855b0fda 0xe2c384837d070a 0x10c405d870b11fe)))) (q (q (q (w 0xb3c06188d88717 0x1c7447f87090716 0x3dc2b684310aae 0x30e3af80bb0e16) (w 0x1ddc29380b70d9d 0x1c2438b88d9057e 0x1e0405b8354859f 0xb3a1c5c2bf0eee)) (q (w 0xe2c46c42cf8ab6 0x1c6c1c5c443124a 0x27c438a40c38186 0x94015800710d6) (w 0x2dc42e80ad01a2 0xae20285e70b42 0x28d2068c4a10939 0x48c03983e1133e))) (q (q (w 0x10c423a832311e2 0x13f437b838b0e36 0xf8631680c30e12 0x27c1da803500cd) (w 0x83404583d50a6e 0x1fb451a860113e2 0x5044228704806b 0xc0c0d787150616)) (q (w 0xd62008a35006a 0x1bdc38d84310646 0x1c241f084fd00aa 0x22e061838b0c5a) (w 0xe1402980350ddd 0x22c23c847f0d06 0x13f41f085570e3a 0x30c218870900aa))))) (q (q (q (q (w 0x1bdc1fa838b0e36 0x2cc21888ff0c5a 0x54c0d140358b0e 0x1c2c209885680a7) (w 0xdea01ac0350e22 0x125409384c31636 0xd605d80348117 0x49c24b84c306f5)) (q (w 0x42c248837a8187 0x59c09f410b8f62 0xd44e38706827f 0x10c44f641538ebe) (w 0x54c38584410dee 0x54e01a87070e22 0x39c431881d0239 0x1d5206ac12501aa))) (q (q (w 0x207c0cb82fd00ea 0x7044db4075824a 0x170c3cf873d0e72 0x2b402580e10b8a) (w 0x8842b080b70f56 0xc2e3be80068347 0x68c384841513c6 0x49435580d50e0a)) (q (w 0x10c423a847f11a2 0x10d422180350e0e 0x111c37b843f0e16 0xee43b48aae870b) (w 0x3541a284108717 0x23c21dac41513c6 0x278c48483b50ef6 0x68c32d43e1882a)))) (q (q (q (w 0x12c3d580e08347 0x33405685f30097 0x1cf43a782030382 0x1a3c34685cd0b62) (w 0x68c1dc84b30d2e 0x10461108561016e 0x25d4037805d0131 0x3ec0804099824a)) (q (w 0x40609280e710c6 0x10461f084110e11 0x19b2220c1250d55 0x114638486ef1596) (w 0x1c2c20884410e09 0xe1410d871b0e22 0xd438384310436 0x111c37b84350886))) (q (q (w 0xe16388871b087e 0xed20d1c1a311b1 0x1c2420a89e31212 0x10c423a847f0346) (w 0x10d422180350e0e 0x111c37b843f0e16 0x2dc16186fc8347 0x4fc52687d90726)) (q (w 0x2364110856102ce 0x1c24012855b0e2e 0x344200413f82b2 0x27c409f800701aa) (w 0x1c5c00588d881a3 0x344005c7150ab6 0x1c2c22386f70346 0x10c401a8707087e)))))) (q (q (q (q (q (w 0x1c440a9871b070a 0xf40978aca81a3 0x346068892481ab 0x27604e81710e09) (w 0x1bdc225848d0e15 0x1c1c068809d0e36 0x84c404412f806a 0x4cc13f8586827f)) (q (w 0xd438380d1025e 0x24240808006806b 0xdc42d440d18132 0x11642b581018e76) (w 0x54e504812f91fe 0x84c129879105f1 0x1d7c4e3858682e3 0x34643080d08347))) (q (q (w 0x11b422d89670201 0x17ca080c3e1082a 0x234213cc2790512 0x9e43f087e3077e) (w 0x8845268891104a 0x1eac13c42898ac2 0x1a342e68203140e 0xf143f184b50d2e)) (q (w 0x60406842038ac2 0x1c5c10186ef0692 0x155c38e80350512 0x2b438581010e12) (w 0x1c6c38880bb016e 0x34646c875f0346 0x12b40ec83bf08a5 0x1ebc17687ef096a)))) (q (q (q (w 0x1d3c31c86971002 0x170c2e585cd0e72 0xefc25a4101857e 0x1eac31c88d10d26) (w 0xafc4be82ed101a 0xefc40c8a348303 0x12d425686ef08f2 0x5ca0d1ca510962)) (q (w 0x1d6440088f7018e 0x18ec30d874f0fde 0x9cc0d186970d1a 0x2dc056818104fa) (w 0xd42b7871b08de 0x11cc25a41738442 0x1cf431c86970962 0x7662e285cb0b9a))) (q (q (w 0x1c4438381731249 0x36a0b9c7090b0e 0xb41ae40db8fda 0x1a442e6864f140e) (w 0x2b2c52883c50d2e 0x1c2420280db0dde 0xb623786bf0e0a 0x1f8c23c83bf059d)) (q (w 0x1c6c14085610fc2 0xd405b80ad005a 0x5cc38487110e0e 0x36e5928704805b) (w 0x1d7c2c38173005a 0x54c38d402d81a2 0x105438380350ade 0x161c2ab871d11b2))))) (q (q (q (q (w 0x2a016c0d1005a 0x2e2ab871d02b2 0x15bc38d846f11fd 0x1c7401a855f0e0a) (w 0xa2431640d18aae 0x1c2405680b7006a 0x155c38e89c70e36 0x1c4400588d90e0e)) (q (w 0x18e434981a28017 0x21544dd827d04e6 0x1c2411081010302 0x12d425685808203) (w 0xac31a86910962 0x1c7408087050cca 0x1c2401a855708de 0xee431d85808057))) (q (q (w 0x20143f187e10dc2 0xdea080c2810ac2 0x122c4b6871510e6 0x1b6c34d87051226) (w 0x1c741ad84a30abe 0x30437781230202 0x764140885d10de 0x1c2401a802b0e36)) (q (w 0x2dc056800b01a2 0x161c01687110ebe 0xae24687068017 0xb60c6881f0ebd) (w 0x1ea01ac3570e0d 0x1c0400540d18266 0x662005c75f0b0e 0x1a080c163086e)))) (q (q (q (w 0x62c0d441538696 0x86445441638342 0x60609382c682e7 0x62e23a847d0e22) (w 0x26aa0d1c93d0b21 0x70405b84ed044a 0x15841108249019a 0x2c32066c9970e7a)) (q (w 0x2c8c00383b30102 0xf540428869135e 0x2c8c07d86e28103 0x162c04c82f706f6) (w 0x100c181883b0426 0x1c14332808110c2 0x148415b821f019a 0x24844cb87290dde))) (q (q (w 0x1a343758125136a 0x1bdc30d85b10ca2 0x19d433c87350fea 0x107c2c2818f0cfa) (w 0x158438384a908fa 0x1c3c38b82a90e36 0x27ba04cc7090016 0x26aa066c37707a2)) (q (w 0x131427c861b028a 0x166438a867d0586 0x27bc23a87e50b0a 0x158452682211402) (w 0x2c387870915e2 0xdea07dc0ad016e 0x5161ee893d0cd2 0x1d7c23180cd01f6)))))))) (q (q (q (q (q (q (q (w 0x3ee38e871b0e2e 0x1c5441384c50cf5 0x1bcc4f7847510fa 0x13f437b84630662) (w 0xa940a287090e2e 0x2c38781ed05fa 0x4fc37b8463019a 0x1c1416a80b30dee)) (q (w 0x264388875b01f6 0x26638e82a90e0e 0x3543c284750e65 0xd6c487837b052a) (w 0x2bc410d80b30dee 0x1c24005870f0662 0x1c5c04c88950cc2 0x1c944da40998e0e))) (q (q (w 0x73c4cb40d5940e 0xccc375881b0122 0x209436187f5004a 0x7042f985f90cc6) (w 0x2b41d486d70c12 0x276416282c3016e 0x884271856108fa 0x1c6c3848705059a)) (q (w 0x246005870f0032 0x1ffc4bb805d000d 0x217410f821302fe 0x1bbc05b83a90b86) (w 0x63c37b866501aa 0x1c2438e856108fa 0x1c3c00c871b09c6 0x1c1c04c80910016)))) (q (q (q (w 0x24604c80910ab2 0x1d610d836100e9 0x220411e837906f5 0x42207dc463019a) (w 0xf740cb85450a3e 0x3ec49e848f0ef2 0x1bdc40f846300ea 0x2c38780190166)) (q (w 0x1d6c2ae802d0436 0x1c1c04c80910e22 0x86c0b8402d8b0e 0x49414a82f680eb) (w 0x94c0bb875f0123 0xb54060821b0426 0x1c1c01680cb0e0a 0x22a204cc00b0e1e))) (q (q (w 0xa5415280830f8e 0x148410f88cb0102 0x1c7423e891108a2 0x1c3c19884a905aa) (w 0x19942ac81250e12 0x13f400580b30dee 0xaa438d87090e2e 0x32c38280c10132)) (q (w 0x2c383870f005a 0xb406587050aba 0x67a04cc00b0e1e 0x1d5c38f40fb9102) (w 0x133c34c87350f5a 0x13140a085390a0a 0xdf41ee887d0e2a 0x11d424d893d0e3a))))) (q (q (q (q (w 0x1d7c23180cd01f6 0x1c3c38b833109fa 0xbfc2ae800b0e12 0x30404c87110eb6) (w 0xb4065870505aa 0x161c383800b0e1e 0x2dc0e089aa805b 0x1b5c304861b044a)) (q (w 0x293c0ed86ed0dce 0x14842b089d90586 0xfdc0eb88270e3a 0x88417e8295054a) (w 0x2c38787050196 0x26638d8715098a 0xadc16d89d90e39 0x271c092871b0132))) (q (q (w 0x1c3c0ac80b30dee 0xb438b87050016 0x1c5204cc7070436 0x1c2c0ac8099106a) (w 0x1c14065802d0176 0x26638b800b0e1e 0x3ee1f184190339 0x264388875b0b0e)) (q (w 0xadc4ec4099805a 0x65c47e82fd0e3a 0x4fe092871b103e 0x4fa0a2c3e5120d) (w 0x2ec38581590436 0x6438280b30dee 0x207a09fc00b0e1e 0x2cc37b813f031a)))) (q (q (q (w 0x22241ec8754827f 0x150c0e4853106f6 0x22ec40f818d0436 0x3ec38580bd0dee) (w 0x4fc388875b07c6 0x26601687070132 0x1860bb80610a39 0xb5403a88bf1646)) (q (w 0x146c59240758e0e 0x9c403a871b088e 0xb54005870f05f2 0x1bdc38382130436) (w 0x1a03ac099005a 0x1d4332809100c2 0x16c109821b05aa 0x16e04c802d0e0e))) (q (q (w 0x8cc4e4852306e9 0x1d0c58087270e66 0x11f42b08141009e 0x1d60a286ee80c3) (w 0x9c405b80ad00c2 0x2c387812505fa 0x255c17a889e80c3 0x184592409185aa)) (q (w 0x1c5416a881f0122 0x271c38d866502b2 0xb438380b30dee 0x161c02d87170132) (w 0x14c403b81b280b7 0x3a428f853f0a5e 0x16bc08181090e76 0x157402d406182b2)))))) (q (q (q (q (q (w 0xf2c540405b8132 0x1d6c2c38b110832 0x1c1c016805b0e22 0x15141fd83b0805b) (w 0xba202dc8f50a7a 0xe6c4af40918f36 0x24438d4099933a 0x1af422188988123)) (q (w 0x158423e851b0716 0x1a2c3c940bd8502 0x224405b80ad135a 0xa0411080cb0ec2) (w 0x1c3c3848331159e 0x4fe38b802d0016 0x51601e86d91595 0x36a0b8c2a70db1))) (q (q (w 0x24456780bd027e 0x1c4420f80b30dee 0x1c3c38b8331005a 0x7a2048c7090016) (w 0x1c3c00c871b14fe 0x762059c02d0016 0x1db4070861f0886 0x1c3c38280cb0ec2)) (q (w 0xb3205ec02d0016 0x24638880910166 0x2f406581f70b8d 0x11dc01682810e0a) (w 0x2ce005870f08f6 0x2f649e872f06f5 0x33405e85170afd 0x1c6c174875f08c2)))) (q (q (q (w 0x30a05ec0910016 0x1c74061c46306b6 0x32c05d87770e16 0x244005870f0e0a) (w 0x17e206dc02d017a 0x4fe1788a370376 0x20142ba8823129e 0x172c39e874f0c72)) (q (w 0x5fe2b085c50b86 0x22920c6c2e113cd 0x6d42ee8243146e 0x19a41bd818d163a) (w 0x1c2c2d2837506fa 0x2b406080c91392 0xa0407080b70176 0x11d406d8091024e))) (q (q (w 0x120405e802d0ac2 0x636005870f0906 0x15d44a78597027d 0x1cf43a78639100a) (w 0x6342e285c30b96 0x2c38785610906 0x4fe01680bd0502 0x6441b48b231639)) (q (w 0xf456587a707ce 0x36c2ac871d027e 0x2443af812708ea 0x19943348170831b) (w 0x10720c7c0bb0e16 0x49c5018197951e 0x65c260419d87ce 0x20143528574832f))))) (q (q (q (q (w 0x4fc3af419f8ac2 0x4fe0c6870900aa 0x1d7c06dc55901b5 0x4fe23a813f0e3a) (w 0x23c04b83a503c5 0x18dc3a785bb132e 0x17dc37f81fb0c62 0x15844bc82bb0582)) (q (w 0x63c2c5893c811f 0x8b4034808f0dde 0x16d423185f7036a 0x2b42ce870b0b4a) (w 0xb0415d80bb016e 0x1c2417286bd12f2 0x1d7c09382810ada 0x1dfc38285610122))) (q (q (w 0x1c3c01680bd027e 0xa9c3d340698016 0x36a047c0d31646 0x1a438e80d38936) (w 0x14a2034c75f0122 0x113c4cb883b06e6 0x1d3c32783150f6e 0x18d43ae81390a16)) (q (w 0x177439b86310c66 0x191434389730f9e 0x16744d685a50d76 0xaec05d80b7015a) (w 0xa0435e89790582 0x1c3c3af80f70ac2 0x244254800b0e12 0xb4034813f017a)))) (q (q (q (w 0x1c74069809080d3 0x22a2034c75f00d2 0x1b640c8808f091e 0x1c3c3bf87050ebe) (w 0x4fc01680bd0016 0xf9c3848055007a 0x23e04880691596 0x4c450e836f032d)) (q (w 0x874047871d0ebe 0xf4565805507ce 0x2c384809100d2 0x23e40b82e880d3) (w 0x11bc0c5895f0e39 0x11d4387871b05d2 0x49c47585868123 0x11f405ec71107c6))) (q (q (w 0x1a43af84750e1e 0x132c27840d38016 0x6b429589b30446 0x1db436089c909be) (w 0x187c1ba872703ea 0x110c51482f11362 0x1cf439a87ad0c72 0x170c2e581d90f3e)) (q (w 0x36e26282810b8a 0xdd409cc4431605 0x36c07089c9027f 0xa0421285550e2e) (w 0x1c741ad847b08ee 0x56438a870f01a6 0x24401680bb0e16 0x2dc034800b0ebe))))))) (q (q (q (q (q (q (w 0x1564059418b815a 0x244069871d0316 0x2ce034800b0ebe 0x4fe01f89ad027d) (w 0xdd431984430f6d 0x5040f789ad05e2 0x1bbc212809f0082 0x1cec059803d027e)) (q (w 0x1c2c0ac835b0e2a 0x1c3c23b847b0176 0x1a43af80910502 0x34c38e802d0016) (w 0x1a423a875f017a 0x23c477893c8123 0xf9410e8906811f 0x26b404d8a748167))) (q (q (w 0x246419b87350d2e 0x38439985c30b9a 0x2261a180888137 0x454043829d0b5d) (w 0x1cbc49683650076 0x2c8c0be808906f6 0x199418b831d000e 0x26c01dc03d0802)) (q (w 0x2ec385846f0122 0x1c5c14b87050ebe 0x1c74005870f0032 0x1772043c069005a) (w 0x1342044c2ed1362 0x29c43f4822f09ca 0x1acc49b83ef0846 0x1cc434984b30962)))) (q (q (q (w 0x18e441c87350e9e 0x2b405d86310c66 0x272432280c9098a 0x7bc03a40bd816e) (w 0x169405e82f10112 0x2441a980870192 0x56438a80ad016e 0x1c143af866500d2)) (q (w 0x1c3c00c8717052e 0x1c2c016871d0016 0x11bc01d40758176 0x28d40fa86ee8077) (w 0x17cc2ee81d705de 0x32405e88250b4a 0x9f4139803b0136 0x2dc048835300ea))) (q (q (w 0x1a40ac8715015a 0x1d7c05d870b08de 0x6438b82970e0a 0xb438e800b0e1e) (w 0xe0448f82b08077 0x19f434b86a3105a 0x2ec0a084fb07a6 0x6438b803b015a)) (q (w 0x56438a809106a6 0x1c7403480bb0e16 0x66016800b0e1e 0xee53f89a50e09) (w 0x26c43383bd027d 0x2b405b803b0e4e 0x15843a182811602 0xb4005870f0e3a))))) (q (q (q (q (w 0x1c2c0ac87150122 0x1a400c871b0176 0xdd441c86fe8077 0xec06489c90b4a) (w 0x2b405b80b30dde 0x2442b087431602 0x199403481590e2a 0x29fc382875f0502)) (q (w 0xb438e80190e36 0x2ec385800b0e1e 0x169448c884c8077 0xec3ae85dd0f1e) (w 0x2c043a182c10576 0x1c6c14085610f02 0x2dc048802d0032 0x1c2c0ac8715015a))) (q (q (w 0x1c3c38e80690176 0x17b438840198016 0x1c2c3af80690032 0x11bc04c40198176) (w 0x6405d870b0ebe 0x219c19a81a48077 0x36c0d24075877a 0x2dc03a813f01c2)) (q (w 0x2445808589015a 0x56438a800b0e1e 0xb401d871b0502 0x1c2c1ad8069084a) (w 0x1efc3af80190176 0x1d600c800b0e1e 0x1a5401e81ef013d 0x1cec44a82210c16)))) (q (q (q (w 0x50400c875f06b6 0x1c2c0ac871500ea 0x2c38780690176 0xb401d871b0502) (w 0x13c3058894810f 0x1d40a080870dde 0x2ec38581590e2a 0x1c3c140801900d2)) (q (w 0xb401d871b0016 0x29041b781808017 0x1c2c00c800b0e22 0x2e034875f0176) (w 0x6621f86490e39 0x1d9a016c7d10b19 0x1d543d4403b92e2 0xb6c44f8a1a80d3))) (q (q (w 0x111c1eb87fc80eb 0x1db42b28810810f 0x20a2044c61f0f1e 0xba2048c95705e6) (w 0x274383409988c2 0xf3c1bd409b8e36 0x2de31084b0815b 0x1f5205dc0d7000d)) (q (w 0x18d205ec443077e 0x11fc1c54015802a 0x35e407837a81a7 0x1cd40ed882f0cad) (w 0x24cc29e40db88fa 0x6bc10c851500e2 0x148c19a802c822b 0x23dc53b402d8906)))))) (q (q (q (q (q (w 0x22e3f6808a827f 0x42e20984610215 0x237c45c8b210c3d 0x12844fc414195fa) (w 0x2b61ed80ac8303 0x1a0c5c2051109 0x4a410f877311f6 0x110c317418d87ca)) (q (w 0x10ac53280e2831f 0x1cd423b83ef0ac6 0x30e24d80c281c7 0x56451589991501) (w 0x105409741978936 0x112421c8aa2825f 0x22e234808a835b 0x6ca097ca09025d))) (q (q (w 0xf5443482dd03ca 0xffc1bd41af810a 0x46400341c18b5e 0x1b8c038806f05ba) (w 0x22a208cc66501d6 0x21842538a6f0396 0x9643f841198232 0x2c11d41c98016)) (q (w 0x5e402b84c88397 0x1fc20e7c00b040e 0x76e00581d984b6 0x1c6c00581511081) (w 0x7a6005823683cb 0x9c456c87c501bd 0xafc130859f03d2 0x154263823f02ce)))) (q (q (q (w 0x13f42ab871d0e0e 0x564384855b0e2e 0x79646c800b03ca 0x1c6c00585110739) (w 0x76438241e583ca 0x7be54f871083b3 0x228c02d829b0f91 0x12a420f800b0a22)) (q (w 0x7bc38d81e502b2 0x15a44bc42038e36 0x23cc2f98b0f0bba 0x1a5c31d8aff09aa) (w 0x11f435e80451276 0x88657881a48427 0x84c38e85590e0a 0x1c2428886f90dee))) (q (q (w 0x1c6c0f2870f02b2 0x1c6c0f782030e0e 0x14444f9805a83df 0x5640f7809d083e) (w 0x223202dc1e50e36 0x6840b181a9026a 0x156c10d827f0bc2 0x2c12c815902a2)) (q (w 0x79600582de826b 0x35a0f7c1370475 0x70206bc499091e 0x17820e0c00b154a) (w 0x58456d42038016 0x8a111c24b048e 0x73c003832500ba 0xa6409181150366))))) (q (q (q (q (w 0x8e0058151119a 0x4561ba80b10b4d 0x117a0e7c25907e5 0x208c2fb42258a46) (w 0x1d3c30f894f14b6 0x192c221863b0e7a 0x1b4c23c86550c9a 0x254400987d312aa)) (q (w 0x8c3778acb078a 0xafc2c483f5018e 0x156c38b856101a6 0x1bdc0ac805b0e12) (w 0x8c565422d8016 0x56411680e1045f 0x8b637b85890ab6 0x1ebc4a78a5b14a9))) (q (q (w 0x1d3c31c86971046 0x170c2e585cd0e7a 0x34c15f822d0b8a 0x1c242ad87170ac2) (w 0x2a62116c15900b6 0x8ce3d782ed10b2 0x3c0fa85ef00f9 0x16f43f7894f127e)) (q (w 0x139456a400f8c76 0x3c32a86ed06ba 0x2b2c1e289510026 0xfd406380230dde) (w 0x1c5c2b080d30b12 0x56402d87090ab6 0x3e005822d0dee 0x16242ad8159045d)))) (q (q (q (w 0x8c00780e08047 0x208c119400f8dee 0x17343a786390d2e 0x158406985c30b96) (w 0x8c408800e8047 0x1c5c0ac8709057e 0x1c4402d85610ab6 0x23c45258064801f)) (q (w 0xb5c42d81eb1212 0x6842f081a90362 0x1c1c12c821b02c6 0x1f5c0ac823f001e) (w 0x3e005855b02a2 0xf4565821d0991 0x3c49240238016 0x104c42b885e801f))) (q (q (w 0x8fc09a8707050e 0x3c38086f700b6 0x3e38789250e1e 0x1e3c1fe8431124d) (w 0x2a4434b82bd10b2 0x51407085c30b9a 0x101420f86f7125a 0x32c34589d5139a)) (q (w 0x1e3a032c7110e12 0x8c07080bd124e 0x273427a815f02da 0xcc4065868b13aa) (w 0x6ec2bd40238e12 0x1a3c31d873d0bfe 0x2ac58b867f0d2e 0x2734070839506b2))))))))) (q (q (q (q (q (q (q (q (w 0x1f614384470196 0x1a5c2bd885912dd 0x17142e689270e7a 0x111c143802300fa) (w 0x155438b833100ca 0x275453f871d098e 0x3c065805b0d16 0x8e38881590e12)) (q (w 0x1c1a03ec00b0469 0x8e01181358392 0x284c07a88c30365 0x27a43c28a8106f6) (w 0xadc15f871d06de 0x9c411d41638016 0x141400580cb096e 0x16c3eb816309b6))) (q (q (w 0x2c011800f02a2 0xc3fb86c8801f 0xa1407083950be6 0x27345488b050b86) (w 0x4d2001c3310196 0xe9c19d400f801e 0x20941f88a690d3e 0x25ba011c0cb0c82)) (q (w 0x216445c41358706 0x1ce43088693048a 0x167c06f85e30bd6 0x1540b384fd132a) (w 0x131c316800b057e 0x1c04388870900b6 0x58e492800f02b2 0x7044b581050301)))) (q (q (q (w 0x1bbc1db821f07fe 0x194c003882b06c6 0x25442f580090026 0x1c4402a83f501be) (w 0x233427e81670e02 0x1bdc55281250b5e 0x4e00580c70182 0x17242f481ef1115)) (q (w 0x242403441058016 0x2141ea8869135e 0x87c1ff81c111e2 0x4c0828a070dde) (w 0x2c37b8aa5024a 0x131c0b187070c5a 0x56437b8709001e 0x111c4ff89248027))) (q (q (w 0x2164468894080d3 0x37c3d585eb0d26 0x2c27e81670162 0xf14301820081bf) (w 0x66425a8141036e 0x17a434b81011116 0x17242e687ad0e9e 0x13f40b380550b86)) (q (w 0x40406f80e08203 0x1a4492844700aa 0x1c24009805b098e 0x1c3c316800f02b2) (w 0x10842be88a480d3 0x11744c083ab089a 0xa1c15f88cf10be 0x154015856102ce))))) (q (q (q (q (w 0x131c492870909fa 0x4c0ac800f00b6 0x18b438780690e22 0xd3427b40138e1e) (w 0x27a015c0670066 0x354377821f07aa 0x32c53f847d0e0e 0x80c01582cd0067)) (q (w 0x2bc438b805b0a5e 0x24b41bd8709001e 0x1014254841f0642 0x277a015c1590026) (w 0x38457385c30a42 0x27ea034c2bf0196 0x8d420088ad09ae 0xb2c37783e70016))) (q (q (w 0x8fc17282bf04c2 0x155438e84630196 0x2bc438b802b0e22 0x564384800f0026) (w 0x10b4297837a813f 0x87c1f3823d0a86 0x4cc4ae810900f2 0x80c04f8707154a)) (q (w 0x4c57887171186 0x118c0ac8709001e 0x2c015871110fa 0x1a62b080688057) (w 0xda03cc4470325 0x3d400381b312ae 0x2a041bd842f01e6 0x230c3aa80d70406)))) (q (q (q (w 0xd3412640378016 0x9bc0788249000e 0x141417a895715ca 0x12fc29d85430862) (w 0x32c01b83d10a5e 0x35c16f875b0406 0x230c3aa80790e22 0xac37b80690e0e)) (q (w 0x1540098af10e2e 0x16c00781590e12 0x170c39c85c50e7a 0x11c46540378016) (w 0xdc50386ef07ce 0x1d5403c87110196 0x1bdc03487071186 0x4c57887170056))) (q (q (w 0x3c0ac870900aa 0xb3443e800b00b6 0x3c0098af10e2e 0x88a007c1590e12) (w 0xb7a009c61f090e 0x762015c00b04aa 0x25fa01bc00b001e 0x8340404047801e)) (q (w 0x21b408c82dd035e 0x1bdc0608123022e 0x84c39984510a42 0x13f42c4847d1222) (w 0xcc402d84a9080a 0x3c382855d0e2e 0x1c2401b8055008e 0x2252034c00b02b2)))))) (q (q (q (q (q (w 0x1a6034871d001e 0x49c23189f10f51 0x1e44f88b2280f3 0x118c43e82dd127a) (w 0x1c440078705022e 0xdea03cc00b00d2 0x54188408181ea 0x20200ac4fd03fa)) (q (w 0x24f4095811d143e 0x1cf42268ac68103 0x171424184810792 0x27e07087331092) (w 0x20616e80810365 0x28454089f100cd 0x5c0e8807f010a 0x2040aa82190476))) (q (q (w 0x1c140ac887d094a 0x2c09583e7001e 0x54377809f0182 0x131c03c86f7050e) (w 0x13f402a805b07ea 0x1c240238331006e 0x1c142ae871702b2 0x560348711001e)) (q (w 0x2c9200bc00b022d 0x560078705002a 0x2f412e80ab0229 0x15423e80d3159e) (w 0x19e2b0833109fa 0x16c033802b0e21 0x5643848047006e 0x181437b855d0e2e)))) (q (q (q (w 0x3c38280150e0e 0x3c3828b250016 0x23340a98860801f 0x4ec2ee401587fa) (w 0xdd44e4823112f2 0x2f439985250c3e 0x11f448880d3159e 0x158427e833100aa)) (q (w 0x18c42a58788806f 0x11e143881105da 0x12c425a84790269 0x2384574405b929a) (w 0x1a6420871a80cf 0x544007870b087e 0x1f7426d40798016 0xf0c1f640818e7a))) (q (q (w 0x240c56a88f70f32 0x184c34786e70fde 0x235c23f80810c66 0xafc13b82850672) (w 0x2c2b0815110be 0x27c0e78706813f 0x1e40a8800f0e16 0xa449f409f8016)) (q (w 0x187c1ba83050eda 0x24943878477004e 0x1c2c48183a3121a 0x27c03c800f0962) (w 0x2c091840e8053 0xa43778a5f0143 0xedc04f871d0e12 0xa6007870b1206))))) (q (q (q (q (w 0x28409182e3054d 0x11d40148a510dde 0x1c2c48184b1076e 0x27c38e8079001e) (w 0x2bc4d540298016 0x1c5c040854b1352 0x1cf448281510aaa 0x275c005800f0e16)) (q (w 0x2e431d861b0e7a 0x1e401486970d1e 0x27c38e800f0e16 0x2c0a881ce8053) (w 0x1c1c014806880f3 0xa6005815100f2 0x10fc38d8511095d 0x2c007870b0862))) (q (q (w 0x1bb402d857280d3 0xa1430786970dc2 0x85202dc56110be 0x27343c740798016) (w 0x11dc0138927057a 0x1c1438780cb1526 0x10a43e582b2813f 0x10140f4848904e2)) (q (w 0x12c41d1890d013e 0x240c172826100d2 0x241a04fc00f0e16 0x1bbc4b4812305c6) (w 0x12c41db8475013e 0x1a402d871d1206 0xa4263800f0e16 0xb6204fc00b0e0a)))) (q (q (q (w 0x21543b1890513ae 0x1a3c31d85cd0e7a 0x1b6c50240bd8d2e 0x1a069c1230062) (w 0x48c17180d3108e 0x294437789690142 0x27c1db84750e12 0x1c7405e89030962)) (q (w 0x3c38584c700b6 0xa4172826100d2 0x228a02dc00b0e0a 0x16c38d800b053e) (w 0x10fc3c6871a80b7 0x1a6007870b0862 0x27e2b98aeb0aed 0x234c069c5c50e7a))) (q (q (w 0x243445c83750d6e 0x1c3c466818d0dde 0x12c4470847d08fe 0x1e1c0e940d78ac2) (w 0x276400c82c51422 0x2c2b085890196 0x19c35b80d28033 0x158425888591172)) (q (w 0x131c06b8709095a 0x1c1c55280690052 0x2c007870b0e36 0x34c03a871c81a7) (w 0x34e0058707154a 0x156c53581850e2d 0xa3c3d7896112de 0x15cc2bb870f0386))))))) (q (q (q (q (q (q (w 0x3dc26385610032 0x1c6c3838aa500d2 0x1a5c30d800f0e16 0x1a343a7868f0e7a) (w 0x1c14014805b01a6 0x2a9403a40298016 0x1c1c014871d0016 0x16c3838a5900b6)) (q (w 0x16e365870a8053 0x154a014c029001e 0xa1427582c10456 0xce451e80af0f0e) (w 0x158423e851b0e9a 0x19a034c00b07d2 0x18e42d08693152e 0x2c18d40678c6a))) (q (q (w 0x16402f800680eb 0x17e005825480b3 0xa4a069c00b0471 0x2c05f40d78016) (w 0x37e0058290817f 0x55a078c00b0291 0x2c09e40f58016 0x416005829e8203)) (q (w 0xaba08ac00b0559 0x2c41e41178016 0x47600587a48233 0x1f7a09ac00b107d) (w 0x2c423413b8016 0x52600586d4827b 0x18920a9c00b10c9 0x2c4a841558016)))) (q (q (q (w 0x39600580e482af 0xb420acc00b1159 0x2c4a141638016 0x61600588328303) (w 0x26820c9c00b12d1 0x2c0a541998016 0x6860058a0e8297 0x22ba0d4c00b145d)) (q (w 0x2c12b41af8016 0x70e00588c28377 0x18120e4c00b04d9 0x2c15041cf8016) (w 0x3fe00580fe83a3 0xb8a0e9c00b1549 0x2c14c41d98016 0x546005815083d7))) (q (q (w 0x53a0f7c00b04b1 0x2c12d414f8016 0x536005814c8403 0x1ee2101c00b071d) (w 0x2c13542138016 0x86600582aa842b 0x42111c00b09b9 0x2c1e640118016)) (q (w 0x8b6005834e8457 0x1322117c00b05f5 0x2c3da42338016 0x184c39e89048017) (w 0xbaa11ac24512e6 0x1bb431d861b048a 0x187c1ba82311546 0xafc0b385250a46))))) (q (q (q (q (w 0x1c4211bc4490872 0xf4411542398052 0x1c34115c9b908ca 0x8ac38d423b801e) (w 0x296a11ec2390457 0x173c35a42438e7a 0x202122c50d014a 0x25240e540818ac2)) (q (w 0x202124c2bf02a2 0x18c4319874f035a 0x1c2c15f80290492 0x10140a8823d001e) (w 0x6b63f386f68103 0x2b4c123824504d1 0x249211ec22704ee 0x4f400340818102))) (q (q (w 0xb941308a0b119a 0x167c5848234848b 0x8dc02a82bf1302 0x91438484fd119e) (w 0x1584202802902ce 0x8ac007870b035a 0x183a040c2390102 0x1bb4373863b0486)) (q (w 0x11242b082bf1546 0x204316422b8872 0x1ee093807a8103 0x8ea040c0811249) (w 0x8638d870f0042 0x17140bf84670971 0x8ca0bfc4830ac2 0x38401e81eb0f92)))) (q (q (q (w 0x5440af816d02fe 0xc4a0bfc77f0196 0xcdc309877108ce 0x8ce06588770496) (w 0x158415f84c702fe 0x1dfc24181ad06a6 0x1faa0bfc00f0e16 0x8d6007819500c6)) (q (w 0x5440bd81eb0365 0x5fc38b81c3046a 0x6b43bf8475024e 0x84007870b0e1e) (w 0x296c11e8a7282ff 0x18c436b861b08ce 0x19f433a867702da 0xcc434488771522))) (q (q (w 0xfa40658561057e 0x8d63bf8481016a 0x6cc00d817b00a5 0x144c0f583270f92) (w 0x1c5c0e184db0446 0x1c3c38481ad046a 0x131c0a8817f0e16 0x8e40408021001e)) (q (w 0x14e0b382328037 0x5ee0ca887506f5 0x175402085010295 0x181c2fd8a850d62) (w 0x185c23385e90172 0x5ec0af824b0c26 0x120c0298717117a 0x32c120877f0902)))))) (q (q (q (q (q (w 0xafc263870f035a 0x6c38583530ac2 0x8e40408021001e 0x18c29788b680a7) (w 0x11d41f383df0346 0x1dfc19687170dde 0x9040658af10596 0x1c3c20e8709035a)) (q (w 0x14c0bdc2bf0e16 0x204010800f0036 0x1e140d4401b8472 0x2d410886f70043) (w 0xc3c385871d06de 0x14e0a8800f07c6 0x1bbc10e811f0405 0x1a2433e85cd140e))) (q (q (w 0x155405a87170dee 0x1c2438e80cb07d2 0x3c029870b0e1e 0x27a40318ad680a7) (w 0x11d4010411f856e 0x18643fa872b002e 0x2d437b811f0496 0x1c3c38e80cb09b2)) (q (w 0x6c029800f0e16 0x79200dc2390102 0x3d40e5402183de 0xbf40e8895680a7) (w 0x1c22040c6cb03a6 0x2020a8c70f15e2 0x1c1c0e1875b0eaa 0x6c014800f0e16)))) (q (q (q (w 0xa616687168037 0x52a02ec05d0f4d 0x2062ed85a702d2 0x1ae41ba8439013d) (w 0x2e40578080813f 0x6e00d87048103 0x52e23381bd0e89 0xfa404086730edd)) (q (w 0x27a040c0af0172 0x29450b409f8296 0x89c13b81c50ba6 0x2b12052c78f06ea) (w 0x52e41b854b0f86 0x1a0b4c2e90e35 0x76c00d417f90c6 0x7162af801a837b))) (q (q (w 0x1d8a0e8c00f0e15 0x156400d40418082 0x5c36541db8e3a 0x7ae13881e8802f) (w 0x1f820e2c1c50e1d 0x158423e843f03d6 0x10fc03441eb8ea2 0x157411f87170e22)) (q (w 0x7140e887510036 0x84609387a88407 0x22f40e1893d0f51 0x6c1278251035e) (w 0x5c16e41af824e 0x205415940178036 0x138437782710a0a 0x3d418f807500a6))))) (q (q (q (q (w 0x213455982d280a7 0x1b742e687350c9e 0x20404f86e10dae 0x131c02a8331015e) (w 0x15841f4802d037a 0x22f449e402d8ea2 0x61459180758422 0x1c240d78017027a)) (q (w 0x6c2ae8717005a 0x7440e282030d96 0x14e02981bc805b 0x2c8c0d7818500e9) (w 0x13f4384801700a6 0x80c38b86cb005a 0x6f400d855d0ac2 0x76c0e281d10ea2))) (q (q (w 0x7ac38840178e0e 0x5c02f81c503ca 0x2c94007870b0036 0x1054185400f8036) (w 0x3ac36c4017948e 0x36403f80570236 0x105400a401b8246 0x2a1c38d4015948e)) (q (w 0x5600a812f0dee 0xf1402883070da5 0x17f43f981ff1172 0x17e42d185f7031e) (w 0x18b42b085270516 0x1fbc176894f0372 0xafc38a80150e12 0x11ac05f402d801e)))) (q (q (q (w 0x17540f087c10022 0x18742fd80a50b7e 0x23044b08acd10b2 0x1cf434988dd0f5e) (w 0x18e439c874f0e62 0x1c2401686310c66 0xafc38a8811002a 0x18b2016c00f0ac2)) (q (w 0x1c54016805389f2 0x3c15f80150e12 0xca40048156805b 0x29c34180c706fa) (w 0xf1423c847f0da6 0xc0c09186ef0646 0x1fb42a88623028a 0x1c6c38480f708de))) (q (q (w 0x43d54057801e 0x15e42f988f301c2 0x173446e88f706a2 0x9d43f781b90c36) (w 0x133a000c2bf05da 0x143c48585470022 0x2bf42ec86b706a2 0x434b86a30282)) (q (w 0xafc17687ef0372 0x12c41aa89228003 0x2bf405880f906a2 0x1bac30d86930282) (w 0x15c37b80010dda 0xb400a87090e2a 0xafc17682710fde 0x14c38a4001801e)))))))) (q (q (q (q (q (q (w 0x3c15f80150e12 0x41402b40018002 0x12c38940578e36 0x1d63498afd0162) (w 0x1d437b805300ad 0x18e439c85a111ba 0xb400086310c6a 0x1c5415f80150e12)) (q (w 0x1c2c00780e50e0a 0x638887070e1e 0x200ac14f00f9 0x4ec0f440018abe) (w 0x86416e825302ee 0x4387402d8402 0x2ac43968aa28003 0xfc0f140538ee2))) (q (q (w 0x2bd201fc0970126 0x1fcc258868f0a92 0x3c1a2839880af 0x2334084822d00eb) (w 0x1dac0bc839680ff 0xcac074810d0f92 0x1c03a836d020e 0x3c466819b068a)) (q (w 0x1fc0e5814f0ab6 0x41439d88cd0336 0x23407040758fda 0x18c42e184b305de) (w 0x1fe15f86c50e96 0x2424040c14f0395 0x10fc38d810500ea 0x1c241fa85890862)))) (q (q (q (w 0xa2c3b185f6811b 0xa142b0855b0e2e 0x9438a885f04ee 0x1c6c4668007001e) (w 0x1c6c42f82710102 0x1a3c0fa8702804b 0x92049c90310e2 0x963888705011a)) (q (w 0x1d41b684710655 0x23340cd8909068a 0x20400787ed0e76 0xfd40128075820a) (w 0x29e2012c7090b12 0x1d3c30882ef11ee 0x2bc063863b0c36 0x1fc34b868d0172))) (q (q (w 0x20615f84b111ce 0x191c2c788930a05 0x24c1e188d10cbe 0x158442f828504ee) (w 0x20423f82bf11ae 0x20403a871a8103 0x23446680b30dde 0x1c4438a83f5004a)) (q (w 0x3c38487050b12 0x184409f82ee804b 0x13e431d861b0e9e 0x1a3405c80af018e) (w 0x26d406a87d30d2e 0x1d618482bf078a 0x1d4040c1710ddd 0x1c5446687ed028a))))) (q (q (q (q (w 0x14a203ac00f06a6 0x1d3c0d586f5041e 0x17142e180df0e62 0xbb4021891b0372) (w 0x189c35b86c105de 0x11fc45c80670866 0x10fc21e871b00ea 0x3c07b82bf0e2a)) (q (w 0x10c480890a80eb 0x2b7c4a783750f1e 0xbb417781b90ac2 0x992046c2bf00ce) (w 0x55427c861b1296 0x29440fa86d30d2e 0x2bc04081b9078a 0x1c6c3f681450172))) (q (q (w 0x19c17782ed011a 0x1d402b847f119a 0x3dc38282bf11ae 0x3c38a830906a6) (w 0x3943658711004a 0x1c1c00780010e22 0x84a000c70f0abe 0x2592012c1010436)) (q (w 0x7bc40f405781e6 0x1d540a6807880cf 0x1d608081ef004a 0x5c1a2879d11e1) (w 0x2a200bca4714c2 0x1054484801700ae 0x24c442c4017948e 0x7bc0f44057934e)))) (q (q (q (w 0x213c484812080f3 0x11d437781290106 0x1f8416b83b7078a 0x9c408c80d3155a) (w 0x158400b870900f2 0x1c4403386f7088e 0x394033805b0e36 0x3c000870f0e22)) (q (w 0x5c03a8000802f 0x6007871101ca 0x213a00bc74f00a5 0x48c003806f13ea) (w 0x1174283848480df 0xa1c452885f0296 0x59c15f84fb0ac2 0x206007871480f3))) (q (q (w 0x99a046c343000d 0x7fc1c087f9074a 0x7743a585ad0966 0xafc104807f0372) (w 0x11f4383898d1542 0x292203fc0010196 0x2bba049c20102ee 0xb204bc20102fa)) (q (w 0x804016c0151646 0x27e03f871b0e0a 0x69c1fe83670f29 0x10c410381770402) (w 0x2cc20f83fc8167 0x7a4138851b0862 0x804000840502b2 0x10fc03489a48167)))))) (w 0x291437b80b30e16 0x27c2b087070e0a 0x1a6000847d00fe 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033426006),(1,170158299035692594033140774951360363986950),(2,1026939476592099475),(5,16980385949),(6,11953868503918762827785),(7,229),(8,160531650773029),(9,51509532183223251808581183219144400918),(10,12349120552),(11,69294386229929600652020275956243046462),(12,2576175533993429207334246859333660),(13,8191322728968320245800),(14,6936718953624775114885),(15,564563529583925776382690467982),(16,15101075496),(17,8052963457331545436307088755179524),(18,139101174480936),(19,37782510923156367232917521),(20,1032294),(21,15101075639),(22,139100570443816),(23,3800484190580992712726),(25,36225661732681193931918801191721050167),(26,123709488177216),(27,314474552710815723167764979753),(28,257517825333530544712203034632),(29,21103969139626272919885149391475294252),(31,673520986815901224216717041676),(32,222656809213961),(33,1842126184927273015),(34,119989466688488443333648413),(35,37782510824075525693423645),(37,14647975842556913270788),(38,120960574890117),(41,69293757475231887450237133591453179966),(43,37782769240641938240675913),(44,110510717673609),(45,1736860),(46,1013396237553016872),(47,12953526455),(48,5111739214917150089628606604247197),(49,123709890871453),(50,37222704530437020103170722110929960988),(51,12953296936),(52,1008911878170877992),(53,8458074321168365905515481684746257),(55,62871079302877847454072966),(58,16980123688),(59,8117495237321145188509),(60,21104029989332172953046743962249142301),(61,123709488177309),(62,1507492),(64,100),(67,37782510954693659789369373),(68,20771155050723648655201906370292318237),(69,139103322169501),(70,932355637140144260),(71,1139534415145902281),(72,67102504265087619664421014),(73,100617059221544),(75,104465886666792),(76,139103322218710),(77,15100510272),(78,16980385985),(80,1148532264726044808),(81,84627906768341584163438598),(82,4650127345132646845843671714560127424977535004),(83,3837283095438514372616),(86,119860794826897),(91,871547267936407505181686218780),(93,100615448576132),(94,106692315681387351380516905),(97,140202833780893),(102,123709823770781),(104,1013428127148810397),(106,436900845800570897),(107,12953559213),(109,124826276812129278286553110),(110,5172638439628049542548909741834397),(113,8377333402272807785253918585864220),(114,125350835830825),(118,8191345273908451582099),(120,1315075283132653572),(124,1441203012411834397),(125,123709353959584),(127,1148539961307512977),(128,16980123837),(133,1139534415682789589),(138,16980050077),(139,12685000861),(140,12953559214),(142,1507501),(143,9408852905170002223167),(154,1135012672032931996),(156,4612140935321234145297),(157,16980091054),(163,107598382910851810972770309),(164,7221379674953011121648741946925124),(168,963880278332727337),(169,2072749),(171,378317763405463556),(172,12349456541),(173,1026915284114505769),(174,139103053717710),(177,140200686059680),(180,14363033724),(183,31435871780660140451487751),(185,8191178624776166097041),(186,6004321182859828938078344638955526),(189,4564072063238887697376494959910953),(191,8117414157133615775876),(192,140204712665279),(193,4095465449378181201964),(195,1040442027123286151),(196,1035927981061619753),(197,7674633752568625430568),(198,905329638510837905),(199,1837537373954220110),(200,7674624743720103247912),(201,140199612096657),(202,127007486189734),(203,1148556458545815753),(204,16980287645),(206,77077323035182557629227153),(207,7707630123940087290879244996411420),(208,140204712902876),(209,8302025743848535851153),(210,2089062),(212,140199410892957),(214,5755956176875237679159),(221,16980345006),(224,7859240823037118095505),(227,1896233702019899421),(228,16980123832),(229,1540260),(231,12953510045),(233,12953559197),(234,1139534415144755255),(236,9408839364680615092369),(239,13208337187768711503919),(242,15101075640),(243,8781650092015966797969),(244,1540280),(246,120959232516253),(247,12953526312),(249,1783457341564592145),(252,67103057689934427164221585),(256,12416639016),(258,97318524297256),(261,869298094524981408),(265,869299194305052712),(266,1148528418851627184),(269,12953460776),(270,11879456808),(272,1148465738634682409),(274,2576175538225075444892966731825181),(276,93694038664121072536961028),(277,2576175533691234641415137424498729),(278,990895282853224581),(279,140202430668945),(280,1842040971433844782),(288,314474552120465860267145093161),(294,1071965566656651303),(303,172884213632034435383178593172568167227400),(304,105565532897321),(317,1711436584052023325),(325,38387896246749454301323311),(337,8412706206641257250948),(339,80274080735272),(345,1441187618913329169),(346,63144333702548070753345090521059696648),(348,1751935993403334700),(356,767560907881684595962508787734),(357,292768063391186961),(366,12819292332),(372,16980295892),(384,19647332212727235012272150),(386,27448221702),(392,11806479192864413949969),(396,1148541614333436064),(412,4686035998008270356542),(414,3763523147339181645830),(416,17114456236),(427,123709488177345),(429,140202431127709),(436,936844940499099784),(437,7969930299075065339973),(442,224306412503116),(448,193520556818509),(451,257519336601526065335468851208),(454,126035128835749417312296977),(456,557135888831655108978899394705),(458,18790662149),(471,123709823844512),(473,932349587209011350),(483,3320778767723590647824),(484,3542180230654153293840),(501,257522056942897136030431387656),(508,102762089251001896788328454),(511,7859236316688711655569),(515,1531277205459083332),(517,114852565022341691370676284),(531,311998672632262977016475861000),(546,314466089861098491197576781853),(554,468430991934283783),(555,123709488275657),(563,1878068120661958733),(582,123709488275649),(594,7674764365205163180177),(604,314474552415622775944287592494),(606,1013430876867469472),(609,123709957972125),(614,3579091739246523285552),(616,13134550211474074664996),(618,1441221704109383721),(633,1032479775533247784055673954340),(634,3837386685926659776550),(652,139102986404013),(653,4686035998008136097852),(655,138554371768461),(662,9408974511706863960236),(666,1585320400987480081),(672,9298230995219213844621),(705,124830113842981351662739478),(717,3468379733113528565768),(719,279253416017051656),(720,3449113),(722,222652312633348),(723,224851335888900),(725,15385147560759206117436),(727,986405429000274077),(729,127001042673703),(731,3318031),(732,3350799),(733,3481873),(734,3547409),(736,31133566511758590756855849),(739,292766964349321224),(741,3514649),(742,3547417),(744,3318043),(747,38387232159456451411697686),(750,1819524072808636460),(751,3252519),(754,76169411036720840517574803),(755,3449129),(756,3481897),(758,123709353959581),(760,4612172457769041264669),(761,217707194990636),(762,2695441),(763,222105241501740),(764,224854020571180),(774,13134550210374361554989),(775,1072094462027980942672472145961),(778,3137847),(781,3547447),(783,222657145061452),(785,68916889244802979571433629),(789,314474553005990655443782287404),(797,3547457),(798,3252549),(799,4612172460519632535612),(801,1445724207111176252),(803,3252585),(807,3449161),(808,3481929),(813,217709342736460),(814,38388006882169101574660118),(818,12282208403),(821,9408852906269245440157),(823,3514709),(827,3449175),(834,7261726628803544325791146861584425),(841,3514721),(846,3449189),(852,3449191),(862,51682885574663),(866,15237582613718174720022),(867,15237573608719084118071),(869,1278037),(870,126035128867289459990429732),(872,3837386685926659776553),(882,4095609582160590848076),(893,4686022494354267406391),(895,122113314269310597273714705),(896,123709488275613),(908,1072093856163118585756160286761),(912,9408695258289840373905),(915,31133160660864922755940356),(916,1720444885033271358),(917,1540282755446382614),(920,3416421),(921,423386198426435592),(922,3383639),(924,3383607),(925,14631444681),(926,3416445),(927,14648255077280829718532),(928,4612235516962065334364),(929,4612235513113774637133),(931,1265563178176782358),(932,3468379744109852803089),(935,3383679),(936,8322211925),(937,118761551634565),(938,12953575596),(942,4612235513111626752041),(945,27179786246),(946,3579091739247999860758),(947,4686022494356415168604),(950,1819489987813892140),(952,3416405),(953,110513871790215),(954,93694887245879708083363862),(959,4686035996358532931639),(961,3837359664329499680776),(967,3320765255823988736044),(971,1441187619047596049),(973,139102718173341),(976,8301741978034784763944),(977,4685909894469454929975),(981,218256749289476),(982,3383655),(983,1720444883154198590),(985,7139663225453400296478476538626052),(990,45633423876103),(994,2629929),(998,4095636601008770613294),(1005,3320765255821304053764),(1015,1441221704109449264),(1018,3514711),(1021,3579091739247999762454),(1026,1711437685778513980),(1027,1139521219596877969),(1030,3579091739246523301948),(1033,1135037963283595468),(1039,12953518237),(1040,12544240884268099321929),(1042,218254266122244),(1048,126035128867289459990233148),(1052,1445725305884565583),(1057,37783433323421443952320585),(1061,15053115173532311601228),(1062,153937466695687),(1063,7674683292164526555269),(1064,108211847827263496127111209),(1065,1441220604597878813),(1066,153935319212039),(1070,153936527171606),(1071,4686035995257544867895),(1072,121510330744989),(1073,990895282853224595),(1076,7674624745370176069774),(1082,15101288605),(1083,3210116313280856645670),(1084,32644797613767974040477737),(1087,1441249195926757405),(1088,1013431975707943069),(1091,140202833838225),(1095,8301904129064263073949),(1097,38387490413869084560539692),(1098,2089014),(1106,4612235516959917588540),(1108,8191178622027387027601),(1114,7261414630130764430353781572075593),(1120,1720444885033402430),(1122,33551012250551835888664620),(1123,4685968444562810036279),(1125,106115624304785),(1126,14429692051),(1132,1761334),(1133,1396163717401862163),(1134,170428463505427),(1139,4685968444013859799102),(1142,3837138962656239206408),(1145,27179327494),(1147,14094708658021262041135),(1149,62871559003799854209179781),(1153,1585335794821406800),(1155,7674750854955835474065),(1157,1720444884831576111),(1158,1585335794821341201),(1162,2140043014223769698320),(1166,4612140932571649646633),(1169,1396146124343336982),(1172,15385147564608570695757),(1173,140200686092433),(1175,4501446954581060010003),(1183,1441220604597739537),(1187,881516070503235683983752314957),(1191,1441221708136063035),(1195,12953534641),(1197,10920940921525859852293),(1206,932341890627543180),(1210,8117414157133615865989),(1212,4686022485558174400572),(1213,222656943792151),(1217,37782510824075525693349910),(1218,1032278),(1219,1531292598890307652),(1220,38387896201692564689477661),(1221,68916741666351189388239046),(1225,140200686092304),(1228,1148556458747240655),(1230,16980287693),(1231,936844940499099788),(1234,1499238),(1235,107599010100150317097787465),(1239,7674638256168252850309),(1246,8783224230593356638304708596260905),(1247,37782510954696409709248534),(1250,6973441285740873613399),(1251,139102516682909),(1254,562985691509088278),(1255,3579091739247999860791),(1256,14130674378808127684616),(1257,436899197472710678),(1258,563003285842878486),(1261,1540278906820018231),(1266,547200933162082224655479414792),(1268,140202833731774),(1275,12986944728738600443921),(1278,1441187619047546897),(1280,8302034753246813757597),(1283,153936527015953),(1290,8302034751047790600349),(1294,7563957791726800871560),(1295,1013423728363749521),(1296,31133418946813199999688726),(1301,1013431976714739913),(1302,115464222261428487545348143),(1305,1013422626637562001),(1308,38386715538020300621275180),(1311,1860038328989499447),(1312,123709353992393),(1314,4612235510914549817373),(1319,14093884498193632993367),(1321,14647975850252555231250),(1323,139103322087600),(1325,114859759342613973703311405),(1326,139103322153161),(1327,110510112833552),(1330,188022797295635),(1331,1013427027637182621),(1337,38386900045993434027507756),(1341,8781663611061588770958),(1342,1720444885033271343),(1343,4686035998007800373303),(1344,123709890928846),(1345,8191210155471317213326),(1352,15237402456538739040278),(1353,1261055728110870545),(1357,14610393324560448962604),(1358,14610114072242869862417),(1361,945824578020921707974638534718),(1364,12101951378110745747497),(1370,89464348029149190027550728),(1372,14020088513050138288205),(1373,12101532530700077006889),(1374,1724948480633724969),(1375,11437445230550092996630),(1380,115465033918169381509677135),(1381,13422952457),(1382,14020088513049668362285),(1384,14610114072242869878825),(1386,14093884496544365289527),(1392,1783494178157273166),(1398,314469716527836344293712699447),(1401,123709958094993),(1404,2576175537620538743601358491303982),(1407,1441187617906696221),(1409,37782658542159797596684305),(1410,26296719413556568553611286),(1411,124825465155388385798840342),(1415,292767513970974726),(1420,126034354081518715711144013),(1425,12282159236),(1426,1499262),(1429,7708187255893969360900892949749789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755337 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xafc31880f90ded 0x1c6c36281150f46 0x8fc06582610e0e 0x294c32d407f88fa) (w 0x27e1c08751016e 0x203426682bb15a1 0x9c409d844503ae 0x11428c80b388fa)) (q (w 0x1340ad40b788fa 0x1332026c00f016e 0x11f40fb8283088a 0x239c13a8a9a816f) (w 0x1140268431101a 0x17ca026c0b708fa 0x13405fc2c10576 0x11405981cb016e))) (q (q (w 0x13623e81990dee 0x27a059c5691311 0x1d3c2d086930f5e 0x18c431a86391072) (w 0x2ac05985f309aa 0x2dc05f80b708fa 0x2692022c47d008a 0x1e6a026c001009a)) (q (w 0x11437b804d083e 0x4202871b0e0a 0x1a4000807f0e0e 0x11600087510e16) (w 0x1242a680a309a5 0xe8409b88250812 0x17cc4268a650966 0x19dc349878f0396)))) (q (q (q (w 0x9dc2b885cd0e62 0x1ba4375843504e2 0xce44bc86ed0dce 0x11f43a183f50e52) (w 0x1a32024c5610eba 0x224c31584b101c6 0x1d0c52789a508fa 0x291453f87050eba)) (q (w 0x3c2b0847d0e2a 0x1c0c38716809b 0xef400488510dde 0x12c425985a5031e) (w 0x1aa4349884d14ca 0x1ba437585cd0cee 0x1744332804d0dda 0x12415d85dd0bf2))) (q (q (w 0x1bdc53f87050eba 0x158423e8715148a 0x29f2004c00f06a6 0x63c01d4049957a) (w 0x97c3c182770462 0x1c2402a84ff006e 0x1c543ae80490012 0x3c000856108fa)) (q (w 0x2602280690e0e 0x1d9419c897b0bb9 0x1c2c1f4843f123a 0x11400487070e2a) (w 0x3c034800108fa 0xde08e815a8013 0x1eca01dc0750e35 0x32c05589d30162))))) (q (q (q (q (w 0x13ec06d86d10d1a 0x271c38a86f70e2e 0x3c065847d0e36 0x40440386ee808b) (w 0x160c2e18a930e36 0x11623e80cb008a 0x1c1402f81c90e35 0x2401d8045009b)) (q (w 0xadc51f40458002 0x217437785c31196 0x1c6c080870901aa 0xec02680cb08fa) (w 0xee0008009008a 0x1fec131828d1189 0x26fc3a183390ece 0x158423e844713a6))) (q (q (w 0x111c4e281e8808b 0x240f780670dee 0x1d02026c03b0002 0x1d0c4ea851b15da) (w 0x170a033c56108fa 0x1bbc38b8a9301b6 0x218c0f6818d00c2 0x1860e981250196)) (q (w 0x10c4430839f00cd 0x11f432e856d00c2 0x32c38a80450dee 0x3f41d94061801e) (w 0x1bc00f80310806 0x2144b6803307aa 0x1bbc10f81c107fe 0x107c384800501aa)))) (q (q (q (w 0x4940e985af00c2 0x1c5415b80450dee 0x11f420280cb0cba 0x13401d80010012) (w 0xa340c14005801e 0x146c3b3833904c6 0x1c140e786f7088e 0x11f401d8561000a)) (q (w 0x16000800905ca 0x1400087510e15 0x11421f8018803f 0x3c06587150e16) (w 0x17c40f86ca8033 0x7c00c87050e16 0x241728001000a 0x1600e815a8003))) (q (q (w 0x2c1422a816d161d 0x32c19884f909ea 0x662268af88013 0x32c42a83950045) (w 0x60008710803b 0x12f44c5833f00c5 0xf8c20b8127142a 0x2ec049401f801e)) (q (w 0xc600a81590cca 0x1a019c0210001 0x223a00dc05d0036 0x7bc09981d30416) (w 0x42c02d403b8436 0x438d84950116 0x1ec0d640458e1e 0xd400084570e16)))))) (q (q (q (q (q (w 0x3bc08140358002 0x14bc08b81b306f6 0x147c038853f0a62 0x8741f387a1143a) (w 0x2742026c00f0262 0x11245708aa30776 0xafc00084a90872 0x17dc47b87ee80bb)) (q (w 0x184c373863304ee 0x217c14280f109e6 0x1d8c3d585d900ba 0xc243778acb0172) (w 0x17606387090e16 0x6e46684950035 0x281c2e280170b85 0x1c2c00d86ef00ba))) (q (q (w 0x1c2400084a90e02 0x1c5a00bc2bf006a 0x217c37d8979044a 0x5c37b82870ab6) (w 0x2042b080010952 0x52200bc2bf008a 0x217c33886a304e2 0x12a43ae822b0c1e)) (q (w 0x17618485610002 0x186c39e8a5b0ee9 0x17e37686e70c76 0xb94130805d0e15) (w 0x1e438b405d847e 0x174380855b0dee 0x1c2400084a9002e 0x5e0408045006a)))) (q (q (q (w 0xfe202ec0cd00ed 0xcf2030c7711252 0x1934353835f0d0a 0x18c1cf83d100c2) (w 0xbf43aa805d0862 0x15b406080c70122 0xc240f2812d00aa 0x3c26181d30e12)) (q (w 0x20843de806080bb 0x12fc1af84310742 0x17241db87710ca2 0x15407080a70b8a) (w 0x1c24096805d0612 0x1bb4029405d8d96 0x425486130c36 0x123402e870a80a7))) (q (q (w 0x5c3838033092a 0x1140408001006a 0x13fc384401791b2 0xd601d80d10067) (w 0x1fbc49f804b1539 0xee31d85cd129e 0x2a8c025c5071571 0x19c437086ed130e)) (q (w 0x14c46e80b90076 0x6c38286ef057e 0x1c2427f83090abe 0xd43838495003e) (w 0x425487010e16 0x5c04080450ac2 0x113421d86e48037 0xafc42f86fb12f2))))) (q (q (q (q (w 0x158400084a9050e 0x8200fc7050dee 0x7a019c3570066 0x6c01987070abe) (w 0x5c04080450002 0x23c38440178e1e 0x1c1400dc2e903aa 0x644bc401f8402)) (q (w 0xa1c4e6885f114a 0x158415f80170dee 0x269c25c40198102 0x2a4436b8699033e) (w 0x1dfc2eb83310902 0x6407b85ed0e12 0x425484c50516 0x158415f80170196))) (q (q (w 0x132019c3f50102 0x9c43778863054e 0x1b5c2e1819f140e 0x3dc1fa871b0952) (w 0x17b43848463024e 0x16cc46040358002 0x1ce43a78a910496 0xd442986f68077)) (q (w 0x120c240803b0c62 0xcc01ac7170efe 0x7c38d82bf0196 0x1c1c0008017080a) (w 0x116100870503de 0x2a4412584ef1181 0x7fa026c7390e9e 0x187c17586030dfe)))) (q (q (q (w 0x1a6456689470972 0x13431886d70cce 0x32c04084c50516 0x120c1f48561057e) (w 0x14e00b877f0902 0x120c4608a2d0f99 0x12c318877f0902 0x14c38b803b0dae)) (q (w 0x80438280cb057e 0x7bc38380450e16 0x101400f871b0ac2 0x1760408001002e) (w 0x92c052816b0609 0x17437686e70c36 0x1b5c566804b06ea 0x120402987170076))) (q (q (w 0x1c2c05a877f0906 0x158415f80cb008a 0x101400f871b0102 0x7bc3838001002e) (w 0x1bea022c2010e0a 0x1bdc00c82870a4a 0x427c87090bda 0x158400b80cb0102)) (q (w 0xafc065803500bb 0x5c202801f0e36 0x1c140f787070002 0x21da033c0450402) (w 0x2afa034c4e709ca 0x231c3768a730c36 0x2b34025806915aa 0x32c262804d0dae))))))) (q (q (q (q (q (q (w 0xfa40408561057e 0x140a026c0170efe 0x196c1ba86470086 0xec36b85c30096) (w 0x120c240804d0e2e 0x114033870b0efe 0xafc00f871b0ac2 0x7bc38287070196)) (q (w 0x101404080010402 0xb4382401f802e 0xba452e870903aa 0xb620280010e36) (w 0xafc01a805d0065 0x7c016856d0196 0x17940544033802e 0x540f48007023a))) (q (q (w 0x1c09a8096800f 0x1c1400a80311646 0xb4172856d0066 0x14a003c017003e) (w 0x18544914015809a 0x12e43f780339216 0x1b5c02586310efe 0xafc00a87170076)) (q (w 0x1584003870b0196 0x20400b801f005a 0x1bfc01981fe806b 0x5c065856105d6) (w 0x187c01a8603057e 0x18c436b804b159a 0x120400a87170076 0x32c15f877f0906)))) (q (q (q (w 0x7c01685610102 0x5600b80070e16 0x1b2c00a80310e09 0x1e00f80070e16) (w 0x400380210e0d 0x72c0e6815a800f 0x560078109045a 0xafc00c81f10601)) (q (w 0x213c03982a28033 0x5640d88083133e 0x118c16586ef07ce 0x7e00781270bda) (w 0x241c0738a3301d9 0x8340ac402180c6 0x11d429081e70042 0x1dfc1968ad50dde))) (q (q (w 0x9041f1805f0596 0x6400f870b02f6 0x98400d871b0ac2 0x101400082e5057e) (w 0x5c38280cb000e 0x299c23186228033 0x6e007813303a6 0x5c38280cb0b35)) (q (w 0x4b407d870900aa 0x1c00080190e0e 0x153c2848146803f 0x236c12380130b4e) (w 0x1cc41c6873906ea 0x167c2e285c302ca 0x15427f80cb140e 0x25b429785408027))))) (q (q (q (q (w 0xf9c10f8af31502 0x120c24080130dde 0x204254801f08ea 0x1bdc384809d0e36) (w 0x3ec0a887170036 0x400c8707025a 0x5c20280070e0a 0x1ac51c4013801e)) (q (w 0x15341f7832f071a 0x281c3a487330b8a 0x20427f80170196 0x15044cf401f80aa) (w 0x87c46581190a62 0x86007812d07ce 0xe342f482b50f1d 0x172424184810e7a))) (q (q (w 0x1bbc503801f0b8a 0xadc16282c30042 0x13fc02a87170026 0x6c38481510dee) (w 0x32c003840501f6 0x1c6c2b080170e0a 0x1c1c0968081013a 0x5fa009c0010032)) (q (w 0x934031822d068e 0x59c2908717032a 0x1bac125859502be 0x1cac33e87f50c36) (w 0x27438d85610196 0x6e0e98001025a 0x184c58c80b90e4d 0x1b440b3892f0496)))) (q (q (q (w 0xfa406584c509f6 0x1c5c2978812803f 0x28044408063003e 0x5c00d84750902) (w 0x1c6c2b08705000e 0x20400c8707013a 0x41f180130e16 0x140e5401b801e)) (q (w 0x255c10b80e9001e 0x160e9812d05fa 0xcbc19980610c25 0x2e401c84310452) (w 0x13fc02a8309075e 0x6c0da8709083a 0x20400282b70eaa 0x1c140658007080a))) (q (q (w 0x1c1c096809d0e36 0x1c2c1f480010032 0x1c2c36580170026 0xdc03e40058026) (w 0xeb404a4013801e 0xdd4539858d074a 0x16ec2bb843b089a 0x18cc31b874f0e7a)) (q (w 0x13c0fe83110c62 0x662fc82870ac2 0x26ba00dca410345 0x1b84591863b10fe) (w 0x2a044028085143e 0x1bbc095801b0862 0xadc16082bb0032 0x18d40e3865a8033)))))) (q (q (q (q (q (w 0xbb424184810a0e 0x158400b8979114a 0x6400dc2870102 0x1c6c2b082870eba) (w 0x10642f6808f0dee 0x5c202808107c6 0x40158707000e 0x2aa42004019800a)) (q (w 0x18d4327855d0e2e 0x295c252401f93fa 0x2c1f3812b041a 0xb647985dc8043) (w 0xc655a87c515fd 0xb600b86bd0059 0x1b455d85f5007d 0x120c53983c1060e))) (q (q (w 0xc42ee85b7005a 0x1bbc0fe801f0576 0x2c0eb86f70042 0x5c20280990376) (w 0x14000802b0e0e 0x1c2402a808109fe 0x55a00fc0070032 0x16844ad8a07109a)) (q (w 0x7f415986350bce 0xf9c1c8402189fe 0x45c17080210dde 0x49c231801504e2) (w 0xfd401587070dee 0x17a42688174802b 0x17240a1830d0e62 0x1af452988250b8a)))) (q (q (q (w 0x177c02a84ff0156 0x3840628a528043 0x141c18388310b8a 0xaec2f9802114e6) (w 0x54143801b0582 0x7c38d85610eba 0x6438484ff00aa 0x8fc00380170102)) (q (w 0x14000802b0e0e 0x1ca4564884a802b 0x169c39a874f08ce 0x2bc06486310c66) (w 0x7f416582ef0172 0x663a8856107d2 0x17cc05c884d0e7d 0x1ba413b85cd0cee))) (q (q (w 0x12439489790dda 0x241a00dc7510ac2 0x25d44318b2302e6 0x45c17081f8803f) (w 0x2a0c4278b228043 0x21443482dd1152 0x11d4010801f00c6 0x49c00c86ef0036)) (q (w 0xf8c01587070d96 0x1d1c070401f8002 0x21343b140218082 0x8453984670b8a) (w 0xb0415d85dd12f6 0x5c3a885610eba 0xf244f240218102 0x13fc02a88430976))))) (q (q (q (q (w 0x1204384841d07ce 0x7c37784750906 0x49c01080190036 0xfa42b086cb0eba) (w 0x1c1c00a870b0ea2 0x12a400380050056 0x5c20280810002 0xdec24f81a08003)) (q (w 0x26740a9834102ba 0x64410281a8800b 0x560008984800f 0x101417480050e39) (w 0x5e38d80150002 0x241a00cc2bd0f2d 0xcd40434007800e 0x1a4c595401b88f6))) (q (q (w 0x1a9c356863b0e7a 0x11dc02b88b50d5e 0x13e426280870036 0x16aa00fc0010662) (w 0x103433a873d0816 0x1314067833702de 0x1b32010c43f07d2 0x141c486868f0022)) (q (w 0xae43c7818f0baa 0xae15e82850462 0xb623d83bd1441 0x18cc2e3800d1061) (w 0x142449f81fb0c7a 0xac09c878f0cb6 0xe24269402b857a 0x16f43988011007e)))) (q (q (q (w 0x24341e186970d1e 0x1e3c2db85d50a0e 0xa14173876d0572 0x6fc2694011857a) (w 0x16ec00684ab007e 0x18dc2e38b070e62 0x7ec31e86310c66 0x196c2dc8509127e)) (q (w 0x1314221818f0f1e 0x32c0168027057a 0x1424321893e801b 0x440068b030f1e) (w 0x9c15e802d0056 0x6a2006c0cb098a 0x48c05681910316 0xd6c00686ef14be))) (q (q (w 0x17b438889d5139a 0x32c38e80170102 0xfd41a980150e0a 0x142431f402b8002) (w 0x111c1438089078e 0x134c0db8914805b 0x1b7431d869d05e2 0x18fc2bd837f0dc2)) (q (w 0x111c143802d0a0e 0x27340068983057a 0x32c262801b13aa 0x340cb8710801b) (w 0x2041fa802b0dee 0x1c1438e80170ada 0x360008353002a 0x440108b030fb5)))))))) (q (q (q (q (q (q (w 0x27344ea84c5004e 0x11ec06580af0172 0x461f4843f139e 0x8bc0ec80ad000d) (w 0x443778a5f0246 0x1c7421f89cf08ea 0x1c2c05a86f707d2 0x5c3828015001a)) (q (w 0x1c72003c0010102 0x49c000800f01ba 0x1bdc00387110936 0x15b4006870b016a) (w 0x5438e8405002e 0x2400140078002 0x5b422a80cb005e 0xe27c833109ea))) (q (q (w 0x260008051084d 0x5c19884a900c9 0x1c24017870b01ee 0x1c140658081000e) (w 0x30c388400d802a 0xbc385871d001a 0x1c1406580070e12 0x360008081002a)) (q (w 0x1c7444389e91501 0x1bdc00f87110002 0x1c2c00182b7001a 0x1c2400486ef005e) (w 0x5438280cb000e 0x45928081002e 0x1c72001c0010052 0xb6c10940078002)))) (q (q (q (w 0x1c1c384821b042a 0x1a004c0070006 0x604012400d8aae 0xd4c56584268023) (w 0x3c00087150196 0x35c0f440158252 0x1c6c00a87170a5a 0x86c006870f0022)) (q (w 0x1c1c38281ef02c6 0x2400780070006 0xb22001c0070ab2 0x40b3824b03be) (w 0x58402340098006 0x27da008c003057a 0x15dc2b1878f08f6 0x1cf4349850704f6))) (q (q (w 0x7f431986390be2 0x111c48e82870622 0x16405040158006 0xda408c401787ca) (w 0x39200dc92b0252 0x28200fc003001e 0x2a4c07086ef007a 0x1e3a010c0030196)) (q (w 0x243400c893f0a6a 0x18e406589d5139a 0x662e686970b96 0x64c09188fb0025) (w 0x1cec01080190dde 0xc002871b06b6 0x173439a801c8027 0x15ec37086d70c36))))) (q (q (q (q (w 0x17cc23d802d0a0e 0xa1c48e89bf002a 0x4c37b84470022 0x1438d89cd13aa) (w 0x32c38a82e504c2 0x3c0018007003e 0xf41f2801a8023 0x32c54980e10dde)) (q (w 0x4e00180070e0e 0x24306850910f1 0x155438b84fb098a 0x1ce43d680050e36) (w 0x4c2e285c30e62 0x1c5400f80cb0022 0x1c140078003000e 0x156400340058e22))) (q (q (w 0x1638480050013 0x29ec05487530119 0x14cc0888113021e 0x126c5158a8113d2) (w 0x1400383190832 0x1c3a002c70b0e12 0x88400140118aae 0x1c00280110e0a)) (q (w 0x6454940058012 0x26007800301ca 0xc00780e50e21 0x4e1fa80048023) (w 0x101c4ed805906d5 0xedc338867d01ce 0x1bbc481871901fe 0x2f420d89cd08ea)))) (q (q (q (w 0x32c02d89cf0012 0x10143a883e9087e 0x1c4438387090022 0xc00280070e0a) (w 0x1b7c4de40098026 0x101c21f86710cde 0x2418480110ea2 0x1c4438a87070e0a)) (q (w 0x156400780050006 0x76400b4009800e 0xb2c37781310936 0x32c05a86f7023e) (w 0x4c382870f0e12 0x342ac80050006 0x5600387070012 0x21d4261899906f5))) (q (q (w 0x1c00484930016 0x2e009805b001e 0xb2c24d819d0ddd 0x24383811f0196) (w 0x54005870f06a6 0xc00980070e0a 0x692004c0070ab2 0x2437b844b0b82)) (q (w 0x54005870f02d2 0xc00280070e2a 0x8a004c00f0026 0x1cd436381f30172) (w 0x13c2e188ed0e72 0xc06583e91526 0xb94004400b800a 0x1c3c1ab8010801f)))))) (q (q (q (w 0x1c8408c40158012 0xb6c495821f0312 0x8fc00586ef0ee6 0x1d4438e816709c6) (w 0x13141f484fb02de 0x241a980150102 0x2e00080050006 0x24099866b0e39)) (q (w 0x69400340018002 0xf144c9400b8016 0x1bdc21f838703a6 0x15405a875107d2) (w 0x1c44008830909fe 0x1c00580810e12 0x2600180050012 0x2b841f583b70001))) (q (q (w 0x2e41978333104a 0xfa401c86cb015e 0xc24006870f083a 0x26c38484ff00aa) (w 0x4c004800b0102 0x60078003000a 0x8895000d 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h124 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2755337 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1206 u56 56),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3547⟩,⟨Z332,Z1513,Z2394,Z3742⟩,⟨(R Z719 u74 74),(R Z1658 u128 128),(R (R Z2668 u56 56) u60 60),Z4033⟩,⟨Z972,(R u37 Z1907 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z972⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),(R u37 Z2278 37),Z3593⟩,⟨Z405,Z1538,(R u79 Z2426 79),Z3782⟩,⟨(R u79 Z775 79),Z1755,Z2806,(R u79 Z775 79)⟩,⟨(R Z1037 u116 116),(R u37 Z1959 37),Z3322,(R Z1037 u116 116)⟩⟩,⟨⟨(R u12 Z149 12),Z1352,Z2342,Z3635⟩,⟨Z512,Z1562,(R Z2486 u128 128),Z3824⟩,⟨Z898,Z1797,(R (R u120 Z2909 120) u128 128),Z898⟩,⟨(R u21 Z1083 21),Z2024,Z3427,(R u21 Z1083 21)⟩⟩,⟨⟨Z183,(R (R Z1445 u76 76) u124 124),Z2367,Z3670⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u79 Z1596 79),(R (R Z2593 u116 116) u122 122),Z3879⟩,⟨Z941,(R Z1843 u44 44),(R u57 Z3106 57),Z941⟩,⟨(R u21 Z1142 21),(R u120 Z2053 120),Z3505,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,Z1216,(R (R Z2191 u44 44) u59 59),Z3563⟩,⟨(R u79 Z344 79),Z1518,(R Z2408 u15 15),Z3752⟩,⟨(R Z723 u74 74),Z1726,Z2771,(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z986 u81 81),(R u37 Z1912 37),Z3211,(R Z986 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),(R u37 Z2290 37),Z3606⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1542,Z2435,Z3787⟩,⟨(R u79 Z811 79),(R Z1761 u97 97),(R (R Z2829 u53 53) u56 56),(R u79 Z811 79)⟩,⟨(R Z1041 u116 116),(R u37 Z1970 37),Z3328,(R Z1041 u116 116)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1365 u28 28) u59 59),Z2346,Z3651⟩,⟨(R u12 Z521 12),(R Z1577 u15 15),Z2553,Z3835⟩,⟨(R Z904 u17 17),Z1808,(R u57 Z2924 57),(R Z904 u17 17)⟩,⟨(R u85 Z1106 85),(R Z2035 u56 56),Z3436,(R u85 Z1106 85)⟩⟩,⟨⟨Z247,Z1470,Z2371,Z3708⟩,⟨(R u79 Z647 79),(R (R Z1627 u16 16) u28 28),Z2604,Z3883⟩,⟨Z946,(R Z1865 u116 116),(R u57 Z3118 57),Z946⟩,⟨(R u85 Z1166 85),(R u57 Z2067 57),Z3512,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1220,(R Z2218 u105 105),Z3572⟩,⟨(R Z375 u16 16),Z1525,Z2413,Z3760⟩,⟨(R u79 Z756 79),(R Z1734 u33 33),(R u120 Z2790 120),(R (R Z4138 u60 60) u124 124)⟩,⟨Z992,(R u101 Z1933 101),(R (R Z3234 u59 59) u64 64),Z992⟩⟩,⟨⟨(R u65 Z116 65),(R u10 Z1305 10),Z2329,Z3614⟩,⟨(R u12 (R u10 Z470 10) 12),Z1546,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3794⟩,⟨Z818,Z1773,(R u120 Z2839 120),Z818⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),Z3339,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z159 12),(R u123 Z1377 123),Z2354,Z3656⟩,⟨(R Z538 u15 15),Z1583,(R Z2565 u58 58),Z3861⟩,⟨Z924,(R Z1813 u97 97),(R u57 Z2928 57),Z924⟩,⟨(R u85 Z1110 85),(R u120 Z2045 120),Z3447,(R u85 Z1110 85)⟩⟩,⟨⟨Z287,Z1500,Z2375,Z3715⟩,⟨(R u79 Z656 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2615 u59 59),Z3944⟩,⟨(R Z957 u17 17),(R Z1869 u116 116),Z3178,(R Z957 u17 17)⟩,⟨Z1187,(R u57 Z2080 57),Z3519,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1224 120),Z2260,Z3578⟩,⟨Z400,Z1532,(R u79 Z2417 79),Z3775⟩,⟨(R u79 Z771 79),Z1750,(R u120 Z2794 120),Z4153⟩,⟨(R Z1014 u28 28),(R u101 Z1938 101),Z3317,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1338 u74 74) u89 89) u122 122),Z2335,Z3618⟩,⟨(R u12 (R u10 Z474 10) 12),Z1554,(R Z2482 u128 128),Z3817⟩,⟨Z894,(R Z1787 u33 33),(R Z2858 u117 117),Z894⟩,⟨(R u21 Z1078 21),Z2016,Z3390,(R u21 Z1078 21)⟩⟩,⟨⟨Z174,Z1425,Z2361,Z3663⟩,⟨(R u79 Z556 79),Z1588,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3874⟩,⟨(R Z930 u81 81),Z1837,(R u123 (R u121 Z3038 121) 123),(R Z930 u81 81)⟩,⟨(R u21 Z1130 21),(R u120 Z2049 120),Z3495,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1507,Z2385,Z3721⟩,⟨(R u10 Z690 10),(R Z1654 u128 128),Z2650,Z4024⟩,⟨Z968,(R u101 Z1891 101),(R Z3183 u58 58),Z968⟩,⟨Z1194,(R (R Z2138 u44 44) u58 58),Z3525,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1213,(R (R Z2169 u74 74) u122 122),Z3550⟩,⟨(R u79 Z334 79),Z1514,Z2399,Z3746⟩,⟨(R Z720 u74 74),Z1712,(R (R Z2672 u56 56) u60 60),(R (R Z4047 u60 60) u124 124)⟩,⟨Z979,(R u37 Z1908 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z979⟩⟩,⟨⟨(R Z87 u74 74),(R u57 Z1242 57),(R u37 Z2281 37),Z3598⟩,⟨(R u10 (R u1 Z408 1) 10),Z1539,(R u79 Z2427 79),Z3783⟩,⟨(R u79 Z805 79),Z1756,Z2823,(R u79 Z805 79)⟩,⟨(R Z1038 u116 116),(R u37 Z1960 37),Z3323,(R Z1038 u116 116)⟩⟩,⟨⟨(R u12 Z150 12),Z1358,Z2343,Z3639⟩,⟨(R u12 Z515 12),Z1566,(R Z2487 u128 128),Z3825⟩,⟨Z899,Z1798,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z899⟩,⟨(R u21 Z1085 21),Z2026,Z3432,(R u21 Z1085 21)⟩⟩,⟨⟨Z186,(R u21 Z1449 21),Z2368,Z3672⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1599 79),Z2594,Z3880⟩,⟨Z943,(R Z1844 u44 44),(R u57 Z3111 57),Z943⟩,⟨(R u21 Z1143 21),(R u120 Z2054 120),Z3508,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u120 Z1217 120),(R (R Z2193 u44 44) u59 59),Z3564⟩,⟨(R u79 Z346 79),Z1519,Z2409,Z3756⟩,⟨(R u79 Z751 79),Z1727,Z2773,(R (R Z4121 u60 60) u124 124)⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),Z3231,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1256 u17 17),Z2299,Z3608⟩,⟨(R u12 (R u10 Z460 10) 12),Z1543,Z2437,Z3789⟩,⟨(R u79 Z812 79),(R Z1763 u97 97),(R (R Z2830 u53 53) u56 56),(R u79 Z812 79)⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),Z3331,(R u21 Z1050 21)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1366 u28 28) u59 59),Z2348,Z3652⟩,⟨(R u12 Z522 12),(R Z1579 u15 15),Z2554,Z3840⟩,⟨(R Z908 u17 17),Z1809,(R u57 Z2925 57),(R Z908 u17 17)⟩,⟨(R u85 Z1107 85),Z2042,Z3437,(R u85 Z1107 85)⟩⟩,⟨⟨Z261,(R u85 Z1475 85),Z2372,Z3710⟩,⟨(R u79 Z648 79),(R (R Z1628 u28 28) u64 64),Z2606,Z3885⟩,⟨Z953,Z1866,(R u57 Z3124 57),Z953⟩,⟨(R u85 Z1167 85),(R u57 Z2070 57),Z3514,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u120 Z1221 120),Z2250,Z3574⟩,⟨(R Z377 u16 16),Z1527,Z2414,Z3762⟩,⟨(R u79 Z758 79),(R Z1735 u33 33),(R u120 Z2791 120),Z4141⟩,⟨(R Z1010 u28 28),(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1310 u28 28) u58 58),Z2330,Z3615⟩,⟨(R u12 (R u10 Z471 10) 12),Z1548,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3795⟩,⟨Z819,Z1774,(R u120 Z2840 120),Z819⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1999 101),Z3341,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z160,(R Z1388 u89 89),Z2356,Z3658⟩,⟨(R u79 Z550 79),Z1584,(R Z2566 u58 58),Z3866⟩,⟨Z925,Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z925⟩,⟨(R u85 Z1111 85),Z2046,Z3449,(R u85 Z1111 85)⟩⟩,⟨⟨Z288,Z1501,Z2379,Z3716⟩,⟨(R u79 Z657 79),Z1637,(R Z2616 u59 59),Z3952⟩,⟨(R Z959 u17 17),(R u37 Z1879 37),(R (R Z3179 u58 58) u64 64),(R Z959 u17 17)⟩,⟨Z1188,(R u57 Z2083 57),Z3521,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1226 120),(R (R Z2272 u76 76) u124 124),Z3579⟩,⟨Z401,Z1533,(R u79 Z2418 79),Z3776⟩,⟨(R u79 Z772 79),Z1752,(R u120 Z2795 120),(R (R Z4165 u60 60) u124 124)⟩,⟨(R Z1015 u28 28),(R u101 Z1940 101),Z3318,(R Z1015 u28 28)⟩⟩,⟨⟨Z139,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2339,Z3619⟩,⟨(R u12 (R u10 Z475 10) 12),Z1557,Z2483,Z3820⟩,⟨Z895,(R Z1788 u33 33),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z895⟩,⟨(R u21 Z1080 21),Z2018,Z3395,(R u21 Z1080 21)⟩⟩,⟨⟨Z177,Z1431,Z2362,Z3665⟩,⟨(R u79 Z557 79),(R u79 Z1589 79),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3875⟩,⟨(R Z932 u81 81),(R Z1839 u44 44),(R u123 (R u121 Z3039 121) 123),(R Z932 u81 81)⟩,⟨(R u21 Z1131 21),Z2050,Z3496,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1510,Z2387,Z3722⟩,⟨Z705,(R Z1655 u128 128),Z2651,Z4026⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3184 u58 58) u64 64),Z969⟩,⟨Z1196,(R (R Z2164 u105 105) u122 122),Z3528,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1214,Z2170,Z3551⟩,⟨(R u79 Z335 79),Z1515,(R Z2404 u15 15),Z3747⟩,⟨Z721,Z1723,Z2753,(R (R Z4062 u60 60) u124 124)⟩,⟨Z981,(R u37 Z1910 37),(R (R Z3209 u122 122) u125 125),Z981⟩⟩,⟨⟨Z88,(R u57 Z1245 57),(R u37 Z2284 37),Z3602⟩,⟨(R u1 Z417 1),Z1540,(R u79 Z2428 79),Z3784⟩,⟨(R u79 Z806 79),Z1758,Z2824,(R u79 Z806 79)⟩,⟨(R Z1039 u116 116),(R u37 Z1961 37),Z3325,(R Z1039 u116 116)⟩⟩,⟨⟨Z151,(R (R Z1363 u28 28) u59 59),Z2344,Z3641⟩,⟨(R u12 Z516 12),Z1571,(R u57 Z2490 57),Z3830⟩,⟨Z901,Z1800,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z901⟩,⟨Z1102,Z2029,Z3433,Z1102⟩⟩,⟨⟨(R Z189 u76 76),(R u21 Z1452 21),Z2369,Z3689⟩,⟨(R (R Z640 u5 5) u15 15),Z1606,Z2600,Z3881⟩,⟨Z944,Z1846,(R u57 Z3112 57),Z944⟩,⟨(R u21 Z1144 21),(R u120 Z2056 120),Z3509,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1218 120),(R (R Z2194 u44 44) u59 59),Z3568⟩,⟨Z372,Z1520,Z2411,Z3758⟩,⟨(R u79 Z752 79),Z1728,(R (R Z2776 u53 53) u56 56),Z4122⟩,⟨Z989,Z1931,(R (R Z3232 u59 59) u64 64),Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1288,(R u101 Z2317 101),Z3610⟩,⟨(R u12 (R u10 Z462 10) 12),Z1544,(R (R Z2456 u44 44) u64 64),Z3791⟩,⟨(R u79 Z813 79),Z1765,(R u120 Z2837 120),(R u79 Z813 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),Z3333,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z157,(R Z1367 u59 59),Z2349,Z3653⟩,⟨Z528,Z1580,(R Z2562 u58 58),Z3841⟩,⟨Z920,Z1810,(R u57 Z2926 57),Z920⟩,⟨(R u85 Z1108 85),(R u120 Z2043 120),Z3439,(R u85 Z1108 85)⟩⟩,⟨⟨Z262,(R u85 Z1481 85),Z2373,Z3712⟩,⟨Z651,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2607,Z3886⟩,⟨Z954,(R Z1867 u116 116),Z3158,Z954⟩,⟨Z1180,(R u57 Z2074 57),Z3515,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,Z2251,Z3575⟩,⟨(R Z378 u16 16),Z1529,(R u79 Z2415 79),Z3763⟩,⟨(R u79 Z759 79),(R Z1737 u33 33),(R u120 Z2792 120),(R (R Z4145 u60 60) u124 124)⟩,⟨(R Z1011 u28 28),(R u101 Z1936 101),(R Z3237 u59 59),(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1336 u89 89) u122 122),Z2332,Z3616⟩,⟨(R u12 (R u10 Z472 10) 12),Z1550,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3810⟩,⟨Z823,Z1782,(R u120 Z2841 120),Z823⟩,⟨Z1076,Z2009,Z3384,Z1076⟩⟩,⟨⟨(R u12 Z161 12),Z1421,Z2358,Z3660⟩,⟨(R u79 Z551 79),(R u79 Z1585 79),(R Z2567 u58 58),Z3868⟩,⟨Z927,Z1822,(R u123 (R u121 Z3036 121) 123),Z927⟩,⟨(R u85 Z1112 85),(R u120 Z2047 120),Z3488,(R u85 Z1112 85)⟩⟩,⟨⟨Z290,Z1503,Z2382,Z3718⟩,⟨(R u79 Z660 79),Z1643,(R Z2618 u59 59),Z3954⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3180 u58 58) u64 64),(R Z962 u17 17)⟩,⟨Z1190,Z2117,Z3522,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1227 120),(R (R Z2273 u76 76) u124 124),Z3589⟩,⟨Z403,Z1536,(R u79 Z2421 79),Z3778⟩,⟨(R u79 Z773 79),Z1753,Z2797,(R (R Z4166 u60 60) u124 124)⟩,⟨Z1018,(R u101 Z1941 101),Z3319,Z1018⟩⟩,⟨⟨Z141,(R (R Z1340 u74 74) u122 122),Z2340,Z3620⟩,⟨(R u10 Z478 10),Z1558,(R Z2484 u128 128),Z3821⟩,⟨Z896,(R Z1791 u33 33),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z896⟩,⟨(R u21 Z1081 21),Z2020,Z3399,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R (R Z1443 u76 76) u124 124),Z2365,Z3666⟩,⟨(R Z562 u76 76),(R u79 Z1591 79),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3876⟩,⟨(R Z934 u81 81),(R Z1840 u44 44),(R u123 (R u121 Z3040 121) 123),(R Z934 u81 81)⟩,⟨(R u21 Z1133 21),(R u120 Z2051 120),Z3500,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1511,Z2388,Z3724⟩,⟨Z706,(R Z1656 u128 128),Z2657,Z4027⟩,⟨Z970,Z1905,Z3204,Z970⟩,⟨Z1199,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3545,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u120 Z1215 120),Z2188,Z3557⟩,⟨(R u79 Z343 79),Z1516,(R Z2406 u15 15),Z3749⟩,⟨(R Z722 u74 74),Z1724,Z2770,(R (R Z4076 u60 60) u124 124)⟩,⟨Z982,(R u37 Z1911 37),(R (R Z3210 u122 122) u128 128),Z982⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),(R u37 Z2287 37),Z3603⟩,⟨(R u65 Z443 65),Z1541,Z2429,Z3786⟩,⟨(R u79 Z807 79),(R Z1760 u97 97),Z2826,(R u79 Z807 79)⟩,⟨(R Z1040 u116 116),(R u37 Z1969 37),Z3327,(R Z1040 u116 116)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1364 u28 28) u59 59),Z2345,Z3645⟩,⟨(R u12 Z520 12),(R Z1574 u15 15),Z2541,Z3833⟩,⟨Z902,Z1801,(R u57 Z2923 57),Z902⟩,⟨(R u85 Z1103 85),(R Z2034 u56 56),Z3434,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z191 u76 76),(R u21 Z1458 21),Z2370,Z3707⟩,⟨(R u79 Z645 79),Z1608,Z2601,Z3882⟩,⟨Z945,Z1859,(R u57 Z3117 57),Z945⟩,⟨(R u85 Z1156 85),(R u120 Z2057 120),Z3510,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1219,(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨(R Z374 u16 16),Z1521,(R u79 Z2412 79),Z3759⟩,⟨(R u79 Z753 79),Z1729,(R (R Z2777 u53 53) u56 56),(R (R Z4130 u60 60) u124 124)⟩,⟨Z990,(R u101 Z1932 101),(R (R Z3233 u59 59) u64 64),Z990⟩⟩,⟨⟨(R u1 Z104 1),(R u10 Z1296 10),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨(R u12 (R u10 Z463 10) 12),Z1545,(R (R Z2457 u16 16) u44 44),Z3792⟩,⟨Z817,Z1770,(R u120 Z2838 120),Z817⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z3337,(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u123 Z1374 123),Z2351,Z3654⟩,⟨Z532,(R u79 Z1582 79),(R Z2563 u58 58),Z3854⟩,⟨Z923,Z1811,(R u57 Z2927 57),Z923⟩,⟨(R u85 Z1109 85),Z2044,Z3441,(R u85 Z1109 85)⟩⟩,⟨⟨Z284,(R (R Z1496 u89 89) u125 125),Z2374,Z3713⟩,⟨Z654,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2613,(R (R Z3915 u60 60) u124 124)⟩,⟨Z956,(R Z1868 u116 116),Z3166,Z956⟩,⟨Z1182,(R u57 Z2076 57),Z3517,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1223 120),Z2254,Z3577⟩,⟨(R Z379 u16 16),Z1530,Z2416,Z3764⟩,⟨(R u79 Z764 79),Z1749,(R u120 Z2793 120),(R (R Z4151 u60 60) u124 124)⟩,⟨(R Z1013 u28 28),(R u101 Z1937 101),(R (R Z3261 u125 125) u128 128),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1337 u74 74) u89 89) u122 122),Z2333,Z3617⟩,⟨(R u12 (R u10 Z473 10) 12),Z1553,Z2474,Z3816⟩,⟨Z883,Z1785,(R u120 Z2842 120),Z883⟩,⟨(R u21 Z1077 21),Z2011,Z3388,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,Z1422,Z2359,Z3661⟩,⟨(R u79 Z555 79),(R u79 Z1587 79),Z2586,Z3873⟩,⟨Z929,Z1825,(R u123 (R u121 Z3037 121) 123),Z929⟩,⟨Z1129,Z2048,Z3491,Z1129⟩⟩,⟨⟨Z293,Z1504,Z2383,Z3719⟩,⟨Z671,Z1653,(R (R Z2643 u113 113) u116 116),(R (R Z3958 u60 60) u124 124)⟩,⟨Z967,(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64),Z967⟩,⟨Z1193,(R u10 Z2135 10),Z3524,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1228 120),(R (R Z2274 u76 76) u124 124),Z3591⟩,⟨Z404,Z1537,(R u79 Z2424 79),Z3780⟩,⟨(R u79 Z774 79),Z1754,(R Z2804 u117 117),(R u79 Z774 79)⟩,⟨Z1020,Z1958,Z3321,Z1020⟩⟩,⟨⟨(R u12 Z146 12),Z1341,Z2341,Z3632⟩,⟨(R u10 Z484 10),Z1560,(R Z2485 u128 128),Z3823⟩,⟨Z897,Z1796,(R u120 (R Z2908 u116 116) 120),Z897⟩,⟨(R u21 Z1082 21),Z2022,Z3417,(R u21 Z1082 21)⟩⟩,⟨⟨Z180,(R (R Z1444 u76 76) u124 124),Z2366,Z3668⟩,⟨(R u12 (R u10 Z567 10) 12),(R u79 Z1595 79),(R (R Z2592 u113 113) u122 122),Z3878⟩,⟨Z936,(R Z1842 u44 44),(R u123 (R u121 Z3041 121) 123),Z936⟩,⟨(R u21 Z1140 21),Z2052,Z3501,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1512,Z2390,Z3733⟩,⟨(R Z718 u74 74),(R Z1657 u128 128),Z2663,(R (R Z4031 u60 60) u124 124)⟩,⟨Z971,(R u37 Z1906 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z971⟩,⟨(R Z1205 u56 56),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3546,(R Z1205 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
