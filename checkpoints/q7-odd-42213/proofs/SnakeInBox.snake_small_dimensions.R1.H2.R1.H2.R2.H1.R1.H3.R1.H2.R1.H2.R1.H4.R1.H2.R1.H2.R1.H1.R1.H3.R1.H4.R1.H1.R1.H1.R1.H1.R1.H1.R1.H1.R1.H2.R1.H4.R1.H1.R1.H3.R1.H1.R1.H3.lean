import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s1865179 : Store4 := (node (node (node (node (node (lf 57349) (lf 5839118407) (lf 17114783975) (lf 57349)) (node (lf 1270064574820999186) (lf 6107603027) (lf 3195173) (lf 1270064574820999186)) (node (lf 468400752277372936) (lf 14832853205) (lf 1277980) (lf 468400752277372936)) (node (lf 135252682399894) (lf 495453140528185382) (lf 135252682399894) (lf 135252682399894))) (node (node (lf 2751602697) (lf 57179973926920) (lf 2056411) (lf 2751602697)) (node (lf 999887088542466190) (lf 990910679573217476) (lf 3244349) (lf 999887088542466190)) (node (lf 7315365933) (lf 69825364451415) (lf 1835104) (lf 7315365933)) (node (lf 11658630518499585720348) (lf 7047258153) (lf 11658630518499585720348) (lf 11658630518499585720348))) (node (node (lf 3422740499) (lf 14027432133) (lf 1148555360443547838) (lf 3422740499)) (node (lf 1843361) (lf 123709622509781) (lf 3244381) (lf 1843361)) (node (lf 35737416572945) (lf 53332690051153) (lf 116560312827956) (lf 35737416572945)) (node (lf 11732696719620923932718) (lf 15906676941) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 116560313417877) (lf 14966972615) (lf 3211529) (lf 116560313417877)) (node (lf 30239724216359) (lf 8255168603) (lf 3244399) (lf 30239724216359)) (node (lf 32988905898004) (lf 55531981545509) (lf 126456722931776) (lf 32988905898004)) (node (lf 869299194305052832) (lf 129757943038128) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 1409359877) (lf 6912794631) (lf 16577781943) (lf 1409359877)) (node (lf 14631010459) (lf 14430150867) (lf 3211559) (lf 14631010459)) (node (lf 127555161366664) (lf 15101305037) (lf 105563585773596) (lf 127555161366664)) (node (lf 8254890043) (lf 130857454854342) (lf 8254890043) (lf 8254890043))) (node (node (lf 13691486349) (lf 181425459019852) (lf 16779149500) (lf 13691486349)) (node (lf 1318945) (lf 1761367) (lf 3350935) (lf 1318945)) (node (lf 7449485359) (lf 123710025162959) (lf 2080894) (lf 7449485359)) (node (lf 106115557138589) (lf 16712016103) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 46731190509587) (lf 15906480325) (lf 3162371) (lf 46731190509587)) (node (lf 12953329809) (lf 15101272279) (lf 3277151) (lf 12953329809)) (node (lf 12953460881) (lf 53332622934096) (lf 136351522422836) (lf 12953460881)) (node (lf 17114325175) (lf 1648386740300070990) (lf 17114325175) (lf 17114325175))) (node (node (lf 1252030384766599174) (lf 16040714383) (lf 3227925) (lf 1252030384766599174)) (node (lf 56627600613383) (lf 9224371956933029675162) (lf 3187075) (lf 56627600613383)) (node (lf 12617949332) (lf 486445941139210276) (lf 139653010145376) (lf 12617949332)) (node (lf 5704884293) (lf 811091) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 4630814725) (lf 127008023109831) (lf 16712122584) (lf 4630814725)) (node (lf 51129505521685) (lf 1744981) (lf 3326247) (lf 51129505521685)) (node (lf 163831125229612) (lf 14832738461) (lf 126454307012636) (lf 163831125229612)) (node (lf 4501284810151336230938) (lf 66527500755045) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 1187857) (lf 14631420108) (lf 69827243532351) (lf 1187857)) (node (lf 53330676293649) (lf 47834259308566) (lf 3244363) (lf 53330676293649)) (node (lf 4228243471) (lf 140202699612375) (lf 117659019165736) (lf 4228243471)) (node (lf 1564735) (lf 15638241449) (lf 1564735) (lf 1564735))) (node (node (lf 46732801187861) (lf 6376005711) (lf 3227907) (lf 46732801187861)) (node (lf 55528357437477) (lf 16711885013) (lf 3162467) (lf 55528357437477)) (node (lf 3959873587) (lf 8302034753247350751392) (lf 123157516910646) (lf 3959873587)) (node (lf 35738356260897) (lf 17114718415) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 14429905047) (lf 6510223377) (lf 3293463) (lf 14429905047)) (node (lf 10847144907794660253702) (lf 51133398294557) (lf 3342715) (lf 10847144907794660253702)) (node (lf 30239992635415) (lf 15571132612) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778560517) (lf 2056439) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 4764917767) (lf 4765294601) (lf 8523833403) (lf 4764917767)) (node (lf 121506572230805) (lf 50583239802900) (lf 3260715) (lf 121506572230805)) (node (lf 7315267629) (lf 69825498701915) (lf 1490998) (lf 7315267629)) (node (lf 35738221977645) (lf 66527500754985) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 7674638256168252850312) (lf 7315529805) (lf 69827176415294) (lf 7674638256168252850312)) (node (lf 1319069) (lf 9076798002144061571222) (lf 3211601) (lf 1319069)) (node (lf 35737416622121) (lf 14967038159) (lf 136350717116456) (lf 35737416622121)) (node (lf 69823350956087) (lf 1941613) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 12147990677) (lf 7449862223) (lf 3318163) (lf 12147990677)) (node (lf 55528894341157) (lf 6376104027) (lf 3178861) (lf 55528894341157)) (node (lf 33538661720085) (lf 1013430876934635680) (lf 116561118134336) (lf 33538661720085)) (node (lf 35738289045536) (lf 15906709713) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 87970997764232) (lf 14027432081) (lf 3326235) (lf 87970997764232)) (node (lf 22542605918217) (lf 12839366271999406604316) (lf 100065222246416) (lf 22542605918217)) (node (lf 30239925518358) (lf 61029808136231) (lf 30239925518358) (lf 30239925518358)) (node (lf 14228750533) (lf 17114800375) (lf 14228750533) (lf 14228750533))))) (node (node (node (node (lf 155653) (lf 6912860231) (lf 17114783959) (lf 155653)) (node (lf 1270064576834273307) (lf 5704933395) (lf 3227941) (lf 1270064576834273307)) (node (lf 468400752277356552) (lf 14832853149) (lf 92369446043676) (lf 468400752277356552)) (node (lf 16510279830) (lf 135805726957799) (lf 16510279830) (lf 16510279830))) (node (node (lf 9740061023700435124228) (lf 57179973910536) (lf 16846135485) (lf 9740061023700435124228)) (node (lf 999903581619568790) (lf 990910679573217428) (lf 3277117) (lf 999903581619568790)) (node (lf 3984766962290204639244) (lf 69825364418639) (lf 1867876) (lf 3984766962290204639244)) (node (lf 11658630518499585654812) (lf 8121032745) (lf 11658630518499585654812) (lf 11658630518499585654812))) (node (node (lf 3025491222364862709779) (lf 14832771277) (lf 1148555359906676926) (lf 3025491222364862709779)) (node (lf 15101075617) (lf 136903762043093) (lf 3277149) (lf 15101075617)) (node (lf 106114751733905) (lf 53332690051105) (lf 123157382692916) (lf 106114751733905)) (node (lf 12953575607) (lf 1957999) (lf 12953575607) (lf 12953575607))) (node (node (lf 1237015) (lf 16040714439) (lf 3244303) (lf 1237015)) (node (lf 56628003282983) (lf 8255135771) (lf 3285391) (lf 56628003282983)) (node (lf 1540277) (lf 486445941139456068) (lf 139650862661696) (lf 1540277)) (node (lf 106115624206496) (lf 1007715) (lf 106115624206496) (lf 106115624206496)))) (node (node (node (lf 4630585349) (lf 56630687948871) (lf 16577650871) (lf 4630585349)) (node (lf 1286173) (lf 14698586323) (lf 3227943) (lf 1286173)) (node (lf 15570641032) (lf 15101304989) (lf 116558702215196) (lf 15570641032)) (node (lf 4228341787) (lf 135255501365446) (lf 4228341787) (lf 4228341787))) (node (node (lf 1216014783430647814) (lf 1695949) (lf 16779018428) (lf 1216014783430647814)) (node (lf 35736342732817) (lf 52232641372183) (lf 3211591) (lf 35736342732817)) (node (lf 4228243495) (lf 140202833862871) (lf 98967321215016) (lf 4228243495)) (node (lf 12953559221) (lf 15638257833) (lf 12953559221) (lf 12953559221))) (node (node (lf 46732801122323) (lf 15906611405) (lf 3187075) (lf 46732801122323)) (node (lf 15100813457) (lf 16711885015) (lf 3293535) (lf 15100813457)) (node (lf 3691421747) (lf 53332622934048) (lf 139650057355316) (lf 3691421747)) (node (lf 139650863194294) (lf 1648378493358686254) (lf 139650863194294) (lf 139650863194294))) (node (node (lf 1252047976952643590) (lf 1712209) (lf 3326229) (lf 1252047976952643590)) (node (lf 56628540203047) (lf 1810525) (lf 3219847) (lf 56628540203047)) (node (lf 12617949332) (lf 130307766132933) (lf 126459138850916) (lf 12617949332)) (node (lf 6778626117) (lf 811059) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 1543577607) (lf 14362984647) (lf 16712007896) (lf 1543577607)) (node (lf 51131384569877) (lf 51132995624981) (lf 3162411) (lf 51131384569877)) (node (lf 3288703013) (lf 8265136760400524181660) (lf 139648446742556) (lf 3288703013)) (node (lf 1548349) (lf 7047274597) (lf 1548349) (lf 1548349))) (node (node (lf 2951695233922430500872) (lf 1679437) (lf 69826438225983) (lf 2951695233922430500872)) (node (lf 1297089471455658000) (lf 51682885550102) (lf 3260747) (lf 1297089471455658000)) (node (lf 7449600047) (lf 14967070935) (lf 123156577386536) (lf 7449600047)) (node (lf 35738356244535) (lf 136904835899561) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 46732801122309) (lf 7449747535) (lf 3252619) (lf 46732801122309)) (node (lf 29139809902597) (lf 16711950553) (lf 3228003) (lf 29139809902597)) (node (lf 3691405331) (lf 1013431976714764448) (lf 125356540198966) (lf 3691405331)) (node (lf 35738221944865) (lf 16040960233) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 14429905047) (lf 12396644407632502292496) (lf 3326231) (lf 14429905047)) (node (lf 10847144912193109417990) (lf 53332555767885) (lf 85771570872336) (lf 10847144912193109417990)) (node (lf 34638307581975) (lf 15839568068) (lf 34638307581975) (lf 34638307581975)) (node (lf 55531042086981) (lf 2023635) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 4765048839) (lf 5436383241) (lf 8255135803) (lf 4765048839)) (node (lf 8117414157133615890572) (lf 46734747664404) (lf 3309867) (lf 8117414157133615890572)) (node (lf 4094009381) (lf 53332690001999) (lf 1572928) (lf 4094009381)) (node (lf 35738221977629) (lf 7047274537) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1543675923) (lf 6241755205) (lf 69826371108926) (lf 1543675923)) (node (lf 12953329821) (lf 9076770979996205891734) (lf 3293521) (lf 12953329821)) (node (lf 26941189333009) (lf 17114587351) (lf 139649252048936) (lf 26941189333009)) (node (lf 69823350956079) (lf 200118431744044) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 14295474325) (lf 14027448519) (lf 3326211) (lf 14295474325)) (node (lf 55528894275589) (lf 8255152219) (lf 3309933) (lf 55528894275589)) (node (lf 32988906012708) (lf 6913040483) (lf 117660629778496) (lf 32988906012708)) (node (lf 35738154827808) (lf 15906709681) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 972865490509791368) (lf 15101206673) (lf 3244321) (lf 972865490509791368)) (node (lf 26940786663433) (lf 12839352759550854397980) (lf 125353990062096) (lf 26940786663433)) (node (lf 34088551759894) (lf 495453140528414790) (lf 34088551759894) (lf 34088551759894)) (node (lf 15302492357) (lf 16712130791) (lf 15302492357) (lf 15302492357))))) (node (node (node (node (lf 155655) (lf 6912925767) (lf 17114783927) (lf 155655)) (node (lf 1270064576834265106) (lf 6107619411) (lf 3309861) (lf 1270064576834265106)) (node (lf 11812544648) (lf 123709890928845) (lf 98966515908636) (lf 11812544648)) (node (lf 135252682399894) (lf 131407277777095) (lf 135252682399894) (lf 135252682399894))) (node (node (lf 11342585993) (lf 647245) (lf 15906611389) (lf 11342585993)) (node (lf 999903581619536014) (lf 972894631594852500) (lf 3326269) (lf 999903581619536014)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 1884262) (lf 3288719399)) (node (lf 11658617006051033448476) (lf 15638257893) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1220629) (lf 15906513101) (lf 1148553160883421374) (lf 1220629)) (node (lf 12953329821) (lf 14564384981) (lf 3342685) (lf 12953329821)) (node (lf 12953460905) (lf 53332689952801) (lf 125356405981236) (lf 12953460905)) (node (lf 140200686117047) (lf 69826438291535) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 47832446984211) (lf 13893165199) (lf 3178773) (lf 47832446984211)) (node (lf 30239321546759) (lf 14967087323) (lf 3342703) (lf 30239321546759)) (node (lf 12617949332) (lf 486445941139456036) (lf 125359358771296) (lf 12617949332)) (node (lf 106115489988768) (lf 1007699) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 2483200005) (lf 56630687883271) (lf 2039929) (lf 2483200005)) (node (lf 51131384569883) (lf 14698602707) (lf 3260711) (lf 51131384569883)) (node (lf 385069) (lf 14832804045) (lf 123155772080156) (lf 385069)) (node (lf 8254906427) (lf 135255904018630) (lf 8254906427) (lf 8254906427))) (node (node (lf 13892722831) (lf 1794253) (lf 15839494332) (lf 13892722831)) (node (lf 53328528777233) (lf 51682885648454) (lf 3162443) (lf 53328528777233)) (node (lf 3154436111) (lf 15101321431) (lf 100066832859176) (lf 3154436111)) (node (lf 12953559197) (lf 136904835915945) (lf 12953559197) (lf 12953559197))) (node (node (lf 29139004465157) (lf 1695823) (lf 3195139) (lf 29139004465157)) (node (lf 15101075617) (lf 136904298930389) (lf 3318163) (lf 15101075617)) (node (lf 3959857203) (lf 53332622835744) (lf 105565330604086) (lf 3959857203)) (node (lf 1581121) (lf 1648386740299874350) (lf 1581121) (lf 1581121))) (node (node (lf 1499287) (lf 6510223439) (lf 3211543) (lf 1499287)) (node (lf 56628540137479) (lf 53332555817045) (lf 3277179) (lf 56628540137479)) (node (lf 1499191) (lf 129757943210180) (lf 139653278580836) (lf 1499191)) (node (lf 6778691653) (lf 679987) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 4764803079) (lf 15436726471) (lf 2056315) (lf 4764803079)) (node (lf 3394471143134332141580) (lf 51132995510293) (lf 3195179) (lf 3394471143134332141580)) (node (lf 4094042157) (lf 1826911) (lf 1376296) (lf 4094042157)) (node (lf 35738222026805) (lf 57731273498665) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 2951695242168969052172) (lf 5436448837) (lf 69827176546398) (lf 2951695242168969052172)) (node (lf 1297089473536073756) (lf 135804653068487) (lf 3293515) (lf 1297089473536073756)) (node (lf 4058562945784431820814) (lf 17114587355) (lf 125355600674856) (lf 4058562945784431820814)) (node (lf 69823350956091) (lf 16712016041) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10182836931262867980292) (lf 6375989319) (lf 3260675) (lf 10182836931262867980292)) (node (lf 55528894308389) (lf 1117015867454570708) (lf 3309923) (lf 55528894308389)) (node (lf 1482805) (lf 1013431976714698912) (lf 126456051843126) (lf 1482805)) (node (lf 35738289143856) (lf 16040960209) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 14563942549) (lf 15101206735) (lf 3162395) (lf 14563942549)) (node (lf 1384489) (lf 53332555767837) (lf 1179664) (lf 1384489)) (node (lf 34088551858214) (lf 1892455) (lf 34088551858214) (lf 34088551858214)) (node (lf 55531042021381) (lf 2056403) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 1122313) (lf 57179973926980) (lf 1702429936633724986) (lf 1122313)) (node (lf 14966841499) (lf 50583239688212) (lf 3326251) (lf 14966841499)) (node (lf 3020201997) (lf 69825498701911) (lf 1736788) (lf 3020201997)) (node (lf 35738221912093) (lf 8121032805) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 3422724115) (lf 7315628109) (lf 572024230268092478) (lf 3422724115)) (node (lf 1319057) (lf 9076798002144061472918) (lf 3178845) (lf 1319057)) (node (lf 35737416605737) (lf 17114587343) (lf 100067638165556) (lf 35737416605737)) (node (lf 69823216705591) (lf 1941733) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 14295670933) (lf 14966989007) (lf 3350935) (lf 14295670933)) (node (lf 10773348923201055662084) (lf 6241869851) (lf 3342701) (lf 10773348923201055662084)) (node (lf 32988906012692) (lf 194620404039779) (lf 123158187999296) (lf 32988906012692)) (node (lf 106115624304816) (lf 130857723297968) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 118757994446996) (lf 1728595) (lf 3277089) (lf 118757994446996)) (node (lf 468400752277372964) (lf 123709890978005) (lf 126453501706256) (lf 468400752277372964)) (node (lf 12752183446) (lf 495453140528414758) (lf 12752183446) (lf 12752183446)) (node (lf 15302557893) (lf 16712130775) (lf 15302557893) (lf 15302557893))))) (node (node (node (node (lf 141838207991812) (lf 5839052807) (lf 16577781975) (lf 141838207991812)) (node (lf 14698127515) (lf 5839151123) (lf 3162407) (lf 14698127515)) (node (lf 15570698409) (lf 15101305045) (lf 100066027552796) (lf 15570698409)) (node (lf 4228358203) (lf 135255904026855) (lf 4228358203) (lf 4228358203))) (node (node (lf 13691388045) (lf 745551) (lf 16779149532) (lf 13691388045)) (node (lf 999903581216882830) (lf 990909030104334484) (lf 3326271) (lf 999903581216882830)) (node (lf 4228259887) (lf 123710025195735) (lf 2031736) (lf 4228259887)) (node (lf 11658630518499183001628) (lf 128108608659625) (lf 11658630518499183001628) (lf 11658630518499183001628))) (node (node (lf 29139004465171) (lf 14832738501) (lf 9408965512754617893054) (lf 29139004465171)) (node (lf 15100813469) (lf 136904298930391) (lf 3211615) (lf 15100813469)) (node (lf 11879653521) (lf 53332555735073) (lf 126455917625396) (lf 11879653521)) (node (lf 17114341567) (lf 69826438291503) (lf 17114341567) (lf 17114341567))) (node (node (lf 47832446984199) (lf 16040845519) (lf 3195157) (lf 47832446984199)) (node (lf 56628540153895) (lf 14698569883) (lf 3252619) (lf 56628540153895)) (node (lf 1482900) (lf 468429893160960036) (lf 126458870415456) (lf 1482900)) (node (lf 1613893) (lf 1007667) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 12027736550504854511622) (lf 16712122600) (lf 4630683653)) (node (lf 33537319477269) (lf 119861130461395) (lf 3309863) (lf 33537319477269)) (node (lf 483375) (lf 14832803997) (lf 125354795368476) (lf 483375)) (node (lf 8254873627) (lf 1908841) (lf 8254873627) (lf 8254873627))) (node (node (lf 13825605775) (lf 1794255) (lf 2089087) (lf 13825605775)) (node (lf 53330676293661) (lf 51682885648406) (lf 3195211) (lf 53330676293661)) (node (lf 7449468967) (lf 17114603743) (lf 105564391079976) (lf 7449468967)) (node (lf 12685058205) (lf 16712016101) (lf 12685058205) (lf 12685058205))) (node (node (lf 46731190509573) (lf 5436465223) (lf 3219847) (lf 46731190509573)) (node (lf 29140078370853) (lf 15101272277) (lf 3342687) (lf 29140078370853)) (node (lf 3557187603) (lf 53332488618016) (lf 116560447045686) (lf 3557187603)) (node (lf 35738356260913) (lf 17114718439) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 1761431) (lf 6510223437) (lf 3277079) (lf 1761431)) (node (lf 10846928735012546469894) (lf 53332555816989) (lf 3309947) (lf 10846928735012546469894)) (node (lf 34638307680295) (lf 15839592677) (lf 139653412798566) (lf 34638307680295)) (node (lf 5704818693) (lf 67076786634802) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 2617434119) (lf 5436399685) (lf 8523833435) (lf 2617434119)) (node (lf 103914386186389) (lf 50583239802948) (lf 3244331) (lf 103914386186389)) (node (lf 3288702989) (lf 53332690034775) (lf 1474612) (lf 3288702989)) (node (lf 33539064504349) (lf 8121032807) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 7674638256168252850316) (lf 6241787981) (lf 69827176546366) (lf 7674638256168252850316)) (node (lf 1297089473536073744) (lf 8191327264458147414166) (lf 3342667) (lf 1297089473536073744)) (node (lf 1450033) (lf 140202699579599) (lf 126455112319016) (lf 1450033)) (node (lf 35738356211759) (lf 1117020816129425576) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 10182981046450943836164) (lf 7449731143) (lf 3293443) (lf 10182981046450943836164)) (node (lf 55528088969221) (lf 1794139) (lf 3342691) (lf 55528088969221)) (node (lf 29140480991253) (lf 1013431976446263456) (lf 139650191573046) (lf 29140480991253)) (node (lf 35738289143840) (lf 16040960177) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 14563844233) (lf 15101206733) (lf 3244315) (lf 14563844233)) (node (lf 26940786663461) (lf 51132995575837) (lf 98965710602256) (lf 26940786663461)) (node (lf 34088551858198) (lf 56631493189671) (lf 34088551858198) (lf 34088551858198)) (node (lf 125908377247941) (lf 16779231442) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 2751537159) (lf 57179302821896) (lf 2089211) (lf 2751537159)) (node (lf 855771900466610318) (lf 121510599237829) (lf 3178813) (lf 855771900466610318)) (node (lf 7315234853) (lf 69825498701903) (lf 1753174) (lf 7315234853)) (node (lf 33538661785629) (lf 66527500738601) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 1812127763) (lf 6241755149) (lf 1148555360443678942) (lf 1812127763)) (node (lf 1581217) (lf 9076798001593970114710) (lf 3195229) (lf 1581217)) (node (lf 26941055115281) (lf 1843297) (lf 105565196386356) (lf 26941055115281)) (node (lf 69823216672815) (lf 1941709) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 117110136348821) (lf 16040730831) (lf 3178761) (lf 117110136348821)) (node (lf 10773348927599370608644) (lf 6376087635) (lf 3211631) (lf 10773348927599370608644)) (node (lf 29140413874196) (lf 1876069) (lf 125357211287616) (lf 29140413874196)) (node (lf 106115624304800) (lf 130857723101360) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 118757994446984) (lf 5839167571) (lf 3178789) (lf 118757994446984)) (node (lf 468396903785332744) (lf 15101305051) (lf 139647641436176) (lf 468396903785332744)) (node (lf 16510337207) (lf 468430992672604198) (lf 16510337207) (lf 16510337207)) (node (lf 1630279) (lf 16712130743) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab22b8c2050559 0xaba2b9c20b0636 0xf9421c457584fe 0x15e610282b28aef) (w 0x4440df80e102e9 0x114c23f849701ba 0x1c22484510896 0xa841de81fa8af7)) (q (w 0x15f61458421084e 0xaba2bfc3e702ed 0x107c213458187da 0x161613f82988b07) (w 0x161e03784030571 0xade15b83f30579 0x151215ec4e30919 0xfc4213448d877a))) (q (q (w 0x162e1ad837a8b13 0xab22c6c41f0855 0xef42c1458f84fe 0x164e29d85350b23) (w 0x16322cac4eb095d 0x7240be45978356 0xb8c0c780848b33 0x63e1f28434810b)) (q (w 0x10e2171c41f0851 0x11b4034459b8372 0x27e05c809e8b3b 0x142e282805d0a15) (w 0x4b6098812d02e9 0x57a2cfc14503c9 0xcec15b45a18296 0x14f402e854e8b47)))) (q (q (q (w 0x16961de842c8a9f 0x12d222cc45908e1 0x444114849b099a 0x169e1ff841088e3) (w 0x10aa0eec14503b9 0x117424e45a98356 0xa24151449d8222 0x16b61f583668b57)) (q (w 0x161a2d7c1af0855 0x16c2a045878676 0xa8a285c50b00b2 0x11742394541861e) (w 0xc441df842c88e7 0x16ce0d781648b63 0x16d62a180cd0a7d 0x16de06380c50ab9))) (q (q (w 0x10e22dcc3b90859 0x126c08845bb882e 0x16f61fc84108937 0x8c22dfc30b0b5d) (w 0xd6413082e5048e 0x15dc15745c186ae 0x1716037851e8b87 0x171e28c840b0305)) (q (w 0x172606281ad03c9 0x52c2e5c19b02b9 0x173e0a5815c8b9b 0x5d22e8c1b902e9) (w 0xc7415645d38362 0x8a42ca84de8bab 0x175e1f3859a8b2b 0x76a2ecc31d0ba2))))) (q (q (q (q (w 0x107c21f45db8336 0x177e27384508bbb 0x12c22f0c007092e 0x177e11480070bbe) (w 0x1c226844f0b39 0x16760a5815a889f 0x17522f1c1ed052d 0xc0c17445e584fe)) (q (w 0xf041b742e9810e 0x17a60a581748bcf 0x116a2f5c0d506cd 0xfa41b1445b88ba) (w 0x35407e445d852e 0x17be0dc85e88bdb 0xa622f8c42107ed 0x76a2f9c2f500a2))) (q (q (w 0xe841b345f5826e 0x7b42af45f781aa 0x17ee135834e8bf3 0x11462298451000d) (w 0x87a229c1ed0539 0x7b42a245fd83da 0x180624e84e48bff 0x4422f0c5e10221)) (q (w 0xf8c1b14497892e 0x12c625882288c07 0x10e2302c3bd06dd 0x1124003460787ce) (w 0xbd414c44498896 0x161617a85848897 0xaca304c2f50695 0x9fc158460b80c6)))) (q (q (q (w 0xf2c0da86008c1b 0x183e21a84390266 0x14ea23ac4e908e9 0x1612298c531063a) (w 0x7b410e458580a2 0x184e03680788c23 0xae230ac3fb081d 0xb4c20946178512)) (q (w 0x186e12d83508c33 0xd9230ec2890549 0x18860af861f87d6 0x78a311c3af081d) (w 0xb3420846258292 0x18a61f4837e8c4f 0x154a315c3a90825 0x17fc14d462d875e))) (q (q (w 0xcb41ab462f84fe 0x171e03885c68c63 0x18ce13a832906ad 0x18d614d804502c9) (w 0x5fa31bc6290561 0xd9a31cc405038a 0xef4214463b83ce 0x18fe10282b08c7b)) (q (w 0xe32320c3cf087d 0x116c0034643880e 0x1916200838688b7 0x191e1d284070715) (w 0xdf2324c0210445 0xef41b9464b86b6 0x193e0d8817c8c9b 0x814328c35b06fd)))))) (q (q (q (q (q (w 0x71420281808ca7 0x1956102860c838b 0xa8a0b6c16d0b8d 0x1b42cc4657860e) (w 0x110c1f884448b33 0x11161ff840e8887 0x1a329c3930ca5 0x1134003445788ae)) (q (w 0x1e22a8006889b 0x44222ac4930221 0x12640884493892a 0x125625682288223) (w 0x8a224cc4af0451 0x12d411444ad8966 0x8a625b8228895f 0xd72259c4d306b9))) (q (q (w 0x13541ae44b589ae 0xd76268835c896f 0x1072268c4ed0839 0x13bc20e44d389e2) (w 0x121e2748486883b 0x125222ac4e908a9 0x13a41ae449589d2 0x119e275846686bb)) (q (w 0x12fa240c4eb0901 0x13ac22644bf89d6 0x124e2758492889b 0x11a224cc4eb0931) (w 0x139c241446989ce 0x122e273848a8907 0x1a259c4e70965 0x138c088400789c6)))) (q (q (q (w 0x12b627184ac8223 0x132a25dc4cd0975 0x133422b44cb899a 0x12be26684ae88af) (w 0x11e2253c4a9094d 0x12a424844798952 0x11ae254846a8923 0x15f2252c4a90949)) (q (w 0x35431044a9845a 0x135606a8368899b 0x135e06a85ad02b5 0x138e0a7814d0bc1) (w 0x1142273c4090715 0xabc1598287040e 0x13ae0f6856c89d3 0xe1a276c39d0ad9))) (q (q (w 0x79c15344ef879e 0xe341e1843689e3 0xa042ef457d882a 0x107c22046218506) (w 0x16ee18c85ba8cb3 0x192a01fc03f0101 0xa34174408181ce 0x5da174c4210666)) (q (w 0xbb414b465b82a6 0x197e18c834a8cbb 0x1986201833b0cb1 0x128a331c2eb0b71) (w 0x19960d284a38222 0x5e2177c2ef0cbd 0x5441f7465f81ca 0x49c094843a8ccf))))) (q (q (q (q (w 0x125426c83ba8cd3 0x19b608c82390cd7 0xda2337c1190cd5 0x4641dd4671801e) (w 0x19d61e785dc8ce7 0xdfa0e4c1c90cb1 0x641bf465987d6 0x4a4092864a8cef)) (q (w 0x19ee1ad83648cf3 0xa6414e81f30c41 0x95412c837a8cfb 0x19de00b86768cff) (w 0x19ca340c00f06cd 0x35c33846838472 0x1a1613684b08ce3 0x1a1e11d823d06d1))) (q (q (w 0x1372039c0730309 0x10e2344c673093a 0xd8a345c1b50832 0xd6c33b468d847a) (w 0x1a461dc84268d1f 0xc7c1a682530869 0x1a5600680fe8d27 0x117234bc3cf088d)) (q (w 0xf2a11cc2350472 0x106421b445d89c2 0x1a6e27283ca8d33 0x1a7609c813d0935) (w 0x163234fc1bb03b1 0x1a2c23846a1835e 0x175e2eb81768d47 0xe54040825706fd)))) (q (q (q (w 0x12ba352c0e706b6 0xd3a353c31f0632 0xa0432e46a985d6 0x175e0dc85d68cbb) (w 0x160a2f8c5f10461 0xd32355c3bf061a 0x3ac0ba46ad8cfe 0x93c1bd46af836e)) (q (w 0xf32356c6ad04a6 0xeac27746b189be 0x1ace131821489df 0xb2c2084385870a) (w 0xebc29a46b587fa 0xa601480368d6f 0x28201bc0af0c11 0xc5421c4609805e))) (q (q (w 0xa3e14783f68d73 0x109a35dc2d30b4d 0xb4c20846bd877a 0x16f616985bc8d7f) (w 0x64c0f283db0851 0xae413082148d83 0xff420846c38576 0x1b1e1cb85368d8b)) (q (w 0x103a314c6290ae1 0x1b2e1fd86c98752 0x179221fc3d3087d 0x9fc2b846cd840a) (w 0x1b461fc86228d9f 0x16261de85890c45 0xa62369c1ed06cd 0xd4a16fc2d905be))))))) (q (q (q (q (q (q (w 0x9ec1aa46d58182 0x1a5e200869684f7 0x199a320c4010c81 0xb142c346678312) (w 0xca430d46d78512 0x172e02885ca8c37 0x1f236cc1450b91 0xcf422146db817e)) (q (w 0x7410f46dd87a2 0x1b860dc81d48dbf 0x1f20efc0bf03bd 0xae2371c2d3019a) (w 0x1e2161c3fd0586 0x75a372c0bd004a 0x91c15246e78372 0x7e41b842a38546))) (q (q (w 0x39c2ec42a58bce 0x179e1c7840e8bb3 0xa24162805b0a81 0xb8c1eb81e08a83) (w 0xcbc1aa41e18886 0x1ba60a283e087af 0x104a375c0ab03b5 0x6e40bb46ed876a)) (q (w 0x1bc60d785a48ddf 0x16ae02e82c50b55 0x1a42379c28d0571 0x59a348c36305d6) (w 0x102c30b46f580ba 0x72620281c88c2f 0x1bde13984bb091d 0x5e40d9803b0bc1)))) (q (q (q (w 0x84a37cc1750d5e 0x1bee1c38389080e 0x1bf611e82d90451 0x3ba37fc1af0a11) (w 0x1c061bd837f025e 0x1c0e025805308b5 0x5722c0c58102ed 0x22405044e389c6)) (q (w 0x1c1e16a807c8e0b 0xab4384c2170691 0x1c416482b68e17 0xe9e1d384e68e1b) (w 0x120c033865f01b9 0x139e24d849708ae 0x19c0bc801b0561 0x1c46257841c8e1f))) (q (q (w 0xaba389c31d0ae9 0xefc171418f831e 0x1c5e1da840e8e2b 0x1c6622383f5057d) (w 0x1bea38dc3f9081d 0xf3212dc38904b6 0x98c10946fb8b2a 0x64c2dc471d870e)) (q (w 0x1c7e185842a8b73 0xd62390c2d10825 0x105c1f7425d84ba 0x1c9611b82fa8e47) (w 0x1a4c12783e50ba9 0x1c9e204817e8d27 0x16c2331c1930cc5 0x741114729835a))))) (q (q (q (q (w 0xb0e14482c28e57 0x1b22396c05d0a39 0xe4432846c98802 0x1cbe1c8868e8ca3) (w 0x12a2277c40109dd 0xe4433d44a98602 0x15f61f8857c8cf7 0x8e2040c3950101)) (q (w 0x3542d04239846e 0xbb417982288e63 0x17ae1ad85ea8e67 0x16ca378c30b0de1) (w 0xe8c363405f80be 0x178c33184d48d8f 0x1cd61ce866389ae 0x61c01d86770bc1))) (q (q (w 0x3f40af815b024e 0x39c0a585e902f2 0x3f408a815a8bc3 0x1786073814b0bc2) (w 0x52c2f0800902bd 0x13841e645e181fe 0x1ce625a83ee8e6f 0x58a39dc27f0bc5)) (q (w 0x1ad42ad473d835e 0x1564175873f8e76 0xdea3a0c3af0abe 0x80c20f8563078a) (w 0x3441dc866b084e 0xbdc1ad836706c6 0x17e43a0873f05e2 0xe3c39e85090ab2)))) (q (q (q (w 0xea42b083b50a5e 0x10b239fc3af0abe 0x39c32947418492 0x1cfe37a873e8e87) (w 0x158c2ae86cd0ab1 0xfe416982d10ac2 0x103c209855b07f6 0x1cca2acc73f0d6a)) (q (w 0x156e2f1829b0e06 0xdea39fc3b50889 0x1d1e1ad8745840a 0xab410e827d09e1) (w 0x1a5e20f86968e93 0xc923a5c39f0a75 0xafa3a6c499098e 0x2223a7c403051a))) (q (q (w 0x29e05280a70172 0x1d46032815302f1 0x1d4e224846500a9 0x8042c782510441) (w 0x1d5e08980de8eab 0x58a3acc1450209 0x47c1dd475b8356 0x47e1f4836706c6)) (q (w 0x1d4a12ec25d06a5 0x1aa3aec06500ce 0x1ae0bb8175002e 0x1d7e20b83210869) (w 0x11c23b0c57f086d 0xd2a3b1c3210646 0x15aa3b2c34d046e 0x130a3b3c3ad0766)))))) (q (q (q (q (q (w 0x1dae3928769895a 0x3ba3b6c0250209 0x1042077c4970916 0xb6c38842c7858e) (w 0x15ba388c3ef0cfa 0x1a723b7c3f907f6 0x1dc60eb81db0366 0x1dce13682010439)) (q (w 0xd623a0c2470e81 0x2223bac0cd0592 0x1c430b42e785ce 0xa6c0ac83688c2f) (w 0xab23bbc1ed073a 0x1dee19187798402 0x81410387030969 0x1dfe06c815a8efb))) (q (q (w 0x12c23c0c03b0ea5 0xf2a3c1c31b062e 0x9141a841298252 0x7a42ef42458496) (w 0x57c1f585f68497 0x17de02285a086a3 0xa6a3c2c3a5070d 0x39c0ba478783da)) (q (w 0x1e2e07381008f13 0x17b23c4c14b0f11 0x127434d45ed81ce 0x6140ff860a8f1b) (w 0x182e03282ae830b 0xa9a3c7c60702e9 0xaac0bd463b8c76 0xd923c9c6510f23)))) (q (q (q (w 0x15c23cac11b0242 0xe542f647978aee 0x39c32c85d08bdb 0x1e660f685ea8cb3) (w 0x18da314c2050c51 0x15da31bc20d00ce 0x113a327c0630c9e 0x1e443c7479b8096)) (q (w 0x1e4607381b90cb2 0xa5a3cec0d502b5 0x16c03e479f84fe 0xc7c1e284348f43) (w 0x35c0fa83668f47 0x3a410686508f4b 0x7ac346834e81d3 0x7ac10e47a784de))) (q (q (w 0x20e0c580828f53 0x62e0dd81b50935 0x18320dac5950251 0x7bc22d45958e5e) (w 0x40c067818a8f57 0x1eb60a0802103aa 0x56a3d7c2570451 0x7b426b47b18226)) (q (w 0x1ed607686368f67 0xdf6095813306f9 0x1ede035800708dd 0xd4606a81ed06a1) (w 0x178606a835b0bc1 0x17ca062c0c50f41 0xd9a3d0c5cb07da 0x178c22983e902b2))))) (q (q (q (q (w 0x76c0ce818a88a7 0xab400c8780833b 0x40a3dcc27f0aea 0x72206bc00901ae) (w 0x23c0ea47bb865e 0x1a3414b408f83b2 0x95c1e6468d83e6 0x19ec07b864b0ca2)) (q (w 0x19e426e84e50ce6 0x192e16d83ee81ef 0xbe2106c20d0b29 0xbe22cac4ad0986) (w 0xcbc13d4651844e 0x1a6609486988cf3 0x1ef624b818b0646 0x13862708699092d))) (q (q (w 0x177a34cc1f3052d 0x1bfa3dfc0e70ea2 0x16342b146ff8356 0x40c09280f28f83) (w 0x6c07f47c381fe 0x1a5e0e386968f8b 0x1bc62b686f10ad1 0x37c080810d01e5)) (q (w 0xd3a3e3c7c30eae 0x107c2894235846a 0x6be2d286bd035e 0x1f1a3e4c41d07dd) (w 0x113422b8489090a 0x1f360f482288f97 0x9fc15882550642 0x1bc637885128f9f)))) (q (q (q (w 0x4023e8c5970aad 0x7823e9c0ff0eae 0x143c2b680bb038e 0x4cc0e040bb8356) (w 0x1024202856e8383 0x6740ec41e18306 0x150c3dd854a833b 0x128c0d147d58a7a)) (q (w 0x4841dd44a3822a 0x13da3ecc1610faf 0x3640b047db84f6 0xb6c3d747dd8332) (w 0x115c0c584390876 0x1f7e0f085068f5f 0x6a602c81a902d5 0x1f1a3f0c27f0f0d))) (q (q (w 0x1254258847f0916 0xfbc0b887d28fc7 0x11fc24887c68fcb 0x1f8a1aec35d096a) (w 0x1041ae83ef05b6 0xb6c3f240418f96 0x115c11484b5090a 0x814020806508b6)) (q (w 0x8ec13f82010432 0x16442a240418032 0x1164034435d8a96 0x1023f2c48f0fc7) (w 0x9fc156857503de 0x7bc10085de8083 0xa64020829a8fcf 0x16a2020c7e104fe)))))))) (q (q (q (q (q (q (q (w 0x16a63e8818307e2 0x16a42a581c50a79 0x3340d581e4838b 0x16a42cb85688b53) (w 0x1ebe22d87ae8fa3 0x11c23f4c73d0a11 0x144a071c20b01c6 0x16bc3ef47eb8e7a)) (q (w 0x1f0637f87c08fbf 0x14fa3f6c18907dd 0x16bc28747ef8fd2 0x144a2d7c41f0b22) (w 0x6a63f481a90b2e 0x13c17882f70bbd 0x1a523f8c2010fd3 0x13c22746958012))) (q (q (w 0x2400681028fe7 0x4f430081288feb 0x4bc3f487b90fea 0x6e421d878f04ae) (w 0xab400c803b0f22 0x4a6345857504fe 0x1fd4300c7e30d39 0x1f8e22780190076)) (q (w 0xec28d868b0252 0x9fc15680190082 0x1fa437f47f78aea 0x158c175858d0402) (w 0x9fc15680190076 0x16fc28346ff8aea 0x144a2dfc41f0aa2 0x30433c47f98b66)))) (q (q (q (w 0x1fe4350850d09e6 0x1ee4279c7f50282 0x1fc233cc2eb008a 0x9fc15680190076) (w 0x1fdc37f86790aea 0x3dc3ef46798082 0x18c03484730b5e 0x6401d87eb083e)) (q (w 0x11ce0d5863481ef 0x19e4020829504fe 0x6422745af82aa 0xa5a3efc2ad0c6b) (w 0x1fc613f82ad0432 0x7a41f784170fcd 0x3fc0738171096a 0x116c14b81ed0eae))) (q (q (w 0xab400c8457090a 0x1d5e3f8857504fe 0x89c20b83cb0879 0xa5c01d87e68fef) (w 0x9fc15680190b5e 0x7a40aa80410aea 0x1e2c07081730fee 0x13943f887570202)) (q (w 0xab400c87df08b6 0xec2d78297001e 0x9fc0aa80410aea 0x15d413f87de8b5f) (w 0x4ee09d84968eaf 0x16a62d480bf0e0d 0x1f9c07081730fed 0x7b40f482050fa6))))) (q (q (q (q (w 0x115c242845b09ca 0x15d413f82ad0032 0x1e2e03c801d0e0f 0x1f7e067819902c1) (w 0x58408181cf0c0d 0x1fc6005801102be 0x1eba3cdc0530f35 0xa6c3ef823b0fe2)) (q (w 0x1a740cc86e08f5f 0x1fc62288457092e 0x1a2c01d80190fc5 0x304007878a8fc7) (w 0xec3f18129052e 0x1042a1853f008a 0x9fc15680630b5e 0x4540b041298aea))) (q (q (w 0x105c114478b819e 0x1f8e21d843904ae 0x1f8a3fcc5a50abd 0x73e09c81cf093a) (w 0x10ec20b82570b29 0x3cc08047fb8872 0x125c2458219040a 0x172c0e787fb0376)) (q (w 0x33c0c987f90d16 0x53c0af815d01aa 0x15d415680190eae 0xa6414d823b05d6) (w 0x6f43fb41cf84fe 0x8142bd87e7021e 0x116c06a80cf09ca 0x640a580650b42)))) (q (q (q (w 0xa6c11d8575055a 0x73c3fbc27f0532 0x157c0c985a4839f 0x34c0fa87af02c2) (w 0xa6c17581cf0006 0x9fc15680190532 0x1df439141cf8aea 0x9fc0f681e90fce)) (q (w 0x1a0c08147f98096 0xfbc3be80d506d2 0x88c11b82f905b6 0x1e400e87f9052e) (w 0x11413f85090b6e 0x1c0c26e84c500a2 0x17bc07087f08b6f 0x18c0a585b70d16))) (q (q (w 0x15d413f82ad0032 0x1e6c094804b00a6 0xab400c8129039e 0x1f2a094c57504fe) (w 0xf2a0e7c00f03da 0x10f407385b784ae 0x6f40a8841902ea 0x864383410f821e)) (q (w 0x145a21ec27f055a 0x1f6426645af8b5e 0x34c3fb468381aa 0x169429147078b42) (w 0x3543ecc1930f97 0x1d5c0a7815f02ba 0x1fc613f829905d6 0x34c0fa87d902c1)))))) (q (q (q (q (q (w 0xa64175829b0fe2 0x1e23ecc70704fe 0x19cc33d47f1819a 0x1fc400e87c30206) (w 0x35433184dd03e6 0xfc40c147f184fe 0x1f2c0d685070d7a 0xa5c17587cb8a46)) (q (w 0x1440ab87f90fef 0x14c22684890fe2 0x6402287030096 0x15d4031827f055a) (w 0x86410287c28ff7 0x14c3fec44d0912 0x9fc15680190096 0x1fc43fd87f70aea))) (q (q (w 0x1c0c028804500c6 0x64029844d0912 0x12c2ba827f055a 0x7b439a47f18fb2) (w 0x1fde0a587f88e6b 0x15ee0a580cf0af5 0x12d41f784150855 0x68c08a80fd01ce)) (q (w 0x43c2bd815b0326 0x1cd43fb829705d6 0x139425087f10296 0x14c025870308a2) (w 0xab400c87d900a2 0x4a40e6857504fe 0x3542bd41298b5e 0x7416a807a8af7)))) (q (q (q (w 0x4a6094852080f7 0x1f0c07182f10345 0x125c22a848b093e 0x534071c1250f16) (w 0x57c0b080ff0206 0xab400c80d30016 0xa6414d823b0aea 0xec3f942d584fe)) (q (w 0xaf42b987c2893f 0x1a4236846f0932 0x3414b865d05e6 0x127c3dc8009001e) (w 0xec13f82ad0032 0x10f414b446d8aea 0xab400c878105ea 0x11b42ba803b04fe))) (q (q (w 0x10ec12b81b4887b 0x19740b980e705e6 0x343fa80ff052e 0x11b421e8009001e) (w 0x9fc15685750082 0x61c21c41b58252 0x4bc21d443d8832 0x19a40d181010316)) (q (w 0x12bc23884a50432 0x10f417982ed0e66 0x1d5c0a7815d0402 0x17cc15680d3019e) (w 0x11b613f82990536 0x53c3d782d50ead 0x6414c846d02be 0x1e6c2ba827f055a))))) (q (q (q (q (w 0x15d413f82ad0032 0x68c08a80fc85ab 0x16da236c1b902e6 0x1e242f4843b01c2) (w 0x43c2bd815b08da 0x1c0c22884e50942 0x52c032870700a6 0x640da85f305aa)) (q (w 0x4a42ba827f055a 0x79c3268522821f 0x15943dd856c8253 0x34c22741b58aa6) (w 0x180408142d58032 0x57c0a686350016 0x4a216ac01905aa 0x1ff414d446d81aa))) (q (q (w 0x15d413f82ad0032 0x3fc0718102893f 0x5840a6849f0016 0x8ec16a846d02be) (w 0xab400c82990536 0x6d2071c57504fe 0xb5606a81e70c9a 0xbe425e82010929)) (q (w 0x12bc25b446d8476 0x1f2224fc201040a 0x15ce100849f095e 0x38c0a782d502bd) (w 0x43c020827f0536 0xb563eb84d681c7 0x16be28381ad0a99 0x143a09dc13f0275)))) (q (q (q (w 0x164209fc5650616 0x19e41ae45b78616 0x73a300c10f05d6 0x1fba0e7c2050432) (w 0x1bfc29f41c5838a 0x194611286508cbb 0xab400c879b01c5 0x1bda334c57504fe)) (q (w 0x88c3e18141046e 0x1ee4004800d0fea 0x8140e782970fd2 0x113a33cc27f0402) (w 0xab400c86f78076 0x1c1e2ba827f0dff 0x64071803b0cf1 0x19a42ba827f055a))) (q (q (w 0xa5c17581c48cf3 0x43c383804f001e 0x15d413f806301c6 0x192a071c6790cd2) (w 0x35411d87e7096e 0x52c2d082990536 0x88a0e2c20504fe 0x8dc325c5e901f2)) (q (w 0xb6c26982f90366 0x9fc06a877d07de 0x19a614a84c50296 0x3f607e80e1092d) (w 0x6dc070812d0269 0x1f9c20d84e70d3a 0x1df414b83ef03d2 0x8141e481c50cd2))))))) (q (q (q (q (q (q (w 0x139422b827f0402 0x3540a585cb08b6 0x624269412d819e 0xdca1e4c2db026b) (w 0x34c2d04669884a 0x115c0e2467980a6 0x19e409647078cf2 0x3f2096c06500ce)) (q (w 0x56c0cc81950d3a 0x115c228812d0296 0x3f603280670cf2 0x134c11b818d0c95) (w 0x131414a82db05f2 0x49c080412d80a2 0x106c27380e10bd2 0xa5c10c81e90452))) (q (q (w 0x52c13f80cf025a 0x86408141018402 0xf240d18297022a 0x9fc080815b0312) (w 0x1df41f780510296 0x406250827f0296 0x1ecc26a86870fad 0x40406a81ed0bc6)) (q (w 0x116c26e827f01fa 0x19c383867908a2 0x4c401540fd80ca 0x8643f482968203) (w 0x1fa42f1412d8206 0xb6e0e686008263 0xf262b485970a85 0x5d4250c18d07dd)))) (q (q (q (w 0x15742d485428ad3 0x2dc04280948b53 0x5cc0b881d507de 0x86410b87d30066) (w 0x43401587e9052e 0x4b406f811b023a 0x114423d847708c6 0x1f9a015c457090a)) (q (w 0x5c41f7869d0836 0xa5c10c81e90fa6 0xac24281cd0c02 0x80422b8205096e) (w 0x43c07e80410f72 0x15d40328067055a 0x252019c27f01c6 0x4ec08a8117016e))) (q (q (w 0xfbc042841b092e 0x1f9c3e980e102e2 0x1fa414b821903d2 0x81425b802b0066) (w 0x3f402087b90402 0x11dc087827f055a 0x115c242845108f6 0x38c2ba806700ca)) (q (w 0x9fc10081308057 0x19c03287b90056 0x9fc15680fd0082 0xae08780e30aea) (w 0xac00782db052d 0x15d415680fd0082 0xce13f80e3021e 0x2fc3e883d70a95))))) (q (q (q (q (w 0x1034019865d0b52 0x11403182a90522 0xa5c17587f5026e 0x3f4020802b001e) (w 0x38c0878575055a 0x3c111826b04fe 0x3f4020802b0012 0x38c2ba810f055a)) (q (w 0x5040d3403384fe 0x129425d819104e6 0x19b426e84db05ba 0x88c08c83bb0d12) (w 0xf8c13f82970402 0xcc3d286710d0e 0xa5c070817302e2 0x343fa804f01fe))) (q (q (w 0x1040158009001e 0x38c2ba82ad01fa 0xa5a015c10f04fe 0x1fb40ae40338e12) (w 0x127c3f3814f0ae6 0x1c0c14d808584fe 0x9fc17682f30e66 0x6401980958402)) (q (w 0x43c13f8575055a 0x6243b840338056 0x127c257834707de 0x5c410082230ae6) (w 0x3fc156835d01ee 0x1ee4004800d0206 0xbac087827f0aea 0xac17a82f305da)))) (q (q (q (w 0x2de0198041052a 0x9fc1ae84730a35 0x2dc0198041052a 0xa5a019c10f05d6) (w 0xac05bc27f0e16 0x137434140338066 0xbcc0fa814f08b6 0x35414c829b02be)) (q (w 0xa5416a84d481bf 0x37c38184dd05e6 0x9fc15685750032 0xcc13f802b0bc6) (w 0x69c0e9834c81bf 0x3cc0b9803f0322 0x137423a8487094a 0x19cc344824f09b2))) (q (q (w 0x46409280190cde 0x3fc1f583e306b6 0x3406b87a50ce2 0xbcc17a87b90012) (w 0x104019802b05da 0x9fc156857501be 0xae13f80330bc6 0x212019c14d0d39)) (q (w 0x7242a9403f840e 0xbac18a80418b22 0x37e0098220810b 0x38e0f482070fcd) (w 0xac2079c1e70c99 0x4a414b40f781c6 0xac042c27f010a 0x543e240fd8a52)))))) (q (q (q (q (q (w 0x9fc0f686628207 0x5c00980fe821b 0x3f2081c1030562 0xcc0ea40fd821a) (w 0x130c17c819b0b96 0x8ec25784ad0316 0xce14c829b0fbe 0x8840ac87ad04e5)) (q (w 0x12e4071801f0206 0x8a425784990e06 0x43e0f4804b04fe 0x1924060827b09e9) (w 0xa5c175802b062a 0x1ec111411784fe 0x1544286806d0172 0xaa4148840d022e))) (q (q (w 0x43c14b8595046e 0xc8c0198051008a 0x3f4015831d0642 0x214294403384fe) (w 0x216094829a80f7 0x16bc28d806d0f95 0x4fa07ec5230b4a 0x79c02880fd0c9a)) (q (w 0x9fc07e82eb052e 0x1ec18e808500a2 0xac019810d04fe 0xac403284488067) (w 0x8ec17c846d097a 0x10e032804280f7 0xfbc12c8381096d 0x13440e2822901c2)))) (q (q (q (w 0x115c22d857b09ce 0x65c0468043000e 0x57416f870f0cf2 0xa6414d823b0296) (w 0x2162d080cf04fe 0xfc07ec0650561 0x1ec18e878308a2 0xa6c16f823b010a)) (q (w 0x52c38786790532 0x4cc1e6403f84fe 0x12dc07387890702 0x89c17083ef0efa) (w 0x1ee272827f0296 0x12d41f7818d09a5 0x2160a585e90702 0x12d40ad813507dd))) (q (q (w 0x88404280e701f2 0xc9412a825104b2 0x1ec042c4cf0296 0x9fc02584570e06) (w 0x1e24219838080f7 0xc8c3e6410d81ce 0x1c0c03d810f8642 0x1c0c13f808480f7)) (q (w 0x39c2188738810b 0x87208bc17902ee 0x8dc04281170556 0x1ec14b82d905f2) (w 0xfc38184c500a2 0x52c38786790056 0xa5a03dc03304fe 0xc6c3c1873303d2))))) (q (q (q (q (w 0x12c381845100f6 0x1c3c33c802b007e 0xfe019827f0296 0x178c34382d905f1) (w 0x131402880d504fe 0x1ccc34c407b8e06 0x114403d831b0f06 0x3542d0804b0e06)) (q (w 0x52c33c870f007e 0xce015827f0066 0x95412880df0561 0x10041e78784807f) (w 0x95403482b080f7 0x1c0c003822908de 0x1e025805304fe 0x216103801f043d))) (q (q (w 0x87206fc0e70701 0x8643e3411d84a2 0x14a2092c2b10c7e 0xbac0da81298b22) (w 0x15142468372825b 0x13ec0a086ea8263 0x3040b1827b0326 0xbac09880f30aca)) (q (w 0x2ac0ce413183ce 0x4c42ca41358282 0xc8c01983150476 0xac16f812d0056) (w 0x4b613f82990536 0x7c3e980170561 0xfc2578485040e 0xfc40c040018002)))) (q (q (q (w 0x109c0e1806d003f 0xfe29e848d0a7e 0xfc3ad80f30abd 0x9fc14d829905d6) (w 0x1faa01fc033025a 0xbd41ae80f38082 0xc5413f829905d6 0xcc015803f063a)) (q (w 0x12142478124807f 0x73c15841258076 0x4b6007827f089e 0x4c620f86690c79) (w 0x1f5409dc04502cd 0x12bc092812c827f 0x9fc00781e90002 0x4b632484f6824b))) (q (q (w 0xbac1aa827b04d6 0xc5413f8125052e 0xc8c19085430182 0x1243f4413f827e) (w 0xac09d813e82b3 0x14f209fc03f0066 0xc540c0c54b0392 0xc6c0924189863a)) (q (w 0xbd40794125862e 0x9fc092829705d6 0x4fc0c4831d062a 0xfe019802b007e) (w 0x3ce25781350fb5 0x148a092c43107dd 0xdb209ac41f0d7a 0x15bc1de813f874a))))))))) (q (q (q (q (q (q (q (q (w 0x96406f81350ada 0x196a0c4c74d04aa 0x165c28d418d80ca 0x54c092818c8323) (w 0x9fc25b87ab024b 0x4400580fe82a7 0x54a0cec75108b6 0x12bc114819d01ce)) (q (w 0x624191827f0002 0x8ec0f382eb05be 0x54e13f82990536 0x1f4a0c4c0090445) (w 0x19c07282b1002a 0x145a00ac481089a 0x174c22141a78066 0x37c1bf83c307d6))) (q (q (w 0xdcc29141b581ce 0x11409a8169084a 0xfc0a9852903ce 0x5a60d3802b0066) (w 0x4d43a682f70de1 0x71616c82eb04aa 0x131c00a804f09e5 0xb641758045064a)) (q (w 0xa5c0e282b10076 0x71408e815304fe 0xfc13f8169052e 0x13e0d3802b0066) (w 0x1f3c0bd80e508b5 0x1ef208ec1b9031a 0x115c0478139027a 0x474033875d08a2)))) (q (q (q (w 0x9fc007801509be 0x563c881b9031a 0x137c3fa813d0925 0x3840ac83cb0ea6) (w 0x5ec3b0815101ca 0x75a047c1b902ee 0x75a048c0930122 0x444332847d0166)) (q (w 0x138425983ef0832 0x4e409e814102e2 0x2400687f501fe 0xa5c04780910eba) (w 0x6e40c68791002a 0x13c0a9827f0646 0x560158033007e 0x14a4291807b0a49))) (q (q (w 0x13e13f82ab0c7e 0x149403dc4010ce9 0xc5402781b50127 0x123409f404f8a52) (w 0x12ba059c5450a8e 0x38c09284b703d2 0x13c191832104fe 0xac027803e81ff)) (q (w 0x44611b8188809f 0xec3f485950eba 0x8dc10e411d80ce 0x54c08e82b0824b) (w 0x13c19183210066 0x9fc01f82970056 0x16540888752823b 0xc84088c08502b2))))) (q (q (q (q (w 0x9fc14b804f0646 0xac019803f02a6 0x3ec07c8122827b 0x129424e81a10446) (w 0x6f411f823d046e 0x6342ca811701c2 0x4f4024803d0ea2 0xc840198153002a)) (q (w 0xfc14b804f0646 0xac08e82ab04fe 0x3c01d824a802b 0x5407f82b100ce) (w 0xcc01f815304fe 0xac02783230642 0x674087804e802b 0xac00a80e70c6e))) (q (q (w 0x5643a940fb807e 0x18dc07d82970d2a 0xc8c00a80e70ea2 0xac13f8153009e) (w 0x15a200ac03f0066 0xc6c125404f82a2 0x3c0158015062e 0x3ec03380f681f7)) (q (w 0x5418b803f04fe 0x1a5c2a340f78056 0x15ca07dc53f0a96 0xac40f4849f0942) (w 0x3dc032803d031a 0xc5c18e803f04fe 0x2ea07bc02b002a 0x15205dc7c1035e)))) (q (q (q (w 0x3ea07fc7510d2a 0x3fc05dc0e70176 0xbd4179849508ca 0x9fc07b829705d6) (w 0xc6c01f83150066 0xac00a8317063a 0x1ccc05d819c821f 0xbac17a82f30002)) (q (w 0x9fc08782990536 0xc6c01f83150066 0xac00a8317063a 0x2bc11a82288177) (w 0x43e007875308b6 0x10740ec816f07dd 0x3fc08bc6670d3a 0x12bc23584b70ee2))) (q (q (w 0xbd41a182f30e66 0xcc13f80f7052e 0xc7405d83170636 0x3de015803f002a) (w 0x12dc3b881170339 0xbcc39984af0002 0x3dc14c829b0686 0xc6c01f803304fe)) (q (w 0x2ec0158317063a 0x86c3e94001802a 0x2bc23f8297069e 0x1a543a9844905ea) (w 0xbcc0ce822881ef 0x18dc07b82990536 0x2ec00080e70ea2 0xfc00a831b062e)))))) (q (q (q (q (q (w 0x6019802b04fe 0x5628385990a25 0x201fc6390a31 0x1f6a05dc27f0bc6) (w 0x7b400040f78b6a 0x13c0e08792822f 0x13e1ad808101ce 0x5ec06881bf0ec5)) (q (w 0x1c3c072810302a2 0xf242ae408180ce 0x17e43ad85fe81a3 0x70c0be40e586be) (w 0x4763ad853d00da 0x47429f813b0535 0x4019827f01ca 0x13c0d480fa81cb))) (q (q (w 0xc7417a8733094e 0xc54019827f0636 0x39401580bb05d6 0x56414d404f8002) (w 0x17fc32480f681f7 0x3343ad835504d6 0x41af802b062a 0x2ec175804f01a2)) (q (w 0x1e943df40d18066 0xd6c35280e90d1a 0x158a07bc00104fe 0xcc068853f0322) (w 0x562068c0bb05d6 0x3e434340818102 0x4440ac87510b2a 0x17fc04282230c5e)))) (q (q (q (w 0x1d6c2a1835504d6 0xd7c18a8033017e 0x39405d82d905d6 0x344191804f0002) (w 0x2042ca40858056 0xc8c02780bb05b2 0x45c14d802b01a2 0x13e00080e504fe)) (q (w 0x13c17b85b30a11 0x14fc08b829b008a 0xcc13f80bb010a 0x1fac3508014809f) (w 0x2ec17582f50302 0xac18e83150066 0x35c33986708103 0xda409081a4810b))) (q (q (w 0x88c0c680f90366 0xa6c07f808500aa 0x129426d8771022e 0xbcc39984af08d6) (w 0x2ec17a83410686 0x9fc18d83170102 0x13c00080330056 0x5639e80148103)) (q (w 0x1d3412a82510c21 0xb642ab85bf05ee 0x162c03181e0810b 0x34612a82590562) (w 0xb6400a82f70e99 0x413f808501a2 0x1f5401580810176 0x1e200ac0810066))))) (q (q (q (q (w 0x4ec3c340858e56 0x4b2068c00104fe 0x16540f9823904f6 0x3ca06bc54305d6) (w 0x150c06080d705ee 0xb6400a832301a2 0xc5401980bb05d6 0x20402780010056)) (q (w 0x17742008524802b 0x109c060835507aa 0x14843f580d1883e 0xbac16c80f70102) (w 0xac18a80150176 0x944275821c81af 0x35c17b874d04aa 0xd7c040852101a2))) (q (q (w 0x2ec17582d901ee 0xac18a8001002a 0x152c03d854681a3 0x2ec16c80f701a2) (w 0x5401583150066 0x1d74006868680f7 0xa6c04780910b2a 0x1e440c68117052e)) (q (w 0x1ec19083230372 0x9fc0278081002a 0x600080330056 0x1c0c00ac14b0e1d) (w 0xce1d883708057 0x77a027c0010a29 0x1ee28081ad038e 0x9fc3ad85170be6)))) (q (q (q (w 0x6b4185858c8103 0x145c02885210a02 0x9fc040875b0532 0xaa040c51b0a52) (w 0x19dc380402b84fe 0x1e400e8754811f 0xac403180c10123 0x3c205dc27f04aa)) (q (w 0x5e40db80d186ee 0x126a06bc2ab02ee 0x1f22072c1950332 0x63415880d70366) (w 0x1543ae8005007a 0x9fc09d8298800b 0x122c015800480ab 0x1e0c257822908d2))) (q (q (w 0x7a418b831b04fe 0x3c000808b01af 0x146413f8299052e 0xac2ff408b8102) (w 0xa6414b81f30452 0xc5c18d827f00aa 0x15143d0850e81e7 0x15428c808b01e6)) (q (w 0x19c31f40f38102 0x1414024810f0166 0x35a024c1e704fe 0xd7c04580490f42) (w 0xc6c18b851901e6 0xa6414b800f0002 0x12613f808100aa 0x145a040c73b0a45))))))) (q (q (q (q (q (q (w 0x304286405580aa 0x16dc281408b8172 0x14401980010a66 0x79c024808100aa) (w 0x14a413f8299052e 0x12629483150392 0x1562cb86a10a11 0xbd417586a10a01)) (q (w 0x62400240818092 0x119c15e80550536 0x8ec26384c90996 0x9fc3a68325046e) (w 0x12416c82eb0002 0x242002c0810a32 0x1834031808b00b2 0x204002850104aa))) (q (q (w 0x1dc1ec810a800b 0x107c213835506a6 0x148406085150176 0x400282f70e9a) (w 0x12416c82eb062a 0x1628b85990102 0x11440c680830085 0xac0af829b0022)) (q (w 0x11e413f80150296 0x834320855480ab 0x724040c41f0082 0x15417583150e06) (w 0xc6c39982f30962 0x12416c800505ea 0xd6c0ca87108107 0x19040a7855502ba)))) (q (q (q (w 0xa6c02081f508a2 0xbac18a827f083e 0x15403d854d0106 0xc6c39982f30962) (w 0x1402482d905ea 0x15417583150102 0xc6c39982f30962 0x12416c800505ea)) (q (w 0xa6a020c3150392 0xc9411d84cf0e06 0x130203dc2d90e9a 0x1ec32884c500aa) (w 0x1ee13f801505b2 0x1462020c0410a41 0x1462040c0410f76 0x3441f740838b32))) (q (q (w 0xcfc03d80488123 0x10600280810082 0x11fc1f7836101b9 0x10c22d844909a6) (w 0x440cb808d033e 0x1442d0815d0536 0x20400a814b0082 0xb64000827f000a)) (q (w 0x252002c5290092 0x254100855b03da 0x1a8428b401184fe 0x2dc17582f50a02) (w 0x643cd4041800a 0x440204043855a 0x15d41568019016e 0x3ea008c00504fe))))) (q (q (q (q (w 0xbc413f820101c6 0x12617585e28083 0x1dfa008c0110a41 0xcbc320407b8332) (w 0xab420f82050a4a 0x14a4002801104fe 0x10c40df8090800b 0x3c2008c17702f2)) (q (w 0x124434d4081825e 0x2410f408d81e2 0x92a004c1ef0536 0x4bc046409183de) (w 0x10ec3c7825706f2 0xab400c80010372 0x256002857504fe 0x81c1588013043d))) (q (q (w 0x7b401985228167 0x11414d80b783ce 0x13e027816704fe 0x1c8a05dc1330795) (w 0x13c28b40d1896a 0x88c00e8612809f 0x144003808b046e 0x9fc059829b008a)) (q (w 0x14190831d009e 0x1e13f82970a32 0x1a059c27506a9 0x1e0008515016e) (w 0x9fc2ba80430535 0x1492021c007009e 0x7b41028523074e 0x9fc15681ff0086)))) (q (q (q (w 0x428a8519000e 0x12d43bb877e800f 0x6f424986fd07de 0x1224248812b0862) (w 0x814008817902ee 0xc8c0a5827f0556 0x24409282288023 0xac4004806508b6)) (q (w 0x9fc00a80010022 0xc8c190804f000e 0x6fc1e54009800a 0x13942ca87e30ebe) (w 0x17a4040843a8023 0xd408a87b08087 0x6fc0de8101092e 0x8fc11180230086))) (q (q (w 0x122405a8011046e 0x1134231847b08be 0x14c01584510892 0x2540a580010536) (w 0x10400282050ef6 0x19413f80150b1e 0x6003804f0aea 0x7b4048845b01a1)) (q (w 0x814000801183de 0x540a580050ef6 0x15d4032858f04fe 0x12c2000c007009e) (w 0x1ccc17982ed00aa 0x543bd80410002 0x1942c7800504fe 0x24003804f0aea)))))) (q (q (q (q (q (w 0xc8419180908003 0x12c00a8297000a 0x1c13f80010532 0x1fe42c74009809e) (w 0x414b82990012 0x1413f80150296 0xe2a000c007009e 0xb4c37640058e3a)) (q (w 0x150a004c549000f 0xeb430a40158bca 0xd600085268057 0x1061de83b106dd) (w 0x42a027c3f90e2d 0x59c1da841300ee 0x10dc1e1838680ab 0x15602a80348103))) (q (q (w 0xa9204ac5d50ac9 0x15400440b58766 0xac2a340098002 0x42a4831d0d9e) (w 0x2602a80090a86 0x1524004804f0a95 0xa5a004c0550002 0xc8c15640558d22)) (q (w 0x1c2a840b78416 0x59206bc73f01a3 0x15640d5859f00ea 0x55c1b340758dda) (w 0x1bba078c3ef0536 0xf0c1c440f38296 0x3ee048829a81ef 0x159a07fc3b3081d)))) (q (q (q (w 0x1b7c03f4101800e 0x8140f682d3019a 0x1592087c65500c6 0x7fc07b41118c32) (w 0x57c0cc80dc81ef 0x2dc021411782ba 0x9fc3cf87330087 0x122438181b901ea)) (q (w 0x14c3898067089a 0x8a205bc0090096 0x2407a827f0086 0x10e05b81f30b76) (w 0x10a05bc48108c1 0x115c24787030372 0x10e004804b00a6 0xac20982d30acd))) (q (q (w 0x1cfc07980d0823b 0x486169852081a3 0x144022808b00fa 0xc74068808b80c6) (w 0x15d2068c0350012 0x34400480350116 0xed422285548117 0xdb2091c02b0d9e)) (q (w 0x16241de831103f2 0x1b342b587670a22 0x48c38980670086 0x14401a82910056) (w 0x10e04580d10012 0x3cc033806501f5 0x2413f83230642 0xed408e408b8086))))) (q (q (q (q (w 0xd406b808b0d9e 0xac020856a8117 0xd402187e10d9a 0x105402a40438116) (w 0x9fc0f6835b01e2 0x22e3b7871680ab 0xd402780430a51 0x157c36c850e8087)) (q (w 0x3461fc8528809f 0x15429140d781fe 0x2436680d701e3 0x148206bc02b0a4a) (w 0x2407883b30c32 0x35c015810101ae 0x34e069857a81af 0x14cc30c810f0d6d))) (q (q (w 0x3ce08682ac81e3 0x10ac1f881210821 0x57414c819305d6 0x1b3407980f081f7) (w 0x3c606b827f040a 0x3ce0a5827f01f5 0xfec28881ad0e3d 0x159a07dc6bf07e2)) (q (w 0x3cc02880fb0d96 0xbb407182ac81e7 0xc7403282990536 0x19618e857504fe) (w 0x1de43998011052d 0x12c18e814b04fe 0x1942ba80670e06 0x4607880f3063a)))) (q (q (q (w 0x146a032c3b909a9 0xffc2aa40118022 0x1492071c40f0c2a 0x38e00880e30752) (w 0x15aa078c2710c91 0x38a079c3a9075e 0x18b430c40fb8d9a 0x3fe29685510f32)) (q (w 0x103c3cc83af0ac9 0x3fc35d83ff0a66 0x4406b80e301f6 0x154311856c8023) (w 0x38e20783a90ade 0x1960f6806505c5 0x14da07dc1ad0a01 0x19407940ff8d92))) (q (q (w 0x19620780fb01fe 0xa3a079c3db0b91 0x14042c6841f0606 0x6b4311850e81f7) (w 0x38c032805501f6 0x35c02882a90522 0xb9421f406581a2 0xb8c38a858d0626)) (q (w 0x103c17180f3083e 0x188c29140d78d7e 0x344032827f0f0e 0x151a008c51b0022) (w 0x52032c3a902d6 0x1940b38015840a 0x152a032c6bf081e 0x151a032c06502d6)))))))) (q (q (q (q (q (q (q (w 0x3462a580150752 0x1afc03280e38356 0x1cec2a24065881e 0x3ee03186e281e7) (w 0xbac079835f0919 0xfc40b284290856 0x3ec31f40ff80ca 0xdba00ac27f002a)) (q (w 0x3ee1d7835f091a 0x6ac2a580150a8d 0x5603283fb01fe 0x38c207816301a1) (w 0x3ca032c40f0d7e 0x10ac175863d02c6 0x18ba032c06507e2 0x11403281ab01f6))) (q (q (w 0x35a00ac011002a 0x145a032c29107f2 0x5403280d18356 0x156429f40158022) (w 0x1332008c011002a 0x4200ac1610b72 0xfec29240658bce 0x35e03280110726)) (q (w 0xfec1c786050ad5 0xe3c302853481c7 0x1d42c2854481e7 0xe6c0798605009e) (w 0x194008838f01c6 0x1814088404f81ae 0x441c780d7009e 0x13e1d2836e8023)))) (q (q (q (w 0x4401a4065877a 0x460088526806b 0x14541cf86050a45 0x1d2c2b64075871e) (w 0x38e0a2810681af 0x19429a40f3871e 0xe8c1ce80f30d8e 0x4628d8011006a)) (q (w 0x201ac3bf07c1 0xebc30240fb873a 0x9fc3c3852281ff 0x3540f683688203) (w 0xe843d9410d8742 0x10b2087c1930a46 0x9fc08683b90092 0x3fc28b810f0a46))) (q (q (w 0x1561c980548093 0x12629380490a29 0x1d3a069c0d302b5 0xff4163410d8662) (w 0x4461628616821f 0x17aa036c06d0a31 0x4643444121872a 0x104c1b581fa8233)) (q (w 0xb341f982a10492 0x189c1f88307084e 0x4961c987468247 0x402095c6d10a45) (w 0xe3c021410181fe 0x4ee3658546825b 0x4402183930115 0x40429340438ada))))) (q (q (q (q (w 0x40605786e68117 0x22c02281670091 0x17741e882308093 0x3fc021408b87f2) (w 0x4f4096871a827b 0x25209ec0490022 0x9fc102805501fe 0x4f4024802b0a4a)) (q (w 0x4ec1c985448057 0x124015800901fe 0x22003c049000e 0x144428780098726) (w 0x1592015c31d006e 0x1cf4015811d0012 0xa4405a81550d96 0xa4438d80b50086))) (q (q (w 0xed40088049000e 0x4409686190092 0x10ea003c5270092 0x2618e85d501ee) (w 0x600380750001 0x1a008c3cf0c89 0x7fc1c5400781f6 0x148a015c4090baa)) (q (w 0x60008041000e 0x76c09b85fb07c1 0x460088528800f 0x5201bc39d0a45) (w 0x36c271401581aa 0x1472021c7dd02c2 0x1a7a024c501061e 0x7dc1b940558272)))) (q (q (q (w 0x6141c440958782 0x15dc21a81b10786 0x102418e802b07ca 0x6ec0e880428057) (w 0x65c0cf849a8087 0x36e1d5802a816b 0x2618e85770011 0x19c0bc801b0565)) (q (w 0xfc420a80808037 0x3de0fb82308103 0x63c274825708b9 0x4cc2bb40fb8566) (w 0x1bfc07d818f055e 0x15a07dc321050a 0x182a02bc44908ca 0xbbc342411d850e))) (q (q (w 0x56a096c765069a 0x6e4004413387da 0x6fc07085e88013 0x14642e6850081c3) (w 0x4ee033865e8273 0x97425482770461 0x304167830706b2 0x135c02284f0827b)) (q (w 0x40c2ef4015802a 0x3c0f580fb0ef6 0x135c0b083ed029e 0x3ee1d180d50f3a) (w 0x11e023804d08ad 0x2d2026c13d0a41 0x13428e4047808e 0x12a4118404d8002)))))) (q (q (q (q (q (w 0x146c35581c70dba 0xe341308212816b 0xf3c20f813f8c82 0x9c427e41418802) (w 0x4fe1e7813e82a3 0x163429181930029 0x8c4180828b0b22 0x1b74355851500ea)) (q (w 0xf4c0834015838e 0xc0419a85830886 0x1b7400a81450462 0x18ea00ac1c70d56) (w 0x8c20a9c27d07d2 0x1b74068858d0602 0x14a40abc1c70d56 0x8c414583f682b3))) (q (q (w 0x8bc19e808a82cb 0xfe4355841f02ca 0x148c2f685248117 0x14920b4c1370a2a) (w 0x78c0d885150f12 0x3fc05f851902d2 0x5a6168862b0b4e 0x3da0b5c2d10dd9)) (q (w 0xce35e80330842 0xee415381e709a9 0x5be215842d07ea 0x3842d0813b008d) (w 0xa142b840478296 0x7ac3ca866a82e3 0x354090879d0cf6 0x38a0bbc35b073a)))) (q (q (q (w 0x39c2f0417b876a 0xaa40a085248303 0x4bc33f8736830b 0x114409286530ae2) (w 0x5841f6803d001e 0xee417181930f3a 0x354074812106ca 0x614291842f06b6)) (q (w 0xaa40a086c70a2a 0x3a628d8157007b 0x115a090c401027d 0x53c007869d0206) (w 0x135c0b083ed029a 0x3e1cf80d50f3a 0x5c2081c1210a49 0xf3426f8499062e))) (q (q (w 0x140c05786ad0f4e 0x194c092805f01d6 0xe443a1835b0a56 0x107c1548103085e) (w 0xcf40b241038a46 0x107c28c84050392 0xf429081030d56 0x5cc2bb403d81d2)) (q (w 0x3a631485790ae2 0x14cc154853b0a62 0x1fd2081c3910302 0x10f408e80570946) (w 0x4ec18e80e1008e 0x1cc43ce85290296 0x428a839f01aa 0x5da023c04d0296))))) (q (q (q (q (w 0x4941f68285078a 0x14a418e80e18ae2 0x70c39341218a2a 0x48428d85190a4a) (w 0x148c01e80470a42 0x144c187816e808f 0x1e7402281930336 0x52c29d80d70e62)) (q (w 0x95c097878c81af 0x1a2c2bb843b0baa 0x35c18e81b90bde 0x35e0a5810300f6) (w 0x1a3c1f6807b01dd 0x4942bc8571078e 0x3be34583910ca6 0x2bc0cd800f0bb5))) (q (q (w 0xc7407080ee801f 0x1dec30740e18a52 0x16c2158153082a 0x64c0cc8501061e) (w 0x3c06a831d01f6 0x3842948515073e 0x134023803d01ae 0x1bd428b400f8a46)) (q (w 0x146a007c00f007b 0xa2023c15502ae 0xa627a8149005a 0x4c2026c30f0a01) (w 0x4a429480b5053e 0x2d600a851a80b7 0x4ec08e81bd01a5 0x5fc28c40d38296)))) (q (q (q (w 0x64c1f880d301af 0x105421c81b10b4a 0x34e02d831d0d7a 0x34c28d80d10b49) (w 0x8c4056802881a7 0xc34180830f0a02 0xd24135851b0152 0xc7406982eb0696)) (q (w 0xa6007851500b6 0x6c42968063003d 0x14dc21c859b0af2 0x105415485930a62) (w 0x15c407c8132803f 0x4dc01c405b8c52 0xd140ed80bd005a 0x13fc135801d00b6))) (q (q (w 0x814078821d043e 0x4dc1ef40398ade 0x16e1a681db04d6 0x10e42cd81b101ad) (w 0x1b1c00f8039063a 0x19432681e701ee 0x10541f8859106be 0x16940c986bd0842)) (q (w 0x2bc280401f8a2e 0x10d41e1805b0073 0x4a400f805f063a 0x1af42d284150326) (w 0x37c28c401f877a 0x14942208205080a 0x9ac1ef83c30a52 0xd3c09b81b1062a))))))) (q (q (q (q (q (w 0x64c0ed81d70696 0x9ac1c783e080b7 0x76c1a7805b026e 0x19428a804d015e) (w 0xbac1de81930846 0xb8c294404d803e 0x122026c3bd009a 0xc741a58049815e)) (q (w 0xa400f82eb009a 0x3e290800f0002 0x1ea00fc1630a2d 0x4640c580d90c3e) (w 0x66c2ed81d7024e 0x3642d6807a8053 0xbea026c2170c1e 0x1a4c1a6405b8ed2))) (q (q (w 0x15dc05d843480bf 0x23c15940bb87ca 0x23e2b8820507d2 0x1d12007c33f001d) (w 0x3ac1f482850df6 0x15ba05ec6290ae2 0xeac00840d3802a 0x35c069854681af)) (q (w 0xd343b2826d017a 0x5427f40d3801e 0x1e402b8025015a 0x173c0ad8045001a) (w 0x7940c980010296 0x56400781450152 0x6c42c0806300ce 0x1bd406980a903c6)))) (q (q (q (w 0x34e0078145023a 0x38629283ab020d 0x3c0a280d301d2 0x5600a852881a7) (w 0x3a62a980db0ad5 0x4b4245808f01c1 0x1724280814501ea 0x3431a40e1828a)) (q (w 0x5740ad82ad0076 0x6c430385770b86 0x2a40f281e30326 0x514069801501c2) (w 0x2a637a8517001e 0x2f4069c0d70a49 0xd343b2800f04da 0x15c057851a81af))) (q (q (w 0x64c2e7815b001a 0x107c0a580010856 0xc3c01c851a801b 0x2a406b811d001a) (w 0x36294814b0036 0x2f200dc0470a7d 0x8143a4826f04da 0x2bc024850b01a6)) (q (w 0x3c00085290036 0x3600680d70152 0x23200dc05d0dc9 0x19c09785710ef6) (w 0x175c3c7843b0aee 0x3c07a851b0372 0x1f92006c00d0152 0x23c2bc8017050e))))) (q (q (q (q (w 0x1c9200bc6290ae2 0x23c1428489097e 0x20c29440398ae2 0x193c2bc4047801a) (w 0x153406d85610ae2 0xa404780e88093 0xbbc09684af0916 0x1d9402f868b01ea)) (q (w 0x3a402682ac8053 0x1dac01c8285082e 0xd341a587650052 0x12c2014c0f500be) (w 0xf94142848b0f46 0x1bda01cc571011e 0x1f7406c83eb0d02 0xab4307801900f6))) (q (q (w 0x1361428417055e 0x1f7421c866b0c05 0x85c034803b0086 0x2ec15782ad0032) (w 0x1264237834909be 0x2bc02684ad00b6 0xa1c009844e8077 0x1dec159822103e2)) (q (w 0xec13682010ee6 0xa407a803901d2 0x3641f1860e8027 0x814074868706c6) (w 0xd2411e823b043a 0x124009822504de 0x13e42a786e48027 0x151c00d84fc8053)))) (q (w 0xabc031802901b6 0xbbc24c84df0176 0x54200dc76500be 0x18c372802901b6) (w 0x142c3b58285055e 0x1d9413880390036 0x3d402f834d0696 0x37)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,135255501365462),(3,71335183083413068291997728),(4,70126220505421030774808631),(6,64379764474972535134019639),(7,959359087727616087),(8,15571148926),(9,310369423531836407882308523300986743603253),(10,959372831958704181),(11,3837386689776091316264),(13,289948659134174067730463266794460445835296),(15,1540148),(20,55012360467548668495822864),(21,8560329682328992096343),(25,1031445275242774697),(26,127557309145264),(27,15301812329),(30,1744948),(31,17114341430),(32,1876137),(35,64379949018978314386915415),(36,475420056887374639212861587510),(39,15839584485),(42,571992889958408224),(43,3099179116718851145732),(50,1892581),(53,10256777048639016419346),(54,1237046),(57,135254360178871),(58,11275280489),(61,454899300049502253),(64,1130531065322004542),(65,2089014),(66,5903633724902002524228),(69,17114800341),(72,3320796782121629925382),(73,17114579046),(74,15369674957),(79,855770251199168654),(83,999918976795590798),(84,64382420882684191466831959),(89,1013431976714690720),(90,1148535011088531509),(91,2400521),(98,972894630453682326),(104,12953559092),(109,8523220013702877814871),(111,4058752127206894788649),(113,15570837673),(114,1819489987679658030),(120,468427692124217361),(121,12953395305),(126,391858252256043027),(127,2040037),(128,4685909879624235933725),(134,1148538315932745878),(135,16711950551),(136,122060220833975),(139,722987208486467894123423760388),(143,13429698115552707969092),(145,16711950549),(146,60480052568151),(149,17114800228),(154,17114562660),(156,819740898450907156),(158,1843413),(180,1121513418156998709),(181,16711852201),(182,1761463),(189,16711688361),(192,3837386693622234521641),(238,106115624304809),(284,468429892288651341),(290,8744770122914773704864),(301,130857454854353),(337,972894631594926228),(347,999917878962077846),(353,1121518367436087446),(371,14161248411),(372,14698602653),(424,454910295165706260),(446,468430992672546863),(450,16040927431),(545,140203706269886),(549,436895898602283028),(552,218254266122244),(553,31435797966661147397955637),(554,213858904293420),(556,3318039),(568,3320765255823988736044),(577,3252517),(587,217707194990636),(588,216060075294796),(589,222105241501740),(590,224854020571180),(594,3350845),(599,222657145061452),(619,3837377668281373466665),(630,1144039658134380649),(631,17114652841),(645,81919253839900),(664,9371909852130196578344),(672,14430150813),(702,1130530513351598142),(703,67624126308374),(707,140202229817554),(709,495453140528439366),(710,17114562748),(712,17114636508),(718,32989040255012),(721,1148536666665304214),(723,16711876791),(725,120960709206197),(728,13758857373),(733,69825498669118),(734,17114800353),(736,8302007725051375820960),(738,1237078),(739,14429904950),(741,382841706011574301),(743,32989040254996),(744,571992890495352870),(748,38387195238940657437827113),(750,140204243271902),(753,55531511914578),(756,34088551882790),(759,571992890495377446),(760,135254024765644),(761,436895898602479645),(762,97311141625888),(763,81917307691044),(766,468429892288561160),(772,8191282198221545455760),(780,16712007905),(781,68010194893611054185111712),(782,972895731307806868),(784,3136320334185749331972),(786,106115624075409),(792,1013428677844271264),(793,1013428677844263072),(798,16779092156),(800,140204511650014),(801,130857387614406),(803,127008962699462),(806,1876164),(809,56631627538470),(811,1013428677710069908),(812,38387232159441056772317225),(816,17114521790),(819,441397847553171511),(830,30528771529027799841030148),(849,314465183056012789434441646124),(850,463926292258414633),(851,1824027674583752780),(852,121502545084448),(855,463906499438460975),(856,1765480330611507246),(857,16040902855),(858,2040023),(860,122604070322238),(864,1126028012900581437),(865,9076834030941080535190),(866,16711876823),(869,2040039),(873,468429893161099300),(874,123709958095064),(875,17114521813),(877,118760209039508),(880,571992890830938160),(882,92918800089233),(884,1062977069368484009),(889,9076798003793396162710),(892,2089249138005804045390101610545156),(898,8191336241417208119438),(902,1013431976379072695),(908,631423777755100336306609701014),(912,16712007893),(916,13758898333),(918,12147925076),(919,544992186538844167),(921,1837521980522930254),(922,4464566976134823452713),(928,13758931132),(929,463926292795285545),(940,12953395336),(944,572017629976780822),(950,11812544657),(954,1013430876867526849),(964,463904850171043881),(971,572013783833829438),(977,572024229798355023),(980,468429891953074246),(986,468430991934283783),(987,25994192765705135744663556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1865179,get4 s1865179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1865179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1b9401480db09f9 0x2c4285801700da 0x4c024801b015e 0x3c07a8001008e) (w 0x3a006c00d0152 0x13d2006c00d0082 0x1aa401940138eda 0x1ba41ee826b04be)) (q (w 0x5e1de83b1028a 0x146c006831d0029 0x4942914015807a 0x6c422183c30a4a) (w 0x19042c6819303ae 0x4bc358401b883e 0xa609286530932 0xd3c13785250a46))) (q (q (w 0x107c320801b05d6 0xc6c18e83150a52 0x5600a800d062e 0x18f41758193000d) (w 0x14a41de841f0b22 0x3c1d880170a36 0x1e00a800d063a 0x148c10287a90051)) (q (w 0xc7418a86410a4a 0x1c1a283170636 0x3f200ac41f001a 0x8143da8057050e) (w 0x8c05b8116802f 0x874110800b002e 0x24c0a582050f6a 0x405a80af0162)))) (q (q (q (w 0xd1418a800f01ea 0x541af800d000e 0x3418e8529007a 0x3418e85290106) (w 0x1a005c397000f 0x157a006c00f01e6 0x1c007839d0082 0x2c292400d801a)) (q (w 0xe3c00480108017 0x2c0068519000e 0xe3c01584ec8013 0x2400584ef000e) (w 0x1e0078041001e 0x14f42a387430a89 0x1c29040098a56 0x5a42974007827a))) (q (q (w 0x2e00385390a56 0x362b087430abd 0x1c84007c0070a4d 0x15942ec856c8023) (w 0x5a400640158e86 0x2400883b70016 0x441db82d10b4e 0x15340b4853c8013)) (q (w 0xedc00482d10b4e 0x22c1db40098022 0x6e43cb400b8022 0x14cc29b85310a76) (w 0x54292400d8552 0x14640058009001a 0x441db82d10b4e 0x9c4056834c8013))))) (q (q (q (q (w 0x10640de84388017 0xaec19c8214801b 0x5617f86d48023 0x1c00bc0010a39) (w 0x2ca011c51f0037 0x5b428f40298652 0xce00b851e8057 0x7a01cc4030bb9)) (q (w 0x9dc3ba403b8356 0xc9c00a40418612 0x540208230802b 0xb2406686330592) (w 0x105435c82b88083 0x14a2021c3f107ea 0x11e1e183cf086e 0xce091810f0065))) (q (q (w 0x1462024c3b30a45 0x1b40c1404d8b8e 0x1cb202bc51907fe 0x1ad428f81670002) (w 0x14740b5800880b7 0xdd41af80010066 0x602d86b50a3e 0x14941fd83a90009)) (q (w 0x629386b50002 0x149c00080ff0a45 0x1b4c07c85fc8003 0xf8c14485d10a3a) (w 0x20402383f707ce 0xe2c0ff83870372 0x145403a804d080e 0x147c03285230a52)))) (q (q (q (w 0x150428040058036 0x13d40ec851d0156 0x7401281370bfa 0x6c28f810b020e) (w 0xce14483f68013 0x5b428c81b90011 0x1942918005006e 0x101c1c581ff0a52)) (q (w 0xe1c1e7801b0a3e 0x146c00d851f080e 0x1c402140058a4a 0x145c0cd85cf0a32) (w 0xc3415185ab008a 0x150401985f10a02 0x2628e82c50512 0x24023c6d70a51))) (q (q (w 0x11a004c51d0a36 0x6c403985190372 0x2628d851d0012 0x14a419d841f088d) (w 0x6c403985190372 0x8c29284070a36 0x14a419d85dc808f 0x1360118525080e)) (q (w 0x76402a81150d45 0x178c1a3834103ae 0xeac26d8515023e 0x8741368239095e) (w 0x16ec1d2852303da 0x9142134055871e 0x1bcc02182310612 0x1484164832d0182)))))) (q (q (q (q (q (w 0x8440ff840700aa 0x146c15485c5009a 0x101c32182110012 0x11c00280230a4a) (w 0xe619580388013 0x6c40dc80730a31 0x18c0dc87608087 0xcb438682b70a32)) (q (w 0x8cc24c40478592 0x9a410782310956 0x72c2bf80a70032 0xafc146816d0a32) (w 0xc7c28e85c500aa 0x10dc21d85bb0066 0x11c29082a90afa 0xe1429283830a52))) (q (q (w 0x146c00483c3000a 0x14a4021843b062a 0x14941c1851b0786 0x8c2002c009000a) (w 0x541ab83530486 0x12019c2c90196 0x8c2928009079e 0x147c2e285a2800b)) (q (w 0x10e00d80008013 0x102c03880110221 0x8c2023c2c50512 0x404294404d8672) (w 0x11432b86d70a42 0x150428081390336 0xb1414480470a32 0x147c00283750a3a)))) (q (q (q (w 0x11e28e803d0a36 0x182202ac3990cb1 0x161c13182e70066 0x7fc02a85290072) (w 0x1bc19680c1056e 0x1428c851b0592 0x6e433085288067 0x148405781d70362)) (q (w 0x146428d85010066 0x59c28b40338326 0x147c019801e80ab 0x17d2019c51700b2) (w 0x1dc2908105015e 0x1acc01c405b8592 0x9f4004844b0a42 0xdd4201841f07ee))) (q (q (w 0x147c023805b008a 0x4a004c51b000a 0x1b840eb81370156 0x64c00485290372) (w 0x146c0198515003e 0x145c02c85010a32 0x5b4000804300aa 0x8c2004c0430a3e)) (q (w 0x14a200fc331066e 0x39c2f78181026a 0x146c0cd85010622 0x141cc802b0a32) (w 0x88412983cc8067 0x7400c84e501be 0x2e403c86f9093a 0x16740d985c5019e))))) (q (q (q (q (w 0x1e2435785ef02f2 0x11402880530a02 0x39c1cc814b0b9e 0x146c00285150066) (w 0x660158519008e 0x1eda019c3110b19 0xe60a5804b00a6 0xe42e781930065)) (q (w 0x5d42e580ed0a02 0x14640a58047000a 0x2401581cb0362 0xce28d80010086) (w 0x64c0cd85b10a01 0x16c202ac5190b9e 0x1cbc0bc40598326 0x120c22880dd01da))) (q (q (w 0x3b401c405b892e 0x1540dc85ef00bb 0x1464023851b000a 0x402180090056) (w 0x17602e85e880bf 0x3d4089805b0366 0x140402c859d0032 0x15402580530b96)) (q (w 0x146c002814b0d5e 0x240158519008e 0x422033c0010086 0xbc1d88147004a) (w 0x1ec19d80a70a46 0x7540d9805b0b8a 0x167402f852900ce 0x12c029850100b2)))) (q (q (q (w 0xcc35780550b96 0x8ac116801901ea 0x11c28d851f000a 0x10c01585190296) (w 0x1c6200cc0090002 0xce201826504d2 0x15611882150219 0x1541178033014d)) (q (w 0x6c40dc8529003e 0xce01980a4803f 0x7c023805d0b9d 0xac28c80190b8a) (w 0xdd4021851f0012 0x16628d8001000a 0xa416480150461 0x8c200ac30b018e))) (q (q (w 0x1640cd850105d2 0x10c28f80190012 0x19f408b40298a36 0x3b403580390006) (w 0x39422c87890bd2 0x127439984970906 0x52c3578029049a 0x5429080050a32)) (q (w 0x664015819b0a02 0x640048059032a 0x402180470a3e 0x171400f40038a36) (w 0xac28c80190006 0x141ba80430a3e 0x1142000c51b0002 0x87402580530412))))))) (q (q (q (q (q (q (w 0xd2435381e9053a 0x125c24d849d0e66 0x1613880848007 0x2607682090701) (w 0x5614e80450009 0x24402582830531 0x10cc18c8009002a 0x57a004c2710692)) (q (w 0x26c02285cf0236 0xc00482eb035a 0x13d4013839704e2 0xb404481bd037e) (w 0xcc05380a30a52 0x2fc0a5822f0672 0x11c2004c1b10002 0x173c14e819f03d2))) (q (q (w 0x21c280805105ea 0x14a405181bd037e 0x8c402a82d70666 0x405f83750012) (w 0xdf423840098362 0x68a00ac3e90502 0x17cc14c8733094a 0x57c0c3811b002a)) (q (w 0x200ac14b0b9e 0x5402885010e52 0x17140048233072e 0x2600081cd0a3e) (w 0x29415b82650429 0xba00ac2c9065a 0x6604f80a30672 0x148400486b50a4d)))) (q (q (q (w 0x2fc1ba81b1002a 0x262e2851f0002 0x88200ac1dd0001 0x1b14293401f872e) (w 0x186c2908271003e 0x27415b81ff042a 0xdd404c8097002a 0x1fc00e829100c2)) (q (w 0x147a00ac001017e 0x99405040278d8a 0xa014c2b70c12 0xcb42908271001a) (w 0x57c08d8029062a 0x9c29383970b9e 0x5400c81c70a52 0x2fc28f80eb0296))) (q (q (w 0x18427a85c50002 0x1d62001c1550522 0xe000800300ee 0x188423f866708a9) (w 0x7bc0f481ed01ba 0x173c0af80050236 0xe5c138801f06ee 0xb2400e85270a42)) (q (w 0xc36d80790596 0x3ac076814b09ea 0x405f851f0a2a 0x50c00940038b8a) (w 0x3b401c80030062 0x243c485e90a2a 0x4416140038002 0x16162828907fa))))) (q (q (q (q (w 0x85411782650e09 0xccc0264009856a 0xadc00482b8801b 0x2fc0628095001a) (w 0xdd416282890002 0xcb40058520801b 0x9415b84f5062a 0x1fc36185010012)) (q (w 0x148c0c08515018a 0xb1414480bf001a 0xdd40028527072e 0x1714001851d0002) (w 0x1b040ae40038a3e 0x52c208872107e2 0x4168807d008a 0x405f80070a4e))) (q (q (w 0x148c3a18514800b 0xc00783af076a 0x39c0718514800f 0x18c003800102f2) (w 0x5c001814b000a 0x1b40be40038006 0x400185190386 0x1601d85168007)) (q (w 0x2001c0010006 0x1a940954007800a 0x26000803f0006 0x4004817b0a29) (w 0x6c406486248013 0x1454010878909ea 0x149c00f801d0eb2 0xc101826d0012)))) (q (q (q (w 0x1e0038001007e 0xe5c1bd83e30f45 0x1c29483c50406 0xecc07140098006) (w 0x162c005c5150a46 0xe6c005400d81be 0x3402b400b8726 0xf1400485270016)) (q (w 0x410180070a52 0x12428a40078006 0x18641c780df0b16 0x1c29083c50406) (w 0x16f429440038006 0x1c29080570006 0x6c020851e8007 0x1c29080030a4e))) (q (q (w 0x90c1a940038002 0xc1417e8230800f 0x2e13c80348013 0x1e19680070c61) (w 0x1a006c2670711 0xc29240078186 0x135a007c6cb0007 0x7b41a8829308a6)) (q (w 0x4628a839f0e6a 0xe1c2e083d5009d 0xb2406684070c8e 0xa009c0010006) (w 0x4e0098015874a 0x7ec00082c1000d 0xd62003c01303fa 0x91c00080bf059e)))))) (q (q (q (w 0x96c00140138482 0x4c0fd836f07aa 0x6600981fb002a 0xd5c2e0800d0011) (w 0xc16780cd06b2 0x4c0fd8019002a 0x1c28f80170002 0xeac26b8514800f)) (q (w 0x1d04005819301a2 0x38a004c1e70292 0x2e00180010756 0x1454078800909e9) (w 0x149c0fd80370016 0x79c0008003001e 0x1e29180070a42 0xe00380650005))) (q (q (w 0xb1428c85f70c39 0x354293802302da 0x1934291803d001e 0x2c28e85150006) (w 0x2c0088526800f 0x19342918005001e 0x80070006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1865179 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u36 Z1770 36),(R u121 Z3036 121),(R u1 Z3 1)⟩,⟨(R (R Z640 u5 5) u15 15),(R u57 Z2070 57),Z3489,(R (R Z640 u5 5) u15 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u126 Z2361 126),(R u81 Z3942 81),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z2619 u59 59) u179 179),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u126 (R u121 Z3137 121) 126),(R u36 Z160 36)⟩,⟨(R u79 Z772 79),(R Z2164 u122 122),Z3601,(R u79 Z772 79)⟩,⟨(R u21 Z1085 21),Z2394,(R u81 Z4000 81),(R u21 Z1085 21)⟩,⟨(R Z1523 u62 62),(R u36 Z2663 36),(R Z1523 u62 62),(R Z1523 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1932 101),(R Z3260 u128 128),(R u1 Z420 1)⟩,⟨(R u79 (R u76 Z810 76) 79),Z2250,Z3745,(R u79 (R u76 Z810 76) 79)⟩,⟨Z1199,Z2437,Z4039,Z1199⟩,⟨(R Z1577 u15 15),(R u126 Z2796 126),(R Z1577 u15 15),(R Z1577 u15 15)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u101 Z1995 101),Z3352,(R (R Z510 u66 66) u73 73)⟩,⟨Z941,(R u37 Z2290 37),Z3821,Z941⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2551,Z4072,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R Z1656 u128 128),(R (R u120 Z2911 120) u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1775 36),(R u121 Z3040 121),(R u1 Z37 1)⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u121 Z2093 121),Z3500,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u126 Z2369 126),Z3946,(R (R Z1038 u82 82) u83 83)⟩,⟨(R u21 Z1456 21),(R (R Z2643 u83 83) u113 113),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z777,Z2170,Z3613,Z777⟩,⟨(R u21 Z1133 21),Z2413,(R u81 Z4016 81),(R u21 Z1133 21)⟩,⟨Z1538,(R u120 Z2678 120),Z1538,Z1538⟩⟩,⟨⟨Z466,(R u101 Z1937 101),Z3317,Z466⟩,⟨(R u76 Z820 76),(R u76 Z2256 76),Z3754,(R u76 Z820 76)⟩,⟨(R u120 Z1228 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4047,(R u120 Z1228 120)⟩,⟨(R u79 Z1598 79),(R (R Z2827 u53 53) u56 56),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u101 Z2000 101),Z3415,(R (R Z533 u12 12) u15 15)⟩,⟨Z946,Z2325,Z3866,Z946⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R Z2567 u58 58) u178 178),Z4140,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u36 Z1723 36),(R u57 Z2926 57),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1808,(R (R (R Z3101 u92 92) u122 122) u128 128),(R u1 Z45 1)⟩,⟨Z684,Z2117,Z3506,Z684⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u126 Z2375 126),Z3954,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1470 u157 157),Z2649,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z353,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,Z353⟩,⟨Z797,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665,Z797⟩,⟨(R u21 Z1143 21),Z2420,Z4024,(R u21 Z1143 21)⟩,⟨Z1553,(R u120 Z2686 120),Z1553,Z1553⟩⟩,⟨⟨Z478,(R u37 Z1960 37),Z3321,Z478⟩,⟨Z896,(R u76 Z2265 76),Z3765,Z896⟩,⟨(R u57 Z1248 57),Z2483,Z4056,(R u57 Z1248 57)⟩,⟨Z1609,(R u120 Z2840 120),Z1609,Z1609⟩⟩,⟨⟨(R u76 Z548 76),(R u36 Z2029 36),Z3428,(R u76 Z548 76)⟩,⟨(R Z959 u17 17),Z2336,Z3872,(R Z959 u17 17)⟩,⟨Z1355,(R (R (R Z2591 u82 82) u113 113) u122 122),Z1355,Z1355⟩,⟨(R u36 Z1728 36),(R u121 Z2935 121),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u36 Z1822 36),(R u57 Z3118 57),(R u1 Z103 1)⟩,⟨Z704,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3522,Z704⟩,⟨(R u21 Z1080 21),Z2385,(R u81 Z3986 81),(R u21 Z1080 21)⟩,⟨Z1511,Z2656,Z1511,Z1511⟩⟩,⟨⟨Z404,(R u37 Z1908 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z404⟩,⟨(R u79 (R u76 Z804 76) 79),Z2219,Z3690,(R u79 (R u76 Z804 76) 79)⟩,⟨Z1187,(R u79 Z2426 79),Z4031,Z1187⟩,⟨Z1560,Z2753,Z1560,Z1560⟩⟩,⟨⟨(R u76 Z497 76),(R u37 Z1972 37),Z3326,(R u76 Z497 76)⟩,⟨Z901,(R u37 Z2278 37),Z3810,Z901⟩,⟨Z1305,(R Z2487 u128 128),Z4068,Z1305⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2897 120),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R u120 Z2053 120),Z3449,(R (R u76 Z612 76) u92 92)⟩,⟨Z992,(R Z2353 u62 62),Z3902,Z992⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2613,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u121 Z3026 121),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u36 Z1771 36),(R u121 Z3037 121),(R u1 Z5 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R u57 Z2074 57),Z3491,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u126 Z2365 126),Z3943,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2625,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u126 Z3194 126),(R Z162 u12 12)⟩,⟨(R u79 Z773 79),(R Z2166 u122 122),Z3602,(R u79 Z773 79)⟩,⟨(R Z1102 u150 150),Z2399,(R u81 Z4002 81),(R Z1102 u150 150)⟩,⟨(R Z1524 u62 62),(R u36 Z2667 36),(R Z1524 u62 62),(R Z1524 u62 62)⟩⟩,⟨⟨(R Z429 u137 137),(R u101 Z1933 101),(R Z3261 u128 128),(R Z429 u137 137)⟩,⟨(R u79 Z813 79),Z2252,Z3746,(R u79 Z813 79)⟩,⟨Z1225,Z2439,Z4041,Z1225⟩,⟨(R u79 Z1585 79),Z2806,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨Z512,(R u101 Z1996 101),Z3385,Z512⟩,⟨Z943,(R u37 Z2296 37),Z3823,Z943⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R Z2562 u58 58) u178 178),Z4078,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R Z1657 u92 92) u128 128),(R u57 Z2923 57),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1782,(R u121 Z3041 121),(R u1 Z39 1)⟩,⟨Z671,(R u121 Z2096 121),Z3501,Z671⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u126 Z2371 126),Z3950,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1461 21),(R (R Z2644 u83 83) u113 113),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u101 Z1889 101),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R (R Z326 u5 5) u15 15)⟩,⟨Z791,Z2188,Z3644,Z791⟩,⟨(R u21 Z1140 21),Z2414,Z4017,(R u21 Z1140 21)⟩,⟨(R u126 Z1539 126),(R u120 Z2680 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z469,(R u101 Z1939 101),Z3318,Z469⟩,⟨(R u76 Z821 76),(R u76 Z2259 76),Z3755,(R u76 Z821 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4049,(R u57 Z1239 57)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z2829 u53 53) u56 56),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z2011,Z3420,(R (R Z534 u12 12) u15 15)⟩,⟨Z954,Z2329,Z3868,Z954⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2579,Z4141,(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u36 Z1724 36),(R u57 Z2927 57),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u1 Z90 1)⟩,⟨Z690,Z2124,Z3517,Z690⟩,⟨(R u21 Z1077 21),Z2377,Z3960,(R u21 Z1077 21)⟩,⟨Z1500,(R u36 Z2650 36),Z1500,Z1500⟩⟩,⟨⟨(R Z376 u136 136),Z1905,Z3231,(R Z376 u136 136)⟩,⟨(R (R Z799 u12 12) u15 15),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666,(R (R Z799 u12 12) u15 15)⟩,⟨(R u21 Z1144 21),(R u79 Z2421 79),Z4025,(R u21 Z1144 21)⟩,⟨Z1554,Z2688,Z1554,Z1554⟩⟩,⟨⟨Z479,(R u37 Z1961 37),Z3322,Z479⟩,⟨Z897,(R u76 Z2268 76),Z3769,Z897⟩,⟨(R u57 Z1251 57),(R Z2484 u128 128),Z4057,(R u57 Z1251 57)⟩,⟨Z1620,(R u120 Z2886 120),Z1620,Z1620⟩⟩,⟨⟨(R u79 Z557 79),(R Z2035 u56 56),Z3430,(R u79 Z557 79)⟩,⟨(R Z962 u17 17),Z2340,Z3896,(R Z962 u17 17)⟩,⟨Z1358,(R (R (R Z2592 u82 82) u113 113) u122 122),Z1358,Z1358⟩,⟨Z1729,(R u121 Z2937 121),Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u36 Z1831 36),(R u57 Z3124 57),(R u1 Z104 1)⟩,⟨Z723,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3524,Z723⟩,⟨(R u21 Z1081 21),Z2387,(R u81 Z3988 81),(R u21 Z1081 21)⟩,⟨Z1512,(R u36 Z2657 36),Z1512,Z1512⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z408 1)⟩,⟨(R u79 Z806 79),Z2220,Z3694,(R u79 Z806 79)⟩,⟨Z1188,(R u79 Z2427 79),Z4033,Z1188⟩,⟨Z1562,(R (R (R Z2777 u53 53) u56 56) u62 62),Z1562,Z1562⟩⟩,⟨⟨(R u76 Z498 76),(R u101 Z1985 101),Z3327,(R u76 Z498 76)⟩,⟨Z903,(R u37 Z2284 37),Z3816,Z903⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4069,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2898 120),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z613 76),(R u120 Z2057 120),Z3471,(R u76 Z613 76)⟩,⟨Z995,(R Z2354 u62 62),Z3910,Z995⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z3027 121),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u36 Z1773 36),(R u121 Z3038 121),(R u1 Z9 1)⟩,⟨(R (R Z644 u5 5) u15 15),(R u57 Z2076 57),Z3495,(R (R Z644 u5 5) u15 15)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2366,Z3944,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R (R Z1393 u83 83) u89 89),Z2626,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩⟩,⟨⟨(R u76 Z184 76),(R u37 Z1873 37),(R u126 Z3204 126),(R u76 Z184 76)⟩,⟨(R u79 Z775 79),(R Z2167 u122 122),Z3604,(R u79 Z775 79)⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),(R u81 Z4004 81),(R u21 Z1130 21)⟩,⟨(R Z1525 u62 62),(R u120 Z2674 120),(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨Z459,(R u101 Z1934 101),(R Z3262 u128 128),Z459⟩,⟨(R u76 Z815 76),(R u76 Z2253 76),Z3749,(R u76 Z815 76)⟩,⟨(R u120 Z1226 120),Z2444,Z4042,(R u120 Z1226 120)⟩,⟨Z1586,Z2823,Z1586,Z1586⟩⟩,⟨⟨Z528,(R u101 Z1997 101),Z3412,Z528⟩,⟨Z944,(R u101 Z2304 101),Z3825,Z944⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2563 u58 58) u178 178),Z4133,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R Z1658 u92 92) u128 128),(R u57 Z2924 57),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1785,Z3052,(R u1 Z43 1)⟩,⟨Z681,(R u121 Z2102 121),Z3503,Z681⟩,⟨(R u21 Z1044 21),(R u126 Z2372 126),Z3952,(R u21 Z1044 21)⟩,⟨(R u21 Z1462 21),(R (R Z2646 u83 83) u113 113),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1891 101),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u79 Z335 79)⟩,⟨Z792,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661,Z792⟩,⟨(R u21 Z1141 21),(R u79 Z2415 79),Z4018,(R u21 Z1141 21)⟩,⟨(R u126 Z1542 126),Z2682,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨Z476,Z1958,Z3319,Z476⟩,⟨(R u76 Z822 76),Z2261,Z3756,(R u76 Z822 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4050,(R u57 Z1242 57)⟩,⟨Z1606,(R (R Z2830 u53 53) u56 56),Z1606,Z1606⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u36 Z2016 36),Z3424,(R u79 (R u76 Z544 76) 79)⟩,⟨Z956,Z2330,Z3870,Z956⟩,⟨Z1341,(R (R Z2588 u113 113) u122 122),Z4147,Z1341⟩,⟨(R u36 Z1726 36),(R u57 Z2928 57),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1814 u67 67) u97 97) u100 100),Z3105,(R u1 Z92 1)⟩,⟨(R Z695 u142 142),Z2135,Z3519,(R Z695 u142 142)⟩,⟨(R u21 Z1078 21),Z2382,(R u81 Z3982 81),(R u21 Z1078 21)⟩,⟨Z1501,Z2651,Z1501,Z1501⟩⟩,⟨⟨(R Z377 u136 136),(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z377 u136 136)⟩,⟨(R (R Z800 u12 12) u15 15),Z2213,Z3668,(R (R Z800 u12 12) u15 15)⟩,⟨(R Z1154 u151 151),(R u79 Z2424 79),Z4026,(R Z1154 u151 151)⟩,⟨Z1557,(R u120 Z2691 120),Z1557,Z1557⟩⟩,⟨⟨(R Z480 u12 12),(R u37 Z1969 37),Z3323,(R Z480 u12 12)⟩,⟨Z898,(R Z2270 u100 100),Z3773,Z898⟩,⟨Z1288,(R Z2485 u128 128),Z4058,Z1288⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2888 120),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z604 76),(R u120 Z2045 120),Z3441,(R u76 Z604 76)⟩,⟨Z989,Z2342,(R u81 Z3899 81),Z989⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2594,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1732,(R u121 Z2940 121),Z1732,Z1732⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z3129 u53 53) u62 62),Z141⟩,⟨(R u79 Z766 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3525,(R u79 Z766 79)⟩,⟨(R u21 Z1082 21),Z2388,(R u81 Z3996 81),(R u21 Z1082 21)⟩,⟨Z1514,(R u36 Z2661 36),Z1514,Z1514⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1913 37),(R (R Z3237 u59 59) u191 191),(R u1 Z414 1)⟩,⟨(R u79 (R u76 Z808 76) 79),Z2221,Z3742,(R u79 (R u76 Z808 76) 79)⟩,⟨Z1193,(R u79 Z2428 79),Z4034,Z1193⟩,⟨Z1566,(R u126 (R u120 Z2790 120) 126),Z1566,Z1566⟩⟩,⟨⟨(R u76 Z501 76),(R u101 Z1986 101),Z3328,(R u76 Z501 76)⟩,⟨(R Z906 u17 17),(R u37 Z2285 37),Z3817,(R Z906 u17 17)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4070,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R u120 Z2907 120) u128 128),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z2064,Z3472,(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2356,Z3911,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R Z2616 u59 59) u179 179),(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R u121 Z3028 121),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z1774 36),(R u121 Z3039 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z648 79),(R u57 Z2080 57),Z3498,(R u79 Z648 79)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u126 Z2367 126),Z3945,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1449 21),(R (R Z2642 u83 83) u113 113),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u37 Z1879 37),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u79 Z776 79),(R Z2168 u122 122),Z3612,(R u79 Z776 79)⟩,⟨(R u21 Z1131 21),Z2409,(R u81 Z4012 81),(R u21 Z1131 21)⟩,⟨(R Z1526 u62 62),Z2677,(R Z1526 u62 62),(R Z1526 u62 62)⟩⟩,⟨⟨Z465,(R u101 Z1936 101),Z3263,Z465⟩,⟨(R u76 Z816 76),Z2255,Z3752,(R u76 Z816 76)⟩,⟨(R u120 Z1227 120),Z2450,Z4043,(R u120 Z1227 120)⟩,⟨(R u79 Z1589 79),Z2824,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z532,(R u101 Z1998 101),Z3413,Z532⟩,⟨Z945,(R u101 Z2320 101),Z3854,Z945⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z2565 u58 58) u178 178),Z4134,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1712,(R u57 Z2925 57),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1791 u33 33),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u1 Z44 1)⟩,⟨Z683,(R (R Z2112 u73 73) u97 97),Z3505,Z683⟩,⟨(R u21 Z1050 21),(R u126 Z2374 126),Z3953,(R u21 Z1050 21)⟩,⟨(R u21 Z1467 21),Z2647,(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u101 Z1895 101),Z3211,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z793,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663,Z793⟩,⟨(R u21 Z1142 21),(R u79 Z2418 79),Z4019,(R u21 Z1142 21)⟩,⟨(R u126 Z1545 126),(R u120 Z2684 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z477,(R u37 Z1959 37),Z3320,Z477⟩,⟨Z894,(R u76 Z2262 76),Z3757,Z894⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4054,(R u57 Z1245 57)⟩,⟨Z1608,(R u120 Z2837 120),Z1608,Z1608⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u36 Z2022 36),Z3427,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z957 u17 17),Z2333,Z3871,(R Z957 u17 17)⟩,⟨Z1352,(R (R (R Z2589 u82 82) u113 113) u122 122),Z4153,Z1352⟩,⟨(R u36 Z1727 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u36 Z1819 36),(R u57 Z3117 57),(R u1 Z102 1)⟩,⟨Z703,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,Z703⟩,⟨(R u21 Z1079 21),Z2383,(R u81 Z3984 81),(R u21 Z1079 21)⟩,⟨Z1506,(R u36 Z2655 36),Z1506,Z1506⟩⟩,⟨⟨Z403,(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z403⟩,⟨(R (R Z802 u12 12) u15 15),Z2218,Z3670,(R (R Z802 u12 12) u15 15)⟩,⟨Z1182,Z2425,Z4027,Z1182⟩,⟨Z1558,(R Z2697 u100 100),Z1558,Z1558⟩⟩,⟨⟨(R Z481 u12 12),(R u37 Z1970 37),Z3325,(R Z481 u12 12)⟩,⟨Z899,Z2276,Z3774,Z899⟩,⟨Z1296,(R Z2486 u128 128),Z4064,Z1296⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2889 120),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z606 76),(R u120 Z2051 120),Z3445,(R u76 Z606 76)⟩,⟨Z990,Z2347,Z3901,Z990⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2610,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1755,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u126 (R u121 Z3132 121) 126),(R u36 Z151 36)⟩,⟨(R u79 Z771 79),Z2154,Z3598,(R u79 Z771 79)⟩,⟨(R u21 Z1083 21),Z2390,(R u81 Z3998 81),(R u21 Z1083 21)⟩,⟨Z1517,Z2662,Z1517,Z1517⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1914 37),(R Z3258 u128 128),(R u1 Z417 1)⟩,⟨(R u79 (R u76 Z809 76) 79),Z2222,Z3743,(R u79 (R u76 Z809 76) 79)⟩,⟨Z1194,Z2435,Z4035,Z1194⟩,⟨Z1571,(R u126 (R u120 Z2793 120) 126),Z1571,Z1571⟩⟩,⟨⟨Z504,(R u101 Z1987 101),Z3351,Z504⟩,⟨(R Z908 u17 17),(R u37 Z2287 37),Z3820,(R Z908 u17 17)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2541,Z4071,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R u120 Z2909 120) u128 128),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R u57 Z2067 57),Z3488,(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u126 Z2358 126),Z3917,(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R Z2618 u59 59) u179 179),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨Z1765,(R u121 Z3029 121),Z1765,Z1765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
