import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 127557309087940) (lf 2040041)) (node (node (lf 1384585) (lf 15033172035) (lf 1384585) (lf 1384585)) (lf 35737416605713) (lf 1513262256791076940) (lf 2056403)) (node (lf 1761431) (lf 4094124083) (lf 8255168603) (lf 17249067201)) (node (lf 55528357437477) (lf 35738221944865) (lf 1153045214564941984) (lf 3350935))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 1679555) (lf 15906676941)) (node (node (lf 2951623176328392572936) (lf 125358553464916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460905) (lf 1712273) (lf 9372063017957162926262)) (node (lf 10738630792) (lf 1548349) (lf 6510321741) (lf 3252619)) (node (lf 99517413499013) (lf 9445602264933595480224) (lf 468429893160960036) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 14027432133) (lf 17114718383)) (node (node (lf 14161191059) (lf 15772418144) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 51132995510293) (lf 16846119099)) (node (lf 270233571573268492) (lf 864795044787683500) (lf 69825364451415) (lf 3326231)) (node (lf 88859811084653856798556166) (lf 11953868503918561476612) (lf 495453140528414790) (lf 3260783))) (node (node (node (lf 7305658333200028598407) (lf 139650191573046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 5302181903) (lf 1071986469257216176)) (node (node (lf 117110136283283) (lf 139654620758136) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 51682885648406) (lf 69827176546366)) (node (lf 53330676293649) (lf 140200686117047) (lf 140202699579599) (lf 3195179)) (node (lf 26940786663461) (lf 12027736546106338197510) (lf 57731273498665) (lf 105562780467216)))) (node (node (node (node (lf 155655) (lf 15301640227) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 127557309087880) (lf 1925227)) (node (node (lf 112161729937549) (lf 15435874371) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783081) (lf 14027448465) (lf 1728691)) (node (lf 14429642899) (lf 8254906427) (lf 16846135515) (lf 17249018049)) (node (lf 55528894341157) (lf 292768064666468384) (lf 1859683) (lf 3342661))) (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 1925327) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 6107603027) (lf 17181909238)) (node (lf 14698373275) (lf 35738221977645) (lf 14832853205) (lf 3326211)) (node (lf 1026915284316102788) (lf 565315) (lf 1062977070778040516) (lf 3277151))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 7748434236364146507923) (lf 15301697636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 414377900465750036) (lf 15906611389)) (node (lf 14966841505) (lf 35738356211759) (lf 123710025195735) (lf 3178789)) (node (lf 127005338443943) (lf 13758931077) (lf 495452590436827174) (lf 3252619))) (node (node (node (lf 9731907719) (lf 117660629778496) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 16040730831) (lf 1007715)) (node (lf 117110136283269) (lf 34638307581975) (lf 122609976533143) (lf 9445881521099734106334)) (node (lf 1843361) (lf 12819325111) (lf 9371954918371161194702) (lf 3326251)) (node (lf 57727649128487) (lf 15503909063) (lf 15638257893) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981347) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368675) (lf 876621) (lf 1007723)) (node (node (lf 11745239183) (lf 1597547) (lf 11745239183) (lf 11745239183)) (lf 12953460911) (lf 15101206733) (lf 16712130775)) (node (lf 14429905047) (lf 12685107379) (lf 16846119067) (lf 17249018081)) (node (lf 88255274378863047984037892) (lf 106115691421857) (lf 1053968771944571074) (lf 3260743))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 1679437) (lf 69826438291535)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 14430150867) (lf 8523833435)) (node (lf 1812111373) (lf 11658630518499585720364) (lf 14832804045) (lf 3326217)) (node (lf 30239724216359) (lf 1614019) (lf 1062977070777794724) (lf 3309923))) (node (node (node (lf 10134560903) (lf 116560447045686) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 15906480269) (lf 16040927409)) (node (node (lf 46732801122323) (lf 15435915366) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995749) (lf 120960574963908) (lf 137454792966332)) (node (lf 999903581619568790) (lf 69823216672815) (lf 140202833862871) (lf 3326245)) (node (lf 100617059360903) (lf 125908377247941) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 11342520455) (lf 12885778496) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 13893165199) (lf 811059)) (node (lf 47832446984199) (lf 34088551759894) (lf 1108003719927611542) (lf 9445881518900173848766)) (node (lf 15100813457) (lf 140200551833775) (lf 53332689952801) (lf 3227955)) (node (lf 468400752277372936) (lf 118211393151111) (lf 15638257833) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 105564391079976) (lf 1597575) (lf 1597575)) (lf 876591) (lf 745539) (lf 2056427)) (node (node (lf 13892968591) (lf 17046683715) (lf 13892968591) (lf 13892968591)) (lf 11879686313) (lf 123709085556881) (lf 17114783927)) (node (lf 87970997764232) (lf 16845889723) (lf 6510321755) (lf 3187075)) (node (lf 125905692598437) (lf 141300197728433) (lf 57731139018789) (lf 3195211))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 6241755205) (lf 17114718439)) (node (node (lf 3025491222364862709779) (lf 139652339056726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550840499) (lf 14430134419) (lf 2056411)) (node (lf 6241394709) (lf 106115557138605) (lf 69825498701915) (lf 3211543)) (node (lf 56627600613383) (lf 1613893) (lf 61029808365639) (lf 3309933))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 6376005711) (lf 15638077617)) (node (node (lf 46732801122309) (lf 16643981419) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173652) (lf 120960574849172) (lf 69827243663423)) (node (lf 1318945) (lf 12953575611) (lf 17114603743) (lf 3260711)) (node (lf 1035927981531660455) (lf 1630279) (lf 9076870068535266164902) (lf 9663963152))) (node (node (node (lf 1122437) (lf 14227767363) (lf 1122437) (lf 1122437)) (lf 26941189333009) (lf 8781650092566125265038) (lf 2023651)) (node (lf 12282159251) (lf 1107986125593821334) (lf 6376104027) (lf 17249067233)) (node (lf 417827) (lf 1581121) (lf 53332622835744) (lf 3162431)) (node (lf 128104447402149) (lf 15637995717) (lf 1908965) (lf 12080021539))))) (node (node (node (node (node (lf 155653) (lf 14227767331) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 114362498449544) (lf 16712016041)) (node (node (lf 3020038157) (lf 15033983072) (lf 3020038157) (lf 3020038157)) (lf 35737416572945) (lf 1513254010252525584) (lf 2056371)) (node (lf 12282159239) (lf 8254890043) (lf 8255135771) (lf 141304358772929)) (node (lf 29139809902597) (lf 292768064666468384) (lf 9445746397716005126304) (lf 3178821))) (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 1925325) (lf 15906676909)) (node (node (lf 2951695233922430500872) (lf 126458065109076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879653521) (lf 15101206673) (lf 2039929)) (node (lf 1269787) (lf 35738222026805) (lf 6241820749) (lf 3260675)) (node (lf 125906229502117) (lf 1153027620231053472) (lf 486444291670442020) (lf 3293521))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 14832771277) (lf 16040714415)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 50583239802948) (lf 16846266557)) (node (lf 414364153214615564) (lf 1564735) (lf 69825364418639) (lf 3244315)) (node (lf 88859811120685952352403462) (lf 11953940561512599404548) (lf 495453140528414758) (lf 3285391))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 7449862223) (lf 1153052362329948336)) (node (lf 12147925125) (lf 34638307680295) (lf 47834259308566) (lf 69827176415294)) (node (lf 1297089473536073744) (lf 12953575599) (lf 14967038159) (lf 3244331)) (node (lf 22542605918217) (lf 14430101703) (lf 66527500754985) (lf 9664225296)))) (node (node (node (node (lf 286727) (lf 15435874339) (lf 286727) (lf 286727)) (lf 1044931881915957384) (lf 127557309071496) (lf 893035)) (node (node (lf 112161729912964) (lf 15436636262) (lf 112161729912964) (lf 112161729912964)) (lf 97318524493969) (lf 15101206735) (lf 1126035161941164210)) (node (lf 118209782145171) (lf 8254873627) (lf 14832853147) (lf 2105569)) (node (lf 55528357404677) (lf 35738289045536) (lf 6913040483) (lf 3162439))) (node (node (node (lf 4630814725) (lf 15771959336) (lf 4630814725) (lf 4630814725)) (lf 128655344124076) (lf 1794243) (lf 15906676941)) (node (node (lf 7674638256168252850316) (lf 139652204838996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 5704933395) (lf 16712122600)) (node (lf 119859250946194) (lf 4362575925) (lf 123709890928845) (lf 3350935)) (node (lf 1026919682362613892) (lf 581699) (lf 1062977070778040484) (lf 3293535))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 13758931085) (lf 17248936173)) (node (node (lf 1220629) (lf 15772450916) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 50583239688212) (lf 140754267504860)) (node (lf 12819030159) (lf 69823350956087) (lf 140202833862875) (lf 3195173)) (node (lf 100616656707719) (lf 15369674949) (lf 131407277777063) (lf 3162491))) (node (node (node (lf 9731907719) (lf 123158187999296) (lf 9731907719) (lf 9731907719)) (lf 16040452263) (lf 14027448463) (lf 1007699)) (node (lf 954862087049461892) (lf 34088551858214) (lf 1108007568553951430) (lf 9445881521099734106302)) (node (lf 12953329809) (lf 140200551866551) (lf 1843297) (lf 3178801)) (node (lf 57727649128485) (lf 14430036103) (lf 128108608659625) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 17046683683) (lf 1106053) (lf 1106053)) (lf 483373) (lf 647235) (lf 1941739)) (node (node (lf 13892722831) (lf 1925315) (lf 13892722831) (lf 13892722831)) (lf 11879702673) (lf 1712333) (lf 16712130743)) (node (lf 118209782145159) (lf 12685107355) (lf 9224371956933029675162) (lf 17249018049)) (node (lf 88255274414894044026257412) (lf 141300197744817) (lf 1876069) (lf 3293511))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 5436448837) (lf 69826438291503)) (node (node (lf 1543675923) (lf 14362173526) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 14698586323) (lf 8523833403)) (node (lf 6241345557) (lf 106115557187765) (lf 1008927827197329612) (lf 3211535)) (node (lf 56628003282983) (lf 1630403) (lf 1892455) (lf 3342691))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 8707854109071898083468) (lf 16040730801)) (node (node (lf 3556941829) (lf 15772467302) (lf 3556941829) (lf 3556941829)) (lf 99517816152213) (lf 120960574963860) (lf 140753327849660)) (node (lf 999903581619568782) (lf 11732696719620923932718) (lf 15101321431) (lf 3162407)) (node (lf 127005875364007) (lf 125907840311429) (lf 9076870068535266394278) (lf 3277179))) (node (node (node (lf 9731907717) (lf 15772155968) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715618958) (lf 16040845519) (lf 679987)) (node (lf 1252030384766599174) (lf 855784546461073558) (lf 1108007568553853078) (lf 9408965512754617893054)) (node (lf 15101075617) (lf 17114325175) (lf 53332622934096) (lf 3277107)) (node (lf 468400752277356552) (lf 127008023044231) (lf 16712016103) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 876603) (lf 876635) (lf 1941613)) (node (node (lf 927837190414786694) (lf 17047249022) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766673) (lf 14027432081) (lf 16577781975)) (node (lf 10738647188) (lf 12550824091) (lf 6241869909) (lf 3195139)) (node (lf 99517145063557) (lf 869299194305052832) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 3984766962290204639244) (lf 7315497029) (lf 16040911055)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14698569875) (lf 2056379)) (node (lf 6241624097) (lf 12953559221) (lf 53332690001999) (lf 3227927)) (node (lf 56628540203047) (lf 55531042086981) (lf 61029808365607) (lf 3342701))) (node (node (node (lf 11208417415) (lf 12214689846) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 7449747535) (lf 17248690353)) (node (node (lf 10182981059645083369476) (lf 16644923512) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 99517749035156) (lf 1761367) (lf 69827243532351)) (node (lf 4362346513) (lf 140200686117051) (lf 140202699612375) (lf 3309863)) (node (lf 1035923583082487942) (lf 56630687948871) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 11342585993) (lf 14228676692) (lf 11342585993) (lf 11342585993)) (lf 35737416622097) (lf 1712209) (lf 2023635)) (node (lf 14429642899) (lf 1107989974220062870) (lf 6241869907) (lf 17249067201)) (node (lf 811043) (lf 35738356260913) (lf 53332488618016) (lf 3211583)) (node (lf 97318121824393) (lf 13356277897) (lf 15638241449) (lf 12214255651))))) (node (node (node (node (node (lf 286725) (lf 14362001443) (lf 286725) (lf 286725)) (lf 1044931881915957412) (lf 1044949476048404616) (lf 1908905)) (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 11215841098488869093392) (lf 15101206735) (lf 1859795)) (node (lf 14429642887) (lf 4228341811) (lf 4501428942933745877018) (lf 2105593)) (node (lf 55528894308389) (lf 35738289143856) (lf 1153045214564843680) (lf 3227973))) (node (node (node (lf 4630618117) (lf 125355600674856) (lf 4630618117) (lf 4630618117)) (lf 1532079) (lf 1695939) (lf 1941709)) (node (node (lf 2951695242168969052172) (lf 14227955796) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12953460881) (lf 1728595) (lf 140754200477928)) (node (lf 1270064576834265106) (lf 4362575931) (lf 123709890978005) (lf 3293443)) (node (lf 125906229436549) (lf 1153027620096835744) (lf 486445941139210276) (lf 3342673))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 15906513101) (lf 140203773452495)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 50583239802900) (lf 17248919773)) (node (lf 12819112091) (lf 35738356244535) (lf 12913288357932669026382) (lf 3277083)) (node (lf 100617059377319) (lf 14295867589) (lf 468430992672604198) (lf 3309935))) (node (node (node (lf 22541129293831) (lf 13087801408) (lf 22541129293831) (lf 22541129293831)) (lf 16040468655) (lf 14027448519) (lf 1153052362061512880)) (node (lf 14295408773) (lf 34638307680279) (lf 51682885550102) (lf 69826371108926)) (node (lf 1319057) (lf 140200686117039) (lf 17114587351) (lf 3260715)) (node (lf 57727112241189) (lf 15503843527) (lf 66527500738601) (lf 13087408144)))) (node (node (node (node (lf 548871) (lf 876579) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 647245) (lf 909419)) (node (node (lf 1216014783430647814) (lf 876611) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702697) (lf 123709085573265) (lf 17114800375)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 14967070875) (lf 2105537)) (node (lf 55528894275589) (lf 35738154827808) (lf 106993846205060452603936802) (lf 3211591))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 1925339) (lf 15906676909)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 6107619411) (lf 17181909224)) (node (lf 2214813717) (lf 4362575917) (lf 15101305045) (lf 3178761)) (node (lf 1026919682631049348) (lf 680003) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 15906611405) (lf 16040960209)) (node (node (lf 3556941843) (lf 136354743648356) (lf 3556941843) (lf 3556941843)) (lf 270245118056103956) (lf 117112149942421) (lf 140754267504828)) (node (lf 855771900466610318) (lf 69823350956079) (lf 15101321435) (lf 3227941)) (node (lf 127005875314855) (lf 14295801989) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 11342520455) (lf 125357211287616) (lf 11342520455) (lf 11342520455)) (lf 12819226767) (lf 14966972615) (lf 1007667)) (node (lf 1237015) (lf 34088551858198) (lf 999917328870719638) (lf 9445881521099733975230)) (node (lf 15101075617) (lf 17114325179) (lf 53332690051153) (lf 3211569)) (node (lf 468400752277372964) (lf 15503777927) (lf 16712016103) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 385059) (lf 745551) (lf 1958123)) (node (node (lf 11745222791) (lf 16643981379) (lf 11745222791) (lf 11745222791)) (lf 106114751766697) (lf 14027432081) (lf 17114783975)) (node (lf 10805747849) (lf 16845873339) (lf 1810525) (lf 17248821441)) (node (lf 99517413531813) (lf 141300197744801) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 3422724115) (lf 15772336214) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 14295916691) (lf 13946306040904549089338)) (node (lf 6241624091) (lf 12953559227) (lf 1826911) (lf 3244303)) (node (lf 30239321546759) (lf 1728707) (lf 61029942616135) (lf 3178861))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 1695823) (lf 15906513073)) (node (node (lf 5704425477) (lf 136354877866086) (lf 5704425477) (lf 5704425477)) (lf 103915996881045) (lf 117112082825364) (lf 2089087)) (node (lf 999903581619536014) (lf 11732696719070832541742) (lf 140202833862863) (lf 3211559)) (node (lf 127005875298439) (lf 125908377182341) (lf 8781695141208057757862) (lf 3309947))) (node (node (node (lf 9731907717) (lf 136352327729216) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 14966972559) (lf 67076786634802)) (node (lf 1252047976952643590) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 17249067257)) (node (lf 303139) (lf 17114325167) (lf 436900847076114464) (lf 3309875)) (node (lf 97318121824421) (lf 8486466157489704943750) (lf 15638257833) (lf 139647641436176)))) (node (node (node (node (lf 106662426886276) (lf 13087604776) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 1639370194860736556)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 1843409) (lf 16577781943)) (node (lf 10067542152) (lf 16845856923) (lf 53332555767885) (lf 3219847)) (node (lf 125906229469349) (lf 1153027620231151792) (lf 486445941139456068) (lf 3293515))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 5167947789) (lf 16040911023)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 8043744303020015894674) (lf 17114816731)) (node (lf 6241296397) (lf 12953559213) (lf 69825498701911) (lf 3277079)) (node (lf 56628540137479) (lf 46734412128261) (lf 56631493189671) (lf 3162479))) (node (node (node (lf 13355901063) (lf 15772074038) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 6375989319) (lf 1153052362330144976)) (node (node (lf 12147925139) (lf 17046683755) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 52232641372183) (lf 69826438225983)) (node (lf 6509830161) (lf 106115691372719) (lf 14967070935) (lf 3326247)) (node (lf 1035927981531652230) (lf 56630687883271) (lf 1908841) (lf 98965710602256))) (node (node (node (lf 1187977) (lf 14362001475) (lf 1187977) (lf 1187977)) (lf 35737416605737) (lf 53331750412305) (lf 2023603)) (node (lf 1237127) (lf 9076653868811560468630) (lf 8255152219) (lf 17249067257)) (node (lf 1351717) (lf 35738356260897) (lf 1153045214564942032) (lf 3244351)) (node (lf 128104984289447) (lf 15637995657) (lf 16712016101) (lf 12885426211))))) (node (node (node (node (node (lf 548869) (lf 15033172003) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 127556637982856) (lf 16712016041)) (node (node (lf 112709673787525) (lf 15302418532) (lf 112709673787525) (lf 112709673787525)) (lf 11215908654132681342992) (lf 1712335) (lf 1859763)) (node (lf 14429905047) (lf 4228341787) (lf 14967087323) (lf 17249018081)) (node (lf 55528088969221) (lf 35738289143840) (lf 1153045214430625952) (lf 3293509))) (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 1794255) (lf 1941677)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 5839167571) (lf 140754200477928)) (node (lf 14698111123) (lf 4094124085) (lf 15101305051) (lf 3318163)) (node (lf 810742502202318980) (lf 1597507) (lf 128108474179749) (lf 3211615))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 14832738501) (lf 140203773452463)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (lf 32988906012708) (lf 46734747664404) (lf 17248788669)) (node (lf 14966595739) (lf 69823350956091) (lf 12913288357382577635406) (lf 3211553)) (node (lf 96218610196615) (lf 15369609413) (lf 495453140528185382) (lf 3342703))) (node (node (node (lf 1188959098322862084) (lf 116561118134336) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12819226791) (lf 14966989007) (lf 1153051262549885104)) (node (lf 14295670933) (lf 30239992635415) (lf 118211661586583) (lf 140203773386943)) (node (lf 1581217) (lf 17114341567) (lf 17114587343) (lf 3309867)) (node (lf 26940786663433) (lf 13893165191) (lf 15638257893) (lf 116557896908816)))) (node (node (node (node (lf 548883) (lf 1925155) (lf 548883) (lf 548883)) (lf 385069) (lf 745549) (lf 876643)) (node (node (lf 9731956871) (lf 1925187) (lf 9731956871) (lf 9731956871)) (lf 106114751783057) (lf 14027448465) (lf 16712130791)) (node (lf 14429642887) (lf 12819341499) (lf 14698569883) (lf 17248821441)) (node (lf 88253503491431971867082756) (lf 106115691421873) (lf 15504023779) (lf 3227975))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 5839151123) (lf 2056315)) (node (lf 4093911067) (lf 4094074925) (lf 15101305037) (lf 3211529)) (node (lf 1368103) (lf 811075) (lf 1062975421309026468) (lf 3195235))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14832738445) (lf 16040960177)) (node (node (lf 5704425491) (lf 139653278580836) (lf 5704425491) (lf 5704425491)) (lf 32988905898004) (lf 121510330671253) (lf 140754267373756)) (node (lf 999887088542466190) (lf 69823216705591) (lf 123710025162959) (lf 3309861)) (node (lf 127004935774343) (lf 15369543813) (lf 131407143526567) (lf 3195259))) (node (node (node (lf 1122439) (lf 126456722931776) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 16040714439) (lf 811091)) (node (lf 47832446984211) (lf 30239925518358) (lf 1108007568553951382) (lf 9445881521099197104318)) (node (lf 12953329809) (lf 12819292335) (lf 53332690051105) (lf 3309873)) (node (lf 468396903785332744) (lf 127008023109831) (lf 1908967) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 483375) (lf 876623) (lf 1925347)) (node (node (lf 13892706439) (lf 16644595832) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 15101206733) (lf 17114783959)) (node (lf 87970997764232) (lf 12819325083) (lf 53332555817045) (lf 3162371)) (node (lf 95119098552453) (lf 106115557105825) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 7315529805) (lf 13503584176538449985582)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 14698602707) (lf 2089211)) (node (lf 4093911061) (lf 12685107381) (lf 53332690034775) (lf 3178773)) (node (lf 56628540153895) (lf 1859779) (lf 57731273252903) (lf 3195245))) (node (node (node (lf 11208351879) (lf 125356540198966) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 5436465223) (lf 17248886961)) (node (node (lf 5704687637) (lf 139653412798566) (lf 5704687637) (lf 5704687637)) (lf 103366241173668) (lf 990909030104334484) (lf 69827243663455)) (node (lf 999903581216882830) (lf 106115691405495) (lf 15101321423) (lf 3227943)) (node (lf 819750800968704134) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 3342715))) (node (node (node (lf 11342520453) (lf 139650862661696) (lf 11342520453) (lf 11342520453)) (lf 35737416622121) (lf 16040714383) (lf 2056439)) (node (lf 1237139) (lf 1107989974220161174) (lf 1794139) (lf 2105599)) (node (lf 319523) (lf 9371810785588751548590) (lf 53332622934048) (lf 3309885)) (node (lf 92919941079177) (lf 14027382981) (lf 16712016101) (lf 11274616867)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 1695949) (lf 1941733)) (node (node (lf 26940249612297) (lf 123159530176596) (lf 26940249612297) (lf 26940249612297)) (lf 11879686289) (lf 15101206673) (lf 16577650871)) (node (lf 10738647176) (lf 9224227824150620029082) (lf 6510321749) (lf 3227907)) (node (lf 125905424130181) (lf 1153027620231151776) (lf 486445941139456036) (lf 3342667))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 7315628109) (lf 17114718415)) (node (node (lf 12013707411) (lf 15033262176) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 1744981) (lf 17114816699)) (node (lf 6241624085) (lf 12685058221) (lf 69825498701903) (lf 3293463)) (node (lf 88858040197222780681601030) (lf 55531042021381) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 7449731143) (lf 1153052362330144944)) (node (node (lf 14295408787) (lf 17047576702) (lf 14295408787) (lf 14295408787)) (lf 103366241058964) (lf 51682885648454) (lf 69827176546398)) (node (lf 6510092321) (lf 12953575607) (lf 17114587355) (lf 3162411)) (node (lf 1384489) (lf 12027664488512300269574) (lf 66527500755045) (lf 100065222246416))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 26941055115281) (lf 53331750395921) (lf 2056419)) (node (lf 1499287) (lf 4228358203) (lf 6376087635) (lf 17249067233)) (node (lf 29140078370853) (lf 35738356162593) (lf 1013431976714698912) (lf 3326271)) (node (lf 97318121808009) (lf 14027366537) (lf 15638241449) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x137a35ac6110d69 0xbea471c3db0a76 0xbda179c2f30cfa 0x129c27042fb856e) (w 0xd6c1b2822a91cb 0x239e33586e286b7 0x13aa474c5f50809 0xbaa475c6970ac2)) (q (w 0x64410e83510362 0x1c6439087490ec6 0x23b600887170e3e 0x23be33e86870ba5) (w 0x23c633d86810dd1 0x1382479c66d05d9 0x1a0426948f58ce6 0xaac17648f78d96))) (q (q (w 0x23ee35b86ca91f3 0x13ba47ec4a70989 0x240608088ff8d2e 0x240e07b80fd0039) (w 0x13b6276867b09e5 0x1352482c54f07c6 0x4aa483c0e9079a 0x1d62484c2bf057a)) (q (w 0x187c41f47598f86 0x243630f88a09217 0x47a487c6770d95 0xd8c115491182d2) (w 0x59c08f435986b2 0x24562c585c09227 0x245e35b86fb0d9d 0x137a48cc0e709a5)))) (q (q (q (w 0x187c47d491b894e 0x247e43b886d123b 0x2486417891d1049 0x1ccc491c7d10f31) (w 0x1c000808d083a 0x249e24e857c924b 0x1b3a494c3670299 0xcec48b492b8d6e)) (q (w 0x1adc19f86ce925b 0xdd4115492f8df2 0x24ce37a86a49263 0xbda49ac37305e5) (w 0x16a249bc69906e6 0x24ee1e589398c3e 0x175a49ec5ff0b51 0x24fe1f4869b039a))) (q (q (w 0xc2e281830b0249 0x13c2281c69f05ed 0x154c277494187d2 0x251633586de9287) (w 0x1342494c1671251 0x1adc3664947878a 0x15941f584f29293 0x232c11544f38d2e)) (q (w 0x13b24a5c195033a 0xd2c371494d87d6 0x24ae37c892a929f 0x3ca4a8c5df1175) (w 0x180435649538e72 0x255e39c80f492ab 0xe924acc2950455 0x12742c3495b8542))))) (q (q (q (q (w 0x257e15582ca92bb 0x258640f80e71029 0x22a24b1c6930d55 0x1b4a4b2c84701ce) (w 0x1c9c39f49678c3e 0x212407388aa8e4f 0x1d9c3d6879c8e7f 0x8aa4b4c21d083a)) (q (w 0xcf430a896b8c82 0x72c17c496d866a 0x25c634986a892df 0x25ce07082bb05b1) (w 0x724bac2a10739 0x190432f497787d6 0x25ee19d86ce92f3 0x25f60b383670745))) (q (q (w 0x1da610e872b0ed1 0x137a4bfc69905ed 0x72c179498191ce 0x261615f82f69307) (w 0x8aa4c3c6710b41 0x159448049898d76 0x1cee3e4873a9203 0x10224c5c2b705b1)) (q (w 0x1d024c6c4070882 0x8f411547418e56 0x225e44b801c931f 0xbca4c8c2bf0039) (w 0xdac1154993838a 0x20f40b98832932b 0x25de1d98976932f 0x266644f817310cd)))) (q (q (q (w 0x131a4cdc61b0da5 0x15244a6499d894e 0x26862ac8154933f 0x1b8a4d1c55309d9) (w 0x187c32e49a58d62 0x19ec34482f8934f 0x26ae35c85129353 0x15f24d6c167022d)) (q (w 0x19cc26349af8a5e 0x1d9e3b3821c9363 0x26ce0b485590b09 0x26d62fa81cf0415) (w 0xbe24dbc46f0c91 0x73434e83ed1322 0x141c223842e9323 0x26e62c2858708da))) (q (q (w 0x13824ddc2a10745 0x21fc48149bd91ce 0x1a7c17c49038202 0x40c07c801c937f) (w 0x1814150820a9383 0x226c4e088609387 0x271619582c89383 0x61416749c78556)) (q (w 0x272e15582c89393 0x462284c5090d15 0x5641c649cd80fa 0x27461a582ea939f) (w 0x102a360c6c10d15 0x27561e289d38926 0xbaa4ebc6730591 0x14f426f49d98686)))))) (q (q (q (q (q (w 0x107449187be93b7 0x277e0be81ec93bb 0x27444f0c66d129d 0xe324f2c53d13c7) (w 0x1adc37449e78656 0x27ae3e4871e93d3 0x8aa4f6c0110ec6 0x1e6a4f7c337067e)) (q (w 0x27ae20e801113d6 0x254a4f8c02b03dd 0x1c76008871b0e3a 0xb1a4f9c6830de5) (w 0x1f243cd49f58556 0x27e615b82da93ef 0x15ea4fdc4a713b5 0x18ac2d449fd82c2))) (q (q (w 0x27fe15582ea8c57 0xdda500c1850b41 0x280e0aa814f062e 0x132a394c72b0e51) (w 0x19bc2ce472b8196 0x9141154a058986 0xbec16d82d906d2 0xaf43454a07856e)) (q (w 0x130c1dc85a89413 0x28360c281ec9417 0x27fa507c2bd0455 0x1ae43454a118696) (w 0x285606b84c49427 0xf644ed4a178a3e 0x286e33682ea9433 0x1ba250ec17d0595)))) (q (q (q (w 0x18a42174a1f8aca 0xecc332865f08ca 0x1994121865c9443 0x289635f822a9447) (w 0x15ea513c55d09dd 0x1c7c0084a2988f6 0x19cc262471f8e42 0x99c130839c8e43)) (q (w 0x1c8639082ca9457 0xbc2516c35f05ed 0x12dc3604a2f81da 0x28c63b487c68d83) (w 0xbda519ca290cc1 0xb5a51ac1d3141e 0xadc4224a37856e 0x28ee0e4822a9473))) (q (q (w 0x87251ec3430dc1 0x19b416449ed93da 0x1d8e3b1821c947f 0x1072520c67105d5) (w 0xccc115479b8f36 0x290e28f84ca8667 0xb62522c61f0b55 0x18b42d54a47848a)) (q (w 0x292e33686e29493 0x1c5e38c87170021 0x23f238cc51f0989 0x147c2bb4a4d8a3e) (w 0x294607684e4949f 0x294e29a83730de5 0x1bca512c6191449 0x1baa52ac6bd0abe))))) (q (q (q (q (w 0x129c2714a578d6e 0x18d41a38a3094b3 0x28c636f86e304ba 0xbba52dca111155) (w 0x14f42724a5d8556 0x29861ea85ac94bf 0xbda531c53d0aed 0x9d43304a658552)) (q (w 0x208429e882e94cf 0x12d415f868a94d3 0x29b61b686f294d7 0x45a537c0d71499) (w 0x1cc0534a7181fe 0x29d6076811694e7 0x173634785cd0d55 0x47a53bc07b0159))) (q (q (w 0x29ee03e8a7982ca 0x13ba53ec0d70591 0xa0c1c64a7f8962 0x107449187a69503) (w 0x1afc53645478a8e 0x29b6134809a9247 0x138a541c0810241 0x27cc49b4a8581da)) (q (w 0x15da4f9c0ff06e6 0xce41994a8782be 0x29de1518a768667 0xb3a544c0c50979) (w 0x154c2bf4a8b82fa 0x2a3e1dc84d8951b 0xe1a548c4b109a9 0x19c42cf4a9382b2)))) (q (q (q (w 0x197a54bc2cb152b 0x1aaa54cc665088a 0x2a243454a9b8c02 0x186421686171126) (w 0xe7c14783329513 0x17dc3534a9d8746 0xe7c316835a8d4f 0x18b635b833b0d9a)) (q (w 0x1b34341823d05ad 0xa441d14a9f8486 0x2a8e04880ac9543 0x13aa552c6470455) (w 0x15242754aa78a9e 0x12e42784aa9896e 0xb62555c69f0216 0x15643764aad8196))) (q (q (w 0x2ac614e822a955f 0x1aaa559c29d0749 0x1c443544ab58bfa 0xae40d482d6956f) (w 0x17c17c4ab98442 0x18cc4b44abb80ba 0x19bc2e24abd8c62 0x2b0624e840a957f)) (q (w 0x1aaa561c5ed0d59 0x99c0ed45f38be6 0x1a244d482f7158b 0x2b26029811e958f) (w 0xbe417b8abb1589 0xb6a562c10709e2 0x2b2e07181210062 0x161a559c3391565))))))) (q (q (q (q (q (q (w 0x2b3e2978acd8922 0xd62568c61b0d99 0x2b4e1cf83a5053a 0x76a56ac48b0b09) (w 0xbd417b82610206 0x1bac2e582f495af 0xbc08d45cb86c2 0x3942694ad9823e)) (q (w 0xd6413083a295b7 0xd6256ec3390666 0xa6e1cf83a50536 0xa3c139c09104e5) (w 0xce41998add06b2 0x1a0c16c428f8536 0x131c28a80cb0d9e 0xd7455843398986))) (q (q (w 0x2ac61cf83a506ae 0x138a56ec1d305e9 0xee42014abf957e 0x1a641b082f495bf) (w 0x2b8e1dc85a095c3 0x2b96017803105bd 0x263a573c61f0d99 0x1542eb498f84c6)) (q (w 0xb7c15c898e95d3 0x1352575c3a505b2 0xd6c5504aed81ce 0x2bc634382d695df) (w 0xb6a579c6390dd1 0x12c45764af58d0e 0x1146228808a95ef 0x13b2394c7290021)))) (q (q (q (w 0x9bc3314af98a92 0x175a57dc2910746 0x2bf62c785e70d36 0x265257fc1d505f1) (w 0x69416d499586e2 0x1bac13582f49603 0x2c0e34c86b706e2 0xadc17d826705f1)) (q (w 0x19dc35d822b160b 0x2c262c585c2960f 0x1022585c69d05f5 0x291c16d4b0d87da) (w 0x2c3e2a888fe948f 0xdbc179826902a9 0x2c4e13082f29623 0x171258ac99505f5))) (q (q (w 0x1abc3684b178b16 0x281e5828a069633 0xbea58ac6991629 0x11e258dc3610d32) (w 0x2c0c4f74b1d8126 0x28943754b1f856e 0x2c8e1e581a89643 0x2c9624e85ef0811)) (q (w 0x2c9e0b683590745 0x2a82594c52d09a5 0xcd41154aa186ba 0x99452b4b2b867a) (w 0x1a0c3754b2d9656 0x2cc62c785d0965f 0x2c4e1ae8b130745 0x2892592c3ed1649))))) (q (q (q (q (w 0x2cce37886ed0c82 0xf0c20e89f70f09 0xadc07f893693ef 0x248c4988b32966b) (w 0x16ba498c6950c72 0x2ce63658b378cfe 0x2894115836d0dd9 0x1a0c30986cc9677)) (q (w 0xcec1cf82d915d6 0x1bbc33b86f095d7 0x1bc602b8a6c8ddf 0xfd2324c6150c91) (w 0xedc2c843f58766 0x12f61da84bc8b23 0x26da1ebc3b107ad 0x1c444aa49b78c2a))) (q (q (w 0x1876305861c94db 0x6fa59ec67d05b1 0x5dc0e141bf82ee 0x7060bb81c08387) (w 0xf0a15ac1790569 0xeac1ef43c38752 0xf861d583e087bf 0x18da0c7c175031d)) (q (w 0xea41e046378c1a 0x18d630686348783 0x6422c6c60f0b19 0x5d40c9419182ea) (w 0x13ce08784f28327 0x2a7a4dac0711369 0xec44dc4a9f867e 0x28d634e8a349373)))) (q (q (q (w 0xa6a510c2231441 0x19ec563429b82d6 0x26461d98990958f 0x172a1ccc3991659) (w 0x183455e45cb8d32 0xa3e0b5828e957b 0x42476c17511d9 0x1c6c00847258e4a)) (q (w 0x4639180108e37 0x872391c75f0439 0x1d9410e475f8ec2 0x1d863b882b4843b) (w 0xad23b2c7730569 0x1e5c20e42b58eea 0x1dce3cc841c8ee3 0x10723bac79d0839))) (q (q (w 0x1ecc2c6441d8f3e 0x1e663d7858c8f2f 0x1ad22c6c7b10b19 0x1f5c35a479d8fa6) (w 0x1ebe3e786b48f3f 0x1ad23d8c7d50d69 0x1f343bc46b58f96 0x1d4e3e687528ef3)) (q (w 0x1ef23c5c7cd0f15 0x1f3439147b38f9a 0x1dc63e687708e47 0x1d2a35ac7cd0d69) (w 0x1f443db474b8fa2 0x1c6e3e8871a8f6f 0x1dca3afc7d10ebd 0x1f443cc47738fa2)))))) (q (q (q (q (q (w 0x1ebe3e887ae8f33 0x1d5a3a6c7c90e99 0x1f243c247578f92 0x1e3e3e4878e8f0b) (w 0x1f023b0c7c90ec1 0x1f0c3c847bd8f86 0x463e180108f23 0x1e1a10ec7c30439)) (q (w 0x1eb43c947878f5a 0x1e8e3d687a28f27 0x1c923d5c7ad0f55 0x1eb43ba47258f5a) (w 0x1dfe3c0877e8eeb 0x1d723a8c7810ea1 0x1e04398475d8f02 0x1e06449801c8e63))) (q (q (w 0x72212c4250039 0xec400e43b5876a 0x1eb6400801c8763 0x723e0c8910039) (w 0xecc00e43a7874e 0xede1db801c8767 0x72210c4210039 0x207400e442b8856)) (q (w 0x1f26443801c8f87 0x723e5c87b0039 0x226c00e47cd90ca 0x1f4643f801c8f9f) (w 0x723e9c84f0039 0x220c00e47d59116 0x200641b801c8faf 0x10ba00ec7e50039)))) (q (q (q (w 0x54217401b8036 0x6600c842e802b 0x1632217c17b0f2d 0x5ec3cc458d82f6) (w 0x1e6651a82f28f2f 0x18b21ccc38f0731 0x1a7c562462d8df6 0x20760c28a968fcb)) (q (w 0xb1a41bc1850b49 0x2c92427c185130e 0xab44f6486580de 0xb240c1887b855e) (w 0xf2c205487f859e 0xc40d448838bf2 0x225a443c2db148e 0x236c00a80190036))) (q (q (w 0x12741e7840a9117 0x3e41d848918bf2 0x1a742eb48938206 0xa641a0489b839a) (w 0x1b4c36586670d76 0x19724c3c5fb0c3e 0x1b3a51ac621092e 0x8f40d64a97849a)) (q (w 0x73c2fa89b50412 0x2c964ca897e958b 0x1f0a596c0d7098d 0x102259fc0df01ca) (w 0x25a25a0c49d0c0a 0x168430582330876 0x18e432f4b438b3e 0xb6a5a3c5f1168b))))) (q (q (q (q (w 0x2d2e15b8b498336 0x2d364d481cb0769 0xec25a7c48b0af9 0x2d4626c8919096a) (w 0x82417a836b131d 0x18e42f888ef0416 0x16721b5c1cd0d32 0x3e43e14b538772)) (q (w 0x7342e94b558206 0xe641b283a296af 0xee426b43659656 0xd961b2839e8733) (w 0xb5a5acc3210719 0x2ae415c8b5b8076 0x2a7c131822b1573 0x2d7657583a5073e))) (q (q (w 0x27ae25584a913d5 0xb225afc17d0b41 0x90c4c44b619362 0x27b24c4c6d30d9e) (w 0x1bb25b1c1b30372 0xcec5ae4b658d6e 0xec12481a896bb 0x1b3c34182d705b2)) (q (w 0x6bc0f64b678da6 0x2ae416c4b6982fa 0xd0c1cd4ab98572 0x269629c89a496d7) (w 0x2c225b6c68109e1 0x5d40f64b6f836e 0xfa42ed4b7182ee 0x2dd615982ec96e7)))) (q (q (q (w 0x1a7c15b81111459 0x2dde06584c6945b 0x15da5bcc5170985 0x2df628b8b7b8a72) (w 0x2d925bfc1c303d9 0x2e0e34b8b818aca 0x21825c2c69716c9 0x15da5c3c35f06ce)) (q (w 0x156c4454b898a2a 0x2e3635d86ce9717 0x2e125c7c0930155 0x2e4637d856506ce) (w 0x6a25bdc51916f5 0x112c0454b93847a 0x2e560db85c48897 0x3a41d34b978b16))) (q (q (w 0x133c2054b9981c2 0x2e7622686ce9737 0x222a5cfc531128d 0x44427785630aba) (w 0x2e862588b9f0d3e 0x5400c801b0f99 0x2e960da82ee9747 0x237c00a80190f9d)) (q (w 0x2ea637d8b64974f 0x1b445d5c5150989 0x2ebe1b383a0975b 0x20225d8c35f0735) (w 0x2ece0ba817b0b3e 0x25325dac1130f9d 0x32c2694bb7821e 0x2eee15886749773)))))))) (q (q (q (q (q (q (q (w 0x1bca5dec56309d9 0x43c44b4bbf8d2e 0x9543704bc18212 0xea42614bc384a6) (w 0x1bec4a44bc5875a 0x184430686e0978f 0x1a7c08884f09793 0x1dc43da861c9797)) (q (w 0x2f3e3ba87b8979b 0x8cc5e6c60b1799 0x94450d8bc297a3 0x1c045d74a1b84a6) (w 0x2f4e31a86de975f 0xa1c3b5c7230ed5 0x2f5e01485a497ab 0x1e8624187710f41))) (q (q (w 0x13aa5ecc34f05d5 0x18725edc69b07d2 0xac45ec4bdd8466 0xf04394878897b3) (w 0x9ca5efc3a90052 0x1bdc4f4427386de 0x2d925f1c63917c3 0x2f9e37b8be586e6)) (q (w 0x2e125f4c60f0b3d 0x9ac4f74beb8dee 0x19c42e24bed8c2a 0x94c12882f097df) (w 0x2fce12982ea97e3 0x2fd60bb817503dd 0x2eba5fbc5ef0cc1 0x1342e24baf82d6)))) (q (q (q (w 0x9541288b0897f3 0x2ff619d82dc97f7 0x27aa5ffc58b0b3d 0x2f1426284cb0776) (w 0x117423185c09803 0x301619d898a9807 0x1bb25fcc04b17f1 0x1adc1b986970aca)) (q (w 0xf02603c8771096 0xc241a943c18866 0x302e31c86649813 0x2f5a606c58b0b39) (w 0x27bc16e4bd7830e 0x304619d8a36981f 0x304e21c843f0b49 0xbf260ac70d10c5))) (q (q (w 0x306634f8c178222 0x1b3a60dc4b109a5 0x1eea60ec2dd0d06 0x307e3058bdd0ed2) (w 0x3086308860d0dbd 0xd1c611c6b30dc5 0x21c449688dc984b 0x1bdc3868876984f)) (q (w 0x30ae2608bde9853 0x1982616c43f0b39 0x1742617c5ef0942 0x18e42f78c3187d2) (w 0x30d62c58bf89867 0x2e0634b86f71701 0x15e461bc45b0dbd 0x182c5f44c398a7e))))) (q (q (q (q (w 0x30ee01f83b097d3 0x1f2261ec02703dd 0x30fe00a801b0032 0x1bca620c4330985) (w 0x12c44a04c438c72 0x311e37b86ce988b 0x1a7c17d4c498d6e 0x313638686ce9897)) (q (w 0x16925d1c8731745 0x10dc5024c4f82fa 0xa943ef4a058866 0x314e14f866298a3) (w 0x167262ac2a50fe9 0x1b8262bc60b0c1e 0x18fc4f44c598d66 0xcfc313894898b7))) (q (q (w 0x314e3178c5298bb 0x135262fcab90455 0x6bc17e4c618762 0x319600d83b298c7) (w 0x135a633c7c70c69 0x9f43b34b5396a6 0xd341c54c6984ee 0x18f40e985d298d7)) (q (w 0x31be37b8c5c98db 0x6c00a80190fa1 0xd241c54c71916a 0xfac08984f098e7) (w 0x26543764c758d3e 0x31de35b86f718ba 0x25a263cc325070d 0x12a42614c7b984a)))) (q (q (q (w 0x317e4f78c5e98fb 0x2c824f0c9e105d9 0x1c0414e829106b6 0x31fe2c585a09643) (w 0xe82640c7c50c69 0x1712641c2a502d6 0x162c2f08b6f08be 0x18e454c4c85836e)) (q (w 0x8cc2cf4c878bde 0x18e45908c869913 0x12c45ed4c878e02 0x17bc1f4840897b7) (w 0x121c249888a9917 0x323e35d86cc991b 0x2e144f4826f1675 0x18f42ec4c9198ba))) (q (q (w 0x27bc31386cc9927 0x6461d4c958456 0x1ba433f85d0992f 0x14fc29c87749933) (w 0x31ce13b8c729937 0x1b9264ec66d13a1 0x14542bd4c9f8c5e 0x2de62548b789943)) (q (w 0x2e9a651c2b105d5 0x22aa5d3c8df0036 0x159444c4ca58aca 0x15742b18ba2994f) (w 0x32ae2f08b969953 0x2522656c111126d 0x9bc1994caf8dea 0x5ac14d828f153a)))))) (q (q (q (q (q (w 0x147423f857a82d7 0xa74148822a851f 0x2a7662e835a8537 0x175a658c29b0739) (w 0x3192659c4f50d0a 0x102a632c3e307d6 0xfa42764cb58792 0xf8c2b184ea996f)) (q (w 0x26341eb84069973 0x27861a589e09977 0x175c2e8826b03ad 0x5dc0bc89d0997b) (w 0x33062508408997f 0x10022c8c6170b21 0x1002661c4090066 0x139c5634cc587ae))) (q (q (w 0x2d6e5ad82d889cf 0x32ba663c1b703d9 0x28bc2764b9d973a 0xf2424a8402945f) (w 0xc84568449580ea 0xfac08984ec95a3 0x332e25c83b49993 0x23ea666c3d70805)) (q (w 0x2aa667c6250a62 0x1baa668c2930122 0x2b72669c64106ea 0x1a344994add86de) (w 0x335626782dc9267 0x32c266bc3d90811 0x2f1443c4cb19572 0x336e2b286f299b3)))) (q (q (q (w 0xf7a601cc030af1 0x1dac1424cdd809e 0xd240dd82ea8ed7 0x33860de82ee99bf) (w 0x338e22d84570b81 0x156c2754c039806 0x63e11b818e99cb 0x339e31c85ef0ba1)) (q (w 0x170a619c6971865 0x1a443544ce98c5e 0x33b619d82d899d7 0x33be30087130d59) (w 0x22a678c0f10381 0xb605580ad005a 0x2ba679c15f149d 0x155c56a4cf58116))) (q (q (w 0x53c136809a95ab 0x113c0454cf782a2 0x29c0568241006a 0x113e03787c28483) (w 0x33e608d811f01ba 0x33ee03c80e30241 0x295a67ec70f15d5 0x1c2c3654cff8d32)) (q (w 0x340e29a84de9a03 0x1ae4682c61f0d95 0x2c4c595839e9a0f 0xd92589c0ff06be) (w 0x2bfa1b2c3610d32 0x1a4c55b4aff8d3a 0x1a5431c8b209a13 0x250e08089429a17))))) (q (q (q (q (w 0x199a574c05315d1 0x14c08e4d0d8c42 0x344607d87c29a1f 0x344e2c5861b0b39) (w 0x2f1a68ac10709dd 0x1904595839d0c9e 0x744179464f94ae 0xd9637d83649a2f)) (q (w 0x2c4a68cc6fb14ad 0x1cc0904d1b8e1a 0x1aa638486a89a3b 0xed268fc5350ae5) (w 0x3f408f4d2180de 0x349603481651a47 0x1ab2693c0f70f85 0x1a4454d4d298bee))) (q (q (w 0x34b629a8bb69a57 0x34be559835b073d 0x6a2698c70d1031 0x4822d3c03f0b4e) (w 0x2c8a699c11b00a2 0x1c044be4b23879a 0x1c5c3c183c29a6b 0x34e652381a89a6f)) (q (w 0x117c1f04d3b85b6 0x188c0d185aa9a7b 0x17442e685d28c47 0x34fe1ba86ec8b9b) (w 0x1a9a6a0c58f0b55 0x2cbc5704d438dfa 0x76a570c1d30c8e 0x1a346a14b2f80b6)))) (q (q (q (w 0x90e121839c9a87 0x2d926a2c4b109a1 0xf2c2684d478d1a 0x352e29686d29a93) (w 0x16126a6c49d0ccd 0xef42654d4f893a 0x13e427f84c4877b 0x5dc0bc82ea89ff)) (q (w 0xe7c18b898e9aa3 0xd2c44c4d53874a 0xea41d684c69aab 0x35660db82ee9aaf) (w 0x1434287810109dd 0xaec61d4d5b8d22 0x21e26aec2df05b2 0x2f41d34d5f898e))) (q (q (w 0x22245ca881a9ac3 0xeac2ee85ed0c06 0x34fc44c45ed875e 0x934189822b13b6) (w 0x223c1d586cb0d9e 0x142c2868511075a 0x226269fcd5b10fa 0x2b6c6b04d638dfa)) (q (w 0x142c2878d6589a6 0x34fc49388809acf 0x226269fc50b0a1a 0x1c4444086f513b6) (w 0x21f41d683ab1a7e 0x1c1c4934d3f9ab6 0x27ee1d589fb1102 0x27ea6b4c53d19e5))))))) (q (q (q (q (q (q (w 0x21e24fdc50b0a1a 0x1a3444c89fb1ace 0x27ee6ad887d1a7e 0x55269fc6410ddd) (w 0x35826adc6ef04e2 0x359443c4d6181ca 0x21f26b3c3ad142e 0x143c6b34d6b93b6)) (q (w 0xcec6264d678a16 0x142c2888d67106a 0x359e06b8d56989b 0x5cc285850d0b01) (w 0x313662688810e2a 0x20d26b6c3cb1109 0x2e660658b99138e 0xd14117821d0f39))) (q (q (w 0xb1c1c683490696 0x1ffc195815f070e 0x35be1558419111a 0xc8437b8d55070d) (w 0x134a6aac6d10d96 0x147c66c4b999732 0x2e646b9c8791ae3 0x22226bac50b0a1e)) (q (w 0xd2c2ef88991262 0xea444783870b3a 0x186c30f8885075e 0x1b3c3658321049a) (w 0x142c28685110e16 0x160a6bbcd751102 0x1f8c6bcc70b0946 0x14346bb815902b6)))) (q (q (q (w 0x21346ba88810a16 0x313443189fb112a 0x224603c889093f7 0x310a626c49d0afd) (w 0x18dc2e488890d2a 0x22641d784130756 0x35d637b86ee9887 0x2a161d683ab1509)) (q (w 0x36c041832d0281 0x1ad43ce8737043a 0x138c17286751ade 0x22343ff83ad0756) (w 0x10641d7800f000e 0xd2c1a48123000f 0xd240034083868a 0x1742003c3450696))) (q (q (w 0x14c45cc40db87ca 0x50644780c70036 0x541898531188d 0x24c0a083a70256) (w 0x20c3f1816502aa 0x226435b8343111e 0x57c43c8a850696 0x20e1d683ab1a06)) (q (w 0x19d43ce87bd1885 0x138c29a82e505d2 0x226404186b71236 0xd0c1a4834b068a) (w 0x10641d783ad0756 0x50604c81548107 0x4aa39bc5e50b41 0x20d416c82b90576))))) (q (q (q (q (w 0x35841c383210656 0x2bce34a8af29733 0x310e1d683ab13b5 0x57c0418b991ae5) (w 0x20e42689fb10c6 0x3122623c15f070d 0xc845cc8cd90a2a 0x1cec3b14b99870e)) (q (w 0x1ffc47c832301ea 0x340e007800d111a 0x147c43c84b11ac9 0x358416c4d658a2a) (w 0xbb41548d6519b2 0x1ffc10e873d01ea 0x21f4007800d111a 0x286c68188350642))) (q (q (w 0x361c3838b0462 0xeb4007c3031775 0x361c3800d075e 0x22625ddc4b11201) (w 0x2faa006c00d1732 0xd0c1a58899194e 0x218c440815f001a 0xaac33a400d90fa)) (q (w 0x329e1d783ad1733 0x213444080830019 0x122c2bf400d93f6 0x15fc24880148107) (w 0x340e0808553120a 0xe9a6b2c54f0105 0x30c2681c88f1a06 0x12445464d778d36)))) (q (q (q (w 0x223c6b28d030036 0xeac2714d0382d2 0x267443c4d65875a 0x1e408c80cb01ca) (w 0x5a46b280ed0752 0x27ec0068d0310fa 0x19d43d587b09af7 0xd2c1a282e50a8a)) (q (w 0x336409f8139070e 0xea41d68413133a 0x137c43c8419075e 0xe9c05e811a8827) (w 0x21f46b280ed1af6 0x27ec00681691a06 0x18fc2aa86ee8833 0x6c00a83a68f57))) (q (q (w 0x223c221848b1a07 0x35f637f89b29af7 0x36006852d0831 0xaac6bfc0d71389) (w 0x21e428a8bc49b03 0x3620c800d1b07 0x10662c2846b02a9 0x206a6c2c3130255)) (q (w 0x6940cd88850e6e 0xe9c6c282df02fa 0x361e6b083af0752 0x30c6c4c1670235) (w 0x361e6b08d871b17 0x35840b38a850235 0x2b626c6c00d1b06 0x59c6c6887d0202)))))) (q (q (q (q (q (w 0x360c6b08d8b074e 0x1a6c2784d83801a 0xea40c287369b17 0x9240d34737875e) (w 0x363e2e088889b1b 0x4826c8c2a112f9 0x20408e4d9382ce 0x1cdc061881b1b2b)) (q (w 0xf2c1e68885074e 0x358426c8d87106a 0x59c03c81209ac3 0x35c44404d87874e) (w 0x361a6b8c87902e6 0x21f26c3c11b0186 0x3b40808d9789c6 0x25026ccc3ad0756))) (q (q (w 0xeac5ca49418d36 0x35c46c34d9b875e 0x344fd8d831ac2 0xeb46b0887916ee) (w 0x360c00689fb0752 0x354e6a982de801b 0x5026b0c3cb09a9 0x156437741418aae)) (q (w 0x18fc2b386ee9b07 0x33166618cc49b0f 0x19d26cec33d0d99 0x367e1d783ad0d5e) (w 0x2cec5ce85670029 0x4ac11082250626 0x1adc37a868d111e 0x1a046c286ce8443)))) (q (q (q (w 0xe9c383852d15b6 0x2e761958386844b 0x39461d82dd106a 0x12c46b54da1874e) (w 0x22641a58da109aa 0x4ac110815f0626 0xeac112888101ca 0x1322110c3a7075a)) (q (w 0x8961d483ad01ae 0xc4c1128b5b1069 0x334a112c12b0a3e 0xd2c1c244c98d6e) (w 0x21e411283a69ad7 0x3444a88630442 0x1612110c84d13f6 0x540b485571af6))) (q (q (w 0x4ac18e86cf0a5e 0x88444087071b0a 0x3444a89fb111e 0xc6c0954221874e) (w 0x168a110c9fb0442 0x22141d783a9030a 0x186c4ba881b15ce 0xe7a112c7090d9a)) (q (w 0x89441a4d7b82ce 0xc4c18e831716b6 0xe9c110812b0636 0x886006889513f6) (w 0x896277846d09e1 0x24ca18dc1651399 0x147c5e2431d8c02 0x59403d811693f7))))) (q (q (q (q (w 0x351e37a8d469b0b 0x351c6d0cc431131 0x5a40a381451102 0x351e06180bd0236) (w 0x13bc05e81470235 0x21f406180c70d22 0xd2c1c340c39a8e 0x22540618220828f)) (q (w 0x111c26a400d801a 0x1db414240c389a6 0x22246cd881a8443 0x351e141838a850b) (w 0x154c6cdc4df10f9 0x368e1d683ab0a6a 0x13b22f6c5ed1099 0x1a921f8c10f07e2))) (q (q (w 0x17b46d2c7050d22 0x369e02d84f08bdb 0x626b1cc431ac5 0x14342338da9892e) (w 0x5526d5c5810b0e 0x25c18b816901fa 0x14ac00c812b0aae 0x14542858bc510f2)) (q (w 0x2f164408017111e 0x2f1444781691b55 0x2f1600688810e22 0x27926d5c3cb0b51) (w 0x1a346d04dad836e 0x32c1644daf8d4a 0x2f146b189549b63 0xb622f6c5ed10fa)))) (q (q (q (w 0x2bb426c86890d8e 0x1c1c54bc581ce 0x310c37b8898800f 0x145469685769ac7) (w 0x62696c4b109a6 0x12c45cf4db38ac6 0x1aec288812a9b6b 0x20d40738d2c8a23)) (q (w 0x21e41a583870656 0x34b60af887d13f6 0x14346d94db79132 0x36ce1f58db509da) (w 0x30526dcc3590735 0x4146d94db79b6e 0x358c37b8db69b67 0x102a6b1c84d001a))) (q (q (w 0xfac4c64db7890e 0x36ce4478db29b77 0x35c4065806f0231 0xeb46d98879098e) (w 0x34b26b8c1050752 0x2eec44c4d2d89b6 0x35cc6b888631a5a 0x34fa696c84d001a)) (q (w 0x25c00c4d718686 0x1b3c0aa850b0a62 0xc84195886306ce 0xaac65382c90d5e) (w 0x46406580e7106a 0x20d2285c0fd111e 0x81c1c3819d0656 0x177c0d782e9110a))))))))) (q (q (q (q (q (q (q (q (w 0x22242e085c90bba 0x9d4141881b0c72 0x1bbc3f1862f000e 0x59c0a2816510c6) (w 0x48c1d7850b02b2 0x22640378d6510f2 0xeac26f853513b6 0x5642bb4007875a)) (q (w 0x27ec003450b8a2a 0x22540068d2d10fa 0x1e6b1884d0bda 0x4ac1a0850f1231) (w 0x1b3c3658313049a 0x1c2c1bc852d0a22 0x1c440800d002e 0x5b454281548bdb))) (q (q (w 0x4ac1b180950a1a 0x1c3c36783131656 0x223c29685ed10c6 0x5c28880071102) (w 0xcec6a945ed801a 0x355c06580d7106a 0x34b6447870f02e6 0xeb41d584131ac9)) (q (w 0x220443c8d2d10c6 0x104e003884d0bda 0x16022f6c6810d9d 0x271a696c70f02e6) (w 0x154c4a64d538196 0x34209887d020a 0x462003c0071102 0x1bc691400d81fa)))) (q (q (q (w 0x12441e384028827 0x25362a88d4e8923 0x348e387833b12cd 0x1b2a6abc19d05b5) (w 0x99432e4d639b3e 0x127438585869b67 0x39c1e584d89b7b 0x37060b48dbc9b7f)) (q (w 0x370e24e81690b0d 0x37415d84b90191 0x267c00c40c981f6 0x27bc624499f920a) (w 0x371e040840a9b8b 0x340a6e4c6bb0535 0x56c1c64d038032 0x323e30f8c8e9b97))) (q (q (w 0x370428a852d19b1 0x340e4478d0299b3 0x267a6e6c2630cc5 0x1bc08283eb0922) (w 0x267e06581188923 0x16b26e7c4b51ac1 0x1c3c4bd4dd18b1e 0xea41d68b769ba7)) (q (w 0x181440d4b7790f2 0x119c23486ee9bab 0x376603c84029baf 0x376e34d83e90bb1) (w 0xe9a6eec34b05d9 0xd0c0a84ddf81be 0x378e25c89409bc3 0x221a6f2c0e51bbd))))) (q (q (q (q (w 0x36bc4404de78102 0x34ac43e860119b2 0x121c3324daf8e0a 0x199c234865e9bd3) (w 0x132637b84c89bd7 0x1dae44687ff0ed5 0x272a648c6f71921 0xf2c2004ded8196)) (q (w 0x37be1f184870bf2 0x279a6f8c17d0b61 0x37bc6814df382be 0xe9a6fac5310a52) (w 0x1cdc41a8cc30192 0x102403780811036 0x225400383e3090e 0x17bc1424df79b5e))) (q (q (w 0x37dc142c5dd0c0a 0x340c4268df5110a 0x21326fac5310a52 0x18fc32e4285850a) (w 0x377c6b04df78dee 0x102c34283e70062 0xf2c2d485b10802 0x37e61f284089bbf)) (q (w 0x177c40d88890102 0x37ee6d788950bca 0x377e243861f1bbd 0x276c30d8df71131) (w 0x377c4428dfb0b3a 0xeb41d58285090e 0x336444083af0752 0x24c120831a850b)))) (q (q (q (w 0x37d4142887c9bbf 0xa1629885291a06 0xe9a6fac06f0849 0x1dc1d34df780de) (w 0x375c3314dfb80da 0xa1426188789baf 0xa161d483ad0a2a 0x5426fec1d70ba5)) (q (w 0x35bc431836702ce 0x137c44c80ed0a6a 0xeac65389db1aca 0x22044268007075a) (w 0x9c46e24dff99b2 0x55c142888f1aea 0xdd46e24007800e 0xeac26f8535000e))) (q (q (w 0x20d414283ad111e 0x22046d08a851bfe 0x177c2ce400799b2 0x832138c3af0752) (w 0x17740408c8b0caa 0x167440d888902fa 0xea439b82710b46 0x2254003887d075e)) (q (w 0x23ea138c61b1b5e 0x329a32ac2850dee 0x213466c88811ade 0x1dae117876a9adf) (w 0x358a53ec2ab14f9 0xaac1428d6f182a 0x2202138c271109a 0x306a4fdccd913f6)))))) (q (q (q (q (q (w 0x20d46b98d6381ce 0x3364440888504e2 0x9c6003887d050a 0xa146b189fb10f1) (w 0x1daa003c00710fa 0x5841c2825103c2 0xb1c6aa834b1422 0x1b2c3598321182a)) (q (w 0x329c6cf88990da2 0x1c41a82ab0caa 0xa144268cd91102 0x3512003c2710c3e) (w 0x37d420342718796 0x223c6328d031556 0x12dc5134285800e 0x41c34f82850cab))) (q (q (w 0x1f92142c9d3000e 0xe9c15f84b91282 0x41c142808100de 0x12dc2774285800e) (w 0x1c34f86548ed7 0x21342498d02909b 0x1e4205840708ca 0xa161428007020e)) (q (w 0x16a2426c0e71abd 0xc41d349fb8d0a 0x1a1c15f80530b5a 0x289e00382f705e6) (w 0x329e2d68d8d0b51 0x37cc4404cd98d0a 0x178c2e2852d03c2 0x5f42d6858f1112)))) (q (q (q (w 0xcac1d783ab059e 0x16b40658a1c9a8b 0x289c1548687023a 0x226434c8373126e) (w 0xeac27189db01da 0xa1443e8007075a 0x14f459a8898943b 0x287441a84df000e)) (q (w 0xa1443e83ad0756 0x2a144884a1d9102 0xa1650e828510fa 0x206c66c8d4509a1) (w 0x131c43c80df1bf6 0x5a408d8ad90196 0xeb450e83a90582 0x32c4264a27850a))) (q (q (w 0x1f8a426c3a9075a 0x5c41c6881b0506 0x46c190819d02b2 0xadc42682d905b6) (w 0x28740038a27106a 0x21e406f8df6944f 0x46c56c80cb098e 0xeb4513886302e6)) (q (w 0x28761428a1d0752 0x14407c8079074d 0xa160038285143a 0x373a50ec1cd0411) (w 0x1bc08f4a2781be 0x22526a2c103150b 0x17e4003828512c6 0x3b40838d96850b))))) (q (q (q (q (w 0xe126aac3ad0756 0x1c2c4b34d5f8686 0x363634f82fc9adf 0x1adc30f86f70d95) (w 0x367e0d785c49b2f 0x14f444c863913e5 0x137c003869d0a6a 0x27ce1d683ab1112)) (q (w 0x226407681af1269 0x276c2718b17126b 0x177c00383ad0756 0x24d42e249f393e6) (w 0xeb41d589db09c6 0x1aaa49ac007075e 0x1c34989350bba 0x24d42f98888926b))) (q (q (w 0x1c4f988950d26 0x206a49ac285110a 0x2a4443e49f38e6e 0x142c2684da1926a) (w 0x36846f28055023e 0x12c427784f10a6a 0x21f400381070d3e 0xd841794935926a)) (q (w 0x27ce04089f29b43 0x179444481cd1035 0x35ca6d7c0070bbe 0x34244404935926a) (w 0x371a684c007126a 0x22142f2881b093a 0x225449a8881050a 0x27cc44a4dc59a12)))) (q (q (q (w 0x27ce14288851a12 0x2b02684cd99023d 0x373e49a888113e6 0x1f8c4f382831ba9) (w 0x5640b9817110c6 0x24d444089f31a12 0x17746e247e39b9e 0x27ce29684d0926b)) (q (w 0xb6a684c1cd05f1 0x5f416d4dc581ce 0xebc1d4884d0b42 0x20d415b8285110a) (w 0xa1649a80070fc6 0x4723f1c1690235 0xbca019c033007a 0x9d41c2484d9abe))) (q (q (w 0x1a7c53f49358686 0x2f9e34c8be69b9f 0x5a42bf83ff023d 0x368e6d1852d050a) (w 0x1124681855b1b35 0x1bac365853508e6 0xa141d683ab16ca 0x1bdc35b80070d32)) (q (w 0x363a6cdc00706e6 0xd0c379862f0c8a 0xcac2bb83870a6a 0x14c42948d0302be) (w 0x1a6435b8d9b0a2a 0x220400383af0756 0xf146814d8f9b46 0x12c4277855d0ac6))))))) (q (q (q (q (q (q (w 0x22644ed887d0d3e 0x1c1d683ab1b1e 0x363e6d18881050a 0x281c4ed869f10f9) (w 0x39c5238b151132 0x22046c78835056e 0xeb444783ab1b46 0x39c6024d8f800e)) (q (w 0x11b42948d029b37 0x13bc27884d30186 0x340e003869f0962 0x2c4e0b9870f1625) (w 0x223c1d589db1102 0x37926d1c007075a 0x12c42788d0307d6 0x218c6d1887d0d3e))) (q (q (w 0x2522681c0071b1e 0x9ac595822b0486 0x1bec17b82f3057a 0x226434c83611a32) (w 0x223c6c788631a06 0x1a4c54d4243800e 0x1a1c4c885d69a07 0x179417c88891036)) (q (w 0xf344428daf0bbe 0x1c35588950796 0x363e12185dd050a 0x225444485df1ad9) (w 0x1c6c786930d3a 0x1c6aa8243050a 0x22263498ab48487 0x35ca6aac5150da1)))) (q (q (q (w 0x37416d4d6d8486 0x20408f4d73833a 0x1f8c1218b769b1f 0x220414280071126) (w 0xf3c1424b779ada 0x379c08e4b7796ee 0xe9c03789109b47 0x36640198da301ba)) (q (w 0xa145bb8d6d1102 0x21e2019c007056e 0xcc41a82431ace 0x90e2aa8c5a8067) (w 0x1722142c3090709 0xc241c345c9835e 0x316e0ce89f896ef 0xbba03ac0750805))) (q (q (w 0x6c3e54d6791ea 0x35b64538019002a 0x366606e80e30f95 0x13b427783f31995) (w 0x2cc4f64ccb8d36 0xbac66f82ef068a 0x67415c82d69b5f 0xa2614489589bab)) (q (w 0x25660e4828d0415 0xf5a6f2c69d05e9 0x17421ebc03d099e 0x13e420e4de78d2a) (w 0x1a6c6224df5887e 0x282634e8a08988b 0x37de31c86950bb1 0x37ee1a7835112d1))))) (q (q (q (q (w 0x8226ffc03f034d 0xb54700c20d04c2 0x9640df4e0393de 0x2c72702c5c10b8a) (w 0x3643944b1d8912 0xc5c0954e0781a2 0x36a62428da8862f 0x8aa67fc99519fd)) (q (w 0x1b3c365824d061e 0x382e07f82f29c13 0x339243dc87b0591 0x53a672c697096e) (w 0xac38e4e0d862e 0xb2416782ab055e 0x14ac4a3471d8982 0x3c45d28190928f))) (q (q (w 0x1d9c3b187250e9a 0xbbc02784e29c1f 0x115c1f04e1181e2 0xd2c29e89bc9c27) (w 0x38560b28116937b 0x202270bc7750f61 0x178c2ef87f718b6 0x2c060718b009c33)) (q (w 0xe1a70dc35f0ff9 0x3a45a44e1d8686 0x25be089896e9c3f 0x19c31b87b30e59) (w 0x170c2e2828308be 0x1fda3d9cb7103de 0x44417c4e218c0a 0x18743db872e9c47)))) (q (q (q (w 0x2ecc2d0843b00ce 0xa0c2fc872f9012 0x140bb8b7103de 0x8440bd81750016) (w 0x1ede2ee86050fee 0x147c47e8a2d1009 0x1edc3fe8c050196 0x3fc33d8a068f6f)) (q (w 0x14f42bb851509ae 0x57c2d38af7100a 0x39c6e287fd148e 0x203c3db88031b36) (w 0x317a3dbc605056e 0x2c7c5818c5d15ce 0x1adc15b880f0dee 0x1ede30287b71026))) (q (q (w 0x1edc403880f1625 0x202c67486629627 0x2c002872e98bb 0x846108817b02ea) (w 0x84430f85e718b9 0x9d414187d90946 0x5dc3858b7103de 0x201c2ee817b02ea)) (q (w 0x388458987fd0f6e 0x1cbe0718b4a8423 0x1ede08180f90f59 0x82c1048369131d) (w 0x1eb40e5806d05e6 0x84440780dd01c6 0x316c15b8da29627 0x2d22589cb131697)))))) (q (q (q (q (q (w 0xadc58987b701c6 0x37407187ac9627 0x18bc13987d89693 0x2dc42e182750506) (w 0x5ec0bb8c050ffa 0x202c70c8b130fee 0x9ce68188110d3a 0x2a4330803708a1)) (q (w 0xa0c03187d90942 0x30143fe8b7103de 0x5dc135826904c2 0x2c4c3fb821102ea) (w 0x386415b82db043e 0x340c408869d1016 0x3fc582403784e6 0x1a7456e4037806e))) (q (q (w 0x182139c2b704d3 0x7bc2e2806307b2 0x1edc3d682f304da 0x5d40bb80dd01c6) (w 0x202c2f1803702f6 0x1fdc681881104e6 0x7445a4426d9626 0x167a01bc03704da)) (q (w 0xfa457e41d18c36 0x9ce2f2880904db 0xf1c25c8a130035 0x187c2d585a91876) (w 0xfa40ea85d10c76 0x163c34e880f04e6 0x178c40585e51012 0x11466aa84c284e7)))) (q (q (q (w 0x8ac40186bb094e 0x16a40d183b90796 0x20144f7861f0b56 0xdc15b880f04e6) (w 0x1794404858f0422 0x2c4c3fb85e31016 0x2b2139cd031022 0x1e823dbc4a302e2)) (q (w 0x132c2bd84a90866 0x201c28f815f098a 0x1ff414187d90f6e 0x17142e1845f06be) (w 0x75402b88031016 0x5ec0658b4901ce 0x2dc413a880d0ffe 0x5d40bb81ef00c6))) (q (q (w 0xbe458987f704e6 0xb623dbc2fb056e 0x5bc3fe83870642 0xa0c70d47ff82b2) (w 0x1edc08b87ff0fb2 0x2dc415b82fb0686 0x5d40bb81ef00c6 0x1ede58987f704e6)) (q (w 0xd7c3ffc70d0739 0x9d401b880f0666 0x9cc58987f716e2 0xa0c66087d8806f) (w 0x17141ec80370ffa 0x5ec3db869d1016 0x7bc0318b710422 0x1fdc139817502ee))))) (q (q (q (q (w 0x138201bc0ff1626 0x163c6194211928a 0x1ede312894884e7 0x203601b8cbf0ff5) (w 0xb6a4a2c69b1979 0x3b44884a138d12 0x5e40bb82ee95bb 0x2b740318bf495fb)) (q (w 0x1814589c7f715fa 0x2dc601b87fb0bba 0x2c4e01b8b130ff5 0x1b40b48b490235) (w 0x1fea56ec0ed15ba 0x2b7656e803715fa 0x2047014afd9626 0x187c2d58af515e2))) (q (q (w 0x2c4e404819d101e 0x16a431e89ef1ab9 0x219430f865d1692 0x202c404849d0b1e) (w 0x2b743fb85e30bca 0x20444078b7115fa 0x358256ec70b14da 0x1a5452b4afd8962)) (q (w 0x178c3d94b498c72 0x5d4005800502ee 0x1f62002c21502f6 0x11ec250857902c2) (w 0x186c30f8bb28017 0x1374302800b0cba 0x5dc2e185c50c5e 0x177c589400b82f6)))) (q (q (q (w 0x143fb800b0bba 0x2b744038b83100a 0x204417783431026 0x5dc01b87fb12aa) (w 0xa84658400582f2 0x203c19d839d15ce 0x2c00287fc8017 0x354440986b70686)) (q (w 0x3542002c0370ff6 0x202c5a4817b8686 0xdc3fd8813000a 0x2c6e4839c800b) (w 0x1ff40bd833b101e 0x1401b87fb197e 0x2e2c78c30800b 0x1201bc80d1025))) (q (q (w 0x1bdc01b417b8e1a 0x16002817b0ffa 0x13d201bc5350ddd 0x19f46e2417b8d02) (w 0x1a5437642158d56 0x40456c8cca8f67 0x4044a047d982d2 0x2b762398018901b)) (q (w 0x47a589c1c91925 0x36e25b8c16700c6 0x2bbc1994bb382ce 0x37a2199cd2f1566) (w 0x1a3c2f94aef8c7e 0x30c619582c68be7 0x5d40bc81730ffa 0x1c2c4ae80050ff2)))))))) (q (q (q (q (q (q (q (w 0x317628a8a1498b7 0x266a62fc0050ff2 0x317c62d499b8642 0x20408b4c5b894e) (w 0x5d40bc82ca98bf 0x201a649c0050ff2 0x1fe42538c5b142e 0x32c5474c5b800a)) (q (w 0x32c619587fc951f 0x5d416383211af6 0x35441a180050ff2 0xcac3fc4cbf82f2) (w 0x15642c04cc1800a 0x19045954ce982d2 0x284437b88129a5f 0x5dc65f870d0ffa))) (q (q (w 0x2ca265fc0050ff2 0x193a2f6c52d0bda 0x330431387fd06b6 0xc8440786991292) (w 0x56409f85769653 0x32c4190880f1562 0x1fe459488130a7a 0x5e416382cb000a)) (q (w 0x1fec00287f902ea 0x119c2c34b29997e 0x1ff400c81731a5a 0x1eb44f9832b0892) (w 0x39406f86810d72 0xc842f68d4b0d9e 0x14b400287f9101e 0x5e45948807058e)))) (q (q (q (w 0x1fe462d880302ea 0x17b63858587800a 0x4fc09b8a631025 0xb1c19587fd0df6) (w 0x161c2f688071926 0x143fc817502f2 0x115c33589da8b0f 0x11ec2bc45ed9872)) (q (w 0x161c67588048ffb 0x163c49f48038e0a 0xf3c03c8406900f 0x24fe07d8de29027) (w 0x13b44c684b715b9 0x1eb40828ae91282 0xfa42e88813127e 0x2014407869b0b1e))) (q (q (w 0xbbc3fd47ad8b0e 0x5e40bb80ed020e 0x19220bbc587100a 0x161e32f866708d2) (w 0x20442f287ad1011 0x18945e347ad9006 0x2016065811a8ff7 0x2d92404c23f054d)) (q (w 0x128c2c2480f8686 0x5dc6ca481382e2 0x202a56ecc930196 0x20442ee85e30f5a) (w 0x1eb656e87f71006 0x2fd403181770239 0x2b743fb82cb0196 0x5d400287f902f2))))) (q (q (q (q (w 0xebc2c640058f5a 0x5de1d7842e82eb 0xf5a0bcc3af0f2d 0x1bdc5a443af888e) (w 0x10be0738d9887af 0x2c222c6c5df162d 0x177c61a47978bbe 0x1fde1528bae8f5b)) (q (w 0x25ba2e6c68f0b99 0x17c44ac468f8d3e 0x200e3058df48ff3 0x201a405c5f11625) (w 0x177c5ff48078bd6 0x2566614891e9023 0x2d424b7c0131589 0x1a6463b4ac581ce))) (q (q (w 0x2c4e34a8c8695bb 0x2a72199c7010665 0x1a745704a9d8e02 0x2ca62f08b6e95c3) (w 0x193a5a4c5e118fd 0x19e42ec464f8df6 0xaec6b945d58baa 0x25be038896e8bb3)) (q (w 0x2812589c4231625 0xdc45704a05886a 0x2d4634b8c9095c3 0x2dbe203803d1975) (w 0x2ebe2f185e5118d 0x2fd63f685df0fdd 0x107262dc18512bd 0x280263bc5170a3a)))) (q (q (q (w 0x6c64b4a018b16 0x32462ef8a00990f 0xbfc0598bf913d9 0x7b416582c704a6) (w 0x6dc15589ff05de 0x8c416349ed800a 0x6dc15589ed03da 0x27b400f82ca93db)) (q (w 0x7bc17080070556 0x162c0db85e113db 0x2ca43068c93830a 0x32c60bb8674992f) (w 0x34da65fc18d0595 0x1be44f44cc1800a 0x189c14f866699d7 0x35465d586ca9a6f))) (q (q (w 0x19f444381690241 0x112622486d29aab 0x2f924aac70512a9 0xc041754be58d32) (w 0x29042e14d5d85fe 0x35ce12a82531483 0x1ece35b86fb0f65 0x1a2a61fc8cb187d)) (q (w 0x1b4a6ccc6b70d32 0x30fa6cdc627067e 0x2cca6dcc5270a5e 0x27a4320824d1c12) (w 0x1b2c3128c3f0a96 0x232c1218db91256 0x72c1044db98d6e 0x17bc2034dc980da)))))) (q (q (q (q (q (w 0x41407d87ce9bc7 0x37d62f2882e9bd3 0x380e00b801301d5 0x38663b987a70a89) (w 0x55a70dc89911ba 0xacc17741578256 0x8bc0c94e2181de 0x389e3a481929c4b)) (q (w 0x46a68ec0e31a39 0x3712714c0fb01ba 0x241a69cc0e71a72 0x26b2715ce1f0d12) (w 0x191c37949ad81ce 0xe5c0ff81209c5b 0x38c6040820a9c5f 0xb7a717c0e71c5e))) (q (q (w 0x38d60738e338676 0x38d407381f71b25 0xec403689c283ef 0xb6434482bb09aa) (w 0x38ae0fb8e2b01ce 0x38ac71782011b25 0x7de0738e3503ee 0x1872100c6151549)) (q (w 0x19bc2d0859d046e 0x5400d801c954b 0x2aba6c9c7f10032 0x12c07a4aaf86ce) (w 0x13b2715c2ed05d6 0x2aa2028c05100aa 0x1d2554c69b07d2 0x1ac6664075879a)))) (q (q (q (w 0x150436f4ccd8026 0x23cc3704e2f8d62 0x38de3ca83e09c6b 0x25a271ccbab0afd) (w 0x38ee00285410a86 0x38f624c848d0029 0x15da71fc6f917c9 0x28c221ac579086a)) (q (w 0x1455e4a31800a 0x21fe002887e957b 0x2d0a5b1c00516c5 0x1438b4b43800a) (w 0x4600280108e2f 0x27aa38dc0050e35 0x1439449eb800a 0x1c7e002871e8e53))) (q (q (w 0x1d9a392c0050e49 0x143b44767800a 0x1d8e00287628ed3 0x1d7a391c0050e45) (w 0x1410e475f800a 0x30060028c00843b 0x25a263dc00518f5 0x146344969800a)) (q (w 0x2f560028bd498d3 0x2f7a615c0051855 0x1460f4bdf800a 0x36be0028dae983f) (w 0x1c726fdc0051bf5 0x1443d471d800a 0x381e0028e0690f7 0x82a002c0051c1d))))) (q (q (q (q (w 0x2af2707c06d0396 0x1d6c0e04e418312 0x177c42c4e438e4a 0x17a40054e4590ae) (w 0x391e39287668017 0x1e84724c28112d1 0x39362bc84351c97 0x1982727c1af0405)) (q (w 0x1cb2728c249047a 0x1c943a7472d8e2e 0x1d5c0df4e538322 0x150c3724e558ec6) (w 0x300427e8e169caf 0x14f43724c018cea 0x5400c87d69c2f 0x197272cc8c10036))) (q (q (w 0x107272dc6250926 0xd146344e5d8e52 0x13ba72fc387071a 0x398625c869f0216) (w 0x1274731c61f0ccd 0x112622384489ccb 0x1b3436986b90a65 0x39a60c282ca9ccf)) (q (w 0x81268ccd2f1a31 0x1b2a697c20b0062 0x41c17b4e6b8d06 0x39be344867b1cdb) (w 0x394a6e7c1071b9d 0x39c616382c9004e 0xb1a4a9c71b12a5 0x14dc3cd4e738312)))) (q (q (q (w 0x95431a4e758a76 0x2c940e28a0e9cef 0x1a746844a0f85e6 0xf3407284d89a13) (w 0x39ee0e685da9cf3 0x39f62f282a11055 0x184c30a849d0cb9 0x184c30c86cc9cff)) (q (w 0x3a0e1b088de9d03 0x185c30985e91b55 0x2d5e34e8b569d0b 0x232c743c5e70ba5) (w 0x174c02f85d09d13 0x1e02745c6170c2a 0x2d6c16c868b0182 0xf82746c6170c32))) (q (q (w 0x3a02747c79b0f1e 0x2d6a1c7c38f0726 0x6dc1754e918cfa 0x3a560db81f09d27) (w 0x3a4a542c1051509 0x2ec0904e938556 0x3f43c04e97823e 0x3e408187809d33)) (q (w 0x3a7647c885c9d37 0x36aa74fc0f11cb9 0x34a26d5c6170c26 0x147c2bd47138e26) (w 0x10a472c815d1d43 0x36ac453842d0846 0x185432e847b1cfe 0x10a41528d930c26))))))) (q (q (q (q (q (q (w 0x39fe2fc8423085a 0x39fa751ccc710b9 0xbd442e4e7f8e1a 0x47c08287809d4b) (w 0x39fc4654ea79d2e 0x211419d82d69cff 0x9d40f6817d030a 0x3aae06f87809d53)) (q (w 0x3ab617a8b2f05ed 0xadc17d8b2f05e9 0x3a5c67d8e98965f 0x3a540318167023e) (w 0x217473f82750bc2 0xe5c5654e999056 0x88c60881a91d22 0x89c74c8b2f056e))) (q (q (w 0x39fc2c985b3071e 0x7b40d78e0a872f 0x6142f0838f04ea 0xe5c422882b1cfe) (w 0xe5c42281851d46 0x20ac73f85e104ea 0x1a5437543978542 0x38de3948e369597)) (q (w 0x294617e83d914a1 0x39fe30986190d95 0x232a748c33b1d01 0x3a660be81850b56) (w 0x3a8e30b861303e6 0x3abe2d58dff0b51 0x3ac630b86130446 0x78c4af80cb0241)))) (q (q (q (w 0x3aa403182a11056 0x21740b38eb1187e 0xb042e988ef0d3a 0x10a421686171d46) (w 0xa8441586150846 0x3a8e13a839711a6 0x3a8c0d78e9903d9 0xa84415861304ea)) (q (w 0x3ac44654e998c2e 0xb041508e991cfa 0xe5c46985cd11b6 0x229a73ec6150c2e) (w 0x17bc4694e9981a2 0x3a6c4c24ea3872e 0x3a8c73e49858f02 0x3a6e07784e09cfb))) (q (q (w 0x3a8e34e80ff05f5 0x21141cb88d3071e 0x38c3c04ea99cfa 0xfb45418eb381ba) (w 0x17402c81569d6b 0x3dc08d4eb7802e 0x15c0ab4eb981ba 0xeca75dc01700b6)) (q (w 0x3ae60b38cfb1d72 0x211275ec0dd0255 0x3ada75cceb91cfa 0x10b4114891b0a6a) (w 0xfcc45a83d9071e 0xe3e1cb88d31d72 0x15473e89ad1089 0xe3c4538eb900ba))))) (q (q (q (q (w 0x75c02d8d0e871f 0x18542ed85d103fa 0xe5c4698617044e 0x21140738ea9071e) (w 0x19f4676438f9cfa 0x39f442280e7071e 0xe5e29986d0871f 0x108c30c8e910e1e)) (q (w 0xe3c4d6c613085a 0x211419d8e7d108a 0x16c564438f9cfa 0x185c30a85cc9593) (w 0x1864252868a8b9b 0x41c08f4d0f8c2e 0x128c385865c9cfb 0xa9c30a86131d53))) (q (q (w 0x3ae61138223071e 0x294e30a861914a5 0x343e42282b71a1d 0xddc0eb85691d75) (w 0x17546f3869d0d36 0x10a411486150ba2 0x89c75c8617085a 0x10b475b4ebb871e)) (q (w 0x3afe113822906ee 0x3b0601e80bd0765 0x297c07681510636 0x12840b2807d0816) (w 0x10a426d85691d7e 0xa9c75c88c1085a 0x237c75d83d90446 0xe3c113822906ee)))) (q (q (q (w 0x1a6c1f98dfc94bf 0x89c30a8a5f116a 0x29e252fcebb0c2e 0x88c153807d01fe) (w 0x297e52f8227071e 0x17940f681851a1d 0x129c4538e851196 0x173446d8a5309be)) (q (w 0x1a542e981af07b2 0x22d22e6c6150c2e 0x3a2c0eb85cd07d2 0x3aec52f86950ba6) (w 0x20ac13a86170c2a 0xadc69c45cd844e 0x17362f785cc94a7 0xa8c3f84a5f8be2))) (q (q (w 0x16aa6fec1611a1f 0x8a411388cb1296 0x2d5a4a5c6170c26 0xe2a5abc6170c2a) (w 0x21741a58eb982be 0x9d452f88df16ae 0x17341c788731182 0x3afe52582ea9d77)) (q (w 0x1bcc761c3431d71 0x18644608ebb0d2a 0xe3c43982750c2a 0x185434a8cea9d77) (w 0x2f40954ebb9d76 0x56407682df02a2 0x35ac1c582f10642 0x3aec46f83770696)))))) (q (q (q (q (q (w 0x8a411381af03ea 0xb842e68275085a 0x3ad275dc38f10e6 0x237c1a5838b02b2) (w 0x3aec2e985d50d2a 0x173413a86170c2a 0xe1275ac38f10e6 0x21cc13a8ebb8656)) (q (w 0x1a543794ec5871e 0x18641a1834b11be 0x3b144224ec78c2a 0xe3c4398ec71d6a) (w 0x211275ac5cd0be2 0x12c44f94ec58656 0x3b1e4d484ee93e7 0x3ad442e85f116ad))) (q (q (w 0xd2c4c04eb58b9a 0x237a4c0c69511be 0x1a7473d49e393c6 0x175273dc6170c2a) (w 0x278a52fc61514be 0x297c0d781fd1bce 0x185c30a8e7b10ba 0x14d42e6838f10e6)) (q (w 0x39475549e39d6a 0x3b4453811d14bf 0xf6429a8d671236 0xfb40d781fb116a) (w 0x2d5c42e8eb507d2 0x39ee2e689e30bde 0x217473d89810ba5 0x17bc1f48b57116a)))) (q (q (q (w 0x3ad429a89e307b2 0x21cc30b86150b9a 0x3fc48845cd871e 0x1fc24f1c0811303) (w 0x2d5e1c582a302b6 0xe3c43982750696 0x9d40ad838a9cf7 0x343e687838f10e6)) (q (w 0x217468783431c15 0x129c5d64d0f9cf6 0xb6406580e7114e 0x2eb619086130c32) (w 0x1e02571cae309ad 0x7fc08b80fd01ee 0x3aae6e280e71c3e 0x185447285351ae9))) (q (q (w 0x5641a18eab114e 0x21cc13a8bad071a 0x1a5c45a867d071e 0x363a6bacd0f11be) (w 0xe340ac8d7501da 0x22d433e8275175a 0x21cc68788df0d2e 0x2eb41c24d75871e)) (q (w 0x19f413a8d751d57 0x343c46f8697116a 0x1e726bac38f10e6 0x12bc27086750a02) (w 0x223c17781bd0e3e 0x182410e87630b16 0x3c41748dae843b 0xd140c4818d043a))))) (q (q (q (q (w 0x18241c282c70592 0xaac66f8275111e 0xe3c43985cd11a6 0xe3c439832b043b) (w 0x16ac0be8c308a03 0x211415585011196 0x1a6445a885d1aea 0x184c68788df0d2e)) (q (w 0x14061c788730c2e 0xb1c15482ab1d49 0xe141a185ab02fa 0x9d430b86130656) (w 0x1e761c788730a02 0x30c61c7832b10e5 0x237a687c88f1799 0x21746bac34b19b6))) (q (q (w 0xd0c30a86191c16 0x3a96705885c9b5f 0x9d46188daf0709 0x36be1c788730a02) (w 0xe3c439834b1d49 0x1bfc3754eb58686 0x18641a18eb511be 0x21cc13a8ebb0c2a)) (q (w 0x36465f4ebb871e 0x9d46fe838a9d93 0x3aec460838f10e6 0x30c410e8ea49d77) (w 0x22d475d83431d6a 0x14043ce88cb1b5e 0x1e760cd8780843b 0x9d46d7c15f0719)))) (q (q (q (w 0x1564460838f10e6 0x140430a86190de6 0xe3c43982751abe 0xe3c49a88729abf) (w 0x217415b82f4926b 0x357c46f89351ad6 0x14041c7887304ea 0xbc249ac21d108a)) (q (w 0x3a962c68d5f89ba 0x2a2455d84cd080d 0xbe4746868b03fe 0x186415b898b146e) (w 0x5f410441ff8c2e 0x15642bc88c0899b 0xdf446f86f30a6a 0x185430c83430696))) (q (q (w 0x45c16982089513 0xe2c176815901da 0xaa41c7887304ea 0xc840ff885d175a) (w 0x87442288b5126a 0x12b426f42d38a02 0x10143ba853507b2 0x237c23d8ce30de6)) (q (w 0xd141a58a890ece 0x10ec11c82d30686 0x13342d0859f0772 0x223c30486150c32) (w 0x2eb41548cdf0b16 0x24d419081ff10ba 0x1734469894b0bbe 0x21cc280821d108a)))))))))) (q (q (q (q (q (w 0x1e020ffc8b5071e 0xaec0ff8ae500e2 0x22d449a8321175a 0x35d2038c21d108a) (w 0x7fe30a86190686 0xb4e11a82390b3d 0x21cc13a81ff16ad 0x1e7410444cd871e)) (q (w 0xbe408582b70d1e 0x1404266885d056e 0x1336038821d108a 0x1fc2347c2b71c45) (w 0x7fc1c5815b00f6 0x1c4266868f10ba 0x9d4280821d108a 0x237a038c38f10e6))) (q (q (w 0x7fe0ff834b0d2e 0x8762ef8dab1195 0xbca266c3731c15 0x1c1435645018222) (w 0x1c603888db0d1f 0x22d23cec07d0811 0x1c4434888c113ca 0xe3c43986ad0d56)) (q (w 0x20ac2e688d3036e 0xab41578b628d23 0x1a444b1885c926b 0x2fbc4e8469180e2) (w 0x1a7c4a149e5836e 0x1ca43ca4a898962 0x10125abc3df15cb 0x294c4224bad80fa)))) (q (q (q (w 0x185475488c097df 0x89c11182a70c26 0x2d8a6bac38f00e2 0x18244ed858d095e) (w 0x26f442e4e8d911e 0x23c03080ed021a 0x18cc3b1406b80d6 0x2c45b1871f1612)) (q (w 0xf6403583dd0f02 0x16840c081871d1a 0x36ac1e688cb0b16 0x88c153888f0c12) (w 0x178c29e8c25044e 0x1c42e688d31056 0x21cc6ba869111b6 0x229a035c3b9071e))) (q (q (w 0x35d4035810d9ad2 0x2eb2035c38f10e6 0x89c11182a70942 0x22d4035838f00e2) (w 0x239c1a1815680d7 0x1744ed8017011e 0x14f403583d907ea 0x10a411488b50ad2)) (q (w 0x89c11182a7085a 0xe3c2e680710daa 0x3632035cd750ad6 0xe2c1a189e71472) (w 0xe3c439827502be 0x178c4f2885d0222 0x236c2e688d31056 0x1c46ba88730d22))))) (q (q (q (q (w 0x1e72035c06b071e 0xa9c250806b07b2 0xe3c03882270446 0x55e38d895680d7) (w 0xbf2348c18303e5 0x1bfc32e495781da 0x28e630986150946 0x21cc13a81ff1d71)) (q (w 0x1cb40334bad871e 0xf740788abe8e5b 0x22d4710872d157f 0x234c04e888f175a) (w 0x21725d6c0210b9a 0x7c45d684cd899a 0x20ac2f1827503da 0x28e446085cd11a6))) (q (q (w 0x1c4153806b11be 0x35d61c782270446 0x234c6ba81b70999 0x1ac46f882b0b9a) (w 0x145473f44cd80e2 0x1a3468f86e89aeb 0x11ec6ba86150c32 0x185430986fd0cba)) (q (w 0x28e446084cd11b6 0x1c4153806b11be 0x1ae1c782270446 0x6dc74a8bad03d9) (w 0x9d434c807190ba 0x234c1138223054e 0x13361c781df0b9a 0x1334375837300e1)))) (w 0x186411181df054e 0xe3c13a82270c2a 0x1ac2ee85cd11a6 0xe3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,1108016365720871127),(6,87970863448199),(7,441397847553171511),(8,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,62871669684270893737582734),(25,67),(27,1153061708312854623),(40,122060220211335),(53,129208186970278),(56,77380661353257089404510249),(58,959381083127947397),(65,1013431976714690720),(97,117112082899092),(100,118209647952019),(109,9076870068535266394319),(134,8670924547589990441025),(160,8301967182757513920662),(163,571992890830938144),(171,3173137230899041058820),(181,1153050160420790417),(186,222108194734179),(187,224307217989731),(188,216060880781411),(189,9261373532570748764310),(199,10773389459995748507652),(200,10773348923201055662084),(201,10773348927599370608644),(223,10846928735012546469894),(224,10847144907794660253702),(225,10847144912193109417990),(232,1067410293070250020),(251,117110941851817),(255,1058464114294644791),(256,1148549312122667180),(264,572017632124526614),(266,1121523864859746468),(270,8671014666863148605543),(272,14462468055461750177808),(274,1108003719927685270),(288,66800826099900788803485832),(289,1153061708850012367),(308,127005875388591),(310,127008962699430),(312,125908847091925),(313,140203236565207),(322,553978492321488944),(324,1053948428160475305),(327,436895898266763281),(333,128655813984433),(346,14905230450026009223186),(361,468429893160902701),(377,104465886920854),(381,1107989974220185750),(389,155039394127890),(395,119859586490514),(397,10067542161),(398,2089209),(409,1148546560793419936),(412,9445579741980743319620),(428,128655814025388),(429,1148546560793501868),(434,1148546560793436320),(437,9408893446910551335048),(455,15772164273),(459,75566571598043291854667964),(460,990909030103941189),(467,80273342496835),(471,125359158239381),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(478,414377900129812485),(480,1459212464192790532),(481,1459221259950268420),(491,17114652862),(495,1468220762757849094),(496,1468229558850871302),(504,122060220784775),(506,1035945575865442438),(521,1310855),(524,77379554490082365961142422),(526,15053020595190753755202),(528,112709740839044),(530,113809252466820),(533,120406322233476),(535,99515802632276),(538,53332622811168),(548,140751247286460),(549,108313439215748),(551,756685010942066728),(552,9224434989726633181252),(584,1053968221987332231),(586,112713230590085),(606,981902380739747986),(612,17114775727),(627,69521167678161807717236870),(630,122060220711062),(633,17114521735),(639,52232909922324),(640,118210252169382),(641,968378385771675798),(644,9076816019291618558130),(645,121506840191070),(648,16845594770),(675,311992929939422362203222278210),(707,77380624464302782478155950),(710,544992186539229222),(712,15436906723),(723,1049447026616762533),(740,752161617823416390),(741,633902378359536635932738773170),(742,15772475569),(746,1071984270166769830),(748,125906229469331),(758,4685909891720273322016),(761,2040039),(782,200118431744044),(785,1044961022799421613),(789,1044961022799618244),(790,9408893445811710894240),(794,1648378493358686254),(795,1648386740299874350),(804,1144045712428351662),(807,1148553160614748350),(810,135254628819094),(839,2040040),(840,3837161484502867968005),(851,140754200477925),(852,16712122561),(858,1751969532534800442),(864,9076816018191838306482),(887,1153061708313116862),(888,113260906021007),(905,16711983297),(907,1751936540138848260),(908,53332018872340),(909,1769950938648330244),(910,230282539526695494737429979142),(911,1787965337157812228),(912,414377898519330836),(913,1751958533056086060),(914,1823994134176776196),(915,3318039),(916,1842008532686258180),(917,81919790981188),(918,2435051291319650533380),(919,100617462030469),(920,3350793),(923,544991084745760809),(925,3252503),(927,1143996227424780340),(928,3350807),(933,3219749),(934,3252517),(936,3350821),(937,3186983),(939,3252519),(940,3285287),(942,3350823),(943,1769972931565568044),(944,14646976032994075500562),(945,1783483730447679532),(946,14757656497436332810258),(947,1819512527466643500),(948,1842030525603495980),(949,1108007568822427798),(952,14352044320389790793794),(953,14499618272979467206722),(954,14942340130748496445506),(956,3187007),(959,3350847),(960,129202415255684),(962,3252549),(963,3318085),(965,3187015),(967,3252551),(968,3285319),(969,3318087),(971,544996034964398118),(972,8634116662475879710870),(973,14610298737421724516418),(974,127557309087889),(975,1837537925454839866),(976,32039854998555396720312336),(977,3318097),(981,1153061707440578750),(982,544992186538844167),(983,1769983931044282426),(984,1819523526945357882),(985,1148544913472233662),(987,140754602795196),(990,3285359),(992,80273342496875),(993,756685010740740136),(996,1026900988382969956),(997,954843394345042004),(998,864771401797632064),(999,1143994578694602878),(1000,963850593599782998),(1001,819735405523927094),(1002,1035908187637710950),(1003,1008886589873487968),(1004,127008694321367),(1009,15100723348),(1010,8486470663287281696936),(1019,140200686092433),(1020,127005338443912),(1021,140201491439804),(1022,114905475432480),(1023,106115624304816),(1024,810728206269186100),(1025,15053034108739421585474),(1026,10738647061),(1027,1040457422433869993),(1028,7084401001952498221200),(1029,1108012515215138985),(1030,15503909074),(1031,1153061708849987647),(1032,544994935452770340),(1033,140752589668497),(1038,3984965149811403989012),(1051,3984965149812410720297),(1062,6752256010983574044720),(1063,3837377668281373466665),(1074,15503990919),(1085,2150098844208105591415719610859524),(1087,2150098844208105591415721020260358),(1089,125908377272456),(1091,8412530547011919970441),(1092,16711983287),(1093,1117012568181407864),(1096,15369773189),(1097,108314177495172),(1099,1116972980930379896),(1101,8560329705973257527465),(1137,463924093772251215),(1138,51682885672982),(1139,69825297276990),(1140,8523332619641111781512),(1141,1148536116574019782),(1142,1416241616446957777358985134688689933623803908),(1143,1071984270166614182),(1144,1153061708313116883),(1145,67624126308374),(1146,51682885394454),(1147,1153051261744619668),(1148,34088551882774),(1149,140754603049180),(1150,50583374045204),(1151,1148539965200285846),(1152,17114521810),(1153,10134519894),(1154,123709488226454),(1155,117112082702469),(1156,119859049816219),(1157,130304208306228),(1158,130306355789908),(1159,140754066178268),(1160,15100723336),(1161,12953239688),(1162,495453140528439366),(1163,140202498072764),(1164,120960574963893),(1165,51682885673030),(1166,140754602991836),(1167,9445723863218884739136),(1168,9445723850024745205800),(1169,1148553160883421371),(1170,32039854985043496312889349),(1171,140752589668572),(1172,1148524018187550862),(1173,140202833838268),(1174,140202498072757),(1175,1148541614803034285),(1176,9445881512302634320044),(1177,17114800360),(1178,2150190453584401461496005454520324),(1179,140200014921878),(1180,127558718603460),(1181,127558718603477),(1182,1062975421309026473),(1183,15503909011),(1184,127008023134358),(1185,135255031472338),(1186,574474002033395896488501248134),(1187,123709354033357),(1188,140754603049148),(1189,1058473467928977508),(1190,1153061707440644256),(1191,572024229194113079),(1192,8412724170455587283040),(1193,2435213424755130548228),(1194,249),(1195,9076653868811560468503),(1196,990897479594311744),(1197,1153027620096778400),(1198,140752589652128),(1199,30240126828564),(1200,756686656652083240),(1201,16712007863),(1202,1116974629257904180),(1203,140752858087612),(1204,262470492037476332793191841836),(1205,1148549312323993772),(1206,140203773141181),(1207,1040456870329131143),(1208,17181909175),(1209,117110606307475),(1210,1153027620231151785),(1211,118210855846020),(1212,9445881513402212679855),(1213,1153058958325850293),(1214,140754602696880),(1215,1148522370866495638),(1216,15100993672),(1217,855784545856962695),(1218,9076856534643418120324),(1219,77379702055028306273009833),(1220,9445786929010992095406),(1221,103366375415956),(1222,127557107761288),(1223,1053947328648847525),(1224,8523292078996316143748),(1225,855784546259771542),(1226,1148546560659218604),(1227,810736450055700532),(1228,954851638131720256),(1229,140752253198397),(1230,47834460618772),(1231,87970997665813),(1232,9408852891972372971662),(1233,123709488152726),(1234,69825498669118),(1235,1153052362061684944),(1236,116010759012502),(1237,999920078253867162),(1238,1058462473618161845),(1239,1153045214564843725),(1240,46733808001044),(1241,140754602959056),(1242,127005405552775),(1243,1144045712428294318),(1244,77379886544987041975279776),(1245,1153027620230996128),(1246,4685909891719199383574),(1247,968374537145335958),(1248,1143997327339405366),(1249,106114214838408),(1250,35737685082132),(1251,35737819324436),(1252,454896551270359060),(1253,32989040254996),(1254,87970997764241),(1255,88515048603696),(1256,571992890495352870),(1257,127557107744904),(1258,127557644689544),(1259,45633759518740),(1260,105007051849766),(1261,572010484829143110),(1262,13540387581146570522690),(1263,743151116342337574),(1264,572008834085085206),(1265,15100993705),(1266,38387232159441056772317225),(1267,35737685065760),(1268,1153061708850118878),(1269,262468981064678267941168398340),(1270,2150192940648704088677855290245156),(1271,128655545508014),(1272,3837233538248413872133),(1273,123709488275652),(1274,32989040255012),(1275,262473514794756239832709087236),(1276,100617461989524),(1277,1062977070777917636),(1278,436899746759057425),(1279,34088551882790),(1280,3837386693623106936873),(1281,628940642424331266672850813070),(1282,468429892288651341),(1283,9076852027195365965972),(1284,9224412492627606724791),(1285,71335183677961888196108370),(1286,3837377660034230853670),(1287,77077654932443652016119958),(1288,571992890495377446),(1289,116010624778388),(1290,50583239802933),(1291,53332018872373),(1292,896286151345365074),(1293,69822679752751),(1294,8560329682331811217544),(1295,9445881521099734106327),(1296,77380034150470326601253037),(1297,1153052362061512877),(1298,140204578291884),(1299,15369674899),(1300,114905475416096),(1301,1153027620096827559),(1302,118210453495989),(1303,8191322751502737924134),(1304,314473646127153998484904353836),(1305,71939794175205103886893088),(1306,9445804950009323200717),(1307,103366375415972),(1309,8634116660276118233255),(1310,105011884277870),(1311,67623992074260),(1312,4058752127206357917734),(1313,53332018757652),(1314,127558718603428),(1315,99517749108884),(1316,1044961022799356068),(1317,69825297104947),(1318,53332153114644),(1319,53332622876704),(1320,609126650398519927660924878935),(1321,8412674664949647474820),(1322,1148553160883396798),(1323,1153061708850118846),(1324,47834460635158),(1325,76774611343354311962173478),(1326,30240126844950),(1327,129206911672454),(1328,8560320698775009263749),(1329,572010485164728352),(1330,1107989974219931699),(1331,1071986469257216049),(1332,9371909852130196578344),(1333,9224480046622218576019),(1334,2040033),(1335,53332153114677),(1336,100616052572296),(1337,7674566190327676371077),(1338,87970863448087),(1339,936841641964216462),(1340,10067517576),(1341,1228945),(1342,46733271162933),(1343,1108007568553975958),(1344,292766963879641105),(1345,11342708884),(1346,14429716615),(1347,53332622934081),(1348,123709488275639),(1349,90713736257556),(1350,1013430876867526816),(1351,120960573808661),(1352,118211795779732),(1353,88515048620092),(1354,486445941139071012),(1355,1153058959466922157),(1356,1153052362061488304),(1357,2040054),(1358,1148546560793501877),(1359,140749636509869),(1360,1153027619761283232),(1361,7674638264415596716168),(1362,13429698115552707969092),(1363,9076811512392852299974),(1364,127008694296791),(1365,118210789040275),(1366,103366241173525),(1367,9445881521099733999809),(1368,9445786914167585169568),(1369,1153027619627049120),(1370,16712122597),(1371,16712122593),(1372,1026924081684324520),(1373,1107994922022486151),(1374,314470321470415540720478142508),(1375,3837386685925653004295),(1376,127558449922184),(1377,17181909223),(1378,990909028157669508),(1379,8486452634044358377606),(1380,11208491143),(1381,9445881521099197178046),(1382,1153045214430601376),(1383,140752589529248),(1384,140754266464317),(1385,1153050160420847776),(1386,140752589545632),(1387,74357424264358147099336872),(1388,10738647173),(1389,120960574963845),(1390,1148546562739593397),(1391,114362497957957),(1392,9445881510650816422063),(1393,544758000333760900843413717028),(1394,1472713363241877508),(1395,140754267447484),(1396,9076843046387410083975),(1397,1153027619626942612),(1398,117112082825397),(1399,1153061707910340784),(1400,124807187701924),(1401,1153061709118496990),(1402,124806717800596),(1403,118211795779765),(1404,1013430327111630998),(1405,9445795929613512597664),(1406,125908511531156),(1407,1040432131183132807),(1408,125906229543045),(1409,1153061704621768879),(1410,1107986125795221654),(1411,9261319467932461662358),(1412,495453140528439334),(1413,1040435979809628310),(1414,1044962121102721159),(1415,1148541614467727510),(1416,999899734335553686),(1417,140203236368577),(1418,9408893420522138075286),(1419,468430992873930790),(1420,129757137567867),(1421,1148524020133961878),(1422,1071978770998018193),(1423,9445881512299815428277),(1424,9408947493957793226929),(1425,959375034069352613),(1426,9408893420521936748694),(1427,9445786931760106700972),(1428,495452590638030889),(1429,128655814009006),(1430,46734747664437),(1431,74357424264358147300638888),(1432,9076870068535266418886),(1433,9445881518899099844780),(1434,17114259637),(1435,1130533264211607716),(1436,9445795941160196800676),(1437,77380661402828025145704620),(1438,135802303979668),(1439,959359089606967336),(1440,123708347064456),(1441,17282012711237326575327518455906025508),(1442,9445881513402213130416),(1443,9445881513402145570985),(1444,463926291520102436),(1445,824258248953741460),(1446,7785350250756039655556),(1447,1153045214564942031),(1448,1148546562739855541),(1449,544758000333760903042638323810),(1450,824251100920053800),(1451,25994783133581884581265412),(1452,103908211294240),(1453,103366241173637),(1454,77379886558489593311985824),(1455,743151119899574340),(1456,382843355748802580),(1457,2150190453584585897409895756611588),(1458,1153061708849987774),(1459,9445759907413227905192),(1460,752191854459879465),(1461,869298093987987519),(1462,1130538760830238870),(1463,8560316187477793742984),(1464,12953239561),(1465,9076870067985174945958),(1466,34088551628819),(1467,553978492321488928),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1471,5963285945831363328468749115490310),(1472,17114521790),(1473,140754602877118),(1474,1153061707239317694),(1475,106115690905654),(1476,121502545199136),(1477,77078171589914098054824056),(1478,140752253845691),(1479,7674777876553801015436),(1480,17114521793),(1481,1026918033095172228),(1482,3837386691973973729321),(1483,3837386693623241170985),(1484,549493036112338997),(1485,8560284662830829052040),(1486,35738289086496),(1487,14295908557),(1488,1117010919383556216),(1489,981897982156210240),(1490,247725470047715335),(1491,1144034165945630846),(1492,1148553159809441982),(1493,121501739794452),(1495,1035953266741813289),(1496,869298094457880736),(1497,1053948428294684844),(1498,76774722469722402436710526),(1499,14899929223),(1500,120960574963733),(1501,17114521813),(1502,118211393142934),(1503,9408965508355497582782),(1504,1117010915222388856),(1505,69827176046639),(1506,141301539963061),(1507,140203571814588),(1508,8523702334),(1509,118211594469559),(1510,4021795574921199894572),(1511,13466600604851732316226),(1512,4021795574921199894577),(1513,110621398517228527652814894),(1514,32038895664264827462058000),(1515,3984965149810598518789),(1516,69822948237350),(1517,127008492937429),(1518,200118431744049),(1519,3099395315889445421062),(1520,140204243271902),(1521,140204243214558),(1522,140754602934455),(1523,17114579127),(1524,58830852235300),(1525,140202632470718),(1526,131404324577447),(1527,71032804577024412788752436),(1528,30239858483222),(1529,247725470584791078),(1530,8486529173794392449040),(1531,1071986469190107312),(1532,468430992672219143),(1533,468430992873758767),(1534,869294245831540884),(1535,486445941273698340),(1536,94294077202159563629329497809289752055072775804600324),(1537,3837386691975785865248),(1538,106115154485396),(1539,9445701345220747591734),(1540,11732696752056584101934),(1541,9445881511203122577584),(1542,486445941273698372),(1543,8633891475896837374100),(1544,106115154485412),(1545,468429892825489444),(1546,17247526976),(1547,9076766462650871070886),(1548,968378385771675814),(1549,120960709206164),(1550,9445723861023552995476),(1551,4021732513529488326700),(1552,8523702366),(1553,69825297104955),(1554,69825297129531),(1555,990891432280416320),(1556,17248010304),(1557,3431436709216217350150),(1558,3837377684776262672452),(1559,1071986469189845137),(1560,129204495032373),(1561,140203236540631),(1562,468430992873545735),(1563,572024229194244175),(1564,572024229395554336),(1565,108312969494662),(1566,3837107435808439205893),(1567,1026940575633997924),(1568,414377900465856589),(1569,69825498636355),(1570,127008023158934),(1571,53330676531260),(1572,17114562748),(1573,968378385771700374),(1574,123709958095008),(1575,743153319124181060),(1576,869294795519344656),(1577,9445795929612170174575),(1578,1144020420103487504),(1579,58830852235332),(1580,69826370846779),(1581,454893802491289620),(1582,121501739794485),(1583,92919471194260),(1584,7859258812695676240004),(1585,9076653868811560337447),(1586,8634058129426028748932),(1587,1837529677708247086),(1588,14905446628855839596585),(1589,571992890025566240),(1590,9076843046387410460847),(1591,17114243245),(1592,981902380337037398),(1593,292764215503298592),(1594,118211594346631),(1595,123314344747336099095494722),(1596,35738289135648),(1597,21103644601263457654040081686669410348),(1598,50583642480708),(1599,468430992873914404),(1600,1819515279198765102),(1601,1153027620231151761),(1602,463926292258414633),(1603,8634058124478226407589),(1604,3837377684773309620260),(1605,127008023117960),(1606,136354073288824),(1607,140752857825467),(1608,4464575992129231691817),(1609,3911173669917072728105),(1610,9445858994301477232814),(1611,463926290647785513),(1612,633902378211985201893505482950),(1613,122408425186410819356295234),(1614,572024777003687974),(1615,131400163115070),(1616,121502545084448),(1617,34088820334630),(1618,1004420928631717972),(1619,70126147164355531113824388),(1620,1004420928095387712),(1621,463926291654434857),(1622,140202162446514),(1623,140204444582076),(1624,15053092659383337893938),(1625,609136625549340423124380074134),(1626,1044949476517675141),(1627,127008492937366),(1628,135254360342735),(1629,8560316187477793636484),(1630,609136625549358428175966994566),(1631,454892702778163205),(1632,30225949706249592599789572),(1633,127557309087877),(1634,8560316187478465282246),(1635,3837386668332997222436),(1636,122060220588167),(1637,1040453574142902404),(1638,68916594074382001775976583),(1639,140754602860749),(1640,936844940499099788),(1641,1153061709118619823),(1642,66801010733996155004666020),(1643,127557308579911),(1644,70126147096801536703266948),(1645,9408965512754617835710),(1646,1468220762757849127),(1647,463906499438460975),(1648,463901001544548359),(1649,468430992672694351),(1650,140202431144134),(1651,1148553160413692102),(1652,140754602959068),(1653,1148553160883445982),(1654,106115020243092),(1655,2040001),(1656,727939573918184966781059522583),(1657,53332622876737),(1658,515044718053547161498277707908),(1659,67102983767830900373586054),(1660,6678478047391253561384),(1661,12148015237),(1662,1013416031178457236),(1663,9445881514501858582700),(1664,137454793007324),(1665,2039991),(1666,140754267447516),(1667,140752858087643),(1668,1040432131183288470),(1669,1148546563343655089),(1670,9445777926760882086064),(1671,8670460656486131007532),(1672,7932856639454627004456),(1673,1067410293204492356),(1674,1108007568553951415),(1675,855784546259615879),(1676,9408947491756018483389),(1677,128655813959840),(1678,99516540919941),(1680,116008275746948),(1681,1031448024491499701),(1682,1187975),(1683,756687759519809576),(1684,17181909221),(1685,2040023),(1686,123709958095041),(1687,1044931881915957381),(1688,141298518982696),(1689,10738630791),(1690,17114341552),(1691,1153049061915730065),(1692,8412674663849934520452),(1693,8412530547011919970436),(1694,1468234508263809030),(1695,1153061707239112879),(1696,1062977070912282788),(1697,17114800357),(1698,12282232967),(1699,292768063391268881),(1700,125908847075538),(1701,1153051262080164028),(1702,1153051262550024368),(1703,140752589668512),(1704,9445858995394210054164),(1705,81917978796085),(1706,9113718516834765176980),(1707,1031423832416919700),(1708,463901001544704022),(1709,77380661294717441678770326),(1710,33539064520742),(1711,3505273226209220026406),(1712,125908377288852),(1713,120960709206197),(1714,5839020054),(1715,423386197419933718),(1716,572010484829167681),(1717,571992890830938160),(1718,981901280825409620),(1719,125909182677180),(1720,1153061707238989887),(1721,3837386668333064380454),(1723,1071984270166999255),(1724,1013431976714305681),(1725,140750441922748),(1726,17114603728),(1727,46733606690866),(1728,46733606707253),(1729,1153061708313141438),(1730,92918800089233),(1731,140754602811582),(1732,12953239700),(1733,1040449725517054102),(1734,7932955736241568268438),(1735,11342708886),(1736,140754602696873),(1737,981897982155816976),(1738,11342626964),(1739,17114636508),(1740,1148542163887775922),(1741,140752253788333),(1742,1153058959399592109),(1743,752158319288533062),(1744,1148524020133838998),(1745,1026920232789393556),(1746,16712007895),(1747,9076766473646993891463),(1748,1053966022494265479),(1750,38387195238940657437827113),(1751,53330676514864),(1752,81917643235378),(1753,9445795942808658780335),(1754,14430150861),(1755,127557241962632),(1756,9445881518899502784612),(1757,1044953324808372359),(1758,15101296800),(1759,125908847075509),(1760,1843420),(1761,17181712604),(1762,117110136520868),(1763,127557309071529),(1764,1044935730206638215),(1765,35738154827793),(1766,9445804952206936891567),(1767,122060220833975),(1768,1044962122512498852),(1769,1126023616666280117),(1770,1031427681311695017),(1771,77380661366800326631866544),(1772,114362498449541),(1773,1071984270166909094),(1774,571992890495352854),(1775,66800826311576018939420808),(1776,999887088542466111),(1777,127006882168968),(1778,1040435979809603750),(1779,9408911461862038323398),(1780,1144032512986611838),(1781,1153051262549876912),(1782,81917643251765),(1783,125908511531215),(1784,1062977070777794597),(1785,53330676457520),(1786,9371702663459204046949),(1787,1148545463832068262),(1788,1044962121103302792),(1789,2576128490155799620174094440783916),(1790,8670766944692776476705),(1791,887308094182588581),(1792,1044931332160127112),(1793,116560313360519),(1794,727940178971584252433408524294),(1795,15089819494550180372486),(1796,9445858994303759016110),(1797,12752183462),(1798,67103426629303556386209934),(1799,1044935730676441223),(1800,391858251249369095),(1801,1468229559052197894),(1802,82473305383048),(1803,572017632325853246),(1804,311992929976338370547801489474),(1805,76771438557433324471173196),(1806,105007723020320),(1807,959366238378991749),(1808,47832447107091),(1809,1108003718115508390),(1810,10773348927599706152964),(1811,14315123789751604518916),(1812,118209648001171),(1813,10256777048639016419346),(1814,77078245480481981489201327),(1815,69826371084375),(1816,127555161366694),(1817,106115020128404),(1818,572017629976780822),(1819,30830486412040401280090116),(1820,68010268644528307246350356),(1821,2576128491667288936085707345477676),(1822,8634089656273022886021),(1823,140202833854647),(1824,21103746035597721608254844369900052517),(1825,252559716987521837668862312452),(1826,8486529194685113376822),(1827,262463237744553761983627837444),(1828,17614096554156082120668583234478915601),(1829,17614096561584327188230061121174118446),(1830,144295842370696156140246925981062556663840),(1831,792726454156722215),(1832,1071984268623061157),(1833,247607956756593339174915981316),(1834,262460819745340580137078677510),(1835,572017631654699070),(1836,1008926177124515936),(1837,140753462165709),(1838,262470492037476332790507159556),(1839,122105418783588137889505312),(1840,122060220588179),(1841,1153049063325302960),(1842,1153049063325442224),(1843,9445795938410880925884),(1844,454892702778335252),(1845,140753327849651),(1846,1108003718585311410),(1847,118211661512887),(1848,2028404386586195586886435954900998),(1849,454896551270432813),(1850,119687567288493311217205314),(1851,1648378493358686257),(1852,14765695109),(1853,1058443230553563191),(1854,118209782218888),(1856,17181794492),(1857,1058452028123439230),(1858,129208120287445),(1859,9076870067985376362662),(1860,74357719614951701184036964),(1861,1108014716520554631),(1863,262474119257666047147430658054),(1864,140753260519605),(1865,463904850171043881),(1866,3837386668332997222408),(1867,10738622600),(1868,1058462464221552659),(1869,423386199232012307),(1870,1058445972151377942),(1871,17614096576439607659654618920056406020),(1872,53332018855968),(1873,127006345191605),(1874,299612623073587295913683378214),(1875,1058464120670584964),(1877,71031070425402713662013488),(1878,74357424264358147099312296),(1879,71335183677961894102401192),(1880,1058473471150293160),(1881,129204764188806),(1883,8191336262859966857351),(1884,53330676531248),(1885,74357608673244391651393589),(1886,981886985496125589),(1887,572008833883758630),(1888,896324638145159302),(1889,105009870544944),(1890,129204696391741),(1891,9076798001592157913238),(1892,454910295165779973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4415860500d5 0x1e02038c06b0cae 0x133606e80e31a8a 0x1aa37ec74d0ec5) (w 0x3b44cf4a398cae 0x129c47284c5133f 0x1ac32c89b2975b 0x1c603888c11472)) (q (w 0x217232cc60100d5 0x14061a1834b0a02 0x237a51cc10109d9 0xb5a68fc0711cf6) (w 0x21146bac17d0552 0x274474981ed0642 0x1ac2ee82751ad6 0x21cc03888df0696))) (q (q (w 0x347c41581b7071e 0x3afa68fc5cd11a6 0x1a7c7634dab8a6a 0x39fe19086cc9cf7) (w 0x2732746c6130c32 0x3b12754c2c90196 0x388c1c78873056e 0x21cc13a8501070a)) (q (w 0x1a7c03888df071e 0x3aaa280cd1f10ba 0x22d41c7887304ea 0x3444a94d1f8a02) (w 0x3fc746884c9d57 0x21cc03582750cae 0x347c422484d871e 0x140432c86a11d76)))) (q (q (q (w 0x213442e834b0b9a 0xe3c439807111be 0x27946af8ebe8cb3 0x232a350c1b70696) (w 0x1a844154d1f8bf2 0x1774426885d0cb2 0x21cc2e688d300d6 0x22d403888df071e)) (q (w 0x61468f46598a02 0xadc4228e8d058e 0x20ac32b86a110ba 0x1734469806b0bba) (w 0x1c446f838f10e6 0x19641548501116a 0x76a035c06b0c0a 0x369a038c05303f6))) (q (q (w 0x7d42d541fb80be 0x1ac30b861303fa 0x232c6488bee8a03 0x1c420183b90796) (w 0x88c15384a103b2 0x89c0ed805f0026 0x234c415838f00d6 0xf645a041d98b9a)) (q (w 0x89c03881af0b1a 0x232c2e688d300d6 0x1f1a32bc1d90a02 0xb4c12e86370ed2) (w 0x5841c6838b05fe 0x162c13a86090fe2 0x23042c68b0908be 0x8741c788730cae))))) (q (q (q (q (w 0x76428088cb03fa 0x1ac0d785cd11a6 0x2f3232bc1d90546 0x15e411b84f9087e) (w 0x11ec2d0859d0af6 0x58420384090772 0x162c1138071111e 0x1fc42c683d90c62)) (q (w 0xe3c4398b090546 0x1ac0d781fd043a 0x234c32b85011196 0x230211bc1d90b9a) (w 0x16341ec82371682 0x6bc0ec85011196 0x234c113806b00e2 0x33340ed41d98b9a))) (q (q (w 0x16341ec8b41054e 0xe3c21182230b26 0x1ac03881af11a6 0x12740ec82270b9a) (w 0x131c06b8844846f 0x17140ed866f1296 0x10241dc83d900be 0x8dc46585f91582)) (q (w 0x1ac03881af093a 0x229c2e688d3044e 0x1404465423783b2 0x8dc2f185df1056) (w 0x8de46085cd11a6 0x252c41589df0b55 0x6bc13a86170c26 0x3ac221fc59300d6)))) (q (q (q (w 0x10fe2fc843f0a02 0x10fc2f185011055 0xe3221fc5cd11a6 0x8dc13a8c311bfa) (w 0x2834415838f10e6 0x177c03581af04ea 0x1734469843f1196 0x89c0388b6e8a03)) (q (w 0x232c2c683d903b2 0x6bc2e688d3087e 0x140442282df03fa 0x36ba038c06b03ea) (w 0x8dc13a80710642 0x21ca038c38f10e6 0x15da0fac38f02be 0x1f1c63b86370dba))) (q (q (w 0xe2c12e82ff0ed2 0x7b40c081f5071a 0x223c30480711056 0x117c0ec88a704ea) (w 0x8dc2ef858d1612 0x10fc465838f10e6 0x1ac0d785cd11a6 0xd2c65788de80e3)) (q (w 0x184c1c6838b0642 0x21cc03888db04ea 0x56456441d9871e 0x89c17081dd03b2) (w 0x258a0ecc06b0b9a 0x76442e806b03fa 0xa9a038c07111b6 0x1c411181db1a4a)))))) (q (q (q (q (q (w 0xe3c2e6806b044e 0x1c60c282c680d7 0x34743c080691d4d 0x229a034c16f1c52) (w 0x1b1c48c41d99ac6 0x169c69c82df0d12 0x7d60738bc5079a 0x69a0feca2d1169)) (q (w 0x6bc3cb42378076 0x16840c7859c871f 0x14fc31886de831f 0x14063d68724887f) (w 0x7ca2d3cb630b89 0x16822e6c18104fa 0x163232bc187077e 0x232a32cc1b907ba))) (q (q (w 0x6d438f484d9d0a 0xd0c377494b8ec6 0x277e19086d292c7 0x28b60e0875f0ea9) (w 0x2fbe1a683470ecd 0xe1a618c6f102a9 0x277473b4caf82b6 0x1eb63d68a5893bb)) (q (w 0x361408b806d0135 0x54475e8429044e 0x8a41bb842d1406 0x12743314a03844e) (w 0x1ac30986150e16 0x5fc43f48c19182 0x4e41c34ccd859e 0x34e622f841c9a3f)))) (q (q (q (w 0x171a6afc75d037d 0x2045a04d63835e 0x369e302865e9683 0x37f6738822f058d) (w 0xadc2fc84cd1b45 0x5843f844cd81fe 0x230423d84a10af2 0x17e40fa810c9d1b)) (q (w 0x18541118e8d0cc2 0x230429e806b0c26 0x3a34331410d91be 0x1ac3098615021a) (w 0x43646088df0a7a 0x3a420fac15f0869 0x43608688730e1a 0x1334111ce8d0cc1))) (q (q (w 0x14f403586130c2a 0x1982266c8c111be 0x5642bc847b0c0a 0x1ac3098615099a) (w 0x43446088df0a7a 0xe2c72487f0899b 0x5640b2845f086a 0x2694501825913b6)) (q (w 0x3b475f88e70dca 0x133442e89e10696 0x223c3048379184a 0x10b4214856b0ad2) (w 0x230446f853d09b6 0xcec4d644cd821a 0x434266887303ee 0xabc014872c821b))))) (q (q (q (q (w 0xdfc16382cf03e6 0x2304447816106fa 0xe3413e8c1e899b 0x30941a684cd0656) (w 0x614408843b0cb2 0x234c2fc88cb1922 0x14f474686610bde 0x2304309861500d6)) (q (w 0x343a266c95511b6 0x269447182c70652 0x10ec26688e71496 0x232c0c28c911022) (w 0x19842f785f911a6 0x1ac30986151d1a 0x230429e895511b6 0x20ac086884511be))) (q (q (w 0x26b614189e6899b 0x88a4f0c6690b85 0x1ac30986150c0a 0x237c26688c10a7a) (w 0x1a7448482f68447 0x544179805703b6 0x89c1af80ff02aa 0x3a62266c167085a)) (q (w 0x5fc46580051d0a 0x272c1638027030a 0x2426155888f0c12 0x234c00281b71c41) (w 0x2424013818502fe 0x223c30489cb058e 0x24261a8834f0556 0x1ac190870d0741)))) (q (q (q (w 0x88c439834302ce 0x237c08688451212 0xf642f785d49213 0x3a4c0d789db11a6) (w 0x217448489ff11ce 0x15ac2b48615099a 0x14f426d842d0852 0x43442288c111be)) (q (w 0x2426415822310e6 0xd7c035870d0745 0x3b46184a0382ce 0x27fc17784a10686) (w 0x270c30281af0cc2 0x184c21486150102 0x2174155816700d6 0x10a42b585691406))) (q (q (w 0x211446084db085a 0x88c4398909021a 0x88e0af857a821b 0x198c365847b0a2a) (w 0x184c30a86190dee 0x10a6460810d00d6 0x184c30a8e8d17ed 0x311c460456980d6)) (q (w 0x184c30a8c2e9213 0x57c4604a0380d6 0x10a6214887297ef 0x434214806b1a69) (w 0xde1a18036821b 0x2afa214c0f10e3d 0x9742e14c2f837a 0xd0c4844c3184ae))))))) (q (q (q (q (q (q (w 0x22d434f810705f6 0xaa46314d0f821a 0x472631c2c703da 0x17e47584d3581ca) (w 0x343c42281851196 0x120a724c8731056 0x30e42bc84350f46 0x19b41bf828318d2)) (q (w 0x309472482c718c6 0x1a7c083860911be 0x23041a1810d116a 0x20ac4398d0f108a) (w 0x1a7c30a861919b6 0x18261a1810d116a 0x1e0406580770239 0xaa415f81cb0592))) (q (q (w 0x182461cc2f705e6 0x43445a869f020e 0x21cc1a18d0f108a 0x185430c8cda8c13) (w 0x237c5258ea898c7 0x1a7c0838c6319b7 0x1fc40ac810d116a 0x1824460838702c2)) (q (w 0x318e4398d0f108a 0x1fc4631837319b5 0x23041c3815902c2 0x211408688b5020e) (w 0x182630488731a1e 0x43445a81ff1211 0x1826439860910ba 0xe144ff81e1058d)))) (q (q (q (w 0x4439e49098556 0x2cc0138c639c56 0x23e44ff82c70096 0x13c266dc2ab1396) (w 0x232c2d785ab07f2 0x184c163817d030a 0xaa408688b50c2e 0x39bc62582f7108a)) (q (w 0x43445a81070d3e 0x5744604c4b9056 0x392638686629a1f 0x1854687857908f6) (w 0x343e460806b0c26 0x1fc40b7833b0735 0x1fc20b7c06b1a1e 0x56446089cd02ba))) (q (q (w 0x18547244d0f8196 0x15e423d806b0c26 0x272c08088c11a1e 0x312c42e816f108a) (w 0x43445a86090686 0x18241a1816e9a1f 0xb24065811c82df 0x41c34f8c389c93)) (q (w 0x343c08688b50686 0x365261cc16f108a 0x1dc1014e858196 0x3ec1778781035e) (w 0x3a1403580ed020a 0xaac4e582c702fa 0x43445a8c3910ba 0x5be0b788451a1e))))) (q (q (q (q (w 0x13c446583d90b19 0x1e064aa88db0bfe 0x229c465c15d149d 0x1a43f88d8901ce) (w 0x182408688b51182 0x1a608688b50202 0x234c0c2869b1d11 0x27fc74982c7035e)) (q (w 0x22d430b86150556 0xe547404c39821a 0xb24065811b0722 0x312c1b088df1496) (w 0x5bc3048c3910ba 0xe5603488451056 0xe540838c3910b9 0x5bc08688b51056))) (q (q (w 0xbda1cac069108a 0x30e61548a4b1d06 0x234c03b87810419 0x6bc0e581cd130a) (w 0x1a7c03582f31cde 0x3a14166817d06be 0x2172166c69f1872 0x22d444782cd19b6)) (q (w 0x1a4422816f021a 0x3a72166c609072a 0x22d416680ed020e 0x1a4422816f021a) (w 0x229c5fb8a4e80d3 0x2dca0b7c8c101ce 0x6bc0db88d30d36 0x2302166c6170c2a)))) (q (q (q (w 0x27343f84395949e 0x1826460815902c2 0x15dc1ca851503b1 0x21140b788c10c12) (w 0x22d4080810d116a 0xcac034416f821a 0xe5a0b7c87302de 0x184c21684230c32)) (q (w 0x76619088c10ad6 0xe560c2858b13d9 0x1a4190870d1d01 0x2b1c277406982de) (w 0x1a429a8a031992 0x1fc408688b50d3e 0xd0c5fb838b0506 0x43445a869f05f6))) (q (q (w 0x1714469416f9056 0xbac1ec83e90ce2 0x43445a82cd09da 0x7fc166c0690a6a) (w 0x22d4422816f10ba 0x5be439882b021a 0x285a0ffc1611a8d 0x5bc1cbcd7f0ce6)) (q (w 0x7f20b7c8c110e6 0xcec3ff41fd821a 0xd0c166442380d6 0x20ac0fe885d0846) (w 0x14d426641fd82de 0x35c0ec82c8859b 0x2114166885d0556 0x1a425f816f03fa)))))) (q (q (q (q (q (w 0x21744f2887282df 0x43445a85351b9e 0x1a446f88d307b2 0x13541fd811883b3) (w 0x13bc34d81d902ce 0x12c447f882b09da 0x22d429a816f114e 0x53a0fec069021a)) (q (w 0x37c52f812b00b2 0x1a6c0ec816703fa 0x12c427684ef11fe 0x8a4415816f114e) (w 0x14d408688b5085a 0xfac201405980d2 0x3acc265806d0772 0x365408688b50196))) (q (q (w 0x57c02c857b08f6 0x4ae460851f10e6 0x21cc09583971089 0x6bc4ff412b9182) (w 0x363c02c416f8686 0x3652095c12b02ce 0x244c1bb41d994be 0x23fc0ec806d1d6e)) (q (w 0x229c2588dcf09da 0x8a411380590256 0x14d408688b5085a 0x43445a810100d2) (w 0x177434a8e8a80b3 0x147c519406980b2 0x1ac309861502be 0x43646080590bba)))) (q (q (q (w 0x197a095c0d90e3d 0x1ac30986150e1a 0x257a0ecc0590bba 0x76443941fd82fa) (w 0x1794426410d821a 0x434453821d11a6 0x1642ee895511b6 0xfdc52f84d883b3)) (q (w 0x15ec6f380690a2a 0x1fc429e816111be 0x1984501856908f6 0x1ac30b86130c2a) (w 0x434453821d11a6 0x236c46080590bba 0x2a0a034c8b512aa 0x1ac4da8a5f02ce))) (q (q (w 0x255446d821d11a6 0x1a443980590bba 0x43445381d91056 0x229c10e88d31aee) (w 0x236c02c85dd021a 0x16630a861712aa 0xf84024804f03e1 0xe341968bee80d3)) (q (w 0x7c0c381f280d7 0x7662ac8e3e821b 0x8761c581370709 0x2d92113cae51c25) (w 0x13e463e42298df2 0xb363c4841d0786 0xdde1dd8c2d0985 0x184410d87650ce9))))) (q (q (q (q (w 0x233c34c8db887f7 0x18da211c8571176 0x784584858d08be 0x1eec3e38bdd1022) (w 0x18dc2e1442d97f6 0x15a627e8674899b 0x137a304c3dd0f59 0xdcc1eb46139c26)) (q (w 0x150c73b8c588c2b 0x18663b1861797de 0x130a3b2ca050af5 0x183472e47818776) (w 0x1eb60db8b291c42 0x245c46b8b0b10c1 0x76443b47f1970e 0x1fc23ffc86b1096))) (q (q (w 0xad23f8c7ff0676 0x9440e14305860a 0x1ffa415c1ef03e6 0x3b43f848458a86) (w 0x213622e854309c6 0x2d9a42ec04f03dd 0x1eca439c33b0e1e 0x84c15a47b386ce)) (q (w 0x1abc36f488f8326 0x83c0e148a78da2 0x20ac712819303e2 0x8d41aa8382916b) (w 0x38940c98213041e 0x230619d8bb086ab 0x1b82469c4330af5 0x1b8246dc6b30b7e)))) (q (q (q (w 0x6d471b48df8696 0x35941a586a105e2 0x261625384e308ba 0x6dc74a8e2503dd) (w 0x27b63928e370e9e 0x7c2501c92d10c1 0xd4a519c1ef1c4a 0x8c660435384ba)) (q (w 0x1ae035838a94bf 0x2dce6128ae598d2 0x20c441e81d91091 0x2fde19582ce9763) (w 0x16fc3724c2d830a 0xb3c11c861c9873 0x31f61ed89689897 0x1f7266dc7250569))) (q (q (w 0x6241674d0f9af2 0x13f469c4d658652 0x1c945f786e30dca 0xf843c98c809a73) (w 0xe142e68bee9903 0x2dcc0ad813b00ce 0x10743ba873118d2 0x1f326bccc250066)) (q (w 0x212c0b48cfb1a8a 0x395a6dcc0b101de 0x212c34e82fb0686 0x137c1ed886f08be) (w 0x32240f64dcf894e 0xba41a887670302 0x1b7c72b86690d66 0x1ca420e845f1b9e)))))))) (q (q (q (q (q (q (q (w 0xcc4358db90e4a 0x129c26f804d01da 0x6040f64c89877e 0x215458588bc9b9f) (w 0x395c1a1834b1b82 0x32246bc845f07b6 0x13421c851501da 0xefc47284a709be)) (q (w 0x32246e0883c9913 0x131c26285150a36 0xdd452b4c89894e 0xe0a6bcc6950c8e) (w 0x2c24408815903c2 0x38fe31b861d1b7a 0x18dc40881e11611 0x2cd44624e6f97a2))) (q (q (w 0xc2471f8e8190aa 0x30041098217064a 0xf842c587ff0cea 0x1ed43df80ef016e) (w 0x1dc43b987290f1e 0x1454019841d0f36 0xefc02684c50872 0x2d9a600c4a7098e)) (q (w 0x235c34e8b0513de 0x2c5271fc05910c2 0x12742004b1580b2 0x1c2c71f4e838bde) (w 0x33a637c8ce89c7f 0x1a5431c855913d1 0x31362ac8c4c9d13 0x1314745c5151b81)))) (q (q (q (w 0x27ba748c4a71d1b 0x1a5437b8c4919a6 0x3a4446288bd0d6e 0x137c4728c0107b6) (w 0x1314644851b0a2a 0x1002600c059094e 0x3a0c4204e918bde 0x3a761ec83db1d33)) (q (w 0x107439480ef1761 0xcc600883d1d3a 0x137c02684390772 0x322428d83bf11ca) (w 0x300625384c5098e 0x1d9a644ce8311ad 0x19d40c086330562 0x3a762c588111652))) (q (q (w 0x164c19d870d16cd 0x20f44cb8dbc9d4f 0x30041bc8ea71d53 0x300625384c50a2a) (w 0x441fd87ad1c6d 0x106c3078675016e 0xefc6008611082e 0x131426384390066)) (q (w 0x239425384df009a 0xf842dc867487f7 0x300620a84fd1c5e 0x2dcc45a815b00cd) (w 0x1cc460089f707b6 0x1e1c3a9878b0ea2 0xf0c05b87830f12 0x13421c80331982))))) (q (q (q (q (w 0x17e43334b7389be 0x2472758c61f1d4f 0x36e46604eb38df2 0x36e602684391066) (w 0xcc66080ef16e5 0x2dce26f804d0872 0x2dcc6dccdb910d5 0x129c26f88e50066)) (q (w 0x1a7461c886e96e7 0xadc17982f90686 0x327c2ea4c39835e 0x6dc43785e9193f) (w 0x21b461c884b05d2 0x137c1ec80ed1066 0x31f261cc1af094e 0x1d8c3b081c31802))) (q (q (w 0x1b920e1c75f0eaa 0x70c1a586a11a7a 0x309413e8c690f26 0x7cc0f782511872) (w 0x2dcc00180230056 0x137c02684390066 0x24420e1c8e5094e 0x19d42de8a3300c6)) (q (w 0x129c1ed89f709fa 0x10e41e187890ea2 0xd5410b8b7e96e7 0x19d4141815b0d6a) (w 0x22d40ba841500ce 0x3b42538b7307c2 0x33040778787016e 0x1d4c3bc8033009a)))) (q (q (q (w 0x1cc43a887830f16 0x3a0421c83c30f12 0xcc66080ef1762 0xcc6dc804d0872) (w 0x2124759883e86ab 0x1e6c39d80f28ef3 0x1de441e473b8066 0x1c9e39380f28ef3)) (q (w 0x1cec1ed882b0eb6 0x5d239dc04d0a36 0x13f41f086750f26 0x33a46444b7f882a) (w 0x22f42f48df69803 0x6dc60088bb118a 0xac0f781af0e76 0x23941aa80030046))) (q (q (w 0xf6421c83b90a2a 0x70e0e184a709be 0x33021aac19303d9 0x1cee52f81b713e2) (w 0x129c26281c3098d 0x16f451941c387f6 0x13f43c486750ea2 0x33044fb83c3016e)) (q (w 0xe924f8c04d0872 0x30060b987150676 0x22ec19d870d12cd 0x7cc13a8ea91802) (w 0x14544f88c398056 0x137c1ed837911ca 0x16e471749f1894e 0x27dc05b84fd0cea)))))) (q (q (q (q (q (w 0xf6c4f8802314be 0x129c26f804d0872 0x1d4445a49f191ca 0xf0c3c187890ea6) (w 0x10e428a83791872 0x3b44f88b71009a 0x1d4e47284a709be 0x2dfc747845f1cad)) (q (w 0xac0f782e905ce 0x3bc39d8a5f1982 0x137c3a98439009a 0x374a3a9c8e5094e) (w 0x2c6c17c88c50cee 0x20c245aca03056e 0x22d645a88491b42 0x1d3c4f8c7870785))) (q (q (w 0x7bc0158e251407 0x2dcc4624b1b83e2 0x2dc5d8892d0fe2 0x6bc58d802314be) (w 0x14540768033116a 0x1fc61bc804d0872 0x2c6e600892d1189 0x2dc642485591a59)) (q (w 0x7cc13a8b1b107a 0x3bc52f8cc10056 0x145401987530fe2 0x129c26f804d0872) (w 0x131426381c311ca 0x23720e1c3fb094e 0x131428a8c211d66 0x1aec4c74753894e)))) (q (q (q (w 0x232216bc2d7073e 0xfec0e188bf0ea6 0xfee3948d388387 0x1d4e1ed81b312d1) (w 0x39ba3f8cdcf0ec5 0x9dc3ba8e8f0f8a 0x1ec418182849637 0x19a40f0859e850b)) (q (w 0xe04158830d05d6 0x19d25b9cc6906fe 0x165c3b383850606 0x7cc0d882e905ce) (w 0x173430e8b7303e2 0x1d0400180f28b9b 0x10e40198c7713ee 0x147c0e14b738a2e))) (q (q (w 0x2c1a0e1c4a7098a 0x7542eb4b0780b2 0x307430d8c4e96ff 0x148c72e4c398da6) (w 0x36f2627c0d50a36 0x3a2c4354c7d8a2a 0x30f600f8c3c9913 0x7ca69cc0d512a5)) (q (w 0x313a69ec01f004e 0xcc1a586e508be 0x129c26f804d0166 0x31a26d0cc2111ca) (w 0x1340598d3d0e4e 0x30946d0872792a6 0x2cc0198c891842 0x129c26f804d0386))))) (q (q (q (q (w 0x16044354c8991ca 0x21dc0b485590dfe 0x373e28a8db990d6 0x13405980331a71) (w 0x34e647284a709be 0x39be308860f0ce9 0x23126fbc5ef1bed 0x3aa628a8e8b9b82)) (q (w 0x31360b485151899 0x1d8c0c083db02ed 0x39bc0f68675189e 0xd2417282e90f62) (w 0x4e42538383068a 0x1c7c394851b027e 0x13405980d50e4a 0x313445f8e5e8707))) (q (q (w 0x1c9409f81391d52 0x137c02680b301aa 0x34e401988e5094e 0x31360e18c891b9e) (w 0x130419d870d0671 0xb040e18c4d094e 0x322602689528673 0x3ad60198ea989be)) (q (w 0x2eb275bcdc110d5 0x31a410e4bad80c6 0x3aee6108c250696 0x38dc20e86b11d39) (w 0x28cc0f783bb0b36 0x1c943a787290986 0x3af60db8e369d3b 0x2eb45d184551d3a)))) (q (q (q (w 0x3adc0b4852f0a4e 0x3ad475d887110d6 0x130c01480b30e4a 0x137c02680330672) (w 0xb040e188e5094e 0x23942538ea88673 0x5cc67e4bad8066 0x3a76602885519fb)) (q (w 0x1f5a13cc2790ec5 0x2ecc08b81a100de 0xaec16f8c0102ce 0x68602c833b05b2) (w 0xcec16c82b90536 0x3b416081c30196 0xce602c833911ca 0x2ece0bf8329059d))) (q (q (w 0xb3c0f9837b1495 0x3aa6011802b0596 0x3aae01980d91d55 0x2ecc21c8ea907f5) (w 0xcc39343fb898e 0x1c9e61280b3009a 0x117c754c0291c6d 0x1a846d086e50986)) (q (w 0x20cc05987270696 0xce401981c31086 0x239425384df009a 0x5fc11882ce8e4f) (w 0x117c358841c9b43 0x254a75ac6e50dc6 0x3aee0268eb78066 0xc846bf8d6f10d9))))))) (q (q (q (q (q (q (w 0xabc16582c9030a 0x129c2628515175a 0x3b1e0c28cc09d8b 0x137c02680ef12be) (w 0x1314263843911ca 0xabc6bf4ecb894e 0x3b2c762886b07f6 0x239426f804d0066)) (q (w 0x3b1625384c51842 0x21ac43683211add 0x60c1df83fb059e 0x131c28a8ec50006) (w 0x137c0268033098a 0xfee61088e5094e 0x1c9c1fd80d70e4d 0x32c076811a87f7))) (q (q (w 0x17e4200472791ca 0x265c3934ec5893a 0xce41fd81c306f2 0x614625881c8673) (w 0x257c0c18eca8e4f 0x16455888569897 0x2ac638781731ade 0x2ac2765c35f073d)) (q (w 0xb240c28ab18642 0x14545d682af0596 0xb3a5d6c4a7098a 0x2eb40c183bf1562) (w 0x129c2628515098e 0x215a558c0331896 0x1cb25d6c0591a36 0x3b3e0f98ecd814a)))) (q (q (q (w 0x3b46155817f11d9 0xce41fd80d71561 0x21540b38d1a9563 0xcc6258ed380b2) (w 0x3b460c28ed09897 0xce455880d71895 0x146c3a9433987f6 0x36843b187571056)) (q (w 0x10cc24143fb84a2 0x130c2b9815d08ae 0x1ca428f8a4f0f4a 0x129c26f804d0066) (w 0x27723a9c8e50166 0x6dc28e86e508be 0x7bc2618b7905d2 0x7c01480271a7a))) (q (q (w 0xcc0e18d390ea6 0x308425384df11ca 0xbfc37147538672 0x285c3a949dd8d66) (w 0x379a19cc339094e 0x1d4e2f386390b1e 0x215c45d81d9119d 0xcc0c18ec69563)) (q (w 0xb4c30e4c4b8872 0x1ca43dd8cc1103a 0x13426284c70872 0xb3c47284a709be) (w 0x7ca6d0c2cb0ce2 0x368401181ef07f6 0xcc62582cb055a 0x13426284c70872))))) (q (q (q (q (w 0xfee47284a709be 0xf6c35a81750ce9 0xf0c4fb87830f0e 0xb240c2851b064e) (w 0xfec00182af0596 0x131426384390066 0x23221fdc4a709be 0x22fc46e881d1d66)) (q (w 0x131428a83fb0c16 0xfee19c84a70386 0x265235ac69905f9 0x9fc13c478780b2) (w 0x187c2fc85b084f3 0x94439681ee84ff 0xcc38f876304f2 0x21ac762886c932b))) (q (q (w 0x21ac741886e9897 0xee474c883c9b43 0xc36334830c9d33 0x7c2050c0a1050d) (w 0x2cc75b4ec59d9a 0xfee69c83fa9d8f 0x330269cc0331d89 0x3b1626284c70872)) (q (w 0x13f627e83030f3d 0x3b3606c818312bd 0x3b342538c5b1d89 0x96e12d808c9dab) (w 0x3b52767c0331d9d 0x3c4077803301ae 0x231c2ac89309dab 0x21c276bc059119e)))) (q (q (q (w 0x3b6645f88431802 0x494396815b0285 0x3304206840f13da 0x1d0c25383830986) (w 0xcc07880ef0e3e 0x34e40ac8116824b 0x18c2618cc10866 0x27b40468c4f036e)) (q (w 0x129c26f80ed1c6e 0x3bc38f87350196 0x1cd601988e501e2 0x20f23a1c695155d) (w 0x1b2a557c8c5125a 0x130c33a85150d5e 0x1cb40f9859b0b2a 0x165630d8033094e))) (q (q (w 0x29609e81390149 0x239476a899f0385 0x2ca22cdc06307f6 0x1ca43e38e370c6e) (w 0xbac1848674933f 0x21ac0d0883c8613 0x38dc5fd899e8343 0x3b6e0b1814297f7)) (q (w 0x1d8c21e82350249 0xd1466081ed1cde 0x130c17482e50692 0x1c7c2538383043a) (w 0x49601980f101de 0x1cd40db820f06a9 0x1034208843d1c6e 0x1d3c25384df1982)))))) (q (q (q (q (q (w 0x3c401980ef0e4a 0x309c42142e591ca 0x19d4109879e86ab 0x3b3c0ba82e70326) (w 0x115c23083db1a72 0x146c09c8355189e 0xb942618515027a 0x1ca425384df024a)) (q (w 0xcc07787250e9e 0x3302092c8e501e2 0x31344f684c3081a 0xcc1bc82830e5a) (w 0x70c09280f101de 0x239425384df1daa 0x50a172c33907f6 0xac46ae82eb060e))) (q (q (w 0x6dc396809f04f2 0x103421e8e3713da 0xcc38f84c11982 0x1adc3818742813f) (w 0x30041ed88491082 0x27c2618dcf189e 0x9d41728ed90342 0x3bc0768033024a)) (q (w 0x3b540e180cb01e2 0xce447284a709be 0x4c4282412587f6 0x97c1758d390cda) (w 0x1e944cf848104ba 0x38dc59481b70e52 0x1eb42cd81590066 0x3bc0788e371d2a)))) (q (q (q (w 0x3b540e184c10066 0xfec47284a709be 0x4c609283bb0672 0x1fc212fc1810ec5) (w 0x8741748349068a 0xb946c48da085cb 0xee4098841707b6 0x1c7c06583d901da)) (q (w 0x137c76a81c3024a 0x239407780f1094e 0x1672098c03307f6 0x6042ca8763061a) (w 0x30a40d882e905ce 0x11840528d391d9e 0x4e41c18c4f08ae 0x315c09f813d0266))) (q (q (w 0x49438f81310986 0x137c19c8ed50386 0x239407780f1094e 0x1732052c03307f6) (w 0xd141928387025a 0x1c941418c690e5a 0x4b601987290f76 0x6846d08c011d31)) (q (w 0x2fec20b83db025a 0xf6407683b90776 0x3b540e181250196 0x3c425384df0672) (w 0xcc1fd88e501de 0x2dc2096c0a504ea 0x397c6e781a11802 0x315c28a813f0272))))) (q (q (q (q (w 0x29413a812d0986 0x49439280cb01da 0x129c19c8ed50386 0xfec47280ef01e2) (w 0x3b540e180d50066 0x1a42052c3fb11ca 0x21b2092ccc114be 0x29bc052412d975a)) (q (w 0x21246cb883e8263 0x4f628f80a48267 0x68602680291d8d 0x30a4099897b123d) (w 0x15d40ae872c85cb 0x3304206843313da 0xa402681a10066 0x239405984c309be))) (q (q (w 0x4c40e180a5094e 0x1eec39341a1827a 0xba61df82af0e52 0x20ca183c36707ad) (w 0x15ca186c059181e 0x13439487951c26 0x4f426183bf0066 0x4c40e180b309be)) (q (w 0x239425380a50342 0x6459587fa8707 0x24a437784750136 0x38cc424805906ce) (w 0x19b418685050246 0xbac0be809d0552 0x9740f6824f0e5a 0x267c74a84f70c5e)))) (q (q (q (w 0x10b43d68b29036e 0x30a475d838311c6 0x2a1c07680cb0672 0xefc39483bb014a) (w 0x1340d0813d0986 0x2cc01984a709be 0x26e09881c311ca 0x215a052c2ad18d1)) (q (w 0xb2a091cd9717ce 0x40c18125014a 0x4963ba89f70006 0x131428a85350245) (w 0x2a2c59c4131894e 0x35bc385813d8642 0x4f44b341a18c3e 0x14ec092413d8c3e))) (q (q (w 0x237446781a1118a 0x145421c83b90262 0x129c26284c709fe 0xc3c4b541258066) (w 0x91433c8b3313d2 0x187c2fc827f0b52 0x4c602c86b715ce 0x35c09241c38dee)) (q (w 0x2f9442a41258136 0xce60b48d4e861b 0x7ba1c1c04910b9 0xe0c271804b008a) (w 0xfee06b8c2c8707 0x2941c24125824a 0x1dd45f7832b1afe 0x22fc0d088c8814b))))))))) (q (q (q (q (q (q (q (q (w 0x14541dc8439014a 0x29626284c71766 0x6860b4870b1a9d 0x15042a180d70149) (w 0xcc092809b0a7a 0x304c3c040a5894e 0x3640688729083a 0x6146168be90706)) (q (w 0x4942a08543014a 0x29604d8033094e 0x4b445d817310d9 0x48c4674125827a) (w 0x131c28a83b9027a 0x30a429a84a7098a 0x1c34435412381ae 0xee4092842d8e16))) (q (q (w 0x35c26284c70a2a 0x48e25381230a7a 0x131c1658c1305d1 0xe0c06b8185098a) (w 0x26c0528123030a 0x2312052c4a70066 0xd845d44123861a 0x1c3c46241258d32)) (q (w 0x1bec37c886a85d3 0xc341748876861b 0x11865f2884a85d3 0x2e223ac06303e1) (w 0x4d476280b981de 0xaac1648e111d9a 0xbba240c4a7098a 0x1b6c658451b9d7a)))) (q (q (q (w 0x165617782ed036e 0x21b228dc4dd0a35 0x18e4565459b84fe 0xcc06b84808b9b) (w 0x35c4af4481814a 0x2960528481030a 0x3a1a240c7890785 0x1a4634a858f0c72)) (q (w 0x1c0e34c83610dd9 0x138a39ac1b70b8d 0x1ce4079854511b6 0x1d6c41587730f4e) (w 0x1d0e0f780330eea 0x15bc49283870141 0x85c18087430ada 0xad418281f30426))) (q (q (w 0xc0158023004a 0x1dc43b787830786 0x10e427f80330eea 0x9625384c5098e) (w 0xac01187591055 0x2dc07989530e7a 0x117423184e30b82 0x131c3388033004a)) (q (w 0x1d3c4474025894e 0x24000838313e2 0x13142638439004a 0x304441e4025894e) (w 0x1f5a050c85510d6 0x9404d42178206 0x3fc5834025814a 0x1c2c19f86cb056b))))) (q (q (q (q (w 0xc0645f8d6f0c3e 0x129c26285150a3e 0x2b7446e456d90b6 0x210c2b688c88e7b) (w 0x3862012c025014a 0x2c1c430456d8872 0x1d0e48e8d9b1a0a 0x1d3e37b870b1189)) (q (w 0x2ec40768ab10e86 0xcc2b6845d09c6 0x1c2c41e456d8a2a 0xa0c0ad806a8eb3) (w 0x16fc5f78c5880d7 0x7bc271827d18d2 0x8c079882b03e6 0x27dc3ad80030056))) (q (q (w 0x129c3ba87730e72 0x10e4019809b0a86 0x9473780a50ada 0x1314263809b09fe) (w 0x280c519456d894e 0x117427180450096 0x44fb876f8002 0x39ac33b82f68f03)) (q (w 0x1d64680835f01fe 0x20f4418890b1066 0x2154691884a8f4b 0x10e44fb47bb90ae) (w 0x13fc26280331cde 0x23023f8c4a7098e 0x312c3d287bb02ce 0x7cc271827507b2)))) (q (q (q (w 0xc015802301e6 0x1dcc39c83b90fe2 0xcc73784390f02 0x131c27f84c50a2a) (w 0x10e43c0856d094e 0x39bc26384ff098a 0xcc04d80a5004a 0x6bc45a47a5894e)) (q (w 0x3b442688450b8e 0x118c2a184e31762 0x1e042b687a508ba 0x131c27f85150872) (w 0xcc2538e6f098a 0x293401280a50136 0x15b628a8778804b 0x231407f870b0e85))) (q (q (w 0x15b45588d9710c2 0x1cf442d456d8a2a 0x4c4211473d80b2 0x2312098c3b90dee) (w 0x15b426181310342 0x1c0a098c535094e 0x212441888330d6e 0x14d43ac8d4e8847)) (q (w 0x27da2b6c83d02d2 0x1d0e01487038066 0x336c4fc817d0705 0xcc10d8e6f016a) (w 0x19fc2d4421b8196 0x1eee29a83388f4b 0x17e450386790b51 0x1fc645d861f01fe)))))) (q (q (q (q (q (w 0x1641dc80cb0f76 0x1fee19c88548f77 0x1fc23ddc5350f76 0x1641dc80cb0e16) (w 0x20ae38588548fe3 0x313a3ddc7bb0fe2 0x366c15a47f1819e 0x14d419c88bb1a0a)) (q (w 0x1fec25384c30a2a 0xe0c3f842b58a6a 0x129c15b82db02fa 0x232219cc0cb0066) (w 0xad441583390602 0x129c3dd84c30a2a 0x4c62b681310a86 0x1f8a15ac0ff0235))) (q (q (w 0x4c404d430181fe 0x20c2098c025014a 0x14f429a884917ce 0x1d0c21982228673) (w 0x14ec253821b0447 0x86e01484c10a6e 0x130410d885b0445 0x130a10dc5370a76)) (q (w 0x129c10d856d8a3e 0x2cd443b421b8672 0xe7a3ddcc050e87 0x2e1c19d81670df6) (w 0x86c3dd884b10c2 0x86e29e80cb0672 0x212441986fb0845 0x9410d81308673)))) (q (q (q (w 0x343a012c0a50136 0x150c098c77500d6 0x145429a81690ef2 0x10e427f8843107a) (w 0x86e25384c5098e 0x19d2211c62f0e69 0x34b441947798db6 0xcc41e821b0f77)) (q (w 0x129c26285150a6a 0x1a543238cea8437 0x341476b47e393de 0x1adc36786cb049a) (w 0x1fec68288ba8ff7 0x16a23fdc6b70dee 0x163c30f88458bce 0x1fec46788d7109b))) (q (q (w 0x217622e84630e6a 0x38644648eb3117d 0x2dd2447c85d1c36 0x185c63448b581de) (w 0xac01181f304fa 0x1dd420e87c50e52 0x22d45e485430f02 0xee4447834b0d42)) (q (w 0x24ac3f1886e8c2f 0x38623f1c059125a 0xd56019835510ba 0x1de615987791169) (w 0x25ec365861f10d9 0xf8417384e290bb 0x1ca4015802303de 0x129c0ba87790cea))))) (q (q (q (q (w 0x8c0f7488f8a86 0x8e71087290056 0x1abc42ec42d10b9 0x1e3401181b7111e) (w 0x1e043ba8773083a 0x223e2a18033094e 0xcec6e982d71801 0x21c415481690e1e)) (q (w 0xd544478e6f117e 0x145427f821b0c2e 0x131426384390772 0x86e02c8033094e) (w 0x231443b817315d5 0x12451942d785d2 0x138a30bc1b506ab 0x1c6c07881b506aa))) (q (q (w 0x6dc1f043558e96 0x185c011878b0e97 0xb341e187510f06 0xcc166c40f0836) (w 0x2764377441b8052 0x1cd42e2862f0ce2 0x3c46604751836e 0x103c20d84e30166)) (q (w 0x29404d8033094e 0x1d2c271441b8052 0x1e4400480ef1c42 0x15143d387a906aa) (w 0x26c01984a70836 0x330220dc029014a 0x11743b784e30166 0xa420d874b881a)))) (q (q (q (w 0x9410d8033094e 0x133220dc09b014a 0xbbc17886710692 0x148c70d44cd836e) (w 0x1ea43de84cd0ff6 0x145422e84dd0a8a 0x3541aa44cd89f2 0x2cc27c85450f4e)) (q (w 0xcc26184cd09c6 0x3a2a3b7c21b094e 0x1dbc23187350ff6 0x106c2618515099a) (w 0x26c0528025094e 0xd2c45a89848837 0x186430886e0899b 0x87413b827d1cee))) (q (q (w 0x1334078871f0e4a 0x129c01483550f7e 0xd2c45a85430066 0x4fc68f46198d42) (w 0xd2c30c84c30edf 0x151230cc21b094e 0x129c1aa87a7059a 0x9430c841a859b)) (q (w 0xb3220dc09b014a 0xb5c42442cd8066 0xa406782cc85af 0x15142078cc0859b) (w 0x2cc07883550f4e 0xcc25382cd09c6 0xcc253874b0052 0x163c42242cd8052))))))) (q (q (q (q (q (q (w 0x103e41f88411216 0x8aa1adc05906b5 0x1644dc422b80b2 0xd6602c83588a8b) (w 0x281a30cc0590f31 0x164316474b80b2 0x1e2e02c8ad28c5b 0x263a3c8c0591261)) (q (w 0x164593479980b2 0x1ea602c8b2a8f4f 0x2cea3dec05913dd 0x16458f47fb80b2) (w 0x223e02c8b24908b 0x521b5c05906d5 0x1645ae401580b2 0x247e02c898891b7))) (q (q (w 0x6a00cc0590031 0x16456e401b80b2 0x24a602c8b50924b 0x3252495c0591641) (w 0x164327493180b2 0x5ae02c816a8c9f 0xcca14dc0590535 0x16454e433380b2)) (q (w 0x25ae02c8d0a92a7 0xd924c2c0591a35 0x164632436580b2 0x124602c84909313) (w 0x33fa4c7c0591c11 0x16414449b980b2 0x27b602c8da88513 0x321a4f7c0591c79)))) (q (q (q (w 0x16451d49f180b2 0x281e02c8d189407 0x21c202cc059141d 0x2f52507c8bf19fa) (w 0x1d345f88279045e 0xe0c30b80690562 0xd543c68ea91c22 0xf8251dc029094e)) (q (w 0x243bc81750f26 0x103c5078a3b0ef3 0xee40658033094e 0x86c16684dd0a86) (w 0x130c28a82e494bf 0x129c16b82cd0d6e 0x9410d80cb0836 0xb360ef809b014a))) (q (q (w 0x145416bc7bb1079 0xb945078c4e85cb 0xcc27180b301e2 0x86c065841b0a6a) (w 0x26c1668543014a 0x129c0ef80250986 0x19d41718e3485cb 0x5e43e286af0c6a)) (q (w 0x2fc43c6879310ba 0x9c69e83e103de 0x1d8a00fc001003e 0xac43a68bf1045e) (w 0x38441c1861700d2 0x7c1aa8e370f1a 0x145416685430066 0xb9426e84a70986))))) (q (q (q (q (w 0x86c065841b141e 0x77c04d80a5004a 0x9416685430ef2 0x77c04d82e5094e) (w 0x129c261851505ae 0x26c20d80a50a6a 0x2f6413c401f83be 0xcc38f872d03ce)) (q (w 0x9e41188eda83cf 0x19d4359830b132a 0x38940f38a3305ce 0x1d2400887450e3e) (w 0x8ea16bc0330e2e 0x2343b38ecf026e 0x1b6c17581b103c6 0xcc39286750d66))) (q (q (w 0x5f45fe859a83c7 0x8ee15482e703da 0x2340a180a302c5 0x7c447681b1046a) (w 0x78c359830b03e6 0x10f416b823b0cea 0x283c20e84330876 0x1ca426083b90196)) (q (w 0xa405980110e8a 0x1d1c0bb840f0066 0x3c41aa87290e66 0xa452f84e30166) (w 0xcc253801f0772 0x106c05280250436 0x26c16685430a82 0x1b7439a401f83be)))) (q (q (q (w 0xb74154851b05d6 0x7b40be859b0676 0x32c20d8a0f03ce 0x28cc1dc82cd0a86) (w 0xcc55f87170e92 0xa400f81b71c42 0x9404d80a50436 0x1c3c6a7408d83be)) (q (w 0x23441e8833132e 0x26c20d80a50a6a 0x283c421408d83be 0x2afc04684c30fe2) (w 0xb342a1801f036e 0x129c10d841b0196 0x9401980a50136 0xac4184401f83be))) (q (q (w 0x9e411d8674811b 0x28cc396808d0f3e 0x1c5c3a4871f0e52 0xa1c0f940a38066) (w 0x64c0a1815d0e5a 0x1e7c18582130606 0x28c0d882e70cea 0x1d2400887450e52)) (q (w 0x138c21e80330e2e 0x1ca47548177083a 0x7c29b853d0a76 0x13041dc80cb0136) (w 0x9401483550eda 0x129c0ef8033014a 0x3c451d84e28023 0xcc05284a70022)))))) (q (q (q (q (q (w 0x26c00f853b004a 0x59c316401183be 0x4446488dd10e2 0x77c04d801f0a7a) (w 0x21243d988408023 0x302433a40a39066 0x1e343ca81790efe 0x22d427181b107c2)) (q (w 0x2407780b51c42 0x29425380a30022 0x14f429d80250a6a 0x460ef809b003e) (w 0x18dc338825d05d5 0x50e0db87350b8a 0x27c178825b1a71 0x1cb40ae814309ba))) (q (q (w 0x14ec20e8433087a 0x26c00f85370a7a 0xd5439980230f8e 0x1c5c3a48a33094e) (w 0x2940198e21157e 0x77c0128029036e 0x27c208873a813f 0x440db8e21157e)) (q (w 0x15b40ef80250066 0x129c38c801f094e 0x234c20e4011803e 0xa4019872902be) (w 0x15ec1bf8068813f 0x1e0427182f10866 0x1e3404f80f1036a 0xcc05284a706aa)))) (q (q (q (w 0x26c29b853b004a 0x130400f801103be 0x1ebc33a41438052 0x1e341f0416382f2) (w 0x22d4271834502c6 0x50c00480ef016a 0x14f429d8025094e 0x77c04d801f0a6e)) (q (w 0x1a545f141438022 0x19d20b1c8dd11a2 0x31a43d8838b05c6 0x50c2b6400f801e) (w 0x7c29e8163094e 0x50e0ef809b0a6a 0x5d472f800f0045 0x147463b87750f02))) (q (q (w 0x50c26284c70ade 0xcc05284a702c6 0x14f429d80250a6a 0x440ef809b0a6e) (w 0x10cc660400f803e 0x147c0af84c30af6 0x1cea0a1c033187a 0x50c26284c70a3a)) (q (w 0x3c0db8e21157e 0x129c012801f0022 0x85a007c1df0066 0xf84271401181f2) (w 0x3fc34e874a803f 0x5f413a81ec804b 0x5d63a1884a8287 0x20f20bbc6ff1a9d))))) (q (q (q (q (w 0x5440041799d02 0x14dc29d82228327 0x79e3b4848083c7 0x21820f8c3490ecd) (w 0x33c262417782ee 0x5f47194213894e 0x1c7c19c838302ea 0x14d4019853d1cea)) (q (w 0x2ec474e87fe82eb 0xad4418421782ea 0x21ba10dc1671d3a 0x86c419884b004a) (w 0x150c3cd871f0cb2 0x84c0ba82170a82 0x29404d83bf0776 0x32c00781df0066))) (q (q (w 0x129c26184a7098a 0x3bc3d6801e804b 0x94c3b3401f8012 0xac4178818100d2) (w 0x6d41c1865909c6 0x7c38f80f11c22 0x14dc73a87750f1e 0xd4c75241758a76)) (q (w 0x162c59481b7011a 0x59c17488da8427 0x2b545d140a38146 0xba4293852f02d2) (w 0x84c0518db910d6 0x164c29a81df094e 0x28a109c77d0147 0x1a4129875f0ef6)))) (q (q (q (w 0xac4178818108ba 0x6d41c1865909c6 0x1e3c38f80f11c22 0xefc0ba80cf0426) (w 0x131426183bb0066 0x294012800f094e 0x38ea034c1df0136 0xac4178818106a2)) (q (w 0x3c470881b50706 0x15042a1879b0e3e 0xefc1dd80cf00d2 0x129c01284c50986) (w 0x3c0ef80330136 0x1a6557886a804b 0x284460803b1725 0x59c74e887310aa))) (q (q (w 0x28e696883c8143 0x3743e640a18142 0x5a46a28cfb0236 0x20cc425886b01fe) (w 0x29428f85930142 0x3c0ef809b0a6a 0x92050c0250a2a 0x14d469642138a3e)) (q (w 0x145410980690136 0x85e0ef80a5004a 0x19641bb86570f59 0xcc253858b190a) (w 0x1f8c43b421b801e 0x29403482171066 0x86c10985150a6a 0x26c01284f90142)))))))) (q (q (q (q (q (w 0x35d41c1406983be 0x7c38f42179c22 0x85c3f884c7077e 0x129c291879b0f1e) (w 0x28401284f90066 0x26c0348543001e 0x294051833b03be 0x84c01285150a6a)) (q (w 0x9200fc1df0136 0x7c435816918fa 0xa1433a401f8426 0x2d458d8e8f0b16) (w 0x1dd4763809f09c6 0xc945bb40258066 0xc1463c40698f62 0x57c03486750ec2))) (q (q (w 0x9400483830b2e 0xefc1dd8e750eea 0x29425384c50986 0x14f429d800f0066) (w 0x7c0ef809b0a6e 0xeec0ba40098a3e 0x26c25384c3077e 0x240ef800f0066)) (q (w 0x129c1df8174804b 0x3c0ef80330136 0x1a6012851d0012 0x5d40868bdd17ad) (w 0x1dd43dc8069098e 0x14dc00480250a3a 0xcc04d84a70a76 0x249a004c1df001e)))) (q (q (q (w 0x3fc6d140258df2 0x2864308069856e 0x28e00a801b0fa5 0x5a44d98ad513da) (w 0xadc42282d8816b 0x94293852f016a 0x2940bc80a10df2 0x242c9809b0a6a)) (q (w 0x129c0ef84c50196 0x240528bb1001e 0x5943f540a183be 0x3fc443806b022e) (w 0x2d60ef8855056e 0x1f7c24f882b0b09 0x1dd429a816900d6 0x150426183bb0a86))) (q (q (w 0x129c00f80a10066 0x77c04d8009001e 0xe0c067871e821b 0x43415b82db02fa) (w 0x1e6c1df8593016a 0x130c1dd85430eea 0x32c05080330a82 0x3c253801f098a)) (q (w 0x4360ef809b0012 0x3fc18d806b0fb9 0x150c3ba810d1062 0x32c1dd80a10a82) (w 0x26c25384c50986 0x7c0078033014a 0x249446240a183be 0x5a40bb410d90aa))))) (q (q (q (q (w 0x24bc58a41758a6a 0x138c48a80ed1c7e 0x164c0ef845d08c6 0xcc2918e1882ef) (w 0x4340ba817709f2 0x28428a800f094e 0x77c04d85350012 0x77c00480a51762)) (q (w 0x8ac31386d0821b 0xdbc1b485110f7a 0x5940478155029e 0x37407187eb0fae) (w 0x148c3ba80b500d6 0x1ae28a885501fe 0x2d615b888714e1 0x14d40198dc100d5))) (q (q (w 0x1454004800f0b26 0x26c2a180a109f2 0x1ae00f810d03be 0x20f40b485230261) (w 0x13e4086854300d6 0xcc05280a10a2a 0x77c00f809b0a6a 0x31bc3c8406b8012)) (q (w 0x86c45e80a18dee 0x20f4035809b0a6a 0x2446281df014a 0x19644cf8750821b) (w 0x1e443de88bd049e 0x1bdc6378c490263 0x25220bac8c50066 0x113437b8c6f0262)))) (q (q (q (w 0x13dc06781750a66 0x20f4462810d082a 0x14d401980a5097e 0x131403580090136) (w 0x129c0ef84c3077e 0x643ea410d801e 0x3a92098c0150036 0x2ca40db862f12c6)) (q (w 0x26c29a81a082eb 0x282086c1df021a 0x20f445e88c50a6a 0x86c05280091b82) (w 0x1ac086851509f2 0x1332004c1df0136 0xcc1df83bb1d3e 0x26c2a18541001e))) (q (q (w 0x7c004834b116a 0x131a050c06b03be 0xd2c05084c30ede 0x129c00f806b0012) (w 0x58c594873c8013 0x1834007809b0a6a 0x240ef80a51086 0x2d446f885a803f)) (q (w 0x164c26280cb141e 0x22fc0b4860d0c22 0x14f445f816918fa 0x3c0048843003e) (w 0x129c0ef809b014a 0x13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,544992735355641897),(5,1108016365720871127),(6,87970863448199),(8,1008906931979452512),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(17,8295763045718387087059775989792774),(18,140202833854684),(22,62871669684270893737582734),(25,67),(27,1153061708312076351),(40,122060220211335),(44,9408695262137929769110),(52,125356607971476),(56,454896551270432809),(58,959381083127947397),(65,1013431976714690720),(70,441397847418920998),(79,17614238565689860465460725778475008006),(81,8043708269823003770934),(90,8412539555860442251412),(92,26297162090371741957390355),(97,117112082899092),(100,118209647952019),(109,9076870068535266394319),(145,9445741894110068604982),(146,140202632290487),(149,119989023840511190087385094),(150,1026908682682105910),(152,1035947774888738918),(153,990890882524545076),(158,9445764411013391097876),(160,8301967182757513920662),(161,797227850733527078),(163,571992890830938144),(171,3173137230899041058820),(181,140750441848977),(183,105014568083509),(186,42540468429248190358116312044968271913),(188,1008875592206434356),(189,9261373532570748764310),(199,722988418740655753939327975428),(200,10773348923201055662084),(201,65894058146388948185825332),(208,1843422),(223,10846928735012546469894),(224,10847144907794660253702),(225,140203102290116),(232,1067410293070250020),(236,17114603703),(241,2150183035314890562401149867532309),(243,262473514278206863475046973444),(248,122105418783589787358388268),(250,53332622811201),(251,117110941851817),(253,1108003719927357575),(254,90713400713236),(255,436884902143926289),(256,1148549312122667180),(264,572017632124526614),(266,1121523864859746468),(270,35738289045525),(272,14462468055461750177808),(274,1108003719927685270),(275,30830597092504843537399812),(276,1148553160011006142),(277,12483674284),(283,810742502202318997),(288,66800826099900788803485832),(289,1153061708850012367),(303,119687567306487366009823269),(308,127005875388591),(310,127008962699430),(312,125908847091925),(313,140203236565207),(319,15369535652),(324,106115355779241),(327,436895898266763281),(333,12953534641),(361,468429893160902701),(377,104465886920854),(381,1107989974220185750),(384,15100993684),(387,17114652865),(390,141304357716032),(395,119859586490514),(397,10067542161),(398,2089209),(409,140200686035104),(428,12953575596),(429,140200686117036),(434,140200686051488),(437,1148544910854791304),(443,3837377684775725842509),(449,3837314625581896466439),(455,752167665607172197),(458,262474724200294771623815618598),(459,53332018733109),(460,990909030103941189),(467,80273342496835),(471,125359158239381),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(478,414377900129812485),(480,1459212464192790532),(481,1459221259950268420),(491,17114652862),(495,1468220762757849094),(496,1468229558850871302),(504,122060220784775),(506,1035945575865442438),(509,454910295971110953),(519,882804489857040436),(521,1310855),(524,77379554490082365961142422),(526,15053020595190753755202),(528,112709740839044),(529,8818012098223959105577),(530,113809252466820),(532,119989097627488584571437060),(533,120406322233476),(534,17247764544),(535,99515802632276),(538,53332622811168),(543,572024229798355023),(548,140751247286460),(549,108313439215748),(551,756685010942066728),(552,9224434989726633181252),(560,9445881505702946013238),(570,617050326775963686),(584,125909182636167),(586,112713230590085),(606,981902380739747986),(612,17114775727),(627,69521167678161807717236870),(630,122060220711062),(633,17114521735),(638,1837537925454864445),(639,52232909922324),(640,1002768005627685544232784904196),(641,968378385771675798),(644,9076816019291618558130),(645,121506840191070),(674,9445746390018014355616),(675,311992929939422362203222278210),(692,441403896880578610),(694,53332018872388),(707,77380624464302782478155950),(710,544992186539229222),(712,15436906723),(714,8275537585286510760625446454632470),(723,144297005627753958997277645950011090026500),(740,752161617823416390),(741,633902378359536635932738773170),(742,1153061709118496958),(746,1071984270166769830),(748,125906229469331),(758,4685909891720273322016),(761,2040039),(772,4464575992130507022343),(777,98531217857769513719308294),(778,17114652855),(780,1040435979809554582),(782,200118431744044),(785,1044961022799421613),(789,1044961022799618244),(794,1648378493358686254),(795,1648386740299874350),(804,1144045712428351662),(807,140204242903230),(810,135254628819094),(811,3837377684775725506565),(812,4464575992130506661895),(839,2040040),(840,140203236565158),(848,38387232159450402621153321),(851,140754200477925),(852,16712122561),(858,9408695262138332397718),(864,9076816018191838306482),(887,1153061708313116862),(888,113260906021007),(894,1319612968828518444),(897,32040223973969267557703684),(905,16711983297),(907,1751936540138848260),(908,53332018872340),(909,1769950938648330244),(910,230282539526695494737429979142),(911,1787965337157812228),(912,414377898519330836),(913,1751958533056086060),(914,1823994134176776196),(915,110016086962603933848379412),(916,1842008532686258180),(917,81919790981188),(919,100617462030469),(920,3350793),(922,4058752127206894788649),(923,544991084745760809),(927,1143996227424780340),(928,3350807),(933,1107986125795016852),(934,3252517),(935,17248010336),(936,633902377325937933076073472041),(937,140203236565190),(939,3252519),(940,141299324551220),(942,3350823),(943,1769972931565568044),(945,1783483730447679532),(946,31435797989182994966487072),(947,1819512527466643500),(948,1842030525603495980),(949,1108007568822427798),(951,51131653275669),(952,14352044320389790793794),(953,14499618272979467206722),(954,14942340130748496445506),(962,3252549),(963,140200551833772),(965,140750441906336),(967,3252551),(968,1153061707843354796),(969,3318087),(971,544996034964398118),(972,105015844151461),(973,14610298737421724516418),(974,127557309087889),(976,32039854998555396720312336),(977,3318097),(978,1130533264413204676),(979,1153045212618424492),(980,12953559214),(981,1153061707440578750),(987,140754602795196),(990,12685058222),(992,80273342496875),(993,756685010740740136),(996,1026900988382969956),(997,954843394345042004),(998,864771401797632064),(999,1143994578694602878),(1000,963850593599782998),(1001,819735405523927094),(1003,1008886589873487968),(1004,127008694321367),(1010,8486470663287281696936),(1019,140200686092433),(1020,127005338443912),(1021,9445881518899099713708),(1022,114905475432480),(1024,810728206269186100),(1025,15053034108739421585474),(1026,10738647061),(1027,1040457422433869993),(1028,7084401001952498221200),(1029,1108012515215138985),(1030,15503909074),(1031,1153061708849987647),(1032,544994935452770340),(1033,140752589668497),(1038,3984965149811403989012),(1045,141299458768950),(1051,3984965149812410720297),(1062,15504023748),(1063,3837377668281373466665),(1074,15503990919),(1085,2150098844208105591415719610859524),(1087,2150098844208105591415721020260358),(1089,125908377272456),(1091,8412530547011919970441),(1092,16711983287),(1093,1117012568181407864),(1095,1148518522240204950),(1096,15369773189),(1097,108314177495172),(1099,1116972980930379896),(1101,8560329705973257527465),(1107,8707854098071546609758),(1114,47832917008403),(1125,53332622876689),(1133,9445759892569351061664),(1135,572024230267854903),(1137,463924093772251215),(1138,51682885672982),(1139,69825297276990),(1140,8523332619641111781512),(1141,1148536116574019782),(1143,1071984270166614182),(1144,1153061708313116883),(1145,67624126308374),(1146,51682885394454),(1147,1153051261744619668),(1148,34088551882774),(1149,140754603049180),(1150,50583374045204),(1151,1148539965200285846),(1152,17114521810),(1153,10134519894),(1154,123709488226454),(1155,117112082702469),(1156,2398355985748178935849),(1157,130304208306228),(1158,130306355789908),(1159,140754066178268),(1160,15100723336),(1161,12953239688),(1162,495453140528439366),(1163,140202498072764),(1164,120960574963893),(1165,51682885673030),(1166,140754602991836),(1167,1153042463503818926),(1168,9445723850024745205800),(1169,1148553160883421371),(1170,140202632208565),(1171,140752589668572),(1172,140202632470709),(1173,1148553160883183793),(1174,140202498072757),(1176,1153058956044050606),(1177,17114800360),(1178,2150190453584401461496005454520324),(1179,140200014921878),(1180,127558718603460),(1181,127558718603477),(1182,1062975421309026473),(1183,15503909011),(1184,127008023134358),(1185,135255031472338),(1186,574474002033395896488501248134),(1187,123709354033357),(1188,140754603049148),(1189,17613609726801645310645872814238875652),(1190,1153061707440644256),(1191,572024229194113079),(1192,8412724170455587283040),(1193,140200686117045),(1194,249),(1195,9076653868811560468503),(1196,990897479594311744),(1197,1153027620096778400),(1198,140752589652128),(1199,30240126828564),(1200,756686656652083240),(1202,1116974629257904180),(1203,140752858087612),(1204,262470492037476332793191841836),(1205,140203236270257),(1206,140203773141181),(1207,1040456870329131143),(1208,17181909175),(1209,117110606307475),(1210,1153027620231151785),(1211,118210855846020),(1212,9445881513402212679855),(1213,1153058958325850293),(1214,140754602696880),(1215,1148522370866495638),(1216,15100993672),(1217,855784545856962695),(1218,12953510048),(1219,77379702055028306273009833),(1220,981902929958592644),(1221,103366375415956),(1222,127557107761288),(1223,1153058958325833902),(1224,8523292078996316143748),(1225,855784546259771542),(1227,810736450055700532),(1228,954851638131720256),(1229,140752253198397),(1230,47834460618772),(1232,9408852891972372971662),(1233,123709488152726),(1234,69825498669118),(1235,1153052362061684944),(1236,116010759012502),(1237,999920078253867162),(1238,292763115588943889),(1239,1153045214564843725),(1240,46733808001044),(1241,140754602959056),(1242,127005405552775),(1243,1144045712428294318),(1244,1153061708312797356),(1245,1153027620230996128),(1246,4685909891719199383574),(1247,968374537145335958),(1248,1143997327339405366),(1249,106114214838408),(1250,35737685082132),(1251,35737819324436),(1252,454896551270359060),(1253,32989040254996),(1254,87970997764241),(1255,88515048603696),(1256,571992890495352870),(1257,127557107744904),(1258,127557644689544),(1259,45633759518740),(1260,105007051849766),(1261,572010484829143110),(1262,69825297096763),(1263,140753327849533),(1264,554003234286264358),(1265,15100993705),(1266,38387232159441056772317225),(1267,35737685065760),(1268,1153061708850118878),(1269,262468981064678267941168398340),(1270,123709689569415),(1271,1013429776952729733),(1272,981897982156251301),(1273,123709488275652),(1274,32989040255012),(1275,262473514794756239832709087236),(1276,100617461989524),(1277,1062977070777917636),(1278,436899746759057425),(1279,34088551882790),(1280,3837386693623106936873),(1281,1040433780048076967),(1282,468429892288651341),(1283,1148553157863260349),(1284,9224412492627606724791),(1285,71335183677961888196108370),(1286,3837377660034230853670),(1288,571992890495377446),(1289,116010624778388),(1290,50583239802933),(1291,53332018872373),(1292,896286151345365074),(1293,69822679752751),(1294,8560329682331811217544),(1295,9445881521099734106327),(1296,77380034150470326601253037),(1297,1153052362061512877),(1298,140204578291884),(1299,15369674899),(1300,114905475416096),(1301,1153027620096827559),(1302,262474118076930293647676858374),(1303,8191322751502737924134),(1304,314473646127153998484904353836),(1306,9445804950009323200717),(1307,103366375415972),(1308,14899929286),(1310,105011884277870),(1311,67623992074260),(1312,4058752127206357917734),(1313,53332018757652),(1314,127558718603428),(1315,99517749108884),(1316,1044961022799356068),(1317,69825297104947),(1318,53332153114644),(1319,53332622876704),(1320,609126650398519927660924878935),(1321,8412674664949647474820),(1322,1148553160883396798),(1323,1153061708850118846),(1324,47834460635158),(1325,76774611343354311962173478),(1326,30240126844950),(1328,8560320698775009263749),(1329,572010485164728352),(1330,1107989974219931699),(1331,1071986469257216049),(1332,9371909852130196578344),(1333,9224480046622218576019),(1334,2040033),(1335,53332153114677),(1337,7674566190327676371077),(1338,87970863448087),(1339,936841641964216462),(1340,10067517576),(1341,1228945),(1342,46733271162933),(1343,1108007568553975958),(1344,292766963879641105),(1345,11342708884),(1346,14429716615),(1347,53332622934081),(1348,123709488275639),(1349,90713736257556),(1350,1013430876867526816),(1351,120960573808661),(1352,118211795779732),(1353,88515048620092),(1354,486445941139071012),(1355,1153058959466922157),(1356,1153052362061488304),(1357,2040054),(1359,140749636509869),(1360,1153027619761283232),(1361,7674638264415596716168),(1362,13429698115552707969092),(1363,9076811512392852299974),(1364,127008694296791),(1365,118210789040275),(1366,103366241173525),(1368,1026889990984695862),(1369,1153027619627049120),(1370,16712122597),(1371,16712122593),(1372,1026924081684324520),(1373,1107994922022486151),(1374,314470321470415540720478142508),(1376,127558449922184),(1377,17181909223),(1378,990909028157669508),(1379,8486452634044358377606),(1380,11208491143),(1381,9445881521099197178046),(1382,1153045214430601376),(1383,140752589529248),(1384,140754266464317),(1386,140752589545632),(1387,74357424264358147099336872),(1388,10738647173),(1389,120960574963845),(1391,114362497957957),(1392,9445881510650816422063),(1393,544758000333760900843413717028),(1394,122106193731489567393259552),(1395,140754267447484),(1396,9076843046387410083975),(1397,1153027619626942612),(1398,117112082825397),(1399,1153061707910340784),(1400,124807187701924),(1401,1153061709118496990),(1402,124806717800596),(1403,118211795779765),(1404,1013430327111630998),(1405,9445795929613512597664),(1406,125908511531156),(1407,1040432131183132807),(1408,125906229543045),(1409,1153061704621768879),(1410,1107986125795221654),(1411,1130504123932049558),(1412,495453140528439334),(1413,1040435979809628310),(1414,1044962121102721159),(1415,1148541614467727510),(1416,999899734335553686),(1417,140203236368577),(1419,468430992873930790),(1420,129757137567867),(1422,1071978770998018193),(1425,959375034069352613),(1428,495452590638030889),(1430,46734747664437),(1431,74357424264358147300638888),(1432,9076870068535266418886),(1433,9445881518899099844780),(1434,17114259637),(1435,1130533264211607716),(1436,9445795941160196800676),(1438,135802303979668),(1439,959359089606967336),(1440,15101116585),(1441,17282012711237326575327518455906025508),(1442,9445881513402213130416),(1443,9445881513402145570985),(1444,463926291520102436),(1445,824258248953741460),(1446,7785350250756039655556),(1447,1153045214564942031),(1449,544758000333760903042638323810),(1450,824251100920053800),(1451,25994783133581884581265412),(1452,103908211294240),(1453,103366241173637),(1455,743151119899574340),(1456,382843355748802580),(1457,2150190453584585897409895756611588),(1458,1153061708849987774),(1459,9445759907413227905192),(1460,752191854459879465),(1461,869298093987987519),(1462,1130538760830238870),(1463,8560316187477793742984),(1465,17614299425298978765985462970919084038),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1471,74357498236005667501957255),(1472,17114521790),(1473,140754602877118),(1474,1153061707239317694),(1475,106115690905654),(1476,121502545199136),(1477,77078171589914098054824056),(1478,140752253845691),(1479,7674777876553801015436),(1480,17114521793),(1482,3837386691973973729321),(1483,3837386693623241170985),(1484,549493036112338997),(1485,8560284662830829052040),(1486,35738289086496),(1487,14295908557),(1488,1117010919383556216),(1489,981897982156210240),(1490,247725470047715335),(1491,1144034165945630846),(1493,121501739794452),(1495,1035953266741813289),(1497,292763115857453076),(1498,76774722469722402436710526),(1499,14899929223),(1500,120960574963733),(1501,17114521813),(1502,118211393142934),(1503,9408965508355497582782),(1504,1117010915222388856),(1505,69827176046639),(1506,141301539963061),(1507,140203571814588),(1509,118211594469559),(1510,4021795574921199894572),(1511,13466600604851732316226),(1512,4021795574921199894577),(1513,110621398517228527652814894),(1514,32038895664264827462058000),(1517,127008492937429),(1519,3099395315889445421062),(1520,140204243271902),(1522,140754602934455),(1523,17114579127),(1524,58830852235300),(1525,140202632470718),(1526,131404324577447),(1527,14905541226988472623148),(1528,30239858483222),(1529,247725470584791078),(1530,8486529173794392449040),(1531,35737684967444),(1532,468430992672219143),(1535,486445941273698340),(1537,3837386691975785865248),(1539,9445701345220747591734),(1541,9445881511203122577584),(1542,486445941273698372),(1546,17247526976),(1547,9076766462650871070886),(1548,968378385771675814),(1549,120960709206164),(1550,9445723861023552995476),(1551,4021732513529488326700),(1552,8523702366),(1553,69825297104955),(1554,69825297129531),(1556,17248010304),(1557,3431436709216217350150),(1558,454899300049428500),(1559,468430991934283783),(1560,468430992672546863),(1561,140203236540631),(1562,468430992873545735),(1563,572024229194244175),(1564,633891797970984509971146514500),(1565,108312969494662),(1567,1026940575633997924),(1568,414377900465856589),(1569,69825498636355),(1570,127008023158934),(1571,53330676531260),(1572,17114562748),(1576,869294795519344656),(1577,9445795929612170174575),(1578,1144020420103487504),(1579,58830852235332),(1581,454893802491289620),(1582,121501739794485),(1583,92919471194260),(1584,7859258812695676240004),(1585,212945636320753039272520499204),(1587,1837529677708247086),(1588,14905446628855839596585),(1589,571992890025566240),(1590,9076843046387410460847),(1591,17114243245),(1592,981902380337037398),(1593,292764215503298592),(1594,118211594346631),(1595,123314344747336099095494722),(1596,35738289135648),(1597,21103644601263457654040081686669410348),(1599,468430992873914404),(1600,4095636594411230838790),(1601,1153027620231151761),(1602,463926292258414633),(1604,2619734925730520383492),(1605,127008023117960),(1606,136354073288824),(1607,140752857825467),(1608,4464575992129231691817),(1609,3911173669917072728105),(1611,463926290647785513),(1612,633902378211985201893505482950),(1613,122408425186410819356295234),(1614,572024777003687974),(1615,70126220825214540153864254),(1616,121502545084448),(1617,34088820334630),(1618,1004420928631717972),(1619,70126147164355531113824388),(1620,1004420928095387712),(1621,463926291654434857),(1622,140202162446514),(1623,35738289143825),(1625,609136625549340423124380074134),(1626,1044949476517675141),(1627,127008492937366),(1628,135254360342735),(1629,8560316187477793636484),(1630,609136625549358428175966994566),(1631,454892702778163205),(1632,30225949706249592599789572),(1633,127557309087877),(1634,8560316187478465282246),(1635,3837386668332997222436),(1636,122060220588167),(1637,1040453574142902404),(1638,262463237818372264576912883718),(1639,140754602860749),(1640,936844940499099788),(1641,1153061709118619823),(1642,66801010733996155004666020),(1643,127557308579911),(1644,70126147096801536703266948),(1646,1468220762757849127),(1647,463906499438460975),(1648,463901001544548359),(1649,468430992672694351),(1650,140202431144134),(1651,1148553160413692102),(1652,17114603740),(1654,106115020243092),(1655,2040001),(1656,727939573918184966781059522583),(1657,53332622876737),(1658,515044718053547161498277707908),(1659,67102983767830900373586054),(1660,6678478047391253561384),(1661,12148015237),(1664,137454793007324),(1665,2039991),(1666,140754267447516),(1667,140752858087643),(1668,1040432131183288470),(1670,9445777926760882086064),(1672,7932856639454627004456),(1673,1067410293204492356),(1674,1108007568553951415),(1675,855784546259615879),(1678,99516540919941),(1680,116008275746948),(1682,1187975),(1683,756687759519809576),(1684,17181909221),(1685,2040023),(1686,123709958095041),(1687,1044931881915957381),(1688,141298518982696),(1689,10738630791),(1690,117108055801989),(1691,1153049061915730065),(1693,8412530547011919970436),(1694,468400752277233669),(1695,1153061707239112879),(1696,1062977070912282788),(1697,17114800357),(1698,12282232967),(1699,292768063391268881),(1700,125908847075538),(1701,1153051262080164028),(1702,1153051262550024368),(1703,140752589668512),(1704,9445858995394210054164),(1705,81917978796085),(1706,9113718516834765176980),(1707,1031423832416919700),(1708,463901001544704022),(1709,77380661294717441678770326),(1711,15089679871965743341574),(1712,125908377288852),(1713,752161617890566214),(1714,454899300049461268),(1715,423386197419933718),(1716,572010484829167681),(1717,571992890830938160),(1718,981901280825409620),(1720,1153061707238989887),(1721,3837386668333064380454),(1723,1071984270166999255),(1724,140754603008175),(1725,140750441922748),(1726,17114603728),(1727,46733606690866),(1728,46733606707253),(1729,1153061708313141438),(1730,92918800089233),(1731,140754602811582),(1732,12953239700),(1733,1040449725517054102),(1734,7932955736241568268438),(1735,11342708886),(1736,140754602696873),(1737,981897982155816976),(1738,11342626964),(1739,17114636508),(1740,1148542163887775922),(1741,140752253788333),(1742,1153058959399592109),(1743,752158319288533062),(1745,1026920232789393556),(1746,16712007895),(1747,1153052362329686185),(1749,1004372540053184550),(1750,38387195238940657437827113),(1751,53330676514864),(1752,81917643235378),(1753,9445795942808658780335),(1754,14430150861),(1755,127557241962632),(1757,1044953324808372359),(1758,15101296800),(1759,125908847075509),(1760,1843420),(1761,17181712604),(1762,117110136520868),(1763,127557309071529),(1764,1044935730206638215),(1765,35738154827793),(1766,9445804952206936891567),(1768,1044962122512498852),(1770,1031427681311695017),(1771,77380661366800326631866544),(1772,114362498449541),(1773,1071984270166909094),(1774,571992890495352854),(1775,66800826311576018939420808),(1776,999887088542466111),(1777,127006882168968),(1778,1040435979809603750),(1779,9408911461862038323398),(1780,1144032512986611838),(1781,1153051262549876912),(1782,81917643251765),(1783,125908511531215),(1784,1062977070777794597),(1785,53330676457520),(1786,9371702663459204046949),(1787,140203236311206),(1788,1044962121103302792),(1789,2576128490155799620174094440783916),(1790,2028404386586195586889184733970438),(1791,887308094182588581),(1792,1044931332160127112),(1793,116560313360519),(1794,727940178971584252433408524294),(1795,15089819494550180372486),(1797,12752183462),(1798,67103426629303556386209934),(1799,1044935730676441223),(1800,391858251249369095),(1801,1468229559052197894),(1802,82473305383048),(1803,572017632325853246),(1804,311992929976338370547801489474),(1806,105007723020320),(1807,959366238378991749),(1808,47832447107091),(1809,1108003718115508390),(1811,14315123789751604518916),(1812,118209648001171),(1813,10256777048639016419346),(1814,77078245480481981489201327),(1815,69826371084375),(1816,127555161366694),(1818,572017629976780822),(1819,30830486412040401280090116),(1820,68010268644528307246350356),(1821,2576128491667288936085707345477676),(1824,21103746035597721608254844369900052517),(1825,252559716987521837668862312452),(1826,8486529194685113376822),(1827,262463237744553761983627837444),(1828,675614714923229234),(1829,17614096561584327188230061121174118446),(1830,144295842370696156140246925981062556663840),(1831,792726454156722215),(1832,1071984268623061157),(1833,247607956756593339174915981316),(1834,262460819745340580137078677510),(1835,572017631654699070),(1836,1008926177124515936),(1837,140753462165709),(1838,262470492037476332790507159556),(1839,122105418783588137889505312),(1840,122060220588179),(1841,1153049063325302960),(1842,1153049063325442224),(1843,9445795938410880925884),(1844,454892702778335252),(1845,140753327849651),(1846,1108003718585311410),(1848,2028404386586195586886435954900998),(1849,454896551270432813),(1850,119687567288493311217205314),(1852,14765695109),(1853,999917327058518166),(1854,118209782218888),(1855,140754267504701),(1857,127008694124740),(1858,11342626837),(1860,140754603008225),(1862,123700763050004),(1863,262474119257666047147430658054),(1864,127007553274052),(1865,463904850171043881),(1866,3837386668332997222408),(1867,10738622600),(1869,423386199232012307),(1872,53332018855968),(1873,127006345191605),(1875,1153051262348558512),(1877,3136189716049103593478),(1878,74357424264358147099312296),(1879,71335183677961894102401192),(1880,140752857989296),(1882,1010197459362776192571587182654),(1883,243207025469734916),(1884,53330676531248),(1887,572008833883758630),(1888,896324638145159302),(1889,105009870544944),(1890,247613700556306142509884555268),(1892,454910295165779973),(1893,1153027620096893088),(1894,382836208453361669),(1896,172881056005563541084963187352185109266436),(1897,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3842007c0d71029 0x35c419401f8556 0x26e00f8e0680d7 0x1c541508ab30f4d) (w 0x2043028ac08143 0x43606588fc814b 0x58e00d80190325 0xe7c1d2829506b5)) (q (w 0x84e06b884882ef 0x3fc02cc37300b1 0x5dc19a8288842f 0x1bec6c8417792fa) (w 0xcec4a989748437 0x6c3e142238df6 0x96e4f6823b802a 0x5da13cc2890745))) (q (q (w 0x2bac00741778df6 0x129c0b384c50196 0x3e10d86fb0012 0xaec07e819b0f9d) (w 0x43416c8c5f05be 0x59c004882f0676 0x129c2628213021b 0x334c3fd400f801e)) (q (w 0xa1e1ba8d3e850b 0x19f416c82958f7a 0xa1635b8c6f050a 0x32c03588771852) (w 0xdd4115406b91fa 0x3c29a806a856b 0x1ae26487fa801f 0xb6416f867d032a)))) (q (q (q (w 0x25c7068154859b 0x129c04d42d781fa 0x1c7c0788bf08137 0xb8e1a488b50716) (w 0x317a172cbf91c09 0x5a454142e982b2 0xc162de81c08607 0x160a184cb35105d)) (q (w 0x187c2d8430b8e16 0x1bdc14243398bf6 0x23f41aac0cb06a7 0x5f45a1838c86ff) (w 0xac416c82db0642 0x27c70882a90ce2 0x32c0af80cf05c6 0x14dc29d88fd0052))) (q (q (w 0x3c26183bb1cea 0x2182171c033094e 0xb8e29a82e306fe 0x23f425381e30985) (w 0x96a0f1c2e3001e 0x14bc0b489b315aa 0x1be4012825b8a4e 0x14d4004882f1046)) (q (w 0x20448842e383c6 0xd5418188c486ff 0xb8c0f185350196 0x356a0f1c4a7098a) (w 0xdbc70542e386ea 0xb643de8309038a 0xadc00488fd0196 0xdd471641e383c6))))) (q (q (q (q (w 0xe5c41843098d2a 0x21041ec88e886ab 0x3c4304847b09c6 0x205404f857b0102) (w 0x107404d815f019e 0xee400380090776 0x129c0f184c50986 0x26e00785370a76)) (q (w 0xd5404d8397107d 0x14d40e1800f03c6 0x3e25384c30772 0x149c07b80fd0325) (w 0x2b542c08c5f159e 0x205441e86f902d2 0x32c00480d70a6a 0x3c25381e3098a))) (q (q (w 0x26e10984c4801f 0x2f9c00784a703c6 0x129c0f1809b0a6a 0x1bdc14a8c48801f) (w 0x27e28f800e8137 0x16020c9c5350135 0x14540c941e38df2 0x27c41e4193801e)) (q (w 0x13e470c41938326 0x14d40128192852b 0x260a012c00f0a2a 0xa6411541938206) (w 0x18141038355851a 0x14d437b8122882b 0x86c4354123813e 0x48c1558d7f0837)))) (q (q (q (w 0x94004809f1046 0x48e3a48190804b 0x205a21ec1690049 0x10f40f1446383b2) (w 0x9400785150a6a 0x78e1828674804b 0xc161b783690455 0x148c04f88990529)) (q (w 0x2312007c025001e 0x138c076829586fe 0x20bc253800f08ba 0x3e04f80250012) (w 0x101a012c0ed11c9 0x11bc374409f8c0a 0x15da21ec3f508da 0xba647e80cb05d2))) (q (q (w 0x59c4e6815d0fb5 0x131406588190aee 0x2394076851f094e 0xba2236c00f0012) (w 0x19d2174c8e501da 0x1206394859709fa 0x11b4174c51f05d1 0x18bc48a446d801e)) (q (w 0x199c13287bc893f 0x18942498e5b0d9a 0x157c2b38ba2899b 0xd54320866289f3) (w 0x1b3422183370f7a 0x13f635b86250d96 0xb2c1648cbf0901 0x12843ee4481898e)))))) (q (q (q (q (q (w 0x146e20281610a23 0x2560e3809500c1 0x148e26f804d1d55 0x5be6fb816f07ad) (w 0x189c10682450da5 0x160e37b86050532 0x11b60078cf308d9 0x167a2c2ca230f0d)) (q (w 0x32c142459782fa 0x3b46ca459b898a 0x157c2b38e588c2f 0x1bdc14284fd0c5b) (w 0x208c26280cb050b 0x26a396c009094e 0x365437c855904b6 0x239407684c50196))) (q (q (w 0x11b400484a70e5a 0xee4052425b801e 0x3b474284c48e5b 0x129c12d881511ca) (w 0x208a12dc00f0012 0x3122399c009050a 0x1f5c03680950f7a 0xf6439980dd01c6)) (q (w 0x208c47280ed09be 0x25628a8009094e 0x1274399c6050cc9 0x1cf62ac809a8e77) (w 0x2523a1c72d098d 0x1454007846d0e7a 0x2042c1409584b6 0x33a441e458380b2)))) (q (q (q (w 0x11b412d8515012a 0x2420d8822812b 0x2154076858284b7 0x129c06b84c50a2a) (w 0x11b447280091046 0x39ca20dc00f012a 0x360420d473d8652 0x96e04a846d04b6)) (q (w 0x342220dc0d70129 0x946c74745857e 0x205c0b983648e8f 0xdac21e43659032) (w 0x2046ca8e031682 0x212c34c84db097e 0xc3401286b702e6 0xd943a3800906ca))) (q (q (w 0x120472940258012 0x1314263802b046a 0x2394077895f0592 0x106c01282ab003e) (w 0x11b40078009094e 0xcc12d80950582 0x18e414c865e804b 0x129c3a1430d8be2)) (q (w 0xdae195871c86cb 0xd96004836508c5 0x2b3c11dc0190475 0x28e00c80a2887b) (w 0x96e20d836504b5 0x120401583291ca5 0xaac077895f0592 0x106c26284c704b6))))) (q (q (q (q (w 0x9447284df009a 0x2425380950066 0xd5c1154025801e 0x231428f810c812b) (w 0x436012884910ee 0x434050c1730141 0x21dc004882f1092 0x29bc462410d804a)) (q (w 0x226a086c025021a 0x96e68486870be2 0x21dc08681730e8d 0x94004882f001e) (w 0xd5e15b8d08821b 0x244178cf30529 0x3c08688e501da 0xaec676400f804a))) (q (q (w 0x45c03c806f0f86 0x14f447280ed02ce 0x960658009102a 0x46c67d8d331a4d) (w 0x944118173021b 0x9600488150196 0x129c26285151a59 0x23940768cf8852b)) (q (w 0x5cc67d82950a6a 0x20540128a4d1046 0x3c00488190012 0x7460be81d0804b) (w 0x78a14ac1c50455 0xbb417786db06a2 0xd96216878a83c7 0xcec007853d02ce)))) (q (q (q (w 0x36036800c8837 0x3c29e830310d5 0x11b607e8d8e88c7 0x118c06e80e30f9a) (w 0x9420d886b02d2 0x1e9a20dc00f0a7a 0x256c19e83350512 0x265c41984638e1e)) (q (w 0x3c29e841b107a 0xd7404a441b804a 0xcec1748364812b 0xd9620d802502ce) (w 0x940b482e910d5 0x943a383650836 0xba44cb43658836 0x1c76386895a8903))) (q (q (w 0x106c01282e91079 0x20cc240846306ca 0x96012841b06ca 0x208c086c1690219) (w 0xba6004800f0a7a 0x1f0a1b2c1691a89 0xba406e80e30826 0x3c29e882302d2)) (q (w 0x1d7463342e98012 0x964027841b8382 0x138c71a82f10b7e 0x3c1a58543094e) (w 0x35a401244818012 0x96420d4743801e 0x1b9475f845f0b7e 0x137c02680090696))))))) (q (q (q (q (q (q (w 0x106e00788e5094e 0x37407183650f85 0x208c20d8817021a 0x9400482e90e86) (w 0xba6117838c821b 0x382a181c30310a9 0x1ef40e28365860a 0xc0c15b898b148e)) (q (w 0xc0e086800f0a7a 0x1d0e51b81950609 0x8223a3c7bd0326 0x1d0a2f5c1cf0bd6) (w 0xdfc3eb47438f7a 0x64c1b787468e93 0x11b23a3c0ff0e92 0x1d1c42a87d302d2))) (q (q (w 0x14f418180dd01c6 0x432181c10d001e 0x9424080ed1b2a 0x16246cf446d8606) (w 0x17ac2d68209117a 0x244445d819d0bfe 0xefc1dc874900da 0x131c21c841d0e52)) (q (w 0x32c06e80e311fa 0x3b426e80f108da 0xc0c1a58481116a 0x14f42a085430066) (w 0x4340078025094e 0x11b612e86348607 0x2af472682d30711 0xe262c586e50c66)))) (q (q (q (w 0xd3436c81bf1611 0x2dc2c586750712 0x145c21c80f316e6 0xc0c30b88e481e7) (w 0xdfc42a41bf821a 0x35a447280ed0e8e 0x4340df80dd01c6 0x43600780250606)) (q (w 0x37420dfc58b06ed 0x106c0864377833a 0x2052086c0250606 0x20f4418800913c6) (w 0xc0e086800f0a7a 0x3b40048d951029 0x239426383898196 0x17ae0868303094e))) (q (q (w 0x3ca1c4c38911c9 0x13461286050a36 0x31dc3a0875d0102 0xf6c1dc8b41107a) (w 0x3b41ec825b1082 0xe2447e883511ca 0x205441884a709be 0x43418185eb0012)) (q (w 0x38e2079c00f004a 0x5a462f80cb093a 0x14f4240883d01da 0x2054079841b0a6a) (w 0x242538025021a 0x59c4c24025801e 0x118a086c86b01e7 0x129c596430382d2))))) (q (q (q (q (w 0x2f0c1c24389804a 0xf6e6b28bef1c76 0x1ca44fb86091179 0xaa4157802b1a12) (w 0x10741958d7f059e 0x9407f810d0752 0x150c2a084c10872 0x23f220dc00f0a7a)) (q (w 0x944f1841b01ae 0x1cb442a441b8712 0x3c29e83890836 0xac1ed83c28837) (w 0x35fc167866d055a 0x1dd426080250656 0x150c21c87710f06 0xf6e1d4800f0a82))) (q (q (w 0xd7c38787a9073d 0x3fc0b488191622 0xf6c50a4463902e 0xe2420d882308c6) (w 0x2425385350a7a 0x263a1c4c025001e 0x36464443db9016 0x239426384df01a2)) (q (w 0xe2401284a70066 0xdae1d4836a8837 0x129c26f83d91681 0x187c3d244638712) (w 0x96a240cd050bf6 0x1341b5425b9322 0x129c50b810c8983 0x129c47284df0982)))) (q (q (q (w 0x118c20d8389004a 0x118c28f88548837 0x148c472441b8836 0x106c25384c50712) (w 0x3aac263441b804a 0x137c026802506d6 0xdae1c488e5094e 0xdac40c81731b79)) (q (w 0xdae004841b0a2a 0x941b58eab0989 0x239425384df009a 0x285c411436b8712) (w 0x106c01284a706d6 0x16f41f0436b8012 0x1d6c36d87930cea 0x13740f182ef05da))) (q (q (w 0xac72e41e38a86 0xe2626382cb0872 0x1c7c3b183511d69 0x277401582350e52) (w 0x3bc06b838887c3 0x15042a181e309c6 0x129c00f82ab0012 0x9400782e1000e)) (q (w 0x10e41f041e386d6 0xaac26382cb0592 0x3bc06b82e1000e 0x7c0f1891b11ca) (w 0xdac012800f094e 0x3e01284a7142a 0x21c2012c29b0741 0x14f41a588bf0142)))))) (q (q (q (q (q (w 0x183430886df0dc2 0x286004800f1052 0x1b7c29e89e3117d 0x24414860d0c22) (w 0x3c42180a110b6 0x7342e188d08143 0x78e307860d035e 0x78c1b5c37305e9)) (q (w 0x237434c80091052 0x210c42d82b70142 0x78c17c4389801e 0x3c41488e501da) (w 0x32c6ab43e18012 0x106e62b84c71192 0xa416d85971981 0x26c46e44638196))) (q (q (w 0x23f4260c5150a6a 0x1044305841b08c6 0x210c0048829111a 0x19d415982a90142) (w 0xe24007860f0c22 0x1ef45564411894e 0x1adc2608309098a 0x3c427183dd11a2)) (q (w 0xe2405088dd0822 0x184433a82a90a6a 0x3c42184a70c1e 0xefc1bb88c88143) (w 0xee44688e370bea 0xb9c26f841b0b86 0x3bc07886750552 0x105c30884a711ca)))) (q (q (q (w 0x284446860f0c1a 0x3c41488430712 0xb9e06b80a18012 0xc261dc80a51051) (w 0x14f446e869906d5 0xdac18488be86d7 0x20a40f182e7098e 0xaa4155885b0012)) (q (w 0x28430786110cea 0x2372004c00f094e 0x2436f83e10d32 0xaac42d82a90c1a) (w 0x183c25386110cea 0x1d2a004c00f0142 0x35a441e400f81fe 0x78e0cc8a488143))) (q (q (w 0xb9e07b80fd112d 0x3802184c63d0ba5 0x71c105436b8c0a 0x33ec1734377851a) (w 0x20a1bfc37f02d2 0x190c33140838aae 0x241bf88c28713 0x14d437b859a877f)) (q (w 0x129c2bb853d11c2 0xf86004815f0a3e 0x1bba208c55f1115 0xf841df44178abe) (w 0xcec0b3871c877f 0x241df887507c3 0x106e2fd820c877f 0x16aa231c70b1a09))))) (q (q (q (q (w 0x8aa260c61f0bf6 0x3754578851b9492 0x82410682610f7a 0x67404085ff0a47) (w 0x165e07b87d28a87 0x238c20e8c2f0e51 0x16f607b87c88b37 0x148a2f5c15b0fd5)) (q (w 0x181c3474523833a 0x8aa1dfc3bf0c0f 0xb6416f82b9032a 0x2430388468c13) (w 0x11c39243bf877e 0x18841e385b0808f 0x10462b384108c17 0x190410582670ddd))) (q (q (w 0xb3419b87bd06aa 0x13f40658411059b 0x129c26286050102 0xdb41aa44fd8a3e) (w 0x113428385328c2f 0x149c29781628c6b 0x1b661558ddc8ceb 0x18bc2ea46db90be)) (q (w 0x67c1e785b08e3b 0xac5b0472d8bfe 0x165e07e85968e8f 0x1d2607e80f70f9d) (w 0x7723adcabb0765 0x6bc17741dd84c2 0x1d861908b6a8ebb 0x12745a085450149)))) (q (q (q (w 0x1db653783be814b 0xbf2309c6130ae5 0x5a4052477986de 0x1dee0c48968814b) (w 0x1c723bec1bd1c8d 0xac263471d87b2 0x23ba3bfc2cb1d8a 0x8066f282bd0402)) (q (w 0xc3c0c51d13ed 0x1e7e3bf84c7098a 0x1e023d3c0930159 0xa2c11547818002) (w 0x1bf40c84297852e 0x244f188c28323 0x1eb66c0885e8dfb 0xefe00483bf0dfa))) (q (q (w 0x1bf6293852f1115 0x222a3d7c30310e9 0x2b3c2c08ad50a4e 0xefc3d747b182d2) (w 0x230a1dfc0091186 0x17d450e47af959e 0x2b542a6888a8f67 0x14bc121888a8f77)) (q (w 0x189c11547d58a4e 0x23823f8c6d30fc7 0x396c20847fb9ad2 0x1ffe35b8af30c72) (w 0x9e20f8c34503e1 0x256c19e833506b2 0x1ec4461427982ce 0x118c33f84c08f63)))))))) (q (q (q (q (q (q (q (w 0x1ec43d787ba9017 0x13023d7c8c302d2 0x85c49b81990d0e 0x1db41df419981fe) (w 0x1db637882fc877f 0x27c2184c3090455 0x120435c848b092e 0x1206231880b130e)) (q (w 0xa8431380950739 0x1eee07e87ce8f63 0x202e07b80fd0f99 0x21162af85670145) (w 0x3b4242ec359073d 0x9d423a48738306 0x186c41b4475822e 0xc84427488d8da6))) (q (q (w 0x162c0c2859e9183 0x1946328892a91a7 0x27a2471c61b11a5 0x11cc5b248ed8ace) (w 0x236a48dc6b70dd6 0x149c11d492b82ce 0xbd45158eac925f 0x193e1b0864e85eb)) (q (w 0x24de167899b1039 0x175242ec16d10b9 0x189c1ad49538c76 0xf5c313878692c7) (w 0x25f613c882692eb 0x19924c1ca6d1079 0x323414d89878c76 0x367435c86bb1116)))) (q (q (q (w 0x16a42d583c71bfe 0x26462f4858f0c3e 0x211a4cac1671d95 0xefc53789979256) (w 0x267e2c989550012 0x25544cf80090f5d 0xefc1608990933f 0x2446a899f119a)) (q (w 0x323c115499192aa 0xe7c1d28263153e 0xf1c73349b38676 0xcec4f6c61f0b52) (w 0x12fc2f48991108e 0x23544cf88cd0b1e 0x1ebc2b5800912aa 0x17524c8c9550012))) (q (q (w 0x1c344c8499f84c2 0x230c38787ae9323 0x197a4fbc95514de 0x25ac31c83d712c6) (w 0x26ce4d988da92c7 0x26ca4f6c58f13d9 0x16b24d9c27902ce 0x175a507c3cf034a)) (q (w 0x1c344d9405b80b6 0x25544fb88471367 0x285619e835893ef 0x13143098e070f29) (w 0x1abc3674613894e 0x145c747845f0dbe 0x13430985150a3a 0x129c29e89db11ca))))) (q (q (q (q (w 0xf1c6f589f0943b 0x16ac2d486b90536 0x208c2f288ba93e3 0x197c24e861f1457) (w 0x22ea519c5dd0cca 0x21744114a3b90ba 0xa6c6478a3b0bca 0x27b4515429d853a)) (q (w 0x21762ee83a502e6 0x12fc0198a1d053a 0x28ca14ec99113ee 0x1ea414d863d142e) (w 0x2644253829d066a 0x59c1d2429d93ee 0x187c0d649ed8542 0x18f41028d2f0cbe))) (q (q (w 0xcf419a87a91406 0x287616082a113da 0xa72519c2890415 0xa764c885dd143a) (w 0x2b9c647867f13e1 0x285c45e49f18c3e 0x27c419a829b1a9a 0x17744138baf0c3e)) (q (w 0x2644253829d04f2 0x37d4467429d93ee 0x17744f88963143b 0x197c30f88ce9477) (w 0x1ea4417863d0bca 0xcd42ee829b12c6 0x191c2e94a3b9476 0x28ee13c8a3a8c8f)))) (q (q (q (w 0xcd43d4829b12f1 0x17745d7861f15ce 0x28ec46b897d0d6e 0x27dc4c8829d12f3) (w 0x20fc2f28814853b 0x1454531885c9477 0x2ae45b381590536 0x27c425f8a3b11b6)) (q (w 0xa744fb89910bba 0xa6c31e865e90bb 0x28ec3d4861f1493 0x177442e83350676) (w 0x9e414e89f71322 0x17744f88bae90bb 0x2174420833b12fa 0xa7614e89f71322))) (q (q (w 0x25e231ac6351291 0xa764fb8991053a 0x2cc06a804d044d 0x13144ed88e50ae6) (w 0x89e28f853d094e 0x1dfc16481350171 0xaac25380d7098a 0x1dfe5018a32826b)) (q (w 0x232214ec70d0539 0x21762ee85e513e2 0x2442e82791051 0x1c3414e895511b2) (w 0x1dfe040877e90bb 0x232430f870d1491 0x1ea43bf88290bca 0x234442e833d066a)))))) (q (q (q (q (q (w 0xa7446c80090bba 0x265442f429d92aa 0xefc41680d718b6 0x23341df89970eff) (w 0x1dfc466485d93e2 0x17e44cb885d0bf2 0x23323bfc3bf10ba 0x21762ee85e113e2)) (q (w 0x1dfc42e82791059 0x1dfe3868955053a 0x177413c89f11049 0x178c2ef870d0012) (w 0x1dfe14e877f0012 0x197a42ec1671541 0x208a4bcca3304d6 0x29bc13c88251cca))) (q (q (w 0xcd400485dd0536 0x242ef85e30efe 0x25e24bec29d13ee 0x242c04087a90512) (w 0xcec19a897d102a 0x177c2f185dd0efe 0x1c3414e89f70012 0x145433f8a0a8513)) (q (w 0xa7630f896715ce 0x27c23bfc5ef12c5 0x2c0c597490b8bf2 0x258e15b869906c2) (w 0x924bcc49d1d61 0x16644ce402586b2 0x2646004897d92be 0x26564ce8599059d)))) (q (q (q (w 0x10624cbc5150279 0x18f43d444198aae 0x323c14d45578cbe 0x1ae431d8ba293e3) (w 0x8f42248ae70cbe 0x16ac75785a9048a 0x21b4437861f0b1e 0x17740ef85e50bc6)) (q (w 0x27de052886a8893 0x28ce105829906c9 0x2e8a4a9c3e512a5 0x27da524c5270a5e) (w 0x206441984a7142e 0x255443a80090892 0x189c18644498512 0x8ac5018646861b))) (q (q (w 0xf1c31546478d2a 0x247c1d788e88c57 0x73c4da85d50ca6 0x38c06e87cd07da) (w 0x206404087f90c12 0x261e243898693ef 0x2e8c24986250ccd 0x1ae435d8355130e)) (q (w 0x21bc2c989f69407 0x11242ee85e50bbe 0xa244aa88750012 0x1cec113886a93ef) (w 0x27dc3de863d051a 0x179440c844910c6 0x21d400485df10de 0x2bca39dc28912aa))))) (q (q (q (q (w 0x133439d887709f2 0x177c40c886f1406 0x21d400485dd0bca 0x1cee22489550512) (w 0x18f44fbc4870cb9 0x323c35c822b1746 0x267a501c61f15ce 0x18f432e865f07ee)) (q (w 0x16a41e38a030f7a 0x178c437858f0c46 0x10521fbc61f0bba 0x197c3338bed07fe) (w 0x2b9c3de8337051a 0x67419c85ab0cfe 0x21b430f83f71032 0x21d400485dd0e76))) (q (q (w 0xfde22489550512 0x89a1ffc5431031 0x178c11344498bbe 0x255443a800910c6) (w 0xfdc614842d0512 0x10b453788328e77 0x21b24cfc28907ee 0x21d400488630892)) (q (w 0xfdc614842d12aa 0x1cec4cf83ff0512 0xfde6b482898512 0x2382224cac30f5e) (w 0x11262248ac30ffe 0x1cee31c863b174d 0x19fc35d8c6d0fe1 0xdb411547f18d9e)))) (q (q (q (w 0x11262f784488fff 0x1fea4cfc2931545 0x280e38588c30dee 0x112622487050512) (w 0x1b3206dc63b01b5 0x1784352867711c6 0x234a471c8cf11ae 0x24cc47148d38bc2)) (q (w 0x238e22486010e0a 0x238e471831d1091 0x3a4a526c5e117fd 0x31743674a5f8696) (w 0x180435286770e0a 0x58a531c705094e 0x36b41444a71890e 0x21044c18d031062))) (q (q (w 0x238e22488e314c6 0x2182531c6430cb9 0xc840c2893313ea 0x2a7449988ce953b) (w 0x297c42b4a9d8c02 0x35c4e44aa1918e 0xa246818a9d1542 0x112647183210892)) (q (w 0x5a44ae8ad50ce9 0x21241fb883d11c7 0x11263828449063a 0x35c0c28bf70511) (w 0x112622488cd108e 0x3542033c16100cd 0x9142d549c98d6e 0x19dc33c8ae71d5e))))))) (q (q (q (q (q (q (w 0x2ad42fb87050c3e 0x129c4e445f78892 0x3fc17e49c98c3e 0xa244e487fa953b) (w 0x247434c87d49393 0x3abc11e85aa8fab 0x11cc40982a6923b 0x163c5738649047e)) (q (w 0x9943ea891d0cfe 0x230c4bc849d0cba 0x27223eac5f90c3e 0xa241bc87d501ae) (w 0x1eb422485f7108e 0x11262fb88470512 0x11223d6c1af0e39 0x112614485f71406))) (q (q (w 0x24ba2fbca6f1029 0x5a44ae8ad5159e 0x208a497c7050fab 0x1124416892f0bee) (w 0xad61b682b48893 0x19fc35d8c6d0455 0x24be2f38d408bef 0x22ea4e4c0ff0635)) (q (w 0x3fc08f4a03942e 0x18b63168be49543 0x1e7c2628781098d 0x1e7e2af823a8f03) (w 0x4c2551c873058d 0xc3c1a04aad8abe 0x1a740e98778955f 0x31c28784bc8ef3)))) (q (q (q (w 0x31e15e8a09063e 0x387a01cc0390895 0x1a6c005444b856e 0x12f615b8b008017) (w 0x182a287c0ff0b2d 0x17bc4a945978bf2 0x254e21c8c2a8c17 0x2802121c6f90485)) (q (w 0x1c2c4bc4a018bc2 0x282634e8c6c92f3 0x27aa06dc5ef01b5 0x159449443ad875a) (w 0x27ae1198c1e9253 0x3a521d4c3a91981 0x1a6c6594ab38bc6 0x2afe1d58e369577))) (q (q (w 0x18b205cc2b30171 0x154c3ec462d83b2 0xeae1d58e8e8fb3 0x1ec216bc01705ad) (w 0x6ec6b947b18e1a 0x28c66108a309587 0xb5a05cc4af0171 0xdb449842d7884e)) (q (w 0x2b7635b837515a7 0x2c062a685270af9 0x1fba581c16915a9 0x11942e84b1194f6) (w 0x1b4c35d87e2962b 0x190c33247e38d9e 0x17f44674b1b890e 0x2c861a18e92963f))))) (q (q (q (q (w 0x10f60b48ad50879 0x2c9633b868305f9 0x211c2538a171185 0x278e22489e312aa) (w 0x278c42f897d108d 0xefe4aa8449077e 0x18fc57786170ddd 0x145433f86d08c2f)) (q (w 0x5f447e861f0982 0xaac16482cb0642 0x211c1df8955119a 0x25544f1885f0892) (w 0xee43d286d0877f 0x17e449c44c18a2a 0xa244aa87fa8f4b 0xa9a47ec9551186))) (q (q (w 0xf944c38a23163a 0x24e60378408854f 0x1c2c2b589550f5d 0x33cc144497d91fa) (w 0x25f437b87ae93c7 0x26a4f1c9e312aa 0x129c4f185351756 0xf5a1dfc3bf12fa)) (q (w 0x1bdc35b8d7915a6 0x278e021889692fb 0x182c4c3826103ad 0x21964328aef8bde) (w 0x2c9e0098aef0029 0x2d22595c15f028d 0x18bc5944b2d830e 0x2cee19b8ab8965f)))) (q (q (q (w 0x1a3435b84c91261 0x350c5a1cb3b0dea 0x11225a4c8fd0892 0xeec2cd4b51966a) (w 0x2bcc46a85e10986 0x113429984f70a0e 0x129c25f8c491292 0x35444a88d90d6e)) (q (w 0x1bdc28f83bf019e 0x97c2f08cc68b37 0x1c7c1ee8caa84bf 0x198c13a808d04be) (w 0x162c20884930c4a 0xdd446a86ef036e 0x225446c84a712fa 0x1ef4320824f0dee))) (q (q (w 0xefc06780d50b36 0x11244668b5110be 0x33e5a4882d11fa 0x14cc13185070ddd) (w 0x187c2fc84cd0cbe 0x2b9c3de86411a0a 0x12fc12fc6f70d6e 0x33e47e8449019e)) (q (w 0x11240678b431185 0x33c4618d4311fa 0x355455b40cf91fa 0x112406783bf0196) (w 0xf7606787071a52 0x20fa224c0d71081 0x221c08e44cd81ae 0x33c2b587ae8b37)))))) (q (q (q (q (q (w 0x33e067870b07ba 0x35c1df43dd8c0e 0x13f21dfc3dd108e 0xefc1ee88c30dee) (w 0x71410544fd819e 0x262c19b87bd06aa 0xa2427e87fa8e0f 0x182227ec3dd1186)) (q (w 0xdfc27e46098f7a 0x33e1ee83bf019e 0x2ebc41285df104d 0x267426084c486ff) (w 0x33c00485dd094e 0x208c2f188bc877f 0x246b48a2a87bb 0x98c4ab8a588983))) (q (q (w 0x18f42ea866507b2 0x1a7400485dd03a6 0x20bc2f188d689fb 0x3aac1be8a3e8f5f) (w 0x117c2bc86df0dca 0x13844ed804d08ae 0xeaa1bec4a70a7a 0x134309851d0a2e)) (q (w 0x276c1be84a709c2 0x3a3228bc4a70a7a 0x232428b8a2b099a 0xdfc2d98033094e) (w 0x33c14480091476 0x35c1958994899b 0x3afc3d686e48c27 0x30fa3d6c53d13b6)))) (q (q (q (w 0x21940b48acf1602 0x1eb4515870b093a 0x177425388570696 0x33c144800906fe) (w 0xee4109899c8ff7 0x33c00485dd0b52 0x28c2432c61f0b1e 0x14f44ed88a708be)) (q (w 0x1b443578289094e 0x36c3158e58910f 0x36c5d348a78b1e 0x114247ec6770d72) (w 0x3aac3c044518c3e 0x16d471786df0cda 0x276c1be88e5009a 0xdf600484a70a7a))) (q (q (w 0x12743de86410cb9 0x1adc37b825f15ce 0x308428b45b58c3e 0x1b1450547818a7a) (w 0x145454346c58a2a 0x37dc133898f11cb 0xa2425384df07b2 0x1bdc579853507ae)) (q (w 0x33c004837f0d6e 0x30fc2f2823a92af 0x255c51582430a96 0x18e457986951cb6) (w 0xdfc2ee86b70dee 0x1eb24abc0cf0012 0x130414449958696 0x184c26644c1819e))))) (q (q (q (q (w 0x255c50e82891476 0x133617080cf0012 0x8ac3138a9f0ccd 0x133459d82b709fa) (w 0x1274385837f0bba 0x244ab8a1d0982 0x179421e44cd819e 0x127426687fb1602)) (q (w 0x255c50e84c10e16 0x219221ec0cf0012 0x242ee891d168a 0x10f42c7861f019e) (w 0x1ef42fb84508983 0x187c2d483b90c46 0x13362c78a090d3a 0x10f443286f70981))) (q (q (w 0x15b412f88c48983 0x163c2d483b90982 0x242ee84a7097e 0x97e21e861f019e) (w 0x2cc02684330751 0x14d427084df0ae6 0x130c01483b90386 0x1ebc6cb8515098a)) (q (w 0x24253825f07ba 0x70e21e8593019e 0x221c33b86b9114d 0x16cc116824508a2) (w 0xee42618515125e 0x10f430f858f0b52 0x70c25380090bba 0x16cc113425f819e)))) (q (q (q (w 0xd2c3b74227800e 0x2674261822710aa 0x13340e185a90772 0x187c2c7825f1d5e) (w 0x242ee8289087a 0xf72113c4a7019e 0x70c00482271ad2 0x8ea0e1c0cf0512)) (q (w 0x14bc31f81310bc6 0x12746cb865d0a4e 0x1c2c30f85dd0f5e 0x3404293873a844f) (w 0x12742da88fd0cba 0x163c26085a9078e 0x242ee84bf044e 0x1c2c21e861f019e))) (q (q (w 0x91475742278386 0x54a12fc58f125e 0x11cc1a181590626 0x11dc1c2838d0456) (w 0x9d411f82650c92 0x97c24e89790cba 0x1b54385861f0bba 0x36cc4bc41538642)) (q (w 0xa740a987bd093a 0x187c0e1870b044e 0xa242ee84a7087a 0x1e020a9c0cf0012) (w 0x242ee84a7132a 0xfb41d941c38066 0x18545378848844f 0x1e1a14ec615118a))))))))) (q (q (q (q (q (q (q (q (w 0xc3637b83d7061a 0x212443082131321 0x2884323443d919e 0xdb46f3855f06aa) (w 0x1bdc1eb863915e6 0x242ee843d0d6e 0x114614e8153019e 0xd541158627168d)) (q (w 0x1bdc1eb84c906da 0xa740a980cf087a 0x1fc214ec4510cf2 0x2184167869d0642) (w 0x13144c885990a2a 0x233c4248213133a 0x33c00485dd094e 0x1c2c744829d0e16))) (q (q (w 0x177c46b4213853a 0x18944ef429d919e 0x177c2cc8131059e 0x267426285151406) (w 0x246c17080091d56 0x1342af869906e6 0x2f9429a84e109be 0x10f606784a70dee)) (q (w 0x114641f85df1081 0x177c42c84491321 0x33c00484510893 0x129c21e8a030983) (w 0x241098451053a 0x254445e443d819e 0x33c2248008899b 0x2ac400f81348893)))) (q (q (q (w 0xa7425381d90892 0x1144019843d0ad6 0x4d606780090426 0x7342ee80811465) (w 0xd0c37242138012 0x1754343862f05fa 0x13841ec80ed0bae 0x10f629e869d13b6)) (q (w 0xeec26188030b45 0x1b84162841d0cd2 0x35ac71786e51cae 0x381c7218a1b04b2) (w 0x264400f88b501b2 0x22fc42a834b1422 0x1c2d984a70386 0x20c44ca883c803f))) (q (q (w 0x22ec4ca88568387 0x177425381c3003e 0x54c0ef82130012 0x7e0678289026a) (w 0x29638580a502a5 0xb8428b401f803e 0x177c26088d1117a 0x2400f84510066)) (q (w 0x70e0678289026a 0xdf44ed85b71421 0x129c46388c91176 0x11440e180330012) (w 0xa2409a8009003e 0x96a00fc0a5019e 0x66446241359126 0x6660a9801f14de))))) (q (q (q (q (w 0x6645378d8110a9 0x28a433341998512 0x57c0e1c38d04ea 0x1bdc4a485150642) (w 0x6644248133107a 0x33c00485dd0512 0x66600f861f0b26 0xee4167817d0671)) (q (w 0x129c1df84c70642 0x7c06b861f02a6 0xa2405081988427 0x11bc5a040a18426) (w 0x127432e84810cea 0x187c050870b0426 0xde400485dd003e 0x7e0a980cf0512))) (q (q (w 0x286170872f1381 0x66625387191189 0x137c28a83d907b5 0xf5c0a984a7098a) (w 0x1bdc57985350d2a 0x18220ccc1990d6e 0x7c109c0810ff2 0x664162c0cb02a6)) (q (w 0x2fd403d82cc8333 0x15ec2b981610a6a 0xa34320866508f6 0x147c26280cb0c12) (w 0x66414e86f7099a 0xa2400485dd094e 0x66600f8153019e 0xfb448f865b11d1)))) (q (q (q (w 0x38c06e87d7136a 0x2043fc87bd0c12 0x26741dc84c50a2a 0x7c0a984a71ad2) (w 0xa2616282890332 0x33c00483f70999 0x54c2a182890332 0x2e34115401f803e)) (q (w 0x29400f40cf8f7a 0x6c00a83b6803f 0x30b446640a58032 0x6660c2893682a7) (w 0x3594167818d10f5 0x384c27d84de8513 0x8ea162c7930eea 0x199219cc5290a62))) (q (q (w 0x17bc3f8437d8c7a 0x2a5c47d43bf8d3a 0xd0c53243db8d6e 0x3ada1fbc3870592) (w 0x9dc63544498706 0x129e37b88c48903 0x2afa260c5e51039 0xabc47a84e308ba)) (q (w 0x14bc6b6445d8ce6 0x14c444544fd8a4e 0x98c11545178a52 0x14a429880a28adb) (w 0x1ae45cf888a8b33 0x157c0b145a38d02 0x163c0cf8a608b6f 0x17544778a508c27)))))) (q (q (q (q (q (w 0x239c36f83430c5e 0x1a7429e843d0cd6 0xedc1d9889a887b 0xc9419687668c8f) (w 0x12b435885048cb7 0xcbc3b345058a82 0xab41644541864e 0x176c3438de48d63)) (q (w 0x239c1ec862f0686 0x1a7427084e50422 0xdec54582048423 0xba416745db84ea) (w 0xcd414d42e98652 0x14f447387ac8e5f 0xbbc02784e48edf 0x3b4108478181e2))) (q (q (w 0x6c1d8421183a6 0xf461ea83d10032 0xec23d6c1cd0879 0x5fc00247af879a) (w 0xb8400382ab030a 0x1fc62988162800b 0x334c4c7855f0ace 0x1adc37b83d715e6)) (q (w 0x14a43f847f98d2a 0x286c0f081c08fe3 0x1d54195821d058e 0xd2c15580330e36) (w 0x17d43d641c19422 0x17d62578e9a843b 0x1b940d7871d13b5 0xd2c29e89d111ce)))) (q (q (q (w 0xd440d889fe8e3b 0x1fee29089688f5b 0x1c923a2c0f90e89 0x3943eb4803819a) (w 0x11a400c481d81be 0x95c3b448658882 0x388445a85f50b2a 0x316c43984af01de)) (q (w 0x257c4e582350556 0x16560788ba4895f 0x2572257c2ab095e 0x5a443dc70b0a5a) (w 0x96e56c825a910f 0x61444dca9500e1 0x341436588bb0c36 0x213c0658398914f))) (q (q (w 0x2a3c16748e98332 0x22ec5158185109e 0x1a045dc48ef9046 0x97c0be86d1059e) (w 0x23bc30f85e7125e 0x3adc22e48ef8656 0x19cc15780290706 0x614038884f059e)) (q (w 0x208c45d8a2b08bb 0x247458a866091fb 0x23f42c7861f0bce 0x14c472c832b0c76) (w 0x16cc12d88ef0a52 0x23be07f869d05c2 0xa0c41181cd1c15 0xe341a181650fd6))))) (q (q (q (q (w 0x23bc0ac832b070e 0x1ea4108861891df 0x432108c391067a 0x9c0e0410d91de) (w 0xcac15589cb058e 0xd2c36c88b501e2 0x43442a85b30383 0x189c01246199186)) (q (w 0x9636786d30d76 0x22d606680d30e49 0x22fc1938541095e 0x12be3d682ab0b2a) (w 0x22ec477c61f125d 0x12bc163807102fa 0x10b443582791046 0x43442a82ab0c32))) (q (q (w 0x2314086c8c30066 0x221c41e44af910e 0x1172257c5f3095e 0x24744bc445d8bca) (w 0x2434450858f0bce 0x96c40f832b08ba 0x227c2d982e101fe 0x7c25788a91072)) (q (w 0x96c0e0885084b7 0x12bc45588390b66 0x22d42a041c1803e 0x228222ec8a504b7) (w 0x18660be890d125e 0xb1a45ac95f18b6 0x22d422e80710c32 0x214415587ad0b2a)))) (q (q (q (w 0x219c181881f130a 0x22ac44f80330382 0x5a400f84af1072 0x17cc00f84af113e) (w 0x117615580708383 0x1ea2257c6990c9d 0x18661d183a504ce 0x345a327c0df09a5)) (q (w 0x2521c8c7a90722 0x22d61ce86670c4e 0x6a247ec32b00e1 0x1a244988907043e) (w 0xb7c16c8b3b0d06 0x247e0fb833b1216 0xf2c2fc89fb1ac1 0x6a416e49378c3e))) (q (q (w 0x241e33d867d120e 0x2f7a4a8c0d3197d 0xb1c4abc2cf055e 0x186c21d8bc70642) (w 0x32440c288110cb2 0x12cc2684991803e 0x144c44549958a52 0x26d61558d58933b)) (q (w 0x157c48b896d0ddd 0x333c11d833912db 0x30fa4e0c3671b0e 0x1adc48b8ae70a52) (w 0x24dc61f49df999e 0x272c17180cb0abe 0x26444ef83210f52 0x3b41b38d87199e))))))) (q (q (q (q (q (q (w 0xb8e15581b705de 0xb8c098852912d9 0x59c66782791382 0xd02171c3671b0e) (w 0x144c1ed86cf0252 0x1bb45d1867b0a52 0x1adc66784f91b0e 0x8fc243866292db)) (q (w 0x2e8c313863f1292 0x263c1b685290456 0xb8c27c828712da 0xb8e66786b70582) (w 0x21124c8c1851021 0x1ea450382870d32 0x12bc05149fb86ce 0x333c4fd89170a52))) (q (q (w 0x12be17183671b0e 0xf6c56d889300b1 0x16629484b3132a 0x12bc425837312d9) (w 0x13e2171c2c105c6 0x1adc579877f199e 0x2044e144af85c6 0x97e2f3825e92db)) (q (w 0x12945dc49fb8c3e 0x280e47a84e10592 0x198a505c66f09bd 0x233a518c7f5091e) (w 0x13741d0858d13e2 0x6dc74982ef0686 0x59c07988610556 0x1f1a519c82f11ae)))) (q (q (q (w 0x2b8a3e3c6370046 0xa1a51fc4a50cde 0xcd40b1822b0abe 0xd9c6c3833b067a) (w 0xf0429a857494a3 0x8c31787890dde 0x61c2ce8c2f1652 0xb8400381b71022)) (q (w 0x1f4a011c58b0bbe 0x88c4e0802312c6 0x58c00d801502ba 0x186c6c980190262) (w 0x1fdc4ef85150a52 0x361c5288917178e 0xd9c00f8ccf0efe 0x212439f891e8047))) (q (q (w 0x33542d74223803e 0x88a3c4c1a30aeb 0xdb46c342238046 0x247e4988ba3122f) (w 0xd6e19e835b140d 0x198a4b1c2bd1b31 0x212a4efc627047e 0x119c4ef4a078656)) (q (w 0x1adc1ba898e93bf 0x234c568807086eb 0x264445e4a518556 0x20f446188231176) (w 0x29660b9887a9323 0x229e4748681114d 0x186c26b83b9106d 0xc8436786d30d02))))) (q (q (q (q (w 0x20de0cc80cb114e 0x1eb44af859504b5 0x2c8445e48a78556 0xd640b383a291d3) (w 0x242c19a829b067a 0x135c065813c94cb 0x16bc11b84d6827b 0x1ea414d8388846f)) (q (w 0x333c3164335866a 0x26e44ef89e88713 0x2bca4efc63f0d32 0x1a046a44a6f8a96) (w 0x22f2547c52d1a0a 0xee42ce858b12fa 0x23ec30d80e709ae 0x2a5433d84c8952b))) (q (q (w 0x98c6c344c98f7a 0x1b2472c84870cc6 0x1ef432084c90a52 0x241c4764263999e) (w 0x3964637863f01ce 0x98c6678c490a52 0x98e46188bb1456 0x1faa264c567050d)) (q (w 0x9d41418663091e 0xcec1cc8c3891db 0x235a1ccc97b0d02 0x1f8a3bcc0ed0ef2) (w 0x121c45a47e38f52 0x361a45ac2a10c0a 0x12cc5a9490786ce 0x361c45e8e590b16)))) (q (q (q (w 0x333c6a9837507ae 0x10524bdc8fb0c36 0x263c18781ad04ce 0x13341eb80811cf2) (w 0x25ec35b86cf07b6 0x22ec41e838910aa 0x39c142441590d6 0x189c6d34285882a)) (q (w 0x361c1b683550456 0x3964462863f0992 0x231466782850a52 0x14a42988e58850b) (w 0x134c1908db086db 0x5cc4c244158d9e 0x33e6cd80ce92f7 0x11e21cac1b70729))) (q (q (w 0x11e657783e5012e 0x2a56190895700e1 0x167c21d861b178e 0x162c0c286591402) (w 0x98c41e459f803e 0x361c26487fe84c7 0x186c54a89488fff 0x196464888110876)) (q (w 0x30fa54ac01f030a 0x209a54bc5670abe 0x23f411d4a9f91fa 0x2a7c57985670abe) (w 0x2bca54fcccf0d6e 0xaac54f88c7152e 0x1c9254bcccf0d6e 0xabc0148c690706)))))) (q (q (q (q (q (w 0x213c1678673055a 0x17940c28be900e2 0x1bbc1438ad2953f 0x2ab62b38aac9563) (w 0x14a449889170261 0x2104556809b050e 0x26a48bcccf0d6e 0x30fc2948ab78abe)) (q (w 0x2b3e41f8add1b0e 0x1adc4dc88451561 0x2fa41ca484598de 0xcc45349b9830a) (w 0x21dc0798860914f 0xaac47e882e9563 0xcac54f89e691fb 0x21da56ec15f153f))) (q (q (w 0x142c46d42238446 0xe8a1ccc0e70732 0xd8e3f1829106c6 0x87c285c2930059) (w 0x2b8e32d8e5e91b7 0x2b8a580c5210af5 0x1dd45724b1598e6 0x59405a4ae596f6)) (q (w 0x17b457240b581ce 0x31e259dc57915cb 0x24ac41f4b41868e 0x2d1632d838c9687) (w 0x270640c89c1105d 0x134c08c84b51a41 0x280c06580ed168f 0x39e401283211396)))) (q (q (q (w 0x1f43d34a0382ce 0x5743ed87a7854a 0xce42bb87db890e 0x14f40b38a030a2a) (w 0x2b1c32787c29693 0xe745aa82110722 0xd7414889851cf2 0x145440c88170fc6)) (q (w 0x20545a4853d0aee 0x2612108c8191382 0x205c108839182b2 0x270440c88151692) (w 0x2232108c8191256 0x10d42bb8bdf0a2a 0x17d409b888d803e 0x2d261908c5b0bca))) (q (q (w 0x14c45d382d715dd 0x235c0b380250a52 0x2d2429a84af10ee 0xe5403885950642) (w 0x6145f482e10556 0x186c44d40258bca 0x61436788fb0642 0x161442542d78d6e)) (q (w 0x17bc3bf83d70c72 0x14542b9847b05c6 0x230216bc5e505ae 0xe0c059888d17be) (w 0x6640658a3f09c2 0x7c21a85770a2a 0xe44059c1850bca 0xb5e16b887710c2))))) (q (q (q (q (w 0x2bcc230812510b1 0x14d455886b7152a 0x20ca012c02505ae 0x94092c2230046) (w 0x13e404d40258422 0x247a16bcccf125a 0xb5c29484f9050e 0xb040118ccf0d6e)) (q (w 0x88e160822305af 0x229c0384025804a 0x61429e8c210556 0xe4673c8b468707) (w 0x24c04885990fc5 0x1f7c250807d015a 0x564079815d18a2 0xe421cac53d0166))) (q (q (w 0x32c51f84e101da 0x5640c285e50332 0x3fc03e8dde88c3 0x2e8c23d815d0fc2) (w 0x145429485310ae6 0xe0c1ca884b08c2 0x2ce29e80b302b2 0x136407e80f70761)) (q (w 0xd8a1c1ce790722 0x15dc28a836382ce 0x1e9c3ee43958a7a 0x15cc0b1847b02ba) (w 0xd8c28a85290a62 0x3afa1b1c1590732 0xe521ccc1b70686 0xd8e2f2853d06c6)))) (q (q (q (w 0x11f40c3858b157d 0x1f844ed85a50b3a 0x10c25283b90c36 0x246426c88f70636) (w 0x39e4073880b158a 0x17d42bc85770a2a 0x1d20c3c5e50a7a 0x3b440584e507b2)) (q (w 0x1d607384a10636 0x20cc0c3815d0fc2 0x844059853d06c6 0x8440598362830f) (w 0xe5673c8a5286c7 0x14f4230c5770a2a 0x2cc41981871096 0x1f8223ec3630422))) (q (q (w 0x212c23e815d016a 0x2cc0c383631066 0xb8a012c0250422 0x21b446780230efe) (w 0x15dc28a8a028167 0x3cc42b40b58a7a 0x24c61f40b5816a 0x1f42948531015a)) (q (w 0x1fb450182a50942 0x4b40ac853d02ba 0x2cc43680b502b2 0x96012886d1686) (w 0x1dfc131859f1179 0x28ac45d88230d46 0x1a0c1af82f48167 0x215419a86cd0cee)))))))) (q (q (q (q (q (q (w 0x264424389b90c36 0x20dc086836d117a 0x28ac41186a30582 0x21ac05988c51176) (w 0x24ac41e40b3804a 0x96012886b0166 0x10546c384b30475 0x2ce66786b706ea)) (q (w 0xcac05ac343188d 0x26e405983391b0e 0xaac47e8a970bbe 0x2f946c3879e8167) (w 0x20bc40b8ccf06e6 0x43439b8adc821b 0x2b4a059c0250166 0x4b635b8d870992))) (q (q (w 0x4b411d8339156d 0x61e4178815199e 0x1efc5948c850c6d 0x58c31784168423) (w 0xdd44208d871652 0xbd64248ccf0ff2 0x2ca464287c70b39 0x245c2c58659036e)) (q (w 0xcc1a1834907ae 0x39c1c143638bca 0xc841b18c4686eb 0xd8e47d8c490c36) (w 0x30743fa83211501 0x39e41c181a902ca 0x366c1b1815f01ce 0x245a17ac18705ea)))) (q (q (q (w 0x1adc29a8af302ea 0x2b8a0bac515150e 0x1fd41a4847f0eea 0xf6426e8b1d05e2) (w 0x6dc594858d0c5e 0x11540af88dd0066 0x11e21b1c5370a6a 0x14d41b188d70e76)) (q (w 0x57c24385770af6 0x14a42988175174e 0xb840c382f50a2a 0x277c2db8be482eb) (w 0x18bc42241879062 0x245c52681e11612 0xe1c1c6834307ae 0xc8447d861b0bca))) (q (q (w 0x333c35b86cf030e 0x4b4051418782be 0x15dc29a8be51062 0x61c28a852902be) (w 0x1de42724187999e 0xbd622d8457122a 0x1dd43d0865b1501 0x15dc21a851905ea)) (q (w 0x226446e85e50af2 0x1e5a17ac24f02be 0xdf20f0ca4d03c2 0x12840f088d70bde) (w 0x9d41418bd10fea 0x1efc32d8637071a 0x226446e87730eea 0x17bc50441e1849e))))) (q (q (q (q (w 0x16742c4858b11ae 0x14842bd8433086e 0xbd429d853703c2 0x196a0f0c15f0bca) (w 0xa0c0ff838d1862 0xbd60af87750f42 0xbd421984370b39 0xa9a17ac5e50b16)) (q (w 0xbd446b85ef0e76 0x14d429d853708f6 0x14c42bb857b174e 0x78406785150a52) (w 0x218442482b702be 0x4340c388dd1132 0x941bc80b302ea 0x96422f8c808167))) (q (q (w 0x292c17589db0b7e 0xd2c07888e70dca 0x1dea086c53d137a 0x5d62c588111806) (w 0x1b0c2e78a6b0f85 0x199c3328e7903aa 0x17bc34e83bf087a 0xdfc0ba8826830f)) (q (w 0xd3413a89eb030e 0xcac5bd8387071a 0x205c6128c211886 0x15e423d8435021a) (w 0x14f4472815f0a7a 0x11820bacc4315ba 0x14f440b881502be 0x15e421a8ae4830f)))) (q (q (q (w 0x14f46128c211886 0x57c0868175030e 0xe2059c0250166 0x2bc294899507b6) (w 0x1f46c38165187e 0x9d414187ed0942 0xcac1c3838d0686 0x9466780b3104a)) (q (w 0x2cc0af8ccf159e 0xa0c3d04175804a 0x17b41958b7b071a 0x22144648579086a) (w 0x61e29e815f104a 0x20fc086839510ad 0x233c29e8b89030e 0x94059815f02ea))) (q (q (w 0x2a5c1c488548167 0x208c3518263152a 0x5d601280b31176 0x261c54c86b91cb1) (w 0x9d42f7863d0d9e 0xe1c1c588bd0642 0x21520c3c34b0d42 0x20f40678187072a)) (q (w 0x22ec5158823106e 0x2cc0ba88c5004a 0x9d42f78986830f 0xd2c350838b117a) (w 0x2154073806883c3 0xdb454f883d03c2 0x28ac4118881030e 0x5d446280251176)))))) (q (q (q (q (q (w 0xdd441e40698166 0x22f20c3c159106e 0x3fc59388550d42 0x90414f81190116) (w 0x24c03e80a7015a 0xdb4243815b0fd6 0x5640c385290a62 0x28ac0ba88c500d2)) (q (w 0x9405988231176 0xcec1e58236804b 0x259c33f8681067a 0x22e30f80699a0a) (w 0xce42bb81590fb5 0x270429e808b0a2a 0x2562053c0251032 0x1a630f859300d2))) (q (q (w 0x14d435b8af305c5 0x199c2f38a328167 0x21dc5d3833513e2 0x14c4294861f0166) (w 0x15ec23d812500d2 0x2ce03485150aee 0x187c4a489fb05c5 0xe8459088d682eb)) (q (w 0x198c55883350e76 0x5743fa8c55091e 0x187c0ba8877174e 0x56403485310a52) (w 0x1a611181250166 0x16542fa834f1545 0xf2c09e40b38556 0xf42092cd050d02)))) (q (q (q (w 0xa4c26b8663091e 0x4f60ae87e101ce 0x5d623d85f90cb9 0x20cc067813d0af2) (w 0x1b7c31781250116 0x341434086af0d72 0x22e034853d0c3e 0xb1c2ca8c2310e5)) (q (w 0x308415585f50166 0x56457d87a88167 0x18bc4f88662827b 0x61e57386af0dbe) (w 0x4f629e861f027a 0xb6055824b0059 0xd0455783130299 0x2ae07f802d053e))) (q (q (w 0xb0419080b31096 0x8ac62986de829b 0x5345738c8f0d5e 0x5743f0809311b6) (w 0x14f430f813d1746 0x56429885291886 0xcec19a8162827b 0x14c4294861f030e)) (q (w 0x1a0c3c4822a829b 0x1ef45738c8f0cfe 0x5743f0809311b6 0x4f40a688331746) (w 0x15dc2b9815908f6 0x22c28a85290a62 0x29c034853d0c3e 0x9d43314069804a))))) (q (q (q (q (w 0x22e2bc838d08f6 0x11ac233850f02a9 0x2ce416a84d6814f 0x9d41418a30827b) (w 0x4f41e88643071a 0x248442480cf02be 0x1a046cb861f0b26 0x259c1908d050d72)) (q (w 0x61e3fe8662829b 0x1b7c317815f0115 0xc8468286af0c3e 0x4940a6853d12ce) (w 0xb60b2802c829b 0x15ec13a847b1d4d 0x187c0af832b071a 0x2a1a0f0c14d0a2a))) (q (q (w 0xd0c6eb42238a7a 0x18fc1c6838704ea 0xc8430f884902c6 0xe1c01b808a846f) (w 0x187c5d387bd0c82 0x190c3de40378642 0x9d451486628117 0x8dc01b808b071a)) (q (w 0x14c429485150c3e 0xde0a681e10642 0x8ac32181750af5 0x2e9c42485750346) (w 0x323c4a4867f0d06 0x187c0af803715ce 0x53429885290a2a 0x53428a822303c2)))) (q (q (q (w 0x9201bc02500d2 0x23a46c3406994ca 0x2154096883d13f6 0x365c4a4836d13be) (w 0xdc41180250c3e 0x4b6149822a8117 0x1faa092c1250049 0x56c1a180a719a2)) (q (w 0xe346b5838502b2 0xf541e8864311da 0x366c3de813d0072 0x1a0435c8125107a) (w 0x208c012861f1a0a 0x22c462806910d6 0xb201cc321006e 0x23b43f5846908ee))) (w 0xb64f382750506 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,66527433515093),(5,130857387729111),(6,92919471177863),(7,135252212621460),(8,1008906931979452512),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(15,712789),(17,633902376994297370013554368564),(18,77379665179557304531361879),(22,348488360496688961661174684703653477294112),(25,67),(27,77379517556040376787935319),(28,633893008077539883050091880535),(35,14942159958721828036612),(40,122060220211335),(44,9445881504055088832681),(45,74357498236005667501695111),(51,79792683055667943508590596),(52,77379517556054123837595735),(53,1153061708849987756),(56,454896551270432809),(58,64382384259434561476943936),(65,123709823770784),(69,77380661303737284847149143),(70,441397847418920998),(74,106115691372716),(77,140202632511669),(79,108864805871752),(80,9371770247693405970558),(81,981897982156128310),(82,124809201172684),(85,4219246335130988918352948300488846),(89,314465182945278272999891836969),(90,105009870544956),(92,391843405895991315),(97,117112082899092),(99,5071174397523272421231499501068471),(100,118209647952019),(103,140752253788334),(109,135255434215631),(121,1581239),(134,572010484829003831),(145,14315123785353289572356),(149,119989023840511190087385094),(150,102266461061265),(152,1035947774888738918),(153,990890882524545076),(154,1040439828100227204),(160,8301967182757513920662),(161,797227850733527078),(163,571992890830938144),(169,74961813071872313356787732),(171,3173137230899041058820),(177,981897982156111924),(181,140750441848977),(183,1148544911860490293),(187,140200685936800),(188,1008875592206434356),(189,9261373532570748764310),(195,77380034168461628520775712),(199,722988418740655753939327975428),(200,262473513614020486333089488900),(201,104465886945415),(204,77379369491158589524746260),(208,1843422),(223,3837386693624248025165),(224,1144041311025496151),(225,633896635297198113816643600416),(232,1067443828376248418),(236,17114603703),(238,1035927981732978822),(241,1044961022799356073),(243,262473514278206863475046973444),(248,14905446628856175190060),(250,53332622811201),(251,117110941851817),(253,1108003719927357575),(254,90713400713236),(255,436884902143926289),(256,77077581330118790929023142),(264,118479379365666524575940649),(265,127005741097108),(266,1121523864859746468),(267,140200014872745),(269,17114341545),(270,8523220013702877814871),(272,14462468055461750177808),(274,1108003719927685270),(275,127006948868228),(276,1148553160011006142),(277,12483674284),(285,981897982156013608),(288,66800826099900788803485832),(289,140204243165391),(301,32038969464754120205443078),(303,8707903660211597377704),(308,127005875388591),(310,127008962699430),(312,125908847091925),(313,140203236565207),(316,17181450409),(319,15369535652),(322,5192861426900446838114530026791008),(323,140754602934447),(324,2150185501824687082370019671310342),(327,436895898266763281),(330,837770147548962983),(331,102266461036689),(333,12953534641),(334,9371981942711529709673),(346,17114325164),(354,551275048751903001356574278560723528859654),(358,633902377695404282193892245640),(361,468429893160902701),(363,633902376994243326818025922624),(369,633902377621576740511555256373),(370,727940178971584252433408524311),(371,136349576364152),(372,292763115857379348),(377,104465886920854),(378,164714279950016648835418890345101440589865),(381,1107989974220185750),(384,15100993684),(385,15101075625),(386,12819292332),(387,17114652865),(388,74357498236005666696560806),(389,1013431976714698912),(390,140203236188329),(395,119859586490514),(397,10067542161),(398,2089209),(409,140200686035104),(412,995412629463040040),(425,140202632192148),(426,12483698857),(427,1040432131384615062),(428,12953575596),(429,140204242903229),(434,12282331302),(437,96218610172040),(438,1008927826861736032),(443,1044931332159897735),(447,1035953269896061033),(449,120960574554260),(455,752167665607172197),(456,990909026748514452),(458,8412706206639847809192),(459,53332018733109),(460,7047228249940882284585),(467,80273342496835),(468,3689691126247949647876),(469,32040297760945562395926534),(470,32039670540121858879045636),(471,125359158239381),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(478,414377900129812485),(480,1459212464192790532),(481,1459221259950268420),(491,17114652862),(493,140754602918061),(494,8486511172590022500448),(495,1468220762757849094),(496,12953493673),(504,122060220784775),(506,1035945575865442438),(507,609121813218970453612662358036),(509,454910295971110953),(511,1031429879931338792),(519,882804489857040436),(520,1148554259388268664),(521,1310855),(522,77380476818282152060166194),(524,9445746389467654258838),(525,1031421083033829512),(526,15053020595190753755202),(528,112709740839044),(529,8818012098223959105577),(530,113809252466820),(532,119989097627488584571437060),(533,120406322233476),(534,17247764544),(535,99515802632276),(538,53332622811168),(543,572024229798355023),(548,2109586025131581115385582769553412),(549,959367338091946117),(551,756685010942066728),(552,8486529193585601749044),(558,454896551404675113),(561,137454323245276),(566,1648378493358686271),(570,53500871151672242982952998),(576,571992889958408224),(584,125909182636167),(586,112713230590085),(591,1076417492459233350),(595,141302277587040),(599,77380661254147105974911029),(606,125906363785349),(608,4464598510126361813012),(614,8486529217774857560160),(627,69521167678161807717236870),(630,122060220711062),(633,17114521735),(638,1013431426421997652),(639,52232909922324),(640,1002768005627685544232784904196),(641,968378385771675798),(642,572007736318550042),(644,9076816019291618558130),(645,62871669679767294110212238),(647,10134519862),(648,114911045124112),(651,1117014217918627960),(653,8560320698773197406372),(657,1044961019779424392),(672,1819512527668027438),(673,15369412777),(674,9445746390018014355616),(675,311992929939422362203222278210),(683,77379960363501178186080432),(692,441403896880578610),(694,105015844151468),(698,4787215711312250152694669966196900),(705,1148538863540838550),(706,77380661366798127675728055),(707,77380624464302782478155950),(710,544992186539229222),(712,15436906723),(714,391843407506776071),(715,15369609380),(717,8412530547011919986836),(721,1130539860207714424),(723,144297005627753958997277645950011090026500),(730,1148545463697965237),(734,1026903737162039396),(740,752161617823416390),(741,633902378359536635932738773170),(742,1153061709118496958),(746,1071984270166769830),(748,125906229469331),(749,574455261468906966721348640788),(757,1008885487811174433),(758,4685909891720273322016),(761,2040039),(762,51682885427219),(763,9261373538069380522156),(771,2039977),(772,99517480640660),(773,15503843494),(777,8560329707623531487365),(778,17114652855),(779,9445881511202518589609),(780,1153027619291455648),(782,200118431744044),(785,1044961022799421613),(789,127558718603469),(790,1153061706031095904),(794,77380661303742785962803388),(795,1648386740299874350),(803,70126220757662196286144644),(804,1144045712428351662),(807,120960574963859),(808,1148553160547639473),(810,135254628819094),(811,3837377684775725506565),(812,4464575992130506661895),(813,1819512527936528430),(826,1013431426019131444),(839,2040040),(840,140203236565158),(848,38387232159450402621153321),(851,140754200477925),(852,16712122561),(856,32989308690452),(858,9408695262138332397718),(864,9076816018191838306482),(866,77682044230938700020359250),(876,571992890495377430),(877,74960116002972966844801046),(887,1153061708313116862),(888,113260906021007),(894,1117016417478754424),(897,32040223973969267557703684),(899,8560113508450185674888),(905,16711983297),(907,1751936540138848260),(908,53332018872340),(909,1769950938648330244),(910,574473998380409084107232305202),(911,1787965337157812228),(912,414377898519330836),(913,1751958533056086060),(914,1823994134176776196),(915,110016086962603933848379412),(916,1842008532686258180),(917,81919790981188),(918,129757741392005),(919,12953559217),(920,3350793),(921,1153052360450637993),(922,4058752127206894788649),(925,1076487319165960318),(926,454899300049502253),(927,1143996227424780340),(928,3350807),(929,860288146289836201),(930,127005875314835),(931,3136216737647807332357),(932,139648111247486),(933,1107986125795016852),(934,3252517),(935,17248010336),(936,633902377325937933076073472041),(937,140203236565190),(939,3252519),(940,141299324551220),(941,9076694401208206639236),(942,91812912316438),(943,1769972931565568044),(944,869291495843684413),(945,1783483730447679532),(946,31435797989182994966487072),(947,1819512527466643500),(948,1842030525603495980),(949,1108007568822427798),(950,609128766018704253260907282575),(951,70126220505421030774784055),(952,14352044320389790793794),(953,14499618272979467206722),(954,14942340130748496445506),(958,17614360195764928077432756408097587204),(959,140754603008193),(960,423386197420032007),(962,3252549),(963,140200551833772),(965,140750441906336),(967,3252551),(968,1153061707843354796),(969,3318087),(971,544996034964398118),(972,105015844151461),(973,14610298737421724516418),(974,127557309087889),(976,32039854998555396720312336),(977,3318097),(978,15369781444),(980,12953559214),(981,1153061707440578750),(982,571987392802971689),(983,117111210000518),(984,1067459227176853673),(985,1040432130579267720),(987,140754602795196),(989,1143997328278978686),(990,12685058222),(992,80273342496875),(993,756685010740740136),(996,1026900988382969956),(997,954843394345042004),(998,864771401797632064),(999,1143994578694602878),(1000,963850593599782998),(1001,819735405523927094),(1002,140752589226024),(1003,1008886589873487968),(1004,15503990999),(1009,140752253886638),(1010,8486470663287281696936),(1016,995412629463138356),(1019,140200686092433),(1021,2150175606465544500002193808932908),(1022,114905475432480),(1023,140754602811564),(1024,810728206269186100),(1025,14942159966418610733060),(1026,10738647061),(1027,1040457422433869993),(1028,7084401001952498221200),(1029,105563250786368),(1030,15503909074),(1031,1153061708849987647),(1032,544994935452770340),(1033,140752589668497),(1038,1008923424519667808),(1045,141299458768950),(1062,15504023748),(1063,3837377668281373466665),(1070,140750441865391),(1074,1076480171736342663),(1081,21103644531929143198848045331077283846),(1085,15101239456),(1087,2150098844208105591415721020260358),(1089,125908377272456),(1091,1843413),(1092,16711983287),(1093,1117012568181407864),(1095,1148518522240204950),(1096,15369773189),(1097,108314177495172),(1099,1116972980930379896),(1114,9445665316977646166185),(1125,53332622876689),(1129,486445391383273513),(1133,7674764365205163090062),(1135,572024230267854903),(1137,140752589324340),(1139,69825297276990),(1141,1148536116574019782),(1142,5192886189328415900447395285442601),(1143,15504023716),(1144,1153061708313116883),(1145,67624126308374),(1146,51682885394454),(1148,34088551882774),(1149,140754603049180),(1151,1148539965200285846),(1152,17114521810),(1153,10134519894),(1154,123709488226454),(1155,140754602811585),(1156,2398355985748178935849),(1157,140752857866428),(1158,130306355789908),(1159,140754066178268),(1160,15100723336),(1161,12953239688),(1162,495453140528439366),(1163,9445881510102402121780),(1164,120960574963893),(1165,1153061708849864894),(1166,71335183677961894102442152),(1169,1148553160883421371),(1170,140202632208565),(1171,140752589668572),(1172,17114521781),(1175,129757876101284),(1176,1153058956044050606),(1177,17114800360),(1178,2150190453584401461496005454520324),(1179,15369674900),(1180,127557309087879),(1181,127558718603477),(1182,1062975421309026473),(1183,15503909011),(1184,127008023134358),(1185,135255031472338),(1186,574474002033395896488501248134),(1187,123709354033357),(1188,140754603049148),(1189,17613609726801645310645872814238875652),(1190,1153061707440644256),(1191,572024229194113079),(1192,55528894382085),(1193,418872699906048006),(1194,249),(1195,207996898736437491427413622790),(1197,1153027620096778400),(1198,140752589652128),(1199,30240126828564),(1200,756686656652083240),(1201,1148542163887808695),(1202,1116974629257904180),(1203,140752858087612),(1204,262470492037476332793191841836),(1205,140203236270257),(1206,12953395366),(1207,1040456870329131143),(1208,17181909175),(1209,117110606307475),(1210,140203639234743),(1211,118210855846020),(1212,15369773232),(1213,15101075639),(1214,17114652853),(1215,1148522370866495638),(1216,15100993672),(1217,136901278040116),(1218,12953510048),(1220,981902929958592644),(1221,103366375415956),(1222,127557107761288),(1223,1153058958325833902),(1225,855784546259771542),(1226,14698586308),(1227,9445764397812339351572),(1228,954851638131720256),(1229,140752253198397),(1230,5071216486275903656476699322957944),(1231,936844940499099784),(1232,9408852891972372971662),(1233,123709488152726),(1234,69825498669118),(1235,1153052362061684944),(1236,116010759012502),(1237,999920078253867162),(1238,292763115588943889),(1239,1153045214564843725),(1240,46733808001044),(1241,1581237),(1242,463901001746030614),(1243,1144045712428294318),(1245,1153027620230996128),(1247,968374537145335958),(1249,106114214838408),(1250,35737685082132),(1251,35737819324436),(1252,12282134673),(1253,32989040254996),(1254,87970997764241),(1255,88515048603696),(1256,571992890495352870),(1257,127557107744904),(1258,127557644689544),(1259,45633759518740),(1260,105007051849766),(1261,572010484829143110),(1262,69825297096763),(1264,554003234286264358),(1265,1116972980796063751),(1266,38387232159441056772317225),(1267,35737685065760),(1268,1153061708850118878),(1270,140750441906345),(1271,1013429776952729733),(1272,1153047411641778353),(1273,123709488275652),(1274,32989040255012),(1275,1153052362330144975),(1276,100617461989524),(1277,1040457420689014952),(1278,436899746759057425),(1279,34088551882790),(1280,463926291520200745),(1282,468429892288651341),(1283,864791188107345973),(1284,1044962122311065775),(1285,54432134520902),(1286,3837377660034230853670),(1287,1044961022799421573),(1288,571992890495377446),(1289,116010624778388),(1290,12953575613),(1291,53332018872373),(1292,896286151345365074),(1293,69822679752751),(1294,9371972902526926135401),(1295,9445881521099734106327),(1296,77380034150470326601253037),(1297,1153052362061512877),(1298,140204578291884),(1299,15369674899),(1302,262474118076930293647676858374),(1303,8191322751502737924134),(1306,9445804950009323200717),(1307,103366375415972),(1308,14899929286),(1309,8412526037911579992116),(1310,105011884277870),(1312,4058752127206357917734),(1313,53332018757652),(1314,127558718603428),(1315,99517749108884),(1316,1013431426019229760),(1318,486445391383175204),(1319,53332622876704),(1320,77380476291299412604788777),(1321,8412674664949647474820),(1322,1148553160883396798),(1323,1153061708850118846),(1324,15101239489),(1325,76774611343354311962173478),(1326,30240126844950),(1327,4685936901221664596009),(1328,8560320698775009263749),(1329,9445795942808659026095),(1331,1071986469257216049),(1332,9371909852130196578344),(1334,2040033),(1335,9445881521098727366875),(1336,981899631423553588),(1337,7674566190327676371077),(1338,87970863448087),(1339,936841641964216462),(1340,10067517576),(1341,1228945),(1342,46733271162933),(1343,1108007568553975958),(1344,292766963879641105),(1345,11342708884),(1346,14429716615),(1347,53332622934081),(1348,123709488275639),(1349,90713736257556),(1350,1013430876867526816),(1351,140752858128597),(1352,118211795779732),(1353,88515048620092),(1356,1153052362061488304),(1357,2040054),(1358,1107989974220161190),(1360,12282232968),(1362,13429698115552707969092),(1363,9076811512392852299974),(1364,127008694296791),(1365,118210789040275),(1366,1148544363783618662),(1369,4464575966839121977352),(1370,16712122597),(1372,1026924081684324520),(1373,70126220933327874010955926),(1374,314470321470415540720478142508),(1376,127558449922184),(1377,468430989786751023),(1378,990909028157669508),(1379,8486452634044358377606),(1380,11208491143),(1381,9445881521099197178046),(1382,1153045214430601376),(1384,140754266464317),(1386,140752589545632),(1387,74357424264358147099336872),(1388,10738647173),(1389,120960574963845),(1390,299612018463067495667729866793),(1391,114362497957957),(1392,9445881510650816422063),(1395,140754267447484),(1396,9076843046387410083975),(1397,1153027619626942612),(1398,117112082825397),(1400,124807187701924),(1401,1153061709118496990),(1402,124806717800596),(1403,118211795779765),(1404,1013430327111630998),(1406,125908511531156),(1407,1040432131183132807),(1408,53331683287072),(1409,17181712591),(1410,1107986125795221654),(1411,1130504123932049558),(1413,1040435979809628310),(1414,1044962121102721159),(1415,1148541614467727510),(1416,126453904359440),(1417,140203236368577),(1418,14905446628855638204448),(1419,468430992873930790),(1420,129757137567867),(1421,1153049061848645807),(1423,1144051210187161700),(1425,959375034069352613),(1426,1130507972356915350),(1428,495452590638030889),(1429,572010483352567863),(1430,463926291520102405),(1431,1076416942568824873),(1432,9076870068535266418886),(1433,9445881518899099844780),(1434,17114259637),(1435,1130533264211607716),(1437,172881056634407380153248737624153204793376),(1438,135802303979668),(1439,959359089606967336),(1440,69823350923296),(1442,14905446628855168483360),(1445,824258248953741460),(1446,7785350250756039655556),(1447,1153045214564942031),(1451,25994783133581884581265412),(1452,103908211294240),(1453,103366241173637),(1455,743151119899574340),(1457,2150190453584585897409895756611588),(1458,1153061708849987774),(1460,752191854459879465),(1462,1130538760830238870),(1463,8560316187477793742984),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1471,74357498236005667501957255),(1472,17114521790),(1473,140754602877118),(1474,1153061707239317694),(1475,106115690905654),(1476,121502545199136),(1477,77078171589914098054824056),(1479,7674777876553801015436),(1480,17114521793),(1482,3837386691973973729321),(1483,3837386693623241170985),(1484,549493036112338997),(1485,8560284662830829052040),(1486,35738289086496),(1487,14295908557),(1488,1117010919383556216),(1489,981897982156210240),(1491,1144034165945630846),(1495,1035953266741813289),(1497,292763115857453076),(1498,76774722469722402436710526),(1499,14899929223),(1501,17114521813),(1502,118211393142934),(1503,9408965508355497582782),(1504,1117010915222388856),(1506,141301539963061),(1509,118211594469559),(1510,4021795574921199894572),(1511,13466600604851732316226),(1512,4021795574921199894577),(1513,110621398517228527652814894),(1514,32038895664264827462058000),(1517,127008492937429),(1520,140204243271902),(1522,140754602934455),(1523,17114579127),(1524,58830852235300),(1525,140202632470718),(1527,14905541226988472623148),(1529,247725470584791078),(1531,35737684967444),(1532,468430992672219143),(1537,3837386691975785865248),(1539,9445701345220747591734),(1541,9445881511203122577584),(1542,486445941273698372),(1546,17247526976),(1547,9076766462650871070886),(1548,968378385771675814),(1549,120960709206164),(1552,8523702366),(1553,69825297104955),(1554,69825297129531),(1556,17248010304),(1558,454899300049428500),(1559,468430991934283783),(1560,468430992672546863),(1561,140203236540631),(1562,468430992873545735),(1563,572024229194244175),(1565,108312969494662),(1567,1026940575633997924),(1568,414377900465856589),(1570,127008023158934),(1571,53330676531260),(1572,17114562748),(1579,58830852235332),(1581,454893802491289620),(1584,7859258812695676240004),(1585,212945636320753039272520499204),(1588,14905446628855839596585),(1591,17114243245),(1592,981902380337037398),(1594,118211594346631),(1597,21103644601263457654040081686669410348),(1599,468430992873914404),(1601,1153027620231151761),(1602,463926292258414633),(1605,127008023117960),(1606,136354073288824),(1607,140752857825467),(1609,3911173669917072728105),(1611,463926290647785513),(1612,633902378211985201893505482950),(1613,122408425186410819356295234),(1614,572024777003687974),(1615,70126220825214540153864254),(1616,121502545084448),(1617,34088820334630),(1618,1004420928631717972),(1619,70126147164355531113824388),(1620,1004420928095387712),(1622,140202162446514),(1623,35738289143825),(1626,1044949476517675141),(1627,127008492937366),(1628,135254360342735),(1629,8560316187477793636484),(1630,609136625549358428175966994566),(1633,127557309087877),(1634,8560316187478465282246),(1635,3837386668332997222436),(1636,122060220588167),(1637,1040453574142902404),(1638,262463237818372264576912883718),(1639,140754602860749),(1643,127557308579911),(1644,70126147096801536703266948),(1646,1468220762757849127),(1647,463906499438460975),(1648,463901001544548359),(1649,468430992672694351),(1650,140202431144134),(1651,1148553160413692102),(1655,2040001),(1656,727939573918184966781059522583),(1657,53332622876737),(1658,515044718053547161498277707908),(1659,67102983767830900373586054),(1661,12148015237),(1664,137454793007324),(1665,2039991),(1666,140754267447516),(1667,140752858087643),(1670,9445777926760882086064),(1672,7932856639454627004456),(1673,1067410293204492356),(1674,1108007568553951415),(1678,99516540919941),(1680,116008275746948),(1682,1187975),(1684,17181909221),(1685,2040023),(1688,141298518982696),(1690,117108055801989),(1691,1153049061915730065),(1693,8412530547011919970436),(1694,468400752277233669),(1695,1153061707239112879),(1697,17114800357),(1698,12282232967),(1699,292768063391268881),(1700,125908847075538),(1701,1153051262080164028),(1703,140752589668512),(1705,81917978796085),(1708,463901001544704022),(1711,15089679871965743341574),(1712,125908377288852),(1713,752161617890566214),(1715,423386197419933718),(1717,571992890830938160),(1718,981901280825409620),(1720,1153061707238989887),(1723,1071984270166999255),(1725,140750441922748),(1726,17114603728),(1727,46733606690866),(1728,46733606707253),(1729,1153061708313141438),(1730,92918800089233),(1731,140754602811582),(1732,12953239700),(1733,1040449725517054102),(1734,7932955736241568268438),(1736,140754602696873),(1738,11342626964),(1739,17114636508),(1745,1026920232789393556),(1746,16712007895),(1749,1004372540053184550),(1750,38387195238940657437827113),(1751,53330676514864),(1754,14430150861),(1755,127557241962632),(1757,1044953324808372359),(1759,125908847075509),(1760,1843420),(1761,17181712604),(1762,117110136520868),(1763,127557309071529),(1764,1044935730206638215),(1765,35738154827793),(1766,9445804952206936891567),(1772,114362498449541),(1773,1071984270166909094),(1776,999887088542466111),(1777,127006882168968),(1779,9408911461862038323398),(1780,1144032512986611838),(1782,81917643251765),(1783,125908511531215),(1784,1062977070777794597),(1785,53330676457520),(1787,140203236311206),(1788,1044962121103302792),(1789,2576128490155799620174094440783916),(1790,2028404386586195586889184733970438),(1793,116560313360519),(1794,727940178971584252433408524294),(1797,12752183462),(1799,1044935730676441223),(1801,1468229559052197894),(1802,82473305383048),(1803,572017632325853246),(1806,105007723020320),(1809,1108003718115508390),(1811,14315123789751604518916),(1812,118209648001171),(1813,10256777048639016419346),(1816,127555161366694),(1818,572017629976780822),(1824,21103746035597721608254844369900052517),(1825,252559716987521837668862312452),(1826,8486529194685113376822),(1828,675614714923229234),(1829,17614096561584327188230061121174118446),(1831,792726454156722215),(1832,1071984268623061157),(1834,262460819745340580137078677510),(1836,1008926177124515936),(1837,140753462165709),(1840,122060220588179),(1841,1153049063325302960),(1844,454892702778335252),(1845,140753327849651),(1846,1108003718585311410),(1848,2028404386586195586886435954900998),(1852,14765695109),(1853,999917327058518166),(1854,118209782218888),(1855,140754267504701),(1857,127008694124740),(1864,127007553274052),(1865,463904850171043881),(1867,10738622600),(1872,53332018855968),(1873,127006345191605),(1875,1153051262348558512),(1879,71335183677961894102401192),(1884,53330676531248),(1887,572008833883758630),(1888,896324638145159302),(1889,105009870544944),(1892,454910295165779973),(1894,382836208453361669),(1897,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac24780930155 0x2154016815902b6 0x27ec45e83dd0d42 0x21ac411861f107a) (w 0x29e2ee89f6805b 0x56c3f5848f11b5 0x23b404c838d02b2 0xdb401687bd0c86)) (q (w 0x187c19080390a62 0x1a44358823004a 0xb601b808b118a 0x9d447684691d4d) (w 0x18ec0534039871a 0x17e469b40a787ba 0x123c04988db0456 0xe40ac815b0fd6))) (q (q (w 0xbf201cc61f0656 0xd0c1a588550022 0x1fac247850a8157 0x2ac1c5815902b6) (w 0x23b40f681af0132 0x6940d1822b0c86 0xe441e857502fa 0x1a0c298836d014e)) (q (w 0x323c4b386770cfe 0x22c462802d15ce 0xdc411806910d6 0x1362012c0250c3e) (w 0x34c224402d81ce 0x19cc15582af11ea 0x20cc0c28071059e 0x2e3c3f0403790da)))) (q (q (q (w 0x15cc0ac815d08f6 0x1e1c48d40398aee 0x1f420140698d32 0x3e073800e8117) (w 0x2662b58d310049 0x94053c6f7105d 0x19ec00740ab8ad6 0x294c6e2803f09ae)) (q (w 0x20544b08125856e 0xa043d0413d902e 0xcac1c6838717de 0x17b43ba810d027a) (w 0x14f45bd84350af2 0x20a440d801f0156 0x29a2055c09902be 0x2ac28a85770dee))) (q (q (w 0x57c2b5802509b6 0x34c1e040998132 0x384a055c727109e 0x17d44ed8729165a) (w 0x212c1dc84a50086 0xe540168919158a 0x7c73c80ab1066 0x15dc28a80990bca)) (q (w 0x1e143ba87b9083a 0x15e42f6879b0f1e 0x10d460a887116f6 0x1c344368c290a7a) (w 0x2f4a016c56b004a 0x8e416988110cd2 0x1c9c198820f0302 0x1f1401689dd027e))))) (q (q (q (q (w 0x17b43ba87770f72 0x2dec21a85770af2 0x30a429e8871182a 0x1c3443680990bca) (w 0xda016c56b004a 0x1794614853d00ea 0x5743f0886d0132 0x15ac012870d005a)) (q (w 0x10dc61b8bcc806f 0xcbc73484c10cda 0x2ac03a88328157 0x4dc09785730a0a) (w 0x5743f080370276 0x30a429e8c15005a 0x94386886d0132 0x4e4167402d8ad6))) (q (q (w 0x255c42740378276 0x15e203ac18500e2 0xfb449c40ab8bda 0x235c73c85ef158a) (w 0x15dc28c851505ea 0x21240af857908f6 0x4de46e803315ba 0x115c26f84a51231)) (q (w 0xcc56e8849026e 0x57c2bb85150af2 0x4f66128b3a826f 0x4fe0af84351842) (w 0x15ac01286f7026d 0x2640168033027e 0x4fe61088dc826f 0x1dd458a812510c1)))) (q (q (q (w 0x57c01985150a42 0x1a74007412591ba 0x2c5417a886111ae 0x212446e815f0eea) (w 0x138a0a6c03315ba 0x235c07685ef19ae 0xbd4337807d0636 0x10dc21987f50b3a)) (q (w 0x15ec23d814d08fe 0x237439f8849024a 0x15ac012801f0dee 0x4dc29b853b0a7a) (w 0xcc2f28add02be 0x236a092c02d0132 0x14f409e40918122 0x2324016809902be))) (q (q (w 0x9437b88cf110a 0x2aa04cc1250ad6 0x9f41c641378a7a 0x7d404c413d865a) (w 0x9437b88cf0a7a 0xb6092802d0ad6 0x26673c8cd909a1 0x36fc01683cb0bf2)) (q (w 0x14f42bb8515005a 0x4962b580251852 0x19ac473846d0dbd 0x138402683aa829b) (w 0x1c34012404d89be 0x1dd43e2814c82eb 0x91c01c8ba283c3 0x69c5cf8037047a)))))) (q (q (q (q (q (w 0xec07386851066 0x187c4ca85a902fa 0xf2c2fc827f126e 0x94614853d0e1a) (w 0xde092802d0ad6 0x15da01cc2e509c9 0x3362092c5370a32 0x39e46a48dbf0bf2)) (q (w 0x7d61e585770a2a 0x32c107cbf70e7d 0xf2c13f893702fa 0x7c0fa853d0dee) (w 0xdc016856b004a 0xb8a016c03702be 0xb201bc70d06f2 0x9e20fac70d04f2))) (q (q (w 0x4e44e542238e1a 0x1eea09cc5730276 0x394287413b81ca 0x5640408a83023e) (w 0x92e2578876846f 0x1c947388c570ecd 0x9c129822f068a 0xb1c1c6838712a6)) (q (w 0x92c19582ab1396 0xb40ef82ab0f02 0x98e2bb85f50066 0x181473c83771589) (w 0x20fa067c0cf0102 0x129433789190b3a 0x10241dc83d909be 0x186c04086050816)))) (q (q (q (w 0x33c42442a791f6 0x7d40168263054e 0x15dc28a857908f6 0x21240c68716819f) (w 0x2a9448c85a10f6a 0x137c07884a50cde 0x10241dc83d909ca 0x233c04086050816)) (q (w 0x11ec28a80cf0dee 0xb42bc8577086a 0x20ca067c5f50066 0x57c12540f185ae) (w 0x30a20c6c0cf03ea 0x57c078426382be 0x3c40af887681e3 0x7d40678263031a))) (q (q (w 0x12b45e78aa4819f 0x10241dc83d909be 0x21b404086050816 0x15e421a847b021a) (w 0x7d4019802d0156 0xe42078c0cf1842 0x2e8c40580df0a52 0x23c1e683c50762)) (q (w 0x128453b840b0126 0x204302815d0fc2 0x33c0788159021a 0x20ca067c1f5005a) (w 0x2e8c171806918de 0x212c6678059061a 0x16601688771852 0x5f404086050419))))) (q (q (q (q (w 0xf5c42c40699022 0xf5c46840f190c2 0x2f44034418d91ba 0x9d4019858b1806) (w 0x85c37b83da80d3 0x235a10bc857119e 0x382c07f81cd0b06 0xd0c10b806901e2)) (q (w 0x49419589e7070e 0x7d40678059005a 0x57c2bb8515086a 0x1a60fa80cf00b2) (w 0xa3437b86410e65 0xadc0508da281e3 0x39c30480f110c2 0x212437b82a68143))) (q (q (w 0x15dc23d85150142 0x164034815f0af2 0x16606781f5005a 0x24542d084ad1c81) (w 0xf641dc858b09be 0x874204840b10de 0x21b442580810c0a 0x15e423d84350066)) (q (w 0x27741568e4880d3 0x212c034808101fe 0xe1c1298e4a80d3 0x30945bd832b13ce) (w 0x2ac610803300d2 0x1c1a034c4350af2 0x20430280a181ce 0xe2078c84b1066)))) (q (q (q (w 0x102442083d90b16 0x20c40408605043a 0x2d1201cc1df107e 0x39c304824f1c96) (w 0x1e6c3ba87570072 0x2ac610803316f6 0x30942bc847b086a 0x7d4067806901e2)) (q (w 0x1f3201cc059005a 0x2a0c6a28e9701ca 0x5640af884b0102 0x7d401680cf0072) (w 0x1364449811c8073 0x17ec1e58dc680b3 0xb42bc847b00d3 0x20ca078c039019f))) (q (q (w 0x1a40fa847b0272 0x57c01c802d0a86 0x38740c9403981e2 0xe411b80f08273) (w 0x3bc2144039805a 0x7dc10d884881df 0x85e073835281e3 0x2b9c28a83210385)) (q (w 0x1adc6cb86f70387 0x98e424821d8c3e 0x92a153c5311745 0x1c92156c6f703ea) (w 0x272c09785410172 0x4be2448df88173 0xab2169c6850c55 0x20ca156c0390a7a))))))) (q (q (q (q (q (q (w 0xb415680f1042e 0x3c601c853d0a6a 0x10541c3867b101d 0x1adc37b8c490642) (w 0x8bc3b442178556 0xb1c20e8349068a 0x279c1958521070e 0x19ec63042ad8556)) (q (w 0x2d9400d8019002a 0xe1c06583431b0e 0xb5e37b8ccf1396 0xb5a171c6050c2d) (w 0x14d410b85290656 0x88210bc0f10072 0x886725875f08fe 0x85e078815f042d))) (q (q (w 0x24641ec89150265 0x18bc326867b0812 0xe1c1a186ef16ca 0x1bdc62488fb0642) (w 0xb3430b816285af 0x133c30280810dee 0x14a42bd847b0816 0x20430282d70a2a)) (q (w 0x1bdc5798ccf122e 0x14f429a802d0d6e 0x57c10b80f10072 0x4ec54140f181e2) (w 0x2040b389131d2e 0xd1411782208277 0xe1c163857b0692 0xaac4f3832b055a)))) (q (q (q (w 0x66c1b5421782be 0x47407b80fd0f9e 0x85c424873f0c12 0x2374040813b10ee) (w 0xb40ef801f01e2 0x14dc29d853d0066 0xf6c11540f18072 0x14a425985130252)) (q (w 0x2f9414386170146 0x1adc37b8ccf0c0a 0x47406583f6842f 0x85a156c69901fe) (w 0xb401c853501e2 0xcac09c87ce842f 0x47407280df0e7e 0x4ec07f8877046e))) (q (q (w 0x3c410b88610102 0xb400f80390a7a 0x3c623f8b008073 0x148a09cc6f705c5) (w 0xdc011413b8bfe 0x1f344ca80188047 0xf2c07284870926 0x21b449b8069144e)) (q (w 0xe42ef802d03ea 0x1bec3bf8022806f 0xf2c11384068047 0x85e3098081144e) (w 0x89e36a86f70495 0x1f14204814d1431 0x10d423d82c50102 0x2ac3c085790aee))))) (q (q (q (q (w 0xaac11388770a7a 0x7d443888331096 0xe42ee802d006e 0x37f41c64037800e) (w 0xc8415585f50f02 0x14546cb8c491c8a 0x177c2d980070aee 0x14a425984148157)) (q (w 0x1adc09c8c3f029b 0x4e637b8ccf0bbe 0x1adc30f81c31b2d 0x391415581388387) (w 0x77c0558535043a 0xdc01c85dd005a 0x29c403440ab8b66 0x2ac22881330a52))) (q (q (w 0x177c2d986d5005a 0x2ae37b8ccf0072 0x2ab430b814d0261 0xb442c88410556) (w 0x333c35b80390bba 0x1ff433241338dee 0xd0c29a838b04ea 0x4cc31c83d715e6)) (q (w 0xdc01c85dd0dee 0x11042d441338d6e 0x2ac0994139888a 0xa740868e448157) (w 0x37b449b41338b66 0x33c29e88610656 0x33e01c80370266 0x33c418810d1091)))) (q (q (q (w 0x235a067c0ab006e 0x1d72086c859021a 0x5f43b1820701de 0xb1c13a8349068a) (w 0x2544195838d070e 0x2374467873d0102 0x177401682ab0e3a 0x12cc32740ef8072)) (q (w 0xfb41f280a30fa6 0x102c2048e79078a 0x15e42bb847b0a2a 0x3bc430853d0102) (w 0xe42ee802d021a 0xdc06780ab000e 0x3bc10b810c81df 0xdc01c85dd005a))) (q (q (w 0x1dba077c0cf0156 0x20c442488410696 0xdc01c85dd01de 0x16f201bc0cf0156) (w 0x4741b583770336 0x150c07380810c12 0xe42ef85dd005a 0x7dc43740ab806e)) (q (w 0x3be0738212819f 0x2ac01b802d019e 0x25f437b8916819f 0x3bc01641338582) (w 0x2ac01b8133021a 0x18644b64037819e 0x21b2055c2a10e1a 0x2ac067c86f0bbe)))))) (q (q (q (q (q (w 0x2e8a086c039005a 0x2ac5cf8995090e 0x16a434283cb00d2 0x187c01c85dd0796) (w 0xdc0168159021a 0x32c53a8d66821b 0xd444a880b91c86 0x14f43b787810bea)) (q (w 0x21b411382ab10ee 0x20405588711066 0xe42ee802d03be 0x16cc01b8159000e) (w 0x3bc2ee8217021a 0x2ae086802d0072 0xb405582231095 0x2ac0af80368157))) (q (q (w 0x641698b9e806f 0x2654203846507ea 0x2ae1e5808100d2 0x1ec445a86490cbd) (w 0x1c3401181c50f52 0x33c04089c30542 0xdc01680390bba 0x177401684db0156)) (q (w 0x265415340238072 0x25bc3e68c3b1cf2 0x3bc305896d0f66 0x8c0e687450102) (w 0x16a205cc02d006e 0x187c2c78613026a 0xb401180b901df 0x8e01b80390bba)))) (q (q (q (w 0x6b205cc32b0559 0x4367078dc90532 0x16420580df0762 0x15e428a847b1cf2) (w 0x2e414e853d0aee 0x20401185dd08a2 0xdc1708039046e 0xb404080a1005a)) (q (w 0x8e01c80370bba 0xe42ee84db0155 0xd92011c02d0046 0x20432387b3032e) (w 0xe42ee874512de 0xb401b8023039a 0x1d1408186468143 0x28422583570bba))) (q (q (w 0xb401b80230072 0x1774016802301de 0x370a011c0370072 0x10b4012802d8a5a) (w 0x1a843a740378046 0x9441188550073 0x221c1bf8023117a 0xe42164037806e)) (q (w 0x9441183dd10aa 0xda01cc023117a 0xde01c870b151e 0x293421d832b00e9) (w 0x7c0c28a010cb2 0xb3c06589368073 0xf2c13f817d0656 0x208c41e80391176))))) (q (q (q (q (w 0xe60118025085a 0x37145e28a471645 0xf7401c82b701ce 0xdc01188bd004a) (w 0x5b440c4037910e 0x21ac21682788073 0x221c01b80a18046 0x4640ac8b9c8173)) (q (w 0x1b646a980ed0102 0x176c1c340ef8696 0x56419581cb071a 0x16408f80cb103a) (w 0x3fc30280811cf2 0x2e6c08e41338046 0xdb43028081090e 0x3bc42a80ff0266))) (q (q (w 0x66c56241338046 0x2c6c1bb836b06da 0x182414686050102 0x8c099883d01ce) (w 0x164086881c8267 0x16604086051cf2 0x8c1bc81330509 0xddc07b87ae821b)) (q (w 0x204304811d178a 0x3bc41e80e70c0a 0x36da077c0230e9e 0x16408e836d099e) (w 0x3fc16086050102 0x8c08680ef10aa 0x20f40738b4a80b3 0x3bc42a80ff00b2)))) (q (q (q (w 0x2e401b8023021a 0x3843044059910e 0x64c00887d71326 0x124c00a40118896) (w 0xdbc3a140b9890e 0x17fc05540118022 0xde02c803709b6 0x21aa008c01110a9)) (q (w 0x166050802302ea 0x9601184a70049 0x1b5401181c1006d 0xdb403e812e8143) (w 0x5640ad83830fd6 0x24c1b640ab8bde 0x59425080ad0706 0x9d414187eb00fa))) (q (q (w 0xd2c01b80ab0716 0x16401280a101ce 0x702050c0231046 0x8c01280ab8daa) (w 0x215434e800f006e 0x3e01180370142 0x16400783790509 0x8c46286f70046)) (q (w 0x8c01b80ab004b 0x274467882ec8143 0xb643b182a90eae 0xe1c1c583210462) (w 0x1f5a055c34b1682 0xa2c10180f70336 0x343f5807b1b0a 0x724055815902b6)))))))) (q (q (q (q (q (q (q (w 0x16cc0738609049e 0x77c01188bf006e 0x3c02c80250022 0x3644380a10046) (w 0x2a4a007c34d0709 0x17a449d40118642 0x3600680370b1e 0x8e734825b00e1)) (q (w 0x205a012c3211631 0x1b8a01bc82f0696 0x250202cc6b3069e 0x288411540a1820e) (w 0x1af435f8a090ba2 0x18e44b58acb0cfe 0x632055c3610e02 0x2fa2077c8dd06e6))) (q (q (w 0x216a086c8c9030a 0x339405c40ef81de 0x4ce03c8d34825f 0x172209ac5e30b81) (w 0x18342768e7b07b2 0x3bc2b281070c1e 0x3be459885b11ba 0xbdc344853509dd)) (q (w 0x1b5409f81070d3e 0x5363068611147a 0x1a2420c876d02a9 0x250c385881302d2) (w 0x2a020bac1070d3e 0x53442d418d82c2 0x18342f185c2829b 0x18ec59841ad8c1e)))) (q (q (q (w 0x7de66183b083eb 0x3ba109c9d70989 0x3942077c8b3029a 0x87c20f84930c92) (w 0x85e0d8894a829b 0x88e67184591415 0x174c2e8805f03ad 0x8c62938926844f)) (q (w 0x8de433800d10d1 0xbf2125c15b1359 0x7c41d428580be 0x7c3e5428b9072) (w 0x278437042a7801a 0x22dc2f288ae855b 0x7c6b642c59042 0x152411842cd98e2))) (q (q (w 0xb5e2a98d4e85a7 0x2db20b9c70f02e6 0xbd636582e38cee 0xbf632283ef1bcd) (w 0xc3634f83051cd9 0x8a634b85510451 0x140a198c07d0fb9 0x17c348433586be)) (q (w 0xf940fa433d8ea6 0x9ec3d041f58d36 0xecc1da84ea84f7 0x214c00f885086af) (w 0xd8e004886886bf 0x8ac51283110b95 0x2b841d1839f047e 0xaf414d431186c2))))) (q (q (q (q (w 0x7c006889e86cb 0x10040fd81f686d7 0x7de1f4869b127e 0x7ee41d800d0515) (w 0x1e34046c08d0ebd 0x7b2145c3df075a 0xdd60c08a4d0466 0x1efc17782b10ebd)) (q (w 0x24145863717f2 0x12405b8b568517 0x30c455982f105d6 0x38d205bc1b71586) (w 0xa449a42b18696 0x1adc37b8ae686ef 0x34406c8c6286fb 0x12ac71543838556))) (q (q (w 0x4ae068812a8713 0x3441c8c4ab0989 0xe6e152839a872b 0x13b467b8471029d) (w 0xeae2958acc829f 0xefe2e18cdd0b81 0x268a1e0c5250b01 0x7c41c543d18202)) (q (w 0xf7607284d487ab 0xfd606e80e30fa1 0xfde07c81030fa1 0x1f4220ac0e705b1) (w 0x26c220bc06d00ee 0x2e9a20ccd7f01ae 0x2a6a214c48d0932 0x19ec54d4437967a)))) (q (q (q (w 0x34ec21ec03f09aa 0x2ad2168c43705a2 0xb461688d610cf6 0xb440cd87491b29) (w 0xb4642488ab0e7e 0x87c11e82490b0d 0xb4616888e0886f 0x3362220c32b1515)) (q (w 0x1cec32f44498796 0x926124823d086e 0x10de16087130355 0xfc26a867b0d51) (w 0x10f221bc43701ca 0x11246b0443d81ca 0x2fda224c593163e 0x5f422488770196))) (q (q (w 0xb0421b843d0356 0x10f6195818c886f 0x1d2221bc43711c1 0x112608e84d5007e) (w 0x1d244898bf710ed 0x19ec22480cb01ca 0x180c040817d0d56 0x144a21bc43711c2)) (q (w 0x10dc1684449824e 0x7e417c42d19156 0x14c429486830492 0xd743d887e30d9a) (w 0xa84190839d012a 0x1f3c63a8860812b 0x5f439f8a2712be 0x2bf401d80cb0962)))))) (q (q (q (q (q (w 0x42c5da41f99156 0x16e02d8cbc8493 0xd7634d83ef154d 0xee44a08c7f11ad) (w 0x12c40be81ab15ee 0x7e40808a1d119e 0x4720d5c8ab05a2 0x4040d5803b0062)) (q (w 0x235c14e8c7e8357 0x233c258817d1282 0x7e401f8de90772 0x21220fcc2d11156) (w 0x92404a439d87c2 0xb3c4af88610d3e 0x32c0be870d073a 0xee45581ab0076))) (q (q (w 0x32c01d820f10ed 0x7e4258817d09aa 0x8cc1c6403b9156 0xd0c47c40958472) (w 0x15dc22c84828357 0x2ae414d41f98af6 0xec00688b8841f 0x34a201dc8ab05a2)) (q (w 0xee44cb42338e22 0x1daa11cc4c7098a 0xfa474142498a92 0xb461e683dc8537) (w 0x302a1cec0b91985 0x3ec27843dd8dfe 0x26241f1801487c3 0x119c221816287df)))) (q (q (q (w 0x14940b144378a0e 0x115634489428897 0x41422fc0fb1001 0x11a6137822a88c3) (w 0x29fc2ae83ef09e1 0x11ae08884b11b6a 0x11b6372856f0715 0x199c332824d08d1)) (q (w 0xf645174469861e 0x11e6677884688ef 0x27c223ec4931a19 0x58a23fc2910f52) (w 0xd7414d8aa9078a 0x251c225429b8962 0xa6c22882711bde 0x10dc200429b8962))) (q (q (w 0x9c21aecbdb07d2 0x12843ee815d1942 0x178c40a806908f6 0xf2c138835d1082) (w 0x20464540698bba 0x119c2ae816286bb 0x28ec5ed835d0926 0x20f2034c06908a2)) (q (w 0x13d2034c0690536 0x28e214dc1110d3e 0xd760fd843708ca 0x11ec2bd815d0a21) (w 0xd7433a883d0a2a 0xfa40cf845086bb 0x67e27784eb08c2 0x211a21bc69f1a29))))) (q (q (q (q (w 0x1f72225c35d1306 0x145423d84a113fa 0xd7423c88330896 0x119e29a8a388897) (w 0x15cc41c89f31079 0x7ec21c84330776 0x10e61dc8955108e 0x28e223ccbf919c1)) (q (w 0x11844a044838aba 0x1c343d4890a8913 0x103c01f8488894f 0x12dc2c9861f125e) (w 0x255442381fb0b66 0x32ec24180b8807f 0x1a42ee80810812 0x11440fd83e91476))) (q (q (w 0x1b3a228c955108e 0x58a241c6d10c96 0x2c6c22584899a0e 0x129e253847d0cce) (w 0x187c2ee870d08fe 0x121c24444ad88a2 0x177423e86670896 0x3a82225c4510c3e)) (q (w 0x11ec25087dd02c2 0x25e441e84ad1066 0x7ec034883908a2 0x2052034c955108e) (w 0x9ac42085e31c62 0x1984213803f0c92 0x1bdc2ee861f00d2 0x255442384510896)))) (q (q (q (w 0xa6c25c8b4c807f 0x7ec30f872d0222 0x109e2288955108e 0x18bc15880ed09d9) (w 0xfc0b1847307de 0x177430f80690cc2 0x112c37b88491062 0x2554423845103f6)) (q (w 0x205421384ad1066 0x11cc0fa88410bc6 0x198401f83ef02c6 0x7ec228861f00d2) (w 0xfe2ee8955108e 0xd2c3728535033d 0x9bc40a8c171062 0x103c32485e304d6))) (q (q (w 0x19e434386850b1e 0x107c3158597078e 0x1a4330862f007e 0x177422586f71092) (w 0x7ec228861f0b26 0x12b44198955108e 0x15742b18162807f 0x20542f1840e80d3)) (q (w 0x187c2c9872d079e 0x67e4aa884708a2 0x24742f1858f1081 0xe2a0fac5dd102a) (w 0x1d6416942b182c2 0x255442381fb107a 0xac41a58262881f 0x117a131c1611062))))))) (q (q (q (q (q (q (w 0x1024239890500a2 0x14bc24e83ef02c6 0x103c24e84630cba 0x67c2ee883d0eb2) (w 0x187c0fa83550d76 0x255442381fb08a2 0xaf41864051807e 0x1f740288263033f)) (q (w 0x7d414c82a306aa 0x12b4419803f04ea 0x7ec2ee84510c3e 0x67a01fc955108e) (w 0x19d2028c3550532 0x211c0fd8463120a 0x98c41e419f92aa 0x1aec4198051033e))) (q (q (w 0xd5415084610fba 0x211c0fd872d0546 0x9d42fc861f12aa 0x20c47618d8c80a3) (w 0x20f42e281af036e 0xfc278819f07b2 0x4044aa884703f6 0x255442381fb102a)) (q (w 0x7d6386847e833f 0x7ec1388def0fe1 0x2102131c955108e 0x1a142c4858f033e) (w 0x247433c867f0d0e 0x9d42fc861f00a2 0x1b42028c1f51066 0x1b120cfc61f16b2)))) (q (q (q (w 0x1e52138c66f0b12 0x170c1df804f1abe 0x116436e82710b82 0xd742bd85770cce) (w 0x187c01f84db0a2a 0x1444bc883d0bf2 0x21040ef82631072 0x255442381fb100e)) (q (w 0x78c14a42719062 0x1b4433f86bb164a 0xd0c2fc861f04e2 0x2da42d541e39062) (w 0x11a138c67f164a 0x7cc0f687671a7a 0x5f411684ab0996 0x16ac75786c50772))) (q (q (w 0x205442188350b52 0x1a1421b40478a2a 0x14542bb8535008e 0x2054138819f15ce) (w 0xd34418811103c6 0x21241a182ff0696 0xe3410e838b0642 0xfc2fc861f03f6)) (q (w 0x20e40288979107a 0x11e4aa884704c6 0x1444bc815f1079 0x19bc6208e4a833f) (w 0x18bc4db85c1049e 0xf641f486611082 0x15ec29f846708f6 0x20d428f8b41149e))))) (q (q (q (q (w 0x212401f8b7d1086 0x8744aa884703f6 0x25e441e819f008e 0x17e4131883900a2) (w 0x1c3425340478c3e 0x17e402880471066 0x40418d40478c3e 0x67e03c8d2080a3)) (q (w 0x78e08c80cb0e31 0x7ce080806909d9 0x2f8210ec7f115b5 0x3c464d42638d2e) (w 0x3c60ad8843106a 0x1d6424e86750af9 0x3c432d4271907a 0x9c40ae8843070e))) (q (q (w 0x18cc36e83e30a6a 0x211c0fd83e91082 0x3b044d540f192aa 0x12c46da84d107de) (w 0x211c0fd83eb1072 0x6dc40a429592aa 0x1c3407982791062 0x162c1ec803f0b8a)) (q (w 0xfa44208047107e 0x20cc4aa884703f6 0x98c42440f181e2 0x211c0fd862f01e2) (w 0xfc48a853512aa 0x21041ec8047107e 0x255442381fb07d2 0x145414a8c1a81e3)))) (q (q (q (w 0x57452785771072 0x211c0fd83e304e2 0x232c41c429592aa 0x1a42a98db5107a) (w 0x211c0fd80f1052a 0x1daa078c7dd12aa 0xac634f82958222 0xfbc40a81b71062)) (q (w 0x198c33286250c0a 0x3c4250870d054a 0x2454317858b0b8a 0xfc1ec8047107e) (w 0x211c0fd83e91082 0xa541f742a592aa 0x211c0fd869f0c4a 0xaf460b429592aa))) (q (q (w 0xa4c14f822b06d2 0xa5441842ff8d3e 0xa94419881513ca 0x245431782631092) (w 0xfc1ec8047107e 0x211c0fd83e91082 0xac40fd429592aa 0x1e82158c955108e)) (q (w 0x14540ac857b16fa 0x21c41c8453015e 0xac41f784311b6a 0xff41fc8e611002) (w 0x20c417f82950cc2 0x210c41a881513ca 0x3c4250809d07d6 0x18c42c585c5035e)))))) (q (q (q (q (q (w 0x245431782631092 0x11c41f83e304e2 0xfa4420803f07b2 0x20cc4aa884703f6) (w 0x7441034087854a 0x1814151807f0cc2 0x171431781af010e 0x162c1ec803f122a)) (q (w 0x211c0fd83e91082 0x1284023883f12aa 0x2d7c103408781e2 0x27603f82a30c0a) (w 0x162c04e81af162d 0x181403f840b0772 0xf64023883f007e 0x3c425083e91082))) (q (q (w 0x1fe4aa884703f6 0x20c204ec5531079 0x76c2e281b705fe 0xfac1ec803f0526) (w 0x7ec1f488410b16 0x11c41f8955108e 0x74603f881501e2 0x20fc01f849f0cc9)) (q (w 0xfa442083d9008e 0x12844aa884703f6 0x2af2138c1d101e2 0xfbc0c0843909ee) (w 0x186c3128811181a 0x4d4612862f0cc2 0x1c3437b88331092 0xfc41a81d104e2)))) (q (q (q (w 0xfa4420858b07b2 0x20fc4aa884703f6 0x14d407884a1008e 0x60603f8815010e) (w 0x211c0fd8069010d 0x5940f1427192aa 0x36d441c8657075a 0x18c40dc82710862)) (q (w 0x1bdc42481350b8a 0x162c1ec803f1086 0x11c41f83e91082 0x7ec04384e901e2) (w 0x1fc40a8955108e 0x1a203fc18107fa 0x18bc33181358c4a 0x21041ec803f122a))) (q (q (w 0x255442381fb07d2 0x3c42508047107e 0x27403f81d1010e 0x255442381fb010e) (w 0x20f43ac88e2807f 0x36d4679883880ff 0x2554423807f03f6 0x211c0fd803f08ce)) (q (w 0x2edc22f408792aa 0x7ea04ec55d09da 0x2554423803f03e6 0xbd2043c08701e3) (w 0x211c0fd84ed026a 0x7ea09ac03f12aa 0x6064aa88470202 0x1254527815d0fb9))))) (q (q (q (q (w 0x7ec0c084ed00d2 0x2554423807f007e 0x20e4258821c80d3 0x255442381fb00d2) (w 0x100c1d7813480d3 0x57419881010232 0x36d441c8a4f02b2 0x1a404e81630926)) (q (w 0x20cc386803f03f6 0x211c023807f010e 0x211c0fd846712aa 0x3c201fc03f12aa) (w 0x98a01fc03f083e 0x362a023c63f0ac2 0x42c17c406987e6 0x1a203fc69f057e))) (q (q (w 0x1c541d54087821e 0x13447608512813b 0x43e37b8cce81e3 0x1bb44c7826f13d1) (w 0x58e37b81358d6e 0x244a0c0c34b03fd 0x115c11141b98202 0x40c07c87ca83a3)) (q (w 0xc3c11f856c83c7 0xf646b18c1683e7 0x44427784ed0d12 0x137c33782e483f7) (w 0x3443c421d89ca 0x1a741f68b7e8447 0x9be25d8508847f 0x9c62f4858f0c45)))) (q (q (q (w 0xa4e15b830f05b1 0x30414980c51615 0x262c05d8b0a8183 0x30434583150632) (w 0x30615b858f0d3a 0x163c0e986230455 0x2ec17c40c58182 0x2ee34e80c5056e)) (q (w 0x68c2d5824d05b9 0x31405d8309049b 0xadc2c7869d0182 0x8ac2fb80c68177) (w 0xadc34e82690f7a 0x3062c78623060a 0x16b401e823f0761 0xadc2c781a3049a))) (q (q (w 0x29841d840c58176 0x7541d981a50b5a 0x2ec2c785d30ba2 0x1002063c69d0182) (w 0xf2c1d985a90c9a 0x304063823f141e 0x2dfa060c0bb0b1e 0x52063c69d07e6)) (q (w 0x7561d883d30c76 0x1abc36f853506ad 0x10841da868b0e76 0x1b040ea85ad034a) (w 0x74c31780c50456 0xadc34e85d70ba2 0x163c06080c70176 0x16ba05dc0c107d2))))))))) (q (q (q (q (q (q (q (q (w 0x2ea060c1a507a6 0xcfc16e40bb8bce 0x40c57f40c58346 0x74e00f8820818f) (w 0x7c45b41d5903e 0xaf43cc424d9152 0xecc1d88de284d3 0x187c2fc85aa8527)) (q (w 0xa8e12489ee852b 0x13f2152c701120d 0x14b41b642b18a5a 0xbd634986a885cb) (w 0xcd217fc10707ed 0x17e423e43098222 0xc3e25c83e0861b 0x1f8a18ac70d1215))) (q (q (w 0x1a6405543198e1a 0xcc60f984688157 0x5d219ac5f90b69 0x17841ba41758aa6) (w 0x392c10c827a86ab 0x9ee01983828433 0x22e44298d6b10d1 0xd7624e83dc86af)) (q (w 0x29ba026c13f0099 0x2cca09fc6ff0d7a 0x174a1b4c6990f0e 0x1a5433f8a2504c2) (w 0x228c2f1881e86db 0xed45e587d286eb 0x280445e43838766 0x7c45043ab9176)))) (q (q (q (w 0x7b21d7c8af075b 0x2cdc57343bf97e6 0x352a1e9c70d0c3e 0x56c6a343e18e16) (w 0x7c00688a287e7 0xfe634f885887ef 0x207a1fec54f169d 0x15341e0440f801a)) (q (w 0x107e1908a7c8783 0x1c0a213c5451581 0x157c37644398866 0x14f4527444b8d7a) (w 0x27d412d895e88a3 0x13d414d805a88a7 0x16e25b869b0aba 0x16a14dc3e90f39))) (q (q (w 0x2e4201405b8b1e 0x38c06e875a88af 0x9d420d445f856e 0x11863298d768837) (w 0x2c3a233c2b7137d 0x38aa234c0fb0972 0x12ac20e8dfb0e82 0x35f220ec6730952)) (q (w 0xa7c0964473893a 0x94412a85c6825b 0x9561a4872284a3 0x198214fc6730711) (w 0x1c044dd43898c42 0x178c23b89e488fb 0x1f4223bc34b036e 0x23c04289cd01ba))))) (q (q (q (q (w 0xd6405680af0296 0x37ea042c16b0726 0x239c36f832f08b6 0x19ac25484331396) (w 0x15cc06b8a170996 0xcec1cd40af8a3e 0x11ec3f4807d010a 0x15cc434815902ba)) (q (w 0x22b428f8cf30aee 0xcec0fa820e810b 0x1c2c4d3414b8542 0x6c60d883be82d7) (w 0x198a107c1f512f1 0x18fc24586ef03e6 0x149c2978c710aaa 0x1adc231861f15ce))) (q (q (w 0xe4e199803e86b3 0x50e2cb81430619 0x18e42c785e7044d 0xd9456b42278d2a) (w 0x21ec44e430d8746 0xc844e5836581ae 0x39a21cdc97b10a6 0x208410788af06ca)) (q (w 0x83e4bd88530556 0x83e107839b12b5 0x31c21b2c3d71161 0xfa1cdc5270a5e) (w 0x155463843bf8676 0x327437044338a96 0x26ba22dc34b036e 0x341d6447f8e16)))) (q (q (q (w 0x12262b08b8a875b 0xe9224ac2b71b89 0x1df20a5c33b0296 0xaac47c82ef04ae) (w 0x1a5c2ad876a84af 0x17bc1f48cc2893f 0x12b600f88aa894f 0xee46f844af9172)) (q (w 0x22c400f88a28977 0xc4618880aa8983 0x13d2264c931007d 0xfdc45844cf87de) (w 0x137e1b588ac89af 0x22ba235c69f08d5 0xa8c2bf44e1875a 0x109a151c5530222))) (q (q (w 0xd341444427893a 0x12c13d4289870e 0x1b6450882cb04f7 0xbaa271c2ab0696) (w 0x9ee15582ed04f6 0x284407681af1575 0x38c2cd42eb8db2 0x165401144e59996)) (q (w 0xaac17080070362 0x4045de4023830a 0x13ae5748b0c89d3 0x25a227ac1810fcd) (w 0x2ba420344f7864a 0x541da44f987da 0x219c00f886889fb 0x13f600c84fc8a07)))))) (q (q (q (q (q (w 0x2b6c28980bd0761 0x424277450589a2 0xd1412a45098972 0x14a407884d284ab) (w 0xce436740f18d72 0x1446494803e8a17 0xf0404e8ad50475 0x27a201cc3790072)) (q (w 0x1a5c2b088eb08de 0x2741ad850a813b 0x3441086970962 0x33bc41686fb0d6e) (w 0x4046c4409d905e 0x7c5c888208783 0x276417809d103e 0x207a237cb5b007d))) (q (q (w 0x1c54410801f0072 0x103c410403982e6 0x7c677882d0a17 0x330c68845139042) (w 0x144c1f183f109da 0x144c2b185dd090e 0x13a61f184e88a27 0x33bc41680091042)) (q (w 0x13a428545138a26 0x142e677882d0a26 0x2012289c5ef1bb5 0x147c2bb84c502b2) (w 0x3cc40b88f301da 0xe441186e311ce 0x1cbc1cf4521813a 0x15dc0ac85238746)))) (q (q (q (w 0xd0c1bc8d310a3e 0x148601c88230a42 0x1dcc38d80d50779 0x356255829f0e72) (w 0x2e640658aeb007d 0x6f40b380d5098a 0x34c4079851f102e 0xde4414881b0b76)) (q (w 0x208c29c863109b6 0x148436b86dd0072 0x38a43e140d5813a 0xfc0b38cfb0826) (w 0x205a14fc9ff037b 0x35414fc29f01e6 0x35604e85210dba 0x1b742b9847b03ed))) (q (q (w 0x1a140d7851f053e 0xfa434d85d10a26 0x18bc06a88270bde 0x35604e80391046) (w 0x24fc4a0819f0371 0xeec412429f8202 0xc8440b83d31bf6 0x1b841dc817d046a)) (q (w 0x1c8416480f3087e 0x19cc33584a90996 0x209c0de8a1701ae 0x274414881b053e) (w 0xe4411851f01aa 0x141201cc4bf03aa 0x8ec35c855d176e 0x20842588db51836))))) (q (q (q (q (w 0xe440f840f0672 0x276677882d0a16 0x196a06ac10909d9 0x1b74623838b04a2) (w 0x6f6004840e8213 0xd7204cc3cb0131 0x125c23f42518bde 0x19046e686ea853f)) (q (w 0x1ae2b2806a86bb 0x39ec276805f09cd 0x2ef21dec107086e 0xf4e32a823b07de) (w 0xfa207c5630475 0x3445242bb8576 0x214405981bc887f 0x14f4111885d04f2))) (q (q (w 0xfc00487a90642 0x2ce386800d0676 0x10d45bd81e10099 0x24111843f026e) (w 0x1362d9853d0daa 0x17bc3b783431af5 0x261442880b30e1a 0x24006804d02b2)) (q (w 0x320c1cc81bc809b 0x14f40ae87e713da 0x2ce00f870d0166 0x8c6b6814309c1) (w 0x1ea40db82870abe 0xccc3fb81bd007e 0x5743f382a50436 0x136c38680b31156)))) (q (q (q (w 0xac2011c01f114a 0x1c3426d84df1606 0x108c33140b3803e 0x243423d84dd03ea) (w 0x15dc2bd82ef09c2 0x1c3401181b7192e 0xfc155801f09b6 0x13418388aa8047)) (q (w 0x7c26d802309ae 0x97c18a40238a2a 0xdd42f284e1121a 0x13600f881f09b6) (w 0x207c02680230165 0x2574386814b003e 0x7c26d84df1332 0x276a011c70d06f2))) (q (q (w 0x13670b88e70b7e 0xfa059c1051889 0xb6c01f414b832a 0x6f617d803e832b) (w 0xfa0f0c2d9007d 0xb7401f40e781ce 0x88e16f803e8437 0xfa075c2c101d5)) (q (w 0x38401f40dd81ba 0x38e071803e81c3 0xfa074c0e9007d 0xadc01f419b8336) (w 0x9e6160834084bf 0xfa15bc2b9007d 0x67401f42b9866e 0x68e0d1803e833b))))))) (q (q (q (q (q (q (w 0x69a0d2c1a5007d 0xb5401f41a78582 0xb6619f803e85ab 0xfa16dc919007d) (w 0x1d2c01f42dd946e 0xbee59a803e85bf 0xfa199caed007d 0x291c01f433795ee)) (q (w 0xcfe3de803e8677 0xfa1a0cb05007d 0x2bd401f437595e2 0x108e492803e8733) (w 0xfa23fcc6f007d 0x36fc01f44a999f6 0x326064803e898b 0xfa217c42f007d))) (q (q (w 0x27e401f44dd9b46 0x14162ec803e89cf 0xfa285cb3d007d 0x38a401f4215842a) (w 0x149668e803e8a43 0xfa295c2c11c05 0x2c1c01f44bd897a 0x26e04d803e8a6f)) (q (w 0xfa1a9c353007d 0xb0465343ff87fe 0x150e4be803e8a83 0xfa20ac415007d) (w 0xb040e04335866a 0x4ee09d803e8383 0xfa2a2cea3007d 0x2ec01f454992e6)))) (q (q (q (w 0x306060803e8177 0xfa062c0c5007d 0x284c01f446788ce 0x117e22f803e8a97) (w 0xfa24ac495007d 0x26cc01f4085810a 0xfd61fa803e8a9b 0xfa138c271007d)) (q (w 0xb0404c403f89ca 0x22a42f988a28133 0x47c03783f48583 0x89c45844e58236) (w 0x1534387820e844f 0x11d41d1416d82da 0x3643a382ce841f 0xd3e1a7887281b3))) (q (q (w 0x2962e98a990149 0x11d6160801f1161 0x1dd4623813d17dd 0x10d463d454f82be) (w 0x158625889468aab 0xfac4828af90031 0x37c26883b1020a 0x134c2b084b11cf2)) (q (w 0xfba268c52d0962 0x22a22b0c5270a5e 0x31fc450456d94da 0x1a5c47884ee8adf) (w 0x1af42ad86e88aeb 0xefc18a457f8d2e 0xd7c4bd8236877f 0xdae26d836b001a))))) (q (q (q (q (w 0x25ec4338a89046d 0x214426888528b03 0xc622c0c5810b07 0x12c434f822505ca) (w 0x21ac44f88550222 0xc661b58581115a 0x7c769817302d9 0x5d4281436b8632)) (q (w 0xdac25f886b1096 0x93c1a683510632 0x5c429241758686 0xbbc23c8156849f) (w 0x1f9218cc6730956 0x17e42d4436b84be 0x1e2a292c3c70c42 0x16063868523142a))) (q (q (w 0xab22c3ca6d116d 0x95409145898696 0x166630388b68247 0x17cc4588e930a99) (w 0x166e45b85991042 0x22da2cec4bd05fd 0x604429459f9a06 0x1fa42c388ad0b3e)) (q (w 0x21a42cc882102ca 0x22dc18e88b902ce 0x295c0f9865e8b0f 0x350c52888ae83e7) (w 0x22c445c86b70dea 0x166441088b70be6 0x6dc508859f10a6 0x17cc458859f10a6)))) (q (q (q (w 0x16662cc8821116e 0xaa412f8d5910a5 0x12a4481459f9042 0x13962cc858709ca) (w 0x161c2cd83430a45 0x21a417a88530e12 0xb1217ac8b709ca 0x208435185e3044e)) (q (w 0x96412e89fe844f 0x5de0bb88b884bb 0x32c52e80ed041d 0x89c45889cb036e) (w 0xe7c148896b0642 0xd9c17087010746 0x5dc45c82f51042 0x22e20bbc8b90726))) (q (q (w 0xaec0f0420f86fa 0x141420b813a844f 0xa46190837c8277 0x5f40d785e303d9) (w 0x151416e82f31162 0xa4445c834b10a6 0x240c19082f50686 0x564209429181c6)) (q (w 0xa461fa82910716 0x5641c5834b041d 0x214c3e8806f022e 0x69412f82bb1206) (w 0xc84148822303c2 0xa460d28902841f 0x23c1fa8223022e 0x12840b2807d015a)))))) (q (q (q (q (q (w 0x83c13a82830fd2 0x4ec410420f8642 0x26841ab413b841e 0x1fa44568193011e) (w 0x5640ad815f0686 0x106c1bc838d070a 0x4ec07183f51206 0x64e2828417033a)) (q (w 0x67428284170835 0xa5c3ae8202841f 0x80c6e587e88407 0x141420b813b01da) (w 0xadc15484e710a6 0x83c0ce8193032a 0x80c4e781168407 0x105c09d8193041e))) (q (q (w 0x4c48141938a0a 0x6bc34888b88407 0xbb417788b10696 0x65415480ed0b3e) (w 0x64c429820307ea 0xfd2101c59d0522 0x1f40568117011e 0xa0c3f481650942)) (q (w 0x208409d838d04ea 0x2732047c2030326 0xfd2056c20302b2 0x2b604780ad1a4a) (w 0x23c056815b0fd1 0x2b62a68868811f 0x1b540bb408f811e 0xc44186413b82ce)))) (q (q (q (w 0x11f409d88530d32 0x21a4380816706ce 0x5de2af8c708277 0x64e513819f1105) (w 0x13f204cc5f90131 0x64c101c443090e 0x1fea107ca270966 0x83c04c42918a32)) (q (w 0x111423284fc8133 0xf2c2ff893d080e 0x289c0cf84b30d0a 0x131204cc0990326) (w 0x12cc0c980990406 0x1bc1d94099944e 0x620c9c40b0802 0x352422182038a52))) (q (q (w 0xb442fc8193090e 0x64e1e58099144e 0xedc20380810a81 0xb442fc81930766) (w 0xf2c51380990666 0x64e29684de8133 0x83e25a84b309f9 0x299a02ec05d0509)) (q (w 0x298c19f42858c5e 0x8641c642978d8e 0xaa6154897e85db 0x2062177c6ff0f55) (w 0x974370430d813a 0xd5e2ae840e8623 0x3441084e90671 0xd5c5db8b3e8673))))) (q (q (q (q (w 0x12c45cf83391836 0x20b219cc00d1042 0x395219cc33912aa 0xc8c358404f809e) (w 0xce4679881e86af 0x243c3408942870b 0xe14411870b1a02 0x207c00f88210c3e)) (q (w 0xe440c43858672 0xce440f83850073 0xe4e08083d2870b 0x32f21cfc22f13e9) (w 0xe8e34d80171556 0x1f0c27c886509d5 0x17a42c783a3073a 0x2e1f4800b0d36))) (q (q (w 0x2c1f485e900b5 0x16e06b82128017 0x35c6bf86730471 0x19fc29283928473) (w 0xc8430f86d10cee 0xe8e3858926873b 0x1b7401b869f03f5 0x14d42b883870686)) (q (w 0x7ee04e88190daa 0x208c0fd815f1d41 0xe7404e88190746 0x2c41383850a6a) (w 0x1b82005c339103e 0x133a0fdc38b050a 0x19fc34086b90a4a 0x8642188392850b)))) (q (q (q (w 0xa143688321071a 0xdc1a3869f0222 0x14fc0af861f0daa 0x14d41d188230a72) (w 0x206c04e8819070a 0x940fd42859052 0x177423d8285070e 0xe8c411815f0c3e)) (q (w 0x27440c83850a6a 0x208c0af8ea10016 0x207c04e88190746 0x2e1c285350672) (w 0x101c205813907dd 0x12dc34285ad0062 0xed2012c5f9079e 0x14d425c8025176e))) (q (q (w 0x2c4178901070a 0x2e19c881f03a6 0x964ff804b11f1 0x182025c1670b01) (w 0x286c1104061812e 0x2cac1c5832d064a 0x206c4148817006e 0x293c29f8b7b0daa)) (q (w 0xde0af8339103e 0x14d427683e9077a 0x7540808a4f0af6 0x145419c881f02be) (w 0x35c22040978016 0x113422380c10b5e 0x398434285330f86 0x41c21b849f1992)))))))) (q (q (q (q (q (q (q (w 0xce400581d5103e 0x25c4178a4f0a6a 0x57c19c856b103e 0x205c6c08334813b) (w 0x207c04b882f013a 0x1cac10d40978672 0x207c04b8038813b 0x7c40f40978672)) (q (w 0xf3c6ec40c18672 0x121448280fb0f86 0x14bc29385610476 0x25c41184910016) (w 0x32ea005c0c11042 0x2c19c830f089e 0x4e61ec83d0812f 0x74e0608d2b1041))) (q (q (w 0x1a6c1f484a7012d 0x208400585dd06fe 0x25e0e9882d0182 0x25042bd836b006d) (w 0x12944808101105e 0x147c06088210986 0x74e0af8339103e 0x15d44178c9b0211)) (q (w 0xfa441389150c5e 0x25c08084ed07b2 0x33cc2bd853508f6 0x2c412881b1052) (w 0x207c28f80c11042 0x1f54411815f0672 0x2c41281d30776 0x1f544118339103e)))) (q (q (q (w 0x207c3ea8823072e 0xce440f80390672 0x2b1a04bc70b0073 0x10dc664825f007e) (w 0x15ec29a80370202 0x304410800b19e6 0x208c1cb815f0a3e 0xc3419c881f012e)) (q (w 0x5b2005c039014e 0x8c2b64037803e 0x296444e856b0606 0x4c2011c173006e) (w 0x93201bc88b0be6 0x1a5c035403990f6 0x1ae1a88310807f 0x1fa204bc51f10a1))) (q (q (w 0x11d2053c7e7003e 0x17842f282c50be6 0xbd2060c3af03be 0xf5c45c41098d46) (w 0x20241308a9c83a7 0x28d433185fb025a 0x18bc0418c71092e 0x1aec37186df0686)) (q (w 0x243c73586af0d72 0xd6445c861f1a0a 0xcfa0eac16d0e16 0x9d433182390c86) (w 0x21a41cd848b071a 0xc84385861f02da 0x7544a7885283f7 0x75624b830b0a6a))))) (q (q (q (q (w 0x1abc35c808318e2 0x21a444e81fb1a0a 0x1c2c1ac88b902da 0x75443441fb90f6) (w 0x1abc1ac88b902da 0x31c20eac70b1a0a 0x341435c81d50106 0x16c19f40838e16)) (q (w 0x122c0ad87e90122 0x20c28a852f0736 0x21a40fd887b113a 0x20e0b4832102da) (w 0x5b44348239011d 0x20c1f0889d0e16 0x1c2c58140838c3e 0x2441cd8dc08123))) (q (q (w 0x75609d88b88123 0x2a0fdc20d0015 0x674005420d8542 0x37415d8194833b) (w 0x2a1429088968443 0x89e06e82268477 0x104a142c1070681 0x1b400542c582ce)) (q (w 0x31e12f80c680db 0x2a181cd910015 0x26442b430b8c06 0x826104800a861b) (w 0xa4a101c5310405 0xecc04f4293927e 0x1a5c50f409f8762 0x3c41f7430f8d6e)))) (q (q (q (w 0x3c61f584b11b6a 0xc46283853118e1 0x351219cc15f0fad 0x7c1fa434182b2) (w 0x38c06e842f0706 0xc061a0830105c2 0x45c039815f0bd5 0x3fc180815901c6)) (q (w 0x56c4e687ea80e7 0xd06180815901fe 0xd0406e8d250671 0x1cc180815b0fd6) (w 0x17e40b5407382be 0x341af415b893a 0x20404f416b90a6 0xc062f78944813f))) (q (q (w 0x3b44fa82e31cfd 0x6dc4698a5d0c36 0xe0c17083010262 0xecc15387d1076e) (w 0x614210842b084a 0xf42153c00b0f92 0x128404542e38766 0x6fc0c0828a8117)) (q (w 0x2e546428319016e 0x1f5c1aa86571652 0xcdc3e687cb05c6 0xe9c3e082a70a9a) (w 0x2c2f181b709b6 0x225c1d8808b003a 0x4c43e4858b1a56 0xedc1d982e10602)))))) (q (q (q (q (q (w 0x2de210842b084a 0x1f343e781810fad 0x2dc38686f70e16 0xec4045801d0016) (w 0x393c4ff401d8766 0x35ec1d28343022a 0x257c0be82c90642 0x225c38682a70542)) (q (w 0x32c2a682ab19de 0x187c0fe85ae8117 0xe0c54880cb0116 0x33bc44b800d0fa2) (w 0x22e1d883b70a9a 0xec41c18d531521 0x1f3a05bc08b0f9a 0x1f4c34681b71422))) (q (q (w 0x181c4b8800b1536 0x3444580370e0a 0x10ac21280b70fa2 0xccc04587cd0842) (w 0xe0a01bc3b50762 0xdc166809f003a 0x1e9421284210856 0x2a00ec3b70762)) (q (w 0x7c21f40378c0a 0x27e2a884328117 0xcd205bc56307e1 0x1a7c15141318132) (w 0x7ce37b81f2837f 0x120fec6c9052d 0xcc0ab40058306 0xa5e14c800a82af)))) (q (q (q (w 0x2a0cbc1970015 0x17ec005414b8296 0xa862f8800a8533 0x2a146c28d0015) (w 0x204005407b80f6 0x1de03b800a8103 0x2a0cdc19b0015 0x71c00541c5838a)) (q (w 0x7260e4800a838f 0x2a0e7c1cf0015 0x72c00541cd839a 0x816102800a8397) (w 0x2a105c20b0015 0x77c0eb400b840e 0x76e0ef81da83af 0x69a0d4c1df0351))) (q (q (w 0x20420341a783be 0x21b404c886683bf 0xa8e34c803a840f 0xa9e42581cb0f99) (w 0x27d208ac11503f5 0x1a5467342c98642 0xc061b08d7a85c7 0x6ee12e81bb0b85)) (q (w 0x105212ec26703ad 0x3fc099426784be 0xcd604082088667 0x7219bc69f1c45) (w 0x33bc43743398396 0xa5c0fd43418be6 0xa5c146822a86a3 0x20401b840886b3))))) (q (q (q (q (w 0x6400a801c86d7 0x30b40f340198036 0x154c44e401b9766 0xdfe036801c83cf) (w 0x721c1c07b023d 0x3dc00e438581be 0xdc40ed40f781fa 0x24fc15f807f12fe)) (q (w 0x1e4040806f003a 0x76a03fc107023a 0x43c72c40fd9992 0x19c44ec8bbe86e3) (w 0x6dc39a8b950c5e 0xfb40e785d48727 0xe760cd84948737 0xc0a1d1c30b1265))) (q (q (w 0x2cbc01b43038e02 0x69a1d2c6670cc6 0x7344d4414d829a 0xd621d3c1070142) (w 0xec619b820b057a 0xece1e385f913a5 0x11da1dac0cb1389 0xc2c35643b79b56)) (q (w 0x88a1e3c705077b 0x822111c0e30336 0x82a0eec1fb03ba 0x9a617982f904d2) (w 0xaf417981c50455 0x1faa1e5c88f0f0e 0x3e400e43d387e6 0xa44af41038206)))) (q (q (q (w 0x7c465140298056 0x230a015c27d18d2 0x136c1f0c95509be 0xfc6134820887db) (w 0xdc21f9c0990999 0x4d617281350ab6 0xb9625882e509a5 0x28340f7806517a9)) (q (w 0xc9c22980cd042e 0x61473481b1065e 0x196155895108ba 0x137a10bc69706b5) (w 0x110c1ae43718a22 0x18943db86cb067e 0xddc616435d8d6e 0x22ec1d580710f2e))) (q (q (w 0xcac45e88bf1102 0x8e4294889e80e3 0xda411680711b2e 0xd0c45e8e9310aa) (w 0x15fc5c28af30c5e 0x1c635b84df0ab6 0x2fdc0c282391175 0x3964087889f01ae)) (q (w 0xdc426f804700e2 0x32c172407190d6 0x137c6c089cb113e 0x11c09a422d8656) (w 0xcc45c141358d2e 0xdc31284930da6 0x35c10985150c5a 0x11c195822d10aa))))))) (w 0x137c0388135113e 0x13590d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,1491011),(4,66527433515093),(5,8560081975006121230376),(6,14295179351),(7,571992890830880815),(8,103914653884478),(10,119860593524869),(12,14631420108),(13,17613812578135385448939907822058110980),(14,9798992004),(15,712789),(17,15101075511),(18,34088551882759),(20,37936842579973),(21,122105418783585388707782694),(22,17181712597),(25,67),(27,1908776),(28,1117016417008615544),(29,139649050722388),(31,140754602877100),(35,17114521807),(37,193),(38,38387195238944507204976679),(39,262464748901864310168371920935),(40,14429618321),(44,69825297080375),(45,50583239622709),(46,9076694405056833142919),(48,7637843850511506276487),(50,262474724126350174289956085801),(51,79792683055667943508590596),(52,1040449725516660871),(53,572024226576769071),(54,9195020328),(56,77380661303725736820736041),(57,100609676443681),(58,257522056647699677509469937670),(59,9195003944),(61,9731907624),(63,140202162446484),(64,1122344),(65,125909182627926),(66,8265105167024954974260),(67,127008023134343),(69,8121049175),(70,973052911028459847600014983206),(71,125908443381812),(72,15101247574),(74,59927746158624),(75,954863183070994486),(76,1876181),(77,140202632511540),(78,56826081301418733940015156),(79,1148541615004549206),(80,127008023134391),(81,981897982156128310),(82,5192905996973802632397758341185702),(83,117661972430864),(85,1148545463832027319),(86,117653516058676),(87,314468810091798112895806922805),(89,127008023158919),(90,105009870544956),(91,14430101639),(92,14631444613),(93,127008962437172),(96,8412679184487092502569),(97,117112082899092),(98,1031422182813761588),(99,127005875036212),(100,118207835955252),(103,8486529200182671515712),(106,122060220711059),(108,46733271146501),(109,135255434215631),(110,10000425012),(112,117107988783156),(113,10000310324),(115,14295408692),(116,117107988668468),(117,954845044417790005),(119,7181353014),(120,122060220833991),(121,1581239),(123,1237124),(126,69521425950584441463431209),(129,12282159236),(132,16711860310),(134,1026879545892315177),(135,17114505421),(138,8560081973906408382504),(145,2150183025642303247206571399487492),(146,53332421566496),(149,14647097636781151133702),(150,12483698833),(151,1148536116506837125),(152,17114636340),(153,14295416965),(154,77380661303725736820736053),(155,572010484829118496),(156,15101255751),(157,140202094542912),(158,35737148137504),(159,140203236532443),(160,8301967182757513920662),(161,9445764402760879775782),(163,571992890830938144),(165,95118829191208),(166,628943666140936430689460854825),(167,67103315809224227145515142),(169,74961813071872313356787732),(171,387322213545590788),(173,15973785825),(177,140204243140828),(181,117659958976566),(182,123709421002838),(183,1148544911860490293),(185,15101255873),(186,572023679572500527),(187,9408843897970345214038),(188,1008875592206434356),(189,9261373532570748764310),(192,4685909879623900274705),(195,77380034168461628520775712),(198,436884902009708561),(199,722988418740655753939327975428),(200,262473513614020486333089488900),(201,995413179688231008),(202,97867541938228),(203,95118829854760),(204,77379369491158589524746260),(205,90718635196456),(206,125905154768936),(207,14161166473),(208,1843422),(209,125905692565556),(210,125905155432500),(211,774709854475821097),(212,1026915284114505769),(213,105007051874326),(214,544994385696464934),(216,3837170492802037260324),(220,14429986952),(221,3837386691972967079983),(222,1107989974219931700),(223,68010194889089859217137797),(224,1144041305388277813),(225,77380661339774873193947168),(226,100617059360808),(227,96218475716648),(228,127005338427432),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,468430991934496847),(233,1040449174418473046),(234,117656200593472),(235,819750800901324841),(236,17114603703),(237,1035923583015108649),(238,70126183859667699789512744),(239,127556637982760),(240,103366039601204),(241,954863736451006548),(243,1013432525932642388),(248,14905446628856175190060),(249,9408947493957927764157),(250,15369511089),(251,8560329699926749085863),(252,12396648917279309037584),(253,1044931881580167208),(254,8560284660081983201332),(255,436884902143926289),(256,77077581330118790929023142),(257,121510330744967),(258,1044931881714614312),(259,105559827841088),(260,1044926384022028328),(261,1044931881714384936),(262,12953460776),(263,117112150016204),(264,118479379365666524575940649),(265,414377898989232148),(266,1121523864859607092),(267,140202162528445),(268,2150158271677774314969489882955825),(269,846774597487591476),(270,727940178971566247381821734952),(272,11007057972),(273,103363018915880),(274,1108003719927685270),(275,12617670708),(276,140202833797310),(277,12483674284),(280,140752589668571),(281,16711983329),(283,963875881494413376),(285,9150553422449611833396),(287,1044962122311065735),(288,66800826099900788803485832),(289,140204243165391),(292,1108009218089869462),(293,35737685008401),(294,136353804877944),(295,123704789999668),(296,140203236532400),(298,14352044306644888641580),(299,17614360195764928077464281604348329988),(301,32038969464754120205443078),(302,860287595594170409),(303,12282388532),(305,140203706269911),(307,117110606323764),(308,609136623778200762978118205480),(310,127008962699430),(311,9076816019291618295955),(312,127008962355252),(313,140203236565207),(316,864795044787617845),(317,3173222820734921252885),(319,15369535652),(322,1108003718115483700),(323,140754602934447),(324,21103644618587364169430307100682256390),(325,6328060360181297961070076001270360651977022056877330660638724),(326,11879702568),(327,436895898266763281),(328,262472608211071987804788867116),(329,1040449720550473860),(330,15369781412),(331,11879686184),(332,15638241320),(333,1044962121573073041),(334,9371981942711529709673),(335,15101313229),(336,15638257704),(337,1112489724348448852),(338,17114456257),(339,58034601211620937035071528),(340,1148522370866266163),(342,4685968447862754230310),(344,123709890871380),(346,17114325164),(347,12550823988),(348,12685107252),(349,12013690932),(352,116556286443604),(354,1581191),(356,103907540246564),(358,981902380739707084),(360,14295908485),(361,140752589643991),(362,103914923008052),(363,140752589611168),(364,12684992564),(365,120960574963764),(366,103366375276596),(367,1107986123714625588),(369,140203236540614),(371,136349576364152),(372,292763115857379348),(373,4706091023448653364388929567383605),(374,17614096561584327188230061121308409888),(375,140202833731774),(377,104465886920854),(378,14362280022),(381,17114259508),(382,9408884439714182652111),(383,100615448461398),(384,1153061705292939447),(385,17114341416),(386,12819292332),(387,17114652865),(388,118210453495986),(389,16712015912),(390,117110202990646),(391,140754603065559),(392,8228243270054148948054),(394,15369511100),(395,119859586490514),(396,17282053276055325211179734345282011140),(397,10067542161),(398,2089209),(409,14295687301),(410,127554490236968),(411,118209782366374),(412,824250550828695592),(413,97868145918004),(414,140203236565127),(415,12685000756),(416,16710942784),(423,21103644531930654356122563617545666566),(424,1044930232312725544),(425,140202631921716),(426,463926289976598566),(427,35738087759892),(428,12483698728),(429,140204242903229),(430,1153061708849848372),(431,117661972742198),(433,7896071221203576725568),(434,1148535565475168342),(437,13960265768),(438,77078282337941882249027756),(442,124807187562548),(446,17114636476),(447,80273543823400),(449,87970997739560),(450,117107988676740),(452,8781695140107338227888),(455,752167665607172197),(456,50583239294995),(457,5172633486054134205238603736866857),(458,50583239565331),(459,53332018733109),(460,124805576818740),(461,1071984270166253608),(462,959367334869762088),(463,270246217769164845),(465,17114800168),(466,77379960255384544518905911),(467,127008022913064),(468,3689691126247949647876),(470,125352446558295),(471,125358688600164),(472,8560257624737571733544),(473,15369609352),(474,81917978779698),(475,4361032538128893993128264437407782),(478,17181909032),(479,15369510964),(480,14429986964),(481,1459221259950268420),(483,2039848),(485,1148518521837371432),(488,15101255878),(489,8264789916149141192745),(490,122105418783585388640698400),(491,17114652862),(493,140754602918061),(494,9408884439714115485872),(495,1468220762757849094),(496,15034138720),(502,15033172055),(503,119861197504711),(504,74357498019799896817729576),(505,8486511197329034125408),(506,963852242866847796),(507,126451958202455),(508,1112515566226948150),(509,454910295971110953),(510,1153045214430683343),(511,1031429872079503400),(520,1148554259388268664),(521,1310855),(522,117110606282804),(524,46733808115765),(526,21103644581454906052675932435790618668),(527,103909553528885),(529,140202632208436),(531,9445777924561254482056),(532,9371959419221404950654),(534,17247764544),(535,81922609545268),(538,53332622811168),(539,122060220809399),(540,32040223973970916959363076),(542,436884901539946513),(548,9224371956933029675155),(549,1153061708849963198),(552,572010484829167648),(553,32038969437732522441342982),(554,135255031472307),(555,981893583572369541),(557,4685968447310448222249),(558,454896551404675113),(559,1107994922022248500),(560,8560329705974398591153),(561,137454323245276),(563,968374536339898420),(564,140202833797267),(565,14430150839),(566,38387453493360987906490416),(567,103366039478324),(569,2089185),(572,3837386691972967055367),(575,17114177588),(576,571992889958408224),(577,137454994292924),(580,9408956492909435781240),(584,125909182636167),(586,117110270623796),(591,140202431144086),(596,10738507828),(598,139652204838999),(599,139652339761278),(605,1062977070776754213),(606,125906363392052),(608,126458200227942),(612,1153058956043993140),(616,15101255893),(619,126458199482470),(622,1026918581642887220),(623,123159664599136),(624,125358687854692),(625,38386567995586860485615652),(628,1761487),(630,122060220711062),(633,17114521735),(634,524930102672417253277450035241),(635,2150158270771006118245676865667116),(639,52232909922324),(640,1002768005627685544232784904196),(641,117661972824128),(644,135254830145683),(645,135802303709236),(647,10134519862),(648,17114521652),(649,130857387614374),(651,1117014217918627960),(653,8560320698773197406372),(656,118208238608436),(658,15369781453),(661,116558232870965),(667,1130504123327889460),(673,17114652724),(675,311992929939422362203222278210),(676,117110606028852),(677,116009483796532),(678,1581108),(679,21103644608691097889752363336064270377),(682,172881056634407381060016889311419118747680),(683,77379960363501178186080432),(688,123709890945223),(692,441403896880578610),(694,123709286187092),(695,68916593605952107541200932),(703,1153061708313092311),(705,1013409977488539702),(706,77380661366798127675728055),(708,38387453524891682856165414),(710,544992186539229222),(712,15436906723),(714,391843407506776071),(715,15369609380),(721,1130539860207714424),(723,144297005627753958997277645950011090026500),(742,1153061709118496958),(761,2040039),(762,51682885427219),(773,15503843494),(778,17114652855),(782,200118431744044),(789,127558718603469),(794,77380661303742785962803388),(795,1648386740299874350),(804,1144045712428351662),(808,1148553160547639473),(810,135254628819094),(811,3837377684775725506565),(812,4464575992130506661895),(813,1819512527936528430),(839,2040040),(840,140203236565158),(848,38387232159450402621153321),(851,140754200477925),(858,9408695262138332397718),(876,571992890495377430),(877,74960116002972966844801046),(888,113260906021007),(894,1117016417478754424),(908,53332018872340),(909,1769950938648330244),(911,1787965337157812228),(912,414377898519330836),(914,1823994134176776196),(920,3350793),(922,4058752127206894788649),(926,454899300049502253),(928,3350807),(934,3252517),(935,17248010336),(936,633902377325937933076073472041),(937,140203236565190),(939,3252519),(943,1769972931565568044),(944,869291495843684413),(945,1783483730447679532),(946,31435797989182994966487072),(947,1819512527466643500),(949,1108007568822427798),(951,70126220505421030774784055),(952,14352044320389790793794),(954,14942340130748496445506),(963,140200551833772),(968,1153061707843354796),(969,3318087),(973,14610298737421724516418),(977,3318097),(982,571987392802971689),(987,140754602795196),(1004,15503990999),(1022,114905475432480),(1023,140754602811564),(1025,14942159966418610733060),(1030,15503909074),(1032,544994935452770340),(1045,141299458768950),(1062,15504023748),(1087,2150098844208105591415721020260358),(1092,16711983287),(1093,1117012568181407864),(1096,15369773189),(1099,1116972980930379896),(1129,486445391383273513),(1135,572024230267854903),(1143,15504023716),(1149,140754603049180),(1151,1148539965200285846),(1152,17114521810),(1153,10134519894),(1154,123709488226454),(1156,2398355985748178935849),(1158,130306355789908),(1160,15100723336),(1165,1153061708849864894),(1169,1148553160883421371),(1171,140752589668572),(1177,17114800360),(1180,127557309087879),(1183,15503909011),(1184,127008023134358),(1188,140754603049148),(1190,1153061707440644256),(1192,55528894382085),(1194,249),(1199,30240126828564),(1201,1148542163887808695),(1202,1116974629257904180),(1208,17181909175),(1210,140203639234743),(1211,118210855846020),(1212,15369773232),(1213,15101075639),(1216,15100993672),(1222,127557107761288),(1223,1153058958325833902),(1229,140752253198397),(1230,5071216486275903656476699322957944),(1231,936844940499099784),(1234,69825498669118),(1236,116010759012502),(1237,999920078253867162),(1238,292763115588943889),(1242,463901001746030614),(1250,35737685082132),(1251,35737819324436),(1252,12282134673),(1253,32989040254996),(1256,571992890495352870),(1258,127557644689544),(1265,1116972980796063751),(1266,38387232159441056772317225),(1267,35737685065760),(1268,1153061708850118878),(1274,32989040255012),(1279,34088551882790),(1282,468429892288651341),(1283,864791188107345973),(1288,571992890495377446),(1291,53332018872373),(1296,77380034150470326601253037),(1297,1153052362061512877),(1302,262474118076930293647676858374),(1312,4058752127206357917734),(1313,53332018757652),(1314,127558718603428),(1316,1013431426019229760),(1319,53332622876704),(1320,77380476291299412604788777),(1322,1148553160883396798),(1323,1153061708850118846),(1325,76774611343354311962173478),(1327,4685936901221664596009),(1337,7674566190327676371077),(1340,10067517576),(1341,1228945),(1342,46733271162933),(1347,53332622934081),(1348,123709488275639),(1350,1013430876867526816),(1357,2040054),(1360,12282232968),(1369,4464575966839121977352),(1376,127558449922184),(1380,11208491143),(1381,9445881521099197178046),(1384,140754266464317),(1388,10738647173),(1391,114362497957957),(1401,1153061709118496990),(1416,126453904359440),(1417,140203236368577),(1418,14905446628855638204448),(1428,495452590638030889),(1429,572010483352567863),(1457,2150190453584585897409895756611588),(1458,1153061708849987774),(1463,8560316187477793742984),(1468,53332421550148),(1469,69825498669088),(1470,572010485097603104),(1472,17114521790),(1473,140754602877118),(1474,1153061707239317694),(1475,106115690905654),(1476,121502545199136),(1480,17114521793),(1483,3837386693623241170985),(1487,14295908557),(1488,1117010919383556216),(1489,981897982156210240),(1495,1035953266741813289),(1497,292763115857453076),(1499,14899929223),(1501,17114521813),(1504,1117010915222388856),(1510,4021795574921199894572),(1522,140754602934455),(1523,17114579127),(1525,140202632470718),(1532,468430992672219143),(1537,3837386691975785865248),(1539,9445701345220747591734),(1542,486445941273698372),(1548,968378385771675814),(1549,120960709206164),(1553,69825297104955),(1554,69825297129531),(1556,17248010304),(1558,454899300049428500),(1559,468430991934283783),(1561,140203236540631),(1562,468430992873545735),(1565,108312969494662),(1570,127008023158934),(1571,53330676531260),(1572,17114562748),(1581,454893802491289620),(1585,212945636320753039272520499204),(1599,468430992873914404),(1602,463926292258414633),(1605,127008023117960),(1606,136354073288824),(1607,140752857825467),(1609,3911173669917072728105),(1612,633902378211985201893505482950),(1613,122408425186410819356295234),(1615,70126220825214540153864254),(1618,1004420928631717972),(1620,1004420928095387712),(1622,140202162446514),(1623,35738289143825),(1626,1044949476517675141),(1627,127008492937366),(1628,135254360342735),(1629,8560316187477793636484),(1633,127557309087877),(1634,8560316187478465282246),(1635,3837386668332997222436),(1638,262463237818372264576912883718),(1647,463906499438460975),(1650,140202431144134),(1655,2040001),(1657,53332622876737),(1658,515044718053547161498277707908),(1665,2039991),(1673,1067410293204492356),(1682,1187975),(1685,2040023),(1695,1153061707239112879),(1697,17114800357),(1699,292768063391268881),(1717,571992890830938160),(1720,1153061707238989887),(1728,46733606707253),(1729,1153061708313141438),(1731,140754602811582),(1739,17114636508),(1746,16712007895),(1750,38387195238940657437827113),(1751,53330676514864),(1754,14430150861),(1757,1044953324808372359),(1776,999887088542466111),(1780,1144032512986611838),(1782,81917643251765),(1785,53330676457520),(1787,140203236311206),(1794,727940178971584252433408524294),(1802,82473305383048),(1811,14315123789751604518916),(1813,10256777048639016419346),(1826,8486529194685113376822),(1837,140753462165709),(1840,122060220588179),(1841,1153049063325302960),(1844,454892702778335252),(1845,140753327849651),(1852,14765695109),(1854,118209782218888),(1864,127007553274052),(1865,463904850171043881),(1884,53330676531248),(1887,572008833883758630),(1892,454910295165779973),(1894,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc5d186410afd 0x85c023869706ba 0x8e602d8866845b 0x365c19085150a52) (w 0xb961be822d042e 0xb945d1810f0471 0x11c6cb83210a2a 0x8b61be822d042e)) (q (w 0x12e42ad80fb11fd 0x199c14b803e8473 0x1894221803705cb 0x7402382391746) (w 0x189424982e48663 0x156c22442e5806e 0x1adc19882e51746 0xb9600e84b9008e))) (q (q (w 0x61406b851f0e41 0xd741b4c8670663 0xb9411c8ba3021e 0x8b4023869710da) (w 0x2e1211ccb91003a 0x6ae2b280ed0356 0xb9601b80770815 0x85c4368a5110dd)) (q (w 0x1adc3b580150f6e 0x32d210bc0470d2e 0xdc3b580150172 0x11c34b821700ee) (w 0x1944749886e842f 0xdc61a186e70cc6 0x1cd44518331118d 0xf641b88a570c5e)))) (q (q (q (w 0xb9422b840b175e 0x1a5c03c80b90792 0x156c00a8625021e 0xb846034015808e) (w 0xc3e31c830e85cb 0x186c1b4820311f5 0xcda101c1851022 0x4c00b884b054e)) (q (w 0x1b4c735832114fa 0x21b4187886f0406 0x189c01f4017808e 0x6ec3b14017802e) (w 0x84c1c883270e3e 0xaac4af8ec90312 0x145460380d70b16 0x21c44318043002e))) (q (q (w 0x21b4187886f019e 0x10341ef4017845a 0x2d8c1d4878d0b8a 0x132c1c8871b0cde) (w 0xc9c3908183142e 0x178c06b8213065e 0xdc31c839a807f 0x8ac0a581fa8307)) (q (w 0xc520c4c1c700a6 0x6e20ddc61f0aae 0x179c0dd41b98102 0x6dc52041bb83ea) (w 0x14bc2938018838f 0xa9e1418ab28407 0x219c011897b10a1 0xa640ce85b08047))))) (q (q (q (q (w 0x2244248801c861f 0xda6511836c866f 0x8121b6c63907ba 0x1dc00e41898312) (w 0x65c19c420580da 0xd0c154419784d2 0xaa60a582dc84d3 0xce607c80dd05bd)) (q (w 0x44e0e5811308cd 0x219a154c2d90551 0x24429436386c6 0xd0c13d437190a2) (w 0x1bdc14c81c286ef 0xe4627d85688387 0x95a1cdc6f70269 0xd140f881230a02))) (q (q (w 0xeae14f80188753 0xf26425839710a9 0x4540cb82bf1959 0x1fc1e58037052e) (w 0x1a5c1e481071cfa 0x5410b41158102 0x5c11682390356 0x45436a8d811852)) (q (w 0x546c0886a802b 0x127c00c4015822a 0xb9200bc4e90202 0xdaa08ac6d51852) (w 0x127437f89270ac2 0x5600a81978aa2 0x311a0d5c49d1519 0x32c19589c504d2)))) (q (q (q (w 0x219a03fc10700fe 0x8bc1d442178656 0x57c4f38c47019a 0x85c4e589f5004e) (w 0x21e4452807f10a2 0x54451889f10ce 0xe5c1f04015832e 0x7c048407f802a)) (q (w 0x54281801500fe 0x22840af81c280ff 0x82c317838e842f 0x279c1a1827514ae) (w 0x1a640af832b188e 0x200c0f842398dee 0xcac62389c512a2 0xaac617873d03e3))) (q (q (w 0x85c01b823910a2 0x227c4518879114a 0x54433889d0102 0x2a1a00ac47300fe) (w 0x85e37b8be50a6a 0x14cc62383430895 0x5f42cb8a450cf2 0x145410b885113ea)) (q (w 0x1bdc1be8d970642 0x22844338217913e 0x542ee85df08e6 0xd4200ac07f1146) (w 0x54288407f8296 0x32c27f85468297 0x14d42bd8353140a 0x1b5460180850a3e)))))) (q (q (q (q (q (w 0x162c456887d1166 0x22c4004808f115e 0x22b400a815f0012 0x8e6004814b06c6) (w 0x16ac1dc86870139 0x65c11c409d8b62 0x9a60048090832f 0x22ba0cbc239032e)) (q (w 0xa340fd42398bbe 0x135c098823885cb 0x52c0cb8015003e 0x4960af8124832f) (w 0x15bc04a843b1799 0x32ea04ac8791022 0x4c040820900be 0x300c04a817d03ba))) (q (q (w 0x4940e183ad0b16 0x20444e88a302be 0x65c44f8867006e 0x4c445040138296) (w 0x228c00a80130bbe 0x17c0ee4013832e 0x177c63f405f8412 0x17c0be819d1142)) (q (w 0x1274560836b0772 0xdc0cb88a30026 0x5417d80150102 0x562ad80188027) (w 0x62009c3030025 0xf3c149414b8abe 0xfa4150808103be 0x8020cbc26d039e)))) (q (q (q (w 0xcd4105823d0f0e 0x70e0e682a10102 0x1bdc4ba81f31291 0xa4a0e7c6390d2a) (w 0xa8404081f7025e 0xfa431c85130306 0x4c097cc330d0a 0x5bc1f281768307)) (q (w 0x27a472d81c310a6 0x18e434a801f0dee 0x5be0c180130542 0xdb417e84970031) (w 0x1bfc2a88af30cfe 0x15fc00c4177827e 0x60e02386f706ba 0x60a0f9c6951931))) (q (q (w 0x72410542018c72 0x150a0e4c2a1051a 0x4a0b7c01302de 0x6bc05241c38386) (w 0x159c2af89ff052e 0xf5c4f48343056a 0xa8431c86950dee 0x5bc0e188510026)) (q (w 0x7cc1ac8a20814b 0x1a542ac89230f22 0x1bfc09f82a10c72 0x4c0528542827f) (w 0xf640bd86ec814b 0x26d43a8834301da 0x132a0b7c6971d26 0xe4a0bdc2cb0976))))) (q (q (q (q (w 0x13bc276868107b2 0x9ac0ed41c38d2e 0x1a2402e86f30d6a 0x163c2f4862a80bb) (w 0x10dc02e84ec83b7 0x114a02ec1070d2e 0xf0a0d8c2ab0362 0xabc2638e690a3a)) (q (w 0xc06884ab072a 0x3461eb88bc8007 0x7ce05283d7175d 0x8262118beb02d5) (w 0xcac1bc8daf0735 0xc8431a8c488473 0x57c37b8209071a 0xd0c11c86d502f2))) (q (q (w 0x4ec08a884a82f3 0x8b40f94115803e 0x301a104c6d51852 0x5e409d8c291722) (w 0x215a0bcc6d5003e 0x62116c85904e6 0x9cc43642398a4a 0x153442540ab8156)) (q (w 0xabe2a6886c84d7 0xa0dec1070379 0x5fc12a81570f06 0x6dc02281ad03da) (w 0xe7668ab3136a 0x52022c3431701 0x1bdc5f5804706ba 0x95471340158d2e)))) (q (q (q (w 0xd5432b828a82af 0x2ca4642858b0b1a 0x178c001417f836e 0x1d7c10881568007) (w 0x36ba0abc349068a 0x840018157046a 0x178c55981b703da 0x1b5400f83651166)) (q (w 0x1140bc80a50686 0x1b546148b828007 0xd0c00f813b008b 0xdf2001c00302af) (w 0x1a5c09a88bb06b6 0x22b437b80151926 0x22fc052801f01a2 0x22ec13983e0802b))) (q (q (w 0x5e4001801481a3 0xd0c11440038686 0x76442940158006 0x56001801f002a) (w 0xda209ac23d034d 0x18e42e682510bde 0x22ba0bcc49d0dfe 0x130459481ad8106)) (q (w 0x8a46c1862f0c72 0x5405286ff0686 0x8e2001c003003e 0x1bb45d7867f0d7a) (w 0x29434b855102ee 0x562ee82ef0dfe 0x178c00a81790981 0xe6c0394015814a))))))) (q (q (q (q (q (q (w 0xe2c1bc8eb910aa 0x2f9442b41798006 0x8460018eb883db 0x45636a8b870229) (w 0x972114cb8102f2 0x1c211cc691067a 0x2941bc80718dee 0x2e4443742118422)) (q (w 0x27a211ec0a51d26 0x30a434b823d0c72 0x18bc0e3423d8daa 0x2942a6886f04c6) (w 0x159434b823d0402 0x8061b3886e838f 0x8441148003038d 0x4ec75c88ac8453))) (q (q (w 0x8a600480030452 0x4ea022c1150089 0xeaa08ac009038e 0x1a5c37f82430462) (w 0x1bfc4a641c78aa2 0xc114838b02b2 0x4ea118c22904d2 0x24118823d838e)) (q (w 0x9cc0f942298452 0x8c62ee81ce83e7 0x2ac43783610411 0x17942f185dd045a) (w 0x7c09d40ab814a 0x215a055c0ab0413 0x5e405542438472 0xc8418a41798452)))) (q (q (q (w 0x2ebc4ff81e513ea 0x178c001886f0a9a 0x8440bc80a50452 0x1a44183886c83cb) (w 0x179400189ff035e 0x8440bc80a50452 0x9cc157417983ca 0x82412ac0a50bca)) (q (w 0x8a410881e502f2 0x178c1b9885882f3 0x5e41148015014a 0x90c24e858483cb) (w 0x17942ee81e50c72 0x8a400a86ff014a 0x11a419b41e582f2 0x5641c582008413))) (q (q (w 0x178c00184c1129a 0x8a400a80a50dfe 0x8e4457400382f2 0xb8400181770403) (w 0x5e400f801503ca 0x29411485dd0bca 0x1c41cb85108007 0x560228379014a)) (q (w 0xe5c67985350845 0xdc445680090276 0x398a00ac009002a 0xa0c3f784a10dee) (w 0x17742f18baf0156 0xc13a80a5002a 0x60c320833e808b 0x3604055c69706fa))))) (q (q (q (q (w 0x5de2b2816e8277 0x231c5c0837718b5 0x1bdc052800902ee 0x35c209dc13b0a22) (w 0xcfc0428c470a6a 0x241be83211b02 0xc6404641778dee 0x162c31b86570f7e)) (q (w 0x5dc4578c851652 0x4ec45888b3036e 0xde413b827d00e2 0xb8400380030daa) (w 0x23600480a5008a 0x23402281570229 0xdf416480aa811b 0x7ac5d7801f1162))) (q (q (w 0x294022808d0bc6 0xe040c340458006 0x14d400c89090c4a 0x60c131857f0686) (w 0x9d437b804707ae 0x9ea046c6390d2a 0x4ee22e8c5b06f6 0x54022808d0005)) (q (w 0x4ec2a14157814a 0x55c1b28239075e 0x2402285b30006 0x4ee052801505c2) (w 0x4ec08a834307ad 0x1c200ac015008a 0x1140528015060e 0x17bc250829a802b)))) (q (q (q (w 0x16cc118822c80e3 0x214a08ac0a50bca 0x4562ee8115039e 0x4ee2d9820106c9) (w 0x2341a189ff04a9 0x454170813b03e6 0x7a42f28045003e 0x3440528003002a)) (q (w 0x29402280150bca 0x1bfc0f68209002b 0x7c0d680150aa2 0xfec2884045802a) (w 0xdc2022c045014a 0x11600a804503b2 0x23600a801f0479 0x4542608209118d))) (q (q (w 0x23402285e30bca 0x11600a801f014a 0x344a046c1c70029 0x13040bf83a50776) (w 0x3041d784a304a2 0x23445980a70106 0x9d436a828304ee 0x5437f801f0006)) (q (w 0x7c11e8045014a 0x6343f34003802a 0xc5f38850802b 0xc36a8ca5008b) (w 0x30608081c2811b 0xc36a8ca5014a 0x23600188a3011a 0x1d404a82c30721)))))) (q (q (q (q (q (w 0x19642c581850332 0x14540e88d971142 0x2942bb8579086a 0x14d40af80030dee) (w 0x11400188a305f6 0xc44f889d10a2 0x17e410b4045811a 0x22940528c931142)) (q (w 0x4a400c40758006 0x1ffc15b831f0f6e 0x11fc264833f056a 0x1adc37b828700ea) (w 0x23600180451146 0x52015c02b07a9 0xe9419082b9025a 0x1d409888a10f6e))) (q (q (w 0x227c05286f70c4a 0x159c00c84930006 0x228c022808d0abe 0x214430a80158006) (w 0xcac48440458006 0x11400a83d70686 0x11cc00a8543014a 0x178c30a88a2802b)) (q (w 0x11600180a5002a 0x295400c84930711 0x11411c81d704c2 0x1a4431c86950bba) (w 0x22843a983e5067a 0x542f188a30bca 0x219a00ac003014a 0xc34c801506b6)))) (q (q (q (w 0x5443387010602 0x32940b740458006 0x1b542f187010a9a 0xc00a8867014a) (w 0x4a40be851a80eb 0x34fc0a886790362 0x59c00c855f0896 0x3b40a185f9054a)) (q (w 0x324c4da83431142 0x21e4452854d1d26 0xc00a88670e02 0x30bc05281b70bc6) (w 0x1144288075113a 0xc05288a30bc6 0xa945898018808b 0x1c041b38acb0d7a))) (q (q (w 0x11431c801510ce 0x14a400c40038006 0x1165dd8002802b 0x275203ac0e50039) (w 0x3a42046c0370102 0x147c455409587d2 0x183446f80ee814b 0xa438d40d18c22)) (q (w 0x38ac13d87390996 0xe541558033004a 0x4a60b38760822b 0x1a5c0b1810f0911) (w 0x8ac15e82f6825b 0x126400c4131860a 0xff400c413b891a 0x50e385829f05a6))))) (q (q (q (q (w 0x54607681070db5 0xe0a0a1c5530285 0x266c22e415782e2 0x1434445416f91a6) (w 0x212a0bbc22509de 0x145c096417992e2 0x195400c4047808e 0xcbc1938190825b)) (q (w 0x35c53e82cb00d6 0x37c102406b8556 0xb1456c801c82ff 0x1720c1c10102ce) (w 0x15941b989010d02 0x61e025887480bb 0x318a0c8c30310e9 0x34e15580cd01a6))) (q (q (w 0xcac0238b2b11c1 0x50e37e8142808f 0x145a0ccc1b910e9 0x264466816f09d2) (w 0x107c18a416f90be 0x22a406b8c5b119a 0x235443a870d02de 0xf020b7c19910be)) (q (w 0x5bc1848183017e 0xcac0a340bf90ea 0x60e470816f82be 0x192431482970cc1) (w 0x2041d881c50262 0x1a7c2748101006e 0x165c03c814c8333 0x54c0a6c5f90766)))) (q (q (q (w 0x6645d088a901ae 0x1a7c32a8c8d1116 0x404274818310be 0x124c65a889682a7) (w 0x159427980170a12 0x54c04080370d2e 0xeca0c1c8c3017e 0x240400b8509033e)) (q (w 0x35c62d88cd0aca 0x5e34b80471152 0x60c00b805d10bd 0x5e46180bf02a6) (w 0x2504646819f1915 0x24fc34d81010caa 0x32340fb4017802e 0xb8c6fb8ce50d0a))) (q (q (w 0x1760b98016808f 0x5c0a889050285 0x71c470805d10ea 0xf8c1b54017802e) (w 0xfa4023405d890e 0x340c42840478bde 0x5e6958016817f 0xa220a0c36f0281)) (q (w 0xf9c03041438656 0x23840b7818680c3 0x1d606f807482a3 0x5240a28b9f1339) (w 0x145c17989a90b46 0x37c44b81cb00c2 0x22a40998aa1023a 0x23840c3816108a2)))))))) (q (q (q (q (q (q (q (w 0x3fc0408017116e 0x1fca030c15110be 0x217c07f806114f2 0x50a030c08102a2) (w 0x32c06f80e513c6 0x233421e87f30636 0x57c00f88a90132 0x22dc47088d9112a)) (q (w 0x3fc0c38061002e 0x26aa030c15110be 0x361c115888b0626 0x58c4c783db0cf6) (w 0xa1c08786b71892 0x288c3ff40df8dee 0x37c28b863f090e 0xdc04684110dee))) (q (q (w 0x1d4090406180c2 0x1fcc03e81651a4a 0x61c0308df30506 0x37e00f88a880c3) (w 0x18600b88b700c2 0x2602072c0f90409 0x37b408d40f98102 0x5c0b480388243)) (q (w 0xb2a01cc0611186 0xd02030c2c704b6 0xe42f988d702de 0x52644488ce828b) (w 0x10220a8c099118d 0x2644674153884e 0x58e24d801882c3 0xe20c1c16f10b1)))) (q (q (q (w 0x61e01c83bd0e0a 0x234c33b8ad108b9 0x81c0d6c6010d4a 0xe467783410e0a) (w 0xbd46d681608363 0x1c140d68187002e 0x61c01c81b1028a 0x5863828178828b)) (q (w 0x32c03a80430285 0x10f428787df0636 0x2a6c33d82d102be 0x25c4430885b061a) (w 0x61c0b080330e0a 0xc7401c814519de 0x6dc52d41438072 0xe42f988a3017e))) (q (q (w 0x50c43386011266 0x50e01c8cef030e 0xf8401c87110059 0xf842b680170286) (w 0xbd2016c0170286 0x5e0168017003e 0xfe2016c0251459 0x5b443440398d36)) (q (w 0x170402785c28287 0x136c00684ae809f 0x235c02288b0828b 0x214c022886082c3) (w 0x21dc022886882db 0x22b402288c482f3 0x22cc02288dc830f 0x272c11a895e835b))))) (q (q (q (q (w 0xca41cf8d6a8363 0x5629880148387 0x28420a1c1431159 0x22ba016c34b005a) (w 0x214a0e3c8cf008a 0xb5a0e7c86901e6 0x14d464f41d99056 0xd2c50882eb035e)) (q (w 0x7a60be88ee83cb 0x22ca0f5c08b01dd 0xc257408b8116 0x7c006802283db) (w 0xab2011c4df0286 0x178c31981b302ea 0x381431883de8287 0x1d543b38793009e))) (q (q (w 0xfcc44f404f8ebe 0x231426888aa82eb 0x43c04f41b3808a 0x22e437c849d0afa) (w 0x7b426f800d0326 0x22aa04fc0170366 0x7442bc41938006 0x35400e41d18a76)) (q (w 0xf341f78563016e 0x306c26a8529002a 0xccc17f40b78962 0x73434e808107e2) (w 0x24604883e081ab 0xaac01980d31389 0x242012c34b004a 0x115417b40d38fb2)))) (q (q (q (w 0x7ce34f81070686 0x1fbc0f9832b195d 0x21620abc10702ae 0x5c0b08157004a) (w 0x55c0b9886e82af 0x792069c09101a6 0x21540c382a107d2 0x55e00b88bd074e)) (q (w 0x34c0ab804b10d5 0x1b540e080d38122 0x55c09f814482af 0x4fe00b80d307da) (w 0x51608d817f023d 0x4fc26d84d7002d 0x35442940d381a6 0xf3414940d58542))) (q (q (w 0x2041f480b303be 0x35606a80b38542 0x5aa09fc31b0fbd 0x35600b80d509b6) (w 0x82c0ac827513cd 0x20406a81cd1542 0x5bc06940d58542 0x1dba06ac0d50b66)) (q (w 0x2d40e941578542 0x2cc2d980d30656 0x2ce06a8017001a 0x5205ac00d002d) (w 0x21c03a84d31972 0x2cc43484b10d36 0x11b2043c04b016a 0x2c016827504b2)))))) (q (q (q (q (q (w 0x9ec08a817d06ae 0x1dbc0d7889d09c6 0x12bc1a581c313a2 0x204150808b0a06) (w 0x21c00185b301a6 0x2032005c0170556 0x263466280b9096e 0xfa40cb80811976)) (q (w 0x2e043800b0542 0x6bc4fa812913fd 0x8340fd820b02fa 0x2e00580810542) (w 0x73434e80ff07e1 0x2c04082a106be 0x13a4096402d810e 0x2ce4c680878202))) (q (q (w 0x20415080b987d2 0x2c016803901a7 0xde40ea400b8b66 0x1cf401981f0805b) (w 0x12fc434809f0556 0x177c2c584791166 0x5841558099038e 0xb400b800b016a)) (q (w 0x3940a24039816a 0x16444b1409f9542 0x83c6cb83db04f2 0x295c48d83110906) (w 0xcac623834316ca 0x21a434c810f0dee 0x2c01c88530d6e 0x2d404880b51172)))) (q (q (q (w 0x21a2016c0b5005a 0x12c05a802d004a 0x4740e58384805b 0xd0c07f82f30266) (w 0x564040832b070e 0x5c016816b013e 0xb605a802d039e 0x2c01680130959)) (q (w 0x13475f4013802e 0x1361a5853d0073 0x1b6407683b50235 0x13426f81690556) (w 0x135c0b58503002e 0x4c01680170016 0x10d4176404d8096 0x2dec19581370af2))) (q (q (w 0xcc29e8c2502be 0xb4281808b0026 0x3e426f4013802e 0x3cc02680170026) (w 0xe5c44e4013809a 0x2440168013009b 0x12c28140138026 0x1c92009c02d0026)) (q (w 0x1d9c12b8123186a 0x3341c68345045e 0x2374019815f188e 0x9c46b82ab19be) (w 0x5e419589f51396 0x136c0b6800b008a 0x12fc0d980170026 0x13b2013c0170026))))) (q (q (q (q (w 0x4045cf8ca901e2 0x27e009802d8962 0x4c26d8027004a 0xa04065813e816b) (w 0x10c02740cd85d2 0x2e7c05b858b00ea 0xd341a380cd061a 0x281c0af8c47071a)) (q (w 0x34405a88590202 0x12c400584db013e 0x21aa027c0270026 0x160c42a409f89a2) (w 0x4c26d8024816b 0x13c04f80b5016f 0x9c25f801309b6 0x2dc1cb8850804f))) (q (q (w 0x36040b6404f804e 0x11426d804f1156 0x13e00b80270026 0x107401483bb00d5) (w 0x6c429f84cb0cd6 0x35c057851f142e 0x21dc43884db0066 0x219c4258013008a)) (q (w 0x13e00b8027009e 0x4c42a816903b1 0x6aa035c04f016e 0x27e1e881690ac2) (w 0x4c027806b10d6 0x5b46c08178809f 0x5c022804f1156 0x9e00984db004e)))) (q (q (q (w 0x5c0058d8102e9 0x136c0f381a0809f 0x4c0278a7d09a2 0x13e013816f0656) (w 0x25c06b8a070425 0x9c722809910a2 0xb4a035c00b002e 0x28c03588551056)) (q (w 0x391404083b300ba 0x4c0058017009e 0x35c0bd404f804e 0x187c15585dd0a3e) (w 0x33c43785df040e 0xb4a035c0170016 0x64035886b085a 0x33c040805d0766))) (q (q (w 0x4c005804f1096 0x22aa027c027002e 0x5e414e80991b02 0x2c013804f02da) (w 0x5c009804509b6 0x9c0dc8012804f 0x21c2498198804f 0x1a7c00b80450016)) (q (w 0x81a005c013004e 0xcc1958a0700ca 0x61418640138016 0x43400989cb059e) (w 0x32c00584bf0132 0x214427a88668027 0x21440b78866804f 0x212c0148438809f))))))) (q (q (q (q (q (q (w 0x15ec265853f10e2 0x147c527839716fa 0x564009804f0662 0x2c08e80cb023e) (w 0x5b44e381788027 0x47406584db0026 0x1f7a009c101002e 0x5bc1958029831a)) (q (w 0xfa016c02d0016 0x212c339866f08f2 0x147c198886f10e2 0x9c06b83970e32) (w 0x2c26d8033005a 0x7449f807d002e 0xb6009807900de 0x5b40bc82a70fe9))) (q (q (w 0x7449f802d11ae 0x18c03e807900de 0x2c02284db0026 0x4ac62d4013802e) (w 0xc8c45d889f0ec6 0x22f4484826d188a 0xd2c08081af036a 0x70c50887ad14be)) (q (w 0x21540c3886b117e 0x2c26d80330026 0xb62358013802e 0xe5c00589ad0fcd) (w 0xfe083831b02be 0x2c616814d1141 0x32c00b8045072e 0x4c34f8087007e)))) (q (q (q (w 0x57c3fe404f805a 0xfc075803d0806 0x28465b819f0a6a 0x41c027893f07d2) (w 0x10da01fc02d0026 0x1c6452784a50a6a 0xc6c3f0815d01ae 0x25040a6404f820e)) (q (w 0x1c6419884a510da 0x219c043804f0196 0x41c34f8045007e 0xb400b800b0026) (w 0xc6c12587ea805b 0x22f201fc1070016 0x22ec00d81db0286 0xcac20c8c2d01b2))) (q (q (w 0x227c01f80cb06ae 0x1a7c043843108d6 0x136c00982e101de 0xb443580170016) (w 0x2c13b800e8037 0x22ac052805a801f 0x22ac0528212805b 0x8940618018807f)) (q (w 0xb4083869f0962 0x195402288c50656 0x6c00b84db02f2 0xb6009869f020e) (w 0xe1c1c682531999 0x2c01980750086 0x32c26d82e101de 0x57c195803f0656))))) (q (q (q (q (w 0x5e4462802d0196 0x5c02284db0036 0x3c43f40138026 0x6e0058bb30066) (w 0x169a016c24b0015 0x216405880010ce2 0x6c1ab8bb3138a 0x32c1958025003a)) (q (w 0x244408d8ad900aa 0x5a408080330fb2 0x34400983d107b2 0x462000c4db0016) (w 0x4047308169033e 0x1bc200dc553086e 0xc5c0aa8c1908e2 0x80a012ce61029e))) (q (q (w 0x4ec01fc2410126 0x3ac0178025037e 0x924344801b0a56 0x1a7c5448e61086e) (w 0x5a408083d10002 0x5b2000c0130aa6 0xfa021c0170242 0x9401781bf0852)) (q (w 0x924344852b01d6 0x2a2473084370036 0x419580430d3e 0xf4408081690aa6) (w 0x4c00b804509b6 0x3a4c05e8de08003 0x2b644378055003a 0x212c3ec89110236)))) (q (q (q (w 0x4041e8800b0002 0xbe009855302d2 0x4ec53980931491 0x1a240128035037e) (w 0x10dc124852b003a 0x1a7c544801b1cc2 0x4040b48553005e 0x6009800107a2)) (q (w 0x1794258806902a1 0x41400580170bc6 0x414037811d0a56 0x22f40c188d68027) (w 0x7200dc017008a 0x6c012c079127e 0x6c34d80b8805f 0x2c00b85e30bba))) (q (q (w 0x2c00b85e3005e 0x4e000809f0026 0x6e2ee806f1b75 0x2c00b814d175d) (w 0x941f4898c805f 0x114043801b005e 0x434f85dd002e 0x149404340138026)) (q (w 0x21bc00dc58f0d36 0x17942f1801310da 0x12c00580170002 0x411b80168003) (w 0x22bc195845c8027 0x3404c80010016 0x5ac25f8013002e 0x182009c0170002)))))) (q (q (q (q (q (w 0x14f402c85f5000a 0x404580330b2a 0x2c3d682ab002e 0x9604c84e0800b) (w 0xde4045803300ca 0x5ac00080170016 0x4e00980170002 0x297c27181e90981)) (q (w 0x5c00184af0016 0xe82017c001113a 0x135c7498343083e 0x59c38681f50376) (w 0x5c005802f0a06 0x1382017c001113a 0x2c44e802f0662 0x4c000801706e2))) (q (q (w 0xdc400184af000a 0x5c000801307c2 0xd60008090800b 0x8c52f84c10382) (w 0x12bc2b583710016 0x5c0098003000a 0x3cc43440058002 0x404c889c8027)) (q (w 0x32c4e487e88047 0x40028c2d005a 0x8c27080130016 0x4e0008005002e) (w 0x140a011c56b0069 0x141f0839701e6 0x8c0008013097e 0x8e00b800d0027)))) (q (q (q (w 0x4dc01fc2910aed 0xcac0af800f027a 0x14f461288a50066 0x22ac005800107c2) (w 0x4c00480230006 0x1f40a9400f802e 0x127401680a702d2 0x8c38580010bf2)) (q (w 0x32c4e4400f801e 0x40168c2d014e 0x2284011800b000a 0x4c0048023001e) (w 0x3cc1b1400f802e 0x8c0078001000a 0x40124005802e 0x2c00b80050bca))) (q (q (w 0x182009c02f001f 0x1dbc2ca85f5069e 0xcc3d680130a7a 0x178c26b808b0bba) (w 0x3c0f6800b000a 0x4e15580170002 0x2244477813512f1 0x135c0b5801307c2)) (q (w 0x5c00285e30002 0x142f284e10016 0x4e00080170016 0x4c079804d0a05) (w 0x1b42011c001001e 0x91415f86b904de 0xf3c0d38c3b059a 0x243442688ef01b6))))) (q (q (q (q (w 0x3c0ed85e5003e 0x4c2c7823f0d3a 0x2c2f1800109ae 0x4e00285dd002e) (w 0xebc00980230069 0x400285e5001e 0xeda000c0170016 0x153a002c34b036e)) (q (w 0xae4647400b8cb6 0x4047400f8002 0x62406e801c8027 0xcfc15c803d051a) (w 0x291418783750732 0x414c819d0c3e 0x7403b81dc802f 0x962f18cc68047))) (q (q (w 0xa542cb8679010d 0x3d43a08794805b 0x16e41598bf907be 0x27944e882f10c62) (w 0xbe1a581b708b6 0x5dc27880c912ed 0x19e434283cf1782 0x414a859704fe)) (q (w 0xf60c087f2806b 0x128406e89770811 0xa0c03187f5023a 0x1401281ef1bd2) (w 0x10e00085e3036e 0x5840c089031621 0xb40be81a50086 0x264001801b0bf2)))) (q (q (q (w 0xc8401440438002 0x7406e82270636 0x14d40168bb7034a 0x2144080815f149e) (w 0xa600080990086 0x69411d81650079 0x4055803511c2 0xa600b802910be)) (q (w 0x69413a843119e9 0x2741c58c9b0346 0x21428f815f162a 0x12844cf861f067e) (w 0x5941a585f900fa 0x22e442981810fd2 0x15ac00b88b30006 0x1c45b8099113a))) (q (q (w 0xffa014c0010052 0x32201ac001077e 0x32a45db801d024e 0x7bc03183b30032) (w 0x13a4016817d034a 0x6c43785e3036e 0xd413580010a9a 0x4056402d8002)) (q (w 0x21d2016c029005a 0x4014802d0a9a 0x1b4172833e8053 0x23bc522802306ea) (w 0x40ce82210532 0xd63b783f6805b 0xd201ec34b0d42 0xd2c2fc803d0bc6))))))))) (q (q (q (q (q (q (q (w 0xb40f684db02d6 0xd6014809909b6 0xd4014809901bd 0x153400f8866806b) (w 0xd401480010132 0xa42fe868e8053 0xd600f81088053 0xb422d862f02b5)) (q (w 0x219c014889f0326 0xf600080990a9a 0x3c115863d02b5 0x228c00082710e16) (w 0x227c11988a9007a 0x65201ec0290132 0x40f040438002 0x13600080dc808b))) (q (q (w 0x38a027c00101c1 0x407440558002 0x16e00082ba80b3 0xada02ec00104bd) (w 0x40d140618002 0x19600082d480c7 0xb6a034c00105b1 0x44b2406b8002)) (q (w 0x1be00082dc80db 0xbea03ac00105bd 0x419d40778002 0x22e000833e80f3) (w 0x11fa047c0010731 0x428840938002 0x27e00084c8813b 0x11ba050c0010951)))) (q (q (q (w 0x426e40a38002 0x29e0008214814b 0x12f2056c0010a41 0x429b40af8002) (w 0x26e000809a8163 0x142a05ac00106a5 0x420a40b78002 0x2f600085488173)) (q (w 0x312061c001031d 0x405d40c58002 0x32600084668177 0x117a066c0010a95) (w 0x424a40cf8002 0x216000808481ab 0x10ba06bc00107e9 0x407340d98002))) (q (q (w 0x37e000824e81bb 0x89a070c00103f9 0x406340e38002 0x396000819a818f) (w 0xa12039c00100e5 0x413340e78002 0x3ae000822281d3 0xaa2076c0010671)) (q (w 0x403f40ef8002 0x3c6000821a80ff 0xe72079c0010225 0x405540f58002) (w 0x600081bc8157 0x8aa002c0051185 0x99402d804d018a 0x56c19b800f00b7))))) (q (q (q (q (w 0x3e638580c592f2 0x7c0488d2b000a 0xb60168029007a 0x25e40ad805b066d) (w 0xb407c886a80b7 0x7c014804b0122 0x16c462402d807a 0x3c00f80910156)) (q (w 0xb401e80290e9e 0x74026811a805b 0x16e20980a101ee 0xa445e801b07c1) (w 0x3e4041401b805a 0x6e01e801b003e 0x6c42a882b0189 0x6c04c835f0052))) (q (q (w 0xa601a824c8037 0x230a016c1931151 0xc45c4035830e 0xfb401a403d916e) (w 0x2460b4805a8107 0x22c03780630261 0x136c05782ff01ce 0x2ae00d80a18d3e)) (q (w 0x2a6054848f02c5 0x4a014c1ed0051 0x4942aa40af8156 0xac2062c53d026e) (w 0x6c231809f0282 0x1ba007c70b001e 0x3c058806300d2 0x4f4062889f02d2)))) (q (q (q (w 0x229405780730902 0x6c04c80ff002e 0x7c0198099005a 0x26405f400f815e) (w 0x18e00d800f05c2 0x1a9c388845107c1 0x3c34980ab00e6 0x18e05780630036)) (q (w 0x6c6a185930291 0xd8a007c063001e 0x12c43788750bc6 0x6c05d809909b6) (w 0x4a007c00f002e 0x222400d800f0142 0x36c00c400f8036 0x21c33e80a48027))) (q (q (w 0x3c06e8db50202 0x228c0388026802f 0x214445085e5005e 0xfac06c401b801e) (w 0x20401b811d16de 0x40400d8027801e 0x5c454401b802e 0xf3407b401b8036)) (q (w 0x17bc250831b0816 0x102031c0dd00fa 0x3dc04480e5079a 0x16c08e807f02ca) (w 0x3740408037011a 0x60403187e88083 0x1042f2802f1162 0x214c17a889d115e)))))) (q (q (q (q (q (w 0x21ba00dc00f0036 0x5c4344063972e 0x22b200dc01b10ce 0x6e00d889f002e) (w 0x1a605e80a30039 0x7fc3f3816500b5 0x1a7c0008343004e 0x10a013c46b0222)) (q (w 0x6a02cc05901ca 0x38543f44027804e 0xe34018828301fe 0x1e419080410352) (w 0x17406e80d501d2 0x1a2018c00f00e6 0xbcc0e281cb0116 0x1a602e80ef060a))) (q (q (w 0x6c01380311139 0x13c0858074804f 0x1740798059003a 0x11ac45640318d3e) (w 0x9e00d8027113e 0x9c433846b10d1 0x25dc65d401b8036 0x3c04080eb01c6)) (q (w 0x16c0088027806e 0x14fc50282188023 0xc94679857b0716 0xd2c25f8010809f) (w 0x13c59540118036 0xd2c4d2851f02be 0x474032805e809f 0x2040138cb706d6)))) (q (q (q (w 0x15ec29a847b006e 0x40404b815f19e6 0x9e00d84bf0022 0x13c29a8cb7118d) (w 0x1c080800f19e6 0x9c00d80d1005e 0x281427b854e805f 0x33cc240857b0a7e)) (q (w 0x147c0af8b7b027a 0x1c013802f10ae 0x9e007801b01a2 0x2ebc0c080710fd9) (w 0x3c01380110bca 0xfa404080b28023 0x215c72285e50d36 0x3c01385dd0022))) (q (q (w 0x1544bb8b6e8023 0xdc040811d009a 0x1445e4027801e 0x12fc013400580e2) (w 0x141e9402f8202 0x4442a802f0696 0x14743b240058036 0x23c2308c8a8023)) (q (w 0x154072802303f6 0xdc08280fb1782 0x1fca011c081004e 0x40442f818114f6) (w 0x6c25f80231186 0x32c5214005800a 0x8e03d8165022e 0x154265897715bd))))) (q (q (q (q (w 0x14403e80cb009a 0x15cc0ae847b0fc2 0x18a013c51f0aee 0x14d42768cb707b2) (w 0x3c080886d004e 0x212c436802f0bca 0x6c002887510d6 0x15400e4005801e)) (q (w 0x41c040811d009a 0x3f4064402f81e6 0x14d434f80e7196e 0x1460888cf3009b) (w 0x1a7c03a80cf09d9 0x6c028802e80ab 0x1574054405b800a 0x6a40298057048e))) (q (q (w 0x3b4051806f003a 0xa0c19087eb00aa 0xbc1c5838704ea 0x41c00080c90686) (w 0x3c039869f00ba 0x9a029c00500b6 0x21ac083802f009a 0x16002801b00a6)) (q (w 0xa3c48180230fd1 0xc9410c80eb0776 0x14fc1c5857b0642 0x21428f815f188e) (w 0x2694459887d115e 0x8e00788ad0696 0x21f401185e5009d 0x6c43488b3115e)))) (q (q (q (w 0x3c00288ad116e 0x22c06b80448047 0xc1417981c50396 0x9e07f805d01de) (w 0x21429f8c9b0015 0x9c2f284810022 0x2df445988af10fa 0x214c00788ad00e6)) (q (w 0x1443488b70046 0x34ac002c04b0036 0x6e0db85888017 0x16002800b0211) (w 0x136c281834b0071 0x2e02080050a7a 0x22c11580610171 0x20415081c900fe))) (q (q (w 0x14005800d11aa 0x228c1a581568047 0x8c00284db0a06 0x2e002801f0016) (w 0x31fc606818b0c39 0xf6420283b90186 0x1d343ab87b5043a 0x2043cd877108f6)) (q (w 0x49421a8579006e 0x14f42ef858b03a2 0x5ac1d6807303d6 0x78a011c00f09b6) (w 0x36417c804301ca 0x135c06381cd0d3a 0x8dc006805d0046 0x7c01984db02d6))))))) (q (q (q (q (q (q (w 0x3d408180688047 0x7c01188a910be 0x2e1e3800b000a 0x75c078821f0351) (w 0x121c011c93901c2 0xb4400a860b07ca 0x3c33d867d09a6 0x12cc1e28012804f)) (q (w 0x4e03584d90d0a 0x121c3438cc30045 0x5430583e501b6 0x17bc00780270026) (w 0xcb401f401391aa 0x308c0a386330c62 0x57c1a585e10036 0xb8446688d90026))) (q (q (w 0x7c036853d001e 0x39e2009c005001a 0x35403c81a91712 0x4c42f805d00e6) (w 0xcc006887500da 0x1400f800b0a7a 0x12040624013801e 0x229443c815f027a)) (q (w 0x4c005801f10ce 0x2dc355400b800a 0x91416881a88027 0x1aac05380130cf6) (w 0x4e300800f01ba 0x2e02589550015 0x1600583ed0009 0x2b408f8ad906fd)))) (q (q (q (w 0x72005c1690202 0x244002401b9592 0x233c0208002800b 0x76002800f119a) (w 0x2d408785670295 0x1400b80dd1172 0x39406682d08047 0x2d40878410804f)) (q (w 0xb9a019c00511c2 0x1b4040811d004e 0x1b40194027897e 0x8e25f8023001a) (w 0x13fc06580810239 0x33cc0088c030a8e 0x2c080808302be 0x162c00381ad0bbe))) (q (q (w 0x74016801f0052 0x2382003c0050046 0xb40148007013a 0x26a003c0050046) (w 0x1ffc00a80190abe 0x2e08786f70126 0xf2a00ac0410059 0x16403c88b905fe)) (q (w 0x1402e803101ba 0x64017803c8033 0xa8c03a4019800a 0x12fc06e80d501fe) (w 0xa74004401d800a 0x6400e802d0006 0x1400780070b66 0x6403b88e08033))))) (q (q (q (q (w 0x34a003c005000e 0x22e400388d70d36 0x340164019800a 0x6600c801f000a) (w 0x6600c800b0005 0x2384003812f11a9 0x7600c8005116e 0xa2011c019004d)) (q (w 0x7401182c109b6 0x1e0028019000e 0x1425f803b014d 0x22ac6d280288033) (w 0x14003830b0032 0x21da003c0070746 0x6600280070096 0x64200ac0050029))) (q (q (w 0x5425f8003000e 0xe8c43b40158032 0x12c0028007002a 0x3400b88b8800f) (w 0x14003801311c2 0x2c006c0051156 0x1418e802c8017 0xaa005c00d0016)) (q (w 0x1e543c9873100ce 0x3214010804907be 0x941aa8ab3172e 0x1c0e381ad036e) (w 0x2a006c00f000a 0x2540b04013897e 0xa0c5bc800d0772 0x11ec22c81f90eea)))) (q (q (q (w 0x2c542bd80110f46 0x2428f8cf302be 0x1c00580050bca 0x240b6889911ba) (w 0x1c00288cf0bca 0x2c028800f0016 0xf443b8035000e 0x238446785e50012)) (q (w 0x1c00280130016 0x4e45cb400d801e 0x1446787d911ae 0x5b401e800f000e) (w 0x233c47085e50012 0x2c0078007000a 0x2b400d40118026 0x351c3fa817101be))) (q (q (w 0x41c00080c90686 0x21dc00880730d3e 0x233c2f28009007a 0x1c002800d11c2) (w 0x6007800b0026 0x11c46a85650181 0x1c000800310be 0x400188b70026)) (q (w 0x11c46a40098026 0x233445b80090bc2 0x4c00380010006 0x7c0054003801e) (w 0x403b8003000f 0x22e2001cd2b0003 0xc740028003000e 0x4b0002)))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h108 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,(R (R u100 Z1865 100) u108 108),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4085,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1196,(R (R Z2032 u36 36) u56 56),(R u121 Z2940 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u21 Z1452 21),(R u37 Z2290 37),(R u120 Z3299 120)⟩,⟨Z896,Z1620,(R Z2484 u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1226 120),(R u120 (R u100 Z2056 100) 120),Z3050⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1500,(R u14 Z2344 14),Z3322⟩,⟨Z926,Z1656,(R (R Z2565 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2135,(R u121 Z3150 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1547 u78 78),Z2394,Z3430⟩,⟨Z959,(R Z1734 u36 36),(R (R Z2615 u59 59) u179 179),Z3822⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u120 Z2908 120)⟩,⟨⟨Z495,Z4166,Z495,Z495⟩,Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z797,Z1586,Z2425,Z3519⟩,⟨Z990,(R Z1788 u36 36),Z2651,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4001,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),(R (R u100 Z1869 100) u108 108),Z2700⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4089,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1213,(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨(R u79 Z551 79),(R u21 Z1462 21),(R u101 Z2310 101),(R u126 Z3303 126)⟩,⟨Z901,(R (R Z1630 u64 64) u160 160),Z2488,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,Z1235,(R u57 Z2070 57),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨(R u79 Z660 79),Z1511,(R u126 Z2361 126),Z3327⟩,⟨(R Z932 u81 81),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2858⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u126 Z3204 126)⟩,⟨(R u79 Z760 79),Z1558,Z2409,Z3488⟩,⟨Z969,(R u100 Z1751 100),(R (R Z2620 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4069,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨Z505,Z1358,Z2214,Z3258⟩,⟨(R u79 (R u76 Z810 76) 79),(R u79 Z1591 79),Z2429,Z3525⟩,⟨Z996,(R u100 Z1799 100),(R u100 Z2676 100),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1045 21),(R u37 Z1876 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1217 120),(R u100 Z2048 100),(R u121 Z3028 121)⟩,⟨(R u79 Z557 79),(R u85 Z1478 85),(R u101 Z2322 101),(R u120 Z3307 120)⟩,⟨Z906,Z1635,(R Z2537 u81 81),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z1905,Z2823⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,(R u57 Z1248 57),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u14 Z676 14),(R Z1522 u62 62),(R u126 Z2372 126),Z3359⟩,⟨Z941,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u120 Z2892 120)⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,Z1319,(R (R Z2164 u108 108) u122 122),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R u79 Z773 79),Z1571,Z2414,Z3496⟩,⟨Z979,Z1755,Z2641,Z3868⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4073,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨Z532,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3262⟩,⟨(R u76 Z821 76),Z1597,Z2444,Z3557⟩,⟨(R (R Z1014 u28 28) u148 148),Z1809,(R u120 Z2680 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z346 79),Z4101,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1221 120),Z2052,(R u121 Z3038 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R u85 Z1488 85),(R u14 Z2333 14),Z3318⟩,⟨Z922,Z1647,Z2557,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨⟨(R Z429 u137 137),Z4132,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u14 Z684 14),Z1537,Z2385,Z3424⟩,⟨Z946,Z1712,Z2606,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u120 Z2904 120)⟩,⟨⟨Z479,Z4156,Z479,Z479⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),Z3226⟩,⟨Z777,(R u79 Z1582 79),(R u79 Z2418 79),Z3503⟩,⟨(R Z984 u81 81),Z1765,Z2645,Z3898⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4081,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1188,Z2009,(R u121 Z2936 121)⟩,⟨(R u76 Z541 76),(R Z1391 u92 92),(R u37 Z2278 37),(R u126 Z3293 126)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨Z1019,(R u100 Z1847 100),(R u120 (R u100 Z2685 100) 120),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3995,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),(R (R u100 Z1866 100) u108 108),(R u120 Z2691 120)⟩,⟨⟨(R u14 Z261 14),Z4086,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1199,(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨(R u76 Z546 76),(R u21 Z1456 21),(R u37 Z2296 37),Z3300⟩,⟨Z897,(R (R Z1627 u28 28) u160 160),Z2485,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨(R Z376 u136 136),Z4117,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1227 120),(R u120 Z2057 120),Z3052⟩,⟨Z618,Z1501,(R u14 Z2347 14),Z3323⟩,⟨Z927,(R Z1657 u92 92),(R (R Z2566 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1294,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 Z3193 126)⟩,⟨(R (R u14 Z695 14) u142 142),Z1553,Z2399,Z3445⟩,⟨Z962,(R Z1735 u36 36),(R (R Z2616 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u120 Z2909 120)⟩,⟨(R u76 Z499 76),Z1352,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z802 u12 12) u15 15),(R u79 Z1587 79),(R u79 Z2426 79),Z3521⟩,⟨Z992,(R u100 Z1796 100),Z2656,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4003,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1040 u92 92),(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4090,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1214,(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z554,(R u21 Z1467 21),(R u101 Z2311 101),(R u126 (R u120 Z3304 120) 126)⟩,⟨Z902,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R u126 Z2796 126)⟩,⟨⟨Z403,Z4123,Z403,Z403⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1512 14),Z2366,Z3328⟩,⟨(R Z933 u81 81),(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R Z3205 u122 122) 126)⟩,⟨(R u79 Z767 79),Z1560,Z2411,Z3489⟩,⟨Z970,(R u100 Z1752 100),Z2627,Z3865⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4070,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨(R Z510 u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2217 u108 108),Z3259⟩,⟨(R u79 Z811 79),Z1592,Z2435,Z3545⟩,⟨Z1002,(R u100 Z1800 100),Z2677,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4094,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2049 100) 120),(R u121 Z3029 121)⟩,⟨Z558,(R u85 Z1481 85),Z2325,(R u120 Z3308 120)⟩,⟨Z908,Z1641,Z2541,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u37 Z1906 37),Z2824⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R u14 Z678 14),Z1527,(R Z2377 u78 78),Z3384⟩,⟨Z943,(R u101 (R u65 Z1698 65) 101),Z2594,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z1957,(R u120 Z2895 120)⟩,⟨⟨(R u14 Z476 14),Z4149,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1322,(R (R Z2166 u108 108) u122 122),(R u126 (R Z3210 u122 122) 126)⟩,⟨(R u79 Z774 79),(R Z1577 u15 15),(R u79 Z2415 79),Z3498⟩,⟨Z980,Z1757,Z2642,Z3870⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4074,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1180,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1388 u92 92),(R Z2221 u108 108),Z3263⟩,⟨(R u76 Z822 76),(R u79 Z1598 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3559⟩,⟨(R (R Z1015 u28 28) u148 148),Z1811,(R u100 Z2681 100),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1057 21),(R u37 Z1885 37),Z2753⟩,⟨⟨(R Z349 u69 69),Z4102,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1222,(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u85 Z1490 85),(R u14 Z2336 14),Z3319⟩,⟨Z923,(R Z1653 u92 92),Z2560,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1102 u150 150),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u14 Z687 14),(R u126 Z1539 126),Z2387,Z3425⟩,⟨Z954,Z1729,Z2607,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u37 Z1961 37),(R u120 Z2905 120)⟩,⟨⟨(R Z483 u12 12),Z4157,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1338 u92 92) u122 122),Z2170,Z3227⟩,⟨(R u14 Z791 14),Z1583,Z2420,Z3505⟩,⟨(R Z985 u81 81),Z1782,Z2646,Z3900⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4082,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1190,Z2011,(R u121 Z2937 121)⟩,⟨(R u76 Z542 76),(R Z1392 u92 92),(R u37 Z2281 37),(R u126 Z3294 126)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z1021,(R u100 Z1848 100),(R u120 Z2686 120),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1037 u92 92),(R u100 Z1867 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z285,Z4087,Z285,Z285⟩,(R Z1205 u56 56),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨(R u76 Z547 76),(R u21 Z1458 21),(R Z2299 u173 173),(R u126 (R u120 Z3301 120) 126)⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2486 u108 108),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R Z377 u136 136),Z4118,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1228 120),Z2064,(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1503 14),Z2356,Z3325⟩,⟨Z929,(R Z1658 u92 92),(R (R Z2567 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u101 Z1934 101),Z2849⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1305,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3198 126)⟩,⟨(R u79 Z753 79),Z1554,(R Z2406 u15 15),Z3446⟩,⟨Z967,(R u100 Z1749 100),(R (R Z2618 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨Z147,Z4066,Z147,Z147⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u120 Z2910 120)⟩,⟨(R u76 Z500 76),Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1588,(R u79 Z2427 79),Z3522⟩,⟨Z993,(R u100 Z1797 100),Z2662,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4005,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4091,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1215 120),Z2046,(R u121 Z3026 121)⟩,⟨(R u79 Z555 79),(R Z1470 u157 157),(R u101 Z2317 101),(R u126 (R u120 Z3305 120) 126)⟩,⟨Z903,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2511,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1901 101),(R u126 Z2797 126)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨(R u14 Z672 14),(R u14 Z1514 14),(R u126 Z2367 126),Z3351⟩,⟨(R Z934 u81 81),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨⟨(R u14 Z465 14),Z4145,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1313 u58 58) u154 154),Z2152,(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u79 Z771 79),Z1562,(R u79 Z2412 79),Z3491⟩,⟨Z971,(R u100 Z1753 100),Z2630,Z3866⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4071,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2218 u108 108),Z3260⟩,⟨(R u79 Z813 79),(R u79 Z1595 79),Z2437,Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1801 100),(R u120 Z2678 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z343 79),Z4097,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1219,(R u100 Z2050 100),(R u121 Z3036 121)⟩,⟨(R u76 Z602 76),(R u85 Z1482 85),Z2329,(R u120 Z3310 120)⟩,⟨Z920,Z1642,Z2548,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1256,(R u121 Z2100 121),(R Z3129 u62 62)⟩,⟨(R u14 Z681 14),(R u126 Z1530 126),Z2382,Z3385⟩,⟨Z944,(R u101 (R u65 Z1703 65) 101),Z2600,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z1958,(R u120 Z2901 120)⟩,⟨⟨(R u14 Z477 14),Z4151,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1331,(R (R Z2167 u108 108) u122 122),Z3211⟩,⟨(R u79 Z775 79),(R Z1579 u15 15),Z2416,Z3500⟩,⟨Z982,Z1758,Z2643,Z3871⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4076,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1182,(R u101 Z1999 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1389 u92 92),Z2222,(R u126 Z3291 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1599 79),(R (R Z2457 u44 44) u176 176),Z3560⟩,⟨Z1016,Z1817,(R u100 Z2683 100),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4021,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,(R u120 Z1223 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z3040 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u85 Z1493 85),Z2340,Z3320⟩,⟨Z924,(R Z1654 u92 92),(R (R Z2562 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),Z2112,(R u121 Z3143 121)⟩,⟨(R u14 Z689 14),(R u126 Z1541 126),Z2388,Z3427⟩,⟨Z956,Z1730,Z2610,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z488 76),Z4160,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1339 u122 122),Z2188,Z3231⟩,⟨(R u14 Z792 14),Z1584,(R u79 Z2421 79),Z3506⟩,⟨(R Z988 u81 81),Z1785,Z2647,Z3901⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4083,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1193,Z2020,(R u121 Z2938 121)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1393,(R u37 Z2284 37),(R u120 Z3295 120)⟩,⟨Z883,Z1609,(R Z2482 u108 108),Z3609⟩,⟨Z1022,(R u100 Z1854 100),(R u100 Z2687 100),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3999,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,(R (R u100 Z1868 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨Z286,Z4088,Z286,Z286⟩,(R Z1206 u56 56),(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121)⟩,⟨(R u76 Z548 76),(R u21 Z1461 21),(R u101 Z2304 101),(R u126 Z3302 126)⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,Z1229,(R u57 Z2067 57),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u79 Z657 79),(R u14 Z1506 14),(R u126 Z2358 126),Z3326⟩,⟨(R Z930 u81 81),Z1659,Z2583,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2850⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 Z3200 126)⟩,⟨(R u79 Z754 79),Z1557,(R Z2408 u15 15),Z3470⟩,⟨Z968,(R u100 Z1750 100),(R (R Z2619 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4068,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u120 Z2911 120)⟩,⟨(R u76 Z501 76),Z1355,Z2211,Z3257⟩,⟨(R u79 (R u76 Z809 76) 79),(R u79 Z1589 79),(R u79 Z2428 79),Z3524⟩,⟨Z995,(R u100 Z1798 100),(R u120 Z2674 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1216,(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),(R u101 Z2320 101),(R u126 Z3306 126)⟩,⟨Z904,Z1634,(R u121 Z2516 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,(R u57 Z1245 57),(R u57 Z2080 57),Z3105⟩,⟨(R u14 Z674 14),(R u14 Z1517 14),(R u126 Z2369 126),Z3352⟩,⟨Z936,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨(R u14 Z466 14),Z4147,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2161,(R u126 (R Z3207 u122 122) 126)⟩,⟨(R u79 Z772 79),Z1566,Z2413,Z3495⟩,⟨Z972,(R u100 Z1754 100),Z2633,Z3867⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4072,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3261⟩,⟨(R u76 Z820 76),(R u79 Z1596 79),Z2439,Z3550⟩,⟨(R (R Z1013 u28 28) u148 148),Z1808,(R u120 (R u100 Z2679 100) 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z344 79),Z4098,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u85 Z1487 85),Z2330,Z3317⟩,⟨Z921,Z1646,Z2551,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u14 Z683 14),(R u126 Z1533 126),Z2383,Z3412⟩,⟨Z945,(R u101 (R u65 Z1704 65) 101),Z2604,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u120 Z2903 120)⟩,⟨⟨(R u14 Z478 14),Z4153,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1336 u92 92) u122 122),(R Z2168 u122 122),Z3225⟩,⟨(R u79 Z776 79),Z1580,(R u79 Z2417 79),Z3501⟩,⟨(R Z983 u81 81),Z1763,Z2644,Z3872⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4078,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1187,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1390 u92 92),Z2276,(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1601,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3603⟩,⟨Z1018,(R u100 Z1845 100),(R u120 Z2684 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z370,Z4115,Z370,Z370⟩,(R u120 Z1224 120),(R u100 Z2055 100),(R u121 Z3041 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1496,(R u14 Z2342 14),Z3321⟩,⟨Z925,(R Z1655 u92 92),(R (R Z2563 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),Z2117,(R u121 Z3144 121)⟩,⟨(R u14 Z690 14),(R u126 Z1544 126),Z2390,Z3428⟩,⟨Z957,Z1732,Z2613,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1145 21),(R u37 Z1970 37),(R u120 Z2907 120)⟩,⟨⟨(R u76 Z489 76),Z4161,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z793 14),(R u79 Z1585 79),(R u79 Z2424 79),Z3517⟩,⟨Z989,(R Z1787 u36 36),Z2649,Z3902⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4084,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1194,Z2026,(R u121 Z2939 121)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u21 Z1449 21),(R u37 Z2287 37),(R u120 Z3298 120)⟩,⟨Z894,Z1614,(R Z2483 u108 108),Z3612⟩,⟨Z1027,(R u100 Z1857 100),(R u100 Z2689 100),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
