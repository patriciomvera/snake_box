import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2703892 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953460911) (lf 16980484269) (lf 2064619)) (node (lf 10403094675) (lf 8523358271) (lf 3227943) (lf 10403094675)) (node (lf 119857237680274) (lf 1925339) (lf 98965710602256) (lf 119857237680274)) (node (lf 26940786647049) (lf 6241820749) (lf 12080144436) (lf 26940786647049))) (node (node (lf 2483200005) (lf 32988905898004) (lf 1153051262549885104) (lf 2483200005)) (node (lf 83417800140907063963435012) (lf 106115691421873) (lf 3277117) (lf 83417800140907063963435012)) (node (lf 270353) (lf 5302181903) (lf 10201382936) (lf 270353)) (node (lf 483363) (lf 1040479) (lf 12885778496) (lf 483363))) (node (node (lf 4765048839) (lf 8254873627) (lf 139104060407996) (lf 4765048839)) (node (lf 117108525670533) (lf 55531042086981) (lf 3260747) (lf 117108525670533)) (node (lf 319523) (lf 5704933395) (lf 15771861020) (lf 319523)) (node (lf 15906250925) (lf 468429893160960036) (lf 2064579) (lf 15906250925))) (node (node (lf 92919001325701) (lf 139100906021045) (lf 3350935) (lf 92919001325701)) (node (lf 18143619768341) (lf 14564335813) (lf 3195245) (lf 18143619768341)) (node (lf 125905424130181) (lf 51682885648454) (lf 2064419) (lf 125905424130181)) (node (lf 12819243183) (lf 1908965) (lf 2064470) (lf 12819243183)))) (node (node (node (lf 9518817198302440767492) (lf 11879686289) (lf 69826438291503) (lf 1032312)) (node (lf 29138736029715) (lf 12953575599) (lf 3244331) (lf 29138736029715)) (node (lf 3394471143134332141580) (lf 7315529805) (lf 125353990062096) (lf 3394471143134332141580)) (node (lf 468400752277356552) (lf 139103053766869) (lf 12080431156) (lf 468400752277356552))) (node (node (lf 11074084997) (lf 12148048020) (lf 811091) (lf 11074084997)) (node (lf 99516071190675) (lf 869299194305052832) (lf 3178821) (lf 99516071190675)) (node (lf 4362346525) (lf 13893165199) (lf 16912678936) (lf 4362346525)) (node (lf 1532077) (lf 8523604055) (lf 12885934144) (lf 1532077))) (node (node (lf 1122313) (lf 35738222026805) (lf 69827176415294) (lf 1122313)) (node (lf 1237015) (lf 11953940561512599404548) (lf 3211601) (lf 1237015)) (node (lf 29140078370853) (lf 51132995625029) (lf 11274616867) (lf 29140078370853)) (node (lf 15906349229) (lf 127558718357668) (lf 125358553464916) (lf 15906349229))) (node (node (lf 11342585993) (lf 139101174472885) (lf 3326217) (lf 11342585993)) (node (lf 17593863946248) (lf 1044949476048404616) (lf 3244399) (lf 17593863946248)) (node (lf 1026919682631049348) (lf 14564368537) (lf 11274838056) (lf 1026919682631049348)) (node (lf 8781505959783715618958) (lf 1925227) (lf 15772450916) (lf 8781505959783715618958)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 17248919785) (lf 1204359)) (node (lf 29139004497941) (lf 35738356260897) (lf 3211569) (lf 29139004497941)) (node (lf 1318945) (lf 6241755149) (lf 10200834072) (lf 1318945)) (node (lf 1044931881915957384) (lf 139103053717661) (lf 16912908340) (lf 1044931881915957384))) (node (node (lf 13221666949) (lf 1368215) (lf 8523833435) (lf 13221666949)) (node (lf 117110136283283) (lf 1153027620096835744) (lf 3342661) (lf 117110136283283)) (node (lf 4362346513) (lf 1513254010252525584) (lf 98966515908636) (lf 4362346513)) (node (lf 128655344124076) (lf 6308888608) (lf 1597526) (lf 128655344124076))) (node (node (lf 22541666164741) (lf 35738221912093) (lf 3162371) (lf 22541666164741)) (node (lf 5838675991) (lf 15369543813) (lf 3178845) (lf 5838675991)) (node (lf 55528088969221) (lf 46734747664404) (lf 1597475) (lf 55528088969221)) (node (lf 3288719375) (lf 495453140528414790) (lf 14228062292) (lf 3288719375))) (node (node (lf 9961593105863934074886) (lf 139100905971885) (lf 3277077) (lf 9961593105863934074886)) (node (lf 720660063086346376) (lf 647245) (lf 3252619) (lf 720660063086346376)) (node (lf 10846892702916925472774) (lf 8255152219) (lf 125355600674856) (lf 10846892702916925472774)) (node (lf 35737416622097) (lf 1007723) (lf 876646) (lf 35737416622097)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 1153052362330144944) (lf 1089541)) (node (lf 46732801155093) (lf 35738289143840) (lf 3309875) (lf 46732801155093)) (node (lf 270365) (lf 6376005711) (lf 13087473688) (lf 270365)) (node (lf 483373) (lf 6376054863) (lf 116561118134336) (lf 483373))) (node (node (lf 4764803079) (lf 8254890043) (lf 141304224653501) (lf 4764803079)) (node (lf 99516071190661) (lf 811075) (lf 3342663) (lf 99516071190661)) (node (lf 106113677861009) (lf 14027432081) (lf 10469687324) (lf 106113677861009)) (node (lf 7315234853) (lf 1876069) (lf 1925187) (lf 7315234853))) (node (node (lf 92919001325703) (lf 11658617006051033448476) (lf 3252619) (lf 92919001325703)) (node (lf 10268893331) (lf 56630687883271) (lf 3318163) (lf 10268893331)) (node (lf 88253503491431971867082756) (lf 120960776315028) (lf 835619) (lf 88253503491431971867082756)) (node (lf 7449468967) (lf 66527500755045) (lf 835670) (lf 7449468967))) (node (node (lf 7674566190327676371080) (lf 4362592315) (lf 3326235) (lf 7674566190327676371080)) (node (lf 972865490711134344) (lf 1925325) (lf 3309947) (lf 972865490711134344)) (node (lf 11745419399) (lf 1810525) (lf 11275272232) (lf 11745419399)) (node (lf 35737416572945) (lf 1639370194860933196) (lf 1032294) (lf 35737416572945))))) (node (node (node (node (lf 286725) (lf 106114751766697) (lf 9298226494919463764140) (lf 1032299)) (node (lf 84672462880915) (lf 8523341883) (lf 3309863) (lf 84672462880915)) (node (lf 119859250954395) (lf 1053962173398220994) (lf 105562780467216) (lf 119859250954395)) (node (lf 468400752277372964) (lf 6241820701) (lf 116560312827956) (lf 468400752277372964))) (node (node (lf 4630683653) (lf 103915996881045) (lf 1007715) (lf 4630683653)) (node (lf 83418980732527781374738436) (lf 106115691421857) (lf 3309885) (lf 83418980732527781374738436)) (node (lf 532513) (lf 7449862223) (lf 10201423896) (lf 532513)) (node (lf 876603) (lf 69825364451415) (lf 15772155968) (lf 876603))) (node (node (lf 10134560903) (lf 12819341499) (lf 1153060608667254972) (lf 10134560903)) (node (lf 117110136348821) (lf 46734412128261) (lf 3293515) (lf 117110136348821)) (node (lf 417827) (lf 6107619411) (lf 10469965852) (lf 417827)) (node (lf 12684992677) (lf 486445941139210276) (lf 1032259) (lf 12684992677))) (node (node (lf 10268778629) (lf 139100906021021) (lf 3178761) (lf 10268778629)) (node (lf 18143619768329) (lf 14027366537) (lf 3309933) (lf 18143619768329)) (node (lf 125906229436549) (lf 51682885648406) (lf 1032227) (lf 125906229436549)) (node (lf 16040452263) (lf 15638241449) (lf 1032278) (lf 16040452263)))) (node (node (node (lf 1106053) (lf 12953460905) (lf 13503516619794991923246) (lf 2064510)) (node (lf 46730922074131) (lf 105565935583406) (lf 3260715) (lf 46730922074131)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 15771762704) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 121510733455517) (lf 12080472116) (lf 792726454291169416))) (node (node (lf 13221568645) (lf 103366241058964) (lf 811059) (lf 13221568645)) (node (lf 117108257235091) (lf 1153027620231151792) (lf 3227973) (lf 117108257235091)) (node (lf 35736342700049) (lf 1712209) (lf 10201579544) (lf 35736342700049)) (node (lf 1925293) (lf 6308986960) (lf 14227767363) (lf 1925293))) (node (node (lf 13745036271623) (lf 35738222026781) (lf 69826371108926) (lf 13745036271623)) (node (lf 1677910035) (lf 14295867589) (lf 3244369) (lf 1677910035)) (node (lf 55528357437477) (lf 51132995510293) (lf 12080021539) (lf 55528357437477)) (node (lf 1433647) (lf 1062977070777794724) (lf 14227914836) (lf 1433647))) (node (node (lf 11342651529) (lf 106115557073053) (lf 3293455) (lf 11342651529)) (node (lf 17593863929864) (lf 1044953874094915720) (lf 3285391) (lf 17593863929864)) (node (lf 1368103) (lf 14564360344) (lf 13087604776) (lf 1368103)) (node (lf 1450033) (lf 893035) (lf 15301804132) (lf 1450033)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 17248919761) (lf 1597575)) (node (lf 46731190542357) (lf 35738356162593) (lf 3244337) (lf 46731190542357)) (node (lf 2214830105) (lf 14832738501) (lf 92369177608216) (lf 2214830105)) (node (lf 1044931881915941000) (lf 6376087639) (lf 12080627764) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 12752044182) (lf 8523833403) (lf 13221798021)) (node (lf 86321931657349) (lf 565315) (lf 3211591) (lf 86321931657349)) (node (lf 88521223381137) (lf 1712335) (lf 105563585773596) (lf 88521223381137)) (node (lf 4094042157) (lf 6174670880) (lf 15301640259) (lf 4094042157))) (node (node (lf 22541666230281) (lf 33538661785629) (lf 3187075) (lf 22541666230281)) (node (lf 47830433718279) (lf 8412670172895966150788) (lf 3277149) (lf 47830433718279)) (node (lf 55528894341157) (lf 50583239688212) (lf 14227767331) (lf 55528894341157)) (node (lf 7449485359) (lf 495453140528414758) (lf 16913170516) (lf 7449485359))) (node (node (lf 44533509398543) (lf 139100905971869) (lf 3326229) (lf 44533509398543)) (node (lf 7969714099905612644488) (lf 745551) (lf 3187075) (lf 7969714099905612644488)) (node (lf 10847144907794593103878) (lf 6241869851) (lf 11275124776) (lf 10847144907794593103878)) (node (lf 35737416605737) (lf 1941739) (lf 1925222) (lf 35737416605737)))) (node (node (node (lf 1409359877) (lf 32988906012708) (lf 1071986469257216176) (lf 1409359877)) (node (lf 29139004465157) (lf 292768064666468384) (lf 3178813) (lf 29139004465157)) (node (lf 4362346521) (lf 7449747535) (lf 116558433779736) (lf 4362346521)) (node (lf 876589) (lf 8523604055) (lf 12885606464) (lf 876589))) (node (node (lf 2617368583) (lf 4228341811) (lf 140754468831452) (lf 2617368583)) (node (lf 117108257235077) (lf 1614019) (lf 3162443) (lf 117108257235077)) (node (lf 88521156264080) (lf 1712273) (lf 125354795368476) (lf 88521156264080)) (node (lf 7315365933) (lf 55531981545509) (lf 983107) (lf 7315365933))) (node (node (lf 10268778631) (lf 106115557187765) (lf 3260675) (lf 10268778631)) (node (lf 10268893319) (lf 12027736546106338197510) (lf 3162467) (lf 10268893319)) (node (lf 99517413531813) (lf 118761551593620) (lf 876579) (lf 99517413531813)) (node (lf 7449600047) (lf 57731273498665) (lf 876630) (lf 7449600047))) (node (node (lf 1543675923) (lf 69823350956091) (lf 3227941) (lf 1543675923)) (node (lf 972865490711117960) (lf 1695939) (lf 3342715) (lf 972865490711117960)) (node (lf 95668787273862) (lf 6241869909) (lf 16912810024) (lf 95668787273862)) (node (lf 11215908654132681342992) (lf 1639370194860736556) (lf 983147) (lf 11215908654132681342992))))) (node (node (node (node (lf 286727) (lf 11879686313) (lf 1957999) (lf 1925246)) (node (lf 1220629) (lf 8523341871) (lf 3326247) (lf 1220629)) (node (lf 33537319477269) (lf 5436448837) (lf 13087408144) (lf 33537319477269)) (node (lf 468396903785332744) (lf 6241755165) (lf 12080300084) (lf 468396903785332744))) (node (node (lf 4630814725) (lf 12617949348) (lf 1007699) (lf 4630814725)) (node (lf 83418980840616371454885892) (lf 106115691323553) (lf 3326269) (lf 83418980840616371454885892)) (node (lf 2214830105) (lf 14027448519) (lf 15771828248) (lf 2214830105)) (node (lf 10994736881380318609442) (lf 6376087639) (lf 12885884992) (lf 10994736881380318609442))) (node (node (lf 10134610055) (lf 104466222637210) (lf 69827176546398) (lf 10134610055)) (node (lf 117110136283269) (lf 55531042021381) (lf 3342667) (lf 117110136283269)) (node (lf 811043) (lf 5839151123) (lf 16912711708) (lf 811043)) (node (lf 11611185293) (lf 129757943210180) (lf 1597566) (lf 11611185293))) (node (node (lf 92919001391241) (lf 106115557138605) (lf 3211529) (lf 92919001391241)) (node (lf 144128933447761928) (lf 1044953874766020804) (lf 3342701) (lf 144128933447761928)) (node (lf 810742502202318980) (lf 47834259308566) (lf 98967321215016) (lf 810742502202318980)) (node (lf 12819226767) (lf 15638241449) (lf 15301656676) (lf 12819226767)))) (node (node (node (lf 1204357) (lf 11879653521) (lf 13503584176538449985582) (lf 1204357)) (node (lf 46732801122323) (lf 1581121) (lf 3309867) (lf 46732801122323)) (node (lf 4228128791) (lf 7315497029) (lf 16912613392) (lf 4228128791)) (node (lf 1044931881915957412) (lf 139103053717709) (lf 15772057652) (lf 1044931881915957412))) (node (node (lf 11074117765) (lf 103366241058964) (lf 679987) (lf 11074117765)) (node (lf 99516339626131) (lf 1153027620231151776) (lf 3260741) (lf 99516339626131)) (node (lf 2214797329) (lf 5436465169) (lf 10469269532) (lf 2214797329)) (node (lf 1532079) (lf 51683221176352) (lf 14228676692) (lf 1532079))) (node (node (lf 22541666164743) (lf 35738221977645) (lf 17249050817) (lf 22541666164743)) (node (lf 47830433718291) (lf 15369674949) (lf 3293521) (lf 47830433718291)) (node (lf 29139809902597) (lf 50583239802948) (lf 12885426211) (lf 29139809902597)) (node (lf 3288719399) (lf 61029942616135) (lf 14227955796) (lf 3288719399))) (node (node (lf 24740957921293) (lf 139101174472877) (lf 3178773) (lf 24740957921293)) (node (lf 88520954929289) (lf 1044953874766020744) (lf 3309935) (lf 88520954929289)) (node (lf 56628003282983) (lf 6376104027) (lf 116559507521576) (lf 56628003282983)) (node (lf 35737416622121) (lf 909419) (lf 16913301604) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 11289668610479358230546) (lf 17248919729) (lf 1597587)) (node (lf 29138736029701) (lf 35738221944865) (lf 3227955) (lf 29138736029701)) (node (lf 2214830097) (lf 15906480325) (lf 98966247473176) (lf 2214830097)) (node (lf 385069) (lf 8523604059) (lf 12885450816) (lf 385069))) (node (node (lf 1543577607) (lf 4228358203) (lf 8255135803) (lf 1543577607)) (node (lf 99516339658901) (lf 581699) (lf 3227975) (lf 99516339658901)) (node (lf 106113677893785) (lf 14027448465) (lf 13087506460) (lf 106113677893785)) (node (lf 7315267629) (lf 6913040483) (lf 15302418532) (lf 7315267629))) (node (node (lf 9739988966106397196292) (lf 11658630518499585720364) (lf 3195139) (lf 9739988966106397196292)) (node (lf 5838659603) (lf 1630279) (lf 3293533) (lf 5838659603)) (node (lf 55528357404677) (lf 121510330671253) (lf 704547) (lf 55528357404677)) (node (lf 4228243495) (lf 468430992672604198) (lf 14228111444) (lf 4228243495))) (node (node (lf 2951695242168969052168) (lf 139100905906333) (lf 3244315) (lf 2951695242168969052168)) (node (lf 972865490711134356) (lf 12175328519692063703106) (lf 3219847) (lf 972865490711134356)) (node (lf 11745435815) (lf 4501428942933745877018) (lf 11275165736) (lf 11745435815)) (node (lf 26941055115281) (lf 1958123) (lf 983142) (lf 26941055115281)))) (node (node (node (lf 4630585349) (lf 32988906012692) (lf 1153052362329948336) (lf 4630585349)) (node (lf 46732801187861) (lf 35738289045536) (lf 3195197) (lf 46732801187861)) (node (lf 270361) (lf 6375989319) (lf 10201251864) (lf 270361)) (node (lf 385059) (lf 778327) (lf 125357211287616) (lf 385059))) (node (node (lf 2617434119) (lf 8254906427) (lf 140754468831420) (lf 2617434119)) (node (lf 117110136316053) (lf 1630403) (lf 3195211) (lf 117110136316053)) (node (lf 105563922071696) (lf 5839167571) (lf 10469818396) (lf 105563922071696)) (node (lf 3984766962290204639244) (lf 486445941139456068) (lf 1597560) (lf 3984766962290204639244))) (node (node (lf 11342520455) (lf 106115557187741) (lf 3293443) (lf 11342520455)) (node (lf 83573018345606) (lf 13893165191) (lf 3309923) (lf 83573018345606)) (node (lf 99517145063557) (lf 120960574849172) (lf 1925155) (lf 99517145063557)) (node (lf 7449468943) (lf 66527500754985) (lf 1925206) (lf 7449468943))) (node (node (lf 3422740499) (lf 4362592303) (lf 3162407) (lf 3422740499)) (node (lf 6107144219) (lf 1925327) (lf 85771570872336) (lf 6107144219)) (node (lf 1384489) (lf 6241869853) (lf 11275321384) (lf 1384489)) (node (lf 106114751783081) (lf 16980484325) (lf 1925240) (lf 106114751783081))))) (node (node (node (node (lf 286739) (lf 12953460909) (lf 69826438291535) (lf 2064504)) (node (lf 15944596496403) (lf 12953575611) (lf 3162411) (lf 15944596496403)) (node (lf 51131384569877) (lf 6241787981) (lf 9664380944) (lf 51131384569877)) (node (lf 468400752277372936) (lf 12839352759550854397980) (lf 125356405981236) (lf 468400752277372936))) (node (node (lf 10000343173) (lf 12617949332) (lf 1007667) (lf 10000343173)) (node (lf 86321931657363) (lf 141300197744817) (lf 3350935) (lf 86321931657363)) (node (lf 2214830097) (lf 16040730831) (lf 10201530392) (lf 2214830097)) (node (lf 1433773) (lf 69825364418639) (lf 16913006656) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 69827176546366) (lf 7305658333200028598407)) (node (lf 7822122132367603810436) (lf 11953868503918561476612) (lf 3178833) (lf 7822122132367603810436)) (node (lf 1351717) (lf 1744981) (lf 10470015004) (lf 1351717)) (node (lf 15906218149) (lf 129757943210148) (lf 14227783764) (lf 15906218149))) (node (node (lf 10268844169) (lf 106115557138589) (lf 3293449) (lf 10268844169)) (node (lf 17593863946260) (lf 972891882010476680) (lf 3211631) (lf 17593863946260)) (node (lf 1026915284316102788) (lf 51682885550102) (lf 105564391079976) (lf 1026915284316102788)) (node (lf 16040583343) (lf 1908905) (lf 15301697636) (lf 16040583343)))) (node (node (node (lf 1597573) (lf 12953460881) (lf 131407344681134) (lf 1597573)) (node (lf 15944596496389) (lf 35738356260913) (lf 3326251) (lf 15944596496389)) (node (lf 423372451980984334) (lf 7315628109) (lf 85772107743256) (lf 423372451980984334)) (node (lf 1044928033423917192) (lf 121510330736797) (lf 12080578612) (lf 1044928033423917192))) (node (node (lf 11074183301) (lf 1564823) (lf 67076786634802) (lf 11074183301)) (node (lf 117108525670547) (lf 1153027620231053472) (lf 3293509) (lf 117108525670547)) (node (lf 4362346521) (lf 5436448785) (lf 92369446043676) (lf 4362346521)) (node (lf 1925295) (lf 6308986912) (lf 704579) (lf 1925295))) (node (node (lf 13745036271621) (lf 35738221977629) (lf 17249042624) (lf 13745036271621)) (node (lf 1677910023) (lf 14295801989) (lf 3342673) (lf 1677910023)) (node (lf 55528894308389) (lf 50583239802900) (lf 548899) (lf 55528894308389)) (node (lf 4228259887) (lf 61029808136231) (lf 15772319828) (lf 4228259887))) (node (node (lf 86321394720901) (lf 139101174472861) (lf 3227925) (lf 86321394720901)) (node (lf 88520954912905) (lf 1044953874766004360) (lf 3342703) (lf 88520954912905)) (node (lf 56627600613383) (lf 6241869907) (lf 11274993704) (lf 56627600613383)) (node (lf 26941189333009) (lf 876643) (lf 15301853284) (lf 26941189333009)))) (node (node (node (lf 106662426886276) (lf 1482805) (lf 1153052362330144976) (lf 106662426886276)) (node (lf 46730922074117) (lf 35738289143856) (lf 3277107) (lf 46730922074117)) (node (lf 4362346525) (lf 5436465223) (lf 105563317338136) (lf 4362346525)) (node (lf 368675) (lf 778331) (lf 13087801408) (lf 368675))) (node (node (lf 2617319431) (lf 4094124083) (lf 13946306040904549089338) (lf 2617319431)) (node (lf 117108525703317) (lf 680003) (lf 3293511) (lf 117108525703317)) (node (lf 106113677893777) (lf 1712333) (lf 116558702215196) (lf 106113677893777)) (node (lf 4094009381) (lf 106993846205060452603936802) (lf 835651) (lf 4094009381))) (node (node (lf 9740061023700435124228) (lf 11658630518499585654812) (lf 3227907) (lf 9740061023700435124228)) (node (lf 5838659591) (lf 56630687948871) (lf 3342685) (lf 5838659591)) (node (lf 55528894275589) (lf 120960776315076) (lf 15301640227) (lf 55528894275589)) (node (lf 3154436111) (lf 1908841) (lf 15301640278) (lf 3154436111))) (node (node (lf 2951695242168969035784) (lf 1564735) (lf 3277083) (lf 2951695242168969035784)) (node (lf 972861642219094152) (lf 1679555) (lf 3277179) (lf 972861642219094152)) (node (lf 11342766215) (lf 14832853147) (lf 15771959336) (lf 11342766215)) (node (lf 35737416605713) (lf 1941613) (lf 2064486) (lf 35737416605713)))) (node (node (node (lf 1409392645) (lf 29140413874196) (lf 1153052362061512880) (lf 1409392645)) (node (lf 46732801122309) (lf 35738154827808) (lf 3244349) (lf 46732801122309)) (node (lf 4362346513) (lf 7449731143) (lf 125354526933016) (lf 4362346513)) (node (lf 483375) (lf 8523604047) (lf 12885737536) (lf 483375))) (node (node (lf 4764917767) (lf 3959840795) (lf 140754468700348) (lf 4764917767)) (node (lf 99516339626117) (lf 1613893) (lf 3244363) (lf 99516339626117)) (node (lf 303139) (lf 6107603027) (lf 10469859356) (lf 303139)) (node (lf 11879686309) (lf 486445941139456036) (lf 2064451) (lf 11879686309))) (node (node (lf 84122371432581) (lf 139101174472891) (lf 3326211) (lf 84122371432581)) (node (lf 1253401) (lf 113263053914246) (lf 3178861) (lf 1253401)) (node (lf 125906229469349) (lf 990910679573102740) (lf 983075) (lf 125906229469349)) (node (lf 11879702695) (lf 66527500738601) (lf 983126) (lf 11879702695))) (node (node (lf 10134659219) (lf 69823350956079) (lf 3211559) (lf 10134659219)) (node (lf 10404369013426366930962) (lf 1794243) (lf 9663963152) (lf 10404369013426366930962)) (node (lf 26940786663461) (lf 51133398294557) (lf 105565196386356) (lf 26940786663461)) (node (lf 11879702697) (lf 15906676909) (lf 2064491) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8221bc3f1086d 0x8b2306c2d70732 0xd8a307c0bf02ba 0x10942244611867a) (w 0x18561ce83668c27 0x89a30bc0990439 0x10b41b1461984ce 0x187619e834e8c37)) (q (w 0x187e06282cf06b5 0x161a30ac0d10c29 0xf42310c59107fa 0xda42e84623876a) (w 0x189e05e83588c4b 0x18a62b383e50b39 0x1112315c3690b31 0xb2c1ab462d884a))) (q (q (w 0x80e10181b08c5f 0x1592318c20b0561 0x1742319c56d017a 0x110a31ac58f017a) (w 0x1364261463787fa 0x18e60d282f5091a 0xaaa31dc0b1044d 0x9a421f463d8416)) (q (w 0x1906123843e8c7f 0x123e0d28461091d 0x11a321c1770465 0x10ac1e0464582ee) (w 0x1926139843e8c8f 0x5a325c39106b1 0xe6c1d845bd8b7a 0x193e13982268c9b)))) (q (q (q (w 0x5d411946518186 0x19561fb84428ca7 0x112232bc33d06a1 0x10b41a846598862) (w 0x123624681a48cb7 0x197620082050841 0x3ea309c61306c5 0x5a32fc135016a)) (q (w 0x642330c0db01b2 0x1982331c3e70416 0x9bc15845c58b8a 0x2cc07d4661826a) (w 0xf2616683c88ccb 0xb2e165833705dd 0xeba19bc39d06c1 0xa0414e46678246))) (q (q (w 0x115a335c1230cd3 0x24244866d89e2 0x98413881b08cdf 0x2433684be8ce3) (w 0x13c425f466d85ea 0x19d61cd83608ce7 0x9d40d84677867a 0x53c1e0426384c6)) (q (w 0x117e230845e8cf3 0x11861a684290779 0x193a33dc14f0305 0x2741a740bf817e) (w 0xa1c156467d8706 0x1a0609783ae8cff 0x100c20f81c1082d 0x24c2984403882e))))) (q (q (q (q (w 0x116422b80088d07 0x87c216834e88af 0x1a161d083ae88b3 0x13ba343c05301d1) (w 0x19bc0d24689891e 0x122624481a48cdf 0x6c225fc4bf05e9 0xff41e3425b84b6)) (q (w 0x1a3601782268d17 0x87a347c1c3044d 0x26434146918132 0x4bc09285328d07) (w 0x1a5621384488d27 0x114622984510011 0x39a229c3830c39 0xe0c1d7469781a2))) (q (q (w 0x4fc0a186908d33 0x1a7608886968d37 0x76c205827b0d11 0xeba344c4450892) (w 0x254075469f8736 0x1a8e21686748d43 0x1a962b7839b0af9 0x114a353c1110761)) (q (w 0x17c03c409d813a 0x1e608c83ae80bf 0x199a229c111075d 0x1bc02f46a9873a) (w 0x1be0fc829e80bf 0xeba12dc26504b5 0xa0422446ab873a 0x10ac1df46ad8752)))) (q (q (q (w 0x70421e46af843e 0x1ac610082ae8383 0xa2e0d381a90515 0x36006800b01b9) (w 0x96a346c68d0449 0x6c2359c2690c02 0x6c212ec25d04d6 0x59c112426b840e)) (q (w 0x102431c41a98352 0xa2412e46b5880e 0x19fa35bc2af0562 0x81c10081b104ba) (w 0x18c332467f8d6e 0xa1c144826a8ccb 0xf02135c2ad0562 0xff421e46b9857e))) (q (q (w 0x1af61d486108d77 0x107222fc45f0011 0x1afe10082af03ce 0xf4a0b1c1630451) (w 0x1a3c11446c1876a 0x1b0e1da83d48d1f 0x8a41ad82cd02cd 0x6c414486b08d8b)) (q (w 0x6c2358c26d04be 0x12aa363c26d04be 0x19ce16482f50ce6 0x59a364c269044d) (w 0x103a016c02d038a 0xaf416f41c587ea 0xb4e15d82d285bf 0xfe2207c0b50c31)))))) (q (q (q (q (q (w 0xfac1fd43f987d6 0x5c60a0817087f7 0x8520b9c14102e5 0xacc16442158286) (w 0xb6e15a82da8593 0x10320acc13f02b1 0xacc163440d87da 0x102e1f6840a858f)) (q (w 0x17a1dbc3ef076d 0x9c40e0405f8266 0x18661f686b48383 0x2222ec45d0011) (w 0x116c004445588aa 0x116e24381a48013 0x8520d2c48b0349 0x125c10a4487892a))) (q (q (w 0x85624c82148917 0xbd224ac4bb05e9 0x130417a4497897a 0x12ee26182f48933) (w 0xeda17ac4c505e9 0x136c1db44bd89ba 0x130627b8436876f 0x10da261c4fb086d)) (q (w 0x13cc23e443789f2 0x116e279845a88fb 0xeda24ac4f30929 0x13d424e43b789e6) (w 0x131627a84e0893b 0x125a22ac4f508a9 0x13c4237449789ea 0x11ee278847a88df)))) (q (q (q (w 0x12aa240c4f10901 0x13c425a44ab89e2 0x121e2788486896b 0x22256c4eb0959) (w 0x13ac0d2400989d6 0x12662758498834b 0x11aa233c4d908cd 0x1364257446b89b2)) (q (w 0x12de26c84b6895f 0x1352266c4d90999 0x136422e44d589b2 0x12ee26c84ba88bb) (w 0x121223cc4a708f1 0x129c2344485894e 0x11ce253847288d3 0x5a252c4a70949))) (q (q (w 0xaec00b42fb85f6 0x129e2a880168577 0x5a15ec2bd002d 0xbfc00b42f785ee) (w 0x13662b5801685ff 0x5a26dc5b5002d 0x165c00b44dd8b5a 0x13ae2e0801689c3)) (q (w 0x5a278c5b1002d 0x141400b44f38a32 0x5e29a801689eb 0xc0a00ac0150605) (w 0x4c181400f801e 0xc0e0a284bc8027 0x1aba1dbc145076d 0x53c1e144bd829e))))) (q (q (q (q (w 0x53c323821a89ef 0x84c108866e89f3 0x1a3c014816689f7 0x542de45058452) (w 0x14662fe800f0026 0x14d606d80d90575 0x154606d80d90b79 0xa7a2b5c2810531)) (q (w 0x93c2b54597849e 0x6d418686388b5b 0x16c61df83c107d6 0x36c29a82bd05d5) (w 0x57411445b581b2 0x36c06c84d88b83 0xabe14482ae8c8f 0x6a60d4802f0449))) (q (q (w 0xab40e081e10362 0x42a0e0c6c90562 0x19b2016c22d005a 0x872085c341067e) (w 0x5bc33741e18cb6 0x9a40e042ad82da 0x6a60d482268383 0x3aa32cc3950cb1)) (q (w 0xe5c1d7465b811e 0x50409f8182872f 0x1abe1bd834c8cdf 0xdec35ac395075d) (w 0xe5e1bd83968d97 0x22c366c0cb01cd 0x1b461bc83ae8d9f 0x1b4e04281470455)))) (q (q (q (w 0x1b5612c81a50941 0x1ad236bc00908e1 0x54416346b586fa 0xb9a36cc3bd077e) (w 0xe3431742dd85ba 0x1b6e043845c8c5f 0x112236ec379069d 0x33c07442838506)) (q (w 0xefc2ab40cf809a 0xb1a36fc13f028a 0x1b860c483c300a2 0x1b8e15b82b30699) (w 0x1b960e781d30895 0x134074803d0309 0xfec26284908dcf 0x12460da830903f6))) (q (q (w 0xfac24a84df07f5 0x1112375c1b50dd3 0x8c1e146ed8816 0xcc424a84c68ddf) (w 0x1bce0da83fa8de3 0x8c163845f0961 0xfbc1df46f58566 0x8ec24384888def)) (q (w 0x1be62058446890f 0xeba36bc6d70149 0xfc1ea46fb823a 0x74c0e686c08dfb) (w 0x14404b80ea83a7 0x1c061da83be8dff 0xd3c1a982c10215 0xc8c1e8410b8dc6))))))) (q (q (q (q (q (q (w 0x99c2a2431d863a 0xf437e432384d2 0xd4e18282c6807b 0x1bba37ec3b50779) (w 0x32c22a46ef82a2 0x1c0e13482248197 0x1c16185830f0785 0x134c0458087070d)) (q (w 0x1c1e25f849908ae 0x1c262df844d0b29 0x1b6636c834b0779 0x1be2385c30f0dd5) (w 0x18e424b827b09ce 0xefc380842307de 0x123c27246f98e0a 0x1112386c3eb0de6))) (q (q (w 0x292387c3f107da 0x1112052c37b06fa 0x18e418d86d90846 0x123c23884b1014a) (w 0xa6413d870d034a 0x21403d822b048e 0x6040a880e901d6 0x7b410b8147027e)) (q (w 0x4bc1d8830703e6 0x9ec32c40a58e1e 0x1a220d2c70d0e16 0x6941df87010846) (w 0x1c341df41a58e1e 0x112c222827b0846 0x69618381a50636 0x111c20583b50db1)))) (q (q (q (w 0x139c255827b0866 0x111e24b84bf0c72 0x11c613d84330891 0x2961d880a50349) (w 0x696305844d0b51 0x5ca273c33b05d1 0x111223ec4df08fa 0x1b661cf83b10636)) (q (w 0xaea37bc3eb0ded 0x10040b3470b8066 0x1b24226802f0886 0x1b4c07547118e06) (w 0x12c2389c04d0dce 0x1b863708173090a 0x1c560a880510311 0x117412c80870d99))) (q (q (w 0x1b3622d848d0936 0x60c38287010dc1 0x33c366814b0376 0xa7c14e82350cde) (w 0x9f414e46cd8e2a 0x5cc065847e84fb 0x1c041a580e70dce 0x52c0dd81830786)) (q (w 0x1c5411a866f0daa 0x1f421740cb8706 0xd24389845101ce 0x9641de849b0696) (w 0xfac1f8819b07de 0x91c33782170196 0x32e1c18715046a 0x6221a4c0c509d5))))) (q (q (q (q (w 0x132a1f5c0eb0da6 0x42c198808b08ae 0x1b4e371804d00a6 0x1186182830908c1) (w 0x132414f849d04b1 0xcc40d1819b0b42 0x169a0cdc0530da6 0x91c14f853304e6)) (q (w 0x1bfc10b819b07d6 0x115c26583308337 0x3ac1a0804d00a6 0x11840cd8093069e) (w 0x1b8c1d983af0632 0x5ca0cdc66f0dfe 0x13bc20543418902 0x7b40f9848c87d7))) (q (q (w 0x7b41ef80a48997 0x111c07540a583e6 0xf7c37586f90302 0x8aa0c0c1f303da) (w 0x51c223c0c304e6 0x1b4e1c287050a72 0x2941b6839f0301 0xa7413f86cc814b)) (q (w 0x85c2f086d3014a 0x166c2ed85af0aaa 0x178c342834707be 0x9fc06541818bae) (w 0xe04052829f053a 0xf7c2ed85af0aaa 0x7e418c86f0814b 0x66c1d783b308c2)))) (q (q (q (w 0x171c2f186cb014a 0x166c2ed85af0302 0x89a052c5d707be 0x13c2065c2670186) (w 0x177400a800f0026 0x66e14482aa8303 0x9a4230c379087d 0x178c2f08685089a)) (q (w 0x1b12052c11d014a 0x187e30f80b10d1e 0x177a342c2810895 0xe1437840a5814a) (w 0xe8430546c586fa 0x1b3c37f84568d9b 0xe5425f40cf819e 0xcfc3574395873e))) (q (q (w 0x81c10081b0867f 0xbb401582e4840f 0x9f60f8827c8057 0xf4218ec31d0761) (w 0xc74357c31b062e 0x1b3e0fb829e863b 0x1a620acc1b902b1 0xff421d46d38252)) (q (w 0x9ae358826a8dab 0x9aa358c1790465 0x11342b3426b889a 0x1b8e19582e88dc3) (w 0x1b9e22884a90591 0xec237cc68f02cd 0x372389c123073a 0x8041554045808a)))))) (q (q (q (q (q (w 0x8cc0ef817a81bb 0x49404880e68e2f 0x1b4e1cd86d28e33 0x30606082cf06bd) (w 0x19d2116c15f0459 0x40238dc2b7056a 0x1ac07b4101826a 0x1c7e137843e8e3b)) (q (w 0x1102390c2cd06b5 0x7e414e47238722 0x1c9e16683c48e4b 0x114a325c0b70c95) (w 0x46c14c445386f2 0x1cae10584208e53 0x1062282c06b0a09 0x127a396c421064e))) (q (q (w 0x4a414c446f88de 0x1cbe0918298893f 0x16bc15b82b5066d 0x1cc60558720866f) (w 0x1cce06d805b01f1 0x8a239ac131053d 0x45c2d64737817a 0x1ce605e86c88b5b)) (q (w 0x8a239dc3790881 0x3da39ec15f0152 0x8f414b45058a0a 0x1d060af82288e7f) (w 0xb94015831505a5 0x3c00a84dc8057 0x89218ac5cf0026 0xb5c33b44dd82be)))) (q (q (q (w 0x80e0fe82028cef 0xc6018835505a5 0x14ca019c03302c9 0x7640b842d384e6) (w 0x110a0b8c3d107aa 0x117a0ecc26f089a 0x13ca1aac08d013e 0x14940078013002a)) (q (w 0x72412181b087a3 0x8720e4c43f0876 0xda407d424389f6 0x3441b144fb80d6) (w 0x19c0784743867a 0x1d1e18b82da8e8b 0x10da3a4c39d0c21 0x1cc087474b8976))) (q (q (w 0x13fc334828101fe 0x1264099843708ee 0xc5c183852d0976 0x1c4c1d78699072e) (w 0x50c19e842f06c2 0x153c0d08145000e 0x184a23bc39d0ab6 0x155a309c3a90502)) (q (w 0xf741ec85490e82 0x1d3606886bc8cd3 0x17020b1c0b902c5 0x1314232474f818a) (w 0xf04186805507f6 0x7e41f085570dbe 0xc0a0866f030a 0x65c0a2813f000a))))) (q (q (q (q (w 0x161eb83e70a92 0x14b41c1861d0aa9 0x1534364840f010a 0x162888561000a) (w 0x4a4262c2470ad5 0x2f4296854d044e 0x142a986510e72 0x162b185110ac2)) (q (w 0x1564266831d0661 0x4bc1d883fb09c6 0x6140298197028a 0x13361eb813f0282) (w 0x157413584910d4d 0x13342a68561033a 0xefc1cd8053061a 0x29433781850782))) (q (q (w 0x142b183e10aae 0x4fc0a083e70a92 0x1702002c3d7028a 0x364253419d8172) (w 0xfdc36f449181b6 0x18742b083790882 0x88c0af855707b2 0x129c0bb8059031e)) (q (w 0x2f405480b90aa6 0x1554002855f010a 0xcac32642238ab2 0x1ac07882e90222) (w 0xf041ea82bf05aa 0x140a2813f0282 0x156433485550ac6 0x157c11187410aae)))) (q (q (q (w 0x88c0ce84908447 0x2a405c84a68447 0x574013818e899b 0x184c105854c804f) (w 0x9c25380430322 0x14064807f0462 0xec2013c5550ac6 0xcec27f839b025a)) (q (w 0x1014105841b0656 0x50436f83d307ee 0x8c62ab83d9028a 0x1444002855f02be) (w 0x15642aa85630446 0x96c14486528b83 0x9c2ae85c1044a 0x17060688612804f))) (q (q (w 0x155401386698a9a 0x9e11185110ac6 0x88c28885c10ac5 0x8c42b146a78aaa) (w 0x1a9c2a685550ab2 0x88c28880270e82 0x1582013c0050abe 0x48c2b542238d92)) (q (w 0x158c111854d0463 0x7a2111c227048e 0xf4c0f58405008a 0x504117807f0cde) (w 0x15641ee8223028a 0x157c06f80270a92 0x8cc1448668808b 0x1162aa8563008a)))))))) (q (q (q (q (q (q (q (w 0xf5402482d5008d 0x129c11981e5030a 0x144405480b90922 0x51409f8141008a) (w 0x157c2ac83dd0446 0x13fa022c0270a92 0x14c15f82d509ce 0x6141a883d50092)) (q (w 0x51409f8141067a 0x2c4253404787ba 0x14440238553018a 0x15540228179099a) (w 0x157c11180850ab2 0x1160138549000a 0xdaa023c3f7077d 0xfdc3808557059a))) (q (q (w 0xcec20d82e905da 0x12416a840509fe 0xf541e981eb03f2 0x4fc0a0866f030a) (w 0x1cec1a64179828a 0x88e1ee855883d3 0x8be2af80270a92 0x158c1c183a100f1)) (q (w 0x103c05e852d0aa6 0x1142ae825b044e 0x113c1fe855680f3 0x107c20d83f70e02) (w 0x15340fc84ff0676 0x15641e9840500f2 0x19bc0f58005028a 0x1524117813f0282)))) (q (q (q (w 0x18b41b14079804e 0x15340bc855887ab 0x9c2a48079045e 0x1b142964005800a) (w 0x156418e83b1075e 0x9dc1548111026e 0x156c2a781450892 0x14c27f866f03d6)) (q (w 0x5040c280790a22 0x9c2a4822f027e 0x158c022855d04b6 0x5e63688440826f) (w 0x10941b1856101c6 0x96c2b1839b026e 0x1444022855d000a 0x4fc0a0818500f2))) (q (q (w 0x160138549045e 0xfdc36f83fd0ac1 0x162aa822f000a 0xd72013c05301d5) (w 0x4743554045859a 0x1434d854a80f3 0x4de123865481c7 0x8be07880c90e91)) (q (w 0x1ac078425b80d6 0x12411181848553 0x1524117813f0282 0x38c288855f04b6) (w 0x4d423b854c8283 0x50c10f42238222 0x8be002854b027e 0x14b41118141010a))))) (q (q (q (q (w 0xcf407185110cfa 0x1282071c0050a96 0x50612b82c9095a 0xc12b846f0145) (w 0x88e0d08197000e 0x41c082869f0ac5 0x10ba082c0e30446 0x5140a183430862)) (q (w 0x88e1838386828b 0xe6c0a287130cce 0x28c23984d70ac6 0x8bc10d8105049e) (w 0x4fc00380030286 0xe002854b01c6 0x1bea003c39b0d01 0xec2051c0030736))) (q (q (w 0x128c26a8223023a 0x38c0d0819704ae 0x142a580910736 0xc5c2128674820b) (w 0x134424a81978db2 0x4bc1d88223060e 0x2440a2821b020a 0x4fc0a1839b045e)) (q (w 0x152c071855b0a9e 0xe0518003000a 0x158a002c32b0761 0xc9c0e240038006) (w 0x18da051c4190842 0xc2aa40e38da2 0x41615c83028007 0xc209fc2b9076d)))) (q (q (q (w 0xda439840318626 0x5161ec86c28287 0x9f20d0c3d90e01 0xf7c2f2411f823e) (w 0x56c381422f87ba 0xdec1c082f484b7 0xae61da867884fb 0xc0e001808f0db5)) (q (w 0xae2189c3910c91 0x1340c242b987b2 0xc373432782de 0x10041048420876f) (w 0x100413884428413 0x1096066836284e3 0x11be02c8177031d 0xd8406682d70cd9))) (q (q (w 0x282239c0030c22 0x286001845108da 0x11b605e86f90e6d 0x11de1d0839d0bc5) (w 0x48427e4491875e 0x6e41fd44a18232 0x6e621483c1077a 0x4c007801509e9)) (q (w 0x4ac36744a78a16 0x10c41d184448257 0x3441d283628747 0x133625c82da874b) (w 0xc1e1d88307075d 0x1862268c0030d11 0xc15644d58006 0x135e00185b0855b)))))) (q (q (q (q (q (w 0x22228c00308a1 0xc22a40098006 0x117e001845e88ab 0x117222bc00308ad) (w 0xc246445d8006 0x123e001848e891b 0x116a244c0030911 0xc085445b8006)) (q (w 0x139e00186388217 0x132a243c003090d 0xc06744cb8006 0x13fe0018706819f) (w 0x1bd2288c0030dad 0xc386452d8006 0x90e00182428a93 0x642001c00306a9))) (q (q (w 0x152e02c835582ee 0x13522a6c28b02d1 0x1264269454f82a6 0x139a111c2230933) (w 0xc1c269c6f103ee 0x1c408745538762 0x155606b836280e3 0x155e2eb814f0add)) (q (w 0x118a2acc3fd0881 0x118e02b845188a2 0x1d2a2adc3a70895 0x42e217810b06e2) (w 0x15761c9837b075d 0x10bc260839b0895 0x157e22f82f48983 0x15861bc84410a51)))) (q (q (q (w 0xa60c880290319 0x2822b1c11b0d2d 0xe4c25f40a180f6 0xda41af45b18732) (w 0x18b616780bb0c33 0x10f231bc0c506b9 0x110c300463987e6 0x180232ac3f306f2)) (q (w 0xa8615382a10c72 0xa9e25f84b505b5 0x12d607c807f01f5 0xeca31cc3f30e4d) (w 0x173c2a081270706 0x195409683b2824f 0x49c32f826707a2 0xcac31c82e105c6))) (q (q (w 0xf141e384170066 0x129c1f983f50356 0xbe418082fd041e 0x1134300412787c2) (w 0x49e2f48127041f 0xbe417e83010301 0xb8e381860085c3 0xb8c0b386b30d19)) (q (w 0x49c1dc81af0356 0x87c1a2852c8357 0xea4308861b06c6 0x5ac0b782330192) (w 0xae40d0830d0306 0x18141ed82a103d6 0x15dc093814f05c2 0x49e2fe81ab0b1a))))) (q (q (q (q (w 0x49a07dc0bb01f5 0x117c26641278416 0x6ae24783ea82df 0x1502093c1270be5) (w 0xf120d7c6010e46 0x3c2019c3c70066 0xde41d940b38166 0xb8635c835c8543)) (q (w 0xfcc123824f035d 0xb8e06a845e835f 0xefa08dc11b0539 0x158a0dbc1b70376) (w 0x7ac33542f98132 0x622093c1270b46 0x114402a41eb829a 0x49e093860485fb))) (q (q (w 0x1772180c14f0435 0x4b41aec3b10736 0x1074195833b0a16 0x181409383f307ea) (w 0x5641de43bf8a4a 0x83c1df41598782 0x7cc0c443bf8b46 0x26411043d18296)) (q (w 0x54416283c087d7 0x39c03e8456882f 0x1b2c04c8691097e 0x11462dc83e90dfe) (w 0x11442e781af0ad5 0xae40d08327061a 0x1704052858d029e 0x17a42f983b5063a)))) (q (q (q (w 0xfcc1fa841b07c2 0x4bc3028577024e 0x29629285fd077e 0xec00f831109fd) (w 0x1d403b818701d6 0xdb41cf81f900a6 0xcec1d983b10a16 0x16e41f480a50656)) (q (w 0xefc09786050aee 0xf742f9403b8a4a 0xee2fe85770076 0xf9c20d832b06b9) (w 0x181409383f307ea 0x14941df803b025e 0x334069845e8077 0x9fc13d848c80a7))) (q (q (w 0x1de18f82f480eb 0x108c372831d0aa5 0x1ab433581230cb2 0x11c42dc83e90502) (w 0x29630285f30736 0x139a0d7c0b50551 0x4641d842b98636 0x1074330832b0a82)) (q (w 0xfcc1fa8601089a 0x18141cd803b024e 0x2ca01dc0a50b46 0x46434c40a580c2) (w 0xc461f181688167 0x1c9218dc32b05cd 0xec2ee435d8262 0xec41ce85dc8077))))))) (q (q (q (q (q (q (w 0xcac19d850b0262 0x49c1f983f50836 0x10621b6c03b07ae 0x49c1f983f5041e) (w 0xdb42d1803b07ae 0xa7c12880748077 0x83e01f80a0824f 0xcdc19e861106c2)) (q (w 0x6c0a8818886db 0x12bc03a855a873f 0xefe15982c90ce6 0x85411d8237052d) (w 0x8ee11f8374846f 0xfc40d1848b085d 0x51418f840c8347 0x1bcc0d0817f0d82))) (q (q (w 0x5160e984e509de 0x13520e9c371085d 0x8fe36081830296 0xd821bac36b05d5) (w 0xfbc0d143e98e8e 0xc5c1bd84be8347 0xec41b08307075e 0x9a416943f3867a)) (q (w 0x109c11d821485a7 0x6240e681728477 0x1040c243f5830a 0x11461ce87428083) (w 0x9f41a683050765 0x123e36485ec8917 0xbd2253c01d076d 0x49c14e448b8916)))) (q (q (q (w 0x93c11041278996 0x8840dd83fa899b 0x85622e82148a17 0x54e12681530441) (w 0x1124225837100ed 0x149622e807780ea 0x132c0b9814b0305 0x1de238848300ee)) (q (w 0x117422f8145046d 0x8de1da842f00fa 0x6540ea8259052d 0x7e40c18173033e) (w 0x11a41dd83f500aa 0x12e4217849d090a 0x5bc16d807d0966 0x8de01f8337046e))) (q (q (w 0x10340d0817f0d81 0x16c275417f8dd6 0x2d4133802c84b3 0xb6e06a83b6852f) (w 0x14cc1ddc0b50c9d 0x120e22f8524881b 0x1924209841105c9 0x143c13983790ac2)) (q (w 0x127616a85290706 0x11441a3851506d6 0x169a259c33d06c2 0xa4c2ad440d881a) (w 0x139c18b831f0762 0x139a292c47103da 0x12220b6c2d702da 0x156c13f83418682))))) (q (q (q (q (w 0x61c0b682a7063e 0x103423883d10a4a 0x184419e8361007e 0x14922a0c38306f6) (w 0x1cd402a452583e6 0x9f40b68469036e 0xcdc1da82d7047e 0x119c03b423f86f6)) (q (w 0x4c413f805508d2 0xc5c18f83b10ab6 0x11c4292823f054e 0xcf41b0803f081a) (w 0x15041c1837b0c22 0x5b42c44055866e 0xd8418583d1030e 0x8fc2c4407788e2))) (q (q (w 0x15fc238852500ee 0xfc185833700aa 0xdec308833d06c2 0x13b40bf4055858a) (w 0x1de0f684bb054e 0x1c4a0bfc3bb0a8d 0xcdc03b823f862e 0x10dc11c873e88cf)) (q (w 0x8fc19b84bb046e 0xfc2068467046f 0x184419e83610616 0x154162838306f6) (w 0x119e3068588886f 0x10dc2bf823700ee 0xcdc16284b300aa 0xfc18582bf08a2)))) (q (q (q (w 0xdec308833d06c2 0x149433540558706 0xdec185833700ef 0xcf41b0852b0a2e) (w 0xc2c1bd8076846f 0x1de19b833d06c2 0xe0c03b840d0afd 0x7e41984077846e)) (q (w 0x7401287130312 0xcdc24a8673098e 0x8fc11bc37b0616 0x114402a80770b52) (w 0xa9a02ac33d06c2 0xee43884077863e 0xde428a85290646 0xb8c13e423f8706))) (q (q (w 0xa5c29e4437807e 0x183418b83b10222 0xde419e8361086e 0x10da14bc3b90706) (w 0xa5c19e836108ce 0x18442288337047e 0xb6a11fc055058a 0xa5e19b8361007e)) (q (w 0x112c18f83cf054d 0x6140b5823304ee 0x32414b801d004a 0xa5e1b0803f066e) (w 0x164c1c1840f0a8d 0x15411f82970a56 0xc2c19e861108a2 0xeec29f405586f6)))))) (q (q (q (q (q (w 0x154291858b0bfe 0xcf41a783510706 0x103428b405588a2 0xa5e226843e847f) (w 0xb6e00d80210311 0xfbe1f883ef085d 0x182c206c17f0a55 0x7be0f78488886f)) (q (w 0x119e0a4824d0441 0x8840c4828f0d29 0x120c00e8025043e 0x11a61a884670616) (w 0x120e0a481b30441 0x1222141c4330505 0xbd2259c4830dca 0x112c224831f0862))) (q (q (w 0x10ac0db84a68a47 0x52410f82210312 0x12cc29182850912 0xd3c1a8830b0506) (w 0xd8401f845f08ae 0xa1619b8611067a 0x12ce0a7850b0979 0xd3c1a8830b076e)) (q (w 0xd8401f845f09ca 0x142e19b8611067a 0x142a135c03b04d5 0x53c162821f0426) (w 0x95a285c33d06a2 0x126c1fa816d06fe 0x120c244845b0902 0x6140c48211039a)))) (q (q (q (w 0x53400e821f0442 0xc2c3088361007e 0xdfe19e834f06a2 0x145211fc23f0afd) (w 0x12041fa445b8d92 0x5b60c2848902da 0x112c24dc10d0761 0x149630683cf0de2)) (q (w 0x126e29183170935 0xfd423f8485092e 0xa0c0b681f50a4a 0xd3419f86e50702) (w 0x8c01082db030a 0xcdc059836d0036 0xcf41b0803f0e1e 0xc1419842db8c22))) (q (q (w 0xb6c02a433f862e 0x183433942db88a2 0x10cc11a84488a4b 0xdec38782a6846b) (w 0xefc0a044338702 0x149411a8433063e 0x5241428213043a 0xd8401f8337029a)) (q (w 0xdec1a8867d0c22 0xcf41a7850b0702 0xdfc14241418e1e 0x50410f821308d2) (w 0xfc3878337069e 0x506308833d06c2 0x1c3c1c0849b04f9 0x4341828522850b))))) (q (q (q (q (w 0xd341d783ab06ff 0xcdc0a08003050a 0xcf41b0803f0e1e 0xeda0a0c2db0c22) (w 0xc2c19b814d029e 0xbf40c442db807e 0x117424484cb023e 0x47e01f833708ae)) (q (w 0x11ac179837300e1 0x7e4147829502da 0x6140c481cd0996 0x884108811f003a) (w 0xcdc23382db043e 0x7ba038c03f0616 0xf841e5411f83ea 0xbf40c241ef87fa))) (q (q (w 0x115c244811f039a 0xbf41fa428f866e 0x7540eb810e852b 0x7440e7810e83af) (w 0x60a0e8c1d70306 0x75e19b82ad051e 0xa7a147c3f90379 0x43a0f9c1f304a2)) (q (w 0xbf40ed81dd022a 0x5bc15681870d82 0x115c24482f301fa 0xc2c1db4115866e) (w 0x13020b7c34f06a2 0x12b41248291027e 0xb2410e83b10952 0x84c3068317063e)))) (q (q (q (w 0xd8403882370002 0xe041bd8611067a 0x7aa038c6030696 0x41209fc3b7094e) (w 0x8e41f7842f0a4a 0x12bc0a484a504ae 0xb2410e821f0962 0x5b2000c0010426)) (q (w 0x61410881cd0c06 0x4fc0a68483043e 0x1c400083b7094e 0xfc33e83370696) (w 0xdec308833d06c2 0x48c1f940018702 0x1ec04f807188ae 0xcf41b0803f066e))) (q (q (w 0xd443088603027f 0x5ca0a6c33d0002 0x86407f818303a2 0x8f4087416d8422) (w 0x5b421784c30482 0x8640cf84c082db 0xbf40c3818902e6 0x240b6810d0242)) (q (w 0x115423f845708ea 0xc84082833700f6 0x1ec22e860d063e 0x5b619b8361007e) (w 0x84410c811f0529 0xcdc22a847f08ae 0x43c09081fa823f 0x90411e8199033e))))))))) (q (q (q (q (q (q (q (q (w 0x124c08f842f0986 0x1ec22e810508ae 0x1834190816d066e 0xc0a6860304fa) (w 0xdec0008351013e 0xd8401f867d066e 0x1672000c611067a 0xc141d5410584d6)) (q (w 0xd3403d809f076e 0xfc19b8001069e 0x504308833d06c2 0x10dc2c9400188a2) (w 0x41c1814108a2 0x46418283ac823f 0x8c03d8337076e 0xd84011836d007e))) (q (q (w 0x114419e8611069a 0x608f800100aa 0xd341b08023041d 0x47e19b833d0c22) (w 0x84c22f84e50965 0xd4410f8381058a 0x5360a78337069e 0xcf41b0803f00e1)) (q (w 0x19fa038c3370c22 0xec2958547026a 0x19f40a081a50b52 0x53404f808d00e2) (w 0x1bdc1b08611007e 0x419e8451029e 0xfc23e86f280e3 0x1bbc0c283b5039a)))) (q (q (q (w 0x6c010839f082e 0x11441c0838306da 0x184403880550002 0x4220a6c33d06c2) (w 0x10d408a806d036e 0x51411d80fd085e 0x1d1c17a8331076a 0x68c08c83ad062e)) (q (w 0x133c25c800908ba 0x50419b803f08be 0xd34162836d0582 0xcf41b08001029a) (w 0x154308807b08a2 0x2cc08f400180e2 0xd9401c80408013 0x36c275404181ae))) (q (q (w 0x1c601d81b080ab 0x97207ec03b04c5 0xec20141098076 0x50601d86b6822b) (w 0x19c20a2c03b0d8d 0xec007414d8076 0x5b601d81c0801f 0x52009c03b0025)) (q (w 0xec10340158076 0x61e01d81c8830b 0x201dc03b0405 0x144a000c17d073a) (w 0x4220ccc00108a2 0x21430e410983fa 0x51401d82ae833f 0x5c20d1c63104be))))) (q (q (q (q (w 0xe41b2403d807a 0x5c602980e908be 0x12320d8c3e705d1 0xf020e0c249049a) (w 0x44c07341c9876a 0x8341f381908227 0x74606d8642839b 0x7760ff820500e1)) (q (w 0x42a0f5c0d10e31 0x115c109821d0492 0x42e1a882c5076a 0xc6a089c0d10225) (w 0x7ee07583b10092 0x18a416284730b3d 0x4a408f4203867a 0x47e19e834f075e))) (q (q (w 0x6c2004c0090c39 0xcac15f82d500d6 0xebc08882a8840f 0x1844064861d010a) (w 0x83e10383aa841b 0xcc210cc4050c45 0xc1828317099e 0xeac1a6811f0262)) (q (w 0xfc19b83af0c3a 0x47e308833d06c2 0x8de29783bb0ac9 0x3c00a8013002d) (w 0x8e60688514802b 0xaaa11dc02502dd 0xa1c038423d828a 0xe743a1852a8483)))) (q (q (q (w 0x10341c1800884af 0x37c1ce860b0b26 0x19f42a3400984ae 0x9762d4833d026a) (w 0x2412e826b0c15 0x47a004c2570b52 0x95c06f8009073a 0x9741a583c084bb)) (q (w 0x17bc0a385f9076a 0x15f404287410452 0x182a12ec61d0002 0x97412b838302fe) (w 0x164c09f861082ff 0x4fe1ce800902fe 0x9761f286e30e25 0xb5c25f810b0bde))) (q (q (w 0xafc01f82d50b86 0xd3c1bd83510616 0x17e4035813f067a 0x184419e836104ae) (w 0xe74004817f0b26 0x15ea004c0010afa 0x21400085650d92 0xe0c207852e8217)) (q (w 0x419e834f0332 0x42e00085650216 0x159a09fc3a90011 0x14a2085c0010216) (w 0xbd20bfc51708b6 0x1b2c1838053062e 0xe6c07080970762 0x2140bf80e1856a)))))) (q (q (q (q (q (w 0x2433a839b0c22 0x3440bf4257867a 0xed40a3804682ff 0x148428f87030882) (w 0x34419184dd0a52 0x17427040478c22 0x80c05f80ad05d6 0x11c28b85a70a66)) (q (w 0xdac0bf82bf0002 0xfc16a82b5068e 0xc2c1cd86110cea 0xe0c1bd837906a2) (w 0x2419e8257069e 0xe6c30882390216 0x1b242a240478012 0x2fe09a820d0706))) (q (q (w 0xe0c00b81770cc5 0x9020bfc135041a 0x3bc0bf42398512 0x42c05f80a90172) (w 0x151205fc13f008e 0x32419181af052e 0x83430883790706 0x42c023813f017e)) (q (w 0x5fe1c1820c817f 0x42c05f80df047e 0x14c205fc13f008e 0x5fe2bf813502fe) (w 0x62e0c583110321 0x11c0bf826b0afd 0x2fc09f85910216 0x1b4c11b857a808f)))) (q (q (q (w 0x2402381990002 0x17dc327853c817f 0x17b4327853a8217 0x147c0af81ee82ff) (w 0x8c22f82f50582 0x76c20541af857e 0x91c116817e83b7 0xf04039817f8536)) (q (w 0x3fc1988423021e 0x11e426486ad0502 0xec418b827d092e 0x2841a581110042) (w 0x47c1c0837b0552 0x324238807b0da6 0xcf41b0803f056a 0x24023813f0c22))) (q (q (w 0xa6a08fc0bf01be 0x102426a8553036e 0x5fa116c3b50896 0x112c11684090aa6) (w 0xec418b82a70502 0x1b4c1bd82a90222 0x47c30e83510616 0xfc15a80c908e2)) (q (w 0x4fc308833d06c2 0x47e05f8009008e 0x61c22084130361 0x74432281e5029a) (w 0x1b4c2a2801700d6 0x18741a88379057e 0x21405a80a90172 0x184406480bf023e))))) (q (q (q (q (w 0xcf409f836105aa 0x14a208fc009008e 0x1b4c070850f0c9e 0xd843088351010a) (w 0x24023833d027e 0xb5c0d7417f823e 0x1ab429485210862 0x1ec15a80090b82)) (q (w 0xcf41b0803f017e 0x5fc08f80470c22 0x12741b040bf827e 0x17041a3836b067a) (w 0x5fc15f80bf0c3a 0x24023813f023e 0x6f41238558817f 0xfe426a80730b0e))) (q (q (w 0xa04225810f045a 0x7c27180ff0a02 0x12ec23c81330042 0x9f41d885310142) (w 0x19dc369838106f6 0x1ac07885890222 0x42b2858101be 0xd8401f80c908e2)) (q (w 0x18441a8807b010a 0xcf4004834d06f2 0x2fc023813f0b22 0x862e08514803f) (w 0x2402380bf003e 0x15941a5820c803f 0xb1417140738002 0x162416b827d007e)))) (q (q (q (w 0x1cc30e85810c22 0x4fc00f833d06c2 0x9742c34073817e 0xafc16a806b00e6) (w 0x1594023833d06c2 0x4fc00f80bf0002 0x2fc00480470042 0xfc22f8284803f)) (q (w 0xd441b0808d013e 0x2419e83370c22 0x632010c13f003e 0x112a014c02902d2) (w 0x1ce03a804789aa 0x12ec039824d0461 0x1ab2039c30b0566 0xb5c03940a18862))) (q (q (w 0x87414883b080e7 0xc7c222844b084e 0x28403982a7062e 0xc2c1a582b308e2) (w 0x4d41354073807e 0xcec0908502817f 0x81c1f383b105d2 0x3fe03582d5057e)) (q (w 0xbc2a280a709d5 0xec408882a904d6 0x64c2a582e90656 0x3fc035820b07ce) (w 0xcf433e82d5057e 0x18441b080730192 0x4fc00f8009067a 0x1cc1b040ff8042))))))) (q (q (q (q (q (q (w 0x140a087c611067a 0x7ec1ba812d00d2 0xafc1a385170406 0xd8401f82d50566) (w 0x1208fc611067a 0x9ac1fe802b0222 0x14a428781d907ce 0xe0c08f837901a2)) (q (w 0xcf41b082d506f6 0xdac004810f0c22 0xd2c18580ff068e 0x400f813f0042) (w 0xeac090833e8057 0xfc00184cf075e 0x184430e834d06c2 0x7c0158337027e))) (q (q (w 0x2fc2b3402b867a 0x24010857b00e6 0x4fc30883610332 0x7c19e867d0a5e) (w 0xdfa010c0010056 0xd3c1d783ab0006 0x7c0048021069a 0xcf41b0803f0ad2)) (q (w 0x4fc000802b0c22 0xe7422286028003 0x600083f107da 0x4d431881090281) (w 0x150c04985268013 0x863278606803f 0xd82015c6d30a85 0x1ce19e861101c2)))) (q (q (q (w 0x2ca049c6c90c0d 0x401040e18752 0x2d43a685268043 0xaa010c0010042) (w 0x430480210002 0x3605c800c8043 0x1fc00580db018d 0x32435e8608818f)) (q (w 0x56c11c40ff8002 0x16f40bb8233044a 0x183c07f8227015a 0x8400085a504ce) (w 0x31c00685bc815b 0x1694049834700fe 0x8e4329400d8002 0x16f203fc2650d66))) (q (q (w 0x1c40bb82450102 0x56c11c86530466 0x3403f868d044a 0x2b400085a50126) (w 0x36000858f0042 0xf1a010c0690399 0x1372038c3fd07c6 0x63c0c981df029a)) (q (w 0x1fe0af806b07ca 0x206030805909d5 0xd82049c2c10781 0xd82056c2d7074e) (w 0xb7a063c2eb05aa 0x3fe17582ef064a 0xf940b082d10795 0x43e00086068213))))) (q (q (q (q (w 0xeaa08fc32905cd 0x19f42a1413f87d2 0xb6416b855e8283 0x5fe22685a482c3) (w 0x16f40e8854d08dd 0x61e15480a5014e 0x5ac1e9809309a9 0x51c0b4828b0466)) (q (w 0x1352049c3b50772 0x5ac1e983af0702 0x42dd8093031e 0x19641f3839b00d6) (w 0x9f41d74093876a 0x2b4049801908be 0x48c1cd833d0bea 0x35406b82490502))) (q (q (w 0x8c412686bd0192 0x3410b828d0b76 0x43c000817f0002 0x8c412381788033) (w 0x24e1fe839b0246 0x87c0b7802506a1 0x17ac04985a4804b 0x40878019089a)) (q (w 0x6600085270c12 0x62056c1f10539 0x43c0bf800d05f2 0xf9c0c340198002) (w 0x150c14683b9042e 0x400686090da6 0x91c23083ae82d7 0x18240b581110462)))) (q (q (q (w 0x32400c8001021e 0xcf4004814082d7 0x5ac2d2800102f3 0x64006839d0e92) (w 0x38a0b5c0010a4e 0x43c0918231048e 0xe740b585eb0032 0x38e00086090002)) (q (w 0x149c07181790b49 0x38e00c8001001a 0x8820b5c00d05f2 0x68a0bcc1e10476) (w 0x6408781878d3a 0x169400680e30132 0xaaa006c00102d6 0x6610584010472))) (q (q (w 0x38e22183f709ed 0x9a087c12d0d0d 0x4dc25e4027825a 0x2fc0a041378442) (w 0x1b2205fc527067a 0x42fa4141816a 0x6360cf86c882d7 0x149c0a085430706)) (q (w 0x12e20c7c0bf0b1e 0xcf41a7813f0006 0x4fe01d81908007 0x9bc0ccc67d0a79) (w 0x67e2b9822f0d76 0xcf40cf80090331 0x5ae290818f02d6 0x66608883790d3d)))))) (q (q (q (q (q (w 0x16240a080e10a79 0x11342fc816b0a42 0x10fc1bc818c8283 0x2fe22680bf0b1e) (w 0x15c20b5c6bb0a3d 0x1a6429d418d8d76 0xac408883a90d76 0x17ba0cfc20b0cc2)) (q (w 0x6340cf81af8d76 0xf741ec844d02d6 0x2fe0a080bf0002 0x10620b5c09d0a1d) (w 0xff409fc13f03c6 0x14ec01d806b028a 0x274137825f0a5e 0xf5c05f826f02d6))) (q (q (w 0x63c00083d907ba 0xec09f416b8282 0x1594310806b028a 0x9a412f816b0a2a) (w 0xf641ee83d7017e 0x11340a0818f0002 0x4fe304874d017f 0xaac0a0c25b0471)) (q (w 0xdec03b844482d7 0xd3c21386750586 0xcdc32b802502de 0x1d342fc4077867a) (w 0x61a0b7c00107ba 0x41ec85890132 0x5ae105816b035e 0x4fc3a6816f0af9)))) (q (q (q (w 0x1d340b54187817e 0x5ae0c380bf027e 0x14ba014c1750051 0x61e19e85650cfa) (w 0x63619e86dd0da9 0x41eb80290d06 0x9b40a281870076 0x5bc134826f04be)) (q (w 0xee05f813f02d6 0x109c22283cd00ed 0x1c3c06980cd004a 0x419e861106c2) (w 0x113401d4025866e 0x1de1ee859e8077 0x405fc3d90b3d 0x4fc35d859c827f))) (q (q (w 0x16920b5c03b0b4a 0x62a09fc03b027e 0x3f413a81ff02ea 0x5bc33e853282df) (w 0x15fc19e83fd0212 0x1ac09f859d02d6 0x403b85670a2e 0x6320b5c03b0b4a)) (q (w 0x4fc2ce816b0132 0xf1a0b5c03b0afe 0xff403b856702be 0x41eb813f0b3a) (w 0x5ae0b5803b0b4a 0x1fe2b3807f0a2d 0xec2d280770001 0xde4107834c80ef))))) (q (q (q (q (w 0xe6c19e86750882 0x16741fe816b034a 0xec09f80770ace 0x9604c8024830f) (w 0x61c0b7809d0a65 0x424012851700d6 0x16741fe857f0b4a 0x5ac0d2839b027e)) (q (w 0x9601d80770ace 0x405fc0bf0b39 0x1a6209fc03b0b4a 0x89413982d30d26) (w 0x9409f815f00fe 0xe6c01d80770ace 0xfaa012c16b034a 0x158c012403b829e))) (q (q (w 0x1174265866a80ef 0x8c435e824901ae 0x1c0203fc08d013e 0x84c10f408d87b6) (w 0xb14126824903ae 0xf6c1da814f0782 0x1174265867a813f 0x92406980cd055a)) (q (w 0x4bc01d80e7049a 0xed40a783c1058a 0xfc04f403b87b6 0x8c4012833d0cea) (w 0xe6c30880250076 0x16ec2fd802500fe 0x17d42f5858f0c12 0x9404986088077)))) (q (q (q (w 0x13e201dc5790076 0x3340bc407f848e 0x27e02680e88127 0xe9209fc1b50a91) (w 0x48c326416b8686 0x61e15a82a682f3 0x620b0c2b502c1 0x1c3c2684019889a)) (q (w 0x3f607e843e8317 0x17d203bc0770a4d 0x157414085bb008e 0xe041188249049a) (w 0x18241d48123075e 0xaa023c0250b1e 0x1824023802b8776 0x149a03bc077004a))) (q (q (w 0xe6c2fd807700e6 0xec015802480e7 0x7a015c60900e6 0x7e03b80850c9e) (w 0x5340ee81750321 0x1ac01dc22704c2 0xf5c03b8085003e 0x11c2fd802b001a)) (q (w 0x15c41ec8572801b 0x1cec1a7401f845e 0xf742fc402b867a 0xdec0c340478afa) (w 0xd8c01f80030702 0xff40f44003867a 0x19d41e6868480e7 0x1de000833d0736)))))))) (q (q (q (q (q (q (q (w 0x636006801f0001 0x20c7c5c10a3d 0x1622023c00d008e 0x418f83cd0006) (w 0x70c0394003856a 0xf141e38033057e 0x40c683d707fa 0xf120cfc00d067a)) (q (w 0x40c683fd07ae 0xf7429741af801a 0x1cc04282730216 0x6340d782bf0cae) (w 0x9402380010da6 0x11e0cf800d067a 0x1ce2f783d90bf1 0x42e2c383d90b11))) (q (q (w 0x15541838317030d 0x48c389839706c2 0xcf41ec85f1073a 0x1cc00041878002) (w 0x1dc2f2418d801a 0x34012818d030e 0x91c01a8092830f 0x4bc01580eb01ce)) (q (w 0xcdc1dc833d0132 0x5bc220402b804a 0xebc084806b06f2 0x11dc2a3852b0246) (w 0x11c0c383fd004a 0x24e1bc86a8806b 0xff404e802b0069 0x112a015c593030e)))) (q (q (q (w 0x19d438782810006 0x34012833d0736 0x6742e240038056 0x147c1ec8520801b) (w 0x61c0af8070804b 0x10fa001c003008e 0x53c09b402b829a 0x11e06680e6806b)) (q (w 0x90a038c0d301cd 0x2760a9822102ae 0x12ec3a3836f06c1 0x34c1b14109896e) (w 0x42625d810906de 0x14aa09bc03702e5 0xe3428c41538736 0x6421041578712))) (q (q (w 0xde403c416f8416 0xad415b836082e7 0x27e069809e830f 0xf5418f83430de1) (w 0xe6c1b3810f06c6 0xa6413d84ca831b 0xc5c27f419d853e 0x3a41d883070072)) (q (w 0x47430a816b00f2 0x180c2e1847701a2 0x6be0648612833f 0xd620d8c5ad0a5d) (w 0xa8c35841c38156 0x1b40de41cd828a 0x884109852c837b 0x75e1c4835683a3))))) (q (q (q (q (w 0x5ba0efc06b0cc5 0xd820b7c3e70666 0x10a417041e18852 0x56e0ad822483cb) (w 0x1c7a0f4c3690c4d 0x7d40de41f18722 0x1c0c3468166837b 0x51421f41fb84d2)) (q (w 0x81e1b4862e8407 0x8c265804108b9 0x88421682110426 0x53c37b830109f2) (w 0x4e4135402387be 0x93c0118596841b 0x5cc29540238252 0x164c0fd873904e2))) (q (q (w 0x114c0b6420f8b52 0x5cc28942138c7e 0x159c0fd873904e2 0x7ee1c283b282e7) (w 0x49a10ec1ed0539 0x14a093c6b50976 0x65c0934221811e 0x70c26c422d8762)) (q (w 0x18b41558647039a 0xa24100836904d6 0x117a0e1c5670406 0x1c417a86f1009e) (w 0x1ad404880eb008e 0x1c61cd83b1060e 0xc7403881f10a5d 0x144c00f8573076a)))) (q (q (q (w 0x15a41d783790386 0x15f42b2839b0aea 0x444135401f8ace 0x5cc2b3801f0387) (w 0x14b41bc80e2803f 0x38e0018307075e 0x1ec071852d00fd 0x2140f283630082)) (q (w 0xc1c1d78379006a 0xd60a783df0006 0x1fe2d4807b8386 0x1fa071c3f70119) (w 0x1fe00f820f073a 0x1ea0b9c36906b1 0x2dc0b9407b8736 0x14cc28b81738722))) (q (q (w 0x1ec0f2c119023a 0x6f203dc39b006a 0x1ad427383f70296 0x14c419682470876) (w 0xa2409a85010556 0x9ac10681cb0402 0x1c3c10982830406 0xebc1bc83b1060e)) (q (w 0x7c6068818c837b 0x18fc1cd870f0a2a 0xec4183871b037a 0x6f61cd83af06f2) (w 0x6f2013c221004d 0x6f600f807b0386 0x145a107c62d08d9 0xebc1bc820f03e2)))))) (q (q (q (q (q (w 0x1c3c38d83070762 0x7c03d857f0736 0x1fc0de81e5037a 0x1b426f828e803f) (w 0x139c24a814903ea 0xa0c19682470d6a 0x4d428482ab0a76 0x16cc2f3826b041a)) (q (w 0x147a036c3b1060e 0x804144806d03e2 0xebc1bc82030396 0x16cc2f383070762) (w 0x444082406d8736 0x17bc2ce857100da 0x21434b851e80db 0x5b203dc48f0e72))) (q (q (w 0x1b42c3807b0222 0xd200fc01f0b3a 0x15f41ce80358246 0x23c0cf406d803e) (w 0x151c107852b0ac6 0x164c354831306f2 0x1902036c01f00da 0xd40d882310722)) (q (w 0x94409540358736 0x1ee0cb86f109ce 0xac10781cb0a26 0xec41d7830706f2) (w 0xc4c29781290d6a 0x11c4387871b0aca 0x1441e8407f8736 0x4ae0508222820b)))) (q (q (q (w 0xebc1838197024e 0x1c3c38d80030762 0xd403f839b08e2 0xd600f806d0246) (w 0x1ad414f81f90de1 0xc1c0cb812b049e 0x179c00183af0762 0xe6c09185710b66)) (q (w 0xc1c35a807a80db 0x1ee1cd84710762 0x1b42c3820f031d 0x48c2f7839b0da2) (w 0x18da00fc01f006a 0x9fc10e4035859e 0x1b541bc86aa80db 0xe4408c854680ff))) (q (q (w 0x51203fc07f0daa 0xff435d81110d7e 0x49c08c8532824f 0xebc1d5832b0722) (w 0x1fc1cd86d506f2 0x1420e407f803e 0x1fc04986d4800b 0x43430d401f803e)) (q (w 0xd5a03fc3010d2a 0x1c82049c2cd06d2 0x1b8400f410d86d2 0x18cc2628226824f) (w 0x7dc37841498aca 0x93c14f829900ea 0xec40cb84bb0292 0x15f41cd86b5060e))))) (q (q (q (q (w 0x4a42ba85690006 0x1b9408d4149824e 0x1a9403dc07b04fe 0x4a42ba85690afa) (w 0x46e09381490a26 0xebc1d881970255 0x15a400183070257 0x48c352857d0aea)) (q (w 0xd4a08dc11b024e 0x26e25984f90136 0xc04d820f0afd 0xebc1bc811b07be) (w 0x12fc25584bb09c6 0x168435a83b1032e 0x6941cd83070e12 0x26e00f844d0b3a))) (q (q (w 0x6dc0d084230dd9 0x9540ca814b0376 0x26c11a81070966 0x12ec25184e309da) (w 0xc1c1d783b1032e 0xe6c2d087090d6a 0x167408d83df034a 0x26e08c801f089a)) (q (w 0x14cc001862b0c95 0x26e00f844d0136 0x1c14093c499070d 0x63401386f08293) (w 0xc1c1d8819705ea 0x9e1cd81250d6a 0xec40cb816b024d 0xe6c0018307075e)))) (q (q (q (w 0x168404d8517004e 0x113408d8709034a 0x26c28b811d003e 0x13e200fc01f089a) (w 0x9e0a7830103a2 0x39c074804d09fd 0x14432d404d80a6 0x49602886a08137)) (q (w 0xec20b6c2d70c45 0x7a42c9418d832e 0xebc1bc83370046 0x11c411640238252) (w 0x4a4183870f031f 0x7c19b8023032b 0x49c35440238236 0xcdc0cfc01f0006))) (q (q (w 0x5cc2a341a58046 0x60c242813682e7 0x102c0a583d109de 0x54410a41378316) (w 0xf3c217818300fa 0xa4403f8137076a 0xd8c1b0803f0526 0x2840b9407d84fe)) (q (w 0x1fe011801f034a 0xc1a050c70f0c05 0xed40c541378246 0xc2c1de814b0846) (w 0x1fa0a8c30f0e0a 0x1fe050801f026e 0x8c0b981230319 0x8e23b801f00fe))))))) (q (q (q (q (q (w 0x6e2026c04d05e9 0x14c25884e506a6 0x13418b836106ce 0x284295837d0136) (w 0x65418383af0762 0x1fe09483df030e 0x14c1d9810f0661 0x125417a804d098e)) (q (w 0xc23b807e809b 0x14e00f80230236 0x1fe0508187033e 0xdc401186ad0a55) (w 0x5ac03f801f075e 0x1f41d1410f80fe 0x14ac23884310cb2 0x1fc1a1810f025e))) (q (q (w 0x8c08d83df003e 0x1854295407d830e 0x8c1d88197062e 0x9cc016407f80fa) (w 0x5b2016c3910186 0x4bc2958521080e 0xf7c00f807d00fe 0x13da03ec0230236)) (q (w 0xeac28a8309060a 0x14ac2878151005a 0xbc41838111025e 0x46c1ef801f00fa) (w 0x1bba016c0530046 0x14438a80eb0dd6 0x164a026c3df009a 0x1460a3814f088e)))) (q (q (q (w 0xecc18483050785 0x4bc02680510292 0x14ac2e186030a8e 0xb41cd83990726) (w 0x46c1ef801f0006 0x63a011c0530046 0x7c08d81290736 0x8c2f785b30bce)) (q (w 0x7c001812a805b 0x17bc1cd85b30bce 0x7c0918023005a 0x1361cd818c805b) (w 0x17bc1cd81370059 0x111200fc023003e 0xdf41d7402383b6 0xf841e2402d8726))) (q (q (w 0x7c028c2cd07fa 0x2dc1668618803f 0x1f61eb872680a7 0xde4101817503bd) (w 0x198410684a1075e 0x1fe00f844d0416 0x10a404e852d0779 0xd9c1b080d501ae)) (q (w 0x17bc30184d3062e 0xcdc0018279027e 0x73c01683070762 0x16a412782990b2e) (w 0x16a4091817300fe 0xda4282409d80fe 0x2742c980bd001a 0xd0c2a7400d803e))))) (q (q (q (q (w 0xed41b086230782 0xbbc2cf82d5057e 0x18ac03583e705da 0xcac18383370b3a) (w 0x1964093409d8762 0xa0c04e85ad0502 0xebc0c6870f066e 0x2f401d409d860e)) (q (w 0x15fc03583e70077 0x196437284d281ab 0x1c3c14182810cd6 0xc1c04e80d501af) (w 0x7c001818d0762 0x36006807f066e 0x1ccc25a80bb09c1 0x48c315806b09f6))) (q (q (w 0x7c001800d0222 0x14d407b400d80fe 0x1134395407f86be 0x1ac1f282ee813b) (w 0xcac06ac2cd06d2 0x46e1bc83ab021f 0xce40eb83350029 0x13f4166836901aa)) (q (w 0x3408783b0802b 0x14c00a410f803e 0x43c08c811b0242 0x1b52006c01f001a) (w 0x113404e832b0542 0x1c7200ac3fd07c6 0x46400b405386d2 0x12d405d80b70e66)))) (w 0x4441b4806b09f6 0x361ce800c802f 0xd9c18b837d09fd 0x2761d883af060e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,9445804952204788613152),(3,572007736049934361),(4,1153027618821611673),(6,9335011852138423582807),(7,119860593524869),(9,119860593524871),(10,1139536612759511072),(11,117109331009569),(12,1139541010806177961),(15,1139527814988374103),(16,11342758033),(17,110621398517228527652814911),(18,1026904286045216792),(19,257522056647699677509469937670),(20,70126110063690805383889065),(21,1153060607593193646),(22,50033617797149),(24,125359158239381),(25,8707908163810620702888),(26,120960574726277),(29,76473118339241734306996360),(30,88859885128367218314510359),(32,3837314625581896466439),(34,125908847075476),(35,391830761445163027),(38,69824827482144),(40,16980418773),(41,959359639631347860),(42,1134991228871524484),(47,7674552683927042113669),(54,571992889958408224),(55,292766963879641105),(56,2576128489249105210419977379880985),(57,125352782274665),(58,14905541226988472623148),(59,4686017986907825938497),(60,6174728217),(61,2576128491365057436145502277312537),(62,129757741752425),(63,66498890031595290337804420),(64,1135000025098764425),(70,486445391383175204),(73,125908847075481),(77,184665178854596613),(78,144295343768161434545335031039120835133444),(79,391835709717291015),(80,876638),(81,1153051262549622958),(82,6235720159176139391109),(86,292768063793922065),(89,6308929565),(95,1026926276277772352),(96,990910679572783237),(99,70125667413868634723508306),(101,117110941851805),(103,14647097636780345917465),(106,1031441426616230041),(107,38386863125484789563932737),(110,1153027620231151791),(112,69824827531293),(113,1067409743313969188),(125,7969952794534355206277),(126,1153060607593136285),(127,1044953873960206470),(128,8043649699386536173714),(130,31435797845041965414162437),(132,551275048751903001356574278560723528859673),(133,1026919679208005684),(134,125908376821908),(137,47830702170132),(138,77380550686333686760734924),(143,7969930302377627345032),(146,238713322386694149),(147,262471399174598936929398964252),(160,1139516821416091817),(161,125908376821907),(162,139101174472878),(166,139100905971886),(169,83569259765784),(171,1139532216055480440),(172,722988418740655753939327975428),(173,103366241132713),(176,262474421489161483201370275844),(177,125906229338245),(181,6107619353),(183,9445872490257422188713),(184,1012661249297580966309670305796),(188,69824827490369),(191,141304223694912),(192,119860593524822),(194,12953534641),(195,6308945987),(198,572008835561676832),(204,121506840436823),(205,1153027620096835759),(206,122106193731489567527477280),(208,544994935452770340),(209,1153060605781156000),(212,1026924081684324520),(213,33551602663459632861003820),(215,83021651435585),(224,14905446628856040955950),(225,16980123681),(226,16040706222),(228,468430992873914404),(230,9334921799939770204295),(233,441403896880578610),(235,1139531116745236676),(236,1139540462862344349),(238,12483698857),(239,106114214838425),(240,54432134520902),(245,47832312815641),(247,139103590449316),(249,292758717542432797),(253,43985632755741),(257,1153060607593291950),(259,139102516781209),(260,9445872504002324045969),(268,1076417492459233350),(273,2150165702038314504837535380291612),(280,8523358268),(284,12953575596),(286,9445872482560639369390),(300,1134991228535906436),(309,16980123808),(321,8523595835),(340,761196308224721044),(348,2251609936497483573855380341899308),(349,108311694327940),(350,109411205955716),(355,1459212463857246212),(357,1044953875101622408),(366,7969930302377627287687),(367,13826056326),(379,112709740839044),(381,113809252466820),(383,120406322233476),(384,454896551270432809),(385,14942159953224739758086),(387,6308864032),(394,981901280825409620),(398,468430992672677920),(403,3837386660635610390535),(411,67),(416,32040297616812779986280454),(420,9298118379386046660742),(426,1044931881915711623),(430,35738288988177),(458,14610393321811133169730),(465,69826371084375),(477,139100368904345),(484,127558718496932),(490,572017632124526614),(509,200118431744044),(517,1648378493358686254),(530,423386199231766547),(552,5839167513),(554,1769950938648330244),(555,1787965337157812228),(556,414377898519330836),(557,9334921779597931872280),(558,1823994134176776196),(561,19948751844240868136501252),(567,1044928033289609351),(568,69825297129531),(571,95),(573,3252517),(576,3252519),(579,32038858743756181790359570),(580,1783483730447679532),(581,1010191111911886876312072634400),(584,753696),(586,14352044320389790793794),(591,35738289143837),(592,10470162465),(597,3252549),(602,972865490711109768),(606,3984965149811403989012),(607,14610298737421724516418),(614,292763115253374996),(619,17282012711237326575327518455906025508),(621,1026900988382969956),(622,125906699329705),(624,864771401797632064),(629,138548264091780),(632,80273342496854),(633,684627416702812184),(634,657604719426961424),(639,17614157431096058850378155918396276740),(648,207993875794555023565875363844),(652,119860593524856),(662,3099395315889445421062),(677,1044931881915850887),(680,84122774044792),(683,1026913079789002789),(689,47833118089236),(693,69823350931488),(715,292763116058705949),(726,69823350874141),(728,14610298740171107565634),(730,8560262111843518054532),(734,80273342496888),(736,69824827367449),(776,51682885672982),(778,5839044633),(779,382838957232504857),(783,972894629648466067),(786,119307280253012),(790,120960574496901),(794,689132664657707060),(797,117110606307475),(798,1153027620231151785),(799,1153060607593291957),(805,1139529467276009625),(808,139102516584605),(809,104465350074518),(811,47834460618772),(812,8523571262),(814,9445872504002324045993),(817,106114214838408),(818,972865490979594373),(829,3837377660034230853670),(834,69826371108929),(837,139103792046244),(839,12148121748),(843,47830903496724),(844,51682751021085),(847,69825163092000),(849,69824827408435),(855,468430992672694351),(857,106115557138606),(858,69825095532573),(861,140754468774076),(868,139101174407316),(869,69825095966752),(870,2064479),(872,14831829024),(874,140754468774108),(882,69825296998447),(884,4021795574921199894572),(893,6308986905),(894,486445941273698372),(901,108312969494662),(907,855781247254970502),(913,1139540462392541341),(915,129757943210197),(916,35738289143833),(918,1153051262549876912),(919,4362584124),(921,118757994471559),(923,117110136406169),(926,1031423831812808851),(930,720660063086346385),(935,117110136447109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2703892,get4 s2703892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2703892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2742d8832f03f5 0x115c22a846500ae 0xa202bc01b010e 0x82c1f382030cba) (w 0xde400ac015089a 0xa61d883af0656 0x7c28b8153042e 0x10c331409d801a)) (q (w 0x2c427981770466 0x145422d81410e9e 0x10e006801f0a2e 0x145c02181c30139) (w 0xb341744043801a 0xcdc06b409d87ca 0x14ac0c683070762 0x48c1ce8043001a))) (q (q (w 0xb5c111400d8086 0xc1c0f5816b0c2a 0x61c05083b1075e 0x7a021c00d0006) (w 0xa6021857f0052 0xcac00f80150b3d 0xa41d783790762 0x15c1a28510802b)) (q (w 0xd8c1b3801b0072 0xa60c380e901ce 0x5402185c10b25 0x9fc2054039801a) (w 0x13b411186590746 0x17e4026810900e2 0xc1c01c85f10b12 0x540c383b1075e)))) (q (q (q (w 0x561ce800d0006 0x9a40a0844d0c79 0x12404780e48073 0xf9c1b3819102c2) (w 0x5d4021c363068a 0x344130814d03ba 0x10fc20a844080af 0x2c427081770086)) (q (w 0x1ad40688057044e 0x3401c85a90a66 0x7c00a86510e9e 0x10e1d78379060e) (w 0x7c02180390b41 0x194c0a64043802a 0x15e123872904ee 0x6440bb84dd09b5))) (q (q (w 0xfdc20884150342 0x3ac21f84410092 0x89404280b1028e 0x3243a78057044e) (w 0x2841d7802906f2 0x7c0be80030086 0xe7400a8217001a 0xa401c859e8053)) (q (w 0x17e2021c015003e 0x10c050853d00f6 0x543288029001a 0x47401485b708ee) (w 0x10141d1400d801a 0x1c41958127083e 0x2841d883af060e 0x4a00ac39b031a))))) (q (q (q (q (w 0xbac19282df040e 0xda403580d503ae 0x71420c4013859a 0x5d40a2801902de) (w 0x1ac331820b089a 0x7c00683d7017e 0x341eb801f0026 0xe6c0c380148027)) (q (w 0x9ac08580730222 0x9401c820b089a 0xf5c00f8003017e 0x1c9a009c013001a) (w 0x341eb801307fa 0x11bc10281688027 0xbbc05582bb0a96 0xde4195862d00fe))) (q (q (w 0x1cc1cd83af0762 0x5c035836907ae 0x1ac01d801f001a 0x5600683d7003e) (w 0x5401285c100e5 0x32009c013001a 0x3600983fd00fa 0x4e06982d906cd)) (q (w 0x91200ac3450849 0x4c40374017850e 0x1abc18c81e08033 0x1664006859a803f) (w 0x160c0018584804b 0x60400183148053 0x3a400d80e68073 0xee000859a8037)))) (q (q (q (w 0xa2021c6b3044d 0x60a014c585001a 0x15e0a5808d036a 0x13c2037c0bb06b5) (w 0x13c2038c0a90172 0x13c203dc0d901b6 0x1a5a03ec05900c2 0xf6c18e407f8132)) (q (w 0x71c051408f876a 0x3a050c1a7037e 0x182a007c38f0716 0x17542f180a3801a) (w 0x6a40c240a98c12 0x1be167806e8163 0x18c19a811f00bd 0x8040a286ba80bf))) (q (q (w 0x2fe09680ea8173 0x2e206ac3a10d09 0xa42c740b9889a 0x8e01184488053) (w 0xde406bc3a10df5 0xa6014859081cb 0x14e200fc317003d 0xb1a048c51d0122)) (q (w 0x10a401e4109803a 0x169a01ec36706c2 0xc28e410b8b82 0xc2b7410f8a36) (w 0xc2ef41198ada 0x27c22b411b8ba2 0x9940ad411f8136 0x4ae22686ba8243)))))) (q (q (q (q (q (w 0x6aa098c44d0405 0xf6c02b413787da 0x17dc1ec85ec80af 0x50600185c8827f) (w 0x526001800d0b95 0x3a40a5c12d0a19 0x77c294804900d2 0x54611980c90cc6)) (q (w 0xe0422b85b1018d 0x3340698049003a 0xafc07380eb069e 0xcf42df85ff0cae) (w 0xd1c06f836b07ae 0x13fa00ec6070002 0xebc01f831706f6 0xd8418383b10c22))) (q (q (w 0x25c19e85bf0bfe 0x122c19e8170807f 0x22c01f83990726 0x16fc2ff801d012e) (w 0x181a00ec11d067a 0xfe30585f700ee 0x2600480b30a89 0x1de2bd83dd0bed)) (q (w 0x401f85a70012 0x182c1cd801d0a52 0x1dc00040098c0e 0x384305403f8c0e) (w 0xd54275408b8a8a 0x29415480a70102 0x22c09a86110192 0x24227803f0416)))) (q (q (q (w 0x41eb860b0736 0x2600e85290c0e 0x15200ec06304b1 0x187c00e403f8cca) (w 0x7605e80f700a6 0x36c39b870b06b5 0xda400e80bd01b2 0x174c00485e0803b)) (q (w 0x124200ec01d00a7 0x7b424440818222 0x5400d81608117 0xe7408e861501a2) (w 0xcec034809c8037 0x27623b80b2812f 0x82c13480b90161 0x29404082b0814b))) (q (q (w 0x10fc1bc844d04d2 0xae2040c269089a 0xa0c18383b10366 0x15ac06a86e50cb2) (w 0x2961408123053a 0xd22053c2690051 0x10e35980430c76 0x34090823902a1)) (q (w 0x2ce08985448163 0x2c40ba81770085 0x32c0594043801a 0x14b2058c01d0a52) (w 0x68419381c9061a 0x39402240b38bda 0x21c11481470166 0xd1c30580b1010a))))) (q (q (q (q (w 0x7429480cb0a8a 0x181c2bd80770bee 0x340a040778bc2 0x2ce15287168163) (w 0x171c2ab809908b1 0x31e226863e8173 0x1784029804300ed 0x7429440438052)) (q (w 0xa4040804280ef 0x8e4200843c8103 0x1e405c40cb889a 0x51406540b9821e) (w 0xde409840cb8512 0x34e1838126819b 0x23c001807902d6 0x17e41ce81eb023a))) (q (q (w 0x15f42f785e30a56 0x1762047c6030b86 0x35c28e40d58292 0x23c06680b9001a) (w 0x1134065863d0102 0x364059408f8256 0x4c41bb81010022 0x9ac1558185002e)) (q (w 0x1134065863d011e 0x46065844d01ba 0x15bc2eb85570119 0x6840a78118802f) (w 0x35400b800d0162 0x23605885d6802f 0x15bc22284270601 0xf542ea408f8bc6)))) (q (q (q (w 0x324047800d0006 0x10140f18233011a 0x9ac0888477000a 0x32c226801707ee) (w 0x440a28201048e 0xff401940058102 0x20410b800507c2 0x4ea002c01104da)) (q (w 0x68c0ba81df0042 0x441378145000a 0xc340844005889a 0x672008c1a10392) (w 0x5e22e806d0382 0x8629b80030a71 0xce2cc80030b35 0x15ea046c2cf01fd))) (q (q (w 0x292047c579000a 0x30c01440a58742 0x2d605a80288167 0x2e62ff800d0b99) (w 0xa2061c2290051 0x2f401440c9844e 0x32e1158028817b 0xa2062c0c50051)) (q (w 0x57c01440cd82ba 0x38610b816481bb 0xa2073c21702d1 0x1a3c01440ff84e6) (w 0x4260a680288203 0xa2087c6c90051 0x58c01441138e7a 0x4861dd80288233))))))) (q (q (q (q (q (q (w 0xa2015c02b0051 0x7401441278c76 0x4ae39b8028803b 0xa203bc0770051) (w 0xd4014407180e2 0xa60638028806b 0x11a063c3770205 0x122404f84570606)) (q (w 0x1b404d827b00ea 0x26e094849f03e6 0x47a023c087008d 0x22023c0470b76) (w 0x2f406440098006 0x21c05385e0810f 0x46403d40878b36 0x1cbc14085e280f7))) (q (q (w 0x91c0644087810e 0x14e2043c0bd010e 0x32405a809d813a 0x29e12380870b8e) (w 0x45c07880b50a71 0x15ac2f140c98222 0x44c03e80a70192 0x36c03880c280fb)) (q (w 0x1d12038c0dd00fa 0x6428380b50266 0x29c038856f00f6 0x1c604385c7013a) (w 0x177c03880810b35 0x1ee05b810c80e3 0xbbc172805b0579 0x1ec25083b280fb)))) (q (q (q (w 0xcec049832b06f2 0x50c03783e100fa 0xf1203dc2cd06d2 0x52c294407d87fa) (w 0x14740968506810f 0x1b32043c087001a 0x21c19583b100a2 0x14a2043c07b0676)) (q (w 0x1e42f04093801a 0x1c2d3407986f2 0x1e4294409d8bc2 0x1e603d82cd03de) (w 0x394053c07b0a51 0x133205ac3470152 0x1401285390122 0xd1c05a800d0722))) (q (q (w 0x1e603c814700f6 0x182c1bc809d0a51 0x2762ed80a48123 0x24400680250152) (w 0x1ec1a38081066e 0x2fc27a407980f2 0x1a8c10f409189e6 0x14a205ac5e105aa)) (q (w 0x25c02484a101d6 0x1ec05780b505d2 0xff40a38085010e 0xffc07083470152) (w 0xf2401782cd078a 0x12404840af87c2 0x2bc15e82e9012e 0x384042808700f6))))) (q (q (q (q (w 0xbc16683c507fe 0xba2024c3e10792 0x384024805d016a 0xbc05483fd07fe) (w 0xd1c1e483c5028e 0x21404383e1059a 0x182a017c079008a 0x14a42f085a70b82)) (q (w 0x144017808100f6 0x1161ce85de805f 0xf84166807d0c0d 0x5ac00d402f805e) (w 0x15a42ba80a48037 0x1262be808f0ace 0x109c123861701fd 0x5a028c4450882))) (q (q (w 0xcdc0524017824a 0x175400185e280f3 0x5e19380168007 0x12203ec1930091) (w 0x37402440858416 0x23e087801c810f 0x2f4040811b0039 0xf74000401d811e)) (q (w 0x16602c8048811f 0x1462048c157087d 0xbfc17d84f1001a 0xbfc01c84eb05ee) (w 0xe627582fb05ee 0x2e204bc3e70091 0xda403740a98012 0x2be0fe804880df)))) (q (q (q (w 0x12205ac3e30091 0x19402440b983fe 0x1a6034804880cb 0x122035c06b0091) (w 0x174024406180c2 0x2f6066804880bb 0x12205fc1750091 0x64402440c382ee)) (q (w 0x3260be817a8093 0x11a066c17d02cd 0x2140244047825e 0x9c216804081bb) (w 0xda404640278436 0x25c176400b8016 0x2ac07a404180d6 0x3e406d8038811b))) (q (q (w 0x36404640e1896a 0x14a4006851a811b 0x3e00780c081cb 0x4f2060c0bd0255) (w 0x19607b80f500ca 0xe2070c0fb01c1 0x37206dc0db01b2 0x3ae02e80970186)) (q (w 0xe2078c02f027d 0x166202cc05900c2 0xdbc0e9403b8076 0x3ee16a821880c3) (w 0x14a2016c1290059 0xc1c00d4103823a 0x9e0a780268037 0xb2a05dc0bb0071)))))) (q (q (q (q (q (w 0x292086c09700d6 0x66a087c5ab0b9a 0x5fc36a40af815e 0xff439681568227) (w 0x5fc0428113016a 0x8e411e4113851a 0x1a406e8209017e 0x4ec04280970676)) (q (w 0x2ac02c406984d6 0xe4405780fc81bb 0x5fc034817f04de 0x1a62d286070236) (w 0x181c1c880e303b1 0x17ac0a781eb0a86 0x17d403f85d1005e 0x177c293811d0b4a))) (q (q (w 0x1d4056406980d2 0x13c22b845d0912 0x149c2b18068809f 0x12c02740758bbe) (w 0x53c1ed80168097 0x118a00bc12f0112 0x934124804b0026 0x5c068823101d2)) (q (w 0x1142fd85bb0bea 0xbc2f58089012a 0x182403a80990ba2 0x1a4293812f0bbe) (w 0x2c05080e68027 0x5fc035809700fa 0x16940898013010a 0xccc16e40178236)))) (q (q (q (w 0x73421f80910062 0x154407b80ab0072 0x9ac1b4802f00de 0x8ca018c0130236) (w 0x31c0d682870192 0x3b42de808306b2 0xc4031805b01de 0x9ac09a811b06d2)) (q (w 0x181c0bf80170026 0x2ac05d40178b4a 0x1744312864a8063 0x16b400486070a86) (w 0x182400b80130bbe 0x5e06c80588027 0x116294807b0bd9 0x17da025c0d3075d))) (q (q (w 0x3429c404f81aa 0xe5401140598a8a 0x142cf402389d2 0x142cd405b8bee) (w 0x1be002859880d3 0x4a03ac04f0025 0x16bc04e407d80d2 0x24006806e80ff)) (q (w 0x176a041c01300fa 0x16bc05240858152 0x21403c80828113 0x342f140838026) (w 0xe04180030026 0xe6c2ff81030035 0x182c03a80030bc2 0x7c1d840038006))))) (q (q (q (q (w 0xc28e401b8732 0x4c0018092803f 0xc004851b003e 0x240724003803e) (w 0x3d406e80f8803f 0xc07080170006 0xc601880f6802f 0x1d62f180a30025)) (q (w 0x3ac00585b50061 0x2e1b4806b012e 0x43402080fb0229 0xec4227832b012e) (w 0x3c402780750736 0x44406f804500f6 0x4c0068369002e 0x2e001800b0006))) (q (q (w 0x1a4005807f00e9 0x2e009800b0bc2 0x1e400580090ba9 0x2c0298033010a) (w 0x1402940178026 0x16009800b002e 0x5e002807f0bc5 0x1400b807d00a5)) (q (w 0x1fc03440058016 0x2e2f185e10026 0x3e167805f001d 0x2c00680df014d) (w 0x4200bc0030026 0xdc24483410956 0x624126824903aa 0x7e400c835d0cf6)))) (q (q (q (w 0x4c00585ff0002 0x152008c005029e 0x19c07980d9001e 0x143409980b706d2) (w 0xc00b85ed0022 0x4c005800d00b2 0x3d4046803e801f 0x2dc2d3813506d2)) (q (w 0xc009800b001a 0x18c01c400f801e 0xda404680e10e66 0x3c02c80128023) (w 0x10ac10884d6801f 0x53c013830105e2 0x4a42cb804503da 0x37c19b802d049e))) (q (q (w 0x3400280010006 0x5e009800b001e 0x94c08386e90979 0xc1c1be832d004e) (w 0x14341ce83af0762 0x11400881110272 0xc06f83370b4e 0x3c00680050002)) (q (w 0xe00b80130016 0xc2e680790ba9 0x3e009800b0002 0x3c008c06f0ba5) (w 0x2c00980010006 0x141ee804e8007 0x1c8a001c0030026 0x1472002c00301fe)))))))) (q (q (q (q (q (w 0x32a005c00300e2 0xc059400f8006 0x5e00180c48027 0x18d200cc00301fd) (w 0xc08040278006 0xce00181088063 0x48201bc003090d 0xc015403f8006)) (q (w 0x10600181268057 0x4aa022c00302b1 0xc03b40558006 0x10e001804280b3) (w 0xd202fc0030101 0xc01440358006 0x18e00180868053 0x2f200ec0030039))) (q (q (w 0xc06040678006 0x1a608d80528007 0xbc02980b50d15 0x22c14e406380c6) (w 0x173405285d480df 0x2c19b802f0012 0x2142e0808880e3 0x1c401780530236)) (q (w 0x1d62e085c680a7 0x14c2ea84510bc5 0x149a029c071005e 0x1c60318521011e) (w 0xbc2cc801d0a35 0xf7401d407780a6 0x1c400e859f0b4a 0x1dc0298063005e)))) (q (q (q (w 0xbc2e3400b8016 0x12fc2038050803b 0xc1c1bc80cf0a66 0x47436583fd0d32) (w 0x16542d383a101ae 0x14c2cf806300a6 0x2c2ef85db00be 0xbc008400b803a)) (q (w 0xf7402d401180a6 0x14c03180110002 0x2e005802f00d2 0x2c2ea80090bc6) (w 0x1fc2cd400b805e 0x5c033800e8023 0x4200bc0410072 0xfea008c5df00be))) (q (q (w 0x1140e486fd02aa 0xf416a82e9057e 0xcac23d848109be 0x25c03584bf092a) (w 0x6c01683070762 0x2141cd83d9076a 0xfc01080b10246 0x94027800b001a)) (q (w 0x1640048337003e 0x36c31280648037 0x1744013803f0006 0x164004801b0a4e) (w 0x3408540038022 0x6c03a85988037 0x1054024401b8012 0xac00b844100ba))))) (q (q (q (q (w 0x5a00ec0970066 0x106c20f805d0872 0x7405c81e70092 0x7608d8233012e) (w 0x2fc0618033002d 0xcac1bc801c802f 0x169409781790d3e 0x6bc008811b002e)) (q (w 0x6c30380110b4a 0x18b2001c0110006 0x15401880cd0da2 0x169429380270246) (w 0xc1cd8059001a 0x5e00580110012 0xd841e78057006d 0xd0c32c83a300c2))) (q (q (w 0x12fa00dc3b50736 0xc1c004804b023e 0x41422b401d825e 0xe8c00d8023026e) (w 0x1c183801d0862 0x27c00a8471009a 0x17fc2df83df00da 0x4bc1cd86070bda)) (q (w 0x100400240078016 0x5601a80cc800b 0x3c0058391000a 0x91c04d40058032) (w 0x6420084408033 0x5400685bb0bf6 0x4bc0f940158016 0x4bc36880148037)))) (q (q (q (w 0x9ec24440158736 0x54007401d84fe 0x16ec00285430032 0x1ba002c00d0bf6) (w 0x6c097809b0496 0x150c023801b003a 0x17ec2dd80050026 0x440038011001a)) (q (w 0x169400685a6800b 0xc0088017000a 0xc08785988007 0x181a001c0110012) (w 0x66401440058086 0x44001800504d6 0x182a002c5e30007 0x16002800d0006))) (w 0x175403980010bc5 0x18240058003000a 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h48 h58 h59 h62 h64 h81 h91 h92 h100 h112 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703892 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1217 120),(R u120 Z2794 120),(R Z4159 u62 62)⟩,⟨(R u65 Z437 65),(R u15 Z1563 15),Z3501,(R u65 Z437 65)⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1901 101),Z3901,(R (R Z666 u69 69) u79 79)⟩,⟨Z1001,(R u48 Z2340 48),Z4036,Z1001⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2911 120),(R u1 Z43 1)⟩,⟨Z480,Z1634,Z3602,Z480⟩,⟨(R u48 (R u15 Z786 15) 48),(R u37 Z1971 37),(R Z3933 u115 115),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u21 Z1053 21),(R u48 (R u15 Z2392 15) 48),Z4073,(R u21 Z1053 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1467 21),(R (R Z3209 u122 122) u125 125),(R u1 Z104 1)⟩,⟨Z503,Z1729,Z3666,Z503⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),Z3956,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2565 u58 58) u178 178),(R Z4100 u62 62),(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1533,Z3328,Z181⟩,⟨Z566,(R u100 Z1855 100),Z3811,Z566⟩,⟨Z925,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4013 u62 62),Z925⟩,⟨(R u85 Z1157 85),(R u120 (R u100 Z2685 100) 120),(R (R Z4131 u62 62) u107 107),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1224 120),Z2824,(R (R Z4166 u124 124) u127 127)⟩,⟨Z462,(R u91 Z1584 91),Z3521,Z462⟩,⟨(R Z695 u142 142),(R u37 Z1908 37),Z3910,(R Z695 u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2361,(R Z4043 u115 115),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2926 57),(R u65 Z64 65)⟩,⟨Z488,(R Z1653 u92 92),Z3632,Z488⟩,⟨(R u48 Z793 48),(R u101 Z1997 101),(R Z3938 u62 62),(R u48 Z793 48)⟩,⟨(R u85 Z1062 85),(R u15 Z2401 15),(R Z4078 u127 127),(R u85 Z1062 85)⟩⟩,⟨⟨Z141,Z1501,(R (R (R Z3234 u59 59) u64 64) u191 191),Z141⟩,⟨Z512,(R Z1735 u36 36),Z3690,Z512⟩,⟨Z894,Z2122,Z3981,Z894⟩,⟨(R u85 Z1111 85),(R (R Z2591 u113 113) u122 122),Z4116,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1539,Z3359,(R u100 Z186 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1867 100),Z3821,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z934 u81 81),(R u100 Z2264 100),Z4020,(R Z934 u81 81)⟩,⟨Z1180,Z2700,Z4143,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R u120 Z2896 120),(R u65 Z25 65)⟩,⟨Z471,Z1609,Z3546,Z471⟩,⟨Z777,(R u37 Z1914 37),Z3920,Z777⟩,⟨(R Z1040 u92 92),Z2374,(R Z4048 u62 62),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u123 (R u91 Z1387 91) 123),(R u57 Z3117 57),(R u65 Z70 65)⟩,⟨Z495,(R Z1658 u92 92),Z3641,Z495⟩,⟨(R u48 Z797 48),(R (R Z2034 u36 36) u56 56),Z3944,(R u48 Z797 48)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R Z4084 u107 107),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z155,Z1514,Z3317,Z155⟩,⟨(R u15 Z519 15),(R u100 Z1754 100),Z3742,(R u15 Z519 15)⟩,⟨Z899,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3990,Z899⟩,⟨(R u21 Z1132 21),(R (R Z2615 u59 59) u179 179),(R Z4121 u124 124),(R u21 Z1132 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1544,Z3417,(R Z323 u5 5)⟩,⟨(R Z612 u92 92),(R u37 Z1873 37),Z3854,(R Z612 u92 92)⟩,⟨(R Z957 u27 27),(R u37 Z2284 37),Z4026,(R Z957 u27 27)⟩,⟨Z1190,(R u37 (R u21 Z2720 21) 37),(R Z4148 u115 115),Z1190⟩⟩⟩,⟨⟨⟨Z35,Z1296,(R u120 Z2907 120),Z35⟩,⟨Z475,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3560,Z475⟩,⟨(R u48 (R u15 Z781 15) 48),(R u37 Z1960 37),Z3927,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u21 Z1046 21),(R u48 Z2387 48),Z4068,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1456 21),Z3199,(R u1 Z92 1)⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),Z3651,Z499⟩,⟨Z820,(R u100 Z2050 100),(R Z3951 u107 107),Z820⟩,⟨(R u21 Z1083 21),Z2541,Z4092,(R u21 Z1083 21)⟩⟩,⟨⟨Z175,(R Z1525 u62 62),Z3322,Z175⟩,⟨(R u91 Z541 91),Z1785,Z3756,(R u91 Z541 91)⟩,⟨Z904,(R (R Z2166 u105 105) u122 122),(R Z4003 u115 115),Z904⟩,⟨(R u21 Z1142 21),Z2649,(R (R Z4126 u107 107) u115 115),(R u21 Z1142 21)⟩⟩,⟨⟨Z401,(R u15 Z1556 15),Z3449,Z401⟩,⟨(R Z616 u92 92),(R u101 Z1892 101),Z3871,(R Z616 u92 92)⟩,⟨(R u91 Z979 91),Z2329,(R Z4031 u124 124),(R u91 Z979 91)⟩,⟨Z1199,(R (R Z2774 u56 56) u62 62),(R (R Z4153 u115 115) u127 127),Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1219,Z2804,(R Z4160 u127 127)⟩,⟨(R (R Z455 u89 89) u105 105),(R u15 Z1569 15),Z3505,(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R Z1904 u69 69) 101),Z3903,(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u48 Z2342 48),Z4039,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),Z1331,(R u57 Z2923 57),(R u1 Z44 1)⟩,⟨Z481,Z1635,Z3603,Z481⟩,⟨(R u48 (R u15 Z787 15) 48),(R u37 Z1972 37),Z3934,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u21 Z1057 21),Z2394,Z4074,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),(R Z3210 u122 122),(R u65 Z116 65)⟩,⟨Z504,Z1730,Z3668,Z504⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),(R Z3958 u124 124),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),(R (R Z2567 u58 58) u178 178),(R Z4101 u127 127),(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1536,Z3351,(R u100 Z182 100)⟩,⟨Z570,(R u100 Z1857 100),Z3816,Z570⟩,⟨Z929,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4015 u127 127),Z929⟩,⟨(R u85 Z1168 85),(R u120 Z2686 120),(R (R Z4132 u107 107) u127 127),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1226 120),(R Z2829 u56 56),(R (R Z4167 u62 62) u127 127)⟩,⟨Z463,(R (R Z1603 u79 79) u127 127),Z3522,Z463⟩,⟨Z723,(R u37 Z1910 37),Z3913,Z723⟩,⟨(R Z1036 u92 92),Z2362,Z4044,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1339 u89 89) u122 122),(R u57 Z2927 57),(R u65 Z65 65)⟩,⟨Z489,(R Z1654 u92 92),Z3635,Z489⟩,⟨Z794,Z2011,(R Z3939 u127 127),Z794⟩,⟨(R u85 Z1064 85),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z4081,(R u85 Z1064 85)⟩⟩,⟨⟨Z146,Z1503,(R (R (R Z3236 u59 59) u64 64) u191 191),Z146⟩,⟨(R u15 Z513 15),(R u100 Z1749 100),Z3691,(R u15 Z513 15)⟩,⟨Z896,Z2135,Z3983,Z896⟩,⟨Z1129,(R Z2593 u122 122),(R Z4117 u115 115),Z1129⟩⟩,⟨⟨(R u100 Z187 100),Z1540,Z3388,(R u100 Z187 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1868 100),Z3823,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z936,(R (R (R Z2272 u107 107) u112 112) u124 124),Z4021,Z936⟩,⟨Z1182,(R u37 (R u21 Z2710 21) 37),(R Z4145 u124 124),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),(R u120 Z2899 120),(R u65 Z27 65)⟩,⟨Z472,Z1614,Z3547,Z472⟩,⟨(R u15 Z778 15),(R u101 Z1936 101),Z3922,(R u15 Z778 15)⟩,⟨(R Z1041 u92 92),(R u48 Z2383 48),(R Z4049 u127 127),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u57 Z3118 57),(R u65 Z71 65)⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z3644,Z496⟩,⟨Z814,(R u120 (R u100 Z2043 100) 120),Z3946,Z814⟩,⟨(R u21 Z1078 21),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z4087,(R u21 Z1078 21)⟩⟩,⟨⟨Z158,Z1517,Z3318,Z158⟩,⟨Z521,Z1763,Z3746,Z521⟩,⟨Z901,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3995,Z901⟩,⟨(R u21 Z1133 21),(R (R Z2616 u59 59) u179 179),(R Z4122 u62 62),(R u21 Z1133 21)⟩⟩,⟨⟨Z363,Z1545,Z3420,Z363⟩,⟨Z613,(R u37 Z1879 37),Z3866,Z613⟩,⟨(R Z962 u27 27),(R u37 Z2285 37),(R Z4027 u115 115),(R Z962 u27 27)⟩,⟨Z1193,(R u101 (R u85 Z2736 85) 101),(R Z4149 u115 115),Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2908 120),(R u1 Z37 1)⟩,⟨Z476,(R (R Z1630 u64 64) u160 160),Z3598,Z476⟩,⟨(R u15 Z783 15),(R u37 Z1961 37),Z3929,(R u15 Z783 15)⟩,⟨(R u21 Z1048 21),(R u48 Z2388 48),(R Z4069 u107 107),(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1458 21),(R (R Z3205 u122 122) u125 125),(R u1 Z100 1)⟩,⟨Z500,(R u101 (R u65 Z1692 65) 101),Z3661,Z500⟩,⟨(R (R Z825 u79 79) u112 112),(R u120 (R u100 Z2056 100) 120),Z3953,(R (R Z825 u79 79) u112 112)⟩,⟨(R u21 Z1085 21),Z2551,(R Z4097 u124 124),(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1527,Z3323,(R u100 Z176 100)⟩,⟨(R u91 Z546 91),(R Z1788 u36 36),Z3765,(R u91 Z546 91)⟩,⟨Z920,(R (R Z2167 u105 105) u122 122),Z4005,Z920⟩,⟨(R u21 Z1144 21),Z2651,(R Z4127 u107 107),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1557,Z3491,(R u1 Z408 1)⟩,⟨(R Z617 u92 92),(R u101 Z1894 101),Z3872,(R Z617 u92 92)⟩,⟨(R (R Z985 u81 81) u115 115),(R u48 Z2330 48),(R Z4032 u62 62),(R (R Z985 u81 81) u115 115)⟩,⟨(R Z1206 u56 56),(R (R Z2777 u56 56) u62 62),(R Z4156 u124 124),(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z1221 120),Z2806,(R Z4161 u127 127)⟩,⟨Z459,(R u15 Z1573 15),Z3506,Z459⟩,⟨Z683,(R u37 Z1906 37),Z3905,Z683⟩,⟨(R (R Z1013 u28 28) u148 148),(R u48 Z2344 48),(R Z4040 u107 107),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2924 57),(R u1 Z45 1)⟩,⟨Z484,Z1640,Z3604,Z484⟩,⟨(R u48 Z790 48),(R u101 Z1985 101),Z3935,(R u48 Z790 48)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2395 15),(R Z4076 u124 124),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1496 u89 89) u125 125),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z125 65)⟩,⟨Z505,Z1732,Z3670,Z505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2080 57),(R Z3959 u62 62),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),(R (R Z2588 u113 113) u122 122),(R Z4102 u127 127),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1537,Z3352,Z184⟩,⟨(R (R Z587 u44 44) u140 140),(R u100 Z1865 100),Z3817,(R (R Z587 u44 44) u140 140)⟩,⟨(R Z930 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4017,(R Z930 u81 81)⟩,⟨(R u85 Z1169 85),(R u100 Z2689 100),(R Z4141 u115 115),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1227 120),(R Z2830 u56 56),(R u65 Z21 65)⟩,⟨Z469,Z1606,Z3524,Z469⟩,⟨(R u15 Z730 15),(R u37 Z1911 37),(R Z3916 u62 62),(R u15 Z730 15)⟩,⟨(R Z1037 u92 92),Z2372,Z4045,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1340 u92 92) u122 122),(R u57 Z2928 57),(R u65 Z67 65)⟩,⟨Z491,(R Z1655 u92 92),Z3637,Z491⟩,⟨(R u48 Z795 48),(R u48 Z2020 48),Z3941,(R u48 Z795 48)⟩,⟨(R u85 Z1066 85),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z4082,(R u85 Z1066 85)⟩⟩,⟨⟨Z149,Z1511,(R u120 Z3305 120),Z149⟩,⟨Z516,(R u100 Z1752 100),Z3694,Z516⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3987,Z897⟩,⟨(R u21 Z1130 21),Z2600,Z4118,(R u21 Z1130 21)⟩⟩,⟨⟨Z261,Z1541,Z3412,Z261⟩,⟨Z596,(R u100 Z1869 100),Z3824,Z596⟩,⟨Z943,(R u37 Z2278 37),Z4023,Z943⟩,⟨Z1187,(R u37 (R u21 Z2716 21) 37),(R Z4146 u62 62),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1256 u27 27),(R u120 Z2900 120),(R u65 Z32 65)⟩,⟨Z473,Z1620,Z3557,Z473⟩,⟨(R u15 Z779 15),(R u101 Z1937 101),Z3923,(R u15 Z779 15)⟩,⟨(R u21 Z1044 21),(R u48 Z2385 48),Z4065,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),(R u57 Z3124 57),(R u1 Z90 1)⟩,⟨Z497,(R u37 (R u1 Z1672 1) 37),Z3645,Z497⟩,⟨Z815,(R u100 Z2044 100),Z3948,Z815⟩,⟨(R u21 Z1080 21),(R u57 Z2490 57),Z4088,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1522 u62 62),Z3319,(R Z163 u36 36)⟩,⟨(R u15 Z525 15),Z1765,Z3747,(R u15 Z525 15)⟩,⟨Z902,Z2161,(R Z3997 u107 107),Z902⟩,⟨(R u21 Z1140 21),(R (R Z2618 u59 59) u179 179),(R Z4123 u127 127),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z378 u136 136),Z1546,Z3445,(R Z378 u136 136)⟩,⟨(R Z614 u92 92),(R u37 (R Z1888 u5 5) 37),Z3868,(R Z614 u92 92)⟩,⟨(R u91 Z967 91),(R Z2299 u173 173),Z4028,(R u91 Z967 91)⟩,⟨Z1194,(R u101 (R u85 Z2742 85) 101),(R (R Z4151 u115 115) u124 124),Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2909 120),(R u1 Z39 1)⟩,⟨Z478,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3599,Z478⟩,⟨(R u48 (R u15 Z784 15) 48),(R u37 Z1969 37),(R Z3930 u107 107),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u21 Z1049 21),(R u48 (R u15 Z2389 15) 48),Z4071,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1462 21),(R (R Z3206 u122 122) u125 125),(R u1 Z102 1)⟩,⟨Z501,(R u101 (R u65 Z1698 65) 101),Z3663,Z501⟩,⟨(R (R Z827 u79 79) u112 112),(R u57 Z2067 57),(R Z3954 u115 115),(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1102 u150 150),(R (R Z2562 u58 58) u178 178),(R Z4098 u124 124),(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z177 100),Z1529,Z3325,(R u100 Z177 100)⟩,⟨(R (R Z560 u79 79) u107 107),(R u100 Z1798 100),Z3773,(R (R Z560 u79 79) u107 107)⟩,⟨Z923,(R (R Z2168 u105 105) u122 122),Z4006,Z923⟩,⟨(R u21 Z1145 21),Z2656,(R Z4128 u107 107),(R u21 Z1145 21)⟩⟩,⟨⟨(R u1 Z420 1),(R u15 Z1561 15),Z3498,(R u1 Z420 1)⟩,⟨(R u15 Z622 15),(R u101 Z1896 101),Z3896,(R u15 Z622 15)⟩,⟨Z989,(R u48 Z2333 48),(R Z4033 u127 127),Z989⟩,⟨Z1213,(R u120 Z2790 120),(R Z4157 u124 124),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z1223 120),Z2823,(R (R Z4165 u62 62) u124 124)⟩,⟨Z460,(R u91 Z1580 91),Z3517,Z460⟩,⟨Z690,(R u37 Z1907 37),(R Z3908 u107 107),Z690⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2354 u62 62),Z4042,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2925 57),(R u65 Z63 65)⟩,⟨Z486,Z1641,Z3613,Z486⟩,⟨(R u48 Z792 48),(R u101 Z1987 101),(R Z3937 u124 124),(R u48 Z792 48)⟩,⟨(R u85 Z1060 85),Z2399,(R Z4077 u62 62),(R u85 Z1060 85)⟩⟩,⟨⟨Z139,Z1500,(R (R (R Z3233 u59 59) u64 64) u191 191),Z139⟩,⟨Z507,(R Z1734 u36 36),Z3689,Z507⟩,⟨Z883,Z2117,(R Z3960 u127 127),Z883⟩,⟨(R u85 Z1109 85),(R (R Z2589 u113 113) u122 122),(R Z4114 u107 107),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1538,Z3357,(R u100 Z185 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1866 100),Z3820,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4019,(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),(R u120 (R u100 Z2692 100) 120),Z4142,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1228 120),(R (R Z2858 u115 115) u127 127),(R u65 Z23 65)⟩,⟨Z470,Z1608,Z3525,Z470⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z1913 37),Z3918,(R (R u15 Z748 15) u143 143)⟩,⟨(R Z1039 u92 92),Z2373,(R Z4047 u124 124),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u123 (R u91 Z1386 91) 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z69 65)⟩,⟨Z492,(R Z1657 u92 92),Z3639,Z492⟩,⟨(R u48 Z796 48),(R u48 Z2026 48),Z3943,(R u48 Z796 48)⟩,⟨(R u85 Z1068 85),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R Z4083 u107 107),(R u85 Z1068 85)⟩⟩,⟨⟨Z152,Z1512,(R (R (R Z3313 u112 112) u124 124) u127 127),Z152⟩,⟨(R u15 Z517 15),(R u100 Z1753 100),Z3696,(R u15 Z517 15)⟩,⟨Z898,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3989,Z898⟩,⟨(R u21 Z1131 21),Z2613,Z4119,(R u21 Z1131 21)⟩⟩,⟨⟨Z284,Z1542,Z3415,Z284⟩,⟨Z602,(R u100 Z1870 100),Z3825,Z602⟩,⟨Z946,(R u37 Z2281 37),(R Z4024 u107 107),Z946⟩,⟨Z1188,(R u37 (R u21 Z2719 21) 37),(R Z4147 u127 127),Z1188⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1288,(R u120 Z2906 120),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z474,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3559,Z474⟩,⟨(R u15 Z780 15),(R u37 Z1959 37),Z3925,(R u15 Z780 15)⟩,⟨(R u21 Z1045 21),(R u48 (R u15 Z2386 15) 48),Z4066,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),(R Z3129 u62 62),(R u1 Z91 1)⟩,⟨Z498,(R u37 (R u1 Z1677 1) 37),Z3649,Z498⟩,⟨Z817,(R u120 (R u100 Z2049 100) 120),Z3950,Z817⟩,⟨(R u21 Z1081 21),Z2511,(R Z4089 u115 115),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1524 u62 62),Z3321,(R Z164 u36 36)⟩,⟨(R u15 Z530 15),Z1782,Z3749,(R u15 Z530 15)⟩,⟨Z903,(R (R Z2164 u105 105) u122 122),Z4001,Z903⟩,⟨(R u21 Z1141 21),Z2647,(R Z4125 u107 107),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z379 u136 136),Z1553,Z3446,(R Z379 u136 136)⟩,⟨(R Z615 u92 92),(R u101 Z1890 101),Z3870,(R Z615 u92 92)⟩,⟨(R u91 Z970 91),(R u101 Z2311 101),Z4029,(R u91 Z970 91)⟩,⟨Z1196,Z2753,(R (R Z4152 u62 62) u115 115),Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2910 120),(R u1 Z40 1)⟩,⟨Z479,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3601,Z479⟩,⟨(R u15 Z785 15),(R u37 Z1970 37),Z3932,(R u15 Z785 15)⟩,⟨(R u21 Z1050 21),(R u48 Z2390 48),(R Z4072 u115 115),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1464 21),(R (R Z3207 u122 122) u125 125),(R u1 Z103 1)⟩,⟨Z502,Z1712,Z3665,Z502⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),Z3955,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),(R (R Z2563 u58 58) u178 178),(R Z4099 u62 62),(R u85 Z1103 85)⟩⟩,⟨⟨Z178,Z1530,Z3327,Z178⟩,⟨Z565,(R (R Z1817 u107 107) u115 115),Z3810,Z565⟩,⟨Z924,(R Z2169 u122 122),(R Z4011 u124 124),Z924⟩,⟨(R u85 Z1156 85),Z2662,(R (R Z4130 u107 107) u124 124),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1562,Z3500,(R u65 Z434 65)⟩,⟨(R Z643 u5 5),(R u101 Z1898 101),Z3898,(R Z643 u5 5)⟩,⟨Z990,Z2336,Z4035,Z990⟩,⟨(R u120 Z1215 120),(R u120 Z2792 120),(R Z4158 u62 62),(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
