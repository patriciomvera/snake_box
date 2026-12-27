import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2692896 : Store4 := (node (node (node (node (node (lf 57349) (lf 92484965266054652776169490) (lf 6510338139) (lf 3252619)) (node (lf 3556941829) (lf 141300197728433) (lf 128108608430249) (lf 131953475846196)) (node (lf 125906229502117) (lf 1044949476249747652) (lf 9445818464107210014928) (lf 15772319828)) (node (lf 12684992677) (lf 101553901350691461298487312) (lf 141303419248833) (lf 12684992677))) (node (node (lf 10000343173) (lf 34638307680295) (lf 1153045214564942032) (lf 131951059927056)) (node (lf 6241394709) (lf 1613893) (lf 893035) (lf 12885450816)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 2023603) (lf 131956428636256)) (node (lf 11879702695) (lf 8855446076609906966728) (lf 3326245) (lf 11879702695))) (node (node (lf 40134925950983) (lf 106115557187765) (lf 130307766132933) (lf 1925283)) (node (lf 15101075617) (lf 117111478853765) (lf 139104396091597) (lf 14228676692)) (node (lf 97318121808009) (lf 8707854109071898083468) (lf 17181909224) (lf 16643981419)) (node (lf 35737416572945) (lf 117112149942421) (lf 3350935) (lf 35737416572945))) (node (node (lf 11745239183) (lf 4228309039) (lf 128108608413863) (lf 15771959336)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 132507192058031) (lf 2064579)) (node (lf 1433763) (lf 13893165199) (lf 8255299679) (lf 1433763)) (node (lf 106114751766673) (lf 6510321755) (lf 3211601) (lf 106114751766673)))) (node (node (node (lf 1335429) (lf 33538661720085) (lf 6376087639) (lf 92368640737296)) (node (lf 12147925125) (lf 1153027620231151776) (lf 136904835899593) (lf 1597494)) (node (lf 8412490009117514285188) (lf 1044949476249731208) (lf 9445818464106941382832) (lf 15033172054)) (node (lf 15906349229) (lf 132506252353743) (lf 3187075) (lf 15906349229))) (node (node (lf 11074117765) (lf 4161200166) (lf 1153045214564843680) (lf 12080930868)) (node (lf 6241624085) (lf 55531042054213) (lf 1941739) (lf 12885606464)) (node (lf 1384489) (lf 7315497029) (lf 1859795) (lf 15301697636)) (node (lf 8781505959783715618958) (lf 5839167571) (lf 3326247) (lf 8781505959783715618958))) (node (node (lf 9740205138888510980100) (lf 139101174472885) (lf 1062977070778040516) (lf 98967321215016)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 8855504637150434525356) (lf 15033983072)) (node (lf 1044928033423917192) (lf 7449747535) (lf 16980599003) (lf 136355548954736)) (node (lf 91880723694654925561987088) (lf 117112082825364) (lf 3342661) (lf 91880723694654925561987088))) (node (node (lf 44532435656713) (lf 1581121) (lf 9076843046387410583718) (lf 12080037940)) (node (lf 55528894341157) (lf 1646665) (lf 1974385) (lf 125357748158536)) (node (lf 1925307) (lf 53331750412361) (lf 8188182590) (lf 1925307)) (node (lf 132504104607913) (lf 6241820749) (lf 3195235) (lf 132504104607913)))) (node (node (node (lf 1409359877) (lf 32988905898004) (lf 15101321423) (lf 13087408144)) (node (lf 1319061) (lf 565315) (lf 136905372803241) (lf 15033172022)) (node (lf 56628003282983) (lf 1794253) (lf 1007667) (lf 1925206)) (node (lf 4228259887) (lf 132505178579145) (lf 3293443) (lf 4228259887))) (node (node (lf 13221798021) (lf 35738222026805) (lf 15504023779) (lf 1597603)) (node (lf 4362346513) (lf 46734412128261) (lf 1941613) (lf 12885778496)) (node (lf 26940786647049) (lf 14832771277) (lf 16712130791) (lf 16913301604)) (node (lf 62125695688745) (lf 5839151123) (lf 3260715) (lf 62125695688745))) (node (node (lf 13490004101) (lf 1135012671898730668) (lf 1062977070777794724) (lf 13087604776)) (node (lf 811043) (lf 47834058006599) (lf 62129856897103) (lf 15436636262)) (node (lf 483373) (lf 7449731087) (lf 141304224653501) (lf 483373)) (node (lf 97318524493969) (lf 6308946002) (lf 3342663) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 35738289143856) (lf 136904835916005) (lf 109963242962996)) (node (lf 88255274378863047984037892) (lf 44535120437257) (lf 62129789829200) (lf 131954818023496)) (node (lf 7315267629) (lf 62127843418185) (lf 141304224751841) (lf 7315267629)) (node (lf 8855234388183685070992) (lf 123709890928845) (lf 3178861) (lf 8855234388183685070992)))) (node (node (node (lf 4630683653) (lf 103366241173652) (lf 53332622934048) (lf 123154966773776)) (node (lf 2214813717) (lf 1614019) (lf 9150634525732254580904) (lf 1925174)) (node (lf 56628540203047) (lf 1925327) (lf 67076786634802) (lf 125359358771296)) (node (lf 7449468967) (lf 132506252353737) (lf 3178789) (lf 7449468967))) (node (node (lf 4765048839) (lf 4362575925) (lf 59380406698052) (lf 15033720928)) (node (lf 1319057) (lf 97926681115943859833552900) (lf 13429734148749316948012) (lf 16913006656)) (node (lf 26391030824968) (lf 13758931085) (lf 140754200477928) (lf 136354877866086)) (node (lf 26941055115281) (lf 50583239802948) (lf 3326257) (lf 26941055115281))) (node (node (lf 13490266249) (lf 35738356211759) (lf 60480052543558) (lf 123156577386536)) (node (lf 1859747) (lf 56630687948871) (lf 7449927759) (lf 16107724912)) (node (lf 1433773) (lf 16040730831) (lf 1153060609606910140) (lf 1433773)) (node (lf 132503030849681) (lf 6376087635) (lf 3260747) (lf 132503030849681))) (node (node (lf 1220629) (lf 35738154827808) (lf 132506789404873) (lf 125356405981236)) (node (lf 99517145063557) (lf 43985364615176) (lf 141303419363565) (lf 123159530176596)) (node (lf 11879686309) (lf 62127843385361) (lf 141304224555201) (lf 11879686309)) (node (lf 3959857203) (lf 1008927827197329612) (lf 3211631) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 12550840499) (lf 53332690001999) (lf 3187075)) (node (lf 5704425477) (lf 141300197630113) (lf 136905372803301) (lf 136351522422836)) (node (lf 125905692565637) (lf 936859236700815496) (lf 9445818464107210014896) (lf 131955623329876)) (node (lf 11611185293) (lf 123709085573321) (lf 1157563659344281792) (lf 11611185293))) (node (node (lf 11074084997) (lf 34088551858214) (lf 1013431976714698912) (lf 136349106503696)) (node (lf 4093911053) (lf 46734412161093) (lf 909419) (lf 13087801408)) (node (lf 127005338443943) (lf 6241787981) (lf 2056419) (lf 136354475212896)) (node (lf 12819243183) (lf 8855378520966094717072) (lf 3211559) (lf 12819243183))) (node (node (lf 22541129293829) (lf 139101174472891) (lf 130307766132901) (lf 16107462768)) (node (lf 12953329809) (lf 125908377247941) (lf 139104396091565) (lf 704579)) (node (lf 128104447385737) (lf 1695823) (lf 2056315) (lf 16644923512)) (node (lf 62126769446953) (lf 121510330671253) (lf 3178821) (lf 62126769446953))) (node (node (lf 13892722831) (lf 11732417495893935570990) (lf 9076870068535266394310) (lf 131952670539816)) (node (lf 55528894308389) (lf 127007486189767) (lf 132507191861423) (lf 116561655005256)) (node (lf 1532079) (lf 16040845519) (lf 8255168575) (lf 1532079)) (node (lf 132504104607917) (lf 6241869909) (lf 3293521) (lf 132504104607917)))) (node (node (node (lf 1597573) (lf 32988906012708) (lf 6376054863) (lf 98965710602256)) (node (lf 14295408773) (lf 9445602264933595480224) (lf 136904835899561) (lf 13422362678)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 15301640278)) (node (lf 15906218125) (lf 123709085573265) (lf 3195139) (lf 15906218125))) (node (node (lf 13221601413) (lf 4228358203) (lf 1153045214430625952) (lf 442403)) (node (lf 1827007) (lf 46734143692805) (lf 1958123) (lf 123158187999296)) (node (lf 26940786663461) (lf 7315628109) (lf 1859763) (lf 15772450916)) (node (lf 1450033) (lf 6107603027) (lf 3162411) (lf 1450033))) (node (node (lf 9731907717) (lf 139101174472877) (lf 1062977070778040484) (lf 11274731560)) (node (lf 303139) (lf 8412634141899923931268) (lf 9298240007368015970476) (lf 15301640259)) (node (lf 1044931881915957384) (lf 6375989319) (lf 16980598971) (lf 16913399920)) (node (lf 91882494582086001678942224) (lf 990909030104334484) (lf 3211591) (lf 91882494582086001678942224))) (node (node (lf 6493974569610265067656) (lf 35738356260897) (lf 9076870068535266164902) (lf 105565196386356)) (node (lf 55528357404677) (lf 44535120453701) (lf 62129856946257) (lf 126457259802696)) (node (lf 1053944579064430754) (lf 62127843434569) (lf 8188051518) (lf 1053944579064430754)) (node (lf 132503030800529) (lf 123709890978005) (lf 3228003) (lf 132503030800529)))) (node (node (node (lf 2483101701) (lf 103915996995733) (lf 1843297) (lf 109960827043856)) (node (lf 1319049) (lf 581699) (lf 132506789159081) (lf 15301640246)) (node (lf 30239321546759) (lf 1925325) (lf 811091) (lf 16107044950)) (node (lf 7449485359) (lf 114912724066449) (lf 3326211) (lf 7449485359))) (node (node (lf 7231862348606289805445) (lf 4362575931) (lf 8634112179769926238370) (lf 13423108168)) (node (lf 6509830161) (lf 55531042021381) (lf 62129722662989) (lf 15772155968)) (node (lf 26391030841380) (lf 15906513101) (lf 16645021926) (lf 15435915366)) (node (lf 35737416622097) (lf 14698586323) (lf 3309867) (lf 35737416622097))) (node (node (lf 11342585993) (lf 1564735) (lf 1892455) (lf 109962437656616)) (node (lf 1351843) (lf 56630151028807) (lf 62129856897071) (lf 1925187)) (node (lf 483375) (lf 4058707078566841466894) (lf 141304224522429) (lf 483375)) (node (lf 132503030849705) (lf 5839142982) (lf 3162443) (lf 132503030849705))) (node (node (lf 7674638256168252850312) (lf 35738289143840) (lf 128108608659657) (lf 116560312827956)) (node (lf 88255274414894044026257412) (lf 43985364631620) (lf 62129789829168) (lf 136352864600136)) (node (lf 4094009381) (lf 62128917192781) (lf 141304224751809) (lf 4094009381)) (node (lf 8855301943827497320592) (lf 139103322218709) (lf 3244397) (lf 8855301943827497320592)))) (node (node (node (lf 4630814725) (lf 99517749035156) (lf 53332622835744) (lf 125353990062096)) (node (lf 4093911067) (lf 1630403) (lf 9150666052579047833768) (lf 16107044918)) (node (lf 56628540137479) (lf 1794243) (lf 2056439) (lf 126458870415456)) (node (lf 4228243471) (lf 123709085524113) (lf 3195173) (lf 4228243471))) (node (node (lf 1122313) (lf 4362575917) (lf 59380406698020) (lf 15302156388)) (node (lf 1581217) (lf 117111747322053) (lf 13429720636300764741676) (lf 13422362691)) (node (lf 97318121824421) (lf 15906611405) (lf 140754200477928) (lf 16913317990)) (node (lf 62125695672361) (lf 50583239802900) (lf 3309875) (lf 62125695672361))) (node (node (lf 112711552868493) (lf 4362592311) (lf 60480052543526) (lf 125355600674856)) (node (lf 1351717) (lf 56630687883271) (lf 7449927727) (lf 16643981379)) (node (lf 1417379) (lf 14027448463) (lf 1153060609606779068) (lf 1417379)) (node (lf 106114751766697) (lf 4501428942933745877018) (lf 3293515) (lf 106114751766697))) (node (node (lf 3556941843) (lf 106115691421873) (lf 132506789404841) (lf 126455917625396)) (node (lf 125906229469349) (lf 128106595147973) (lf 141303419347177) (lf 125358553464916)) (node (lf 12685025453) (lf 62128917192721) (lf 141303956250849) (lf 12685025453)) (node (lf 3557187603) (lf 1135030266232520908) (lf 3244399) (lf 3557187603))))) (node (node (node (node (lf 155655) (lf 102266662445218) (lf 6510338135) (lf 3219847)) (node (lf 5704687637) (lf 869299194305052832) (lf 132506789388489) (lf 16912908340)) (node (lf 125906229436549) (lf 1044945627757707400) (lf 8892402629997261095088) (lf 136353669906516)) (node (lf 15906218149) (lf 132505178595529) (lf 1157561459784024256) (lf 15906218149))) (node (node (lf 13221568645) (lf 4161200178) (lf 1153045214564941984) (lf 16912613392)) (node (lf 6241394701) (lf 55530505183301) (lf 876643) (lf 109964048269376)) (node (lf 95668787273890) (lf 7315529805) (lf 2056403) (lf 16913268832)) (node (lf 16040452263) (lf 8855446076609906966672) (lf 3227943) (lf 16040452263))) (node (node (lf 40134925950981) (lf 139100906021045) (lf 128108474179749) (lf 16644333688)) (node (lf 15100813457) (lf 117111747289221) (lf 139104127590605) (lf 1597526)) (node (lf 792726454291169416) (lf 5436465223) (lf 1007707) (lf 2064491)) (node (lf 62125695639569) (lf 120960574963908) (lf 3227973) (lf 62125695639569))) (node (node (lf 113811198713999) (lf 12953575611) (lf 9076870068535266394278) (lf 136350717116456)) (node (lf 55528088969221) (lf 113263121064130) (lf 1080995317913600174) (lf 13422477384)) (node (lf 1925295) (lf 14966972559) (lf 7449862207) (lf 1925295)) (node (lf 132503030833297) (lf 6510321749) (lf 3211615) (lf 132503030833297)))) (node (node (node (lf 13020446852) (lf 32988906012692) (lf 12913153249393756520526) (lf 9664118800)) (node (lf 14295670933) (lf 1153027620231053472) (lf 128108474212521) (lf 14227767350)) (node (lf 1368103) (lf 1695949) (lf 1007715) (lf 15435874390)) (node (lf 1433647) (lf 132505178595473) (lf 3227907) (lf 1433647))) (node (node (lf 11074183301) (lf 4228341811) (lf 6913040483) (lf 1335350)) (node (lf 999903581619568782) (lf 55530236715013) (lf 1925347) (lf 125357211287616)) (node (lf 22542605918217) (lf 3984911095072614285324) (lf 1728691) (lf 131956697071716)) (node (lf 35737416622121) (lf 5704933395) (lf 3195179) (lf 35737416622121))) (node (node (lf 110510650499205) (lf 139100905971885) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 319523) (lf 8412670172895966150788) (lf 1957999) (lf 15302418532)) (node (lf 1044931881915941000) (lf 7449731143) (lf 139105067180221) (lf 16913465464)) (node (lf 91882494649641645491191824) (lf 120960574849172) (lf 3227975) (lf 91882494649641645491191824))) (node (node (lf 7674566190327676371080) (lf 35738356162593) (lf 9076870067985174806694) (lf 12080144436)) (node (lf 55528894275589) (lf 40136939708425) (lf 62129856716849) (lf 13422649416)) (node (lf 1417261) (lf 62128917192783) (lf 7382745150) (lf 1417261)) (node (lf 132504104607889) (lf 139103322218715) (lf 3309923) (lf 132504104607889)))) (node (node (node (lf 4630585349) (lf 103915996881045) (lf 53332622934096) (lf 116557896908816)) (node (lf 10738630792) (lf 680003) (lf 136904835670185) (lf 15435874358)) (node (lf 56628540153895) (lf 1695939) (lf 811059) (lf 16643981398)) (node (lf 4228243495) (lf 132506252353741) (lf 3350935) (lf 4228243495))) (node (node (lf 2617319431) (lf 4094124085) (lf 1876069) (lf 14228414548)) (node (lf 6510092321) (lf 97926090784102505085681668) (lf 62129722662957) (lf 131954281152576)) (node (lf 22542538801160) (lf 14832738501) (lf 2039929) (lf 15772467302)) (node (lf 62126769446959) (lf 1744981) (lf 3326251) (lf 62126769446959))) (node (node (lf 13490069641) (lf 35738356244535) (lf 56631493189671) (lf 116559507521576)) (node (lf 1368227) (lf 56630687899719) (lf 7584211023) (lf 1925315)) (node (lf 876591) (lf 14027448519) (lf 139104127525053) (lf 876591)) (node (lf 106114751783057) (lf 6308945990) (lf 3195211) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 292768064666468384) (lf 128108608659625) (lf 12080300084)) (node (lf 99517413531813) (lf 40136872591368) (lf 62129789599792) (lf 16913072200)) (node (lf 7315234853) (lf 62128917192777) (lf 141304224686305) (lf 7315234853)) (node (lf 1466419) (lf 139103322218701) (lf 3309933) (lf 1466419)))) (node (node (node (lf 2508919334607006007301) (lf 846776247694688404) (lf 53332488618016) (lf 126453501706256)) (node (lf 6241624091) (lf 1728707) (lf 9150666052578913616040) (lf 16643981366)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 2023651) (lf 15033262176)) (node (lf 7449600047) (lf 132505178546321) (lf 3227941) (lf 7449600047))) (node (node (lf 22541129293831) (lf 4094074925) (lf 55531914428452) (lf 15436374118)) (node (lf 1843361) (lf 125907840344261) (lf 139104396091621) (lf 13423370312)) (node (lf 92919941079177) (lf 14832738445) (lf 17181909238) (lf 16107044971)) (node (lf 35737416605713) (lf 46734747664404) (lf 3309885) (lf 35737416605713))) (node (node (lf 112161729937549) (lf 4362592303) (lf 56631426072614) (lf 126455112319016)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 16644595832)) (node (lf 1532077) (lf 14966972615) (lf 1139548160517701820) (lf 1532077)) (node (lf 97318390276241) (lf 14967087323) (lf 3342667) (lf 97318390276241))) (node (node (lf 5704425491) (lf 141300197744817) (lf 136904835915977) (lf 12080472116)) (node (lf 125905424130181) (lf 128107132035269) (lf 132507057856689) (lf 126458065109076)) (node (lf 11879686285) (lf 101553310987325458780586000) (lf 141303956250817) (lf 11879686285)) (node (lf 3959873587) (lf 1826911) (lf 3285391) (lf 3959873587))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 6510338127) (lf 10939924496)) (node (lf 46732801122309) (lf 1153027620231151792) (lf 132506789388457) (lf 12885426230)) (node (lf 6641602578041397330052) (lf 1044949476249747592) (lf 9445818464107209818288) (lf 16913170516)) (node (lf 12684992653) (lf 114912858284177) (lf 3162371) (lf 12684992653))) (node (node (lf 10000375941) (lf 3691397158) (lf 9445746397716005126304) (lf 11275624488)) (node (lf 6241624097) (lf 42336097181701) (lf 1007723) (lf 116561118134336)) (node (lf 126455515504802) (lf 6241755205) (lf 2056371) (lf 126459138850916)) (node (lf 16040583343) (lf 1728595) (lf 3309863) (lf 16040583343))) (node (node (lf 40134926016521) (lf 106115557138605) (lf 130307497435301) (lf 2064547)) (node (lf 15101075617) (lf 125908377182341) (lf 139104127590573) (lf 15033172035)) (node (lf 1044931881915957412) (lf 6376005711) (lf 1007675) (lf 2064619)) (node (lf 62126769446929) (lf 120960574963860) (lf 3293509) (lf 62126769446929))) (node (node (lf 13892968591) (lf 12953575599) (lf 8781695141208057757862) (lf 16912810024)) (node (lf 29140078338053) (lf 126457663250626) (lf 1076488969238724782) (lf 123158724870216)) (node (lf 1532067) (lf 1712209) (lf 8188182622) (lf 1532067)) (node (lf 106114751733905) (lf 6510321741) (lf 3318163) (lf 106114751733905)))) (node (node (node (lf 1089541) (lf 29140413874196) (lf 15101321435) (lf 105562780467216)) (node (lf 117110136283269) (lf 1153027620096835744) (lf 136905372803273) (lf 704566)) (node (lf 30239724216359) (lf 1679555) (lf 1007699) (lf 876630)) (node (lf 3288719399) (lf 123709085556937) (lf 3252619) (lf 3288719399))) (node (node (lf 13221666949) (lf 1548349) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 1318945) (lf 55531042086981) (lf 2056427) (lf 126456722931776)) (node (lf 26940786663433) (lf 14027432133) (lf 1126035161941164210) (lf 136354743648356)) (node (lf 26941189333009) (lf 6107619411) (lf 3244331) (lf 26941189333009))) (node (node (lf 11342520453) (lf 864795044787683500) (lf 1062975421309026468) (lf 11274838056)) (node (lf 417827) (lf 1630279) (lf 7584211047) (lf 15435874371)) (node (lf 385069) (lf 5302181903) (lf 141304224653533) (lf 385069)) (node (lf 106114751783081) (lf 51682885648454) (lf 3293511) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 35738221944865) (lf 132506789404901) (lf 13087703092)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 62129722499121) (lf 15772221512)) (node (lf 3288703013) (lf 53331750395977) (lf 141304224751857) (lf 3288703013)) (node (lf 8855301943827497320616) (lf 139103053766869) (lf 3342691) (lf 8855301943827497320616)))) (node (node (node (lf 2483200005) (lf 103366241173668) (lf 436900847076114464) (lf 9664380944)) (node (lf 14631256219) (lf 811075) (lf 8855486620552901755048) (lf 876598)) (node (lf 56627600613383) (lf 1794255) (lf 679987) (lf 2064470)) (node (lf 3154436111) (lf 123709085556881) (lf 3178761) (lf 3154436111))) (node (node (lf 4764803079) (lf 35738221977645) (lf 59930162274341) (lf 1335382)) (node (lf 53330676293649) (lf 97926681079912863791333380) (lf 62129722466349) (lf 136352327729216)) (node (lf 26391030841352) (lf 15906480325) (lf 141303956300009) (lf 131956831289446)) (node (lf 35737416605737) (lf 51132995510293) (lf 3178801) (lf 35737416605737))) (node (node (lf 110512261177481) (lf 4362592315) (lf 61029808136231) (lf 11274993704)) (node (lf 1466531) (lf 47833655336967) (lf 7584210991) (lf 16107044931)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 1153060609606910172) (lf 10994736881380318609442)) (node (lf 132504104607919) (lf 6376104027) (lf 3244363) (lf 132504104607919))) (node (node (lf 369322658980069395) (lf 35738289045536) (lf 136905372803303) (lf 123157382692916)) (node (lf 125905692598437) (lf 43985364631560) (lf 62129655382064) (lf 14227783764)) (node (lf 7315365933) (lf 53331750363153) (lf 141304224686273) (lf 7315365933)) (node (lf 3691421747) (lf 139103053717709) (lf 3342701) (lf 3691421747)))) (node (node (node (lf 9463472261) (lf 103366241058964) (lf 141302345474209) (lf 15771762704)) (node (lf 4093911061) (lf 1859779) (lf 1925227) (lf 2064438)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 2023635) (lf 15772418144)) (node (lf 4058562945784431820814) (lf 132506252353681) (lf 3309861) (lf 4058562945784431820814))) (node (node (lf 40133315338247) (lf 11658630518499585720364) (lf 59380406452260) (lf 1335403)) (node (lf 12953329809) (lf 125908377215173) (lf 132507057823917) (lf 14227767363)) (node (lf 128104984289447) (lf 15906480269) (lf 16712122600) (lf 16108052592)) (node (lf 62126769446957) (lf 50583239688212) (lf 3277119) (lf 62126769446957))) (node (node (lf 112161729912964) (lf 4228341815) (lf 60480052314150) (lf 11275165736)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 132507192058063) (lf 2064451)) (node (lf 1925293) (lf 16040714439) (lf 1153060608667254972) (lf 1925293)) (node (lf 132503030833321) (lf 1810525) (lf 3178833) (lf 132503030833321))) (node (node (lf 46732801122323) (lf 106115557105825) (lf 136904835915945) (lf 15772057652)) (node (lf 99517413499013) (lf 128106595131529) (lf 141303419347121) (lf 14227955796)) (node (lf 15906250925) (lf 101553901283135817486237712) (lf 141303956119745) (lf 15906250925)) (node (lf 3691405331) (lf 53332690034775) (lf 3309935) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf423a7c2d5079d 0x143c2b547518752 0x117428a82268ea7 0x98408782228eab) (w 0x16642d780f102ae 0x161c2c685890b1e 0x14ac2324757800e 0x133c2b447598a42)) (q (w 0x12f401782ca8eb7 0x15242ab83c5078e 0x1444112475d8766 0x1044207831e8ebf) (w 0x1d8e28b83d08ec3 0x1d962ab8525078d 0xeea3b3c1f70449 0xb041e447698752))) (q (q (w 0x12f433c476b811e 0x1bea3b6c6810d0a 0x1dbe3818707097a 0x1dc62b985710d55) (w 0x1dc4392857f0d71 0x1dd628d85568ee7 0x1dde39280c10d71 0x996132826702d5)) (q (w 0xf1a3bcc42d08b1 0x12542a0477b811a 0x1dfe30285d48efb 0x11223c0c5130879) (w 0x143c2b34783891a 0xf123c3c3cf0f0b 0xea41de47898576 0x1e3612d856a8f17)))) (q (q (q (w 0x8623c7c48f0a81 0x76c0b547918a42 0x1e560fb820e8f27 0x88a3cbc0130022) (w 0x9da0cbc19b032e 0x7a4147419b84b6 0x1e6e1cc842a8f33 0x19223cec5110acd)) (q (w 0x19c23cfc655011a 0x1a323d0c6e3011a 0x1c123d1c669011a 0x157a3d2c683011a) (w 0x23434247a7897a 0x23438147a98e0e 0x133c27a47ab8d02 0x16cc2f385da8f5b))) (q (q (w 0x1e1a3d7c1570616 0x14fa1a7c34f06a2 0x7a41434351892a 0x1ec6202841a8f0f) (w 0x16d23d9c2490ab5 0x10f22dac1570b2a 0xb3c1e747b58a2a 0x1ee62a5816a8f6f)) (q (w 0xc1a3ddc4cf0ad9 0x5aa3dec305065e 0x1b7400647bf82f2 0x31c33546dd8c8a) (w 0x31c35347c18cee 0x31c35447c38df2 0x3540a447c58e12 0x12c42af47c781a6))))) (q (q (q (q (w 0x1f2e2a2856a8f93 0x15aa3e6c4bd0a01 0x16cc0ab47cf8a22 0xf7419a831e8b67) (w 0xf76214842b06ba 0x323e8c75307a1 0x32362c6370d8a 0x52a360c6c10c6a)) (q (w 0x1b923e9c49303d2 0x38c10847d585c6 0x1f6612d82728faf 0x1aa23edc1f70419) (w 0x1f7611c87170ae6 0x88a3efc03b0129 0x38c10547e184b6 0x1f9615f844c8fc7))) (q (q (w 0x8323f3c405079d 0x14c429f47e98a2e 0x14443c6446188c2 0x1fb620287e10fd7) (w 0x16323f7c23904f1 0x1fc600385af0c02 0x1fce122824d02d5 0x175a3fac1f70415)) (q (w 0xf9420e47f78c02 0x1fee26284488ff3 0x88a3fec4c50895 0x2d413b47ff83ee) (w 0x200e071843c9003 0x10e22c9c5950b25 0x5aa2cac3b90a26 0x2d420c48058302)))) (q (q (q (w 0x15aa404c405100f 0x2036129880b8a86 0xeea407c0e30265 0x204e1f28811810a) (w 0x10fa40ac5310a71 0xaa4352481781c6 0x8bc14548198d5a 0x20760d582789037)) (q (w 0xdec20d481f8a12 0x208e15483b89043 0x16362c7858d000d 0x163e10785170775) (w 0x1a2a412c2a905e9 0x5aa413c6930552 0xdd417b48298246 0x1fc63f881569057))) (q (q (w 0xc2a2d7c5af02ad 0x9040b545d78bae 0x20be1ba841c905b 0x184a418c1810431) (w 0x872419c37506f6 0x131c225483583ea 0x20e611c87d6906f 0x1a41dc3e50831)) (q (w 0xeea2c3c5890b0e 0x7dc113458987ca 0x20fe163844c907b 0xf32420c3fb0795) (w 0x101432b4843858e 0x211e025806c908b 0x1792424c05300e5 0x2522f2c30b0efe)))))) (q (q (q (q (q (w 0x71c13a477f80b2 0x212e0e0827884eb 0x942416c2471059 0x2122128c15902c6) (w 0x144c3f3484983d6 0x213e0578272909b 0x83c428c5150875 0x1424199850290a7)) (q (w 0xf4c289845890ab 0x1564221821690af 0x150429e851b0a42 0x149c0bc82168887) (w 0xbda42cc17f0ab2 0x184039485b86f2 0x217e267856690bb 0x14c4238843108d1))) (q (q (w 0x9243a3882c90c3 0x80c0848216905b 0xd7c272486382ba 0x219e289845c90cb) (w 0x86a434c47d0a7d 0x21ae04480950046 0x13ca436c4cf08b1 0x143422c486f899e)) (q (w 0x21ce1c7842a90e3 0x123c39f487587ea 0x12c42ac48778dde 0x19bc33f876090f3) (w 0xa3c0f182648ec3 0xe24214487b8512 0x21fe238853e90fb 0x11dc2a048818a62)))) (q (q (q (w 0x11c1bc82f89107 0xa3c0f08264910b 0x149c10c48878512 0xef41ef80790ab6) (w 0x219c1e948898772 0x223616a83d49117 0x87a447c2a10879 0x1562448c0210046)) (q (w 0x15643a34893897a 0x1c0c26786fc912b 0x226616a83d2912f 0x80c3dfc1a30f7d) (w 0x226e1478219043e 0x85a44ec08d0791 0x14ac10d489f8a56 0x228e199842a9143))) (q (q (w 0x141a2c9c593000d 0x69e0eb828d034e 0x116a452c04705f1 0x20c410d48a7885a) (w 0x22a620f80949063 0xb54455c42d08b9 0x22be16a845e915b 0x99414648b1899e)) (q (w 0xfcc1e348b38182 0x92c121816a916b 0x22e601283c8916f 0x22ee28f808b012a) (w 0xadc18587f70b89 0x91c0f1828e8fef 0x155c291844e848f 0x149c2548558917b))))) (q (q (q (q (w 0x92414482191136 0x1bd415487309137 0xa40c18108917f 0x35c10248c181a6) (w 0x139e25584e6840b 0x10ca173c29b05cd 0xa6c1724433853e 0xb3614c82cc85cb)) (q (w 0xb2a164c2990591 0x35409242cb8532 0x49e06a8126824b 0x1322272c4ab09c9) (w 0x12a426544c98952 0x42606981088997 0x42a083c0d3020d 0x34c3df410b81a6))) (q (q (w 0x219625588648f7f 0x12ea461c57b0f1d 0x128425c44bb8942 0x476066811c8973) (w 0x47a090c0cd0241 0x33c100411f819a 0xae614882b88403 0xb7215bc291056d)) (q (w 0xa4c17042dd8526 0xb7e14982de85c3 0xad2077c0cb01dd 0x128c26e42b58522) (w 0x10be252842e89bb 0x3ca078c0cb01e1 0x14c443440f38196 0x2166126885890d3)))) (q (q (q (w 0x218a1eec29907b9 0x2fc443486382ce 0x1d7618d875c910f 0x1d5a1a7c40b069d) (w 0x164400340cb8196 0x1e2c580068b23 0x55a2c5c5ab02ad 0x16c40ab45ab8b5a)) (q (w 0x8062dd820082af 0xc2a2d6c5d30615 0x176418545b18baa 0x174e2ed830a8b77) (w 0x10ba185c5dd0615 0x17bc21745d58bd6 0x176e2f4842e8bb3 0x162a217c5ed085d))) (q (q (w 0x180c2d6458b8c06 0x166e302859a8b5b 0x16aa003c605000d 0x18142d845ab8c0a) (w 0x176e30285da8b63 0x16922cec6010b39 0x18042e245a58c02 0x173630085cc8b8b)) (q (w 0x55a2eac6010ba9 0x17f42dd41578bfa 0x171e2f385c68b77 0x178a2e7c5e70b9d) (w 0x179c2c845dd8bce 0x174e2f385d28b23 0x16a22d0c5c10b41 0x17042dc45a98b82))))))) (q (q (q (q (q (q (w 0x170636a800c8b73 0x3218ac3150019 0xa64006429d853a 0xa6e14d800c8533) (w 0x3214fc29f0019 0xc6c006430f861e 0x178e328800c8637 0x322f3c6cd0019)) (q (w 0x1a8c00645e98d7a 0x17b6370800c8bd7 0x322f7c6d90019 0x1b4400645fd8d12) (w 0x180e364800c8c03 0x32302c66f0019 0x18c418f400d8c22 0x2e005831e8c23))) (q (q (w 0x170218fc6410c21 0x36421945c18c82 0xa7e06c829e8867 0x10ba2ecc0d10bb1) (w 0x3442ed442f81a2 0x34606885d48bb7 0x179a2eac6270bc5 0x18cc2f445e38c76)) (q (w 0x17a631785ea8bcf 0x17ba2f5c6470bd9 0x18b42fe45ed8c86 0x17f631e86008bdf) (w 0x1812300c6390c05 0x181c00646038c52 0x1816188875c801b 0x82a303c0e310a5)))) (q (q (q (w 0xa72308c0e30f6a 0x18c61e383cd0582 0x7e43f8465187e6 0x2c36e466f83f6) (w 0x11c09c46898e86 0x1af6428820a8d47 0x142c2a581df049d 0x121c25e855f0aae)) (q (w 0x13240c4855a8d93 0xf3419b85250d9b 0x1b461f98765078e 0x1b560a481790215) (w 0xc1a36cc08b0ba9 0x1eba370c3990926 0x10f425081710652 0xb5433d47578876))) (q (q (w 0xb5c2c6475d8ce2 0x21461e883d50762 0x214e34084cf0cf5 0x86a462c1c704ed) (w 0x1b342ab48c781f2 0x232614c83cc8d9b 0x85a465c2a10795 0x218c10188cd805a)) (q (w 0x21640d1816b10c7 0x233e44d828f0512 0x10f2468c37505f1 0x1e4289821f01b6) (w 0x1322469c3bf0772 0x85c19d88d5830a 0x146c29085590ab6 0x156c0bf87b88677))))) (q (q (q (q (w 0x45c3f847b98abe 0x92446747f18222 0xb40c28108919f 0x156c29382170432) (w 0x9a42c248d78abe 0x80c431821891b3 0x7840ea816a90c7 0x133c08a845a83c3)) (q (w 0x10043e548db885a 0xdb41b9830a8f97 0x237e08a88a691bb 0x13ca470c1c304f1) (w 0x782471c4a10946 0x239630686990c5a 0x12ee2e985f50975 0x1062473c1ff0449))) (q (q (w 0x145c11248e98802 0x23b62a5855a91d7 0x23a2477c06300e1 0x23c646e88e987c2) (w 0xb2a479c33900bd 0xcdc10e88f58062 0x23e619b88f491ef 0x10b447dc11508b9)) (q (w 0x1e261fb878891fb 0x21b247fc08f078d 0x2c2f4486d885a 0x240e28882229203) (w 0xeea482c113044d 0x24262ae890787be 0x1072131c54704c5 0xf1a485c3e506e6)))) (q (q (q (w 0x94c145490d80f2 0x24460fe8518921f 0x244e0c881930ad1 0x24560c881930ad9) (w 0x245e25384a30ad1 0x17c62d685f10971 0x24662508171064a 0x5c42f8c4a10be1)) (q (w 0x63c48189129237 0x13742b349038322 0x7342c585b69227 0x247600c843e839b) (w 0xdfe1bf85ad0bbd 0x88a48fc25f0445 0x5c425c49218256 0x247e0fe891e9247))) (q (q (w 0x6415a85930b91 0x36c41a45c98522 0x2496252843a906b 0x15a2493c3770d49) (w 0x24ae2a3892989ba 0x88a22ec51508b9 0x10b421d492d8322 0xad619082b4925f)) (q (w 0x87248ec0e51239 0xda42eb49318fe6 0x1a1c2bb869a9267 0xcac21f49358d3e) (w 0x15dc3504937864e 0x99249cc6df0dae 0x149c2ad493b8986 0xcac48d493d843a)))))) (q (q (q (q (q (w 0x248c2da85f6927f 0x128c2b345f78942 0x151c2b54923894e 0x155a4a1c2571283) (w 0xd242b349458962 0x2526203841b128f 0xa62492c4a11249 0x130c084494b8062)) (q (w 0x253e00b8134929b 0x20b24a8c00b0bc5 0x252a416c2490c8e 0x1acc480494b81a6) (w 0x254e06d843e9203 0x165619083250b29 0x255634d81ed0c19 0x141a2fdc5fb09b9))) (q (q (w 0x129421c495783ca 0x151c2b449598942 0x2576266895692b7 0x142a4afc5cd0bad) (w 0x16ca49dc28b1276 0x1b124b0c1ad036e 0x8924b1c7110016 0x2fc14547eb8fd6)) (q (w 0xe7405f893a92cb 0xfea49dc57703da 0x152c2ac4317862e 0x25a600582ca92cf) (w 0x25ae20384010ba5 0x25b620384010bad 0x5aa1d0c3550741 0x85a4b7c1e303ae)))) (q (q (q (w 0x159a4b8c0d701a6 0xb34182496d92da 0x96c3f547bd8f7a 0x118c0d281248fd7) (w 0x12b4219497388d2 0x233646682188867 0x13ca43cc22f10f1 0x25d621d88a70256)) (q (w 0x7644bbc06100e1 0x25ee1e1821c92f3 0x1564466894d042d 0x25d2466c51b0a42) (w 0xb2a4a6c42d099e 0xe416e4975866e 0x25f608c822285bb 0x25fe1a4834508b1))) (q (q (w 0x2606039801f00e1 0x422077c17501dd 0x15f42a04983857e 0xddc20d4985891e) (w 0x1cc00f805e930f 0x2d441d401f80e2 0x15402f80749077 0x10441c1842880eb)) (q (w 0x262e2b8853c9313 0x5f4013833d00bd 0x252013c06d00e6 0x226a19ec0510112) (w 0x15d42ab498d8af2 0x26461f983cc931f 0x10e24c9c4bd0aad 0xdd420d49958962))))) (q (q (q (q (w 0x26660258094932f 0xcea4cdc5730a79 0xf7c20c48cd919a 0xc42228108933b) (w 0x260e1608982933f 0x86c4d0c8310211 0x135c2a387ae9347 0xf3c2b6856b069a)) (q (w 0x219e433874e934b 0x12fe25f81010895 0x1186231846108c9 0x14ea4d3c4310895) (w 0x260c1e649a98906 0x26a62b789a89307 0x14c4238843108c1 0x14c4238853a9357))) (q (q (w 0x26be26a8566935b 0x1354168834f06a5 0x12f43ba89a8869f 0x26c6418899e86a7) (w 0xa124d9c2a90879 0xf124dac0bf03c2 0x260c10d49b7857e 0x26e61f9855e9307)) (q (w 0x10a24ddc3990a15 0xf641dd49bd8732 0x96c11243d987ae 0xf1401783c6937f) (w 0x270e4a5821e9383 0x2f421249c58796 0x2726042878a938f 0x8e44e5c0b50fb1)))) (q (q (q (w 0x273e11787d8939b 0x27462ba839f084d 0x87a4e9c2e308c5 0xa4c3f349d581f6) (w 0xd9c21149d7852a 0xa5414983d293b3 0x27761b382f293b7 0x8324efc9db0d85)) (q (w 0xa4440149e1810a 0x61408349e3852e 0x279e05d809493cb 0xf22223c4470795) (w 0x8e413949e9857e 0x27b605d828893d7 0x27be1e383350791 0x9da4f8c4e10a09))) (q (q (w 0x94c14649f38382 0x27de25e844a93eb 0x15024fcc5310a79 0x23436849fb8906) (w 0x147c220853893fb 0x1da24ffc7651322 0xafc2244a01810a 0x1fb608a87ec9407)) (q (w 0xf3429685530431 0xa12502c08d113a 0x2bc20c4a0784ca 0x15e42124a0987be) (w 0x14942ad4a0b818e 0x283e451855e941b 0x9ca508c2390fb5 0x7a42854a138162)))))))) (q (q (q (q (q (q (q (w 0x285e15f83cc942b 0x12f44b34a19811a 0x286e218844c92cf 0x9c250ec5790f65) (w 0x2f42154a1f84b6 0xf1429285569443 0x10a2511c32f0666 0x7dc4df4a25818e)) (q (w 0x28a623f853e944f 0x13d2515c4910a81 0x15bc3c74a2d8386 0x28c62718502945f) (w 0xc1a519c0b50fdd 0x2d41394a3585c6 0x28e60128094946f 0x112251dc5290891))) (q (q (w 0x2796294844d13ca 0x13da51ec3990611 0x1e9a51fc55d0962 0x15bc29d4a418aea) (w 0x290e02c83088a77 0x86a522c3f30789 0x11dc29d4a47811a 0x13602683029493)) (q (w 0x1b02525c763044d 0x1b02526c7010016 0x80c10b4a4f8112 0x73c3c94a5181f6) (w 0xc041af82e68f27 0x2956172846694a7 0xcae19583d70615 0x295e12f82610f5d)))) (q (q (q (w 0x164a52cc031020d 0x17b252dc07f010e 0x83252ec73f0016 0x2414078466f8cde) (w 0x16cc2d785910b3a 0x89c01c83d294bf 0x298e1a282de94c3 0x1f4612d84050fa1)) (q (w 0x33c06682270c55 0x33e05e8094819b 0x229a315c4050ea1 0x23c4634a65899e) (w 0x223e44783ca94cf 0xf42534c4b10875 0x14b410d47858f0a 0xfd4264855894d7))) (q (q (w 0x29be080883694db 0x1572538c0bb051d 0xf7c20a4a73845e 0x29de059882094eb) (w 0x291a53cc3370591 0x1dfa53dc53f0a42 0x2ec5034a7d811a 0x9061208a50940f)) (q (w 0xd7e232835f05c9 0x1f2253fc2390415 0x101420a4a81845e 0x2a1629283ca9507) (w 0xa32543c0bb0519 0x74442e4a898186 0xfcc50688b490bb 0x2a2e1ab842a941b))))) (q (q (q (q (w 0x25241a2850f0fcd 0x2a361b3841a9293 0xa3a515c57d1455 0x13c04a4a8f8186) (w 0x2a4e01882c89523 0x10a2507c3f5141d 0xbe254ac0c5073e 0xa5c2174a978076)) (q (w 0x34614b80d0885f 0x176a2ecc2970bb1 0x2345274297852e 0x118629884608bb7) (w 0xd4a511c3311445 0x128419543538ade 0x18161f786048657 0x232248cc4ef1231))) (q (q (w 0x128425d48c9811a 0xc5e18683168977 0x260a1a7c40b069d 0x147423548319062) (w 0xc8c2ca446788ce 0x1656202874e88d7 0x1e521a7c36b069d 0x10b4401436b81c6)) (q (w 0x24f429284469007 0x20f2223c55b0abe 0x176428c4983822a 0x2a66076820e949f) (w 0x142a54dc3a91045 0x89a54ec4c303ca 0x2a6c3544a9f822a 0xb4c26c84589537)))) (q (q (q (w 0x10f421c80df0be2 0xf8c1f4842d0d42 0x13a435388191536 0x11dc35784910c9a) (w 0x123c35284830d5a 0x2a6e19b855e85a7 0x148444e89b1148d 0x26c6046853d0a3e)) (q (w 0xb4e2b7849105a6 0x112c549c3351525 0x2a8625e83530892 0xb4e2b782d30a81) (w 0x2a8e01884450595 0x2a9606980230539 0x1962553c2d508b1 0x2aa6348871b11be))) (q (q (w 0x232a555c42d154d 0x2ab61e782f3074e 0x157a4a8c72b12a1 0x10e2557c4c3049a) (w 0x2ac628982a50966 0x3ca559c1ff044d 0x2244cc4ab582de 0x2344d08a469333)) (q (w 0x2ade06380949343 0x2ae6046804f13cd 0xc3c18d82991081 0x34c0468aa51083) (w 0x2aee05d877e954b 0x92455c8aa50295 0x9fc0a08094954b 0x21020a0c08d154a)))))) (q (q (q (q (q (w 0x86c12480d70a5a 0x210655c808d043e 0x2104046813d13cd 0x2a9614c83c8827b) (w 0x34c55c82190a5a 0x279a55cc08d1082 0x4f455c81410286 0x1bc209ec08d1082)) (q (w 0x320a0c37b06ee 0x10920a1c61f0016 0x66427a48419516 0x143c4d74a8b831e) (w 0x13d40b884ba935f 0x12d43d74ab989e2 0x33421e843b0652 0x136160804c957b))) (q (q (w 0x2afe2a284090acd 0xb7a3afc75f0ad1 0x241c2114ac18ba2 0x102420587ae920f) (w 0xe2c0054ac3819a 0xc8c20c4ac5872e 0x3343f843238836 0x1d5e06687568fe3)) (q (w 0x1a2c3c0cd0b0d 0x3342c94007819a 0x1636066858c8b27 0x16ca2c8c0cd0b21) (w 0x3342da45b3819a 0x16be06685ae8b6b 0x16aa2c5c0cd0b15 0x3340ab45ab819a)))) (q (q (q (w 0x2146066885082af 0x25823d7c0cd0f5d 0x3340e64961819a 0x172606685c8839b) (w 0x26922fbc0cd0bed 0x33452b49a5819a 0x19be066866e94af 0x297a52dc0cd14b5)) (q (w 0x15bc38140cd819a 0x169c08f4a5f8e0e 0x16442d94ac78b22 0xdfc0de87ae9593) (w 0x165e2c38596837b 0x2b2e07885910b3d 0x2b362d785a50239 0x15b2567c37509e9))) (q (q (w 0x2c3004ad1880a 0x164c1854ad38e3e 0x9e412a896095ab 0xcd454d4ad784e6) (w 0x2a6e071820e866b 0x2b2a414c0d51051 0x2b2e105820d002e 0x2b660c4817f0515)) (q (w 0xaa41de8209087d 0x102c16883ce95b7 0x5640b1824e95bb 0x2b7e074820a849f) (w 0x27820c9c19309b9 0xa8c56a49e18472 0x94017809495c3 0x22c1e64ae38592))))) (q (q (q (q (w 0x23c1e54ae58582 0x2ba6092846c95cf 0x2bae1ef855f0e8d 0x12a425583990a01) (w 0x12a4257855895db 0x9ec13e874715df 0x9f62548aea84f7 0x12b425484731405)) (q (w 0x2bc6071813895d7 0x270c579c52d1139 0xb7a4e1c08d0432 0x22b257ac5d70b9a) (w 0x4541114af7822a 0x12a45014af983ee 0x22943774a03895a 0xc7418c81ed0286))) (q (q (w 0x12b422482a10626 0x12ac254850106ce 0x2b4c05987f895f7 0x1c0418e83130632) (w 0xd9c57d8aed1406 0x198425484ab0a02 0xc7418c81ed0286 0x2cc20e47f98626)) (q (w 0x2bee08a869895db 0x12143778047026e 0x50c33081ab0ff2 0xc4c18e831903da) (w 0x2bf62bb87468ff3 0x1e2c4b147f98ff2 0x1e2e18e83190626 0x1e4042821f0cfd)))) (q (q (q (w 0x126c15f87010f16 0x1e2e15084530a6a 0x2341e082050a5d 0x122429b809515c6) (w 0x112c227878b0e86 0x4cc09b80db0076 0x12a41898169095e 0x1d1a0b4c661095a)) (q (w 0x2bec0b442058ae6 0x198439587f90356 0x155a0b4c2830502 0x12bc209874707f2) (w 0xa06254831d0626 0xf7c042876912c5 0x12bc12485570cfe 0x12a418e83190626))) (q (q (w 0x1c7c06482890e8e 0x7c413d87010502 0x1cac3fc816502be 0xafc24d40c982d2) (w 0x12b4254844b089e 0xdcc2c6896c8503 0x13d408b807b0a22 0x2b4c09982110416)) (q (w 0x19fc08383f3001e 0x2bbc1248557045e 0xc6418984af02be 0x1b4c254849f063a) (w 0x1d1c26780db0cc2 0x114c0d580c90502 0x5a439587f90e7e 0xa062448a028193))))))) (q (q (q (q (q (q (w 0x1c0229bc4890a81 0x155c1ef83f31402 0x1bba3a1c4af0952 0x2b4c1fc8acf0502) (w 0x1d0c18e83190626 0x12bc2548557099e 0x2bbc124867f12c6 0xc6418981ab0e8e)) (q (w 0x5a43fc873f063a 0x85a064c72b0192 0x36c071867f105a 0x5a60b281ab0266) (w 0x258a140c115026d 0x1d0e1898319063a 0x1bbc05d833d0b81 0x4543a180c9115a))) (q (q (w 0x2ada3a1c6610d32 0x454099478b8116 0x1d0c33f80e30d32 0x32633080c90356) (w 0x13d23a1c3f30e01 0x1fe62bc8ad306f6 0x1dfc03c87db0d31 0x19fc27a83790dde)) (q (w 0x1564117827f105a 0x12a40b284af0356 0xc7418c81e70286 0x1cfc3a384cf0626) (w 0x6ac3fc80c903d2 0xc7418c81e70286 0x7a439f84cf0626 0x2b2064c7470192)))) (q (q (q (w 0x164c56047f9812e 0x12b42548448915b 0xa0c13f827c92db 0xef41dc8079012a) (w 0x1c0402c896d0542 0x9f6064873515d6 0x2bba501c98b0e8d 0x2b063a38165105a)) (q (w 0x1bbc4a8804715e1 0xc64189847908de 0x112c3954ae3863a 0x4e4578c0db01c6) (w 0x112257dc4ad0952 0x57c52cc44b14b2 0x25257fc4ad0952 0x4b6096879500f2))) (q (q (w 0x5a401d81e90cc2 0x1a6405d8aff12a2 0xc7457d82070eb2 0x198425583130632) (w 0x6ac064873503d2 0x434578813282d3 0x198425481ab02d2 0x1c020b4c4ad03d2)) (q (w 0x2bac13e87110752 0x112a13ec0c90e6a 0xbcc16784670276 0xa8413e86ef06f2) (w 0x12b425484ab12da 0x79c0a180c90e6a 0x4ee189831d0632 0x1a6213ec2e508c5))))) (q (q (q (q (w 0x29544b6c10d107a 0x1cd425683190956 0xb455d4a558192 0x81c0af81490216) (w 0x4ec52a896d00b2 0x1f7a09dc1690e7e 0x1a644a8836b00f2 0x7c40618afb15fe)) (q (w 0x6ac0b4813b0cc2 0xc64189816502be 0x1c0209dc207063a 0x2b8c0a1416980fe) (w 0xc6418981ab03da 0x25b60648735063a 0x30c41e803b0259 0x25b40b2815f03e2))) (q (q (w 0x1462096c6610276 0xec41e8815f8ac6 0x97c2d780d10e22 0x43c0fb849f044a) (w 0x37407180c9107a 0x8924b6c1ab0272 0x25b40658a5584be 0x4e407180dd01c2)) (q (w 0x6ac41e8113025a 0x19840fb86d3093e 0x25b603c87da825b 0x1052096c12d0d31) (w 0x89456985650152 0x82c11782890af2 0xf4255dc1f70f2a 0x16c438883b10812)))) (q (q (q (w 0xfc08f85a3000e 0x2aec076843705f2 0xc4c26b84d5107a 0x1b4c24f831d0632) (w 0x2aee3a384b306f2 0x2b4c2af83df0839 0x2bc063828304fe 0x13d409484a91576)) (q (w 0x1bbc1bc84f70e8e 0x6ac0f381430902 0x11d44a881e90e7e 0xc4c18e813b025a) (w 0x9ec06487350632 0x2242e0412d8d32 0xb9419e829a8277 0x50e05d83190c82))) (q (q (w 0x50e0a1812d0cfd 0x11b4231813f0249 0x1cd425681650956 0x862064c1430192) (w 0x2340648521105a 0x3260b2812d0cfe 0x2b042bc83f90ab9 0xc7418984af0e8e)) (q (w 0x19fc064813f8952 0x19fc0b2882d025a 0x49423340c9825a 0xf8c1f485d6825b) (w 0x6ac50f41438b1a 0x9ee06486990d66 0x9fe25484af0aad 0x8a2141c7cf0445)))))) (q (q (q (q (q (w 0xea4484431384b6 0x1e404687010e8e 0x8bc25484af0432 0x32411c86b28633) (w 0xc7450f8698863b 0xc7606486b30356 0xc641fcc1f50449 0x19fc388827b0d32)) (q (w 0x1acc34c825b063a 0x5dc21d40c98192 0x1d4c3a7427b82e6 0x13c07c81488633) (w 0x190608a880e863b 0x117608a845d0fc1 0x219a484c4051119 0x165c024486785aa))) (q (q (w 0x165e16d888a8093 0x222e06d81f5042d 0xc4a44ac22f1129 0x8142a04313822a) (w 0x2aee0468218840b 0x1acc34c825b0ad9 0x118439a84cf040a 0x15bc39f84ad0956)) (q (w 0x15c438f8711080a 0x10144cb42058a82 0x816102874688c3 0x21b2256c0db0421) (w 0x1bbc39f8ae385aa 0x2bc6102877d0922 0x7dc57887e30cc1 0x1c4411789f90e6a)))) (q (q (q (w 0x2bbc124867f0d32 0x4544584af18ae6 0x198439f86ef1163 0x81424584830912) (w 0x2bec578872a95f7 0x27e439a86990e22 0x2a0a578c7470ae6 0x2b8c3884a8386ea)) (q (w 0x122c395847f0e6a 0x124439f84950dde 0x1a6257dc661040a 0x2bec38882d511fa) (w 0x1cac23b873510ee 0x21de39f82050906 0x23f626788df0d31 0x1a6257fc0e314fd))) (q (q (w 0x9dc57886b304b6 0x1acc43b8afb0386 0x12cc3d74b0195e2 0x2d45804b03896a) (w 0x13da578caf10d66 0x280c38f4b0186e2 0x23f439a4a0395e2 0x1cac57d88770a62)) (q (w 0x45445748fd9406 0x133c34c8711115f 0x11c424487350dde 0x2bec43b820511fa) (w 0x21de15483bc840b 0x83247ec02d020d 0x3bc21c4a03845e 0xacc21e40ef887a))))) (q (q (q (q (w 0xb6c4554af181ca 0x95c4ad48ab822e 0xd144d783ce95f7 0xd1c26a84f4960b) (w 0x2c261cd8422960f 0x2c2e2d781130b19 0x9fa586c1c304e1 0x135c2d7427f87e6)) (q (w 0x13d40b884f0961f 0x2c4e19087ae9623 0x168a09fc82d027d 0x16ca58ac11f0b56) (w 0x1d6a58bc25d04ae 0x187a438c4cf10e2 0x2bbc1cf822f1426 0x187e39f85750a0e))) (q (q (w 0x284e3a385791581 0x29c2ae87690e85 0x9dc138822f013e 0x231a3a1c4a9095e) (w 0x89409d85c103ea 0x1d1c3a181c30cc2 0x1a6412d8a130d66 0x12ac30f8a130d66)) (q (w 0x1a6412d80c90952 0x1c4450986b30e8e 0x13740cc82288277 0x1b4c24f85b10bf2) (w 0x22c51c83cc8c3f 0x289c34c474387e6 0x1c7c09d867f0d66 0x284e0508272918f)))) (q (q (q (w 0x2bbe09d87db0cfd 0x214577822f0ab1 0x15e413f87010d32 0x4ec33f84a9095e) (w 0x4ee38f88c70e8e 0x287a13fc16f0415 0x1a6425484af112a 0x104c13481c30b0a)) (q (w 0x81627482050276 0x44c3f3895f14c5 0x1eec3e5837306da 0x94c20a82830ea6) (w 0x9242ae828507be 0x1b4c254849f095e 0x4ec05d84050192 0x1c7e1ef8a828e03))) (q (q (w 0x1d1c124855d0e02 0x12bc10286b30d32 0x106a102c13b0952 0x2d41914701816a) (w 0x1f2c3f3834d0c3e 0xc4c12d87530ada 0x81409d84050d32 0x15dc560461f8cc2)) (q (w 0x1cfc30f86b30e8e 0x1a62102c661040a 0x187e09d84050fd6 0x187c359813d027d) (w 0x4ec2098165040a 0x596286845a827f 0x5a2102c4cf10be 0x37439580cd15d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c105801701c6 0x5a60fb86d3093e 0x106a395c0e10199 0x454559489591e2) (w 0x38c06e8735019a 0x1f6c1058169002e 0x5a60fb86d3093e 0x44c1d8800f1591)) (q (w 0x89c1e885c1047a 0x4ec20286d3093e 0x97c09f867f03ee 0x21442d745c184c2) (w 0x5a400b80dd0dde 0x1b4c24f87db0416 0x97c0fb813b080a 0x454433416984c2))) (q (q (w 0x19fc2e08168893f 0x2843ed4169827e 0xf7c2ae822f0b83 0x12a42578a83132e) (w 0x892257c13b080a 0x19fc34c81f702d2 0xa320b4c661027e 0x1e43bf466195fa)) (q (w 0x324142822f0fb6 0x1cd4240814a8da7 0x94c3ff87bb021a 0x1b4e02c80c90da6) (w 0x1cfc3e9810d044d 0x7dc05d80590da6 0x1bbc25787468da7 0x1acc0b486990da6)))) (q (q (q (w 0x101409f867f0c3e 0x94c33044af8276 0x140a330c73f0192 0x1d3c2bb873508f6) (w 0x1cfc33087530e8e 0x1a6436986ef095e 0x32425484ab0176 0x4fc33f813b080a)) (q (w 0x32630f86b302d2 0x49a09dc05500e5 0x4fe0a6814508f6 0x82a08dc11b0b2d) (w 0x9c43ff81698256 0x12ae1ef88068953 0x1052257c25b15f1 0xaa4469461f86ea))) (q (q (w 0x19fe15487808cc3 0x27ca34cc22f146d 0x2ec14246b3816e 0x32606487108da7) (w 0x1bbe13b80a704e1 0xb7c01b8039026d 0x9e411d8b168e23 0x11ac25a8ac28e6b)) (q (w 0x9742b284f509e6 0x9da39fc8e304ae 0x298c1e747358e6a 0x102c0c9895a8e8f) (w 0x1e064b081c3162e 0x2b52463c2af0771 0x45446f8ab30946 0x8b6116820091e3))))) (q (q (q (q (w 0x4d409c818f0241 0x257e01c8134831f 0x298e124857911ad 0x54607981510401) (w 0x2b062ae85430acd 0x3cc09b814f0241 0xa2a564c18f156a 0x115c2b44aeb8356)) (q (w 0x15a2577c1350a8e 0xa8c4564afd84b6 0x8a425181130616 0x102412d83130ebe) (w 0xea41e9834b13b6 0x4d455a813693b7 0x2c6e4b087349633 0x1e0258ec457031d))) (q (q (w 0x16a458e4781836e 0x4d4149830b1572 0x8dc0748210963b 0x2c862ba879a963f) (w 0x3cc0994b23817a 0xaac1688ad481e7 0x2c740e2837c964b 0x15e41474b1d8272)) (q (w 0x70c4714b278492 0xa242a587be91c7 0x4443d747bf842e 0x20341444b2985b2) (w 0x12c44a9480d8ab6 0x50a49ec55f127a 0x444a741438106 0x4400b8138929f)))) (q (q (q (w 0x129c252851892a7 0x2cb6151830a9657 0x31c2bc89711135 0x16ba597c2490d22) (w 0x31c59341af835e 0x37411b82109663 0x8440bb84b89667 0x15b225cc0e30c0e)) (q (w 0x97c4a04b3589ae 0x7dc06e80ca966f 0x8ac2b540cb81c6 0x10bc28c422b8a8e) (w 0x6ec0d885ae9673 0x6be0dc81ae9677 0x6e625e848508a1 0x2cf604380e10f29))) (q (q (w 0x1ad2596cb2d0771 0x1ae259fc6a50372 0x324335862f1262 0x2d060fc89609263) (w 0x12b611784ad1179 0x2d0e25e8a410aea 0x12b625e84ad0f4d 0x2c9615182d71649)) (q (w 0x257e1e9803712bd 0x8e44f08b4104e1 0x1d125a0c5d3162e 0x1c74394873d1686) (w 0xf7c15083271682 0x2141dd83bd1666 0x102420289df0752 0x231a5a1c7510816)))))) (q (q (q (q (q (w 0x164c463c30b126e 0x24944af808700fe 0x102c5a180e31072 0x1d444ef83a90812) (w 0x21e256869280ff 0x2d0e2ba85770d55 0xa8434f869b010e 0x2141dd83bd07be)) (q (w 0x17ca043c3a9080a 0xacc0fd84b90b1a 0xeec1de820f126e 0x102c46345f381c6) (w 0x257c2f98a5b0812 0x1fc04380e3124a 0x1fe3a889df0752 0xf6459983271681))) (q (q (w 0x2c1c47183bb077a 0xca427b40878386 0x21a2f9c7f70642 0x1d444ef83a9010a) (w 0x10417b408780fe 0xff44e386aa918f 0x282c3484937880a 0x24de20283fd126e)) (q (w 0x241a52dca730419 0xff44ef8ab906ce 0xef4193840b0812 0x1aac05e83a90776) (w 0x8f41084a73880a 0x7e428c4b3381ba 0x15842678ac301a2 0x1ac42eb8a7309ae)))) (q (q (q (w 0xeec1de83271666 0x277c204840b0752 0x29cc2bc869094e7 0xea41dd83df126e) (w 0x1fc3a88405010e 0x164a03fc69f010a 0xacc195808783f6 0xeec1de8607041e)) (q (w 0xd2c1e9493781c6 0x277c1d4893714e7 0x1fc071895f010a 0x32a03fc7510752) (w 0x2cf411a809d00ee 0x7dc1068a611656 0x1de3ca83a90776 0x27611381151159))) (q (q (w 0x89408a8563149d 0x21403b4937844e 0x1ab203bc9df00fe 0x10417a407f967e) (w 0x45422f4a4f85ae 0x22641768ac8967b 0x2b2615b82ed87a6 0x174c2d38aef031d)) (q (w 0x80411683d313be 0x2b24001801b002a 0x16b42cf85a70b86 0xc9c1ec89df0ba6) (w 0x29cc1d483bb077a 0x167c0a840038752 0xd2c1a388c682a3 0x5442e385d3056e))))) (q (q (q (q (w 0xc002800112be 0xeec1de83d9064e 0x1dc3a889df0752 0x34c40240038d2e) (w 0x155c45e824f0a96 0x32433c876d0abe 0x704058827882a3 0x235c4e8822f0c36)) (q (w 0x8063968719017a 0x12f445e81050bdd 0x80415083df0d36 0x9a415083df02a2) (w 0x19dc2ba868082a3 0x8b605887348403 0x8b215bc5750d35 0x2c5c4ad422d8382))) (q (q (w 0xf4c0db896108ae 0x540c78139026a 0x18022e3c5a70036 0xadc30c80b91332) (w 0x1dc1fe81510402 0x1d4420585d3045a 0x2ce20a8c32713be 0x4e2100c561099e)) (q (w 0x13cc17884bb02ea 0x174c0e18201145a 0x54434f42f19656 0x174c2e387f705e2) (w 0xc59589df0816 0xef4193875107b2 0xf4a0a8c3a90776 0x29cc3fb82f185ae)))) (q (q (q (w 0x92452045618002 0x1a4c348869b0d0e 0xbac1e945c78cd2 0x1fdc2e382011572) (w 0x277c59583270ba6 0xef41ec83bb07be 0x2c742e347358752 0x6c155801507a6)) (q (w 0x15842d885e10e6a 0xf7c4ef8b2b064e 0xea41de83d90776 0xc9c2b081510d3e) (w 0x2cac1de83d90776 0x277c3a880770006 0x10143a8840b0752 0x28413c40038ea2))) (q (q (w 0x169c17641518152 0xa8c2b085d30b3e 0xbb64ef83a90032 0x171e4a989df0be6) (w 0x70c2e381510771 0x171e291844882a3 0xbb405e89bd0d15 0xff434b86910d36)) (q (w 0x1a42176c40b0812 0xbb617682b7856e 0x1a2a0a1c07d0285 0x2f44de8143149e) (w 0x277c34b86910d36 0x17ce1d483b907fa 0x17ca39aca4f0285 0xbb620582ed056e))))))) (q (q (q (q (q (q (w 0xea417688e302a1 0x1a1a0a8c40b0812 0x54403c8669165e 0xc03b87510d3e) (w 0x9da001c751080a 0x1a040e18a1f014e 0x174c116860b13a2 0xff405e840b04b6)) (q (w 0xf6433e867707be 0xea41dd83bd064e 0xbb6505866a82a3 0xff44ef867702a2) (w 0x5461d483bb07be 0x4e22f9c46f0891 0x164c00d80150f02 0x15842e9830b0bfe))) (q (q (w 0xc4c47389170816 0x57c473478184b6 0x12f435a415f83fe 0x1fde3d985570d5a) (w 0xaac402c2df07a5 0xea4217815f0b26 0x5409a48c78816 0x245e55985930036)) (q (w 0x2d0c3908b310d69 0x45446347f78fee 0x16c418585cb122e 0xea42b088c78ba6) (w 0x2cc2539c40b13be 0x15e41248a1d0f7e 0x1c7435881f5017a 0x5443c08a731656)))) (q (q (q (w 0xef419383df07b2 0x3244ef83a90776 0x158420588c682a3 0xf6419381510e8a) (w 0x277c1d483bb077a 0x6459288ac82a3 0x1e0601b8b1887b3 0x1e041e947bf8226)) (q (w 0x166e2cd80070226 0xb7a3c0c4c7020d 0x44c2c948c78546 0x96c47389db0452) (w 0x29ce4ef801913b7 0xee4509c0a91425 0x5441d4825b14e6 0x29ce3a880770006))) (q (q (w 0x1a042f9c4310be5 0x1db633c867b0eda 0xf720b5c0c902d5 0x32413243dd8192) (w 0x21ee064887a84cb 0x22ca443c0c9110d 0x32445b48b38192 0x1fce06487f2916f)) (q (w 0x233a005c0c90015 0x3243dc48cf8192 0x78606481e08f73 0x25a249dc0c91275) (w 0x3244b749698192 0x26d606489b492df 0x2b123c9c0c90f25 0x3245034ac58192))))) (q (q (q (q (w 0x3260648828940f 0x1c7435880bd1319 0x5bc0e648298c7e 0x7f42ce8903035e) (w 0x29844af87bf0e22 0x166c2e583d9164a 0x174a564c0190752 0x57c21785cf118e)) (q (w 0x1db44148ac9000a 0xa8403c89df0752 0x2cea3b6c40b0812 0x1efc38881fd0b3a) (w 0x2c94463c5cb14c2 0x641d4859b07b2 0x102433e807d07b3 0x12dc2794ac98816))) (q (q (w 0x3442d78b3b0ba6 0x43c2b2825f085e 0xf6455988e702be 0xea43b68ac91052) (w 0x102c204807913be 0xea41e943d982a2 0xa5c2a38910885f 0x6ec2e585cf0b66)) (q (w 0x44a982df1206 0x166c46388ac8edb 0x277c39a476d8eda 0x1464110875e8e6b) (w 0xa5c2ff854309ba 0x240c2e585cf0fee 0x254c16f81350356 0x460008011002e)))) (q (q (q (w 0x1674481816f0b5d 0x257c3df871103fa 0x166c45685cb14c2 0x277c39a876d0022) (w 0xea41dc83df0816 0x1e45398829085e 0x1d4403b800302a2 0x1dc0a8807d0252)) (q (w 0x4609487510006 0xf7c00882ed0ced 0x1dc1fe83a90772 0x46094875114e6) (w 0x13dc10081fd1675 0x247c0d7420189e2 0x277c2c68049025e 0x441ec83d28093))) (q (q (w 0x29cc03b80030752 0x2cf2008c1290ea2 0x7d404e82230aca 0x36c03f8249043a) (w 0xca402482010266 0x20a418583210546 0x102403c8a730752 0x163448b82a10816)) (q (w 0x161c2cc8b190b22 0x45455989df0b2e 0x1dc0a880190022 0x12609480030ea2) (w 0x19c410089bd0d01 0xc2c19082a30652 0x19f433587c10af2 0x16342c880490cee)))))) (q (q (q (q (q (w 0x277c1d48019122e 0x29cc03b815107fa 0x2acc3a8840b0812 0xc00881150b2e) (w 0x20a433e40498252 0x165c02483b90286 0x1e42058011022a 0x1d441d4815114e6)) (q (w 0x4a400189df00ee 0xf4a008c751080a 0x1264af8ab50e22 0x57a03fc1290005) (w 0xc2c2eb859301a2 0x1d14204840b0ac2 0x443a889df0752 0x17aa03fc01900fe))) (q (q (w 0x1ddc37a809d867a 0x1dc03f82a30d0a 0x12203fc62b0022 0x173404181430e6a) (w 0x1dc18585d70b42 0xea41dc83d713be 0x1fc1dc83e90ea2 0x1d143a8840b0752)) (q (w 0x1f7c58c40498022 0x253c2cb85870b32 0xc3bb81151566 0x1dc03c80490c56) (w 0x46008812913be 0x180a024c1ab0509 0x544001407f8016 0x1dc3a88011080a)))) (q (q (q (w 0x70c27b40038252 0x34612c85b28023 0x1d44001840514e5 0x102457a40038252) (w 0x19a4597869e825f 0x1dc3a884050d0e 0x5461d483bb00f2 0x57e00288f11009)) (q (w 0xf4c08a834b025d 0x277c1d480051566 0x9244b888ce800b 0x37c1308ac2825f) (w 0x44c4af81fd0452 0x175c2c681af94c2 0xabc00284090816 0x54441183b90566))) (q (q (w 0xc4ef87510752 0x1a7c5318690800b 0x19dc505868482a3 0x1a1c0a886688403) (w 0x4a43a88077080a 0x141ef8003086a 0x8860a183bc82a3 0x50a04ec09d117d)) (q (w 0x2741de81af835e 0x10d44ef83a907d2 0x102c0018151000a 0x257a04ec7510176) (w 0x163214bca611116 0xef415982a902be 0x175c2e682970286 0xf5c4ef83a907d2))))) (q (q (q (q (w 0x102c0018151000a 0x80404e82490ea2 0x141ef83fd00ee 0x4da04ec7510c56) (w 0x164c0e2803d0226 0x1ad41cd815f0c1e 0xc2c59089070b9a 0xabc1db88190bae)) (q (w 0x277c1d482b30552 0xf5c1ef843507fa 0x102c0018151000a 0x1aac3a880bd0d72) (w 0x6ba04ec62b013a 0x1d44205800513be 0x5441d4809d077a 0x1600283e90006))) (q (q (w 0xada04ec00b0bdd 0xe6c21b84290022 0x1634306837d12be 0x1a2c05e807d045a) (w 0x174c2eb82b307fa 0xabc20585ad0bbe 0x1a7c4ef84090772 0xea400288230776)) (q (w 0x1a443a8862b0006 0x1cfc37741518c56 0xc4ef87510386 0x18344e8869a82bf) (w 0x174c11680bd02be 0xff44ef869107d2 0x5441eb83df0c56 0x1a7c00287510816)))) (q (q (q (w 0x57e00585fc82a3 0xc4ef82b313b5 0x6be0a880050ea2 0x6bc1dc8a130779) (w 0xea4002815104b6 0x20a457e8696800b 0x128c25383bb00f2 0x1cf447186b082a3)) (q (w 0xaa43768b211416 0x2f40a8895907be 0x19f43a284050e3a 0x1dc1fe8003000a) (w 0x2982001c3a90ea2 0x91c459400583ee 0x28f203bc58103d2 0xbda0a8c0590926))) (q (q (w 0x34c10d403f807e 0x2c2ea41af81ae 0x8b63c9828c8403 0x91e50380f70299) (w 0x1ee4120854b14d9 0x1e640e788590f26 0x286a0e7c249164e 0x5bc138424188ea)) (q (w 0x47a14bc20b1596 0x8dc2d942af88aa 0x16437042b38462 0xbb60298094856f) (w 0xd2e333877f0de9 0x50a120c0fb0481 0xea41de82f305ae 0x74c0ef816a8737)))))))) (q (q (q (q (q (q (q (w 0xabe1578518876f 0x228439d84750899 0x22fc37a80fb05aa 0x2c9411043d78542) (w 0x8861f183a905a2 0x1fba1ecc23715bd 0xcf42ea43e3838e 0x18ac32c80c70853)) (q (w 0x47a217c0030c92 0x10de55988e7032a 0x1964063898d0ccd 0xc31380790c56) (w 0x164c44c84368ac3 0xc2c2d3864b05e2 0x1d4432784090ba6 0xef41dd83270556))) (q (q (w 0x10bc3298add0ac2 0xc1d4864d0c92 0x73e2bc81ce864f 0x89c2b18261055d) (w 0xe6c46942af844a 0x1d2c0f3862506f2 0x22fc3988077140e 0x18043bf81cf0dea)) (q (w 0x275406980f501f2 0x2ec20589df043e 0x164c5964077880a 0x1f4178839b8286) (w 0x1dc124834b0106 0x277c00183a900f2 0xd2e05d840b0812 0x1dfc1de83d707a5)))) (q (q (q (w 0x2ec1d480770492 0x101430040778696 0x17aa1a5c0770112 0x1dc04480bb039e) (w 0x20b44b840778696 0x1de193807702c2 0xd2e041807d0735 0x1aac05e8a910bd1)) (q (w 0x2242f4439b880a 0x1de19380770736 0x27b414781db04c9 0x90c3c988b283b7) (w 0xe6e2bc81db0496 0x19dc3e0866b0d0a 0xc9c20280770c52 0x2f421440778ea2))) (q (q (w 0x10dc0078592864f 0x16a4327864b0baa 0xf5e1e9889905ae 0xc2c1a583e90ed1) (w 0xea41e982d707ae 0x194c20584090c9e 0xc2028659064e 0xb7c11083b8864f)) (q (w 0x16c400385cf0562 0xe408f85a30b4e 0x1d7c11484570332 0x2b82003c3a907a6) (w 0xc9c3a8411f8556 0x102400180068443 0x96c47389df0816 0xaae26b8568800f))))) (q (q (q (q (w 0x1a4405e877f0d15 0xea40a182f10563 0x277c110840b080a 0xbc659283d28287) (w 0x50c1dc89df0812 0x1014158807d0752 0x226434a41438442 0x3ec450844d08ea)) (q (w 0xa841d482e9104e 0xea40a183bd0562 0x1d6a0a1c221080a 0x17ba110caa70a1a) (w 0x1dc00381430112 0x1d420a1c6690ea2 0x1e03b8143000e 0xe6c34340779392))) (q (q (w 0xac605e839a8287 0xc9e2ba8389084d 0xea44f081fb05e1 0xbc61488409000e) (w 0x1a6c30680b107c5 0xbc434581511612 0x2f415083fd000e 0x101403b83df0d22)) (q (w 0x2f4316814280ef 0x50c03b8a008287 0x101400386910d3e 0x50e26b84f280ef) (w 0x1de00180770c95 0x264c24384bd0b8d 0x1de03b875085e3 0x47608e85a50bad)))) (q (q (q (w 0x14642ec8adb15bd 0x158c12f85ab0656 0x8942d185a9032a 0xea416a82af044e) (w 0xf4c20589df03ee 0x1dc1d480050006 0x115416f432b800e 0x169c2b185cf0a32)) (q (w 0x102c1578227044a 0xd2e0fb89e0855f 0xc19582af07a5 0x1c1d4800503ee) (w 0xea4408875100ee 0x25bc1454007800e 0x3040e7874480ef 0x101412d871d0d62))) (q (q (w 0x129c31f85670ad2 0xc003865f0946 0xe003867d0d2e 0x129c28c81f70d2d) (w 0x1c00184a50752 0x11fc1af84688007 0x73e4328464800f 0x20da157c47f1029)) (q (w 0x138423240f781ee 0xe2c1cb86888657 0x124c0e9814c86bf 0x15d41cf842a8737) (w 0xf5e20886888753 0x141a193c411064d 0x15d44c943e389c6 0x12f4243844a884f)))))) (q (q (q (q (q (w 0x10be41b816a8853 0x10ba21bc481024d 0x6843f98a51113e 0x1234217c149029a) (w 0x150222ac0fb00b2 0x17aa251c4910af6 0x29e422544a5809e 0xb361668308894f)) (q (w 0x52428cc1a1024d 0xc341aa82cc8ac3 0xb363de82e70f7a 0x1eea230c0b508c1) (w 0xccc510456384b6 0x15022c3c6cd0aae 0x20ba2cbc4910ade 0x3e43004599816a))) (q (q (w 0x16a626788568b37 0x10be07d87c7085d 0x29e22e3c5311451 0x86c226844b005e) (w 0x5aa2ecc51d0a42 0x86410f820301ea 0x134c08c845a8bbf 0x134e36a814a8233)) (q (w 0x9da315c4050ac5 0xe641ee463f836a 0x1b560a882b7018e 0x10bc214804f053d) (w 0xcaa217c0fb090e 0x148c2a5816b0192 0xa2426382648657 0x6d40a146e18ab2)))) (q (q (q (w 0x2f454885ea8e6b 0x1d461aa82e68e7f 0x119a3b4c3050612 0xb5c56a476d899a) (w 0x15862b0814c8eef 0x1e661b381ab09e9 0x5423dec48b0a7d 0x5461cc82b707ba)) (q (w 0x10aa15bc7470829 0x3540a343dd872a 0x14c4003474781a6 0x1efe2458540800f) (w 0x217a3b6c2cf0ed9 0x23123efc4090a8a 0x18c03947f7816e 0x7740e8816a900b))) (q (q (w 0x2046274858483bb 0x1adc2bc84050e45 0xfb41fa8688902b 0x34612a80d09033) (w 0x92c12182650459 0x26920edc0bb03b6 0x2dc410422d86e6 0x20a643289aa904f)) (q (w 0x10a606984290c85 0x76a416c63d03b5 0x38406548378c72 0x386298898a8197) (w 0x1a6a42bc3771149 0x10ea432c6930906 0x2332445c42d01c6 0x227e124899b0886))))) (q (q (q (q (w 0x992452c0bb119d 0x22b6593828910b2 0x1ab426788df0d0d 0x22c645886869167) (w 0x47a45fc5b5126d 0x2a04303411f8522 0x137c23342918422 0xa1c2618264918b)) (q (w 0x60408348c78ab2 0xb4e169866a919f 0x21da478c4df0a11 0x1e042264907810a) (w 0x252c224444d8892 0x1e4c0a547818896 0x148c3c047938f8e 0x1f1a3c0c4bd1126))) (q (q (w 0x244631987c780b2 0x11a248fc1150409 0x12143c0494b839e 0x1de13280768f03) (w 0x12b24a7c00b0bcd 0x138445b495387be 0x259c4b749598a06 0x231617188c4931b)) (q (w 0x23c215ec2bd0ff5 0x130c0b547fb870a 0x29640c0844a91e3 0x12f428d851d1126) (w 0x112a4d5c4830ade 0x1db24deca5902f2 0x1fb433b476d821a 0x269e23789a69393)))) (q (q (q (w 0x228e2ab88a30d99 0x27461a1818d0f5d 0x27562ab852314b1 0x1a424edc0cb0415) (w 0xccc36649ed944e 0x6042274a018aae 0x28a61fe89c69437 0x23ca09bc041026d)) (q (w 0x11e446248f38056 0x10a606c8428918b 0x177a2fbc1710bed 0xa4c57a45df92e2) (w 0x12862508b0292e3 0x2ca251ec4831541 0xd1c5824a518526 0x298e4928abc94c3))) (q (q (w 0x156c0c4878f0991 0x150422089c10596 0x155c28f83c5066e 0x15c429e851b07e6) (w 0x29262988a488883 0x28f229dc48f0a75 0x262228ec9a90a3a 0x1fb438c4a3d817a)) (q (w 0x157c2a588f094db 0x138c28448f18ab6 0x147434d4a73870a 0x15241f6858694f3) (w 0xf5e20783d69503 0x492279c17709e5 0x11e446287fb0342 0x91443141258016))))))) (q (q (q (q (q (q (w 0x20641eb887c8343 0xe541eb481987ea 0x2f440c842b084a 0x6fc0da85b487af) (w 0x177e3f985de9033 0x21f6141876d0ad9 0x1092462c4050fce 0x2312550c3ed081e)) (q (w 0x60452c4ab584b6 0x54252cc431134e 0x23b40b54151817a 0x148c2ad48ed8fe6) (w 0xb7e2e782de957b 0xa422e7c0590de1 0x2cd42d9429181c6 0x3b43374ac3962e))) (q (q (w 0xaca337cb1f0422 0x482159c5910556 0x13ac3ce4121806a 0x16ac2d181209593) (w 0x9dc1188237032a 0x1b32090c1c30fae 0x15242ab42318a92 0xfbc1fb8200846f)) (q (w 0x1f5e01683cc8b47 0x1ee614581d50f71 0x106a565c1d70515 0x10141858adb9292) (w 0x1cf41f083e70b26 0xebc46e4adf8dae 0x2b0215bc415056e 0xaaa570c4b109d6)))) (q (q (q (w 0xfd452642ab84ba 0x11cc3f24aef87da 0xfdc3444af58862 0xfdc04e4afd87de) (w 0x15cc1574b0387de 0x2c160df8b16855f 0x2c2621880fd107d 0x2c76119823b0b65)) (q (w 0x2c161398b0504f1 0x12cc15283710659 0xebc2a283da865b 0x8f42d943db8812) (w 0xab43da4b1f846a 0x175a076c0ed1532 0xf4442883af1562 0x14440fd82b28f6b))) (q (q (w 0x9ae108820f04d6 0x9be117826f147d 0x2182159c76d0f09 0x11ec55a41cf839e) (w 0x96c20285850ea6 0x2a0c05389968edb 0x1d4c4624a3f880a 0xe41ea48c5880a)) (q (w 0x2b141654ab1844e 0x2ad619783550746 0x13d2590c35908d9 0x38c35e4b2586e2) (w 0xb0c18f82988d7b 0xa741e54b27858e 0x25a618f800b12d2 0x1dda594c2c10531))))) (q (q (q (q (w 0x1dde17c82f7054a 0xa4e1498295079d 0x1e14428834d0bf5 0x6743a945fb87aa) (w 0x17ee2fd878507a2 0x33607180dd0199 0x2b0a40fc22f103d 0x2b0e582823b0466)) (q (w 0x3364ef81f70199 0xb2c015802500d9 0xfe1bc803e9657 0x1024596c3af07a1) (w 0x277c20485fa965f 0x13d425b8b0e9663 0x175c59d837109ee 0x2c3e1d883d0896f))) (q (q (w 0xc8c20d88e91265 0x98408787fe9267 0x20420285fa9673 0x28ce0e18a329677) (w 0xaaa59fc3e70f5d 0xd9421142ab8a22 0xb1c5628969108e 0xecc1e682c50056)) (q (w 0x22c3004365878e 0xebc42884b6958b 0x28442f7485187a2 0x1f3c2a18a5a9683) (w 0x164458f47cf8ad6 0x10ac511876094b7 0x19ac3e085791416 0x1e40458b408ec3)))) (q (q (q (w 0x28e451385ee8f83 0x1f063e08991017a 0x7dc0558a030511 0x17a42f785791416) (w 0xfcc03c808b0122 0x2c0868b208123 0x17a419781f7044e 0xb3c50584230d0e)) (q (w 0x2f41e883d307fa 0xe9c28f899107e6 0x24445a83b30a52 0x9bc13840918f82) (w 0x182c0e3837904ee 0x27041b286710a4a 0x2f4301808b15ca 0x19a43b083f304b6))) (q (q (w 0x2461f980910d02 0x10242b28b2514ad 0x24dc0ca85b48157 0xec455988e7161e) (w 0x5cc0fb836b0196 0x7dc48287950fb6 0x1d860fb8a5504df 0x7dc4828a550195)) (q (w 0x2c3c09580aa8f83 0x4ae3e08ab311ce 0x2ae055856509e5 0x21441ea82d7158d) (w 0x12405544f3961e 0xd3c2798253045e 0x1aac05d871d13be 0x89412f8261044e)))))) (q (q (q (q (q (w 0xb7c1e9404983ee 0xe9c58f8343000a 0xfbc1fb83c915a6 0x1243738ae50582) (w 0x7dc11282610e3a 0x24dc5874005801e 0x37406685b50762 0x82c54886590fc6)) (q (w 0x98412f800f000a 0x1c7422982250c02 0x1aac56280bb03ee 0x19dc3488a270e42) (w 0x1e414840058122 0xa7414c8a448093 0x18141ca800b063e 0xfcc3cd842b1082))) (q (q (w 0x2ae05e80918aea 0x12c435e40cd800a 0xb7e4c985570e32 0x18441cac0791195) (w 0x257c56a43d38522 0x641528b3115ba 0x1844108851703f6 0x13ce4ef80e30fc6)) (q (w 0x157c2a584c300ed 0x2042c840778ab6 0x2c7c137885180f6 0x7dc482871d046a) (w 0x12f44d3426f9672 0x1f8c06d8719126f 0x76c32c826f0416 0x7dc4f68b430d56)))) (q (q (q (w 0x9be31c89df0d22 0x19da066c005019a 0x33600280cd0156 0x1a42501c2cb1489) (w 0x289c3464a0b943e 0x295600180cd0ce6 0x2414428c851163d 0x19543b08b3915ab)) (q (w 0x277c34681f703b6 0x15e433986350dfe 0x18d41584add8006 0x97c45f4b218006) (w 0x1f041d888e7161e 0x2ce43f1820b01ba 0x277c56e868d03ee 0x1be459086550dfe))) (q (q (w 0x295435380030ce6 0x1f8a3e0c003019a 0x28ec4f448bf83ee 0x28ee25e82bf090a) (w 0x2a624d8c9b10a81 0x7ec2e44a558102 0xecc1e245c98422 0x1643e94add87de)) (q (w 0x2c8632281da8fa7 0x296625e846f14b1 0xab416883e10eed 0xddc42b82f7082e) (w 0x1f8c3974417808e 0x199434e81f714b2 0x1dde103822f1642 0x146c291835515d1))))) (q (q (q (q (w 0x99c26185590a0e 0x137c05d828b04ca 0x8341d3890c90af 0x205a486c76307a2) (w 0x144c4474395872a 0x3d410b488f874e 0x25ee4bd844e95d3 0x149c5744b218202)) (q (w 0x7a43c388c704ca 0x23444d47878492 0x14ba574c0bb118f 0x35c06c831f0766) (w 0x2cc611c8686964b 0xf125a0c37b0c35 0x2d162ab89c112ea 0x189c31d86410c79))) (q (q (w 0x18f25a3c1ab12de 0x94c132862715f2 0x92c1218b47051a 0x156427e828e968f) (w 0x13f45a385ee89fb 0x146c4d580bb1176 0x13f64cd8a490a82 0x16bc0e680430b19)) (q (w 0x241459c817104be 0x222c3ff81351566 0x277c0fb81150c82 0x21e43f1404381c6) (w 0x2d1243cc1f71116 0x2c9a559c51b0a3e 0xbc64c982f10a92 0x87c29388d50ab1)))) (q (q (q (w 0x1c64445871a968b 0x2425a3c6770cb2 0x149416f4b49818e 0xa8440b42df87a6) (w 0x2d2e29284b10796 0xb7c117855b0abe 0x1e5216fc29100f2 0x2b560fb8b3915aa)) (q (w 0x149428a8a69131d 0x38c1f983d30fc6 0x26e45a5855a94d3 0xa4403c8a69045e) (w 0x14941e24a6987e6 0x2ec31c887a9697 0x92c1328a86969b 0x2a1e31c824312de))) (q (q (w 0x18e4543898d14e1 0xf2c03c84ac950f 0x113c47e83ca895b 0x22dc4b783e2969f) (w 0x31404843e38486 0x2d4e31c88a496a3 0x141c5aac38d0c31 0x24f25abc1ab0382)) (q (w 0x149412488cb9196 0x23d410d47b38f66 0x264429684c11062 0x20c61f988b50eca) (w 0x24f607282ad0879 0x2b4a478c8b711e1 0x5aa5acc3ef07ee 0x152c07b83b71462)))))))))) (q (q (q (q (w 0x28c624384bd0a46 0x34c06b8249042d 0x1d94260896896b7 0x1d961f9808d0c0a) (w 0xb2a5aec0bd0f35 0x2344c8852d14ce 0x280a5afc3f30ef6 0xbc2501c3f31382)) (q (w 0xa641e242f19462 0x22c511831f16c3 0x1b442158a810a4a 0x161e1f980c70b0e) (w 0x29741d989c10635 0x31c2158a230c86 0x31c4204a8187e6 0x161a5b2c3f316c7))) (q (q (w 0x280a5b3c3f316c6 0x28045118a038a4a 0x27fc45a4a0187e6 0xc7c14e48b587e6) (w 0xa9413d85f093ff 0x38c40187e3125e 0x2abc4764b69885a 0x2db60eb88b696d7)) (q (w 0x16425b7caff0cb9 0x7ec00c896112be 0x1844108851703f2 0x2dc607189250fc6) (w 0x2dce32988451119 0xdaa5bac9830cb2 0x277c375865d1676 0xda41854b3b89d2)))) (q (q (q (w 0x2dde1ed841506de 0x163449980990142 0x1f6c10580170b26 0x7dc5588b0f13be) (w 0x2cc0f68608802f 0xf7c2d1841910ae 0x189c00b822f00ee 0x193442280bb0cbe)) (q (w 0x277c56a40998ca6 0x38c3f1892516f3 0x2660fb8b3b0132 0x2dd404c87c10e35) (w 0x13645b44099840e 0x1d3c5558517075e 0x13a4202868b1677 0x215a4f1c64b13c6))) (q (w 0x105404e837712aa 0x1dc1ef83ef07ee 0x1a5405d84f3045e 0x192c071892509d2) (w 0x278c3458687080a 0x9e38c5a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,76473413568229299876266071),(3,9187519004479516385446),(5,119860593524869),(6,9664757776),(8,508966136890007593),(11,262472608248006012197279293493),(15,62871669684270893737582734),(19,66800826099900788803485832),(31,508946894765039623),(33,277330609134629147185129103401),(36,77380587498711402630520873),(38,7859249834636969386117),(58,515044718975902386180341244036),(59,633901773564526867605167030432),(63,981897982156111924),(67,15089733919010300411908),(72,1139543211977121952),(76,2854839791214780912036314744517511825016152117),(78,119860593524790),(85,139104395993301),(100,1040433780048076967),(101,2150098843603716500108249126813702),(102,9335092949921024442455),(103,15100706952),(104,14905446628856175190060),(112,139104932913377),(118,454903698095767557),(119,88255311515560969450618884),(120,10773348923201055662084),(121,722987208006830026910370938884),(123,9335097462319832473769),(131,810742502202318980),(132,1026915284316102788),(133,1026919682631049348),(140,508963389318815791),(141,56630687752199),(142,17614096554156082120619037040904036358),(143,262470492295739760873408970758),(144,1260136400390260315981450312678316257067565065),(146,633898146418124141092383555717),(147,15436464295),(149,153825243883971111849916570120834687246373),(150,8781695141206178513064),(151,77380587534764394274947232),(155,328789163828887559),(157,7674750854956036792462),(158,1008923427472842921),(159,8892123372731275444360),(160,1080973868241920017),(161,62129655119919),(168,1153054010859135145),(171,1806001728584532012),(175,1035947774888738918),(178,67627347927078),(180,2213848007116476194855),(181,102266259734690),(199,88859811120683203371794438),(201,13503521126143398363185),(203,30239925592079),(205,35737819283488),(208,1139536062601142440),(211,77380144848943669407244448),(215,12148039828),(220,9335137994714801275044),(222,1248986025796747394734326425294449235749904430),(230,277330607695589446404865884176),(231,5050929130352703849243490825650342),(237,1153060605781156002),(238,837766848812695697),(240,869296994543485073),(256,981897982156013608),(258,62129319952422),(272,4169459613248057319486),(277,6308732987),(278,153825244086834827106400024754958344110124),(280,77380587588826833874542796),(283,1153060608667255003),(288,1040457421158785193),(291,574473396352879371023644115080),(295,105565801316527),(296,138551351550127),(305,11732683208822041788462),(306,106115691282594),(309,18777495539307655967587166688951451652),(311,76473450461723488972103733),(314,4169256928723025002513),(317,55531914371117),(318,74357719601440902302253256),(319,270245118056210477),(320,463901001410486280),(321,51681207705638),(328,77380587498685011130130452),(329,6308945987),(331,16616688747296235092697038377055305734),(332,13221773444),(333,13355991172),(334,14161297540),(335,1859716),(341,62126769463343),(343,1139547610426122409),(344,1139534413736255650),(345,8560329633398040092711),(346,11953868506667541897220),(347,4549795767484207653078654483685065601673871366),(348,11953940565911115702276),(350,9335097462319832735945),(356,954875284611965060),(357,1026932878649892996),(358,70126184066859675289714820),(361,9335174030108284944436),(366,12027664488512367419431),(367,42540427911501838704517511003320524841),(368,12027736550504854511622),(370,13826064583),(371,15436726471),(374,92919471177873),(376,5192923332063693573856379245240482),(389,15053020595190753755202),(391,13758644356),(393,56629211357225),(394,13892862084),(395,138553499295951),(396,463922444504735806),(397,14698168452),(398,1044934630695026821),(399,119860593524899),(401,53332622811168),(403,9335137992517053178016),(405,5132071149981424160061994871103650),(406,4169419074803425943564),(410,1153060606586691772),(413,77380587620358628872519861),(414,110513066606725),(421,46733606707253),(423,62128246087753),(424,136905708085417),(425,1139547611097506012),(431,9150598490336890331256),(434,557139516457713711605821350021),(437,454893802491289620),(447,2271892346101135253292025345753104),(458,544758000333580755205829763093),(461,8892235963271715520648),(464,8855446076609772716231),(468,9335137992517052792977),(475,1085469776657326242),(489,5192923322693485368541051275878441),(491,9445872512800632086648),(492,454899300049502253),(493,50583642497050),(494,9445818456959310471328),(497,5192923329041194462796328870584482),(508,12012994615),(523,144296507045551183649794025242833857953809),(531,9335178533710396661980),(532,1139536611148849264),(535,1139543212245295273),(537,15436906723),(539,1049449225774244007),(544,139104932864213),(545,9445872513349582291125),(547,633901773121805020831254225044),(550,626467786025566774630070681732),(554,9335083936124767641762),(558,463909248888660009),(560,508960090045882433),(563,1071984270166769830),(565,55531042119757),(591,3800452665382795665449),(592,279807395833728110513388732462),(593,136905372737705),(594,16912818313),(595,574473397570472579475550011524),(596,19647332235249081842548777),(597,121502545199169),(598,5192923329040936262425792141099061),(599,463906499438485545),(603,8032114009534794968867087099314217),(604,110016382110509113201205268),(605,32946918338680239438708780),(607,8892375604550803300525),(612,1080994217999302828),(613,1135039063399170220),(617,70126110063686956488917124),(622,13503521126143398363182),(626,131957436039342),(627,131407076245678),(633,2271892349728650622429607825416233),(638,5192923331459230591976624998383669),(652,15436488871),(654,9335174030110769184968),(667,140754200338633),(669,1139547611433148617),(688,1044961568729890952),(689,508963389050462263),(707,633901773527669425848631017665),(708,53332018872340),(709,1751958533056086060),(710,1787965337157812228),(711,414377898519330836),(712,1823994134176776196),(713,1842008532686258180),(714,463924093772251209),(715,139104932995241),(716,508960090381426753),(717,1008905833676054624),(718,3252517),(720,3350821),(721,9335047913926496157736),(722,3252519),(724,62129319895110),(725,1769972931565568044),(726,14352044320389790793794),(727,1783483730447679532),(728,14499618272979467206722),(729,1819512527466643500),(730,1842030525603495980),(732,3350833),(733,14794766178158820032578),(736,418867754385711137),(738,3252549),(739,16711999657),(740,1703910595355922367403968960954374),(742,3252551),(743,1080956828496298056),(745,14942340130748496445506),(746,11275370536),(747,14610298737421724516418),(748,74659729681894429093699748),(749,12147925076),(750,3318097),(751,9334867748498441519252),(753,15301902436),(754,12950091770787864870978),(755,13422854216),(756,12885983296),(757,2064516),(758,16107208816),(759,1081398),(760,33853944744784538091667500),(761,1085497268072390852),(763,4132561606655657517102),(765,33853686508386852268425220),(766,15436120166),(768,15033466976),(769,12080676916),(770,9445872508950864896200),(771,486444288650321940),(776,454900949786730537),(783,508960090515800137),(789,4169428084752130777143),(792,990909029500076180),(799,508942496181903392),(800,3800484172986658979881),(808,9335065928324670046356),(816,6936790978778857381961),(823,2150185501824687082370019671310342),(831,454910297179234340),(836,1117012568181407864),(844,103910358917182),(849,328789163828871185),(857,436884902143926289),(862,486444289120182313),(864,14228160596),(866,1081430),(868,5192923329040936262423042153939113),(870,77380587633869427754893516),(872,77380587588826834210037908),(873,106115624304816),(874,9445818456958035304617),(876,117109263867944),(878,16644079736),(880,633901773896608793328585293984),(887,51131653275696),(896,53332622835777),(904,98531217785703672605704233),(911,995357646566121545),(917,1182075619436198883058770600017654276279279634),(922,62129655259183),(927,138553565978772),(929,1139534415078359173),(931,127555161366691),(935,463922444504809545),(936,15436751047),(937,6308913214),(938,56629546901542),(939,2048766033420227578026672261546020),(940,1071984270166614182),(941,67077793439806),(942,8486403092793753395252),(943,7382482999),(944,32039744250524314125017108),(945,6308945971),(946,5192923329040899391455642590445749),(947,4161200181),(948,1044961570877636744),(949,959382182841196677),(950,42706479974168133111354932940650324023),(951,1067469667436363860),(952,1157564209166024768),(953,141303955062848),(954,1153060609405583580),(955,5192923331156999218137761600962613),(956,60480052568134),(957,120960574963893),(958,140754200109225),(959,110512261300372),(960,9445872508951535886524),(961,8707894651363880632489),(962,7382745175),(963,77380587593311189430771874),(964,1139527817807634633),(965,1013427027099844741),(966,67076518060087),(967,140754200436937),(968,135802303979668),(969,8560158547195238596744),(970,30240126828564),(971,30240126607365),(972,114910844297326),(973,9445818456959310438560),(974,7382745139),(975,756686656652083240),(976,900801844728102964),(977,81919253856308),(978,1116974629257904180),(979,9445872508951536042172),(980,138548465008692),(981,1080945831702069300),(982,62129319837744),(983,262470492037476332793191841836),(984,53332153073696),(985,633901772789732091311504392293),(986,2292174759029812583535615500894212),(987,109407715909714),(988,5192923322692747408753945948192913),(989,62129319952446),(990,136905708314793),(991,140754200338601),(992,1139537711398125655),(993,954851638131720256),(994,88517129191488),(995,127556839088291),(996,1153060607593250925),(997,6510305342),(998,77380587593335931865440464),(999,76473265944671685437726740),(1000,53332152950839),(1001,1085478024068276390),(1002,1040445326731427912),(1003,990909029164556421),(1004,35738154885152),(1005,32989040254996),(1006,1157561999203737653),(1007,62129319927895),(1008,35737819299878),(1009,454896551270432809),(1010,8560320698775009566884),(1011,53332153090118),(1012,45633759518740),(1013,6308765751),(1014,3800466176181140906025),(1015,35737685065760),(1016,2150190453584585897409895756611588),(1017,1139514621721690274),(1018,32989040255012),(1019,508960088569397265),(1020,8191336257911895883918),(1021,77380144830941916221218992),(1022,9335097462319832735908),(1023,34088551882790),(1024,53330676531248),(1025,463926291520200745),(1026,7674777876553801015432),(1027,53332622934081),(1028,53332488675393),(1029,16845094974),(1030,77380587498735597725679710),(1031,454892702644117542),(1032,1157561458710020209),(1033,53332018872373),(1034,77682819079699906169593920),(1035,486444289657053225),(1036,15089945617330784911409),(1037,9445602264932790042685),(1038,97311141625888),(1039,633898146676441610717317570592),(1040,508960090515308561),(1041,454914145604223049),(1042,454910296508121096),(1043,508960090515578897),(1044,9187559539626888192174),(1045,508960089106333704),(1046,9445872502901805752422),(1047,508960090381426720),(1048,5192923329040899391455640912461972),(1049,900799097895395409),(1050,846776245680496677),(1051,9445872499603270869088),(1052,454899300049428500),(1053,53332622876737),(1054,3691421734),(1055,8560320698775009263749),(1056,1153045214430617760),(1057,1031445275242299525),(1058,92365487071272),(1059,7674566190327676371077),(1060,8892267485169968095374),(1061,292766963879641105),(1062,54432335847494),(1063,88515048620092),(1064,32038969464754120205443078),(1065,1080990366486618164),(1066,9445818464106941358256),(1067,42540427911503953844996466529505968290),(1068,1153060604975915181),(1069,508946894765039624),(1070,7674633757517434462344),(1071,67077793439838),(1072,1121523316177813670),(1073,1026924081684324520),(1074,1121524407836901430),(1075,463922444504735782),(1076,16711999689),(1077,99517749002373),(1078,62129320009798),(1079,62129655570480),(1080,62129319755838),(1081,9445746396615486808224),(1082,9445872500153832251552),(1083,454910297112125460),(1084,633901773896041289189075361833),(1085,9445818439364976591008),(1086,8560329633396966277175),(1087,136905708331237),(1088,16711999717),(1089,140754200436967),(1090,508946894631018513),(1091,1153027620096721041),(1092,77380587354613805667205188),(1093,486445391383273513),(1094,56631157776457),(1095,8117526740523471757348),(1096,103366240837765),(1097,9445872513900143747260),(1098,123314603042287727302688800),(1099,1080990368634101844),(1100,56630687973449),(1101,77380587377131808972079252),(1102,117112082825397),(1103,9445872513347166314664),(1104,124806717800596),(1105,633901773896658352168423358624),(1106,77380587534764394274947234),(1107,60480052568102),(1108,1157548814124613768),(1109,463926292795170823),(1110,633901772974109457307273543840),(1111,4058747614811375722537),(1112,58032608769581454019002409),(1113,8412580050869330378793),(1114,77380587629359780612186260),(1115,1139516821281816738),(1116,959382179284066437),(1117,135803981529221),(1118,77380587570812985120686244),(1119,454896551404675113),(1120,125355601207437),(1121,136905372737737),(1122,8560329635047307460663),(1123,77380587467210399864340640),(1124,990909028157898884),(1125,5192923322693485368588888152637541),(1126,77380587620352029118341288),(1127,851279296895164548),(1128,508960089106317320),(1129,6936790978778857381956),(1130,1080994217999302821),(1131,77380587534779238151790760),(1132,1157561459784024129),(1133,508963389520142377),(1134,123314603042287727034376258),(1135,495452590638030889),(1136,508942496047636512),(1137,62129588150313),(1138,869296994542600208),(1139,4161200147),(1140,6510305312),(1141,5570543671),(1142,77380587498728999716487330),(1143,7674777876553801015436),(1144,77380587593326033643094178),(1145,13221855373),(1146,1026932878649893029),(1147,586852494772573226141796941972),(1148,1067478469435760805),(1149,463924642386993193),(1150,810742502202318997),(1151,990909030104211589),(1152,981897982156210240),(1153,3691388975),(1154,30239925542919),(1155,454910297112125493),(1156,56631359103049),(1157,508960089911697440),(1158,8117526710835718094901),(1159,9445602263833278414911),(1160,127554691555400),(1161,110621214004751794283593774),(1162,6308634671),(1163,123615211003545819759820806),(1164,4021795576570601553969),(1165,33853944744784538091667505),(1166,486444287844851717),(1167,508963389050380329),(1168,2287643990610569142309),(1169,876638),(1170,7181475876),(1171,7379562373944026071057),(1172,110621214004751793209720878),(1173,110620845024821127531683886),(1174,247725470584791078),(1175,59380540940324),(1176,58035007166108946034851892),(1177,119687567288492760521785376),(1178,141294760886326),(1179,1139543212379906212),(1180,141294760910912),(1181,626470506219228780348556198033),(1182,454917443333464069),(1183,33853944758301934177763377),(1184,6308741179),(1185,6308765755),(1186,1153060609606778989),(1187,67076518191183),(1188,436896998047211552),(1189,74357793388417197140197542),(1190,508966138433806377),(1191,981897982156275784),(1192,1026940575633997924),(1193,633901773564567401644704571412),(1194,869292042378199056),(1195,77380144857966262831390865),(1196,42540427911505465924779328036943560866),(1197,7382483003),(1198,77380144848943668064821359),(1199,391858250309730311),(1200,14905446628855839596585),(1201,119860593524822),(1202,9445602264933595480209),(1203,9445872508951535780027),(1204,564567156877952006079993413780),(1205,14942340134597927993410),(1206,81917643251765),(1207,1085473625552068770),(1208,262474119257666047147497807878),(1209,9076843046387410583720),(1210,1067478469435760772),(1211,7674638264415596716172),(1212,8892267488468502978700),(1213,4787215711312250152694669966196900),(1214,463904850171019311),(1215,56631426162767),(1216,7674638256168252850309),(1217,56628540252201),(1218,136905372541121),(1219,436900845800652817),(1220,1153045213558153376),(1221,139104933036257),(1222,633901773564567400001813487778),(1223,9335178533710866424028),(1224,1139534415078654100),(1225,9445872513900143747292),(1226,130298906689604),(1227,508960090515644448),(1228,99516540919941),(1229,139104933036225),(1230,121502545199136),(1231,1049447026616762533),(1232,8412674663849934520452),(1233,8412530547011919970436),(1234,18777495608639855208526839753340338220),(1235,1085497268072390820),(1236,1139547611433148645),(1237,76473745681695617137934504),(1238,140754200355045),(1239,62128715882575),(1240,1153058408100176040),(1241,454917444139032612),(1242,7121298999747663904913),(1243,1031445275242807497),(1244,9445872506202488479932),(1245,77380144848956865694474416),(1246,71335183677961894102442152),(1247,4362526770),(1248,120960574963845),(1249,14295728309),(1250,8117526774614171492500),(1251,140752589668572),(1252,554651543062154149557237612585),(1253,53330676514871),(1254,53330676473909),(1255,103908211351584),(1256,512560070679870683213390626860),(1257,74357719601440902302261449),(1258,5192923327529889708908190853595304),(1259,6510272579),(1260,1013431976714305617),(1261,17613609731754312494234035557071208454),(1262,114903864623172),(1263,67),(1264,46733606690866),(1265,2854839791214557773334559676284323948887719989),(1266,70126147096801536703266948),(1267,12953223304),(1268,1031441426750709908),(1269,35738289086496),(1270,123151745294389),(1271,117112082899092),(1272,72846488539946319787458735),(1273,292768063391268881),(1274,1153027619291398207),(1275,9335137996365948010660),(1276,17181909223),(1277,140754200436965),(1278,77380587588826834210037941),(1279,981900731069595780),(1280,633901773527669425848631042248),(1281,76473819383094721889534152),(1282,1157564206750924981),(1283,869298093988085922),(1284,121506840191070),(1285,1008859097451692080),(1286,9445872500154369015956),(1287,9445872500153832145056),(1288,35737819324436),(1289,51131653275669),(1290,77380144848956864553558185),(1291,1031445275242733716),(1292,1031445275242733749),(1293,8707894651363545030829),(1294,9335178524913699397813),(1295,35738154885168),(1296,140752589652176),(1297,1153060607123661005),(1298,1153045214564843713),(1299,4362526773),(1300,140752589652063),(1301,136905372475561),(1302,508967236401635369),(1303,139104932995273),(1304,633901773933556344464017268898),(1305,508960088569323561),(1306,8560329696078257004680),(1307,53330676531260),(1308,108312633966725),(1309,9335137994715606622356),(1310,140752589545673),(1311,508960090045882429),(1312,9335137994716412084412),(1313,1044949476249731241),(1314,1139534415078768836),(1315,117110136520868),(1316,139104932995303),(1317,51682885427238),(1318,981901280825409620),(1319,391853304319385607),(1320,17614360255194815450199064448174727207),(1321,8818588628804513112260),(1322,55528894382085),(1323,262470492037476332793527459884),(1324,76473450461726243993059496),(1325,262463237855265752722788368388),(1326,1080983771162443888),(1327,1157562007659872340),(1328,62128246104143),(1329,2292162378722577750530310229311524),(1330,62129320009766),(1331,959366238378991749),(1332,633901773564549396592580796457),(1333,116010624778388),(1334,564568361560511511567807209513),(1335,9335097462319832539309),(1336,140750441906352),(1337,77380144830928721678827695),(1338,121502545199184),(1339,62128917299217),(1340,76473745600614878979948598),(1341,1121523864859746468),(1342,959377233696596128),(1343,35737685082148),(1344,633901773527655908452209270896),(1345,508960090381541449),(1346,1130524467044843668),(1347,77380587593330983525949536),(1348,1153027620231053457),(1349,62127776063527),(1350,114905475432480),(1351,1153027620096835729),(1352,92919471177861),(1353,995412079304810661),(1354,1153054010859307153),(1355,75321915809860),(1356,454892702778163205),(1357,454892702778335252),(1358,77380587593332631719485585),(1359,56628540227625),(1360,1153060607929049248),(1361,1049450876786745509),(1362,959382180223680644),(1363,495452590436966473),(1364,8486511172589284270176),(1365,495452590638293065),(1366,544757998046121431976292982854),(1367,9445872508950931742893),(1368,423386197420032007),(1369,77380587620352031266087112),(1370,594280135930717298614991380677),(1371,123708011348104),(1372,279807698028289527123580387394),(1373,117110606307506),(1374,1153060608063275196),(1375,7382720599),(1376,9335115471767988977758),(1377,14905478176595635609632),(1378,123159597719648),(1379,252559716987521837668862312452),(1380,508966687585476659),(1381,77380144655278989490118816),(1382,262460819745340580137078677510),(1383,508967237542551600),(1384,60479649800254),(1385,1008926177124515936),(1386,32038969464755220186996772),(1387,122105418783588137889505312),(1388,9445800424966601416864),(1389,436900846740561952),(1390,139102919499972),(1391,4868055632765083438812146150981636),(1392,76472675504756587171135569),(1393,508963389520404553),(1394,120960574890117),(1395,8117526774614708363397),(1396,9445872493555957014690),(1397,9445602264933595349041),(1398,53332488618001),(1399,9335065932723455115348),(1400,454917444138770437),(1401,117111143178419),(1402,1040457422299799716),(1403,3800484190580187258921),(1404,463904850171043881),(1405,7382507579),(1406,9335169515514951745656),(1407,454899300049502249),(1408,508966136688746544),(1409,1139532216055480374),(1410,14905478176593689411616),(1411,62128782958640),(1412,8560329707623531487365),(1413,17613609726801645310645872814238875652),(1414,508942496182009897),(1415,6308945939),(1416,62129789599789),(1417,2150158271677774283444292021501996),(1418,262474118076930293647676858374),(1419,1819512527936544812),(1420,88255274414892394825711620),(1421,14905446628855839531040),(1422,1819512527936528430),(1423,1819512527668027438),(1424,4787215711312250152694669966196909),(1425,1139543211977179337),(1426,9224480039474923405475),(1427,1031444175731146949),(1428,117111478853794),(1429,564563529583925776382690467982),(1430,6308978775),(1431,745559),(1432,105557210349621),(1433,29140078370836),(1434,62128715710511),(1435,6308716599),(1436,30240126918697),(1437,2271884921785925200827269605924905),(1438,495452588557656105),(1439,2150175606465544500002193808932908),(1440,8412363878087015538769),(1441,1157564208629153856),(1442,5192923328738667841962647548747924),(1443,69521647352044072953806944),(1444,1139543211977121985),(1445,138003474981060),(1446,9445818456407742578784),(1447,39216871107069651019518920144064970920),(1448,1139543211977121937),(1449,633901773084929536086758457440),(1450,8892339564757392293904),(1451,42540184515162581573765914115487178793),(1452,9335061429123894853728),(1453,139101174407331),(1454,1153054010859290825),(1455,626466576952114665015452541097),(1456,990909030104055940),(1457,1153045214430617793),(1458,9445872500154369171649),(1459,77380587588826834210037953),(1460,18611281279269089987315984655790260265),(1461,77380587593326032837787810),(1462,9335137974922786513058),(1463,69519433193272635646451762),(1464,250090184507486418408518852649),(1465,7379454290852577992744),(1467,8275485590898129561508371394740250),(1468,3910984493443821412388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692896,get4 s2692896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1024185808716d1 0x22ac59d8329055a 0xd0c38d8b471006 0x1b9c16f8b590f82) (w 0x278c363871d0cb2 0x21e10384e90132 0x2b54115823d0e55 0x7dc59c8b0f002e)) (q (w 0x1a4c20286cb0e52 0x21c38c86e90cb6 0x2664468652810f 0x2d411c8b710fdd) (w 0x10144eb80990e57 0xf6426e879c8133 0xda42d887af0bf2 0x106c19188e9122a))) (q (q (w 0x250c49180b50fde 0x275c20284e90ca6 0xda42e9896087b3 0x275c39583d89157) (w 0x9c204cc0870132 0x2aac11c856516e2 0x1b9c3e0871b1676 0x13a404c86c70cb2)) (q (w 0x22aa04cc087040e 0x1fbc20d832311d2 0x196c2028943016a 0x1c6439486cb0dd2) (w 0x1932043c0870132 0x266313864915d2 0x18cc3388ae90d49 0x282409743d995ee)))) (q (q (q (w 0x7a395c08d0f66 0x182c28380610982 0x56420d841706ce 0x6a40868a4a8f67) (w 0x2cc30581a980c2 0x75c27082670f66 0x10144918b0f11e2 0x7a3d9c0bb0c52)) (q (w 0x7b403188570496 0x1fc1b383770c16 0xf7c1f783f7082a 0x19ac33d80bb0f66) (w 0x7a3d9c4050c52 0x22ae4bc8507067e 0x183c05c81d900c2 0x105e20d841706ce))) (q (q (w 0x39415680450039 0xb4416b85d70b1a 0xf9c05280a107c2 0x22aa00ec415155a) (w 0x764030801d06ce 0x105c05780b30c1e 0x23455788ed09c2 0x76400f40a58c5e)) (q (w 0x422455c159082f 0x80c49888c1108e 0x255a423c62f02d6 0x18c45588470986) (w 0xddc05784df0c1e 0x105420c890106ce 0x2941ef83ef07ee 0x1ecc046872b0d5e))))) (q (q (q (q (w 0xf644918b0f13be 0x26604384050132 0x264338872b0d49 0x1a1a04cc087080a) (w 0x2bc09740a58e56 0x294334412f8832 0x26604384050132 0x21c33b8b530d55)) (q (w 0x21143f540998132 0x2b5c0c68b1c814b 0xf842e98aaf11da 0x1064191836907be) (w 0x2b5a1ecc0b50836 0xf9c20e47b3963a 0x9da498c36f122b 0x1ecc12c81ad835a))) (q (q (w 0x23a42e98b1a8f67 0x106c191836912af 0x10144a1867d13c7 0x19b632480b50cda) (w 0x10fc21d82eb1099 0x2c7413c85f702de 0x2abc476818d0f5e 0x10641b483df0ba6)) (q (w 0x2d447489310836 0x189c32f88451286 0x278a175c4e90c9e 0x250c05a840513be) (w 0x19b417584051246 0x255a175c0870132 0xc8c2fbc41b1292 0x10144a180b50cdb)))) (q (q (q (w 0x1aec37686530cfb 0x1a42175c09905d6 0x20d409949e38fd6 0x8bc58e810f0fc2) (w 0x4e241ac961143e 0x11421f82f91232 0xa94527859101ca 0x54c49540e58ba6)) (q (w 0x23407285ff106a 0x1b1c57b825b11ce 0x396204840b0e3a 0x1b9c33b89e30d22) (w 0x13a404c82eb0cb2 0x18ec4524099810e 0x2c7413c41538cf2 0x2dac4b0818d05d7))) (q (q (w 0x23a41b483df0ba6 0x250c191841b0832 0x10140a986ad016a 0x1b2c374865b0cf2) (w 0x26438c87290c76 0x8bc4864087810e 0x201204cc0bb00ee 0x1824365c1ed00aa)) (q (w 0x168c20c83850166 0x189c05d809907be 0x22943268649080a 0xf42402c6270c9a) (w 0xf7c1488079111e 0x1f8a41ac0e30832 0x248c447c1f716f2 0x23c2452c0e3080a)))))) (q (q (q (q (q (w 0x1cc03180611606 0x2554306839d00aa 0x246605784e90166 0xa442ab80791509) (w 0x101448c88349257 0x7b4031801e906b 0x18b441a4919801a 0x25560318026906b)) (q (w 0x20d645288350d0d 0x75c452c2670519 0x1cac05d862911e2 0x101420c83df1413) (w 0x2cc365860a950b 0xfdc20a807f06ce 0x1cac50483df07de 0x1b2e2028a85015e))) (q (q (w 0xf7c395cae50bd1 0x132504c4050832 0xe742f483d5059e 0x1b2c50480b30c1e) (w 0x21c4028835080a 0xf7c31d8098809b 0x2542365c4050832 0xfbc1fb807300c6)) (q (w 0x2640f6839d00aa 0x101431d80b30c36 0x54c35686cb015e 0x136043804d0d5a) (w 0xe1425883e31699 0xb7c1378b59168e 0x196431c8087040e 0x26602686ab0e32)))) (q (q (q (w 0x1aac04c8b530ced 0x234318404d809a 0x54e3e8864a8133 0x250c49189d70cd9) (w 0x2d43e8864b080a 0x1524569426f809a 0x13842ad87fb10aa 0x1c6c11781ab08f2)) (q (w 0x96c189827304ee 0xb7c33b8b6b0d22 0x1c6432c8639010e 0x1fea365c26f009a) (w 0x9dc38d81ab08f2 0x6b23fdc25b0626 0x1fec34841ad84ba 0x196404386cb16b2))) (q (q (w 0x19da365c26f009a 0x26631c82df0132 0xb7e34883130e35 0x1cc0f2805f024a) (w 0x1864031805500da 0xfdc5ac83850162 0x1b2c057809907de 0x13413786590e32)) (q (w 0xb544ee404d810e 0xafc593865307c6 0x29645a7865d0542 0x14942a4824b0492) (w 0x12f44c987a70a46 0x2dcc32e40878c4e 0x1cc1f1805510ae 0x18240f68063071a))))) (q (q (q (q (w 0x168c20c80af0166 0x1934202808707be 0x21e02684bd0c4e 0x2414587825f13b5) (w 0x18b41f1409983ee 0x106c05787f8824b 0x4941b3835b06ae 0x12b459380990d0e)) (q (w 0x149425e892313ae 0x1e9c11785490a96 0x264c2a1856b04a6 0x1d744ee4125880a) (w 0x121415085070ce2 0x18a44ea8b4f12de 0x12f4124824b14b2 0x152c29285230f4e))) (q (q (w 0xe34593426f9326 0x2340ec83cb0a0e 0x183a1adc0b30c1e 0x14040ec8485124e) (w 0xd6c20d83670a0e 0x9bc317866b16d6 0x15242b384cd024a 0x12f44c985250a86)) (q (w 0x25040654125880a 0x2c3c04c820b120a 0x22da04cc92303ee 0x24620d3c0af034e) (w 0x69c004831f0166 0x2bc1fb83ef0496 0x24059800c834f 0x133428381ed131a)))) (q (q (q (w 0x69c44985430ace 0x7a0d3c405097a 0x1a1a137c071030e 0x159a18fc22f0132) (w 0x259c2a1816b12ba 0x18c455831f1126 0x18bc48080b30c1e 0x275c20284bd034e)) (q (w 0x69e05783f707de 0x92431483e300fd 0x34c4bd8628863f 0x159c2668507131a) (w 0x224c29185270a86 0xfdc1f784bd063e 0x149c590816a863f 0x1fcc44989670a46))) (q (q (w 0x2cc30780631156 0xc7c317866b1202 0x10540578367034e 0xf7c1f783f70832) (w 0x21c20284bd024a 0x27a43524087809a 0x22f410a83ca824b 0x6ac5468506834f)) (q (w 0x159c26680b504f2 0x8bc4c98543097a 0x202210ac4050f4e 0x134043821507be) (w 0x21c543804c810f 0x5ec0ec816a842b 0x186403180b900e6 0xbd41b3803b008e))))))) (q (q (q (q (q (q (w 0x2c9c37382d505e6 0x1c6c25682a1057e 0x196431c820714b2 0x15242a58525010e) (w 0x17ba023c04d1326 0x2c9c2718b57143e 0x19dc3f981a7058e 0x264c2928549008e)) (q (w 0x196431c804d097a 0x8bc04382150d56 0x69e1898690808f 0x1aac32c8a5905bd) (w 0x18641c688aa83b3 0x19c13c80af0162 0x7643f984e316ae 0x8bc02383f716b2))) (q (q (w 0x196431c804d097a 0x11e04382150d56 0x2a9c22f851502d1 0x142c24286e705aa) (w 0x133426f83590e36 0x5a613c81ab16ae 0xbd412b825d1625 0xb542b48abf05ee)) (q (w 0x1b9c38d84cd0076 0x1214237850700e6 0x5ac0b68a9d03ca 0x18641c680631156) (w 0x8e40b480af0162 0x18e438e86c7097a 0x96c34841698686 0x18641c6841683b3)))) (q (q (q (w 0x76413b80af0162 0x5ac2718b5700ce 0x5a433b897b0202 0x149c2a183f716b2) (w 0x224c4b387a70a46 0x196410a86ab008e 0x13425e80870c72 0x1360f08976808f)) (q (w 0x90c45b80b30c12 0x19e05786270c9a 0x22dc059804d0c15 0x13633586290486) (w 0x78403080bf00e1 0x90c45b8609010f 0x189c331864d1042 0x2643494101880a))) (q (q (w 0x275c202822f0d7a 0x22dc043860a82d3 0x19ac31488210486 0x12c408081690d02) (w 0x624264833f0666 0x5a40264087880a 0xcfc04380af00ce 0x12c40c484c90666)) (q (w 0x1e2424e827c809b 0x80442f865d00cf 0x13ac39640878cc6 0x106c117816907a6) (w 0xf4c3494101880a 0x214a0b4c22f0132 0x21c0b4807f00ce 0x10144eb8567099a))))) (q (q (q (q (w 0x148c29285430a92 0x14d402685570a36 0x19e04683cc809b 0x21e12684c9066e) (w 0x2341e582c50bd1 0x155c29285491202 0x11c0268249010e 0x194061801e809b)) (q (w 0x18241b3808783c2 0x189c18688210836 0xe1c24e84628313 0x784032801f06aa) (w 0x2bc0598609042b 0x92c45b865d0312 0x189c331864d10be 0x182a0c4c405061a))) (q (q (w 0xdec12588b7010e 0x1a04335862906ce 0x13340c481010836 0x152c29284050ace) (w 0x1b3428d85230a86 0x182a043c535061a 0x92c45b80b3042a 0x5a4335862910a6)) (q (w 0x13340c48087015e 0x14d420289d70ace 0x150c29285230a36 0x21e18686cd0a96) (w 0xa84388884d0871 0x13b42eb80670b9a 0x106c474899709d6 0x101435886a10646)))) (q (q (q (w 0x2cac1d0846280cf 0x1941e58631093a 0x2bc059860f011a 0x217c26686af00ce) (w 0x1ad447684050ace 0x934356862f0c9a 0x14942a180870492 0xd0c366851b0a46)) (q (w 0x11c29a804d061a 0x784032801e809b 0x2cc1b3860900cb 0x211420c8415015e) (w 0x168c121824b116e 0xfdc1ef86270c9a 0x21e3b187e280cf 0x1af2080c6ad0cd6))) (q (q (w 0x297403f87e31592 0x19445b416992a2 0x18a4032c24b0486 0xd9c340837b0c16) (w 0x1cb40328b408313 0x5a40c480870c76 0x105405783670202 0x19611784050832)) (q (w 0x17a41e883a70ed5 0x2a0c0c4c6a502d3 0x19412486b5080a 0xf7c1f783f700ce) (w 0x1ee2026c047009a 0x29dc30440658186 0x94c331862700ca 0x21142ad85430ad6)))))) (q (q (q (q (q (w 0x2cc4438608842b 0x211410a83df0832 0xa4210ac6270c9a 0x1ec2c9427d872a) (w 0xc84289830b12be 0x205c492843b123a 0xffc20180e30c0e 0x181c04f8419083a)) (q (w 0x23bc30742f58d7a 0x105405780b306ce 0x19430d42f78832 0x101431d872d1042) (w 0x2084032860a863f 0xc7c13e86810c52 0x94c292855f0962 0x156c2a184050ad6))) (q (q (w 0x132419a83c4863f 0x94c18f80af15b2 0x14942af84050ad6 0x85446b855b0a86) (w 0xa2218fc047009a 0x26943404337815e 0x10ec21c80e30642 0x8b4396433f8ea6)) (q (w 0x12c4264816d067e 0x1d4c2a1850d0ab2 0x248c4eb856b0f96 0x94c19b422d880a) (w 0x101420c8415045a 0xc7c1ef83f7025e 0x11c0268405042a 0x19ac04688ca825f)))) (q (q (q (w 0x156c258852504fa 0x1562116c6ad0abe 0x23cc26483c90a4a 0x1b4039802702fa) (w 0x1a94307805500c6 0x240405780b306ce 0xfdc20c84151506 0x1ad411683df07de)) (q (w 0x13410a8405025e 0x1edc181404d808e 0x1b63c48055074e 0x2c142768abf0ba5) (w 0x255c331412f84f2 0x106c1918949025e 0x10144a1892313ae 0x11c026822f016a))) (q (q (w 0x150c3c6864a825f 0x2d420c83df0ab6 0x23a42e9417d908a 0x5f210ac3231586) (w 0x250c49189d70cda 0x13409780b5080a 0x30c5728074809b 0x1d6343860d0d16)) (q (w 0x4be05087630419 0x7ba03ac8e500e9 0x154181417b82f6 0x131408388bc82fb) (w 0x18405f826f1302 0x182415f80bf83aa 0x106c410865306ce 0x189c45b8405132e))))) (q (q (q (q (w 0x193412480670496 0x194c03c863080cf 0x18240ea88a483df 0x22dc03380af0166) (w 0x19e31386630c9a 0x275c11780990d35 0xb0c036422d880a 0x1d4306868b063f)) (q (w 0x1eec131885e80eb 0x275c04c807484c7 0x106c1b3841907be 0x90c2028821132e) (w 0x1d6116822f0496 0xf7c1b380bf0c15 0xafc20c841b1042 0x18a44cb88b70ce2))) (q (q (w 0x19c20280750d02 0x4ba03ac2490496 0xd9c09d40bf880a 0x2fc54184150d16) (w 0x2cc30688e500c2 0x90c11780af080a 0x264316869b116e 0x4ee117840513ae)) (q (w 0x13c4116c5431289 0xf7c0d484cd0ace 0x19c20d4c405082a 0xd9c1ba826f063e) (w 0x18413386690352 0x2cc45b860b03aa 0x101409d86810c52 0x1d4057824900ce)))) (q (q (q (w 0x1a9203ac047009a 0x10641ef813b8e56 0x24020d4c405132e 0x1b4181807306c2) (w 0xd9c15f805515ba 0x183c54184150d4a 0x93c0bd80b3017e 0x2bc1178405040e)) (q (w 0x13403a86b50352 0x147c236406d808e 0xa8448b83cb021a 0x1634218804505f2) (w 0xb5416b84cd0d5e 0x2ae42eb830b059e 0x2864352834f155a 0x10541ef83e707c2))) (q (q (w 0x23435886a1086a 0xf420bdc405161e 0x75609281a9874e 0x7541ba817b0d0d) (w 0x1014036866b011a 0x11c03380750d6a 0x143c3a74067809a 0x2bcc55d406d90be)) (q (w 0x18844db814080eb 0x150c2b5825300ca 0x106c1ef855b0a4a 0x19c20286430832) (w 0x2de2127c047009a 0x82604c87610412 0x99e202892313ae 0x26dc31980650c25)))))))) (q (q (q (q (q (q (q (w 0x15ac129855b0a4a 0x20841ef855b0a86 0x13412789970832 0x822032c067080a) (w 0x1cf436b8209880a 0x2ba4340424f8cc6 0x93e321869b049e 0x131c27b826515d5)) (q (w 0x2a0c1ef855f0962 0x2d2c2ad426f86ea 0x27a41d387e6863f 0xc0c01382cf066f) (w 0x182419fc05500c6 0x168c20a836706f6 0x194c15f831f07be 0x2bc202862704de))) (q (q (w 0x15ac0d5890e84df 0x156c258854309ee 0xdd454183df0abe 0xcfc306435b880a) (w 0x105404e836706f6 0x2b7418f83df07ee 0x2bc202868b057e 0x2bc137826706b6)) (q (w 0x182c15f833e84df 0x231c19fc67100fe 0xd9c1fb83ef015e 0x10141ef841506f6) (w 0x35c55d8628871b 0x9bc1ad880d071a 0x11c12780af080a 0x1960328067009a)))) (q (q (q (w 0x1abc266847313a5 0x152442f85671202 0x2af4262851b0a86 0x1a941ef855f0ab6) (w 0x5ea127c9970832 0x19ac046812506ea 0x156c292868704ce 0x18c01381d4824b)) (q (w 0xdec352860f00aa 0x1054541890106ce 0x4941ef83ef07ee 0x1ad4202824f015e) (w 0x11c03380650c9a 0x2b942ea404d809a 0x265c20c865307be 0x1cf436b895680cb))) (q (q (w 0x106c4a483231286 0x1340238663080a 0x16fa033c04d016a 0xdb410a412582ae) (w 0x101449189d70836 0x1360268067016a 0x19e3f181f70d21 0x55e42f822d10dd)) (q (w 0x149424d82bf169d 0x12c42ab89d50a46 0x5ee29a845310de 0x71430c82651511) (w 0x1c6c0bd81d58356 0x19dc0338719019a 0x8bc12586390492 0x13432c80470e42))))) (q (q (q (q (w 0x20408b8592842b 0x374599813300f6 0x13d4192830b0976 0x45e267886f157e) (w 0xd0c066871b03aa 0x19dc033821516b2 0x1c74363824b0492 0x13439086590c72)) (q (w 0x282a033c22f008e 0x19c35586590386 0x1340238721045e 0x756066871a80cf) (w 0x2bc05888ef0c31 0x9f455d8676842b 0x156c25885250a4e 0x1c6403386590abe))) (q (q (w 0x1fc40ea422d809a 0x12d40fc81fb0032 0x1af43f186110422 0x203c103871d0d8e) (w 0x2afc53141fb81c6 0x754267842d0222 0x1b1c40781fb046a 0x93e07182070686)) (q (w 0x6ac0e28a8f0c31 0x93e355824f04df 0x9f60468b451575 0x11b423282e30939) (w 0x19da1adc5230a36 0xfdc5ac824f04fa 0x1c8432c8719045a 0x93e0268067008e)))) (q (q (q (w 0x71412989650c31 0x133c0bd85690356 0x131c2a180cd0e36 0x1c8432c855f0ab6) (w 0x5ee0338047009a 0x45a1c6c04d0199 0xd0c1c6871b04de 0x1b1c103817b16b2)) (q (w 0x13439086590e3a 0x5ee21a8067008e 0x9be223808f0c01 0x1aac33b863915d1) (w 0x134355824f02f6 0x70c11c81fa82f7 0x13432c872102f6 0xd9c10a41fb808e))) (q (q (w 0x1324008817f0316 0xd6a0bfc7210962 0x36c2668133021a 0x149c2a1821d0ad2) (w 0x1c6c046817f0ab2 0x70c12d88db04ee 0x1a4438c86590e42 0x19dc11683f716b2)) (q (w 0x19c29a871903f6 0x5fe026804702f6 0x70c258886f03a9 0x81c32c872102f6) (w 0x1c6a0eac047009a 0x2d641a1838d022e 0x1b1c10381d50abe 0x5ec0e180670e3a)))))) (q (q (q (q (q (w 0x13432c80470e42 0x5f20eac17f086a 0xdc437382bf05c6 0x26c30c83db0f5e) (w 0x9dc11d82330162 0xd0c38e86c704e2 0x44437871b06ce 0x12c412d81c30e6a)) (q (w 0x18e418a40118d22 0x148c293897b020a 0xf7c5ac80110ab2 0x19c0ea867704de) (w 0x1964023872102f6 0x7ba008c17f009a 0x197c31387db002e 0x2c7c1308b34809b))) (q (q (w 0x18c403c8a990b22 0x2c3c0268a3f0ca6 0x196c32781f71562 0x192c422865f0c4e) (w 0x9e0138094809b 0x2bc304806300aa 0x1064329836706f6 0xf7c2d18a83082a)) (q (w 0x15dc3318845009a 0x13620980110c9a 0x1924033c2491385 0x342026c64d009a) (w 0x5ee13c8273037e 0x2452026c1530099 0x2cec279415386e6 0x23cc1e6417d880a)))) (q (q (q (w 0x23412687f312f2 0xb94096417f8172 0x130c00f806300c2 0x13e427d84ff0982) (w 0x1374130856a803f 0x7c2ae8ac10a86 0x1a1c57b86af02fe 0x183c0be866b0172)) (q (w 0x18bc02682e906ee 0x17fc1b3841907be 0x24e420d89490ba6 0x1ab447484050646) (w 0x442bb86b109d2 0x20415a412d8826 0x75625c8611037f 0x2b940ea88c90cd5))) (q (q (w 0x18bc001812d0d4a 0x17d420c83df009a 0x25242eb85c50ba6 0x24e435888e90836) (w 0x1ab427484050646 0x4b620980110aee 0x9ec497850d1225 0x8fc0a780df02ee)) (q (w 0x4b411580a90972 0x174c2de85f50bfe 0xc8c20c841b1292 0x1014358893911d2) (w 0x15dc356804d09d2 0x72096c4130022 0x14943bd401d94ea 0x5fe0bf814f8aba))))) (q (q (q (q (w 0x211c0f289810bd1 0xfdc48080631156 0xd9c00f817f07de 0xba457b86af003a) (w 0x1ac431786ad1272 0x1a1c587808d015e 0x10142bb80b30c1e 0x21c0c4801d89d2)) (q (w 0x1ab402684050202 0x104c0088577025a 0x12e400e866a803f 0xdbc1b485d30bea) (w 0x1ac435684e91272 0x251c2f8401d8aee 0x2a6c3038511064a 0x5a43354101847a))) (q (q (w 0xf6c00e86a50202 0x29c04f809b082a 0x101449c812d003e 0x15dc356804d09d2) (w 0x75200ec4130022 0x23e200fc9df02fa 0x14b42ae83cb0c62 0x92455d821f0a4e)) (q (w 0x190c00186810f56 0x12e4054801e825b 0x175c2fa85c5025a 0x1cf439689490ba6) (w 0xf841ef89df0006 0x18440df8210803f 0x14b44e2416981c6 0x1e8433882491576)))) (q (q (q (w 0x5fe0d483c682fb 0x19c0d4cae50c05 0x2aec296877a837f 0xc0df817c83ab) (w 0x2a4570860682fb 0x17140be8169045e 0x277c00189230bae 0x99c349416987be)) (q (w 0xdb40b486e9037e 0xc8c026801f132e 0x106c20c83e107be 0x4429a8585003a) (w 0x40200fc01d0826 0x27c04d841507b6 0x23ba043c087014e 0x29740f088c106ce))) (q (q (w 0xfdc0d0821f082a 0x4b412483df07de 0x188404386810f56 0xc321872d0d6a) (w 0x2bc4ef801d009a 0x84200ec01f0166 0x1842043c0a70142 0x40607187e30b92)) (q (w 0x40404f87631535 0x13bc4078139006a 0x105417a837306ea 0xd64ef80e3010e) (w 0x23404fc08b0c05 0x15740c28a068203 0x4040bf412d83c2 0x13400f801d006a))))))) (q (q (q (q (q (q (w 0x5a620a83df0006 0x87c0f088c100e1 0x19c44a780630342 0x1c63d086330c26) (w 0x6fe30580550129 0x1fc0df805512a9 0x154c03889c30c16 0xc0be83ef07ee)) (q (w 0x1c40c4866a80e3 0xd40b4836706ea 0x13420980110006 0x7400f80b3015e) (w 0x99c0338678803b 0x13400e86ad0d26 0x1d8c558401d880a 0x7e58782930b26))) (q (q (w 0xd61b983e70829 0x19e26882d90ef1 0x248c038c9430bed 0x1cf203fc0b50646) (w 0xa4c03f416991c6 0x5f603088aa80ff 0x74026840500fd 0x2d42028070803b)) (q (w 0x8ec0db8278809b 0x1eec0ca826280e3 0x2114032407f840a 0x4432685770cc6) (w 0x2b9422640658826 0x14120c4c2bf1432 0x29644de8ac1099a 0x65625e846f0862)))) (q (q (q (w 0x121457289e50789 0x1abc44686a5057e 0x10142bb801d032a 0x1e120cac4130022) (w 0x1014462826109ba 0x2424357846f126a 0x17e40ca8a190d4a 0x24e400e88e90b62)) (q (w 0xf7c56d85770d62 0x101420d83670832 0x656209801109d2 0x1d4c2b3819d09b9) (w 0x82449a41bf8a1e 0x87a0f2c73d13be 0x2aec2938203025a 0x79434087ab0492))) (q (q (w 0x1ad400183770c42 0x2b942f6412d8c86 0xf7c09686f103cb 0x1fa0f7c41b0832) (w 0xdb42dd85bf123e 0x7ee20c83e10836 0x159c276871107a9 0x172c0fd83d10a1e)) (q (w 0x265c1b689230b62 0x106420d83e103de 0x11415c41ef93be 0x7ee1ba882b05e6) (w 0x1940ca840503dd 0xc8a032c4130022 0x26d2032c065080a 0x6561248abb0406))))) (q (q (q (q (w 0x1d4c10682530c92 0xf4432686270a2e 0x2cc05380a10c12 0x15dc3318a8300ca) (w 0x104c008864d108a 0x94c0ca868083df 0x190c28b8753041a 0x188405380a107a2)) (q (w 0x10520cac5770166 0x4b62bb8195025a 0x174c2ff8909037d 0xf444ef83af032b) (w 0xf7c20a836f06d2 0x295a096c923025a 0x6c09c818f0376 0x1d4c2c9804511a2))) (q (q (w 0x169c185806d0762 0x29c05f42098ba6 0xb5c10483d0817f 0xf842d685c303f6) (w 0x248c4ef8003006a 0x4b41a78375082a 0x7bc032801d086a 0x4b620284130022)) (q (w 0xb442e985ff037d 0x19ac0468909155a 0x29c05083e7041a 0x1ac44ef841507be) (w 0x6520f7c3af0a2e 0xebc0f7836f06d2 0x1941e886b113be 0x4429a8811025a)))) (q (q (q (w 0x4b6202812d0826 0x2b940cac29d136d 0x18c01341ef8c86 0xfdc20a8a5d06ce) (w 0x188402a81ef07be 0x15dc20280af0166 0x15dc37882bf15ba 0x60c17b8900804f)) (q (w 0x41c3c4808702f2 0xb404685290cd6 0x12f456e844901b6 0xafc24281b91476) (w 0x101401386a50d6a 0x19400e84130022 0xe1c1004027825a 0x1b6419b402d8726))) (q (q (w 0x1540168303059e 0x2b7415f80b30c12 0x1a2a016c653057e 0x2fc58c4183923e) (w 0x401c8037082a 0xd4388897109da 0x16c42cf85cb07aa 0xebc4d785670ba6)) (q (w 0xd449189df0a1e 0x83201bc3d10306 0x10541b3833f163e 0x174c0ce83df00f2) (w 0x26dc3c483c9113a 0xebc4d787530ace 0x277c28b850f074e 0xf4415f8add006a)))))) (q (q (q (q (q (w 0x2bc21a8923006e 0x74096802d004e 0x9e20280650166 0x248c02680a50c95) (w 0x101449889df004e 0xffc1f08418805b 0x1bb4191804c806f 0x277c0168653080a)) (q (w 0xdec2f6402d804e 0xb3c1818055001a 0xe9c4f283cf090a 0xd9c57289b71432) (w 0xafc20c841b07be 0x7600e802d080a 0x72016c04b0bcd 0x269200ec027016a))) (q (q (w 0x23c2013c7cb0ea6 0xd9c1ef850909c2 0x1362bb841b0832 0x94c02680af0519) (w 0x20b423d88c50e8e 0x740f48577111a 0x1962bb81da809b 0x76c06a87d30c65)) (q (w 0x13600e8577009a 0x16400681e70289 0x354321863306f6 0x1702052c00901a6) (w 0x4b620a80bf814e 0x3b20c1c99706ea 0x2b7c39680ed8102 0x2dda0dcc9970832)))) (q (q (q (w 0x5c00f80a70136 0x7dc491872d14aa 0x2c3c4ef81b90306 0x26e0fb8ab1009a) (w 0x6e63968a5515bd 0x2c7c25d89030285 0x29543ca87db01ce 0x22542e9801f0102)) (q (w 0x2b6c0fb892311d2 0x10640dc80e78646 0x7dc5588b0f13be 0x7be04585ec8373) (w 0x7ee05786f10efe 0x174446e87df056d 0x512104c4151246 0x15c42e814d086e))) (q (q (w 0x186c37480db03ce 0x7c0408a550f2a 0x2fc20a83670412 0x7dc55889df0166) (w 0x26c0dc81fb015e 0x15aa04dc01d009a 0x10fc28684b514ae 0xab44688013087a)) (q (w 0x2a0c1f0830b003e 0x6e601a8923069e 0x6e4338809f0efd 0x26c33c86810176) (w 0x104c09e89df009a 0x18b40ed409b803a 0x24d204fc09b003a 0x24d20dcc269132e))))) (q (q (q (q (w 0x2b942f741fb84d2 0x10641ef81b90d16 0x2a0c053812e8373 0x1dfc04585ee825f) (w 0x4bc104c0af0d16 0x7404f81b903f6 0x4f404d86690136 0x2c7204dc01d0826)) (q (w 0x9cc141856d0332 0x7c00785e904b6 0x277c474830b0ba6 0xc8c56d89230136) (w 0x3b452d8016813f 0x7dc5588923161e 0x1abc23d88c504c2 0x289c446801d0d5a))) (q (q (w 0x17a2076c09b13be 0x1abc064847b063a 0x177c446815902c6 0x74317866b011a) (w 0x32604d80ed0fd6 0x183c1ce8b290611 0x1a9402c84930166 0x27c06487d10c5e)) (q (w 0xf42064c09b003a 0x23a42d885f9037e 0x248c27489df01db 0x2d4446832315b6) (w 0x6e6064809b0d0e 0x1fbc13981910379 0x1a1c4a188e90472 0x2b6c49184e913be)))) (q (q (q (w 0xbaa0dfc3230836 0x6bc2ef818d037a 0x23a42e98669011a 0x2b6c49184e913be) (w 0x1a1c4a1841b0646 0x26c06481b9037e 0x2d4343418d803a 0x26c064818d0373)) (q (w 0x1a043d585de8193 0x96431f418d8c86 0x5ee2e9817b163a 0x24320dfc9970d35) (w 0x1e8c0bf42118472 0xf7c04f86870422 0x27e04d80030832 0x3c55682d10f69))) (q (q (w 0x19ac2f483df011a 0x1ad41ba8183082a 0x277c05a86b10d5a 0x6e404f80c90136) (w 0x1a92007c09f0136 0x22c2f440c98efe 0x32605780b50192 0x3c04f809b003a)) (q (w 0x26e2bb8a14801f 0x2043e78261163d 0x7c04d866b002e 0x10bc49185d30616) (w 0xc8c4ef8487097a 0xf7c20d836906ce 0x1cda04fc41907c2 0x22dc446824708ea))))))))) (q (q (q (q (q (q (q (q (w 0x14c061817f90ba 0x27c35a862103ce 0x10a420d837706ce 0x27e007801d132e) (w 0x20611c80810fb5 0x212442e806309cd 0x1db428280b900a6 0x7c040860b03d6)) (q (w 0x10bc36489230616 0x104c29a8487097a 0x6320dcc26913be 0x2e400f885d0102) (w 0x1cf4310830b00a6 0xf7c1f0809f0372 0x265c1b3836906ee 0xc20d84190646))) (q (q (w 0x7e00789df003a 0x15b455f823d14ad 0xda428284cd002e 0x2fc20a836706de) (w 0x1ac4307866b03d6 0x121c25e842f009a 0x2d400789df003a 0x5fa00bc01f0166)) (q (w 0x10540f3805306ce 0x60c05f84290c42 0x22da040c0b3015e 0x11d4123814b0246) (w 0x79c029806d0cf6 0x20434086290c16 0x3c00e8413027a 0x20600b801f0166)))) (q (q (q (w 0xb1c533852d15cd 0x105433585e907be 0x20435a83750306 0x7400f80b5002e) (w 0x1e7413f4017801e 0x9cc0c881930396 0x24d433482390fde 0x16c42dc85f9111a)) (q (w 0x26c36489230616 0xda41bb83df07c2 0x106c20c832306ce 0x12f424389df0252) (w 0x1a1a00fc4e9085e 0x10a400f80b500ca 0x5c007801d09d2 0x1ad40fd81da803f))) (q (q (w 0x4f433440818852 0x4bc343801d0826 0x7c0df80b50102 0x5e00b800f003a) (w 0x26c35282bf1485 0xc2200fc487097a 0x1bc415f8081891a 0x39c338409b8b9e)) (q (w 0x104c09e809b13be 0x7c20c83df0276 0x5c007841b06ce 0x164040409f803a) (w 0xd9c04f8081857e 0x1f4400e800f0836 0xd9c096866a813f 0x74217801f009a))))) (q (q (q (q (w 0x27c05a8017001e 0x2fc0d48670803f 0x5b4013404d87be 0x22dc1428a0704a6) (w 0xd402981e710ba 0x20404d86ed0c26 0x13420a8367014a 0x2cc00f80c9027a)) (q (w 0x74209809f015e 0x7e00b800f13be 0x7c1b380810d15 0x7400780170836) (w 0x7400b801f0412 0x15dc3c3400f880a 0xafc14d8304802f 0x2bd40698b0900b2))) (q (q (w 0x2043a88304803b 0xa7200fc2bf00b2 0x2ac02340278016 0x19da01ac00f1686) (w 0x1c6c32c86911306 0x19e457b8670809b 0x26e32486690cf6 0x27e00780ab0099)) (q (w 0x1a4437382d508b9 0x296007871b0cb2 0x138c50680af103d 0x1d9404680910712) (w 0x2dac04f80a50aea 0x27c05283f30aea 0xfcc5ae40a5806a 0x2940078b43008e)))) (q (q (q (w 0x3261f98b22808f 0x1962026c00f009a 0x39e007871b034e 0x294c29983c10a5d) (w 0x15d44dd85090a9a 0x8bc109881d0732 0x1e6c05788d71062 0x13407383f30aea)) (q (w 0x10cc29a80a5008e 0x29a44d08628808f 0x18e4313863b0aea 0x3c02380d70012) (w 0x440738b42808f 0x1264064804d801e 0x27a023c535008e 0xfcc4c785250ef6))) (q (q (w 0x11e02384bd009a 0x2d3a026c5911639 0x2cf4348409f9436 0x1b9c16a8659099e) (w 0x3c38d8721001e 0xe9c52240a5808e 0xff4179874f0542 0x31c215842506ce)) (q (w 0x8da064c2d507e6 0x288c278894f0962 0x31c5b1842b06ce 0xfcc06486f1099e) (w 0x151c0dd81248193 0x217c0ab807f0222 0x28a4036407f840a 0x32435a86a507e6)))))) (q (q (q (q (q (w 0x288c550815e8193 0xfcc0638b630856 0x11c06486af01cf 0x22c435240c9814a) (w 0x15e432686af0d6a 0x32605280470192 0x446331886d0cb5 0x4443968af70d35)) (q (w 0x2b8c349412585aa 0xb5408881250626 0x2942092c0c9008e 0x116c55f812d95f6) (w 0x253425a84b310da 0x1bb4374842d099e 0x11c09286530de2 0x16a433141258192))) (q (q (w 0x22c4f2412f85aa 0x5b6189869a82af 0x4be16a85a9025e 0xdf413c80690271) (w 0x12ec2f0817702ea 0x28b41928a610b62 0x133c0e18abf10de 0x194c35d86f10dda)) (q (w 0x3c0928435025e 0x19ea034c0c9008e 0xfcc4fe86d10092 0x8e430840498e4e) (w 0x9ac09041258e4e 0xa844c8807906d6 0x4e40228041024a 0x1ccc367880f01c6)))) (q (q (q (w 0x1cdc37587270386 0x8bc47b855c8243 0x2644292852d143e 0x19ec046877b0d2a) (w 0x1cdc0e183f30242 0x29406480690cba 0x15944864121808e 0x70c516823904e2)) (q (w 0xa4083412587e6 0x13141a0805b08a2 0x1044207815f164e 0xd9c1bc84230c3a) (w 0x126c33d80bd024a 0x1bac09083f30a6a 0x11c064865d0e6e 0x2322014c0a500d2))) (q (q (w 0xa40468991058e 0x294034863d07e6 0xafc56e40298242 0x2d8c43a82010b0e) (w 0x16e1f98579018e 0x8e433782ab0419 0xb6c31880790f3e 0x193c001865b0222)) (q (w 0xfcc331865f0c4e 0x3c32c805b0c9a 0x2b940ca80470052 0x3c32c83f30c4e) (w 0x133c554405b8052 0x1c64023800f0e42 0x143442f4069801e 0x45c27a840b12fe))))) (q (q (q (q (w 0x2b9430040a5899e 0xd8403940c9801e 0x15406183870606 0x2940d581c50c32) (w 0x1b1c35580750cee 0x154c46c800f0e3a 0x10d415f80c916b2 0x16c014853500d2)) (q (w 0x3c02387210022 0x1d62bc8b6680d3 0x2d9c35640c38d6a 0x2d9c4fe866a8193) (w 0x1b4403c80c90522 0x15e445940c987e6 0x5b4064c0c30192 0x12d4259812c820f))) (q (q (w 0x21bc43688a7157e 0x70c0238169099e 0x70c052411180b6 0x232433c40a58e52) (w 0x44431d8ae5014a 0x16c4ef80c9020e 0x11c014806907e6 0x15e45b28a80814b)) (q (w 0x247c03f40c98d6a 0xd9c21083fd1246 0x155c25884cf09e2 0x3241f989b70a4a) (w 0x1fc2bc872a80ff 0x60447e407f87e6 0x21bc258844f0aba 0x3260e182bf040e)))) (q (q (q (w 0x41e5728a190c05 0x794064811187e6 0x26dc2948525142e 0x1a4052807f07e6) (w 0x16e014804700b6 0x11c32e85790091 0x11e007805b0e36 0x19ea024c63d0ca1)) (q (w 0x12403c8839011a 0xa439380470d5e 0x3c02d871b0cba 0x126572829c808f) (w 0x11c1f989b70c7a 0x3c014805b0e36 0x1aac5a188368053 0x2b8c3734047801e))) (q (q (w 0x3c390871900b7 0x1aac56289e680d3 0x11c0348059001e 0x1fe05580698052) (w 0x1ad43568ae30d49 0x296034807f00ea 0x29417480750275 0x1a603f806907e6)) (q (w 0x47203acb5b0c51 0x1fe2788a8b0966 0x2262052c00f13d9 0x3e446440c991d6) (w 0x164539839b16b2 0x177c0e986e70926 0x32208bc639011a 0x45c348811d84b6))))))) (q (q (q (q (q (q (w 0x29600780a50cee 0x19dc3738b291409 0x18e412d8a270192 0x3c0528691001e) (w 0x133c12d875e814b 0xa403480a50e42 0x2960078691001e 0x32437884cf0ebd)) (q (w 0x214c3af411784b6 0x49605e8a7c8243 0x289c08b825b0242 0x29403480290156) (w 0x48605580a4822f 0x298c566816f10dd 0x229c55f82db0942 0x1a5c267886d00ce))) (q (q (w 0x95c12e842d0d36 0x276403f412d8252 0x229c55f82db07fa 0x21b43dd8067017a) (w 0x4b434d8697099e 0x48434983f30252 0x277c0348029022e 0xbc42134067814a)) (q (w 0x1a6274842907e6 0x1c8203fc48d003d 0x18e40ed85770b52 0x15a42868aa6814b) (w 0xb540524117899e 0x3c355807f0dce 0x1a2052c0670052 0xac435a41219686)))) (q (q (q (w 0x18cc158412d8c86 0x16a4096412f8d4a 0x48403f812f05aa 0x294007802900ce) (w 0x48600781d8814b 0x46c4738239052d 0x48421a812903ee 0x1d6a08dc00f0d22)) (q (w 0x133c553850d03b2 0x19c08d80288243 0x1a208dc0a513be 0x16a434d40698aea) (w 0x289c345812d85aa 0x46c03480a500fe 0x88208dc02900ce 0x1aaa097c4cf04b6))) (q (q (w 0x4f437387210242 0x46c33b807f085e 0x486007802900ce 0x3ec09dca6b0ef5) (w 0x4b20b4c6710f42 0x1fc0528169023a 0x1a41f9811b0006 0x19e01480670242)) (q (w 0x1c6c357857901cd 0x1a52034c067001e 0x1a60338069144e 0x264403fc2c5061d) (w 0x1a433d808d16be 0x1c6c31e802905d2 0x19ea052c067001e 0x2943758069024a))))) (q (q (q (q (w 0x3c033871b0052 0x1dec2968a46814b 0x294034867b01f6 0x19c38d83f30052) (w 0x81c0024029801e 0x3c00885770052 0x19dc12481d480d3 0x2b2052c00f00d2)) (q (w 0x25cc132835d06c2 0x270c33b40ad81fe 0x3c052855300d2 0x1a600786ab0022) (w 0xa4023813d0009 0x16034800f0d56 0x11e00787c10051 0x196438c80e513c5))) (q (q (w 0x1541ce8a3480d3 0x2c4318861916b2 0x2d62052c4790c72 0xe74039863100c6) (w 0x70430c80550172 0x1b9c05282770356 0x13a431c802900d2 0x9a429a80110b0a)) (q (w 0x14023808d04b6 0x3c348800f0cb2 0x15444f887f280d3 0x8bc1fc821880e7) (w 0x512052c25b04e6 0x186402981d10b36 0x177c09180a50162 0x3c31c8029011a)))) (q (q (q (w 0x3c03480050d22 0xd944644069808e 0x221430780bd014b 0xa8435280350186) (w 0x18bc326808d1322 0xfcc3bd8525143a 0x18bc3288069008e 0x1dec2928a1d011a)) (q (w 0xd6034804707e6 0x108a061c0ab00d1 0x2ad41ae822f109e 0xc44b98969043a) (w 0x14b428f808d058a 0x12743bd83b30a52 0xf3a072c25b0a6a 0x2bc21183fd10fa))) (q (q (w 0xcbc117825b04e6 0x3944ba82cb0aba 0x149404689910052 0x11c1f9877b074e) (w 0x30c24e803500d2 0xd942f740e58a6a 0x1a2c442860d017a 0x30c072869b0c96)) (q (w 0x2344c882a107e6 0x2c92061c069008e 0x147c464897305c6 0x2b943bd85290a4a) (w 0x157446a821c81cb 0x9e4057842281cf 0x2c9423681c306c6 0x194406a86430c4e)))))) (q (q (q (q (q (w 0xbec17e80e7045e 0x30c15d80ab01ca 0x14942968529006a 0x2343bd89910a3e) (w 0x1a402383f30052 0x26440d7807e806b 0x11c034808d16be 0x6bc3284035806a)) (q (w 0x1a40238035011a 0xd9c54b806a806b 0x53c3f9807300c2 0x6ac0e086190172) (w 0x132034c6590c72 0x9c4026c10f008a 0x293c03481330272 0x239c06d82a111e6))) (q (q (w 0x96c537844b0892 0xd4218846f097a 0x4438e86c70052 0x16140078659008e) (w 0x1413480110a6a 0x3c348800f0dce 0x4cc026813880d3 0x2d54282404d943e)) (q (w 0x293c02681ab0382 0x112406d88e70542 0x11bc26f89a704b6 0x161438e86c70862) (w 0x1a440348b590a9e 0x4401480350a6a 0x1b9c32c800504d2 0x2c243004005801e)))) (q (q (q (w 0xd4007800508ea 0xb1c22740058052 0xb1c0d78298801f 0x3a026c08d1322) (w 0x134023400f820a 0x42002c005006a 0x112408881890a9e 0x11cc00e8431057e)) (q (w 0x81c00280350052 0x222c3414005808e 0x1932008c72f0e72 0x14332864909fa) (w 0xd62a086f28053 0x11e2b785770d6d 0x1ad2008c0110cc9 0x2bdc39c404d80da))) (q (q (w 0x1504002872f0cca 0x1b201ac005006a 0x1bcc39c8749102a 0x1343524069808e) (w 0x15cc026c4050d5e 0x1a602380690ee2 0x1a7201ac005006a 0x1403480350a82)) (q (w 0x19644228806806b 0x1fe4458a6c80e7 0x1cc03f8aff0e4d 0x1fb4324407f83ee) (w 0x1fc061c67b0cee 0x4429c8ab307be 0x1ce2008c035000a 0x1fe39186650fda))))) (q (q (q (q (w 0x2bdc53640e5800a 0x39c3f1872681cf 0x1ce06181f700e6 0x1ba432988790ce1) (w 0x8bc03980e78dd6 0x146c559855907be 0x4425880e50a72 0x1b43314011806a)) (q (w 0x1ce32c865d108a 0x1cc51389c90cf5 0x194c257867080e7 0x1fc2b780730dd6) (w 0x4601a80050022 0x1654039c5170415 0x1ce434180e30472 0x1c8c379872f0cca))) (q (q (w 0x9743ab407f800a 0x9cc1d7827904ae 0x2742ca80b50686 0x12c449583f71662) (w 0x24bc2b786050542 0x1014036869b087a 0x1a2c349842d01c6 0x1a4434a86690c96)) (q (w 0x9a44ef801100fe 0x1ac40214011806a 0x13a427e86af0d5a 0x125c24c856f0052) (w 0x19a2014c09b0022 0xa42b7868709fa 0xa60088499092e 0x211401ac25b0631)))) (q (q (q (w 0x2dba021c6590cba 0x1fe3f6872703ee 0x1fc38d8af70e31 0x10e01480c30086) (w 0x39c12d84051015 0x125c2b780430dce 0x10e01480110932 0xd0c13c83af1235)) (q (w 0x2cc404e80b50b2a 0xa94258892b07ee 0x38c401892f0542 0x1a54334864b0d16) (w 0x277c02188650d22 0x125c2b7860509d2 0xa413480110932 0xa6202806c8023))) (q (q (w 0x1992021c58b0b6d 0x1ada03fc0050882 0x29a4397409b8882 0x1403f84410aea) (w 0xfcc5008a2080ff 0x30e5718748813b 0x1404e85710e5e 0x1ce203fc01100fe)) (q (w 0x44002807f0882 0x1fc22086f280ff 0x1a0a03fc011000a 0x14008807f0882) (w 0x1fe4d886648023 0x396002864515d1 0x1adc073c7ed0d39 0x4403f872301ca)))))))) (q (q (q (q (w 0x1fe00889b1000a 0x92413e83f711ad 0x3fc23086b681ff 0x4207fc0050e92) (w 0x39c33241119362 0x1fc034856f0e46 0x236403440e7800a 0x1a6073800500fe)) (q (w 0x147c3c88553078d 0x1a408dc08d0a7e 0x4403f80e7092e 0x14088873880d3) (w 0x125c08d407f80d2 0x1a439c807f0ade 0xf5c034c011000a 0x4403489fd000a))) (q (q (w 0x1ce2008c0690882 0x15d4379872f0186 0x1403480110ae2 0x1a6059841a8023) (w 0x7b4311807f86ee 0x2ec03b8afd10ae 0x1a0c3228777080a 0x7dc53f4077800a)) (q (w 0x38c16b818e8187 0x169403987e705de 0x1014071841b1266 0x143a086db0472) (w 0x1a0c07180c308a6 0x2d400286f30e5e 0x4437980770d6e 0xf62039c0050cca)))) (q (q (w 0x19143a086db080a 0x39435b869d000a 0x1bcc03980050cca 0x21c20d4073800a) (w 0x1de20283751506 0x14341808781c6 0x19943a4872f01fe 0x1bcc3918073000a)) (q (w 0x1c7c2ae4073800a 0x2b2072c109030a 0xfbc57e80970176 0x14ac29680e5138a) (w 0x6843c8821f0a4e 0x191400187a51576 0x16141248207000a 0x25e00287230e92))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,139102516093015),(3,9187519004479516385446),(5,119860593524869),(6,9664757776),(7,8707894651364685815941),(8,76473044619837028145889367),(11,9335137974922249576610),(14,8560329707623531749545),(15,8560325204023904379049),(19,981900731069595810),(20,508963389251969097),(22,109960894685256),(26,3800452665382795747383),(27,53332421566496),(31,508946894765039623),(33,1373656164356964396),(35,1157564208629350464),(36,990909030171484322),(38,72544035579977141976752192),(45,67707225105012107124670551),(50,1139543209829277858),(51,9335088446317437706327),(52,53332622835729),(54,508963389050642505),(56,35737148137504),(57,5192923331156519571277643615895639),(58,139101174259764),(59,4169401057655868792868),(63,53332622778385),(64,1031441426616492201),(67,34155881083313161025003561),(72,1139543211977121952),(75,23478191431495231779009620388095713592964637450313),(76,28412966791683175514284073),(77,9335065928324065722432),(78,77380587588826834210037960),(79,39216871107069651019518920144669016232),(82,4564086918821590820058178262302865),(85,139104395993301),(95,51130982113313),(97,35737819324452),(100,463918595274424375),(101,2150098843603716500108249126813702),(102,9335092949921024442455),(103,15100706952),(104,14905446628856175190060),(112,139104932913377),(118,18611342128975897231441210000500342816),(119,88255311515560969450618884),(120,10773348923201055662084),(121,722987208006830026910370938884),(123,9335097462319832473769),(128,14295408692),(131,1031445275242733620),(133,1026919682631049348),(139,508963388580765758),(140,508963389318815791),(141,9482766001497202925749),(143,262470492295739760873408970758),(147,15436464295),(149,153825243883971111849916570120834687246373),(151,4169428079253633114167),(155,328789163828887559),(157,990909028157915284),(158,1008923427472842921),(159,8892123372731275444360),(160,1080973868241920017),(161,62129655119919),(168,1153054010859135145),(169,62128917159968),(171,574473397090852727759310225557),(175,1035947774888738918),(178,67627347927078),(181,102266259734690),(189,2292174755704676234238833056997408),(190,8892267504412428337297),(193,4169401061504159506485),(203,30239925592079),(205,35737819283488),(214,35737282355232),(222,1248986025796747394734326425294449235749904430),(230,277330607695589446404865884176),(231,5050929130352703849243490825650342),(237,1153060605781156002),(238,837766848812695697),(240,869296994543485073),(247,131955690741872),(256,981897982156013608),(280,77380587588826833874542796),(288,1040457421158785193),(296,138551351550127),(306,106115691282594),(307,436896996302168105),(314,4169256928723025002513),(317,55531914371117),(320,463901001410486280),(321,51681207705638),(332,13221773444),(333,13355991172),(334,14161297540),(335,1859716),(343,1139547610426122409),(344,1139534413736255650),(345,8560329633398040092711),(350,9335097462319832735945),(356,954875284611965060),(358,70126184066859675289714820),(361,9335174030108284944436),(366,12027664488512367419431),(367,1035951066040508457),(368,12027736550504854511622),(370,13826064583),(371,15436726471),(374,92919471177873),(389,15053020595190753755202),(391,13758644356),(393,56629211357225),(394,13892862084),(395,138553499295951),(396,463922444504735806),(397,14698168452),(399,9445872497405590012092),(401,53332622811168),(403,9335137992517053178016),(405,5132071149981424160061994871103650),(406,4169419074803425943564),(410,1153060606586691772),(413,77380587620358628872519861),(414,110513066606725),(421,46733606707253),(423,62128246087753),(424,136905708085417),(425,1139547611097506012),(431,9150598490336890331256),(437,454893802491289620),(447,2271892346101135253292025345753104),(468,9335137992517052792977),(475,1085469776657326242),(491,9445872512800632086648),(494,9445818456959310471328),(531,9335178533710396661980),(532,1139536611148849264),(544,139104932864213),(545,9445872513349582291125),(550,626467786025566774630070681732),(554,9335083936124767641762),(560,508960090045882433),(563,1071984270166769830),(565,55531042119757),(591,3800452665382795665449),(592,279807395833728110513388732462),(593,136905372737705),(594,16912818313),(595,574473397570472579475550011524),(596,19647332235249081842548777),(597,121502545199169),(599,463906499438485545),(603,8032114009534794968867087099314217),(605,32946918338680239438708780),(607,8892375604550803300525),(613,1135039063399170220),(617,70126110063686956488917124),(626,131957436039342),(652,15436488871),(654,9335174030110769184968),(667,140754200338633),(669,1139547611433148617),(688,1044961568729890952),(689,508963389050462263),(708,53332018872340),(710,1787965337157812228),(711,414377898519330836),(712,1823994134176776196),(715,139104932995241),(716,508960090381426753),(718,3252517),(720,3350821),(721,9335047913926496157736),(725,1769972931565568044),(727,1783483730447679532),(728,14499618272979467206722),(729,1819512527466643500),(730,1842030525603495980),(739,16711999657),(742,3252551),(745,14942340130748496445506),(746,11275370536),(748,74659729681894429093699748),(749,12147925076),(750,3318097),(753,15301902436),(754,12950091770787864870978),(755,13422854216),(756,12885983296),(757,2064516),(758,16107208816),(759,1081398),(761,1085497268072390852),(765,33853686508386852268425220),(766,15436120166),(768,15033466976),(769,12080676916),(783,508960090515800137),(789,4169428084752130777143),(792,990909029500076180),(800,3800484172986658979881),(808,9335065928324670046356),(816,6936790978778857381961),(830,3911146640623465406505),(831,454910297179234340),(836,1117012568181407864),(844,103910358917182),(849,328789163828871185),(857,436884902143926289),(864,14228160596),(866,1081430),(870,77380587633869427754893516),(873,106115624304816),(874,9445818456958035304617),(876,117109263867944),(878,16644079736),(880,633901773896608793328585293984),(887,51131653275696),(896,53332622835777),(927,138553565978772),(929,1139534415078359173),(931,127555161366691),(935,463922444504809545),(937,6308913214),(938,56629546901542),(940,1071984270166614182),(941,67077793439806),(947,4161200181),(948,1044961570877636744),(949,959382182841196677),(951,1067469667436363860),(953,141303955062848),(954,1153060609405583580),(957,120960574963893),(958,140754200109225),(960,9445872508951535886524),(961,8707894651363880632489),(962,7382745175),(964,1139527817807634633),(965,1013427027099844741),(966,67076518060087),(967,140754200436937),(968,135802303979668),(969,8560158547195238596744),(970,30240126828564),(971,30240126607365),(972,114910844297326),(973,9445818456959310438560),(978,1116974629257904180),(979,9445872508951536042172),(980,138548465008692),(982,62129319837744),(983,262470492037476332793191841836),(984,53332153073696),(985,14905446628855638204448),(989,62129319952446),(990,136905708314793),(991,140754200338601),(992,1139537711398125655),(993,954851638131720256),(994,88517129191488),(995,127556839088291),(996,1153060607593250925),(997,6510305342),(998,77380587593335931865440464),(1002,1040445326731427912),(1003,990909029164556421),(1004,35738154885152),(1005,32989040254996),(1006,1157561999203737653),(1008,35737819299878),(1010,8560320698775009566884),(1011,53332153090118),(1012,45633759518740),(1014,3800466176181140906025),(1017,1139514621721690274),(1018,32989040255012),(1019,508960088569397265),(1022,9335097462319832735908),(1023,34088551882790),(1024,53330676531248),(1031,454892702644117542),(1033,53332018872373),(1036,15089945617330784911409),(1037,9445602264932790042685),(1041,454914145604223049),(1042,454910296508121096),(1043,508960090515578897),(1044,9187559539626888192174),(1047,508960090381426720),(1049,900799097895395409),(1053,53332622876737),(1054,3691421734),(1055,8560320698775009263749),(1056,1153045214430617760),(1057,1031445275242299525),(1058,92365487071272),(1061,292766963879641105),(1064,32038969464754120205443078),(1068,1153060604975915181),(1069,508946894765039624),(1070,7674633757517434462344),(1072,1121523316177813670),(1073,1026924081684324520),(1075,463922444504735782),(1076,16711999689),(1077,99517749002373),(1078,62129320009798),(1080,62129319755838),(1081,9445746396615486808224),(1082,9445872500153832251552),(1083,454910297112125460),(1084,633901773896041289189075361833),(1085,9445818439364976591008),(1087,136905708331237),(1088,16711999717),(1089,140754200436967),(1092,77380587354613805667205188),(1094,56631157776457),(1095,3911164637428916232228),(1096,103366240837765),(1097,9445872513900143747260),(1099,1080990368634101844),(1101,77380587377131808972079252),(1102,117112082825397),(1103,9445872513347166314664),(1104,124806717800596),(1105,633901773896658352168423358624),(1108,1157548814124613768),(1110,633901772974109457307273543840),(1111,4058747614811375722537),(1114,77380587629359780612186260),(1115,1139516821281816738),(1116,959382179284066437),(1117,135803981529221),(1119,454896551404675113),(1121,136905372737737),(1122,8560329635047307460663),(1124,990909028157898884),(1126,77380587620352029118341288),(1127,851279296895164548),(1128,508960089106317320),(1129,6936790978778857381956),(1133,508963389520142377),(1134,123314603042287727034376258),(1135,495452590638030889),(1136,508942496047636512),(1139,4161200147),(1140,6510305312),(1144,77380587593326033643094178),(1146,1026932878649893029),(1149,463924642386993193),(1151,990909030104211589),(1153,3691388975),(1154,30239925542919),(1155,454910297112125493),(1156,56631359103049),(1157,508960089911697440),(1160,127554691555400),(1167,508963389050380329),(1168,2287643990610569142309),(1169,876638),(1172,110621214004751793209720878),(1174,247725470584791078),(1176,53331481927712),(1179,1139543212379906212),(1181,626470506219228780348556198033),(1182,454917443333464069),(1183,33853944758301934177763377),(1184,6308741179),(1189,74357793388417197140197542),(1191,981897982156275784),(1192,1026940575633997924),(1193,633901773564567401644704571412),(1196,42540427911505465924779328036943560866),(1197,7382483003),(1200,14905446628855839596585),(1201,119860593524822),(1203,9445872508951535780027),(1205,14942340134597927993410),(1206,81917643251765),(1207,1085473625552068770),(1214,463904850171019311),(1217,56628540252201),(1218,136905372541121),(1219,436900845800652817),(1220,1153045213558153376),(1221,139104933036257),(1222,633901773564567400001813487778),(1225,9445872513900143747292),(1226,130298906689604),(1227,508960090515644448),(1228,99516540919941),(1229,139104933036225),(1230,121502545199136),(1231,1049447026616762533),(1233,8412530547011919970436),(1236,1139547611433148645),(1237,76473745681695617137934504),(1238,140754200355045),(1239,62128715882575),(1240,1153058408100176040),(1241,454917444139032612),(1243,1031445275242807497),(1244,9445872506202488479932),(1247,4362526770),(1248,120960574963845),(1249,14295728309),(1251,140752589668572),(1253,53330676514871),(1254,53330676473909),(1255,103908211351584),(1256,512560070679870683213390626860),(1263,67),(1264,46733606690866),(1266,70126147096801536703266948),(1267,12953223304),(1269,35738289086496),(1271,117112082899092),(1273,292768063391268881),(1274,1153027619291398207),(1275,9335137996365948010660),(1276,17181909223),(1277,140754200436965),(1279,981900731069595780),(1280,633901773527669425848631042248),(1281,76473819383094721889534152),(1287,9445872500153832145056),(1288,35737819324436),(1289,51131653275669),(1291,1031445275242733716),(1295,35738154885168),(1296,140752589652176),(1297,1153060607123661005),(1298,1153045214564843713),(1299,4362526773),(1301,136905372475561),(1303,139104932995273),(1304,633901773933556344464017268898),(1305,508960088569323561),(1307,53330676531260),(1308,108312633966725),(1310,140752589545673),(1312,9335137994716412084412),(1314,1139534415078768836),(1315,117110136520868),(1316,139104932995303),(1317,51682885427238),(1318,981901280825409620),(1322,55528894382085),(1323,262470492037476332793527459884),(1327,1157562007659872340),(1330,62129320009766),(1331,959366238378991749),(1333,116010624778388),(1336,140750441906352),(1339,62128917299217),(1340,76473745600614878979948598),(1341,1121523864859746468),(1343,35737685082148),(1345,508960090381541449),(1348,1153027620231053457),(1349,62127776063527),(1352,92919471177861),(1353,995412079304810661),(1354,1153054010859307153),(1357,454892702778335252),(1359,56628540227625),(1360,1153060607929049248),(1361,1049450876786745509),(1362,959382180223680644),(1368,423386197420032007),(1371,123708011348104),(1373,117110606307506),(1379,252559716987521837668862312452),(1381,77380144655278989490118816),(1383,508967237542551600),(1384,60479649800254),(1385,1008926177124515936),(1389,436900846740561952),(1390,139102919499972),(1393,508963389520404553),(1394,120960574890117),(1395,8117526774614708363397),(1398,53332488618001),(1399,9335065932723455115348),(1400,454917444138770437),(1403,3800484190580187258921),(1404,463904850171043881),(1408,508966136688746544),(1411,62128782958640),(1413,17613609726801645310645872814238875652),(1414,508942496182009897),(1415,6308945939),(1416,62129789599789),(1418,262474118076930293647676858374),(1419,1819512527936544812),(1422,1819512527936528430),(1423,1819512527668027438),(1425,1139543211977179337),(1427,1031444175731146949),(1430,6308978775),(1431,745559),(1435,6308716599),(1436,30240126918697),(1438,495452588557656105),(1439,2150175606465544500002193808932908),(1444,1139543211977121985),(1448,1139543211977121937),(1456,990909030104055940),(1458,9445872500154369171649),(1461,77380587593326032837787810),(1462,9335137974922786513058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c3a480770e45 0x25c002872f0d06 0x1bcc3328011093a 0x261a03bc073000a) (w 0x2c741394097816e 0x23a42e98b17035a 0x2d43d8836906de 0x19943a086db00e2)) (q (w 0x96c34e4071816a 0x1403886f2815b 0x1c8c0398077008e 0x220c0084047800a) (w 0x30a038c0470ade 0x27e4008407381c6 0x27bc47a4077808e 0x87c10c852d113a))) (q (q (w 0x267c52340c3811a 0x154c3bd83cd0a5a 0x30e04680c3049a 0x44298853f019a) (w 0x192a072c04700ee 0x30c08d40e784b6 0x25402585ec8187 0x188407fc0b903de)) (q (w 0x4262028a33012e 0x42608484610d01 0x198c1ba88450e01 0x1c407280c30212) (w 0x1bc2084c04700ee 0x42432986711466 0x1c403b80e50186 0x21c3564071808e)))) (q (q (q (w 0x30c33580778d6a 0x11c2b986a50c9a 0x1dc352408780e2 0x26c44cd866b0c9a) (w 0x440238531010e 0x266c355407780e2 0x14c40388a4900ee 0x1104023c011008e)) (q (w 0x1de04e804680e3 0x11c038800507ad 0x294311407780ee 0x23432280af0162) (w 0x70c056827707e6 0x15d43a485790d6e 0x14038866500ee 0x11c20980cd008e))) (q (q (w 0x101401a40118022 0x1de3f483ba806b 0x1d2a043c10f1615 0xf1204ec7250af6) (w 0x271a052c3cd02ae 0x1435440c387da 0x92c2af40cd8d4e 0xc33a40e58986)) (q (w 0x1b02088c6730213 0x476002811b8006 0x18d2090c0090c6e 0x4b631b81258006) (w 0x29320a7c1650ad1 0x13d20abc9630006 0x1f6a0b2c4cf038a 0x5b61178169810a))))) (q (q (q (q (w 0x5be20384d50ad9 0x32075c0eb0875 0x184a0bac05500a2 0xb604a8175005a) (w 0x7c20bac24b04c9 0xcaa0aec15d02c6 0x6d41bf416388f6 0xc34641778366)) (q (w 0x1aa20c0c68f02ff 0x62606681858006 0x1be2061c40f0185 0x4420c6c003000a) (w 0x4b20c7c675000a 0x7a43a341918882 0x158402981f28327 0x354069815b028e))) (q (q (w 0x20a4430415b82c2 0x18e20cac16101aa 0x2be431384a3006a 0x242f741a184b6) (w 0x1e3c2b78646834f 0x6860d086330353 0x35c10d80030bb5 0x69a06bc63701a6)) (q (w 0x180c31b85e90342 0xb920d0c00901ae 0x11a423284df0352 0x68431e853108ee) (w 0x68632280d901aa 0x125431c80350bcd 0x18dc229815b0322 0x19142f481a70c8e)))) (q (q (q (w 0x175201ac1a10012 0x69c12d803515f2 0x2406b86030bd2 0x1c23f87c6806b) (w 0x252a003c0d901aa 0x58406c80d508fa 0x11c40e740d78a62 0xc36080d700e2)) (q (w 0x18f429880070c8e 0x191431b81a1006a 0x240b080d901aa 0xd608e8646800f) (w 0x1b1206bc5e50819 0x2401a415b823a 0x243624007800e 0x2400386c4806b))) (q (q (w 0x34c24287e4800f 0x19c32341a181b2 0x18e40c8864680cf 0x236c2ea41918052) (w 0x18cc24484950bc6 0x179a0c8c0090322 0x123c2f185d515ee 0x6442f684830922)) (q (w 0x19c36e41918012 0xd422980090322 0x190c42d800c80cf 0x64c16a81e70076) (w 0x189c48881470f26 0x34c0048227022a 0x19c003816701aa 0x36096803503ee)))))) (q (q (q (q (q (w 0x17ba01ac3f110e5 0x191a006c009001a 0x36003800d00ea 0x17f2033c269000d) (w 0x1c4092412d8052 0x49600685fc80e3 0x1914157819500e1 0x18f43238009023a)) (q (w 0x18bc17484e9001a 0x10c0e4406780ce 0x1c612f895a8087 0x19e00480670d89) (w 0x18f423e85311295 0x58406c80d5001a 0x116c16e8458801b 0x240ad86dc81ab))) (q (q (w 0x19c319800d0c8e 0x24092400d89d2 0x4961f5842480cf 0x144c1ef87c90871) (w 0x118c0d284e4828f 0x173406a415b88d2 0x17ac522815681ab 0xc3c18a829d0532)) (q (w 0x55a0b0c00d0636 0x3418d830f062a 0x2a6c0fb85ee82cf 0x2544244844c8323) (w 0xf2403c85eb0322 0xa7414c829f02ce 0xc3c18a8129040e 0x17aa0c8c00d0636)))) (q (q (q (w 0x6440c9c6dd023a 0xc6c187831512c6 0xc5418d894f001a 0x2d820c8c00d061e) (w 0xe920cac00d053a 0x696180830500ae 0x125436e811d07f5 0xa6c14c84e9034a)) (q (w 0xc5418d894f12c6 0x6442ea800d061e 0x29142f54191832a 0x3414e82990322) (w 0xc6c00189628323 0x656006830f062a 0x55a0b3c19102cd 0xc6c14e8299113a))) (q (q (w 0x180c006830f062a 0x11fc0ad416782ce 0xa6c14f84e90a62 0x59c096800d062a) (w 0xc6c187831512c6 0x2914569412d801a 0xa6418d85eb025a 0x3414e830f062a)) (q (w 0x17aa096c1950d82 0x14c40ad84710022 0xa7c27480290bfa 0x65436082e90536) (w 0x5845698963025a 0x3418d830f062a 0xc3c4b1819302ce 0x4b6006831b062a))))) (q (q (q (q (w 0x1b120adc08b0791 0x12c36241618112 0x27bc55183c882cf 0x212a0c9c21f0323) (w 0x19fc1dc40b7816e 0xc601887d6832b 0x69604580231152 0x27ea0d3c3f107b9)) (q (w 0xa844a941a98af6 0x56a0d6c3bd0776 0x107c51c415b8582 0x17aa0d7c9c10792) (w 0x199a0d9c4410116 0x220c251873b15f2 0x1104209874b013a 0x11040d9873e813b))) (q (q (w 0x199c11c8b0c836b 0x110412d81b5013a 0x1cfa04ec4410d3e 0xed4220809d0f52) (w 0xa7414c889c836b 0x69453581ae8373 0x1ea40da89b10372 0x191c1da809d0d0a)) (q (w 0x6cc552409d8882 0x31c29e88bb0a3e 0x191c04e86b90ee6 0x44404ec4130882) (w 0xf241608602834b 0x2520d7c3510a3e 0x96c33441b38172 0x6d626784050ada)))) (q (q (q (w 0x6e626788df0cd1 0x6be0dc81af0c91 0x10140d7806d0ce1 0x11a036c1a50cee) (w 0x1b433d85c710d2 0x11e21a8685034a 0x16ba036c1c30335 0x69433b40d581aa)) (q (w 0x696202891e8337 0x1e3c33486750d02 0x110433b86490ae6 0x19cc434867b0d0a) (w 0x19ea0d7c6710212 0x19dc3388869036a 0x42433986850882 0x1a0433a81af0cd6))) (q (q (w 0x6be3388685145e 0x6d60d785970d09 0x11c086808b09a5 0x16400f867914ca) (w 0x171c33d81b50d02 0x19cc0d784950cea 0x1a02023c6710212 0x171c33d80290b2e)) (q (w 0x19ea084c685008e 0x443f681af9102 0x11c17481090c92 0x6ba0dac6850222) (w 0x11c4d486810052 0xa433d41af8d0a 0x6bc4d689ab0d02 0x19ac2b981090022))))))) (q (q (q (q (q (q (w 0x11c1748669036a 0x66c33a86850222 0x4260c78684808f 0x13c2088c1fd010d) (w 0x15f4441418f86ea 0x75c45b898c8337 0xeb40438226835f 0x15dc0d741b58a2e)) (q (w 0x6e6028829c835f 0x6fe20383690829 0x22e202fc18700bd 0x96c35941878116) (w 0x96c267814e8393 0x10c423a80f6829f 0xac19c82c881ef 0x72e2028ada8057))) (q (q (w 0x73e36f80050d7d 0x190a0e8c12d0bd9 0xfdc2ae41d5801a 0x1954001865683af) (w 0x18c1c5806e83b3 0x1c14001871480c7 0x796045831480df 0x7ae15d83910611)) (q (w 0x30412485791159 0x17cc549893683db 0x14443f041ef897a 0x12f4242844a83e3) (w 0x3432180d901a6 0x36006842881b3 0x2bba0d0c1a103a9 0x36422a41f387e6)))) (q (q (q (w 0x7ee2c086d481b3 0x72102c5711169 0x15dc3c0401d891a 0x360068a308413) (w 0x58a108c57711e1 0x7400f41638a36 0x7e1548194803b 0x5560de815502ed)) (q (w 0x1aa20bbc2950369 0x7420cac68f143e 0x3ec25341b58016 0x1bea0dec4310482) (w 0x85638582138006 0x4ca0c2c1850d4d 0x2245484133925a 0x886044821e8433))) (q (q (w 0x27ca113c5751371 0x1437e422b8162 0x1432a422d8006 0xc38342378cce) (w 0x4962078124847f 0x8fe38b809d047d 0x53a123c0c505d9 0x4543aa414f822a)) (q (w 0x6ce04481b2849b 0x1c940d981c90c49 0x6ce3338089019e 0x2244312822f016d) (w 0x12e33381b30096 0x1c9409e84610d71 0xc38386f50e7e 0x14b43b540b78e96))))) (q (q (q (q (w 0x1c1c05b85eb14ce 0x129455b40b78006 0xedc09f41b3827a 0x299c10f820304a2) (w 0x6cc2f5804f01f2 0x2dc00187070c8e 0x61c296886a816f 0x2540c3c5eb027f)) (q (w 0x1fd442887948367 0x2f40c380ce849f 0x6ca0c3c725011a 0x2dc02541b3811a) (w 0x2342f587170d3e 0x6cc05d86b9030e 0x8bc05782788097 0xeac1d6811e816f))) (q (q (w 0x1c1c0018716823f 0xeea025c04b030f 0x89208fc3bf023e 0x6ce28b83ab14ae) (w 0x106a128c51f0791 0x6c09c425786d2 0x4243414015802a 0x5c40214047808e)) (q (w 0x295a021c4f109ea 0x1d4c2b3823d0692 0x143c1d583210fb6 0x10540428813077e) (w 0x2664362410987ca 0x15cc14441718176 0x218c4b7425d8492 0x98e0f48249035e)))) (q (q (q (w 0x18dc124857714e2 0x9be2ba87cc84d7 0x258a099c10f0265 0x258a13ec8751542) (w 0x11a13fc3ed07ea 0x7c42b442858492 0xc1a0f8c25b022a 0x434167814b0f32)) (q (w 0x16424a845b10da 0x10b426788df0cae 0xa4e05a806c8523 0xa56218846f097d) (w 0x295a109c0050425 0x4fa14bc753135e 0x7fc08840938126 0xa1c12987fe8223))) (q (q (w 0x19040d588bf045e 0x7fe329813f822a 0x7fc023889f0de9 0x1ba4248819b0dd6) (w 0x1a2c2be85410906 0x4fc39b419b8de2 0x1df423e872d0cc6 0x4fe4c285410a6e)) (q (w 0x1a6c09f85730e95 0xcea09fc19b130a 0x266c12485730886 0x261409f80470e96) (w 0x98c147413f8336 0x240c0cf419b8492 0x7fe130897c833f 0x14131c0030e05)))))) (q (q (q (q (q (w 0x1c4c152c74b050f 0x1072155c13f0e92 0x12c02342ad868e 0xad6116870c855f) (w 0x1c2a15bc18d0e11 0x7bc4c942138426 0x1c9207bc0f702c6 0xc3844163847e)) (q (w 0xaee001868e8573 0x220434780110d3d 0xaec34688690b8e 0xb16124804a8577) (w 0x1ae2164c8690021 0x2cb2165c57d0ade 0xb5c1ea42d987fe 0x2143ee820c85b7))) (q (q (w 0xae615c86f885bb 0x277c11281110451 0x8a60fb84a88223 0x14fc23e84710021) (w 0xb8e29880030df2 0x9ec3d784a11601 0x14342a284d709aa 0x277c59b856b0ada)) (q (w 0x58c171870884f7 0x280421542e38b8e 0x3840b142e587e6 0xb2435440e185c6) (w 0xb2635c81850b8e 0xb22171c0e3111d 0x11a164c53110fe 0x12c3a2873105c6)))) (q (q (q (w 0x14c44cd88810cce 0xb2616485c70576 0xbae05c899903a1 0xbb600180110df5) (w 0x196c524806d0e59 0x171c39882c90576 0x220407082c9016a 0x7dc53f82c880db)) (q (w 0x12c02380e30576 0x12e2e3866700da 0x23432b8073008d 0xaea039c4350022) (w 0x3842e381d90526 0xb24039808d8592 0x12c03685c70576 0x384131871281c3))) (q (q (w 0xb242e382bb00e6 0x1ce0258a4900da 0x2924001808d0e05 0x23438940e18096) (w 0x2360258a4901c2 0x14fc0c9852d1575 0x289c1388047045e 0x195c38981c304b6)) (q (w 0x2924039808d0022 0x171c16485310096 0x21a403684350576 0xe3c1c180268097) (w 0x1b600589fe804f 0x23fc047803114d5 0x1ce2a481568063 0x137c27081f316d5))))) (q (q (q (q (w 0x44428a893c811b 0x504310408f844a 0xfbc1fb81b481c3 0x5060f9842a8223) (w 0x1b920c9c38f0369 0x1104131c6e30006 0x15cc0c342bb847e 0xa42164c1850efa)) (q (w 0x14fa177c1810006 0xafc24483c90a3e 0xbce160876885e3 0x199c17480110cad) (w 0x764274813f086a 0xd642d1851c85eb 0x12f40d7850b0a06 0xbd432d848306a6))) (q (q (w 0xba42be86270cce 0x4b217ac4e9027e 0xc32a853d1176 0x3042bf82f50cc6) (w 0xc4411840c18cae 0x8c64d88046825b 0x194a17bc9c3008d 0x2b7409682bf0052)) (q (w 0x4b6331804b0cba 0x194c3c4851f0a79 0x44409682010052 0xbd4331804b0cba) (w 0x195c2b980c10cb2 0x1b32096c66703b2 0x14f428d851f136e 0x197401486530cce)))) (q (q (q (w 0x279a100c6630096 0xa432983c305fe 0x4b418682010a82 0x195c17a866303b2) (w 0x30432c804b0cba 0x266a060c6670ae6 0x76406086d904a2 0x8dc32b40c18cce)) (q (w 0xa345b68288825b 0x94644d80468403 0xed4060812d0cc9 0x8de0018236825b) (w 0x11a052c2bf0149 0x11144d142898ef6 0xf3428f852d0a7e 0x11c09d80310ef6))) (q (q (w 0x1d1400286fe8277 0xadc0f687c085eb 0xc17dc0050c6a 0x17ec49e86fa85fb) (w 0xbfe22984e908de 0xa9c00a81bb052d 0x12dc2c6804511a2 0x43423382ff0e06)) (q (w 0x144c167834d099a 0xf5416c87851496 0x73c17a800507a2 0x2cdc58782db0006) (w 0x15dc1004015880a 0x5600a82fc8377 0x1c0c54180bf132d 0x18d402381db0aee)))))))) (q (q (q (q (q (q (q (w 0x5411b82fb080a 0x1b0205fc003000a 0x1c0c4cb80af0432 0xbec20280bf002e) (w 0x1431a8015046e 0x15dc07240158006 0x1a3404c8236802f 0x8bc20281cf03b6)) (q (w 0x92402380030c6a 0x3b204cc577000a 0x73c17a81cb0646 0x114c27484050006) (w 0x2cc49d8614817f 0x1a3400a86e308f2 0xc0028635017e 0x18d40dd40bf8132))) (q (q (w 0x260c02340e58006 0x3b405f82b481db 0xad4237850a817f 0x99457c81e30986) (w 0x18d42bb80e504a6 0xb8c10981f30712 0x11c37f80bf056e 0x15dc0cd80030caa)) (q (w 0x1f0c3cd80030c6a 0x15dc1348003056e 0x39605d887a817f 0x18d42bb80bf0132) (w 0x11e446240998006 0x3b612d8313056a 0x28840ddca3d03e5 0x3b415b85750732)))) (q (q (q (w 0xc32a8099030a 0x2642ba81508133 0x1d4c22b87e681db 0xa0c37e815195a2) (w 0x3b415c8405118a 0x264249800304b6 0x3b4032818881db 0x19600186350132)) (q (w 0x2f436287430e2d 0x3d402340998812 0x3d610b804681db 0x11a0e5c21b008d) (w 0x87c02341cf843a 0x226044804683c7 0x11a07cc0f9008d 0x91402342038406))) (q (q (w 0x3ee07d8046842f 0x42a082c105008d 0x2274023410b840e 0x86e44480468433) (w 0x11a10ec859008d 0x2284023421f8fe6 0x92619d8046848b 0x11a14bc8d3008d)) (q (w 0x233402342a79192 0xb6619e80468573 0x279216dc5db008d 0x29ec02342fb840e) (w 0x4f609e804685fb 0x11a17fc999008d 0x904023430795ce 0xc463c880468483))))) (q (q (q (q (w 0x11a06cc0d9008d 0x81c226431d8bb2 0xc8e55d80468643 0x27a192c2070f81) (w 0x3c023409f840e 0xcae10388ce801f 0x11a0f6c1ed008d 0x29ac02341bd837a)) (q (w 0x8861108046865f 0x11a0cdc19b008d 0x584023426b84d6 0x5c60b8804682c3) (w 0x11a12ec25d008d 0xb1402340938126 0xa5614a8046858b 0x11a19bc661008d))) (q (q (w 0xc402342eb85d6 0x11e04680468063 0x1bf2046c2070149 0x156a052c7050096) (w 0x942039c84100e6 0x9fa103c079010a 0x195a128c5791312 0x145c31b82b1120a)) (q (w 0x944372811f0776 0x6041ef827f0686 0x18dc10386f70e1e 0x9f208fc5790dee) (w 0x81e2bc811f1082 0x15e41428a0f00e5 0x1094207896280e7 0x94608f85791082)))) (q (q (q (w 0xaa421c8513120d 0x1cc37286f70426 0x15e42af84b1040e 0x157c12884c5023e) (w 0x1cc0b6811f0af2 0x31c0c086f7023e 0x97c0654073830e 0x10941fe87ba8197)) (q (w 0x283c42081b4823f 0xc386416d8af2 0xe0c0c94207814a 0x21c09b85908327) (w 0x22c195844e826f 0x9461e283cd0a52 0x1ad213ec08b1085 0xacc1ea432b8556))) (q (q (w 0x2bdc17642b39496 0x1bdc46181a90dc6 0xce638284a30caa 0xb54111851511f5) (w 0x502111c1150dc6 0x2ec0618a3d0326 0x15e400a86e300ca 0x2fa032c25b0d4e)) (q (w 0x2fe052841303f6 0x21d40618a3d0369 0x5437180bf0f86 0x29437e84130dee) (w 0x33205fc57904d2 0x72a0a0c18d0562 0xca40d9418d8a42 0x1c5a0d9c3bb077e)))))) (q (q (q (q (q (w 0x1a8c37241fb8ae6 0x9ac38b41c5838a 0x414362433b8e26 0xcfe08081e3067b) (w 0x15dc100817510f5 0xd060c6853c82eb 0x12c38682810d1d 0xee32b803b0382)) (q (w 0x15fc34789830681 0x195c30b803b0d52 0x84011804f02ce 0x86025870d0e12) (w 0x1c343df8a9f0cad 0x1c5a01dc1f70096 0x1c2c1b586570562 0x1a3c2bf86370076))) (q (q (w 0x1f1404a807902c2 0x1a3a01dc4130d52 0x1e40b082390fb6 0x104c01080cf0076) (w 0xee1a586f68043 0x1b12067c2491315 0x642010c7150042 0x14f42a083410a3e)) (q (w 0x165c38a41678202 0x842cc87088323 0x1c2a124c1910e26 0x92437282ef01b2) (w 0xed438a804b0e1a 0x1c241f281910e26 0xf9438440d98042 0xb743be42498042)))) (q (q (q (w 0x16640fb87150dca 0x644389824901b2 0x1c5c35480210e12 0x25404586c481b3) (w 0x2b3a0c8c0530172 0x64430b4249838e 0x133c01087090492 0x1c3438b85970e26)) (q (w 0x1bdc35487150096 0xa44385419181b2 0x6443728495003a 0x36437b85970e26) (w 0x1c54025870d0e2e 0x76a06cc68f003b 0x1c5431b80d90ae6 0x2be413540d98e2e))) (q (q (w 0x36432b804b0e1a 0x15bc4fd41918e2a 0x1c240e4868e8493 0x195c05c86170042) (w 0xa4605d86a901b2 0x12c38684af0d1d 0xac606c86570e2a 0xae416ec25b0d31)) (q (w 0x92406c853d0d1e 0x1c5415887170ade 0x92638980210e12 0xa4437282d90d89) (w 0x20bc12442b98562 0xf9415c80210e12 0x9260108709016a 0x40417b85530275))))) (q (q (q (q (w 0x1c5c12486f70462 0x4ee06c87150562 0x8740d1815d02d5 0x9ac1428171051e) (w 0x36431b857304ba 0x1c5409d86a90522 0x22ec362415d8e2e 0xa4437b87171336)) (q (w 0x68e38a813b0d52 0x15cc14681ab159d 0x12c38684cf0e2e 0x1b940fd8536843b) (w 0x4ec3548291043a 0xdac38580210e12 0x36432b815d010a 0x2be20d1c7150346))) (q (q (w 0x195c0ae81a304a6 0x1c54025870d01b2 0x94c0c840d98d1e 0x15f438b82010d1e) (w 0xa4431b80d90e26 0x36638a813b0d52 0x4ee0cc819d0ffd 0x3c18385550e2d)) (q (w 0x91419786c5058e 0x576080833f067a 0x26fa0c8c5550995 0x1a3c0b081cb03ea) (w 0x5c43544199867a 0xdec19d419d8332 0x1c241f280b3083a 0x3640ae80730dee)))) (q (q (q (w 0x664354819d0c2e 0x6760ad86c48333 0xc2419887d512c5 0x1c34239808d060a) (w 0x6741d981b91306 0xafc17486570c6e 0x113c0c58032811b 0x93434741038206)) (q (w 0x93a0c5c005056a 0x7dc41e81330226 0x36c4ef87450d3e 0x14a408184cb089e) (w 0x14046868e833b 0x1a740d28722811b 0x194404687150e72 0xba409682ab033a))) (q (q (w 0xc3418181e50536 0xc24244848508e6 0x68415f81b90102 0x199425786b6811b) (w 0x195a096c7390d3a 0xc5c09680050316 0xb3c0468095017a 0x122423981e5142e)) (q (w 0x20415f83030612 0x73a040c1a10372 0x204082800f0322 0x79414d8a170206) (w 0xc0c294852d061a 0x6840dc8309090a 0xc0c23982e7057e 0x6840dc82bf0612))))))) (q (q (q (q (q (q (w 0x20619883fa801f 0x202046c3550015 0xecc0d0800f004e 0x4161f08b3e8207) (w 0x1260d081030091 0xc14199835500d9 0x14a415f848d0f06 0x3c0d081b90766)) (q (w 0xbec15e808c8207 0x75a046c529060a 0x1b4088833304a2 0x185a088c3b30a4a) (w 0x188a096c71302ca 0x19943a4873902ca 0xad4096865682cb 0x4441c38165000a))) (q (q (w 0x234244848508e6 0xd9c0dc82bf0092 0x40c1d981a1001e 0x2361b381648093) (w 0x2340ae80050101 0xe1c1aa830508e6 0xcc4178806d070a 0x40c02481070202)) (q (w 0xecc0dc800f004e 0x2bb2007c2bf0342 0x56c0e8402786f6 0xc02036c00f0093) (w 0x16419040818536 0xc6c14f830507f6 0x20419883990536 0x26dc0ad806d090a)))) (q (q (q (w 0xafc0d0800f0432 0x10142678784801f 0x20611b865680db 0x8fc2b883f3138d) (w 0x13c2046c0810cca 0x1eec32e410391ba 0x23432c88450096 0x1994060864d01ce)) (q (w 0x27ac11841078102 0x39c08386630ade 0x199c060864d016a 0x204332808d0cb2) (w 0x12c2b1865c811b 0x2341fe80c10c9a 0x30632580810cca 0x168c1ab83630a01))) (q (q (w 0x23424184bd06a6 0x199406086630ade 0x1e3c008408d8102 0x304331856f011a) (w 0x199c04086650cae 0x1de04280768103 0x2144f085170359 0x20604081d8811b)) (q (w 0x30613b89031639 0x150c28689950ab9 0x4c170882481cf 0x16842e580ef0002) (w 0x26cc1d5830b0b62 0xd1441240018a26 0xc039401385f2 0x3be0018021076a))))) (q (q (q (q (w 0x1e6c2158aa10325 0x15e40dd80c70af2 0x15e45b2410781de 0xe601c803e8223) (w 0x1cc13484130281 0x1d3a01fc0ef0c6a 0x2cf447d85130aca 0xb5401f80810446)) (q (w 0x3bc03986e3017e 0x4b6088803f820e 0x1bec3df8b3d0101 0xce438184cf15c6) (w 0x1bc37180bf05aa 0x15e409680ef01b2 0x57a088c111020e 0x292096c6890096))) (q (q (w 0x27a0a0c0030672 0x148c2928549164e 0x4425e8a41084e 0x8400181f30282) (w 0x1ba04fc111020e 0x27c06384a30122 0x5b204fcb49007e 0x31c2bc855b0a92)) (q (w 0x44407781f3013e 0x47c0f089f482bb 0x75445184c50746 0x31c215851b0e06) (w 0x3bc0f9899b0eea 0x2fc01f806f0af2 0x3bc04f8111020e 0x6d201fc15d0486)))) (q (q (q (w 0x10ac13e8a230636 0x3bc0f9803f05ca 0x44404f81d5018e 0x7b201fc1070af2) (w 0x16ca01fc03f00ea 0x7a03ac9df026e 0x128c067409f81be 0x78c07c811c817f)) (q (w 0x86a067c00305b6 0x3be1548297028e 0x1bc07780cf0ded 0xa2205fc0bf042a) (w 0x2fc1f9855b0a4a 0x15c4067806e817f 0x1d6c26a8000819f 0x284c07388770ad2))) (q (q (w 0xaa419b83df07d2 0x33c37b870f0e26 0x277c0c2821504b6 0x2fc2ba8129007e) (w 0xc8c29682888003 0x1aa2000c00107e6 0x17a05fc03f04b6 0x1ac42e839705fe)) (q (w 0x185c029805f80c2 0x9cc13880b10356 0x8bc35480bd017e 0x401f8007043e) (w 0x14c0ee805e80c3 0x87c10b80050c2a 0x1e94123405f8006 0xb6c123406b8c46)))))) (q (q (q (q (q (w 0x17c03584410c2a 0x273c00180af0162 0x4030803f000e 0x1a9c066809a8003) (w 0xfc03080030002 0x17e04d81848003 0x1d241928ae30e71 0x1104055872f0826)) (q (w 0x18601f8001003a 0x1c0a00ec03f0039 0x81c00e8003025e 0x1bc251806f0096) (w 0x7601f805f00c2 0x401f8a270311 0xcd45014001803a 0x761f9831f0ab6))) (q (q (w 0xbb405288db0e05 0x8400180110282 0x86000808105d2 0x23a02fc5751529) (w 0x1c0c030cb0d0476 0x8ac30a841100be 0x20403282f503e6 0x1840c4405f8006)) (q (w 0xad403282f5007e 0x4040821315ee 0xea2030c0030042 0xa1c1158615018a) (w 0xfc0c4805f00c2 0x84c57b82b500ca 0xc01080010102 0x2a40bb882280bf)))) (q (q (q (w 0x186041823b0466 0xbe4009846b0701 0xaa42ee85910082 0x7f4490801e80d7) (w 0x1ecc4b080d10142 0x277c0db81c100d6 0x104c0ca808300fa 0x624109870f00c2)) (q (w 0x8401f80010102 0x95404f8074803f 0x70c58680a104b2 0x20c030801f11c2) (w 0x20401f818900fa 0x8438780010426 0x96412a8074803f 0x4c400940618dde))) (q (q (w 0x37c03081c3127e 0xeac57889b30872 0x21dc1df8513075a 0x1c3c37b82a9003e) (w 0x62410989df00be 0xfc01080010102 0x1c4c5a886168027 0x7200fc1c30382)) (q (w 0x762ba8091016e 0x29c051832d01ad 0x9ec13b8099160e 0x74389819504b6) (w 0x4c002870f003e 0x84c174841313be 0x8400080810312 0x11c15a4001807e))))) (q (q (q (q (w 0x88c2ba839f0a0e 0x70c13682870ede 0x33400286350356 0x3d2009c03f0006) (w 0x9c4112822f03ea 0xa0406d82b500ca 0x33400280130272 0xad2009c03f0006)) (q (w 0x7dc3b38a9f00ca 0x185200ec003000a 0xba400e80b10026 0xc0668001086a) (w 0xad2009c005007e 0x142c266846f115e 0x18542ba839f0a0e 0x70c0e082870ede))) (q (q (w 0x1400084350356 0x7601f8003019a 0xfc001825b0199 0x8ec08780f2803f) (w 0x1644192859f163a 0x4c15a80450082 0x239c13b82710446 0x104c4ef801d003e)) (q (w 0x14000843505d2 0xfc00180cd05ea 0x3ec11081bc8027 0x9c400ec22f064a) (w 0x14209847500ca 0x8601f8003019a 0x2904449800d03e5 0x21c4381400d8aea)))) (q (q (q (w 0xb54138822f001a 0x4c0408021056a 0xc06682e90002 0x33412d8005007e) (w 0x55a010c03f0006 0xac01280c300c6 0x3ec12081bd0ffa 0x1c0c0e38615064a)) (q (w 0x104c218847501ee 0xc06680050c6a 0xad2015c1ab007e 0x9b4174802b0192) (w 0x400980810042 0xae01f8003019a 0x3ec12080250299 0xad423a8325037a))) (q (q (w 0xac2ba8703022e 0x104c01081ab04da 0x4c040800505d2 0xfc00180cd0002) (w 0x19400e82728043 0x334002841308ea 0x1c0a00ec03f0006 0x9cc117800d022e)) (q (w 0x8400e82b5003e 0x1406680130102 0xc00082e9007e 0x14c02a8010801b) (w 0x185400186168027 0x7e29a80d8803b 0x1a3a010c1e11511 0xf744b14025807e))))))))) (q (q (q (q (q (q (q (q (w 0x15d44c98549064e 0x234271821e8057 0xe2413c81ab0a0e 0x94354863704fe) (w 0xac1178575097a 0x87a022c0910dee 0x2c430b817d00ee 0xf7c1fa827f0712)) (q (w 0x11404886f70056 0x8bc01286a90c6e 0x2340cc402b817a 0x1bdc2ba80250d52) (w 0xae25e802b044e 0xac37280010d1d 0x11413f8b22808b 0x1162ba8045147a))) (q (q (w 0x40404a80930d89 0x18c40e28080808f 0xf9437b8101027a 0xdec059841d07be) (w 0x18dc06d81710c2e 0x1c5c13587130826 0x17c0b081e280bf 0x1ca02fc717050a)) (q (w 0x17c38487c5008e 0x202023c26901b2 0x3ec040405f829a 0x18e41980e080c3) (w 0x202032c5770335 0x8c0e8406b8f7a 0x8e0f180bb012a 0x8c0698065055d)))) (q (q (q (w 0x8e16280bb03c6 0x11a032c2d903a1 0x8e01182db0006 0x362023c0290d29) (w 0x1de29a80758006 0x94c0d5822f0da5 0x20457c8641117e 0x147c024407d8046)) (q (w 0x3c398807d06a2 0x15f43a580290dea 0x12c39d853501b2 0x20e34f818702c6) (w 0x3c3be807d0e61 0x20c34f804b0e76 0x8bc072407d830e 0x120c0408731117e))) (q (q (w 0x1bd4014874b1456 0x20c2a0869f00fa 0x19c011873b02c6 0x1f629a80d90096) (w 0x1c8408a840510cd 0x364025813f0e6e 0x22bc37340838a6a 0x120c04184cf034a)) (q (w 0x20429a80d90022 0x27403e85730a82 0x84034861c811b 0x1b84125824304ca) (w 0x1bac20283750176 0x120c041808d0e36 0x12c03380810022 0x146c04e853501b2))))) (q (q (q (q (w 0x1f42b985411336 0x12c03381da8043 0x1a42034c07d0ae6 0x120c345869b008e) (w 0x12c03480110042 0x150404e853501b2 0x122008c07d0ae6 0x444cd851f130a)) (q (w 0x146c43c401180fa 0x266c37d80810043 0xa437185370592 0x15cc06c802304d2) (w 0xfc37c8535014a 0x1dc008807d0d1a 0x76c57b80808093 0x1c0c174851d0df6))) (q (q (w 0x2943468049027e 0x36403e85730022 0x1dc02580670a6a 0x1a4c007868a8023) (w 0x19e0a480808093 0x9ba034c133049d 0x60203ec399090a 0xa62041c68f000a)) (q (w 0x23e08d808d8c6e 0x4436e80050bd5 0xa64003808f011a 0x4409086dc811b) (w 0x1b12003c0070bd6 0x17ac00886dd000a 0x20425785ee811f 0x14344812d0b2e)))) (q (q (q (w 0xc6c18a81d10d8a 0x17a42f58007061e 0xa740468219011e 0x124c040408d800e) (w 0x24600182f4811f 0x2b2049c2b5040d 0x124404040998096 0x2760ef80808137)) (q (w 0x20204fc0ed0101 0x7a404040a183ce 0x2b624580808153 0x202057c4950101) (w 0x11d404040b1890e 0x2fe2468080816f 0x202061c47b0101 0x74c04040c58902))) (q (q (w 0x14e02980808193 0x20202bc0570101 0x13c040405980b2 0x33e07c8080809f) (w 0x202068c1230101 0x51404040d381fa 0x2060a5808081af 0x23418a831b02ad)) (q (w 0x1a9a046c007061e 0x37e35686a5001e 0x50a070c00d056d 0x12c39940e58362) (w 0x4435740ed8e82 0x2c04640ef8096 0x1a54446868a8017 0x13c3c540f38d1e)))))) (q (q (q (q (q (w 0x20e041869e81eb 0x1b8a07bc2b50e75 0x34c41f40f9800a 0x14fa069c0b70862) (w 0x26c2a040fb815e 0xbf2083c56f01fb 0x33c0f1410f80c2 0x16c38d40898112)) (q (w 0x41c392405b8096 0x1aaa02dc05b0e42 0x44634880111422 0x180202dc05b0e31) (w 0x14fc28f83c9058e 0x44403c805b015a 0x43e056810e8223 0x1be202dc11100b6))) (q (q (w 0x16e02d81118006 0x45602f851900cd 0x44204ec09d00bd 0x2bc02c804b05e6) (w 0x12c08a411b80b6 0x44208ec0af00b2 0xb32088c05b001e 0x47e05780590096)) (q (w 0xc8c14485530e49 0x5e409380808243 0x1484090810b02b2 0x44408f853f0a3e) (w 0x2bc2a080590096 0x16e02d811b023a 0x44355804b05bd 0xadc392405b80b6)))) (q (q (q (w 0x1e52085c05b0e46 0x73200cc01b0032 0x21c4078135007a 0x8f411a824f00f6) (w 0x22fc0718a9b0266 0x1a00dc1f714aa 0xf942c740078012 0x7ba004c0e3010a)) (q (w 0x12f44ac87a70412 0x1a3201ec1af08de 0x114203dc6a7007e 0x2a043c0b100c2) (w 0x69c212838907d6 0x2a088c0c7144a 0x4440d381250822 0x43441e400b818e))) (q (q (w 0x4460858708818f 0x208dc8190615 0x1e5c468402b8056 0x27c04e40198032) (w 0xde05a8036813b 0x17a032c0bd00c9 0x5ea02bc0a100ae 0x277c1f2883b055a)) (q (w 0x344040409f9216 0x106a064c0c30192 0x54c0bd836d0806 0x1a201bc0b5006e) (w 0x22c046406983ee 0x23c02c81ea823b 0x4864b58996823f 0x48e00380bb02e9))))) (q (q (q (q (w 0x49e130813b0ad9 0x1a72094c0af0a81 0x2a2c0cf403f807e 0x352096c261032e) (w 0xfc3a640d58232 0x466003816a807f 0x87a097c00704c9 0x1c1084133800e)) (q (w 0x4de0038630826b 0xa9a09cc007035d 0x1c01e413d800e 0x1ebc15183be800f) (w 0x101c11a823d010a 0x22fc397403d8802 0x1ce405b82b28283 0x2c520a1c7150052))) (q (q (w 0x12842898ac701d6 0xf445878b3709ae 0x1cbc3c28a4b165e 0x1b6c16882d70286) (w 0x1c5401484050e82 0x10141ea86f30e92 0x1fd2075c69d0e2a 0xb5c1128b0f0196)) (q (w 0x1d0438a840503ee 0x1bcc20283d50db6 0x32e34e80eb0e2a 0x2ec04a808b0db9) (w 0x1bc06580590117 0x3c0a040eb8d6e 0x1a74075806f0196 0x3ae09186b68197)))) (q (q (q (w 0x1b72065c74d0196 0x106a028c08b00a2 0x22e1ba8405014e 0x5c09a812f1595) (w 0x1d2404580ca802f 0x1d2454186f30e2a 0x1d32045c7150de6 0x1ada045c08b01d6)) (q (w 0x2734037808b00a2 0x47404a40518d3a 0xfe01f86b68117 0xe8a04ac0510e46) (w 0x10ac4208a2306be 0x2f4092874d07e6 0x1ce2065c0510e46 0x32c2c18325022e))) (q (q (w 0x1d2437980030e0a 0x96c02882690e2a 0x28f401a86888197 0x4da01ac0bd024a) (w 0xd42c183f312da 0x14439182690472 0x3ae0018704806b 0x25438a80cb006a)) (q (w 0x2ac3a640358d3a 0x3ac0288723006a 0x214410740358e2a 0xa430940518416) (w 0x185c310861d0c32 0x101405c8097012b 0x3640858011009a 0x25204bc0350096))))))) (q (q (q (q (q (q (w 0x25c37880b9104e 0x42c0088405009a 0x25606c80350096 0xa404bc9cd0d29) (w 0x32e06c80350096 0x1c0c07f80630835 0x12c202804d0196 0x36400180350022)) (q (w 0x1e413a802c80c7 0x2d411c8a1104b6 0x2d403186f10d16 0x12c06c8011009a) (w 0x25406c810b006a 0x2e4029808a805b 0xd44e680ee80c7 0x183204ac06d00f3))) (q (q (w 0x1a1c519882700c6 0xc04a868d0022 0x18e06c8035080a 0x18c19589cd0d35) (w 0x1ae2016c02d05d2 0x3c39840638022 0x32e25d80e4812b 0x442072c0110d4d)) (q (w 0x110403d402d805a 0x104c0b1801f0006 0x1ad207fc02d006a 0x110404941178022) (w 0x2b42a041258096 0x15c422081810002 0x4960928034825f 0x49422084af0301)))) (q (q (q (w 0x104c01a8163025e 0x1b8a092c0ff005a 0x104c0b180030882 0x3640168125006a) (w 0xd42b88128824b 0x6042578092825f 0x58c025812f0882 0x3fc01a802d0826)) (q (w 0x134355402d824a 0x2b400086e2809b 0x1a342b885410252 0x49600886a481ff) (w 0x150401682cb0069 0x26e01a802d0136 0x3f601a80fd0059 0xd42b789cd0d3d))) (q (q (w 0x26e04d80fd005a 0x101401a849f01dd 0xd4008868701b2 0x12c04b80118136) (w 0x12c0794097806a 0x10143f682e9006a 0x4404d809701b2 0x1bf43f6868c8023)) (q (w 0x25437a40978096 0x123c0108538812b 0x3bc165806301be 0xb4274813f024a) (w 0x12bc04d4021806a 0x4404d802100f2 0x147c0ad85ee8043 0x44010868b0a76))))) (q (q (q (q (w 0x8434f8035005a 0x1bf4257868c8043 0x8435380350096 0xd4008813f0136) (w 0x58a008c02d09d2 0x44401a802d0156 0xce40b140218022 0x44401086fd0d1a)) (q (w 0xb401a804b0022 0x482008c0d90006 0xcb44b540219262 0x8405380a30c3e) (w 0x7dc09d812c8043 0x277c0108b1e805b 0x7dc10780f10043 0x662d7859d0032))) (q (q (w 0x1eba012c0250d51 0x1ec38340358196 0x96012871680c7 0x174a03cc0cd0d71) (w 0x24c4474896b04ae 0x1f6c0b9879480f7 0x28e05a807a8137 0x29e0fc82350419)) (q (w 0x1be2012c0250e11 0x24438740ab80c6 0xc00280628123 0x1b92065c2b7004a) (w 0x1cc35440cd81f2 0x444022871680e7 0x2e2c0800a81bf 0x1a3a06fc0df0e25)))) (q (q (q (w 0x1a7a078c025144e 0x3ce00880f1000a 0x3e60788325030d 0x17aa079ca2701e5) (w 0x1435c80f581ea 0x3cc078810b0022 0x20c00840f181f2 0x4407880f681e7)) (q (w 0x3cc22989cd01e3 0x14c050805e81e7 0x28406380d681f3 0x1435c405380a6) (w 0x93a063c0110143 0x3e446280db04c2 0x248c0fb8ab113be 0x35e22980f1080a))) (q (q (w 0xd3c54180e90209 0x49c398874b049e 0x189406b80b70186 0x7dc55889df00fe) (w 0x3c42028b371246 0x164045407f88a6 0x31c05d807f0dea 0x1a7c008800501e6)) (q (w 0x1aa203fc011000a 0x1c5a063c07f01e6 0x3ce03f80c70246 0x14c58a80390c2d) (w 0x843fa80db01d2 0x1d9c069825f0e16 0xb438786c5107a 0x1fc22980f106ea)))))) (q (q (q (q (q (w 0x1fc3728713018e 0x2ec045402181e6 0x31c01080590073 0x612010c07f0d1e) (w 0x1fe0108053944e 0x8403f8123030d 0x5a41f2803c8117 0xdd401689df0212)) (q (w 0x24400a86f70e26 0x1fc045818704c6 0x44010845301e2 0x8bc12986d2802b) (w 0x36c08687f50ffe 0xb6054805f0102 0x101406b8a770039 0x164062802d0556))) (q (q (w 0xba403f845301e2 0x7201ec021002a 0x83c01380db00ae 0xaac0fb808507ca) (w 0x3c402c80c5005a 0x54174807f08a6 0x20c010803d0dee 0x289c35c40158022)) (q (w 0x7600880050106 0x1bd448480f50221 0x1400a801d01ee 0xe400e40218022) (w 0x1aa200ec02100b2 0x1ea010c01d144e 0x2c442d980430166 0x277c267837500e2)))) (q (q (q (w 0x1c4a013c1f703fe 0x9a401280270246 0x1c3438786e50042 0x8600e8717002a) (w 0x16451380390d51 0x44041801d0042 0x860a88282803b 0x7400880530105)) (q (w 0x48c0368702804f 0x61c07b80030156 0x54008802704d2 0x7401d8027803a) (w 0x62016c0110106 0x2140b480711622 0x48c38984cf06ea 0x614012870f0dee))) (q (q (w 0x1c340fb81ff030e 0x9c01686e5002a 0x144c06a4019803a 0x4242c4809b080e) (w 0x1c4c2678071010a 0x1c3c37b89df0246 0x61c0c280150e1a 0x74013802d004a)) (q (w 0x44041801905d2 0x6cc2b28102802b 0x101c20087670b6a 0x4241f2809b014e) (w 0x5459c89df010a 0x7640d81688033 0x8a2013c0790021 0x9a016c25b0472))))) (q (q (q (q (w 0x4404183b5144e 0xe61338014804f 0x17e40df8af91251 0x16ac1ef82530a86) (w 0x8d400b828b1126 0x2ce405d822f047a 0x5e09c8577002a 0x36c49b898301ed)) (q (w 0x3c37280170fea 0x277c389801b0426 0x9a401c87170122 0x20f200bc011002a) (w 0x84c07180510226 0x4400a89df001e 0x4c4127401b83ee 0xd419488d10082))) (q (q (w 0x2b3c0c78b110942 0x97c20384010aca 0x1b941ba87670306 0xe438b80170036) (w 0x24400a89df1672 0x9c00880830022 0x3741a7812a802f 0x1d2c1718069012a)) (q (w 0x44404889df0016 0x9a401289050196 0x5c008801503ee 0x2e0088083004e) (w 0x3dc57c82530039 0x2ec2bb8139000e 0x4400a8a27030a 0x84a003c6f7030e)))) (q (q (q (w 0x1bdc38980070012 0x61c0088181002a 0x4440c080390016 0xc9406f40078016) (w 0x61c06584af0126 0x1c2098181002a 0x602003c0110016 0x1c3c08880070032)) (q (w 0x44401c800b0dee 0x1ca003c00b0302 0x2c0c08007144e 0xb405540098022) (w 0x240018413002a 0x1e0058181000e 0x27da004c1050831 0x1c03080b1048a))) (q (q (w 0xabc00281988017 0x1ac3794011800e 0x5e003810e802b 0x133405b80d10eb1) (w 0xa412d856d0e72 0x660038133080a 0x6439183f30511 0x5400b87490d3a)) (q (w 0xcbc0e581e3031a 0x3c08080610016 0x15bc0b3400b800e 0x8ec11989d0802b) (w 0x1a2408c83e707c2 0x15242a5841904e6 0x2d425582dd0aba 0x1ce414a85f30586)))))))) (q (q (q (q (q (q (w 0x96c25e840513be 0x1c00587ed01da 0x560038014802f 0x3c00a80170d39) (w 0x1ce404c8800802f 0x1bcc3a481c30052 0x6600b800b001e 0x1cdc3fb82eb0c39)) (q (w 0x6e003825b0fda 0x6c02480470d35 0x10d400b80190096 0x4f2005c0d90016) (w 0x2c08883f304fa 0xa402d400b800e 0xb4c10280ef022e 0x36400586b70d4a))) (q (q (w 0x8c157800f0022 0x259a005c0070202 0x662007c007042e 0xbc0464011800e) (w 0x12f44fb8087048a 0x5e00380b100c2 0x66046804f0229 0x5e0038017055d)) (q (w 0x22403380d10265 0x1c0468019009e 0xf9c119811a8033 0x107456782730802) (w 0x96c05a856d02de 0x1c0c346889706ea 0x764ef86ff0dc6 0x1eca012c007055d)))) (q (q (q (w 0x1b94013c0b50146 0xbe0e18800805b 0x96c18988c50459 0x61c3f6822d08de) (w 0x5c00581810016 0x2fc00e40358022 0x61c0018019016e 0x7600380610016)) (q (w 0x96c0c3802f050d 0xd400e817f0016 0x2c075800b0022 0x8c0c2401d8022) (w 0x7600e80070016 0x7c2a0800314bd 0x1502017c0ad0016 0x2c244807514be))) (q (q (w 0x2c28e40358a6a 0x1cf401386f08073 0xabc4ef8039022e 0x1c00e8035005e) (w 0x2c157803514f2 0x7a013c007003a 0x14d400580a50c56 0x74013800b01ca)) (q (w 0x60200ec01d00ee 0x7600e80278016 0x1f437180e10055 0x5c0f884cd055e) (w 0x8c353801d0df2 0x98a00bc0070016 0x138403e8045001a 0xabc2ba800f0232))))) (q (q (q (q (w 0x1bf400382950016 0x1be40d48705002e 0x3600e800b0e06 0xa22007c0070405) (w 0x1c3d24017800e 0xbe00381328057 0xb4a01ac00705b1 0x1c1884039800e)) (q (w 0xf6003831c8077 0xbaa020c0070645 0x1c0184043800e 0x11600380608063) (w 0x33a011c0070045 0x1c04e4049800e 0x1460038064809f 0x42003c007039d))) (q (q (w 0x3600680538006 0x44201ac0350119 0x340134057803a 0x16e15d86f2801b) (w 0x1b8a02fc1630e99 0x13a4029800b00a2 0x61a028c057001a 0x14400e800b01c2)) (q (w 0x46005806f0022 0x44056803d0a7d 0x144174800b008a 0x18c0a78092803b) (w 0x7c02581870006 0x3402b801d0022 0x2f401a400b8016 0x2e0058026801b)))) (q (q (q (w 0x2d405180c1146d 0xb04046401184b6 0x15423c839d0612 0x1c340e48617005a) (w 0xb04019401d8626 0x2e4046805d0092 0x23c08f8035009e 0x1b9200fc11d00b2)) (q (w 0x1c3c00f80278022 0x1bdc389870f003a 0x1c2435489df0d1e 0x2e401a8026803b) (w 0x96c3fb86170e1e 0x1c2400e89df0d1e 0x11ac0aa401d8d52 0x20ec20e8277080e))) (q (q (w 0x2d44e580110466 0x27c12d87cb07ca 0x1c3c38586c3016a 0x74354825b0f96) (w 0x8c347800b0e12 0x7c446d86ac8023 0x23200ec00b099e 0xc64379402795ca)) (q (w 0x1435b825b003e 0x8200fc011080a 0x44202818504b6 0x1d2200fc025003e) (w 0x7e008801f054a 0xbc08c800f0081 0x3e06180c9009e 0x16431189870de5)))))) (q (q (q (q (q (w 0x1ce405a800f0026 0x7c20280050d6e 0x2312007c00b0022 0x61437e825b0186) (w 0x9400f800f0022 0x1d22007c0110006 0x44012800f050e 0x4e041869c801f)) (q (w 0x154c00b400f801e 0x2bc2a0851f0076 0xc4046401781f6 0x41c35a80b5133a) (w 0x440078405004a 0x61c0838702803f 0x3e0078077003e 0x136c26c823b0011))) (q (q (w 0x96c0f889410fb2 0x36c0034009816a 0x12c41e2843b0a5a 0x1434073855d0542) (w 0x8bc13940078a86 0x1e3405a825b000e 0xac39784050956 0x2c00880050006)) (q (w 0x9400286b70d3a 0x28435b40078022 0x1bfc35f867c803f 0x3c00180070d4e) (w 0x2434d40078022 0x1014517873d0e6e 0x1a6a004c9df0096 0x2402580150036)))) (q (q (q (w 0x1c0078011004a 0x1ad401c86b88013 0x260038009002b 0x1c0048077012d) (w 0x1c00a8011001e 0x12436e40078046 0x18ac39c80c50032 0x14003801f0de6)) (q (w 0x2d44cb8011004a 0x4400f8007080a 0x1c008801f0526 0x1a9c37f8036800b) (w 0xc00389df000a 0x5a002c0130022 0x12c3758009823a 0xa4c00e86ae801f))) (q (q (w 0x2402186128027 0x1014014882709d2 0x3a00ac0070022 0x101400a80b5132e) (w 0x132007c0070022 0x44012800f0012 0x14025800709d2 0x12c0098006801f)) (q (w 0x1a2a007c00f000a 0x2602580470012 0x1eb41bd80430c19 0x12c34386950386) (w 0x3c012800909d2 0x2600280070022 0x1dc052862b0d4d 0x4400380050a6a))))) (q (q (q (w 0x1403b868d0012 0x1608880230012 0x1e07080350199 0x2600580010dc9) (w 0x12007c3f3004d 0x24002400d801a 0x263478025001a 0x3634683130149)) (q (w 0x9405e8003000d 0x20c00480050826 0x4007805a800f 0x2c00280070d3a) (w 0x14003841300be 0x4220805e8003 0x600280070826 0xc02f80ff0e09))) (q (w 0x1c00480050826 0xc006400b8002 0x1c00480010016 0xfc22080aa8003) (w 0x14209800300be 0x80070012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h75 h76 h79 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2692896 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1256,(R u63 Z2385 63),Z3854⟩,⟨(R u14 Z476 14),Z1647,Z2683,Z4046⟩,⟨Z927,(R Z1865 u108 108),Z2906,Z4119⟩,⟨(R u85 Z1107 85),Z2035,Z3310,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1352,(R Z2482 u108 108),Z3914⟩,⟨(R u14 Z684 14),Z1712,(R u37 (R u21 Z2710 21) 37),Z4065⟩,⟨Z962,(R u37 Z1906 37),(R u121 Z2938 121),Z4137⟩,⟨(R u85 Z1156 85),Z2058,Z3496,(R u85 Z1156 85)⟩⟩,⟨⟨Z151,Z1527,Z2579,Z4008⟩,⟨(R u79 Z813 79),Z1753,Z2793,Z4082⟩,⟨Z1027,Z1957,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4156⟩,⟨Z1199,Z2152,Z3613,Z1199⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1571 63),Z2630,Z4029⟩,⟨Z897,Z1791,Z2839,(R Z4100 u62 62)⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),(R u63 Z3225 63),(R u85 Z1065 85)⟩,⟨Z1222,(R u14 Z2333 14),Z3690,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1305,(R u63 Z2394 63),Z3900⟩,⟨(R u76 Z499 76),(R Z1655 u92 92),Z2687,(R Z4052 u91 91)⟩,⟨Z932,(R Z1870 u108 108),Z2910,(R Z4124 u107 107)⟩,⟨(R u85 Z1111 85),Z2045,Z3318,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R Z2486 u108 108),Z3984⟩,⟨(R u14 Z690 14),Z1726,(R u101 (R u85 Z2736 85) 101),(R Z4069 u107 107)⟩,⟨Z989,(R u37 Z1911 37),(R u121 Z2942 121),Z4142⟩,⟨Z1180,(R u57 Z2067 57),Z3506,Z1180⟩⟩,⟨⟨(R Z163 u12 12),Z1539,(R Z2588 u122 122),Z4017⟩,⟨Z823,Z1760,Z2802,Z4086⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),(R u121 Z3137 121),Z4162⟩,⟨Z1203,(R (R Z2167 u108 108) u122 122),Z3641,Z1203⟩⟩,⟨⟨Z371,Z1606,Z2644,(R Z4034 u91 91)⟩,⟨Z901,Z1818,Z2859,Z4106⟩,⟨(R u85 Z1073 85),Z2016,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1073 85)⟩,⟨Z1226,(R u14 Z2347 14),Z3767,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3905⟩,⟨(R u76 (R u75 Z592 75) 76),(R u37 (R u1 Z1666 1) 37),Z2691,(R Z4056 u91 91)⟩,⟨Z943,(R u101 Z1891 101),(R u57 Z2925 57),(R Z4128 u107 107)⟩,⟨(R u21 Z1131 21),Z2049,Z3325,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1501,(R u121 Z2516 121),Z3992⟩,⟨(R u14 Z791 14),Z1730,Z2753,Z4073⟩,⟨Z1001,(R u101 Z1933 101),(R u121 Z3027 121),(R Z4146 u62 62)⟩,⟨Z1189,(R u57 Z2080 57),Z3522,Z1189⟩⟩,⟨⟨(R u76 Z182 76),(R Z1550 u78 78),(R Z2593 u122 122),Z4021⟩,⟨(R u21 (R u1 Z849 1) 21),Z1770,Z2812,Z4090⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),Z3199,(R u21 Z1046 21)⟩,⟨Z1214,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3651,Z1214⟩⟩,⟨⟨Z403,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2675,Z4038⟩,⟨Z906,Z1831,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4110⟩,⟨(R u21 Z1080 21),Z2023,Z3302,(R u21 Z1080 21)⟩,⟨Z1231,Z2366,Z3810,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1337 u92 92) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u14 Z672 14),(R u101 (R u65 Z1692 65) 101),Z2697,(R Z4060 u91 91)⟩,⟨Z954,(R u101 Z1896 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨(R u21 Z1142 21),Z2054,Z3488,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1512 14),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4000⟩,⟨(R u79 (R u76 Z808 76) 79),Z1737,(R Z2777 u62 62),(R Z4077 u62 62)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R Z3099 u108 108) u122 122),Z4151⟩,⟨Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3551,Z1194⟩⟩,⟨⟨(R u76 Z187 76),Z1558,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u63 Z2823 63),Z4096⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R Z3206 u122 122),(R u85 Z1060 85)⟩,⟨Z1218,(R u37 Z2287 37),Z3666,Z1218⟩⟩,⟨⟨Z459,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2679,Z4042⟩,⟨Z923,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2887,Z4115⟩,⟨(R u85 Z1103 85),Z2030,Z3306,(R u85 Z1103 85)⟩,⟨(R u57 Z1242 57),(R Z2377 u78 78),Z3820,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1268 121),Z2387,Z3866⟩,⟨(R u14 Z477 14),Z1652,Z2684,Z4047⟩,⟨Z928,(R Z1866 u108 108),Z2907,Z4120⟩,⟨(R u85 Z1108 85),Z2042,(R Z3312 u127 127),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2483 u108 108),Z3915⟩,⟨(R u14 Z685 14),Z1723,(R u37 (R u21 Z2716 21) 37),Z4066⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2939 121),Z4138⟩,⟨(R u85 Z1157 85),Z2060,Z3500,(R u85 Z1157 85)⟩⟩,⟨⟨Z153,Z1530,Z2580,Z4010⟩,⟨(R u76 Z820 76),Z1755,Z2794,(R Z4083 u107 107)⟩,⟨Z1031,Z1958,Z3105,Z4157⟩,⟨Z1200,Z2161,Z3632,Z1200⟩⟩,⟨⟨(R u79 Z335 79),(R Z1574 u15 15),Z2641,Z4030⟩,⟨Z898,Z1797,Z2842,Z4103⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u63 Z3227 63),(R u85 Z1066 85)⟩,⟨Z1223,(R u14 Z2336 14),Z3694,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2399 63),Z3901⟩,⟨(R u76 Z500 76),Z1656,Z2688,(R Z4053 u91 91)⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2911,(R Z4125 u107 107)⟩,⟨(R u85 Z1112 85),Z2046,Z3319,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1449 21),(R Z2487 u108 108),(R Z3985 u91 91)⟩,⟨(R u79 (R u75 Z769 75) 79),Z1727,(R u101 (R u85 Z2742 85) 101),Z4070⟩,⟨Z990,(R u37 Z1913 37),(R u121 Z2943 121),Z4143⟩,⟨Z1182,(R u57 Z2070 57),Z3517,Z1182⟩⟩,⟨⟨(R u76 Z178 76),Z1541,(R Z2589 u122 122),(R Z4018 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,Z2803,Z4087⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),(R u121 Z3138 121),(R Z4163 u62 62)⟩,⟨Z1205,(R Z2168 u122 122),Z3644,Z1205⟩⟩,⟨⟨Z400,Z1609,Z2645,Z4035⟩,⟨Z902,Z1819,Z2862,Z4107⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2017,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1227,Z2356,Z3769,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1320,Z2435,Z3906⟩,⟨(R u76 (R u75 Z596 75) 76),(R u37 (R u1 Z1672 1) 37),Z2692,(R Z4057 u91 91)⟩,⟨Z944,(R u101 Z1892 101),(R u57 Z2926 57),(R Z4129 u107 107)⟩,⟨(R u21 Z1133 21),Z2050,Z3327,(R u21 Z1133 21)⟩⟩,⟨⟨Z87,(R u14 Z1503 14),Z2537,Z3994⟩,⟨(R u14 Z792 14),Z1732,Z2765,Z4074⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R (R (R Z3050 u91 91) u107 107) u127 127),Z4148⟩,⟨Z1190,(R u121 Z2096 121),Z3524,Z1190⟩⟩,⟨⟨(R u76 Z184 76),Z1553,Z2594,Z4022⟩,⟨(R u85 (R u65 Z862 65) 85),Z1771,Z2813,Z4092⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),Z3200,(R u21 Z1050 21)⟩,⟨Z1215,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3661,Z1215⟩⟩,⟨⟨Z404,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2676,Z4039⟩,⟨Z908,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4111⟩,⟨(R u21 Z1081 21),Z2025,Z3303,(R u21 Z1081 21)⟩,⟨Z1232,Z2367,Z3813,Z1232⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1338 u92 92) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u14 Z674 14),(R u101 (R u65 Z1698 65) 101),Z2698,(R Z4061 u91 91)⟩,⟨Z956,(R u101 Z1898 101),(R u121 Z2935 121),Z4134⟩,⟨(R u21 Z1143 21),Z2055,Z3489,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R u14 Z1514 14),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4002⟩,⟨(R u79 (R u76 Z809 76) 79),Z1749,(R Z2778 u62 62),Z4079⟩,⟨Z1016,(R u101 Z1939 101),(R (R Z3100 u92 92) u122 122),(R Z4152 u62 62)⟩,⟨Z1195,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3560,Z1195⟩⟩,⟨⟨Z289,(R u63 Z1560 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026⟩,⟨Z883,Z1785,(R u63 Z2824 63),Z4097⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),(R Z3207 u122 122),(R u85 Z1061 85)⟩,⟨Z1219,(R Z2299 u173 173),Z3668,Z1219⟩⟩,⟨⟨(R u14 Z465 14),Z1634,Z2680,Z4043⟩,⟨Z924,Z1847,Z2896,Z4116⟩,⟨(R u85 Z1104 85),Z2031,Z3307,(R u85 Z1104 85)⟩,⟨(R u57 Z1245 57),(R Z2379 u78 78),Z3821,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1282 u73 73) u91 91),(R u63 Z2388 63),Z3868⟩,⟨(R u14 Z478 14),(R Z1653 u92 92),Z2685,(R Z4048 u62 62)⟩,⟨Z929,(R Z1868 u108 108),Z2908,Z4121⟩,⟨(R u85 Z1109 85),Z2043,(R Z3315 u127 127),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2484 u108 108),(R Z3916 u62 62)⟩,⟨(R u14 Z686 14),Z1724,(R u37 (R u21 Z2719 21) 37),Z4067⟩,⟨(R (R Z983 u67 67) u91 91),(R u37 Z1908 37),(R u121 Z2940 121),(R Z4139 u62 62)⟩,⟨(R u85 Z1168 85),Z2061,Z3501,(R u85 Z1168 85)⟩⟩,⟨⟨Z157,Z1533,Z2583,Z4012⟩,⟨(R u76 Z821 76),Z1756,Z2796,(R Z4084 u107 107)⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63),(R Z4158 u62 62)⟩,⟨Z1201,(R (R Z2164 u108 108) u122 122),Z3635,Z1201⟩⟩,⟨⟨Z336,(R u79 Z1582 79),Z2642,Z4031⟩,⟨Z899,(R (R Z1813 u67 67) u107 107),(R Z2856 u127 127),(R Z4104 u107 107)⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),(R u63 Z3231 63),(R u85 Z1068 85)⟩,⟨Z1224,(R u14 Z2342 14),Z3752,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2404 u15 15),(R Z3902 u91 91)⟩,⟨(R u76 Z501 76),(R Z1657 u92 92),Z2689,(R Z4054 u91 91)⟩,⟨Z936,(R u101 Z1889 101),(R u57 Z2923 57),(R Z4126 u107 107)⟩,⟨Z1129,Z2047,Z3321,Z1129⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1458 21),(R u57 Z2490 57),(R Z3986 u91 91)⟩,⟨(R u79 Z774 79),Z1728,(R u101 (R u85 Z2745 85) 101),Z4071⟩,⟨Z992,(R Z1931 u166 166),(R u121 Z2944 121),Z4144⟩,⟨Z1187,(R u57 Z2074 57),Z3519,Z1187⟩⟩,⟨⟨Z180,Z1544,(R Z2591 u122 122),Z4019⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,Z2806,Z4088⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z3193,(R Z4165 u62 62)⟩,⟨Z1206,(R (R Z2169 u108 108) u122 122),Z3645,Z1206⟩⟩,⟨⟨Z401,Z1614,Z2646,Z4036⟩,⟨Z903,Z1822,Z2869,Z4108⟩,⟨Z1076,Z2019,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z1076⟩,⟨Z1228,Z2358,Z3773,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1331,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3907⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),Z2693,(R Z4058 u91 91)⟩,⟨Z945,(R u101 Z1894 101),(R u57 Z2927 57),(R Z4130 u107 107)⟩,⟨(R u21 Z1140 21),Z2051,Z3328,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1506 14),Z2541,Z3996⟩,⟨(R u14 Z793 14),Z1734,Z2766,Z4075⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z3052,Z4149⟩,⟨Z1191,Z2117,Z3525,Z1191⟩⟩,⟨⟨(R u76 Z185 76),Z1554,Z2610,Z4023⟩,⟨(R u85 (R u65 Z868 65) 85),Z1773,(R u63 Z2814 63),Z4094⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),Z3204,(R u21 Z1052 21)⟩,⟨Z1216,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3663,Z1216⟩⟩,⟨⟨Z405,(R (R Z1630 u64 64) u160 160),Z2677,(R Z4040 u107 107)⟩,⟨Z920,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4112 u62 62)⟩,⟨(R u21 Z1083 21),Z2028,Z3304,(R u21 Z1083 21)⟩,⟨Z1235,Z2369,Z3816,Z1235⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z1339 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u14 Z681 14),(R u101 (R u65 Z1703 65) 101),Z2699,(R Z4062 u91 91)⟩,⟨Z957,(R u101 Z1901 101),(R u121 Z2936 121),Z4135⟩,⟨(R u21 Z1144 21),Z2056,Z3491,(R u21 Z1144 21)⟩⟩,⟨⟨Z147,(R u14 Z1517 14),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4004⟩,⟨(R u79 (R u76 Z810 76) 79),Z1750,Z2790,Z4080⟩,⟨Z1018,(R u101 Z1940 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z4154⟩,⟨Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3603,Z1196⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u63 Z1562 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027⟩,⟨Z894,Z1787,Z2829,Z4098⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R Z3209 u122 122),(R u85 Z1062 85)⟩,⟨Z1220,(R u101 Z2304 101),Z3670,Z1220⟩⟩,⟨⟨(R u14 Z466 14),Z1641,Z2681,Z4044⟩,⟨Z925,Z1856,Z2898,Z4117⟩,⟨(R u85 Z1105 85),Z2033,Z3308,(R u85 Z1105 85)⟩,⟨(R u57 Z1248 57),Z2382,Z3823,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R u63 Z2390 63),Z3899⟩,⟨Z479,(R Z1654 u92 92),Z2686,(R Z4050 u91 91)⟩,⟨Z930,(R Z1869 u108 108),Z2909,(R Z4122 u62 62)⟩,⟨(R u85 Z1110 85),Z2044,Z3317,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2485,Z3982⟩,⟨(R u14 Z687 14),Z1725,(R u37 (R u21 Z2720 21) 37),Z4068⟩,⟨(R (R Z988 u67 67) u91 91),(R u37 Z1910 37),(R u121 Z2941 121),Z4141⟩,⟨(R u85 Z1170 85),Z2064,Z3505,(R u85 Z1170 85)⟩⟩,⟨⟨Z160,Z1537,Z2586,(R Z4014 u62 62)⟩,⟨(R u76 Z822 76),Z1758,Z2797,Z4085⟩,⟨(R Z1037 u92 92),(R u37 Z1960 37),(R u63 (R u57 Z3118 57) 63),(R Z4159 u62 62)⟩,⟨Z1202,(R (R Z2166 u108 108) u122 122),Z3639,Z1202⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1587 79),Z2643,(R Z4032 u62 62)⟩,⟨Z900,(R (R Z1817 u67 67) u107 107),(R Z2858 u127 127),Z4105⟩,⟨(R u85 Z1069 85),Z2011,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1069 85)⟩,⟨Z1225,(R u14 Z2344 14),Z3756,Z1225⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3903⟩,⟨Z505,(R Z1658 u92 92),Z2690,(R (R Z4055 u91 91) u107 107)⟩,⟨Z941,(R u101 Z1890 101),(R u57 Z2924 57),(R Z4127 u107 107)⟩,⟨(R u21 Z1130 21),Z2048,Z3322,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2511,Z3988⟩,⟨Z777,Z1729,(R u101 (R u85 Z2746 85) 101),Z4072⟩,⟨Z995,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4145⟩,⟨Z1188,(R u57 Z2076 57),Z3521,Z1188⟩⟩,⟨⟨(R u76 Z181 76),(R Z1547 u78 78),(R Z2592 u122 122),Z4020⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u63 Z2811 63),Z4089⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z3198,(R u21 Z1044 21)⟩,⟨Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3649,Z1213⟩⟩,⟨⟨Z402,Z1620,Z2674,Z4037⟩,⟨Z904,Z1825,Z2875,Z4109⟩,⟨(R u21 Z1077 21),Z2022,Z3301,(R u21 Z1077 21)⟩,⟨Z1230,Z2361,Z3774,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1336 u92 92) u122 122),(R (R Z2457 u44 44) u176 176),(R Z3908 u107 107)⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R u37 (R u1 Z1678 1) 37),Z2696,(R Z4059 u91 91)⟩,⟨Z946,(R u101 Z1895 101),(R u57 Z2928 57),(R (R Z4131 u62 62) u107 107)⟩,⟨(R u21 Z1141 21),Z2052,Z3351,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1511,Z2560,(R Z3998 u107 107)⟩,⟨Z797,Z1735,Z2769,Z4076⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3083,Z4150⟩,⟨Z1193,Z2135,Z3545,Z1193⟩⟩,⟨⟨Z186,(R u63 Z1557 63),Z2613,(R Z4024 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1774,(R u63 Z2815 63),Z4095⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R Z3205 u122 122),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1217,(R u37 Z2278 37),Z3665,Z1217⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2678,Z4041⟩,⟨Z922,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4114 u107 107)⟩,⟨(R u21 Z1085 21),Z2029,Z3305,(R u21 Z1085 21)⟩,⟨(R u57 Z1239 57),Z2372,Z3817,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1340 u92 92) u122 122),Z2477,Z3913⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1704 65) 101),Z2700,(R (R Z4063 u62 62) u91 91)⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4136⟩,⟨(R Z1154 u151 151),Z2057,Z3495,(R Z1154 u151 151)⟩⟩,⟨⟨Z148,(R Z1522 u62 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4007⟩,⟨(R u79 Z811 79),Z1752,Z2792,Z4081⟩,⟨Z1022,(R u101 Z1941 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4155⟩,⟨Z1197,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610,Z1197⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u63 Z1566 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028⟩,⟨Z896,Z1788,Z2838,(R Z4099 u62 62)⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R Z3210 u122 122),(R u85 Z1064 85)⟩,⟨Z1221,Z2329,Z3689,Z1221⟩⟩,⟨⟨Z469,Z1646,Z2682,Z4045⟩,⟨Z926,Z1860,Z2900,Z4118⟩,⟨(R u85 Z1106 85),Z2034,Z3309,(R u85 Z1106 85)⟩,⟨(R u57 Z1251 57),Z2383,Z3824,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
