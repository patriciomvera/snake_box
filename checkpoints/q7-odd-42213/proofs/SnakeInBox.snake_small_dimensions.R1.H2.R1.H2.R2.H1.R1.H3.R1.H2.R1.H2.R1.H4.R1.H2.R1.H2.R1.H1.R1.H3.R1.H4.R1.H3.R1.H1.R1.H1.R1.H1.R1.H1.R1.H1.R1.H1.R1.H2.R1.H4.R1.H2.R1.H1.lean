import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341871) (lf 55531914428452) (lf 57349)) (node (lf 46732801122309) (lf 7969930299079227113608) (lf 1153052362061512880) (lf 46732801122309)) (node (lf 26391030841352) (lf 5839151123) (lf 3326211) (lf 26391030841352)) (node (lf 1482931) (lf 6510321749) (lf 1753174) (lf 1482931))) (node (node (lf 11074183301) (lf 55530236715013) (lf 131407143297191) (lf 11074183301)) (node (lf 117657878806662) (lf 7315497029) (lf 2039929) (lf 117657878806662)) (node (lf 3288703013) (lf 121510599237781) (lf 3227943) (lf 3288703013)) (node (lf 846777897163571348) (lf 995415378645057692) (lf 139652204838996) (lf 846777897163571348))) (node (node (lf 40134925950983) (lf 1026937276964839556) (lf 15638241481) (lf 40134925950983)) (node (lf 55528894308389) (lf 7449862223) (lf 8255283293) (lf 55528894308389)) (node (lf 4228259887) (lf 999917878962176150) (lf 3162443) (lf 4228259887)) (node (lf 136901614280873) (lf 8523604055) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 7674638256168252850316) (lf 118210990497927) (lf 130307497500845) (lf 7674638256168252850316)) (node (lf 56628003282983) (lf 12396644407632502292496) (lf 1153061709118554334) (lf 56628003282983)) (node (lf 3288719377) (lf 1117015867454570696) (lf 3309933) (lf 3288719377)) (node (lf 4094074909) (lf 9445746397716005191888) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 1204357) (lf 4228358193) (lf 1044961022799544484) (lf 1204357)) (node (lf 117108525670547) (lf 647245) (lf 1007667) (lf 117108525670547)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 3227913) (lf 6789194545579406164104)) (node (lf 1482805) (lf 51132995575837) (lf 2031736) (lf 1482805))) (node (node (lf 4764803079) (lf 11953940561512800755716) (lf 1071984270166769830) (lf 4764803079)) (node (lf 51129237020685) (lf 14832771277) (lf 140754200232120) (lf 51129237020685)) (node (lf 7315234853) (lf 990909030104334484) (lf 3195179) (lf 7315234853)) (node (lf 12416606375) (lf 6510338139) (lf 139653010145376) (lf 12416606375))) (node (node (lf 92918464454789) (lf 56630687899719) (lf 128108474212521) (lf 92918464454789)) (node (lf 10773348927599370608644) (lf 16040730831) (lf 8188166204) (lf 10773348927599370608644)) (node (lf 7449468967) (lf 123709622509781) (lf 3342667) (lf 7449468967)) (node (lf 16845873339) (lf 123710025162959) (lf 16845873339) (lf 16845873339))) (node (node (lf 3422740499) (lf 963883583378350214) (lf 69826438291503) (lf 3422740499)) (node (lf 11745435815) (lf 123709085556937) (lf 1148555359906676926) (lf 11745435815)) (node (lf 3288670225) (lf 6376087635) (lf 3342703) (lf 3288670225)) (node (lf 499741) (lf 9445746396616225063072) (lf 499741) (lf 499741)))) (node (node (node (lf 4630585349) (lf 4161241136) (lf 56631493189671) (lf 4630585349)) (node (lf 117110136348821) (lf 1794253) (lf 67076786634802) (lf 117110136348821)) (node (lf 8560118009301034107016) (lf 1744981) (lf 3227925) (lf 8560118009301034107016)) (node (lf 33538661720085) (lf 123709890978005) (lf 125354795368476) (lf 33538661720085))) (node (node (lf 9597689991) (lf 125908377215173) (lf 128108608659625) (lf 9597689991)) (node (lf 34086605471758) (lf 1695823) (lf 1007707) (lf 34086605471758)) (node (lf 12685025453) (lf 51682885648406) (lf 3178801) (lf 12685025453)) (node (lf 104465954128038) (lf 69825498701903) (lf 139654620758136) (lf 104465954128038))) (node (node (lf 95117487743109) (lf 56630687883271) (lf 9150634525732254580904) (lf 95117487743109)) (node (lf 125906229469349) (lf 16040714383) (lf 2089087) (lf 125906229469349)) (node (lf 12819243183) (lf 136904298930391) (lf 3342673) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 140202699579599) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 14161207443) (lf 40136939708425) (lf 16040911055) (lf 14161207443)) (node (lf 127004935774343) (lf 123709085524113) (lf 17249018081) (lf 127004935774343)) (node (lf 11879686313) (lf 14698569883) (lf 1179664) (lf 11879686313)) (node (lf 103915996946589) (lf 15504023779) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 10000343173) (lf 46734412161093) (lf 56631426072614) (lf 10000343173)) (node (lf 5838659603) (lf 5436448837) (lf 1859795) (lf 5838659603)) (node (lf 1433773) (lf 50583239802900) (lf 3227941) (lf 1433773)) (node (lf 32988905898004) (lf 123709890928797) (lf 136352864600136) (lf 32988905898004))) (node (node (lf 13355835527) (lf 125907840311429) (lf 136904835915977) (lf 13355835527)) (node (lf 1351717) (lf 5436465167) (lf 8255135803) (lf 1351717)) (node (lf 15906349229) (lf 122610110881991) (lf 3227973) (lf 15906349229)) (node (lf 104465551376534) (lf 6376087639) (lf 104465551376534) (lf 104465551376534))) (node (node (lf 9961593105863934074886) (lf 118211393167559) (lf 1639370194458083372) (lf 9961593105863934074886)) (node (lf 810742502202318980) (lf 53331750412305) (lf 69826371108926) (lf 810742502202318980)) (node (lf 16040452239) (lf 136903762026697) (lf 3309923) (lf 16040452239)) (node (lf 499771) (lf 53332690051153) (lf 499771) (lf 499771))) (node (node (lf 46731190509587) (lf 43985364615176) (lf 140203773452495) (lf 46731190509587)) (node (lf 26940786663461) (lf 5839167571) (lf 3195139) (lf 26940786663461)) (node (lf 3959857203) (lf 6510321755) (lf 1376296) (lf 3959857203)) (node (lf 8523341883) (lf 59930162520101) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 155655) (lf 17114325179) (lf 59380406452260) (lf 155655)) (node (lf 10182836931262867980292) (lf 8560226109437932765320) (lf 1153051262549885104) (lf 10182836931262867980292)) (node (lf 26391030824968) (lf 14430150867) (lf 3350935) (lf 26391030824968)) (node (lf 12148170899) (lf 6510321741) (lf 1835104) (lf 12148170899))) (node (node (lf 13221666949) (lf 55531042086981) (lf 1071984270166999238) (lf 13221666949)) (node (lf 120407060603027) (lf 5167947789) (lf 141303956054201) (lf 120407060603027)) (node (lf 4094042157) (lf 990910679573217476) (lf 3309863) (lf 4094042157)) (node (lf 828761849185206420) (lf 1826911) (lf 126458199326806) (lf 828761849185206420))) (node (node (lf 40134926016521) (lf 1630279) (lf 15638241449) (lf 40134926016521)) (node (lf 55528088969221) (lf 7449731087) (lf 8255152189) (lf 55528088969221)) (node (lf 7449485359) (lf 972895731106496662) (lf 3195211) (lf 7449485359)) (node (lf 136351858458792) (lf 8523604047) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 7674638256168252833928) (lf 127007083520135) (lf 130307430383788) (lf 7674638256168252833928)) (node (lf 56627600613383) (lf 123709085573321) (lf 1153061709118554302) (lf 56627600613383)) (node (lf 3288703017) (lf 6376104027) (lf 3342701) (lf 3288703017)) (node (lf 499765) (lf 9445746397716005191840) (lf 499765) (lf 499765)))) (node (node (node (lf 1204359) (lf 4161241136) (lf 1062975421309026468) (lf 1204359)) (node (lf 117110136283283) (lf 745551) (lf 811091) (lf 117110136283283)) (node (lf 8560118009301034123428) (lf 14430134419) (lf 3293455) (lf 8560118009301034123428)) (node (lf 33538661834789) (lf 6241820701) (lf 2080894) (lf 33538661834789))) (node (node (lf 2617434119) (lf 11953940565911115702276) (lf 1071983720075411622) (lf 2617434119)) (node (lf 51131384569877) (lf 14832738501) (lf 136904768684216) (lf 51131384569877)) (node (lf 7315365933) (lf 990910679573102740) (lf 3244331) (lf 7315365933)) (node (lf 12819308711) (lf 53332690001999) (lf 139653278580836) (lf 12819308711))) (node (node (lf 110510650499205) (lf 47833655336967) (lf 16712016073) (lf 110510650499205)) (node (lf 99517413531813) (lf 14966972615) (lf 8188035132) (lf 99517413531813)) (node (lf 7449600047) (lf 119311441764553) (lf 3178833) (lf 7449600047)) (node (lf 16845889723) (lf 140202833862871) (lf 16845889723) (lf 16845889723))) (node (node (lf 10134659219) (lf 1035941177416278150) (lf 1648378493358686254) (lf 10134659219)) (node (lf 127005338443943) (lf 14027432137) (lf 17249067257) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 8255168603) (lf 3252619) (lf 11215841098488869093392)) (node (lf 4094074925) (lf 1859683) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 2483200005) (lf 507952) (lf 61029808136231) (lf 2483200005)) (node (lf 117110136283269) (lf 1794255) (lf 2056419) (lf 117110136283269)) (node (lf 385069) (lf 51132995624981) (lf 3277077) (lf 385069)) (node (lf 32988906012708) (lf 123709890977949) (lf 126454307012636) (lf 32988906012708))) (node (node (lf 10134560903) (lf 117111478853765) (lf 16712016103) (lf 10134560903)) (node (lf 51681207468046) (lf 5436465223) (lf 1007675) (lf 51681207468046)) (node (lf 15906250925) (lf 47834259308566) (lf 3227955) (lf 15906250925)) (node (lf 104465954128022) (lf 6510338127) (lf 104465954128022) (lf 104465954128022))) (node (node (lf 95118293082253) (lf 12027664488512367419398) (lf 1941613) (lf 95118293082253)) (node (lf 125905424130181) (lf 8781650092566125265038) (lf 69827176546398) (lf 125905424130181)) (node (lf 12819226791) (lf 136903762043081) (lf 3178845) (lf 12819226791)) (node (lf 1548349) (lf 1144037465621479638) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 43985364631620) (lf 16040911023) (lf 14161240211)) (node (lf 15503581351) (lf 14027399313) (lf 141304291852512) (lf 15503581351)) (node (lf 11879686289) (lf 9224371956933029675162) (lf 109960827043856) (lf 11879686289)) (node (lf 103916332482716) (lf 15436906723) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 11074084997) (lf 55530505183301) (lf 60480052314150) (lf 11074084997)) (node (lf 5838659591) (lf 6241787981) (lf 1859763) (lf 5838659591)) (node (lf 1532079) (lf 46734747664404) (lf 3260709) (lf 1532079)) (node (lf 103916265447589) (lf 123709890863261) (lf 139651399532616) (lf 103916265447589))) (node (node (lf 11208417415) (lf 125908377182341) (lf 136904835915945) (lf 11208417415)) (node (lf 29140078370853) (lf 6375989319) (lf 17114816731) (lf 29140078370853)) (node (lf 15906218125) (lf 122610110881943) (lf 3293509) (lf 15906218125)) (node (lf 12416622761) (lf 8523604059) (lf 12416622761) (lf 12416622761))) (node (node (lf 113261375774854) (lf 127007486189767) (lf 15906676941) (lf 113261375774854)) (node (lf 1026915284316102788) (lf 53331750395977) (lf 141304358985951) (lf 1026915284316102788)) (node (lf 1450033) (lf 136904298930377) (lf 3342691) (lf 1450033)) (node (lf 4094124085) (lf 6510329948) (lf 4094124085) (lf 4094124085))) (node (node (lf 46732801122323) (lf 119310502125765) (lf 1153052362330144976) (lf 46732801122323)) (node (lf 26940786647049) (lf 6107603027) (lf 3227907) (lf 26940786647049)) (node (lf 3557187603) (lf 6241869909) (lf 1474612) (lf 3557187603)) (node (lf 516143) (lf 59930162274341) (lf 516143) (lf 516143))))) (node (node (node (node (lf 141838207991812) (lf 17114325167) (lf 1062977070778040516) (lf 141838207991812)) (node (lf 10182981046450943836164) (lf 8560262142083443769480) (lf 1007715) (lf 10182981046450943836164)) (node (lf 101716168335497) (lf 14698586323) (lf 3178761) (lf 101716168335497)) (node (lf 1532083) (lf 6510321693) (lf 1867876) (lf 1532083))) (node (node (lf 1105927) (lf 55531042021381) (lf 1071984270166999206) (lf 1105927)) (node (lf 33537051025429) (lf 7315628109) (lf 140754200363224) (lf 33537051025429)) (node (lf 7315267629) (lf 990910679573217428) (lf 3326247) (lf 7315267629)) (node (lf 846776247694688404) (lf 53332690034775) (lf 139652339056726) (lf 846776247694688404))) (node (node (lf 9740205138888510980100) (lf 47834058006599) (lf 136904835899593) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 4058707078566841466894) (lf 7315628093) (lf 55528894341157)) (node (lf 4228243495) (lf 999917878962077846) (lf 3244363) (lf 4228243495)) (node (lf 4094124059) (lf 123710025195735) (lf 4094124059) (lf 4094124059))) (node (node (lf 1543675923) (lf 127008023109831) (lf 1957999) (lf 1543675923)) (node (lf 1324083581899038726) (lf 14027448521) (lf 1153061709118423230) (lf 1324083581899038726)) (node (lf 26941055115281) (lf 8255152219) (lf 3211631) (lf 26941055115281)) (node (lf 4094009373) (lf 9445746397716005126304) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 9798992004) (lf 4161241136) (lf 1062977070777794724) (lf 9798992004)) (node (lf 99516339626117) (lf 181425459019852) (lf 811059) (lf 99516339626117)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 3326223) (lf 8560118005452542083208)) (node (lf 33538661834773) (lf 6241755165) (lf 109961632350236) (lf 33538661834773))) (node (node (lf 4764917767) (lf 117111747322053) (lf 15638257893) (lf 4764917767)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 2056315) (lf 8117414157133615890572)) (node (lf 3984766962290204639244) (lf 1761367) (lf 3309867) (lf 3984766962290204639244)) (node (lf 12819308695) (lf 69825498701911) (lf 136354877866086) (lf 12819308695))) (node (node (lf 110512261111941) (lf 56629748359175) (lf 16712016041) (lf 110512261111941)) (node (lf 125905692598437) (lf 16040714439) (lf 67077457805372) (lf 125905692598437)) (node (lf 4058562945784431820814) (lf 136903762043093) (lf 3211601) (lf 4058562945784431820814)) (node (lf 12550824091) (lf 140202833862863) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013707411) (lf 1035945575865442438) (lf 1648386740299874350) (lf 12013707411)) (node (lf 11342766215) (lf 15101206733) (lf 141304358969569) (lf 11342766215)) (node (lf 11879702697) (lf 16846135515) (lf 3187075) (lf 11879702697)) (node (lf 4094074909) (lf 6913040483) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 4630683653) (lf 491568) (lf 60480052543558) (lf 4630683653)) (node (lf 810733704834072708) (lf 14631420108) (lf 2056403) (lf 810733704834072708)) (node (lf 483373) (lf 51132995510293) (lf 3293461) (lf 483373)) (node (lf 32988906012692) (lf 121510733455517) (lf 136349911810076) (lf 32988906012692))) (node (node (lf 11208302727) (lf 125907571875973) (lf 15638257865) (lf 11208302727)) (node (lf 123705863938193) (lf 6376005711) (lf 8523833435) (lf 123705863938193)) (node (lf 12684992677) (lf 51682885550102) (lf 3350935) (lf 12684992677)) (node (lf 101167016493206) (lf 8523620447) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 112711552966797) (lf 12027736546106405347334) (lf 7315693645) (lf 112711552966797)) (node (lf 125906229502117) (lf 1712209) (lf 69827176546366) (lf 125906229502117)) (node (lf 16040452263) (lf 123709622493385) (lf 3318163) (lf 16040452263)) (node (lf 4094124085) (lf 1144037465621446862) (lf 4094124085) (lf 4094124085))) (node (node (lf 7748434236364146507923) (lf 40136872591368) (lf 17114718415) (lf 7748434236364146507923)) (node (lf 15503515783) (lf 15101206673) (lf 3162371) (lf 15503515783)) (node (lf 11879653521) (lf 1810525) (lf 126453501706256) (lf 11879653521)) (node (lf 1564735) (lf 1876069) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221568645) (lf 55531042054213) (lf 128108608413863) (lf 13221568645)) (node (lf 14429642899) (lf 7315529805) (lf 1728691) (lf 14429642899)) (node (lf 12483674284) (lf 50583239688212) (lf 3309861) (lf 12483674284)) (node (lf 101716973625493) (lf 121510330736797) (lf 117661971955796) (lf 101716973625493))) (node (node (lf 13355901063) (lf 954875284611965060) (lf 128108608430249) (lf 13355901063)) (node (lf 55528357437477) (lf 7449731143) (lf 17114816699) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 122609976533143) (lf 3342661) (lf 8707709976289488437388)) (node (lf 16711622837) (lf 69825364418639) (lf 16711622837) (lf 16711622837))) (node (node (lf 360314359609671692) (lf 113812943986823) (lf 15906676909) (lf 360314359609671692)) (node (lf 1368103) (lf 53331750395921) (lf 140204578693311) (lf 1368103)) (node (lf 3288719401) (lf 1008925627905638600) (lf 3178861) (lf 3288719401)) (node (lf 4094124061) (lf 6510329936) (lf 4094124061) (lf 4094124061))) (node (node (lf 46731190509573) (lf 119311039013063) (lf 1071986469257216176) (lf 46731190509573)) (node (lf 26391030841380) (lf 5704933395) (lf 3252619) (lf 26391030841380)) (node (lf 3959840787) (lf 51133398294557) (lf 1638472) (lf 3959840787)) (node (lf 8523341871) (lf 59380406698052) (lf 8523341871) (lf 8523341871))))) (node (node (node (node (lf 1106053) (lf 139650796044462) (lf 1062977070778040484) (lf 1106053)) (node (lf 99516339626131) (lf 8560262142083443753096) (lf 1007699) (lf 99516339626131)) (node (lf 128105521160329) (lf 14295916691) (lf 3211529) (lf 128105521160329)) (node (lf 1466515) (lf 6241820749) (lf 1884262) (lf 1466515))) (node (node (lf 1543577607) (lf 11953868503918762827780) (lf 1044962122311188646) (lf 1543577607)) (node (lf 51129237069845) (lf 14027432133) (lf 140754200363192) (lf 51129237069845)) (node (lf 4094009381) (lf 972894631594852500) (lf 3162411) (lf 4094009381)) (node (lf 846777897163456660) (lf 69825498701915) (lf 126458870415456) (lf 846777897163456660))) (node (node (lf 110512261111943) (lf 56630151028807) (lf 136904835899561) (lf 110512261111943)) (node (lf 10773348923201055662084) (lf 14027448519) (lf 8188166236) (lf 10773348923201055662084)) (node (lf 3154436111) (lf 999917328870719638) (lf 3293515) (lf 3154436111)) (node (lf 12819341499) (lf 140202833862875) (lf 12819341499) (lf 12819341499))) (node (node (lf 3422724115) (lf 127008023044231) (lf 69826438291535) (lf 3422724115)) (node (lf 1324114368627269638) (lf 15101206735) (lf 1153061708313116862) (lf 1324114368627269638)) (node (lf 3288702993) (lf 6241869851) (lf 3285391) (lf 3288702993)) (node (lf 499757) (lf 9445746397715736690848) (lf 499757) (lf 499757)))) (node (node (node (lf 1409359877) (lf 507964) (lf 1892455) (lf 1409359877)) (node (lf 117108525670533) (lf 1695949) (lf 679987) (lf 117108525670533)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 3178773) (lf 8560118009301034123400)) (node (lf 29140480991253) (lf 105180088500219139439820828) (lf 116558702215196) (lf 29140480991253))) (node (node (lf 4765048839) (lf 125907840344261) (lf 128108608659657) (lf 4765048839)) (node (lf 6375858199) (lf 8707854109071898083468) (lf 1040507) (lf 6375858199)) (node (lf 11879686309) (lf 51682885648454) (lf 3326251) (lf 11879686309)) (node (lf 12416508055) (lf 6510338135) (lf 139653412798566) (lf 12416508055))) (node (node (lf 86321394720901) (lf 56630687948871) (lf 15638012073) (lf 86321394720901)) (node (lf 99517145063557) (lf 13893165199) (lf 7248511036) (lf 99517145063557)) (node (lf 11879702695) (lf 123709622509769) (lf 3293521) (lf 11879702695)) (node (lf 16845856923) (lf 140202699612375) (lf 16845856923) (lf 16845856923))) (node (node (lf 14161191059) (lf 1646665) (lf 17114718439) (lf 14161191059)) (node (lf 15503532199) (lf 15101206729) (lf 17249067233) (lf 15503532199)) (node (lf 11879702673) (lf 16846151899) (lf 3219847) (lf 11879702673)) (node (lf 103916399665309) (lf 194620404039779) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 4630814725) (lf 1613893) (lf 60480052543526) (lf 4630814725)) (node (lf 1237015) (lf 1679437) (lf 2056371) (lf 1237015)) (node (lf 163831125229612) (lf 50583239802948) (lf 3178789) (lf 163831125229612)) (node (lf 29140413874196) (lf 123709890928845) (lf 117659019165736) (lf 29140413874196))) (node (node (lf 13355786375) (lf 125908377247941) (lf 15638257833) (lf 13355786375)) (node (lf 10805805200) (lf 7449747535) (lf 8523833403) (lf 10805805200)) (node (lf 15906218149) (lf 122610110882003) (lf 3178821) (lf 15906218149)) (node (lf 104465954029718) (lf 69825364451415) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 3154255887) (lf 12027736550504854511622) (lf 7315693613) (lf 3154255887)) (node (lf 125906229436549) (lf 53331750412361) (lf 69827176415294) (lf 125906229436549)) (node (lf 16040583343) (lf 136904298930389) (lf 3162467) (lf 16040583343)) (node (lf 4094124061) (lf 1843297) (lf 4094124061) (lf 4094124061))) (node (node (lf 1220629) (lf 43985364631560) (lf 17114718383) (lf 1220629)) (node (lf 1384489) (lf 1728595) (lf 3187075) (lf 1384489)) (node (lf 1466419) (lf 53332555817045) (lf 1277980) (lf 1466419)) (node (lf 516155) (lf 59930162520133) (lf 516155) (lf 516155)))) (node (node (node (lf 13221601413) (lf 46734143692805) (lf 127008828350631) (lf 13221601413)) (node (lf 14429642887) (lf 6241755205) (lf 137454121795762) (lf 14429642887)) (node (lf 1417261) (lf 121510599237843) (lf 3211559) (lf 1417261)) (node (lf 846777897163571364) (lf 1008927827197264028) (lf 136353669906516) (lf 846777897163571364))) (node (node (lf 13356032135) (lf 1026932878649892996) (lf 16712016101) (lf 13356032135)) (node (lf 29139809902597) (lf 5302181903) (lf 16846119099) (lf 29139809902597)) (node (lf 3288719399) (lf 999917878962176198) (lf 3227975) (lf 3288719399)) (node (lf 16711622825) (lf 6376054863) (lf 16711622825) (lf 16711622825))) (node (node (lf 7674638247921714299016) (lf 127008023060679) (lf 15906480301) (lf 7674638247921714299016)) (node (lf 25841275035655) (lf 12396576851988690042896) (lf 140203773386943) (lf 25841275035655)) (node (lf 26941189333009) (lf 1117012018962530504) (lf 3195245) (lf 26941189333009)) (node (lf 4094074925) (lf 6510313552) (lf 4094074925) (lf 4094074925))) (node (node (lf 46732801187861) (lf 8560262142083443769540) (lf 1153052362329948336) (lf 46732801187861)) (node (lf 22542538801160) (lf 6107619411) (lf 3293443) (lf 22542538801160)) (node (lf 1378133375302656018) (lf 6241869853) (lf 1736788) (lf 1378133375302656018)) (node (lf 1040447) (lf 59380406698020) (lf 1040447) (lf 1040447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ca2d9c249065d 0x12bc26b45b58302 0x16e617c83308b6f 0x16ee2638487062d) (w 0xcd22dec3d1067d 0xe0c1ed45bf8492 0x170e24d84248b83 0x322e2c49509c1)) (q (w 0xc9401185c78112 0xbe418c45c98646 0x173625784ca8b97 0x173e1e482590689) (w 0x17460498233064d 0x15fa2e9c3ed0829 0x17562c4857d06b2 0x16242be835b0b05))) (q (q (w 0x17662b785428baf 0x134a2edc48b0801 0xc8a2eec32f090e 0x15542a345df845a) (w 0x178608b828d0a5a 0x17722f1c0ed0369 0x32161c2bf0586 0x32c0d345dd84c2)) (q (w 0x45c281852e8bcb 0x179e18183248a5f 0xa522f4c48d0801 0xcaa2f5c395073a) (w 0x17b6116839d0112 0xc6a2f7c2030239 0x14b408b45f1891e 0xc3405183728a5b)))) (q (q (q (w 0xdce2f585c88147 0xcaa2f9c36d093d 0x341ce822d011e 0xdcc1828307052a) (w 0x17de1ba84ca8beb 0x15ea2fcc4eb0b15 0x12b426545fb837a 0x127c2ffc3850bfb)) (q (w 0xdcc0f181a90aee 0x17321b9c5fb0606 0x8c4204460183c6 0x2e406085850c07) (w 0x181e25f849e8c0b 0x182611682eb050d 0x181630281ed0325 0x1814305c4890995))) (q (q (w 0x6fc2bc81e1070a 0x18161ac84ab0af6 0xd64306c1bd0955 0x18460d4849e8c1f) (w 0x17d42bb860f0c09 0x107401f825b06b2 0xeb419745f5883e 0x183e274858b0c0b)) (q (w 0x90c30882f70356 0x9a416585ff0956 0x17fe0f0803f065a 0xd04011806b0019) (w 0xdb41b78323064a 0xc0c14a86110606 0xfc2ff858104ca 0x12ac2fa841f0842))))) (q (q (q (q (w 0x12aa1b7c57b083a 0xa3c134828f06e6 0x17d420f803f06de 0x78c265436f883a) (w 0x12b42e4837506e7 0x15dc2bd803f092a 0x17642b2436f86de 0x176623585c9851a)) (q (w 0x160413482cb0c1d 0x6a424f82f70606 0x6a601f82430356 0x6a22ffc0b901f9) (w 0x1074255841f0842 0x12920d4c5f506de 0x6f40d4436f89d6 0x84a0d4c41d0956))) (q (q (w 0x12040ad841f83fe 0x162c0d584e68c1f 0x15c2251c4a30c1e 0x15ac27d460f8086) (w 0x16da308c0050a56 0x16041d6861383fe 0x185e22984c88c2b 0x18560d4834d0c29)) (q (w 0xffa30cc56b0a89 0x6040d1461b890a 0x129c30a85f88c3b 0x9a416382cb0946) (w 0xfc2fa81a9069a 0x10020d4c421083a 0x140c28044a38182 0x1d60c180748a03)))) (q (q (q (w 0x140e18b848b07f9 0x322fac453098d 0x6842fcc08d010e 0x15ec2fd85770302) (w 0x18560e981e303d2 0x132a30fc185093d 0xe0401f86158c2a 0x162c25781a90afe)) (q (w 0x472311c4eb0c43 0x12bc2634625830a 0x6ac2fe84e28c4f 0x18841c085fb03c6) (w 0x129c21081a90afe 0x12920d4c623083a 0x78c0ca45fd8672 0x188e1c083da8c43))) (q (q (w 0x4ce240813308f5 0x12922fec5fd09cd 0x4cc2314629869a 0x12f408e462b88f6) (w 0x18be10e83168c5b 0x13ee27e84fb0009 0x181a27ec21d0639 0x14bc2b446078612)) (q (w 0x18ce15084c68c63 0x67a31ac15b0425 0x3ac08e419f8302 0x184630881168c6f) (w 0xff2295c52b022d 0x15141464639890a 0x7c40f7811c8a8b 0x18ee24384ca83df)))))) (q (q (q (q (q (w 0x4d40d0463d862e 0x18fe029813c826b 0x16d2320c05b00bd 0x122426b4643837a) (w 0x13dc27a80048c8b 0x13de04b833489eb 0x18c2323c1e9041d 0x135c0a5846b03f2)) (q (w 0xd64255464989a6 0x193611d84088c97 0x185a327c1e30991 0x14c030461783c6) (w 0x1946305819480c3 0x127a329c23b0655 0x65232ac307030e 0x78c0c9465780fe))) (q (q (w 0x196e0ff84d68cb3 0x127a32ec3030681 0x184a0e6c1cf039a 0x5a410a41cf876a) (w 0x197e1ad84a48c27 0x1294134827d0265 0x138c273862d0596 0xfc07981ab0bfa)) (q (w 0x10742538421083a 0x10760de84a684fb 0x16a213ec27d0b15 0x17f613e81a909e2) (w 0x17f2330c2170655 0xc9a13ec27d09d6 0xf0432d45fd8606 0x198e1c584ca8cb7)))) (q (q (q (w 0x19960cb848d07fd 0x12aa333c38b0b95 0x122c20a4669869a 0xd44254466b8666) (w 0x19be1c583188cdb 0x129a338c3570951 0xcfa339c43309e2 0xf1419f46758792)) (q (w 0xc2c1a146778612 0x2740064679813a 0x198e25786628cf7 0x19f601e803f0369) (w 0x19fe23384690bc1 0x1092340c48b0831 0x10e4255468387e2 0xba617483e88d0b))) (q (q (w 0x1a1e17383c907cd 0x6c2344c1f50b6d 0xd2432e468b81e6 0x1a3612483328cbb) (w 0x6d2280c5010009 0xbe4346468f81ea 0x81e0e382068d23 0x68a2f7c2050bdd)) (q (w 0x5540d8469381ae 0x16d40a981b482ab 0xfb420b41538302 0x16d40a982068d2b) (w 0x4d609a81a282a7 0x198a103c1c9093d 0xfb420c466383d2 0x196a34cc2490d2f))))) (q (q (q (q (w 0x54c0d0469b895e 0x10d414241538302 0xec0d8469d85de 0x116c11784048077) (w 0x1a8624b84e28d3f 0x1352351c3f10845 0x98c34e46a5895e 0x1a9e0f486128d3b)) (q (w 0x139c27284770c59 0xa3430c85388d53 0xd3c2e746198452 0xb0e1de82c28b9f) (w 0x12355c38507b5 0x13e400244ff89fe 0x13e62938116800b 0x5fa08bc529022d))) (q (q (w 0x1504146417f8a66 0x14a62a1828c8a4f 0xa32299c5470519 0x156c1f7428d8a92) (w 0x150e2ac83ee8a83 0x13e21f7c55707dd 0x15b429344f98ada 0xfbe2b683ee8a4f)) (q (w 0x122a3c56f0abd 0x15bc08b40058ade 0x14a62b78528822f 0x1442284c56b0a11) (w 0x15ac28c45118ad6 0x14862b585208a33 0x14fa29cc56b0a71 0x15ac0bf453f8ad6)))) (q (q (q (w 0x146e2b3851a82ff 0x1452285c5550a15 0x155429d45158aaa 0x15262aa854e8a77) (w 0x14ca27fc55509fd 0x14d428645338aaa 0x149629a85248a1b 0x64a29ac0c10cc9)) (q (w 0x18422a7c0c10bd2 0xa1a2aac17b02f2 0x155e17784410462 0x11041778235050d) (w 0x156e07784268ab3 0x157e22d82ed08f5 0x12f409a81f30341 0x17bc0d941f3892e))) (q (q (w 0x15ae0ff820e8acf 0xee4299456d83c2 0x8742cd456f877e 0x33c0d1459b8b56) (w 0xf3417383e08bd3 0x69c05c84008ccb 0xc7418b80770916 0x17c62f881948d5b)) (q (w 0x1842357c34d0951 0xf6a308c0e101c6 0xdde1bb86b18752 0x18a359c2590b79) (w 0xf7a027c04f0096 0x12cc26546b58702 0x19ea0eec1dd0d6f 0x50c26a46b9813e))))))) (q (q (q (q (q (q (w 0x50c26c46bb8282 0x6040d246bd8282 0x152e293854a8d7f 0x97c19f46c185be) (w 0x89c280853c8d87 0xd2c1a04227802a 0x2bc10746c58606 0x1b1e09184ce815f)) (q (w 0x88e22a82230a05 0x131a281c1d90d6d 0x1b2622a82990c72 0x1a52365c02d0831) (w 0xffa366c143027e 0xb0420a46cf87da 0xac36546d18576 0x1b4e23784808d97))) (q (q (w 0x135a36ac3ed07f9 0x108a36bc1f9096e 0xfb436546d984be 0x1b6e0fc820e8d97) (w 0x1b7626083f90921 0x9da31cc6390991 0x7dc10746df85ae 0xc4c24846e183b2)) (q (w 0x1b1e09286c68dc7 0x84a372c46f0851 0x148407346e783f6 0x12de25b84d48dd3) (w 0x1bae19382ab073d 0xa6614c829d0b75 0x16ee299856108b1 0x132a376c56908d5)))) (q (q (q (w 0x76436d46ef8962 0x5740b1852c8db7 0x11cc07984248de3 0x1bd624984e88de7) (w 0x1bde130809f0685 0x9d237cc1d7041d 0xbec18b46fb842e 0x1bfe0ff84d88dfb)) (q (w 0x1b0a380c3ed0801 0x188a361c34b0606 0xaac11f4703876a 0x10a2382c325064e) (w 0x1bec193470788e6 0x1c2606f81008df7 0x127a385c3b507b5 0xcec1f9864309ba))) (q (q (w 0x10742548433066e 0xcde0de818109d6 0xc9419382ab0529 0xec41d385328677) (w 0x18a62758628874f 0xf7a386c2cd09d1 0x125c0d142dd85ba 0x1ab40e9863c8e1f)) (q (w 0x1c4e049800c8e23 0x174238ac2590529 0x22c38947178606 0xa1400e827e8e27) (w 0x906120827e803b 0x12aa142c08b064d 0xcc14047198896 0x98404f83448503))))) (q (q (q (q (w 0xd1623a862a84c3 0x244315c1ef0341 0x1c760b086e68e37 0x84a38fc1e70429) (w 0x11541fe47218d9a 0x1b441ee421b8436 0x94e01782528da3 0x1c8e15b82b30829)) (q (w 0x159423646d18da2 0x1c4610e87108acb 0x6c2392c3b307b9 0x114c267472781d2) (w 0x1cae1e7833e8e53 0x1344211827d0849 0x1cb62ae845884fb 0x9b2254c4ed0951))) (q (q (w 0xe8c197472f8596 0x1cce10e82748e63 0x8a239ac3af07b5 0x36a39bc4f50a6e) (w 0xca206dc1a3026a 0x1a042d94739860a 0x117406a84068d03 0x108c0d484248e77)) (q (w 0x1cf61d783dc8353 0x1cfe275843f094d 0xd0a0aac15702a9 0xec32143438606) (w 0xb0c162403b8302 0xb1618183228587 0x139c27281550c59 0xd4c34241558bde)))) (q (q (q (w 0x1a1610e84008c87 0x1d061aa82310645 0x120a2f3c3490bcd 0x1b1c10a474385de) (w 0xbbc1f346c783ce 0xc623a3c34f0e8b 0x127a3a4c36306d2 0x8c192474b87e2)) (q (w 0x5a4109474d8646 0x1d4627883e08e9f 0x1d4e177834f07c1 0x1d5604782330655) (w 0x108a3abc2f507c9 0x11bc270475984b6 0x1d760f1820e8eb7 0x1d7e23a83cd09cd))) (q (q (w 0xc9a06cc13701b1 0x7412047618462 0x9061a68340803b 0x195a3b1c44b06dd) (w 0xaac193465783c2 0x1bac1924765864a 0x9061e882408dd7 0x12923b3c4330949)) (q (w 0xf41a044ed89da 0x1640594769867e 0x1db627884a48ed7 0xb94143476f86a2) (w 0x1dce23a84e68ee3 0xc923bac3cb07c1 0xc1c3b04777860e 0x1dee18487688ef3)))))) (q (q (q (q (q (w 0x10323bec1e3099d 0x3dc228477f8172 0x1e0623a848088a3 0xb123c1c26b067d) (w 0xc241a042c58462 0x102406c84048f0b 0xbbc14340d98932 0x1e260a4846c8f0f)) (q (w 0x40a3c5c4eb094d 0x78c2a7478d82d2 0x1e4607781b48f1f 0x148a055c0ab041d) (w 0x6823c9c2e10a92 0x34430e47958376 0xb9c1a247978376 0x43a1a2c4ef051e))) (q (q (w 0xa32087c0eb02da 0x12923ccc2a506c6 0x524072479b86ae 0x68a072c4150832) (w 0x1e760c081bd0122 0x1e7e03d80810a01 0x6523d0c3810c79 0xc2439545558aaa)) (q (w 0x102e230840a8e57 0x133a230c3970bbd 0x177e0f581930252 0x17a2336c4f10cd9) (w 0x27c2f145e98126 0x1c5e1a587168bc7 0x1d82341c0f30d05 0x9ca3d1c3030696)))) (q (q (q (w 0xe8c27347a58542 0xab411e47a788ca 0x1eae1a884a88f53 0x1c1a3d6c4590991) (w 0x8c419440eb81d6 0x9f6237827c8e0f 0x19823d7c4950651 0x10cc13e466180ee)) (q (w 0x2d4178804e84fb 0xee0de803a809f 0x155a162c34b0589 0x13bc33242f186aa) (w 0x90618182408aaf 0x3aa087c437021d 0xe1c11140eb886e 0xf4c14983d48447))) (q (q (w 0xf5614d86c887a7 0x128a14cc3870531 0x183c2be44a387da 0x199636680fc8c1f) (w 0xd7a364c4ef0ead 0xd7e1f183e505de 0xfb43abc2490829 0xbbc1aa83e08f63)) (q (w 0x1ed610b82728f67 0xca413dc27b0649 0x18cc18b47b78e26 0x143c04147b9870e) (w 0x48406447bb89ea 0xed41d785a48f7b 0x1e560c087948f7f 0x1f061db83bd0bc1))))) (q (q (q (q (w 0x17823e1c4990651 0xd342c047c585ae 0x93420c47c78b12 0x59e0b385e08f93) (w 0x1f1c2bf47cb8d82 0x3040c947c78942 0x4dc097847c8f9b 0x4de27a8504825f)) (q (w 0x31e06384ff0a39 0xd02282c5010519 0x2b21a0c30b013a 0x10a209dc13b0272) (w 0x154c1c746378c6e 0x4c063438f8a4e 0x1502063c193032a 0x154e124824b0f3e))) (q (q (w 0x1eea0cfc1bb033d 0xe942a247cf80ca 0x50c23547d18756 0x159c074862488d7) (w 0x1fc3284625836e 0x17bc27447d38716 0x1f5e10c85048fab 0x9a22f4c1bb0bd1)) (q (w 0x10b421247d9806e 0x151429f82548fb7 0x16dc1dd867e8fbb 0x90c27b47df89aa) (w 0xffa215c42b0372 0x1842093c1270256 0x178227bc17902f6 0x87425147e183ce)))) (q (q (q (w 0x1a0612486808fc7 0x131a09bc1370089 0x127a3f2c4b106f6 0x12bc26447e78302) (w 0x1fae1bc867e8fd3 0x1fb62d9848b0ead 0x10023f7c48f0b65 0x9aa3f8c0c30442)) (q (w 0x87418d40398072 0x1fd60bc81928fe7 0x1fde1d8846709a5 0x1bf610e837b0df9) (w 0x92417f83b7065d 0x1fe627c855c876f 0x10022a5c54b05c1 0x1a5a3fdc0c3044a))) (q (q (w 0x12da128c0e304a2 0x3740d844b783f2 0x12c41b184c68ffb 0x12cc0ed84c88fff) (w 0x200e1fd81929003 0x14b2402c00f09f5 0x1ee2403c1fd03f2 0xaf4146480985f2)) (q (w 0x194e04786529017 0xb72406c485082d 0x52c20b42dd8706 0x38c3e4480f828a) (w 0x1c7416c85e081c7 0x18bc10e85da85b3 0x1f2604084fa8bb7 0x954014802f0201)))))))) (q (q (q (q (q (q (q (w 0x8540f2880684ab 0x204e01687ce9023 0x205617c85b9065e 0x1322377c37b0ddd) (w 0x4fc073481788ae 0x3fa40cc0ff0206 0x12cc3d6402f805e 0x149c2f0855d0f5b)) (q (w 0x12cc264481b86f6 0x40408980e6903b 0x207e40c87bd0192 0x2c23d6c1d90f59) (w 0x1640fb820f038a 0x207a02cc15d0de2 0x1427f851f0a3a 0x3fc3de81008163))) (q (q (w 0x441388736838b 0x1bc440882128f7b 0x104c26c48118dae 0x1bfc15e85e08827) (w 0x13641b2880a9043 0x202e27f880709ae 0x1bfc2db814b1041 0x196e1b2865a9043)) (q (w 0x208440bc1e7102d 0xa7c19786d7095e 0x196c17c83190636 0x140232dc2f90632) (w 0x208e016828d0132 0x4cc24985ef09c5 0xbbc21a846f0846 0xc6c10e857d09de)))) (q (q (q (w 0x93c2c3858305f2 0xa7c2dc858b1046 0xdec112832f0486 0xbe418c831b0cb6) (w 0x1b3c07c86948cb7 0x1b3e378820a81f3 0x151428b8521103d 0x149440f48238a4e)) (q (w 0x145e1f785410a2e 0x145c24883651045 0x9c412480b100d2 0x26439b4517848a) (w 0x206a2a0c02d053e 0x208e1bd85e103b2 0x45a412c1d91039 0x206428f85470f5a))) (q (q (w 0x4fc0b18823049e 0x4400b810301fe 0x145c2a04117853e 0xb414f82f9022e) (w 0x87c1228504822f 0xc6408b831a8a2f 0x196c2dc82f9065e 0x1506280880a822f)) (q (w 0x151e12780e10bc1 0x45a32dc6e90a55 0x45e17c83190702 0x1412374c0f5084d) (w 0xdf603e837d0712 0x1eb600780130205 0x148440c81ff0825 0x3fc0ae81630a56))))) (q (q (q (q (w 0xb400780130f5a 0x17bc09d847e8827 0x1b2427781b909be 0x15c40c082f5016a) (w 0x4ee2c1858b0aee 0x4ea26fc1810369 0x3fc0ad816901ba 0x205400780130f5a)) (q (w 0x16e404b837500ee 0x40402e80448277 0x7ec0fb80e70de2 0xafc122824f0166) (w 0x141c28f837d0566 0x2a4053800509fe 0xb4032813b00fa 0x1762dc82f9065e))) (q (q (w 0x2042053c4350dc9 0x57c29540a989fe 0x2ec0ef81988277 0x40c104864482bf) (w 0x4400b81970332 0x3f40a4852a857f 0x83426c819103be 0x13ec27f86f103fe)) (q (w 0x1502283c08100f6 0xc6c0af829f057e 0x104c05487ce857f 0x45c36b8065005a) (w 0x2a62dc82f9065e 0x48e05d81230331 0x48e09186bd0a55 0x135c15e84b50519)))) (q (q (q (w 0x49c3de441389b2 0x65c0cc8103091a 0x104c100852b0176 0x40a091c6d70246) (w 0x8740584413824a 0xa7c09140b1802a 0x140427d83190636 0x16e417c832f005a)) (q (w 0x9c412488188247 0xdec0ed8820896b 0x2ec091817b032a 0xc6c14f832f017e) (w 0xafa091c2f90632 0xb4091819702f6 0xbe418c85b9065e 0xb436b85068247))) (q (q (w 0x16e417c832f0246 0x148440c40a98152 0x48e07f852b0a8e 0xafe216846f0d45) (w 0x14ac37881fb0419 0x12440bc818b0a0f 0x92428b854306ca 0x30427d84ff0e6e)) (q (w 0xb414f82f9017e 0x12d409b81028317 0x14ac28f86f10e3a 0xb427d800509fe) (w 0xa2c1b3876a86cb 0x5a410481230a16 0x3fc081813f0de2 0x6640bc83650022)))))) (q (q (q (q (q (w 0xa7c0af818b032e 0xcbc18c831b005a 0x150a091c5b905f2 0x62e12282490a66) (w 0x186429b824f07dd 0x130c248818b0452 0x5ec310418b853e 0x141a08bc1170246)) (q (w 0x1512091c4ff09f6 0x4ea104c38706f6 0x4b4091413b82ca 0x13fc0bc818d0de2) (w 0x4fc09b80fe8247 0x4b627d852b0276 0x14aa09dc1db0fe9 0x4020b2c1f703f6))) (q (q (w 0x2cc02b8147026e 0x82c0eb80a50a56 0x2c202bc4fb02ca 0x39a052c24904e2) (w 0x1bc407e820d03f6 0x83a058c179031a 0x2ec0c880b382ca 0x63410a413789f6)) (q (w 0x51e07e84110922 0x1164106881d0de1 0x2c40c941d782ca 0xa3412781d70176) (w 0x13ec0f186ef070e 0x147c3cf856309fe 0x1940168081000a 0x1b3a0ebc3150f1e)))) (q (q (q (w 0x124428b81650972 0x12d405d818f0322 0x13ec17c85530432 0x204002851f09fe) (w 0x4de03281368417 0xa2e0ef81d506c9 0xa8c09b81230326 0x20410587370542)) (q (w 0x51a091c02d00ca 0x12240bc80b10de2 0x48c060828b0326 0x13fc17c81d7062e) (w 0xb404080050a3e 0xbe4197811700ca 0xa6c3c940058b72 0x1eb413c881902d2))) (q (q (w 0xdf440a800f0026 0x91412480a5062e 0x1be437840a585f2 0x13fc27d805702ca) (w 0x58c0f2821480af 0xb4032881500ae 0x15e2dc82f9065e 0x5418b805d0af5)) (q (w 0x19405480a500ae 0xbe4197802d022e 0x39a002c0050b72 0x914124828d0a4a) (w 0xc6c14f873680af 0xa84267405d8632 0x2a61c08004814b 0xc5c19780151025))))) (q (q (q (q (w 0xf6a058c2f90b72 0x145a002c0050152 0x1e7a054c2190496 0x2a414683330136) (w 0xee403d82f90432 0xa401740e7877e 0x1e7c017c09b0666 0xbe41df83b9051a)) (q (w 0x1e640bd8500822f 0xc6c29a8197044a 0xbe41df80c10632 0x4de23784e28247) (w 0x2fc0af84f50e59 0x51e0ca817b0332 0x178402086f10e11 0x13e20b2c6190a66))) (q (q (w 0x1164080855d02ba 0xaec19980270056 0x13240a3816582ca 0x65405f848902f2) (w 0x51e0f1815f0332 0x51a0cbc0e10835 0xc6418d8749070e 0xa8408b414785f2)) (q (w 0x6342448315099a 0xe1c08b418d831e 0x63c0c6831703af 0x11620c6c14705f2) (w 0x177c26781e58542 0x1f6a105c56303c6 0x82a145c3f108de 0x51c18a818d0f3e)))) (q (q (q (w 0x133c1508164831b 0x59617c85030dde 0x39e04080e70c31 0xbc05d819102c9) (w 0x20417c8315031a 0x206a0b2c005028e 0x63610a838702ba 0x75c05d8191077e)) (q (w 0x140a38165062e 0x45c091414785f2 0x51c0608223005e 0x207a08bc00505f2) (w 0x48e199868d04e2 0x1a6114850100d2 0x14720a3c35f0b05 0x9dc0e282290a76))) (q (q (w 0xad419980270056 0xcca0b2c0010576 0x92c02081c50056 0x59429986190a3a) (w 0xefc28281658002 0x148c09141d78772 0x59430c80650a3a 0xefc00a81d70ade)) (q (w 0x10b420241238772 0x9c0e2420b87e2 0x146c15d83330056 0x20c28785130a4e) (w 0x12015c0030002 0xa8409141c5875e 0xe2c0f48317099e 0x9c608b800505f2))))))) (q (q (q (q (q (q (w 0x69427280d50bdd 0x162c2c2818109de 0x15ec03b83a30b06 0x202426784ad03a6) (w 0x45c00281230542 0x48e17c8317038a 0x6340e2c1630429 0x3f42088542831b)) (q (w 0x130c37880c90922 0x14640c681d903ce 0xccc15d82090a66 0xbe43dd87cf00ce) (w 0xe1c0028363022e 0x58c1df88228193 0x3243d682a382ba 0x48c1b183870056))) (q (q (w 0x9c408b800505f2 0xac1e080048057 0x1a40c583328057 0x147429180990a72) (w 0x15bc0eb8545051a 0x632034c165077e 0xc6c08b8069077e 0xc641c380050e92)) (q (w 0x40a034c2f90056 0xc6c00b80110546 0x140158319070e 0xcca015c06905f2) (w 0x1992034c101004e 0x1f742f080c98a8e 0xbc3e783330576 0x133c25983fb08ae)))) (q (q (q (w 0x45c00286ef0996 0xc5c112862f0446 0x1eea091c02b05f2 0xfdc017849100ce) (w 0x5961b587ff07f6 0x4c3fd83ed1031 0x60418001001e 0x12440be80c90a59)) (q (w 0xfb41ff84c108ae 0x1c7402281008193 0x14cc2f085090de2 0x1163ee85470a8a) (w 0xc03283330576 0xaec06f806882fb 0x145429384f90de2 0x5f404187bb0a1e))) (q (q (w 0x48c11281e702ca 0x172c31783170a06 0x88c08b800505f2 0x209402240698056) (w 0x1f7406480bd07f6 0xd8c29980990666 0x13bc0a340458006 0xefc02240838b16)) (q (w 0x1a4111800505f2 0x116015821d044a 0xfec12a88250de1 0x26c128802f0666) (w 0x1514299853f09f6 0x89410e8045077e 0xd8c015822305f2 0xff2022c00500d2))))) (q (q (q (q (w 0x3261f680c90dba 0x3f4106814500ad 0x2064262804300b2 0x151429085330806) (w 0xaec3ee828d0a1a 0x1bc4373405786c6 0x1b7431c81d90bc2 0x14cc0648057017a)) (q (w 0x19403383330576 0x2001c3630006 0x822000c5110a42 0xc6c0018001077e) (w 0x88c08b82f9008a 0x600280690056 0x84c07e81450a55 0x115c017812d09f6))) (q (q (w 0x133c03c807d07f6 0x774333862f062e 0xbe4000838b03d2 0x101a000c5790056) (w 0x9c13b400388ba 0xae0dd8000800b 0x15ea022c4890325 0x4e43a1405786e6)) (q (w 0x5540658171034e 0x18bc2be844f09de 0x6042c1858b0b0a 0xebc1d180010f2e) (w 0xac17c85cb00ee 0x1df40f1880280b3 0x1a602b857b0912 0x1e617c8059062e)))) (q (q (q (w 0x105420684310b0d 0x64c15d82c10172 0x1df40f180e708a6 0x15ec2c28489090a) (w 0xc5c10b85cb00ae 0x1e4000805905f2 0xa843be857a80f3 0x16417c831700f2)) (q (w 0x11426540598772 0xcca03ec3fb00f3 0xe0402c40bd8496 0x17bc39340c98b06) (w 0x6043ca81f103de 0x32c31a810881bf 0xcc0d881f50bde 0x6d40c080a101da))) (q (q (w 0x21c046800d01da 0x604015800101be 0x7bc2f24087865a 0x15da046c2050bde) (w 0x15ec02c838b010e 0x4840fd85e0810f 0x66410a820f02f2 0x37e0f0807f0cae)) (q (w 0x8542b881fb02cd 0x20c05a86e1041e 0xcb4188838703c6 0xd8c1ba83a30942) (w 0x15dc1df83d700b2 0x37a041c0870192 0xd8c0418389077e 0x2f202cc08700b2)))))) (q (q (q (q (q (w 0x3440cf40838136 0x16602c858a810f 0x172a05ec5ef0c49 0x1b3410840b18162) (w 0x14ac0f485850b0e 0x1e4408f80b103ea 0x60405e87970b6a 0x13ec03b80010a06)) (q (w 0x54032832f005a 0x25c2e582f9062e 0x15da00ac0590b72 0x15dc04680b18bf2) (w 0x6042da81b501da 0x16e404b80010716 0x562bd8059002a 0x5600a802b0af5))) (q (q (w 0x2a426483fb00b9 0xc6c244817b002e 0x1bbc17c81950332 0x13ec08f80b28057) (w 0x1760f1802b0102 0x1df405482a10451 0x62417c831700d2 0x6e2034c1e30dde)) (q (w 0x3bc21e855b0936 0x914127857d0b0e 0x1742f780690412 0x2043cf84fb0a7a) (w 0x40f1802b00ca 0xcbc0168243012e 0x5402c85b905f2 0x6043c840018b16)))) (q (q (q (w 0xae10f87d6802b 0x64a000c69b0001 0x11ac106402d8252 0x1aec106405989aa) (w 0x1a614d827280bb 0x129a054c3af0c45 0x11cc21240b38876 0x32617c87f2817b)) (q (w 0x102420380230f51 0x39e0fe85b681bf 0xa52084c73f0b15 0x17208bc3930736) (w 0x5c2f8405d83fa 0x4b633e800c8247 0x51e1c3837b0bc1 0x11620aac4470955))) (q (q (w 0xbb41f441658ff2 0x2ce0df80b282cf 0x10a20bec4450cbd 0x35c204418b88e2) (w 0x96c0c5418d846a 0x67e23882948317 0x6620d3c4710eb1 0x7e433f407f80fe)) (q (w 0x9d20ebc4d709a6 0x1bcc08e41e18c1e 0x89605d81928423 0x7440398371061d) (w 0x17a2039c1850c3e 0x6ec00a41858302 0x62e21a818a802b 0x2320d3c435034d))))) (q (q (q (q (w 0x7b43e9408d8376 0x8a624b81b883a3 0x11cc08787d90c6d 0x84195410f8236) (w 0x180a08dc23b0c9a 0x472125c3f1085e 0x44200415182a2 0x9560bc819484a3)) (q (w 0xa5212dc4390c95 0x143c0424271846e 0x19840cc429b89ea 0x1bb2150c0c10a9e) (w 0x5ec11342a38a5e 0xf1c3ad42278332 0xd7e3d3866a8637 0x252171c2e307c1))) (q (q (w 0x574109436580d6 0xdae021878c86cf 0xd9a1b8c3ed0da1 0x5bc08e436783fa) (w 0x1f34113854e82df 0x80426c42278182 0xdce009829a8403 0x1a6429481490ac9)) (q (w 0x44115437d8f62 0x1f4213bc27704e6 0xa0a1c4c2770a72 0x9fa1e0c4490462) (w 0xa5201bc287006e 0x1d5a1f4c2e505d6 0x19414d43ef890a 0xfee17f832e87ef)))) (q (q (q (w 0x13b21f2c0b507c9 0x24c34943fd86a2 0xc0c1a4833e8803 0x10460ff86a48807) (w 0xa6a217c1ff0eb9 0x13ec2a2820906fe 0xad4245832e86ff 0x87436a44318e46)) (q (w 0x10ee01f81b88873 0xb8a21ec259067d 0xd3c21e42e38792 0x126419f443d8792) (w 0x11e41328422888b 0x11e60b1871e88d7 0x12ce36385030a55 0xfe15f803f0515))) (q (q (w 0x1d92112c1eb0449 0xde4146428b893a 0x5860b086c0893b 0x12d631e85030fc1) (w 0x1d9a25cc0910bcd 0x185c20644c389e2 0x6640ca80b90912 0x118c23e448983c6)) (q (w 0x11f63df83da88c7 0x119427383a30d01 0xd8c19744cd8836 0xa7c03444d985fe) (w 0xe3e152838e80d3 0x1f22276c2bb0bc1 0xbf418c44f580f6 0x141613584028a03))))))))) (q (q (q (q (q (q (q (q (w 0xba2283c2c704d5 0x94c20a42e9872e 0xf2c32e4253882e 0xf141c883e28a13) (w 0xa4c1e285048a17 0xe2c31d866e8a0b 0x12e61cc84b88a1b 0xcba254c3570951)) (q (w 0x1da2288c2ff0ffe 0x121c1994513878a 0x14560ff820c890f 0x1c8228bc38b0e21) (w 0x1f3228cc3ed101e 0xe0c1ef451b8c16 0x8c406c451d85b6 0x148622d84048a3f))) (q (q (w 0xcd228fc51f0ec1 0x99433a45238756 0x59e1cb81668a6b 0x39607285250f31) (w 0x4ae09581250429 0xb7a142c3070509 0xb7e1ef83db056a 0x1d42292c3c50f09)) (q (w 0xe54192453785ce 0xc1c04583248a83 0x84036800c864b 0x1b627786d28043) (w 0x150e1c0829907bd 0x151e1478293073d 0x2520acc15900b5 0xd943824553800e)))) (q (q (q (w 0x156e1a9876286cb 0x9aa105c45b0415 0x5622aec72b0ef6 0xfc134415985a2) (w 0x17142de403f857e 0xb2616482c7057f 0x1a5a168c53904ed 0xaf4139453981ba)) (q (w 0xaf61d882d709a6 0x9cc13c802904ad 0x11c12e83c084af 0xf061d485e08763) (w 0x1c92269c00b0aa5 0xacc21842d785ae 0x71c09881508863 0xa3c16384628263))) (q (q (w 0x1c6c0b680eb021e 0x113433481a90936 0x1c32075c1c104b6 0x1ba2087c2690596) (w 0xc342f9415184c6 0x6840d780748353 0x55c0dc40758302 0x9a20abc0f30d06)) (q (w 0xb340d7c2950d3e 0xc2c00583f1084e 0x6ac0d041c1861a 0xa520d5c181038e) (w 0xab411e81c7834e 0x16d40cd8409080e 0x125400483f100e6 0xc34038830b060e))))) (q (q (q (q (w 0x6ac0e0842480e3 0x1be1f8806f00e2 0x6e4166809d035d 0x12fc0058427084a) (w 0x604037849f0396 0xab40e3400b87e2 0x67406f8409080e 0x1d4045806b0b6a)) (q (w 0x72425f81cb0016 0xfc4037849f039a 0x1cec08e400b8302 0x1be00583f101e6) (w 0x6d408e819d0005 0x2c0c0806b02ae 0x692001c3f100de 0x1ae06a84070272))) (q (q (w 0xc03580bd0239 0x6041f8800b00de 0x63406f86928007 0xc3c103400b81ae) (w 0x117414981a5023a 0x634203826901be 0x1692037c00701ae 0x42d840718822)) (q (w 0x1c6038869b0b42 0x1a0c07a806f0019 0x6041f884250846 0x1ce237806f8006) (w 0x8c06f81510019 0xfc406a806b0812 0x1c2011c0030302 0x109c33e806b837a)))) (q (q (q (w 0x11940c083f101ea 0x1cc001800d00de 0x1c4035800a80e3 0x11940c083f100e6) (w 0x148414a400b80de 0x72c24f830504e2 0x1084134803d0372 0x1bcc39d811d0302)) (q (w 0x1ae238800b07e2 0x3d4037c0d70019 0x1ce326800c80e3 0x109c038c0f500e2) (w 0x2c1f8800300d6 0x3406b807280d7 0xfc4038842480e7 0x32005c00b0006))) (q (q (w 0x2c0358151031a 0x1ca005c00307e2 0x1ba2035c3f10006 0x8e40cf407184ce) (w 0x1bc2044073801a 0x8c08e860700e6 0x604213842301e6 0x2c038806b0006)) (q (w 0x181c108406f87e2 0x35c2048239052a 0xc0c08023001a 0x9941f8807100d6) (w 0xe216800b00de 0x1a3a005c0d50815 0x159c0a94023813e 0x134a035c181026a)))))) (q (q (q (q (q (w 0xc141938323072a 0xb041b185d880df 0x83426b84d50286 0x1734257864f054a) (w 0xa742f0407183c6 0x85410784cf0282 0x1722039c6c70a06 0x17342648059054a)) (q (w 0x12bc2658363095e 0x16635285b70582 0x1d634b87890ba5 0x1b2205ec2f507c9) (w 0xde43e240d7816a 0x37e2e083db07ba 0x79c10681250991 0x1164110827281eb))) (q (q (w 0x1e9209cc533056e 0x5460348627053a 0x4e415b800509f5 0xcbc17f83010bc2) (w 0x1f042b186ff066a 0x16296852f0a56 0xb8a09cc35508c1 0xc242894153869e)) (q (w 0x66e1e882c882af 0x148a0cec3d1057d 0x5843e5419f848a 0x6ae177806c82c3) (w 0x1df403c84530efd 0x6be0f18217062a 0xc6a0dac22f0415 0x1aa20e0c4ef0976)))) (q (q (q (w 0x53c21241c78bde 0x132a0a7c4930c5a 0xa520e5c4b106c6 0x1da20e6c2ed05ce) (w 0x2243bb42078796 0x82e21f876e8113 0x1bfa108c3c90a6d 0x106a11cc2b7056a)) (q (w 0xf9a0a2c1450296 0x720a5c3e30552 0x1aa00ec27f0556 0x36c00480070142) (w 0xc141c887408013 0x8f61d9853281b7 0x9961bd83870a95 0x1d603a85190c61))) (q (q (w 0x49e22b81270fd1 0x1eca073c3ad01cd 0x91436f426789de 0x5be0b9816e84d3) (w 0xa1a0b9c147098d 0x178211ac235009a 0x6c301429d8766 0xdba155c49901b2)) (q (w 0xe941fd42ad887e 0xa3422c87e4857f 0x1cc427442c78ac6 0x188a164c49505ee) (w 0xddc3708543053a 0x1b02165c15d053b 0xa7435a83b30e3a 0x1b1c2a183770c46))))) (q (q (q (q (w 0x2034263429d8702 0x84c22c813f0286 0x1b1c2f081fb0a32 0xb8e29985610dc2) (w 0xa32184c0670921 0x1cc1ef430b8862 0x106a039c38503d2 0x514109813f0286)) (q (w 0x4400b8102861b 0x5e22286d88023 0x16da01cc2cf0071 0xa7c31941038f7e) (w 0xb3e1a4850a853f 0x5e12f834f002d 0x15ea0e4c1c90239 0x28c2ee41f383e6))) (q (q (w 0x9fa051c4bb079e 0xf2c0e3430f84ba 0x54c20183a08637 0xa3c14982590792) (w 0x966000858082a7 0x11043a143278afe 0xd401981b686c7 0x19e4292871486df)) (q (w 0xa521bbc34f013a 0xd3c04f81570b9e 0xf8e1e287528743 0x7ac3f481290331) (w 0xf961ba87068253 0x162a1f3c3830fd5 0x9f42bd83fb885e 0x162a13ec3f10006)))) (q (q (q (w 0x79c29743f18d36 0xa841ba851a880f 0x58c0ae80de8543 0x10261d786e1042a) (w 0x1fa205c1e30541 0x160a03fc0c103da 0x1e3c2bd41ed8ce6 0x9f42c2857f043a)) (q (w 0x10743cd81bf0af2 0x7b4219858309e2 0x7b42eb84c283db 0x3aa0f6c5830942) (w 0x78c28d40eb88e6 0x16143e383810823 0x2cc0f6827d0af2 0x10cc20e857b0ece))) (q (q (w 0x143c13485268837 0x1fc414d80850082 0x5ec24680c10332 0xe141c181e30f9a) (w 0xd74188841106f2 0x161419683d704de 0x106c059857904fa 0x10cc20e857b0ece)) (q (w 0x914002404183da 0x2a42ea40058c92 0x1d9c0f684a10082 0x24400440418836) (w 0xe0402b40098302 0x604011861480af 0x7b41c08057037a 0x17ea011c581095e))))))) (q (q (q (q (q (q (w 0x10cc2bf8669085e 0x3aa011c5810046 0x243ce871b0196 0x7b41eb827d06ba) (w 0x10cc0de84ab0302 0xcb4355858d0013 0x15ec01181ed075a 0x1a3c3894057885e)) (q (w 0x1922042c18100d6 0x205c0428097033e 0x12bc1d6840f0b22 0x15c1ae80090d56) (w 0x10bc2bd81bd0956 0x9f4011832d075a 0x260f683d70866 0x13ac0f687bf0d55))) (q (q (w 0x17e42c740238082 0x2161c0847c80af 0xec34580570c55 0x1a242c78181037a) (w 0x8c042859d075a 0x7b40de864304b6 0x26004804109d6 0x162c004842f0af5)) (q (w 0xc8a004c04109d6 0x15ea011c303069a 0xc142a0403b8d5a 0x15e30d864e8083) (w 0xb60f5802d0991 0x17d2042c2710645 0x138423f80b3895a 0x5ee21a81aa81d7)))) (q (q (q (w 0x15ea0cfc4b90af5 0xe1432840918122 0x78c32841ab83c6 0xa4c1e7855c837b) (w 0x60e0c1857a83db 0x1782122c48f0059 0x484022425b904a 0x77c09582150c9e)) (q (w 0x4860f8857a808b 0x15ea065c0cb0af5 0x16d42bd412b8346 0x6860d0857a8347) (w 0x2520d2c1a50af5 0x22c2bd40958312 0x24e049857a8117 0x15ea067c0cf0af5))) (q (q (w 0x6042bd41bb8376 0x346068857a8303 0x70a06ac0d50af5 0x7bc2bd41c38312) (w 0x4d609a857a83df 0x15ea0f8c6bf0af5 0x17442bd4269866e 0xa6e38d857a84fb)) (q (w 0x15ea06cc18901b1 0x1e5c2bd43378e2e 0xeb630e857a86bb 0x15ea208c7b70af5) (w 0x6142bd441b8e26 0x2c6058857a830b 0x15ea00ac0150af5 0x2342bd4087810e))))) (q (q (q (q (w 0x6360c6857a811b 0x15ea192c3250af5 0xa142bd441d8fce 0xd960c48364850b) (w 0x15ea035c06b0af5 0x624037400b8016 0x10860c484d280df 0x15ea200c4010af5)) (q (w 0x137c2bd40038006 0x109e387857a8847 0x15ea155c1890555 0x18342bd44338a2e) (w 0x6260c4851e888b 0x48e04081230331 0x116c24182a70819 0x11861e58746854f))) (q (q (w 0x2161a483030109 0x1aca203c1d9080d 0x6e2231c3030696 0x16bc10781f50a72) (w 0x97c0f1856b0b56 0x2740c383cb0486 0xd3c19283410cf2 0xd3c3a6425f858a)) (q (w 0xc0c37b800d0606 0xd0a12fc25f069e 0x12bc3ef42c58502 0xa54181843c88e3) (w 0x97e12f8391072e 0x7ac07e81250fd1 0x2ec20940fd8176 0x116c22084048177)))) (q (q (q (w 0xa9422c4125845e 0xb6c1d48532845f 0xa1a209c3df07b6 0x1e8221ec44107d2) (w 0xe040de81e3035e 0x2004060822e835f 0xe7a0dec1150276 0xf7c2c1422f8552)) (q (w 0x9fc17782a985aa 0x11ce1ba84410462 0xdb43b080210e95 0x92c0da839f060a) (w 0x11cc196854704da 0x8c4244402187ae 0x1e8c0dac0770882 0x862c180210b02))) (q (q (w 0x13400c82ab0ec1 0x1dc24440198462 0x6400687790497 0x1104118802105e2) (w 0x494178839e8043 0x1d840c48499008e 0x84003842100de 0x252010c4410462)) (q (w 0xcac24c83070236 0x110411880210646 0x11c3b882948043 0xc1406c800d024a) (w 0xc8c32980890932 0x1be01084410462 0x36400682e50761 0x11041188307052a)))))) (q (q (q (q (q (w 0xa54172830e8113 0x2242e3876081b3 0x1bc1ce839501b2 0x46e11884410042) (w 0xe5408d80190879 0x1104118802100de 0x64142800c8033 0xbac01b40218462)) (q (w 0x126413e406f81b2 0x1bc01040d9831a 0x110400c80d90462 0xdd406d82a88043) (w 0x110406c800d006e 0x8c400c8323050a 0x1c1a00cc021060a 0x110411883050496))) (q (q (w 0xa5416a83df06ea 0x15da010c2e505d6 0x1ce4048806f870a 0xf7c1ba802107d2) (w 0xf92010c2d50462 0x78c244807900ee 0xa5206cc2310882 0x842c140db860a)) (q (w 0x6e2010c01906aa 0xce14180350066 0xd600c83550b05 0x103201ec03d0875) (w 0x22208dc45d01aa 0x1ca42064089860a 0x8c406c81e30172 0x6418f83750882)))) (q (q (q (w 0x11943df86fe8173 0xdd4313845308f6 0xd641a584f30b16 0x6401a802106aa) (w 0x14fc25940d98882 0x119420b825301c2 0x10720c4c3eb0dea 0xe8c0c484050166)) (q (w 0x168c1ef83db056a 0x1cd2059c0030b2e 0xc7c1ba80b306ea 0x8c4220811b0bde) (w 0x9bc190835d0696 0x6406c80350172 0xce01e80328167 0xa341f381970a5d))) (q (q (w 0x1fa41bc838303d6 0x168c2cb88010c4e 0xb343ea858b0c0a 0x6c14182430e5e) (w 0x117415881a7000e 0x36c04480d308a6 0x1014092849505ee 0x6d43e187070c06)) (q (w 0x641a584410462 0x1e05980350042 0xc416984650d49 0x17bc141858b07a6) (w 0x34019825d03ea 0x4940c6830701b6 0x841aa87c30e0e 0x8c4220811b0166))))) (q (q (q (q (w 0x641a580070302 0x17bc081858a8037 0xcc20d408983ea 0x110408d80210112) (w 0x6c1a581810462 0x1e00c8007006a 0x1aaa00cc4ef0ebd 0x12c41ef8073056a)) (q (w 0x95200dc3850996 0x55c135402183aa 0x1a92019c3510cee 0x201201ac46903fa) (w 0x54417e8279049a 0x116418e83170532 0x3d2039c62703ca 0x12da044c4af03fe))) (q (q (w 0x2ce2dd81650582 0x2e635d813f1019 0xce00482930065 0xb8a069c0d50635) (w 0x1e8206cc3a90766 0xe040f1877d00fa 0x1c5423a819c80fb 0x36e1cd8393052a)) (q (w 0x18ea081c1e30be1 0x1b7418b411b8626 0x40c0c8818f0236 0x9e415987328207) (w 0x13040c786e28237 0x3ec08d412587f2 0x4fe2f1867a8237 0xb420abc0b303ad)))) (q (q (q (w 0xb0a0c4c5450a96 0x63611c8467077a 0x4fa0c7c0010afd 0x6040dd8015030a) (w 0x5e21a8016802b 0x5c2be821d04ad 0x14fc2a6871d05c2 0x11542a285290bb2)) (q (w 0xe8c1e183bb08ca 0x16042db86a50c4e 0x103c0e785830002 0x6160b7863e827f) (w 0xc6209fc1f5027d 0xda4248817f00ce 0x78c0ec852b0cfe 0x1734234845508ae))) (q (q (w 0xfb42db86a50c4e 0x12bc0fa813f0b0e 0x49c36d814680cf 0xfb4352846708d2) (w 0x95a093c1f50b0e 0x14fc38e821d04ca 0x5c10485d90afa 0x1a941d184650582)) (q (w 0x1604093840f0b6e 0xe1c1bd85830002 0x5e0fa80670702 0x19e20780710005) (w 0x12c2bc874f0ae1 0x9840068559046a 0x11041a782ef0682 0x4fe4128172824f)))))))) (q (q (q (q (q (q (q (w 0x101c295856300e5 0x16ea039c1d9098a 0x1cc2e681cb070e 0x11a4093857d027e) (w 0x135c26a83a308ce 0x12bc000858101ea 0x19e2c280670b0e 0x19c039c7030b05)) (q (w 0x15f200bc1f5002e 0x1b1412183a702a2 0xe8c0d683470b06 0x16dc0d08303033e) (w 0x6041f880910b02 0x74c0f481e30aee 0x7d428184cb0a5a 0x5c2bf84af09a2))) (q (q (w 0x16040cf858280cf 0x7642bb83f107ce 0x83c26881e903c6 0x1a9423480f500ce) (w 0x5c2bf84af03ea 0x7c42ff857880cf 0x24435d8149002a 0xfc42bb82a30b02)) (q (w 0x74c0f481d903ce 0x1a9402c82c100e2 0x161c25784d10b6e 0x7d400b857f00ce) (w 0x5e0438578802b 0x764281831504a9 0x1d3c0c2857080cf 0x3540f780870af2)))) (q (q (q (w 0x191c2bb875d08ba 0xf341ba80ea810f 0x2c402d8159015a 0x13bc03080630062) (w 0x15dc02982f5016a 0x16e16b84128063 0x1861ef83d505bd 0x18e06f82d70781)) (q (w 0x131407c40ad8436 0xfb4368806108da 0x5ac0188583015a 0x13e42a885690a62) (w 0x15c428c8213080e 0x16141f68647023e 0x7640e98203010e 0x17bc2c3820f03c6))) (q (q (w 0x7d400a858b040a 0x15fc2f1825880c3 0x6ec046829b0162 0x21e0c08577040a) (w 0x1d3c2b8816f00c1 0x83c0f180870af2 0x162c10181f50c8e 0x13f416f4061802a)) (q (w 0x2442bf85430702 0xbcc097408d80ee 0xe0c03140ad886a 0x694056857d00b6) (w 0x1bc40ae8549011a 0x5bc01882130b06 0x7642bc874f0ae2 0x83c2bb808703a6))))) (q (q (q (q (w 0x80c10281f50c8e 0x162c23785ef023e 0xc2c28181002a 0x560fa875d00c2) (w 0x9cc00780290f75 0x4442bc400f84f2 0xc606885788053 0x15e202dc4970341)) (q (w 0x117423f406182aa 0x2360868578810f 0xa8a02bc0c100ad 0x4c1fb40ad8582) (w 0x1dc28680b08027 0x3562fd84a881a3 0x37e22a829f0da9 0x15e2075c4ef0ee9))) (q (q (w 0xd5417440f9889e 0x44612f8504821b 0x2e208fc4ef0635 0x12bc02e40b98286) (w 0x49e127818c80bb 0x125c09a81c900b5 0x4be226857880b7 0x15e20a1c1710af1)) (q (w 0x111c2bc40cb8196 0x5262218578828f 0x15e20aac4490af1 0x6fc2bc4159886e) (w 0x5c60ba857882d7 0x15e20b6c16d0af1 0x11c2bc40498092 0x33e0678578808f)))) (q (q (q (w 0x15e20b9c1bb0af1 0x3a42bc4107820e 0x3c6078857881d3 0x15e2077c0ef0af1) (w 0x1342bc40cd819a 0x4160828578809b 0x15e2076c0ed0af1 0x3dc0e1410b8216)) (q (w 0x7ac05d87e881ef 0x5d61bc86b08177 0xba0bfc6a10361 0xbe0c98227091e) (w 0x4720c2c4f10ce1 0xa520b6c14302da 0x52c34387470066 0x8420a5c35109e2))) (q (q (w 0x23c2e3418d86a2 0x6461cb8294811f 0x17ac3aa41938722 0x1cac1ca80a2832f) (w 0xcaa051c463032e 0x10a20cec39d046e 0xa2078c26301e2 0x8ec2fe402982e2)) (q (w 0x68601883ac833f 0x69619982bb0661 0x2be34680af0b65 0x42a0d3c12f0f15) (w 0xa20dac1b10262 0x203c27640298092 0x19fc26a85d30dfe 0xffa0ddc4af07da)))))) (q (q (q (q (q (w 0xa0a062c457018a 0x3e402682870672 0x3e423780f0837f 0x11d40cd848081e3) (w 0x70e065810a8337 0x5fe23b80e902fd 0x85c14a81cd055d 0x11740a184828393)) (q (w 0xc420641438292 0x81c3c141cd8292 0x116c0e641d58796 0x4cc0a741cd84e2) (w 0x1b6237806d029f 0x100c27382cd03a9 0x7961e583030692 0x6427284bb0529))) (q (q (w 0x11420f7c3cb03d7 0xb9c23a8481010e 0xbb422f847e810f 0x61c04a828a83e3) (w 0xb3c0b38294812b 0x1d120b3c3490d0e 0xf1c14a418786aa 0x4360868187079a)) (q (w 0xa5409c849509c5 0x4e600c84e7078e 0x108a0c3c0cf0255 0x27e0b980ed013e) (w 0x7f637081fb00c5 0x161a102c75d008a 0xe041ed854301b2 0x8462dd825a8413)))) (q (q (q (w 0x8262c182090afd 0x5c0d081d301a1 0x17c2068c09f02e6 0x193c2c28701024a) (w 0x12b40a181c90996 0xbb422f839b00aa 0x640f784e50522 0x78c27780150aee)) (q (w 0x161c08f81d10796 0x15600085810412 0xa9c14a82e70f01 0x49627781490062) (w 0x139421980b1084d 0x27c06880150b0a 0x32c1e584ef02e6 0x15f402a8209023e))) (q (q (w 0x15fa068c57f04b2 0x3641ed405580aa 0x3662c183810a86 0x9bc06c829d0b4d) (w 0xa405b40d981a2 0xd1400e812d022e 0x32c0a182ef01f2 0x60408f81730682)) (q (w 0xbbc277875308c2 0x34402a834f0796 0x1d4c1a780da803b 0x362014c3cb09de) (w 0x15fc0008581003a 0x1bd419e81b8803b 0x5437284250b86 0x740ac846f01de))))) (q (q (q (q (w 0xbb414a401d84b2 0x1d6c249806d08d6 0x1560e084ef0796 0x70a00ec01d0afd) (w 0x6c410185ef02da 0x5640c0817301de 0x32e27a855480db 0x150c31181750479)) (q (w 0x7ec10a81e70a5a 0xc72068c58303ee 0x592008c0110f5a 0x36626584c9070e) (w 0x91c05e821703c1 0x161c2be85770016 0xdd43a9813f0b0a 0x364263864f03d2))) (q (q (w 0xa5c0fb81fb02ca 0x12b424986a9003a 0x12ec14a84e708de 0x6427783cb09ca) (w 0x15f2005c0d103ea 0x13143a985870872 0xc2428040db86ea 0xfb434a861105fa)) (q (w 0x76406d85870022 0x1194237800b042a 0xf2c27284e7095a 0x7d4068801d09de) (w 0x10d40a7400b84b2 0x13bc237813702f6 0x1c7c005401185de 0x13bc0f5400b8426)))) (q (q (q (w 0x91c13a40d18796 0x4ec15285bb01f6 0x58c412850300ce 0x38a033c1e30dde) (w 0x14ac06c80cb090a 0x48c0b1815d00ce 0x76c35b406783c6 0x160c0b182ca8197)) (q (w 0x12d206dc00b003a 0x8742ed86fd0236 0x2f2071c22302ba 0x21c2c680bd822e) (w 0x56c00e84a10ae6 0x36c1e584ef0016 0x15d405e859281f7 0x128404380fb00ce))) (q (q (w 0x2c0b484ef02b6 0x74400e80db0796 0x164422e836280cf 0x74408f80670052) (w 0x36c277800b02b6 0x4f4029857080cf 0x12b406c40538242 0x13941c581dd03d2)) (q (w 0x57402980150aee 0x11741e580d302c6 0x13bc0b48067023e 0x7406d800b02b6) (w 0x35c2bb40538b0a 0x38c1ba838b0ae2 0x7406d800b02d2 0x144025864080cf))))))) (q (q (q (q (q (q (w 0x54c2b88341001a 0xa4177834f04c2 0x47c08c80670afa 0x740b484ef02b6) (w 0x14c06d83cb0016 0x11bc00a84e68017 0x2c06d84ef0796 0x18a005c57f04b2)) (q (w 0x304017401d83ee 0xbe29d82768053 0x1d3200dc1e90035 0x78c27484ad0bee) (w 0x12e0058303002a 0x1c52029c1930e99 0x65c05185dd0bda 0x1baa031c4630696))) (q (q (w 0x18c20881830352 0xcfc1f985dd0836 0x19e00383370ed2 0x83c0a0851d0039) (w 0x7602281e3042a 0x16ec40040878afa 0x21c2c140a3822a 0xb5403783de817b)) (q (w 0x8cc02682870b06 0xcfc1a0800d00c6 0x2f407c834b0ed2 0x1aa037c00b0606) (w 0x24c0c340bd8836 0x27c05e809d001a 0x2c037818102e6 0x1560ac805480df)))) (q (q (q (w 0xd94028804900bd 0x17bc0b68143016e 0x7940b385090406 0x81c283803909de) (w 0x7542ab83990806 0xd2412f830300aa 0x8fc00f805e8093 0x2dc092819b020e)) (q (w 0x106c0b681f30bfa 0x13841cc8049097a 0x141c14784750aae 0x1540ea81110072) (w 0xd24103840302ce 0xc0c03784ef04be 0x6c2bb401f8016 0x1c20585848073))) (q (q (w 0x7c04380498696 0x19a028c5830016 0x156181834b0d86 0x85410981fb080d) (w 0xb5c14685330de2 0x17e28e81750dc2 0x2c02a857d003e 0x14a00fc58300a2)) (q (w 0x27400685870a6a 0xd2418182070a12 0x754166804a80a3 0x100c12f8051081e) (w 0x81c284809d001a 0x2c00f83490606 0x106c3b280d08097 0xc0c10380150096))))) (q (q (q (q (w 0x7e005801f0692 0xf3c14a82970409 0x160a025c01f07a2 0x12e025801f0796) (w 0x27402d80930019 0x137426d81a302fe 0x27c03683f3083a 0xa5418181cd02e6)) (q (w 0x12c00f83d1079e 0xf2c2c1805f0016 0x4140d9404b803e 0x191c0fa80950372) (w 0x9fc19e80630aee 0x8b417581bf0c12 0x2c2be80f90696 0x7c1e883cf052a))) (q (q (w 0x1242be40518096 0x126028800b0096 0x106c2ee822f0589 0x1d9414283230122) (w 0x15f41a58337045a 0xf2c00583030092 0x7c1e883cf052a 0x3bc372401f8096)) (q (w 0x12e00f858a8093 0x14633f82010bc1 0x16ec29d822b0579 0x4ec3e68561017e) (w 0x5e440081db037a 0xde41c184af022a 0x146089805080a7 0x16c403186b90685)))) (q (q (q (w 0xd2c3aa834b0ad6 0x4bc0b5866880ab 0x18e0b581a680b7 0x16241c0805b0b42) (w 0x7f43ae405b885e 0x1542cc81e3038a 0x1560f1859f0b2a 0x128c2c282ad07f5)) (q (w 0x2401182170b0e 0x1543e3857f0047 0xcb41c083850706 0xca02ac05b06ea) (w 0x160a019c4f107c6 0x3ac1fd405580aa 0x634019829505da 0x162402a835106ea))) (q (q (w 0x1561c0857e8067 0x21202dc3810b41 0x16ea033c3c50792 0xc7426382fb0432) (w 0xf443b9406f8632 0x38405c8100810b 0x1860b58060810f 0x19e1e4819100cd)) (q (w 0x1abc04281ad0481 0x18042c5408589d6 0x15dc1ce8022812b 0xa542c180770356) (w 0x4bc04281d50676 0xc0c1a6862903da 0x10fc0d740238012 0x1612042c0230afe)))))) (q (q (q (q (q (w 0x161c03180850fc6 0x8c2bf857d0012 0x15dc05a8570810b 0x4bc060807f06d6) (w 0x82c1fe814b0b0a 0x15fc04285830796 0x16241fd857d0046 0x1d8c01980948047)) (q (w 0x8e2c4802306a6 0x170c01e8493021d 0xe3c2644033884a 0x1f0a01ec4af0b9a) (w 0x29c212849904f6 0x1fe07c846f01de 0x32042c1e30811 0x129a023c04d008e))) (q (q (w 0x17ba026c12f02d6 0x25600c84750266 0x103204ec3d90711 0x33422e82d50f6a) (w 0xfea053c2490286 0x1602031c58900c6 0xdf2042c023010a 0x18a05ac3a50756)) (q (w 0x1c2c24063810a 0x1d8c2be40858afa 0x18c2ea858907f6 0x13c4097879a8173) (w 0x161205ec5890b06 0xd5c252843f0542 0x2f42c484f103c6 0x2e62bf80b90b06)))) (q (q (q (w 0x18c2c184f10099 0x13dc20c404d8b12 0x6540af821f091a 0x92405c81e30be2) (w 0x242c380230b02 0x16ca026c04d0b12 0x20c1bf8063877e 0xe1c026807b0102)) (q (w 0x8c2c080b905f2 0x1362c480090b0e 0x8c2c085cb0171 0xac1dc85b28103) (w 0x1ec2c480090b0e 0x160417c83170102 0x18c05c804d0046 0x161c2c082f90106))) (q (q (w 0x8c05c85890012 0x1624278817c8047 0x6bc2c1402b8afa 0x15f422585850056) (w 0x1f405c85890046 0x175c3b6402b8172 0x15f4225802b0b06 0x9b2011c5890046)) (q (w 0x16fa015c27f006e 0x1a9201bc24906be 0x4a433f85e1028a 0x92409383b702a2) (w 0x7fc03840218042 0x20041c780ca809b 0xce019804880c7 0x1b5c0e583c300c5))))) (q (q (q (q (w 0x73c2c1404983b6 0x7c026858a80c7 0x1ee011858100e3 0x1625787c10009) (w 0x56407780150065 0xcb4026858b08de 0x9bc011858700f6 0x13636d85e08067)) (q (w 0x1ee25787f706f2 0x7fc2b6804908e1 0x78c2e682a50622 0x7c2c584af0c9e) (w 0x40c34240498046 0x75c05983ed043a 0x1ec024857f0dde 0x78c2e6864f054a))) (q (q (w 0x162c0198035095e 0x1f60118581003e 0x1f2040c3ed0189 0x160400f858b0112) (w 0x2ac01e407d8046 0x84299807b100e 0x5441db85cd006a 0x8c0008249024e)) (q (w 0x1a404e402183c6 0x9242df868d0c76 0x1fba01ec0230002 0x19440ca8083813a) (w 0x22601180010492 0x4c063808300f1 0x19401180010492 0x1bea009c03d0112)))) (q (q (w 0x11d400982c9004e 0x1dc0ce8041052a 0x4e01e82490112 0xb6c1c180a504e5) (w 0x15fc0098584804f 0xe4010858b002a 0x12841eb83610036 0x78c013832d04de)) (q (w 0xcc03e82490002 0xdcc0ca40138046 0x123c18086cb0cb2 0x4c05a85b30b7e) (w 0x78c124801b004e 0x1f401180010042 0x138066 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,15504023604),(2,2576135921423144832696806086656044),(3,15369674953),(4,2040039),(5,17114497145),(7,24181209923200708931395602),(8,1148544913673625790),(9,436889299586482216),(10,1564793),(11,125906698272808),(12,140202833731774),(14,6510157877),(15,17114521721),(16,4685936913317500461100),(17,983093),(20,250090185171618751255503347753),(21,574473699433001613256558190788),(22,67073766473773),(23,122407428963142300114427974),(24,125905154768936),(25,56079992397864),(26,8523669551),(27,77380661150554418940813334),(28,1278049),(29,56826302378620841930293300),(31,9408879935014238273736),(32,986407079945412756),(34,434221),(35,110510717607976),(36,7933059275047028826156),(37,14429438073),(38,4685878361574743588908),(39,8301940153461960220805),(40,314467903286734919235539517487),(41,314466089861084984796674170921),(42,14227873885),(43,59380406329385),(44,69825833975868),(45,1144030862041161821),(46,8523317295),(47,6510157865),(48,136904567357480),(49,1835135),(51,8449622218285310992597),(52,51132458672198),(53,101165137297460),(54,140203235115048),(55,302087596125706911221490745364),(56,118205620994101),(57,15033426005),(58,38084963802046451186876460),(61,38387195238943956710834220),(62,47283899375656),(63,77077544387103693200326696),(64,56631627259949),(66,14295007304),(67,572013780679335944),(69,117107988783156),(70,8560118003803140194344),(71,117108525670534),(72,117108525670452),(73,117107988668468),(74,9445881511202719924431),(79,118206560108584),(81,3689754181594427908149),(83,633895426261040314365682196520),(84,6510272597),(86,4095636603756207259692),(87,463918595878494268),(88,81922609283100),(89,314469716896847794659022716972),(93,571986292754423816),(100,454911396825079828),(101,6174498869),(103,90718635196456),(106,1148554809278373940),(107,9408852909568585605265),(108,36875927229899889306877996),(111,67077122334797),(114,2211037692068312745356950201761798),(115,69825498636335),(116,11745419304),(118,11208286248),(119,15503515688),(120,1148544912062472232),(122,8187789357),(123,136351857418281),(124,15638011944),(126,571986292754423846),(132,136904567095422),(133,8560118009300832780328),(134,9445881507353623863456),(147,69825901289551),(149,828760198978109492),(152,12819341489),(154,828760199582089268),(155,1153061709118496958),(156,77380661366794279720657086),(157,3959857188),(162,56629546967087),(163,136904835899432),(164,15638241320),(168,69824156344390),(170,128108474212392),(171,2576168109980376840815651338960940),(176,27203819665191654587318321),(178,4021840609816753848364),(181,16711622696),(183,12483698833),(184,11879456808),(185,12415565864),(186,794715),(189,1148544913673625776),(192,1466420),(194,136904298897592),(196,2028478672056640181063602672287760),(197,127007486189734),(199,14228070487),(201,123709890928846),(206,8449581680390233628820),(207,8449581681490282053765),(208,1031425479670136872),(210,47834259382294),(211,140204444155944),(218,70124671235668553455927336),(221,38387195256956705952972844),(222,1639361395613409321),(224,140203236532443),(227,140754602934444),(248,9445804946159421489325),(249,9408969982263881269300),(261,136904567431383),(264,3689754181594427801644),(274,29140413947945),(276,138001461330070),(290,67075779764269),(296,454917440850173957),(300,14362288213),(303,123709488275657),(307,9408852909568586064073),(308,9408960999258379182132),(315,97926681115946059326627910),(320,65289669010057028514799751),(332,5704917069),(333,7859141735599918260276),(335,8187912261),(351,53332421566534),(355,15052993570844210462764),(364,29319771904421380357455889),(366,6510190609),(389,15053007084392475664460),(390,6912786479),(402,990910679572701236),(403,14363033721),(418,1148545463630962895),(435,8523210793),(439,104465953792135),(440,56631627620431),(443,1013428127350202515),(464,1013428127350202503),(475,572013783632502857),(503,554003234219024457),(509,2080821),(512,8449568153646620778548),(515,27448025134),(525,117107988676660),(527,1040432),(533,589329282504707858800415850583),(535,1040437),(536,56630687965263),(546,136904768684084),(568,4685936907269448351788),(572,368681),(579,67625804152854),(590,1837521980522872908),(593,463926291520200745),(614,633902376145341799963143225382),(620,51133398310982),(635,31131795439656287464644612),(638,454914145604149268),(639,222652312633348),(648,59379735519302),(650,8523317296),(653,454914143926263849),(654,6510190665),(658,1013430327178879126),(662,222105241501740),(663,224854020571180),(665,222657145061452),(679,454900949786730537),(685,140204444410057),(687,9445804950009323200717),(693,1040444),(717,9371972920119111884869),(731,8523595838),(733,4021840617514677665836),(735,463922444504735766),(736,6510329933),(742,8523579452),(746,119305065365576),(752,3320765255823988736044),(757,121510330744989),(758,7969952819276588228755),(765,16711622708),(770,572010484829143110),(775,109960826789897),(776,31131979875570177766735876),(777,4026867729),(797,6174695484),(798,50583239688252),(807,8188166197),(810,137454121820307),(813,3763397025106856566790),(814,1013431976379195542),(817,8523522077),(821,495452589698629654),(822,136904298913976),(838,463918595878494230),(840,463918596079820822),(842,60480052568102),(844,463926292795432998),(845,1040471),(846,8523409190730717003911),(850,8523726910),(851,2751701009),(860,14429642884),(861,69827176046639),(864,3320778767723590647824),(877,1040443),(880,59),(887,6107603004),(901,8523620444),(908,136903694819512),(922,6510313559),(926,6510272592),(927,140204444524728),(935,4161085457),(945,140204444418249),(963,8560302678878136598664),(981,1148554809278390456),(983,1130524467044843668),(984,495452590638293065),(988,67075914219597),(998,454896551270432809),(1009,3800484189480675614761),(1012,8523710524),(1014,495452590168531017),(1016,454917443333464069),(1019,572024229798355023),(1022,104465954127911),(1024,7248240693),(1035,8188108845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1fb414a84650abd 0x29c0e383a3078e 0x138a00dc4ef0292 0x1a6423280dd0452) (w 0x25c00d85850f62 0x160c2778019006e 0x54010858b0026 0x4e011803300fa)) (q (w 0x6e25782450c09 0x8a009c0450025 0x14c065402180e2 0x1f8c3778156804f) (w 0xa9403d80490afe 0x78c01a864f0b9a 0x162c25780210026 0x860118581003e))) (q (q (w 0x162c0b181df0a29 0x840118581003e 0xa9400240218026 0x1fa42e6805d03f2) (w 0xb9c04a400580b2 0xce277803f085a 0x1dc00a87af026d 0x146c0cc821706ea)) (q (w 0xcc2c280c10a9e 0x9bc00e858309de 0x78c2c3857f065a 0x8401180130002) (w 0x3f40bb87fc803b 0x164002802d03ea 0x3dc00e858b095e 0x4c01084a103c6)))) (q (q (q (w 0x9c29640058046 0x76011800101ce 0x28c02180870bc1 0x6ea013c1510312) (w 0x7401380c10276 0xedc09381510a66 0x7612480230002 0x59413b85110615)) (q (w 0x14f412480230002 0x10c401740278a5e 0x13640de85bb0ac2 0x4065880100d2) (w 0x1332016c2490046 0x10c0c4402f8492 0x7404080bb0036 0x41db812702a2))) (q (q (w 0x83200dc2490046 0xfba00ec15d028a 0x1a42b484cb08da 0xb4013852f0512) (w 0x13da00dc01b0492 0x128c34c87cd0442 0x123c057401b8036 0x78c00e801b044a)) (q (w 0x4c01080050492 0x17ac047807e800b 0x4e077818b01e2 0x127200dc00b0b41) (w 0x10c41ee401d8706 0x8b414a40218756 0x64a013c02b078e 0x3e40038267068a))))) (q (q (q (q (w 0x146c15280288057 0xa600081e300ae 0x1604011801f07f5 0x1a74119800c805b) (w 0xd5407c80470f0e 0x5c42f680b68067 0xcc1a28295021a 0x704277817b06aa)) (q (w 0xe2019c00701f2 0x2c01985830026 0x162c01180050afa 0xd140134013885e) (w 0x1c34d858b0056 0x160c19382ef06aa 0x3e4016832d0046 0x1e00980050afa))) (q (q (w 0x854370838302c1 0x1cd439e802102ea 0x161c003800503c6 0xa2003c02d0026) (w 0x8c003802d000a 0x1c042818e800f 0x160118005005a 0x684200808b0019)) (q (w 0x140c08173013e 0xc40aa81b4800f 0x1400b81730302 0x14049819e8027) (w 0x197429280668043 0x3b400940238692 0x5cc0d0857d0836 0x3b420d4013800a)))) (q (q (q (w 0x5cc0d08015036e 0x3942644027800a 0x121c245863b0582 0x92434680250cd6) (w 0x161c0e9841b0b7e 0x5cc00b81a1012e 0x160400980270006 0x162a003c005000e)) (q (w 0x4e2c0801f00c6 0xd2401086b90045 0x212009c5810026 0xafc108401f87ea) (w 0xac428e8479061a 0x2440ce8041052a 0x1c2c3824907ea 0xe4002801f0006))) (q (q (w 0x160c00f826f06c2 0x132010c013065a 0xc3409383b702a2 0x13bc01740238492) (w 0x8c2c581b901ba 0x1400a818108f2 0x140018587004b 0x183c06b858a804f)) (q (w 0x85c23c82750046 0x9bc04883990652 0x622011c0050492 0x7a435384cb071a) (w 0xbdc17f80230aee 0x19ac24383a30582 0x9c04b85bf0d1a 0xf5c00f85870492)))))) (q (q (q (q (q (w 0xc441fa80030042 0x1e0028013000e 0x42c046813106dd 0x4e00280ed02e6) (w 0x101a003c0070b11 0xde400e81d900a2 0xed4385856b0706 0x161c2c584af0fee)) (q (w 0x1c2fd873f0012 0x6142c1401d800a 0x1400e80070bf6 0x76002812a800f) (w 0x60200fc0050125 0x142fd4021800a 0x9e00281348047 0x7ca014c0050075))) (q (q (w 0x14134402b800a 0xbe002829a805b 0xc92019c0050161 0x140354035800a) (w 0xe6002841a806f 0x1112001c0050005 0x14018403b800a 0x3e002800e8063)) (q (w 0x35201ec005019d 0x140b9403f800a 0x5e00280168083 0x27a021c0050341) (w 0x140364045800a 0x1fa437780b2800b 0x2b2023c2c7080e 0x16dc35281d903ce)))) (q (q (q (w 0x13c006404980b2 0x13e1a88060809b 0xa6403782fd001d 0x11c1c387b9053e) (w 0x1a942db80f508ce 0x6c2cf400f895e 0x11e02785828037 0x13e2c4800b0b15)) (q (w 0x13a028c0070afd 0x5c0e980070b9a 0x11c385858a80a7 0xcc1c580530e7e) (w 0x1440208043008a 0x1cfc331858a808b 0x16240a380130066 0xc4028804504b2))) (q (q (w 0x4e0208043002e 0x15c41bb83a10099 0x1d3c0ad82970afa 0x7fc20f8471001e) (w 0x3640f485770b0e 0x1b6c25783f508f2 0x18c028800306ce 0x1c02740038026)) (q (w 0x1cc2c540038006 0xc01180510e7e 0x1602001c0030416 0x6a007c0030d36) (w 0xc2c080070d36 0x1c0008588800f 0x422001c0030b02 0xe0018023001e))))) (q (q (q (q (w 0x1e00f803d0039 0x3e31e81d30051 0xea009c3530e31 0x8c33640178896) (w 0x7e0018584803b 0xeec02480df0bc1 0x1a942db86bb0582 0x205c36d81ff083e)) (q (w 0x3fa014c01f095e 0x13fc32d80c304a2 0x12c2c040318a5a 0xac32a40338052) (w 0x3b40178039001a 0x542c581b101d2 0xa40108041000e 0x1c000801a800f))) (q (q (w 0xc20783f30066 0x2a000c5890052 0xa41f985af000e 0x540d840078006) (w 0x104010800701de 0x142d640078002 0xa400080070b62 0x16014858a8003)) (q (w 0x6000816b034e 0xb62003c0330b11 0x76416e873d02ea 0x1b02005c0010c26) (w 0x2c39e81750b82 0x7ec0a6400b875e 0x6e401880dd02ba 0x25c04d80990916)))) (q (q (q (w 0xadc1598335065e 0x1cf400583710572 0x401083af0dc2 0x16242c2801508f2) (w 0xc0008583000e 0x12ac225857c800f 0x1c25080230baa 0x8b414080a0800f)) (q (w 0x37412182950372 0xfb434a8415078e 0x161c232803507c2 0x6400881390326) (w 0x1d8c2c48021002a 0x97c1aa82ef09de 0x1c002857d0b0a 0x160a003c57f0006))) (q (q (w 0x2e003800100be 0x184404b83010349 0x1a6401287f100ea 0x161423c83ed0492) (w 0xc01480010066 0x5bc3078100801b 0x3cc08e81f102b6 0x12f41d1842b01ba)) (q (w 0x4dc27382950926 0x13bc010846f0382 0x32000c0010032 0xcc00085870dc2) (w 0x15fc01f8589002a 0x2c003826f000a 0x1601187aa8003 0x13c003c3110001))))))) (q (q (q (w 0x166c007400b8052 0x16ac011805b0026 0x1c00180010052 0x3400e85a8801b) (w 0x13f2006c00b0052 0x160c2c2857d00aa 0x1dc00180070002 0x71c0108023004e)) (q (w 0x2c275855b005a 0x340028003001a 0x2a42c140038016 0x1600080030b02) (w 0x5a001c0030b01 0x16002800b06b6 0x25c01b80770191 0x2c2be80230d22))) (q (w 0x4001801f000a 0x580090b0e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h76 h79 h91 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u15 Z1573 15),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u1 Z3 1)⟩,⟨Z479,Z1866,(R u120 Z2910 120),Z479⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3327,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u62 Z2341 62),(R (R Z3930 u12 12) u76 76),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z69 65),Z1728,Z2639,(R u65 Z69 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R u37 Z1911 37),Z3052,(R (R Z560 u76 76) u79 79)⟩,⟨(R u21 Z1077 21),Z2156,Z3501,(R u21 Z1077 21)⟩,⟨(R Z1337 u122 122),(R Z2380 u126 126),Z4123,(R Z1337 u122 122)⟩⟩,⟨⟨Z151,(R Z1763 u97 97),(R u120 Z2685 120),Z151⟩,⟨Z898,(R u37 Z1972 37),(R u62 Z3166 62),Z898⟩,⟨(R u21 Z1131 21),(R Z2219 u123 123),Z3661,(R u21 Z1131 21)⟩,⟨Z1435,(R u15 Z2401 15),Z1435,Z1435⟩⟩,⟨⟨Z403,Z1800,Z2798,Z403⟩,⟨Z943,(R Z2035 u56 56),(R Z3258 u123 123),Z943⟩,⟨(R u32 Z1190 32),(R Z2274 u76 76),Z3816,(R u32 Z1190 32)⟩,⟨(R u32 Z1512 32),Z2482,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1608 32),(R Z2591 u122 122),(R u65 Z21 65)⟩,⟨Z492,(R u37 Z1873 37),(R u57 Z2925 57),Z492⟩,⟨Z1036,(R u121 Z2102 121),Z3353,Z1036⟩,⟨Z1288,Z2347,(R (R Z3937 u12 12) u76 76),Z1288⟩⟩,⟨⟨(R u1 Z92 1),(R Z1735 u33 33),(R Z2645 u123 123),(R u1 Z92 1)⟩,⟨Z689,(R u101 Z1933 101),(R (R Z3101 u122 122) u123 123),Z689⟩,⟨(R u21 Z1083 21),(R Z2168 u122 122),Z3519,(R u21 Z1083 21)⟩,⟨(R u91 Z1369 91),(R u15 Z2386 15),Z4140,(R u91 Z1369 91)⟩⟩,⟨⟨Z179,Z1773,Z2689,Z179⟩,⟨(R Z908 u17 17),(R u101 Z1987 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z908 u17 17)⟩,⟨(R u21 Z1142 21),Z2250,Z3670,(R u21 Z1142 21)⟩,⟨(R u85 Z1482 85),Z2413,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1813 u97 97),Z2824,(R u1 Z420 1)⟩,⟨(R u91 Z967 91),Z2048,(R Z3263 u123 123),(R u91 Z967 91)⟩,⟨(R u32 Z1199 32),(R u37 Z2287 37),Z3825,(R u32 Z1199 32)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z2487,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2610,(R u1 Z39 1)⟩,⟨Z504,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z504⟩,⟨Z1041,Z2117,Z3415,Z1041⟩,⟨Z1305,Z2356,Z3953,Z1305⟩⟩,⟨⟨(R u65 Z115 65),Z1752,Z2677,(R u65 Z115 65)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1958,(R u62 (R u57 Z3111 57) 62),(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3545,(R u85 Z1104 85)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2390,Z4166,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z285,Z1785,Z2697,Z285⟩,⟨Z924,(R u101 Z2000 101),Z3211,Z924⟩,⟨(R u85 Z1157 85),Z2255,Z3696,(R u85 Z1157 85)⟩,⟨Z1496,Z2425,Z1496,Z1496⟩⟩,⟨⟨(R u65 Z447 65),Z1822,(R u120 Z2838 120),(R u65 Z447 65)⟩,⟨Z972,Z2055,(R u120 Z3307 120),Z972⟩,⟨(R u120 Z1221 120),(R u101 Z2320 101),(R (R Z3895 u12 12) u76 76),(R u120 Z1221 120)⟩,⟨Z1543,(R u121 Z2516 121),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1723,(R (R (R Z2618 u52 52) u59 59) u179 179),(R u65 Z63 65)⟩,⟨(R u15 Z525 15),(R u37 Z1906 37),(R u121 Z2942 121),(R u15 Z525 15)⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3491,(R u85 Z1060 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2368,Z4111,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z127 65),Z1757,Z2681,(R u65 Z127 65)⟩,⟨Z883,(R u37 Z1962 37),(R u57 Z3124 57),Z883⟩,⟨(R u85 Z1111 85),Z2201,Z3635,(R u85 Z1111 85)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u15 Z2395 15),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R Z323 u5 5),Z1796,(R (R Z2776 u53 53) u56 56),(R Z323 u5 5)⟩,⟨(R Z930 u81 81),Z2020,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),Z2263,Z3773,(R u85 Z1171 85)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z2437,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨Z466,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2849,Z466⟩,⟨Z990,(R u57 Z2067 57),Z3319,Z990⟩,⟨(R u57 Z1242 57),(R u62 Z2332 62),(R (R Z3922 u12 12) u76 76),(R u57 Z1242 57)⟩,⟨(R u32 Z1557 32),Z2548,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1592 91),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u1 Z9 1)⟩,⟨(R Z480 u12 12),Z1867,(R u120 Z2911 120),(R Z480 u12 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z2093 121),Z3328,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R u62 Z2343 62),(R (R Z3931 u12 12) u76 76),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z70 65),Z1729,(R Z2641 u123 123),(R u65 Z70 65)⟩,⟨Z651,(R u37 Z1912 37),Z3097,Z651⟩,⟨(R u21 Z1078 21),(R Z2164 u122 122),Z3505,(R u21 Z1078 21)⟩,⟨(R Z1338 u122 122),Z2382,Z4126,(R Z1338 u122 122)⟩⟩,⟨⟨Z160,Z1765,(R u120 Z2686 120),Z160⟩,⟨Z899,(R u37 Z1974 37),(R u62 Z3168 62),Z899⟩,⟨(R u21 Z1133 21),(R Z2220 u123 123),Z3663,(R u21 Z1133 21)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u15 Z2402 15),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z405,Z1801,(R (R Z2804 u117 117) u126 126),Z405⟩,⟨Z946,Z2042,(R Z3259 u123 123),Z946⟩,⟨(R u32 Z1193 32),(R u37 Z2278 37),Z3817,(R u32 Z1193 32)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z2484,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R Z2592 u122 122),(R u65 Z25 65)⟩,⟨Z495,(R u37 Z1879 37),(R u57 Z2926 57),Z495⟩,⟨Z1037,(R u121 Z2106 121),Z3388,Z1037⟩,⟨Z1293,(R u62 Z2348 62),(R (R Z3939 u12 12) u76 76),Z1293⟩⟩,⟨⟨(R u1 Z102 1),(R Z1737 u33 33),(R Z2646 u123 123),(R u1 Z102 1)⟩,⟨Z690,(R u101 Z1936 101),(R (R Z3102 u122 122) u123 123),Z690⟩,⟨(R u21 Z1085 21),(R Z2169 u122 122),Z3521,(R u21 Z1085 21)⟩,⟨(R u91 Z1372 91),Z2387,Z4147,(R u91 Z1372 91)⟩⟩,⟨⟨Z180,Z1774,(R u120 Z2690 120),Z180⟩,⟨Z920,(R u101 Z1995 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z920⟩,⟨(R u21 Z1144 21),Z2251,Z3689,(R u21 Z1144 21)⟩,⟨(R u85 Z1488 85),Z2414,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1814 u97 97),(R (R Z2829 u53 53) u56 56),(R u65 Z434 65)⟩,⟨Z969,(R u120 Z2049 120),(R u120 Z3295 120),Z969⟩,⟨(R Z1205 u56 56),(R u37 Z2290 37),Z3854,(R Z1205 u56 56)⟩,⟨(R u62 Z1518 62),Z2488,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2613,(R u1 Z43 1)⟩,⟨Z505,(R u101 Z1895 101),(R u121 Z2939 121),Z505⟩,⟨(R u21 Z1044 21),Z2124,Z3417,(R u21 Z1044 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2359,Z3954,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z116 65),Z1753,(R u120 Z2678 120),(R u65 Z116 65)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u37 Z1959 37),(R u62 (R u57 Z3112 57) 62),(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3557,(R u85 Z1106 85)⟩,⟨(R (R u91 Z1390 91) u123 123),(R u15 Z2391 15),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨Z287,(R Z1787 u33 33),Z2753,Z287⟩,⟨Z925,Z2009,(R (R (R Z3232 u59 59) u64 64) u191 191),Z925⟩,⟨(R u85 Z1166 85),Z2257,Z3742,(R u85 Z1166 85)⟩,⟨Z1500,(R Z2431 u79 79),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2839 120),(R u65 Z450 65)⟩,⟨(R u91 Z980 91),(R u120 Z2056 120),(R (R Z3313 u96 96) u126 126),(R u91 Z980 91)⟩,⟨(R u120 Z1224 120),Z2325,Z3906,(R u120 Z1224 120)⟩,⟨(R (R Z1550 u96 96) u126 126),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z64 65)⟩,⟨(R u15 Z530 15),(R u37 Z1907 37),(R u121 Z2943 121),(R u15 Z530 15)⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3493,(R u85 Z1066 85)⟩,⟨Z1325,Z2370,Z4113,Z1325⟩⟩,⟨⟨(R u65 Z128 65),Z1758,Z2682,(R u65 Z128 65)⟩,⟨Z894,(R u37 Z1969 37),(R u121 Z3143 121),Z894⟩,⟨(R u85 Z1112 85),Z2203,Z3639,(R u85 Z1112 85)⟩,⟨(R u91 Z1422 91),(R u15 Z2398 15),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1797,(R u120 Z2791 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R Z932 u81 81),Z2022,Z3240,(R Z932 u81 81)⟩,⟨Z1182,Z2266,Z3774,Z1182⟩,⟨(R u62 Z1507 62),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z469,Z1846,(R u120 Z2906 120),Z469⟩,⟨Z1001,(R u57 Z2070 57),Z3321,Z1001⟩,⟨(R u57 Z1245 57),(R u62 Z2335 62),(R (R Z3923 u12 12) u76 76),(R u57 Z1245 57)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z2560,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1597 91),(R Z2588 u122 122),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z481 u12 12),Z1869,(R u57 Z2923 57),(R Z481 u12 12)⟩,⟨Z1023,(R u121 Z2096 121),Z3351,Z1023⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u62 Z2345 62),(R (R Z3932 u12 12) u76 76),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z88,Z1732,(R Z2642 u123 123),Z88⟩,⟨Z677,(R u37 Z1913 37),(R (R Z3099 u122 122) u123 123),Z677⟩,⟨(R u21 Z1080 21),(R Z2166 u122 122),Z3506,(R u21 Z1080 21)⟩,⟨(R Z1339 u122 122),Z2383,Z4132,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z163 u12 12),Z1770,Z2687,(R Z163 u12 12)⟩,⟨Z901,(R Z1983 u167 167),(R u62 Z3178 62),Z901⟩,⟨(R u21 Z1140 21),(R Z2221 u123 123),Z3665,(R u21 Z1140 21)⟩,⟨(R u21 Z1455 21),Z2409,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1808,Z2806,(R u1 Z408 1)⟩,⟨(R (R Z957 u17 17) u27 27),(R u120 Z2043 120),(R Z3260 u123 123),(R (R Z957 u17 17) u27 27)⟩,⟨Z1194,(R u37 Z2284 37),Z3820,Z1194⟩,⟨(R u32 Z1514 32),Z2485,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z502,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2927 57),Z502⟩,⟨Z1039,(R u121 Z2109 121),Z3390,Z1039⟩,⟨Z1294,(R u62 Z2349 62),Z3949,Z1294⟩⟩,⟨⟨(R u1 Z103 1),Z1749,(R u120 Z2674 120),(R u1 Z103 1)⟩,⟨Z723,(R u101 Z1937 101),Z3105,Z723⟩,⟨(R Z1102 u150 150),Z2170,Z3524,(R Z1102 u150 150)⟩,⟨(R u91 Z1373 91),Z2388,Z4151,(R u91 Z1373 91)⟩⟩,⟨⟨Z183,Z1775,(R u120 Z2691 120),Z183⟩,⟨Z922,(R u101 Z1996 101),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z922⟩,⟨(R Z1154 u151 151),Z2252,Z3690,(R Z1154 u151 151)⟩,⟨(R u85 Z1490 85),Z2416,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1817 u97 97),(R (R Z2830 u53 53) u56 56),(R u65 Z440 65)⟩,⟨(R u91 Z970 91),(R u120 Z2051 120),Z3296,(R u91 Z970 91)⟩,⟨(R u120 Z1215 120),(R u101 Z2310 101),Z3866,(R u120 Z1215 120)⟩,⟨(R u62 Z1519 62),(R u57 Z2490 57),(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u1 Z44 1)⟩,⟨(R Z506 u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2940 121),(R Z506 u76 76)⟩,⟨(R u21 Z1046 21),Z2135,Z3418,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2362,Z3958,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z117 65),Z1754,(R u120 Z2679 120),(R u65 Z117 65)⟩,⟨Z818,(R u37 Z1960 37),(R u57 Z3117 57),Z818⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613,(R u85 Z1107 85)⟩,⟨(R (R u91 Z1391 91) u123 123),(R u15 Z2392 15),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z293,(R Z1788 u33 33),(R u62 Z2770 62),Z293⟩,⟨Z927,Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191),Z927⟩,⟨(R u85 Z1168 85),Z2260,Z3756,(R u85 Z1168 85)⟩,⟨(R u32 Z1501 32),(R Z2433 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z455,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2840 120),Z455⟩,⟨(R u91 Z982 91),(R u120 Z2057 120),Z3317,(R u91 Z982 91)⟩,⟨(R u120 Z1227 120),Z2329,Z3911,(R u120 Z1227 120)⟩,⟨Z1553,Z2541,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1726,Z2630,(R u65 Z65 65)⟩,⟨(R u91 Z554 91),(R u37 Z1908 37),(R u121 Z2944 121),(R u91 Z554 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1328,Z2373,Z4114,Z1328⟩⟩,⟨⟨(R u65 Z129 65),(R Z1760 u97 97),Z2683,(R u65 Z129 65)⟩,⟨Z896,(R u37 Z1970 37),(R u121 Z3144 121),Z896⟩,⟨Z1128,Z2214,Z3641,Z1128⟩,⟨(R u91 Z1424 91),Z2399,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1798,(R u120 Z2792 120),(R (R Z377 u16 16) u136 136)⟩,⟨Z936,Z2026,Z3253,Z936⟩,⟨(R u32 Z1187 32),(R Z2271 u76 76),Z3810,(R u32 Z1187 32)⟩,⟨(R u62 Z1510 62),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z477,Z1849,(R u120 Z2908 120),Z477⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2074 57),Z3322,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1254 57),Z2336,(R (R Z3928 u12 12) u76 76),(R u57 Z1254 57)⟩,⟨(R u32 Z1562 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1603 u79 79) u96 96),(R Z2589 u122 122),(R u65 Z19 65)⟩,⟨Z491,Z1870,(R u57 Z2924 57),Z491⟩,⟨Z1035,(R u121 Z2100 121),Z3352,Z1035⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u62 Z2346 62),(R (R Z3933 u12 12) u76 76),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1734 u33 33),(R Z2644 u123 123),(R u1 Z90 1)⟩,⟨Z678,(R u101 Z1932 101),(R (R Z3100 u122 122) u123 123),Z678⟩,⟨(R u21 Z1081 21),(R Z2167 u122 122),Z3517,(R u21 Z1081 21)⟩,⟨(R Z1340 u122 122),Z2385,Z4134,(R Z1340 u122 122)⟩⟩,⟨⟨Z177,Z1771,Z2688,Z177⟩,⟨(R Z906 u17 17),(R u101 Z1985 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z906 u17 17)⟩,⟨(R u21 Z1141 21),(R Z2222 u123 123),Z3668,(R u21 Z1141 21)⟩,⟨(R u85 Z1475 85),Z2411,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z414 1),Z1811,Z2823,(R u1 Z414 1)⟩,⟨(R (R Z962 u17 17) u27 27),(R u120 Z2045 120),(R Z3262 u123 123),(R (R Z962 u17 17) u27 27)⟩,⟨(R u32 Z1196 32),(R u37 Z2285 37),Z3823,(R u32 Z1196 32)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z2486,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2594,(R u1 Z37 1)⟩,⟨Z503,(R u101 Z1889 101),(R u57 Z2928 57),Z503⟩,⟨Z1040,(R Z2112 u97 97),Z3412,Z1040⟩,⟨Z1296,Z2351,Z3950,Z1296⟩⟩,⟨⟨(R u1 Z104 1),Z1750,Z2676,(R u1 Z104 1)⟩,⟨(R u15 Z743 15),Z1957,(R u62 (R u57 Z3106 57) 62),(R u15 Z743 15)⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525,(R u85 Z1103 85)⟩,⟨(R u91 Z1375 91),(R u15 Z2389 15),Z4153,(R u91 Z1375 91)⟩⟩,⟨⟨Z284,Z1782,(R u120 Z2692 120),Z284⟩,⟨Z923,(R u101 Z1997 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z923⟩,⟨(R u85 Z1156 85),Z2254,Z3694,(R u85 Z1156 85)⟩,⟨(R u85 Z1493 85),Z2420,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1818,(R u120 Z2837 120),(R u65 Z441 65)⟩,⟨(R u91 Z971 91),(R u120 Z2054 120),(R u120 Z3298 120),(R u91 Z971 91)⟩,⟨(R u120 Z1218 120),(R u101 Z2316 101),Z3868,(R u120 Z1218 120)⟩,⟨Z1532,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),(R u1 Z45 1)⟩,⟨Z512,Z1905,(R u121 Z2941 121),Z512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z4024,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),Z1755,(R u120 Z2680 120),(R u65 Z118 65)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u37 Z1961 37),(R u57 Z3118 57),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R u85 Z1109 85),Z2197,Z3632,(R u85 Z1109 85)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2394,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1791 u33 33),(R u62 Z2771 62),(R u15 Z308 15)⟩,⟨Z929,Z2016,(R (R (R Z3234 u59 59) u64 64) u191 191),Z929⟩,⟨(R u85 Z1170 85),Z2261,Z3765,(R u85 Z1170 85)⟩,⟨(R u32 Z1503 32),Z2435,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z459,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2841 120),Z459⟩,⟨Z989,Z2064,Z3318,Z989⟩,⟨Z1235,Z2330,(R (R Z3918 u12 12) u76 76),Z1235⟩,⟨(R u32 (R u15 Z1556 15) 32),Z2547,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1727,Z2636,(R u65 Z68 65)⟩,⟨(R u91 Z558 91),(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u91 Z558 91)⟩,⟨Z1076,Z2144,Z3500,Z1076⟩,⟨(R Z1336 u122 122),(R Z2379 u126 126),Z4121,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1761 u97 97),(R u120 Z2684 120),(R u65 Z130 65)⟩,⟨Z897,(R u37 Z1971 37),(R u121 Z3150 121),Z897⟩,⟨(R u21 Z1130 21),(R Z2217 u123 123),Z3645,(R u21 Z1130 21)⟩,⟨(R u91 Z1429 91),(R u15 Z2400 15),(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨Z402,Z1799,(R u120 Z2795 120),Z402⟩,⟨Z942,(R Z2034 u56 56),Z3257,Z942⟩,⟨Z1188,(R Z2273 u76 76),Z3811,Z1188⟩,⟨(R u32 Z1511 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z478,Z1865,(R u120 Z2909 120),Z478⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3325,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u62 Z2339 62),(R (R Z3929 u12 12) u76 76),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
