import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2751910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644923512) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 14430150867) (lf 3326251)) (node (lf 92919001325703) (lf 33538661720085) (lf 15101321431) (lf 3391845)) (node (lf 99516339658901) (lf 1613893) (lf 1117020816129425608) (lf 125354526933016)) (node (lf 123705863938201) (lf 876623) (lf 1941693) (lf 125355600674856))) (node (node (lf 1409359877) (lf 4094042157) (lf 52232641372183) (lf 3440961)) (node (lf 86321394720901) (lf 20804157462) (lf 1859683) (lf 3342703)) (node (lf 47830433718279) (lf 125907571875973) (lf 1067481769849749676) (lf 125354795368476)) (node (lf 55528357437477) (lf 1679557) (lf 3252619) (lf 14227767363))) (node (node (lf 2617319431) (lf 11879702671) (lf 8255168603) (lf 3457353)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 130307766132901) (lf 3539321)) (node (lf 153933305790472) (lf 98531217785703672605851654) (lf 811091) (lf 876574)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 3293455) (lf 117661166649416))) (node (node (lf 40133315338247) (lf 401425) (lf 1745053) (lf 3490135)) (node (lf 29139004497941) (lf 12819316910) (lf 9076870068535266394310) (lf 123154966773776)) (node (lf 15944730714125) (lf 40136939708425) (lf 16577781975) (lf 15033720928)) (node (lf 1384489) (lf 6510223377) (lf 3195173) (lf 14362173526)))) (node (node (node (lf 1106053) (lf 483373) (lf 14430134419) (lf 3506485)) (node (lf 110510650499205) (lf 1387141674136010772) (lf 1008928926708973774) (lf 3359079)) (node (lf 117110136316053) (lf 46734143692805) (lf 909419) (lf 136349643374616)) (node (lf 123156108116120) (lf 1679555) (lf 140753999085758) (lf 12080144436))) (node (node (lf 4630683653) (lf 7315365933) (lf 1540282755446259734) (lf 3547567)) (node (lf 1171471) (lf 101716973658265) (lf 8634112179769926238370) (lf 3457393)) (node (lf 2080563207) (lf 8412634141899923931268) (lf 13503516619794991923246) (lf 286750)) (node (lf 55528894341157) (lf 1695823) (lf 3350935) (lf 15033172035))) (node (node (lf 4765048839) (lf 12819226767) (lf 15101288661) (lf 3244363)) (node (lf 1543675923) (lf 4094124061) (lf 1044961022799544484) (lf 3383707)) (node (lf 101715631349911) (lf 113812943986823) (lf 2023651) (lf 11275624488)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 3277077) (lf 13422649416))) (node (node (lf 22541666164741) (lf 97318457409680) (lf 53332690034775) (lf 3318163)) (node (lf 46732801155093) (lf 21475328048) (lf 9076870068535266164902) (lf 85772107743256)) (node (lf 1279038238836817932) (lf 1477224663142154248) (lf 3080313) (lf 15436374118)) (node (lf 1333091880732508168) (lf 123709085556937) (lf 3211559) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 1532077) (lf 186922681647124) (lf 3424567)) (node (lf 92919001391241) (lf 103916265447573) (lf 23623114846) (lf 3506535)) (node (lf 1237015) (lf 97926090784102505085681668) (lf 1958123) (lf 92369446043676)) (node (lf 417827) (lf 1053962173398220994) (lf 2105593) (lf 117659824472116))) (node (node (lf 13221568645) (lf 12684992677) (lf 1108007568553951430) (lf 3293509)) (node (lf 44533509398537) (lf 101716906541208) (lf 55531981545509) (lf 3391859)) (node (lf 118207768879239) (lf 56630151028807) (lf 1076488969238724782) (lf 548894)) (node (lf 88255274414894044026257412) (lf 6375989319) (lf 3514795) (lf 15435874371))) (node (node (lf 13355786375) (lf 3288719401) (lf 1794205) (lf 3375445)) (node (lf 12013723795) (lf 11658617006051033448476) (lf 61029808136231) (lf 9663963152)) (node (lf 828750302635278484) (lf 127008023109831) (lf 1859763) (lf 1597603)) (node (lf 6912532487) (lf 6510223439) (lf 3473689) (lf 125358553464916))) (node (node (lf 40133852274697) (lf 3557187603) (lf 53332689936415) (lf 3440993)) (node (lf 83417800140907063963435012) (lf 565315) (lf 128108608659625) (lf 92369177608216)) (node (lf 10805813397) (lf 8560226109437932765320) (lf 140754200477928) (lf 16644333688)) (node (lf 101716705222821) (lf 1008921229322191048) (lf 3424553) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 1532067) (lf 14295802005) (lf 3277117)) (node (lf 7379454313395251101828) (lf 846776247694688404) (lf 15101321377) (lf 3342701)) (node (lf 17044108140551) (lf 125907840344261) (lf 7315693613) (lf 109961632350236)) (node (lf 1466531) (lf 12249124497688531337228) (lf 3162371) (lf 12080472116))) (node (node (lf 13221798021) (lf 3288719399) (lf 1108007568553853078) (lf 3342663)) (node (lf 114909770817679) (lf 1531963) (lf 1603336999258325028) (lf 3424633)) (node (lf 13745439023113) (lf 56629748359175) (lf 202317522370640) (lf 14362001438)) (node (lf 125906229469349) (lf 14966989007) (lf 3178761) (lf 1597547))) (node (node (lf 13355901063) (lf 401453) (lf 1843405) (lf 3539285)) (node (lf 46730922074131) (lf 12685058221) (lf 1612349146650951718) (lf 13087408144)) (node (lf 32437673631771) (lf 8486430125394151096454) (lf 16712130791) (lf 14228414548)) (node (lf 127004935774343) (lf 53331750395921) (lf 3522845) (lf 136353669906516))) (node (node (lf 79791760605864921497911300) (lf 12148170899) (lf 12913148743045081579550) (lf 3539297)) (node (lf 117108257235091) (lf 1614019) (lf 136904835899593) (lf 109961363914776)) (node (lf 1288081172555055126) (lf 647245) (lf 140754200363192) (lf 109962437656616)) (node (lf 128105521225897) (lf 6107603027) (lf 3195179) (lf 15435915366))))) (node (node (node (node (lf 155653) (lf 8560118009301034123400) (lf 14698586323) (lf 3375413)) (node (lf 110511187370119) (lf 1387141674136125476) (lf 15101321423) (lf 3457381)) (node (lf 117108525703317) (lf 46734412161093) (lf 1117020816129425576) (lf 126454038577176)) (node (lf 123705863938193) (lf 876635) (lf 17181802684) (lf 126455112319016))) (node (node (lf 2483101701) (lf 7315267629) (lf 1540282755446358086) (lf 3473729)) (node (lf 95118293082253) (lf 170427658059798) (lf 6913040483) (lf 3375473)) (node (lf 5838675991) (lf 125907840311429) (lf 1957999) (lf 126454307012636)) (node (lf 29139809902597) (lf 15906480325) (lf 3260675) (lf 14228676692))) (node (node (lf 4764803079) (lf 12819226791) (lf 6376087579) (lf 3490121)) (node (lf 7674638256168252850312) (lf 12819325107) (lf 128108474179749) (lf 3187075)) (node (lf 153933305774088) (lf 98531217821735768159698950) (lf 811059) (lf 1925150)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 3457297) (lf 123158724870216))) (node (node (lf 22541666164743) (lf 97318524493969) (lf 1679517) (lf 3539287)) (node (lf 46731190542357) (lf 21475328048) (lf 9076870068535266394278) (lf 126453501706256)) (node (lf 33537051025429) (lf 44535120453641) (lf 2039929) (lf 15301640227)) (node (lf 22542605918217) (lf 123709085573321) (lf 3227941) (lf 15772336214)))) (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 3522869)) (node (lf 92919001325701) (lf 103916265447603) (lf 1843297) (lf 3408231)) (node (lf 99516339626117) (lf 55530236715013) (lf 876643) (lf 10469228572)) (node (lf 123156108116112) (lf 1695939) (lf 140753998954686) (lf 13087703092))) (node (node (lf 4630814725) (lf 12685025453) (lf 12617996332616565440534) (lf 3178821)) (node (lf 9961593105864873607183) (lf 136901614280873) (lf 1876069) (lf 3482023)) (node (lf 5838725143) (lf 8412670172895966150788) (lf 16040911055) (lf 1335326)) (node (lf 55528894275589) (lf 5436465223) (lf 3416479) (lf 15033983072))) (node (node (lf 79187223900077411688054791) (lf 16040583343) (lf 1843419) (lf 3293515)) (node (lf 3422724115) (lf 4094074925) (lf 1062975421309026468) (lf 83572547584016)) (node (lf 101715631349909) (lf 127008023060679) (lf 2023635) (lf 12080021539)) (node (lf 2751782919) (lf 1712209) (lf 3375385) (lf 136352864600136))) (node (node (lf 40133852209157) (lf 1466419) (lf 53332690034719) (lf 3342687)) (node (lf 46731190509573) (lf 2621488) (lf 9076870067985174806694) (lf 10200793112)) (node (lf 1279055281468424212) (lf 1477224663142137864) (lf 3080313) (lf 1335403)) (node (lf 1333091880732491784) (lf 114912724066449) (lf 3309863) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 1433763) (lf 1531270608053633044) (lf 3473719)) (node (lf 110511187435657) (lf 846777897163571364) (lf 193520556818512) (lf 3539303)) (node (lf 17044108140563) (lf 97926681079912863791333380) (lf 1925347) (lf 98966515908636)) (node (lf 811043) (lf 1679437) (lf 2105569) (lf 123157382692916))) (node (node (lf 10000375941) (lf 15906218149) (lf 999917328870719638) (lf 3342661)) (node (lf 10035389090457605750796) (lf 136351858458792) (lf 59930162274341) (lf 3252619)) (node (lf 83573018345606) (lf 43435608825863) (lf 7449976913) (lf 1597470)) (node (lf 99517413531813) (lf 7449731143) (lf 3547567) (lf 15436636262))) (node (node (lf 10134610055) (lf 3288719401) (lf 15101239501) (lf 3391829)) (node (lf 1220629) (lf 103916399665309) (lf 1612349146651181126) (lf 10939924496)) (node (lf 828746454143238280) (lf 118211393151111) (lf 1728691) (lf 13422362659)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 3490073) (lf 126458065109076))) (node (node (lf 40134926016521) (lf 483379) (lf 52232909938719) (lf 3473761)) (node (lf 83418980840616371454885892) (lf 581699) (lf 136904835915977) (lf 98966247473176)) (node (lf 10537312397) (lf 1044945627757707400) (lf 1153058410315186360) (lf 98967321215016)) (node (lf 101716168319113) (lf 1008921229322190992) (lf 3457321) (lf 15301697636)))) (node (node (node (lf 873787397950718084) (lf 1925307) (lf 117112082825364) (lf 3350935)) (node (lf 24740957921293) (lf 846777897163456660) (lf 15101206689) (lf 3211631)) (node (lf 2080579607) (lf 112713432342661) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 1859747) (lf 14027432133) (lf 3187075) (lf 136351522422836))) (node (node (lf 1105927) (lf 7449485359) (lf 9076798001593970114710) (lf 3375433)) (node (lf 114910844690577) (lf 4094124083) (lf 13134568224772871192612) (lf 3449251)) (node (lf 1261021641035644936) (lf 56630687948871) (lf 202317522370608) (lf 15033171998)) (node (lf 125905424130181) (lf 16040730831) (lf 3211529) (lf 16643981379))) (node (node (lf 13356032135) (lf 3288670225) (lf 15101173917) (lf 3359063)) (node (lf 46731190509587) (lf 12685058205) (lf 135805726957799) (lf 109960827043856)) (node (lf 50029859676187) (lf 8486466157489704943750) (lf 16712130775) (lf 14362001443)) (node (lf 127005338427527) (lf 6510223433) (lf 3490079) (lf 123159664394326))) (node (node (lf 79791760605869320014209028) (lf 12550824083) (lf 123710025195735) (lf 3309923)) (node (lf 99516339626131) (lf 1630403) (lf 136904835899561) (lf 116558433779736)) (node (lf 1288081172555055118) (lf 745549) (lf 2105581) (lf 116559507521576)) (node (lf 6789194545579406164104) (lf 5704933395) (lf 3244331) (lf 15772467302))))) (node (node (node (node (lf 155655) (lf 8560118009301034107016) (lf 14295916691) (lf 3391797)) (node (lf 110512261111943) (lf 1387141674136125460) (lf 14967070935) (lf 3506533)) (node (lf 99516071190661) (lf 55530505183301) (lf 1049465172316979368) (lf 10201423896)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 16040845503) (lf 11275165736))) (node (node (lf 4630585349) (lf 4094009381) (lf 1540282755446358038) (lf 3506497)) (node (lf 112710479126669) (lf 20804059158) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 2080563219) (lf 125908377182341) (lf 7449927759) (lf 10469859356)) (node (lf 55528894308389) (lf 1941709) (lf 3293443) (lf 14362001475))) (node (node (lf 2617434119) (lf 11745419407) (lf 1827035) (lf 3162443)) (node (lf 7674638256168252833928) (lf 1548349) (lf 1062977070778040516) (lf 3219847)) (node (lf 88520954929301) (lf 118211393167559) (lf 679987) (lf 16643981342)) (node (lf 1368103) (lf 14966972559) (lf 3522833) (lf 125357748158536))) (node (node (lf 40133852209159) (lf 97318390276241) (lf 1008926177527169180) (lf 3211615)) (node (lf 29138736029701) (lf 21475328048) (lf 8781695141208057757862) (lf 9664552976)) (node (lf 33537050976269) (lf 1477224663142154308) (lf 3080313) (lf 15302156388)) (node (lf 1333091880732508196) (lf 114912858284177) (lf 3309861) (lf 136353804124246)))) (node (node (node (lf 1335429) (lf 1433773) (lf 1744981) (lf 3359031)) (node (lf 110511187370117) (lf 101716973740197) (lf 193520556818512) (lf 3424615)) (node (lf 117110136283269) (lf 55531042086981) (lf 1007723) (lf 10469269532)) (node (lf 303139) (lf 1794255) (lf 140753462083774) (lf 109963242962996))) (node (node (lf 10000343173) (lf 11879686285) (lf 122609976631495) (lf 3195205)) (node (lf 113811198713999) (lf 136901614280857) (lf 59930162520133) (lf 3539313)) (node (lf 5838659591) (lf 1630279) (lf 16040911023) (lf 11274616862)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 3449251) (lf 15301640259))) (node (node (lf 10134560903) (lf 16040452239) (lf 15101288605) (lf 3342667)) (node (lf 1812127763) (lf 4094074909) (lf 1062977070777794724) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 2023603) (lf 12080930868)) (node (lf 6912548903) (lf 53331750412361) (lf 3408153) (lf 117661971955796))) (node (node (lf 40134925950981) (lf 434227) (lf 53332690001999) (lf 3375457)) (node (lf 46732801187861) (lf 21475328048) (lf 136904835916005) (lf 10200834072)) (node (lf 1279055281468424204) (lf 1044949476249747652) (lf 3080313) (lf 1925283)) (node (lf 101716168335525) (lf 123709085556881) (lf 3375401) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 1532079) (lf 186922681532436) (lf 3506487)) (node (lf 110512261177481) (lf 846777897163571348) (lf 193520556818512) (lf 3244397)) (node (lf 1677910035) (lf 97926681115943859833552900) (lf 1941613) (lf 10469531676)) (node (lf 1351843) (lf 5436448837) (lf 17249018081) (lf 125356405981236))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 1108007568553951382) (lf 3211591)) (node (lf 10035389090457605750792) (lf 136351858458776) (lf 1603340847750594628) (lf 3375481)) (node (lf 117657878806662) (lf 56630687899719) (lf 7449976881) (lf 13422362654)) (node (lf 125905692598437) (lf 7449862223) (lf 3383707) (lf 876611))) (node (node (lf 11208351879) (lf 401455) (lf 1843413) (lf 3473749)) (node (lf 15944596496403) (lf 12685107381) (lf 1612349146651181094) (lf 92368640737296)) (node (lf 828750302635278472) (lf 127008023044231) (lf 135255098540210) (lf 13423108168)) (node (lf 96218610196615) (lf 5436448841) (lf 3522841) (lf 14227955796))) (node (node (lf 40134926082057) (lf 417811) (lf 52232641437727) (lf 3490145)) (node (lf 86321931657363) (lf 680003) (lf 136904835915945) (lf 10201096216)) (node (lf 52228882882575) (lf 1044949476249747592) (lf 140754200477880) (lf 11274838056)) (node (lf 128105521160357) (lf 1728595) (lf 3506473) (lf 15772450916)))) (node (node (node (lf 1089541) (lf 1053944579064430754) (lf 1761367) (lf 3375425)) (node (lf 42333143965709) (lf 3422871575) (lf 17248821409) (lf 3285391)) (node (lf 47830836387863) (lf 125908377215173) (lf 15906676941) (lf 117658213859356)) (node (lf 1351717) (lf 1712333) (lf 3195139) (lf 13422362691))) (node (node (lf 1006706695) (lf 7449468967) (lf 1794139) (lf 3408201)) (node (lf 6493974569610265067656) (lf 4094124059) (lf 1603340847750348836) (lf 3473785)) (node (lf 153933305790484) (lf 56630687883271) (lf 202317522141232) (lf 15301640222)) (node (lf 125906229502117) (lf 14027448463) (lf 3293449) (lf 16644595832))) (node (node (lf 7305658333200028598407) (lf 401449) (lf 1843357) (lf 3408215)) (node (lf 46732801122323) (lf 12684992669) (lf 131407277777095) (lf 116557896908816)) (node (lf 10404369013426366930962) (lf 1646665) (lf 2023655) (lf 14362632278)) (node (lf 783718705347707014) (lf 53331750363153) (lf 3522847) (lf 125358687682646))) (node (node (lf 84122371432583) (lf 837768498751226002) (lf 15101321435) (lf 3342691)) (node (lf 117110136283283) (lf 1728707) (lf 128108474212521) (lf 117657945423896)) (node (lf 1288081172555022350) (lf 876621) (lf 17248919741) (lf 117659019165736)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 3260715) (lf 136354877866086))))) (node (node (node (node (lf 9518817198302440767492) (lf 385069) (lf 14698602707) (lf 3473717)) (node (lf 84122371432581) (lf 1387137825643986964) (lf 14967038159) (lf 3539301)) (node (lf 117108257235077) (lf 55531042054213) (lf 893035) (lf 15771828248)) (node (lf 88521156264080) (lf 1695949) (lf 140753999085790) (lf 136350717116456))) (node (node (lf 2483200005) (lf 7315234853) (lf 1540278906820018198) (lf 3522881)) (node (lf 918828892453707908) (lf 170427658059798) (lf 15504023779) (lf 3441009)) (node (lf 5838659603) (lf 7822338331541218279556) (lf 7449927727) (lf 136349911810076)) (node (lf 55528088969221) (lf 1679501) (lf 3326211) (lf 14362894422))) (node (node (lf 4764917767) (lf 16040452263) (lf 1794259) (lf 3195211)) (node (lf 1204243) (lf 4094124085) (lf 1062977070778040484) (lf 3416479)) (node (lf 101715094462613) (lf 127007486189767) (lf 1666398938913718322) (lf 11274616867)) (node (lf 3154452519) (lf 16040714383) (lf 3227925) (lf 126457259802696))) (node (node (lf 40134925950983) (lf 97318457409704) (lf 1826911) (lf 3244383)) (node (lf 46730922074117) (lf 2621500) (lf 9076843046387410583718) (lf 136349106503696)) (node (lf 10478020865789331144716) (lf 1477220814650114056) (lf 3080313) (lf 15435874339)) (node (lf 1333088032240467976) (lf 123709085573265) (lf 3326245) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 1417379) (lf 186922681647172) (lf 3408183)) (node (lf 110512261111941) (lf 101716973740181) (lf 193520556818512) (lf 3457383)) (node (lf 7822122132367603810436) (lf 55531042021381) (lf 1941739) (lf 10940022812)) (node (lf 319523) (lf 1794243) (lf 135255903944894) (lf 116560312827956))) (node (node (lf 11074084997) (lf 15906250925) (lf 122609976533143) (lf 3227973)) (node (lf 113261375774854) (lf 136901614182553) (lf 59930162520101) (lf 3359091)) (node (lf 118207768879251) (lf 47834058006599) (lf 16040714415) (lf 12080021534)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 3482023) (lf 15302418532))) (node (node (lf 11208302727) (lf 1450033) (lf 1794261) (lf 3391821)) (node (lf 10134659219) (lf 4094009373) (lf 1892455) (lf 9663922192)) (node (lf 720660063086346376) (lf 127007083520135) (lf 1859795) (lf 1335363)) (node (lf 6912598055) (lf 5436465225) (lf 3424537) (lf 123159530176596))) (node (node (lf 22541666230281) (lf 3959857203) (lf 53332690001951) (lf 3408225)) (node (lf 46732801122309) (lf 1597507) (lf 128108608659657) (lf 10939990040)) (node (lf 1279055281468375052) (lf 936859236700815496) (lf 141303956185273) (lf 16643981347)) (node (lf 128104447402149) (lf 123709085524113) (lf 3408169) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 1925295) (lf 14295916741) (lf 3522871)) (node (lf 110512261243017) (lf 828761849185206420) (lf 23623114832) (lf 3309933)) (node (lf 47830433718291) (lf 117111747322053) (lf 7315693645) (lf 13087506460)) (node (lf 1368227) (lf 7315497029) (lf 17249018081) (lf 126455917625396))) (node (node (lf 13221666949) (lf 1433647) (lf 1108003719927611542) (lf 3227975)) (node (lf 10035389090457605734408) (lf 136351858360472) (lf 1603340847750594596) (lf 3408249)) (node (lf 1253401) (lf 47833655336967) (lf 7449747505) (lf 14227767326)) (node (lf 99517145063557) (lf 14027448519) (lf 3457287) (lf 1925187))) (node (node (lf 11208417415) (lf 3288703017) (lf 15101239453) (lf 3490133)) (node (lf 29138736029715) (lf 12685107357) (lf 1612345298024710182) (lf 98965710602256)) (node (lf 828750302635262088) (lf 7896134315035445444742) (lf 2040055) (lf 14227767331)) (node (lf 127005338443943) (lf 6510223437) (lf 3293467) (lf 15772319828))) (node (node (lf 79790579942186610048679940) (lf 12550840499) (lf 12913153249393756454942) (lf 3514795)) (node (lf 99516071190675) (lf 811075) (lf 128108608430249) (lf 13087473688)) (node (lf 1288046537603203086) (lf 1044949476249731208) (lf 136905708339384) (lf 13087604776)) (node (lf 128104447385737) (lf 5839167571) (lf 3522857) (lf 136354743648356)))) (node (node (node (lf 872488965) (lf 3288703013) (lf 52232641470535) (lf 3408193)) (node (lf 9887797121270329483268) (lf 20804157478) (lf 1153045214564843680) (lf 3309935)) (node (lf 1677910023) (lf 117111478853765) (lf 15906676909) (lf 123155772080156)) (node (lf 29140078370853) (lf 15906513101) (lf 3227907) (lf 13423370312))) (node (node (lf 1543577607) (lf 11879702695) (lf 6376087635) (lf 3424585)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 130307766132933) (lf 3506553)) (node (lf 1261021641035644936) (lf 98530627489893313900199942) (lf 202317387923504) (lf 15435874334)) (node (lf 125906229436549) (lf 14966972615) (lf 3293453) (lf 116561655005256))) (node (node (lf 1122313) (lf 3288670225) (lf 1745101) (lf 3473751)) (node (lf 15944596496389) (lf 851282596235411612) (lf 128108608413863) (lf 117657408552976)) (node (lf 1286173) (lf 44535120453701) (lf 2023639) (lf 15033172003)) (node (lf 1035923583015338118) (lf 5436416017) (lf 3178789) (lf 126458199326806))) (node (node (lf 110510650499207) (lf 1482805) (lf 123710025162959) (lf 3375461)) (node (lf 86321931657349) (lf 1859779) (lf 136904835670185) (lf 123155503644696)) (node (lf 88521223381137) (lf 745551) (lf 2105533) (lf 123156577386536)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 3309867) (lf 16643981419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9a401c3350845 0x201e166880588c2 0x20262e786bb0ce1 0xdc2405c3f70849) (w 0x1b1c340480d89ee 0x20462378428901f 0x9b4409c0e90509 0x157c2438430902b)) (q (w 0x2066364865a902f 0x150c151481b8c76 0x16c4347861509ae 0x10a432f86610b5e) (w 0x18322d7c335039a 0x207e2e5881d8d92 0x3a4136813d0542 0x208e091813c9043))) (q (q (w 0x172a412c54b0b0d 0x20a621288279032 0xa82415c5450849 0x20be095882d84da) (w 0x10d2418c3f70821 0x7cc14a48338abe 0x4ac21341f38532 0x10e241bc3f7106b)) (q (w 0xd14219c4330a96 0xc7c20d443988fe 0x3841424839821a 0x204241dc545059a) (w 0x90c0ef4811823a 0x20fe1558576907b 0x15e2420c4a309a5 0x2116157884389fe)))) (q (q (q (w 0x211e32d86c90ca1 0x191a424c6c70c3d 0x1b24336484b8d8a 0x16d43578546909b) (w 0xaa415687868d5f 0x21462c88570909f 0x197a02ec34d00b9 0x180a429c68f0d56)) (q (w 0x150425c4855903a 0x2166363865290af 0x13e4384485b8cde 0x131242ec6f90e02) (w 0x213432d485f89fa 0x139a247c48f10c3 0x19dc33a48638696 0x1254433c62510cb))) (q (q (w 0x2124302486985d2 0xd2c21b484985c6 0x1dcc157879a90d7 0xd34219484f909e) (w 0x210e155884290db 0xa7a437c81d0c39 0x9b414348718c1a 0x1e6c08487d890e7)) (q (w 0x21de43782ea90eb 0x1afa43cc10902a5 0x21ee33a85690b62 0x192a43ec66d0929) (w 0x82c1c285ff0cd2 0x22062ad857490ff 0xa52441c7cb0f82 0x221e07e888584f2))))) (q (q (q (q (w 0x1802444c34d0035 0x1ada300c20b0b52 0x15a4445c6050d8e 0x150c25c488d90e6) (w 0x125443382ea911f 0xdcc1cd83749123 0x224e36386048737 0x1ef63b887bd0035)) (q (w 0x225632b86770c11 0x22662098897850e 0x226e34186ab0ca9 0x125a44ec4b90826) (w 0x227e20a885b90b6 0x15ca450c6770cad 0x15ca451c5570b22 0xbec44448a58556))) (q (q (w 0x229e0c0873a9113 0x22a60ca81970401 0x1884455c6bb0d71 0xbac457c567115b) (w 0x22ce42c86b69163 0x1a2245ac47b10d9 0x22e633f88b78d92 0x82a45dc5450825)) (q (w 0x155c2ba45ff8bfe 0x22fe4598564917b 0x1cce39587330035 0xa8a460c131025e) (w 0x21c2461c5b50c1a 0x187c17348718b6a 0xa14462c6050b56 0x2326166826d118f)))) (q (q (q (w 0x97417648cb81c2 0x1bec156878e919b 0x181436385ee919f 0x69412e828303ca) (w 0x234e13082ec91a3 0x188246ac0ff02ad 0x198a46bc5f10d76 0x236630b842b0b66)) (q (w 0xa1246dc31d0991 0x11bc37548dd8a8a 0x23860ce81e491bf 0x18fa471c2cd05d9) (w 0x239e33888e58d76 0x1842474c49506d2 0x4ac37546118d76 0x23b6359859e91d7))) (q (q (w 0x872477c0070bf6 0x1aec2f848f185b2 0x23c616a88f091e7 0xe1400388ed0c91) (w 0x1254426860c91db 0x1922426c46f054e 0x147426248f58d66 0x23e616282e891ef)) (q (w 0x16b447dc62105d5 0x131a31fc63f0b5b 0x9ec2aa48fd8a3a 0x23fe162829484f7) (w 0x872480c26d053d 0x2ba481c2d705ba 0x69425c4245848a 0x169e2d485a6920b)))))) (q (q (q (q (q (w 0x12d22d4c0d3113d 0x194c340840f0a82 0x19dc33046818b56 0x2212484c615120f) (w 0x6940f2488581f6 0x243607684109217 0x137c487c5590ae1 0x244643382e689bf)) (q (w 0xfdc21149138922 0x245e1ed8496922b 0x7a248cc25d05d5 0x190c2d885f504ba) (w 0xa8a2d8c3db06d2 0x19dc321491b9212 0x175248fc5f5123b 0xf8424a45d58b66))) (q (q (w 0x248e30f82ea9243 0x1c4a492c307081d 0xf2c24b492781c6 0x16842cf80069253) (w 0x168603a83668b3f 0x24ae3c683070f29 0x1c62496c24f05d5 0x1052497c71100ea)) (q (w 0x16cc2fb493181a6 0x185e2d986168bef 0x1d4499c3db06d1 0x24de0748872926b) (w 0x82a2d9c5b30c15 0x239c24b460b91de 0x24e61ed836491df 0x82a49dc3db113d)))) (q (q (q (w 0x19241c245fb8bf6 0x1aa635586a88c93 0x125c29f893d8ce6 0x7a42d685f0927f) (w 0xf6c47789328b5b 0x125c47383648be3 0x25061ed830711cf 0xb824a1c30706c9)) (q (w 0x97448549458422 0x25260718718928f 0xa1a4a5c2310529 0x46c410494d81d2) (w 0x19063558640929f 0x3a449349518ba2 0xf6c1f086da924f 0x2556404849692a7))) (q (q (w 0x147c26349578286 0x256e08d82a492b3 0x16d630e85b50c1a 0x207c0a0495d85d6) (w 0x258642c85cc92bf 0x16662cd8599000d 0x166e2d586530821 0x17ca2d5c61f05d9)) (q (w 0x25962e889638d56 0x48c4118827084d 0x246c213496787ee 0x25ae237872e92d3) (w 0x25b620889610279 0x25be0c681911299 0x173a4b8c11f0281 0x25ce31085cf8d76))))) (q (q (q (q (w 0x187a4bac2eb027a 0x125a2cdc2eb0b36 0xa8a4bbc2eb0a6e 0x46c39c49798a8a) (w 0x1ac0a1497b8246 0x25fe30e82ec92fb 0x137a4c0c26d0545 0x65c0ee44df8b22)) (q (w 0x25e64bc84269307 0x109a4c2c3250991 0x25cc0a049878a8a 0x1d44c4c2ed12e7) (w 0x263607281429317 0x5024c7c48f0851 0x47439a495192a2 0xf6c48884969323))) (q (q (w 0x30c05283f09327 0x125a4cac17f017a 0x2666175899790ce 0x12f24cdc3db131d) (w 0x24024cec6770d0a 0x267e2f986ab0c26 0x1b242f649a1928e 0x2132306c60d1347)) (q (w 0x216c486484d8256 0xabc2bb485b87ee 0x269e1578578934b 0x2402462c8c50505) (w 0x19924d4c6c70c1e 0x212e23c83851096 0xbb24d5c09702ad 0x19d433b89ad8c4a)))) (q (q (q (w 0x96c1764675892e 0x24464888494935f 0xab42bb49b188ce 0x26d642a82849367) (w 0x26de175886f0549 0x207e152881f0279 0x50a302c9a90c09 0x7a42f986ab0ba2)) (q (w 0x26e607189669353 0x5024ddc515098d 0x17ce2f986ab0ba2 0x26fe03a89bd83d2) (w 0x1cea4e0c4010835 0x150c25b49c38256 0x256a4e3c287138b 0x26a24afc11b12be))) (q (q (w 0x1d40f449a980ea 0x272e2a084d29393 0x8bc2c149cd884e 0x5640ad887e845f) (w 0x2746296821c939f 0x10424e9c409086d 0x1b6a4eac80b108e 0x1a424ebc07500de)) (q (w 0x1b1431649d98cee 0x276e27c85768c5b 0x1a2a321c9d90c85 0x67414d49d98d8e) (w 0x277e2a084d693bb 0x1a9a4f0c4f30aed 0x1a3429d86a78d76 0x13c0aa468d89aa))))))) (q (q (q (q (q (q (w 0x20c442384268d77 0x135a4f1c3f7066a 0x19842a186770d22 0x12d2330c42712d2) (w 0x14542c149e59136 0x1a3e355868e93cf 0x1a22329c9d90ca5 0x23446a46899346)) (q (w 0x148c19684ea91ab 0x161a4ecc1c51347 0x267432b49e98a46 0x1a0e35586828caf) (w 0x109a4cec1010535 0x206435a49eb93be 0xfdc2b2842513db 0x27c6180836e93df))) (q (q (w 0x10424eec0d313b9 0x27ce2b288b39166 0x776121805703b9 0x106a4fac05109cd) (w 0x154414949f78212 0x27ee2a8829693f3 0x1a4fec40113ed 0x26c4e745a78b4e)) (q (w 0x10ca04dc16b02de 0xcd4330416b8902 0x27fe0df8296939f 0x196c3648651081d) (w 0x196e1fb8307084a 0xa5a364c4a309a9 0x1a9c35c494b9296 0x1ae624088328d4f)))) (q (q (q (w 0x4d600580090269 0xba4313c6290c4d 0x280e25184d69403 0xfdc4ea4a05866a) (w 0x177631485dc93ab 0x18ba32bc657081d 0x18be189838511ea 0x1cfa47ac62705d5)) (q (w 0x1541224a078256 0x7760cb81dc80ab 0xd6a122c19904f9 0x1444298427d85f6) (w 0xd6617d835886b7 0xd5a254c2ff0951 0xbf4205435785f6 0xcae17c832a8817))) (q (q (w 0xca2193c2f9064d 0x65c0ef432985f2 0x1486287852083bf 0x7020e1c1950385) (w 0x65c41e41c1832a 0x20f62ad85708a63 0x74a28dc5070a35 0xbc418a41d3831e)) (q (w 0xc4e1788312862b 0xd0a19fc2f3067d 0xbcc1a0434385e6 0x6b60c681ac8683) (w 0x14a2188c2f10621 0x142c25245298a12 0x6be0c681ae894b 0x27820d8c18d0361))))) (q (q (q (q (w 0x4ac15249e18ab2 0x8be16c822e9413 0x1a2d2c5a5000d 0x168c003459d8b3a) (w 0x12e2db804a800f 0x82a2d1c5f90415 0x19141c2420b8bfa 0x17e632383848b6f)) (q (w 0xe122fec64b0709 0x193c1cc43858c9a 0x191633e84a48733 0x151a252c67b0949) (w 0x1b1c1cc45478d62 0x151e36385468733 0x12a2e1c6ab0b85 0x19dc2e9404b8d56))) (q (q (w 0x176e33b85da8ba7 0x17122ecc6290bb1 0x1b0c2db45c58c52 0x178636285e08b6f) (w 0x168a2cec6c50b39 0x1b142fc45a38d8a 0x171e35985c68bf3 0x18da2f1c6b30bc5)) (q (w 0x1a7400346298d66 0x82e34e820a800f 0x16fa2dec6690b79 0x19a42e045bf8cd2) (w 0x175e33485d68b83 0x1692318c6690c61 0x19a42fe45a58cd2 0x179e30d85e68bfb)))) (q (q (q (w 0x6a1c5c38b0035 0xbe400d42fd85fa 0x186e3dc801a85f3 0x6a177c2ef0035) (w 0xbfc00d42fb85f6 0xe261c4801a85ff 0x6a1c7c38f0035 0x1ebc00d46378eee)) (q (w 0x192e3cf801a8c8f 0x6a326c7a30035 0x1ecc00d464f8f4e 0x19de37b801a8cd3) (w 0x6a33dc7ab0035 0x1b6400d467d8f16 0x6e38b801a8d3b 0xe4200cc0190721))) (q (q (w 0x3c1c846ab8ea2 0x5600a8390801f 0x12a21c8c76d0d55 0x1dac30d44a98336) (w 0xbbe3a782ee8c37 0x191217fc19b05fd 0x64c25246458326 0x18de3a48636894b)) (q (w 0x192a323c7650c8d 0x1d64326464b8eaa 0x193e3ae864e8c9b 0x19da334c7690cd1) (w 0x1d8433d46778dde 0x19f63a6867c8cf7 0x6a34ec6d30d39 0x6944e3401b8e1e)))))) (q (q (q (q (q (w 0x1ac645782ec8d57 0x1ace417886f05c5 0x1b0e0d2888f0505 0x9c6138826f0c15) (w 0xa5c4a5802f0385 0x224c40786c28c17 0x5400c87bc8d87 0xa82362c801001e)) (q (w 0x185c15046c78256 0x159c44582848da7 0x22b417346d984da 0x1ac238bc5690def) (w 0xb3438b4751859a 0x88c1cb887e8edb 0x1dde25b84b90a0e 0x1e2e3c683350f2d))) (q (q (w 0x161c2c5824b05c1 0xffc19b859e8f3f 0x22c23d1c4250852 0x6dc14b47a784c2) (w 0x1ace16686b28f57 0x1ebe13689b5105d 0x1d123d9c2cd05cd 0xd414947b98236)) (q (w 0xfec1fc88ec806b 0x222e071841490df 0x227a447c3db06d5 0x258420a48ad81c6) (w 0x258607188ed8286 0x24fa477c8ef06d5 0x23ea4dac51707ae 0x67425c48fb8b9e)))) (q (q (q (w 0x103c06985410536 0x8cc29049c7882a 0x216440789c69417 0x2836031886e938f) (w 0x160c14983a51415 0x119c21d4a0b8a9a 0x216445d8284941f 0x4542cf4a119126)) (q (w 0x285631389189427 0x1f6450bc56d0d82 0xf441eb83849433 0x287606f81429437) (w 0x124250fc1cd0d91 0x119c2c34a2188d6 0x142429d4a238a46 0x6340f24a258a0e))) (q (q (w 0x1a45064a27831e 0x283607181430822 0x1a5e2fe86970a35 0x39c06c811f0b4d) (w 0x4f2514c1430282 0x169a515c11501b2 0x28a4516c06900c6 0x4541504a299456)) (q (w 0x71c30085a704e6 0x7a40d381a10396 0x9d41504a2b83d6 0x28aa518c115145f) (w 0x1af2515ca31145a 0x1dbc513856d12c6 0x2894353856c945b 0x157c2c546a78ffe))))) (q (q (q (q (w 0x1eb44f384b49467 0x151a51ac2f105ee 0x7ac0f4829d0962 0x44c09e429d8282) (w 0x28de2d3811381b2 0x1b1251cc3a50a41 0x15141504a3b890a 0x216440e8411147b)) (q (w 0x46c09e85cd0b96 0x104c4ee84b8947f 0xbd417882f70f5a 0x4e413582a093bb) (w 0x39c189829d052a 0x1044207844101a6 0x18cc50d83f90922 0x4dc15b89dd1452))) (q (q (w 0x17dc2ea861703c2 0x1adc40788590d82 0xf6c2b686bf10ca 0x67414c429d87ae) (w 0x28b414e849693bb 0x15b435f88650d4e 0x28843a2429d9432 0x173c4328a291436)) (q (w 0x1dbc17586210c4a 0x1a9e4cc87bb0ffe 0x82e168820b0c31 0xb465108a371435) (w 0xa7650c829d0d4d 0x135a003c0070b91 0xd241b745c9839a 0x1a9e1a288168c33)))) (q (q (q (w 0x286622f844f0d89 0x2662516c4010d4e 0x28b43e58a3787b6 0xa7614e88b10fca) (w 0x125a520c0d50b49 0x28364da8a0d07a2 0x290e0f584b30a7d 0x291603a83db06d6)) (q (w 0x291e14e82c50d61 0x1f2c5068a2d0fb1 0x1eec3ff876f148a 0x239435488650fee) (w 0x189442c85cf11e6 0xbb430f86210c46 0xb6c52387e50e4e 0xdaa14ec29d058a))) (q (q (w 0x14e2523c075060e 0x125a524c5830a2a 0x142429c4a4b87ae 0x47c5094a4d8a0e) (w 0x293e08d82a09427 0xa72528c5dd02f1 0xed424a429d84ba 0x289450d83850a7a)) (q (w 0x29562af858e94a7 0x103a52bc2b70535 0x1cd252cc2f505e2 0xbc42d04a5b9442) (w 0x142c25b4a5d85e6 0x144412388f094bf 0x8e41524a61832e 0x1e00380f294c7)))))))) (q (q (q (q (q (q (q (w 0x1b22079c04709ad 0x50a11dc23b0472 0x1af2532c06901ce 0x128c2b584b70d06) (w 0x1054186886e94cf 0x134a534ca590822 0x3ca535c3b1076a 0x175436040f3808a)) (q (w 0x29be2b5814114db 0x12d2538c5430541 0x29b42b64a738946 0x29de1a584e094eb) (w 0xb9a079c4a301e5 0x141c52f4a79858a 0x29ee01c82f894bf 0x191a4b8c06312e1))) (q (q (w 0x29f60078019002a 0x29fe0d3806903d5 0x7aa540c40110d5 0x1afa4b2c14312ca) (w 0x65453d4a83923a 0x141c28584b494f7 0x2a1e00c8732950b 0x502544c01905f5)) (q (w 0x69c25c4a8b9012 0x94412b85fe951b 0x3c00a864e84af 0xa92547c7e30032) (w 0xb9a548c11b0c2e 0x100421d4a938c4e 0x2a5e1fc840e952b 0x2a662e7862105cd)))) (q (q (q (w 0x2a6e23184510d89 0xdaa54ec68903d1 0x79a54fc5d10c82 0xecc26b46898d12) (w 0x2a860e684a3143e 0x135c551c639067d 0x175445b8a291542 0x73425186790cda)) (q (w 0x2a842ea89709543 0xe841944aa18cf2 0x2c07e8aa58836 0x10c402c8133154f) (w 0x2aa62ad8401086a 0x10da555c00f0651 0x4dc5544aad8266 0x2abe30b86929553))) (q (q (w 0x1242558c8710bd9 0x2a7426b4ab390ce 0x4ea54ec4a3039a 0x160a55ac6150ba6) (w 0x7142d64ab78b22 0x119c55982ea9573 0x1d412e87bf1552 0x145416d8ab69553)) (q (w 0x7340e385290a76 0xdfc5348139054a 0x28343508a53125e 0x173c35488651452) (w 0x188c312881d10b2 0xbac30e861f0c42 0x1d4c031806903c2 0x26d403a879d0f92))))) (q (q (q (q (w 0x1d43e28aa904ba 0x1a8608d89728273 0x4e412e873505d6 0x2adc28a86808273) (w 0x23943548a44925f 0xbac310862311e6 0x219448b497384ba 0x28da506c625136b)) (q (w 0xa7409c8a2984ba 0x291612e88908273 0xa4a529c0e3147d 0x10ea534c199032a) (w 0x2a22554c111065a 0xbe2544c345069a 0x20741504abb802a 0x3f417d4abd8c3a))) (q (q (w 0x20e62008838957f 0xdca560c1cd136d 0x260a561c39b0656 0x2b1627384e1048e) (w 0xdb2254c5130951 0xdb2018c3750062 0xf8452245138656 0x2b2607e841a958f)) (q (w 0xa72565c1cd0b59 0xd414a4acd8b22 0x106c2878aba806b 0x9e4145828f156e) (w 0x117c2aa844f0332 0x15c427984a90aea 0x2aee08d8ac0851f 0xa3a567c73d0fe2)))) (q (q (q (w 0x156c20088390d4e 0x2b46125835a851f 0x2ada519ca330b0e 0x545564ad3874a) (w 0x2b4c287800f1512 0x9e41458485156e 0x1a9c2aa8a330332 0x156c2b884f30aea)) (q (w 0x143e2908ab68517 0x1e7c1c3821105aa 0x1cda16ac55b1466 0xb4255dc7d31576) (w 0x173c432886914ca 0x2b4c3108625058a 0x19a401d801505d6 0x1ec43fc87fb0ece))) (q (q (w 0x1242168c25d0e7e 0x257439887291542 0xb4612e82d1039a 0x22418d83eb06dd) (w 0x1b8c532c00f0637 0x299436746e38ff6 0x1b8c0e6895d0e86 0x9741ae8ac705a2)) (q (w 0x121c2168abb159e 0x101c20482d508ce 0x15c427984a90516 0xa3c12e81370ab6) (w 0x4e6566829d0272 0xbf2145c2c513cd 0xcac1b7428f8812 0x1f744b987c085a3)))))) (q (q (q (q (q (w 0x155c42842d58272 0x2ada3fdc29d0dc7 0x145431388f991f2 0x97450f868d0d26) (w 0x2a8a346c1cd0946 0x22dc47984d71456 0x18743108063103a 0x1a3429282eb0b5a)) (q (w 0x1f7c0e684a304ba 0xb541ae87fb09e6 0x1f843d2875b053a 0xd0a09cc1390fba) (w 0xb842c7429d8c72 0xd941d8849485ab 0x11ac39647fb879a 0x279e43d849092e7))) (q (q (w 0xf2c515c87b092d 0x8ee11d82ea94cb 0x1252550ca590f41 0x12419f4a6b94d6) (w 0x2aee29881fe9547 0xa8a563c1cf053d 0x17ec2d28a1303a2 0xeac2694acd8bfe)) (q (w 0xa5a1d7ca6b075e 0xd943ce4a6b833a 0x1252567c2f305e2 0x12142184ad588e2) (w 0x2b6611381ac95af 0x105245fc8bf14b1 0x138a56dc30f01ce 0x155c26fc4e109be)))) (q (q (q (w 0x13741e0835895bb 0x2b7e43286be89bb 0x1622570c3e3093d 0x165c2ba4ae386b6) (w 0x2b9e2ca88bc95cb 0xcc1d38173014d 0xce05f80c3045a 0x55a0b9c3f713e5)) (q (w 0x161a116c08d020a 0xc1c1b344dd89ba 0x13e02789f493e7 0x218624888610849) (w 0xf6c2b28adf0929 0x2ba6043815693eb 0xbf2575c3e10a7d 0x11bc4304aed8106))) (q (q (w 0x9841f0893e95df 0x149419884d295e3 0x2bd649e849695e7 0x4ac4054af78a7a) (w 0x2bee1f280c095f3 0xe601c84c30385 0x130e0a8804d02ad 0xcd44018a2309a5)) (q (w 0x1664315831295fb 0x277e4ef880295ff 0x195a580c5590ae5 0x11bc24a4657860e) (w 0x2c1635a85649607 0x2c1e27684a70989 0x222a584c401086d 0x129c26f4b0b860e))))) (q (q (q (q (w 0x135a26fc55909da 0xe1c2324b0d90a6 0x2c462ab858a961f 0xe2494c92906e1) (w 0x22dc4e640399296 0xc1c20a49cd9032 0x2c5625184b69627 0x104258bc3fd10c1)) (q (w 0x64414f443f887e 0x48c2134b19831e 0x2c764f685689637 0x15a458fc81d0d69) (w 0x2c8e13682a11643 0x103a592c4a70aa9 0x16442ba4b2790b2 0xa5413c8a7a9653))) (q (q (w 0x1d43ba4b2b8536 0x198a596c2ab0282 0xbcc49c48f591ea 0x4ac398493985e2) (w 0x2cbe17a82f3084e 0x2cc617a82f31635 0x2c12599c12b15dd 0xb3438a4b058d5e)) (q (w 0xbd41798834966b 0x1ad440c8b2e906b 0x109a59bc7a50ad2 0xd1c2704b1d963a) (w 0xa6a59cc55d0a56 0x15a259dc2a90372 0x158453b4a839506 0x2cfe12d88b0967b)))) (q (q (q (w 0x2d0617a82f3084d 0x20d641a884714b1 0xbbe00c800f05dd 0x2d0e2b48b270d6d) (w 0xa125a2c32106dd 0x158421b4b4781da 0xbdc17889049693 0x70611981c09697)) (q (w 0x21aa119c09702a5 0xbcc2e4486b8ac2 0xc7420d4b4d85ee 0x2d462778ac4969f) (w 0x198a018c0310a25 0x203c25d45138da6 0x2d4e1f3849e8977 0xefe21a83bf086d))) (q (q (w 0x2c425aac26d149d 0x13cc4874b578b22 0x2d6e1d0841a96b3 0x2d7630386830971) (w 0x2d7e3d88b4d0ee9 0x245a5b0c351102d 0x2d9642c8b638cde 0xbaa55ecabd05cd)) (q (w 0x7344804b6784b6 0x4ac46c882e96d3 0xbcc24087310f4a 0x1e2246cc46705ea) (w 0x13b44874b6b965a 0x2dbe2ab857096db 0x27a42694b718b2a 0x27a617b82f3116e))))))) (q (q (q (q (q (q (w 0x1a4c30b895b0e61 0x10d25b9cb4d039a 0x10ca02cc43100b2 0x2854349435386a6) (w 0x2dd61578b28942b 0x1852428c55b10a1 0x46c52781790bb6 0xd9c40d8b1a96ef)) (q (w 0xab43ba86f500ea 0xbc417a82f30556 0x2dee279857096f3 0x2df62c38ad10b15) (w 0x2a0c49c4b7f8aae 0x2e0616682849507 0xdca582c26d1609 0x185c5274b83869e))) (q (q (w 0x2e1e16686d8970b 0x2d025c4cb21105d 0xdba4f6c56913da 0x2a825a0c3e90632) (w 0x6e414b4aa188ae 0x10e445a80149717 0x1edc00a82ee916b 0xd4e098835285df)) (q (w 0x4c41a68b411169 0x10145a747b78106 0x2d0625384c8916b 0x22fe45f84550f41) (w 0x53a38ac45d0e29 0xbba5c6c11100be 0xdba23dc47b08fe 0xab45734b8f811a)))) (q (q (q (w 0x2e4e17884149723 0xd4421981111659 0x1e945c986590baa 0xbbc3d080e31662) (w 0x1e7440c844b08aa 0x22dc5a687b109e6 0x11ec38a82ad0dea 0x13cc3ce8b790f4a)) (q (w 0x11ee45b8b4d0f62 0x22841418aa11669 0x69434386850b66 0x11ec3c4826d120a) (w 0x2d343d884ed0f5a 0x22fc3dd82f705e2 0x27a223dc8b708b2 0x13d43c487b111b2))) (q (q (w 0x15d423d87750556 0x1eec2ab88bf0f76 0x48c416447b917e 0x1eec23d8b6e8e2b) (w 0x2dbc3dd447b917e 0x2dcc3ba48a1917e 0x236615682ab0dea 0x1a4c30b89010f11)) (q (w 0x2b9c46c81cd169a 0x1e824f4c8bf0f76 0x28d422a82c5102a 0x1dd415784fb0dea) (w 0x2b9c46c878913d2 0x11ec33f88a10c06 0x14f246cc8bf0f76 0x1bd21efc26107be))))) (q (q (q (q (w 0x1e242ba82ad14ba 0x1e743d68775120a 0x156427984ed09ea 0x19fc45088d90f62) (w 0xbdc178847b0c76 0x4ca23dc8bf0f76 0x165c23d400b8016 0x16223dc8bf0f76)) (q (w 0x13d42bb48a1880e 0x236648e8ace917f 0x24e43d449e98d22 0x2d7a49cc64108f6) (w 0x24e43ce84ff09e6 0x2cc409c49398d1e 0x11ec3d482ad0dea 0x2d2c3c488bd146b))) (q (q (w 0x1eb45a6868b101e 0x13cc27c87750f62 0x22f649c865f09fe 0x141451a85590ae9) (w 0x78445e89390cbe 0x27a64f48b4c946b 0xf6c51a84ed0f62 0x11ec3d488bd0f3a)) (q (w 0x1e741ed89e8946b 0x27a623d87a9117a 0x1eb448288d90d09 0x1e244f487b109da) (w 0xf6c17b82f1146a 0x11ec3d488bd0f3a 0x1eb615788808d0b 0x46c5aa8b6b1101)))) (q (q (q (w 0x184c3d686f50e62 0x22f43ce89390ba2 0x2bf237ac6850eea 0x2b3c31d8557116e) (w 0x13d43d886f50f4a 0x1e741ed86850eea 0xbd449c865f117a 0x2dbc23d87a905ee)) (q (w 0x1a1612e853c8c77 0xf6c401881b159d 0x21aa37ac2f50f3a 0x14d425a47318812) (w 0x21ae23384949037 0xa8231dc5910c75 0x25c30548bd8222 0x15a416286f691b3))) (q (q (w 0x2a0c353879c8def 0x18ec3dd847b0f52 0x117c22782ef0802 0x11ee1a3837485df) (w 0x18ec3dd82ef166d 0x20c1dc836e85df 0x12423cec1310866 0xd64218490588de)) (q (w 0xbbc5a187a09273 0x18ec3dd82f105ea 0x18ee203843485df 0x70626481c10989) (w 0x3e445a44c58a9e 0x27a60418154916b 0xa5a51ac25d1401 0x3dc14b4a5d8212)))))) (q (q (q (q (q (w 0x23640a94a838372 0x2a8616d829891b3 0x1932567c82b0545 0x1f5c00a800f0032) (w 0x3dc082864c95fb 0x10d41aa828e965b 0xa4a147c5610866 0x2c72598c1b904ee)) (q (w 0x10641954b1d87ee 0x15742704b35806e 0xcd40f18366966f 0x158454041e3940a) (w 0x37407785a686cf 0x5400c86769503 0x52383c707001e 0xa825a5c3e307d2))) (q (q (w 0x206440e81231056 0x9c61388284969b 0x2b5e2af840715ad 0x20641518049084d) (w 0x4b436086b50c2e 0x20744ad872896bf 0x63c12e8a270bda 0x241c4054b6b8dda)) (q (w 0x20bc0958b738c2a 0x2e4e43b8a0896f3 0x97417588d7144d 0x29d653a813c91af) (w 0x4f2513c25d144d 0xcd426b4a999532 0x1eaa5cac193031e 0xc1c25c47ab821a)))) (q (q (q (w 0x64e0c9818d172f 0x29b62b48a6d0285 0x145425b4b9980be 0x2e7603781429737) (w 0x63c5cfcb21053d 0x165c4404ba18322 0x2e965d0876f1747 0xab45d3cba10edd)) (q (w 0x1dba5d2cba51753 0x4ac3944b9f973e 0x15ac58f82a28e53 0x1d6c0c8818f0e52) (w 0x2ea4573876f174a 0x63c2cb8b9e8e53 0x2ac40f34b9f8322 0x1d1c0c68191031e))) (q (q (w 0x1dbc5cf85790556 0x26e43864ab19742 0x156c196845d0eb6 0x11542b883750eae) (w 0x1bc3a986d107de 0x1d1c558805f00ea 0x1ca437685790556 0x1be5d0876f173e)) (q (w 0xa8a368c72916d5 0x11543ab49b98246 0x1a444838b1b07ee 0x1d9c3ad8a05066a) (w 0x13d444087530ec6 0x1d1c15584ff09f6 0x2e843b7806f0da2 0x63c39486ed173e))))) (q (q (q (q (w 0x1a4c30b82a680df 0x15cc27a8767140a 0xa9e0c8818f0aae 0xa9c3b184fb0af1) (w 0x1d6a368c2ab0246 0x1b4615586d11102 0x1b4636888430ea5 0xda43ab805f10f1)) (q (w 0x444348891d1286 0xa9c502833507b6 0x13d43a987630ece 0x1d7c0c784ff09f6) (w 0x1bb4440875b00de 0xaac2bc82ab0da2 0xa9e0de895880df 0x1d1c3098963144d))) (q (q (w 0xada037cb1900de 0x10045a746d183c2 0x1be0378ba68e53 0x125a3afc3cb0929) (w 0x16445d3476f87c2 0x129c53b406f80de 0x21e615688809087 0x283a1d1c3a3064d)) (q (w 0x15d2507c111065a 0x63c4dc4a77855a 0xf7424b49b98322 0x138c1e083569563) (w 0x230e46185ec86af 0x26e20c9c8b90325 0x1d2c0c6893710aa 0x63c48048b980de)))) (q (q (q (w 0x26e6037874b103a 0x289a58cc6350681 0xabc4cfc747133e 0x22e43768ba7031e) (w 0x2e5245cc06f0e96 0x1d9c3b187530326 0x15e427a84fb09fe 0x2e9c45c88d70e8e)) (q (w 0x1c320c9cba70b22 0x224c14182cd08c2 0x6440c7829f0c1e 0x636037874b031a) (w 0x53a0c8c1930eae 0x119c3af4193812e 0x1d1e19683728e1b 0x267a3a9c9b90c05))) (q (q (w 0x63c4b786ed0f5a 0x6443ad806f0e96 0x16443a9818d0eae 0x636097873080df) (w 0x2e9a0c7cb211201 0xbdc252406f80de 0xbde17b86448323 0x2cb2252c3a11669)) (q (w 0x155c59446458212 0x1cc62ac8b248ddb 0x1a5a3a5c2a91505 0x157c51946978a0e) (w 0x13942a484e88ea7 0x13a613c874a89cb 0x1b9a3a5c405154d 0x1ef23abc787012a))))))))) (q (q (q (q (q (q (q (q (w 0x274a3adc787010a 0x37c520475f819e 0x185c480476380de 0x14d425b4767839a) (w 0x79450f87670d0e 0x17ea3d6c4a3039a 0x22e603785090a32 0x2bfa46bc1ab050d)) (q (w 0x164c2c3496f80de 0x26e644a8288933f 0x12e2329c6531409 0x22dc320868303c6) (w 0xfdc49286510caa 0xe452e41e38946 0x15d42a5854d13ee 0x2b3a01cc2ad0212))) (q (q (w 0x109a4e9c81d1032 0xa1a513c3ff022e 0x209c4054a3396ba 0xaec14f4827827a) (w 0x297619a84d29483 0x1fd453e4a838946 0x29f622584590feb 0x17e4332c66508ed)) (q (w 0x2b3e19a8426954f 0xc1457fc5170969 0x43455f4b218a82 0x157c203843a957f) (w 0x49c13a82a29653 0x2cd611e8528965b 0xcbc48a83ad06d1 0x2dae10f81b096bb)))) (q (q (q (w 0x542574c10515d1 0x1ad25cac12f01ee 0x2e7e091856713a6 0x1574275851113a1) (w 0x2e862c8858693a3 0x2e9611c823d0a79 0x14e429e82230d2d 0x15c02d84328447)) (q (w 0x1340288432974f 0xe5c28c887e9753 0x2eae03784b9096e 0xb46004807f05a1) (w 0x169c5d6c6390681 0x50409e804301ce 0x206458d806f0226 0x15ac36086b50baa))) (q (q (w 0x204a5d7c11d07ee 0x4740a0481384de 0x26e037809a9763 0x16623bbc06f0eed) (w 0x1bc2ce459980de 0x21be037886e8b3b 0x167a2d3c06f0b4d 0x1bc2d2459f80de)) (q (w 0x17fe03785fe8b4b 0x17ea300c06f0c01 0x1bc2d145fb80de 0x1e8e03787a28b47) (w 0x95a43fc06f10fd 0x1bc105425780de 0x1e03780068417 0x2b32509c06f1425))))) (q (q (q (q (w 0x1bc1384acd80de 0x1be0378a8084e3 0x1ef2540c3db10d1 0x74a5d9c0f501fe) (w 0x210a5dac5a50bd6 0x16942ff484389de 0x2ee604881fa976f 0x16e25ddc1c503f5)) (q (w 0x2efe03c8bbd8b32 0x2f060d785a50bc9 0x14f25e1c5571741 0x5433d4bc587b6) (w 0x2f1e3f68019001e 0x18ba5e4c5a70709 0x6941434bcb87b6 0x2f361ce836e850f))) (q (q (w 0x2f3e18b8b5b005a 0x2f4607480e10e35 0x2f4e0988ba9029d 0x4c45d38ba900b9) (w 0xa140138bc097ab 0x1bc17b4bc18506 0x209a5ebc335066e 0x85416f4827823a)) (q (w 0x11a43244bd9841a 0xb345a34bdb88da 0x2f761818bc8968f 0x2f7e271805b09c1) (w 0x198257ccaf90e85 0x33c0ab4be18256 0x18340f44be382aa 0x2f960e6895a8c1b)))) (q (q (q (w 0x276a5f3c4f9098d 0x2be43f149db8ab6 0x16242c6855f08ce 0x150c52e4af98a22) (w 0x2e7e0e68b9e97d3 0xd925f5c81d16d1 0x169c5d64bed866a 0xa8c2a28b1a975b)) (q (w 0x2fc608886d297df 0xbea35dc0570d75 0x5fc0a780ff01ea 0x2fd61d68bc897e7) (w 0x185c0918a3d1635 0x28f635a88190d82 0xa925fbc2810829 0x6b2501ca030842))) (q (q (w 0x8a425b4027804e 0xb842c44bf9844a 0x2ff602f888e97f7 0x2ffe16382cb0c01) (w 0x18e2600c09306e9 0x300e1d9833f0b4e 0x27aa4efc33513bd 0x17ea4f5c33d025a)) (q (w 0x280c5cf45e38bc6 0x22dc3608617039a 0x22dc4ef4a038d6a 0x149c43f4b9f9032) (w 0x85c2ab8bfa980b 0xa525fdc5110436 0x16445fd4c078212 0x302628b893e97f7)))))) (q (q (q (q (q (w 0xbb2244c48916fd 0x145c43f4ab39566 0x6941414c0b8a32 0x303e1fa8410981b) (w 0x304648b893d1789 0x4f2609c3070825 0x2b6425a4c15822a 0x9cc14f44b58972)) (q (w 0x3a41838a1095b3 0x69c18784b89423 0xf4e1e98496982f 0x30662fd81cb0b3d) (w 0x169a60dc25d0a7d 0x1ad260ec1170242 0xb9260fc569169a 0x9542ff4c2184b2))) (q (q (w 0x10c0208bee9847 0x1242d34bef8246 0x74c2d185e8984b 0x2c760798b1c8bd3) (w 0x1ad440c82e115f1 0x164c22a87d70ad6 0x2fec400821b042e 0x96c3a847d78fda)) (q (w 0x4ac41586c68ea3 0x20643a187ed88de 0x15b436086b50c2e 0x1d0e5fd88010fae) (w 0x1f5a4f5c1d113d5 0x1f5e5fd880113ce 0x215a114c2290a7d 0x15144864801860e)))) (q (q (q (w 0x144452a4857968e 0x1f5c23387430fc6 0x85e10d821705c2 0x215a10dc26105d5) (w 0x167a288c5b310b2 0x6842ff474381de 0x1f5e02481e88343 0x1f8e1da83ad0a79)) (q (w 0x162a57cc11d14e9 0xcf42134bfb8b26 0x2a5a613cc1d0b4e 0x30a631983850626) (w 0x1fa4615c45d0e45 0x30be186840e985b 0x1cb258ec33d1639 0x18c3eb4c3195f2))) (q (q (w 0x1f5e60e85a7084e 0x30ce09080630281 0x30d642c83f71249 0x4743964c378d6e) (w 0xec461b8bac9873 0x280c4b880d901ce 0x2cbc36085d502e6 0x48c40583f71636)) (q (w 0x280e2b586b51032 0x2f6c61bc45d0efd 0x2cbc19e8c2f0b3e 0x48c40583f71636) (w 0x38c38880d901ce 0x1ad440c87851046 0x1b042ea86b710b2 0x2eb2617ca030ad6))))) (q (q (q (q (w 0x2c6c1d88b2f124a 0x39c091880b07ee 0x1ad440c882301b2 0x1b042ea86b710b2) (w 0x1cb261dcc2f0ad6 0x30bc61d8337175e 0x2c6c40583b11406 0x1ad440c8b2f0246)) (q (w 0x79a501c3f70ad6 0x48403184270092 0x79e09189ee80c7 0x18a597c12314e9) (w 0x179c3eb85a716d6 0x1d45f28bac80c7 0x7aa3ebcbb112e2 0x9ac139825714d6))) (q (q (w 0xcdc17b85a50d5e 0x11046148075066a 0xadc23b838306f6 0xec406981370ac6) (w 0x18c33581e7084e 0x39c06c812313da 0x17dc35a8819165e 0x216413f8a030d82)) (q (w 0x95e1fb856b0d6e 0x125c03a83950625 0x21942ea82570282 0x27b403186330d7e) (w 0x2cbc07380d90246 0x1b042fb86b51032 0x2164207827f1406 0x1f5c1fb856b0d6e)))) (q (q (q (w 0x39c36085d50c2e 0xec44f68b2f01b2 0x1ad440c8123084e 0x18e0f383f70ad6) (w 0x95e012836112dd 0x30e217bc0631861 0x15745a8431380c6 0xec19e8783094e)) (q (w 0x1e043ba877912de 0x16743324633865a 0x98429f46658762 0x16ec1ca839700f2) (w 0x10c1b0859d04ae 0x280c3ba872d1762 0x1af435486c10baa 0x109c17b80d901ce))) (q (q (w 0x15ac35a88190626 0x2164207806307ee 0x18e1fb856b0d6e 0x285c3b980e91861) (w 0x1174374406380c6 0xcbc5e442578dfe 0xafc35742f78612 0x143428586ae8627)) (q (w 0xeac1d985388d5f 0x25c628f84ca8faf 0x27b63f3845d0e41 0x1f0c501c45d0e31) (w 0x2d460e6829e94d7 0xbda0b1c16305c5 0x1a5217bc303066e 0xe5c29f4b6b8b3e))))))) (q (q (q (q (q (q (w 0x125a614ca1b070a 0x14b44cf4c2f872a 0x49c5174c318aba 0x135c2a18b50824f) (w 0x540078a86945f 0x2a1e10b84590896 0x240a10ec2170439 0x85c4784903842e)) (q (w 0x3e10b800e91e3 0x6200ac2170029 0x85c5554019842e 0x2a2610b8a889557) (w 0x2d2a3dbc2170f6d 0x30bc1c24217842e 0x2d2e01482ef0b4e 0x6c2189c2730625))) (q (q (w 0x94c29f41b1844e 0x19f2113c5390a52 0x11cc3754c39801e 0x6862d281a09877) (w 0x19a261ec45d0e15 0x30fe0078019002a 0x18e50b80630de1 0x3641868c270709)) (q (w 0x2b6c208840f14b2 0x20644928baf07ee 0x15ac35b86b510b2 0x2d7a41ac3f7106a) (w 0x4b42134baf84da 0xec41d68364984f 0x1be5d7806e9883 0x2f2a621c847159d)))) (q (q (q (w 0x21941788a2b1496 0x30e25e5c5650d7e 0x136261cc019002a 0x2f5c0c881cf0a4e) (w 0xde41bd847697af 0x20d6239883488ef 0x18da622c6a90a75 0x1e7a623c00f0032)) (q (w 0xa54624c54d04ee 0x1be1fb806e9897 0x284c0a08bef0b3d 0x185c03786f301b2) (w 0x1ad440c86c10baa 0x167c0968a62989b 0xe12627c1271162 0x11b41ca8bdb189a))) (q (q (w 0x5cc515802908d2 0x216452c83f7081e 0x2d2a626c5650d6e 0x32621380c9025a) (w 0x5042d38043084d 0x30761fb80d9183a 0x28ac60e83950709 0x1ad440c86c10baa)) (q (w 0x2164207802914b2 0x5cc1fb85650d6e 0x3c609380f094b3 0x109a60ec0490549) (w 0x4ac5048127184a 0x1322612caa7070a 0x2d02628c2990aa2 0x87c1724b4189e2))))) (q (q (q (q (w 0x314e1418bc105cb 0xa0c5e0821f0d61 0xb2c2ff4c5584da 0x3a43c94c57858e) (w 0x1dbc3654c598dfe 0x28ac1e5836f012a 0x11a40648301065a 0x11d437540c988da)) (q (w 0x12dc28c85fa98b7 0xa5c478819d046e 0x167c1358273052a 0xfdc2518b1d0a8e) (w 0x1ad445b86b7101e 0x11643834c5d8ad6 0x317e2ae899f0a56 0xa462d8c3b1849))) (q (q (w 0xc3449286f90192 0x206435f8865081e 0x18c36086170d6a 0x15ac35b88590822) (w 0x30745d640c987ee 0x32617780c8983b 0x2966236846914b1 0x7cc14c81f506e5)) (q (w 0x128c62e854704d6 0x7d62b586b707ee 0x2d7c1b9826b03e5 0xcb43f48bad09ee) (w 0x1c7c16d81f50f86 0x18c1fb87610f86 0x110461e832d0ad6 0x2c6c1d88c25106a)))) (q (q (q (w 0x2064360861705de 0x34c56d89250d6a 0xc0420880d901c6 0x1adc42c840f061a) (w 0x32452c83f70ad6 0x10440148bcb0193 0x15ac35b8859081e 0x7ce234846d07ee)) (q (w 0xcf42688a090cc9 0xe541cb8c1d0a72 0x1b0430b8c2505ee 0x1af435486b51032) (w 0x216420784110052 0x10841fb856b0d6e 0xcf4567896e83eb 0xdec21e8c5f0e06))) (q (q (w 0x2064233842103ea 0x103c20880290d6a 0xfdc2b586b710b2 0x23ac21341f58dfe) (w 0x1ad440c82ef03ea 0x3240f9825701b6 0x15ac35b88590822 0x2dac28d41f587ee)) (q (w 0x109c29c8259025a 0xec41d683b50fc6 0x95c06d81f506f2 0x1044207802903e6) (w 0x1af442c88190d52 0xfdc2b586b70d6a 0x31420f9c0c905de 0x1f0c0dc82db09fa)))))) (q (q (q (q (q (w 0x267a0fac7e70e3e 0x14e426485230a92 0x1c6439084fd0372 0xe541cb81f508ba) (w 0x185c2338c2505ee 0x1aa435a88190d82 0x104401480d30d7a 0x1adc42c840f0602)) (q (w 0x151a17bc3f70ad6 0xa642d2819104d6 0x6e416d8337066a 0x30f43f3871f03ea) (w 0xfdc58d84730882 0x29641778b1b05ee 0xa406986b51032 0xc0420880d901c6))) (q (q (w 0x15ac35b8859081e 0xec458d419187ee 0x15ac35a88190322 0x18c1fb80c903e6) (w 0x1ac410f877680c7 0x150c139887f17f2 0x36c6278b4b16be 0x1b0430b827f01e2)) (q (w 0xa435f8865101e 0x171c234846d02e6 0x2164207830d17b6 0xbbc1fb85650d6e) (w 0x2f2a064c063026e 0x103c014846908da 0xfdc2b286b710b2 0xcdc213419182e6)))) (q (q (q (w 0x326064819083e7 0x64623a84731849 0x1ad430b88190e5a 0x285c1fb856b0d82) (w 0x1cea0fac0c905de 0x87e23a83a9150e 0x25c4d5849b06dd 0x34c39d82a90e6a)) (q (w 0x236439a42f7865a 0x44439d85931892 0x12ac1fb82f7084e 0x34c2b586b51032) (w 0x87c61284730552 0x1b0435a86171032 0xbbc23383f70ad6 0xc3c0fa83010192))) (q (q (w 0x5cc0318307061a 0x87e25184b883eb 0x7d61fb81f51685 0x6e417bcc49052d) (w 0x18cc613896e86f7 0x6141f7849e8843 0xe5c29f82610daa 0x119c3bc8421072a)) (q (w 0x146a1f7c59305de 0x148c29c853d04b2 0x1e0c34a855d133e 0xd7c19b83350b3e) (w 0xd7c41b872c86bf 0x1aa435a881905de 0xc0c50b856b0d7a 0x117438880db07de))))) (q (q (q (q (w 0x119c50b83f70efe 0x1af435486b51032 0x132a1afc0290ad6 0x2cec1bd89fb0afa) (w 0x312a1f7c2a90372 0xfbc3f385930dee 0x34c233835f0552 0x2164208840f0602)) (q (w 0x3240fa856b0d6e 0x1bca031c06307ee 0x32649386e901da 0x10446268c5908ba) (w 0x18c2b586b710b2 0x1d1c21341f587ee 0x1bc078435f8222 0x185c5ed83850b8e))) (q (q (w 0x3c6234846d0d82 0x57c078830d0e79 0x1044207802905de 0xfdc2b586b710b2) (w 0xfbe0fa846f026e 0x109c3cb832d1019 0x25c0968b1d0796 0x1dcc4958b4b1456)) (q (w 0xe14078806f01b6 0x20641778a17061a 0x1afc43286b5116e 0x104420780290602) (w 0x18c2b586b710b2 0x11b40fa813707ee 0x215c39040f188d2 0x16cc1f780f10f2a)))) (q (q (q (w 0x15ac35b88590d82 0xa45e540f180c6 0x11b423480f10956 0x1adc42c8411081e) (w 0x1e4a078c3f70ad6 0x2b642fd43ef88ba 0x210412a825903a6 0x22dc1d883b50fc6)) (q (w 0x240411e853a8843 0xb1c16585fb04aa 0x151c25684b10506 0x9b42108aa70882) (w 0x1aa435a85b3142e 0x19ac23b859f0d7a 0x2ebc2d285eb00de 0x374177840f0052))) (q (q (w 0xfdc35b88590822 0x1b0430b826d0d8e 0x1b1c39e80f10ad6 0x1b0430b83ef04da) (w 0xfbe07880630ad6 0xc340c8c1910e5d 0x1c2a210c3f70f2a 0x108413680ed0d8e)) (q (w 0x1b0430b82ef07de 0x103c01486b51032 0x15ac35b88590822 0xfbe07883f700c6) (w 0x614210c7a70dad 0x3c43c981f5087b 0xd7c0c9447380c6 0x1da1afc09709fa)))))))) (q (q (q (q (q (q (q (w 0x285c3f18b5d04c2 0x7ce09681f28937 0xd7c3c683030321 0xbbc50b877308e6) (w 0x1ad440c86c10c2e 0x103c014830101a6 0x15ac35b88590822 0x3c40fa83f700c6)) (q (w 0x229c385406387de 0xb1c16585fa8323 0x11042a38bd718aa 0x1adc50b849b154e) (w 0x1ad445b88190b66 0x1af435486bf123a 0x1bc33584770b3e 0x1b0430b826d0d8e))) (q (q (w 0x2ebc2d285990b72 0x25bc06e83f70ad6 0x37433586c708ee 0x18c0378baf04da) (w 0xbbc07883ef0956 0x103c01486c10c2e 0x15ac35b88590822 0x18e0fa813707ee)) (q (w 0x1be385817f0d9d 0x6040c287a70d99 0x5fc3d386e081e3 0xd7e0dc8b4083eb) (w 0x19ea1f7c12b0e5d 0x27ba220c0f501fe 0x79e03181e711d6 0x3c00c80150035)))) (q (q (q (w 0x11de03189e688e7 0x1c2a24dc19d096d 0x154426344ad823a 0x171e4e189ee8963) (w 0x18ce4fd84f10991 0x199639a89250e79 0xcd40dc8633140d 0x8cc1fb87350cca)) (q (w 0x34c180872d0552 0x2064208840f0846 0x15ac35b86b510b2 0xfdc4f781110256) (w 0x79e03181e7142e 0x18c0f383ef13dd 0xb2c0d4828283cf 0x11dc03185c68353))) (q (q (w 0xa0e59a89008467 0x4ac385845d0465 0x79c03189ef01da 0x79e00a8c4680c7) (w 0x1adc42c80630821 0x14f2031c3f70ad6 0x95445842338a4e 0x171e1848bdc88ef)) (q (w 0x18ce06c80e70b4d 0x19960ec84f10401 0x1fca335c225035d 0x29743fc830706be) (w 0x18c3c2850b0a12 0x2e2a1afc301142e 0x2a1420987f301a6 0xa5c24d896e8d2b))))) (q (q (q (q (w 0x141c0b980d30052 0xd7c13a87b506fa 0x14342a3826b0d2a 0x1adc42c880f0a16) (w 0x22dc1fb8a170f0a 0x18c3cc85650d6a 0x124504874082e7 0x185c0b9812d084e)) (q (w 0x1ad41fb88190d82 0x1fca096c0630aca 0x5ce0ce81b914be 0x38c14c82db0e49) (w 0x2be43a0435f81a6 0x9ac154870506be 0x142c1fb850d0a8e 0x15ac35b880f02e6))) (q (q (w 0x285c3c28799025a 0xfdc582412d80c6 0x4b4031850b0a1a 0x13d41ab84e680c7) (w 0x1c9c0718708825b 0xd5e4298ace82e7 0x1c2a1afc46f0e89 0x1bfa1bec6eb01c6)) (q (w 0x2c0224dc71f01c6 0x6d44ac450d89ea 0x1d1e5868b1a8d2b 0x25b23bbcaef0e89) (w 0x24923dac70902e6 0x5cc54c480d96ca 0x20d638482c505b6 0x214e1fb8c431249)))) (q (q (q (w 0x1b9c33182611401 0x127c1968185084e 0x214c3e583e30792 0x30c42c687fd0492) (w 0x1164362852f0906 0xb1447885930896 0x1fbc095877107ee 0x1e7a124c0630e8a)) (q (w 0x1b1429084830422 0x160c505844b08b2 0x18c3f784ab0b26 0x5cc54c87088b1b) (w 0x163416282db0492 0x2bbc03187450256 0x18c1fb87450256 0x183c42c88308493))) (q (q (w 0x215e09587448b1b 0x34c135858d0541 0x229e16d829b0526 0x11f446cc4590d89) (w 0xdee2c9837b0906 0xf8c1a484fd06e9 0x11644f186c50f96 0x20433287fd0896)) (q (w 0xdec06981050f7a 0x18c3fb84e90372 0xa84135829286f7 0xdec0b9858d106a) (w 0x18c3fb81b9114e 0x13a616d899c86f7 0xdec3f783f70eed 0x256410e437b80c6)))))) (q (q (q (q (q (w 0x92442b837a8ccb 0x27e4332424980c6 0x81411f88f11662 0x11bc39a437b8402) (w 0x20d631386ac8ccb 0xdea287cad30a1d 0x1b4a1bdc1b91152 0x22fa369c6590a86)) (q (w 0x1bb412448a78ab2 0x131c01b83a28493 0x153414b80378992 0x6cc10e43a38a92) (w 0x152614a829b04ee 0x263a45fcbef0281 0x249e23683d10676 0x73e29381cf09a9))) (q (q (w 0x624acc1850dad 0x14e24b7c44d08b6 0x2794207499d95ea 0x20d641a82ea9357) (w 0x92403186ed0f35 0x278e0208bbe8493 0x1fbc3dac45d0f69 0x213c384812307ee)) (q (w 0x924155806303c2 0x249442381f293cb 0x1b4c25c41f387ee 0x29c44d546d3881e) (w 0x1ddc4f248478c1e 0x213c384812307ee 0x18c12482ab03c2 0x23ee47d81408eef)))) (q (q (q (w 0x1c2409183f70f69 0x74c10381ac8f6b 0x17942f582a50da6 0x19542d286170d06) (w 0x214c49281f30cb2 0x5020e9c3f7060e 0x13fc5b741f3953e 0x36407381d30f1a)) (q (w 0x165c379812303c2 0xfdc4b680630f36 0x213c379812305de 0x1e4c124806303c2) (w 0x2dc20e9c7770f2a 0x1e4c031879b09f6 0x1cba0e9c1d30eee 0x48c0e983f715de))) (q (q (w 0x784124884f0de6 0x22920e9c77700c6 0x92627d81b90746 0xe8e295855d133d) (w 0xa82124c2ab0491 0x197c30b868f17d2 0x2e842918acf0cc6 0x116461c45eb8aae)) (q (w 0x19409f465f8896 0xddc1db827c8da7 0x20ac142477786e6 0x229619b8bc890a7) (w 0x26ae31385b318a5 0x77a44ac895168d 0x2ccc37541df847e 0x2c0c5cf866c93cb))))) (q (q (q (q (w 0x11bc41349ef88de 0x28062378b78904f 0x200a503c4fb0aed 0x1cf2247c3db091e) (w 0x13ec2b84a598f5e 0x20dc48486c694bb 0x20860918820906f 0x2dba538c4fb0ae5)) (q (w 0x7f2543c70109f6 0x4b20fec195032e 0xcec5e4412d8ab2 0x28043a24a99867a) (w 0x2a9e1f0853c953f 0x4ac2378b730d8d 0x144e289880a95b7 0x16ea2f1c5e3035d))) (q (q (w 0xb3455e45e18bc2 0x9b422e872715df 0x2bd603187ef03a6 0x215a46cc44b11b1) (w 0x215c57a4b0180c6 0x2bd6031835f00c6 0x2bd40e9826d0a25 0x98457545139602)) (q (w 0x2bd62c8851295d7 0x2c061368adb0e69 0x2102582c4f50ae1 0x14343f44b0d8a66) (w 0x317a58ec2af15ce 0x2c143814b318896 0x2c762ab8b1d160b 0x2a0c23385231741)))) (q (q (q (w 0x2c9c32e868b122a 0xcd42ab83f7060e 0x2b9c53887e68d17 0x1be248ac557055e) (w 0x15d42b882af09fe 0x20dc48a86ea9507 0x155c54183350d16 0x1cfa48ac26d163a)) (q (w 0x155c58282af0a1a 0x2bd448a826d15b6 0x1cf2286c1d30a26 0x2b6c2ab82af14e2) (w 0x14343458a8704da 0x2bd428981d3122a 0x1a2e42287348a1b 0x1baa422c93d0929))) (q (q (w 0x245456d850d0d16 0x74c1368af50a26 0x1eb2286c1d31042 0x246c212468b916e) (w 0x1dfc2ac8ae49043 0xc1c44c49158f06 0x225c208491b834a 0x19fc2fb868a912f)) (q (w 0x128c0d284b70d0e 0x2b6233fc515096f 0xf0c2c5468b903a 0x13042c14a718b12) (w 0x24ac0f144c18536 0x2dfa0f1c35d0f2a 0x404232838d088a 0x13b41568ad30982))))))) (q (q (q (q (q (q (w 0x2a0e2a1889c8983 0x8942f1491b9236 0x694183891a844b 0x171e17885c68bc7) (w 0x19542d986830d55 0x16cc14446ab8cb2 0x2a1e27c85709237 0x132256cc0830f79)) (q (w 0x22a257ac321037e 0x6ec5a048a9812e 0x1a3c3d64b058642 0x2c760d2861312c6) (w 0x26e0b7809d0135 0x6400780150c95 0x24dc3358814813b 0x19ae42c892482df))) (q (q (w 0x26e240ac31911ed 0x23de5358411059a 0x2b62023c0471759 0x2c745b44937811a) (w 0x2b6635584109373 0x196242ac85516d1 0x2c761fb84110ece 0x1cb2413c8270e59)) (q (w 0x195a593c26d15b6 0x280439e4657834a 0x2adc28a8656966b 0x2806500873e8caf) (w 0x2ada1f7c3ef0cc1 0x2d643e14b418a2a 0x2b645ac87c49687 0x2b661fb8ab70a2a)))) (q (q (q (w 0x6400a8b590c95 0x11c4054b4b801e 0x246430e88190846 0xfdc2958ba108ce) (w 0xea41778559099e 0x11e07780dd1696 0x2b6432c82c51469 0x11e1fb80470822)) (q (w 0x225c2a18b9b156d 0x104432a8683034a 0x28d64dc8a00912f 0x28d43f4867f156d) (w 0x28d64dc87e88cff 0x19fc56ccb350fcd 0x9b40e688d08cff 0x19fc51a82c51402))) (q (q (w 0x2b642288463008e 0x1964162891a808f 0x19fe0d28411112e 0x1aaa2d5c6c30b55) (w 0xa241628ab70a2a 0x1aae32c85b3034a 0x1aac390825d11c5 0xfdc20886590c4e)) (q (w 0x26e439146ab808e 0x225e38c872116b2 0x11e02386ab01da 0x69447b46ab88ba) (w 0xfdc2ac8b7b0f8a 0xfdc33f48e38916 0x19fc58e87f08cff 0x225a023c04711c6))))) (q (q (q (q (w 0x11e02380ed0d56 0x1cb233fc46f0e59 0x117438882cd0f5e 0x1ebe59386ab8efe) (w 0x3b43888b27186d 0x99a023c0470f5e 0x2fe06280bf0482 0x11a120c5f7128d)) (q (w 0x71c4d040478b22 0x1ebe27c8b6e84cf 0x2c743e348979602 0x1ebc3e18b7109da) (w 0x1ebe2c88047112e 0x155c2b884f914d5 0x1ebc0768047112e 0x13e437147af8b22))) (q (q (w 0x11c3d78779112f 0x305c0d081e4808f 0x68609389eb039e 0x84432f84830f3d) (w 0x73e2ab8a870a1e 0x4ac50489090849 0x1ebe1fb81cd0e5e 0x11c1fb8b330e5d)) (q (w 0x2d643d7879691c7 0x73c160879e8f5f 0x1e4c3d7846716ae 0x1dcc3c6855711c6) (w 0x1232023c591008e 0x195c16286c30cde 0x73e1ed83f7060e 0x23e2246cb030e79)))) (q (q (q (w 0x1aa429f87af8a2a 0x123433c86730c4e 0x73e12e83db039e 0x137c29188450d09) (w 0x123a0e7c3db039e 0x73e0e78a0107ee 0x148c246c8350d09 0xf6c23385571742)) (q (w 0x1cb20e7c1cf04ba 0x30d433748359606 0x14ac22881e6908b 0x21143c084df08c6) (w 0xf6c42d8711106a 0x20d42478782906b 0x73e0e7867f07ee 0x117439082cd14b1))) (q (q (w 0x2db41fb85e30fce 0x183c417873a8cff 0xc1c32b82c50d86 0x20d622e83f70fce) (w 0x7ac40581911719 0x183c2f7865d0d8e 0x195c162826d0d86 0x32439081a5060e)) (q (w 0x3b406983f7106a 0x9740e7867f16da 0x195e53e87e68323 0x1c7c225845908e5) (w 0x195c2f180ed106a 0x225441845e387ee 0x2db42f1465784da 0x6442338ba10a56)))))) (q (q (q (q (q (w 0x1fa20c8c1cf0ab2 0x2b8a2f1c45d163a 0x195c391465d94e2 0x19fe3b386628caf) (w 0x195a16fc2c105bd 0x20c432c861716d2 0x270c56745e38bc6 0x11741fb87e90cfe)) (q (w 0x9b441b870a8caf 0x3b432b8723066a 0x6460e781910bc6 0x178e0c881cf0d55) (w 0x178c076845d0e21 0x6460e781910efe 0x5320e7c26d168d 0x315a2f1c11102fe))) (q (q (w 0x16440c8465784aa 0x1aa43d78c1a8323 0x97432c86550c4e 0x20643f6872e8cff) (w 0x1a1435686a30c2e 0x1e5a355c4df0a46 0xfba247c96b091e 0xfbe3cb878b039a)) (q (w 0x19fc35589250f29 0x123e1fb848f07b6 0x119c5d0852b0cbd 0x155c397812b0cb6) (w 0x19fc0f187968cff 0x16445b641e38956 0x78c3ca83ef0cff 0xd741fb848f0f26)))) (q (q (q (w 0x11e02381910ee6 0x1e6a0c8c91f111d 0x30120f1c047153e 0x11743f743ef8a4a) (w 0x123c3598726891f 0x9743cd81e30e8a 0x306a0f1c0470f0e 0x1214594448f8d52)) (q (w 0x1d9e2b088428d57 0x2eb23c5c2f510dd 0x29a42a447af85e6 0x18be178862e8a93) (w 0x2a62418c5071815 0x14241f7483585e6 0x1eb60d287ac87df 0x2eaa41bc2f11851))) (q (q (w 0xb6c442484394be 0x20de5128836908b 0x278242dc59716b1 0x48c4b6486f855a) (w 0x166a44ac3f7110b 0x1bc22cdc25d07ee 0x216c437877f104e 0x196a413c59b0ef2)) (q (w 0xab4376465b8256 0xab4406891490df 0x19642ea88230de2 0x238e26783f71826) (w 0x16444718b6d0f01 0x166e02388270b36 0x2f0a413c8f303c9 0x2b4a471c4670a46))))) (q (q (q (q (w 0x68247bc70711e2 0x206445b868b0d06 0x194432a86170bee 0x104425181cd0cb2) (w 0x1c14543870104ba 0xfdc44a86f90e06 0x6862c8855705de 0xfdc0d088850de1)) (q (w 0x686023886f0b36 0x185c40c87ed0e7d 0x1fc460986590ca2 0xb1433a468b87ee) (w 0x1306260825d07b6 0x2b9c45187e90d16 0x16442068703055a 0xfdc3298c128ceb))) (q (q (w 0x228c260873c8ca7 0x198409586eb055a 0x16441fb840d0916 0x19d40e68653066a) (w 0x1c045c887e68983 0xab4573873a8ca7 0xcd42608be10dd6 0xfdc44a8675039a)) (q (w 0x1986599872c8983 0x1bc41568ae70efe 0x13043c1833512ce 0x11c1fb859b0342) (w 0x13061d587ae8343 0x1cd22cdc94f0e75 0x14340d04675929e 0x1c603881428343)))) (q (q (q (w 0x1a2e45b89630f59 0x215a3d6caaf09ad 0x23d421248578342 0x1e1c1af825d07ee) (w 0x27521afc8570342 0x168c58c488590ae 0xb3c0e581cd038e 0xb8c50484270592)) (q (w 0x194431386171032 0x221423a84110cb2 0x1fbc22e87270e8a 0x1e1c12e885706be) (w 0x144c1fb81a10ffe 0x7345f045a38342 0x1b141d187fd066a 0x119c3a2844b08b2))) (q (q (w 0x1e1c1af87ef110a 0x144c2d181a107ee 0x120c57041a18342 0x1fbc2c987cb11b2) (w 0xa4c0a5829886bf 0x184c4b181e5033a 0xe8c3fe81cd1412 0x1d1424c8c4911b2)) (q (w 0x164c0c286e704b6 0x12661278bba8297 0x25a2289c12311f5 0x168e09187470a86) (w 0x23aa328c25d1595 0x38c38747478246 0xb8453848578dde 0xbac6228622910b)))))))))) (q (q (q (q (q (w 0x218423385870a46 0x48c2c8855704ba 0xb6c2c1851507ee 0x21861fb89e50b22) (w 0xfdc4308b3306f9 0x1e7a430c1e30342 0x218244ac5910aae 0x1982430c1e310de)) (q (w 0x7aa330c86107ee 0x265c10d41918322 0x23d4415486187c2 0x1d1456d846f0256) (w 0x1986330878704ba 0x9ac2f688e10531 0x2212410c82113a6 0x143c5e3820d0422))) (q (q (w 0xb6c108c45115a6 0x21bc2c885570936 0x78c33087ef0342 0x13b42958adc910b) (w 0x9dc4ee48e1894e 0x119c4b1889503ca 0x73415288210c26 0x118c5e388e10fd2)) (q (w 0x126c09182db08a2 0x97406983f70dfe 0x6840f1888510de 0x126e33087ef0efe) (w 0x252c0a981350385 0x2b942a6860b052e 0x252437c41c3855a 0x19ac28a88468cc3)))) (q (q (q (w 0x1c42335c3070b06 0x273a410c6f101c6 0x119c5e14847839a 0x287c471842490df) (w 0x184c30a868f120e 0x2214504837c910b 0x48c3908723039a 0x282244ac3f701c6)) (q (w 0x7341be812b110a 0x216c44a86530e06 0x221622e848b07ee 0x19ac2e982c51359) (w 0x1c8412e837d1762 0xfdc071812300ea 0xdf2335c45d0b2e 0x194c59884670cb6))) (q (q (w 0x194e22e848b0cd6 0x73419a8be106f9 0x198432988950e06 0x10740e18821110a) (w 0x70e22e80d307ee 0x112c2aa80190815 0x23c410e8ad304ee 0x238456e82a70a5a)) (q (w 0x102e2ab84a709da 0x102c61680e30e05 0x19841be812b108e 0x103420e88571042) (w 0x2a1c22e848b07ee 0x2e442ab85970386 0x11e24d81a1008e 0xb820e1c0ed0e45))))) (q (w 0x2f6432e840b8582 0x73423a87ae8ca7 0x282421284270396 0xb8c30e881d1032) (w 0x475858a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(5,83573018247301),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,10773132750418941878293),(24,70126110207823587592184006),(25,7674566192526900969608),(26,846777897163571333),(27,70126147164364328548991125),(28,77380439983340797851664537),(35,1121488674245763157),(37,128450951049373550557331463),(39,9076843046387410083975),(42,13825794191),(44,1108007568553951367),(46,64987179143083960426365063),(49,8120885333),(55,725163654659670032),(56,1261048029516038161),(77,47189743978921096183509524786616369169),(78,981897982156275784),(95,62870489056614781230874760),(100,810733705034899477),(120,1013398437113045020),(121,1612345298225651719),(137,1261054626988498963),(147,20804460563),(150,616563963369094323334083297414),(154,14362534021),(156,8412530502476195242009),(165,5030594711549484654668537693659177),(177,1441178270984003605),(181,123709488152726),(183,762659319474357767117593583620),(185,9150287705672744869909),(198,1040449724912705683),(199,8120606758),(200,29319144656560684773179400),(201,7416352313939464470676),(208,65976536834068),(212,1387164214124494893),(214,10773132750418941878276),(215,10773348923201055662084),(216,10773389486384832880644),(224,70126147164355531113824388),(225,8486204891529061244949),(231,169330495365149),(233,92914571714612),(238,105014636109975),(239,126455716831366),(241,810740299957198933),(243,981897982156013608),(249,2951807851951399550984),(250,8264866510883817201760),(254,1044936280432255139),(261,32038784983802034472189980),(264,633900564823210739552536993888),(267,1013429776953188487),(269,2621457),(270,102266259734690),(271,1603338098971279396),(273,911157118063833467322133741634),(274,262473513724754995070386872324),(275,111234678907652679683129385),(276,1657368647431487533),(278,7416419879479216906373),(279,140749636509869),(281,1657381293090275375),(285,1612464595372122159),(288,1950114167545733158),(290,102266662445202),(292,77380439965325850861543593),(299,83569326391320),(307,55528894357545),(312,51177427936563469212387987540404125700),(317,1108009767241474195),(318,1035945575865442438),(321,13504412838869617721397),(323,11363649242107862130708),(325,17180762173),(327,8523395679379461947524),(334,15053002578593220976646),(339,1044961022799421613),(360,564564738657337360201624461447),(362,1108016365116539054),(367,860291444757594268),(370,175925887344677),(375,67),(379,9445732866023784480916),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(392,11953868503918762827780),(393,1860040527677202491),(394,11953940565911115702276),(397,923348437818286213),(403,954875284611965060),(404,1026932878649892996),(405,1026937276964839556),(415,12027664488512367419398),(416,12027736546106405347334),(417,12027736550504854511622),(425,999917328669024391),(427,13245226163519336554518),(428,1035941177416278150),(429,131407076245678),(431,1116980676571955272),(435,1040449725718405270),(445,8560320675683117637768),(446,702645110458007573),(450,15053020595190753755202),(452,923326993851793540),(453,932334193106534532),(455,986377388634980484),(456,119860593524899),(460,15385070990219155111948),(461,1044947826982305928),(465,127008694321359),(471,13209454080476299665487),(479,1108003719927685270),(489,193520556679241),(495,202317522083857),(503,33551491928950896100589612),(517,12819341486),(528,98965711167540),(537,122060220711062),(540,1013428127551529110),(542,8301845569623179599924),(543,1531276106215890964),(544,8264848494286016135264),(569,981897982155915292),(570,31404776173098084071306849323332026372),(571,991279),(573,8560329696078257004680),(580,77380439969836048766910670),(582,60478508630057),(583,233653469315113),(588,6789163017631221293095),(589,1008898683561500757),(594,15302434965),(596,15436906723),(598,702609372504858647),(600,1062977070777655460),(602,881501563282706316697627066372),(603,486445391383273513),(605,15385071001765436489764),(608,30830597097011191943839748),(609,828750302635262087),(610,70126147096801536703266948),(622,77380329302881304672002182),(623,136905171460325),(626,1071984270166769830),(628,828761848245624985),(646,11342110805),(647,136904500019372),(648,1950287892530503709),(649,47831977238536),(653,1639370194458083372),(656,130307430383788),(660,1648378493358686254),(664,126456656355462),(675,1878068121400131634),(676,6936804533563708219540),(710,170979897286676),(716,1751936540138848260),(717,1008859098793811993),(718,1769950938648330244),(719,1787965337157812228),(720,12101392913613734617113),(721,3800421137436423536665),(722,1823994134176776196),(723,1842008532686258180),(724,671089676497059908),(725,3726548580652896616489),(726,26391030841352),(727,3800452665382795550742),(728,3578997151558109806600),(729,3547445),(730,176474166648857),(731,14352044320389790793794),(734,3318025),(735,3318029),(736,3318031),(737,3481873),(738,3547409),(739,262470492295739760873408970758),(740,1612345298024710185),(743,3449113),(745,3514649),(746,3547417),(747,3318043),(748,3547421),(749,3514655),(750,3547423),(752,2400521),(753,55616380669044203415732247),(755,3350821),(756,262474118076930293647676858374),(757,75263823089297989044871190),(760,53331213467656),(761,163279154626568),(763,3547433),(764,14499618272979467206722),(765,1783483730447679532),(766,14942340130748496445506),(767,1819512527466643500),(768,1842030525603495980),(770,20737073190),(773,68915560935102388437680265),(774,1400645875143065608),(776,3449143),(779,3547447),(780,7674777890300112208007),(781,80273342496875),(787,3547457),(788,3252551),(790,3219781),(791,262473514794756239832910438404),(792,3318085),(793,15089819494548301324294),(795,756685010740740136),(797,1108007568822427798),(799,2695216),(800,3481929),(801,2941257),(802,815235655193903188),(803,1026900988382969956),(804,14610298737421724516418),(805,900800198816596040),(806,954843394345042004),(807,963850593599782998),(808,6912548872),(809,9445840977704145813660),(811,1819512527668027441),(814,1153056759973658798),(815,123708884025396),(818,900773258164101192),(820,1035908187637710950),(826,900766659550552089),(827,684627416702812184),(829,1008886589873487968),(830,810728206269186100),(831,16711999717),(832,1878060425020088388),(833,3481957),(834,202317522141225),(836,1616814808764809224),(837,15681592505930850148393),(838,1121456787267821609),(839,3481959),(842,1044961022799356073),(843,32946918338680239438708780),(846,657604719426961424),(848,176473696837640),(851,118211594543305),(852,3481969),(853,120410953269398),(855,227056332455986),(856,8120664112),(857,391842307860848669),(860,123709488251030),(861,828754151395762311),(865,15385039458423552778281),(866,1117012568181407864),(867,170430141186079),(868,1612349146651205670),(872,136351858229289),(873,10330505457795518857223),(876,66524480446484),(881,2040040),(886,2039992),(890,7379161553578062700611),(891,1548409),(899,981897982155882520),(902,193529013477473),(906,170430141210649),(907,991292),(916,1031442526463664276),(920,1121523316177911986),(921,80273342496798),(929,119989023840511190087385094),(931,10201260055),(933,1026937826452086931),(936,544964694721667089),(937,1153047963343970510),(939,9150490359409638965264),(941,74960817064825511073480744),(943,1108003719121903763),(945,14942159953224739758086),(947,1071983720276877513),(950,8120606749),(951,23623114769),(955,70126184003803232857030790),(965,32039670540121858879045636),(974,64987400661665223802036359),(975,140753998954682),(977,983027757818548728225922727940),(979,991249),(981,7859141737249454235781),(982,1400676115538296870),(983,30830486416546749686530052),(985,21475270685),(986,9150598454047033450581),(987,8449622213886123122823),(988,136347495112727),(990,1116972980930379896),(1003,202317387915335),(1009,202316515500080),(1014,1540401503373287455),(1018,1026940575633997924),(1021,12987985061900918005828),(1024,13134536690778379984932),(1025,12618036868861838114889),(1026,136353737015324),(1027,1117009813629804597),(1028,2892057),(1029,1540282755446382614),(1030,454916894383292489),(1031,3416421),(1032,12618009843414641926169),(1033,11363577188362718978073),(1034,1044961022799618249),(1035,118211594543302),(1036,3383639),(1037,13134581735571753304113),(1038,3383607),(1039,20892398829588),(1040,6198808653876867432469),(1041,153937466564628),(1042,140753462083795),(1043,1896041834153820196),(1044,1265563178176757782),(1045,1540282755446104086),(1046,20804182038),(1047,170430141210655),(1048,32946955232168386186657838),(1049,122060220809366),(1050,262474421489161483201370275844),(1051,123324010841229073163264048),(1052,968391031363379333),(1053,1387154318519672857),(1054,140754200363223),(1055,1121531562716209321),(1056,1612349146651205702),(1057,7220787912409933663549492291813412),(1058,101167217746067),(1059,3800421137436624887830),(1060,20737130544),(1061,262472003637517751443241058334),(1062,3579060207451055112223),(1063,833250051756556328),(1064,16712007895),(1065,846844077627690166491336065044),(1066,169881459138601),(1067,734172511369601045),(1068,3416405),(1069,136904701649097),(1070,8596867351469420511256),(1071,8707894651363880632489),(1072,794641),(1073,74357498236005668642955430),(1074,3514721),(1075,2892097),(1076,436900846270644272),(1077,193529012559952),(1078,999917328266346631),(1079,16712056927),(1080,27716370470),(1081,169328347742228),(1082,9150274193224595308596),(1083,2547760),(1084,1153058408234393753),(1085,2891897),(1086,226505905651792),(1087,262470492037476332793191841836),(1088,140754200223928),(1089,9445633786827888050248),(1091,959370087072440467),(1092,7933005284632488460420),(1093,1531270607113789465),(1094,66524010545172),(1095,1477234008990973960),(1096,53332622835760),(1097,3416373),(1099,16711983305),(1100,25692699239112873404039188),(1101,2924885),(1102,30528992889958886600376340),(1103,436895898468384788),(1104,1108007568822427783),(1105,16712007864),(1106,17614096576439607659686152916426702852),(1107,136904701313193),(1108,8560194574892745908377),(1109,3449209),(1110,3579051200253008257049),(1111,2629753),(1112,991280),(1113,207263646760980),(1114,1031441426146336915),(1115,3383655),(1116,14610321265866765189166),(1117,1531270607113969684),(1118,20804984882),(1119,103374595819432220456828935),(1120,968358042658701342),(1121,163280832479254),(1122,32988906012708),(1123,32988906012692),(1124,3557007380),(1125,3557007385),(1126,21475328041),(1127,9187433413538822389784),(1128,3726512548007385571366),(1129,21475328017),(1130,7416419867934143488133),(1131,11363649242107861958661),(1132,136354543026296),(1133,8560320698775009566884),(1134,1387154318989631508),(1135,684600476050317336),(1136,136904701681871),(1138,3449161),(1139,436893149219569732),(1140,3579091732649990471688),(1142,382843353399721992),(1143,436893149219553288),(1144,103915996954786),(1145,3449129),(1147,616560033622162179759059173400),(1150,1044961022799618212),(1151,828761849185075261),(1152,20804182054),(1153,103915527094429),(1154,193520556761119),(1155,3514711),(1157,10920927384338698674214),(1158,1531270608053510173),(1159,140754200363239),(1160,53332622835772),(1161,6510329916),(1163,23623114825),(1164,2621481),(1166,3514697),(1168,193520556818449),(1169,3407920),(1170,1531279404348096585),(1171,463924093772226582),(1172,106394032320669958513164385),(1173,8412616116498780954676),(1174,2621617),(1175,15385706057141853003844),(1176,186926976639044),(1177,1477234008990990344),(1178,12101501001654193168409),(1179,9150490368207477612664),(1180,609136020754357694537387278470),(1181,436895897998622740),(1182,3023201),(1183,59380138115120),(1184,454916894383218758),(1185,12101519022650443767878),(1186,12819218605),(1187,1333121018595975206),(1190,11363577184513824161817),(1191,46732801204249),(1192,180871340670984),(1193,109960827248721),(1194,18858385488),(1195,436893145997934600),(1196,8301845569623179034640),(1197,170426852696089),(1198,26390829457433),(1199,20892801507336),(1200,382843353668198408),(1201,3481897),(1202,1771072098453726330888),(1204,3210102802481169088534),(1207,123708883837075),(1208,1031448572636536996),(1209,756658070088278056),(1210,26389956968468),(1211,193535522234465),(1212,12618969110135271899158),(1213,14361501719),(1214,1261048029516038149),(1215,27649343536),(1216,170427859386390),(1217,95668787273862),(1218,8560320698775009263749),(1219,1540278906014556182),(1220,270242367599198216),(1221,2693494877130267500566),(1222,1261037034399662085),(1223,3579091736498750930966),(1224,900767759061950487),(1225,6510157884),(1226,4543769842966944693432111093366920),(1228,6510215216),(1229,3579091736498281168918),(1230,60480388079696),(1231,135255903969502),(1233,9076838540034976899143),(1234,1121531562716111001),(1235,1153058409375146137),(1236,2693440830086247030804),(1237,8782530966338520241272636886368262),(1239,175925887311889),(1240,122602056712252),(1241,1121531562716209305),(1242,28790497353),(1243,3221536790),(1245,1044961022799282285),(1246,1771072099553237975048),(1247,2693440830086247030806),(1248,118211795779732),(1250,1603340847750209572),(1251,126037453499358650271703108),(1252,10920801280799883444249),(1253,1612349146651058246),(1254,15237506057473788264470),(1256,69823804902881143901438114),(1259,900799093062967305),(1260,9076838540031285583911),(1261,1121522215726686392),(1263,108211478892378172974243878),(1265,178283314409033577145766584324),(1267,8120967262),(1268,7416419867933875028103),(1269,1612476689999912967),(1270,125351037239324),(1271,31133418915284153847300127),(1272,936859236700323909),(1273,12101519022649973981192),(1274,66526963810377),(1275,959382182505652377),(1276,1022420481855627428),(1277,1022418282630906004),(1278,968391031027835033),(1279,8449437547608159715461),(1281,123708480487452),(1282,13208332683068834390054),(1283,1121531562514907305),(1284,170430141087775),(1285,9445845480204194480309),(1286,21542740041),(1287,9076766473640080891927),(1288,126034243319974085320417305),(1289,1787965337627713540),(1290,2940969),(1291,991273),(1292,136353737719928),(1293,15053020599039849799746),(1294,1261023840260128773),(1295,1612349146651205673),(1296,193520556793887),(1297,140753998045279),(1298,24696938544),(1299,1540278906014343187),(1300,6510157865),(1301,8120967248),(1302,1117010919383703672),(1303,13209264929290070597670),(1304,20803952659),(1305,30528992813381748808515604),(1307,6510157872),(1308,15906668716),(1309,9150589481488167305336),(1310,207263780880409),(1311,46731324760084),(1312,170428396429350),(1313,911213333151293993680575471624),(1314,53332622835753),(1315,99135643833552435346219033),(1316,1657465412978065488),(1317,23623114829),(1318,24696938576),(1319,170427658002457),(1320,1950110317778518038),(1321,46731324792857),(1322,130856783634622),(1323,74960337607122626161082516),(1325,1585377026507497544),(1326,1153058410315161769),(1328,131404324577447),(1329,170427591024662),(1330,14026743905),(1331,544994935452770340),(1334,66522131365896),(1335,66522131382280),(1336,140753998831806),(1337,1603340847884836932),(1338,66522131382292),(1339,1153058410314768537),(1340,2621629),(1341,108312969494662),(1343,10920927381589449711621),(1344,436900845800882224),(1345,30528513261094473547677716),(1346,195720251220036),(1347,1153058410315161801),(1348,65894390187793823386845316),(1349,194065480204296),(1350,13134536697924198670341),(1351,981902380337037398),(1352,238046817804313),(1353,3547196),(1354,9076798001594171441302),(1355,186923084324932),(1357,136353267556472),(1358,3800484181232660586504),(1360,815249400096071828),(1361,12027664488512367419431),(1362,8412674679794329354372),(1363,1657385142521823249),(1364,9076798001593969074199),(1365,8412697195593711812805),(1366,74356870952116172952322182),(1367,2941239),(1368,193520556646417),(1369,53332622671920),(1370,1400633229484130312),(1371,16712040636),(1372,91812442480648),(1373,574473698510493251341944684678),(1374,4026941462),(1375,7859209291242790887558),(1376,56628070391830),(1377,70126110207819738898301060),(1378,74357498236005667501834374),(1379,170431214927919),(1380,959382182505652371),(1381,56628070391816),(1382,421967749342159459622477478531062644752388),(1383,12618036865013211799574),(1384,131407076245695),(1385,16711786684),(1386,1585320400517718047),(1387,14698602694),(1391,3088737),(1392,9445746397715132653728),(1394,136905708282040),(1395,16711950520),(1396,6789217058628868120709),(1397,202317388062737),(1398,63778253305456582278062212),(1399,29140413816854),(1400,7248551953),(1401,1612345298024783945),(1402,8560320698774204096645),(1403,60479649742896),(1404,544983385748217876),(1405,62569327548887949571621000),(1406,981901280825409620),(1407,1603336999258398788),(1409,1585320400987488287),(1410,1040457421494231173),(1411,1121526065091354820),(1412,1108003720128938134),(1413,12544240880419002884121),(1414,13208359705767049830470),(1415,1008926177527193756),(1416,140754200281278),(1417,1531279404348022804),(1418,1603340847884836900),(1419,436900847009062934),(1421,1540278906820018201),(1423,3088695),(1424,1603336998251765833),(1425,8120606742),(1426,1108012517295800498),(1429,7268863942938726662278),(1430,170430141087763),(1431,66526292156436),(1435,1071984270166999238),(1436,1044962122311262409),(1437,8449455562006065258644),(1438,8781695141208057897161),(1439,8120508433),(1440,16711647341),(1441,9445854489055131861064),(1442,8449545644995674964101),(1443,1387155418031472669),(1444,1040449725517054102),(1446,227055460081689),(1447,1031441426750709908),(1448,170431214927913),(1449,9445746397715132317841),(1450,170427859329049),(1451,16711925950),(1452,140754200355017),(1453,117112082899092),(1456,127008023134415),(1457,27918082121),(1459,21475172369),(1460,170431214952489),(1462,140754200355045),(1464,16712007905),(1466,136905707823257),(1467,423365854844108825),(1470,1153056759973920974),(1471,1153058409241362638),(1472,1387137825643929620),(1473,8560329692229227577479),(1474,238047623110681),(1475,66524010487828),(1476,66526292385823),(1479,7674750867053080682629),(1481,47831977345055),(1482,7932928713543084351635),(1483,13134536697925339783204),(1484,75324666880020),(1486,1261030437329993745),(1489,136904298913976),(1490,202315508604967),(1491,122060220457095),(1492,122060220211335),(1497,9150292209824074612856),(1498,252559716987521837668862312452),(1499,262463237744553761983627837444),(1500,55617081717386495296479377),(1502,1193490186344906756),(1503,178283314408939000453610389508),(1504,51177306242105847302383458256748167174),(1505,16712057054),(1506,1657385142522028080),(1507,1008926177124515936),(1510,923348437818704008),(1511,7859258844035449143429),(1512,954848886466486293),(1513,8191322730618124664967),(1514,8191322753158112985223),(1516,103915929854108),(1517,119687567288493311217205314),(1519,9076870068535266394247),(1521,828750302635253896),(1522,1396172512085401625),(1523,9187541524128665772196),(1525,227056063782953),(1526,12101528030949210136644),(1527,12618969110132251762695),(1528,29059375154),(1529,492749102924242514252317917318),(1530,2150170653798360943369593620054020),(1531,12544168813478311010341),(1532,1603336999258267693),(1533,135255031529662),(1534,1477256000834183236),(1535,1842030525804879918),(1536,8560226109437932413073),(1537,274848683283127074027672223748),(1539,7859159753297432559769),(1540,454916894047707184),(1542,11363649245956354228265),(1543,186931137388564),(1544,60479649685552),(1545,12544240880419607224340),(1546,153933305774099),(1548,2150098843603384418182525842767876),(1549,202317387923497),(1551,66526762426393),(1552,21475328045),(1553,1819512527466668076),(1557,126458937524252),(1559,193520556679237),(1560,127008694321327),(1561,1261055727171215367),(1564,981897982156111924),(1567,1035947774888738918),(1568,1477232909882040388),(1572,140752388006067),(1579,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751910,get4 s2751910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a0b1c16302f1 0x52a32dc0470f6a 0x4ac245835f08ea 0x17740b1414b8e8a) (w 0x58e40586630c4e 0x58c23383a311b1 0x36c0a588470ffa 0x1174393812b01d6)) (q (w 0x196c24d81a107ee 0x1e1c12e81e30e8a 0x2d3430e4047808e 0x173c45f414b85d6) (w 0x1874310881d1032 0x11e286804682c7 0x1c8a0d0c2ab0dd9 0x18020f1c70301c6))) (q (q (w 0x15221afc25904aa 0x18c023447591e2 0x126e1a782fa808f 0x2f022a4c9050e15) (w 0x1cea104c209058e 0x444416465b8d8e 0x45c414813c8cc3 0x165c2b8411787fe)) (q (w 0x113c22f81e68cc7 0x1ed6404813c8cd7 0x202e237811d092a 0xbaa414c4610dd1) (w 0x1eba32bc2e70cae 0x116457e48478762 0x13bc46d48858896 0x117c2394895894e)))) (q (q (q (w 0x6ec4c24473889e 0x117438d48bf894e 0xbaa475c45511c7 0x23d616482cf1846) (w 0x23e616482cf0bfd 0x1e8c1fe8b210c91 0x9425c47a3884a 0x24260918b2291f7)) (q (w 0x208c2e5881d1059 0xb9414449158246 0x13d437142e58596 0x246e59789150f36) (w 0x9b42e5881d0cb5 0x48c12e8974923f 0x245648d89150ee6 0xac248dc6c70dd5))) (q (q (w 0xb34414494989ea 0x180c40e891a9053 0x1bcc1368829050a 0x245648a80470df6) (w 0xdac1b483051149 0xbcc17a842286d3 0x2dc2e2867885eb 0x171622a871e816f)) (q (w 0x1cea452c8eb0f9d 0x171248dc26d149e 0x229448a80e108c2 0x171648a80e1008e) (w 0x15a435f88650a91 0x171423080e10e4e 0x241439b4549922a 0x1f642b486bf10ca))))) (q (q (q (q (w 0x15262e280470a92 0xf6c24a8b850cf1 0x9b4385846f0e32 0x16445ac84610e3e) (w 0x152448a80e108aa 0x11c36387368a93 0xd8c26045c584da 0x50440884950086)) (q (w 0x18542e9890710ca 0x11743e7846f0b8a 0x152438d8737023a 0x39407084cf008e) (w 0x245a260c91501ae 0x30e22a4c56515be 0x11543c745c588be 0x1e6a408c4c1008e))) (q (q (w 0x20443c9846f183e 0x1712408c4c10e5e 0x145c1cc48a5889e 0x56c1b4864906c2) (w 0x167c0bc879502c2 0x30e406a80df11c2 0x1184227845f0e26 0x19bc33885dd11ca)) (q (w 0x125419b832f0cf2 0x1e243cc83db131e 0x4742c88b590f1a 0x11543c9872f08de) (w 0x2454023878f1022 0x2e24379415b8982 0x56c38486eb02b6 0xf6c12e886882c3)))) (q (q (q (w 0x237c4148910866f 0x115437f83db0de6 0x5842c88b590df2 0x56e0ad80470df6) (w 0x58612e82610da9 0x2bba1b4c0670b49 0x2124606439984da 0x20461368c0c8983)) (q (w 0x214a01cc0390af1 0x17342e588931032 0x20643f64829827a 0x8344a24849903a) (w 0x21a616f850e90a7 0x20a2488c2af0ae9 0xa2c606482981c2 0x1eb2145c26d096e))) (q (q (w 0x1eb64b482a30a82 0x1eb423385450bd5 0x16be19a81cd0b5e 0x1eb201cc2ad0071) (w 0x287a2d1c5a30a8a 0x2f0c29182a5155e 0x7345024915839a 0x1b0430b865a928b)) (q (w 0x2f1a32dc26d0ad6 0x2eda4a5c44f08be 0x48c2d1496784e6 0x168a4b4c1cd0b47) (w 0x4f24b5c1cd066a 0x247e09180e1123e 0x29dc4b6c85310d1 0x2d324cbc55714e2)))))) (q (q (q (q (q (w 0x1fa42e5852b10de 0x1d409185af0282 0x6843c945af8efe 0x118438f85af123e) (w 0xb144bf41a19296 0xe4417e45af903a 0xe8e24183a290df 0x4ac3638545159d)) (q (w 0x25fe241849e923f 0xb9a42ac8550515 0x94417548f991f2 0x19b4482425191f2) (w 0x19b24d6c8491343 0x285c3bf49b99092 0x273e1a483729387 0x1ad44e9c8490e59))) (q (q (w 0x7c0b349d58ad2 0x17642ea80df0286 0x27761378c0c82cf 0x27524f0c0691439) (w 0x315c4ee49d5942e 0x306c4a38ba51062 0xd9403683149063 0x1a5a18ac3db1266)) (q (w 0xcd41138529040e 0x17e4315869b062a 0xf6c11185090b6e 0xfac1f281e68447) (w 0xc561548474844f 0x11d62fe88f505cd 0xdda2dbc32f0f45 0x18ae18e809709fa)))) (q (q (q (w 0x6540cb8bb90d39 0x1a5e00b800d0026 0x1db434dc4610e15 0xc523d1c9e708de) (w 0xc56397872b0212 0x11ea47ac5fd11f1 0x315c173493387ca 0x292c47a49dd8bfa)) (q (w 0xc5423082370e16 0x11d218ac2ef0e82 0xc544ea48f59496 0x279c237846908da) (w 0x1afc43286c10c4e 0x10a218ac7a30ada 0xf4c5ed849506c6 0x2f6c1ec84968f47))) (q (q (w 0x16ec3d180790922 0x8406a859f0b3a 0x1ad442486ea87b3 0x293218ac3150ada) (w 0x3541ec8bbf07b6 0x1afc43286b51032 0x1a6c01086bd0d52 0x4f40a08bef0ede)) (q (w 0x27540f083150246 0x1b042ea861705de 0x219435a88491032 0xdea18ac56d0d7e) (w 0x107c269437b89fa 0x6ac47d43d98a82 0x13f446d441f931a 0x8c01284bc8d37))))) (q (q (q (q (w 0x1e8e0ad8702897b 0x22d418e849b06e5 0x22540ca88bf012e 0x9f422f80148937) (w 0x18ac2278373076e 0x1c0213ec31d012e 0x1be43788703128a 0x22563b188f89093)) (q (w 0x9bc10448bf827a 0x15342a88ac48413 0x270e18a89c291f7 0x196e18a865b0f25) (w 0x23fa2dbc5b70851 0x185c363871704d6 0xaa439d85670d82 0x22fa47fc3150212))) (q (q (w 0x48c0a0847717de 0x1fac3d488ff0dfe 0x175430b86271386 0x159c35a88190d82) (w 0x1c7a32dc3150cb6 0xc5618a865b08c2 0xc5232dc6f70531 0x25f42d2431588aa)) (q (w 0xc9426547a98ec6 0xb3446248ff837e 0x16cc14548c5834a 0x1ff43cd89450d26) (w 0xc543e587f70f0e 0x904349428b8dc6 0x1e6c120c945039a 0x1f2c3fb87870ffa)))) (q (q (q (w 0xa2e18a828b0b22 0x224c47986a91061 0x187c31086230bfa 0xcdc176846d08d2) (w 0x942418c25d07b6 0xa2a4bec6270b4a 0xe4378428b8a0a 0x2cb42d249c38f0e)) (q (w 0x19c313861704a2 0x251454e869300da 0x1eec19a825d039a 0x1c9c3c387f70ffe) (w 0x2122128c461062a 0xe418a89c3142a 0x2abc15048498516 0x17ac291854507b2))) (q (q (w 0x48c4c784671786 0x25a419a877f07b6 0x94619a82511092 0x7941b284b31835) (w 0x22dc2fb891d0d46 0x7344a286930d22 0x1e1c1ed825d066a 0x164418a87ef0fee)) (q (w 0x189423a425184a2 0x11b423485d3060a 0x48c522814103e6 0x1c8c381807507b6) (w 0x1ff414584610072 0x1fa43fc87b1062a 0x164412887830fe2 0x94618a82510ffa))))))) (q (q (q (q (q (q (w 0x24540a5c4670295 0xe437c825d0246 0x1f1418a87cb0516 0x164412887790f8e) (w 0x115418a82510f96 0xa2e4dc8b0284a3 0xc161ed83150e8a 0xf6618a87cb0fde)) (q (w 0xf6c12e8a43111d 0x12ce354864112c6 0x12541d884690445 0xf4c1ed89350966) (w 0x175432086a90cf2 0x11c09181410ba2 0x2242111c2ef00ea 0x88c1ed825d11be))) (q (q (w 0x245c4e9866c8447 0x161a111c2230bd7 0x117c04e852b0296 0x1de437c825d089e) (w 0x9441ec85590446 0x2d0c0d086fe8297 0x52e12883d90296 0xf6423089971295)) (q (w 0x97460488308343 0x27430d82cd07b6 0x543358c3908e6 0x265c3fa8019001e) (w 0xe4230844f08be 0x6861ec81a105de 0x52a111c2cd0981 0x9b4260414b8342)))) (q (q (q (w 0xf642c8814a8343 0x94612e85128297 0x242c1b289d91789 0xf6c2f7863d0d4a) (w 0x52e22a814a87b3 0x11ce1a584f709cd 0xc1c51985451139 0xf6c3e44513834a)) (q (w 0x1004218461b949a 0x19ae1838a848c7b 0x1a46285850909a5 0x3062349c8dd0821) (w 0x3b446341c7838e 0x1ec62c987528d47 0x188a418c11b14e9 0x66c2aa448f891e))) (q (q (w 0x11c3c848498332 0x11c32648918f1e 0xd14218489d862a 0x242e1838a7291bf) (w 0x2b8246fc47f11bd 0x11c3ac494588fe 0x2bf24cbc75d1297 0x13aa4dcca8f008e)) (q (w 0x270e2b084310a9e 0x2d4a4e9c55f133d 0x1d454549d588fe 0x14ac1a88b3693b3) (w 0x504010813c93cb 0x74419e85a29403 0x157c2408bfa867b 0x28162a98b5a8b47))))) (q (q (q (q (w 0x104401f80250f15 0x285609e8143082a 0x504020804309ad 0x2c7c53140f381e6) (w 0x2eda50ec8b10ad2 0x28040a082730082 0x175450e82a1054a 0x15a436086171462)) (q (w 0x15342a984309467 0xbec17e8430946b 0xb3422e801a9487 0x97418385aa94b3) (w 0x16ac22a864c8b57 0x191c157863714b2 0x180434c851a8b57 0x180619a899a8a37))) (q (q (w 0x20644e68a230851 0x206441d8ace8853 0x4f42e685cb1126 0xc543e7469981c2) (w 0x4e43be499b808e 0x65c0cd84e6939b 0x288e3ae85610696 0x296624384851871)) (q (w 0x297e3c883151121 0x265e22a8ba3132d 0x19f432388550cd1 0xab427c84f30c6e) (w 0x1bb43718591055e 0x298e009800d002e 0x1a5e12782610d2d 0xb1418386c307b1)))) (q (q (q (w 0x16ac28787590ec2 0x212427684010c8e 0x83c3b4825d0dc6 0x298c325855b0336) (w 0xab433e82af0c6e 0x5c00680130dda 0x1644170865c87b3 0x133c2ad82190426)) (q (w 0x13243b243d987b2 0xa5c02386448b57 0x6540098199055a 0x277a361c3d90eba) (w 0x13642918bc308ce 0x1d9444b864b066a 0x258c3478907128e 0x1d745b486130c2a))) (q (q (w 0x1dc4361867d07b2 0x4c0068017039a 0x2dd43a446138dde 0x1dc437785570c26) (w 0x1a3e12e86368c27 0x4b415784f51151 0x1b0e0cd81970026 0x52a454c59116b1)) (q (w 0x11c32688a90cfe 0x1d7430987690d86 0x5c377877107b2 0x21221ecc013001a) (w 0x24b40ff46138802 0x189c0cb81950122 0x1aa41ef869d0d82 0x4c00680170d7a)))))) (q (q (q (q (q (w 0x1b0c48c86368d87 0x5c00686c10c4e 0x138c29185650026 0x65c44e864f0ac2) (w 0x4c006864b0336 0x1d72361c769002e 0x4c0068907913a 0x12044e9492d802e)) (q (w 0x274e4fa876092c7 0x84c16a49df92c6 0x277c23385610432 0x343258769125a) (w 0x274a16ac0170026 0xe42496c4670902 0x614225849f073a 0x31044ee49d38b26))) (q (q (w 0x9543b5874f13ea 0x1da427886470a2e 0x1a5c154867d0a72 0xf6c3428749178a) (w 0x2a5c00b800d0026 0x1d242788647060e 0x274c3b083db0d0a 0x1aa41ef869d125a)) (q (w 0x1af43138859123a 0x159436086b70d7e 0x192c29586130eb2 0x4c2918017001a) (w 0x1da436182d509b6 0x4c0068017120e 0x11cc50b863685ab 0x65c44e864f0ac2)))) (q (q (q (w 0x4c00680170336 0xf6216ac2d50ed2 0x4c0068017113a 0x136e198836488e7) (w 0x184a194cb5b0651 0x1ecc00d46138abe 0x5c006864d08c2 0x159c36086270026)) (q (w 0x1d34322865a8c97 0x4c0ca81990c96 0x6540cc865a8c97 0x192a32dc74d07b2) (w 0x21241fa85671166 0x3400b864f0abe 0x11cc32d80d30026 0x132a32dc6ef07b2))) (q (q (w 0x121c1c846858a3a 0x118c3874391890a 0x240234bc6d9059a 0x1d3c62b85a503a2) (w 0x3740778a930ed6 0x185c1368ac70d2e 0x192c16a85670d82 0x1a5e37783d90cb6)) (q (w 0x64e0a881930565 0x2c8a361c71707b1 0x3743a1470f8222 0x20cc1fa84110e87) (w 0x2c8c480811103a2 0x1adc42c874f0722 0x1b0430b8ac70bf6 0x9b416a864b0ad2))))) (q (q (q (q (w 0x1b0c163876b0596 0xf64239864f0d2e 0x3400b865b0dde 0xce426c42d58026) (w 0xfec20843d983a2 0x1366233843088e7 0x1232325c3b706b1 0xb14287448d84ba)) (q (w 0x2ada32dc20f05ce 0x1b0e506869794f2 0x13d41ad83870a42 0x1d24109820f09f6) (w 0x123629183db091a 0x14842a486c30ee1 0x1b0e255820f070e 0x18945e1886510d5))) (q (q (w 0x1a5e1ed85150d2e 0x14e435686270cb5 0xd6c25583db0d2e 0x196e10984cf0d86) (w 0x18fe12e863f1269 0x1caa347c68f1821 0x196c2d5469788de 0x148c0cd8195091a)) (q (w 0x184c3a98387064e 0x119c1ae85911786 0x15243b886970c9e 0x4c00680170cd2) (w 0xcb431f8636891b 0x5c27184eb09ea 0x66c0cb8013001a 0x13d434745ab85aa)))) (q (q (q (w 0x1b8c009800d002e 0x12342d5c5ab0a46 0x5c34b864f0ab6 0x15243b88013001a) (w 0x16ae2ac85aa891b 0xc9c26589250c8d 0xd6c29c83870a2a 0x84c0cd81950a46)) (q (w 0x4c006801706ba 0x29e4569463f8eb2 0x184c31f8bc30722 0x21241fa88030c9e) (w 0x1aa42d586690aae 0x19cc31388591032 0x125433c866f0cda 0x4c0068017091a))) (q (q (w 0xe462a4877107b6 0x193a246c14b1295 0x1ef444e85ab8c26 0x184e0098017001a) (w 0x3a442b8aa10e99 0x4dc0ca819901a6 0x21241fa84110c7f 0x2a8c269465b85aa)) (q (w 0x216432d468f89aa 0x193c2af85650d6e 0x4c00b800d113a 0x184e3de86130eb2) (w 0x196e0098017001a 0x8040fe809504d1 0x7f63a484ff0556 0xe443aa88970ec9)))))))) (q (q (q (q (q (q (q (w 0x9b446b42698cb6 0x39425e86870b66 0x203c4e288d6897b 0x50a343c1ab1126) (w 0x9a434385cd097a 0x9742d6426981ca 0xaac31b81cd00d2 0x193c51189db0cd2)) (q (w 0x13e446d8759008e 0x654009800d002e 0x196c1c887550336 0x20fa134c2690e9a) (w 0x4e42ad874909fe 0x4c00680170c9e 0x17bc01484ba897b 0x69c12e8a7f12ca))) (q (q (w 0x19a431b84a300d2 0xe443aa84f309fe 0x5c13486470cb6 0x196c3718013001a) (w 0x66c0ca8be6834f 0x12f4034825084d3 0x1d540d3851504d2 0x83c0fe865b0722)) (q (w 0x1d541098197032a 0x1da20fec65b0722 0x107c09184a31446 0x182434185d3027a) (w 0x39413688d70c0e 0x9744b2420f89fe 0x83c31b80690427 0x39413486470356)))) (q (q (q (w 0x69c28a81fd0cfa 0x1d54009800d002e 0x181a0d3c65b0722 0x1a720d5c6030d16) (w 0x93c13081ff012a 0x654009800d002e 0x9743a484ff032e 0x7f632d83910eaa)) (q (w 0x292c2488bdb0b55 0x18fc3268a310b3e 0xa9409e81410082 0x189440e85cf10ca) (w 0x5c175861d0c42 0x1dac3a78013001a 0x46c39541fd83fa 0x69e16a81a703fa))) (q (q (w 0x2dc20fec94f0e55 0x12043cf420f89da 0x1d842ac82190b2e 0x4b42464219834e) (w 0x65c009820f10b6 0x1d740d387610336 0x11543b0412d8432 0x7f416a4197834e)) (q (w 0x4c33e81970eb2 0x1d820cdc017001a 0x1caa0fec1a708ba 0xb8c30e881d12b6) (w 0x7f40878299058a 0xaac31b81cd04ba 0x19a44cb81970336 0x5c16a8137025a))))) (q (q (q (q (w 0x654009800d0332 0x3430981a70ec2 0x290a006c013002e 0x4e2af800d0902) (w 0x143a00bc4d913e9 0x164442982450492 0x14e429185890586 0x145448b86730d52)) (q (w 0x1b1455b85910aaa 0xbf417d82ff002e 0xf6c1ae840d0abe 0xe241c58013178e) (w 0x1bb200bc00d071e 0xb1400b410f855e 0xbac12e863705ce 0x4b627f86e2802f))) (q (q (w 0x2194218870d06dd 0x4b43de856d0d7e 0xbe400b809d012a 0x1a742af82fd05f6) (w 0xbac12e86370436 0xe241c58013178e 0x19f2009c00d071e 0x11844fe801b059a)) (q (w 0xbe4009864d155a 0xb9c2af82fd05f6 0x22f421b4013801a 0xbec17f855504d6) (w 0x20742af800d05fa 0x259a009c0130c3a 0x280451882a100ca 0x5e2e786110282)))) (q (q (q (w 0x65606c80e70b49 0x65e32486290d1d 0xe2c0ccc0131371 0x66e006838f0712) (w 0x23143fa84f90381 0x66c230801b04da 0x78413f82f905fe 0x341c783890716)) (q (w 0x4c44e8a8e834f 0x341c783890716 0x2740d381fd8f7a 0x341c4838b071e) (w 0xdcc04a83f2834f 0x13fc0fe420f86da 0x27417d82f9041e 0x341c4838b071e))) (q (q (w 0x26e422a81a70c6e 0xe241c5838f0026 0x13cc5bf41a7801a 0x119c1e5836d0b22) (w 0x175433c8491092e 0x34c33b8bc71046 0x1b1420d89f708aa 0xbec17c889d1372)) (q (w 0x2740098a8f05fa 0x341c4838b071e 0x229a0d3c1a70cfa 0x119c5bf41fd8556) (w 0x11545e386010b22 0x19dc0fe86690246 0x9fc0e9864d13ee 0x2a3c0d382f905fa)))))) (q (q (q (q (q (w 0xe3c1c4838b0026 0x12cc2e8420f801a 0x13b432382198282 0xbec17f8ac50246) (w 0x19dc107863700ea 0x69c17c82fd13ee 0x11545e38013151e 0x341c783890716)) (q (w 0x25ac33442458ab2 0xbe44fb8677048a 0xe2c0098a8f05fa 0x69c006838f0712) (w 0x66e0cd820f0c6e 0xe2c0098047151d 0x83e006838f0712 0x15640ad84f51349))) (q (q (w 0x92622a8bc6848b 0x19dc23381230c01 0x155c2c8891116fe 0x2a3c0cd82450cd2) (w 0xe3c1c4838b0026 0xe3c12481a7001a 0x193400683890716 0x1acc3994245841e)) (q (w 0x6c0098a8f04ba 0x9141c5867d0c6e 0x115c1c783890336 0x6e006820f0c9a) (w 0x16440e084ed0911 0x1934122801b0296 0xbe417f819b041e 0xe241c58013151e)))) (q (q (q (w 0x69c1ae800d071e 0x6c44e87bc8037 0xe2c1c48013151e 0x106a00dc00d071e) (w 0x41432741a7820e 0x3b445d41c181ee 0x83e42c8893168e 0xbbc0938715000d)) (q (w 0x2fe411d820a848b 0x151c3578717057e 0x128c53a80d70196 0x1adc40786c10c4e) (w 0x32e2b586b5116e 0xc0d685e100f1 0x20042074003800a 0x27da002c859101e))) (q (q (w 0x1ea447c42498652 0x17cc0f54251822a 0xafe0e6898084d3 0x2f2161c31d0989) (w 0x2d3a05ec0c5077a 0x9740f242c38586 0xbf612e8c1085c7 0xbfe0e683350f59)) (q (w 0x263a194c46f0c01 0x10ca1c4c46d079a 0x5021c7c3c10786 0x29ba1c8c065008a) (w 0x2b221dec065023e 0xc7c0d343c3880a 0x19e4288866e834f 0x10160978436863f))))) (q (q (q (q (w 0x3a1f9c3b907e5 0x125220fca89068a 0x13ec4d3445793b2 0x123622a88908913) (w 0xd4c24f864b0865 0x1cc56544b388fe 0x1e5c25981850dae 0x1832259c25d0f1a)) (q (w 0x275436b82a500e6 0x197c25981110292 0x1e3412e8ae7091a 0x12243b981cd09f2) (w 0x165c5b88b6d0f2e 0x2be12680ae8967 0x165c2b8855b0919 0x25140a48438849b))) (q (q (w 0xd4454e8796891b 0x10cc12d8073065a 0x11fc0c281490dae 0x270c0398ab88977) (w 0xeec282825d0dae 0x12ec24f89d5076e 0x224423f848d0f1a 0xabc42784550cbe)) (q (w 0x1e542b1859715ce 0x19f2126c24d0966 0x29c2246c131025e 0x117c2278c3912da) (w 0x12ac2ab859108c2 0x30e423188688977 0x1624242848710a6 0x12ac34685231786)))) (q (q (q (w 0x224225ec5910ab6 0x15c225dc41d0976 0x27bc39744d989fe 0x213c3c681cd07b6) (w 0x1b8c2ba879309f2 0x1e5c2ab8563049a 0x164425d879516da 0x25ac52e87728a23)) (q (w 0x1e5c3ca85570f1a 0x2db428886f3150e 0x16442ab84bb0f2a 0xbac28a848e8977) (w 0x1e4c32983db0b06 0x974158824d08c2 0x13ec27c87730f1a 0x220441e855709da))) (q (q (w 0x11844b6424d8b22 0x12142e2424d849a 0x155c1268b5714e2 0x12ec3c8424d8b22) (w 0x2d344d0424d849a 0x9742338a80891f 0x133427c8b7f0f1a 0x12ee1c383a1160e)) (q (w 0x16442ab840b0b11 0x15c4276835a8817 0x155c25d8465071a 0x2455d435b8916) (w 0xe844b0832700be 0x133437984a70602 0x1dcc27d810f0d2a 0x164416f822b06b6))))))) (q (q (q (q (q (q (w 0x102c16288970f1e 0x93455b815f17b2 0xe84583865c8457 0x2d5c53884851872) (w 0x16442ab8bd90456 0x57c55b824d1122 0x121c2978bc28457 0x118c48184511872)) (q (w 0x1d3455b822b0e26 0x2672115c24d1122 0x29645e1852307b6 0x225c3c685150a3a) (w 0x8721adc24d1122 0x2d5c5e182c10496 0x155c16f865c8977 0xe8458384630b22))) (q (q (w 0x8ac11884bb14b2 0x934448874d156e 0x29642318bd906b6 0x2adc11582310976) (w 0x934448874d06b6 0x2dc427d82b08457 0x8ac3c984b315ca 0x11744b6422b8aae)) (q (w 0x24bc5b142318456 0xb144d842df9206 0x83410a850f0f3e 0xf6c456871305be) (w 0x1e542c885570e9a 0x8ac3c7892b0f1a 0x1bcc1188793025a 0x2b4a096c24d021e)))) (q (q (q (w 0x83652c85850816 0x1e5c5ac8c110f19 0x22443b9825d097a 0x93411587950b22) (w 0x22441068bc30a46 0x4b41188793049a 0x8362318bd8825b 0x8543cf8a5915a6)) (q (w 0x22442c88557025a 0x13cc32e412d849a 0x8562c885570dc6 0xcdc456884f0de5) (w 0x8543c6892b07b6 0x1d342b189030e26 0xb14233878f0456 0x1e4c5ab8a5915a6))) (q (q (w 0x934448812d0b46 0x2964569820d0dda 0x934448812d16ae 0x292c1d78196825b) (w 0xf744aa8070832f 0x8363da849680e3 0x85656b88a106b1 0x167a057c3c7015d)) (q (w 0x1e4a115c06b00ca 0xf9c210423194ca 0x197c118424d8462 0x209440b4231849a) (w 0xb7e1dd83b7049b 0x1e6a1acc55b0c79 0x1da118c231025a 0xa4317435b977a))))) (q (q (q (q (w 0x65c2a0840f0822 0x2c1400d41979496 0x155402b80d111f6 0x205461c84070d56) (w 0x129c27784e70a56 0x297c2af834b0ece 0x1cba02bc12d0f36 0x14dc45840d19442)) (q (w 0x148c4b187931456 0x102e096879b14be 0x2292210c41f0865 0x1e6c52f84010d4e) (w 0x3440cb44b3825a 0x1e643c48a2b07a2 0x102c255835d083a 0x22dc35b88590f1e))) (q (q (w 0x159c35f88650d6a 0x297c02b87970966 0x134a068c12d0f36 0xfd42a08431065a) (w 0x1e9c4ac80c8832f 0x65c4a2845d0822 0x168c2c9848115a2 0x102c068879312c6)) (q (w 0x21643c78a5f0abe 0x159c35a88b70d6e 0x1e6c02b87970966 0x2a443604057825a) (w 0xad41018567038a 0x4b43cd86f30e5e 0x1dcc04a84f7049e 0x22c413086d704ba)))) (q (q (q (w 0xdca068c12d0f36 0x1dcc27b81ff14f6 0x714175824f04ba 0x22bc3608617054a) (w 0x1234098808d0ace 0x297c1a580d1031a 0x346088812d0f36 0x7441398275176d)) (q (w 0x96412a82a50542 0x22bc36082eb0c2e 0x1e24246801d0ace 0x1e5c0888a5f0f32) (w 0x65e096879b01a2 0x12e431685170621 0xc08985bb162a 0x28040798bbf00f2))) (q (q (w 0x1e2439784a314de 0x17543ca811106ba 0x22dc35b880f0d82 0x3443cb85670d6a) (w 0x65c379812d0f36 0x974130825900ae 0x159c360862705d6 0x1ec2001c12d0f36)) (q (w 0xe841b740798902 0x2bb20cbc42d01a3 0x25dc420408d811a 0x1afc31388b710ca) (w 0x1e5c2b386c10d6a 0x1e54219832d0696 0x1e6c0018a5f00ae 0x119c4f34057825a)))))) (q (q (q (q (q (w 0x15e096879b00ae 0x15c3c984390cbd 0xc096879b14be 0x15e181840e8007) (w 0x2d22118c231093d 0x884175427586aa 0x103e519840b8e2e 0x2432216c3cd15a9)) (q (w 0x19e42d980ed11ba 0x29a246c66f10b2 0x30606080c302fe 0x10c40b584090265) (w 0x2232259c55f0902 0x3964c680e50046 0xbe2188c0250621 0x6a17cc4c9130a))) (q (q (w 0x1a1217cc2f9037e 0xc8e0df800f0646 0x3ee07d810b0035 0x12ee37d80470df9) (w 0x1dec25ec0470ef9 0x6f60de897089e7 0x14463ec80470fc9 0x147607c81070715)) (q (w 0x185c021804112f1 0x14de35a88190d82 0x6a2a3c2cf1465 0xa6c0df829504f2) (w 0x280402482448b0b 0x48c51e8823054a 0x91636085d50c2e 0x16640ca83fb1825)))) (q (q (q (w 0x19403585df0bca 0x18cc1fc8412854b 0x162631a86390bf2 0x26ca2d5c4551109) (w 0x13f424d45bb8ab6 0x101620484048937 0x146a16fc48705bd 0x121c126451b8a0e)) (q (w 0x9f624d827c849b 0xe22124c1090491 0xc1c002432f865e 0xe26237848e800b) (w 0x6a17ac2f50b6d 0x11c3e8448f801e 0x18ca2dbc7dd0937 0x17160a18141023e))) (q (q (w 0x1942d386331829 0x13222e2c5c500d6 0x19ea2e8c4ef0642 0xa822f9c12f0262) (w 0x13bc43142bb8576 0x922301c561094e 0x74c24487bf0f56 0x15342a585631106)) (q (w 0x74e3c682ad0aea 0xe4124c0470f7d 0xab42cb888303a6 0x1620e9c78d0ac6) (w 0x1f4a02cc55f0902 0x14e2244c047062a 0xc543bd451b8a36 0x181e53b812c8a9b))))) (q (q (q (q (w 0x127a304c2df093d 0xe84018449f873a 0x16241a1460d86da 0x184654188988b13) (w 0x14da133c26718ad 0x2f6c2484537807e 0xfec2e346138b3e 0x171e20a841107f2)) (q (w 0x1ae2316c13113d1 0x25f2317c12f0812 0x125c477867900ce 0x191e08889b68c7f) (w 0x23b2325c34906e9 0x1f6a326c075060e 0x1e4438e813908ba 0x193425580e901c6))) (q (q (w 0xa76319829c8c9b 0x72629381c909a9 0xa820b1c12302c5 0x196e40e8819130e) (w 0x2fca26ec56f09b9 0x17222b7c34d0126 0xbfc2a1854506ae 0xf3419888e685ff)) (q (w 0xa942a084b48663 0xa960a18c1300d6 0x50c0a081190c65 0x44c1c286490456) (w 0x44e51083d3085a 0x219400189170f19 0x1e6c3c985690d7e 0x7143014003825a)))) (q (q (q (w 0x1e6c4b18a5e8233 0x1b4a1abc003025a 0x297c3cd465d823e 0xe345be4669825a) (w 0x1e642a387168cef 0x151e096879b0f12 0x151c379843d0461 0x1e6c2c984810e26)) (q (w 0x11740018669025a 0xf0432f412d8006 0x444219800306ae 0xc3348481025a) (w 0x4b608d840e8007 0x8c62258459151d 0x27421abc64d0f99 0x11bc22b440f86aa))) (q (q (w 0x115e18a849a887b 0x14f224dc4871475 0x9d21b2c3651346 0x121433b453d8262) (w 0x19360728a128a8f 0x197e2af84850c75 0x2e54334c62d0035 0x47c5fa422d845a)) (q (w 0xfec1fc8025072a 0x124409e84970286 0x175407184111116 0x219435b88590d82) (w 0x125a33dc5690d7e 0x2cac4e0467d875a 0x1a162f284b48d07 0x1a1e38e80630e35))))))))) (q (q (q (q (q (q (q (q (w 0x1f7a21dc41f0875 0x115c3ee44898912 0x87c1cb831088af 0xb1c409431194ce) (w 0x111e2238730872f 0x1a2e29583510499 0x1c72346c27f0561 0x2d0234ac71b008e)) (q (w 0x1cc0374697858a 0x1ab609c80028d3b 0x184221ec11d0879 0xc1c0d285130a82) (w 0x11442318afc8a27 0xfec036863e8c23 0xf6c177880d11de 0x9e407e82988c7f))) (q (q (w 0x1ae613688c48d5f 0x2622361c5a50cad 0x1baa369c123058a 0x1bf236bc3db0516) (w 0xaac27a815b10a2 0xd6a0adc8a7055e 0x227c1fd80210086 0x86406894111de)) (q (w 0x6a1adc0470e71 0x97449143fb8262 0x120461888f689eb 0x2204158844b0746) (w 0x115425d815b0b2e 0x1cda377c6ff05aa 0x1f3a379c0470296 0x9740d0470d808e)))) (q (q (q (w 0x68416282108343 0x9742ac82230e3e 0x1dfc3f3859104da 0x19fc37682ad0006) (w 0x1c820d0c15b0dde 0x1a8a108c7d1168e 0x1bbe16686a384da 0x3c00a80190331)) (q (w 0xe8c0ccc45908aa 0xfec14747138896 0x68638981a087f7 0xa3a341c6830005) (w 0xefa1fdc3fb025e 0xf6c14547158222 0x2ba426180128517 0x130e1568b950202))) (q (q (w 0x224c231845f0421 0x2b4c16288cd0c3e 0x121445084dc8423 0x8443fa44dd95ae) (w 0x2d6413684dd0d16 0x164437686e30c0e 0x19fc0ad85590f02 0x1cae0a587d08423)) (q (w 0x1f742c8804716b2 0x8460ad82110cfe 0x2b4c13b84470e0d 0xac415388f1043a) (w 0x137c47088a30a5a 0x84438084a709da 0x1caa108c2d502b6 0x164430342a7808e))))) (q (q (q (q (w 0x1564088882d088f 0x26226fc61d103a 0x5fc017855304ea 0x13a40a88153052a) (w 0x274204cc2ad05b6 0x240c16e82d703b6 0x9d400a854f15a6 0x620edc65f06aa)) (q (w 0x121c0ed801308c6 0xb5e16a83fb0cbe 0x1de460887fb0a51 0xb144818811046e) (w 0x1884472861f1126 0x8de175862510ca 0x197c569868b001d 0x169434f82370b22))) (q (q (w 0x7441681250252 0x137c04c800305ae 0x133c175861d103a 0x56c16a81a105de) (w 0xda413342378422 0x13040c880dd01de 0xbbc13681a50a26 0x64434e8156834b)) (q (w 0x13a4460819d005e 0x56c0d082ad0132 0x694001402f82be 0x1d0439b8735005e) (w 0x56c0d082370e5a 0x10c4a0402f8422 0x4bc31b801d00ee 0x5fc02f814f0262)))) (q (q (q (w 0x1e1462b85bd11de 0x2ff40a7401d87b6 0xb9c31084df11ca 0x1dec2618003003a) (w 0x98412e817f0ef2 0x684017816104aa 0x1dea00ec21102b6 0x272017c779060e)) (q (w 0x114423185910d16 0xbac3128865122e 0x844017825d0342 0x111a00ec01d02b6) (w 0xc1c0d240438ab2 0x2314392871b0133 0x68412e804304da 0x10da04ec211003a))) (q (q (w 0xfd4196867917e2 0x20344a084970a8a 0x15641ed809d0ef6 0x2760d0821102b6) (w 0x66c249808712a5 0x9e421a827508ce 0x4440a9860b0aa6 0x189440e88650542)) (q (w 0xc15682eb0c3a 0x84425585590446 0x1c640ad877904ba 0x7604e81a1003a) (w 0x156400e826d088d 0x113c5b08aaa803b 0x7420089c108be 0x4a00ec2110956)))))) (q (q (q (q (q (w 0xb5407a80ff03b6 0x164434586ed028e 0x1c64289871a8027 0x181c13682230026) (w 0x8442ac825d0b22 0x125a043c01d01a6 0x4c4278711063e 0x6840ad85630dda)) (q (w 0x21c3bc877b07b6 0x4e0d0801d02b6 0x41c07c853d0035 0x4e00e80130802) (w 0x11c3df828b0de5 0x56c10884ab0342 0x14543528c1a803b 0x10a043cab7125e))) (q (q (w 0x1f843e6825d0132 0x684279801d0f82 0x76009821102b6 0x1ae4021c4610e39) (w 0x1df410885590c0e 0x740a5859102b6 0x844255815b0026 0xb6c1ed80868027)) (q (w 0x1bec183863f0dd2 0x1bc437c81a10422 0xc009870502b6 0x7412e8098803b) (w 0x1be438281a10df6 0x8440ad80130de2 0x3c09983be803b 0x117c552844f0012)))) (q (q (q (w 0x15d415882910e96 0x52c37e84010ab2 0x4c0ad82110956 0x1c1a043c591003a) (w 0x1644569868b09ba 0x1bf404386ed10a2 0x1564009801d0296 0x22a410884ab02b6)) (q (w 0x7632d861c8027 0x13e1a7804f06e5 0x23d2043c00f10dd 0x54247409985de) (w 0x3e64e687da813b 0xcc069816112e9 0x4cc004804d154a 0x4441dc83c50312))) (q (q (w 0x10041a883bf06b2 0x113c22f80f9013a 0x4dc2ac874b0296 0xce0fe801308aa) (w 0x131c20b828d1649 0x129c2ac857b160e 0x1bb40198b6d09da 0xce23080031152)) (q (w 0x41e3f381390f01 0xa72099c11b0e75 0x291c2d081cb079e 0x17dc320813f1392) (w 0xbbc32c86550baa 0x4fe12e8075060e 0x56e009807512a1 0xf3c4de81cb0b11))))) (q (q (q (q (w 0x56c52385a107aa 0x1d418382ef099e 0x41c09c87eb04ba 0x4c0fe84ed083a) (w 0x4ce099801282b7 0x1f0c099813f02b5 0x41c26781390f9e 0x4c0fe84ed083a)) (q (w 0x79c16d8ad28267 0x22b434584dd0e22 0xbc1ed86ed0b22 0x4cc3bf87790ef6) (w 0x22a42ac841d020e 0xc0fe80130066 0x8643e8410789da 0x9240918075008e))) (q (q (w 0x41c07c84f30e1a 0x22a400181fd0026 0x662019c4ed0066 0x41e34580f98896) (w 0x116c4b7844d0139 0x4e61ab87dc8267 0xca00cc0190139 0x502019c6e30e26)) (q (w 0x54043409d8236 0x18943c28098802b 0x21e2ea86790ba6 0x6204cc469162d) (w 0x304209fcad3088a 0x620adc239047a 0x17a20b0c45108c6 0x25242ba4191858e)))) (q (q (q (w 0x4c09b8559121e 0x231a009c03304fe 0x16440094033858e 0x66e22f80188027) (w 0xfa400c41a1889e 0x76e4238424834b 0x7f65ce88090edd 0x13fc28684550f7d)) (q (w 0x1654588421196e2 0xb0428742198902 0x120410c88530f3e 0x16542ab82110f82) (w 0x8465b884ff09f6 0x2b9a10cc2ab0005 0x85c3254223855e 0x73417142378032))) (q (q (w 0x1ddc00482c2847b 0x106c2a5808d1366 0x22d418e84f90026 0x155c23e86768493) (w 0xe400142678026 0xa361e085868073 0xa462af8487102e 0x285201ac0350005)) (q (w 0x1c44410888b185e 0x1e72155c6f10f0a 0x3a450a42b1868a 0xb5e031854c8587) (w 0x2d6c5e7875f0c6d 0x1345e642dd8802 0x79c584831705ba 0x2b5c20086a70abe))))))) (q (q (q (q (q (q (w 0xb8e2ca8a7685bb 0x61e0c382d10965 0x852080c1010005 0xa10ac38d090a) (w 0xc543ea427984f2 0x6ce0d9800285a3 0xa156c2ad0005 0xa5c00142938526)) (q (w 0xa5614a8002852f 0xa084c1090005 0xa6c00142998532 0x42e08580028537) (w 0xa07bc0f70005 0x41400140fd81fa 0x4360868002820b 0xa154c2a90005))) (q (q (w 0x9dc00141b7836e 0xb4e169800284ef 0xa0dcc1b90005 0x9fc15a41bf837e) (w 0xace13f82b2856b 0xa16dc2db0005 0x27dc00142d985b2 0xd464fe8002862f)) (q (w 0xa117c22f0005 0x27fc001435791e2 0xda64fc800286b3 0xa1e2c9fb0005) (w 0x271c00143d59416 0x105e52b800287d3 0xa20dca610005 0x21e400144479676)))) (q (q (q (w 0x123e322800288fb 0xa260c27f0989 0x2afc00144c39072 0x13766248002898b) (w 0xa064c27f0191 0x13a400142f785ee 0x13a6422800289bf 0x194a276caf50005)) (q (w 0xdec001450d84fe 0x144e13f87a286f7 0x64a294c8ff0005 0x16ec001419384fe) (w 0x14f6603800284ff 0xa1e1c3c30005 0xbe4001454d910e 0xc8e191800285f3))) (q (q (w 0xa07dc0fb0005 0x6f400145598b0a 0x8b61168002837b 0xa0e0c1c10005) (w 0xb8c00145858d5e 0xc3c45d88d68007 0x1f6400987d285c7 0x168625385d08b13)) (q (w 0x242c2ddc89b1615 0x163a2e8c5830a2a 0x44448a45f78aba 0x12ec24080790872) (w 0x1c0c378870108aa 0x16541088557150e 0x182e1ae87090026 0x4fa1adc35b0e6d))))) (q (q (q (q (w 0x24545f284830b5e 0x120e00987df04ba 0x16242d7c25d1581 0x8442798483008e) (w 0x11541ad897b0b6e 0x162402387de8423 0xf0422e81868907 0x258c1c383e3128a)) (q (w 0x2a1c22a821100f2 0xd7400985950aae 0x14ac46c41878c16 0x14341ab421192c6) (w 0xdbc19584bf0b06 0x12cc0048ba9046e 0xf8c1c3844b0902 0x157c22e80790782))) (q (q (w 0x258c125800d0b26 0x144410882378b46 0x6920c3c18708aa 0x25ec56041a587c6) (w 0x474560421184ba 0x12ce39b87cd04ba 0x12fe12e895d0e89 0xb4e13b82d30531)) (q (w 0x13bc1b6834f05f1 0x2d3a286c3c3094e 0x14426282f90a9e 0xbe61e1836d06ee) (w 0xdb60e686890b91 0x163a1e1c55f1529 0x14ac27b89c303ba 0x10c42a784331672)))) (q (q (q (w 0x2f920eec34b0ac2 0x4ec3fe85cb103a 0xe2c3ad804d06ce 0x13602f811b0ee2) (w 0x13407e8ab516a9 0xdbc08d805f005a 0x1b1420f87450772 0x1dc4069841908be)) (q (w 0x13622287e50f96 0x10040268b5b0935 0x1004353413b8fca 0xe2e29585f686cf) (w 0x6208bc0d5022d 0xd9e229844906ce 0x10662258459083d 0x1f42218c8b7145d))) (q (q (w 0x52414b44c5843e 0x18222b0ca350866 0x216434945c98902 0xb2c2f445f79126) (w 0x8262d982091356 0x1332021c2cd0085 0x1c72304c4fd0372 0x2044305c2cd08ba)) (q (w 0x18145a341ab8356 0x4c3ef81cd04da 0x1df2302c7cd0e3a 0x1f7400987df0356) (w 0x2b920d5c7e50446 0xab4573463f87aa 0x18120d5c7e50356 0xab43be845508ba)))))) (q (q (q (q (q (w 0x15e2302c7e515ce 0x181415784fb0b2e 0x1f920d5c7e50356 0x9cc45c410f821e) (w 0xa7c11e8c1b0362 0x23cc35485e516d2 0x188c2cf85a5103a 0x494293861d0c42)) (q (w 0x3044175806d00ce 0x9740e685ad136e 0x1f7c3d2806787b6 0x6ac3ed87e50026) (w 0x1f72036c10f0efa 0x1f04543860710aa 0x1df400987df00da 0x1f942c88557021e))) (q (q (w 0x6c60e787cc80db 0xa52036c06d0e71 0x1b2293c2db0202 0x1f40a945798e2e) (w 0x2cfc15086df0222 0x6fc13582790c9e 0x111c14d82950efa 0x1b42b486c10c2e)) (q (w 0xa7c24c88b080fb 0x6e4040829304d6 0x1b42b486c10c2e 0x1b203ec07d0382) (w 0xb1403e877d142e 0x70613c829480fb 0x15e2223c10102ad 0x40c5a7407d80fa)))) (q (q (q (w 0x4d415981528207 0x13e41a4851d05f6 0x18ac18e836f06ee 0x3420088b5011a) (w 0x14a42c082988567 0x147417d82b3037e 0xdbc2a785530692 0xc7445a800d011a)) (q (w 0x100c22f80148567 0x3a159c8b50566 0x724138400f876e 0xa140cf81a30a86) (w 0x94c119419f8512 0xe7c1db80148347 0xc7427e885f06e6 0x3404684030a9e))) (q (q (w 0x3a0e4c2b3116a 0x153c1b984c1102a 0x1c743a886de801f 0x1872119c3150efa) (w 0x1b9c40389af17d6 0x100411987870ffa 0x13bc0d083e508c2 0x23418e800f09f2)) (q (w 0x22d4201800d0566 0x7345c9400f8392 0x1ff403687450467 0x94e3c386e704be) (w 0x18840ce81cd104d 0x1b7c5b384cb04ba 0xc54244857b0efa 0xdcc27782530b0e))))) (q (q (q (q (w 0xeec1f283b70772 0x4241ce8249002a 0x23415981c9001e 0x152c2a784030802) (w 0x3e45a831d001a 0x12243be8043033d 0x16cc1e58a4d062a 0x1aa435a88b70d82)) (q (w 0x68200ac5670d7a 0x540cfc36f0692 0x186400c40158076 0xc742248453042e) (w 0x69c45a801b0106 0xf9430c41c9801e 0xbbc00a42178342 0x2e0a00ac08301a6))) (q (q (w 0xac40d0424989de 0x9f200ac01504a7 0xc5c00a825f89fa 0x94c0418249169e) (w 0x3c0d388b50036 0x94c12f4015863a 0x3c0d388b50036 0xedc0d0425f863a)) (q (w 0x68c166809a84e3 0x19e433985d90d52 0x1d143ff846f0926 0x6841d483e50dce) (w 0x1fbc3fe87270f0e 0xf2c138837309f2 0x2d3c069831705de 0x5403680830492)))) (q (q (q (w 0x22d400d81c904a6 0xc740078103034e 0x6c041819f04be 0x3c0d3831d116a) (w 0x23344698756801f 0x50c2e98625059a 0x1184393805f01c2 0x161200ac00f0e12)) (q (w 0x6e4130875b0da6 0x1c243c38757011e 0x1dba041c05f001e 0x1dba04dc62510ca) (w 0x7f41f08165016e 0x26e12e809b11a6 0x219405bca4b0c25 0x9a406f85f50242))) (q (q (w 0x16140ce821303d6 0x97438487ff0f76 0x30cc05b4103818e 0x18942e7886513c2) (w 0x40c16288cd0c42 0x22403f87bd018e 0x1eec041809b0dce 0x1184393805f0ffe)) (q (w 0x5600a800f0e12 0x13421983450341 0x1c2406787e506ba 0x543f28729001e) (w 0x6c09d8ba880ff 0x1f94394802d00fe 0x3c384835d002a 0xb622a87ee802b)))))))) (q (q (q (q (q (q (w 0x3f400d4015802a 0x2b0203fc7290986 0x1e1c041c25d0246 0xbe428684fd0ffa) (w 0x11241b381a50fca 0x3c384831d001a 0x125c1eb88348113 0x11a440e8865165a)) (q (w 0x2334559861d0c4a 0x8f204dc1cd04ba 0xa540ce826b1186 0x1a404d82c50536) (w 0x9744b481cd137a 0x2ce40d0409b8246 0x26c3fe84a709de 0x1c2404487ef0ffe))) (q (q (w 0x85c373409b801e 0x43407e81fd0f7a 0x5418e809b01a6 0x3c38480890fde) (w 0x73432384328113 0xd3412487fd009a 0x2243f2872900fe 0x1c2418e835d04ba)) (q (w 0x1e1a026c015001e 0x13600a804d06f6 0x161408689cf0f79 0x15442c08a190532) (w 0x13f40dc86090d36 0xada00ac015063a 0x5600a804d001e 0x206445b89cb0845)))) (q (q (q (w 0x13623685250676 0x2b4c4298a870a41 0x155c5ab8591156e 0xb9c14582c50ef2) (w 0x22618a87870e5a 0xf0a04dc2d70ef9 0x11ac23a40b78222 0xf4c39689f508e2)) (q (w 0x1b0435f862710ca 0x1de43ba87850ada 0x118438884550efe 0x33e227841e818f) (w 0x31c22f874905ba 0x682063c3150efa 0x10042c880fd8522 0x48606387870207))) (q (q (w 0x241209dc12b0731 0x1df4396808910ce 0x22622a877f0242 0x1e1a0b2c13b0e59) (w 0x68e063819f912e 0x2efc1c2851715e1 0x21c0a08a010b4e 0x249c19e81170132)) (q (w 0x118437887110246 0x1df43ba87850072 0xd7404484670242 0x4c3c181a30f02) (w 0x1e1c2c884550efe 0x5943884039818e 0xe4090877d08c2 0x11542f5877e8073))))) (q (q (q (q (w 0x4843be80390ef2 0x21e2a487868073 0x2262cb86ef0c0d 0x151c24f85c903cd) (w 0x12f42ad80130b2a 0x13ca063c0390ef6 0x11fc0cc41178072 0x1dea08bc445022e)) (q (w 0x11f2090c03914a6 0x1dec09086f10dde 0x1274388872d0072 0x31c01c877b097a) (w 0x1c5c3c340c7822e 0xfc2e34117818e 0x1adc2ea88590286 0x20842b48a750d82))) (q (q (w 0xe43bd87850de2 0x116422581e70752 0x4863bc80c70f0e 0x18dc2a981490069) (w 0x18bc148838f0b92 0x11fc1a989630b26 0xb141668121006b 0x116422581e7022e)) (q (w 0x31c3c380630efa 0x31e01c877b0e22 0x31a08bc1bf0531 0x11441640c788ba) (w 0x15243bf40459202 0x245a090c779018e 0x14542918539127a 0x4843c38ab71786)))) (q (q (q (w 0xb6c0f3848707b6 0x1dfc3bc845108c6 0x1dec023877d018e 0x62405f41218072) (w 0x2b4c0a182d900be 0x11942ea83a7073a 0x157c48b85470cf2 0x208403886d50026)) (q (w 0x11f437880390ef6 0x31c3bc877f0b22 0xe43bd80470efa 0x31c3bf80870242) (w 0xc7c48b40718ef2 0x2d02043c0390ef6 0x148c12585391206 0x15943c38b571786))) (q (q (w 0x19c433988ab0d52 0x79c24383db122e 0x21c388845108c6 0x31c3bf874900e2) (w 0x1dec023877d0ef2 0x1d0c2e340718072 0x10541ca8a14810f 0x189c4b988f4817f)) (q (w 0x125c1d685690d82 0x1e14388887b0922 0x45c31b40c78eea 0x79c2028a3506a6) (w 0x118c16d855f083e 0xe43a484f308a2 0x31c233810100e2 0x15a435f88650922)))))) (q (q (q (q (q (w 0xbac05889e2822f 0x39c396809d12b6 0x12441d680bf01b2 0x1dd43c281170de2) (w 0x185c313807106ba 0x1adc42c86c10baa 0x1dec2b486bf10ca 0x1afc43284970072)) (q (w 0x118c20f40b18ad2 0x1d24330865f0866 0x1b0430b80c700e2 0x119c04d80b10ad2) (w 0x15a435f88650922 0x2c649882988137 0x26e038809b033d 0x2fe01c80470ef5))) (q (q (w 0x31e27c855b0cc5 0x4440638a750f0d 0x112c41081e70872 0xe43bd845d08b2) (w 0x26c3bf80bf0efa 0x2dc2063c6f100e2 0xc845c740e789f2 0xf8c21c812f0c6e)) (q (w 0x1164225841903ce 0x1dfc06387b70e92 0x1c405f877d0136 0x77418d81e680e3) (w 0x1dbc23386d507f6 0xd2c56b87490922 0x214c481850e8137 0x16441268a710a5e)))) (q (q (q (w 0xd142ad80710e92 0xd1430640c782c2 0x219404d850302c2 0x15b451586bf0796) (w 0x1c401c80c70f0e 0x61a08bc45d0efe 0x77430685030ac6 0x116c2268133083e)) (q (w 0x45c03880390e92 0x112c0d241218902 0x28ac3bf41218242 0x2b420b2c3cb0242) (w 0x4c5ab8bc30776 0x67c0b28786833f 0x1e1c1628ad282cb 0x1b5431387a711a6))) (q (q (w 0x12540f382270cf2 0x5942338487090a 0x596090877f0796 0xc20cfc0d30531) (w 0x1c401c81dd0a06 0x2c52018c345070e 0x18e40ce868f0a66 0xb0c0698633082e)) (q (w 0x1dd43c28a2b142a 0x292c35b880f10b2 0x128c07986bf10ca 0x1b042ea86b5116e) (w 0x1e1c01c877b0ada 0x107437880710f02 0xb820d1c3a906ba 0x1cb4510887f0572))))) (q (q (q (w 0xbac36a80ad04aa 0x14ac10d83c90816 0x1e140d187830716 0x1b0431381650eea) (w 0x15b435f88651496 0x4843bf80c70f0e 0x29e41a283a9022e 0x1e1c2b686c10c4e)) (q (w 0x124208bc161018e 0x1afc432811708ce 0x1dfc06387870ada 0x245c3bf40c78242) (w 0xb8a08bc77908ba 0x219408b412181de 0x45e063856d0d7e 0x1b8a0b2c6630efd))) (q (q (w 0x45c3c380130a0a 0x12063c071018e 0x27ca08bc85917ee 0x401181a38686) (w 0x17e42f38635096a 0x15045cb83f9070a 0xdac1d589f28003 0x1dec06384bc834f)) (w 0x2243bd40c78072 0x156c06387110072 0xe411b80bf0efa 0x22600980bf0efa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2182519098615578359625481676781902676163686394449711497256),(1,1121531562246217780),(2,1878056575655551012),(3,207993875794555023565875363844),(5,83573018247301),(6,163),(7,125908377215129),(9,2040039),(10,9150616501986083668020),(11,1042377552306031876766913732630),(12,14631420108),(13,9798992004),(14,176477455302678),(16,16783471050990104995879542158583332880),(19,10773132750418941878293),(22,136353737015392),(23,7822320299544079278120),(24,614085362801574042499705798696),(25,32439150198804),(26,557138005079024225637691195432),(27,70126147164364328548991125),(28,14295564328),(33,963887424017506357),(34,20804182023),(35,712789),(37,128450951049373550557331463),(38,1860043277463117903),(39,74357498236005667703390343),(42,13825794191),(43,1531270608053706825),(44,123709488251015),(46,64987179143083960426365063),(49,8120885333),(51,3800466168484626505759),(54,117658012811350),(55,725163654659670032),(56,15369306152),(60,126458938450126),(62,8449572657244570042420),(63,8449577176790337634356),(65,56630687637529),(67,8052958443916097734495101457440774),(68,1121520015763636264),(70,7785431311701242953865),(76,53332421566486),(77,871579611055995725953276583976),(78,153933708468232),(87,16040190086),(88,102765631444746093971669044),(91,999917329072046103),(94,7637744768020833730696),(95,11275001896),(96,4219246330294658315468693994274948),(99,11275575336),(100,702645110458195989),(101,299612623073528716680451244051),(103,7933059330579413655714),(104,936861435925414024),(114,1261074419674193925),(115,136904567431369),(120,1013398437113045020),(121,108209191496116882018344967),(123,84122639949876),(124,1843406),(125,86321663098932),(126,140751918506194),(128,86321931657268),(129,16711868629),(130,84122639835188),(131,140752992346327),(132,117108257234996),(133,86321663090740),(134,117107988668468),(135,963863239258472534),(137,7140101458947501073167453675315225),(139,126034243319974085857353781),(140,1040457422434017319),(144,12545173134338767101957),(147,20804460563),(150,11806461201007570575385),(153,15101182109),(154,14362534021),(156,68916667879307815548166169),(157,47832312832029),(159,136904164622524),(165,1026937826451980375),(173,53331213279271),(176,1687709),(177,176477454934023),(178,9187586561770313744424),(179,15975150599754777567237),(181,123709488152726),(183,762659319474357767117593583620),(185,9150287705672744869909),(195,123708548251768),(198,1040449724912705683),(199,8120606758),(200,2150187976193165593699170983927814),(201,74960817127884703157878837),(202,14942245541958624911366),(203,67405547493841155940491400),(204,15101280462),(205,14631477454),(207,846774597486805013),(208,1745102),(209,54504960145282637797999971273717907462),(210,123709689569481),(211,99135643833551885590626312),(212,1387164214124494893),(213,1013427574171172950),(214,10773132750418941878276),(215,10773348923201055662084),(216,11364158236279345422365),(217,95119098552372),(219,92919806599220),(220,125905424130100),(222,1031448572636536884),(224,846777894948724788),(225,8486204891529061244949),(227,262463237744544753136515039236),(231,169330495365149),(233,9187491968584946090036),(237,56826565841011078508630176460699648004),(238,1040453574143369417),(239,126455716831366),(241,8486204919017993052181),(249,2951807851951399550984),(250,8264866510883817201760),(260,4828255632155139738693139321089541149382819846),(261,32038784983802034472189980),(262,436893145997950996),(263,1878047778421514269),(264,117654656720921),(266,1108011966868938952),(268,136901614182452),(269,2621457),(270,102266259734690),(271,1603338098971279396),(273,136904298537113),(274,262473513724754995070386872324),(276,1657368647431487533),(277,14647043593583743614985),(278,7933005276386017091636),(279,140749368041524),(280,123709421109334),(281,463918593596530719),(283,8486515702034280816792),(285,1612464595372122159),(286,162734633459748),(288,3800484190580187242537),(290,1697904893911859225),(296,53174799168551011043756972159742959622),(299,83569326391320),(307,140754200305883),(308,1771072098453726347272),(314,1040449725516660871),(315,12550823988),(316,12013690932),(317,1108009767241474195),(319,1121523864993734708),(321,13504412838869617721397),(323,11363649242107862130708),(325,53332153016351),(326,1153056759436927175),(327,8523395679379461947524),(328,140751918481615),(329,846777896962129972),(330,846777896961998900),(331,828760198978109492),(332,846774597487591476),(333,846777896022474804),(334,2069018730951779147328130038013958),(338,3969995475882491981817564496120655240205901844),(339,1026930677478359127),(340,101716168220724),(341,58492928527098742616017172559378890792),(342,136901614051380),(346,136351858229301),(349,170428396429334),(351,1396172512890789910),(360,66527634841684),(361,842263300809064500),(362,1335320),(364,12684992564),(365,12684861492),(367,140751918473423),(370,1441321209106374676),(375,67),(378,7221384601927126756510013545693188),(379,9445732866022643499060),(382,60479649685545),(383,3800421132488621236246),(386,1117009812086513737),(392,7221340040619258124874819477733385),(393,1860040527677202491),(394,14295179351),(395,959382182505422900),(397,923348437818286213),(401,8449626719135353315380),(403,954875284611965060),(404,3800466176181677580310),(405,1026937276964839556),(407,436896997912944662),(408,463924093235306564),(411,436900845800882217),(415,12027664488512367419398),(416,12027736546106405347334),(424,968391031027605556),(427,103915527094324),(428,8449437545956878884916),(429,14363033630),(431,224857241894961),(434,61151141045592451034639982396751511600),(435,123709488275657),(436,1022420481855488052),(438,3800470670433308672008),(446,702645110458007573),(450,15053020595190753755202),(452,53332152672281),(455,131406069620886),(456,1261048030455603207),(459,1387155418434150425),(461,1044947826982305928),(465,15503990991),(471,13209454080476299665487),(478,66525352632327),(479,1108003719927685270),(482,1022418281489924148),(489,193520556679241),(490,9445845480204194480180),(492,1612349146650976263),(495,202317522083857),(500,126037453499314668732710964),(503,33551491928950896100589612),(505,1008928926104912016),(509,8523395679379461972100),(517,21475827757),(519,571996610391591629346705784967),(524,1013428127148859554),(525,131404324462644),(527,8043748802220925706402),(528,67103426737414140121596054),(532,124831036716118340599857174),(534,1585320400450560031),(536,15238406777398121275430),(537,122060220711062),(541,4990022473770143847950149580243094),(542,29319661219451688064376857),(543,1531276106215890964),(544,8264848494286016135264),(547,6789122481387425824820),(555,125358687854692),(569,186922681139219),(570,96717976684280812919078941),(571,991279),(573,8560329696078257004680),(574,1153058408234164276),(577,1035945576267448422),(580,126458199482470),(582,1589817401732931613),(583,689132665597231156),(589,1117015317564457080),(594,15302434965),(596,15436906723),(598,702609372504858647),(600,1062977070777655460),(601,7896161283299176947737),(602,881501563282706316697627066372),(603,486445391383273513),(605,117661972496408),(607,1116958681037324313),(610,107602810615819359593463844),(620,1153058410314932393),(621,12101528027100852330564),(622,140752387989556),(623,828752501926993972),(626,1071984270166769830),(628,101165607051316),(630,8560320698774203703348),(634,3407913),(648,136353804877944),(649,684603224292237336),(653,911157118063788429125494358060),(659,828760198508388404),(664,126456656355462),(667,207263780380679),(670,7859159753297231028276),(675,1153056759973896407),(676,8120967241),(678,959370087072161844),(684,8449455563653923258420),(688,549710364511162460422177718324),(695,532374972757682964120619630737),(708,116556286443604),(710,170979897286676),(716,1751936540138848260),(717,1008859098793811993),(718,1769950938648330244),(720,1040457421494190213),(721,15101255870),(722,1823994134176776196),(723,1842008532686258180),(724,671089676497059908),(725,15101182036),(726,26391030841352),(727,6912548886),(728,3578997151558109806600),(729,3547445),(730,176474166648857),(731,125358688600164),(733,13171430178925127639065),(734,3318025),(735,3318029),(736,3318031),(737,3481873),(738,15090697706924220629017),(739,102762605759835960454053894),(740,1153045214095073440),(743,3449113),(744,633882123428120777800238211097),(745,3514649),(746,3547417),(747,3318043),(748,3547421),(749,3514655),(750,3547423),(752,2400521),(753,55616380669044203415732247),(756,262474118076930293647676858374),(760,53331213467656),(761,8265109703064537825376),(763,1878047777884643348),(765,1783483730447679532),(766,14942340130748496445506),(767,1819512527466643500),(768,3800466180030908145686),(769,1040457422434017446),(773,1013427569674395701),(776,116562058256468),(779,3547447),(781,202323562160225),(787,3547457),(788,3252551),(790,7933005276386017091719),(792,3318085),(793,15089819494548301324294),(797,1108007568822427798),(798,1108007568553976006),(799,77380439960829397254471732),(801,2941257),(804,14610298737421724516418),(806,119996218318405065291014167),(808,6912548872),(811,222122824515637),(813,227054990180374),(814,1261048029516038151),(815,14698602646),(816,20804984885),(818,900773258164101192),(820,64987179224154252015452292),(821,1603340297994674249),(826,900766659550552089),(829,36573917189982056488345625),(830,193520556826703),(832,1878060425020088388),(833,64987621964039613358063668),(834,1000363149867216657154738290692),(835,963886878959804444),(838,101716101103669),(839,886463599641378489965073776712),(840,196819762864198),(842,117661972529180),(843,16711000125),(844,31133049917337438513209366),(848,176473696837640),(849,46733271146525),(852,3481969),(853,120410953269398),(854,8412152194057900466201),(856,8120664112),(857,391842307860848669),(860,55528894308381),(861,828754151395762311),(865,96717976576180674074034180),(866,1117012568181407864),(867,170430141186079),(868,1612349146651205670),(872,136351858229289),(875,684600475513331736),(876,66524480446484),(881,2040040),(886,2039992),(890,7379161553578062700611),(891,1548409),(902,123159530176599),(903,10134429749),(905,1892577),(906,1108003719927685143),(907,991292),(929,14647097636781151133702),(931,10201260055),(937,1153047963343970510),(939,9150490359409638965264),(945,14942159953224739758086),(947,1071983720276877513),(950,8120606749),(951,23623114769),(965,32039670540121858879045636),(979,991249),(980,1002816059322052934992117514246),(983,30830486416546749686530052),(988,136347495112727),(990,1116972980930379896),(1003,202317387915335),(1009,202316515500080),(1014,1540401503373287455),(1021,12987985061900918005828),(1025,12618036868861838114889),(1026,136353737015324),(1029,3579060207449779937300),(1030,454916894383292489),(1031,3416421),(1032,1387164214594281513),(1034,1044961022799618249),(1036,3383639),(1037,13134581735571753304113),(1038,3383607),(1039,20892398829588),(1040,6198808653876867432469),(1041,153937466564628),(1044,28412966764657727714304022),(1045,1540282755446104086),(1046,20804182038),(1047,170430141210655),(1048,66522534060052),(1051,123324010841229073163264048),(1053,1387154318519672857),(1057,7220787912409933663549492291813412),(1061,262472003637517751443241058334),(1062,3579060207451055112223),(1063,833250051756556328),(1064,16712007895),(1065,1564845),(1068,3416405),(1070,8596867351469420511256),(1072,794641),(1074,3514721),(1078,999917328266346631),(1080,27716370470),(1081,169328347742228),(1082,9150274193224595308596),(1083,2547760),(1086,226505905651792),(1087,262470492037476332793191841836),(1088,140754200223928),(1092,7933005284632488460420),(1094,66524010545172),(1095,1477234008990973960),(1097,3416373),(1098,792313664112040562865685569542),(1099,16711983305),(1102,657599221734514775),(1103,436895898468384788),(1104,1108007568822427783),(1105,16712007864),(1112,991280),(1115,3383655),(1118,20804984882),(1119,6491064351629503745803994167164934),(1123,32988906012692),(1124,3557007380),(1125,3557007385),(1126,21475328041),(1127,9187433413538822389784),(1128,3726512548007385571366),(1129,21475328017),(1130,7416419867934143488133),(1135,9076811512392852299977),(1137,123709285892124),(1138,3449161),(1140,3579091732649990471688),(1141,15100182556),(1143,436893149219553288),(1145,3449129),(1148,1819630178432040989),(1150,1044961022799618212),(1152,20804182054),(1156,66526292385817),(1157,13134568225872584286281),(1161,6510329916),(1163,23623114825),(1164,2621481),(1165,1396239036230049817),(1166,3514697),(1167,12618969118932506058783),(1168,193520556818449),(1170,1531279404348096585),(1172,106394032320669958513164385),(1177,8560329695528098078856),(1179,9150490368207477612664),(1180,609136020754357694537387278470),(1181,436895897998622740),(1183,59380138115120),(1184,454916894383218758),(1185,12101519022650443767878),(1187,1333121018595975206),(1190,11363577184513824161817),(1191,46732801204249),(1195,436893145997934600),(1197,170426852696089),(1199,20892801507336),(1201,15973753047),(1205,463918595274252313),(1210,26389956968468),(1213,14361501719),(1215,1153045213625311392),(1217,95668787273862),(1221,2693494877130267500566),(1224,900767759061950487),(1225,6510157884),(1226,4543769842966944693432111093366920),(1228,6510215216),(1229,123153423269975),(1231,135255903969502),(1236,2693440830086247030804),(1238,6510272543),(1242,28790497353),(1243,3221536790),(1245,1044961022799282285),(1246,1771072099553237975048),(1247,2693440830086247030806),(1249,8781690632659889864870),(1259,900799093062967305),(1262,792313664997628419433094881326),(1266,1044962122311327951),(1269,1612476689999912967),(1270,125351037239324),(1272,936859236700323909),(1273,12101519022649973981192),(1274,66526963810377),(1280,153933305790469),(1281,123708480487452),(1282,117111747141780),(1283,1121531562514907305),(1284,170430141087775),(1287,9076766473640080891927),(1288,126034243319974085320417305),(1289,1787965337627713540),(1291,991273),(1292,136353737719928),(1293,15053020599039849799746),(1294,8120557590),(1295,1612349146651205673),(1296,193520556793887),(1298,24696938544),(1299,1540278906014343187),(1300,6510157865),(1301,8120967248),(1302,1117010919383703672),(1304,20803952659),(1305,4464589483685049475094),(1307,6510157872),(1308,15906668716),(1311,46731324760084),(1312,170428396429350),(1314,53332622835753),(1315,99135643833552435346219033),(1316,1657465412978065488),(1317,23623114829),(1318,24696938576),(1319,170427658002457),(1320,1950110317778518038),(1321,46731324792857),(1322,130856783634622),(1325,1585377026507497544),(1331,544994935452770340),(1334,66522131365896),(1336,140753998831806),(1338,66522131382292),(1346,195720251220036),(1347,1153058410315161801),(1350,13134536697924198670341),(1351,981902380337037398),(1355,186923084324932),(1357,136353267556472),(1363,1657385142521823249),(1364,9076798001593969074199),(1368,193520556646417),(1374,4026941462),(1376,56628070391830),(1377,70126110207819738898301060),(1379,170431214927919),(1382,421967749342159459622477478531062644752388),(1385,16711786684),(1386,1585320400517718047),(1387,14698602694),(1397,202317388062737),(1401,1612345298024783945),(1403,60479649742896),(1404,544983385748217876),(1405,62569327548887949571621000),(1407,1603336999258398788),(1409,1585320400987488287),(1413,12544240880419002884121),(1414,13208359705767049830470),(1415,1008926177527193756),(1417,1531279404348022804),(1418,1603340847884836900),(1421,1540278906820018201),(1424,1603336998251765833),(1430,170430141087763),(1436,1044962122311262409),(1438,8781695141208057897161),(1442,8449545644995674964101),(1448,170431214927913),(1450,170427859329049),(1453,117112082899092),(1456,127008023134415),(1460,170431214952489),(1467,423365854844108825),(1471,1153058409241362638),(1472,1387137825643929620),(1475,66524010487828),(1483,13134536697925339783204),(1484,75324666880020),(1490,202315508604967),(1491,122060220457095),(1497,9150292209824074612856),(1498,252559716987521837668862312452),(1503,178283314408939000453610389508),(1505,16712057054),(1507,1008926177124515936),(1512,954848886466486293),(1513,8191322730618124664967),(1514,8191322753158112985223),(1519,9076870068535266394247),(1521,828750302635253896),(1526,12101528030949210136644),(1532,1603336999258267693),(1535,1842030525804879918),(1536,8560226109437932413073),(1537,274848683283127074027672223748),(1543,186931137388564),(1544,60479649685552),(1545,12544240880419607224340),(1552,21475328045),(1557,126458937524252),(1567,1035947774888738918),(1568,1477232909882040388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16442a38b0f0ea5 0x244a0dfc55b0026 0x119c243813f058a 0xe405f877d037e) (w 0x22604480c70efe 0x1dec41080ed04fd 0x1df406387110072 0x24ec0b2413f817e)) (q (w 0x1de40178505027e 0x1dec03887810112 0x2fc3be855b0072 0x38c15240898026) (w 0xcb45868680827f 0x140c1bb8c010602 0x1e0401c877b0f06 0x22dc1e586b700e2))) (q (q (w 0x2243c3856d0d6a 0x1b54155809b0126 0x175442c88650ef2 0x1afc1ed83e107a2) (w 0x15b451586c10d6e 0x1df406380390ef6 0x26e0448787017e 0x2fc3be83bb0061)) (q (w 0x258c22581990112 0x1df404d877f0902 0xd40cc4031817e 0x168c225824b06ae) (w 0x4fc378874912c6 0x175442c802f041e 0x15b435b880f0d82 0xc43bc80890f0e)))) (q (q (q (w 0x1c43c080c70e22 0x1dfc3ba80390ef6 0xbe05f877d0136 0x112c2e383a90031) (w 0xc1c08b403188b2 0x4c61f40358d6e 0x19ac3f940398d8a 0x86431f40718f92)) (q (w 0x9e40db889c8113 0xaa424782950536 0xb242f4409b808e 0x247c5048a1d059e) (w 0xec39b812b0e2e 0xc1c1f4403b8136 0x1f343ea803a8137 0x1ad430b88190136))) (q (q (w 0x15ac34a86c10d6e 0x144425d82a908ba 0x115404481e10b6e 0x26e22e86868077) (w 0xbbc3e68307027e 0x203c42c86c10baa 0x225205fc56b0d6e 0x23ac41183bd143a)) (q (w 0x2fc02382d10246 0x15ac36086270baa 0xec22a85b70a22 0x164c0f082ef0112) (w 0x22622a84ba8077 0xb9a05fc4550d29 0x11542c48335003a 0x1bdc0448123008e))))) (q (q (q (q (w 0x1a1200ec03b058a 0x50c08a806b0f52 0x19642ea813d0cba 0x1f7c25182ef1616) (w 0x16ec07183070026 0x2260f084550f9a 0x1f92063c1150f51 0x1c7437e80890e2e)) (q (w 0xb6c162801d0fba 0x1c5c087401d8076 0x7601d801d058a 0x1622044c45506b5) (w 0x207440c891f08aa 0xb1404482e70c3a 0x1bdc00e80470076 0x253c39c401d8076))) (q (q (w 0xee08787cd0dfa 0x11c091869911d5 0x22411184ba8113 0x144400984830076) (w 0x284201dc01d08aa 0x1f3201ac6b7006a 0x43e183808988aa 0x2c4c38e84610f99)) (q (w 0xa0438b41179702 0x2164087821f022e 0x1b042d986b7101e 0x115c00e826d0ad6) (w 0x1244f9410f8076 0x8e445840418082 0x3744808041176a 0x216430b82ef0242)))) (q (q (q (w 0x16cc35f891d0d6e 0x784044856b0d82 0x12430582848093 0x9b42b586c10b66) (w 0x43c01d8457003a 0xc54363835a8093 0x15ac36086170092 0x7600e826d0076)) (q (w 0x4e4009896b0905 0xbc22a85110976 0xab4451403b803a 0x144426782410a0a) (w 0x11c0a582a70b12 0xbc1ae803b0356 0x285c017403b803a 0xd6a00ec03b003a))) (q (q (w 0x16aa01dc489123e 0x206401d80470746 0x15b436086b50c2e 0x21b43e5403b862a) (w 0x28e42c140498262 0x43e16283688113 0xa8408a811f0b31 0x185c2d9816f0bbe)) (q (w 0x45e13685690d82 0x4c3ef8211005d 0x4e62b1806d0dfa 0x4fe2c8855709b2) (w 0x117422a81b10e39 0x224c43289170fb6 0x25ec416860f0c2a 0x1b437e813f0f82)))))) (q (q (q (q (q (w 0x8642ba413f8ac6 0x4e42ab8591027e 0x4fe102802e8273 0xba0a5c5510529) (w 0x5be3f381658372 0xa5a0ccc5530529 0x7020d5c0f704f2 0x222421b41b181ee)) (q (w 0xc1c1ee889e8373 0x4bc09887bc837f 0x1440cc84368383 0x342028c13102a6) (w 0x1f2c37380931112 0x124c1e583db07c2 0x126c175862510ca 0x4409b82d508ce))) (q (q (w 0x144427825d0012 0x1d12008c06d0abe 0xfec02487fd00ce 0x4dc16a82ef0022) (w 0x157c028884f0012 0x150c438401180da 0x1cc0f2836d0bda 0x734373819d04b6)) (q (w 0xcb43fe81850532 0xa3c0248bd30aa6 0xb54240805902d6 0x213c0988009026e) (w 0x1fba004c55f00a2 0x2603680090022 0xba008ca07005d 0x80401740678102)))) (q (q (q (w 0x2060c6801a80e7 0x33a049c10b0531 0x47c5df40cf88be 0x34653a8a6d022a) (w 0x160c22283a5151d 0x42e162858b14e2 0x1b7c37380630db9 0x1c7418a8686823f)) (q (w 0x6661fa843a82d7 0x72624284870031 0x2ffc43f8a1b15a9 0xc1c28d41e58596) (w 0x1f8c3fd83b504aa 0xb9436c884b058e 0x189c03183db092a 0x1af4354891d0b66))) (q (q (w 0x1b042ea811301d2 0x79e2b286bf10ca 0x99a0f5c4610c21 0x157c10a41fd8b2a) (w 0x77624381dc8403 0xa72102c01316fd 0x128c079420f85e6 0x846157802e81e7)) (q (w 0xba109c265005d 0x13ec01741b38366 0x85e27f802e842b 0xba111c4f1005d) (w 0x13dc017422789fa 0x926131802e8483 0xba0fcc1f9005d 0x25401740918122))))) (q (q (q (q (w 0x25e04b802e812b 0xba045c08b005d 0x6dc0174085810a 0x7560ea802e836f) (w 0xba0ebc1d7005d 0x6d401741d983b2 0x6ee0dd802e836b 0xba047c08f005d)) (q (w 0x7b401741f183e2 0x7de0fb802e83db 0xba0f7c1ef005d 0x864017424d8552) (w 0x7ee0fd802e8433 0xba101c203005d 0x7844c1402f83fe 0x94e0f0850483ff))) (q (q (w 0x67a0f0c1e10d19 0x8442bb425b833a 0xdca131c55b04bf 0x90c0ff4265812e) (w 0x65423985a484cf 0x1dc421087ca84e3 0x2da213ec38d070e 0x2b5213fc25d10ee)) (q (w 0x264437c428187a2 0xa2618a86fa850b 0x64a14bc2cb1841 0xa962b1829d8e1e) (w 0x9340db82c50535 0x85413142a78e2e 0xaa62c88a8684c7 0x10ca155c1110b5d)))) (q (q (q (w 0x1d8420f8bc7090e 0x21400d42af8cbe 0xe6c204808f811e 0x1d432842b1886e) (w 0x1f6c359873a8567 0x100407e42b784ba 0x73440e843081fb 0xd3c0ec84e48587)) (q (w 0x544048818a85a3 0x154c0dc415182a6 0xa6c1498105028a 0x2e0438f41b98362) (w 0xb5e192835085ab 0xb52153c105054d 0xd6216ac0d30882 0x6dc14d42dd820a))) (q (q (w 0x84437642e3820a 0x4fc0ef807285e7 0xbe615686ec83bf 0xbe423082b70e3d) (w 0xade38682f3083a 0xade15b899b0fdd 0xa6015802910e5 0xae21383b10849)) (q (w 0x22c0fb81ab0035 0x96c5cb41f780ce 0x13740cf425b9826 0xf640b283570b8e) (w 0x2220cfc00d039e 0xb0617088530582 0x2f540468b450035 0xb7c12582c10812))))))) (q (q (q (q (q (q (w 0x258c07c83c70522 0x168c00684190902 0x120402c8938811b 0x145448540598abe) (w 0x74431942918e02 0x17f432b42df870a 0x28c109823485c3 0x6d426340a3836a)) (q (w 0x22c00d41b58a3e 0x10fc0f3423580ce 0x1f344fa8a4b01d2 0x1f6a0f3c7a50f82) (w 0xd7c1c242fb856e 0xc9616381e4863f 0x1c5c5638a4b1442 0xbbc2a487c70e6a))) (q (q (w 0x2194360861704da 0x1af4354861b0d7e 0x15243df433b8ace 0x8a61108228867b) (w 0x16cc07780290829 0x159c35b88590d82 0x20b409286c28053 0x189c177890103a2)) (q (w 0x159c36080290c2e 0x1f3c3f4873b0687 0x140219dc33b0fd6 0x80e0fd820302ca) (w 0x29042a183af10fd 0x1c5c10181c5053e 0x288423b824f04b2 0xbbc2b182eb1496)))) (q (q (q (w 0x22dc36086170c4e 0x186c35f88650d6a 0xd162b686bd0d52 0x1e9c1a280910db5) (w 0x152439a87c7049a 0x5bc14943458676 0x9ac2a1854504b6 0x93c10181c5053e)) (q (w 0x158c38b82eb058a 0x216436086170c4e 0x1f0c2b586b7101e 0x1e9c3708091049a) (w 0x5be19d83450f9e 0x1cd4096c2ef0259 0x1af4354861b0407 0x1be42b686c10c4e))) (q (q (w 0xcee0b7825b8a92 0x1fac1a2c12d0e75 0x1b0431383498dfe 0x5bc19d834f8ad6) (w 0xcee096873682df 0x164c03c80f10b91 0x159436085b3039e 0x258c29782c081e3)) (q (w 0xd4e2c980790b46 0x3c43f083430e71 0x2e1a078c16f00c6 0x3c422e87230386) (w 0xa411240f182de 0x223436c8397006a 0x117406487250dd2 0x73c1368617158e))))) (q (q (q (q (w 0x30ac2b686c10b66 0x1b042d9816f039e 0x280a014c0f10ada 0xa60b780290eda) (w 0xe3c0b281450ac1 0x258c1a985c90782 0xd6240859300f2 0x31e47c83bd018d)) (q (w 0x92c2c1819f0521 0x168c4b183a90a46 0x122c12b859300f2 0x137414c40f18902) (w 0x34c07189ed02ca 0xf6428a80311216 0x164c4b185230b06 0xb1407884810916))) (q (q (w 0x203c35a88b70e2e 0x1b042d986b710b2 0x1d02078c0350ada 0x29343488363013a) (w 0x1b042ea80f10e0a 0x1af435486b5116e 0xc2078c0350ada 0x1c0c0f18a6d00ca)) (q (w 0x216407887f908ba 0xc601a856d0d6e 0x31a03ec24d00f9 0x1bf4071813d08ee) (w 0x17540b5801d00fa 0x15ac360845d0c4e 0x18c01887e10f4a 0x62018c02902de)))) (q (q (q (w 0x872063c3ed07ce 0x4b436740e38492 0x1b04313820281e3 0x1f0401a86f90aca) (w 0x18c01480310f92 0x1e9c36e402982de 0x1c5c16688e28063 0x1ea412a88f8828b)) (q (w 0x145451883d90a76 0x258c2c1852311d6 0x1aa43d087d50b26 0x189c30b85d5116e) (w 0x15b436086b50d7a 0x1c5c16280350df6 0x1f4c3df816f028a 0xec3e640358052))) (q (q (w 0x5bc01487bf006a 0xd610186f88053 0xee3fc812d0e7d 0x19a20a2c12d0e71) (w 0x54a0b5c8d517c6 0x5be0b581710e1e 0x2224219848702c1 0x340a380f501fe)) (q (w 0x5bc2b1829d01eb 0xc9207fc029012e 0x1e9c51082e70dca 0x219452586c10c4e) (w 0x1ba0a3c5690d7e 0x2b1c31381470436 0x15a4360861704da 0x57c07f817f05de)))))) (q (q (q (q (q (w 0x11dc0a3873e81ff 0x3fc07a82a502fe 0xbbc014809702de 0x292c19282e681ff) (w 0x2b1c392870b1442 0x9b417781cf0e46 0x1b042d986170c4e 0x3fc2b486bf10ca)) (q (w 0xb5407a862c81ff 0x73c38f81f5054a 0x16cc136802901fe 0xb8207fc5690d82) (w 0x1b043138a4b0502 0x1afc4328a2105de 0x2a9a0b7c56d028f 0x5bc375417184c2))) (q (q (w 0x11dc2fd416f8e0a 0x1b0431385b305ca 0x141c575419f8ad2 0x29d40688a13033e) (w 0x5bc07480e5072e 0x1b042d985d505de 0xd742b486bd0d52 0x70e0e281fa833f)) (q (w 0x29d20cfc19f0051 0x1b042ea82ef0c9a 0x246c37f42038ad2 0x15a43608617033e) (w 0x164c04640ff81fe 0x67e01480ff011b 0x117446f80c9181d 0x1adc42c855f00f2)))) (q (q (q (w 0xa407f819f0ada 0x55407a819281ff 0x5fc01840f58ac6 0x19843b6871b01ea) (w 0x159c3608617012e 0x17ec06b82028063 0x1c5c16582c7159a 0x1bec136847701ca)) (q (w 0x1b0430b85d50062 0x1e843ea80290ace 0x1ce2018c0ff0fa6 0x18c2b487e1028e) (w 0x3d603187db01af 0x73c04d40ff8062 0x26e2b386c10b66 0x28a07fc03101fe))) (q (q (w 0x20bc39b40a38a3e 0x1f342b386c10c2e 0xcea018c0ff0062 0x159c36086270faa) (w 0x8fc1ab40ff8df6 0x59409f81b900e6 0x5561268097044e 0x13a417180510035)) (q (w 0x64e126810105b6 0x29520cfc4850031 0x87412182470392 0x59401784630146) (w 0x299a101c095044e 0x674251868f0a6a 0x19240dc87210c52 0x288414082c508ea))))) (q (q (q (q (w 0x18c1ae82eb0e2e 0x22dc360862705de 0x2194525800d0d6a 0x89611685650d7e) (w 0xcb408881d10095 0xdbc0a985a500f6 0xc0406980db01d6 0xf2c54b843f0156)) (q (w 0xeb442585bd0b82 0x1bc24888f91456 0xbbc031835d044a 0x216436086270d7a) (w 0x64c04b81370d6e 0x292c23b800d02aa 0x8b42b286bf10ca 0x6740e1404b849a))) (q (q (w 0x1fcc58a86c9049e 0x1be2838509144a 0x1afc432876f0095 0x34116815500de) (w 0x1af43548097049a 0x1adc40786b5116e 0x27c410f404b8aca 0xabc0ce888907d6)) (q (w 0xb142f981b90362 0x157c38b818b054e 0x342b286b7101e 0x1f9c126822d012e) (w 0x8b40aa81930096 0x12e2af800d049a 0x292c510828108e9 0x1fa43fc87230e7e)))) (q (q (q (w 0xc401481930096 0x1b0431382ef0abe 0x12e2b286bf10ca 0x65417383130bfd) (w 0xc3c28c80d10f16 0x189c177821f14ce 0x11dc25186b7101e 0x22dc36085d501e6)) (q (w 0x342037c5650d6a 0x1ee1778a6d0046 0x128c187881b09a5 0x4a438085a7067e) (w 0xae415d8203024a 0x192443f86e90c52 0x292c1628475070a 0x1b2c127822104aa))) (q (q (w 0xbac38b8a210502 0xbbc031835d025a 0x203c36086170c4e 0x3435a88b70d6e) (w 0x159435f88650ede 0x3407182028157 0x662051c2db0146 0x1aac2098019090e)) (q (w 0x3441a68111004a 0x34c07d8a6d14ea 0x59423180a305a6 0xd7436786eb0e7a) (w 0x1adc42c82ef0abe 0x21943b7800d0aca 0x1c2a051c5650d7e 0x28c17786eb0cf6)))))))) (q (q (q (q (q (q (q (w 0xb9c5fc80268147 0x1bc03d81950bca 0x1bac52583af01e6 0x1b042ea862705de) (w 0x1ad445b86b7101e 0x128c2b286bf10ca 0xa41ae80ab0146 0x1afc432876f0096)) (q (w 0x1242013c0310aca 0x18cc333883108f2 0x1a3c0e886390c52 0x1424285870509aa) (w 0xbbc03183810706 0x1afc43286b5116e 0xa41ae80270aca 0xd1437f40278096))) (q (q (w 0x189c013834880df 0x9e02585650d82 0x12c013803b0e05 0x9e2b286c10c4e) (w 0xee12681550459 0x178a025c30d15fd 0xc7c38e82bb0202 0xbac38b8a2108ea)) (q (w 0x189c03187a50fc2 0x1afc43286c10c2e 0x9341d787390aca 0x128c02586b5116e) (w 0x1adc407807d0fba 0x1afc432876f0dbe 0x25c03187db0aca 0x1b0431381448147)))) (q (q (q (w 0x18c055c7e10aca 0xc401480a30dfa 0x9e01380630fbe 0x28e014808d046d) (w 0x131c18085510161 0x1c2a058c515099a 0x28c01340e3825a 0x224429810a82ab)) (q (w 0x164c17382c507aa 0x111a085c07d049a 0x18c08541818302 0x42e2b386c10c4e) (w 0x42c03180ab0df9 0x9e018802702aa 0xc40c9833b0df5 0x1b04313855f0faa))) (q (q (w 0x26ea055c0270ace 0x14941d785390942 0x96404f410b87a2 0x1764358816702da) (w 0x1afc4328a4b0d82 0x7c0b4409f8ada 0x1b042ec8a6d01a2 0x9ac56640d18ada)) (q (w 0x34c06a80df0532 0xb1416782c901a2 0x11dc47c85bf013e 0x15b436086170c4e) (w 0x42c23a84910886 0x21943548a4b0ede 0x1afc35e8627116e 0x1bec2b686c10d6a))))) (q (q (q (q (w 0xd7411381650076 0xee3d087d50eb2 0xc0402e80b906dd 0x4c456184c503de) (w 0x6e400d8889033a 0x1c5c15382c50362 0x25c126822d0316 0xec2b386b7101e)) (q (w 0x157c3e780ab0e36 0x1f4c01887590052 0x1ec188405d804e 0x1dbc079876314da) (w 0x23e4318805d0df6 0x203c45b88650476 0x1ad435f86270baa 0x1f442b386c10d6e))) (q (q (w 0xc4014835d0076 0x1f4c2af87a10faa 0x9c3e780ab0e36 0x1fb439b403b8146) (w 0x1ad430b88190f9e 0x1763e685650d82 0x60203dc03b004e 0xa6204fc097049a)) (q (w 0x14ec16285150962 0x1344017824f05da 0x17c5968a27038a 0x28040a080d3000e) (w 0x175430b86271046 0x59435e86a90d82 0x206445b89eb0246 0x1e84113856d0d6a)))) (q (q (q (w 0x28e04f86fb02be 0x280400383ff0195 0x22dc079811d15f2 0x15b436085d50d6a) (w 0x1bec05187d10e6e 0xa40af807b013e 0xec3e687a10062 0x47a003c0270fa6)) (q (w 0x77c35d81850f4e 0x158c113816500e6 0xc412680970076 0x6cc04440298052) (w 0x9ac16282930b26 0x1b0430b86c70e2e 0xec3e680290ace 0xc4126807b0e6e))) (q (q (w 0x81c5194029804e 0x22dc09189eb117e 0x1ad431385d51032 0xa437d856d0d82) (w 0x1e843ea80070e36 0x9c01d87cd0fa6 0x1cc02d81de800f 0xa603187da804f)) (q (w 0xc1c6208a971095 0xc639a873d13ea 0x247442c8a4b028e 0x203c03886bf10ca) (w 0x68a01dc5690d6e 0x16e45d28077079e 0x169c2cc8bb50c72 0x1e9c020882d024a)))))) (q (q (q (q (q (w 0x1f9c090873b1202 0xea02dc7c30083 0x16c111803b883a 0x185c111841d099e) (w 0x1adc42c86c10b66 0x1af435486bf123a 0x1cd202dc2ef0ad2 0x1aa430d81470a92)) (q (w 0x2ba03dc5690d7a 0x15427184e706aa 0x114205819080ab 0x240417587170472) (w 0x15a436086170c4e 0x14ec0f889ba8113 0x265416a8255029a 0x24429183550412))) (q (q (w 0x138c2738111024a 0x71441680450dc2 0x1cec02a89010f4e 0x16cc30b826d099e) (w 0x129c25581f50fd6 0x1c7c2ae84a713ca 0x1bfc02085b3039e 0x2474354807b0f86)) (q (w 0x1af430b85b310b2 0x15a436086b70d7e 0xbbc00384cf00b6 0x17540724041883a) (w 0xea022c5690d82 0x1cec02281170956 0x1c43608627025a 0x12ac2b486b7101e)))) (q (q (q (w 0xbbc0208045022e 0x1bfa020c0d70077 0xec020804585f6 0x1f840f387da8083) (w 0x216443280411212 0xec2b486b70d7e 0x1062c981068077 0xea02ac03b000e)) (q (w 0x20201dc0550136 0xd2c12082650642 0x168202ac60303b2 0x101c13d801b0376) (w 0x20540da8019043a 0x75c0ec84a70482 0xe6c00c405b8c06 0x90404b8ad703ba))) (q (q (w 0x5bc37f407b8696 0x7140c7408180f6 0x22340ce8b9900e6 0xad404080e90482) (w 0x1c01d807b0ac6 0x1c4c003403b81ea 0x6a01dc03b0103 0x9dc0d981ef081e)) (q (w 0x13a426f82e30296 0x93416d81010a4e 0x27e2be829a8137 0x129c0b284c7006e) (w 0x8742968bde8147 0x52c13b81b30036 0x149c27484df05c6 0x9342ae82db0202))))) (q (q (q (q (w 0x129c59c805a8157 0x58202dc2410aba 0xbda057c2411672 0x279401b88fd033e) (w 0x129c11181650146 0x2e62a487c48147 0x292c1d68a5b08e9 0x1438c84911456)) (q (w 0x1b0431382ef033a 0x2e435b880f00e2 0x1afc432800d0136 0xec12680a30aca) (w 0xd92065c00700f6 0xa4a068c3db060e 0xd5c10e80d784ee 0x34436d82130492))) (q (q (w 0xb8a068c1fb049e 0x7640eb801b06ae 0x1dbc06581ab01a2 0x1afc432891d0aba) (w 0x7dc2b286bd0d52 0x934051800d0172 0x32e003807b0076 0x1c6418983070001)) (q (w 0x1c5c205847510fe 0xc423b8a210502 0x2e406584a10096 0x1ad4177841d099e) (w 0x247442c86c10c4e 0x203c03886bf10ca 0x1ec05185650d6e 0x1c01d809b049a)))) (q (q (q (w 0x1435b409b801a 0x178403b40cb8aca 0xecc28c83df035a 0x8c4a187d70666) (w 0x34618381a7079e 0x3444928b210001 0x1f0c3f383070196 0x1074267809b0003)) (q (w 0x247442c813705de 0x1c435e86a90d7e 0x28c2b286b7101e 0x1c01d824d00f6) (w 0xb8c0d8801a8137 0x138427381d90836 0x43c38b40cb849a 0x32c2508b97033a))) (q (q (w 0x15741ed8943065a 0x203c35f891d049a 0x1c01d85650d6e 0x11d451080308197) (w 0x12445258a2b075a 0x107405c80cb0e32 0x2164360862705de 0x1c435f8865123a)) (q (w 0x28c2b286b7101e 0xec055824d00f6 0x26c000800d000e 0x203c48e86a900e2) (w 0x1adc35f86bd10b2 0x93403d80a30aca 0xec00384cf026e 0xd2000c2ef083a))))))) (q (q (q (q (q (q (w 0x1c436086270a92 0xc62b286b7101e 0x1b04313806f0446 0x159435b880f00e2) (w 0x2c31d40358446 0x6419384851142 0x59426489e511fa 0x1ba005c55d094e)) (q (w 0x189c407803100e2 0x2c2b286c10d6e 0x1c01d8001006a 0x1c04096873c8017) (w 0x15a436086270fe6 0xd61f281608063 0x12e4195819d0125 0xd41b883010742))) (q (q (w 0x25405785510942 0x2c02d834b0482 0x1adc407800d000e 0x1b2a01ac03b05b6) (w 0x1b04313803501e2 0x1afc432876f0062 0x34003805b0ad2 0x24a201ac0010016)) (q (w 0x1c6365806f812a 0x1c433d806f0d99 0x1afc43282ef0602 0x19f423a406f8ad2) (w 0x1c652582ef0922 0x2a5c03880e30dd1 0xd2c120803500de 0x1adc42c86c10c4e)))) (q (q (q (w 0x15a435f88650ede 0xd6000800b000e 0xf2c180809506e1 0xd45268a850dca) (w 0xd2c120876f0062 0x34003800b00b6 0x1afc43286b7101e 0x42b486bd0d52)) (q (w 0x1f02000c001069e 0x1ce2005c0470a92 0x2ac38e80711442 0x219436086270fc2) (w 0xc612085690d7e 0x2c01881450df9 0x1f842b486c10c4e 0xec003800d008e))) (q (q (w 0x600080290002 0x8c2005c0070082 0x403180070746 0x1ec19e40018016) (w 0x43e78001000e 0x402e800101fe 0xcb416140018102 0x10bc18d400b8866)) (q (w 0x2e088800a8053 0x1e2000ca170001 0xda018c5930b92 0xe3c07c403586d2) (w 0x14b40ff403b92c6 0x180c27784a7009e 0x13e2af83190ece 0x28841e9842d0bf9))))) (q (q (q (q (w 0x15fc028868280b7 0x198421a40518212 0x10042af845f0392 0x934028405d8002) (w 0x15b4360861700ba 0x172031c0010abe 0x1762b486c10c2e 0x72400c828d0c79)) (q (w 0x18c02e83510742 0x176000855f0402 0x117c0e480cf0c79 0x174031c00d0abe) (w 0xd2412d805d8002 0x1742b686c10c4e 0x174031800080bb 0x18f41e0899e80bb))) (q (q (w 0x10042af805d00b2 0xd9c02e40598002 0x68202cc0590002 0x402c840116c2) (w 0x17612888be80b3 0x157c15f8aa90585 0x16650b805880df 0x16424384850335)) (q (w 0x4245ad40598002 0x3340ae40718802 0x1e6054817d02f6 0x44a019c26f0065) (w 0x188431285cf10ca 0x26542ee80788103 0x11c404886790bae 0x1b9c0f285ff0752)))) (q (q (q (w 0x93c1308255063e 0xb2c3ff815f0916 0xa0434f828280f3 0xfbc40e886500b6) (w 0xbac608861d0c4a 0xcc46382cb00f2 0xce3ff826d06ba 0x97a02dc2170dc5)) (q (w 0x2d543a24079842e 0x25611184c68127 0xa1a04dc2150ae5 0x78444040a384da) (w 0x2ae04b816a8153 0x2be39388cb0e11 0x232407684550fb1 0x8ac50981408173))) (q (q (w 0x45403586c28197 0xf6c10681430cba 0x245c33c85d50c4e 0x19e430b809280d7) (w 0x24e3f787cb122e 0x3a4066ca3f0e89 0x1c2404980630fb2 0x33e006821c8127)) (q (w 0xa3a068c00d06ad 0x342b740e3801a 0x36006888881cb 0x24e057845d0125) (w 0x10040d087151579 0x9b42af82cd0fb2 0x2bc2468496815f 0x1f2c3f783db059a)))))) (q (q (q (q (q (w 0x1a8c3ec40af8e4e 0x9f2076c2cd00c6 0x3b439340f1890e 0x2be39380b9015e) (w 0xca05cc3cd09b5 0x21c3a1837906fe 0x2b1c0e882c70bf6 0x9b4480829705ce)) (q (w 0x185c31387ff0f76 0x125c33788590cf2 0x11843ec403387b6 0x1d140198087815e) (w 0x1f2c3fe80af0126 0x9744cc40338fde 0x1fbc1ed803301db 0x7c2d340338f96))) (q (q (w 0x11ac05a80b3070a 0x124c0e8812502ea 0x219448082a10502 0x188c312881d0b86) (w 0x98410d83e10c3a 0x7e4062401f84da 0xfac05280ab0562 0x7c373817f01ca)) (q (w 0x3c432f86c50726 0x157c1ae87ff0f76 0x7e04980af012e 0x5fc05080bd1535) (w 0xbac10d824f0dce 0x704150881d0c3a 0x9b43a2801f0222 0x9fc04980af012e)))) (q (q (q (w 0x7e01987ef0ffa 0xce078865f0d89 0x7e057845d003d 0x2ecc20883f504e9) (w 0x2440bf814f01a6 0x98433786e710b2 0x24c0438999092e 0x1f2c1ed801f015e)) (q (w 0x118c1f840878fde 0xbac12780c5017a 0x1b9c313817f0142 0x8d424b88610cf2) (w 0xf6c043812f0382 0x1fbc3e580af0126 0x24651487ca810f 0x7a043c0870fde))) (q (q (w 0x270a043c0870082 0x23cc4a3409384ce 0x6a431082c7038e 0x97413682eb1022) (w 0x7c0ee81608143 0x1aa00fc087015e 0x2532035c7d50f42 0x8a42a285e5035e)) (q (w 0x17dc354841104e2 0x19cc03285b310b2 0xc1c18486790cde 0x227c48b895705e2) (w 0x2922035c06b07b6 0x161c1738523058a 0x7ac31386a9090e 0x164448b86790ce6))))) (q (q (q (q (w 0x2772043c3db0ab6 0x15041fc8af3158e 0x216445b84110a8a 0x19bc33686270c2e) (w 0x227c24b83030cf2 0x4c381870505de 0x1692052c3db003e 0x161c291865707b2)) (q (w 0xbbc2ad84630392 0x164400987030e0a 0x19b431388b7003e 0x2ae1ed84970cf2) (w 0x2be37f859b0f9d 0xfd456981c900dd 0x17dc40e8411058a 0x50c2e685cb10b2))) (q (q (w 0x15c2037c0e900ea 0x3a404340b3842a 0x164407e806b17a2 0x2ac064406b803e) (w 0x1bec05280dd01de 0x1ac00f859101fa 0x19d43df406b9452 0x7c37c859101fa)) (q (w 0x92c160406b80d6 0x2bc043c5a312c6 0x156c08185910166 0x1f3a052c06b003e) (w 0x4c3f4810300de 0x294035801f0dfe 0x2a62ca80a880df 0x294054806f0f85)))) (q (q (q (w 0x7a035c01f00d6 0x1fa2037c06b05e6 0x296009827f1452 0x220401881490075) (w 0x1ac00980a50b2a 0x1f1a035c06f003e 0x1bc035801304fe 0x7c02d806b803e)) (q (w 0x2960f086ec80df 0x1ba054c55b0551 0x1e2037c01f014a 0x2a403540798ab6) (w 0x3bc05040a5803e 0x13d444980a301ba 0x1fe43f880630fa6 0x1e413f82ef0026))) (q (q (w 0x7c035806f014a 0x1ae2538094803f 0x21f2037c2cd1051 0x1f62026c04d07a2) (w 0xa2c3a24079808e 0x2012050c7cb012b 0x7c3f287450276 0x28e00f87e500f2)) (q (w 0x1cfa052c1230d31 0x4c28980e11016 0x2ae051801f0272 0x98402f80c30d9d) (w 0xeec57b85f1049e 0x81429183c70312 0x1644233846f1786 0x97403b405f87b6))))))))) (q (q (q (q (q (q (q (q (w 0x166441b85b911a6 0xffc41d80250b4e 0x1aa44018bed07fa 0x189c2d9881911ca) (w 0x19b43388673007e 0x180402688e90cf2 0xb3402f84950dea 0x4e41ed80ab066a)) (q (w 0x245a012c01f0146 0x16442ab84290cda 0x1c8c37484ad066a 0x28c00f81390026) (w 0xa140374025804a 0x9437c87190cca 0x96051801f0272 0xbf401fc2110ae9))) (q (q (w 0x16442ab8bc30a46 0x119c19b803e809b 0x16442ab82cd009a 0x1c2a012c0a3004a) (w 0x7c09c80250516 0x4ec39a40258146 0x7c09c80250e32 0x2943f440258146)) (q (w 0x1143e1871f0026 0x28c00f8139004a 0xfe0f08216804b 0x16445438b510fe1) (w 0x207413685570026 0x16c35c88cd0c3a 0x13601282cd0146 0x4dc376803f0dc5)))) (q (q (q (w 0x16e02d80a2807f 0x73425b869711a1 0x1c6c007872100b6 0x1c8c00f871d008e) (w 0x9b405186e90026 0x13401280a3007e 0xfe03686fc804b 0x11c22a813b0e6d)) (q (w 0x232c012801f007e 0x16e10a86e2809b 0x134012801f017d 0x62026c461004b) (w 0x26b439b405f87ca 0x7c0518139008e 0x4e4023804d0f9e 0x228a00fc01f0146))) (q (q (w 0x117400f404d89f2 0x25fc099401f804a 0xa22012c183018e 0x7a037c001081a) (w 0x16437e40778112 0x28e02c87388113 0x1f82052c0590fb5 0x4b405140ab80b2)) (q (w 0x15b436086270147 0xfac02f40af8156 0x2d650b801e80bf 0x1f0205ec059003d) (w 0x1f8403b40bf80b2 0xc5400f4077817a 0x7c0008077017b 0x10c38b4077899e))))) (q (q (q (q (w 0x1dc00380bd003e 0x2d400f8059003e 0xab42ad8050800f 0xefa00fc00708fa) (w 0x68416b81c10abe 0x164003801f0802 0xc5450b807c803f 0x282021c007003e)) (q (w 0x1c17c806d001e 0x3c22a82fa801f 0xdca007c01f0086 0x1fc113834d010a) (w 0x22200fc007063a 0x28a021c00f062a 0x189c036c3150156 0x10e021856d0d82))) (q (q (w 0x156c00382190021 0x10c00787090023 0x293c4da861480ef 0xa64135807f8e8a) (w 0x4400f87cb02ca 0x46c10640a3800e 0x28c069874507b6 0x7c00887cb00ee)) (q (w 0xb144c940778086 0x10c00f87cb00ee 0x10c008802d0022 0x3c08187088023) (w 0x283c4de401f8086 0x1d40e68a450b62 0x10043fe83db04ba 0x1c2af80150f96)))) (q (q (q (w 0xd5405b826880ef 0x1c14d8559033a 0xf6c03a89568147 0xb143dc898a8157) (w 0x119c05580d30146 0xf6c03b86d1148a 0x1f2c03a800f04ba 0x7c0088043002a)) (q (w 0x40c021802d000e 0x1f9400a80a08023 0xb400380430022 0x217437140158086) (w 0x3c25580450dae 0x115400881390086 0x10f439f400f802a 0x86410a88a2803f))) (q (q (w 0x1de041805a8087 0x4c03b88970f8d 0x25ac10c809a80ef 0x3c03b85570b22) (w 0x1c00a80110272 0xf6c00f80b28137 0x26c2ab87e90b22 0x4e422a800f00ee)) (q (w 0x3e00880150026 0x46003807d0df9 0x91200ac12b0651 0x16ba00fc569081a) (w 0x1f639a80778236 0x26e3a3833505fd 0x28600d808b03bd 0x934051c0010e11)))))) (q (q (q (q (q (w 0xfca055c007001e 0x35c06740b58176 0x1cc11781d501a2 0x2de0038067027e) (w 0xb8c03981d701a1 0x2dc00d80a10116 0x2d2045c0070356 0x9c5d383750736)) (q (w 0x8b4050813f00e6 0x6ac02a8227012e 0x2c2013c00702ca 0x93c0ea893f01a2) (w 0x284033813f00e6 0x19bc42c81650356 0xc8a02ac007092e 0x4142438485078a))) (q (q (w 0x754298801b0b1e 0x14fc291824f03f6 0x157c0b281ab0a72 0x12141914067800e) (w 0x6c2c784a1090e 0x754123853109aa 0x93c29a81fb038a 0xba4003855f02ca)) (q (w 0x6ac16280d100ce 0x19b445b86790c4e 0x1ff424b86730d52 0x1f640b2805503ee) (w 0x19a039c007001e 0x6f426580cf0a2a 0x9dc06984150602 0x1cc14983690536)))) (q (q (q (w 0x19bc42c805503ee 0x59424b86730d52 0x1c1ed800f0fb2 0xdc04f808a80ab) (w 0x154253822300d6 0x3c01380010f96 0x4405581650916 0x4600780a3000e)) (q (w 0x10da013c35d0065 0xce00d800d0262 0xe201bca170021 0x774027834b15ae) (w 0x300c26a40398ffa 0x8f42a1802309ae 0x207445b88f3053e 0x18743108129024a))) (q (q (w 0x9741758ac10b5a 0xe43a2804f839a 0x1f9400882ef06ba 0x4401b8091006e) (w 0xde00780008023 0x46008800f00f2 0x9840e28757005d 0x46c4ba881f049e)) (q (w 0x89c0b280558e8a 0x7540174067800e 0x1b9c00d80cf0492 0x218427681b5011e) (w 0xb6c14c855104f2 0x1c0b282d3044e 0xdc008806701a6 0xbc0b98054805f))))) (q (q (q (q (w 0x4409b8165044e 0x1c01b800f0fb2 0x26dc08c87fc805f 0x1f941ae811b009e) (w 0xbbc023874504ba 0x44017800f0fb2 0x5c338402f806e 0xbac12c8255122e)) (q (w 0xbbc3a2811b0102 0x1f2c3ff800f0fb2 0x4601b8011005e 0x1bb200bc0350535) (w 0x44003800f119e 0x1c0078016805f 0xf1418085a8802f 0x5c2be84c7099a))) (q (q (w 0x98c05986f907b6 0x156c0b28219042a 0x1c2b18047007e 0x225c51b86f8802f) (w 0x225c00b825d05f2 0x5e003802f0022 0x1cda017c04f0dd5 0x8640264035809e)) (q (w 0x12ca026c0070022 0x4e202ac0a9001e 0x13402a8067808e 0x13600880170152) (w 0x2a402680670fa5 0x1360088013001e 0x10e00380430021 0x1f202ac08105cd)))) (q (q (q (w 0x5c02680430566 0xf6c076805a802f 0x4c02680170f8e 0x1c14a40118022) (w 0x10e0038298802f 0x3da026c0070535 0x1c082406b800e 0x1e6003810c80e7)) (q (w 0xb6a03ec00704ed 0x1c16c408b800e 0x2460038874811f 0x34204fc007062d) (w 0x1c10540a1800e 0x2ae003841a8153 0x1372058c0070d59 0x1c17b40b3800e))) (q (q (w 0x2de00384e8816b 0x153205dc0070a79 0x1c25a40bd800e 0x31600381d28187) (w 0xa063c0070459 0x1c1564003800e 0x34600381008193 0x3ea069c0070211)) (q (w 0x1c10c40d7800e 0x386003816481bb 0x6da072c0070499 0x1c00440e9800e) (w 0x3b600381b28013 0xb72077c00705c5 0x1c02840f1800e 0x1e003807080a3))))))) (q (q (q (q (q (q (w 0x1f2a038c5570005 0x1442062c6f9018a 0x163451840f380ce 0x43ec40d981b2) (w 0x29605287ee81eb 0x3d207bc0010fc9 0x1cc0e040f9808e 0x12042c9803b016a)) (q (w 0x294070870901ca 0x2d601b87e50022 0x44070c45d0149 0x3d40b980cc81f7) (w 0x2d407d8137001e 0x3c07a8047006e 0xadc052405b80b6 0x52407840b58dfe))) (q (q (w 0xec01880b30382 0x2d426784810b26 0x1043fe40318022 0x4405a80370062) (w 0x3e400780a301ee 0x16d448c4031801e 0xe40e684be8077 0x16c01880370f96)) (q (w 0x33635089188073 0x16c01c80f180ea 0xde01880370e8a 0xc402d80770ff9) (w 0x76a01cc00f0002 0x196c03a80691032 0x33430e816301b2 0x1d141fb81231232)))) (q (q (q (w 0x1f943a28039099e 0xc402d80370002 0x1bb2018c00f01ea 0xe601880378192) (w 0xc400980770fd1 0x4401c86ff00b6 0x187201cc0110e76 0x97417585af0016)) (q (w 0x120400987030017 0xe42ad800300b6 0x33439f40698062 0x4c01289d70016) (w 0x9624081fd0b2a 0x1cdc0e6811b137d 0x1f1a03bc7bf0b12 0x39c24080130016))) (q (q (w 0x2e02d80310072 0x9744d4895f06f9 0x1cfa066c075026e 0x3340e681e3147e) (w 0x158c00980770016 0x39c012825d026e 0x16c018803900d2 0x26c062400b801e)) (q (w 0x155c0018a870e06 0x44022803f0b2a 0xc42b1801300b6 0xec39d40038016) (w 0x1cd2007c7e9039a 0x73401d873912d6 0x1f1c078873e8023 0x2a1c001800b0022))))) (q (q (q (q (w 0x16c01c85950aae 0x3ca001c0310026 0x3940a8400b8002 0x962f280c28023) (w 0x92018c2210151 0x1434085a5095e 0x3ac06d8061101e 0x2ac40df88ef0cde)) (q (w 0x132002c30707ba 0xe600d802581d2 0x6e00d80790049 0x6a012c0d70071) (w 0x2c8402b401b817a 0xc3428b86808073 0x16e037870880af 0x18600184570fed))) (q (q (w 0x1c22034c1c101c5 0x182037c0dd01ca 0x18600187f700b2 0x1de072808900dd) (w 0x2ec13588bd02a5 0x21402c86fd01a6 0x2fa02cc0770036 0x185c05a80590a92)) (q (w 0xb1422a85670d82 0x14405940598e2e 0x1c2af849b0aaa 0x16401f87090802) (w 0xc26784a900ee 0x6841248afa800f 0x281407680cf014e 0x2ec026805300fa)))) (q (q (q (w 0x25c07284610036 0xf9405680c08037 0x23c1248a19070e 0x62c09a801b0142) (w 0x1f2c04b81570022 0x24420e80b5002a 0x1c18a8745081a 0x16c22a80e508c2)) (q (w 0x460008007800e 0x90c2c780290935 0x62c12481fb0156 0x3bc07480a10116) (w 0x25c2af80e50382 0xfac252836e802b 0x1ac039818b001a 0x54013815301a2))) (q (q (w 0x394063808d012e 0x24012400d8006 0x26072808b016e 0xce433780570f15) (w 0x2504198849701d6 0xf6c183880d1276 0x260688008802b 0x29400dc593010d)) (q (w 0x1f2c0048727002a 0xc3ff8061001a 0x28c00580470022 0x2003c00701ea) (w 0x159c360862700da 0x1fc3e5400d800e 0x1554052826b145a 0x133c254840108aa)))))) (q (q (q (q (q (w 0x343f2855f000e 0xf431940118006 0x27409e8177070a 0x176c238846b0096) (w 0x18545bb880f0ba6 0x9cc15d82bd0c1e 0x95401840158236 0x294c17382eb002a)) (q (w 0x4f451082de802b 0x21944ad83af0096 0x207445b880f0b9e 0x187430f86210c4a) (w 0x46c11b80a5002a 0x128c17784cf0e8a 0x3d43f287ff026e 0x44006800700c2))) (q (q (w 0xe454b8384802b 0x175442c880f0b8a 0xc1c48b86790cde 0x2bcc32180b8804b) (w 0x9618384a3004a 0x92c39380a10ba1 0x168c4b1859308ba 0x543e58025014a)) (q (w 0xbbc3f2801101ea 0x343ff800700c2 0x561c487448023 0xb400680070022) (w 0x34008841d0a22 0x3602c8000800f 0x4600c81a508f5 0x3600083150019)))) (q (q (q (w 0x7c0004025815e 0x17200fc00d004a 0xd041b080c30fe6 0x150c2a28b1b0056) (w 0x2ed42f286350546 0x35429b87630b3a 0x4f40a08a1d1402 0xbbc0038123003e)) (q (w 0x1b042ea86170c4e 0x1ad440c86b7101e 0xc00680250ad2 0x10045b08a18801b) (w 0x24384401f8fca 0x1c9c00280208013 0x7c2c483070012 0x1f2c3fb82ef07b6))) (q (q (w 0x1f9400387fd00f6 0x16001800d0e12 0x1ff400280410149 0x1600687e5000e) (w 0x35c00b81ed0085 0x2cf416884e50aa2 0x582004c2410696 0x1f9404580090a56)) (q (w 0x2600680070ffa 0xa042388a510cf1 0x2504107889e802f 0x95405482bd002e) (w 0x7cc175822100ca 0xc1c08d80550102 0x243e5874507b6 0x143fb87ff05de))))) (q (q (q (q (w 0x34230858902be 0x260708003000e 0x18c2c48a530e89 0x2439387e5000e) (w 0x32a00bc005001a 0x19e406f80d50baa 0x9542fd8917041a 0xb9c17582cf0592)) (q (w 0x2ed200fc11b07b6 0x28041c8815b01aa 0x20742e7895b027a 0x46c00f861d0c42) (w 0xbbc22a80a50e8a 0x2439380070ffe 0x3400280170f96 0x24ec38980a4803f))) (q (q (w 0x7c2c48173060e 0x1ff43fb80170f96 0x240028137000e 0x2862002c003001a) (w 0x55c230818b1266 0x1c3fe8241012e 0x1c24069806f0916 0x8c4214009801a)) (q (w 0x21342a0888f174a 0x20ac21281590616 0x2394354817905ea 0x19cc2ee880f1032) (w 0x19e4337866d0ce2 0x11bc581832f0132 0x1ffc3a283db0256 0x118439387f705de)))) (q (q (q (w 0x3400280090f96 0x2c2c440098006 0x10740038009002f 0x1400a8005001a) (w 0x114c0084009801a 0x462248241012e 0x4400ec01d0f95 0x107400387fd0e12)) (q (w 0x3400487ef000a 0x61c3f740118006 0x3400881370012 0x1fbc002841d003a) (w 0x5c001800d0012 0x34002841d000e 0x1406e86ec800b 0x2c2003c233000b))) (q (q (w 0x260018005002a 0x1bea006c01304a5 0x15c2008c0f500e2 0x4c2ab859504a6) (w 0x1200ac0050006 0x342bb4017942e 0xc37c87cb0192 0x157c031800d800a)) (q (w 0x1ff40038744803b 0x2a3200fc00504ba 0x10ac04f87af0602 0x13ac2a185450a9e) (w 0x7140e586c7024e 0x26dc40e8819101e 0x11bc175861d0c3e 0x1d1400284cf0256)))))))) (q (q (q (q (q (w 0x7c2ae83470a56 0x1fdc12e8a190752 0xfc0228003000a 0x1c375401f806e) (w 0x7c38480130e06 0x74002803f04ba 0x1f2c2ab800c803b 0x2c2006c017003a)) (q (w 0x7600280030106 0x1cfa004c0170011 0xe240048013003a 0xc002800d0162) (w 0x162417780348013 0x76002800d0002 0x162400e80070e6d 0x1412e800d0002))) (q (q (w 0x1c0088455000f 0x1fbc009800e800f 0x1400b80070012 0xec39b400988aa) (w 0x240008589039a 0x1ff2003c005000e 0x6845b083bf0556 0x5c3f284010abe)) (q (w 0x28a40024009800a 0x2d41828008801b 0x94c3714009800e 0xd7400480118026) (w 0x260028003000e 0x5c3f780950161 0x1f6a00bc003000a 0x1400180b110a2)))) (q (q (q (w 0x25ac00687e8803b 0x4c129801d000a 0x1c1ae8009002e 0x292004c003000a) (w 0x5e00280030162 0xd74004801101e9 0x260018005000e 0x52008c0f508aa)) (q (w 0x44004800706ba 0xca004c40d000f 0xc6c02f8069032e 0x40c689370abe) (w 0x7741a58ad70032 0x12404940118012 0x2484291846714aa 0x219400886e702e2))) (q (q (w 0x188c312834b0d52 0x1eec02782eb0ffa 0x9743f287cb0e12 0x1d1400480050002) (w 0x1fbc00b80090002 0x1c02380090002 0x400687ee8023 0xc00d80090022)) (q (w 0x1c004800a8003 0x2601b80018002 0x4c058802f0e05 0x2e0018005083a) (w 0x4c005800f0dfd 0x241778001000a 0x287c2998a468017 0x203c45b891d1216))))) (q (w 0x7a42f785ed0bea 0x1fa412e8075039a 0x1c00287e70dfe 0x2c009800d0006) (w 0x21a002c0010012 0xc00080050b2a 0x3800100ce 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h108 h110 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4157,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,(R u121 Z2093 121),Z3525⟩,⟨Z175,Z1305,(R u127 Z2414 127),Z3776⟩,⟨Z497,Z1712,(R Z2694 u120 120),Z3932⟩,⟨Z816,(R u37 Z1880 37),(R u126 (R u110 Z3204 110) 126),Z4026⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1078 21),Z2188,Z3616⟩,⟨Z284,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2488,Z3825⟩,⟨Z521,Z1754,(R Z2802 u120 120),Z3953⟩,⟨Z896,(R u110 (R u101 Z1936 101) 110),Z3322,Z4081⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1158 85),(R u37 Z2290 37),Z3656⟩,⟨Z402,(R u85 Z1475 85),Z2580,Z3864⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1788,(R u57 Z2926 57),(R Z3975 u79 79)⟩,⟨Z930,(R u101 Z1996 101),Z3388,Z4104⟩⟩,⟨⟨Z148,(R u56 (R u32 Z1202 32) 56),(R u126 (R u110 Z2374 110) 126),Z3722⟩,⟨Z471,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2641,Z3909⟩,⟨Z676,Z1822,(R u121 Z3039 121),Z4000⟩,⟨Z989,(R u56 Z2031 56),Z3489,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1046 21),(R u121 Z2106 121),Z3569⟩,⟨Z180,(R (R Z1314 u28 28) u58 58),(R Z2430 u79 79),Z3784⟩,⟨Z501,Z1727,(R u37 (R u21 Z2716 21) 37),Z3937⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1890 101),(R u127 (R Z3259 u125 125) 127),Z4036⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),Z3620⟩,⟨Z300,Z1434,Z2537,Z3829⟩,⟨(R u27 Z529 27),Z1761,(R Z2832 u63 63),(R Z3961 u79 79)⟩,⟨Z901,Z1958,Z3328,Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1169 85),(R u110 Z2356 110),Z3665⟩,⟨(R u1 Z408 1),(R u32 Z1503 32),(R Z2591 u122 122),Z3881⟩,⟨Z597,Z1798,(R u121 Z2936 121),Z3982⟩,⟨Z943,Z2009,Z3417,Z4108⟩⟩,⟨⟨Z155,(R (R Z1232 u96 96) u120 120),Z2383,Z3756⟩,⟨Z475,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2645,Z3918⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4004⟩,⟨(R (R Z1014 u28 28) u52 52),Z2048,Z3500,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3575⟩,⟨Z184,Z1326,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3791⟩,⟨Z512,Z1734,(R u101 (R u85 Z2742 85) 101),Z3943⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u127 (R u126 Z3291 126) 127),Z4040⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R Z2217 u108 108),Z3639⟩,⟨Z372,(R (R Z1441 u91 91) u96 96),Z2551,Z3835⟩,⟨Z547,Z1771,(R Z2855 u120 120),(R Z3967 u79 79)⟩,⟨Z908,(R u37 Z1969 37),Z3337,Z4089⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),(R u126 (R u110 Z2365 110) 126),Z3707⟩,⟨(R u65 Z446 65),(R Z1525 u62 62),Z2613,Z3898⟩,⟨(R Z614 u108 108),Z1808,(R u121 Z2943 121),Z3992⟩,⟨(R u27 Z956 27),(R u56 Z2019 56),Z3436,Z4116⟩⟩,⟨⟨Z159,(R u57 Z1245 57),Z2391,Z3760⟩,⟨Z480,(R u37 (R u1 Z1666 1) 37),Z2677,Z3922⟩,⟨(R u110 Z710 110),Z1867,(R (R Z3099 u108 108) u122 122),Z4012⟩,⟨Z1026,(R Z2058 u120 120),Z3510,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1069 85),(R u110 Z2161 110),Z3602⟩,⟨Z190,(R Z1339 u122 122),(R u110 Z2465 110),Z3817⟩,⟨Z517,Z1750,(R u56 Z2766 56),Z3949⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1931 u46 46),Z3317,Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R Z2221 u108 108),Z3651⟩,⟨Z388,Z1447,(R (R Z2565 u52 52) u58 58),Z3860⟩,⟨Z567,Z1775,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3971 u79 79)⟩,⟨Z924,(R u101 Z1986 101),Z3351,Z4093⟩⟩,⟨⟨(R u65 Z129 65),(R u56 (R u32 Z1197 32) 56),(R u126 (R u110 Z2369 110) 126),Z3715⟩,⟨Z463,(R u126 Z1544 126),(R (R Z2619 u52 52) u59 59),Z3905⟩,⟨Z621,Z1814,(R u121 Z3027 121),Z3996⟩,⟨Z972,Z2026,Z3458,Z4121⟩⟩,⟨⟨Z164,(R u121 Z1271 121),(R Z2408 u63 63),Z3764⟩,⟨Z489,(R u101 (R u65 Z1692 65) 101),Z2687,Z3928⟩,⟨(R (R Z747 u16 16) u31 31),(R u37 Z1873 37),(R (R Z3104 u108 108) u122 122),Z4022⟩,⟨Z1033,(R u57 Z2070 57),Z3519,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1040,(R u121 Z2096 121),Z3563⟩,⟨Z176,(R (R Z1310 u28 28) u58 58),(R u127 Z2416 127),Z3780⟩,⟨Z498,Z1723,(R Z2695 u120 120),Z3933⟩,⟨Z818,(R u37 Z1885 37),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4027⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),Z3617⟩,⟨Z287,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u57 Z2490 57),Z3826⟩,⟨(R u27 Z522 27),Z1757,Z2806,Z3954⟩,⟨Z897,(R u101 Z1937 101),Z3323,Z4082⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u37 Z2291 37),Z3658⟩,⟨Z404,(R u85 Z1484 85),Z2583,Z3866⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1791,(R u57 Z2927 57),(R Z3976 u79 79)⟩,⟨Z932,(R u101 Z1998 101),Z3395,Z4105⟩⟩,⟨⟨Z149,Z1214,(R u126 (R u110 Z2375 110) 126),Z3724⟩,⟨Z472,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2642,Z3911⟩,⟨Z677,Z1825,Z3052,Z4001⟩,⟨Z992,Z2042,Z3491,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),Z2112,Z3570⟩,⟨Z181,Z1315,Z2435,Z3786⟩,⟨Z502,Z1728,(R u37 (R u21 Z2719 21) 37),(R Z3940 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1894 101),(R u127 (R Z3260 u125 125) 127),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1104 85),(R Z2196 u59 59),Z3632⟩,⟨(R Z324 u5 5),Z1435,Z2541,Z3830⟩,⟨(R u27 Z531 27),Z1763,(R u127 Z2849 127),(R Z3962 u79 79)⟩,⟨Z903,(R u37 Z1959 37),Z3331,Z4086⟩⟩,⟨⟨Z113,(R u85 Z1170 85),(R u126 (R u110 Z2358 110) 126),Z3668⟩,⟨(R u1 Z414 1),(R u32 Z1511 32),(R Z2592 u122 122),Z3895⟩,⟨Z603,Z1799,(R u121 Z2937 121),Z3983⟩,⟨(R u27 Z944 27),Z2011,Z3432,Z4111⟩⟩,⟨⟨Z156,Z1235,Z2386,Z3757⟩,⟨Z477,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2646,(R Z3919 u79 79)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4007⟩,⟨(R (R Z1015 u28 28) u52 52),Z2050,Z3505,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),Z3577⟩,⟨Z185,(R Z1336 u122 122),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3792⟩,⟨Z513,Z1735,(R u101 (R u85 Z2745 85) 101),Z3944⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u127 (R u126 Z3293 126) 127),Z4041⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1109 85),(R Z2218 u108 108),Z3641⟩,⟨(R Z377 u16 16),(R (R Z1442 u91 91) u96 96),Z2560,Z3854⟩,⟨(R (R Z559 u79 79) u91 91),Z1772,(R u56 Z2862 56),(R Z3968 u79 79)⟩,⟨Z920,(R u37 Z1970 37),Z3339,Z4090⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1189 56),(R u110 Z2366 110),Z3708⟩,⟨Z459,Z1532,(R (R Z2615 u52 52) u59 59),Z3899⟩,⟨(R Z615 u108 108),Z1809,(R u121 Z2944 121),Z3993⟩,⟨Z959,Z2022,Z3437,Z4117⟩⟩,⟨⟨Z160,(R u57 (R u27 Z1248 27) 57),Z2395,Z3761⟩,⟨Z484,(R u37 (R u1 Z1672 1) 37),Z2681,Z3923⟩,⟨(R u110 Z715 110),(R Z1868 u108 108),(R Z3100 u122 122),Z4017⟩,⟨Z1029,(R Z2061 u120 120),Z3512,Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1073 85),(R (R Z2167 u108 108) u122 122),Z3613⟩,⟨Z261,(R Z1340 u122 122),(R u110 Z2476 110),Z3820⟩,⟨(R u27 Z518 27),Z1751,(R Z2778 u62 62),Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),Z3318,Z4047⟩⟩,⟨⟨Z88,(R u21 Z1133 21),Z2222,Z3652⟩,⟨Z399,(R u21 Z1452 21),(R Z2566 u58 58),Z3861⟩,⟨(R (R Z586 u16 16) u28 28),Z1782,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3972 u79 79)⟩,⟨Z925,(R u101 Z1987 101),Z3352,Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),(R u110 Z2370 110),Z3716⟩,⟨Z466,(R u126 Z1545 126),Z2625,Z3906⟩,⟨Z622,Z1817,(R u121 Z3028 121),Z3997⟩,⟨Z981,(R u56 Z2028 56),Z3465,Z4124⟩⟩,⟨⟨Z167,(R u121 Z1280 121),Z2409,Z3773⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),Z2688,Z3929⟩,⟨(R (R Z748 u16 16) u31 31),(R u37 Z1875 37),(R u126 (R u110 Z3198 110) 126),Z4023⟩,⟨Z1036,(R u57 Z2074 57),Z3521,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1041,(R u121 Z2100 121),Z3564⟩,⟨Z177,(R (R Z1311 u28 28) u58 58),(R u127 Z2420 127),Z3782⟩,⟨Z499,Z1724,(R Z2696 u120 120),Z3934⟩,⟨Z821,(R u37 (R Z1888 u5 5) 37),(R u127 Z3257 127),Z4028⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R (R Z2193 u44 44) u59 59),Z3618⟩,⟨Z288,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2511,Z3827⟩,⟨(R u27 Z524 27),Z1758,(R u56 Z2812 56),Z3955⟩,⟨Z898,(R u110 (R u101 Z1939 101) 110),Z3325,Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),(R u110 (R u101 Z2304 101) 110),Z3661⟩,⟨Z405,Z1500,(R Z2588 u122 122),Z3868⟩,⟨Z592,Z1796,(R u57 Z2928 57),(R Z3978 u79 79)⟩,⟨Z936,(R u101 Z1999 101),Z3399,Z4106⟩⟩,⟨⟨Z150,Z1220,(R u110 Z2377 110),Z3752⟩,⟨Z473,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2643,Z3912⟩,⟨Z688,(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4002⟩,⟨(R (R Z1011 u28 28) u52 52),Z2044,Z3495,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1060 85),Z2117,Z3572⟩,⟨Z182,Z1316,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3787⟩,⟨Z505,Z1729,(R u37 (R u21 Z2720 21) 37),Z3941⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u127 (R Z3261 u125 125) 127),Z4038⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1105 85),Z2207,Z3633⟩,⟨Z336,Z1436,Z2547,Z3832⟩,⟨(R u27 Z532 27),Z1765,(R u127 Z2850 127),(R Z3963 u79 79)⟩,⟨Z904,(R u37 Z1960 37),Z3333,Z4087⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R u110 Z2359 110),Z3670⟩,⟨(R u1 Z417 1),(R u32 Z1512 32),(R Z2593 u122 122),Z3896⟩,⟨Z612,Z1800,(R u121 Z2938 121),Z3984⟩,⟨(R u27 Z945 27),Z2016,Z3433,Z4114⟩⟩,⟨⟨Z157,(R u57 (R u27 Z1239 27) 57),Z2387,Z3758⟩,⟨Z478,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2675,Z3920⟩,⟨(R (R Z695 u16 16) u46 46),(R Z1865 u108 108),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4008⟩,⟨Z1017,Z2052,Z3508,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3578⟩,⟨Z186,(R Z1337 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3813⟩,⟨(R u27 Z515 27),Z1737,Z2753,Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),(R u127 Z3296 127),Z4042⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R Z2219 u108 108),Z3644⟩,⟨(R Z378 u16 16),(R (R Z1443 u91 91) u96 96),(R (R Z2562 u52 52) u58 58),Z3858⟩,⟨(R (R Z564 u79 79) u91 91),Z1773,(R u56 Z2863 56),(R Z3969 u79 79)⟩,⟨Z922,(R u37 Z1972 37),Z3341,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1191 32) 56),(R u126 (R u110 Z2367 110) 126),Z3712⟩,⟨Z460,(R u126 Z1533 126),(R (R Z2616 u52 52) u59 59),Z3900⟩,⟨(R Z616 u108 108),Z1811,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3994⟩,⟨Z968,(R u56 Z2023 56),Z3439,Z4118⟩⟩,⟨⟨Z161,(R u57 (R u27 Z1251 27) 57),Z2400,Z3762⟩,⟨Z486,(R u37 (R u1 Z1677 1) 37),Z2682,Z3926⟩,⟨Z742,(R Z1869 u108 108),(R (R Z3101 u108 108) u122 122),Z4020⟩,⟨Z1030,Z2064,Z3514,Z4143⟩⟩⟩,⟨⟨⟨Z35,(R u85 (R Z1075 u69 69) 85),Z2170,Z3614⟩,⟨Z262,(R u27 Z1355 27),(R u110 Z2477 110),Z3823⟩,⟨Z519,Z1752,(R u126 Z2796 126),Z3951⟩,⟨Z883,(R u110 (R u101 Z1933 101) 110),Z3319,Z4079⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1142 21),Z2276,Z3653⟩,⟨Z400,(R u21 Z1455 21),(R (R Z2567 u52 52) u58 58),Z3862⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1785,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3973 u79 79)⟩,⟨Z927,(R u101 Z1988 101),Z3357,Z4098⟩⟩,⟨⟨Z139,(R u56 (R u32 Z1200 32) 56),(R u126 (R u110 Z2371 110) 126),Z3718⟩,⟨Z469,(R u126 Z1546 126),Z2626,Z3907⟩,⟨(R Z643 u5 5),Z1818,(R u127 (R u121 Z3036 121) 127),Z3998⟩,⟨(R Z983 u91 91),Z2029,Z3467,Z4125⟩⟩,⟨⟨Z172,(R Z1282 u91 91),(R u127 Z2411 127),Z3774⟩,⟨Z495,(R u101 (R u65 Z1703 65) 101),Z2689,Z3930⟩,⟨(R (R Z749 u16 16) u31 31),(R u37 Z1876 37),(R u126 Z3199 126),Z4024⟩,⟨Z1037,(R u57 Z2076 57),Z3522,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1044 21),(R u121 Z2102 121),Z3568⟩,⟨Z178,(R (R Z1312 u28 28) u58 58),(R u127 Z2425 127),Z3783⟩,⟨Z500,Z1726,(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1889 101),(R u127 (R Z3258 u125 125) 127),Z4031⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),Z3619⟩,⟨(R Z298 u69 69),(R (R (R u27 Z1367 27) u31 31) u59 59),(R u121 Z2516 121),Z3828⟩,⟨(R u27 Z528 27),Z1760,(R u56 Z2813 56),Z3958⟩,⟨Z899,(R u110 (R u101 Z1940 101) 110),Z3327,Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1168 85),(R u110 (R u101 Z2307 101) 110),Z3663⟩,⟨Z406,(R u32 Z1501 32),(R Z2589 u122 122),Z3875⟩,⟨Z594,Z1797,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3981⟩,⟨(R u27 Z941 27),(R u101 Z2000 101),Z3415,Z4107⟩⟩,⟨⟨Z151,(R (R Z1230 u96 96) u120 120),Z2382,Z3753⟩,⟨Z474,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2644,Z3915⟩,⟨(R Z692 u16 16),(R (R Z1842 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4003⟩,⟨(R (R Z1013 u28 28) u52 52),Z2046,Z3496,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1061 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3574⟩,⟨Z183,Z1317,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3789⟩,⟨Z507,Z1732,(R u101 (R u85 Z2736 85) 101),Z3942⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u127 (R Z3263 u125 125) 127),Z4039⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),Z2214,Z3635⟩,⟨(R (R Z352 u69 69) u79 79),Z1440,Z2548,Z3833⟩,⟨Z542,Z1770,(R u127 Z2852 127),(R Z3964 u79 79)⟩,⟨Z906,(R u37 Z1961 37),Z3335,Z4088⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u126 (R u110 Z2361 110) 126),Z3672⟩,⟨(R u65 Z434 65),(R u32 Z1514 32),Z2594,(R Z3897 u79 79)⟩,⟨(R Z613 u108 108),Z1801,(R u121 Z2942 121),Z3991⟩,⟨(R u27 Z954 27),(R u56 Z2017 56),Z3434,Z4115⟩⟩,⟨⟨Z158,(R u57 Z1242 57),Z2389,Z3759⟩,⟨Z479,Z1659,Z2676,Z3921⟩,⟨(R (R Z697 u16 16) u46 46),(R Z1866 u108 108),Z3096,Z4011⟩,⟨Z1019,Z2055,Z3509,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1068 85),(R u110 Z2148 110),Z3579⟩,⟨Z187,(R Z1338 u122 122),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3816⟩,⟨Z516,Z1749,(R u56 Z2765 56),Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u126 Z3302 126),Z4043⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R Z2220 u108 108),Z3645⟩,⟨(R Z379 u16 16),(R (R Z1445 u91 91) u96 96),(R (R Z2563 u52 52) u58 58),Z3859⟩,⟨Z565,Z1774,(R u56 Z2869 56),(R Z3970 u79 79)⟩,⟨Z923,(R u101 Z1985 101),Z3345,Z4092⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1193 32),(R u110 Z2368 110),Z3713⟩,⟨Z462,(R u126 Z1536 126),(R (R Z2618 u52 52) u59 59),Z3901⟩,⟨(R Z617 u108 108),Z1813,(R u127 (R u121 Z3026 121) 127),Z3995⟩,⟨Z969,(R u56 Z2025 56),Z3447,Z4119⟩⟩,⟨⟨Z162,(R u121 Z1268 121),(R Z2406 u63 63),Z3763⟩,⟨Z488,(R u37 (R u1 Z1678 1) 37),Z2683,Z3927⟩,⟨(R (R Z745 u16 16) u31 31),(R Z1870 u108 108),(R (R Z3102 u108 108) u122 122),Z4021⟩,⟨Z1031,(R u57 Z2067 57),Z3515,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1077 21),Z2181,Z3615⟩,⟨(R Z270 u5 5),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2486 u108 108),Z3824⟩,⟨(R u27 Z520 27),Z1753,(R u126 Z2797 126),Z3952⟩,⟨Z894,(R u101 Z1934 101),Z3321,Z4080⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1156 85),(R u37 Z2287 37),Z3654⟩,⟨Z401,(R u21 Z1456 21),Z2579,Z3863⟩,⟨(R (R Z589 u28 28) u44 44),Z1787,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3974 u79 79)⟩,⟨Z929,(R u101 Z1995 101),Z3378,Z4103⟩⟩,⟨⟨Z141,(R u56 Z1201 56),(R u126 (R u110 Z2372 110) 126),Z3721⟩,⟨Z470,(R Z1547 u96 96),Z2630,Z3908⟩,⟨Z671,Z1819,(R u127 (R u121 Z3037 121) 127),Z3999⟩,⟨(R Z988 u91 91),(R u56 Z2030 56),Z3488,Z4126⟩⟩,⟨⟨Z174,Z1288,Z2413,Z3775⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),Z2693,Z3931⟩,⟨Z814,(R u37 Z1879 37),(R u126 (R u110 Z3200 110) 126),Z4025⟩,⟨Z1038,(R u57 Z2080 57),Z3524,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
