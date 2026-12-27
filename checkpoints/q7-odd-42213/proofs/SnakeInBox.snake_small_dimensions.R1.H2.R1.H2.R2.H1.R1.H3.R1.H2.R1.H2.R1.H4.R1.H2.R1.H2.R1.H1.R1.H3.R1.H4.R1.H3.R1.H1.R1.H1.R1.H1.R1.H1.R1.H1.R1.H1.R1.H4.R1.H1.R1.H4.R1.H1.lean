import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302295652) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 1794139) (lf 3424537)) (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 20804157478) (lf 1585320401457348688) (lf 3342667)) (node (lf 117108525670533) (lf 963883583311200390) (lf 1941739) (lf 3187075)) (node (lf 1288081172555055118) (lf 14966972559) (lf 140754200477928) (lf 1925276))) (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 53332555817045) (lf 3227943)) (node (lf 112710479093893) (lf 16845856923) (lf 6913040483) (lf 3539287)) (node (lf 5838659603) (lf 876635) (lf 8523735087) (lf 83572547584016)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 2089087) (lf 1925150))) (node (node (node (lf 13221666949) (lf 1925192) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 1008927827197264028) (lf 3408183)) (node (lf 7674638256168252850316) (lf 55531042054213) (lf 1062977070777794724) (lf 3391845)) (node (lf 153933305790472) (lf 6241755205) (lf 1007715) (lf 139647641436176)) (node (lf 2751782919) (lf 14430134419) (lf 17249059064) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 97318457409680) (lf 69825364418591) (lf 3342661)) (node (lf 46730922074117) (lf 1630279) (lf 9076843046387410583718) (lf 3441009)) (node (lf 120407060603027) (lf 5436465167) (lf 1728691) (lf 15771828248)) (node (lf 1333091880732508196) (lf 120960574849172) (lf 3482023) (lf 11274879016)))) (node (node (node (node (lf 548883) (lf 16644472952) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 8255168603) (lf 3277083)) (node (node (lf 92918464454791) (lf 17047576702) (lf 92918464454791) (lf 92918464454791)) (lf 170427658059798) (lf 193520556818512) (lf 3277139)) (node (lf 7822230220957683957892) (lf 44535120453641) (lf 1941613) (lf 3416479)) (node (lf 123705863938193) (lf 53331750412361) (lf 140754200363192) (lf 1335326))) (node (node (node (lf 2483200005) (lf 1597547) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 6510321749) (lf 3408169)) (node (lf 25840603750407) (lf 565315) (lf 1876069) (lf 3293535)) (node (lf 118207768879251) (lf 1794253) (lf 140203773452495) (lf 92368640737296)) (node (lf 1315106069256880132) (lf 114912791199888) (lf 210015244632158) (lf 11275624488))) (node (node (node (lf 1006706695) (lf 123159530176596) (lf 1006706695) (lf 1006706695)) (lf 3288719401) (lf 53332690034719) (lf 3522871)) (node (lf 1543675923) (lf 46734412128261) (lf 1612349146651181094) (lf 3539301)) (node (lf 101715631349911) (lf 14832771277) (lf 811059) (lf 10939990040)) (node (lf 6912598055) (lf 1531274456545771588) (lf 3187075) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 12148170899) (lf 105785658228184424664121374) (lf 3293511)) (node (lf 99516071190675) (lf 56630687899719) (lf 128108608659625) (lf 3539313)) (node (lf 88521223397517) (lf 7449862223) (lf 16712130775) (lf 1335452)) (node (lf 101716168335525) (lf 1540282755446358038) (lf 3383707) (lf 125355600674856)))) (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 14832853147) (lf 3490079)) (node (lf 92919001325701) (lf 136901614182553) (lf 141302345474257) (lf 3473749)) (node (lf 47830433718291) (lf 1477220814650114056) (lf 7315693645) (lf 3539325)) (node (lf 303139) (lf 53331750395977) (lf 8523833435) (lf 1597470))) (node (node (node (lf 9463472261) (lf 17046683715) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 123709890978005) (lf 3522857)) (node (lf 113811198713999) (lf 1614019) (lf 1603336999258325028) (lf 3408225)) (node (lf 117657945956486) (lf 1925327) (lf 1144045712696787118) (lf 9664266256)) (node (lf 125905424130181) (lf 5704933395) (lf 141304358887647) (lf 1335363))) (node (node (node (lf 2617434119) (lf 15772319828) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 69825498701903) (lf 3440961)) (node (lf 10403094675) (lf 97926681115943859833552900) (lf 128108608643271) (lf 3457383)) (node (lf 720660063086346376) (lf 13758931085) (lf 2023651) (lf 13087473688)) (node (lf 127004935774343) (lf 121510330785989) (lf 3260675) (lf 1925283))) (node (node (node (lf 40133852209159) (lf 126459138850916) (lf 40133852209159) (lf 40133852209159)) (lf 99517816152213) (lf 123710025162959) (lf 3424585)) (node (lf 117110136283283) (lf 56630687883271) (lf 128108541542568) (lf 3252619)) (node (lf 720662262378037388) (lf 14027448519) (lf 2039929) (lf 1597596)) (node (lf 101716705222821) (lf 118211661586583) (lf 3211535) (lf 136350717116456)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 14698569883) (lf 3227941)) (node (lf 1155085) (lf 12819325107) (lf 1153045214564941984) (lf 3408215)) (node (lf 1677910023) (lf 745549) (lf 8523735143) (lf 3441023)) (node (lf 1351843) (lf 6510223433) (lf 1007725) (lf 15033171998))) (node (node (node (lf 10000375941) (lf 15033172040) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 123709890928797) (lf 3260715)) (node (lf 44533509398537) (lf 1613893) (lf 1062977070778040516) (lf 3514795)) (node (lf 1261021641035644936) (lf 1679437) (lf 202317522370608) (lf 125353990062096)) (node (lf 8412490009117514285188) (lf 14430150867) (lf 9445881521099197104318) (lf 14227767331))) (node (node (node (lf 9597689991) (lf 125358687682646) (lf 9597689991) (lf 9597689991)) (lf 401425) (lf 52232909938719) (lf 3547567)) (node (lf 12013756563) (lf 125908377182341) (lf 131407143297191) (lf 3285391)) (node (lf 828750302635262088) (lf 1695823) (lf 2056403) (lf 123155503644696)) (node (lf 1384489) (lf 120960574963908) (lf 3350935) (lf 17046986878))) (node (node (node (lf 40134925950981) (lf 139653278580836) (lf 40134925950981) (lf 40134925950981)) (lf 828761849185206420) (lf 140202699579599) (lf 3162443)) (node (lf 99516071190661) (lf 127008023109831) (lf 893035) (lf 3449251)) (node (lf 990878240020267148) (lf 14966972615) (lf 3080313) (lf 15033663584)) (node (lf 128104447385737) (lf 1108007568553951382) (lf 3293461) (lf 1474632))))) (node (node (node (node (node (lf 548869) (lf 15436513382) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 6376104027) (lf 3473689)) (node (node (lf 79790579942186610048679940) (lf 16643981419) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 20804157462) (lf 1585320401457348688) (lf 3359055)) (node (lf 117110136348821) (lf 1035941177349128326) (lf 1958123) (lf 3219847)) (node (lf 1288081172555022350) (lf 16040714383) (lf 1153058410315186360) (lf 16644276344))) (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 6510321755) (lf 3309863)) (node (lf 918828891648401540) (lf 12819316910) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 2080563207) (lf 12175328519692063703106) (lf 69826438291535) (lf 10470162448)) (node (lf 55528088969221) (lf 123709085573265) (lf 1720444884832075870) (lf 16643981342))) (node (node (node (lf 13221798021) (lf 16643981384) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1826911) (lf 3424567)) (node (lf 7674638256168252850312) (lf 46734143692805) (lf 1892455) (lf 3424613)) (node (lf 153933305774088) (lf 7315497029) (lf 1007699) (lf 10470227992)) (node (lf 6912548903) (lf 14698569875) (lf 17249059040) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 69825364353055) (lf 3162439)) (node (lf 1243006692703223812) (lf 47834058006599) (lf 9076870068535266164902) (lf 3457393)) (node (lf 120409073885339) (lf 6375989319) (lf 1126035161941164210) (lf 136349643374616)) (node (lf 1333088032240467976) (lf 1761367) (lf 3514795) (lf 116559507521576)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047126142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 163834346455074) (lf 6376087579) (lf 3293467)) (node (node (lf 92919001325703) (lf 139654620758136) (lf 92919001325703) (lf 92919001325703)) (lf 101716973658265) (lf 193520556802128) (lf 3375445)) (node (lf 1237015) (lf 1477224663142154308) (lf 893029) (lf 3441021)) (node (lf 123705863905425) (lf 5436465225) (lf 2056315) (lf 11274616862))) (node (node (node (lf 4630683653) (lf 1925315) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 6510321741) (lf 3424553)) (node (lf 9961593105863934074886) (lf 581699) (lf 59930162274341) (lf 3318163)) (node (lf 118207768879239) (lf 1925325) (lf 140203773452463) (lf 12080775184)) (node (lf 99517413531813) (lf 1728595) (lf 141304358985967) (lf 1474595))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 3288719401) (lf 53332690001999) (lf 3350935)) (node (lf 1812111379) (lf 55531042021381) (lf 1612345298024710182) (lf 3359079)) (node (lf 101715094462601) (lf 15906513101) (lf 679987) (lf 92369177608216)) (node (lf 6912532487) (lf 1531274456545771540) (lf 3195139) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 837768498751226002) (lf 105785658223678075989245982) (lf 3342663)) (node (lf 117108257235091) (lf 47833655336967) (lf 136904835915945) (lf 3359091)) (node (lf 121506840682651) (lf 6375989263) (lf 17114783975) (lf 11275567144)) (node (lf 92919941079177) (lf 1540278906820018198) (lf 3178761) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14967070931) (lf 3522847)) (node (lf 92919001391241) (lf 101716906541208) (lf 141302345474209) (lf 3490133)) (node (lf 17044108140551) (lf 1477224663142154248) (lf 130307497500845) (lf 3359103)) (node (lf 319523) (lf 5436448841) (lf 17114816731) (lf 589854))) (node (node (node (lf 10000343173) (lf 17047249022) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 123709890977949) (lf 3162411)) (node (lf 113261375774854) (lf 1630403) (lf 13134568224772871192612) (lf 3440993)) (node (lf 117657878806662) (lf 1794243) (lf 7449976913) (lf 116557896908816)) (node (lf 125906229502117) (lf 6107619411) (lf 9445881521099734106334) (lf 1597603))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 53332689936415) (lf 3473729)) (node (lf 12013707411) (lf 125908377247941) (lf 131407277777095) (lf 3506535)) (node (lf 828750302635278484) (lf 15906611405) (lf 2023635) (lf 10201137176)) (node (lf 127005338427527) (lf 121510330785941) (lf 3293443) (lf 16643981347))) (node (node (node (lf 40134925950983) (lf 15301697636) (lf 40134925950983) (lf 40134925950983)) (lf 101716973625493) (lf 140202833862871) (lf 3457353)) (node (lf 86321931657349) (lf 98530627489893313900199942) (lf 136355080093864) (lf 3375481)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 3080313) (lf 1278024)) (node (lf 128104984289445) (lf 122609976533143) (lf 3178773) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 16846119067) (lf 3309861)) (node (lf 86321394720901) (lf 12819325083) (lf 1153045214564843680) (lf 3424599)) (node (lf 47830433718279) (lf 647235) (lf 7449927759) (lf 3473791)) (node (lf 1368227) (lf 53331750363153) (lf 1007709) (lf 15301640222))) (node (node (node (lf 11074117765) (lf 15301640264) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 123709890863261) (lf 3309867)) (node (lf 6493974569610265067656) (lf 46734412161093) (lf 1062977070778040484) (lf 3539297)) (node (lf 1261021641035644936) (lf 5436448837) (lf 1657385143260282928) (lf 126453501706256)) (node (lf 1368103) (lf 14698586323) (lf 9445881518900173848766) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 97318524493969) (lf 69825364451359) (lf 3178821)) (node (lf 14161240211) (lf 1026937276964839618) (lf 9076870068535266394310) (lf 3342703)) (node (lf 1269787) (lf 5436465223) (lf 2056371) (lf 125354526933016)) (node (lf 26940786663461) (lf 120960574963860) (lf 3375365) (lf 12080971816))) (node (node (node (lf 22541666230281) (lf 15435915366) (lf 22541666230281) (lf 22541666230281)) (lf 99517749035156) (lf 1144037465621479630) (lf 3195211)) (node (lf 117108257235077) (lf 118211393151111) (lf 909419) (lf 3473785)) (node (lf 990879889489035404) (lf 16040714439) (lf 3080313) (lf 15302099044)) (node (lf 128105521225897) (lf 1108003719927611542) (lf 3326229) (lf 14228553812))))) (node (node (node (node (node (lf 155655) (lf 1474667) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 6241869907) (lf 3490073)) (node (node (lf 79791760605864921497911300) (lf 16644923512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 170427658059798) (lf 193520556818524) (lf 3178833)) (node (lf 117110136283269) (lf 44535120453701) (lf 1925347) (lf 3375485)) (node (lf 88521223381137) (lf 8781650092566125265038) (lf 140754200477880) (lf 17046929534))) (node (node (node (lf 2483101701) (lf 876611) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 6241869909) (lf 3326247)) (node (lf 918828892453707908) (lf 2621488) (lf 15504023779) (lf 3211615)) (node (lf 5838725143) (lf 1695949) (lf 69826438291503) (lf 9663922192)) (node (lf 1315073083908046852) (lf 123709085556881) (lf 210015244730478) (lf 17046683678))) (node (node (node (lf 7231862348606289805445) (lf 17046683720) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 53332690034775) (lf 3473719)) (node (lf 7674638256168252833928) (lf 55530236715013) (lf 61029808136231) (lf 3457381)) (node (lf 84122774184073) (lf 7315628109) (lf 1007667) (lf 10200793112)) (node (lf 56627600613383) (lf 1744981) (lf 17249009888) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 125359358771296) (lf 13355835527) (lf 13355835527)) (lf 417811) (lf 105785658228184424664186958) (lf 3211591)) (node (lf 1243039678052057092) (lf 56630151028807) (lf 9076870067985174806694) (lf 3482023)) (node (lf 119857237680274) (lf 7449731143) (lf 17114800375) (lf 139648178307096)) (node (lf 1333091880732508168) (lf 52232641372183) (lf 3547567) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 589891) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14967087323) (lf 3326235)) (node (lf 84122371432581) (lf 136901614280873) (lf 141302345490653) (lf 3391829)) (node (lf 17044108140563) (lf 12101424440460528091144) (lf 7315693645) (lf 3473789)) (node (lf 88521156264080) (lf 6510223439) (lf 1040507) (lf 1474590))) (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 6241820749) (lf 3457321)) (node (lf 96216999387271) (lf 680003) (lf 1603340847750594628) (lf 3342687)) (node (lf 83573018345606) (lf 1695939) (lf 131407143362735) (lf 9664225296)) (node (lf 99517145063557) (lf 5839167571) (lf 141304358985951) (lf 1474723))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 69825498701911) (lf 3375425)) (node (lf 3422724115) (lf 97926090784102505085681668) (lf 1612349146650951718) (lf 3408231)) (node (lf 101715631349909) (lf 14832738501) (lf 1666398938913718322) (lf 12080840728)) (node (lf 88859811084653856798556166) (lf 1531270608053633044) (lf 3227907) (lf 1925155))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 101716973740197) (lf 123710025195735) (lf 3375433)) (node (lf 99516339626131) (lf 56629748359175) (lf 136904835899561) (lf 3391859)) (node (lf 121506840682637) (lf 7449731087) (lf 17114783959) (lf 1474716)) (node (lf 128104447402149) (lf 1540282755446259734) (lf 3211529) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 16846151899) (lf 3178789)) (node (lf 756683911430455428) (lf 136351858458792) (lf 1153045214564942032) (lf 3539285)) (node (lf 2080579607) (lf 1477224663142137864) (lf 130307833036972) (lf 3383707)) (node (lf 417827) (lf 6510223437) (lf 17114816699) (lf 14227767326))) (node (node (node (lf 11074084997) (lf 14227767368) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 121510733455517) (lf 3195179)) (node (lf 26939175854089) (lf 1728707) (lf 1603340847750348836) (lf 3473761)) (node (lf 1253401) (lf 1925339) (lf 7449976881) (lf 117657408552976)) (node (lf 125906229436549) (lf 5839151123) (lf 9445881521099734106302) (lf 589859))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (lf 401449) (lf 69825498701855) (lf 3506497)) (node (lf 10403111059) (lf 117111747289221) (lf 128108608413863) (lf 3539303)) (node (lf 828746454143238280) (lf 14832738445) (lf 2023603) (lf 116558433779736)) (node (lf 783718705347707014) (lf 117112149942421) (lf 3318163) (lf 16644333688))) (node (node (node (lf 22541666164741) (lf 15772450916) (lf 22541666164741) (lf 22541666164741)) (lf 101167217918116) (lf 140202833862863) (lf 3490121)) (node (lf 99516339658901) (lf 98531217785703672605851654) (lf 136355080077480) (lf 3408249)) (node (lf 990879889489084564) (lf 16040730831) (lf 3080313) (lf 14228357204)) (node (lf 101716168319113) (lf 1108007568553951430) (lf 3227925) (lf 1474627)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 9224371956933029675162) (lf 3326245)) (node (lf 95118293082253) (lf 16845889723) (lf 1153045214430625952) (lf 3473751)) (node (lf 5838675991) (lf 745551) (lf 7449927727) (lf 3506559)) (node (lf 1466531) (lf 5436416017) (lf 893021) (lf 15435874334))) (node (node (node (lf 13221601413) (lf 15435874376) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 121510330736797) (lf 3326251)) (node (lf 7674566190327676371080) (lf 55530505183301) (lf 1044961022799544484) (lf 3342691)) (node (lf 153933305790484) (lf 6241787981) (lf 202317522141232) (lf 15771762704)) (node (lf 3154452519) (lf 14295916691) (lf 9408965512754617893054) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 14362173526) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 69825364418639) (lf 3227973)) (node (lf 1220629) (lf 954875284410613892) (lf 9076870068535266394278) (lf 3375473)) (node (lf 155037179535378) (lf 6376005711) (lf 1859795) (lf 126454038577176)) (node (lf 22542605918217) (lf 117112082825364) (lf 3416479) (lf 11274838056))) (node (node (node (lf 40133852274697) (lf 15772467302) (lf 40133852274697) (lf 40133852274697)) (lf 101167217803412) (lf 1144036915530088654) (lf 3244363)) (node (lf 117110136316053) (lf 127007486173319) (lf 876643) (lf 3506553)) (node (lf 1288046537603203086) (lf 13893165199) (lf 136905775456441) (lf 15436316774)) (node (lf 128105521160329) (lf 1108007568553853078) (lf 3375385) (lf 14362771542))))) (node (node (node (node (node (lf 548871) (lf 1925300) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 6376087635) (lf 3522841)) (node (node (lf 84122371432583) (lf 17046683755) (lf 84122371432583) (lf 84122371432583)) (lf 20804059158) (lf 1585320401457348688) (lf 3211601)) (node (lf 6641530511650192507012) (lf 40136939708425) (lf 2056427) (lf 3391869)) (node (lf 123705863938201) (lf 1712209) (lf 136905708339384) (lf 286750))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 53332555767885) (lf 3375401)) (node (lf 17043571204103) (lf 1597507) (lf 8634112179769926238370) (lf 3244383)) (node (lf 5838659591) (lf 1679555) (lf 110621361574202983892762670) (lf 10939924496)) (node (lf 1315106069458231330) (lf 123159329751244) (lf 210015244730462) (lf 11274616867))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 69825498701915) (lf 3506487)) (node (lf 1204243) (lf 55531042086981) (lf 1612349146651181126) (lf 3506533)) (node (lf 101715094462613) (lf 14027432133) (lf 811091) (lf 10200834072)) (node (lf 3154436103) (lf 51132995510293) (lf 3162371) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 12550840499) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 86321931657363) (lf 43435608825863) (lf 136904835916005) (lf 3506545)) (node (lf 119859250946194) (lf 5302181903) (lf 16712130791) (lf 1277982)) (node (lf 1333091880732491784) (lf 1540282755446358086) (lf 3358983) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 1597512) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 16846135515) (lf 3359007)) (node (lf 92918464454789) (lf 136901614280857) (lf 141302345490593) (lf 3424597)) (node (lf 1677910035) (lf 12101424440460528091144) (lf 893005) (lf 3506557)) (node (lf 123156108116112) (lf 53331750412305) (lf 1007707) (lf 548894))) (node (node (node (lf 78582687194285503361908741) (lf 16644595832) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719375) (lf 12839366271999406669900) (lf 3506473)) (node (lf 113809185431687) (lf 811075) (lf 1603340847750594596) (lf 3375457)) (node (lf 117657945956498) (lf 1794255) (lf 1076488969238724782) (lf 13087408144)) (node (lf 125906229469349) (lf 6107603027) (lf 141304358953199) (lf 548899))) (node (node (node (lf 4764803079) (lf 14227955796) (lf 4764803079) (lf 4764803079)) (lf 401455) (lf 53332690001951) (lf 3408193)) (node (lf 10134659219) (lf 97926681079912863791333380) (lf 13208364209366475784230) (lf 3424615)) (node (lf 6789122479188201341064) (lf 15906480325) (lf 2056439) (lf 10201096216)) (node (lf 127005338443943) (lf 1531274456545656852) (lf 3252619) (lf 1335403))) (node (node (node (lf 22541666164743) (lf 139653010145376) (lf 22541666164743) (lf 22541666164743)) (lf 101716973740181) (lf 140202833862875) (lf 3408201)) (node (lf 117108525670547) (lf 56630687948871) (lf 136355080093924) (lf 3539315)) (node (lf 121506572181645) (lf 100949364644900102929432590) (lf 16577781975) (lf 1278019)) (node (lf 101716705222823) (lf 12617996332616565440534) (lf 3227913) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 14967070875) (lf 3195173)) (node (lf 756688309476966532) (lf 136351858360472) (lf 1013431976714698912) (lf 3359063)) (node (lf 47830836387863) (lf 647245) (lf 1957999) (lf 3408255)) (node (lf 811043) (lf 53331750395921) (lf 1144052309766652090) (lf 14362001438))) (node (node (node (lf 13221568645) (lf 14362001480) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 123709890928845) (lf 3244331)) (node (lf 44533509398543) (lf 1859779) (lf 128108474179749) (lf 3490145)) (node (lf 13745439023113) (lf 1053962173398220994) (lf 202317522370640) (lf 123154966773776)) (node (lf 6641602578041397330052) (lf 102157552558725185994768402) (lf 9445881521099733975230) (lf 1335368))) (node (node (node (lf 79187223900077411688054791) (lf 123159664394326) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288670225) (lf 69825364451415) (lf 3522881)) (node (lf 12013723795) (lf 125907840311429) (lf 127008828350631) (lf 3211631)) (node (lf 828750302635278472) (lf 15906480269) (lf 2056419) (lf 117657945423896)) (node (lf 1035923583015338118) (lf 121510330671253) (lf 3326211) (lf 17046683683))) (node (node (node (lf 40133852209157) (lf 136354743648356) (lf 40133852209157) (lf 40133852209157)) (lf 101167217918100) (lf 140202699612375) (lf 3539273)) (node (lf 117108525703317) (lf 98531217821735768159698950) (lf 1925227) (lf 3424633)) (node (lf 990879889489084556) (lf 14027448463) (lf 3080313) (lf 14362574934)) (node (lf 128105521160357) (lf 999917328870719638) (lf 3277077) (lf 1597620)))) (node (node (node (node (lf 873787397950718084) (lf 15302418532) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1810525) (lf 3211559)) (node (lf 112710479126669) (lf 12550824091) (lf 1859683) (lf 3490135)) (node (lf 2080563219) (lf 745539) (lf 8523735119) (lf 3539327)) (node (lf 1859747) (lf 6510223377) (lf 208915397443676) (lf 876574))) (node (node (node (lf 11074183301) (lf 876616) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 1008927827197329612) (lf 3359031)) (node (lf 7674638247921714299016) (lf 42336097181701) (lf 1062975421309026468) (lf 3375461)) (node (lf 1261021641035644936) (lf 7315529805) (lf 202317387923504) (lf 136349106503696)) (node (lf 56628003282983) (lf 14698602707) (lf 141304358969569) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 15772336214) (lf 13355786375) (lf 13355786375)) (lf 97318457409704) (lf 52232641437727) (lf 3293509)) (node (lf 46730922074131) (lf 1026932878448541828) (lf 8781695141208057757862) (lf 3408241)) (node (lf 102814874558611) (lf 7449747535) (lf 1859763) (lf 10201423896)) (node (lf 10920688686960707141640) (lf 990909030104334484) (lf 3449251) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 136354877866086) (lf 40134926016521) (lf 40134926016521)) (lf 3422871575) (lf 1843297) (lf 3293515)) (node (lf 99516339626117) (lf 127008023044231) (lf 1007723) (lf 3539321)) (node (lf 1288081172555055126) (lf 16040845519) (lf 141303956185273) (lf 1278059)) (node (lf 6789194545579406164104) (lf 9076798001593970114710) (lf 3408153) (lf 15033860192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a446c2e907cd 0x1aca447c2ef0896 0x224e30088918df2 0x9f244ac13d090a) (w 0x169a44bc0ff035a 0xeb41f448998b1a 0x227611281709137 0x227e2cf85430791)) (q (w 0x177c2f0870b0d22 0xb0425a86c30d8a 0x150c2d348a18a16 0x229638486c09147) (w 0x1a5c1f648a78dbe 0x22a60a085fd0bd2 0xfd2051c3510145 0x1a5a455c56d08f2))) (q (q (w 0x22be33688ad8e2a 0x17f4458c7150c7d 0x22d622a88989167 0x1ac445bc7090e0d) (w 0x22ee24288b98b3e 0x22f603780750015 0x22fe2aa855f09b9 0x1692460c11d0279)) (q (w 0x2bc05f48c38a32 0x16ca462c337014a 0x17f2463c5530ab2 0x151414148c9915a) (w 0x191c466c5a71197 0x1a7c2ef85e30e32 0x152c1f448cf8d36 0x104077801e91a3)))) (q (q (q (w 0xf2a469c3d907b6 0x15b41fc48d5875a 0xfe42b7830291af 0x1c5438948d987ee) (w 0xfaa46ec70511b7 0x23861d688df824a 0x238e23088cf07d1 0xff2472c3ad024a)) (q (w 0x1b7a1fbc3f70aa6 0x14dc2cf83fd916e 0x23a6146858691cf 0x1bca475c4a1098d) (w 0x23b62bb87130e2a 0x1a2a477c0fd07b5 0x19ea478c6970e2a 0x1c5435748f38e06))) (q (q (w 0x122447bc71311eb 0x17a4375854c91f3 0xa2c14787f08dd7 0x1b44372869c91f7) (w 0x23fe2a384b091fb 0x1ac4480c7090d19 0x23d647a86969207 0x1ae435b44838906)) (q (w 0x121a483c655120b 0x121a484c71d120a 0x1be4347490b8d62 0xf9c2a185a2921b) (w 0x1f6c1488808921f 0x21d410e48fb91f6 0x24460cc81ab035e 0x1932489c7150c99))))) (q (q (q (q (w 0xa9414089159162 0x1db407e8774922f 0x246e2aa82769233 0x24762b2856910c5) (w 0x247e3f180fd0fb5 0xa92490c7150db9 0x3f442a4923922a 0x229c29f49259016)) (q (w 0x15dc2f186fc924f 0x1aac33f46b78d6e 0x24a610583230c76 0x9da495c5690b09) (w 0x3c400f492d84d2 0xd9c1b6890e925f 0x82c2ec863c86cf 0x18f62b4858686db))) (q (q (w 0xf9a487c3b907b5 0x1ac424549319146 0x1f9414587fc9267 0x3d407b87fa926b) (w 0x10f419b49199232 0x241c1524937886a 0x20bc00f49398912 0x1b94348482f8faa)) (q (w 0xf3449ec6c51277 0x240c245493f8962 0x244e48987129283 0x25041e74943854a) (w 0x1a4e35c8692928b 0x1e624a3c28d0b05 0x1be437b4949830e 0x25362ba86511297)))) (q (q (q (w 0x240437a494f854a 0x254e2bb83cd12a3 0x1b2a4aac18702a1 0x256635f89578e2a) (w 0x82a4adc5910b4d 0x15942c2495d8c76 0x2486490871292bf 0xd3419b49618b4a)) (q (w 0x58420e4963881a 0x25442b943c38786 0x259e48988c292cb 0x1e263c48791003d) (w 0x1e462f4863f0509 0x1c2a469c93711a5 0x41449749378df2 0x25a62de85c2925f))) (q (q (w 0x258e1ee896307b5 0x85c20a85ad0b2d 0x110c2d3496b8432 0x42c2a288d912db) (w 0x18fc38982870502 0x2366152864d0bd2 0x142428584bb0eb5 0x25c6079815892df)) (q (w 0x25ce31586f90ca1 0xa4a4bac34f0a29 0x6844b7497783b2 0x104067801e92f3) (w 0x10541ec83db07f2 0x14fa4bdc3b9081e 0xe6412a81e112f2 0x25f60b3817492f3)))))) (q (q (q (q (q (w 0x234a4bfc1a103c1 0x66c15983010772 0xae4185498180d6 0x1c6434f89309307) (w 0x190c32385df0bc6 0x25e2498c44d0502 0x177c2f0862b0dc6 0x167c20f83d88bc3)) (q (w 0x1c1c338830b0572 0x6842ee85df12de 0x25e40f086df0dc2 0xf724bcc2550732) (w 0xc2c4b782b904e6 0x178c37086750a7e 0x25e4315862f0bbe 0xde42de85590b16))) (q (q (w 0x25e612a839905c2 0x6ec4bc89810e85 0x8f43a587530ec2 0x66c2c3828d03aa) (w 0xee446c497980d6 0x1ac0dd82b30602 0x1a6e37c869a91b3 0x261e1f389858e32)) (q (w 0x24c42a2854b0b4e 0x95446c4931889a 0x1d94498875705f2 0x1d34146874b12f2) (w 0x6ec2b382e10b0e 0x236626b84d909aa 0x1acc4bcc6f90ce1 0x262e24483131313)))) (q (q (q (w 0x1c64321c6f90c85 0x263e2d38281131b 0x1c824c8c1250e89 0x1bc42e6499380fe) (w 0x265e0058637132b 0x12e425e82270a29 0x266e0af81789333 0x19f24cec6f90c55)) (q (w 0x2656191800b132a 0x266245cc8b90901 0x1bc433e499f85b2 0xae44a083c89343) (w 0x1d5421487611332 0x1a34384866e9283 0xb041e4830b1347 0x10a41cc89410eb6))) (q (q (w 0xc941708755075a 0x1ac15983e30602 0x250646c84d709aa 0xa924d2c64d0549) (w 0x26a62ef89a78ca2 0x152414049ab8ce2 0x26be47b85a6935b 0x25d22ebc5d90bad)) (q (w 0x12ec10484bd0446 0x158a2ecc28d035e 0x8442e1826b0b26 0xefc16e800f0a2a) (w 0x25d62ec83371332 0x12f40f4c1e90b0d 0xacc4ba834f1363 0x12ea4bac19b08fe))))) (q (q (q (q (w 0x7a63b0897503d2 0xae416089b10eb5 0x7ac0f4875a92eb 0x150c2cf896f0a16) (w 0x177434687070792 0xb844ba830b0cde 0x12b20f4c7550852 0x1b041e481eb8a8e)) (q (w 0x7a24b7c5dd0d1a 0x135c26a85670732 0x7a646c875705f2 0x122c35985e10d69) (w 0x115448445e18732 0x6ec2f04909916a 0x1d5421484d709aa 0x25040f4874b11b2))) (q (q (w 0x1786358848483d3 0x191c46cc6b90d3d 0x25d635784849283 0x1a5c1f349b18852) (w 0x26c61d689b10bd2 0x24b20f4c1e90ea5 0x225c00f892d81da 0x1a5c2f489749367)) (q (w 0x167a4dac3e712eb 0x110c4da49b78b1a 0x26ee2b385809373 0x7a60f489bd89aa) (w 0xf9a4dfc647050d 0xe6424549c1875a 0x142c25c88009387 0xa924e2c59f0a12)))) (q (q (q (w 0x7bc0ea49c784aa 0x165410e49c9846e 0x273612a81e49397 0xc4c33a85e30c5e) (w 0x274604089cf8732 0x19d24e9c9410509 0x275e31789d58d72 0x181a4ecc1e50626)) (q (w 0x20418946078bca 0x277632782a493b7 0xf224efc2c10619 0x243438549e18582) (w 0xae42cf83cf13c7 0x279625d84bd0a12 0x279e2e785cd0015 0x142428584b910b1))) (q (q (w 0x27ae285859e93d3 0x27b634785df0e16 0x151c4f7c50b0959 0x177434686c10792) (w 0x27c622a878c8d83 0x142c41d49f3890a 0x167c2a2828493eb 0x27e603d814093ef)) (q (w 0x20024fdc0810621 0x1b6a4fec7f90582 0xd0c2cf49ff86da 0x280606e83ce8687) (w 0x18aa501c39b0e55 0x18c2448c48b1122 0x179432446318bca 0x122c4c4830c8bcb))))))) (q (q (q (q (q (q (w 0x225c134801e8c93 0x11fc2e1489784ee 0xc4a502c5a1137a 0x28260408a078732) (w 0x20ea505c1370509 0x82a506c2cb0586 0xd3c16e4997932e 0x176425d84bd006e)) (q (w 0x85c0ea4a0f835e 0x9a419485630b2e 0x10c00f82dd0782 0x66c15984b90976) (w 0x26242454a1180d6 0xe7c44881de9427 0x2744398825500f6 0xe6403e864883bf))) (q (q (w 0x2fc0ef87e10e52 0x165410e823f046e 0xd1c1a885631422 0x25c1e082690656) (w 0x6bc0d9801f05ba 0x12ec15c80430342 0x66c17082b30972 0x1f82324c06b0376)) (q (w 0x77c24588918732 0xd2c11f8237017e 0x165428a821d06ae 0x284628081bb0336) (w 0x28444228a090fe5 0x1c1c2ee866f0d62 0x9a42b1858b0b3e 0x6d400f80970782)))) (q (q (q (w 0xb8415981a10366 0x2846284806b0336 0xd3c0ea820d0a29 0x14045078a11097a) (w 0x1ac0cd82b30c92 0x68415c84bc8c93 0x1f6c4e887f8941f 0xae42a189c49423)) (q (w 0x1c1c34689450796 0x10a424586b10bba 0x8744cd801e928b 0x89c0d8835306ae) (w 0x266e25c84bd1332 0xf24186854b1415 0x3743b6899b0572 0x18fc3468671128a))) (q (q (w 0x1acc2f485dd0bbe 0xe6424586af0d62 0x66c15987f9100e 0x6ec508842900d6) (w 0x192450881cf05c2 0x6ec2b382e1140a 0xf140f484d709aa 0xe6418546498852)) (q (w 0x266e31b820a928b 0xf2c2a581bb0501 0x17a42ee863f0d1a 0xe6424586af0d62) (w 0x151414049c58852 0x1c2c505c59f140b 0x1a3c2f485df0c7e 0x278c1e5468f8d16))))) (q (q (q (q (w 0x150c2cf4a118b3e 0x285634587050796 0x285e2a2854b1421 0x2652347c1bb0d1d) (w 0x4f4245804b071a 0x17742ff86b10286 0xebc1d8859f0e0e 0xf2c50682c70a86)) (q (w 0x2034214868f079e 0x20ec28587b5107e 0x1504256468f938a 0x286633e8322938b) (w 0x1a3e324868f03d1 0x23a244bc28d112d 0x277250dc4d50ace 0x167c50ec7070bba))) (q (q (w 0xe341ca83230b1e 0x19f62e685cf0cfa 0x1ad4371c6e50dc5 0x2886245853f143f) (w 0x7944d4c9a90c55 0x288433e88bd1447 0x1ed43f089f504aa 0x281a33ec80d107e)) (q (w 0x2041cc8a079426 0x28964c4830a9427 0xe641608a278916 0x6ec33e8a130fd2) (w 0x37c1708a1b0852 0x284e1cc8a268cfb 0x1a3c33e87f913fa 0x7a417084290c92)))) (q (q (q (w 0x19f6160830a8c93 0x19ba347c2110545 0x22943144a27914a 0x28ae22a878a9453) (w 0x19ca04bc035012d 0x28be3018a2d8dca 0x169a518c1150f19 0x1c4c519c2810a8a)) (q (w 0x5ea51ac5e90c7e 0x1f43944a378136 0x4541434a398102 0x28f62f4863f1477) (w 0x22cc0a04a3f8c9a 0x17fa520c2871167 0x29161e68a439202 0x171e2e485c70015))) (q (q (w 0x26fa2e4c28d1365 0xfac2f1c69f0bc6 0x6ec17089b3823a 0x1b9431649bf875a) (w 0x230446483ea948f 0xfaa524c3ad023a 0x113c3c64a4b93a6 0x26ce1d689b2949b)) (q (w 0x272a4dcc9b90b79 0x290c09e49cb8a0e 0x110c2424a4f8796 0x26fc50d87fc94a3) (w 0x22f2529c1e90c92 0x295609e8143021e 0xf3c2cf82b913d1 0x17fc2ee868d0e0e)))))) (q (q (q (q (q (w 0x18dc2e785cd14aa 0x1ef440a84290416 0x110c2f04a5590ba 0x218c34685bd0bba) (w 0x150c2c5858d0796 0x8ac11e842914aa 0x159c52981d50fca 0x136426a806b0336)) (q (w 0x7a432489bf09ae 0x66c44b81d48bc3 0xebc15c83c8912f 0x205419f832313d2) (w 0x122c1b589f710ba 0x18fc3598057090a 0x18042f485df0bce 0x2c08c81410bfa))) (q (q (w 0x17542e6867f117a 0x82c31b863b0b9e 0x2054214868d0e0e 0x50202bc85d0f7a) (w 0x22f4005836b8232 0x82c31b85cf0b9a 0x1f9402b85dd0bfe 0x1ddc44b822b039e)) (q (w 0x178406e80df01c2 0x20543de885d0ffa 0x6ec17082b3137e 0x7a426b84d500d6) (w 0x1be430040578c92 0xa122e7c6510b9b 0x28ec3cb45d58a96 0x1e5a2efc5e90c7e)))) (q (q (q (w 0x179e08e85e1822a 0xf6a300c19b1391 0x4f424580dd083e 0x1fe231bc5fd0d5e) (w 0xe6441b463b8732 0x225e0cd81d48c93 0x4742f148bd80d6 0x26fe2b385868bc7)) (q (w 0x178c31f85d507d5 0x15641cc86370bd2 0x24c41bc87f30b7a 0xacc3f28301023a) (w 0x1daa2eac7e105c2 0xacc17c83b911a6 0x17543f7806b0336 0x6ec2b381d5047a))) (q (q (w 0x66c03581e909b2 0xb6425e45d59436 0x17a62ad89688bc7 0x4b231bc54b07d5) (w 0x103c2b188d384d2 0xf741fc834d066e 0xbe41dc896307b6 0x1ac49784d70ace)) (q (w 0x258e10c82b30336 0xef413d8043003d 0x24bc1ed83e10ac2 0xacc0cd806b12d3) (w 0x30c0b680be9393 0x9ec0d0809703be 0x107c22085810bd2 0x6ec2b382e11392))))) (q (q (q (q (w 0x24bc0f484d909aa 0x175423f8a1b0336 0xc9411b823d047e 0xc041bc8371065e) (w 0x5b603582b312c6 0x7520efc5cf0281 0x1ac0cd8a1b02da 0x17260cd85c882db)) (q (w 0x20d22eac1150f29 0x1dd42e487e313a2 0x1ac0dd82e10566 0x5b602b816d03d2) (w 0x17262ee87070b3d 0x15e0b680570ff5 0x1ac2eec2b30601 0xfb447a84888bd3))) (q (q (w 0x258e51781408e0f 0x1e2a4e4c2d907c1 0x1c1a4e8c7930102 0x1fe408e8399149a) (w 0x5b40f482e10ffa 0x26043b641e985f2 0x15c0f4816d100e 0x30c04f83a680af)) (q (w 0x122a0b6c1850176 0x241e15281e9920e 0x2f24c0c3990e0d 0x1fc4e749e9811a) (w 0x286e38a862693ef 0xa442c3463f8c7e 0x2956148858894a7 0xfe24bac97507d9)))) (q (q (q (w 0xa7c2b14a578772 0x4943d24a598542 0xc8c47986a494b7 0x27a2235c46b11e7) (w 0x142c3cd4a5d8136 0x2986147858694bf 0x1cac036816d0ed9 0x7544fb89cf047e)) (q (w 0x161c14888fb0c02 0x11fc2b8819b0376 0x1ac1708a610ff2 0x15c26a856705f2) (w 0x29401e83dc82db 0x30c05f814d030a 0x16f4395806d0ab2 0xde41b889f7139e))) (q (q (w 0x6ec18087f9064a 0x136403582b305c2 0x1fec52689b0829b 0x8f4498880b029a) (w 0x1ff40ea820d047e 0xa3c14888fb0c02 0x159c2b8819b0376 0x5b402b806b05c2)) (q (w 0x53638789ea80af 0x159c26a80570b0d 0x168c490853880af 0xc06226889882db) (w 0x26c61528915050d 0x18b437286030285 0xd3c25d49f783ca 0x275c1884a4d897a)))))))) (q (q (q (q (q (q (q (w 0x2041608a6383ca 0x25a2532c2e1108a 0x1e1453288550872 0x29843b282b30376) (w 0x1fcc12a806b0336 0x13542b38587051a 0x25a602b886f1016 0x125a532c4390f09)) (q (w 0x10e41bc8a6786e2 0x149c284853894d3 0xc4c15c838b0972 0x1ae437086750622) (w 0x794315862f0df2 0x1c0c36b88450102 0x25a443c820b0c6a 0x7543f9822b04aa))) (q (q (w 0x66c0dd8587051a 0x135c03582e10986 0x29843b287d7110e 0x18ae2b384d51016) (w 0x78236bc9e30791 0x29843ff49698c62 0x16fc02b84d50ace 0x502535c9bd0c56)) (q (w 0x79431686e50c06 0x954536c0810c5b 0x6ec53587591072 0x26f431585bf00ae) (w 0x29bc08b879894df 0x29ac3ac82f910ae 0x15c4de862b0b7e 0x25c1ab80be94df)))) (q (q (q (w 0x17a653785e894e3 0x266425e8a710971 0x29c61dc83dc94df 0x21941608849125e) (w 0xe1c1ce873714de 0x19d418883130572 0x2040f2862f0d72 0xacc17085e91072)) (q (w 0x95443584d709aa 0x8fc11b8a6b0eb2 0x66c0ec81bb03aa 0x18ac2df87ff00d6) (w 0x1ffa26bc057137a 0x1f9c26a856711d2 0x26f431585bf09ae 0x1c5435f44d580ae))) (q (q (w 0x17a62a484ae89af 0x18ae08a88b31475 0x79233ac08113ed 0x258429c48b38102) (w 0xfac2a384c6925f 0x27de28c85a2937b 0x4ea389c4d70e25 0x1be438c4a6b9486)) (q (w 0x139c25284e094df 0x268c18a4a738ace 0x29de53583cc94eb 0xfd253cc9370d85) (w 0x11b41fa4a7b88e2 0x23c41e54a7d877e 0x1ec3984a7f9136 0x37413b4a818102))))) (q (q (q (q (w 0x4ee303813a9507 0xfaa542c2b9097d 0x1b32543c4cd11fa 0x68413e4a898e12) (w 0x2a361bd85309517 0x24a2547ca270621 0x132a548c5230a4a 0x22bc1884a938a8e)) (q (w 0x2a5e37c86e0952b 0x169254cc6cf0a72 0x1b3c37c8a9b8e32 0x2a6654c84c8953b) (w 0xba446a88f107d5 0xd413c4a9f875a 0x2262550c0f902b2 0x25642574aa388c2))) (q (q (w 0x2a96453853892b3 0x152435c86d30995 0x1504263469f8d3e 0xfac34f8a4a954f) (w 0x1b0e37c86c28d3f 0x1b3a49ec93d0959 0x1b943684a6f94de 0x1a36544868c8da3)) (q (w 0x2a2623684330931 0x1392365ca1b0d95 0x2aa628b8a1b85c2 0x161a362c6e50d89) (w 0x19c2372c56709ce 0xc5429f8671952e 0x1bda555c07f073a 0x2a4c1f54937926e)))) (q (q (q (w 0x2ab645686f29527 0x2abe1d6857307d2 0x9f2558c8ed1131 0x2a2a019c033006a) (w 0x25441e54ab381ba 0x19c0ea49518ae6 0x146442641d5847a 0x21341d6885a956b)) (q (w 0x135e26b8696956f 0xba416083eb0962 0x17c27046978942 0x2aee07e83dc9573) (w 0xff62cf83fd0a7d 0xc5255ec4e509e5 0x157c13c4abf873a 0x2b0e1dc8aba9583))) (q (q (w 0xff22ebc5d70015 0x11cc1fb4ac58b1a 0x19cc49d83c8958f 0x24ee03f83148ce7) (w 0x9e2564c2e90d3d 0x244c2d44acb836a 0x14f433883129227 0x1322566c39d0a32)) (q (w 0x2a5c37b4acf8942 0x2a5e23988d68def 0x2b46007800d0265 0x562569c5170b79) (w 0x196432b4ad58926 0x2b5e1ce853e8caf 0x132a56cc03b02f5 0x1c8256dc2e90942)))))) (q (q (q (q (q (w 0xba45434add84ae 0x540974a878a32 0x29bc2d4412f8262 0x1b3e37c86ce8263) (w 0x29fa37cc4430931 0xdc1ee4a7f875a 0x184e32c861295bf 0x197232cc58d0b49)) (q (w 0x197616783231342 0x2a8a4d0c6570549 0x153c2dd4ae19286 0x9a409945b98b72) (w 0xec11281b88b77 0x28e01e80a295c7 0x2b8a0eac19b03a9 0x6741354ae38332))) (q (q (w 0x165e283859684d7 0xc0a297c5030a5d 0xadc25343038566 0xb6e15882da894f) (w 0xb7a16ec2b105b9 0x66c0eb42df8562 0x14c6281853083af 0x6e228ac5010a29)) (q (w 0x6640db41b98332 0x2b962b48580836f 0x732546c5031519 0xab41db41cd8326) (w 0xb4615482d0876f 0xbca167c2a9059d 0xaac17b42f38556 0xbd615582f485ef)))) (q (q (q (w 0xb320d2c1910349 0x13ec29342cd8552 0x128e27e84a28a4f 0x69a0d4c1910351) (w 0x61452e41a78322 0x2b9e092828694bb 0x25ea1b3c45d06cd 0x95c555497b8666)) (q (w 0x2a4627d8a909557 0x2a462c0191189 0x172c00545d38ba6 0x2e2e8800a8b97) (w 0x82a017c5db005d 0x18d410545d18c66 0x82e31c820a8bb7 0xc8a319c6790645))) (q (q (w 0x19fc19146358cf6 0xc8e34083228c73 0xeda1b7c68306dd 0x1af425143b78d12) (w 0x19e6376854c8947 0x183a2a6c6ef0a99 0x1c541b7460f8e2a 0x19e6384867886df)) (q (w 0x1842302c6b90c09 0x1c0433146118d72 0x174638085d08cc7 0x185a319c7010c65) (w 0x1c0c2e546178e06 0x176e38185da8b97 0x17ba31ac7030c69 0x1bc42fa45ef8de2))))) (q (q (q (q (w 0x186637886188beb 0x199a310c6f10c41 0x1b6400546678de2 0x82e36c820a8017) (w 0x182a2fcc6ab0bf1 0x1aac32f460b8d56 0x19a635586688cbf 0x174a33dc6ab0d51)) (q (w 0x1aac31c45d38d56 0x1876325861c8c73 0x1892306c64b0c19 0x192c2fd46258c96) (w 0x192e415801e8bf7 0x7a196c32d003d 0xac400f42b5856a 0x19fe414801e8563))) (q (q (w 0x7a153c2a7003d 0xadc00f42b38566 0xc9e193801e856f 0x7a199c333003d) (w 0x207c00f46818fbe 0x1a26407801e8d07 0x7a354c813003d 0x205c00f46ab9066)) (q (w 0x1af6411801e8d73 0x7a36cc751003d 0x1fdc00f46ed9036 0x1bc6397801e8ddf) (w 0xcda00fc771003d 0x1ecc19b401d803a 0x4e00983368e03 0x1c0200cc019066d)))) (q (q (q (w 0x1f4432543378fa2 0x129e0cf84a68c97 0xa9a33fc7cf0cfd 0x67c15b42a78f62) (w 0x128e0cb84a2856f 0x1a0a340c7a90d01 0x1edc34446838f8e 0x1aa63dd86a88d13)) (q (w 0x1ae2355c7d90d55 0x1f2c35e46b98f7e 0x1b663a486d88d7b 0x1bba376c7c30dd9) (w 0x1c9c37846ef8f5a 0x7e3b4801e8de3 0x1762380c54f12f5 0x3446245d989da))) (q (q (w 0x6400e882e8e07 0x12ba384c8850026 0x4941414715914a 0x1cbe2f282828e4f) (w 0x11d400c47518e3e 0x9a413c477188de 0x142c56b47b3835e 0xba440147c784b2)) (q (w 0x90c15147d18ff2 0xbac4f347df8b6e 0x1fde1f483ed076a 0x203e22f84590c71) (w 0x2112409c5191005 0x253a40bc8790582 0xef4158481b84b2 0x208e1f088ef103f))))))) (q (q (q (q (q (q (w 0x14fa414c8cf1135 0x1bde1ce85730dee 0x1212415c1150f45 0x25cc0f04833883e) (w 0x25ee01f8274918b 0x2b5e13e8ae302f5 0x22dc25785410b3d 0xebc4ca4ae9914a)) (q (w 0x17a414149958762 0x2bae1cc83148bd3 0x290c1e74aed8102 0xe545104aef8286) (w 0x17344d34af18a1a 0x9f40d084b095e7 0xf3c1e480dd0a8e 0xffa57ac901114a))) (q (q (w 0x43c4f34af78886 0x2bee32b89c695f3 0x256a57ec57b0dfe 0xe54191495b888e) (w 0x70c5674aff871a 0x2c0e22484849603 0x2c1627c84fb0a71 0x2c1e0c9819103c1)) (q (w 0x175a584c047056d 0x50407080df0232 0x37c09e4b0b8286 0x1bc2eb4b0d821e) (w 0x2c2e5868b0b00ea 0x111c4ad88f70909 0x99414148f78842 0x1bea587c10f161b)))) (q (q (q (w 0x2c4e2bd8b11948e 0x121258ac4210791 0x2c0a58bc421088e 0x43409e4b198842) (w 0x11dc3844b1b81be 0x2c7e2a58282963b 0x17f448088b10796 0x2c8608a813d0bfe)) (q (w 0x9ea591c2630505 0x109c5784b258342 0x2e00585f695e3 0xf6a593c04305bd) (w 0x70c2654b298206 0x16a2596c4a11657 0x4141534b2f88aa 0x42c4664b3181e2))) (q (q (w 0x2cce1fa83fb0886 0xf6a59ac6710629 0x14642634b37820a 0x14fa59dc4a11673) (w 0xc5459ec1e70956 0xc5259fc0810732 0x14da5a0c0810582 0xe542454b438a12)) (q (w 0x13e427d8536968b 0x65c25787c4968f 0xda429b4b498322 0x2be608c8af89697) (w 0xa0a5a6c0810281 0x184c0bf4b4f822a 0x23325a9c71f16a3 0x1abc2f28b5591b6))))) (q (q (q (q (w 0x27bc40e4b578d76 0x122a5acc2a9055e 0x10a45744b5b8852 0xda42444b5d8a16) (w 0x2c1457f83230a7a 0xd4401e82de96bf 0x2d86081817b07be 0x16f25b1c4ff0b3d)) (q (w 0x15bc1fa4b658ada 0x2da62b6888a96cf 0x142c42183991441 0x2dae12a8afd10ee) (w 0x1e0c5b6c3b91651 0x2dac20f842910a6 0x16925b5cafd10c2 0xaa41e44b6f8462))) (q (q (w 0x8c42d44b71855a 0x13fc27d85a496e7 0x8b45028b6e96eb 0x2de601584b496ef) (w 0x2dee15582a913f5 0xa1a5bec5490995 0x13e45b14b7f845a 0x1444163896e96c7)) (q (w 0x27164e2859e9703 0x3925c1c5110676 0x8b4567400b8016 0x3840a14b858462) (w 0x1b1437d4b8780ea 0xf3c16389949713 0x131a5c5cb710796 0x1bfa5c6c36306d2)))) (q (q (q (w 0x15e40a08b8f8c0e 0x2e4e2a482829723 0x12b2166c33b0599 0x68c5bc4b958942) (w 0xd041a284b496f3 0x2e5e2a484ac868b 0xf7a5cccb8f0af5 0x3240054b9b8772)) (q (w 0x2e7e02182b0973b 0x9ea5d0c59d0969 0x1bc1b54ba381ba 0x2e9601481e286d7) (w 0x4c00e80190d05 0x2ea62e285b6974f 0x2eae0d1807503cd 0x1bf25d6c6050279))) (q (q (w 0x2c4c0f34baf93aa 0xee408183de9627 0x2e7e0cc8b9e9763 0xfda5d9c10b07ed) (w 0x169a5dac2e10886 0x13f42564bb788a2 0xd342204bb989f2 0x98c13b4bbb87ba)) (q (w 0xcec19f889e977b 0x224e4498140977f 0x1ae2124c24912b9 0x217c00e80130032) (w 0x12244c483149783 0x4542f282869313 0xebc1e44bc38d76 0x244e48982a4978b)))))) (q (q (q (q (q (w 0x2d525e3c5f10155 0xa943268b559162 0x2f2e36581e49793 0x2f363018a2d0629) (w 0x167c53cca790959 0xfda5e7c5110676 0x22d25e8c10b05c2 0xb7a4c6ca3b131a)) (q (w 0x2f4e1ed83dd069a 0x4b45eac00f01e2 0xee41fc83f500d2 0x1a40964bd78ad2) (w 0xc425ecc3f907ea 0x4c16f4bdb8572 0xf6c1ee834d17bb 0x2f5e09a8bd697bf))) (q (q (w 0x18e25f0c5e50da9 0x2c525f1c451088e 0x28b44fd4b15875e 0x236c5194be58d22) (w 0x70c5e584ca9467 0xe6449c4be78942 0xae44c44be984aa 0x27460ec89d09313)) (q (w 0x5fc09e80cb0015 0x1934328860f0b9a 0x110c4e88115054a 0x1bc03a883517ae) (w 0x20412a880d0f6a 0xa1c0ee8b5c93a3 0xc742108b8b026e 0x1b8c4828b0b16be)))) (q (q (q (w 0x195445889010b9a 0x193432786510ca6 0x1ed40378075054a 0x2bc4040880d107e) (w 0x20441d89d104aa 0x77e08a81de93a3 0x274412a8793054a 0x2c2e285853e95e3)) (q (w 0x26744bc86e3167d 0x212c15286510ca6 0xf1c4e14b3f84aa 0x25e44828143062a) (w 0xe6432886550b9a 0x2f5c12a8b3f054a 0x2dac57889d116d6 0x24e612a893893a3))) (q (q (w 0x2bc44e8844317d1 0xdc41d349d196d6 0x2cfe214848495e3 0x9d21cbc3970915) (w 0x9e25afc19d0332 0xb841ff4b6b8ab6 0x158413b4b8b8216 0x1b0621486c097af)) (q (w 0x2fa60818105003d 0x27125f5c8a50959 0x149a4e2c8a5116e 0x70c0de838d13fe) (w 0x2d24582853f0a72 0x22c445286e3050e 0xa94326864f0ca6 0x27fe08a82550a16))))) (q (q (q (q (w 0x2f225f6caff0915 0x45422a8bef84aa 0x2fce458828297e3 0x167a5fac0f10565) (w 0x70c4d84bf78b1e 0x2fa60788be897f3 0x225a5fdcb550bf9 0x2ff627084db0482)) (q (w 0x288a5ffc505094d 0x240c1e54c018386 0x25ec13b4c03890a 0x90e121852e92f7) (w 0x259e2c689670549 0xad2602c40f0b2d 0x27c0bd4c078782 0x302e2b0827a9813))) (q (q (w 0x27fc3cb4c0d95c6 0x27fe4e888590b42 0x218c4e88bf10f2d 0x14c24e8c9d113fe) (w 0x10a445049ff86ea 0x303e33582f697e3 0xe2418583630911 0x304e12682a49823)) (q (w 0x122a60ac6b70909 0x30661c38c178d6e 0xa9260dc3090281 0x14442564b85970a) (w 0x2dc44084c1d857a 0x308617083f4983f 0x308e185807105ed 0xc52612c62b0f45)))) (q (q (q (w 0x2e342444c239846 0x309e02a82f2971b 0x30a636386930791 0xa02615c1150305) (w 0xd6c2634c2d8392 0x2e365c68c2f86be 0x81a618c2e10615 0x30ce03681bb048e)) (q (w 0xaac154830b1019 0x30de2298488986b 0x15da61cc47707e9 0x25945b84c3b8dea) (w 0x135626a84dc987b 0x30fe2b285a109b6 0x3106269837b0605 0x10c406780130565))) (q (q (w 0x1a41ec83dd086e 0xde41f985dc9887 0x3540b343f380d2 0x311e48286fc988b) (w 0x239a624c0f504ed 0x5b2625c5190b1a 0x16d20b6c5190b1a 0x257a297c5650a5e)) (q (w 0x5bc0524c4d8b7e 0x30c110803906aa 0x16344974039817a 0xeb44a840a58a16) (w 0x1a74371853682df 0xd5638e85a88443 0x24be1608af51875 0x2bd61ce8b350f8d))))))))) (q (q (q (q (q (q (q (q (w 0x2b3259acc410b65 0xb041884acd85d2 0x313e04683a89877 0xfa255cc05d1571) (w 0x1222628c48511ea 0x314e1cc8573188e 0x223262ac08d02b1 0x113c6284c57915a)) (q (w 0x9641cf8a2098b3 0xfe41bc830298b7 0x31762b483c107f6 0x317e28d82e5098d) (w 0x1154630c5190b51 0x319650f848a98c7 0x49444d4c678a7a 0x10c25b81b898d3))) (q (q (w 0x54c02d815898d7 0x31be17084da98db 0xb3a638cac10979 0x24a2639c5c70cb6) (w 0xf9c2d483650a42 0x120263ac8ad11b6 0x31de2278573188e 0x1a0263cc50b1589)) (q (w 0x137263dc0e701e6 0xd5202bc4db00ae 0x22341aac51911b2 0x31fe227848898fb) (w 0x12e2640c6f30ae5 0xfea641c4e7094a 0x3b43404c858772 0x26be4d78484990f)))) (q (q (q (w 0x159c27384a500ad 0x159c27385829913 0xb8c1b3836e9917 0xd9e46d88ad0a3e) (w 0x132a1b7c4a113dd 0x248429b4c8d91fa 0x323e28c89f71243 0x24fa648c3b907b1)) (q (w 0x2b32649c4a10582 0x1f455f4acd80fa 0x22b44ab89bc992b 0x325e49e83cc937b) (w 0x2a1a64cc8ad07d5 0x7ac1e64a87875a 0x327625084ae9937 0x3142643c0ff190d))) (q (q (w 0x327e21184450766 0x32862c688ed0b49 0xa1c58781c9132d 0x100c20383ca932f) (w 0x64c0ca82809947 0x329e08e83ea994b 0x6240a0807d0e59 0x2574305815c9953)) (q (w 0xa9405a817d1957 0x1ebc0c481410e5a 0x2ab42bb4cad8ede 0xaac658cca7195f) (w 0x2e242b94cb3855a 0x32de45886f2996b 0x32ee1418cb98aee 0xfe265ec4a50ac5))))) (q (q (q (q (w 0x15a420c8417025a 0x106406a83f8997f 0xf6a660c569082e 0x32fa661c3d90082) (w 0x32fe3fa828f1982 0xfe406a81350259 0x330620c8569082e 0x313e0ac8c4f092d)) (q (w 0xcbc3b780f3030e 0x331620884170652 0x564663c03102f5 0x24041e44cc981e6) (w 0x94c152864f1997 0x10a466481850e5a 0x33263b782a9055a 0x2d4e45a845516a5))) (q (q (w 0x1d3c6628cc91031 0xa9c66188111982 0x105c20c83f901aa 0x330665f85690822) (w 0xc0a4b8c09112e1 0xcbc1fa858709d6 0x32fc2b484170832 0x4f265fccc10fba)) (q (w 0x240c5b84cc18c0e 0x2dc2481c4291386 0x9a45cf4cc58852 0x1f72664c27d04ee) (w 0x333614681410102 0x1e3a598cb3107b5 0x98c5a74ccf9546 0x1e3c15381ad04f2)))) (q (q (q (w 0x2043ee876f02c2 0xaa4155831099a3 0x335606e8a4899a7 0x20446668cd319a2) (w 0x47420884191662 0x28b435086070bca 0xaac1568ca70d3a 0x333640a880d0fea)) (q (w 0x1a8264ccc990c99 0x233c1f74cd19342 0xa9a66bc46119a7 0x330c1ed8cd981a2) (w 0x251266dc4110832 0x28b44a2c2a90556 0x1e3a66fc69d19bb 0xaac670c3eb024a))) (q (q (w 0x22b46704ce3855a 0xab41558cc50d16 0x1d3c07c87f499c3 0x1fd2672ccbf199a) (w 0x61c3b74ce7851e 0x1fd41478c4f19d3 0x313c6708818989f 0x105c194832f19ca)) (q (w 0x336c40888150822 0x313e65f8ccd0e9e 0x313c15383c30edd 0x106e20b84110836) (w 0xab4155812519ad 0x2d443504c4f8f1e 0x336265fc3ef16a3 0x3e41534ccd81f6)))))) (q (q (q (q (q (w 0x25964b28cc499af 0x1e3a66cc12518b1 0x2e242564cdb822a 0x6bc13d4ce18aea) (w 0x333666683da99cb 0xfe2675c4110832 0x1c9c14188150216 0x1f74124894e99db)) (q (w 0x38c55085f90516 0x1fd44778811079a 0x61c67682a704c6 0x1dbc2f2890102c2) (w 0x4d42bb86ff0dea 0xc41287af055a 0x105c20c82a90012 0x2f1a001c78f0822))) (q (q (w 0x5040be85db016a 0x1794303861316fe 0xc6c2bb894f0dfe 0x45400388250f5e) (w 0x1e3c001874f016b 0xe20d882d02b6 0x58615682ab11bd 0x58440a856d0b81)) (q (w 0x1dbc0c3878f0932 0x105c2bb86f3115a 0x1e3a2fcc82d0822 0x1d3c05ac15b016a) (w 0x20b400185f911bf 0x22b467140038836 0x20542fcc5770de6 0x2d4675874e9543)))) (q (q (q (w 0xc40c89651022 0xfaa001c41b105a 0x6bc13e441b995e 0x2d42675c28b178f) (w 0x5860b0844f024a 0x17c25a8c15b0f1e 0x122405b80ab0bb6 0xc6c2bb86fd120a)) (q (w 0x8bc00388250f5e 0xa940ad86130302 0x1bfc2bb40b78cae 0xa6c5d440b7816e) (w 0xee446b8c450542 0x20420c0c56d0ae2 0x1154418818112ca 0x20643c780b70886))) (q (q (w 0xc40c8b51102a 0x6061dc8ccc816f 0x15dc37989571671 0x15b42b788311042) (w 0x299a117c2af0556 0x2840bd496588e2 0xa9c0b2801314cf 0x1b41884ccd904e)) (q (w 0x333406a815119db 0xaa41558b3312ca 0x25946664b33901a 0x11cc54b83f501aa) (w 0x236c4ea8b32999b 0x1bfc37986fd0bca 0x8bc66688310aee 0x61c0b24b3399d2))))) (q (q (q (q (w 0x26c40d872c999b 0x15da677c16502f6 0x33346774baf975e 0x1ec459983c1056a) (w 0x33be06e89529667 0x204415482ad1666 0x94c4a741818302 0xab415583ea9667)) (q (w 0xaa41558cec99e3 0x33ce671881499db 0x32bc00180b70302 0x16e623a85b88303) (w 0x33d600e8013054d 0x332e2bb8ccb0de9 0x1dba61ec41f1879 0x30f44088cf78872))) (q (q (w 0x12c205bc0b70302 0xfea0c0c5791712 0x89c0db4b898ade 0xabc1558b2a844f) (w 0x335e0688cd6987b 0xa9a67cc8ad194d 0x237a67dc0d10202 0x25a436440b7816e)) (q (w 0x5ec018815091bf 0xa7c0b3403181e6 0x25a61d1849a853f 0x33f61fc837907f5) (w 0x1a6267fc56907f1 0xa3c13b4d0197d6 0x341662788309a07 0x341e1ed834d07b9)))) (q (q (q (w 0x20525ddcbbb07b5 0x5625a8c3b916a2 0xf740b5803719ce 0x2dc4168b5107b6) (w 0x9ea0b5c2a719f6 0xf745cf87f5053e 0xa7e001876f19f6 0xaac1568cdf194d)) (q (w 0xa7c1dc8815101a 0x20643b7816b0e9e 0xa7e17c88aa82d7 0x20545a8c47919fd) (w 0x4545a981611062 0x743fa8d030e9e 0x35406c878f1a0e 0x1dbc67d816b01b6))) (q (q (w 0x20b4001815b104e 0x270a001c819016e 0x203206cc9010d62 0x10a424580db8732) (w 0x206466289010d62 0xa920b5c81102c3 0xc0b54b5384a6 0x5ae3ef85b28007)) (q (w 0x20b40018ce71899 0x29bc26347df816e 0xaac28c88c319bf 0x98c6814cfb855e) (w 0x1b945ac86bf0dd6 0x1fd466b8cfb1042 0xab43ef88310b1a 0x2dc4168ce7055e))))))) (q (q (q (q (q (q (w 0x20843728b588fbf 0x27da66bc58d19f6 0xabc155851919be 0x1c746674cdf8b1a) (w 0xab41558ca711b2 0x27544fd87dc999f 0x335c41086c709d6 0x20542b4858719f6)) (q (w 0x163415482ab199e 0x139c4dd4ccf901a 0x2d644d086c899cf 0x159c2c084e71a13) (w 0x22cc4064d0b84aa 0x6ec1528651133a 0x1c7c2d2851709ba 0x15fc68484a51342))) (q (q (w 0x159c3ee82551a16 0x33ec3fa8821051a 0x16343ef874f199e 0xfba4d0c0b7105a) (w 0x271c3ee4ccf823a 0x1fd438f828d0cae 0x333a685c4431132 0xf82667c2ad0556)) (q (w 0x15942c04d0d886e 0xa4c6264d0f8b7e 0x2d640408a8e9a23 0x344e15482ab101a) (w 0xa343ee8d158952 0x329a68bc5bf1256 0x1afa68cc6d311b2 0xaac5ac8cf999f2)))) (q (q (q (w 0x345c40a84a9055a 0x208468c8c3c9a2f 0x343c27684e70fba 0x2f2a68cc2ad0556) (w 0x95461e81c30102 0x1f744108d1b901a 0x24ac2c0828d09ce 0x345c40e8d19102a)) (q (w 0x20c42b285bf0fea 0xc3ef874f1342 0x2f2a001c0b7105a 0x208412a8c3d0386) (w 0x20340408d1309ce 0xfd403483f8816f 0x296420b81668fbf 0x15a400a83b90fbe))) (q (q (w 0x16fc239849a9343 0x1dbc09b88191952 0xf341888cc5070e 0x20c44d088110cfa) (w 0x255c4ea86931676 0x1b2435f86c70c0e 0x203441084a716b2 0x1f7427684eb103a)) (q (w 0xab441382ab016e 0x126205bc0030552 0xa3c2bf81090876 0x2064666815702a2) (w 0xbec40680191206 0x1f7c1fb83bf00be 0x15a40068015104e 0x20c2084c8110256))))) (q (q (q (q (w 0x584221847319be 0x11cc44c883082c3 0x240c35f881911b6 0x110c408880d16b2) (w 0x58441044a78212 0x204408484a709ce 0x341c07b81648213 0xfec20b82fb0032)) (q (w 0x4ac08483b90fbe 0x5441380b70e9e 0xfda05bc5690006 0xee43ef410985f6) (w 0x163467d41618ad2 0x307c3468c3c894f 0x20c42df88190852 0x1fd414687dd094e))) (q (q (w 0x20442b485870b02 0x29843fa49a182c2 0x18443234a598ad2 0x28ec5e5c17f0c23) (w 0x3316221878f022a 0x70c6628a590e9d 0x4545e58b4e94b3 0x15a447487f49797)) (q (w 0x26840ad8a590fba 0x14c24d0c0b70006 0x138426d81d306fe 0x16c41bf847a94b3) (w 0x1f7c033841709c6 0xbfc2b4858107f6 0x342c4184cc58aba 0x16042c387df0b7e)))) (q (q (q (w 0x33162b4855d198a 0x19c5638a5907ed 0x337e2b482ff09c2 0xfdc52c85b10b01) (w 0x331427084db00ce 0x2dc4d0882105fe 0xfea05bc5690006 0x14ac15149a180ce)) (q (w 0x1e3c0928cbe998b 0x56c15682ab0886 0x12b44538536997f 0x12f428981b69a17) (w 0x344e12a8d088a27 0xc4468bc8af194d 0x1d3c68ec0811a33 0xaac146828f0fba))) (q (q (w 0x1f7268fc2a9055a 0x1b94690c4eb1a26 0x1fd44068d1f0b0e 0x23843c74d1f8ace) (w 0x2dc68f88149a47 0x337434e8ce29a3f 0x338e253883099bb 0x22b46914d258b7e)) (q (w 0xaac1e28c1f0d16 0x349e03e81409a47 0x348c408843902c9 0x206400a841f0822) (w 0xa8414d852e82cb 0xdcc0b3847d042e 0x5424c849d082e 0x105c1d484948543)))))) (q (q (q (q (q (w 0x33340c5832f0652 0x12541c3830a8a5f 0x329c34e8a2d197e 0x594150852f0e9e) (w 0xaa415682ab1a4a 0x20544108819002a 0x16cc12185b682cb 0x2032150c5650487)) (q (w 0x1794140416582ca 0x133c2a286d50a5f 0xabc155851919f6 0xa65fc7dd0386) (w 0x59668f80b702ca 0x3182498c1c31261 0xa343fa4cfb889a 0x337666e880c9a3f))) (q (q (w 0x2de05b881502ca 0x5964068baf1289 0x32ea4a2c0b7105a 0xbec1ff4baf8a8a) (w 0xab467781509977 0x2a844164cef8552 0x348e13185629543 0x1f7a694c5e5169d)) (q (w 0x1f7a695c54f0ab2 0x10644168aa1045e 0x2ab4678422f882e 0x42c09588150aee) (w 0x204407e87f4882f 0x2754676815119de 0x333420b85770dfa 0x203405a874f002a)))) (q (q (q (w 0xc05b882d045e 0x32a2001c9451032 0x6bc13c40b599b6 0x23bc4728810816f) (w 0x104c40a88310f1e 0x32b2117c46d08de 0x1e3c39681151826 0x181c309876f0312)) (q (w 0x2441286ff0cae 0x4546604413863e 0x105e2bc878f0dfe 0x33d220cc3bd07b5) (w 0x4224a2c8270032 0x8a428a41098256 0x104c0ba876e9543 0x12f2209c0030aee))) (q (q (w 0x107c2094aad894a 0x33dc1ed4413983e 0x205448084130772 0x104e2bc8cb30dea) (w 0x8bc2e084751289 0x1cb424b849d013e 0xe1c1ce818702e6 0x307c61a841f0ede)) (q (w 0x1bd437e890113aa 0x1d3c2b880030ae6 0x33ca0b9c80d0826 0x22b467b88ef0772) (w 0x1d3c0b985750de6 0x105c3a741738826 0x2042117c0dd01fa 0x5cc06e822f12a6))))) (q (q (q (q (w 0x25120b9c2a9055a 0x1fd2117c46d08e2 0x11c45b3417382e6 0x335a209c2f90772) (w 0x33a424b4417914a 0x2d9e21d876e92a7 0x105c38b495392a6 0x20c44a984431132)) (q (w 0x105e3fa828f189a 0xa3408a8bef0fb9 0x107c21b8c1e92a7 0x1dbc05a880c97df) (w 0x181c4808bef093a 0x1d3c66786a10d32 0x254c4184bef882e 0x2054239892b0f1e))) (q (q (w 0x110c20b874f17de 0x5fc1198caa92a7 0x1e3c08a8a3b1856 0x226438f85e50c26) (w 0x110c4a985bf1062 0xc7c00488250f5e 0x5da4a9c4170e9e 0x1cb421d8189013e)) (q (w 0xc15282590ede 0x2ac0ae817c97df 0x176c10585f10c12 0x1c41287af0636) (w 0x732004c31f0012 0x266c004862113f2 0x28ec46185a5046a 0x183c45888db0b9a)))) (q (q (q (w 0x4545f7864d0ca2 0x163400388250f5e 0x5cc41685bf1062 0x20b420b874f0f1e) (w 0x2d9c24a400782e6 0x20b43fa8953000e 0x34543a7400782e6 0x2084273881d051e)) (q (w 0x20b43fa8957187a 0x347c3ee400982e6 0x20b42c280090157 0x2ce4410400982e6) (w 0x242b285671062 0x5cc41682af0556 0x70c055400992ae 0x20c44108519099e))) (q (q (w 0xabc15585650ace 0x255c00485890b02 0x20b2004c173105a 0xa0a055c1731376) (w 0xa3465f431b823a 0x5cc41685890fea 0x20c2055c0ab1042 0x20b42c080ab0aca)) (q (w 0x346c3ee40ab82e6 0x1fd4147828d0e9e 0x5cc4168831189a 0x1afc2768b58863f) (w 0x2ac0b9882d0012 0x14f218fc31f197e 0x1d3a20bc259073a 0x1fd42c2828f16f6)))))))) (q (q (q (q (q (q (q (w 0x159c275880d0fba 0x19b4055831f1042 0x260b9882d0012 0x2ae1178c4f1029) (w 0x341218fc4e71a41 0x5cc41680090b7e 0xb74007812c899f 0x209c4cc87b10e02)) (q (w 0xbe44a283bf07f2 0x344c2528cdf17fa 0x29842c3828d0fba 0x129c4108567063e) (w 0x2ac26788150fea 0x20b400485bf1062 0x1dba2f8c00702e6 0x1c0620e86098866))) (q (q (w 0xbe44a283bf0be2 0x133c40a8cdf17fa 0xa343ee8d13094a 0x20842b3831f0b0e) (w 0x20c43fa80ab094e 0xc00380090b7e 0x5d2003c173105a 0xf3406e876f016a)) (q (w 0x19dc3038003055a 0xe1c186866f1202 0x20415582a9000e 0xeec59887f48157) (w 0x2ae30480ab1022 0xc3205ac3bf0fbd 0x2d440a8ca7115e 0xab415580810156)))) (q (q (q (w 0x2ae00383870552 0x1fd4410831f14c1 0x20b467484991a4a 0x2ac3a7860902e6) (w 0x139441040ab901a 0x255c0f28c3d0376 0xc3c33b866d0c62 0x2034396825700fe)) (q (w 0x25141d1837506e2 0xe1c15482ab0156 0x29cc5ac40ab800e 0x79461e81bb1042) (w 0x19b431888a512ae 0x1fc18786770cde 0xdc4406872d04ae 0xaa415589450746))) (q (q (w 0x1574380430d870e 0xc3400180ab0aae 0x2ae0b9882d000e 0xc2a785530e01) (w 0x5cc416830d0156 0x11bc6824003800e 0x8bc1b98815128a 0x20b2001c0070006)) (q (w 0xc3ee81731a3e 0x2ae0b9882d0b0a 0x2084117c4eb0b0d 0x20c43fa84a7051a) (w 0x5cc41680ab0b7e 0x338a001c0030fba 0xc2b388210aca 0x3422001c173105a))))) (q (q (q (q (w 0x96469288211906 0xd2c1d2872d0012 0x20b40038003068e 0x95429e400382e6) (w 0x26371853a800f 0x2ae0018cdd1031 0x243c66180cf054d 0x110c20f83f90fbe)) (q (w 0xee42b484891386 0xaac4818811144a 0x2ac40a880d0552 0x206406d80031032) (w 0x23e42d440ab8006 0x5ce085828281b7 0x2062186c0f7121d 0x2ac416800302ca))) (q (q (w 0x2ae22784848007 0x243a0b2c30307e9 0xefc1fc430f81fa 0x12f411384b8863f) (w 0x61c0a942278aba 0x95428c8912894f 0x14ee07e8278899f 0x9e22f8c32908f5)) (q (w 0x253a304c1af01d2 0x61c0a74701848e 0x1d3e11281b68e5b 0x64009801d0d51) (w 0xbfc603478f90a2 0x1ebe2b783f707f2 0x106a40ec23b0a61 0x15ac26d441b875a)))) (q (q (q (w 0x137c2b785dc9043 0x77418848af89ba 0x6da481cadb05d2 0x142c67049458086) (w 0x6400e86d892a7 0xa0a4fcc7610026 0x22c408e8a2591a2 0x179434a4b31915a)) (q (w 0x15b41df8c389673 0x2d9e1ad82f496b3 0x189c4588a3b0f0d 0x1d1c0c98255160e) (w 0x1e1e14687a7051e 0x95426586cb160d 0x64c27387c905d2 0x236444d46cb832e))) (q (q (w 0x64c2974b7b8c8e 0x248c5734bef832a 0xa944b98b069247 0x228a4b9c7a704aa) (w 0x118465783e911da 0x2e665cc813c9147 0xfb234bc3ad0d2d 0x301e1748adb11fa)) (q (w 0x18c460fc255160d 0x30e62e18582986b 0x132a61ec2e1140d 0x313e0cb819305d2) (w 0x142c5838a291691 0x1e9c583c7c504aa 0x13225a4c4eb09ce 0xb042584ca98a32)))))) (q (q (q (q (q (w 0x15dc5c781429957 0x32b657486f4971f 0x2e62451c1171145 0x32e41404caf81ba) (w 0x1f4c0ca81931967 0x65c0c98ca88fa7 0x32e62b082789953 0x307a65fc11d0509)) (q (w 0x1b22660c645148e 0x4c42644bef97de 0x3336147892a8263 0x18f2667c34f05b9) (w 0x2fbc25747878f0e 0x64427687c50a16 0x1e1e4b98787032e 0x25ce08582e115ed))) (q (q (w 0x1f246548c4d0fad 0x16fc2c14af79692 0x26fc3e445838aca 0x16342d28519137f) (w 0x1c7c57b85830fae 0x329432285e50da2 0x474660828495ef 0xa3414787a70e8e)) (q (w 0x1ef40ca819315ee 0x1c543144af78f0e 0x2d2614785848e2b 0x1ef43da86cb160d) (w 0x256462746cb8f0e 0x13ac3e287c90a16 0x1ed436587a709da 0x1e1c3de81970322)))) (q (q (q (w 0x1ef462789be8d97 0x1afc4ab86cb0f0e 0x6440cb850b095e 0x1f5c67d87c88323) (w 0x1ed20cbc5650ace 0x31c20c8c28d0322 0xf2c1e480dd0572 0x6540c98cbe8f93)) (q (w 0x1ac44e187b48327 0x10a41d687c91202 0x1f0436587870f7a 0x1f140d7828d15ee) (w 0x155429d41958322 0x2b042ec47b58b0e 0x4f40a080dd00da 0x1f340c986470c0a))) (q (q (w 0x1ef408e81af051a 0x1ee43da87470f0e 0x1b2c14681af032a 0x1c7a0c8c1910f8a) (w 0x6560c887a7186a 0x22c40c98a610e8d 0x1e9c3658c1f0c4e 0x1f040ca81970322)) (q (w 0x6463c387bd15ee 0x1f4a0c9c42911a9 0x32b42ba41918322 0xdec2ee41958a16) (w 0x1eaa365c4dd032f 0x145c29b41918322 0x1e1e2138b448e8f 0x122a3d3c3730939))))) (q (q (q (q (w 0xd4416f47ab883e 0x1ef653789f68f73 0x2a82157c2af0945 0xee467f435786ae) (w 0x15e2b380568947 0x32f23e0c3b916a1 0xa2c30447c58ace 0x1ed614787b48c13)) (q (w 0x31723e4c42d1701 0x3f44114015802a 0x1f4e19e8bce8f9b 0x2ea21b3c45d06cd) (w 0x154427147d78ad6 0x9a430444df89be 0x18261de8bd489c7 0x2efa411c33d1705))) (q (q (w 0xe2c1b348d5885a 0x1084213832286cf 0x2a044c98752884f 0x64427d899a92b3) (w 0x26fe09088289327 0x171c175812719a5 0x29be0c880030be6 0x20a4537811d01c5)) (q (w 0x26fe16183ad137e 0xf2a537c8db1131 0xeb4537868b137e 0xf24537868a937f) (w 0xf224dfc3ad137e 0xeb41608a6f94ea 0x2a860c88c7294eb 0xa3c07e891b0b09)))) (q (q (q (w 0x2bde4648ca69583 0xba41da811107d5 0x4f4464889a960f 0x26b64d684c89193) (w 0x12dc16f42318462 0xba42634b458086 0x4fa5c1c4a116a3 0x21d45d34ba9823a)) (q (w 0x25462a38950974f 0xfa25dfc28b1891 0x2ba43584bcf8222 0x1aaa5eac50b1386) (w 0x11a25f7c12b0252 0xfaa60fc6350d4a 0x345c1854c3585d2 0xf841ed82b90756))) (q (q (w 0x31762a38c1c989f 0xa125fac10517e9 0xf22638c12104ca 0x22dc480842d0686) (w 0x171c2f980e28687 0xd7418945f38322 0x3152639c2e31382 0x3a40a94c5581f2)) (q (w 0x3f413b4ca58252 0x115422788629953 0x1e5c22687a4995b 0x14ac26f4cad995a) (w 0x16bc2d58562997b 0x4c00e86f08b57 0x12622d7c73d0032 0x49c2f947a78f4e))))))) (q (q (q (q (q (q (w 0x265265fc11d0242 0x143c1e583cf0586 0x14f2660c1910b3a 0x27da116c22d046a) (w 0x101c1db4cd391f2 0x101e2e18584876f 0x1ece07887b30c11 0x335e02d805f07ed)) (q (w 0xbd266dcbaf0b49 0x11744944cdd8cd6 0x4a670c19108ae 0x502671c3a50746) (w 0xcf42424ce9822e 0x25bc37a4ced8912 0x2a460c88a9099df 0x172a2e3c1910b8d))) (q (q (w 0x6444ca45cb8322 0x175e0c885d6932b 0x174a4f3c19113cd 0x6444ae45d38322) (w 0xdb60c8836c92bb 0x17424cdc1911335 0x6442ed45d18322 0x82e0c8820a8bb7)) (q (w 0x24a23fbc1910fed 0x64412449298322 0x2e0c8800a8493 0x2be25cec1911739) (w 0x64463a4af98322 0x6460c8899698eb 0x21c24cbc3891251 0x12b2678c4eb09da)))) (q (q (q (w 0x732679c929057a 0x11ea67ac5d30c46 0x174c4ae4cf7881a 0x33fe0dd81fe99f7) (w 0xfc01d816702f1 0x171c2f54d05801e 0x174c30d45eb810a 0x344e1cc853c9a13)) (q (w 0x34562b285671101 0x1bb2464c11d1191 0x21ac00e80130032 0x347e2eb83229a37) (w 0x34861c482e30615 0x255c14285490991 0x12fc3ad4d258bca 0x34b62af85090a16))) (q (q (w 0x12b2697c5111251 0x335c0a84a8f951e 0x1a8c2174d318256 0xc0c1fb442f8c66) (w 0xd7429b46a38f5e 0x1bcc46d851f0b46 0x17ca699c6fb0dc6 0x111450c40c98192)) (q (w 0xd2c24b4d358896 0xaec68f4d3786a6 0x34ee4ce87189a73 0x14640e185a503c2) (w 0x6ec50d4d3d8b1a 0x118408b83e89437 0x276c50d88b29a7f 0x17726a0c5050a06))))) (q (q (q (q (w 0x98c18d4d4380be 0x158455d4d4584ea 0x3f463682771992 0x137403584da9a8f) (w 0x352e28285031a93 0x353650c866705e9 0x26fa6a7c0f50f01 0x2c440f249bf889a)) (q (w 0x33c0ac4b118af2 0x16344614d5182ae 0x355628c80a49aa7 0x2a126abc8b31081) (w 0x4ac3254d598342 0x5926a8cd5102ae 0x356e2b481610772 0x24a246fc8df095d))) (q (q (w 0xba41854d5d8806 0x358621488509abf 0x1b8431889791a81 0x33726a0c53f0dd2) (w 0x10416e4cdd8bae 0x1404195827d097e 0x152c6534d638a0a 0x251425c4d65850a)) (q (w 0x19c44b49458976 0xf240158cbe9acf 0x35ae22787a09ad3 0x2f26226811d1791) (w 0x54407980e70565 0x84c12f4d6d830a 0x253c4424d6f8432 0x21d448884ba9ae3)))) (q (q (q (w 0x1414280821b0432 0x1bcc2f28a329ae7 0x35d62bb8a338dfe 0x4746bbcb1f194d) (w 0x1bcc45686ff0bca 0x13740f785869af3 0x1c04442856709d6 0x7be6b785050a06)) (q (w 0x140c28384730b79 0x12bc16581a49af7 0x35fe01481a49afb 0x22142b288e9100d) (w 0x35546b94d818e02 0x7bc43e8247100e 0x288a6b9cd811112 0x2df41404d818102))) (q (q (w 0x255c37f85e50386 0x175c3354b7d8de6 0x2a4a6c1c36505e6 0x97a549c2f1024e) (w 0x35ce10c82131ae6 0x21d26c2c1d904bd 0x35c26c3c4ed0a16 0x40c1f04d89848e)) (q (w 0x12b415c88071b17 0x10a4452878110a2 0x288425086df083e 0x13b46c388750a7e) (w 0x91c42083991b12 0x35cc12f81ef10fa 0x266a6c6c2190426 0x10942cf4d8f8c32)))))) (q (q (q (q (q (w 0xb361668d918b1e 0xb7432580fd18d9 0x62c2718c550656 0x364e2828501097e) (w 0x140425f82d91ac5 0x2d3c3d04d638a0a 0x1e026cac27904c6 0x358c16e8d950206)) (q (w 0xcac25f8d930ec2 0x1bfc2f285050a02 0x201c2df88850aea 0x97c0f981fb09de) (w 0x86410985bf04c2 0x36344358d7303de 0x97c0fd858483e7 0x7cc38088850aca))) (q (q (w 0x7ce6b982190426 0x13b443a82471aa9 0x7cc4448d731ade 0x14e20f7c1ef10fa) (w 0x2df42ba41f38a16 0xcae2aa827484c3 0x3622380c08103cd 0xa8c6bd41ef83de)) (q (w 0x358e2b6821b0432 0x1b6a4d0c06b1341 0x147449446db86da 0x35ce2b285b29adf) (w 0x362628285010975 0x159c26e8d4b112d 0x352e28282190a06 0x355a6c6c28d100d)))) (q (q (q (w 0x9541528651133a 0x364e24189c09aaf 0x1abc2a0895716a1 0x14641cc848919a6) (w 0x70c6ab4d95889a 0x161a6abc28d0fde 0x6841004d978aca 0x366614788068403)) (q (w 0x201c2aa8d4f1a05 0x340c53088069a07 0x270c36086b09a07 0x1fbc10084ae9b37) (w 0x12842858d5504aa 0x230c38b88a503de 0x6bc6c441ef8b1a 0x70c43a88070fde))) (q (q (w 0x179414381bb03de 0x217c08e88c30e3e 0x161c2b3856910fa 0x1d846cb88890b1a) (w 0x1d846ab81ef9a06 0x140c61f887d1a06 0x3552100c8070a0a 0x1fbc43e8d0384aa)) (q (w 0x22240f7828d1a96 0x34f26abc8070402 0x352c3f7887d04aa 0x80444481ef051a) (w 0x355c43a8d890342 0x1b1425641ef900e 0x34f616f83d88403 0x10a4428830d0f01))))) (q (q (q (q (w 0x1134240430d883e 0xeb41e44d4b8732 0x3626495885e9aaf 0x230a6cbcc4d10d5) (w 0x36762c686d10e36 0x14646ce8b831b11 0x21d4420895f1112 0x7bc275887d09da)) (q (w 0x201c2f28d4492bf 0x270c5ea86bb0342 0x21040818c4e97ab 0x2f5420f8781100e) (w 0x210443a839905d2 0x210443a8bd51ac2 0x1abc2a18c5697ab 0xe646b584811172))) (q (q (w 0x12b4513830a989f 0xf8407b8780944f 0xb044288c4f083e 0x2f543b08a270572) (w 0x21041cc84a105d2 0x163c4944bd590ea 0xf6420f88b9189f 0x14dc15c851b0a3a)) (q (w 0x22943718c1d095a 0x110c24486b10d6a 0x13dc19883b91ab6 0xe6443e84a1104e) (w 0x10a46cd4c579082 0x315c4288d458582 0x21ac5ea885f1082 0x13ac43e85bf1b0e)))) (q (q (q (w 0x1fbc4af84ed10ea 0x11543d0495f83de 0x12b4182853697ab 0x1c5c38d88a50dc6) (w 0x142c6ce8b3b1aa6 0x12844af88890a32 0x13b443e88751082 0x257e0f787ef09d6)) (q (w 0x24aa62bc2630501 0x142c6a04d618b86 0x21040ec84a909e2 0x276c2628d129a83) (w 0x194432989790dc6 0x139c43e8d81054a 0x7bc2b28d4110ea 0x21044af839904aa))) (q (q (w 0x274412a8bc893b7 0x344a5e4c4a9100e 0xae428c83150ce2 0x21d427384bf10fa) (w 0x26a40f381a11792 0x140404089db1112 0x257c12a81ef0a0a 0x6e24edc8410732)) (q (w 0x1e0448c827d1a0a 0x2884403841f0852 0xcd410d82130a16 0xe644af825503b2) (w 0x12a44ed87611082 0x3dc4c183e08427 0x217c428878105d2 0x122c20f830d0852)))))))))) (q (q (q (w 0x194432a8979120a 0xe644af8255054a 0x21f44ed87611082 0x7bc109887509ce) (w 0x173c67442139b2e 0x23443a8430d854a 0x47419ac899119e 0x167c4f189e08b9f)) (q (w 0x233e4c389f68ea3 0x22624c3cd9d1675 0xe4c29f49db9286 0xa9432986e31252) (w 0x116c285882709ee 0x294290851f0f42 0x222412a884113b6 0x2f264af88750426))) (q (q (w 0x1c642a386cf16a1 0xba428c89f7119e 0x27de12a8966919f 0x21f4109888912be) (w 0x84e0f78bc909ce 0x16d410d82190545 0x84c2bf857d1112 0x16d6281850703de)) (q (w 0x279a4afcd8d0425 0x22c44ce8b0f1756 0x288c32686510382 0x294290899b054a) (w 0x139c43a88410102 0x1d840f7882709ee 0x257c3f782550b6a 0x3df)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,202317522141225),(4,1914090322020401200),(5,3099350253504691224580),(9,1053962173398220933),(10,1121522765482082451),(12,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(23,124521868339641412000743429),(24,8117288054694513655941),(25,101167217582213),(28,66800826099900788803485832),(43,9187550532977523703905),(75,756695457309204614),(81,108313439240333),(82,69826371166256),(85,1585320401323089951),(90,1108007568822427783),(91,8449437547608159887508),(100,2435078316766510759940),(108,187473242849353),(109,572017632325910608),(132,999917328669024391),(151,14362542231),(152,4685968447312663134246),(157,1950072384023330824),(166,235303676452956),(176,1121518367436087431),(178,74357424408490929508958342),(181,9445881521099733975226),(182,572016533216935984),(183,544986138285875220),(185,20804984882),(192,544991086826258468),(200,767554864691482088615532609540),(201,1531277205459083284),(202,66527232229412),(203,131406002446470),(210,160531382312964),(211,160535408869413),(212,160535408844804),(219,810742502202318980),(220,1026915284316102788),(230,10847144907794660253702),(234,105014636109975),(235,126455515504774),(239,176473696837640),(244,176478126571600),(245,1603340847750471748),(247,136904970133656),(249,202317522313264),(256,1914089222039158852),(261,26911522862),(265,16712032440),(272,188573627023440),(275,70126147096801536703266948),(278,202315508604967),(279,1121531562649125033),(280,13209264929288661360678),(289,77380661420849021262217422),(292,222108462751785),(304,66527366266921),(309,102266662445202),(335,1148544913002610895),(336,77380661420850670529659086),(339,80273342496835),(343,224307217989731),(344,887298196832829572),(345,896305396087570564),(346,950348591616016516),(347,124804368744580),(358,940932356833184385908892803076),(359,11953940561512800755716),(360,11953940565911115702276),(365,125358554316997),(366,116561924366468),(367,125358017388676),(377,12027664488512367419398),(378,12027736546106405347334),(379,12027736550504854511622),(384,210015244525655),(385,126457663250566),(390,391839557940879368),(391,990910129817165977),(397,170430141186073),(399,1108007568822427798),(401,15053020595190753755202),(403,923326993851793540),(405,135802035544228),(406,932334193106534532),(409,986377388634980484),(410,69825297309718),(411,119860593524899),(417,1878068120527716429),(418,1603336998922854436),(426,188574767833182),(427,1941645),(435,1860056470931497033),(437,153934379556871),(438,27448393774),(439,195719982784580),(459,1585320401323008017),(475,14757823148216879308818),(481,9224371956933029240979),(505,14966907031),(507,122060220711062),(510,549498534341771312),(515,1144051211060379832),(521,1040455223410860239),(523,202317522083857),(524,120960574455955),(525,544983389372465174),(531,123314344747336099095494722),(535,262472305979671137239970709570),(565,2555846082063747991168796903096350),(577,1544788004811014224),(593,1121518367436087446),(595,8301863581822666064020),(615,69825901346857),(618,616568497283720817802066059390),(619,2924887),(623,1071984270166769830),(625,1031423831812808851),(649,4807505549463016331527576549130372),(650,15906472108),(659,13503584176538181550126),(663,29058547750),(664,139654017433774),(669,7859141737249454194841),(678,1945622115810689074),(705,1148554809748234424),(715,139654822838458),(725,9482775003198496850098),(727,981897982155816976),(730,16712032382),(732,9445881514501254799550),(733,963869838073323654),(739,1751936540138848260),(740,229256362557532),(741,1769950938648330244),(742,3449113),(743,69825297309721),(744,26106216494),(745,1823994134176776196),(746,116553869893655),(747,1842008532686258180),(748,75264266378685733825486984),(749,26374651950),(750,117661570228358),(751,1860104299619860505),(752,117653515739159),(753,8560320698775009263749),(754,3547447),(755,14361501719),(756,13135477955746091794454),(757,178283314408939000453610389508),(759,3252489),(760,1144037465621381325),(761,2435078315666797805572),(762,3252501),(764,8120885315),(765,3350805),(768,101716705206406),(770,3514649),(771,3547417),(772,125358621237395),(773,3318043),(774,3350811),(775,3383583),(776,2547999),(777,3547423),(779,3219749),(780,3252517),(782,3350821),(784,3252519),(786,3350823),(789,20892801507336),(790,1771072099553237975048),(792,3547433),(793,14352044320389790793794),(794,14499618272979467206722),(795,1540278906014556182),(796,14942340130748496445506),(797,12080390225),(798,136904768676024),(799,2548009),(801,3449143),(804,117654254436433),(805,129202415255684),(811,3547457),(812,25636626542),(814,2150183033198643116711202311913476),(815,3318085),(817,3187015),(819,3252551),(820,3318087),(824,3023177),(825,1481734860644696132),(826,2693440830086247030804),(828,1878068121400131634),(829,3318111),(830,12101519022650443767878),(831,80273342496875),(832,756685010740740136),(833,1026900988382969956),(836,80273342496840),(838,2941269),(839,12819218605),(841,3514709),(843,31133566489239492302766102),(845,3449175),(847,3800421137436423536662),(849,67103316016394208050987140),(852,954843394345042004),(853,1143994578694602878),(859,2891897),(860,963850593599782998),(862,1035908187637710950),(864,1878056576460955716),(865,3449189),(866,3481957),(869,609136625549358436973200851078),(871,3449191),(872,3481959),(875,1715922041267961924),(876,684627416702812184),(877,24629821486),(881,3481969),(882,136904701681848),(885,1860053722890649650),(886,1008886589873487968),(887,98965845491844),(888,657604719426961424),(891,544994933439070225),(892,1153045214430232671),(896,10920801280799883427865),(897,38884340957047103400135936313234882695),(899,3579091736498750930966),(900,1117012568181407864),(905,3137893),(906,1337628469735735332),(915,170430141186079),(918,68008866462291280396451976),(919,29058547734),(931,202326179414096),(935,810740302977540228),(936,36876222449880256695910473),(952,9408893443614701092999),(963,193520556744781),(964,80273342496798),(967,981901280825409620),(968,227052506890262),(979,1153045214430617760),(981,193528878342224),(983,8523395679379461947524),(985,959367887847760019),(986,9187523500931043066009),(988,125357547167876),(990,1616862093402497118),(992,9408960992110882447510),(994,9224493560170953719986),(995,202316918104081),(996,229254953082957),(998,66498779207020608142491780),(1000,126455917502535),(1001,549494686453735501),(1003,77078245489489180878422206),(1007,1108007568553951367),(1019,983027757818548728225922727940),(1031,122407650373614628820762655),(1033,126455917830255),(1035,1144039658134085701),(1037,991249),(1038,139654017433777),(1039,7859263343234412232836),(1040,9408911461862038323398),(1041,1711563578249191501),(1044,572008835561725974),(1045,136347495112727),(1047,1116972980930379896),(1049,193528878342238),(1094,12618036868861838114889),(1095,12618036870511105556559),(1096,92365486956584),(1097,194065480204296),(1098,3579091739243838619668),(1099,95668787273862),(1100,25636626526),(1101,1540282755446382614),(1102,6383316631413488566420),(1103,14021056779272367808580),(1104,454914145604149284),(1105,572023678968258585),(1106,3416421),(1107,3023205),(1108,3468379737509561810952),(1109,1148536116574019782),(1110,3383639),(1111,71939646596776409689276550),(1112,3383607),(1113,10920801280799883444249),(1114,210015244525599),(1115,3416445),(1116,4501491996077509541968),(1117,549498534677430364),(1118,109413085282471),(1119,1071984270166614182),(1120,153937466564628),(1121,210015244730471),(1122,1445681871416770596),(1123,1153061708313116883),(1124,423386199433093140),(1125,20804755478),(1126,1720545490481430550),(1127,4686022490507923087433),(1128,1540282755446104086),(1129,815249949046530182),(1130,1711554781082427469),(1131,1148539965200285846),(1132,3514711),(1133,3383679),(1134,3137917),(1135,32644723813277031559643172),(1136,1540278907021344799),(1137,572004986935042070),(1138,69824827531295),(1139,549499634927239248),(1140,1121531562716209321),(1141,1612349146651205702),(1142,3137657),(1143,990909030104211609),(1144,2810197),(1145,12950091770787864870978),(1146,2892119),(1147,69825498669141),(1148,210562987049040),(1149,101715094208552),(1150,2941271),(1151,1603336998251692068),(1152,3416405),(1153,7261914757906635710466344683380773),(1154,3514721),(1155,53332488618032),(1156,572010485164671007),(1157,1873550777609060432),(1158,3449173),(1159,120960709206164),(1160,6863004042621361627236),(1161,69826371108912),(1162,2629943),(1163,3355836454),(1164,10268876884),(1165,135802035544212),(1166,136905774579798),(1167,756688860037677096),(1168,210563859578960),(1169,47831977345055),(1170,1143998427991883860),(1171,196270073970736),(1172,3911115110478942584878),(1173,140754200223928),(1174,101167217746067),(1175,55617265968618711317913673),(1176,4685936918815998263337),(1177,228704928890960),(1178,963872035351216168),(1179,3121529),(1180,53332622835753),(1181,12101424440460393652241),(1182,1535786853340037188),(1183,30528992889958886600376340),(1184,2810167),(1185,3137584),(1186,71335183677961894102401192),(1187,9445854497302006636713),(1188,725165861937872926),(1189,3449209),(1190,2629753),(1191,991280),(1192,544989986912116756),(1193,66527232278596),(1194,8301741982433502462088),(1195,3383655),(1196,83572547723273),(1197,210015244525659),(1198,27112849454),(1199,16712032425),(1200,202868419149934),(1201,180871340670984),(1202,8302025743298712887456),(1203,8523669552),(1204,9445746397715132317841),(1205,141304090321071),(1206,210021687222394),(1207,15385071001765033975876),(1208,6789163015433608175749),(1209,9076766473640080891927),(1210,3579091739247999762454),(1211,101716906410025),(1212,3449161),(1213,101167217918085),(1214,66498963696978244131782802),(1215,1333156202632519718),(1216,3579091736498281168918),(1217,1477288985042165830),(1218,3137879),(1219,69825901404230),(1220,7268454065887834087432),(1221,3579091732649990471688),(1222,572010481540390937),(1223,572024229193990182),(1224,83568722378775),(1225,26576019502),(1226,262468981064678267941168398340),(1227,262472608100405039659978604590),(1228,8634121187518869766340),(1229,26575978542),(1230,3449129),(1231,70730720768154581729902725),(1232,1108003719927357575),(1233,2793801),(1234,3375152),(1235,3440688),(1236,2433072),(1237,2695216),(1238,1612459098283761702),(1239,572024229395677276),(1240,3221536790),(1241,391859901523345433),(1242,3579091739247999860806),(1243,208915732987996),(1244,42374213577183543791288650302380195910),(1245,140754200363239),(1246,15237506057473788264470),(1247,4685909894469455093833),(1248,1540282755446382662),(1249,193520556802121),(1250,1878060425020145732),(1251,2621481),(1252,1031445275242299525),(1253,1148555905367113890),(1254,162730472685576),(1255,3578997151558109806600),(1256,8412530502476195242009),(1257,188569599918102),(1258,3514697),(1259,2695465),(1260,24181209932205710035435528),(1261,8523595824),(1262,3407920),(1263,99135643833552435346456584),(1264,12544240884268099321929),(1265,3121493),(1266,574473397570256363805435666452),(1267,1787965337157812228),(1268,62870046267194771252543621),(1269,208915397386332),(1270,187474920644700),(1271,195719848542276),(1272,98964570120287),(1273,1585366033404534876),(1274,15301713992),(1275,8523669545),(1276,981897982155882520),(1277,12101392913613734617113),(1278,125356405858373),(1279,139654017458350),(1280,1531305793096949828),(1281,810727104274112585),(1282,20804755494),(1283,3579082725450735730696),(1284,12101501001654193168409),(1285,1711538289951604774),(1286,125350030385157),(1287,1044961022798503973),(1288,4501491993328126410772),(1289,436899746289336388),(1290,1855542426279256084),(1291,486439342995562516),(1292,14610298737421724516418),(1293,9076870067985173766183),(1294,3121200),(1295,3023201),(1296,486442092244631600),(1297,26391030841352),(1298,1540401503171960854),(1299,32644723813294625893433412),(1300,2924841),(1301,756674562896945192),(1302,3481929),(1303,2695449),(1304,12079800343),(1305,207266465431590),(1306,227057674731558),(1307,8117288054694178070661),(1308,756683907134595081),(1309,170426852696089),(1310,227051701526553),(1311,176474166648857),(1312,20892398829576),(1313,2793753),(1314,1265558230038773780),(1315,3481897),(1316,391859901523238932),(1317,3210102802481169088534),(1318,1044961022799618212),(1319,3394583760612538630164),(1320,193529012559964),(1321,1121531562716111001),(1322,1153058409375146137),(1323,1108007568553975958),(1324,628947897455209185317934907527),(1325,139646433157143),(1326,7674552683927042113669),(1327,15301713950),(1328,1121531562716209305),(1329,22065479058408467467649032),(1330,1144038015243034750),(1331,8117490718327281188997),(1332,8301994213702737592477),(1333,1535741218305245192),(1334,2693440830086247030806),(1335,27808430166968156451012616),(1336,118211795779732),(1337,1121523316177813670),(1338,30528771538038851413549064),(1339,25692699239097478362071048),(1340,1715930838434857028),(1341,9076811512392852299974),(1342,1108009218089869510),(1343,3468402264857574031380),(1344,79167588868105),(1345,101167217917973),(1346,1062975421308764229),(1347,38387195193903562189226006),(1348,9445746396066401747101),(1349,101167217672229),(1350,139654017376430),(1351,32644723813290777401393160),(1352,4685972950911753486402),(1353,13209409044479287279623),(1354,1544774809060671496),(1355,1148541614467727510),(1356,4058770141607283261478),(1357,230905965658222),(1358,197370861011054),(1359,31133234447846165530722324),(1360,247610980104290664207699984388),(1361,210015244443679),(1362,196270208417840),(1363,1612356293946564678),(1364,9076838540034976899143),(1365,486428896494166033),(1366,1044962122512498852),(1367,544987237797502998),(1368,8523817054),(1369,101167216762901),(1370,1035944471051493460),(1371,1035945576267300947),(1372,9076843046387410083975),(1373,959382182505652377),(1374,614092617205154558101236809894),(1375,1477220814515478536),(1376,1153058408100176025),(1377,968391031027835033),(1378,572016532478623792),(1379,1148541614467629206),(1380,3800421137436624863254),(1381,8449437547608159715461),(1382,38387195193896963441631249),(1383,1612349146651205670),(1384,14362534021),(1385,9408965512753543889007),(1386,77681785940469776760602760),(1387,564567155623429272985993978004),(1388,8117310574342186369157),(1389,13208332683068834390054),(1390,684626311486185496),(1391,959382179284066437),(1392,69824827228191),(1393,125355601207437),(1394,140754200363223),(1395,170430141087775),(1396,1878060425020145700),(1397,1477234008990973960),(1398,12101501001654058950681),(1399,3394583752915957219336),(1400,123159329734855),(1401,2302000),(1402,454903699102375944),(1403,1265559329550417945),(1404,1787965337627713540),(1405,3547177),(1406,991273),(1407,15053020599039849799746),(1408,1612349146651205673),(1409,1585320401323122719),(1410,24696938544),(1411,12618036865012607426579),(1412,124804368728071),(1413,202316918161456),(1414,20803928083),(1415,20803952659),(1416,544961945942671368),(1417,544961945942654984),(1418,1531277205727518788),(1419,1585336894333083733),(1420,1585320401255964703),(1421,1261054626988498963),(1422,77078171589914098054824056),(1423,20804427798),(1424,414377897042845716),(1425,20805214230),(1426,99517748903973),(1427,125358017388709),(1428,990909030104211613),(1429,1612345298024710185),(1430,1612345298226036777),(1431,1720444884026662943),(1432,227055460081689),(1433,8120508433),(1434,633902378359595183829352505478),(1435,990909030104211589),(1436,2793783),(1437,1612358492500041798),(1438,911213333151293993680575471624),(1439,193520556818517),(1440,99135643833552435346219033),(1441,202326045212752),(1442,128106796458149),(1443,24696938576),(1444,1153058410314768537),(1445,1657384042876239951),(1446,1261048030589820950),(1447,170427658002457),(1448,13208364209366475923529),(1449,21475172369),(1450,227057674731542),(1451,194072325898262),(1452,140202431144134),(1453,193520556744784),(1454,1878056576460955684),(1455,12349513891),(1456,68916889244808476659810461),(1457,25502244956),(1458,9408965508355497582782),(1459,12027736547755672788998),(1460,1117028511703351416),(1461,1130504673687797908),(1462,990910129817165981),(1463,1720444884831576111),(1464,186923151433795),(1465,1720444882952527919),(1466,25636626539),(1467,1720545490481061935),(1468,13134568224769045602309),(1469,1400671166997897238),(1470,207264854622249),(1471,170427591024662),(1472,1878056576125411405),(1473,13208364209366677250121),(1474,1612464595372122159),(1475,1261054627659587589),(1476,1040449725517054102),(1477,9076798001593969074199),(1478,13209454080476299665487),(1479,66522131365896),(1480,66522131382280),(1481,20804558870),(1482,1603340847884836932),(1483,1603340847750348851),(1484,66522131382292),(1485,990910129817288852),(1486,3099350254604404178948),(1487,108312969494662),(1488,1603336998922780708),(1489,99517749035029),(1490,10920657160112907026437),(1491,1026940575633997924),(1492,1261055726097432584),(1493,10920927381589449711621),(1494,235846922059796),(1495,8255381526),(1496,8117535783463230546077),(1497,122060220710935),(1498,118207567093831),(1499,1720444884831969359),(1500,195720251220036),(1501,8265123246852728389780),(1502,101167217672243),(1503,815249400431616153),(1504,981902380337037398),(1505,194066352693273),(1506,1531274456948449348),(1507,1031425481885687956),(1509,423365854844108825),(1510,1265555480655724552),(1511,12617996332616565071891),(1512,122060219670551),(1513,1026937827122905220),(1514,129201139884127),(1515,116010826244244),(1516,9076798001593969737874),(1517,1477288984572379144),(1518,8634103167071704154309),(1519,70730573144655249125523604),(1520,2941239),(1521,122408425186410819356295234),(1522,12581008259530182959129),(1523,3800484181232660586504),(1524,117110136283270),(1525,1878060425020194884),(1526,123323420585954960334340162),(1527,9371914347487110922366),(1528,454916894383218724),(1529,27716370454),(1530,7859209291242790887558),(1531,208914457788507),(1532,56628070391830),(1533,154489907298326),(1534,74357498236005667501834374),(1535,15436906723),(1536,56628070391816),(1537,3579091739247865643028),(1538,139654822863034),(1539,31133566520765789206003734),(1540,8117490718327281189009),(1541,116010624778388),(1542,8412665656650008526989),(1543,15053002578593220976646),(1544,12987985061900918005828),(1545,21475221521),(1546,66526963810396),(1547,66526963794000),(1548,114907086069852),(1549,10330541512984105263126),(1550,1603336999258398793),(1551,2555846082366163931527589801771038),(1552,1108007568553951303),(1553,6653437517734143567478510691319833),(1554,1116958680835891208),(1555,12027664488512367419431),(1556,1607835650211070020),(1557,1288081172555046926),(1558,170431214927919),(1559,1612345298024800335),(1560,1477290084553793604),(1561,8560118005444689321993),(1562,12618036865013211799574),(1563,1585320400517718047),(1564,9372067521007168782520),(1565,12101519022649973981192),(1566,7342241041083160666120),(1567,9408961004756541432034),(1568,131407277514886),(1569,4746640984655217755168260771561623),(1570,119859250946199),(1571,3088737),(1572,828761849185149081),(1573,572016533216919632),(1574,140204444491960),(1575,4538376466579105267758),(1576,3579091739247999860758),(1577,66526963810377),(1578,6789217058628868120709),(1579,20805214246),(1580,3579082729299630088214),(1581,59380138213393),(1582,1603336998251765833),(1583,1612345298024783945),(1584,210015244574814),(1585,1720444883556900895),(1586,202866405638224),(1587,495449291499372592),(1588,1540282755446382623),(1589,1049447026616762533),(1590,828750302635262087),(1591,9076870068535266394183),(1592,170430141087763),(1593,103375259033023050030850056),(1594,8376949635118120984725370406797378),(1595,4464548965584940433439),(1596,572012684187926576),(1597,6198813158030546354216),(1598,4685936917166730920009),(1599,1585320400987488287),(1600,3375225),(1601,1121526065091354820),(1602,1108003720128938134),(1603,6678478045741919027240),(1604,1121527164602982497),(1605,1153058409308528824),(1606,1544791303614152742),(1607,4686022493257306194000),(1608,120960709206212),(1609,31133566480230643780583444),(1610,1477220814515544081),(1611,32644723813297375276466196),(1612,1445703314645237782),(1613,107606942218116409841975316),(1614,1603340847884836900),(1615,53332421566486),(1616,8523817070),(1617,1531276106215890964),(1618,7932928713543084351635),(1619,1540278906820018201),(1620,959367887847833753),(1621,13134536697925339783204),(1622,139652338819167),(1623,81921736646678),(1624,544983389171138585),(1625,8120582182),(1626,2924665),(1627,3088695),(1628,950360688592978068),(1629,74357129229057803783684231),(1630,9408884439712303276198),(1631,391849453008625668),(1632,6896289168209802674643104738476038),(1633,120960574963845),(1634,1148549312122708154),(1635,8117288054694178005125),(1636,887310293809660038),(1637,544986138151632964),(1638,1153058408234393753),(1639,130306356584580),(1640,2809904),(1641,4686022490508124471376),(1642,671084178938839065),(1643,122060220211335),(1644,436899747228958751),(1645,1720444884764966934),(1646,252563344724350999821138575364),(1647,75264192600716641195188359),(1648,38387305910397901178683438),(1649,8634089656273022886021),(1650,1031423832416919700),(1651,140754200355045),(1652,1261055726500126728),(1653,1031423831812808852),(1654,193520556818509),(1655,13909331475868269846596),(1656,1121524411662123108),(1657,59152836575139768046038293450278322222),(1658,252559716987521837668862312452),(1659,1144037465621504206),(1660,1607832901230575641),(1661,3911007006491806842884),(1662,1108003719927685270),(1663,6789194545579271716903),(1664,1544794052594778180),(1665,69825901404201),(1667,117112082899092),(1668,1319590975911280644),(1669,4058770140507771895876),(1670,1013427027905642644),(1671,140204444549345),(1672,9408960997606225674392),(1673,1657385142522028080),(1674,136905774579814),(1675,1481732111664201753),(1676,26297162171447533184950280),(1677,1008926177124515936),(1678,26297162171447533185081369),(1679,262470492037476332790507159556),(1680,12101501009351378804804),(1681,1126035161941164083),(1682,15976740414958627766294),(1683,1261048029516054545),(1684,238047623110681),(1685,138003609215111),(1686,7231929911397598470168),(1687,32947139749155317058388014),(1688,8191322730618124664967),(1689,1697926886695206991),(1690,119687567288493311217205314),(1691,1067476821644779680),(1692,17614096571487847391846150224063021060),(1693,3137833),(1694,8412706206641659936900),(1695,12618144951404268347417),(1697,117661570228361),(1698,55531847458889),(1699,959367887847686297),(1700,9076870068535266394247),(1701,12987079838376689066057),(1702,2150187984958800258232302042628102),(1703,129204764221589),(1704,71032324831061461756346500),(1705,25636626535),(1706,69825901404208),(1707,1531274456680013892),(1708,1062975421307985957),(1709,9187514498681872752846),(1710,32040039520039329344274478),(1711,12101528030949210136644),(1712,1144051209583911096),(1713,140203504967895),(1714,103374594950228147397926934),(1715,95668787273879),(1716,841827035218026043280617299989),(1717,129199126601815),(1718,492749102924242514252317917318),(1719,33551602667969830900564034),(1720,16644923440),(1721,9445881521099935432926),(1722,69827109306406),(1723,12618969110135271792662),(1724,207263780880409),(1725,9408947492307921985726),(1726,881501563540974261023332147240),(1727,160531382312981),(1728,328789163828887577),(1729,274848683283127074027672223748),(1730,97318457409577),(1733,990909029164687517),(1735,19663765550),(1736,208914457780309),(1737,29319919527919615061131334),(1738,572013784035156041),(1740,136904969756825),(1742,24093122663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c6a98d3b1165 0x1941814bc984aa 0x21f45e488409a0b 0x1d844af87ef03de) (w 0x7be1098d990b6a 0x1202109c2c10799 0x43c09e45b58846 0x24be214892e92bf)) (q (w 0x148e22885230b45 0x2f122d1c02b1739 0x34ee1608b9d884a 0x35060d182cb0961) (w 0xe4418a83410915 0x3626216859e9b0f 0x279a6c6c0810629 0x14fa6cbc99b0382))) (q (q (w 0x45c3d04d9984aa 0x35ee2b68d7a9b37 0x167a6cfc1c310f9 0x35c26d0c58f0806) (w 0x108c57f4d7183de 0x175a6d1c4850912 0xa1a6d2c1110236 0x9546b84da78386)) (q (w 0x2cc43794d718fde 0x7bc44287610aee 0x2be4290899a9b53 0x36b6011800a9b57) (w 0x254a6d7c0690bb9 0x348c1414db18582 0x141c1dc8a570216 0x12846d84d238a0a)))) (q (q (q (w 0x21d448884be9b63 0x22241518d7a9223 0x1bcc46d88991af7 0x21ac10d82190aee) (w 0x7bc4428da910be 0x1e045b688069b67 0x2cfc2428851083e 0x1bf44828da910be)) (q (w 0x7bc4428db30af6 0x36ce02789e69b53 0x474027804d1ac9 0x35ae6b58da89acb) (w 0x24426dac0550bad 0x36845e2850b0572 0x140410d82190806 0x24466d48d710a0a))) (q (q (w 0xd0a6b8c1a50969 0x35944f38a19175e 0x474653814106c6 0x209c27b80df01c2) (w 0x1bfc30385e51b52 0x24441d686f3115a 0x1bd448088b7100e 0x7bc44287610af6)) (q (w 0x36dc6cd813c9b6f 0x217c2bd86ff0c0e 0x366e0f788850ec2 0x2a2edc5db0c3d) (w 0x5040118d65161e 0x1794413811d027a 0x1bcc45686ff0c0e 0x7bc44287610af6))))) (q (q (q (q (w 0x14da3b0c85f1b36 0x22dc287859f067a 0x366e37d86e30dea 0x24a26dbc5191941) (w 0x253c12785351b12 0x221441384f71222 0x348c42844f783de 0x147c43e856f09ee)) (q (w 0x36a422185a51aa6 0x240445b88db0b1a 0x1bfc37a86f30bca 0x1d840f788850aea) (w 0x21ac10d82191af6 0x176c0e644f78ec2 0x13de27b88068bb7 0x1d8627b8bd51b51))) (q (q (w 0x16ca413cd6b09ed 0x217c2b689118b8a 0x141c3b08889104e 0x11fc6d484430a06) (w 0x230a27bc1ef09ee 0x2d546404761954e 0x1e842308125104f 0x3542553c1ef110a)) (q (w 0x62c049828b18aa 0x206c12a873d0fde 0xa9427b81ef110a 0x217c2ba86ff0cae) (w 0x2a9e0f78885154e 0x13da5eac3ad0685 0xdc0ac4d239a9e 0x354601b83e09a9f)))) (q (q (q (w 0x2a9e4358aa7100d 0x27324e4c1011391 0x35ae3f781bb00da 0x192c27187c710e9) (w 0x22c04980910e7a 0x61c3c0464b89ee 0xc446ac88748e7b 0x70c1748adb03c6)) (q (w 0x21046a184e510fa 0x141428083310a06 0x78a280c06d07c6 0x15ac43e81c3164a) (w 0x1b46b585010aaa 0x255c37f86311a46 0x15d437e89d50de6 0x14063f781ef110a))) (q (q (w 0x54239ec73d09ed 0x1cf469184f70a02 0xa1c2728d9e8a03 0x140c28385bd03aa) (w 0x21d608587ef0a0a 0x21d42b58da710f9 0x2abc20d844305c2 0x1bfc2f28aa71112)) (q (w 0x1fbc0f788850aea 0x10e43c048758216 0x140c6d784e48f03 0x1e82198c5050662) (w 0xcc443e81c315ce 0x1e041ed433187c6 0x21446b383310aa6 0x8643f7850110ea)))))) (q (q (q (q (q (w 0x15d437f85e51a46 0x2a9c44481ef110a 0x192c420433190d6 0x1cf4198828b02b2) (w 0x15d469186fb0dc6 0x7bc442886b09ee 0x358c42f4331900e 0x21ac55388890662)) (q (w 0x14061af89288663 0x113c09288d10e4d 0xe5e21583968a0b 0x179445685050f41) (w 0xcc42bd86ff0de6 0x279a325c1ef110a 0x72c549473d824e 0x1fbe07d81548f03))) (q (q (w 0x1bf44828b3f0661 0x2144419830e9083 0x192c42f84f71082 0x201c37e89050662) (w 0x7be0f788850af6 0x23fa1c7c38f1251 0x141c5b244f78582 0x110c325885f0a06)) (q (w 0x115444482a303de 0x7bc10d82190f42 0x96415241ef8662 0x13c02a81e48433) (w 0xd7429e421b85ea 0x14c064433186d2 0x141e02785ea8a07 0xfaa2f5c1171731)))) (q (q (q (w 0x192e6d285d705e2 0x1be08d806f0281 0xbd23d0c43b02f5 0x201e33583231a76) (w 0x79a419c11d155d 0x6a40f1484184aa 0x9c183865c83c7 0x328c1f5813f06c6)) (q (w 0xf2c1e683411136 0x1314143465d875a 0x3374352846919b6 0x14fa428c3630b96) (w 0x45c3c6485f84b2 0x21d6674878c90d7 0x11742c68bd50645 0x76c567487d88ae))) (q (q (w 0x22161b2800683b7 0x222616182e31a3d 0x1b8c47fc2551609 0x31fc3c64a938df6) (w 0x2c960118ba4954f 0x2d96011802903cd 0x2e9627f84fd0dd5 0x348e1ad83650a6d)) (q (w 0x28626a1c5210b51 0xa026acc42d084a 0x15142cf4d638386 0x210631888409acf) (w 0xf241f3802b0a05 0x1bd43798901115a 0xc1d68573155e 0xaec17588888a07))))) (q (q (q (q (w 0x1d3e01d874e9ad7 0x35ee17580730621 0x2c326c4c33b0915 0x8c18a4b0d8242) (w 0x132c2a48d629b3f 0x8760f7821c9ac7 0x267a381c1ef0e05 0x7bc2ec499f83de)) (q (w 0x26660f789988bb3 0x62009c1ef0025 0x7bc00e401983de 0x1dc60f78770803b) (w 0x2f725efc1ef17bd 0x7bc6214bdd83de 0x7be0f78ce29887 0x2ba2671c0130ddd))) (q (q (w 0x142c25a4da59516 0x7400c86bc9b4f 0x369437a4da98026 0xc2a6d2c50b0ae6) (w 0x338a6dcc36306ba 0x36ee00e8ce38032 0x36f60ce819904f1 0x1a026dfc10b02a5)) (q (w 0x2dfa6e0c013003a 0x2c344a789e7024e 0x26c0224dc392ba 0x371e65f83ea9b8b) (w 0xfaa6e4cafd0f15 0x370a6e5c5d7009e 0xac5b886ff0bca 0x15cc37a89010792)))) (q (q (q (w 0x34d431c816f075a 0x24045b884450896 0x24146c485730dea 0x1bd448083c90dfa) (w 0x33a25b8c3ad0ae6 0xeb406f81171b96 0x362458680e29b13 0xc60f83230bf6)) (q (w 0x17ee653874481c7 0xac071836308be 0x181c37a89010792 0x22b45b886ff0bca) (w 0x5bc1d685730de6 0x36260c88cdc81c7 0x24041e48d65060e 0x37c0a083ad07d6))) (q (q (w 0x17940018cbf0e8a 0x1bcc45686ff0c0e 0x1bd448083c90056 0xc740b783ad0ae6) (w 0xa1a071c0e308b2 0xfac58685f300aa 0x1bfc2f28003197e 0xf2401586f3115a)) (q (w 0xeb42b986f51202 0xfaa183c13502de 0x4945738b0d1b6a 0x38a6dacc1f0646) (w 0x19ec6e140e3860e 0x151439384690d4e 0xc6418b802b17aa 0xc1d689010792))))))) (q (q (q (q (q (q (w 0x1bfc2f28b7101c6 0x38e0b785730dea 0xfaa0b7c4e91559 0x11646da430785d6) (w 0x1284258431988be 0x19ee39387a488d3 0x1d9a183c127060d 0x61439246a79292)) (q (w 0x10a407147258ece 0x2ab61d68cb09293 0x1bcc45683ad0bf5 0xc60f83630af2) (w 0x17ee071842d0806 0x2dfc11a859d0a71 0x1b8c5b8cae71252 0x15cc37f86fb0bca))) (q (q (w 0x10b4001845f024a 0x25242fd80e30806 0x100c2168c1e8bf7 0x2f564a4800301c6) (w 0x53c0368c730f25 0x1a9c07a8dc90516 0x1bcc456841b0216 0xd8c2b986fd13aa)) (q (w 0x17ec4a48bd50ece 0x117c2018b708837 0x1bfc2f28125085a 0x25262bc86fb0dc6) (w 0x106a0b7c1af02dd 0x106e07180031292 0x1e324a4c6191ab1 0x8b41b64b71824a)))) (q (q (q (w 0x1e3422f8ae70646 0x17943718497070e 0x61c2bc86ff0df6 0x10a421687ff0eda) (w 0x38c201841f0886 0x38e2fd841b0fea 0x307c20dc1170279 0x17ee21684290806)) (q (w 0x2cfa5eac81b0e81 0x26445574c73920a 0x3052658c0e31066 0x372e0718dc38852) (w 0x4c00e8019003d 0x4d428183ca9b9b 0xeb42b986f51202 0x1ce427186f08a07))) (q (q (w 0x373e04580930122 0x369c6e78abf0f25 0xc1e380c90052 0x53c0368053026a) (w 0x22243c94dcf8216 0xc1d68dcf079a 0x494212842d00a6 0x3d43b348898242)) (q (w 0x4943538dc91112 0x2224145878a9113 0x22944808afd024a 0xf9c37e89d50dea) (w 0xeb42b986f3115a 0x2abc5b88503155e 0x38e0718dcb1962 0x1c8a281c51d0a71))))) (q (q (q (q (w 0x3702444c1870316 0x147429e4b718032 0x3706127894e9963 0x7326e4c0cf0ddd) (w 0x189443e4dcb846a 0x131411a8055039a 0xeb41f58cdb050e 0xf34011831099b7)) (q (w 0xb0c69c4dcf8586 0x3746230878a9a73 0x367a6e9caa30f15 0xb2417a83cd0726) (w 0x188c31a85cb0cd2 0x131411a81cd0c3e 0x16a4519859106ca 0x240457e85a70242))) (q (q (w 0x1bf44ea88db0dea 0x22b41d683e700a6 0x38c55785730de6 0x187e23087988593) (w 0x188e06f80e10bad 0x22b437a8afd19b5 0x17942fc86f311b6 0x17e607185730dfe)) (q (w 0x230a557c5210b49 0x373a66dcb510a82 0x1bf44ea86f51202 0x373c65f83cc9b9f) (w 0x1bd448083ad1a72 0x15cc37f85e5161a 0x17e41f28793024e 0x118422b845d0006)))) (q (q (q (w 0xaac16440e381c6 0x22b41d680e307ce 0x14e2071c5730de6 0x279c6ac42c98a42) (w 0x373e46d85a48bf3 0x21ca541ca830799 0x2d4443d82c102de 0x38c3f684fd09f6)) (q (w 0x20fc6eac2b915fa 0x24044028a831baf 0x19e413186f312ae 0xeb427f85730dea) (w 0x2da541c0e309fa 0x2ee41e6887301ba 0x21ca05bc2631bae 0x3741e38bb919ca))) (q (q (w 0x3594013885099cb 0xf3409f85eb1baa 0x13e42cf842919ca 0x2ab408e88250642) (w 0x1fb4402828b0ebe 0x1bfc30385e515fa 0x22b445b88a51202 0x98c37988db12ae)) (q (w 0x15e437a867904ca 0x13f41d684ff1506 0x255c05b432181c6 0x1bcc48088a50cf2) (w 0x13fc1d685730dea 0x20cc3af828b09fa 0x38c3f688050642 0x1b2c27040b795fa)))))) (q (q (q (q (q (w 0x138454684dc81c7 0x13fe47e8c348643 0x1b2e2508d011869 0xd5c02248258a16) (w 0x45c47148338982 0xb0403e8af490a3 0x22946be83cc91fb 0x1a3459d4a839202)) (q (w 0xf3418386228d1b 0x191c480887d11b2 0x1e8a556c3ad0c82 0x340605b8ce591ca) (w 0x1c22414c44d1051 0x1b453b4d7d8866 0x29de13e820501ba 0x37561d183a50e11))) (q (q (w 0x275444d8db9183d 0x1b1c2168425115a 0xb046d388a10d7e 0x14e414d8ad29baf) (w 0x8ac127821d1396 0x2b4c0e68ae695a7 0xd8c40384430c4a 0x5d41f5889b060e)) (q (w 0x179445686930dbe 0x1b1c452841f085a 0x369c45086c90d7e 0x6840d586970a16) (w 0x3d40c3891b04fa 0x7641d6812f0f46 0x222c1f187d50006 0x2dc42182c10216)))) (q (q (q (w 0x2b4e4de86dc825f 0x872097cd01025d 0x9a45df415f82be 0x53c048808b105e) (w 0x53e05b80f5030e 0xeb41e68a431181 0x22b418c8b309bb3 0x1b2435f842d0bca)) (q (w 0x9f40d08da71142 0x1e8c6ec80dd01c2 0x210c160814f0ec6 0x53e05b847f075a) (w 0xd741b48221194d 0x2b9a110cc1f06c6 0x17941528ce91866 0x2cc4350864d0bfa))) (q (q (w 0x53a18cc11d1136 0x4be6808003025e 0x4746538c1b0915 0x306e6468ca6829f) (w 0x1e8a619cc590f45 0x340621483ad19b2 0x4be09780b710da 0x4be09780b70f05)) (q (w 0x9f206cc0d913c1 0x21dc0d78ddb81ea 0x33944454ddd8f06 0x181446c865c9bbf) (w 0x197632086471202 0x98c32e8b4f0f45 0x1d8c13e827501ba 0x21dc0d780031bba))))) (q (q (q (q (w 0x3745274ddd816e 0x4943d14de184fa 0x377605b8ddd1bc7 0x30ce21483ad1865) (w 0x11f2097c12f1bb9 0x48469c4ddd8652 0x16ee63685ba9bcb 0xccc2d782c115e9)) (q (w 0x24c19683270d12 0x564636826900da 0x3d44b88dbd04f2 0x23943b345af830e) (w 0x27b64f689e095eb 0x27b434885410401 0x1e12100c50b13c2 0x16bc62689ed95ea))) (q (q (w 0x7e448d85868b5f 0x27b40c380f502b2 0x16be0978c4d0b5e 0x1e644dfc429137d) (w 0x27b6472879311ca 0x14ac61f4af58b5e 0x31643c94de789d6 0x12846f388669bd3)) (q (w 0x157c13386eb043a 0x166c6de827704c6 0x21bc4508da70d7e 0x2fc416080f5075a) (w 0x226c22787928dd7 0x32fe1e482cb197e 0x27ac508870b121a 0x2d7434c8429075a)))) (q (q (q (w 0x1a4c65f83ca921b 0x24342a084af0d8e 0x10a44fa8b5d0d32 0x6840d586eb1072) (w 0xc1d68af51bb6 0x1bae2d784a9025e 0xb0421483ad0401 0x1bac3b987790403)) (q (w 0x99c5df45af8b5e 0x2f1c3cd46eb843a 0x1aaa486c0f511ca 0x25c4486887909c6) (w 0x3d4626818718da 0x8ec11c89b8921b 0x81c0368a068473 0x32f42ab82e10472))) (q (q (w 0x33c44388de7039e 0x1e6a0e7c5650732 0x73c17489b5089e 0x1bac43c88650852) (w 0xeb46ed81ab035e 0x20ea0e7c0f51b7a 0x24344f681cf19d6 0x73e2d7812f01ea)) (q (w 0x1c1411cc8db1aa5 0x12f466784ba8477 0x1dec2768a610aa2 0x73c13e80f9078a) (w 0x1e6a375c12f0b5e 0x6bc3bd490d91ca 0x73e2d781cf0dd6 0x16be174868d0799)))))))) (q (q (q (q (q (q (q (w 0x2cea346c47d0929 0x11146f246eb85d2 0x22344478c350616 0x26e61d6830705d2) (w 0x17ca4f6c6570dd1 0x1b1c4ea83110046 0x1a5c2588121024e 0xeb425082e91926)) (q (w 0x30a42584af58582 0x2f1e66c8792977f 0x1e6a614c51709b9 0x2e5c1414c9399b2) (w 0x173c3488aad0d8a 0xb04285811d079a 0x2e5e1d6883d0eba 0x16be1d682c10b5d))) (q (q (w 0x1c5c43e861d1505 0x163428c85a50b9e 0x12842d7875313ea 0xeb413e80dd172e) (w 0x16be0e7800303b2 0x187646c871d1aa5 0x21c43ad82e9194e 0x73c1d685af1076)) (q (w 0x145c63783108b5f 0x127c0d285a5004a 0x27ac6ac84ad0c32 0xb042c6850b1b4e) (w 0x28b4362870f06ce 0x1a2c348869311b6 0x7641d682c1079a 0x21f609784eb0006)))) (q (q (q (w 0x199c02382f51491 0x3b407f8a190d12 0x1dcc216842508ba 0x27d42c68a110b9e) (w 0x9f406e887d0ea6 0x130c0e78003075a 0x98c13a45af8b5e 0x9f406e865d0506)) (q (w 0xc2d7875b023a 0x47441245af839e 0x1d9442288171102 0x23043ae487d875a) (w 0x1a4430386c506de 0x9f406e83cd0d2a 0x5aa508c2c1075a 0x166c33c416b8886))) (q (q (w 0x5ac44d8a7f0d32 0x9d4131855b04ce 0x4741d6827d01ba 0x28443a9883d0942) (w 0xa120b5c87d0b7e 0x98c0dd83cd1672 0x9f413a8a7701ba 0x160c3b28817023a)) (q (w 0x5ae1d6816b09d6 0x33c41748cd504f9 0x20ec43c875b0b06 0x73c09785af02d6) (w 0xe642858a2682d7 0x1d743ac84a105d2 0x36621480d88b37 0x47428586cb10ce))))) (q (q (q (q (w 0x166e16083ad0b36 0x20e408e84291bc1 0x16be1d6859b0ea6 0x1b2e61a88f51385) (w 0x1d6c6788429023a 0x13ac2d7883b10ca 0x4bc1d6816b0b0e 0x1d720b5c32b039e)) (q (w 0x2dbc16445af95ea 0x31d467088db0dbe 0x1afc452842d084a 0xeb42858da71142) (w 0xc8a43ec58d0582 0xc43e48f58c46 0x188c171880690fb 0x1a4c1838ca7079a))) (q (q (w 0x1afc363842d115a 0x47434b8da71142 0x201e16083ad0b5e 0x179445680e11b69) (w 0x10b42128dd908be 0x228418c86c90d7e 0x1d9408e8dd71b4e 0x21f440384eb0b06)) (q (w 0x73c0978003075a 0x1cba18cc2c108fe 0xc62397c6950a92 0x1afa18cc16b0342) (w 0x201e28c8c9d1b9e 0xa1c653805519b9 0x1b2435f85e5115a 0x1904141487d823a)))) (q (q (q (w 0x12bc1e3854915d2 0x37c070887d1b4e 0x2eb243ec11d075a 0x1b1c2f448a1823a) (w 0x117443e88a10c8e 0x4742c688070b9e 0x35641638bbe8bd3 0x38431189e70646)) (q (w 0x17ec1e5480781be 0x1e041778da1100e 0x1a4c3868ca71136 0x1b1430388ad12ae) (w 0x327436486bf0d8e 0x160c275883d0942 0x4744fa85e9108a 0xc1d683190ea6))) (q (q (w 0x5ac0d081cf025e 0x2ab45de82828633 0x71c67045e9823a 0x329c35085e5050e) (w 0x17a415d8d6b1a72 0x37c2e7845d08ae 0x17ee08e83ad01ba 0x169403b852119e9)) (q (w 0x22b446d813f060e 0x47434a868b0c0e 0x1c409d86a09423 0xf346b58d39194e) (w 0x115c1438b0f1422 0xeb42e7865d08ba 0x4ee2c6811d03b2 0x17ec09d861d1869)))))) (q (q (q (q (q (w 0x64209dc11d075a 0x38408e869f0396 0x30d435085e505d2 0xba452483ad023a) (w 0x21e42c18cf10bf7 0xc6441d875b0276 0x4ee0e7812f0006 0xc6606e85e90b9d)) (q (w 0x18942d28dcb0511 0xb8c22b85110646 0xc1c653889b096a 0x179445688db0d8a) (w 0x1a5434586910a92 0x163418c83cd127e 0x16bc08e86971a2a 0x159c0d08003075a))) (q (q (w 0x13ac2cd42898582 0x4bc0ec82890b0e 0xa260e7813b02d6 0x12844478781100d) (w 0x1a643668a4f193e 0x161c2758b5d107a 0x10a441488450aca 0xa243a98839023a)) (q (w 0x6840978003075a 0x5ae0e7813b02d6 0x15942c386cb19e1 0x26fc214811d10f2) (w 0x5ac41d88650eb6 0x73c09783ad0276 0x5ae2b3822e8277 0x36d20e7c1c906d9)))) (q (q (q (w 0x104667422f915a 0x9e4020c4bd0976 0x161c144c5510aaa 0xf1409d84ed035e) (w 0x72c34f412f825e 0x15142d2413b85e2 0xc662f288db0506 0x9f413381ab0439)) (q (w 0x191c587458384ee 0x5022cdc5d71142 0x72c64645af9aca 0x293a2f4c64b05e2) (w 0x724264461d8852 0x143c49446258a3a 0x5640c5872a8c97 0x289c03680dd073a))) (q (q (w 0x1f442508a8f192e 0x20043fc83ad1006 0x23943c6469793fa 0x16fc365c80b0d3f) (w 0x1a5c27587818b12 0x2dc40487ff0a16 0xe644dc46979002 0x2dc40484eb1006)) (q (w 0x15c28b8d12900f 0x824123823703ae 0x2b6c40141d7840a 0x8140eb81bb03a2) (w 0x24c5018a7483af 0x6840eb423780da 0x255c05b880917e2 0x1a4451688070dc6))))) (q (q (q (q (w 0xeb44f0868b115a 0x1d3421482370006 0x127c4f741d7825e 0x278434886c503ae) (w 0xeb43a686970852 0x4bc4fe88010ff2 0x13ac412880283af 0x10cc21d801c846f)) (q (w 0x8dc3c087fe8d2f 0x20044fe81d7023a 0x4bc05b88090ff2 0x1ac40a74237875a) (w 0x1a2c4808607115a 0x10a44f0814f8d2a 0xeb440081d7046e 0x1b2a0ebc12f0ff2))) (q (q (w 0x93c3254237989a 0x322428b8d130a6e 0x26e42408803088a 0x28b437186b11a42) (w 0x1a2c3488901115a 0x2dc40483ad0792 0x122a365c3990852 0xeb461a88ad0d5e)) (q (w 0x34d46c947818852 0x1e04090812713ce 0x10a43fc88030fa2 0x142463285368f03) (w 0x1e046448c830a2e 0x1b2c15c82bb0586 0x8dc3ff84290732 0x20240eb87f90006)))) (q (q (q (w 0x2c3a097c0b7025e 0x4ec3508d390bca 0x75e08e83ad186a 0x53211bc93d0791) (w 0xf2411b86930a82 0xa92365c50b029b 0x12842f4478193da 0xf340128a6a8bd3)) (q (w 0x188c2cd82cb127e 0x4ec250842d0646 0x35c22cdc3ad023a 0x8b467a48078b3a) (w 0x4bc1468ce4904b 0x374464488f816e 0xf3407081909143 0x1a8434c85e51202))) (q (q (w 0x4ec2cd82ef194e 0x166e212811d075a 0x279c0e380711481 0x10942168d591252) (w 0x19f4598866c927b 0x24f41c582e308be 0x47406f80e10f46 0x210c1608dd9016e)) (q (w 0x21f249ec0b70ec6 0x203c22f861b034a 0x362243ec0e10a16 0x22b41438ca700aa) (w 0x368438887050bca 0x88608e8221063a 0x1c142f288cb13d5 0x47444d8b310d42))))))) (q (q (q (q (q (q (w 0x21f42f486229197 0x88422c845f0646 0x88628583ad01be 0x88450b8bf31429) (w 0xb1c285811d1196 0xeb436582cb0582 0xc47d8763127a 0x2dc097828d03b2)) (q (w 0x14fc1af85388597 0x21dc44782ca86bf 0xb2e097828d016e 0xeb44f088f1060d) (w 0xf2439784b08bd3 0x1d8c08e8c328963 0xa340ec80b711f6 0x532165c2cb025e))) (q (q (w 0x1e8a0a6c511058e 0x4741d6872f91c6 0xb8c68b8db890fb 0x1a843038ce8911f) (w 0x35644f3830700e2 0xeb4397888f183e 0x10b405b8763023a 0x3841e38843084a)) (q (w 0x2dc146876301be 0x37646b58a488e5f 0x238e05b84250ec6 0xc8c02a81cf1a99) (w 0x238c3d1845f1492 0x1cbc32e8287161e 0x1d8c254811d0006 0x109421680b7051a)))) (q (q (q (w 0x98c450827a839f 0x226c35085e50506 0x1d8c0d781cf023a 0xa1a0e7c0b7051a) (w 0x17943718191104a 0x29bc34a869100e2 0x64607080df0792 0x964397caf30281)) (q (w 0x2dc3d1482580fa 0x75c0b7887e9143 0xe1c0c881d78572 0x209439f8189092e) (w 0xeb4450845908be 0x110c436811d03b2 0x2dc43e48a1816e 0x238e14687a290fb))) (q (q (w 0x1a2c1c985e5045d 0xeb41e481910d2a 0x11640eb80e1023a 0x1c241ac887d11c6) (w 0x76445084330876 0x64614680b710da 0x151427484a513c9 0x197454f828310fe)) (q (w 0x6bc254811d0322 0xa3405b87630f06 0x9ea0c8c1cf0006 0x3742f2828304c6) (w 0x64444d8a7f0d42 0xa343b181af023a 0xa3442181cf016e 0x75c1e44191816e))))) (q (q (q (q (w 0x327c05b8843029e 0x4741d68c510896 0x1d8c00181910852 0xa920a7c0b7051a) (w 0x73e1b68191849e 0x4bc47d814f0595 0x2a520a7c1d9016e 0x34620ebc30705d6)) (q (w 0x75c311832305c6 0x1afc40341d7875a 0xc8c30d888f1662 0x75c03886230ba6) (w 0x37c212842d075a 0x8820ebc3c701c2 0x10b4110c78d11ca 0x23ec3a681d701c2))) (q (q (w 0x764001812f016e 0x13467a41d7829e 0xa940a0828716fe 0x1a8432685fd0bca) (w 0x166c0eb889b1662 0xc06f80e1078e 0x76447d874d023a 0x75e0a7812f016e)) (q (w 0x1954117c1911251 0x232430283630597 0x10940eb813d1492 0x1d3408e8003085a) (w 0x4bc05b81d911f6 0x12c20ebc14f1002 0x174c362861b034a 0xb044f085e90d22)))) (q (q (q (w 0x53411044b1875a 0x37c07084b1075a 0x4bc47d874d023a 0x2dc0a781d90006) (w 0x76447d874d1196 0x293c0a7812f016e 0x1d3408e83ad03ae 0x4bc05b81d911f6)) (q (w 0x5020a6c14f1002 0xb744cc41d7979a 0x12c651683128443 0x202a2cdc14f0d3d) (w 0x2dc40484ed1a1e 0x5340a787ff0b36 0x1e322cdc429029b 0xeb42cd85e998b2))) (q (q (w 0x23ec3a6811d029a 0x53c05b81d9025e 0x6bc1448946825f 0x10ec6be414d89da) (w 0x11bc23a8708829f 0x536146814c8b37 0x338a11bc2c1046d 0x1caa34fc4330d2e)) (q (w 0x201e0c4814100fa 0x270243ec15b02fd 0x11741718899130a 0x2286127899a911f) (w 0x1772164c24f0591 0x21443c948c98a52 0x1b2e16086ca90a3 0x24a2465c66f0cf9)))))) (q (q (q (q (q (w 0x161a471c42d084a 0x120c44648f189da 0x250439344838732 0xbbc68f493d91c2) (w 0x2dec393493f85e2 0x8724c2c125089e 0x17b24dcc25d04b6 0x24f43d145ed8c2e)) (q (w 0x26fe27585808c2f 0x24ea4e9c9d307d1 0x65c5fe49e58736 0x28561548d389423) (w 0x138250bc5211251 0x643444a4980ce 0x24c2535c01d0026 0x2a9464e493185d2))) (q (q (w 0x29fe227878a94ef 0x2a0e01b80350979 0x14ba54accd90f19 0x16a4098871f0a92) (w 0x14be0c3849c8263 0xba37cc1870df1 0x106c3c6402f8586 0x2a9659885fc953f)) (q (w 0x8c5b289d715d5 0x2ab628d8d6e93af 0x231a51bc0f3146d 0x21c4174af38a52) (w 0xab6156899495eb 0x2a822f9c0030be5 0xc06442a98552 0x26561558cdc8193)))) (q (q (q (w 0x192a2c1cdbd0b05 0x13e4697464b89f2 0xaae155893e9543 0x2ab209dc1270275) (w 0x724118493f89f6 0x2ab608b8c588463 0x2ea227cc4f91981 0x33643c54b398102)) (q (w 0x4c628c813096f7 0x347a5cbc9010425 0x2dc25d6c39300f2 0x221c0974bbd8746) (w 0x2f3603e8142977f 0x132a5f8c37b1b5d 0x1e45374be197c2 0x2eb41884a6f8726))) (q (q (w 0x1e442fe4bad8616 0x149e36d85268f23 0x24a236dc24719fd 0x15245254bf38b22) (w 0x1cba60dc11d1836 0x9546004c3380f6 0x31be0e189ce98cb 0x8624c8c11d1321)) (q (w 0x23420f4c39f03d2 0x2614227812519a2 0x26160468150873f 0x12942738529187d) (w 0x2b260e18ac898eb 0x16ba462c8c50549 0x194445888ad0b9a 0x93c1b645af8c9a))))) (q (q (q (q (w 0x325e2378b70991b 0x2f6a65ec7270f31 0xfc1f04bdb85c2 0x330616c85e3197f) (w 0x5ea667c081171d 0x2652668c09b0202 0xdc42724cd586c6 0x12c430149ff93fe)) (q (w 0x12c65e6807d073a 0x1bba66ec34705bd 0xc946ee4ce381de 0x6400e82b099cb) (w 0x33c616c82d3066e 0x2f7400e82b507bd 0x33d619b80190026 0x22a2451c8a30f29))) (q (q (w 0xb4267fc07105d6 0x46c67f42d18cb6 0x15cc62389c28237 0xf401b80bc8cb7) (w 0xecc1f44c4785be 0xac4eb4cff88ae 0x27a41c084968057 0xf416c81ef19ea)) (q (w 0xf6c1dd83e105aa 0x95412c872893af 0xd1c1ba801899eb 0x34be148816a9a2f) (w 0xf62542c5091509 0x22b45124d358776 0x15e437f86f30bca 0x22c44568504944b)))) (q (q (q (w 0x34e61dd85628a0b 0x2f2e13280cb1795 0x1612347c20d0d1d 0x258c1894d4d8522) (w 0xa142a38be09ad7 0x306c2a58be19496 0x35be0928a249837 0x15e437f85e51979)) (q (w 0x35f606e85ea997b 0x70c60dc11d1835 0x70c1748c1a9b13 0x74c17e84e49b27) (w 0xecc68f452d8a5a 0x36be61a8b0718be 0x33a26dac0cf020d 0x79a6decb310bfa))) (q (q (w 0xad26e5c25512b2 0x2a9420d4337866e 0x1c9c2a58c348837 0xb846bb4aa5824a) (w 0x17f426f88b1115a 0x47452081410376 0x373e23a849a9aef 0xcd26ebc1030e85)) (q (w 0x76c64e4dd9824a 0x141435780aa83b7 0x378603f8a069bbb 0x1aba6f2c2470185) (w 0x150c63e4de78a0a 0x2d7c3d648cf919e 0x1bcc282878a96bf 0x30340bd4c7d8aee))))))))) (q (q (q (q (q (q (q (q (w 0xbbc4754c0d96c2 0x3dc1f04deb8a36 0x130425284f29bdb 0xae428481a1097e) (w 0x1fc49d853f03ce 0x14143d2493b84ae 0x1cf6090873c9bdf 0x35e26f8c04d13cd)) (q (w 0xe645a34df385d2 0x2d0e5a184b89beb 0x37de01280270969 0x37e61a583470971) (w 0x336a6fdc5050de5 0x62c24b4cdb8a32 0x37fe49287649bfb 0x1b6258fcb1f1869))) (q (q (w 0xed45e74e01820a 0x380e1c9880e979f 0x336e4ab88db19b5 0x3816456811d163d) (w 0x2ff2703cdf30af5 0x2302704c5550abe 0x31fa705c0dd0c0e 0x2cf45754de79bce)) (q (w 0x28b4523839904aa 0x341c5934b3d8dc6 0x1b43928158964f 0x37662308dd88e4b) (w 0x15d2360c2c10d81 0xe6441f4937926e 0xee41fa4e0d968e 0x2ee61608bb89c1f)))) (q (q (q (w 0x1ff2669c39919a5 0x1db2708c78d1546 0x6f46cb4e13851e 0x137445e84da9b2f) (w 0x31a62308c68917b 0x2e5270ac1151731 0x1f45c84cb5996a 0x5045c583129c2f)) (q (w 0x1bfc37e860713aa 0x27f464d88009717 0x38664528b949937 0x139270dc2c11729) (w 0x38762b783f50aba 0xc0a70fc55d07e9 0x25a2710c3710032 0x34096496988e2))) (q (q (w 0x389604088929c47 0x389e2de8375074d 0x3840a18027079d 0x1ac448086bb0c0e) (w 0x14a417c88209c53 0x504011813c9c57 0x72c1788c1a8047 0x2c3c01185d69c5b)) (q (w 0x193432888b10b9a 0x30ac3088ae69c5f 0x2c024c049009a 0x2f2c0118141167e) (w 0x141420d85fd0d5e 0x1222308c11d089e 0x17f435781410172 0x50205cc11d1662))))) (q (q (q (q (w 0x2c3c14380231be2 0xe5c35d85e50c0e 0xdb405c844b0646 0x327c152824d1336) (w 0x13468f40b9823a 0x112c0118141072e 0x17344828b0f050e 0x194432a88b11662)) (q (w 0x47464f80b90c9a 0x129427384da8173 0x135c446424d8ace 0xf621cbc3ad1c36) (w 0x341a26bccf1086e 0xcf4494488d8ac2 0xc8a19ec2550a7e 0x9c1564b318846))) (q (q (w 0x50c1e783cb0096 0x32dc5bf404b827a 0x33ea65bc94f0aee 0xa1c0118141009a) (w 0x17945878607196e 0x2dda68fc5770dfe 0x15841fa4b7791da 0xad41fa4e318aaa)) (q (w 0x2ec400f4e338566 0x38d620f84290d52 0x9da49dc39d1275 0x139c25e4e379232) (w 0x1fdc1d98a189c73 0x143c456836707d2 0x16346a588b90d5e 0xba44c047f78732)))) (q (q (q (w 0x352e49f85369303 0x1f9271dcc1d1251 0x67c2704e3d93a2 0x11dc6dd4e3f8336) (w 0x9543404e4188f2 0x39164e386809c87 0x38a723ccf105bd 0x38e0cf819b002e)) (q (w 0x9ea479c8f308cd 0x6743b487ad01ea 0xb4c28a47698332 0x1d263b487489c93) (w 0x1da661782e50615 0x28ca617cd0705bd 0x70c1308575176a 0x28ce20f89ea84c3))) (q (q (w 0xc0a610c4431841 0x6645264e4b86e2 0x1e046894a4d833e 0x12ec52685149c9b) (w 0x9544d58a08949b 0x28265a589289357 0x1f3c3d8842b0b3a 0x93c37d86e30806)) (q (w 0x15ec37f8657054a 0x2d2e1cc8c530cb6 0x1a02721ce431c99 0x139427582e11356) (w 0x5c008801b09ba 0x26ae3a4819f0336 0x4400d84eb1c85 0xa347224e43802e)))))) (q (q (q (q (q (w 0x2d7c00b80110036 0x1f5435d86570f5a 0x2fa413c4e459696 0x393e0cc8017033a) (w 0xa343df8d930d01 0x1eb45f48e4f121e 0x270c21486a9083e 0x6c00887491c8a)) (q (w 0x393e5a587d5002e 0x2b941dc85ab1519 0x145c72180e31c7e 0x393c3e585671356) (w 0x39144e184290d52 0x67400d8b4b0faa 0x8540cf80170022 0x6641078a4c81c7))) (q (q (w 0x1b0448547cb833e 0x227a3eac3990852 0xffa485c2bb0a1e 0x236c63049ab825a) (w 0x131a526c5750de6 0x2fda5a5c4c9184e 0x38c3db4c278846 0x38fe21c83e081c7)) (q (w 0x2a32721c47314ad 0x29cc26e8e459a1e 0x1382727c56709ce 0x67c0cd84dd1c8a) (w 0x38c3e18567042a 0x19bc2a38b969c8b 0x1eec16089fb151e 0x67413d80dd17d2)))) (q (q (q (w 0x1d2404080170332 0x1a24170850b0f5a 0x1a0c72284eb0d02 0x85407187c31c9e) (w 0x4400d819b033e 0x1e040f947bb802e 0x1eec27282550a2e 0x1a0c72284eb0d02)) (q (w 0x8540cf819b1c9e 0x4400d80e30f86 0x1e220cdc567002e 0x6c152864d147a) (w 0x70c3a480170022 0x2d7c146868104aa 0x4400d819b0d7a 0x4400d86ef002e))) (q (q (w 0xd1c062419b802e 0x31210ac2dd06a2 0x12fc28a83570696 0x22ca10ac189042a) (w 0x5c00f434b8386 0x85200fc0110036 0x85614b81fd03f6 0x1a2410a8bcd0de1)) (q (w 0x15ec37f8607026a 0x1f2c5af827b01ba 0x67c0cc819d041e 0x20bc00f80e30f86) (w 0x5c00d80110336 0x43c6fb8cfa833f 0x2e640a18dc10232 0x1bfc30387cf0f62))))) (q (q (q (q (w 0x20bc2bd86f5114a 0x5c00d80110336 0x6640ce8ba30a16 0x5c008801b0d06) (w 0x10e45b6419f833e 0x38c3e1819f041f 0x9ea071c01f0e92 0x67405b86a90206)) (q (w 0x20bc07187bf0332 0x5c008801b0336 0x13409f401f803e 0x4400f86ee81c7) (w 0xfd2008c0170036 0x139435e40178ad2 0x11cc719401b8376 0x1e2200fc56d0022))) (q (q (w 0x110c4d54199822a 0x6762218e328337 0x3d40c2815b02e9 0x184c6e6843f02fe) (w 0x1e2409686bb1586 0xfec221810b090a 0x346c71a856d07ea 0xac471a81e90de2)) (q (w 0x7c68d82b50566 0x441938333065a 0x2c645f6415b8dde 0x856287859e833f) (w 0x28d463085170035 0x4415982b71226 0x6e152864d11b6 0x15a40088255033a)))) (q (q (q (w 0x33ea0cec15b0d56 0x5040118b0f00e2 0x66a14bc5cd0c86 0x4d400882b50566) (w 0x13ac26d419b8ad2 0x16a463085170d7a 0x16a600882b3056e 0x15a41fd810b052d)) (q (w 0x93c2d4871914d6 0x674340819b0036 0xccc153867f0ad2 0xad4193832d0566) (w 0x6e0ad86ab0022 0xa9c33f81991a3d 0x242a00dc01b105e 0x209c3554199885a))) (q (q (w 0x3d46e6419b82b6 0x62c14881590dde 0x95437886810126 0x2d5432682a504b2) (w 0x44193832d0666 0x42c23d819b0e12 0x1aac15a82b307f6 0xc9c00d89f902b6)) (q (w 0x110c0088333065a 0x20bc52686bc8037 0x110c00d85690ade 0xa0a00dc15b0d56) (w 0x1bfc2a285e51766 0xacc47685751186 0x56c355801b0022 0x56c2b4870882b7))))))) (q (q (q (q (q (q (w 0x6c719856f0d7a 0x44199832d064e 0x37c07085d28037 0x136c120853082b7) (w 0x199c5a5419b89c2 0x9062148480833b 0xf7a2d4c43907b1 0x5aa1efc41f17d2)) (q (w 0x159447447b1851a 0x22b44ab8dae8f77 0x1f0c35789c28f87 0xb1415e811d1c5a) (w 0x142c2508399144e 0x346a3e1c3df05d2 0x13b434187c3189a 0xa3434482a70f76))) (q (q (w 0x2aec36c87b10d7a 0x6c5e0812f0d52 0x19fc1998327065a 0x1eee00882b1056a) (w 0x27ac5d384ed1331 0x26f438283d9083e 0x1eec355858d0a32 0x1ec435e82e9056e)) (q (w 0x2aec36c811d0d12 0xad433f812f0d52 0xcb400d8bc10562 0x1eee0088333064e) (w 0xac415a8be907b9 0x2cf430147c38022 0x320c5d347cb8282 0x84a3e7c5090a16)))) (q (q (q (w 0x23a61d68b391486 0x23b66ac873d0505 0x23b41718db91381 0x369c25681a30a92) (w 0x17944568a2d0d8a 0xb0434a868b0d22 0x22b45bc8dc691db 0x19f4337866d114a)) (q (w 0x242e1d682e30716 0x129c13b810b1645 0xc1c31189f9051e 0xeb415388b1115a) (w 0xa3c4fc49ab81ba 0x19b46bd862315ae 0x37448583231356 0x37340c488ed079a))) (q (q (w 0x10a421684251a36 0xa9c33f8751083e 0xb0455586f1075a 0x159c5fe84e70d06) (w 0x1eec34082b3056e 0x1f0c35482b10f9e 0xc9c196801b1782 0x1bc634480110666)) (q (w 0x346c6e689ab0645 0xf34214842d1216 0x1afc36386930792 0x1bc42a0858f095a) (w 0x2ff427386830582 0x19fc15b85670f9e 0x1a0415982b1054e 0x1a245e083ad0f76))))) (q (q (q (q (w 0xcb419383330036 0xade3e186a90022 0x1aac253810b150d 0x346c6e68c4d01ea) (w 0x27e414781c30852 0x1eec34082e91b12 0x1f0c35482b70d7a 0xc9c344801b1782)) (q (w 0x1bc60088333065a 0x48450a86731759 0x2b24339c3ad024e 0x19fc241844b088a) (w 0x1a0417483ad054e 0x1aa415b86bd0f76 0x1a2400d8bc10f86 0x44199832d064e))) (q (q (w 0x115c33947cf8de2 0x1aac4678a8708ba 0x1bc43e78d1b189a 0x70c6c489f9051e) (w 0x1aa415b86bd05d2 0x19fc3dd86810f86 0xcb400d8bc1054e 0x1a240088333064e)) (q (w 0xe6436088ca854f 0x19ce15386ee856f 0x27aa33fc51916a1 0x2dc35482b507be) (w 0x2f042b986f5116e 0xccc193832d0036 0x5bc3418673105e 0x2eba0b7c0110562)))) (q (q (q (w 0x2f0435e816f023a 0xccc193832d0036 0x1a04339882f0022 0x2f042b986ef1be6) (w 0xccc193832d0036 0x1a24339882f0022 0x33a43c4416f8db2 0x2f042b986ff0c0e)) (q (w 0xccc193832d0036 0x204339882f0022 0x5be36c816f0d12 0xece1d98da107cd) (w 0xad41588abb0ddd 0x6c5e080b70d52 0x441998327065a 0x5be0b78673105e))) (q (q (w 0x1f7a1efc4710fbd 0x150c1f5467388da 0x5042d181428d07 0x1a262c98d388b47) (w 0xeb41e489a31abd 0x150c2a082368d53 0x1af612482a4846f 0x1ae211bc2370b3d)) (q (w 0x1cb236cc0e901f2 0x24435c46f181ea 0x2c34005472d8116 0x362c40547898006) (w 0x2d141ee47bb90aa 0x1f3e13e87c39a0e 0x240445284f70791 0x232e24985c289ef)))))) (q (q (q (q (q (w 0x351c654856111de 0x2aea485cac1051e 0x242c42a49ab985e 0xba467c490b9016) (w 0x26f428584ae937b 0x12841d583b910c6 0x220443c884517a6 0x1e124dec28d02d6)) (q (w 0x6844de89c18206 0x202c42a81af035a 0x26f6445890b0eca 0x22a622582e31151) (w 0xe4451ec42b0915 0x2936011800a9487 0x2a1e4408d931089 0x237a3ddc7bb0f09))) (q (q (w 0x79a46fc1c30942 0x211404082551352 0x242c3b289bd0fe6 0x32fa485c88b0342) (w 0xddc05d49a98086 0x9540f04377818a 0x2b2612a8e4c937b 0x2c8e0e182e917c1)) (q (w 0x3ec01a8ad51351 0x26062278980968b 0x1c1e22583890e0d 0x242a5a8c5771215) (w 0x6bc3f98845199e 0x24943b2880b01ba 0x249453283da924b 0x1e125afc8550772)))) (q (q (q (w 0x122c1cd8741030a 0x5445a886fd120a 0x10c5f783db083e 0x249442283b907ba) (w 0x2db65af886f10aa 0x2d4437e89d515d5 0x21141dc83dd0572 0x2d7c4378855124a)) (q (w 0x33c25afcb6d00da 0x1ebc1fd840d06f2 0x202a5b6c56f0772 0x50404087f3035e) (w 0x21145a886ff0c0e 0x2d7e5af87650216 0xe641858bb50901 0x2d4437e89d5120a))) (q (q (w 0x2d7c20f82b9108a 0x24941dc83dd07b6 0x29944374b5190aa 0x21541dc83db16a2) (w 0x1440a04925924a 0x29245fe4b5180e2 0x2d7e62281709493 0x29ee2b782f914f5)) (q (w 0x60644084a10301 0x2e5e1dc843107b5 0x202a593c3b9164d 0x15bc1fd82ff17ea) (w 0x60459383b90fb2 0x249415c88790342 0x2c9a0c0c8551216 0x42c5f78765195e))))) (q (q (q (q (w 0x242c42a80430302 0x107c0ca4181924a 0x6041dc81a107b2 0x242c492887910aa) (w 0x1c408c8b908303 0x33c06a8170832b 0x2c9e2088166924b 0xfa41f583310435)) (q (w 0x2e8e57e890a8437 0xd045d7ccb71251 0x221c6b384b31b42 0x1bd445b88a51062) (w 0x68440581af10f2 0xd8c2a48ba30fe6 0x474468854b07d6 0x218c2bb86f3115a))) (q (q (w 0xc6a259c90b0302 0x218c2bb86ff0bca 0x12ca18dc90b0302 0x6bc43c831b0a16) (w 0xc6e5d187f31016 0x1bfa259ccad0911 0x24c3f985771082 0x2c4a420c06d0342)) (q (w 0x234603687f304a6 0x12ca5d1c7b31015 0x1aaa259c86f0736 0x23440fa808b1746) (w 0x68401a88410e82 0x21066fd857683eb 0x23460ac828b1015 0x241425980f7030e)))) (q (q (q (w 0x7d442285770dfa 0x21540c0831b0eca 0x2342259c7851216 0x3dc2598741030a) (w 0xc6c3b2878503ea 0x2922259c8551216 0x70c5718881096e 0x1a42a9855d02f6)) (q (w 0x1e943e688ef15ce 0x5640a883e1052a 0x1fcc07b87d90872 0x21bc6f78862896f) (w 0xe3a25bc863096e 0x31fc6768c130846 0x1e9465687410156 0x221c0c3818510de))) (q (q (w 0x5ea1c7c8631062 0x24143d280ab083e 0xee01d85770dfa 0xec43784391351) (w 0x1794482838f096e 0x1bfc37986fd0cae 0x3dc0fa84b30aee 0xc6c3b285710f0a)) (q (w 0x242c42a818110c6 0x2ae236831e8077 0xf6a0c0c4a51c71 0x3dc71f41f5886a) (w 0xef407883da8637 0x3442a7841c871f 0xee45cb80ab08da 0x345426a824c81a3)))))))) (q (q (q (q (q (q (w 0x22740db44b3894a 0xf742498d4e836f 0xdc40f44b79986 0xc6c636815907b6) (w 0x14ea26ac1870872 0x31b415880d70f86 0xf6c55d849302a6 0x32e425b481f97ae)) (q (w 0x41a25bc81f168a 0xf6c6618db501a2 0x1af2068c3bf0862 0xe441c481078c72) (w 0x195435d848b1632 0x207e21486050c0e 0x924418c399120d 0x2d3408985d30852))) (q (q (w 0x207e40f8b1b170e 0x227621488d5182d 0x1102468c12907f5 0x36ea485c325065e) (w 0xdce20683730692 0xf6a55dce250911 0xf1420f8b459232 0x2e8e07b876c972f)) (q (w 0xf841a3852f0ed9 0x11d46dd84371746 0x1ee25d9c3bb0b7e 0x222418d817b13ae) (w 0x1f1c3b6872b1232 0x1fe41e2871b0dc6 0x2a8c3c647b99002 0x1ee445b8a3293af)))) (q (q (q (w 0x202c2c689d70e2e 0xee43fe88011766 0x28ce1698d0c93af 0x202a5d9c4311b75) (w 0x363c0d44bc1958a 0x7846b38025185a 0x179431888b703ca 0x9546cc86e90dbe)) (q (w 0x15246164bcd8386 0x6a430a85d10c4a 0x255c0f281e1004a 0x1ba436e85e50c62) (w 0x36ea5f0c1c304aa 0x2d4a5f4c3a50746 0x1fc0f28a470ca6 0x10043fc8be90e56))) (q (q (w 0x1fd45f08007127e 0x70c12a84a9100a 0xe1c5e6850f070e 0x339c40184a9100a) (w 0x11d4098880a8803 0x10ec21984431b76 0x70c200852f0936 0x10060c38ce71006)) (q (w 0x1742297c4ed14a9 0x100430a859d0a06 0x784012876d0352 0x191452386e303ca) (w 0x200c0e184a9100a 0x14bc3ed825519ce 0x310417d82428803 0xfe41fb8559118e))))) (q (q (q (q (w 0xa1c3fe810b08e6 0x1f6c0e1840115ce 0x159467388030a5e 0x259c40544018f1a) (w 0x14bc3ed82550802 0x4c2200cce71006 0x202c3fe878d08c2 0x10042c08d0f0ad2)) (q (w 0x14bc40187db0386 0x70c4d6440199ce 0xcfc67045038a32 0x42c29e853907de) (w 0x24c1038157048e 0x151c0dd81c90316 0x105c33f84cd0e56 0x20143fa87f90fa2))) (q (q (w 0x1b8c34d85190986 0x161c2b487fd0e36 0x1f6c276857111f6 0x179438c86cf0a06) (w 0x16fc4058d530e3e 0x302404a433f8802 0x25600d80e702a2 0x10ec04a80f314cd)) (q (w 0x2560c380ab1b76 0x5ea073c43b14cd 0x36ec4cc8433007a 0x4a40a3801b01ce) (w 0x337c5fe82f9012a 0x139c2528d2f0ace 0x200c3728e13030e 0x83445e4095867e)))) (q (q (q (w 0x177425d837b0a2a 0x29240348999173e 0x1336073800f094a 0x6dc25d83571249) (w 0x1a426686ef01aa 0x34bc2b38a49028e 0x384c0c384e7094a 0x25419f88030dca)) (q (w 0x177453482dc836f 0xb72266cab917fa 0x2664266815101ee 0x139c2528d2f0ace) (w 0x200c3728e13030e 0x13360db8095067e 0x2514035820d1c9d 0x1294273834f0bba))) (q (q (w 0x144c6414503864a 0x1334192819b0a06 0x34bc2b384010b7e 0xcfc40184a509ce) (w 0x2a0c0a84095812a 0x61c0db809501e6 0x139c25286e51c26 0x2b1204ac33f1006)) (q (w 0x107c39587f9073a 0x3cc0a88031011a 0x2264201833c8063 0x22dc371871f13d6) (w 0xa1c32086450bca 0x147c290850b0b1a 0x10ba0dbc255014a 0x27ac1d884050682)))))) (q (q (q (q (q (w 0x229445b8679095a 0x99424f82830c82 0x6dc0dd8d9709ba 0x145c28f80310216) (w 0x61c052858d0a16 0x202c3ed8e1304aa 0x1fd46878d2f0b0e 0x254400847f100a)) (q (w 0x562018c5670042 0x824395803f0316 0xfe048824704b2 0x2c02059c2450165) (w 0x15c447d8813153a 0xc440180951002 0x6de687880b0b1a 0x2544008d9d1601))) (q (q (w 0x8140d08a768413 0x8243ed8091007e 0x142c6ce8acf0376 0x343c40581b71026) (w 0xc440180951002 0xbe45f388028063 0xfdc129807f05c2 0x11c40c581490e56)) (q (w 0x231c2858bc0807f 0xdc41ba825507ea 0x11c401f849b070e 0x15c447d80951002) (w 0xfe018857f0afa 0x1fec0dbc4390ed9 0x11d424d838714ea 0x2004570807f1016)))) (q (q (q (w 0x15fc3c6857111f6 0xfc3fe80950062 0xe0401c4205883e 0x2340f781510936) (w 0x94c1024039865e 0x15c447d80390e56 0xc42bf803f15a2 0x61c3b64039883e)) (q (w 0x2d4a01cc039007f 0x1a7a102c7c713da 0xfc3b680f301ce 0x386a01cc7f90072) (w 0x1db2104c70b0d86 0x1f6c395818b12e2 0x1db219ec25504b2 0x3134405433f81e6))) (q (q (w 0x234395839d158a 0x1fe401c833d02b2 0x107c400850b067e 0x27aa01cc03f012a) (w 0xcf62c6889911ba 0xea219fc0f3198d 0x1e9c51b817b0142 0xcfc0ac857f093a)) (q (w 0x3cc0c380390062 0xe62df8af28063 0x1b0c25685470ea1 0x2862c689eb0e16) (w 0x2d4a018c0310ed9 0x8143fc433f8cae 0x1272200c0951002 0x1f6a202c18b17d2))))) (q (q (q (q (w 0x10143958d4d0802 0x100640585bf0aca 0x1004202c43b0ed9 0x202c23784751b76) (w 0x1a6c44d87fa8803 0x1e3438c8439024a 0x100422188990eda 0x11c42028dba885f)) (q (w 0x1016206842f0ffa 0x27ac38288db12d9 0x25440084010b1a 0x3dc4eb83da885f) (w 0x10163b68405012a 0x294266c51f11c5 0xe2c3fc450384aa 0xb24471851f0a6e))) (q (q (w 0x1fd444c871b0dc6 0x1fec2858443100a 0x100404a8801080a 0xfc24c4401885e) (w 0x9543ed44058802 0x2b14625880309d6 0x126c1c38c4d1016 0x107c2008589007e)) (q (w 0x254400850b080a 0x202c1ba8d72885f 0xff45628dbb0b16 0x1db41c383490866) (w 0x23ec01f82550936 0x10042b8850b085e 0x101420f80951002 0x4ac09486ee807f)))) (q (q (w 0xb844c38802880b 0x1eb420283f70f5e 0x31a43dc87fa885f 0x1c6419e869b083e) (w 0x1ff43c68aa308c2 0xfc2df880b085e 0x25440080310802 0xfe21a8e128063)) (q (w 0x19c371874709c9 0x142c377869d00d2 0xeac2ae83bd07d2 0x20043fc8bd30732) (w 0x1ff422785670216 0xc43ff878d080a 0xd3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,202317522141225),(4,1914090322020401200),(5,3099350253504691224580),(8,163),(9,119860593524869),(10,1121522765482082451),(11,1121518367436062918),(12,119860593524871),(13,118207298977924),(14,119860593524883),(15,9408852905715328663684),(17,153933305790469),(21,3578997139463481761797),(23,1020088284738206932730942390277),(24,136904298627225),(25,101167217582213),(28,77078208519436541124829391),(29,139649050722388),(31,9187473964635824529561),(32,8560320698774942154901),(36,3468379716069084962823),(37,6896712543703496560642099014475796),(43,9187550532977523703905),(52,5050891988524046622991187893715076),(55,1261055727171215367),(75,756695457309204614),(80,38387379724398543164219460),(81,108313439240333),(82,69826371166256),(85,1108009218089869462),(89,131405465116806),(90,1108007568822427783),(91,8120885333),(92,3911146640623465078801),(100,108099036849946628),(104,68010157995618205814718616),(108,454916894383292489),(109,572017632325910608),(113,10330352335408188260359),(115,8301958159064376705157),(131,96717976684280812919078953),(132,999917328669024391),(141,423386198627786759),(151,92915846799445),(152,69825901346854),(157,56630687973383),(166,9445854487954815623337),(167,9150598491985956544632),(173,14942245541958624911366),(175,6420241645857810899091),(176,1121518367436087431),(178,74357424408490929508958342),(181,136904701313193),(182,572016533216935984),(183,9798992004),(185,20804984882),(192,1121523316177797284),(200,2621487),(201,1531277205459083284),(202,66525352632327),(203,131406002446470),(204,1711554781082394697),(205,76775866388575340004491462),(206,983032594112195068440603115592),(207,1010265461440143035058579062815),(210,160531382312964),(211,160535408869413),(212,160535408844804),(219,123709890928820),(220,1026915284316102788),(230,10847144907794660253702),(231,27450146922),(234,105014636109975),(235,2951807851951399550984),(237,886472666585048120431806390313),(239,176473696837640),(241,89471284000404110582022148),(244,6510313489),(245,1603340847750471748),(247,1013429776952729733),(249,202317522313264),(250,986405430476644500),(256,454916894517534793),(258,55530236485649),(260,14056905429558061867081),(261,26911522862),(263,1013428127954018461),(265,12544240880419607224340),(266,208915397312589),(268,2621457),(269,500952475217239645496174066197558494306326),(270,102266259734690),(272,8560320698774942482564),(275,70126147096801536703266948),(278,202315508604967),(279,11806393638217872670786),(280,1612459097813557295),(283,14020011940310527156297),(284,27717001319),(285,25569517671),(288,1585320401457291344),(289,77380661420849021262217422),(292,222108462751785),(294,1121527164602982598),(304,7932775561466322149417),(309,102266662445202),(324,74659729681894428019957924),(331,127243353552982406831742998),(335,1148544913002610895),(336,77380661420850670529659086),(339,1121495822816559236),(340,30225949719762040749342724),(341,262474421489161483201370275844),(342,32039670540121858879045636),(343,224307217989731),(344,887298196832829572),(345,896305396087570564),(346,950348591616016516),(347,454916894383218758),(356,202318663221295),(357,15790890358139135819842),(358,940932356833184385908892803076),(359,11953940561512800755716),(360,14315123807345938309124),(365,125358554316997),(366,116561924366468),(367,125358017388676),(377,12027664488512367419398),(378,12027736546106405347334),(379,12027736550504854511622),(384,210015244525655),(385,126457663250566),(387,1540278906820042759),(390,391839557940879368),(391,990910129817165977),(396,1950285696326287382),(397,1013427027301343385),(399,1108007568822427798),(400,76775866388575340004229286),(401,15053020595190753755202),(403,923326993851793540),(405,135802035544228),(406,932334193106534532),(408,202316515500080),(409,986377388634980484),(410,69825297309718),(411,65894242622850078675615876),(414,69825767129180),(415,29058474001),(417,1878068120527716429),(418,1603336998922854436),(421,10920936402533069692953),(426,188574767833182),(427,1941645),(431,202317387915312),(435,1860056470931497033),(437,153934379556871),(438,27448393774),(439,195719982784580),(441,122610379268276),(443,7637744768020833730696),(455,120960574726291),(459,32644797613789417134792777),(463,436896998315393055),(473,14021065786471555457094),(475,14757823148216879308818),(481,9224371956933029240979),(495,9076811512392852299911),(505,14966907031),(507,122060220711062),(510,549498534341771312),(514,968372886200049796),(515,1144051211060379832),(521,1040455223410860239),(523,202317522083857),(524,120960574455955),(525,423386195809214484),(531,123314344747336099095494722),(564,1603338098971279396),(565,2555846082063747991168796903096350),(577,31133418946815949248544841),(593,1121518367436087446),(595,8301863581822666064020),(600,328801257382903825),(601,75264413966151874383954022),(603,5213156216206722781222686029979796),(614,38387490427381533314138158),(615,69825901346857),(618,68009936495049693761577108),(619,69219305189672520399831245),(623,1071984270166769830),(625,1031423831812808851),(635,126034243351505880654315556),(636,841832173078940899014577651718),(639,13245226163519336554518),(640,33551602609418087808122926),(641,314468810239367561885855891497),(642,227055661408287),(643,178284826525543290864759021572),(650,15906472108),(657,14093884496543895789647),(659,4649079464414407147566),(662,9076838540037728886919),(664,139654017433774),(669,7859141737249454194841),(678,1945622115810689074),(705,828761848916811924),(715,139654822838458),(717,9408956494009484279928),(721,84627906736813085284171782),(724,1013427028241186973),(725,9482775003198496850098),(727,1445703310819639303),(730,1585320401457340496),(732,9445881514501254799550),(733,529893954080372617586217771156),(739,1751936540138848260),(740,229256362557532),(741,1769950938648330244),(742,3449113),(743,69825297309721),(744,26106216494),(745,1823994134176776196),(746,116553869893655),(747,1842008532686258180),(748,9187509997278986576008),(749,3911169136079868846086),(750,117661570228358),(751,1860104299619860505),(752,117653515739159),(753,8560320698775009263749),(754,3547447),(755,14361501719),(756,6641264766282667540502),(757,544983385748217876),(758,2400521),(759,3252489),(760,1144037465621381325),(761,108097937136992260),(762,3252501),(764,262471398990104467993576652804),(765,32040334640926759022247961),(768,101716705206406),(770,3514649),(771,3547417),(772,125358621237395),(773,3318043),(774,3350811),(775,3383583),(776,436896997040185369),(777,3547423),(779,9150125540349682696242),(780,3252517),(782,3579051201349634146324),(783,1008876141962584151),(784,3252519),(785,15089819494548301324294),(786,196819494387759),(789,20892801507336),(790,1771072099553237975048),(792,3547433),(793,14352044320389790793794),(794,14499618272979467206722),(795,1540278906014556182),(796,14942340130748496445506),(797,12080390225),(798,136904768676024),(799,2548009),(801,3449143),(804,117654254436433),(805,490941842641666094),(811,3547457),(812,25636626542),(813,66526963793993),(814,6308091860250353609142682482032660),(815,3318085),(817,3187015),(819,3252551),(820,3318087),(824,3023177),(825,9076811514592211124359),(826,2693440830086247030804),(828,1878068121400131634),(829,1396255530918010930),(830,12101519022650443767878),(831,13208440770560141221961),(832,756685010740740136),(833,1540298698364862486),(836,9408947487359716991154),(838,633902075205685974649395609806),(839,1564845),(841,3514709),(843,1013431426018943123),(849,67103316016394208050987140),(851,88520954478622),(852,31133234447846166000902212),(853,1143994578694602878),(859,2891897),(860,963850593599782998),(862,222122824515625),(864,1878056576460955721),(866,3481957),(869,454914145604223049),(871,3449191),(872,3481959),(875,1715922041267961924),(876,7896021699202881994838),(877,6789163017631221293095),(881,3481969),(882,136904701681848),(885,13208440770560342548553),(886,1008886589873487968),(887,98965845491844),(888,68008866570379870677942408),(891,544994933439070225),(892,9445746396612265189471),(896,10920801280799883427865),(897,4422080338314117699579800034803847),(899,3579060206902843064342),(900,1117012568181407864),(905,3137893),(906,1337628469735735332),(914,6789090951233976533001),(915,170430141186079),(918,7895967656007152246870),(919,26389956968456),(926,1787976885251268612),(931,202326179414096),(932,1335320),(935,98967322140813),(944,14094924830807067254854),(948,108210962383546307593183300),(952,1148541615004549255),(960,3022896),(963,193520556744781),(964,11437373185048400936964),(967,981901280825409620),(968,154484739457046),(976,8301958159064376705164),(979,1153045214430617760),(981,193528878342224),(983,8523395679379461947524),(984,136904701288617),(985,959367887847760019),(986,9187523500931043066009),(989,1144035264785530964),(990,1616862093402497118),(992,9408960992110882447510),(993,1049455825259896980),(994,9224493560170953719986),(995,202316918104081),(996,229254953082957),(997,30528955942405000778661896),(998,66498779207020608142491780),(999,8597142120530351399060),(1000,126455917502535),(1001,549494686453735501),(1002,454916894987296841),(1003,77078245489489180878422206),(1007,1108007568553951367),(1015,7859141721854412128389),(1019,21103644608692307332130355473364992004),(1027,693314430718719309226593951766),(1031,122407650373614628820762655),(1033,126455917830255),(1035,1144039658134085701),(1037,991249),(1038,139654017433777),(1039,262472607915901564626158215193),(1040,9408911461862038323398),(1041,1711563578249191501),(1042,40133852315665),(1043,69827109306390),(1044,572010484829167638),(1045,136347495112727),(1047,1116972980930379896),(1048,53332488560688),(1049,70126147029229947958919301),(1056,66526963752991),(1064,572004986935377945),(1071,202317387923473),(1077,98961885175831),(1082,1261106857548914696),(1086,1288114711887601686),(1090,1657368648639635497),(1092,123705863905296),(1094,117111747141780),(1095,572004987136761929),(1096,92365486956584),(1097,194065480204296),(1098,3579091739243838619668),(1099,95668787273862),(1100,25636626526),(1101,1540282755446382614),(1102,14021056786419528933453),(1103,14021056779272367808580),(1104,26575978545),(1105,7821991510931818577945),(1106,3416421),(1107,3023205),(1108,29319661214948087363190792),(1109,1148536116574019782),(1110,3383639),(1111,71939646596776409689276550),(1112,3383607),(1113,10920801280799883444249),(1114,210015244525599),(1115,3416445),(1116,4501491996077509541968),(1117,549498534677430364),(1118,74357719601440902301991080),(1119,1071984270166614182),(1120,153937466564628),(1121,210015244730471),(1122,26391030841380),(1123,1153061708313116883),(1124,9408915964910768808070),(1125,141304291631265),(1126,1720545490481430550),(1127,572013783833829449),(1128,9076766473646993776787),(1129,815249949046530182),(1130,1711554781082427469),(1131,1148539965200285846),(1132,3514711),(1133,3383679),(1135,3984960646211441074212),(1136,1540278907021344799),(1137,3911128625126249611310),(1138,69824827531295),(1139,549499634927239248),(1140,30528587061584315375886356),(1141,1612349146651205702),(1142,56660534083043050599862707524565745705),(1143,990909030104211609),(1144,1121531562514907305),(1145,2150173131189928875084353894891550),(1146,2150158272886700134584116373004294),(1147,69825498669141),(1148,210562987049040),(1149,101715094208552),(1150,454910296507752465),(1151,24696938537),(1152,3416405),(1153,7261914757906635710466344683380773),(1154,3514721),(1155,53332488618032),(1156,572010485164671007),(1157,123160135065756),(1158,1026890540740436053),(1159,120960709206164),(1160,77078245489497428155171038),(1161,69826371108912),(1162,2629943),(1163,3355836454),(1164,10268876884),(1165,135802035544212),(1166,136905774579798),(1167,756688860037677096),(1168,210563859578960),(1169,47831977345055),(1170,720662262176702604),(1171,196270073970736),(1172,3911115110478942584878),(1173,140754200223928),(1174,101167217746067),(1175,55617265968618711653457993),(1176,4685936918815998287913),(1177,228704928890960),(1178,963872035351216168),(1179,3121273),(1180,53332622835753),(1181,7464738912279247193432719708463121),(1182,391859901523443743),(1183,499956189527375938),(1184,2810167),(1185,3137584),(1186,71335183677961894102401192),(1187,9445854497302006636713),(1188,10810269459887294103618),(1189,3449209),(1190,2629753),(1191,991280),(1192,544989986912116756),(1193,66527232278596),(1194,8301741982433502462088),(1195,3383655),(1196,83572547723273),(1197,210015244525659),(1198,27112849454),(1199,153933305774099),(1200,202868419149934),(1201,180871340670984),(1202,8302025743298712887456),(1203,8523669552),(1204,9445746393866841620625),(1205,141304090321071),(1207,15385071001765033975876),(1209,9076766473640080891927),(1210,3579091739247999762454),(1211,101716906410025),(1212,3449161),(1213,101167217918085),(1214,66498963696978244131782802),(1215,1333156202632519718),(1216,3800466176181677580310),(1217,1477288985042165830),(1218,5903647236803349586053),(1219,69825901404230),(1220,7268454065887834087432),(1221,3579091732649990471688),(1222,572010481540390937),(1223,572024229193990182),(1224,10201260055),(1225,26576019502),(1226,30830486416546749686530052),(1227,262472608100405039659978604590),(1228,1044961022799610052),(1229,26575978542),(1230,3449129),(1231,8560320698775009591429),(1232,1108003719927357575),(1233,2793801),(1234,3375152),(1235,3440688),(1236,120960574595205),(1237,68916630976864701046227076),(1238,1612459098283761702),(1239,572024229395677276),(1240,3221536790),(1241,391859901523345433),(1242,3579091739247999860806),(1243,208915732987996),(1244,837766848812695697),(1245,140754200363239),(1246,162730472685604),(1247,1153058410315178153),(1248,1144031415488389246),(1249,193520556802121),(1250,1878060425020145732),(1251,2621481),(1252,1031445275242373253),(1253,1148555905367113890),(1254,162730472685576),(1255,3578997151558109806600),(1256,8412530502476195242009),(1257,3468379744108309430294),(1258,3514697),(1260,24181209932205710035435528),(1261,8523595824),(1262,3407920),(1263,99135643833552435346456584),(1264,12544240884268099321929),(1265,3121493),(1266,12101501001654058950673),(1267,1787965337157812228),(1268,62870046267194771252543621),(1269,208915397386332),(1271,195719848542276),(1272,98964570120287),(1273,1585366033404534876),(1274,15301713992),(1275,8523669545),(1276,981897982155882520),(1277,12101392913613734617113),(1278,125356405858373),(1279,628947897418293169825456177318),(1280,1531305793096949828),(1281,810727104274112585),(1282,20804755494),(1283,3579082725450735730696),(1284,7464194161232339864681596657877038),(1285,1711538289951604774),(1286,125350030385157),(1287,1044961022798503973),(1288,609138741206458775317888958598),(1289,436899746289336388),(1290,262470492295739760873408970758),(1291,38387490427379883577016386),(1292,14610298737421724516418),(1293,9076870067985173766183),(1294,3121200),(1295,3023201),(1296,486442092244631600),(1297,26391030841352),(1298,66526762426390),(1299,32644723813294625893433412),(1300,2924841),(1301,756674562896945192),(1302,3481929),(1303,2695449),(1304,12079800343),(1305,1031448024021835924),(1306,227057674731558),(1307,8117288054694513614981),(1308,756683907134595081),(1309,170426852696089),(1310,193520556703821),(1311,176474166648857),(1312,20892398829576),(1313,193520556679241),(1314,1265558230038773780),(1315,3481897),(1316,74357498236005667501834391),(1317,3210102802481169088534),(1318,693271811877107680972560809990),(1319,3394583760612538630164),(1320,193529012559964),(1321,1121531562716111001),(1322,1153058409375146137),(1323,1108007568553975958),(1324,628947897455209185317934907527),(1325,139646433157143),(1326,7674552683927042113669),(1327,15301713950),(1328,1121531562716209305),(1329,22065479058408467467649032),(1330,1144038015243034750),(1333,119860593524808),(1334,2693440830086247030806),(1335,227806659927789626847813509125),(1336,118211795779732),(1337,1121523316177813670),(1340,1715930838434857028),(1341,1040455223410835663),(1342,1108009218089869510),(1343,756658070088245288),(1344,79167588868105),(1346,1031448570488528965),(1347,9371981886633818791961),(1348,9445746396066401747101),(1349,101167217672229),(1350,139654017376430),(1351,32644723813290777401393160),(1352,4685972950911753486402),(1353,25300918313),(1354,810701265415364690),(1355,1148541614467727510),(1356,4058770141607283261478),(1357,230905965658222),(1359,1261106857548914708),(1360,4021845121114304954414),(1361,210015244443679),(1362,12618969118932506058783),(1363,1585366031391187024),(1364,9076838540034976899143),(1365,486428896494166033),(1366,3579082729299630088217),(1367,210015244730415),(1368,8523817054),(1369,101167216762901),(1370,1035944471051493460),(1371,1035945576267300947),(1372,9076843046387410083975),(1373,29319919473868719998050326),(1374,614092617205154558101236809894),(1375,1477220814515478536),(1376,1153058408100176025),(1377,968391031027835033),(1378,572016532478623792),(1379,1148541614467629206),(1380,60479649685545),(1381,8449437547608159715461),(1382,38387195193896963441631249),(1384,14362534021),(1385,13614192578987347722262),(1386,77681785940469776760602760),(1387,564567155623429272985993978004),(1388,8117310574342186369157),(1389,13208332683068834390054),(1390,684626311486185496),(1391,959382179284066437),(1392,69824827228191),(1393,125355601207437),(1394,140754200363223),(1395,170430141087775),(1396,1878060425020145700),(1397,1477234008990973960),(1398,12101501001654058950681),(1399,3394583752915957219336),(1400,123159329734855),(1402,74959046177398833338679416),(1403,1265559329550417945),(1404,1787965337627713540),(1405,3547177),(1406,991273),(1407,15053020599039849799746),(1408,1612349146651205673),(1409,1585320401323122719),(1410,24696938544),(1411,12618036865012607426579),(1412,124804368728071),(1413,202316918161456),(1414,20804460563),(1415,20803952659),(1416,544961945942671368),(1417,544961945942654984),(1418,1531277205727518788),(1419,1585336894333083733),(1420,1585320401255964703),(1421,1261054626988498963),(1422,77078171589914098054824056),(1423,12618969118932506058774),(1424,414377897042845716),(1425,3800421132487279058966),(1426,1333088032240345093),(1427,121508518387858),(1428,990909030104211613),(1429,1612345298024710185),(1430,1612345298226036777),(1431,1720444884026662943),(1432,123314344747336098625716290),(1433,8120508433),(1434,633902378359595183829352505478),(1435,990909030104211589),(1436,10330568534579856220180),(1437,1612358492500041798),(1438,15680187379546696523784),(1439,193520556818517),(1440,99135643833552435346219033),(1441,111229735725244657940938832),(1442,990909030103982164),(1443,24696938576),(1444,1153058410314768537),(1445,886463599641378489965073776712),(1446,1261048030589820950),(1447,170427658002457),(1448,1261048030455603207),(1449,21475172369),(1450,227057674731542),(1451,194072325898262),(1452,140202431144134),(1453,193520556744784),(1454,1878056576460955684),(1455,65893320078454972151398540),(1456,68916889244808476659810461),(1457,25502244956),(1458,1333091880732368901),(1459,12027736547755672788998),(1460,1117028511703351416),(1461,1130504673687797908),(1462,4685803661782613165132709253791876),(1463,1720444884831576111),(1464,981897982156013608),(1465,1720444882952527919),(1466,25636626539),(1467,1396185711593791535),(1468,13134568224769045602309),(1469,6198542908513638301736),(1470,207264854622249),(1471,170427591024662),(1472,1878056576125411405),(1473,13208364209366677250121),(1474,1612464595372122159),(1475,1261054627659587589),(1476,1040449725517054102),(1477,7647077554179324191286885519400968),(1478,13209454080476299665487),(1479,66522131365896),(1480,66522131382280),(1481,20804558870),(1482,1603340847884836932),(1483,117112082473053),(1484,66522131382292),(1485,990910129817288852),(1486,186923084324932),(1487,108312969494662),(1488,1603336998922780708),(1489,117110069207189),(1490,227056332455986),(1491,1026940575633997924),(1492,1261055726097432584),(1493,10920927381589449711621),(1494,446468079496825419239521376290528559251462),(1495,36573917158453011477446678),(1496,8117535783463230546077),(1497,8302030245798761562292),(1498,118207567093831),(1499,1720444884831969359),(1500,1603340297994674249),(1501,8265123246852728389780),(1502,68010121075103512023670824),(1503,1144007222541082709),(1505,194066352693273),(1506,1531274456948449348),(1507,436899747228958792),(1508,572013782424166425),(1509,423355409080950803),(1511,1540282755445891091),(1512,122060219670551),(1513,1026937827122905220),(1514,139647641436281),(1515,116010826244244),(1516,9076798001593969737874),(1517,1477290092405530632),(1518,1026940575633998021),(1519,8412697199442405212308),(1521,122408425186410819356295234),(1522,12581008259530182959129),(1524,1013429776953016465),(1525,1878060425020194884),(1527,9371914347487110922366),(1528,131406002446487),(1529,38387933149231055402188846),(1530,7859209291242790887558),(1531,208914457788507),(1532,56628070391830),(1533,154489907298326),(1534,74357498236005667501834374),(1535,15436906723),(1536,56628070391816),(1537,3579091739247865643028),(1538,139654822863034),(1539,31133566520765789206003734),(1540,8117490718327281189009),(1541,116010624778388),(1542,564567156693340429261147971732),(1543,15053002578593220976646),(1544,12987985061900918005828),(1545,21475221521),(1546,66526963810396),(1547,66526963794000),(1548,114907086069852),(1549,463918595072901145),(1550,1603336999258398793),(1551,2555846082366163931527589801771038),(1552,1108003719926767687),(1553,6653437517734143567478510691319833),(1554,1116958680835891208),(1555,208914457829467),(1556,9076843046387410321519),(1557,1288081172555046926),(1558,170431214927919),(1560,1477290084553793604),(1561,216195323780055057),(1562,12618036865013211799574),(1563,1585320400517718047),(1564,9372067521007168782520),(1565,12101519022649973981192),(1566,7342241041083160666120),(1567,9408961004756541432034),(1569,557137400726875964603970633879),(1571,68916446482411162749247630),(1572,828761849185149081),(1574,140204444491960),(1575,4538376466579105267758),(1576,3579091739247999860758),(1577,66526963810377),(1578,6789217058628868120709),(1579,20805214246),(1580,3579082729299630088214),(1581,59380138213393),(1582,1603336998251765833),(1583,1612345298024783945),(1584,210015244574814),(1585,1720444883556900895),(1586,6912548872),(1587,495449291499372592),(1589,1049447026616762533),(1590,828750302635262087),(1591,3800466168484894941192),(1592,170430141087763),(1593,235851754487893),(1594,1148554809681158351),(1595,4464548965584940433439),(1596,572012684187926576),(1597,6198813158030546354216),(1598,756671264361996328),(1599,1585320400987488287),(1600,3375225),(1601,1121526065091354820),(1602,1108003720128938134),(1603,6678478045741919027240),(1604,1121527164602982497),(1605,1153058409308528824),(1606,27448393777),(1607,4686022493257306194000),(1608,120960709206212),(1609,8412165710906781261906),(1610,1477220814515544081),(1611,77077323039681759478612008),(1612,1445703314645237782),(1613,107606942758591797379375124),(1614,1603340847884836900),(1615,53332421566486),(1616,8523817070),(1617,1531276106215890964),(1618,7932928713543084351635),(1619,1540278906820018201),(1620,959367887847833753),(1621,13134536697925339783204),(1624,1657381293090275375),(1625,8120582182),(1626,544994935452770372),(1628,950360688592978068),(1629,74357129229057803783684231),(1630,1008872843427635250),(1632,8560320698775479427205),(1633,120960574963845),(1634,1148549312122708154),(1636,887310293809660038),(1637,544986138151632964),(1638,1153058408234393753),(1640,8117526747124300128389),(1641,4686022490508124471369),(1642,30831113605845255811284996),(1643,122060220211335),(1644,436899747228958751),(1645,1860056472005304393),(1646,125358352932996),(1647,75264192600716641195188359),(1648,38387305910397901178683438),(1649,7859123709654858776708),(1650,139652943757517),(1651,140754200355045),(1652,1261055726500126728),(1653,1031423831812808852),(1654,193520556818509),(1655,13909331475868269846596),(1656,1031444175731146949),(1657,59152836575139768046038293450278322222),(1658,11275468849),(1659,1144037465621504206),(1661,3911007006491806842884),(1662,1108003719927685270),(1663,1540300897656692758),(1664,1116958684795822165),(1665,69825901404201),(1666,126457663250575),(1667,117112082899092),(1668,1319590975911280644),(1669,4058770140507771895876),(1671,140204444549345),(1672,9408960997606225674392),(1673,1657385142522028080),(1675,1076480171736342663),(1676,26297162171447533184950280),(1677,1008926177124515936),(1678,26297162171447533185081369),(1679,544993833457491990),(1680,12101501009351378804804),(1681,202317387915335),(1682,15976740414958627766294),(1683,1261048029516054545),(1684,238047623110681),(1685,138003609215111),(1686,7231929911397598470168),(1687,136904701190297),(1688,8191322730618124664967),(1689,1697926886695206991),(1690,120960977641668),(1691,1067476821644779680),(1693,1531279404750774345),(1694,8412706206641659936900),(1695,12618144951404268347417),(1696,13134536697925339521029),(1697,210015244501039),(1698,55531847458889),(1700,9076870068535266394247),(1701,111225160365186050347860034),(1702,1153058410314670233),(1704,990909025943101573),(1705,25636626535),(1706,69825901404208),(1707,1531274456680013892),(1708,14610298739071461736514),(1709,9187514498681872752846),(1710,32040039520039329344274478),(1711,12101528030949210136644),(1712,1144051209583911096),(1713,13209264929290070597670),(1714,12618969110132251762695),(1716,841827035218026043280617299989),(1717,2951807853050911178760),(1718,492749102924242514252317917318),(1719,66526762426399),(1720,107605171330685332583940100),(1722,69827109306406),(1723,8781695141198728208392),(1724,207263780880409),(1726,671102870770409497),(1727,160531382312981),(1728,328789163828887577),(1729,274848683283127074027672223748),(1730,97318457409577),(1731,12987985061900783788040),(1734,12101424440460393652249),(1736,208914457780309),(1737,463918595274252313),(1738,572013784035156041),(1739,3911007003744437157892),(1740,202317387923497),(1741,207266130018381),(1742,24093122663),(1743,12101424440460393488389),(1744,208914457813083),(1745,15054128489496455135298),(1746,6789217052029650509916),(1747,195719848296484),(1748,1035947774888738918),(1749,38387490427366685880279044),(1750,3099350253504691249158),(1752,544992186539352137),(1753,14647034586384019038212),(1755,8523817063),(1756,1477232909882040388),(1757,119860593524916),(1758,423386195809214472),(1759,828750302635261975),(1760,991279),(1761,66526963810389),(1762,59243416400319521383055493),(1764,810730956054904964),(1765,1333149062249390116),(1767,9445881507353288368288),(1768,756674562762661928),(1769,1720467425155801128),(1770,9150598490336890331256),(1771,959366236633997336),(1772,8523538463),(1773,828761848245624985),(1774,53332488675359),(1775,1144050652847726677),(1776,29319845686892427106131985),(1777,136347495620631),(1778,7674566190327676338225),(1779,53332153073695),(1780,3579082729299630424086),(1781,1612345298226176079),(1782,990909029164490905),(1784,14647012053542475210756),(1785,1697913690206576665),(1786,202317320953929),(1788,1044961022799651021),(1790,8302034753246813429905),(1791,1143996227424780312),(1792,64381978300462753186365464),(1793,1002763471860651042048936787999),(1794,15238406777399262388249),(1795,544992185599729689),(1796,8560329690578819547270),(1797,238054267346969),(1798,24696938593),(1799,1108007568553976006),(1800,210021083676799),(1801,136901614076057),(1802,66522534060052),(1803,544975688764145681),(1804,1878060425154437188),(1805,13134568225872584286281),(1806,8781690632659889864870),(1807,1108010317802823878),(1808,1035947775090065607),(1809,83573018345605),(1810,1589810803387867158),(1811,631424986976076867163420983486),(1812,1589821251701121029),(1813,9408884439714182652111),(1814,56630687506439),(1815,15090882344060360769542),(1816,122060220711091),(1819,828761849185116244),(1821,7220800292717316084018186121920558),(1822,68916667739741308687400985),(1824,1148540514956050612),(1825,9408947486809692741782),(1827,8043739796121383903364),(1828,1067479020063989932),(1829,126457864577158),(1830,60479649685552),(1831,75264155698221294521008294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c2528bf11491 0x1ffc20280691912 0x1a669785670062 0x27a4395839b1bc1) (w 0x256170837d06e2 0x27a43268b530e55 0x110c1b9838116aa 0x4cc45583f51016)) (q (w 0xf46dd87f9012a 0xf74683841f007e 0x42c01887ff1986 0x340078d2f0fb6) (w 0x159c2c3814900d2 0x29240cb8056807f 0x1ffc01f855d0772 0x3469785670062))) (q (q (w 0x316c395403f80d2 0xdc4485805794ba 0x107c00685dd06fa 0x200428580310ffe) (w 0x11343fb409589ce 0x16f41c080568267 0xc43ff84e503aa 0xdcc71340578ace)) (q (w 0x14a4272805703aa 0x159c01883251216 0x10f43b64057883e 0x202c02b8dbb032f) (w 0xeec28580950266 0xf743fe85590aba 0x42c40287f514e2 0x200403480211a5e)))) (q (q (q (w 0x1ffc01f87f909ce 0x2faa02bc41f0062 0x14dc47386df0a82 0x2b4403440958a16) (w 0x75622a833c8267 0x9ac14c85bd1016 0xfcc5ef840f0ac6 0x200426882f909a6)) (q (w 0x2d5c243426b883e 0x10345ef88ab1016 0x1e3413583f50886 0x107c02b83d10266) (w 0x1a400785670216 0xfc3fc839909ce 0x366202bc0310ffe 0x142c3c68c7f143e))) (q (q (w 0xe6402b890f0ffa 0xfc27388010ff2 0xc43ff8d2f0fb6 0x15e2768292807f) (w 0xf22034c19d1335 0x230c2a189290576 0x1ac4357890111b6 0x23dc633848b049e)) (q (w 0xe6428c80db08a2 0x4ce4f8848881b7 0xfd408582e11ad5 0x6761dc85690946) (w 0x22cc1e38b510b45 0x1d340408d8d0286 0x1f6c12a83990fea 0x25e437486310c0e))))) (q (q (q (q (w 0x1b3c4d6426b8dc2 0x15c2c042998bca 0x12742368be880af 0x10ec6dd433d8932) (w 0x62419e843312d2 0xf1e0188976867b 0x2e543b682b90b51 0x1fec36f83b9114a)) (q (w 0xc43a688fd0f8e 0xcf43b643f38a16 0x13ac40183f30e56 0x2b9440083c70fb6) (w 0x15e2b4803100ae 0x36621e3c39d03ad 0x27dc40143f38ce2 0x1dc18a44018fb6))) (q (q (w 0x1c446928704885f 0x68c38a8baa89a3 0x6745ad87fa89a7 0x2aec30384430d76) (w 0x1e420cec081169a 0x152c1b581190382 0x1c7c14c87188a27 0xe640ce42998b4a)) (q (w 0x14be22685ce833b 0x29e22bec9eb1001 0x142c4f089eb0a8e 0x18022c5c80113fa) (w 0x16a626d84dd00d6 0x36ea300ca8d1179 0x10542b1467189ae 0x34e06780d307f2)))) (q (q (q (w 0x103c5b680d70ac5 0xee406983db07ba 0x3722069c4a50ade 0x2ac33983db1986) (w 0xee453d86710862 0x3c06940d78ade 0x105672088d681a7 0x1a6e5ac80b50605)) (q (w 0x2ca34fc937136d 0x1c44f340b38706 0x107c60c46c380ee 0x1d461d68a948e2b) (w 0x36ec3c8c4330ed9 0x20023fbc3490f73 0x2afc29f84ab1276 0x18c44ea86e303ce))) (q (q (w 0x15ec37f86fd0df6 0x15c43ed825700fe 0x163c1288e3a8957 0x142c4f5853f0a82) (w 0x1b8c37a88b7114a 0x384440542518df6 0x13a426d88210ade 0x236c1288801094a)) (q (w 0xe1c40287f50de6 0x1cac1b8837506b2 0x1cac25585730746 0x107c1c387f70746) (w 0x31dc3c642518ff2 0x9443ff841f070e 0x1ff42b78e0e8957 0x2bc4197843f0956)))))) (q (q (q (q (q (w 0xd241b98251074e 0x12ae46388aa84a3 0x12ac4058813082d 0x2fa471083750e56) (w 0xdcc24887911b76 0x15cc37d86e30692 0x202a3fbc2510ff2 0x10fc1dc88ab1aa6)) (q (w 0x1fdc1d38af1065e 0x15cc37988db0692 0x1ffa128c2511006 0x2dc3fd8715036e) (w 0xff2128c2510ffa 0x200c67388010a16 0x1cac3fc8259159a 0x124420f838717d2))) (q (q (w 0x20242c680310e9a 0x161238ac79104a2 0x1fde2b487f900ae 0x202438a88dd8ffa) (w 0x1ffa38ac49104a2 0x21ac41247918f22 0x1e445f4872b0ff2 0x20243ff80310e9a)) (q (w 0xdc4255479184a2 0x1ff43dc837186ea 0x124438a880b0f22 0x1c561a483730ffe) (w 0x1e32150cce70541 0x1e4638a841f1bba 0x36323dcc5691c1d 0x168e040806f0b46)))) (q (q (q (w 0x10fa435c50b1b31 0xe9c578832f0f72 0xdcc3c887fd0692 0x1c5423f82511012) (w 0x2a442a5834284a3 0xdce2c685a50506 0x1c56197846d1ab5 0xc2c33b8607153d)) (q (w 0x1f445ac87fc8f23 0xcbc1d348e785c2 0x1f443c848f78652 0xe1c3fc87150ffa) (w 0xae4018874d0986 0xeec1ed80dd1a6a 0x2d1238ac8f704a2 0x1e463fd83bb04a2))) (q (q (w 0x34447385c10679 0x1e441858d5f0ffa 0xea43fc83870572 0x1bf44ea8329065e) (w 0x130c38a88090aea 0xeec12883d90ff6 0xca419783a70ff6 0x255c46d876081a3)) (q (w 0x33443b6433d8a32 0x354199876d0312 0xe9c1d48a570ce6 0x9443d68e41083a) (w 0x15ac1dd8329065e 0x3345a740d58b26 0x45c2f580230016 0x1bfc30385e50fea))))) (q (q (q (q (w 0x2d143a643338aea 0x334437780470666 0x9441e181890f1a 0xea41d385930776) (w 0x3543fe8329065e 0x1db43fd80d11006 0x35608a882681a3 0x1e32199c4550911)) (q (w 0x2e4c26343a79632 0x35622a80d48e2b 0x4ca2f8c3250be1 0xa41e641338d6e) (w 0xbda35bc1a90586 0x1d861858315009e 0x1e4607082ad0791 0xf6a413c2ff1711))) (q (q (w 0x239e37780eb036e 0x239c47bc0fb15bd 0x5146a848e78772 0x9844014937880a) (w 0x4ac04588270fb6 0x24da130c3b911ce 0x9844058a97036e 0xdc53842618772)) (q (w 0x235a0a2c405028a 0x241445a880b14a2 0x15cc37986fd11b6 0x5143c6841f0772) (w 0x1bbc075890f11cf 0x239c4c483d8926f 0x335c39584430736 0x1fe403683b9010e)))) (q (q (q (w 0xb84221898a91cf 0x24da49dc3fb07f2 0x239e1dc88e711ee 0x98647382610ffd) (w 0x29c4683840d1c8d 0x17c37780eb121e 0x128c47b83fb19fa 0xee413088090ad2)) (q (w 0x386436f4145828a 0x239e3e3850b04c3 0x242c1be8a5d0e56 0x200c15c812b0606) (w 0xee46618251007e 0x1fe416c88010062 0x101407d880914e2 0x242452e8a0291ef))) (q (q (w 0x11ec220880b0702 0x23dc1fa840d1c82 0x1ffc20f82510ff2 0x15a40188cc31a0e) (w 0x101407d83b91012 0x9440bd447b8f1a 0x91c04d8185018a 0x23de07d894f0eda)) (q (w 0x60c0be840b02b9 0x257430585d3014e 0x99447b872b1826 0x1bfc2f286130506) (w 0x20143fa894d0aea 0x112449440a78042 0x42c0a280a68307 0x29e23d878d080a))))))) (q (q (q (q (q (q (w 0xf8420f8c4f13d5 0x1fe2205c2b9116e 0x110c54b87ff18a6 0x11ee05383b911ae) (w 0x1db4305c0f712a9 0x2ac20a2c0a7028a 0x202c0a287ff08aa 0x31820a2c78d08f6)) (q (w 0xcf646d833d176a 0x202c20a89191a0d 0x11ee1dc80a7078a 0x200c45b8ce70af9) (w 0x23ec44c84cf0e2e 0x128c22185c31256 0xc41dc8b97014e 0x202423d858d0b42))) (q (q (w 0x367447540a7828a 0x200c4098801028b 0x6743ed84ed09d6 0x29c3a68ae50ff2) (w 0x128c08587b905c2 0x1fe20cec7f70ffe 0x1ad223dc58d19a6 0xe640408489167a)) (q (w 0x339c3fc87db1002 0x110c23d880309d6 0x2b943fb87ff033a 0x21f20cec0a70e9a) (w 0x45438f81770c26 0xf641a888990eda 0x12342478dbb0f1a 0x29c3a6844308da)))) (q (q (q (w 0x6742e183b914f6 0x33c19341778b42 0xee4661890f05be 0xc9c1a68bb2864f) (w 0x5c0b084a31886 0x1eb406b8a7b02ee 0x16840ce85c30772 0x1794367871481af)) (q (w 0x42c2d2871f0e32 0xee400b84a305c2 0x35c40188130b1a 0x5de452836e802f) (w 0xf6438b88010572 0x11c42468c610ce2 0x200c00b844308da 0x16841dc85c301ae))) (q (q (w 0x4046714017833a 0x128c06782b281af 0x27ca080c7b902c2 0x15d437e8905083e) (w 0x243c00b88090ffe 0x6761dc83db036e 0x6de23684711b75 0xace05381150e99)) (q (w 0x374404874d1732 0x67400b878d014e 0x6762c98242802f 0x347a193c2d91735) (w 0x1d3423dc8050fea 0xd8449444cf814e 0x30ac51d84890466 0x181c30788b10d76))))) (q (q (q (q (w 0x108c06e813d0bfa 0x107c40287f5121e 0x1ffc72083390886 0x29c3a6811508e6) (w 0xd8600b880b0f1a 0xa942ce824f1411 0x195c371839918a6 0x15ec37f86fb0ff2)) (q (w 0x20143fa87ff0846 0x7a2bec8090672 0x1f7c66183db019e 0x7e2b683b9152e) (w 0xee46618101121d 0x202c00f857c819f 0x107c1b080cf002e 0x42c267457d8f5a))) (q (q (w 0xe643a385b2899f 0x125a338c7ff0b8a 0x142c33847158312 0x1d1e1c48c368ce3) (w 0xd8406784cf1011 0x125a267c7ad083e 0x1bfc30382b3100e 0x1d3406887f90ae6)) (q (w 0x107c0678809014e 0x1e341b083c50f5a 0x2002159c0171016 0x35c00d83270ce2) (w 0xacc1e186fb0dc6 0x1eb406788090ae6 0x1fe400b880b0ada 0x30a06bc41f06c2)))) (q (q (q (w 0xffc03280bf02d2 0x1f6c4dc80d7099e 0x1b403e80810e56 0xacc3ff83991716) (w 0xf1420e80d102c6 0x5c405856d0772 0x29c3a687f90ae6 0x107c1b080cf1012)) (q (w 0x133c65d40d78f5a 0x5c405856d0772 0x31c096416986c2 0x1fd40858b990016) (w 0x2e2c0388077078a 0x15b41dc85730732 0x1ffc0b480171016 0x1fe42be80d71b76))) (q (q (w 0x107c1b080cf1012 0x31e053874d0f5a 0x31c1ff837b1221 0x5c405856d0772) (w 0x1eb420f8361019e 0x31e2be80d71b76 0x383c4b2810b100d 0x35c6dd80c7152e)) (q (w 0x5c405856d0772 0x15cc37f86070afa 0x2024053874d0ff2 0x1eb420f8361019e) (w 0x10ac211822e818f 0x7c6dd87ff06b2 0x1bfc32b80c70b26 0x202c40287f50ae6)))))) (q (q (q (q (q (w 0xd840678809002e 0x1db42be87ad083e 0x31342df8056803f 0x3744c18a7080af) (w 0x1acc3038979027a 0x1d344e183990d76 0x1ffc085801f014e 0x1ee425182e100ae)) (q (w 0x1fe400b880b1012 0x31e130853880af 0x3cc07340d78a32 0xd4416e4169830e) (w 0x3d43a94261807a 0x326a159c7f90ee6 0x229448088010a16 0x142c0f58212864f))) (q (q (w 0x7ae45289010582 0xe8417986630d09 0x5b402a835b04b2 0x36742648145191e) (w 0x142c2c684a10a32 0x14e40dd8c28828b 0x44c4f3416d83ca 0x6cc13d410d821a)) (q (w 0xf0e551879886c3 0x107625e85e30561 0x107620e81b502dd 0x128e3c58aa30fe5) (w 0x1692267c9cd0fc9 0x1184489457d9286 0x14a434480188bc7 0x3b407f816e8cc7)))) (q (q (q (w 0x19c64ac89cc81db 0x1a1654682170b2d 0x1a261608cef0af5 0x1fde218843716e1) (w 0x12ca403c0f11c01 0x9a40b744b389ce 0x21f613e81b504ee 0xa1c01180550f11)) (q (w 0x179408e8d791182 0x266a47bc6ff0c0e 0x38c14349098456 0x17d457c89e701ca) (w 0x17d62b68e4281c7 0x12142448423132d 0xec4109490b99da 0x185430d85c702b6))) (q (q (w 0xf32488c07100ee 0x19ac31a8623075e 0x1e441e743cd8cca 0x266c1278cb08f23) (w 0x250e4dc80c2926f 0x253621884370e11 0xe14031823f112d 0x15a4530495589be)) (q (w 0x12ce26184b292db 0x28da403c0fd100d 0xefc3394971830a 0x23461e088d08ce7) (w 0xdc201cc4750071 0x11e4255437188f2 0x260e2528e4e8957 0x1c1a4c4c0fd1355))))) (q (q (q (q (w 0xb0427b470785c6 0x262e1298c3289ef 0xf1a4cbc1031819 0x2d8c4cd43c780fa) (w 0x1d3e3a7817a9357 0x5ba051c0a302f5 0x46431149ad8026 0x257a4dcc1430282)) (q (w 0x1dc03885d70c46 0x24046b440779372 0x2cfc6018c510d62 0x27aa4afc429075a) (w 0xd4c4cc49b98b1a 0xe8c1d28a6a939b 0x56401a82a693af 0x27a60c3827d18da))) (q (q (w 0x4d43b9892d0566 0xa624f6c7f9051e 0x1f7a4f9c5190b1a 0x1e9a501c56d08e6) (w 0x3bc20c4a098b82 0x23040ad86bc81df 0x1066303865700de 0x1af603a80e1027d)) (q (w 0x26e250fc2651b2d 0x11c424b45038a06 0x34ac0b24a378746 0x5962ac854f064a) (w 0xa1a2a7c3410429 0x29460018283143e 0x126a533ce251385 0xd2424d4a6986e2)))) (q (q (q (w 0xeb410943498932 0x29de0408dbc94eb 0x59a1f9c3f31681 0x2eac6cb41678422) (w 0x33a541c25514f3 0x2a0a247c48f0926 0x1ec3164a83961e 0xf361e682f680f7)) (q (w 0x2a4622b845d1429 0x2ff4192800d0441 0x288a54ac4a50336 0x10c44774a9d84a6) (w 0xec450a4a9f8776 0xec61e783cb075e 0x2b3609483c1152d 0x167a418c2551061))) (q (q (w 0x2edc494864b0856 0x1bd445b80030b1a 0x236c4ad85e516ee 0x1bfc32b82a50de6) (w 0x1c3c6c84acf8af6 0x84c33286930c6a 0x14426282ad05ee 0x2eac4fd83930716)) (q (w 0x14fc4598539027e 0x17fc314866f0dbe 0xb040f5850b04aa 0x205442e84c58102) (w 0x2b7e6a082ac8e1f 0x20430385e10281 0x151c60e8ade8bc3 0x279c6ac89e095bf)))))))) (q (q (q (q (q (q (q (w 0x27ec1ad805315be 0x19dc34a86c91682 0x205406f80e10bc2 0x23d2029c2c110ba) (w 0xbb625082ed183a 0x133a572c623181d 0x15241428645148e 0x154029808103b2)) (q (w 0x1a5469d82ed15ca 0x2d041ad885d0d92 0x178433b89fb102a 0x1b244f782c10e1e) (w 0x28f2029c2c10bc2 0x112c222832315fe 0x270c3fc42ed9b46 0xbb43fe87fb003e))) (q (q (w 0x20143fa8655120a 0x2c544f582ce899f 0x1e1c4e18aff0812 0x10a45c38b3f16b6) (w 0x19843fa8805099e 0x173432788b71202 0xb3e32a89050ca2 0x36ea267c5050f19)) (q (w 0x1e322f0c6730212 0x7c330c7fd15c2 0x19de40582550ff6 0x14fc3738905154d) (w 0x95428587f90732 0x1b263fd801f0ffa 0xc43a6860710e9 0x12740c4876c8e1f)))) (q (q (q (w 0x36643e383870e56 0x1fe4040870f0dd2 0x1ffc01885bf0e9a 0x7c3fe86770d92) (w 0x2bf4404850b083e 0x76468846778ff6 0x1982364c8090062 0x954364880b002e)) (q (w 0x18ec51046618ff6 0x142c33b86610ffe 0x1d32330cafd04aa 0x25e43ff8b410062) (w 0x14fc36f86e10d82 0x57c37746778a16 0x11c04d809d0456 0x279c0ba817b06da))) (q (q (w 0x37c20f8d590646 0x25bc69d80dd16f2 0x1eb448088a503d6 0x57e28587f5100a) (w 0x1b1c34988e30791 0x1394156849f095a 0xb8402a8517046a 0x22cc4fd81f30376)) (q (w 0x18a433786df1756 0x57a349c2550a16 0x1d34349876d0312 0xe743ff872b0062) (w 0x19dc1cc83930716 0x1fd440287f913fa 0x19842b382550952 0x57e4018afd1012))))) (q (q (q (q (w 0x198629f8afb0dd1 0x76e28581db03e5 0x309c3fd831b0ffd 0x76c411893f1b22) (w 0x255c371876d1b32 0x1bec15c88a5116e 0x15d465a86f50de6 0x76e0af850b0fea)) (q (w 0x107c2148ded0ff5 0x142c31d8d988cef 0x76c40480310ffe 0x70c33b8a0a8c77) (w 0x229445b8b950572 0x18ec37486df0bca 0x202401887ff0eda 0x76e0af850b03b6))) (q (q (w 0xf843748e0b0ff9 0x24fc3fd81f3003e 0x57c20f83410852 0x1fd40ed874d04aa) (w 0xb321a0c50b184e 0xcec4ae89290cbe 0x14740df84c8859b 0x9546aa815e837f)) (q (w 0x146c28e82cc8c77 0x22dc36e8d9903e6 0x95428586cd12ae 0x121e1b184868cbf) (w 0x19de2858c2715fd 0x2882363c1db12ed 0x76412a8d9904d6 0xb346cc426b8732)))) (q (q (q (w 0x1bd437d88b70dc6 0x146c2858575196a 0x313440442cd8a3a 0x1b1c3fa8805059a) (w 0x76c3a6825509a6 0x202c285815f0942 0x197c58042cd8c76 0x142c25084d3018e)) (q (w 0xb340af88050fea 0xb3612a81db0e9a 0xbb41a0848705e5 0x25741b686690cee) (w 0x23ac54c81bf038a 0x241436f88b70572 0x134c063865f0dce 0x20143fa850b0942))) (q (q (w 0x1d3412a81f302be 0x31e16687ff03b6 0x6fe214801f0ff5 0x14741b682cf0549) (w 0x201416687ff018e 0x57c0ed874d04aa 0xe4c4938c1c818f 0x343c40441c58a16)) (q (w 0xd2a166c6ff0ae6 0x13c43ff82cd0c62 0x18ec40580c704d6 0x130c0ed874d04aa) (w 0x764254850b02be 0x9ac2ce8c66818f 0x16fc28b87ff0732 0x9544008c8b0966)))))) (q (q (q (q (q (w 0x57e09a85a1018e 0x57c4058dd90f19 0x7641498d931006 0x70c14c415f826a) (w 0xa4e063880084d7 0x26ca0afc15f0ff1 0xb3608e8a410a0e 0x279c176804d1125)) (q (w 0x3262167c99b06da 0x7240e382a5132a 0x38416682cf049e 0x257c527844b01be) (w 0x47405c8429075a 0x241471782ec859b 0xa944d88655038e 0x38a0e3c11d049e))) (q (q (w 0xa5c5868023059a 0x1aec35985e50c0e 0x57c4cd836d05da 0x20143fa81c7023a) (w 0xb3608e85ae81c7 0x13402789b301c9 0x1408e8141027a 0x15431b40058002)) (q (w 0x22c445682870506 0x82c2fb80050bfa 0x47416682a5049e 0x73426187d0800b) (w 0x93c1f5899b0c42 0xa1c14182a50a96 0x181445888ad0caa 0x732026c8050bfa)))) (q (q (q (w 0x17bc310808505d2 0x13e12c824f1336 0x1934458812f0f11 0x5043ed804f054a) (w 0x140268023027a 0x13e08e815f100a 0x22c445686370505 0x2c1c4a08b0c81cb)) (q (w 0x18844f38085039a 0x964127899b0bde 0x13c072864d054a 0x13401181410fea) (w 0x4740af8805000a 0x125c1dd8be8809f 0x1fec221843907b6 0x6244f3815b179e))) (q (q (w 0x1cac4cd895d11b2 0xa1c12c824f0c8e 0x1fd43b6804f1362 0x13409e80dd0046) (w 0x38c3ff8805000a 0x176a026c11d02be 0x236c1438aaf1aa6 0xf82027c58d1162)) (q (w 0x16fc24e408585aa 0xc9419483a508fa 0x28c108897c82bf 0x1343a640a387c2) (w 0x2f6c0c0404d8062 0x1c040dd81a114e6 0x2044bc899d03ca 0x147c4718214859f))))) (q (q (q (q (w 0x2abc2d2889919c2 0x8562c6870b0e32 0x202a16ac39d1ad5 0x13446e42f38802) (w 0xd042df82f28683 0xbcc16789a685e7 0x1d343fc87db04aa 0x1c402742f38062)) (q (w 0xa9408a864d0e5e 0x1fe4402878d009f 0xbcc018874d03b2 0xbce1a085bf1016) (w 0x167a1a5c15b12b9 0x118c29a840191c6 0x1c2c38c88990b4a 0x93c2c68115052e))) (q (q (w 0x2014179878d08fb 0x1fec018874d0fea 0xd042df880b002e 0xbce3fc804d0ffa) (w 0x16342c589e31371 0x118c47144879002 0x19b446d8aaf1132 0x2fa453e82e10cfa)) (q (w 0x16343fa8805070e 0x23f439584870f1a 0x1d343fc82f31002 0x15a400b87fb0062) (w 0x16fc405804d0ffa 0x3740bd44d38682 0x1c5c44c4327864e 0x110c0db809f064e)))) (q (q (q (w 0x1db40c484d3092e 0x23f43958487083e 0x1d343fc82f31002 0x202c00b87fb0062) (w 0x1343fe83410b7e 0x1aec2a28d288063 0x1362148b3f1176 0x1c720dbc4531251)) (q (w 0x27c42d387fb18e6 0xdca179c58d002e 0x11544d7432791b6 0xc417987fe8683) (w 0xdce2bf8b3485e7 0x37c36181911355 0x181c45b813d0282 0x270c35d86b10cae))) (q (q (w 0xa443a68115090f 0x1b0440084ed0b0e 0xe6424586b10fea 0x1052269c0310ffe) (w 0xee4661812d032e 0x1e3426987fb014e 0x3400787f90ad2 0x1ffa0cbc2f31016)) (q (w 0x65c0dfc031037e 0x17945a7874c832f 0x1fec35d8545014e 0x1f5424088b90f1a) (w 0x1ffc1cc81bf0886 0x2f4a179c50b0062 0x8da20ac3b90202 0x10543fd82098412))))))) (q (q (q (q (q (q (w 0x200c400850b05e6 0x1eb42c3816b09da 0x1fe40cb81bf0ad2 0x1ebc49b880282d7) (w 0x1b8c243810b15f2 0xe644e186b51c52 0x6fc3fa88050f5a 0xa443a687f9032e)) (q (w 0x15c3fd80310ffe 0x33ea0cbc16b0ae2 0x8c5a882330196 0x28ec615817f027a) (w 0x181c309878d022a 0x110c24286bb0bca 0x5ac148874d032e 0x1fe40df87f5100a))) (q (q (w 0x1aea065c0310ffe 0x1f6c0df848515f6 0x110c01887ff0196 0x5fe19f871e82d7) (w 0xe645338bd1140d 0x6fc61e83f6832f 0x1b401887ff0ff2 0x42c5fc423382d6)) (q (w 0x1f6c12a823305e7 0xc43ff83990196 0x552119c8030ff2 0xec446380dd0afe) (w 0x1ac4039880b1202 0x281c28b851b1026 0x6fc4028c670916 0x1fe401887ff0732)))) (q (q (q (w 0xfe405387fb0466 0xbcc1fb82e10ad2 0x31c40084e71006 0x5ac06587db04aa) (w 0x1d340408196818f 0x32c3ed81bf018e 0xc43ff87f902d6 0xb845f289e0818f)) (q (w 0x65e1fc83f70756 0x15c3fd881f0f19 0x32c14987da80af 0x89c1a880bc8467) (w 0x3417d80650032 0xe1c3958d6d030a 0xc4418589e500da 0x28b417087db0f5a))) (q (q (w 0x32c0df83c90d22 0xc7c01887ff0ff2 0x8cc06385871c26 0x15a41fc83ab07ee) (w 0xbce05387fb02d6 0xe6c245833f0d75 0xd40068d6d0e56 0xbcc15c84bd044e)) (q (w 0x15742c38e130466 0x15a43d683f907ee 0x5ac06587db037e 0x31c01887ff0ff2) (w 0xd4c21f40358e9a 0xefc25e84b90e9e 0x273425c41bf8aba 0xc94197843e844f))))) (q (q (q (q (w 0x89e11384a50606 0xfd4113874f1065 0xc40b580cb037e 0x52c0958405014e) (w 0x384c01a81470292 0x31c2b485870e9a 0x10fc20881708297 0x52c13082d702f6)) (q (w 0x161c0a481471c26 0x29c06385690062 0xa4c3a68035080a 0x1fe402b80cb0fb6) (w 0x201406587db02d6 0x15c401887ff0fea 0xd407187fc806b 0x121a02bc0310ffe))) (q (q (w 0x10a43a840c78852 0xc43ff80350ffa 0x42c20f85e88197 0xf740aa83e10756) (w 0x128451382b91232 0x294c27688010a16 0x1f446ca880b0aca 0x1f6c47d8d2f1006)) (q (w 0x1b402b874d0ae2 0x32c3fd80350ffa 0x1fe401887ff0732 0x152c27f8b2a81c7) (w 0x1f440a3cb230a92 0x544085803f1006 0x1cac3b68919030a 0x32c3fd80e300fe)))) (q (q (q (w 0xd43fe806d0ff2 0x31ba01fc0570e9a 0xc43ff88030fa2 0x23ec01f80350ffa) (w 0x32e02b85710e9a 0x25e40f38a0f15d5 0x344c37486e10c62 0x139c2528c890a2e)) (q (w 0xfc01887ff0196 0x23ec0ed880104aa 0x32e02b874d0ae2 0x1fe2071c4291aad) (w 0x5fc18040cb8196 0x5ae2b384068297 0x2b6c6f5822d0815 0x275415e89570dce))) (q (q (w 0xc4c547866f0cda 0x34bc40187d10942 0x76c1cc850b0fb6 0x1fd440287fb1232) (w 0x1fe401f80570e9a 0xc43ff80350ffa 0x1a445168aea80af 0x10a41d689fd13c2)) (q (w 0x1ff43fc803f00ae 0x200401887ff006a 0x28b435a8aa680af 0x1ffc01f83990626) (w 0x15c37287d10062 0x1fe401a87fd0196 0x1c16786e08063 0x9541cc8c890a2e)))))) (q (q (q (q (q (w 0x2be40c8899a806b 0x1aec32b8e29090e 0xd6c17b403f9386 0x188c18883150cd6) (w 0xe2c3194057826e 0x16f2065cd910a6e 0x2cfa0bfc3ff09b2 0x64658c889d036e)) (q (w 0x26120dbc3890911 0x8c15541bf81e6 0x6c427941db87da 0x2c4a0d8c4b9097e) (w 0x2ac2013c027005a 0x4cc4044227889a 0x1fe43ff83990062 0xc464088088267))) (q (q (w 0x8cc26787fe8467 0xc46e188088467 0x1fec00f8c148527 0xc440487ff0526) (w 0xa92149c2330ffa 0x11ac494811516fe 0x1ffc224878c857b 0x20141c882bd0526)) (q (w 0x305c1ae81330fea 0x7c3a685e50526 0x1ff42bd86ff0cae 0xc440487ff0466) (w 0xaf200fc7fb0ff2 0x22745ad835d074e 0x8cc09987f5100a 0x179432b874d0526)))) (q (q (q (w 0x1bd445b89010dfe 0x7c2bb86fd120a 0x7e01888090ffe 0x4ce1cc8429182d) (w 0x1fd440281910f19 0x1bd445b89010ff6 0x37042bb86fd120a 0x8cc3fe801f014e)) (q (w 0x7e01888090ffe 0x70c5be8bd1050d 0xf6a0c8c6ff0bca 0x2dc3fd82510776) (w 0x8ce01888090ffa 0x1db407781870145 0x2dc3fd823317d2 0xc4404801f0ffa))) (q (q (w 0x2dc3fd8ba304a2 0x28e01888090ffa 0x1ff408e8e170ff1 0xc440480a30e9a) (w 0x2fa423780d08147 0x1ff405b80a30e56 0x28e00f80311012 0x1db4068c4390e29)) (q (w 0x7c3fe80b70ff6 0x28e01888090146 0x28c2218d6f0f19 0x28e01888090ffa) (w 0x1cac018881b1011 0x28e40580a301df 0x8ce018847b1011 0xb840108df10625))))) (q (q (q (q (w 0x266c05a8a7d0dde 0x1cac116826517d2 0x2b3440d82870506 0x275437182330e9a) (w 0x1bfc37e86fb0bca 0x1fd440287f90aea 0x28c2b6801f08e6 0xe1c01888091016)) (q (w 0x676197819c8467 0x1142ae84bb05b5 0x7c40fd88ab0a2a 0x3141be829504ba) (w 0x3cc04d8a5d02b2 0x17846dd86ef011a 0x125c3b6843b0866 0xc40538acd0316))) (q (q (w 0x28c2b6801f08e6 0x347c3a640459016 0x20243fa8805008a 0x11607782330062) (w 0x7f427940a79462 0xbe44cc815302a2 0x36ec15c89fd01ba 0x107c21d8ccb0796)) (q (w 0xc440485f50ff6 0x11cc18f8ac7030e 0x2a5c2ae83ab0ada 0x202c05180450216) (w 0x7dc3ed40ef803e 0x1fc25c84bf02ae 0x34dc1a3880100da 0x36ec33e83130e56)))) (q (q (q (w 0x125c4b2838717d2 0xc7c2ae82e101de 0x1d340c38a97158e 0x24042b68473014e) (w 0x15e437e89d50dea 0x17d43fd80311012 0x202c05180450216 0x7e3b687f9003e)) (q (w 0x15d437988db1c21 0x11600f80311012 0x147c29088e3136d 0x1bd445b85210c96) (w 0x1fd4402851f0aea 0x28e00f80311012 0x28a053c1151a3d 0x5c3fd878d08b6))) (q (q (w 0x202400f8ab1008a 0x202400f8ca10062 0xdf468240178062 0x23546cf85d2803f) (w 0x238c494895d079e 0x48c50a894f16de 0x1bf44ea8901023e 0x118c37a88b70b1a)) (q (w 0x1bcc46d889908b6 0xd0c49440318aee 0xa0c143854b046a 0x1bfc2f28ca10062) (w 0x116c23186f50b1a 0x15dc37988db1132 0x33b428084888063 0x24145978b7312b6))))))))) (q (q (q (q (q (q (q (q (w 0x253c37986fd11b6 0x14e0298846808b 0x28e33983df0031 0x3be2b585930b6d) (w 0x2af20fbc4791639 0x2aa429e41fb912e 0x10dc04241fd8616 0x8ce0958826810b)) (q (w 0x94613b80e902dd 0x26ba149c4770339 0xa562268c510a86 0xaf62b68477063d) (w 0xbce43180b710a9 0xbde3bb80b70ee9 0xbee42d80b71099 0xc7e42b80b71091))) (q (q (w 0x12940c08e490975 0x9cc0bd433f89ce 0x14541a9834f0302 0x37c154434386ae) (w 0xf240378b870f0e 0x24042e689050326 0xeb432786510caa 0x6d44a242a98852)) (q (w 0x266428a82dd0976 0x8340e985dd064a 0x129445e84dd09b6 0xd5e4d183ce83a7) (w 0x267c16c83531905 0xd4e27384a51982 0x1d1216bc2d70025 0xe463a58add15c2)))) (q (q (q (w 0xe9e3e282110b2d 0xfd21e1c8db0785 0x1b2c17084430756 0xade21482b70faa) (w 0x180c37089790b45 0x27441cc8b3d1b32 0x12aa1e5c0810a16 0x12721efc52905f2)) (q (w 0x157452443ed874a 0xbe42388a7b07ee 0xffe07e84b687f3 0x42c55d8c211ad5) (w 0x10161cc80811276 0x5a203c2b71089 0x1dbc1e5440b93a2 0x1dec3a184118ee6))) (q (q (w 0x5c65938170887f 0x11263ad89df0ea5 0x1b1418a807315bd 0x1d6a23dc2c1145a) (w 0x218a242c7e90816 0xbac47a4487977e 0x12ae1f98d190716 0x10b428580030102)) (q (w 0x12de1d686cb084a 0x1d9462485bb094d 0x23b453a80dd096e 0x1d0443787850312) (w 0x142c3658aab01b2 0x1b9443c8845102e 0x218c1d688870006 0x1e9225fc4870fe6))))) (q (q (q (q (w 0x21140408255061a 0x1fcc25f828f0eca 0x7ca243c863090e 0x235449441f384aa) (w 0x121e2438016897f 0x35646cb8af914d9 0xe2c1c9869312de 0x13141f980e101be)) (q (w 0xc43c88170a16 0x133e4228255110e 0x62464182610181 0x1e141c385090e82) (w 0x14f429c8417048a 0x145c40e86e1151a 0x12cc1678a9507f2 0xf142b384cf09ce))) (q (q (w 0x1ec43f9825507c6 0x9164228487002e 0x2fba1e3c115078d 0x61c25381590066) (w 0x1d943c2828f01ea 0x91600b8487048a 0xa3c372840710f1 0x21bc00b84870ace)) (q (w 0xd44374407848a 0x101c3b289d1108a 0x21bc00b848707c6 0x170c4a34407848a) (w 0x1fcc2758567002e 0x5a122c245080e 0xa3c00b44078f62 0x9a4078827a890f)))) (q (q (q (w 0x21bc57688448967 0xec60583da899f 0x21544e0824510aa 0x2f7a269c017048a) (w 0x13fe21884d994f6 0x170a280c50b1389 0x134c122885514ca 0x1d9453284ce8a0f)) (q (w 0x5c280828f0cde 0x107c15c824510aa 0x13ac43c87f309a6 0x141c4dd858519ce) (w 0x6f46c044cf8ace 0x361c31c89290492 0x181c51686bb193e 0xc0408b4d0c06))) (q (q (w 0x211408e8707110e 0x13ae53287ba89a7 0x2b043b283cb10de 0x211442a8003002e) (w 0x26fc3f9450790f2 0x133c0c085670a0e 0x1aaa283c2450076 0x3ac07d8bef104e)) (q (w 0x42c44a40fb8772 0x107c06e83b9104e 0x3244246886f0886 0x29c407d87650a0e) (w 0x3ee1228855099e 0x1aac283c609002d 0x6043ec841501f6 0x91442a84cf0076)))))) (q (q (q (q (q (w 0x14d6082801681f7 0x21542678a7101f6 0x14ec00b40fb848a 0x133c27588548a77) (w 0x134c3f94245848a 0x218c122886f080e 0x121c0b540fb81f6 0x3ee07d8765048a)) (q (w 0xc17681c706d9 0xe646f3874482d7 0xa3400b41c78ea6 0x20a46b48192848b) (w 0xc18087171202 0x25820c9c429075a 0x133e68585370a82 0x388a269cd0f01f5))) (q (q (w 0x4ac0b744eb801e 0x168e6eb80168b17 0x1e9c24e834713f1 0x372c5148da68b5f) (w 0x9ec3a181a10312 0x15841dd82b90b5e 0x5c2d183db07c2 0x16be203874b0eb6)) (q (w 0x16be2d784390e85 0x265c0c483910ead 0x3ec3a18439041e 0x101c00b85af0b7e) (w 0x6ec4bf833e8723 0x145c45e84dd041a 0x194446d899d0b4a 0x139c25285670c9a)))) (q (q (q (w 0x343c07d858d054a 0x1d2c12a839109ce 0x1e841104391880e 0x12ec13081b504e6) (w 0x98627384a51906 0x9841a1820d0c01 0x139c2528567152a 0x5b2130c6e5080e)) (q (w 0x256422d83310c96 0x26743718899155e 0x1934328865311b6 0x159c0c482a50e8a) (w 0x95427384a50006 0x16343a184070e96 0x1d641c885a104c2 0x1d642698743002e))) (q (q (w 0x9544ee416d89ce 0x140a130c4070e96 0x95400180a50a42 0xa040ee84488663) (w 0x1ba437085e512f2 0x1d4c1c583651b32 0x149c0de891683bb 0x369c12a84c303ba)) (q (w 0x1d4c16084ad0a92 0x1d2c3af88b70662 0x5b43ad850b080e 0x22943ac83910eaa) (w 0x3240f541dd84c2 0x1794141828100a2 0x15240ee81f30dd2 0xb046d384ad0346))))) (q (q (q (q (w 0x142c13088a50ea6 0x101c3a5816d0eb6 0x1463ac83910eaa 0x32610685311179) (w 0x9420b6c5290b71 0x1de20eec6ed04d2 0x31540ee8c6d01ea 0x5c41c82050e6e)) (q (w 0x7763f386e510ca 0x81439b81850ef1 0x1b94432883903ba 0x101c02884870fce) (w 0x9465a4801683bb 0x2d4a130c58b0f5d 0x28741984343922a 0xe4612a80a509f6))) (q (q (w 0x23414183430e71 0x98c134810b054e 0x31242538c6d02b2 0xe443bd818701ea) (w 0x24b448c89e88687 0xa9a1a1c3430eea 0x31b40ac82690066 0x1dac0c380f51892)) (q (w 0x29845a483ff0686 0x1b9420387490ace 0x121c00b805103ba 0x16fc128403380a2) (w 0x159c01980fb054f 0xac2019c05103ba 0x324466180eb0466 0x1f3a028c3b9121e)))) (q (q (q (w 0x3ae4b683b901fa 0x77613081290f5d 0x8dc1b4847b0e19 0xb043ea80d9012a) (w 0x2561cc84290a16 0xee420f8dd707b5 0x71c3ab40d98eae 0xeec0fa41c78066)) (q (w 0x8de6ec874483eb 0x159c130ca61002d 0x379a158c4e7038e 0x1e6c41d83438732) (w 0x2982158c0330562 0x216427381c70ace 0x14fa158c0170562 0xa9432986e30c92))) (q (q (w 0x1f9415882550a16 0x2e5a1c8c033080e 0x2a2c5ae43ff8ac2 0x246410087728893) (w 0x1f0a23dc01701ea 0x38dc13e85870ac2 0x1f8412a839f106a 0xa3c23d85670686)) (q (w 0xcc0e382b10722 0xffc5104391880e 0x2541cc87951c6e 0x1e7c3c5879304aa) (w 0xcc00b828f0722 0xac428581c7080e 0x3154636801a838f 0x6e1478ca501ea))))))) (q (q (q (q (q (q (w 0x1402158c50b0fd1 0xee41ee86df0572 0x1d546cc80d90206 0xf8c28580950e86) (w 0x212a04ac3990ebe 0xe4614780510dca 0x36621480d90ea9 0x20d412a83990cc1)) (q (w 0xe443f1850b07ff 0x107c21480d900a2 0x71c1f184070e92 0xa3c07540518066) (w 0x2b243a940d9838e 0x1d2c2428c890a2e 0xcc0e383e3080e 0x20ec41887e881d7))) (q (q (w 0x101c075828f0dca 0x1122028c0510066 0x954152864f0566 0x159c14782b70fc2) (w 0x14401981c7080e 0x1d2c04a875281d7 0x3ac1ff87e2812b 0xcc285809501b2)) (q (w 0x14420381c7002e 0x2d41b94033802e 0x1f8a028cb5908ee 0x5a04ac7e10582) (w 0x3660c2801b8036 0x2a8429f83951251 0x147c46d86e312b6 0x193432984fb0a42)))) (q (q (q (w 0x95400182a51226 0x71e12a89a481d7 0x29420b5c6bb02d5 0x3382147c5e51b56) (w 0x23943c54373837a 0x179435e8a508723 0x329c07286a10bfa 0x86a1cac3ad023a)) (q (w 0x22b44ce86e30cd6 0x193432886531c5e 0x47400182a5000a 0x26c2002c3ad04aa) (w 0xffe2f3821b99ea 0x1c5c45b89b90ef5 0x10e4203c58d0b4a 0xcda23dc517083e))) (q (q (w 0x345c26d43378026 0xf6c1f0855d0776 0x20e468e8856890b 0x26a460544d38fce) (w 0x140e0b78b37020a 0xdcc2e74531871e 0x215c08e825514da 0xc43487e71072)) (q (w 0x4d421f43738066 0x40c3bc843f8ed6 0xf143d8803317a6 0x139c2c5c531001a) (w 0x95418687988b5f 0x20e442b85b78102 0xee43d880330fce 0x59c63545b98b5e))))) (q (q (q (q (w 0xb7c1a8817904f6 0x341c7810307c2 0x5e61e2843e82cf 0x15841dd85b902ce) (w 0x14c43d880330b5e 0x16c42f8443f89ce 0x5e401945af85be 0x2f5c5e941798f62)) (q (w 0x13840dd862c8b73 0x1de40818bd30aba 0x20e4040800d04aa 0x17766ec87988b77) (w 0x1f9c42b811d0b75 0x159c29887b10066 0x2e439445bb887e 0x19c205cc0030fda))) (q (q (w 0x50430185e1948e 0x87c05f80b91502 0x6ec031827b0372 0xb7c1a884e11572) (w 0xf8424285610aba 0x4740bc810317a6 0xcc09a85bb1c7a 0x159c298800d0f62)) (q (w 0x16bc26f4485887e 0xee43dc89a11922 0x14c40068567090a 0x170a242c43f1376) (w 0x26ec1ed826f0b56 0x16be25285670b0e 0x16ee1f082730301 0x16ec16986630b85)))) (q (q (q (w 0x129412685af0ac2 0x10fc2c389bb090a 0x16ea21fc5310ace 0x2e2242c6e519e2) (w 0x87c05f81411502 0x19408e827b0372 0x641a8834700be 0x181c006856107aa)) (q (w 0x134c71e8ca70d42 0xbf41dd84850572 0x10fc170853105fe 0x19601987b10756) (w 0x20e442b8af71671 0x37408181790fce 0xeec242806507c2 0xb843d880330756))) (q (q (w 0x14c421f82ff05fa 0x137205cc58b00cb 0x2e425284e70b5e 0x14c421f806b00ca) (w 0x9cc19f40658ace 0x260c1dd820d07b6 0x107417e806b19e2 0x16ec008838f094a)) (q (w 0xcfa05cc4e70dca 0xf6c139826f074e 0x47410d41798dca 0x9be381821f8eee) (w 0x97c137818907fd 0x5e42b083d506c2 0x14b41ba81bb092e 0x9345398a59065e)))))) (q (q (q (q (q (w 0x2ae468780b90336 0x1b942dd82d319be 0x159c25284e7083a 0x443d8838f0066) (w 0x6e413d40b980ca 0x66c0358321041a 0x1a3400685670afe 0x157416f8325068e)) (q (w 0x2f4c1f081f50ac2 0x1ec405c8103041e 0x276a035c00d00ca 0x1840bcc0bf048e) (w 0xbfc1fd818d00b6 0x110c09a8ce50772 0x63402e81788337 0xde41c0837f09ca))) (q (q (w 0xf6469a855d0032 0x1274221819b05be 0x4d405c8567092a 0x3ec00b80650066) (w 0x29e4459405d801a 0x1dfc3b5877b04aa 0x18c458780030ee6 0x22640bcc71f0bca)) (q (w 0xcc126c4430337 0x145c6bb427381f6 0x1ddc0408255014a 0xb4e3b9876b0ef6) (w 0x1742bf8273082a 0x1ec401980b90022 0x5c035800d01f6 0x32441a880a280bb)))) (q (q (q (w 0x15fc16942738772 0x1dda169c033092a 0x9cc16984430b9e 0xcc05c856700ba) (w 0x1ac07d80650f62 0x4744c5405d802e 0xb4e1d2818c84e7 0x6ec10f433f826a)) (q (w 0x6429689ff0746 0x35242bf8499067e 0xae41ec8d350aba 0x16342d285170ace) (w 0x5e444c8443082a 0x44006803301f6 0x2ce45178d8c843f 0xe1c3b9876b0eee))) (q (q (w 0x5e444c8443082a 0x44006803301f6 0x33741f080dd043e 0x2e4006806b00ba) (w 0x140c00b80650f62 0x34f202ec017071e 0x19419280391986 0x11cc20a406b8172)) (q (w 0x57c0c48776843f 0x11cc41b82050e6a 0x40c3bb43258ee2 0x105424a8cdd07c2) (w 0x11cc1928858867f 0x16fc05c8011067e 0x1f94032838f02de 0x4405c821f0f62))))) (q (q (q (q (w 0x29dc3b3432580ca 0x22340b3433f8ee6 0x11bc3b8833f0206 0x40c16941678886) (w 0x337469a83e10032 0xcc09a84950932 0x5bc03585bf0172 0x1daa169c065071e)) (q (w 0x1ca40af833f8312 0x1ec40b387e1104a 0x4405c821f1a1e 0x1dc40198325023a) (w 0xb4c032838f02de 0xf840428bdc82bf 0x57c59b81050776 0x2e4032805d00d6))) (q (q (w 0x26a465c405d802e 0x1782035cb37020a 0xa1c1c286450746 0x145c27281bb00c6) (w 0x5e42e785a50886 0x47417e858d026a 0x148419c8ce080c7 0x18c2d280190efe)) (q (w 0x163400181790b9e 0xee43b580638eee 0x285a042c55d0776 0x169422b845d0efe) (w 0xc3bb81790b9e 0x2fec09c415f8b1a 0x16c03080bd1502 0x209c24784430216)))) (q (q (q (w 0x214008815f082a 0x16142dc80dd0206 0xcc3d88c4d01f6 0xce41a88cdd0ace) (w 0x2141ec876b05be 0x1ac0b785b90206 0x2e402e8c4d01f6 0xcc2b3838f00ca)) (q (w 0x1f3a02ec0170f62 0x1d9a032c3d107ae 0x2163bb81791546 0x4401981050202) (w 0x2e45eb83dc8173 0x3ec246857f00ca 0x1963d884390b7e 0xdf405e84b10e45))) (q (q (w 0x2ff404b877305c2 0x9ec5718063066e 0x15842ae83b907a6 0x10e421b8431026a) (w 0xa1431f867080c7 0xdf40dd80bb0273 0x157c70488bf0b52 0x47413d847b04c6)) (q (w 0x340218037007a 0x2f4c1ee8bdf0eee 0x161c03180b909fe 0x10c409a856700ca) (w 0x182424684930922 0x10e42df80fb0ed6 0x4e2031c0330f62 0x9ec13188bf0376)))))))) (q (q (q (q (q (w 0x33245cf8c470afe 0x86a032c033026a 0x16a426e80bf0376 0x9ec2bf8ae3012e) (w 0xf742b0855d12f6 0x4d42b3837d00ca 0x18240b780130f62 0x2552032c033023a)) (q (w 0x25e2b0897b0afe 0x2e7c2bf8e0904f5 0x19404b83dd1992 0x124c248877708f6) (w 0x16fc07d876b091a 0x18c06e87b10872 0x10dc304816f0026 0xee427f40138862))) (q (q (w 0x157423d8d4880cb 0x342dc8bd30afe 0x18c06e80650026 0x4e2df80fb0ace) (w 0x22f43e282171809 0x159c0b78a1104d2 0x9ba031c4e7094a 0x129455c803304be)) (q (w 0xffa032c56709ce 0x6cc25d8229017a 0x260c1c181bb00ca 0x18c2968d491572) (w 0x26641e88cf114f6 0x4c25284e706a6 0x159c2df84910926 0x10dc21887b10066)))) (q (q (q (w 0x101c07d40138872 0x18e67385170a52 0x126c1c280af0319 0x2164139873880cb) (w 0xe1c1d1825518f2 0x25c1268064812f 0xcc09a80fb0ed6 0x19617e806319ce)) (q (w 0xa742ab852d0545 0x1943b8816d0b66 0x19620f80630ace 0x25e3e1855b04f5) (w 0x26ec2b380390b66 0x18240b7810500c6 0x21407d403999ce 0x339c3d880330072))) (q (q (w 0x11d40cd80fa8073 0xcc03280390886 0x10e421b87b1083e 0x26b201cc01319ce) (w 0x104c01c40638032 0x4c673860900c6 0x215a009c4370862 0x47453340399c7a)) (q (w 0x1f82032c77913a2 0x19441c883b0822 0x107c1e2876b0066 0x1de2032c7b10026) (w 0xd43b940858026 0x1dac03280850066 0x19600b805d0f62 0x26642e18c7519e1))))) (q (q (q (q (w 0x21625284e719ce 0x1e2c3c983cb0f35 0x2ee0018ddd0173 0x2f63f385b71071) (w 0xf4414f80390176 0x182403183c50066 0x170c3d88085083e 0x2fe0098435087a)) (q (w 0xeac05e8aad0171 0x2fc53883dd0072 0x1ec401983c50006 0x40c21a843d010a) (w 0x2ea05cc41f0026 0xf7c01c841f078a 0x21430480630172 0x1ec40098435087a))) (q (q (w 0x231c04b40bb8066 0x2ec05e40978b66 0x1ec401983df0072 0x10f4042860900c6) (w 0x2e605c8013086a 0x95428583931589 0x1f9c41c886506e6 0x2ec08e82948177)) (q (w 0x2f4a05dc0330072 0x2ec1dc8cfd1c46 0x182403180b901f6 0x40c21a843d010a) (w 0x17420f801300ca 0x1ec401981350ace 0xadc3f44013802e 0xf8c4e887e10fc6)))) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,32040297747438611535831065),(3,202317522141225),(4,1914090322020401200),(5,3099350253504691224580),(8,163),(9,16711999701),(10,1121522765482082451),(11,180),(12,119860593524871),(13,9187446910598708928657),(14,119860593524883),(15,15436669071),(17,153933305790469),(19,544973491284549637),(21,3578997139463481761797),(23,1020088284738206932730942390277),(24,38387859362258608653352991),(25,16711999512),(26,75264155698150365819379737),(28,68917036823248722171969561),(29,139649050722388),(31,32040113302515872644481049),(32,8560320698774942154901),(34,933445177480538992481072070687),(36,3468379716069084962823),(37,6896712543703496560642099014475796),(38,3984933620767869100057),(39,38387305811297266483585049),(40,631424987086856416845465575609),(41,64685353223780759960363033),(43,446467414801715219527454442009022712422406),(46,609135416033179943446514507801),(49,119860593524882),(52,7261375016956275485900498782453806),(53,990909028359381125),(55,1261055727171215367),(59,15090697706924220629017),(61,1771072099553237975057),(74,954855486757838888),(75,5192928282312582778410248137253012),(80,38387379724398543164219460),(81,9076811512392852275335),(82,69826371166256),(83,544993833457541145),(85,1108009218089869462),(89,16040190086),(90,1108007568822427783),(91,8120885333),(94,1008898681950887961),(99,3579051196404583309334),(100,628947897455209185316793852072),(101,64641419521848040313762151105789763650),(103,9187478468785342161058),(104,8302034749398522765457),(105,69823915677937124003561619),(106,572023679639347225),(107,4685959440113609506864),(108,1121514515252584593),(109,314468810313172556428769566786),(113,1531277205459083332),(114,227054990180374),(115,8301958159064376705157),(117,572012684523585577),(118,99516339626118),(119,9445881510652762874046),(125,139654688727166),(128,75263823593770421912248452),(131,96717976684280812919078953),(132,999917328669024391),(134,14647012049144898576388),(141,423386198627786759),(151,92915846799445),(152,69825901346854),(153,66526963736649),(157,56630687973383),(162,314467903545016366662001721416),(163,3800421132488621236246),(165,572010484828807185),(166,9445854487954815623337),(167,9150598491985956544632),(173,14942245541958624911366),(176,1121518367436087431),(178,1130529965207118029),(180,1013422626637553797),(181,1945613319650598937),(183,9798992004),(184,66800014443165943831085196),(185,20804984882),(187,229255087431748),(191,42374213577181429352227435052864430230),(192,1121523316177797284),(193,262472608284858969597722083359),(200,1697979119738609705),(201,69825498636373),(202,66525352632327),(203,334874739488175956789099978614965746868249),(204,1711554781082394697),(206,9445881518899636977883),(207,1010265461440143035058579062815),(210,160531382312964),(211,160535408869413),(212,160535408844804),(216,74962108715263623284949125),(219,1585320401457242185),(220,1026915284316102788),(223,5903665252851260727429),(226,454917443602161712),(227,3375145),(230,10847144907794660253702),(231,27450146922),(233,609138438975003873309863084200),(234,572012684523569183),(235,2951807851951399550984),(237,465552803077886752121695516220810607116306),(238,8523395679379461972100),(239,176473696837640),(241,89471284000404110582022148),(244,6510313489),(245,1878056575655550996),(247,1013429776952729733),(249,202317522313257),(250,120410818715796),(251,9408956492909435781240),(253,5030646720144626139965332349321350),(254,61151141045592451034639982396751511600),(256,454916894517534793),(258,55530236485649),(260,3984960646214394224713),(261,26911522862),(263,1013428127954018461),(265,12544240880419607224340),(266,15495837037348654850114),(268,2621457),(270,102266259734690),(272,8560320698774942482564),(275,69827109331031),(278,202315508604967),(279,11806393638217872670786),(280,1612459097813557295),(281,1040449725516685447),(283,83571407249432),(284,27717001319),(285,25569517671),(288,1585320401457291344),(289,77380661420849021262217422),(290,16711622825),(292,222108462751785),(296,140754200477849),(304,136905708339353),(309,572024230268166185),(313,47831507476497),(324,74659729681894428019957924),(327,1072094461511566684749595615236),(329,9445881518899636953303),(331,127243353552982406831742998),(332,572024230268166182),(336,77380661420850670462550222),(339,1148554810687758489),(340,794787731945764712415916007449),(341,262474421489161483201370275844),(342,32039670540121858879045636),(343,224307217989731),(344,125355600748584),(345,9999810584),(346,950348591616016516),(347,9076766413716831510601),(350,140202431144086),(356,202318663221295),(357,15790890358139135819842),(358,176477454934023),(359,1042420777233988328635064721433),(360,14315123807345938309124),(362,2693539900480882352136),(363,1031444175261311109),(365,125358554316997),(366,116561924366468),(374,15054128489496455077954),(377,1144031967324389497),(378,12027736546106405347334),(379,117661972529273),(381,1035945576267456614),(384,210015244525655),(385,126457663250566),(387,1540278906820042759),(390,391839557940879368),(391,990910129817165977),(396,1950285696326287382),(397,1013427027301343385),(399,1008923978503233632),(400,76775866388575340004229286),(401,15053020595190753755202),(403,8458787436891633247941799075921942),(405,135802035544228),(406,932334193106534532),(408,14020097511452830244905),(409,1585336894332993567),(410,69825297309718),(411,8043730788922128744582),(414,1860104853671370855),(415,1013402285940809768),(416,572024229395660831),(417,53332153016351),(418,1603336998922854436),(420,1153045214564819104),(421,32039670463543069605273606),(426,188574767833182),(427,1481734860644581396),(431,202317387915312),(432,1031423832416952468),(435,1860056470931497033),(437,153934379556871),(438,27448393774),(439,195719982784580),(440,1153061706769506511),(443,7637744768020833730696),(456,756674562225774632),(458,3911101603527948312601),(459,32644797613789417134792777),(463,436896998315393055),(472,841831266642862133021270769670),(473,14021065786471555457094),(475,14757823148216879308818),(481,1860109799929938007),(483,328800158273970193),(486,3791270980423181855926555536585796174901092358),(495,1153061707843297487),(502,9445746396615486472337),(505,32644723754747830737379353),(507,122060220711062),(508,74357498236005118887190696),(510,549498534341771312),(512,940871306079361403329406582830),(514,74356870952060642312658969),(517,1026874047126118425),(523,202317522083857),(524,130870131074887135841820697),(525,423386195809214484),(526,574473397570477072627467960454),(531,123314344747336099095494722),(535,12101424440460393521157),(548,126037305911877119771418709),(564,1603338098971279396),(565,2555846082063747991168796903096350),(574,314468809648981669088101392409),(577,31133418946815949248544841),(579,16711622809),(593,1720514706907258920),(595,8301863581822666064020),(597,662117401497657947191629614601880826496725128254230536200),(601,117110136406163),(603,2150185508172285563664812378103829),(607,7708157480654203836258331524612142),(610,2150185507870054108760055572799508),(614,38387490427381533314138158),(615,4685968450061643415620),(616,1715931938080210966),(618,68009936495049693761577108),(619,69219305189672520399831245),(620,571997215223580456966214533268),(623,1071984270166769830),(625,1031423831812808851),(629,10201784453),(635,15385039471619370197028),(636,841832173078940899014577651718),(640,229254953140292),(642,227055661408287),(643,15302566035),(649,45632484220935),(650,15906472108),(657,14093884496543895789647),(659,4649079464414407147566),(663,69825498636313),(666,14295408773),(669,959367887646392473),(678,1945622115810689074),(679,208915397189701),(702,69827176546352),(705,828761848916811924),(715,139654822838458),(717,9408956494009484279928),(721,117108190126104),(725,9482775003198496850098),(730,1585320401457340496),(739,1751936540138848260),(740,229256362557532),(741,1769950938648330244),(742,3449113),(743,69825297309721),(744,26106216494),(745,1823994134176776196),(746,116553869893655),(747,1842008532686258180),(748,9187509997278986576008),(749,3911169136079868846086),(750,123153825923159),(751,1860104299619860505),(753,572017631654445087),(754,3547447),(755,14361501719),(757,544983385748217876),(758,2400521),(761,108097937136992260),(762,1148541614467752086),(764,262471398990104467993576652804),(765,32040334640926759022247961),(770,3514649),(771,3547417),(773,8301994186211859808392),(774,3350811),(775,3383583),(776,436896997040185369),(779,9150125540349682696242),(780,3252517),(782,3579051201349634146324),(783,1008876141962584151),(784,3252519),(785,15089819494548301324294),(786,196819494387759),(789,20892801507336),(790,1771072099553237975048),(792,3547433),(793,14352044320389790793794),(794,14499618272979467206722),(796,14942340130748496445506),(798,136904768676024),(801,3449143),(804,117654254436433),(805,490941842641666094),(811,3547457),(812,25636626542),(813,66526963793993),(814,6308091860250353609142682482032660),(816,59378997002281),(819,3252551),(825,1108009218089869447),(826,2693440830086247030804),(828,1878068121400131634),(829,1396255530918010930),(830,12101519022650443767878),(831,13208440770560141221961),(832,756685010740740136),(833,1540298698364862486),(834,1144052310102196423),(836,4464598510128979419209),(839,1564845),(841,38001785876701416494567348271799950820060636192793),(843,1013431426018943123),(845,77078097834466849771413710),(847,69827109421148),(849,67103316016394208050987140),(851,88520954478622),(852,31133234447846166000902212),(859,102769468016189223712923685),(860,963850593599782998),(864,1878056576460955721),(865,14647043593583743614985),(869,454914145604223049),(871,3449191),(872,3481959),(875,1715922041267961924),(876,7896021699202881994838),(877,6789163017631221293095),(881,3481969),(885,13208440770560342548553),(888,68008866570379870677942408),(891,544994933439070225),(892,9445746396612265189471),(896,10920801280799883427865),(899,436896997912944662),(900,1117012568181407864),(905,3137893),(906,8302034753246813462673),(914,6789090951233976533001),(915,170430141186079),(918,7895967656007152246870),(926,1787976885251268612),(931,1585320400450560031),(944,812187196989031197201966637124),(948,108210962383546307593183300),(960,3022896),(963,193520556744781),(964,11437373185048400936964),(967,981901280825409620),(968,6896281736338326593711902633959430),(979,1153045214430617760),(981,193528878342224),(983,8523395679379461947524),(984,136904701288617),(985,959367887847760019),(986,9187523500931043066009),(988,1121518367436087494),(990,1616862093402497118),(992,9408960992110882447510),(993,1049455825259896980),(994,9224493560170953719986),(995,202316918104081),(996,229254953082957),(997,30528955942405000778661896),(998,66498779207020608142491780),(999,8597142120530351399060),(1001,549494686453735501),(1003,77078245489489180878422206),(1007,1108007568553951367),(1015,7859141721854412128389),(1019,8302030245798761267240),(1027,959366236432547864),(1031,122407650373614628820762655),(1035,1144039658134085701),(1037,991249),(1040,9408911461862038323398),(1042,40133852315665),(1045,136347495112727),(1047,1116972980930379896),(1048,53332488560681),(1056,66526963752991),(1064,572004986935377945),(1071,202317387923473),(1077,202316918161449),(1086,1031425481885515910),(1090,1657368648639635497),(1092,123705863905296),(1094,117111747141780),(1095,572004987136761929),(1096,92365486956584),(1099,95668787273862),(1100,25636626526),(1101,1540282755446382614),(1102,14021056786419528933453),(1103,14021056779272367808580),(1104,26575978545),(1105,7821991510931818577945),(1106,3416421),(1107,3023205),(1108,29319661214948087363190792),(1109,1148536116574019782),(1110,3383639),(1111,71939646596776409689276550),(1112,3383607),(1113,10920801280799883444249),(1114,210015244525599),(1115,3416445),(1116,4501491996077509541968),(1118,74357719601440902301991080),(1120,153937466564628),(1121,210015244730471),(1122,26391030841380),(1124,9408915964910768808070),(1125,141304291631265),(1126,1720545490481430550),(1127,572013783833829449),(1128,1108003719121936531),(1129,815249949046530182),(1131,1148539965200285846),(1132,3514711),(1133,3383679),(1135,3984960646211441074212),(1136,1540278907021344799),(1137,3911128625126249611310),(1138,69824827531295),(1139,463926291855867921),(1140,30528587061584315375886356),(1143,990909030104211609),(1144,1121531562514907305),(1145,2150173131189928875084353894891550),(1147,207263780995097),(1148,210562987049040),(1149,101715094208552),(1150,454910296507752465),(1151,24696938537),(1152,3416405),(1153,7261914757906635710466344683380773),(1154,3514721),(1155,53332488618032),(1156,26576543850),(1157,106389383272731839600017454),(1158,1026890540740436053),(1159,120960709206164),(1160,841887784256970507512711421961),(1164,10268876884),(1165,135802035544212),(1166,136905774579798),(1167,756688860037677096),(1168,210563859578960),(1169,47831977345055),(1170,720662262176702604),(1172,3911115110478942584878),(1173,140754200223928),(1175,55617265968618711653457993),(1176,4685936918815998287913),(1177,228704928890960),(1178,963872035351216168),(1179,1783627769692610640),(1180,53332622835753),(1182,391859901523443743),(1183,499956189527375938),(1184,2810167),(1185,515039277629059442638784151688),(1188,10810269459887294103618),(1189,3449209),(1190,9150598491986426708088),(1191,991280),(1192,544989986912116756),(1193,66527232278596),(1195,3383655),(1196,83572547723273),(1197,210015244525659),(1198,27112849454),(1200,202868419149934),(1201,180871340670984),(1203,8523669552),(1204,9445746393866841620625),(1205,141304090321071),(1206,1121523864993964185),(1208,990878239953133701),(1209,9076766473640080891927),(1210,3579091739247999762454),(1212,3449161),(1216,3800466176181677580310),(1219,69825901404230),(1220,8412674679793054326916),(1221,22541666271249),(1222,572010481540390937),(1223,572024229193990182),(1224,10201260055),(1225,26576019502),(1229,26575978542),(1230,3449129),(1232,1108003719927357575),(1240,3221536790),(1242,3579091739247999860806),(1243,208915732987996),(1244,208915732930652),(1245,140754200363239),(1246,162730472685604),(1249,193520556802121),(1251,2621481),(1252,1031445275242373253),(1253,1148555905367113890),(1255,3578997151558109806600),(1256,8412530502476195242009),(1257,3468379744108309430294),(1258,3514697),(1259,1013429776952729672),(1260,24181209932205710035435528),(1264,12544240884268099321929),(1267,1787965337157812228),(1269,208915397386332),(1270,136904298405960),(1273,8523669542),(1274,15301713992),(1275,8523669545),(1277,12101392913613734617113),(1280,1531305793096949828),(1281,1148541614467727495),(1282,20804755494),(1284,9372063005861863874720),(1286,125350030385157),(1289,436899746289336388),(1290,262470492295739760873408970758),(1292,14610298737421724516418),(1293,9076870067985173766183),(1295,3911007009242129686532),(1296,486442092244631600),(1297,26391030841352),(1298,66526762426390),(1301,756674562896945192),(1302,3481929),(1305,1031448024021835924),(1306,227057674731558),(1307,8302025743298712567953),(1308,756683907134595081),(1309,170426852696089),(1311,176474166648857),(1312,20892398829576),(1313,193520556679241),(1314,1265558230038773780),(1315,3481897),(1316,74357498236005667501834391),(1317,3210102802481169088534),(1318,693271811877107680972560809990),(1319,3394583760612538630164),(1320,1396174161352769540),(1321,1121531562716111001),(1322,1153058409375146137),(1323,1108007568553975958),(1325,139646433157143),(1326,7674552683927042113669),(1327,15301713950),(1328,1121531562716209305),(1329,22065479058408467467649032),(1331,3579082721600297181206),(1332,77380661308245835431665824),(1333,119860593524808),(1334,2693440830086247030806),(1335,227806659927789626847813509125),(1336,118211795779732),(1338,12544240881519320178708),(1341,1040455223410835663),(1342,1108009218089869510),(1343,756658070088245288),(1344,79167588868105),(1345,767612288778751896471810138137),(1346,1031448570488528965),(1347,9371981886633818791961),(1348,9445746396066401747101),(1351,32644723813290777401393160),(1352,2576128491667288976621953020477446),(1353,25300918313),(1354,628947897455209186966464151720),(1356,4058770141607283261478),(1357,230905965658222),(1358,22542538645512),(1359,1013430326977274009),(1362,12618969118932506058783),(1365,486428896494166033),(1367,210015244730415),(1368,8523817054),(1369,101167216762901),(1370,1035944471051493460),(1371,1035945576267300947),(1375,1477220814515478536),(1376,1153058408100176025),(1377,968391031027835033),(1380,60479649685545),(1381,8449437547608159715461),(1382,1148541614467260563),(1383,69827109404769),(1384,14362534021),(1385,13614192578987347722262),(1386,77681785940469776760602760),(1387,564567155623429272985993978004),(1388,8117310574342186369157),(1392,69824827228191),(1394,2069018730951779147328130038013958),(1395,170430141087775),(1396,1878060425020145700),(1397,1477234008990973960),(1399,3394583752915957219336),(1402,74959046177398833338679416),(1404,1787965337627713540),(1406,991273),(1407,15053020599039849799746),(1408,1612349146651205673),(1409,1585320401323122719),(1410,24696938544),(1411,12618036865012607426579),(1412,124804368728071),(1413,202316918161456),(1414,20804460563),(1415,20803952659),(1416,544961945942671368),(1419,1585336894333083733),(1420,1585320401255964703),(1421,1261054626988498963),(1423,12618969118932506058774),(1424,414377897042845716),(1425,3800421132487279058966),(1426,1333088032240345093),(1428,990909030104211613),(1429,1612345298024710185),(1430,1612345298226036777),(1432,123314344747336098625716290),(1433,8120508433),(1436,10330568534579856220180),(1437,1612358492500041798),(1438,15680187379546696523784),(1439,193520556818517),(1440,99135643833552435346219033),(1441,111229735725244657940938832),(1443,24696938576),(1445,886463599641378489965073776712),(1446,1261048030589820950),(1447,170427658002457),(1448,1261048030455603207),(1449,21475172369),(1450,227057674731542),(1451,194072325898262),(1452,140202431144134),(1453,193520556744784),(1455,65893320078454972151398540),(1456,68916889244808476659810461),(1457,25502244956),(1458,1333091880732368901),(1459,12027736547755672788998),(1460,1117028511703351416),(1461,1130504673687797908),(1464,981897982156013608),(1466,25636626539),(1469,6198542908513638301736),(1472,1878056576125411405),(1473,13208364209366677250121),(1474,1612464595372122159),(1477,7647077554179324191286885519400968),(1478,13209454080476299665487),(1479,66522131365896),(1480,66522131382280),(1483,117112082473053),(1486,186923084324932),(1487,108312969494662),(1488,1603336998922780708),(1490,227056332455986),(1491,1026940575633997924),(1492,1261055726097432584),(1493,10920927381589449711621),(1494,446468079496825419239521376290528559251462),(1495,36573917158453011477446678),(1496,8117535783463230546077),(1500,1603340297994674249),(1501,8265123246852728389780),(1502,68010121075103512023670824),(1505,194066352693273),(1506,1531274456948449348),(1507,436899747228958792),(1508,572013782424166425),(1509,423355409080950803),(1511,1540282755445891091),(1513,1026937827122905220),(1514,139647641436281),(1515,116010826244244),(1516,9076798001593969737874),(1519,8412697199442405212308),(1521,122408425186410819356295234),(1527,9371914347487110922366),(1529,38387933149231055402188846),(1530,7859209291242790887558),(1531,208914457788507),(1532,56628070391830),(1535,15436906723),(1536,56628070391816),(1539,31133566520765789206003734),(1540,8117490718327281189009),(1544,12987985061900918005828),(1546,66526963810396),(1547,66526963794000),(1549,463918595072901145),(1550,1603336999258398793),(1551,2555846082366163931527589801771038),(1553,6653437517734143567478510691319833),(1554,1116958680835891208),(1555,208914457829467),(1558,170431214927919),(1560,1477290084553793604),(1562,12618036865013211799574),(1564,9372067521007168782520),(1565,12101519022649973981192),(1567,9408961004756541432034),(1574,140204444491960),(1577,66526963810377),(1578,6789217058628868120709),(1579,20805214246),(1580,3579082729299630088214),(1582,1603336998251765833),(1583,1612345298024783945),(1584,210015244574814),(1585,1720444883556900895),(1586,6912548872),(1590,828750302635262087),(1592,170430141087763),(1594,1148554809681158351),(1597,6198813158030546354216),(1598,756671264361996328),(1599,1585320400987488287),(1602,1108003720128938134),(1603,6678478045741919027240),(1606,27448393777),(1608,120960709206212),(1609,8412165710906781261906),(1610,1477220814515544081),(1611,77077323039681759478612008),(1614,1603340847884836900),(1615,53332421566486),(1616,8523817070),(1617,1531276106215890964),(1618,7932928713543084351635),(1619,1540278906820018201),(1620,959367887847833753),(1621,13134536697925339783204),(1625,8120582182),(1628,950360688592978068),(1630,1008872843427635250),(1633,120960574963845),(1634,1148549312122708154),(1636,887310293809660038),(1637,544986138151632964),(1638,1153058408234393753),(1642,30831113605845255811284996),(1644,436899747228958751),(1645,1860056472005304393),(1647,75264192600716641195188359),(1648,38387305910397901178683438),(1652,1261055726500126728),(1653,1031423831812808852),(1654,193520556818509),(1656,1031444175731146949),(1657,59152836575139768046038293450278322222),(1658,11275468849),(1659,1144037465621504206),(1662,1108003719927685270),(1663,1540300897656692758),(1664,1116958684795822165),(1665,69825901404201),(1667,117112082899092),(1668,1319590975911280644),(1669,4058770140507771895876),(1671,140204444549345),(1676,26297162171447533184950280),(1677,1008926177124515936),(1679,544993833457491990),(1680,12101501009351378804804),(1681,202317387915335),(1683,1261048029516054545),(1685,138003609215111),(1686,7231929911397598470168),(1688,8191322730618124664967),(1689,1697926886695206991),(1693,1531279404750774345),(1695,12618144951404268347417),(1697,210015244501039),(1698,55531847458889),(1701,111225160365186050347860034),(1702,1153058410314670233),(1705,25636626535),(1706,69825901404208),(1708,14610298739071461736514),(1709,9187514498681872752846),(1710,32040039520039329344274478),(1711,12101528030949210136644),(1712,1144051209583911096),(1713,13209264929290070597670),(1714,12618969110132251762695),(1717,2951807853050911178760),(1720,107605171330685332583940100),(1722,69827109306406),(1726,671102870770409497),(1727,160531382312981),(1729,274848683283127074027672223748),(1730,97318457409577),(1731,12987985061900783788040),(1736,208914457780309),(1737,463918595274252313),(1738,572013784035156041),(1739,3911007003744437157892),(1740,202317387923497),(1741,207266130018381),(1742,24093122663),(1744,208914457813083),(1746,6789217052029650509916),(1747,195719848296484),(1748,1035947774888738918),(1750,3099350253504691249158),(1752,544992186539352137),(1753,14647034586384019038212),(1755,8523817063),(1756,1477232909882040388),(1759,828750302635261975),(1760,991279),(1761,66526963810389),(1762,59243416400319521383055493),(1767,9445881507353288368288),(1768,756674562762661928),(1769,1720467425155801128),(1770,9150598490336890331256),(1772,8523538463),(1773,828761848245624985),(1774,53332488675359),(1775,1144050652847726677),(1777,136347495620631),(1778,7674566190327676338225),(1780,3579082729299630424086),(1781,1612345298226176079),(1782,990909029164490905),(1785,1697913690206576665),(1786,202317320953929),(1788,1044961022799651021),(1790,8302034753246813429905),(1791,1143996227424780312),(1793,1002763471860651042048936787999),(1794,15238406777399262388249),(1795,544992185599729689),(1798,24696938593),(1799,1108007568553976006),(1802,66522534060052),(1805,13134568225872584286281),(1806,8781690632659889864870),(1807,1108010317802823878),(1808,1035947775090065607),(1812,1589821251701121029),(1813,9408884439714182652111),(1814,56630687506439),(1816,122060220711091),(1819,828761849185116244),(1829,126457864577158),(1830,60479649685552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752872 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19643289d10fd1 0x2b943c8850d151d 0x2164f085470582 0x75c05cc1150f31) (w 0x278428980850716 0x2bbc43483e30006 0x502042c2c10102 0x181c516836b00ae)) (q (w 0x2bbc04286950d22 0x20416083e30006 0x7041c58ae480af 0x4fc4598b4113f6) (w 0x1a443038631145a 0x20416080030d2a 0x2044b1408584aa 0x7041e640bb8066))) (q (q (w 0x27ec1c9838b0c5a 0xc26180bb1682 0x21a412a80810582 0x139c1f1806513a2) (w 0xca05dc0330f62 0x21405d40b98172 0x274442488390172 0x139c1f180650986)) (q (w 0x1f9a032c0330f62 0x4c2b3806500ba 0x139c00b87b10066 0x1f8c10087e880cb) (w 0x299a05cc7e70fc2 0x212a05dc11d0852 0x47404080bb0f96 0x20d420c816a8177)))) (q (q (q (w 0x2fe00180bb107e 0x219447482c1096d 0x2fc42488691072 0xcc03280390172) (w 0x139c00980170f62 0x2ee44538b0480cb 0xb044748255096e 0x18c40d487008173)) (q (w 0x186c6ac83c90d2a 0x38406f815b13ce 0x4145228b38820b 0xc68c82e305d6) (w 0x1e6a082c3ad0102 0x20405c8255061a 0x1e5205cc4e70066 0x9540198081061a))) (q (q (w 0x2e600980b90273 0x2e441f80051069 0x1601980130986 0x1c4205ccaf914a1) (w 0xc19880a5051e 0xe1c330413f84aa 0x10cc535415f84aa 0x11cc0af84950876)) (q (w 0x2eaa0afc5bf07be 0xcc409f87110c62 0x1dcc4fa815f01f6 0x20d441f883b0066) (w 0x2b9209fc83704aa 0xc4c0a1800706ca 0x7044bc85cd0dc6 0xa9451186510ca6))))) (q (q (q (q (w 0x57e12a80810006 0x194c42586e310d5 0x12541c382a502be 0x10ec3ba416784aa) (w 0x19040b9416b8f1e 0x1b2c28081970a96 0x10ec3bd416d8582 0x107c0b5816d174e)) (q (w 0x5ac207805082d7 0xcc2b384c302ce 0x16fc1ef8c4d09ce 0x10cc031405188e6) (w 0x21620b3c43b0d2e 0x74031405380a6 0xcc445b8692803b 0xfcc27d851f0726))) (q (q (w 0xb04001850b014a 0xcc2b3806384aa 0x5b60c483ec82d7 0x5b454489690039) (w 0x5ac07d41738312 0x5e61d2871482d7 0x17341888ae50285 0xe2c32881c112f2)) (q (w 0xc0af82a51446 0x15320c6c2550102 0x285413f82af0b22 0xab4587814100ee) (w 0x70450688b10b9a 0xe2c32686510cae 0xa94511818d0726 0x5ac439825502be)))) (q (q (q (w 0x4fc04080030986 0x2a0a0afc0fb0066 0x193432888b1133a 0x20400182a51446) (w 0x954425884f0066 0x14c028815f82be 0x1462738033027e 0x2b5a050c50b0141)) (q (w 0x1420b5c1eb01ba 0x160328013000a 0x14600b87b10ed6 0x62439483c70f15) (w 0xcc3f0806500a2 0x143f48013012a 0x14600b87b109ce 0xcc3f188fd0fc1))) (q (q (w 0x139c00287e90026 0x5aa0c6c0170f62 0x140420f81730afe 0x2543f187e100ca) (w 0x14427387e90026 0x5c3d8818d0e52 0x348c1854051800a 0x63636f866f0716)) (q (w 0x10940cbc3af0d95 0x63461183930646 0x1dc335866f0a16 0xc26180510bfe) (w 0xcc3f187e10fda 0x143f48013012a 0xf8c00b87b109ce 0x5c3d880050ed6)))))) (q (q (q (q (q (w 0xa1c18381cc80a3 0x5ac29086410d32 0x18841c3857f099e 0x110c6ac84970932) (w 0x130c07d85cf111e 0x142c08e87ed0006 0x6241d686cb083e 0x1fa43b588fd0e52)) (q (w 0x1de3d8803309ce 0x1e9c24c816d192d 0x107c0c480770b7e 0x23f4365876b0e52) (w 0x25402887e5075a 0x143f087e30fd2 0xcc00984e700ca 0x3ea002c0170f62))) (q (q (w 0x1f8c3f28d0f0722 0xfe214803e80a3 0x1f843f180510fce 0x14601980030fda) (w 0x47400180c70179 0x19600b87b10066 0x19442480350175 0x4c00280510066)) (q (w 0x215a032c0170f62 0xcc0328039006a 0x1ec4009800500a2 0xaa41524035802e) (w 0x20d405f82550952 0xcc01a8839106e 0x1ec4009800500a2 0x4e44234035802e)))) (q (q (q (w 0x5c00987b100a2 0x145c54d4039800a 0xcc2b381d3059e 0x3382032c2550b1a) (w 0x19443981050576 0x9540318a6d037a 0x1ec402880030ace 0xe400985cf023a)) (q (w 0xd468780fb0066 0x14a01cc005002e 0x144019803900ca 0x343c07d87b10026) (w 0xe60028017006a 0x190c41d8bab14a1 0xb8410a8a95133a 0x20d41ca8255023a))) (q (q (w 0x3ec01c883f106e 0x159c02880351a1e 0x1ec401980130006 0x20e201ac017000a) (w 0x1f8401989d1027e 0x29241fb40398f62 0xfc446985aa80a3 0x30fc019813500a7)) (q (w 0x602031c2ff094a 0x1ebc032c1b505ae 0x1440318077857a 0x170c63a8c3f0b62) (w 0x1ec44dd80110ace 0x28ec3c94063894a 0x169428b88af0376 0x271c32688b111b6))))) (q (q (q (q (w 0xfe466f80fb0b1a 0x1f842b380631a1e 0xcc1f18039094a 0x31d403b40398f62) (w 0x18c17f805280c7 0x159c61f85b100a2 0x1ec40198011026a 0x22f2029c4a51376)) (q (w 0xf043e2896b0d0a 0x1940b786a304d2 0xfe44dd80110156 0x129466f85670f62) (w 0x165c10b88bc80c7 0x9a419487c50d0a 0x2a54252816f0442 0x32428a40778ace))) (q (q (w 0x6d403284bb0652 0x337c03183f100ee 0x14c2e18a9507f2 0x26ec3d88567094a) (w 0x188c0e08a6c80a7 0x34ec1c9838b0646 0x214262825507e6 0x212443487e70a16)) (q (w 0x18e00184c310ca 0x13a032c3e302bd 0x1fb43f1878b08fa 0x1ec4019800300ca) (w 0x14c4dd85c301f6 0x356402b404f8072 0xfcc070838b13ce 0x21a41f18003098a)))) (q (q (q (w 0x1f9c08c810f0a16 0x16fc432884900c6 0xe4029805d009e 0xcc00985670986) (w 0x5c00289bb0f62 0x142002c03507c6 0x4540a040139c3e 0xd631587988067)) (q (w 0x10b416386d713d5 0x13e06f85f88073 0x22940f58ab31b4d 0xb0405040518582) (w 0x22e202bc42900a7 0x17622284230b1e 0xcda01fc003007d 0x147c32540198032))) (q (q (w 0x1962ed828080c7 0x45422a8b570665 0x21666a83e880ef 0xb42050c6c30281) (w 0x11bc00e40bb8c66 0x2f60b684990f4e 0x16fc2b282450b09 0x161c0fc8942817f)) (q (w 0xad44eb8217015a 0x1ac2c185531972 0x10e40818b2903ea 0x1ae0c4828d0f66) (w 0x211441a83ad10a1 0x31e11d89b8815b 0xd8c5a586671ab1 0x1464063842d028a))))))) (q (q (q (q (q (q (w 0x203423f8d9d130e 0x1441e84a1107e 0x2fc422883f025e 0x2b441b40c7906a) (w 0x13b405f85870ad2 0x31c41d89ed0ea6 0x1ac3b940ad848a 0x1c7c32b82190e62)) (q (w 0x20f428c87b70b4a 0x2114056858d000a 0x26f2035c017017e 0x343c3f940ad8386) (w 0x15a453e40bf8fce 0x1446187ea818f 0xfac46c871d0b1a 0x31340a987f30216))) (q (q (w 0x61c00b88fb01ea 0x1fac17483ad0ae2 0x3ee3b580c9800a 0x4163fb8cf107b1) (w 0x142b2846f0339 0x4fe56080168273 0x12020a2ccf11921 0xd2a0afc38d0896)) (q (w 0x1f920b5c1c90396 0x6063f1816d816e 0x2ef2022c4550089 0xc64379419b83ea) (w 0x15dc3f8419d8dfe 0x73621c876a8367 0xf1448f81d3921e 0x10944588326842b)))) (q (q (q (w 0x4f459085ff0bfa 0x40c3b54217822a 0x86e3f18219802e 0x1faa107c20f002d) (w 0x29c3f88005042e 0x86c06e87ed0fba 0x3d607a8016842f 0x85e3b582170e96)) (q (w 0x2c8210fc0f50ed5 0xa8427842298852 0x5c6438d2b1a1e 0x142df849506e2) (w 0x2c7c3f0423b88e6 0x1411d87eb0fca 0x22c445680a70fe2 0x4f459085fd083e))) (q (q (w 0x4543f987ed0fba 0x87c3a582290fce 0x87e3b580dd042e 0x86a081c103002d) (w 0x143f5421b843e 0x87e3f985c10a32 0x36a11dc3410f15 0x2c6c05040db8852)) (q (w 0x1b8c49b878b021a 0x1aec35a8e290c0e 0x1fb43ee83991386 0x28621480050fd6) (w 0x436590816b1475 0x122c35d85e50f16 0x143f587ed0fba 0xb2a126c7e30852))))) (q (q (q (q (w 0x10a40258ca30c0a 0x1aec0e7819e84bf 0x183c0be41cf8852 0x19340ae80a90226) (w 0x73c306836d0c46 0x97c06f819f1632 0x10a434a86bb167e 0x2a42f2810c8153)) (q (w 0x1f74126838d0f16 0xce400287eb0fda 0x8ea054c7e30852 0x3643b541138b1a) (w 0x1d2c21481e90e52 0x2a6054815d8fc6 0x341a0bec277002d 0x2a605483b90432))) (q (q (w 0x76a0cfc8910911 0x1abc30388ad179e 0x327c3f6819f0d76 0x143f58339023a) (w 0x2a43f28a7f0fca 0x23ec4468e36833f 0xf142b8819f0e96 0x6da0cfc219002e)) (q (w 0xeb45bd41b78896 0x67c3f181cf8852 0x1e2a054c0a90fca 0x4d40ae419f8436) (w 0x17f4458810c82bb 0x1d2c05087e2821b 0x1a6a050c7e102ba 0x1f820aec32f08ee)))) (q (q (q (w 0xee445582e11426 0x243c20f815d16e2 0x15a40508a710572 0x2a600280a9033e) (w 0x44a0edc7cf14c1 0x67c050890f083e 0x5a050c0a90fe6 0x246c0ed40a984d2)) (q (w 0xeac08e874b11f6 0xba42b889b512ea 0x5c00287eb0fc2 0x23ec5eb88ee8227) (w 0x33620edc0170ae2 0x44a0f4c3ad0852 0x1f8c22781db083e 0x18443a5411383d2))) (q (q (w 0x1f943c587dd0226 0x14f2089c19f0142 0x1fac2c6851912c2 0x1634557419f800a) (w 0x7a62b986f311b6 0x2a4c49483931b31 0x1bcc1b381e90c96 0xc2b986fb0dc6)) (q (w 0x7a422b889883d3 0x7a62b986f311b6 0x5a0d5c1ab002d 0x9e400b423b84ea) (w 0x3f607e8016849b 0x5a12fc27b002d 0x3fc00b426984fa 0x3a6074801681ff)))))) (q (q (q (q (q (w 0x5a078c0f1002d 0xa2c00b40f981f2 0x6b60d6801684df 0x5a136c26d002d) (w 0x99c00b427184e2 0x6be0d7801684cf 0x5a0dac1b5002d 0x2b0c00b42758bb2)) (q (w 0x9e6565801684ef 0x5a13dc7cd002d 0x2d8400b427d9762 0xa2e675801684ff) (w 0x5a146ccc9002d 0xc3c00b428f999a 0xa762718016852b 0x5a14fc7b5002d))) (q (q (w 0x315400b42a1994a 0xab63d980168553 0x5a15acbf5002d 0x24bc00b42bb8656) (w 0xb1e6d28016857b 0x5a165c91b002d 0xa2400b42cf9bb6 0x5360a680168513)) (q (w 0x5a168ce37002d 0x25b400b42d38de2 0xb7e654801685af 0x5a17ec989002d) (w 0x107400b42ff8f9e 0xc3e1b08016860f 0x5a18cc807002d 0x21f400b40ed81da)))) (q (q (q (w 0xc9e54f8016864b 0x5a194cb6b002d 0x1b6400b432b9972 0xcce25980168663) (w 0x5a19bc449002d 0x14400b4097812e 0x5e594801680a3 0xce642980051099)) (q (w 0x169444c836911e5 0x286c189434b8b1a 0x3cc6e2435383ca 0x10d421e801c81e7) (w 0xd9e12a8bf886c3 0xdae2ca82670ac5 0xdce12a85e717f1 0x36444718b811251))) (q (q (w 0x97a1bac50b116e 0x228c423437984ce 0xdfe4ab8d6286fb 0xe06092844f180d) (w 0x204442780a70f29 0xe3e0c582a88707 0x29a21c8c5550499 0x1a94232439588e6)) (q (w 0xbdc3c143a78c6a 0x5c60b8817a85ef 0xb044528ba109ed 0x33f40a48b5e8757) (w 0x9a412f83790aaa 0x2f4c5ef803d0086 0x40c0fa83b904ee 0x121c1c882508087))))) (q (q (q (q (w 0x236c5f988c28293 0x1afc127838b0726 0xb0470d80d71a16 0x1dda06bc5190942) (w 0x121c3df80fd09aa 0xf0628580d686f3 0x205442e8379108e 0x218c42c800510b6)) (q (w 0x1ae0358487189a 0x216c0358d030fc9 0x31344318859000a 0x218a035c861090e) (w 0x216c0e18c4d13e6 0xde63f28487000a 0x21821e3c51904d5 0x1cb413a437986f2))) (q (q (w 0x13b42c38551053a 0x1ac1bc829104eb 0x16842e1806b90c2 0x5242a987c2853b) (w 0x52607e8d4d14aa 0x534214805310b1 0xa7441b8149108e 0x526035885710c2)) (q (w 0x53628584290411 0x2162104c50b0411 0x216c214820904ea 0x215c1488837000a) (w 0xbf2104c86100d6 0x1584168427595a2 0x13b4396815504ea 0x211c07e8a53055a)))) (q (q (q (w 0x247443082910412 0x264a0a4c14910c2 0x1cc08f851d13ce 0x288c4d88e4d00f2) (w 0x205441b82550386 0x1ac42b800510b6 0x1e5c43081490fca 0x5263248c1680d7)) (q (w 0x1cd4085808702a9 0x2a435c8b330506 0x5f43f281b504c6 0x1bfc2f2828b04d2) (w 0x253a104c06b0aee 0x8ec13182810db6 0x1bfc2f281af0116 0x824198806b0aee))) (q (q (w 0x1f9457e806a8413 0x1142bb42098412 0xa2e054817c84eb 0x248a14ec0f502b1) (w 0xeec00c42ad8386 0x29c3cb4019877a 0x15ec02287968663 0x4745fc404590ba)) (q (w 0x40c3c1437984aa 0xf3640d87288797 0x37410a8e150e95 0x1e2a0e9c1d30f16) (w 0x8560e987e51afa 0x1dac06884750945 0x1f942ba86f311b6 0x1f821e8c3a303a6)))))))) (q (q (q (q (q (q (q (w 0x8641f082b9192a 0x15d437e89d50e96 0x7f4033827a87a7 0x2724252860b0ad6) (w 0x357c3f4806d0fd6 0x14fc3f0850b157e 0x61c15c8497070e 0x11d467a83d30636)) (q (w 0x1dac21c8dd30fe6 0x275437183d10e52 0x1bcc37e86fb11b6 0x74c3f287a90aea) (w 0xd1c00c83da80cf 0x19c3fb821907c2 0x33a408d8dac83fb 0x110c5e7878b0bd6))) (q (q (w 0xae464a872901a2 0xf143ee821507c2 0x1bfc30380670fee 0x1bf44ea86f3115a) (w 0x74c3f287e10aea 0xd440bd411b83fa 0x125c2e0846f003a 0x3dc18d8187093a)) (q (w 0x1fdc2b8811b0e96 0x19e3b581fd00ce 0x6243c58a3919d1 0x74e053878a8237) (w 0x1d2c0fec7dd0fda 0x19c63e87e6842b 0x236c45a878a84f7 0x15b43f981b30de6)))) (q (q (q (w 0x1a0416c80428367 0x1f9413b812b0252 0x6cc67e404384f6 0x15c40fa8b710086) (w 0x3f468380670fce 0x1dac13d87e50772 0x19e21e8c088087 0x1f7402181d30e95)) (q (w 0x73406740438fda 0x1fc405087e70f52 0x8645ef40cf8086 0x33c238846d020a) (w 0x1fc405087e70772 0x3f40ed40a18086 0x1ca451c82d4819f 0x1fac3f082e9067e))) (q (q (w 0x45c02187f1000a 0x4163c580a10fca 0x1fc408280cf0e95 0xe940cd40cf8086) (w 0x178c67a82190ed6 0x87c3f980a10fca 0x33c24b84990b7e 0x7343c580430fe2)) (q (w 0x33c08987e6819f 0x1fc2067c0430fe2 0x1fca082c043027e 0x1f9406784430b9e) (w 0x416082874b0142 0x1408284f11a1d 0x10c3f881130fce 0x33c410d83e0822f))))) (q (q (q (q (w 0x11d4237878b0fee 0x1f9c0678117020a 0x41602187f10226 0x16fc3f988cf0fc1) (w 0x110c08987e7020a 0x1fac05087e5019e 0x10e02187f1000a 0x28607a8c6d0649)) (q (w 0xba067c18711f6 0x279c0d387e10d86 0x7240b5899b0c32 0x26458781310396) (w 0x12a43ee87ed02f6 0x1d2c38f85e511b6 0x44c3f3876b019e 0x1c644a585750fe2))) (q (q (w 0xbe02187e318c2 0xbe01782170f15 0xbc0c48cf50549 0x1fc408987e70ed6) (w 0x252c38f86570aea 0x1f8a017cc610e32 0x1fc204cc0431b86 0x26604c80cf8226)) (q (w 0xdc4121816516e1 0x11cc2b68293092a 0x2dc208bc4c3020b 0x15b40c5815d146e) (w 0x280c72583f48263 0x125c2798df90aba 0x596239856d030e 0x5940cdc2150fe1)))) (q (q (q (w 0x1f9c08b85bf0ed6 0x130c01787f30132 0x16fc0fe87f082cb 0xf40d841a7822e) (w 0x31ec340855d02f6 0xea471081091156 0xe1c29f850902ba 0x61c098849719ea)) (q (w 0x5940d3874b159a 0x15d437d86e30ed6 0x130c08b85bf0fe2 0xbc3f984730ada) (w 0x1fc201ec0990fce 0x10c3f180b701f6 0x349c05e872881f7 0x1d2c3b5811b023a))) (q (q (w 0xf9c350860701f6 0x1fc42df87e105d2 0xf43f283ad016e 0xbc3f980990fce) (w 0x66a017c0430fc6 0x1b0c5c7403d800a 0xbc01e87ea8133 0x4c61cc8240822f)) (q (w 0x1dac07a81b51b89 0x2d64170830b0572 0x77424b808d03de 0x1ea444c87f308e6) (w 0x6044ea86f311b6 0x241409887e70316 0x143f885730dfa 0x1f8c3f0802f0fd6)))))) (q (q (q (q (q (w 0x125a0b2c1170086 0x5943f9838708e6 0x1bcc46d818b1132 0x1bf448281310fce) (w 0x45c3f187e10ae6 0x1fac00287f10302 0x1fc208bc043005e 0x45c39480051036)) (q (w 0x14da017c02f0fd6 0x25c40ee41178716 0xbc22187a90ed6 0x143f8803d079a) (w 0x4c6231878a807b 0x1f743f680310f15 0x59633287608063 0x15a406386730605))) (q (q (w 0x1e2c22d864a818f 0x1b720c0c7dd0a6e 0xcfc24b41b18472 0x105c0c08729070e) (w 0x28ac3f381310362 0x1fac28c802f0886 0x93c4b34131807a 0x4c6098803d0fd6)) (q (w 0x60622d84630645 0x1fc2098c1310fc1 0x44c21481b18cb6 0x6ce02187e30fc2) (w 0x167c28484f30971 0x15cc37a88b70ae2 0x13cc5a141cd807a 0x1bec371857106ba)))) (q (q (q (w 0x1bcc4ab84c7093e 0x36e415c836306d2 0xbc2b986fd13aa 0x74e3f0803d0fd6) (w 0x1fcc01e85bf0209 0x4160d987e70262 0x1fcc0d981a70fcd 0x69e01e87eb0262)) (q (w 0x1d2c2f98acd1611 0x6d433c80cd034e 0x14240e684c1093e 0x2f146c882b90586) (w 0xebc20184091946 0x22dc2798199074e 0x15cc0e986f51202 0x6cc3f381050fe2))) (q (q (w 0xf409887f30fc2 0x1f8c3ee87ed07c6 0x5b401ec02f0086 0x1262066c0430fc6) (w 0x329c35086070236 0xba407d874b0ed6 0xbc22185bf0fc2 0x1fac3f187e5075a)) (q (w 0x1fc408987e7000a 0x336021803d019a 0x1f940668dd10fe5 0x2dc2017c02f007a) (w 0x16fc1498349072a 0x31a01ec569000a 0x1f8a063c005065e 0x67a018c0430062))))) (q (q (q (q (w 0x6c3948cf5073a 0x61c3f080310fe2 0x3243f8401b8ed6 0xc602187e3016e) (w 0x2f1415c81b50981 0x1bdc28e85090c96 0x1f743948cf5082e 0xbc20f86fb0dc6)) (q (w 0x1f8c2b986f51202 0x6d412f40cd8086 0x33452e801f1c62 0x31ec1ac87eb09e6) (w 0x11c40848acd0d02 0xe542df87f10922 0xbc21d843316e2 0x1f9400d87f3030e))) (q (q (w 0x7e3f0876b0062 0x13940fd823f0709 0x129417c8e2b0a52 0xe542df8491003e) (w 0x6c08487f30ada 0x61c01887e508e2 0x10ec2198b710fc2 0x66c00dc02f0ed6)) (q (w 0x1fb42fd87e4803f 0x7c00287eb0fba 0x1f8c3f0801b0e96 0x5ac1d840318086) (w 0x1c5c0e58901019b 0x163428c8d530532 0x1f8c3ee87ed0fe6 0x43401940fb8086)))) (q (q (q (w 0xf40c4878b1472 0x1f8c3ee87ed01f6 0x11c400287eb0086 0x6c3a5801f0062) (w 0x2dc41ac87e1083e 0xbc3b5843b0866 0x1f8408981b08037 0x6c01787e7083e)) (q (w 0xf3c19d804a8037 0xbe500825e803f 0x97a018c36d0301 0x107c4dc403d81ba) (w 0xb2469983748097 0x1b8c37a850b0b1a 0xa410940fb8df6 0x12b425a8547034a))) (q (q (w 0x41637a88a51202 0x244426d82e11875 0x24042568105093e 0x1bf44ea86f5114a) (w 0x43631a8164820b 0x15ec3ee87ed01f5 0x6c3f480430fc6 0x44e00d82b081f7)) (q (w 0x125c1c38c310025 0x145c0654013830e 0x6646b881050c2a 0x1fb423980130e96) (w 0x22dc2b884f50fba 0x1bec37186fd13aa 0x1fac07d87f30ada 0xa4344841f1c36))))))) (q (q (q (q (q (q (w 0x240425685470426 0x229404a8113096a 0x10c3f1857b0dea 0x4e00d87e90fc2) (w 0x1bd400986c10fcd 0x1f8402187e30af6 0x33c009c01b0fd2 0x32c1e080be8197)) (q (w 0x10c3f187dd0fda 0x13c43f587e10fd2 0x4c3f8801b000a 0xc541ad8c3a8027) (w 0x37c3618d58817f 0x29d41e483110ed2 0x1a744808a2d0da2 0xba425083ad0d32))) (q (q (w 0x324174874b194e 0x1f743f687e1012a 0x1fc400287eb075a 0x1f9402187e3016e) (w 0x6e00d87e90026 0x1f9400d81cf0fcd 0x1dac02187e30026 0x6e1d28dfc8027)) (q (w 0x10e38480051b51 0x25641f8bb910e5 0x20ba064c7bd1675 0x32e009808f0112) (w 0x93c494838b0ea5 0xc49f85390a6e 0x1d1c0c140cf8ebe 0x1fc54e40fb9216)))) (q (q (q (w 0x43c08c85c6820b 0x44e30a8283021f 0x46e26184290671 0x4c626e88c909c1) (w 0x15dc2a185c90de9 0x22dc44f41659996 0x233c43f416d9202 0x293a0c0c8611116)) (q (w 0x24842d241838a96 0x67e1ce885e8337 0x4a0d3c55f02f9 0x6c643281af835e) (w 0x6ce07480a90499 0x20ba074c0e90515 0x90a0dac1290256 0x15b408481dd1a56))) (q (q (w 0x73647880128213 0x4a0e7cd950671 0x70c4ec408b8116 0x14094801483a7) (w 0x10e26b8042802b 0x216a094c0f709a9 0x24940b841db800a 0x1cca0b8c211013a)) (q (w 0x7be39a873f016e 0x7ee23b84790039 0x356a09cc5bf0271 0x6140df41fd800a) (w 0x5762b6815c837f 0x3ca0bcc43b02f1 0x440ee40f3811a 0x85627d852683bb))))) (q (q (q (q (w 0xc1a10bc0050fad 0x62405e42198022 0x18e2908062817b 0x5fa098c56b0261) (w 0xa44009417f8ad6 0x240c09780128437 0x25434e86d1145a 0x1a6445284690952)) (q (w 0x4be16083ad186a 0x4a10fc25d0025 0x13b400941ab8356 0x8fe27480128473) (w 0x4a120c25b0025 0x24400940938126 0x23e04780128123 0x4a044c0890025))) (q (q (w 0x74400941ad835a 0x7c60f8801283a3 0x4a0fcc1f90025 0x9bc00941ed83da) (w 0x91612280128487 0x4a0ffc1ff0025 0x80c0094207840e 0x80e0ec88968027)) (q (w 0x13c20dcc1d90371 0x68401e41d983b2 0x96e2118b02807b 0x161a12ec1af0979) (w 0x80a137c5690436 0xcec1554203847a 0x1aec0718ca716b6 0x37c07086950d42)))) (q (q (q (w 0x327c1d6861d0832 0x26dc23540e3823a 0x1443d423d984e 0x146c08b427b9106) (w 0x31402c80c0822f 0x21846ef885280b3 0x31605b837c8183 0x55a145c4310039)) (q (w 0x8e413742918126 0xa4e085836684df 0x1f0468d81031a0d 0xaae1dc800502ba) (w 0xaac25484eb17a5 0x3192155c3b90206 0x8e431e42b18102 0x219415882c9848a))) (q (q (w 0x20e43ac88670556 0xbfa155c86d000a 0x5ba16ac2d10ac2 0x22c41bf4087810e) (w 0x24c0c742ff8386 0x1fba0c7c15502a6 0xb6453843038122 0xc4616c8276860f)) (q (w 0x1de211ac2350bb5 0x3e413c431581ea 0xc6e0d7829e84f3 0x3e607c81ad04d1) (w 0x16e02d805f1909 0x141c05481af0499 0xb542c3432f8486 0xf1410d856505ab)))))) (q (q (q (q (q (w 0x1c6c34185a48677 0x146436986d111b2 0xcfe174886f0cfe 0xcfc19d80f70ef1) (w 0x1443384a11072 0xef40b740f78216 0xc0c0aa8bd30116 0x3de10d886501ee)) (q (w 0x3f407b82390635 0x6bc144858681ef 0x63460f42898472 0x1441cb8403085a) (w 0x4944c3850b0d96 0xa24432812f0582 0xba410d88691032 0xeb441c800510ce))) (q (q (w 0x161a07bc0f71092 0x14254848703b2 0xb5210dc56501ee 0xa262b2848701fa) (w 0x1adc05642d5878a 0x19144808a470607 0x174c30d82810c82 0x2c8c09083ad0386)) (q (w 0xb0c03c8a628637 0x18c448083028677 0x174c36a86cd0c36 0xc6c2a482651656) (w 0x70c12a833b075a 0x21241d6813b05d2 0x3dc41c881905aa 0x3de10d800510ce)))) (q (q (q (w 0x14433861f119d 0x4ee41c80f710de 0x21b42bb83c30de5 0x8546cd421b8276) (w 0xfac1b183e885ab 0x7e40d9816e8607 0x32f20fcc08b0122 0x6bc121824d04c6)) (q (w 0x219418a813b10da 0xc6e09d886d15fa 0xcee1348afd0485 0x2ba415c841f1bd9) (w 0x1de419d81a11b4e 0x229405b8849062a 0xc6c28585730dea 0x196218ac13b10da))) (q (q (w 0x2c1c361431b8a4a 0x84c01e8caa8677 0xf6c683828a807b 0x2440b74213856a) (w 0xcfe18a88568517 0x52605b84290291 0x2baa1a3cc8d0645 0x109c2eb8a15004a)) (q (w 0x6bc27743498842 0x16ca103c1ff040e 0x2e3449443298652 0x6ec140854906a3) (w 0x2c646e08247040e 0xc2b882a50f0e 0x255c37f85e50cae 0x383437e89050de6))))) (q (q (q (q (w 0xd762bd86fb0dc6 0x206c1ae80930e61 0x4cc3c9883d0486 0x100c215892886bb) (w 0x1d1c629848b049e 0x1bfc32b8003054a 0x1b8c70686fd120a 0x20d41cc857b0df6)) (q (w 0xd761ae83698f2a 0x152c01e81b10475 0x6ec14082630a92 0x15c41528247040e) (w 0x240437f85e50cae 0x20e42bc86f5114a 0x206c39b80930486 0x29a01ec35d1092))) (q (q (w 0x81e3c981b18006 0x15ec37d86e31c1a 0x4ce01e81330ea6 0x37cc235859d022d) (w 0x314c20181b10856 0x20d43aa884d0cb6 0x1bec3718e0d0266 0xf400185a10af6)) (q (w 0x21a40d887988267 0x4cc1b8c75906bb 0x16744a8403d807a 0x822099cc5f022e) (w 0xa2c0ac42098486 0x90c07a81871a62 0x6c51b801c86fb 0x6e40d88890e46)))) (q (q (q (w 0x22c084849302ad 0x3e400d816f0256 0xdf4121815d0022 0x6e01e8473159a) (w 0x30c04f80af0039 0xe8c00e405980b2 0x16602c808b874a 0x13e2057cd91019d)) (q (w 0x3740768133008e 0x1bcc4ab86f51202 0x317a023c6fb0dc6 0x2e7466586390a8e) (w 0x34b461682b912ba 0x1674023825f04c6 0x6bc0cc8743015e 0x1d7c3ae8db10eb6))) (q (q (w 0x240437f85e50006 0x1bcc4ab86f5116e 0x11e2bd86fb0dc6 0x2d1c43d8309098d) (w 0x29c01984fb09fa 0x56c04c40af8006 0x37040ca895d1336 0x179458780998006)) (q (w 0x1e7c061c57b0dfe 0x255c37d86e3015e 0x15ec37f86070de6 0x1d5a00dc01b008e) (w 0x36c442c82090186 0x2dc00d82fb10ba 0x2b341be87728037 0x81c3a9404788e6))))))))) (q (q (q (q (q (q (q (q (w 0x20fc41b80470187 0x6e01e80b70036 0x11cc566837d0ee9 0x1b8c0578794808f) (w 0x1bcc37d860712ae 0x11c3aa857b0dfe 0xf600d8835007a 0x142c28e83b319e5)) (q (w 0xba45c18deb0942 0x90c48c8268808f 0x212c0d78e050eaa 0x22dc4568957008e) (w 0x1bd437985e5114a 0xf442385790dfe 0x20d44278811109a 0x6c43ce401b8036))) (q (q (w 0x6c43cb403d90f6 0x10ac2ce8d4a808f 0xe0c3aa40af8846 0x11e42e8046819f) (w 0x36441af84bf0a7d 0xae42af802e8213 0xbe28484c10976 0x215a099c1870539)) (q (w 0xcfc3ac4157816e 0x1d4c15b875a82b7 0x6bc0208268832b 0x59214ec4a5047e) (w 0x12ec25e85090572 0x20a0b2c4a5035e 0xd9420b81a50bda 0xe2c012867d05ce)))) (q (q (q (w 0x1e6a041c2c1017e 0x8fc0b240bf8362 0xb1c32d883a82cb 0x1dca163c24301ea) (w 0x90c163877b057a 0x27d411e42c78852 0x29c59f889d071a 0xb1c0ca8b5b0cb6)) (q (w 0x2414480800307c6 0x1bd445b8b630dfa 0x15ac0b284290aee 0x5b20b2c4290036) (w 0x3ba0cac5090572 0x83410884770546 0x38ac1a78515003a 0x8fc0d784bb04ba))) (q (q (w 0x15c42e2801b094a 0x152401481128423 0x12b425a8d7f0eb2 0x142c16081eb0486) (w 0x20e4108886500a2 0x229437f85e50006 0x5960b285770dea 0x5260b281570292)) (q (w 0x4c13181bb1965 0x88c16e803704be 0x12f4020834f0a2a 0x129411f81af0976) (w 0x3e40ee41578036 0x6920b2c4730486 0x5b404180291292 0xb0428581eb1b4e))))) (q (q (q (q (w 0x2fa041c8a50eb6 0x15cc37a88a5012a 0x7ac06f8098817f 0x27540018083017e) (w 0x25437d86e30dfa 0x5942b986f5114a 0x229404a81650186 0x6c0ab85730dea)) (q (w 0xcc43ab40838292 0x217440a80998412 0x152408940bf816e 0x12b401481a50eae) (w 0xb040f583ab126a 0x1bfc2f2881500a2 0x142c2ba86f5114a 0x20c05f8859106e))) (q (q (w 0x290c07d4029816e 0x1bf44828dc10107 0xda442440bf8ae6 0xe3c0ee40fb8052) (w 0x1f1c39980cf0486 0x212c2ba86fb0dc6 0x3ec239883502ae 0x212a07dc0290036)) (q (w 0xb3c18281af12a6 0x152402a85db045a 0x1c9c57380e50eea 0x1e54121884f024a) (w 0x3ec423801b0986 0x1b8c37986ff0bca 0xa441a85770df6 0xbfa00dc029019e)))) (q (q (q (w 0xa608583f705c2 0x302200dcafd0035 0x2a146c84055830a 0x33e45b8901173a) (w 0x3ee07f8ad904bd 0x99c10b8cc50b65 0x2c46c240ff8ab6 0x164c53d801c8163)) (q (w 0x3b419241138ab2 0xe2c442831281db 0x18540f141498102 0x43e592810f026e) (w 0x116410a864b0a71 0x28940de81c306c6 0x1bcc0928ae701ca 0x1bec37186ff0bca))) (q (q (w 0x2ea209bc2550aea 0x954528807516ca 0x1bfc31886070bca 0xbd20abc11d0aea) (w 0x203a0b2cb67110a 0x5941f7845f05aa 0x7041b6895d0cd6 0x15142a581bd0386)) (q (w 0x1794092872715ce 0x1b8c37988ad0dfe 0x15c42e241658df6 0xdec5cf832882db) (w 0x7ec00e8e0f0fbe 0x3f4121834d065e 0x5740b68277052a 0x5b600d83b90ada)))))) (q (q (q (q (q (w 0x23e044808f02dd 0xc0e0c0bf0e89 0x15ec37d86e31c1a 0x1b0c45041e382da) (w 0x195c5878211854a 0x2e2c2bd86ff0bca 0x15b41cc8c530886 0x85e001801b0772)) (q (w 0x15ec37d86e31c1a 0x1b8c70680c303c6 0xdc40b6857b0df6 0xccc0b740c382da) (w 0xc6453881af05b2 0xdbc3bd83b91406 0x229453882b9041e 0x280c18c85730dea))) (q (q (w 0x83c3be801b0772 0x97a0b6c0c30036 0x4b45e980a9035e 0xad41dc813509d6) (w 0x30c2fa8a031c1e 0x5b400d83b90ada 0x1d7c0e040c38022 0x5b600187590ea6)) (q (w 0x90c0ee81ad0a75 0x30c2b680ff02da 0x3fe2b885c50036 0x383410382170af5) (w 0x15ec37d86e306ba 0x84a07fc0ff02db 0x15b45018e0f14f6 0x30c07f80110772)))) (q (q (q (w 0x432061cafd0036 0x314c3ac40ff9822 0xee407e8d06821b 0x110c0b6810c835b) (w 0x11dc00e81ad08e6 0x43600d80c308f2 0x7400d81ad0ea5 0x434061847908ee)) (q (w 0x43441f87930362 0x2dd438980948187 0x1de03b87a2812b 0x21ba086c23f0975) (w 0x26c0b7416d8556 0x1660c4837700b2 0x66a04dc18b0521 0x10a4426419b8a32))) (q (q (w 0x81e214885483c7 0x84e1c488f90a45 0x51623684710289 0xd4a10bc2c3085d) (w 0x1332116ca47145a 0x2440da423d8a42 0x1a631280688523 0x85e1618357042d)) (q (w 0x272a10ec0110439 0x4419642c38022 0xad600882b4858f 0x402069c01101a5) (w 0x4409441018022 0x4a6295821c8023 0x3872116c5170459 0x14a417c85bd0406))))) (q (q (q (q (w 0x2132101c4730ade 0xb56440887100a6 0x11c40a284370039 0xb1c0958cfc828b) (w 0x3ae22a80ea858f 0x13ac3e042d98f3a 0x5741dc8bd317be 0x117406442e7800a)) (q (w 0x34fa064c58d05de 0xbbe1d6846106aa 0x92c08e81bd14d9 0x436252810c8497) (w 0x24a42de822b0585 0xb0e2b583590a52 0x164c0b181290b79 0x220c41682c30e12))) (q (q (w 0x23457a41298ad6 0x58e39e8a50811b 0x1d5a0e9c2e903a5 0x1f46b542c380d6) (w 0x373c0b3407d873a 0x2f60c480bd0116 0x1d12109c4510425 0x1d7c001827584ea)) (q (w 0x14e41c38de485eb 0xe2c1a342ff8a6e 0x72184c5370a72 0x30c3d2431388da) (w 0x30c43743198f2e 0x30c443432590ae 0x28c0b7432990ba 0x6c60d883188147)))) (q (q (q (w 0xcb643c80c310b1 0x2112198c3290361 0x1dda1a6c8370186 0x21521a9c7850186) (w 0x10ac59843558036 0xd9622285b486af 0xdb4494835717ed 0x1bfc2f2867a86d3)) (q (w 0x6c17943718aee 0x10b4212834a85e7 0xdf60fa8cf086ef 0x90c1978391058d) (w 0xc441dc80fd035e 0xbe4468816e858f 0x347a17cc56f0466 0x42c19e432f823a))) (q (q (w 0x67628c86f3033a 0xc1a0e6c2450399 0xe6403b43078a6a 0x2b24116865280ef) (w 0x25cc316422d854a 0x2040e18939139e 0x1ea19ec39904aa 0x103405a407b84ae)) (q (w 0xe440d9801d02de 0xb1c14a80b58622 0x1d4a12bc0fd0486 0xc3af87630382) (w 0xa540d680b48383 0x70407e8243058e 0x8243ab40b5835e 0x6b40d782568383))))))) (q (q (q (q (q (q (w 0x95e10787428413 0x70410480b50eb2 0x3f41218268816b 0x2d411b8209835e) (w 0x1a7c2238062816b 0x2e5c0018ab11942 0xbe467b42378772 0x8dc1e3887f03ba)) (q (w 0x16841dc82950622 0x1aa11bc47f0b1a 0x2d40018237008a 0x219c107877c808b) (w 0x2ac42ba84430322 0x34c17c8cf08323 0x9dc1dc823302de 0x83c3c140d38622))) (q (q (w 0x34c0c8886d0467 0x61c21c8a0881a7 0xc9c519801d0eee 0x2d42d080d310ae) (w 0x1e8a022c04501fa 0x1e9a069cdd9044e 0x17043c181870872 0xc9c00e85a115fa)) (q (w 0x34c10d80fd1466 0x1d8a022c0b5008a 0x11605a804515fa 0x58a05acafd0411) (w 0x34845758a1900f2 0x22c06841638006 0x7dc0da88d68117 0xb0c1dc81ad0622)))) (q (q (q (w 0x33b40db81068323 0x113c64f864d0d5e 0xf8c001833f0a0a 0x3443c14107824a) (w 0xc9c5a9873f1baa 0xfbc701800681a3 0x1394170821512ba 0x21fc252856b0a52)) (q (w 0x152c0dd81c3037a 0x22b4371872715ce 0x34432686531162 0x222c2cd81250006) (w 0x28cc193870906b2 0x3f44418843020e 0x1fc12981d2800f 0x1c3d1407f8736))) (q (q (w 0x82405a888b0322 0x2a943a24007808a 0x1bcc45686ff0bca 0x1d9406187570aee) (w 0x7440448012816b 0x67c11182190e42 0x14241a785150666 0x129411f810d04ba)) (q (w 0x1b8c0d780b50eba 0x1143a985770df6 0x1d12044c0070ec6 0x30c3ab8003026e) (w 0x257205ac7630eca 0x222068c287037a 0x1e0228007016a 0x20e2022c1251301))))) (q (q (q (q (w 0x226198883f159e 0x2a605480f10499 0x2b3a05ac35d000d 0x15dc37d86e31c1a) (w 0xdf209bc00706ba 0x108c1f0846b06b2 0x196c6298a43083e 0xc941a98103014e)) (q (w 0xc04481370652 0x1c2bb86fd120a 0x2e941b682ec8113 0x35940058265076a) (w 0x4f46e08b910046 0x1bfc30385e50006 0x1bcc45686fd120a 0x2241e2811d0aee))) (q (q (w 0x1e5a044c0b5000e 0xbac11a40b5841e 0x1694072828709f6 0x179408e858d1c0e) (w 0x15dc37988db0dfe 0x434081877c826f 0x3684131850904be 0xabc1db84670cf2)) (q (w 0xdb428f820b0d5a 0x29c6db8b0f155e 0x16345ba88990b4a 0x6bc00183c50952) (w 0x1bd423f8331116e 0x1bcc46d86ff0bca 0xf1447b41918ae6 0x2240c8819f8aee)))) (q (q (q (w 0x20ac0034089800e 0x290c49441918112 0x236c35d831b12b6 0x163410985fd0c0e) (w 0x1d1c0e48928836f 0x290c0018a3b04b6 0x181c45886bb0f46 0x1dc42141f78bfa)) (q (w 0x1c044886d00ef 0x241405789c28413 0x2d3c32286470dc6 0x1e8c057c3990006) (w 0x8c038800b04ca 0xc1e28141027a 0x21b400381911086 0x21fc0fb808910fe))) (q (q (w 0x1c43688431106 0x1a3c07741918112 0xd3c67881fb0a2a 0x8fc0868e2b04ba) (w 0x222c0c881af094a 0x8cc04485c50412 0xcea077c08910c2 0x4f44cd87891282)) (q (w 0x3942fe81410046 0x8e174811d0006 0x7247168883078a 0x3bc00382e91836) (w 0x646044887f1086 0xe7412c85170011 0x50439f84df0c06 0x4c036808f00be)))))) (q (q (q (q (q (w 0xccc111821903a2 0x974284834f0a2a 0x644252823f021a 0x1c08e8843035e) (w 0x1d9a004c08901de 0x2bf4004405f816a 0x295c05581448113 0x9245218be28157)) (q (w 0x189c3178a35120a 0x6dc5208143021e 0x20400181c31802 0x2040e18c24816b) (w 0x22400380091086 0x2f245b4833c81df 0xe64040822c821b 0x21fc252856f04aa))) (q (q (w 0x2400383b9021a 0x1eac13e410d9086 0x75c30382b90d76 0x2182087c1150282) (w 0x29f2086c089021a 0x10c1ed8673056a 0x21fc2b78a7b129a 0xee4086886d01de)) (q (w 0x1e8a021c08910c2 0x10c0408255061a 0x2244218009000e 0xc31c80d0800f) (w 0x2667f8a51057e 0x6b40fd816102dd 0x170c1284043802a 0xa4c3e040898eca)))) (q (q (q (w 0xb241dc801706c2 0xf1c3ae40d1800e 0x6b405185c281df 0x16340778251002a) (w 0xee418380050b42 0x28e00382c90ad2 0x10c3ae80d10e85 0x15a418380050112)) (q (w 0x1d72021c0070146 0x5840b7801506ce 0x31c05581450216 0xc1c2b482c90086) (w 0x1c2b880050586 0x70c4c687928087 0x9aa051c83d1072 0x2d62c680b509f6))) (q (q (w 0x5c20f83410f39 0x163405a877d0772 0x219c0e18034816b 0x12a40518081016a) (w 0xd600382c9000a 0x1dcc051c2b10ef9 0xb240028035041e 0x4541b34035800e)) (q (w 0xcf2068c793016b 0x19d2086c5690772 0x9540ae8bbb01ba 0x344086886f0556) (w 0x4d42b880050386 0x1014433410d8772 0x15a41dc810d107a 0x25c2c0410d800a))))) (q (q (q (q (w 0x1ee41bd85690b7e 0xd9c440409783fa 0x5140858101012e 0xd408680c70156) (w 0x142b482c9060e 0xaec0e64035800e 0x1c04bc1af048a 0x22cc2ef86268157)) (q (w 0x2ac0e18255106e 0x14021803510b6 0x83c0b64035800e 0x24c457387928087) (w 0x36fc19a40c78386 0x1d7439d8487030a 0x52c0028103018e 0xc0438f85e5089a))) (q (q (w 0x1df44988772818f 0x5a063c005018e 0xf1c05540178872 0x443be410d8b1a) (w 0x1d74063813b090e 0xd40038005021a 0x1c7c6a940c78156 0x4740e182870bca)) (q (w 0x40c0fa808a821b 0x262c221877d0e76 0x1408688670b9e 0x31c297811d000e) (w 0x2112045c0ab006a 0x31e1e287530512 0x121c1a18725139d 0x1fe03f82e90386)))) (q (q (q (w 0x2642086c2e9028d 0x31c086810300fe 0xd400380ab0116 0x55403689ce80ff) (w 0xba40e180fd090e 0x434085807f0e86 0x2ac0038035018e 0x443c2406d8116)) (q (w 0x1fe0038487189a 0x95405e89591445 0x1d0c00381390b7e 0x1b40ad807f0eca) (w 0x2ac01a83e30386 0xd0c3ce406d8116 0x20f42438c4d01ee 0x14036875d1102))) (q (q (w 0x1b60458035000e 0xd5a03fc9910219 0xde4036408b86da 0x1e72063c0ab006a) (w 0x1b441e8081061a 0x31c0558255006a 0x26da003c007000a 0x9d43b2402f805e)) (q (w 0xd63b1875f0036 0x1b600180070486 0x236c2c688c30ef9 0xb3c3c285730de6) (w 0x210c06d887e8157 0x2ac42988831116 0x6bc0018007053a 0xb3c3c140ab80da)))))))) (q (q (q (q (q (q (w 0x2ac003801b035e 0xc003803500da 0x26dc0318ca0806b 0x2bf401a406d8852) (w 0x132c6c184c88157 0xa040568549004a 0x47c4588957133a 0x288c32686510246)) (q (w 0x70c12a82a517f2 0x214c2148906815b 0x9544218399000e 0x285201ac0350156) (w 0x112c22280730242 0x120c0e9810d0d52 0x1ce1cc8429075a 0xc05b884f065d))) (q (q (w 0x215406a87948157 0x6c2063c0070036 0x188c57f40db910e 0x30542458451003e) (w 0x2c5c68f81190852 0x240437f860716ea 0x241437988db0dea 0x36c00fc5770dfa)) (q (w 0x2ac00380c70036 0x2ae00380350006 0x31e25e81950975 0x214c441803f1085) (w 0xd600380350156 0x97c055c64118ad 0x4660038041018e 0x61463682a902dd)))) (q (q (q (w 0x1143ca413b81ea 0x15c419c826f0586 0x1c01a8755106a 0x41406c8732828b) (w 0xce40e18343108e 0x5143ba87950ae2 0xd40038755106a 0x24141a4848a828b)) (q (w 0x1954091811f12f2 0x23141b3851b0ca2 0xe6412a8e4d054a 0x2b43a2411f8386) (w 0x52e04b8034828f 0x1e4c3ce879f00e5 0x1e4a039c3ad19b2 0x20c20b0c83d015a))) (q (q (w 0x1cc0b0416d8852 0x140b6842904aa 0x51401a80030296 0x2b6056879480e7) (w 0x38c27d84d116c5 0x38e21481c3023a 0x1cc0a582b101a1 0x213401f883c81a3)) (q (w 0x1400380d104f6 0xd603980350ae2 0x21a039c565054d 0x21e07a8151037e) (w 0x872068cde30219 0xc4c0ee41458456 0x28dc07a897100aa 0x1c121829c8297))))) (q (q (q (q (w 0x29c1bb802e82a3 0x240445b88db09f6 0x15dc37a86f31942 0xd400180070706) (w 0x3062d080c0805f 0x7240b588e3149d 0x219c57e815082c3 0x170c147886d1b6e)) (q (w 0x5b601a85a10eb2 0x219a0c2c03506ba 0xf8c017819d047e 0x5b401a8577035e) (w 0x8e41228c3882db 0x16840b6886d0ad2 0xf1c433416d806a 0x6140c8c86d000a))) (q (q (w 0x5b601a858d02da 0x61601a8007063e 0x8e42d085c30b11 0xd40c2886d048a) (w 0x61405b8190830b 0x21240b688570b1a 0x5ba0b6c035000e 0xfdc718812b04f2)) (q (w 0x110c2a084c705c2 0x236c28c8c610b4a 0xb3c3be418592ae 0x64612181af1b6e) (w 0x6460c88db70eb9 0x105c3c1813b0e7d 0x210c28c81850dba 0x90c13781b310fe)))) (q (q (q (w 0xb240c88763035e 0x34cc29088e2830b 0x14242bc8ca10d3e 0x12ec3aa875f0ec6) (w 0x614252823f02a2 0x6bc00180070b1a 0x36dc01e81858592 0xc2c24f8a84807b)) (q (w 0xe2c1728c5f022e 0x1b8c38c86cf12f2 0x109406641178e36 0x22dc0cc81171252) (w 0x1c5c0e481cb1202 0x220c00188c30532 0x1c429858d0a32 0x6bc01e887f1086))) (q (q (w 0xc201ec1850592 0x109438f834b155e 0x4644c785e5085a 0xbc42988830502) (w 0xc3c19082630376 0xd3c2c68515041a 0x8fc02084bb04ba 0x61401e84a50ade)) (q (w 0xc00381af0592 0xbe1f185a1006a 0x27b4421403195fa 0x2814557403d8ea6) (w 0x33646d88b1037a 0x147c22d80630801 0x15f40de8b55116e 0x271c4d8864d0c9e)))))) (q (q (q (q (w 0x45e12a858d022a 0x121c0c38c6d01d9 0xc08b875d01ea 0x1c19c877d04f6) (w 0x163401783c710fe 0xf1c3ce816d0062 0xff2076c02f0b1a 0x12640318387083e)) (q (w 0x2264221845b0936 0x5ca031c58d0cb2 0x4660c38969029e 0x2d4c32688db00c5) (w 0x1d8c0c381190e7e 0x16341e3827b022e 0x9543c185a10b82 0x3b400280638f46))) (q (q (w 0x1c1e380310672 0x16340b6802f0006 0xc60038834805f 0xc405b885d0131) (w 0x302018c02f0006 0x25c0188007005e 0xce204ccafd0063 0x76c43040ed93ee)) (q (w 0x210c002883c822f 0x264018858d078e 0x37c32e8b0e8063 0x54417d4099823a) (w 0x1c05b87551b6e 0x24a208cc02f0382 0x1c1434581c90332 0x146466d84570532)))) (q (q (q (w 0x163443f8181111e 0x214c441876302a2 0xc00381c10232 0x466018802f0b42) (w 0x31408c802f008d 0x30408c802f000e 0x11e04b802f000e 0x11c0178afd10c1)) (q (w 0xc40f480468183 0x238c54883c8818b 0xeb446d80cd0b4e 0x484093888f0b1a) (w 0x2a445168bac8233 0x169c348845707ca 0xc0e388db0232 0xc4447858d1106))) (q (q (w 0x1c0628853008e 0x4660608121024e 0x244718a6f19c1 0x22c445680cd14a2) (w 0x223c08c8335038e 0x3144298883075a 0x11c00180070182 0x2f2408b40098062)) (q (w 0xce2060c5710586 0x1df2062c571078e 0x3bc24386a70142 0x23940028035078e) (w 0x31401780310182 0x1c02380090b1a 0x143 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,2040039),(3,1876181),(4,16644874367),(5,3099350253504691224580),(8,1013427026496037017),(9,8560081975006121230376),(10,136903627317395),(11,123709354033309),(12,117112150016204),(13,17114497145),(14,14631420108),(15,4686017983609156681753),(17,262474421378467506309285748742),(19,544973491284549637),(20,15238010522205778419735),(21,3578997139463481761797),(23,15369691263),(24,15368970312),(25,153933708468232),(26,1876065),(28,549494685581328461),(29,139649050722388),(30,123703111778328),(31,477434892520071193),(32,8560320698774942154901),(33,64987621824410431247024224),(34,463924093772177439),(35,15368970280),(36,3468379716069084962823),(37,208922041376869),(38,3984933620767869100057),(39,2150165700526935801807229237116932),(40,1878102206461943881),(41,572012684187967561),(42,8117490716677745311889),(43,572012684523511881),(44,557138911773334887366260826248),(45,1108003720128438407),(46,486442092177580112),(47,123709353017374),(49,614086269495573914065228546089),(50,93695662189272040334491654),(51,7859236301295347466385),(52,886398317499545347399963230280),(53,117658012811350),(54,114852638881373381089468482),(55,1261055727171215367),(57,140204444491929),(59,1116962534630105113),(61,184668477121019921),(62,328801257382920209),(63,684603774048215081),(65,106389383272720294257999903),(66,56826565841011078508630176460699648004),(67,5903665252851260735633),(68,9372067521006631108632),(69,3911146643922805604398),(70,9150274191577006022776),(71,80274080735272),(72,84121834528808),(73,84122371432488),(74,125352849268821),(75,16711983144),(76,32040223960462316294840339),(77,8301863579623441440808),(80,15368970264),(81,1035913681101463577),(82,69826371166256),(83,544993833457541145),(84,117110337732755),(85,27918753830),(86,64076868856210282701668393),(87,3800466168483552682009),(88,7637749278217530892329),(89,16040190086),(90,56627600547865),(91,8120885333),(92,119997325055495492648247300),(93,2150183033198864486649485104529412),(94,9445881507353959047313),(95,4464589500729426198559),(96,9187442388852374315049),(97,17114521721),(99,126039077015523863183458389),(100,572013784303591503),(101,9150242665829321605160),(103,15385616006044254429269),(104,9150125549145909960745),(105,136347965464663),(106,572023679639347225),(107,314469414886789854731180777538),(108,1121514515252584593),(109,1143983582705532953),(113,31133418915286902156632089),(114,227054990180374),(115,8301958159064376705157),(116,12349284499),(117,572012684523151391),(118,954832948044660777),(120,14295408787),(121,7231862353554964619397),(122,10537345173),(123,9408960997054657331287),(124,101165338501160),(125,990889785295085701),(126,14295441557),(127,3925377623021129934291629775335161194726588482),(128,9187478466036428349572),(129,14295474325),(130,40134926188561),(131,67705491079535183062704159),(132,7708226876019228442373976532320302),(134,463918595274252310),(135,4361245474695762161698365258276872),(137,9408970008107035582668),(139,117655798071382),(141,1040448070208987229),(143,262474421747406891384446459935),(148,2843682611306601599859982599558742323887816780),(151,3800484190580992712726),(152,77077581330138584218648710),(153,1013411081765462152),(155,4686017978110793023513),(156,140204444491995),(157,828748653367804049),(159,140754200207513),(162,12483657775),(163,45942981561984247608451096),(164,13578280862363616092185),(165,571996308344734764218027548817),(166,463926293466619977),(168,127008962191400),(171,544993834866909209),(173,123159664394264),(174,140203169374423),(175,1585320401323089999),(176,2150190459327869137431053620944918),(177,54504635636631290907319574377135636521),(178,933444874695596184473797206047),(179,123709890871453),(180,1013422626637553797),(181,32040334631909112125005845),(183,9798992004),(184,6383294111765681569937),(187,229255087431748),(188,1013431975707648145),(190,12349489300),(191,5172633488774476053746941877870742),(193,3394583743570108399636),(198,1873556823916224580),(199,67706635002884023475404840),(201,69825498636373),(203,454914146006900809),(204,1711554781082394697),(205,572024230133948496),(207,117106109243417),(210,160531382312964),(211,15235219604),(212,160535408844804),(213,11611185192),(214,118211795853465),(215,15369281576),(216,567520080616407065),(218,9150553418602596302968),(220,1026915284114505769),(226,454917443602161712),(231,64077754453055355923103817),(234,572012684523569183),(235,2951807851951399550984),(236,128108541542441),(238,1040453574142926980),(239,176473696837640),(241,1035944469373657181),(245,1878056575655550996),(246,128104313167912),(247,1117010369560313872),(248,101716705189928),(249,202317522313257),(252,1049439878515859496),(255,6789194543930004275240),(256,454916894517534793),(257,631424986422679044703336316969),(258,55530236485649),(259,1144030862041161821),(263,123709488275613),(264,96717976607713018761068553),(266,567514582789767214),(267,27808430157957105683955717),(270,12483674284),(271,97318390079528),(272,8560320698774942482564),(276,436895895179698196),(279,11806393638217872670786),(280,1612459097813557295),(281,1117016417076158584),(285,12349489316),(286,4685972952561222328386),(287,128108608659496),(288,97318524297256),(289,12416393256),(290,16711622696),(293,391853302910099481),(294,101167016476820),(296,140754200477849),(299,1013428127953780760),(301,193520556793887),(303,11946721428),(304,136905708339353),(307,1532083),(308,12349374612),(310,12416606373),(312,12013838485),(313,47831507476497),(315,118211795779737),(317,8053940326),(319,8412706206641659576477),(325,689131016531525672),(326,108314244579462),(327,140754200223897),(328,74961333605192469249458216),(330,120960709206169),(331,127243353552982406831742998),(335,1121523864859607193),(336,968375085693083795),(339,1148554810687758489),(341,631417127814501664169938321504),(342,463918593596530719),(343,224307217989731),(345,9999810584),(347,9076766413716831510601),(350,6788946810211874283593),(353,117655797940248),(357,16577396884),(358,176477454934023),(360,101167016386644),(361,8301863581822666064008),(362,76775276074740129106460745),(363,136904768675993),(364,8486074287140941602857),(365,125358554316997),(366,116561924366468),(367,117110337847449),(371,77078208505920244080115860),(375,4685936913318305587225),(377,117661972283513),(378,684616970469646360),(379,136353804877980),(382,1026937827122946180),(383,111227079015749491551486060),(385,1540278906820091926),(388,911157118359053435592948392002),(391,125906028175508),(394,123155570753623),(396,69277353426974),(401,15053020595190753755202),(402,1008875593884500054),(403,123709756711065),(404,69277353599062),(405,116010826104980),(406,1026889992394014806),(408,69277353426969),(411,15385413301175841464405),(412,116556286443604),(418,1603336998922854436),(419,3911115110478942584881),(422,69277353427016),(424,59490092482029892484789027453912236078),(425,85770363674710),(426,116556689252436),(430,123153423269913),(431,202317387915312),(432,121510330744989),(434,1585320401255981136),(435,6912548886),(436,940867074765165239587385655342),(437,1148553160078016699),(438,27448393774),(439,195719982784580),(440,1143983582705541170),(441,117654656720921),(442,126034427859479014731694126),(444,56630687637529),(448,31133566534276588088115231),(456,135802035404948),(463,436896998315393055),(469,1878056575655551012),(483,69827176489001),(485,136353737252984),(517,1026874047126118425),(525,423386195809214484),(579,16711622809),(595,8301863581822666064020),(597,662117401497657947191629614601880826496725128254230536200),(620,571997215223580456966214533268),(642,227055661408287),(643,15302566035),(650,15906472108),(663,69825498636313),(666,14295408773),(669,959367887646392473),(678,1945622115810689074),(679,208915397189701),(717,9408956494009484279928),(721,117108190126104),(741,1769950938648330244),(742,3449113),(743,69825297309721),(744,26106216494),(746,116553869893655),(749,3911169136079868846086),(750,123153825923159),(754,3547447),(770,3514649),(771,3547417),(779,9150125540349682696242),(786,196819494387759),(793,14352044320389790793794),(804,117654254436433),(811,3547457),(812,25636626542),(814,6308091860250353609142682482032660),(831,13208440770560141221961),(839,1564845),(847,69827109421148),(864,1878056576460955721),(865,14647043593583743614985),(869,454914145604223049),(871,3449191),(881,3481969),(885,13208440770560342548553),(892,9445746396612265189471),(899,436896997912944662),(905,3137893),(915,170430141186079),(931,1585320400450560031),(944,812187196989031197201966637124),(960,3022896),(963,193520556744781),(995,202316918104081),(996,229254953082957),(1001,549494686453735501),(1035,1144039658134085701),(1040,9408911461862038323398),(1042,40133852315665),(1056,66526963752991),(1100,25636626526),(1101,1540282755446382614),(1106,3416421),(1108,29319661214948087363190792),(1110,3383639),(1112,3383607),(1115,3416445),(1120,153937466564628),(1125,141304291631265),(1126,1720545490481430550),(1133,3383679),(1135,3984960646211441074212),(1136,1540278907021344799),(1137,3911128625126249611310),(1139,463926291855867921),(1140,30528587061584315375886356),(1147,207263780995097),(1150,454910296507752465),(1151,24696938537),(1152,3416405),(1154,3514721),(1155,53332488618032),(1156,26576543850),(1158,1026890540740436053),(1164,10268876884),(1172,3911115110478942584878),(1173,140754200223928),(1177,228704928890960),(1182,391859901523443743),(1191,991280),(1193,66527232278596),(1195,3383655),(1197,210015244525659),(1212,3449161),(1216,3800466176181677580310),(1219,69825901404230),(1229,26575978542),(1232,1108003719927357575),(1240,3221536790),(1244,208915732930652),(1249,193520556802121),(1251,2621481),(1257,3468379744108309430294),(1258,3514697),(1270,136904298405960),(1275,8523669545),(1295,3911007009242129686532),(1296,486442092244631600),(1298,66526762426390),(1302,3481929),(1309,170426852696089),(1311,176474166648857),(1313,193520556679241),(1317,3210102802481169088534),(1318,693271811877107680972560809990),(1320,1396174161352769540),(1325,139646433157143),(1326,7674552683927042113669),(1327,15301713950),(1334,2693440830086247030806),(1344,79167588868105),(1347,9371981886633818791961),(1356,4058770141607283261478),(1365,486428896494166033),(1368,8523817054),(1370,1035944471051493460),(1371,1035945576267300947),(1382,1148541614467260563),(1383,69827109404769),(1385,13614192578987347722262),(1386,77681785940469776760602760),(1392,69824827228191),(1395,170430141087775),(1406,991273),(1408,1612349146651205673),(1413,202316918161456),(1414,20804460563),(1416,544961945942671368),(1421,1261054626988498963),(1430,1612345298226036777),(1438,15680187379546696523784),(1440,99135643833552435346219033),(1446,1261048030589820950),(1447,170427658002457),(1448,1261048030455603207),(1458,1333091880732368901),(1474,1612464595372122159),(1479,66522131365896),(1493,10920927381589449711621),(1495,36573917158453011477446678),(1505,194066352693273),(1507,436899747228958792),(1509,423355409080950803),(1513,1026937827122905220),(1514,139647641436281),(1516,9076798001593969737874),(1527,9371914347487110922366),(1535,15436906723),(1549,463918595072901145),(1550,1603336999258398793),(1555,208914457829467),(1574,140204444491960),(1580,3579082729299630088214),(1582,1603336998251765833),(1585,1720444883556900895),(1590,828750302635262087),(1592,170430141087763),(1599,1585320400987488287),(1608,120960709206212),(1609,8412165710906781261906),(1614,1603340847884836900),(1615,53332421566486),(1616,8523817070),(1633,120960574963845),(1644,436899747228958751),(1648,38387305910397901178683438),(1657,59152836575139768046038293450278322222),(1662,1108003719927685270),(1664,1116958684795822165),(1665,69825901404201),(1668,1319590975911280644),(1671,140204444549345),(1688,8191322730618124664967),(1697,210015244501039),(1698,55531847458889),(1705,25636626535),(1706,69825901404208),(1710,32040039520039329344274478),(1712,1144051209583911096),(1722,69827109306406),(1727,160531382312981),(1731,12987985061900783788040),(1737,463918595274252313),(1738,572013784035156041),(1739,3911007003744437157892),(1740,202317387923497),(1742,24093122663),(1744,208914457813083),(1753,14647034586384019038212),(1755,8523817063),(1772,8523538463),(1774,53332488675359),(1777,136347495620631),(1780,3579082729299630424086),(1786,202317320953929),(1791,1143996227424780312),(1805,13134568225872584286281),(1813,9408884439714182652111),(1814,56630687506439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752872 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10b41c980e1042d 0x2645368ce11b2e 0x47412582550b9e 0x2846c9884d10f6) (w 0x11c00480050182 0xbc00180070952 0xd5442940098062 0xc6192886c805f)) (q (w 0x36a023c34d1085 0x2402340a18036 0x218400d8862808f 0x31605b88428183) (w 0x1c004802f008e 0x90c04d8bd4808f 0x3e45f7409b8eca 0x1d9412188630136))) (q (q (w 0x36c00480070036 0x2401a80310036 0xa440a9409b800e 0x90c07a81870266) (w 0xc43b180cd8f06 0x2404d8861006a 0x1b842ce830881df 0x60c18b831d0a36)) (q (w 0x152c0b58161052e 0x45451d8b4f0392 0x2c6c10880328233 0x191c45886050c9a) (w 0x21fc3d181198232 0x4a093c8830243 0x88c347812d02fe 0x3401b83bf0b26)))) (q (q (q (w 0x88400e8515001e 0x12ec25e8e2b069e 0xc09384a5047e 0x2184239802f035e) (w 0x1c02380ef026a 0x26c00480311116 0x98c30b400f806a 0x90c0d780f5049a)) (q (w 0xbdc0a8887f05d2 0x3c05b804707c6 0x4e0048007005e 0x1d8c44180030241) (w 0xbac02780c6806f 0x292c320865d06c6 0x98c0dd828513a6 0x34010830f0262))) (q (q (w 0x12f41a782dd0a2a 0x129411f84bb0082 0x6bc00184a9006e 0x11c4458883075a) (w 0x4c3b1811d07c6 0x1c004802f016e 0x4643cc400f801e 0x3e04b800e8027)) (q (w 0x863ac83150061 0x52a01bcafd001d 0x5c405840418316 0x2340438a5d00b2) (w 0x41400e873f0746 0x5bc0c380f501ce 0x11cc07a81871a62 0x130c0ae81c3159a))))) (q (q (q (q (w 0x3c01a80210f06 0xea200ec0091116 0x80c0b384970082 0x11cc0ee800d0226) (w 0x11cc0ee8169030e 0x222c00e887f0f06 0x240108047006e 0x1d92006c00f006a)) (q (w 0x30200ec7630036 0x1c004801d001a 0x34062802e801b 0x24a201bc0070012) (w 0x226c18181bd08b2 0x22c4456819915ce 0x18a43138901116e 0x422020c125075a))) (q (q (w 0x240445b86e30b32 0x190432285e50a9a 0xdb45288a1f055e 0x78403c81bd04aa) (w 0x49412a83ad03ce 0x1e40d440478082 0x18cc0de861503ca 0x22dc06781991252)) (q (w 0x24f432082e31202 0x12a412f82630e4e 0xc007804104aa 0xc25480470342) (w 0x21fc3d184a5001e 0x7400780f501a2 0x3401b80b71106 0xbdc0038009005e)))) (q (q (q (w 0x36003800d07c6 0xf8c00380090142 0xde51f89c6803b 0x271a023c01d1085) (w 0x1e6040804f83be 0x743d1800f008e 0x2d443f401d801a 0x74179800d001e)) (q (w 0x212023c0070012 0x3940408075115a 0x13c32682cd0132 0xeb408e8883138e) (w 0x12a402384c30f46 0xbcc43087a30006 0xbc006800f003a 0x1cda003c0070012))) (q (q (w 0x20e4082877901b2 0x1401a88670386 0x219a006c00f000e 0x3c0038005016a) (w 0x1e6401a800d0eb2 0x4143a0400d806a 0x1444081c301b2 0x243b289ed0f0a)) (q (w 0x76003800d001e 0xa941b380290c99 0x143ae802984aa 0x74153800f08e6) (w 0x76003800d0ad2 0x1e9400280b51101 0x240078007003a 0xa4027879c808f)))))) (q (q (q (q (q (w 0x16fc00280bd1502 0x20f203ac4730272 0x11c23980050052 0x28c0078007001a) (w 0x740238075000a 0x360078007001a 0x22044228a5b0219 0x15c416180050012)) (q (w 0x26007800d000e 0xa9c3ae807f0079 0x56c16180090aca 0x15c4002800f006a) (w 0x1e62004c00d000e 0x7643381c3006e 0x1e72014c0370f49 0x341b9883d00f2))) (q (q (w 0x1c002800f0012 0x3c429a816e800f 0x36121818e8013 0x34007c12b0519) (w 0x36121827701fa 0xd8400782cb19f9 0x9dc14a80fd0772 0x2bf4006800f8486)) (q (w 0x1e7c567400d85ea 0x1e8a006c00d01aa 0xa5420f887703aa 0x3403b80070ec6) (w 0x350c09185da801b 0x3ac4668c631aea 0x236c37f85e508aa 0x1e5401ac5750de6)))) (q (q (q (w 0x214c003884b109e 0xd43cb400d801a 0x2184003885910ba 0x12c14a400d801a) (w 0x1bd445b88650eb2 0x215c2bb835d000e 0x36006884910da 0x256c37a88b700d9)) (q (w 0xc2bb86f311b6 0x14441c4035801a 0x1d6412188650dea 0xd457e8577000e) (w 0xc00f4035801a 0x7e006803506ba 0x21dc00680571085 0x36003801f10da))) (q (q (w 0x20ea00fc0070f35 0x1c439884b007e 0x11e122892a806b 0x142c2c686490335) (w 0x1c42c8571022e 0x342d085c3008e 0x11c6b08856808f 0x11e00682450b42)) (q (w 0x144fb82d910e1 0x12e0068047000e 0x219c4328d03008d 0x1c00680050096) (w 0x11e2b0817c801b 0x32025c56117a5 0x4fc3a9405781a6 0x365409f875c80db))))) (q (q (q (q (w 0x34297806d000a 0x1b62d085c300ae 0x64c0e781931069 0x1b402b8571001a) (w 0x15c2ee800c80af 0x3f419384d8801b 0x1e6a02bc0070772 0x443bd406d814e)) (q (w 0x1de006824300eb 0x4203fc0070eb6 0xa8414540858486 0x3d40c381331a62) (w 0x334006408d8486 0x26607a84a6812f 0x1c1dc850717b1 0x10b412b87548137))) (q (q (w 0x28600685110d3e 0x28e07e8ad50529 0x6e2058c3cb02f9 0x5ec07d825f044a) (w 0x9fc2b080070206 0x3162ba8762816b 0x2ac43bb841f0df1 0x2164161850b0d3e)) (q (w 0x3e40ee877c818f 0x271c0068243011a 0x2ac437f84430cae 0x214a046cdb70aea) (w 0x27dc43f805700c6 0xc006808d012e 0x16842e0800d018e 0x147c6ae4057800e)))) (q (q (q (w 0x32840508ab10a42 0x1d7c3b1850b0d3e 0xc02b87570eb6 0x27dc4384057800e) (w 0x27dc3be4063800e 0x25e003877a811b 0x1dd43be877f01ad 0x4cc05180970a16)) (q (w 0xb5c01e81d903f2 0x140018487051e 0x3402b85710586 0xc140bb40a1800e) (w 0x261c6a9819b0e2e 0x1d743a9858d0a16 0x15c00280a10eb6 0xa5c38c4057800e))) (q (q (w 0x119c52f8da08143 0x22dc1b686ad014e 0x1bd427d85210a3e 0x11fc55885751942) (w 0x1c0018057001a 0x93c05086588147 0x31e08a82a5047a 0x220c42180530f46)) (q (w 0x34107885310ee 0x8f44dc4053800e 0x193c46d88b70cb2 0x214c02980cf8c9a) (w 0x21dc4418783041e 0x15c00680030146 0x1c4c1b74053800e 0xae404b877d1132))))))) (q (q (q (q (q (q (w 0x26c221848d1922 0x28e09a800d041e 0x36746a986250141 0x212c41a81150942) (w 0x1c001884f0672 0x20ec08c88708143 0x346003800310e6 0x35c0cd835b00d1)) (q (w 0x146425089871b3a 0xb52069c50b0b1a 0x33c069883d018e 0x15c02980050b42) (w 0x1c04a40c7800e 0x28406880c7012b 0x15c2b880050146 0x15a4122892b0006))) (q (q (w 0x17c00640a180a6 0x34c3ce405f8142 0x14c0028795012a 0xc050805f003e) (w 0x1c1e3887080bf 0x18a45d580b8812b 0x2ad44cd83750c82 0x9ec10785210a3e)) (q (w 0x344fb808d014a 0xc02f809504aa 0x14c2c68571000a 0x35fc5c7405380ae) (w 0xd1430a81a5004a 0x1bd449488a50ba2 0x15d420185210a3e 0x21845588ca10d3e)))) (q (q (q (w 0x142c42e881500ae 0x96003805310b2 0x2294034830506dd 0x354c0cd871706b6) (w 0x146425089871b3a 0x142c012800510b6 0x14c42e88590b1a 0x253c08b4025800e)) (q (w 0x216401282551a06 0x692012c00700a6 0x212a029c5d10c2a 0x1c01280b700fe) (w 0x1524000806480af 0x153c1a284ad00a6 0x33842f288a5116e 0x1bfc37a84fb0a42))) (q (q (w 0x1a7c2ba8ca11562 0x36dc2c680250a16 0x15c09b883a8003 0x2bf400380250002) (w 0x1403140018006 0x15e003800110ee 0x20ea02fc00700ed 0x47414185490cfe)) (q (w 0x1794367805f0eb6 0x15c6a9871f0e32 0x9443b800510e2 0x1d8a02fc0070002) (w 0x172a031c2450486 0xdbc2578687005a 0x179445283a1161a 0x1c7c38b82590fa6))))) (q (q (q (q (w 0x11fc2d28d550336 0x324285858d001a 0x367437584a10a32 0x196012898705e2) (w 0x43d18dd90049 0x5a03bc24500d3 0x5e0068103008e 0x5c023c0650ef9)) (q (w 0xc03b8069000a 0x340c3ce401780be 0x954570805f000a 0x2b843d18017004a) (w 0x4012801704aa 0x94486884a802f 0x3a40b7405f800e 0x61c0998c6d0122))) (q (q (w 0x4031800d01ea 0x34032875c801b 0x5c001800500be 0x14023400d80d2) (w 0xc034800d012e 0x21c4177879a801b 0x1c01280051096 0xd1c29080a4808f)) (q (w 0x4032827b19c2 0x942e7845708ba 0x1944268ab70072 0x1401283e3008e) (w 0x1a400680030b1a 0xe4670400d802e 0x147c1ba87171132 0x340c052827b0a42)))) (q (q (q (w 0x15c07683ad0b1a 0x9400b800d04aa 0x2192000c0030002 0x21e400d884100ea) (w 0x40038243065a 0x1d6c00388770f36 0x21cc036400d800e 0xc43b800d000e)) (q (w 0x30c3b2400d800e 0x90c03180178eae 0x400b40258002 0xb7c07c804a802f) (w 0x293201cc0070486 0x141420d85fd1796 0xd42023c11d089e 0xc64152825b0462))) (q (q (w 0x1284001834d183a 0x1bfc2f286570652 0x1bcc4ab86f5114a 0x342ba86fd120a) (w 0x441a9404b8002 0x2445f740118002 0x15e1a981330132 0xc94008801b0182)) (q (w 0x401280170096 0xa540ae84408097 0xba02fc1ad001e 0x11fc421805f029a) (w 0x1d8c445800d0986 0x17e000804b10c2 0x17c032c0cd0061 0x4025876310c2)))))) (q (q (q (q (q (w 0x419481b10097 0x28ec1ba864080bf 0xa940b58453049e 0x1362858229009a) (w 0x1b0c0d581451335 0x2bc131826504be 0x1e8c0818399021e 0xfc01783b906d6)) (q (w 0x220c00184c317fe 0x210c44588610ada 0x1c000804b00be 0x26a01fc05f0f06) (w 0x11cc2b6804b026a 0x222c430803f0062 0x49a01fc00100be 0xbc421804b0986))) (q (q (w 0x402f8003007e 0x1e7c0168052807f 0x142c4a98c9d0c4a 0x1bd445284a11082) (w 0xb62ba86f312ae 0x10e41f082b912a5 0x40c250802d0042 0xfc00680b7005e)) (q (w 0x90c168402d8002 0x2dc39382630e86 0x1d9c2ba86ff0bca 0xe607e80388097) (w 0xb601f802d0095 0x12e2ba80b711ed 0x33ca016c03f005a 0x1c1c35f859d0392)))) (q (q (q (w 0x14146ee8381193e 0xc3d184a1024a 0xfc4218883001a 0x378c097405f805a) (w 0x17c0108085005e 0x210c3b1803f001a 0xb43c18001005a 0x474097802280bf)) (q (w 0xba460d81c91c5a 0xfc02f88830047 0x36016800d1086 0x36a016c2e900f9) (w 0x6c4012403f8002 0xd4a02fc001110e 0xc92007c001001e 0xbc1a682bd00ae))) (q (q (w 0x218c43c8017001e 0xfc003800100be 0x14ec1318370801f 0x1d94121802f0076) (w 0x29c3d240178002 0x221c00780b7002e 0x2fa007c0010006 0x8418c80010652)) (q (w 0x1d5c012834d0022 0x3c061801b0006 0xe400d40118002 0x30745d74017801e) (w 0x28942a4845f08b2 0x1d7c3ad81250e4e 0x17944528745000e 0x1d4c06286ff0dea))))) (q (q (q (q (w 0x460088003002e 0x5e00880010661 0x5c007819f0035 0xe43b1400f8022) (w 0x46c36089328023 0x210c19c839910ee 0x44003800d10fe 0x21843b18065001e)) (q (w 0x2f0a00bc001001e 0xa9412780830bb6 0x290c3a38346804b 0x1b8c4828c271616) (w 0x193c3298655116e 0xe640878071004a 0xc442187a30a16 0x21dc4418003041e))) (q (q (w 0x3c00b8861001a 0x1ac2012c001000e 0x1d8201fc7870f92 0xc5c3e483930cde) (w 0x65c1a340578582 0x1b0a02fc24f11c6 0x6340eb81eb01be 0x19ac02b805f0716)) (q (w 0xa94127836d1336 0x15e08a82c10a16 0x37c6bf8b511a11 0xeac2e68a3b01c2) (w 0x193c32888b103d6 0x210c3d180570c9a 0x220c00180250672 0x3c00b800d10ee)))) (q (q (q (w 0x5e0078783000e 0xfa45858c5d068d 0x1ad445288ad0dc6 0x31fc38386b10d5e) (w 0x142c02e8125089e 0x220c00187a30732 0x3c421801710ee 0x1240194025800e)) (q (w 0x113c02385050bfa 0xa5a023c7a30067 0xe642858a21049e 0x42024c9c30d66) (w 0x7c402c4011801e 0x6412f80b10196 0x9fc2b083bd0776 0x209439f818900ce))) (q (q (w 0x5c4218011023a 0x9443684390206 0x3c3c18007001e 0x660d388208023) (w 0x145c17f80610165 0x69c0f684e480af 0xb8402b801904d2 0x24c16987a311c2)) (q (w 0x1f1c07a81870e7e 0x14434c86df0f06 0x21b4445887f0ad6 0x142c3b18063004a) (w 0xce443b8843002e 0x4006800f0022 0x3c4214019800e 0x23040f585fe80a3)))))))) (q (q (q (q (q (q (q (w 0xa8c361890880af 0x4a41c3829b03ae 0x27404f859b092e 0x37406f817b02ea) (w 0x10b439f818900ae 0x1b2c47e841f084a 0x220c00180510582 0x94436887f1116)) (q (w 0x643c1811d075a 0x21dc00680110672 0x4003800f002e 0xf1401d829e801b) (w 0x4cc2e1400f8002 0xb5c14781f90f0a 0x3412285710586 0x552008c0010eca))) (q (q (w 0x5e00087651bfe 0x21bc3d2820719b1 0x41d683c505a6 0x1d9412280170f0a) (w 0x5e0008011001a 0x94417e88cb1985 0x37fc0ac832b0722 0x3412288550076)) (q (w 0x6600080070eca 0x42c00c812f1089 0x340028881002e 0x4003801110f2) (w 0x215440b88e68023 0x7e43a08845001e 0x21e43b280110126 0x3412280051102)))) (q (q (q (w 0x552008c0070002 0x5e00682451232 0x5409580f902dd 0x5c2b882c3002b) (w 0x1de200cc00d048a 0x3d404b82b3056e 0x31342b285710586 0x55400682450022)) (q (w 0x9600b800d048a 0x1c21483ad1925 0x10a41d68bc680a3 0x9407b80510402) (w 0x441228c4d002e 0x26043ca4017801a 0x644268849106a 0x441228c4d000a))) (q (q (w 0x5c0858039001a 0x3412280148033 0x10a46f44015802e 0x1e6a012c3ad0216) (w 0x10a462c80250402 0x54161815b075a 0x15c400b810b0032 0x340088245189a)) (q (w 0x7e42c34015800e 0x9140088565002a 0xb9c1614015801a 0x5e00387550ae2) (w 0x1d7400b80450e89 0x543a98759000a 0x1d542d1800d0022 0x341228c4d002a))))) (q (q (q (q (w 0x31343ac40178022 0x1d6c00b8753029a 0x1400880150eba 0x46003800d048a) (w 0x170c495802310c5 0x44443824508fe 0x21e400680051102 0x1e1200ac0070002)) (q (w 0x8ea00bc001041e 0x90410f821d04ce 0x1d040dd808f03fe 0x474174802d1836) (w 0x54437801710c6 0x215401d80a9108a 0x3412280051102 0x1e4a00ac0010022))) (q (q (w 0x1c17340178066 0x6408187728033 0x5c41b4025826a 0x540088003004a) (w 0x313441c4017801a 0x541228017004b 0x1e6a00bc835001a 0x4f412381151616)) (q (w 0x9c430386e303fe 0x12242b186bb0d6a 0x268402d84430b5a 0x37400485350202) (w 0x2ffc1dc892b0032 0xe640028565026a 0x341228011002a 0x5f2004c007002e)))) (q (q (q (w 0x1e5c00cc0af04c6 0x1442d87770206 0x5c00682450022 0x22c02440098012) (w 0x13ec5698df4805b 0xba460d81c9005a 0x5c08e87070006 0x1400f879d0022)) (q (w 0x240018033001a 0xaac3bc40098022 0x7e62681350ae2 0x21a400f802310ad) (w 0x24626886710ca 0x91400a8011000a 0x260038017001a 0x5c00880190f29))) (q (q (w 0x34002884d048a 0x175400840198012 0xb14029401f8012 0x19541b784af170a) (w 0x17f430288a512ae 0x37400f813d0bfe 0x128442780170032 0x142c0088005109a)) (q (w 0x1c00680091096 0x5c6268848802f 0x3412280150012 0x37419b864e8013) (w 0x20fc3c98229009a 0xc002883b107a 0x3412280090022 0x351401a4015800e)))))) (q (q (q (q (q (w 0x240088015078a 0x9140128844802b 0x5e000800d002a 0x221c44081190f49) (w 0x4a00cc001000a 0x64626886710d2 0x5412280050006 0x5c0088009001a)) (q (w 0x32740d082688013 0x22006c50b114a 0x1ec0044011855a 0x2400380b48027) (w 0x102c0018046802b 0x8ba00bc0070012 0x28b432a86bb1b0e 0x9ec30186050c0e))) (q (q (w 0x364c5a688a9193e 0x242058081023a 0x364c2054019800e 0x76200fc0070012) (w 0x1cc3aa4023800a 0x1602012c001005e 0x142b285bf03b2 0xd60048007005b)) (q (w 0x22201ccafd0011 0x1d946ff84870722 0x70c01480010076 0xe444580051102) (w 0x161a01dc0010012 0x1d4c42184870046 0x8e2b68009000e 0x95443f80110f45)))) (q (q (q (w 0xd7c10a40458012 0x26c437181bd03e6 0x95409282a50ca6 0x11e00480010a16) (w 0x21dc02284c30f46 0x2aa022c0070586 0x443cd817d001a 0x1c00482550386)) (q (w 0x1e740238870801b 0x142438007001a 0x3616180fd008a 0x143ae80110e89) (w 0xb0c12a800d0ec6 0xec01c80230012 0x1c1bc840a801b 0xe400b40238012))) (q (q (w 0x14011879c802f 0x342058033002e 0x5e00380090006 0xd5419c80030159) (w 0x8e0048001001a 0xce401180110f29 0x2412a800d06aa 0x5943c9400d8002)) (q (w 0xc41f834d0aea 0x3401e80010012 0x460128854801b 0x5c43680050039) (w 0x5e0048039001a 0xd442181570699 0x3400b8845107e 0x1e5200bc0090002))))) (q (q (q (q (w 0xd5419c81c3006e 0x4004800d002e 0x2457e888a801b 0xcb443b40178002) (w 0x1d92011c001000e 0xc2007c001001e 0x2400380010816 0xac416800a804b)) (q (w 0x5040a185730222 0x2cf430186fb00de 0x24006808104aa 0x8c3c08b0a8017) (w 0x24010839904aa 0x57c05d402b8002 0x143c0b180270b3a 0xd9447f8b0b0a7e))) (q (q (w 0x17944ea89050dc6 0x15cc37f86fd0df6 0x24006839904aa 0x220c08387a2804f) (w 0xc01580270ec6 0x4004800d0042 0x146c28e83688043 0x1b7c0e28a99116e)) (q (w 0x142c58584a10386 0x9543ad875f0eba 0x1c00483990006 0x3c2b282610eb2) (w 0x34010800503b2 0x21da010c0070012 0x1c012886d0016 0x62005c0210072)))) (q (q (q (w 0x10c3bc40198006 0x644338d9310ae 0x42b88005026a 0x34010800b0012) (w 0x7c13087548017 0xd5419c88550aca 0xbc00281d91092 0x1c004800d0016)) (q (w 0x8cc430400b8002 0x10e40c380148033 0x2c01c87630f06 0x7ca00ac001005e) (w 0x27543718149042a 0x1bf437d81c3037a 0x20412a85731622 0x8c00c80090002))) (q (q (w 0x12c02787a28033 0x3400a80810032 0x4004802f0016 0x76401a800e801b) (w 0x440038009000a 0x3e000800d0016 0xd443180430f09 0x409a857108fe)) (q (w 0x2c68788548023 0x24006800503b2 0x2c0088001000e 0x2a1a008c00f001a) (w 0x240008005006a 0x2c006800f0022 0x210a006c3c50017 0x3e00b800d0036))))))) (q (q (q (q (q (w 0x10844bc890501fd 0xfc48386510caa 0x95416082a5023e 0x46004800b0732) (w 0x21dc41688830f46 0x1c00680170036 0x3c00b801b10da 0x6c4368d01001a)) (q (w 0x56006800b002e 0x31c40f28db31659 0x266c32086290d9a 0x146c46f81a306ea) (w 0x12840e18a990a3a 0x95400580090a16 0x9cc00440198012 0x59c0898202803f))) (q (q (w 0x9b446f80fb10fe 0xb6c0da80f30342 0x4ec0bc80871a62 0x142c2398acd01ea) (w 0x240c4801b10ee 0x1d8a010c00d000e 0x81439f802100f2 0x2400d825510ee)) (q (w 0x3c3d18007001a 0x3400b801b002a 0x3400b801b0f06 0x7ac5b28a508043) (w 0x366437486df0bca 0x2c004850b04aa 0x87414d81288047 0x1540ba822b013a)))) (q (q (q (w 0x6c441836d02f6 0x166a012c00d01ea 0xe2c191802500aa 0x107c09280410046) (w 0xeb43658425085a 0x21dc416801910fe 0x3d40c4801b1106 0x1c00680090016)) (q (w 0x142c55581ef0f46 0x30400d88770582 0x24000800b001a 0x12ac4744023800e) (w 0x109401187630102 0x220c28586cb085a 0x21dc1608015105a 0x3041d680170036))) (q (q (w 0x24005800f0042 0xbdc000800d000e 0xb5a007c00d0042 0x2400ac00503b2) (w 0xa43b24017800e 0x1444081c3002e 0x5e00780010012 0x1c0048015001d)) (q (w 0x102c0a3875c802b 0x1c00483e3000a 0x6c00e87588037 0xc0078009000a) (w 0x443a2401b802a 0xc205875b0ebe 0x46004800707c6 0x386c58085331681))))) (q (q (q (q (w 0x18bc452895713aa 0x70c0f286290c4e 0x1d6443382550102 0x1c005800910ca) (w 0x5400d80050022 0x3c00b802d001e 0x102a008c0070012 0x1c005800901c6)) (q (w 0x78c6ee879c802b 0x1e6a00bc867022e 0x219442c8255073e 0x2c00480070022) (w 0xc3cf80188037 0xc541d6842919b2 0x44007857100d6 0x62005c00b0036))) (q (q (w 0x15c400a82c30ebe 0x560018011001e 0x54434801910ad 0x6c00180110016) (w 0x442b88005002e 0x45a005c00d001e 0x442b882c306e6 0x1ce2006c009001e)) (q (w 0x1dec09c80bd0026 0x16fc0e1875b023a 0x1443c887100e6 0x1c006800b001e) (w 0x2a62003c0010012 0xc006801909f6 0x142c12a84a10386 0x1cea001c009000e)))) (w 0x1df409c80bd003e 0x220403985bf0eba 0x2c00780050006 0x1001a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h100 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4042 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,Z2276,Z3434⟩,⟨⟨Z161,Z4153,Z161,Z161⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨Z503,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R (R Z748 u16 16) u31 31),(R u101 Z1999 101),(R (R Z3099 u108 108) u122 122),(R Z3956 u14 14)⟩⟩,⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u85 Z1105 85),Z2330,Z3501⟩,⟨Z291,(R u85 Z1493 85),(R u57 Z2490 57),Z3724⟩,⟨(R u27 Z528 27),(R u37 Z1885 37),(R u56 Z2815 56),Z3895⟩,⟨Z883,Z2033,Z3211,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4109 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R Z2379 u126 126),Z3574⟩,⟨Z403,Z1726,(R Z2593 u122 122),Z3776⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1910 37),(R u57 Z2923 57),Z3917⟩,⟨(R u27 Z944 27),(R u121 Z2106 121),(R (R (R Z3312 u96 96) u120 120) u126 126),Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1232 u96 96) u120 120),Z2401,Z3641⟩,⟨Z474,Z1765,Z2644,Z3828⟩,⟨Z651,(R u37 Z1962 37),(R u121 Z2944 121),Z3935⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2169 u108 108) u122 122),Z3335,(R Z4022 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4047 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,(R u37 Z2290 37),Z3446⟩,⟨⟨Z173,Z4161,Z173,Z173⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3703⟩,⟨Z510,Z1825,Z2753,Z3875⟩,⟨Z818,Z2016,(R (R Z3104 u108 108) u122 122),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u62 Z2341 62),Z3509⟩,⟨Z317,(R u37 (R u1 Z1666 1) 37),Z2541,Z3755⟩,⟨Z542,(R u101 Z1891 101),Z2849,Z3900⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z2060 u100 100) u120 120),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1187 32),Z2386,Z3579⟩,⟨(R u1 Z408 1),Z1730,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z597,(R u101 Z1933 101),(R u57 Z2927 57),Z3921⟩,⟨(R u27 Z954 27),(R (R Z2138 u44 44) u58 58),Z3318,Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1271 121),Z2406,Z3649⟩,⟨Z488,Z1773,Z2677,Z3832⟩,⟨Z699,(R u37 Z1972 37),(R u121 Z3028 121),(R Z3942 u14 14)⟩,⟨Z1017,(R (R Z2193 u44 44) u59 59),Z3341,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u101 Z2311 101),Z3465⟩,⟨Z181,Z1440,Z2475,Z3712⟩,⟨Z516,(R (R Z1842 u44 44) u52 52),(R u62 Z2770 62),Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),Z2022,(R u57 Z3117 57),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4101,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),Z2356,Z3515⟩,⟨Z336,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 Z1896 101),(R Z2856 u120 120),(R Z3906 u100 100)⟩,⟨Z925,(R u57 Z2074 57),Z3245,Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1192 56),Z2390,Z3616⟩,⟨(R u65 Z437 65),Z1737,Z2623,Z3789⟩,⟨(R Z613 u108 108),(R u101 Z1938 101),(R u121 Z2936 121),Z3927⟩,⟨Z972,Z2148,Z3323,Z4008⟩⟩,⟨⟨⟨Z150,Z4141,Z150,Z150⟩,Z1322,Z2413,Z3654⟩,⟨Z495,Z1785,(R (R Z2696 u100 100) u120 120),Z3854⟩,⟨(R Z718 u94 94),(R u101 Z1985 101),Z3052,(R Z3948 u14 14)⟩,⟨Z1026,Z2211,Z3384,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4085,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u101 Z2320 101),Z3491⟩,⟨Z247,(R u85 Z1484 85),(R Z2484 u108 108),Z3718⟩,⟨(R u27 Z520 27),(R u37 Z1875 37),(R u56 Z2811 56),Z3883⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2028 56),(R u62 (R u30 Z3167 30) 62),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4105 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2368,Z3522⟩,⟨Z372,Z1712,(R Z2588 u122 122),Z3763⟩,⟨(R (R Z586 u16 16) u28 28),Z1905,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3910⟩,⟨Z932,(R u121 Z2093 121),Z3261,Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2395,Z3620⟩,⟨(R u65 Z449 65),Z1758,Z2639,Z3823⟩,⟨(R Z617 u108 108),Z1958,(R u121 Z2940 121),Z3931⟩,⟨Z989,(R (R Z2164 u108 108) u122 122),Z3328,Z4016⟩⟩,⟨⟨⟨Z157,Z4147,Z157,Z157⟩,(R Z1338 u122 122),Z2425,Z3661⟩,⟨Z499,Z1808,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨(R Z722 u94 94),(R u101 Z1995 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3952 u14 14)⟩,⟨Z1031,(R Z2219 u108 108),Z3418,(R (R Z4038 u26 26) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4043 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,(R u37 Z2278 37),Z3436⟩,⟨⟨Z162,Z4156,Z162,Z162⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2457 u16 16) u44 44),Z3680⟩,⟨Z504,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R (R Z749 u16 16) u31 31),(R u101 Z2000 101),(R Z3100 u122 122),(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u62 Z2332 62),Z3505⟩,⟨(R Z296 u69 69),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2511,Z3742⟩,⟨(R u27 Z529 27),(R u37 (R Z1888 u5 5) 37),Z2823,(R Z3896 u14 14)⟩,⟨Z899,Z2046,(R (R Z3232 u59 59) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4111 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2382,Z3575⟩,⟨Z404,Z1727,Z2594,Z3778⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1911 37),(R u57 Z2924 57),(R Z3918 u14 14)⟩,⟨(R u27 Z945 27),(R u121 Z2109 121),(R (R (R Z3314 u96 96) u120 120) u126 126),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2402,Z3642⟩,⟨(R (R Z480 u14 14) u26 26),Z1770,Z2645,Z3829⟩,⟨Z654,(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z3937⟩,⟨(R (R Z1013 u28 28) u52 52),Z2170,Z3337,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u37 Z2291 37),Z3447⟩,⟨⟨Z175,Z4166,Z175,Z175⟩,Z1434,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3707⟩,⟨Z512,(R (R Z1839 u44 44) u52 52),(R u62 (R u56 Z2764 56) 62),Z3876⟩,⟨Z821,(R u56 Z2017 56),Z3105,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u62 Z2343 62),Z3510⟩,⟨(R Z323 u5 5),(R u37 (R u1 Z1672 1) 37),Z2560,Z3756⟩,⟨Z547,(R u101 Z1892 101),Z2850,(R Z3901 u26 26)⟩,⟨Z920,Z2064,Z3239,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1189 56),Z2387,Z3613⟩,⟨(R u1 Z411 1),Z1732,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z599,(R u101 Z1934 101),(R u57 Z2928 57),Z3922⟩,⟨(R u27 Z956 27),(R (R Z2140 u44 44) u58 58),Z3319,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1282 u91 91),Z2408,Z3651⟩,⟨Z489,Z1774,Z2682,Z3833⟩,⟨Z701,(R u37 Z1973 37),(R u121 Z3036 121),(R Z3943 u14 14)⟩,⟨Z1018,(R (R Z2194 u44 44) u59 59),Z3351,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u101 Z2313 101),Z3467⟩,⟨Z184,(R (R Z1441 u91 91) u96 96),Z2477,Z3713⟩,⟨Z517,(R (R Z1843 u44 44) u52 52),Z2798,Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u56 Z2023 56),(R u121 Z3143 121),(R (R Z3969 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),Z2359,Z3517⟩,⟨(R (R Z352 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R Z2566 u58 58),Z3760⟩,⟨(R (R Z564 u79 79) u91 91),(R u101 Z1898 101),(R u56 Z2862 56),Z3907⟩,⟨Z927,(R u57 Z2076 57),Z3258,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),Z2391,Z3617⟩,⟨(R u65 Z440 65),Z1755,Z2626,Z3791⟩,⟨(R Z614 u108 108),(R u101 Z1939 101),(R u121 Z2937 121),(R Z3928 u100 100)⟩,⟨Z981,Z2150,Z3325,Z4011⟩⟩,⟨⟨⟨Z151,Z4142,Z151,Z151⟩,Z1328,Z2414,Z3656⟩,⟨Z496,Z1787,(R (R Z2698 u100 100) u120 120),Z3858⟩,⟨Z719,(R u101 Z1986 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3949 u14 14) u100 100)⟩,⟨Z1028,Z2214,Z3412,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u101 Z2322 101),Z3495⟩,⟨Z284,(R u85 Z1487 85),(R Z2486 u108 108),Z3719⟩,⟨Z521,(R u37 Z1878 37),(R u56 Z2812 56),Z3884⟩,⟨(R u85 (R u65 Z868 65) 85),Z2029,(R u62 (R u30 Z3168 30) 62),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4106 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2370,Z3524⟩,⟨Z400,Z1723,(R Z2589 u122 122),Z3764⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1906 37),(R (R u56 Z2883 56) u64 64),Z3911⟩,⟨Z936,(R u121 Z2096 121),Z3262,Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1214,Z2398,Z3632⟩,⟨(R u65 Z450 65),(R Z1759 u100 100),Z2641,Z3825⟩,⟨Z618,(R u37 Z1959 37),(R u121 Z2941 121),Z3932⟩,⟨Z990,(R (R Z2166 u108 108) u122 122),Z3329,(R Z4017 u26 26)⟩⟩,⟨⟨⟨Z158,Z4148,Z158,Z158⟩,(R (R Z1339 u94 94) u122 122),(R Z2432 u79 79),Z3663⟩,⟨Z500,Z1809,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨(R Z723 u94 94),(R u101 Z1996 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3953 u14 14)⟩,⟨Z1033,(R Z2220 u108 108),Z3420,(R Z4039 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u37 Z2281 37),Z3437⟩,⟨⟨Z164,Z4157,Z164,Z164⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3689⟩,⟨Z505,Z1819,(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨Z814,Z2009,(R (R Z3101 u108 108) u122 122),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u62 Z2335 62),Z3506⟩,⟨(R Z298 u69 69),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u121 Z2516 121),Z3752⟩,⟨(R u27 Z531 27),(R u101 Z1889 101),Z2824,(R Z3897 u79 79)⟩,⟨(R (R Z904 u22 22) u26 26),Z2052,(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z87,(R Z4113 u100 100),Z87,Z87⟩,(R u85 Z1171 85),Z2383,Z3577⟩,⟨Z405,Z1728,Z2613,Z3780⟩,⟨Z593,(R u37 Z1913 37),(R u57 Z2925 57),(R Z3919 u79 79)⟩,⟨Z946,Z2117,(R (R (R Z3316 u96 96) u120 120) u126 126),Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2403,Z3644⟩,⟨(R (R Z484 u14 14) u26 26),Z1771,Z2646,Z3830⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1970 37),(R u121 Z3026 121),Z3939⟩,⟨(R (R Z1014 u28 28) u52 52),Z2188,Z3339,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4079 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z2304 101),Z3449⟩,⟨Z178,Z1435,Z2464,Z3708⟩,⟨Z513,(R Z1840 u44 44),(R u56 Z2765 56),Z3877⟩,⟨(R (R Z824 u79 79) u96 96),(R u56 Z2019 56),(R u62 (R u57 Z3106 57) 62),(R (R Z3964 u26 26) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u62 Z2346 62),Z3512⟩,⟨Z332,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u52 52) u58 58),Z3757⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 Z1894 101),Z2851,Z3904⟩,⟨Z923,(R u57 Z2067 57),Z3240,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1190 32),Z2388,Z3614⟩,⟨(R u1 Z414 1),Z1734,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨Z603,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3923 u26 26)⟩,⟨Z959,(R (R Z2141 u44 44) u58 58),Z3321,Z4006⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,Z1316,Z2409,Z3652⟩,⟨Z491,Z1775,Z2688,Z3835⟩,⟨Z712,(R u37 Z1974 37),(R u121 Z3037 121),(R (R Z3944 u14 14) u26 26)⟩,⟨Z1019,(R (R Z2195 u44 44) u59 59),Z3352,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u101 Z2316 101),Z3488⟩,⟨(R Z190 u100 100),(R (R Z1442 u91 91) u96 96),(R Z2482 u108 108),Z3715⟩,⟨(R u27 Z518 27),(R (R Z1844 u44 44) u52 52),(R (R Z2803 u120 120) u126 126),Z3881⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 Z2025 56),(R u121 Z3144 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4103 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2362,Z3519⟩,⟨Z359,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3761⟩,⟨Z565,(R u101 Z1901 101),(R u56 Z2863 56),Z3908⟩,⟨Z929,(R u57 Z2080 57),Z3259,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2392,Z3618⟩,⟨(R u65 Z443 65),Z1756,Z2630,Z3792⟩,⟨(R Z615 u108 108),(R u101 Z1940 101),(R u121 Z2938 121),Z3929⟩,⟨(R Z983 u91 91),Z2152,Z3326,Z4012⟩⟩,⟨⟨⟨Z155,Z4143,Z155,Z155⟩,(R (R Z1336 u94 94) u122 122),Z2416,Z3658⟩,⟨Z497,Z1788,(R (R Z2699 u100 100) u120 120),Z3859⟩,⟨(R Z720 u94 94),(R u101 Z1987 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3950 u14 14)⟩,⟨Z1029,(R Z2217 u108 108),Z3415,(R Z4036 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2325,Z3496⟩,⟨Z287,(R u85 Z1488 85),(R Z2487 u108 108),Z3721⟩,⟨(R u27 Z522 27),(R u37 Z1879 37),(R u56 Z2813 56),Z3885⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2030 56),(R u62 (R u30 Z3178 30) 62),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4107 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2373,Z3525⟩,⟨Z401,Z1724,(R Z2591 u122 122),Z3774⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1907 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3913⟩,⟨(R u27 Z941 27),(R u121 Z2100 121),Z3263,Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,Z2399,Z3635⟩,⟨Z459,(R Z1760 u100 100),Z2642,Z3826⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),(R u37 Z1960 37),(R u121 Z2942 121),Z3933⟩,⟨Z992,(R (R Z2167 u108 108) u122 122),Z3331,Z4020⟩⟩,⟨⟨⟨Z159,Z4149,Z159,Z159⟩,(R (R Z1340 u94 94) u122 122),(R Z2434 u79 79),Z3665⟩,⟨Z501,Z1810,(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R (R Z745 u16 16) u31 31),(R u101 Z1997 101),Z3087,(R Z3954 u14 14)⟩,⟨Z1035,(R Z2221 u108 108),Z3432,(R Z4040 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4045 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1040,(R u37 Z2287 37),Z3439⟩,⟨⟨Z172,Z4160,Z172,Z172⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2459 u16 16) u64 64),Z3690⟩,⟨Z506,Z1822,(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨Z816,Z2011,(R (R Z3102 u108 108) u122 122),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2340,Z3508⟩,⟨Z305,Z1659,Z2537,Z3753⟩,⟨(R u27 Z532 27),(R u101 Z1890 101),Z2832,Z3899⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z2058 u100 100) u120 120),(R (R (R Z3234 u31 31) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1182,Z2385,Z3578⟩,⟨Z406,Z1729,(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z594,(R u101 Z1932 101),(R u57 Z2926 57),Z3920⟩,⟨(R u27 Z953 27),Z2135,Z3317,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1268 121),Z2404,Z3645⟩,⟨Z486,Z1772,Z2675,Z3831⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1971 37),(R u121 Z3027 121),(R (R Z3940 u14 14) u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3340,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),(R u101 Z2310 101),Z3460⟩,⟨Z179,Z1436,Z2471,Z3710⟩,⟨(R u27 Z515 27),(R Z1841 u52 52),(R u62 (R u56 Z2767 56) 62),Z3878⟩,⟨(R (R Z827 u79 79) u96 96),Z2020,(R u62 (R u57 Z3111 57) 62),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z61,Z4098,Z61,Z61⟩,(R u21 Z1132 21),(R Z2351 u14 14),Z3514⟩,⟨Z333,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨(R (R Z561 u79 79) u91 91),(R u101 Z1895 101),(R Z2855 u120 120),Z3905⟩,⟨Z924,(R u57 Z2070 57),Z3242,Z3989⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2389,Z3615⟩,⟨(R u65 Z434 65),Z1735,(R Z2620 u59 59),Z3787⟩,⟨Z612,(R u101 Z1937 101),(R u121 Z2935 121),Z3926⟩,⟨Z969,(R (R Z2143 u44 44) u58 58),Z3322,Z4007⟩⟩,⟨⟨⟨Z149,Z4140,Z149,Z149⟩,Z1317,Z2411,Z3653⟩,⟨Z492,Z1782,(R (R Z2694 u100 100) u120 120),Z3841⟩,⟨Z715,Z1983,(R u121 Z3039 121),(R Z3947 u14 14)⟩,⟨Z1020,(R Z2196 u59 59),Z3353,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u101 Z2317 101),Z3489⟩,⟨(R Z191 u100 100),(R (R Z1445 u91 91) u96 96),(R Z2483 u108 108),Z3716⟩,⟨Z519,(R u37 Z1873 37),Z2806,Z3882⟩,⟨(R u21 (R u1 Z849 1) 21),Z2026,(R Z3155 u126 126),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4104 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2366,Z3521⟩,⟨Z363,(R u101 (R u65 Z1704 65) 101),Z2583,Z3762⟩,⟨Z567,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3909⟩,⟨Z930,Z2086,Z3260,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z113,Z4124,Z113,Z113⟩,(R u56 Z1201 56),Z2394,Z3619⟩,⟨(R u65 Z446 65),Z1757,Z2636,Z3820⟩,⟨(R Z616 u108 108),(R u101 Z1941 101),(R u121 Z2939 121),Z3930⟩,⟨(R Z988 u91 91),Z2161,Z3327,Z4015⟩⟩,⟨⟨⟨Z156,Z4145,Z156,Z156⟩,(R (R Z1337 u94 94) u122 122),Z2420,Z3660⟩,⟨Z498,Z1791,Z2700,Z3860⟩,⟨(R Z721 u94 94),(R u101 Z1988 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3951 u14 14)⟩,⟨Z1030,(R Z2218 u108 108),Z3417,(R Z4037 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),Z2329,Z3500⟩,⟨Z288,(R u85 Z1490 85),Z2488,Z3722⟩,⟨(R u27 Z524 27),(R u37 Z1882 37),(R u56 Z2814 56),Z3886⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2031 56),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R Z2376 u126 126),Z3572⟩,⟨Z402,Z1725,(R Z2592 u122 122),Z3775⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1908 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3915⟩,⟨Z943,(R u121 Z2102 121),Z3296,Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1230 u96 96) u120 120),Z2400,Z3639⟩,⟨Z463,(R Z1761 u100 100),Z2643,Z3827⟩,⟨Z650,(R u37 Z1961 37),(R u121 Z2943 121),Z3934⟩,⟨(R Z1010 u28 28),(R Z2168 u122 122),Z3333,Z4021⟩⟩,⟨⟨⟨Z160,Z4151,Z160,Z160⟩,(R u27 Z1355 27),Z2435,Z3668⟩,⟨Z502,Z1811,(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R (R Z747 u16 16) u31 31),(R u101 Z1998 101),Z3096,(R Z3955 u14 14)⟩,⟨Z1036,Z2222,Z3433,(R Z4041 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
