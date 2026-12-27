import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2753601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913006716) (lf 57349) (lf 57349)) (lf 1417261) (lf 14027448465) (lf 1007699)) (node (lf 1216014783430647814) (lf 1482805) (lf 14967087323) (lf 69827176546366)) (node (lf 12684845197) (lf 12953575599) (lf 53332622934096) (lf 3244349)) (node (lf 8412490009117514285188) (lf 15638143185) (lf 15638257833) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 15772319828) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 6107619411) (lf 2056403)) (node (lf 6493974569610265067656) (lf 507954) (lf 139103322218715) (lf 17249050817)) (node (lf 14966841499) (lf 9445602264933595545760) (lf 59930162520101) (lf 3211591)) (node (lf 127005338427527) (lf 1794255) (lf 68726792429613) (lf 1572899))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 46734747664404) (lf 8523849851)) (node (lf 5704425491) (lf 16845873339) (lf 1826911) (lf 3162383)) (node (lf 15101075617) (lf 14295801989) (lf 9003074083391570215076) (lf 3342673)) (node (lf 97318121824421) (lf 15906480325) (lf 69826438094895) (lf 17046986878))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 9076798002144061571222) (lf 563017030879117372)) (node (lf 14429642887) (lf 106115557138605) (lf 15101321431) (lf 3260711)) (node (lf 55528088969221) (lf 14430036103) (lf 9076870068535266394278) (lf 3342691)) (node (lf 483373) (lf 14027448519) (lf 16040960209) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 15101206733) (lf 679987)) (node (lf 13892722831) (lf 32988906012692) (lf 1810525) (lf 9445881521099734106302)) (node (lf 14832607381) (lf 17114325167) (lf 9445746397716005191888) (lf 3211583)) (node (lf 3154452519) (lf 1044949476048404616) (lf 1908905) (lf 13087408144))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 14430150867) (lf 1728691)) (node (lf 7674638256168252850312) (lf 12886417588) (lf 16980353243) (lf 3162371)) (node (lf 855771900466610318) (lf 1614019) (lf 57731139018789) (lf 3342663)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 16980484325) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 139653278580836) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 9003002018649834406036) (lf 8523833403)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 69825498701911) (lf 3227925)) (node (lf 319523) (lf 8412670172895966150788) (lf 61029942616103) (lf 3342675)) (node (lf 101716705222821) (lf 15906480269) (lf 17114718439) (lf 116559507521576))) (node (node (lf 9731907717) (lf 12953460905) (lf 123709622509781) (lf 9445872513900345131228)) (node (lf 163848) (lf 139101174472877) (lf 140202699612375) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 9076870067985174806694) (lf 3178861)) (node (lf 876591) (lf 14966972615) (lf 15906709681) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 14027432081) (lf 2007267)) (node (lf 13892968591) (lf 6936804533563976614036) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 990895282853200020) (lf 141300197744817) (lf 9445746397715736690848) (lf 3326271)) (node (lf 56627600613383) (lf 647245) (lf 876643) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 14430134419) (lf 16980549813)) (node (lf 5570207763) (lf 4228358203) (lf 139103322218701) (lf 3252619)) (node (lf 999903581619536014) (lf 1613893) (lf 468429893160960036) (lf 3260747)) (node (lf 57727649128487) (lf 7315529805) (lf 16980484269) (lf 15301640227))) (node (node (node (lf 7305658333200028598407) (lf 139653412798566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1369121227842879504) (lf 1761367) (lf 17114816731)) (node (lf 14295408787) (lf 1423171021246464044) (lf 12913153249393756520526) (lf 3326241)) (node (lf 1368227) (lf 56630687883271) (lf 56631493189671) (lf 3342685)) (node (lf 128105521225897) (lf 6376005711) (lf 17114718383) (lf 126455112319016))) (node (node (lf 9731940485) (lf 434227) (lf 123159866687700) (lf 9335178535360133824700)) (node (lf 155037179789339) (lf 16980091061) (lf 14967038159) (lf 3178801)) (node (lf 99517145063557) (lf 15637995717) (lf 7047274537) (lf 3162479)) (node (lf 1417379) (lf 8781650092566125265038) (lf 17248886961) (lf 1597632)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 1728595) (lf 2023651)) (node (lf 2951623176328392572936) (lf 9002857884217955877012) (lf 12839366271999406669900) (lf 17249067233)) (node (lf 14966595739) (lf 141300197695665) (lf 13060772241828668530722) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 1925347) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 51132995624981) (lf 17114783975)) (node (lf 10403111059) (lf 4228341787) (lf 14832804045) (lf 3350935)) (node (lf 1319057) (lf 1459221259950268420) (lf 9003074085041039229124) (lf 3211601)) (node (lf 468400752277372964) (lf 14027432133) (lf 9298226494919463764140) (lf 1925283))) (node (node (node (lf 1140924421) (lf 17047576702) (lf 1140924421) (lf 1140924421)) (lf 12953460911) (lf 6308945990) (lf 68726792364093)) (node (lf 14295670933) (lf 139101174472891) (lf 140202833862875) (lf 3309861)) (node (lf 29140078370853) (lf 14430101703) (lf 468430992672604198) (lf 3318163)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 131407143362735) (lf 139649252048936))) (node (node (lf 13758472325) (lf 417811) (lf 8255152219) (lf 69827243663423)) (node (lf 14698111123) (lf 8523341871) (lf 53332690051153) (lf 3309873)) (node (lf 125906229502117) (lf 14564335813) (lf 15638257893) (lf 3342703)) (node (lf 1532079) (lf 1513262256791076940) (lf 1153052362329948336) (lf 15302393956))))) (node (node (node (node (node (lf 286725) (lf 17047224446) (lf 286725) (lf 286725)) (lf 3288703013) (lf 15101206735) (lf 1007667)) (node (lf 9731956871) (lf 33538661834789) (lf 16846135515) (lf 69827176415294)) (node (lf 10805747853) (lf 140200686117039) (lf 53332622934048) (lf 3277117)) (node (lf 8412526037914533249156) (lf 14564335753) (lf 1908965) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 5839151123) (lf 2056371)) (node (lf 7674566190327676371080) (lf 409638) (lf 15101305051) (lf 141304224555201)) (node (lf 12819030159) (lf 9445602264933595480224) (lf 55531981545509) (lf 3227975)) (node (lf 783718705347707014) (lf 1925327) (lf 59930162339885) (lf 1573027))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 50583239688212) (lf 8389615707)) (node (lf 46732801122323) (lf 12819325107) (lf 53332690034775) (lf 3211535)) (node (lf 12953329809) (lf 15369543813) (lf 9003074085041038983332) (lf 3162451)) (node (lf 92919941079177) (lf 13758931085) (lf 13503584176538450182190) (lf 98967321215016))) (node (node (lf 9731907719) (lf 12953460909) (lf 9076770979996205891734) (lf 68726725247036)) (node (lf 117657878806662) (lf 12953559221) (lf 140202833862863) (lf 3309863)) (node (lf 55528894341157) (lf 15503777927) (lf 8781695141208057757862) (lf 3211625)) (node (lf 876589) (lf 14966989007) (lf 16040960177) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 15302418532) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 1712333) (lf 67076786634802)) (node (lf 113811198713999) (lf 29140413874196) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 14832607373) (lf 1144019871287689390) (lf 8302034753247350751392) (lf 3244351)) (node (lf 56628003282983) (lf 1044953874094915720) (lf 1925227) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 14698586323) (lf 9224480056518695862450)) (node (lf 7674638256168252833928) (lf 12416614568) (lf 123709890928845) (lf 3187075)) (node (lf 999887088542466190) (lf 1630403) (lf 59930162274341) (lf 3162443)) (node (lf 22542605918217) (lf 1679437) (lf 15906676941) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 15435915366) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 9002984002601856041108) (lf 17114833147)) (node (lf 46732801122309) (lf 1548349) (lf 69825498701903) (lf 3293467)) (node (lf 417827) (lf 1630279) (lf 57731273252903) (lf 3178845)) (node (lf 128104984289445) (lf 8707854109071898083468) (lf 16040911055) (lf 117659019165736))) (node (node (lf 11342520453) (lf 11879653521) (lf 14564384981) (lf 9445872513900345131196)) (node (lf 262152) (lf 16980123837) (lf 14967070935) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 1908841) (lf 3195245)) (node (lf 876603) (lf 16040714439) (lf 17248919761) (lf 15772057652)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1843409) (lf 2007251)) (node (lf 927837190414786694) (lf 9002857885867424759972) (lf 68725987057749) (lf 17249067261)) (node (lf 990895282853200012) (lf 106115557171377) (lf 9445746396616225063072) (lf 3350935)) (node (lf 3154436103) (lf 745549) (lf 1007723) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 14698569875) (lf 16443547861)) (node (lf 369322658980069395) (lf 4094124083) (lf 15101305037) (lf 3260675)) (node (lf 1318945) (lf 55531042086981) (lf 486445941139210276) (lf 3293515)) (node (lf 26940786647049) (lf 6241755205) (lf 15906480301) (lf 15302156388))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 51682885648454) (lf 17114816699)) (node (lf 117110136283283) (lf 1423205656064114732) (lf 12913288357932669026382) (lf 3178789)) (node (lf 1466531) (lf 1468220762757849094) (lf 61029808136231) (lf 3162463)) (node (lf 128105521160329) (lf 7449747535) (lf 16040714415) (lf 11275165736))) (node (node (lf 11611021453) (lf 3959857203) (lf 1794139) (lf 9445872510601273245884)) (node (lf 1269907) (lf 16980091053) (lf 17114587351) (lf 3211569)) (node (lf 125906229469349) (lf 14564335815) (lf 7047258153) (lf 3211631)) (node (lf 1532077) (lf 1712209) (lf 1153052362330144976) (lf 14228652116)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 5839167571) (lf 2023635)) (node (lf 2951695233922430500872) (lf 9002857885867424645268) (lf 12839492374438441861196) (lf 17249067201)) (node (lf 10805764239) (lf 141300197630113) (lf 15504023779) (lf 3260741)) (node (lf 96218610196615) (lf 1679555) (lf 2056427) (lf 139647641436176))) (node (node (node (lf 2617368583) (lf 15772418144) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 51132995510293) (lf 17114783959)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 16980353237) (lf 3178761)) (node (lf 1581217) (lf 14295867589) (lf 9003074085041039229092) (lf 3244369)) (node (lf 468396903785332744) (lf 14832771277) (lf 1957999) (lf 16912449571))) (node (node (node (lf 2751537157) (lf 139654889193596) (lf 2751537157) (lf 2751537157)) (lf 11879702673) (lf 122610110882003) (lf 68727664902236)) (node (lf 117110136283269) (lf 12685107381) (lf 15101321435) (lf 3326245)) (node (lf 55528357437477) (lf 15503843527) (lf 495453140528185382) (lf 3342687)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 140203773255855) (lf 12886376500))) (node (node (lf 13758734477) (lf 12550840499) (lf 6376087635) (lf 69827243532351)) (node (lf 12550627475) (lf 1432213954964701230) (lf 53332690051105) (lf 3326257)) (node (lf 125906229436549) (lf 14027366537) (lf 128108608659625) (lf 3252619)) (node (lf 1925295) (lf 1513254010252525584) (lf 1153052362061512880) (lf 15436611686))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (lf 4094042157) (lf 123709085573265) (lf 811091)) (node (lf 96216999387271) (lf 33538661720085) (lf 14832853147) (lf 69826371108926)) (node (lf 12684796045) (lf 17114341567) (lf 53332622835744) (lf 3309885)) (node (lf 8412526040113556504708) (lf 1044953874766020804) (lf 15638241449) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 139652204838996) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 6107586579) (lf 1859795)) (node (lf 7674638247921714299016) (lf 507942) (lf 139103053766869) (lf 17248821441)) (node (lf 14966513807) (lf 9445602264933327044768) (lf 59930430971973) (lf 3260743)) (node (lf 1035923583015338118) (lf 1794243) (lf 13429720636300764741676) (lf 1597603))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 9003002018649834406084) (lf 8389615675)) (node (lf 3556941829) (lf 12819325083) (lf 69825498701915) (lf 3326223)) (node (lf 15101075617) (lf 117111747289221) (lf 1892455) (lf 3227987)) (node (lf 101716705222823) (lf 15906611405) (lf 13503516619794991923246) (lf 12886278184))) (node (node (lf 11342520455) (lf 11879686289) (lf 9076798002144061472918) (lf 141304224719069)) (node (lf 2214764553) (lf 139101174472885) (lf 15101321423) (lf 3162411)) (node (lf 55528894275589) (lf 127008023109831) (lf 9076843046387410583718) (lf 3228009)) (node (lf 385059) (lf 16040730831) (lf 17248919785) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 4094009357) (lf 14027432081) (lf 2023669)) (node (lf 11745222791) (lf 32988905898004) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 846764701211852940) (lf 106115691421873) (lf 9445746397716005191840) (lf 3277119)) (node (lf 2751782919) (lf 1044953874766020744) (lf 893035) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 14295916691) (lf 16980549861)) (node (lf 1812111379) (lf 12886417576) (lf 139103322218709) (lf 3195139)) (node (lf 999903581619568790) (lf 1728707) (lf 486445941139456068) (lf 3195211)) (node (lf 57727112241189) (lf 5436448837) (lf 15906676909) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 15772467302) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 9003002017000365523092) (lf 16980599003)) (node (lf 10182981059645083369476) (lf 68723570860085) (lf 69825364451415) (lf 3326235)) (node (lf 811043) (lf 56630687948871) (lf 61029808365639) (lf 3244381)) (node (lf 101716168319113) (lf 1695823) (lf 16040911023) (lf 123156577386536))) (node (node (lf 11342585993) (lf 12953460881) (lf 15101272279) (lf 9445872513900345000124)) (node (lf 2147647496) (lf 12685058221) (lf 17114587355) (lf 3309867)) (node (lf 99517413531813) (lf 14027382981) (lf 7047274597) (lf 3309933)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 15906513073) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 15101206673) (lf 2007219)) (node (lf 1187857) (lf 9002857885867424759956) (lf 68725987057741) (lf 141304359002337)) (node (lf 990895282450497676) (lf 141300197728441) (lf 1859683) (lf 3178821)) (node (lf 6912598055) (lf 745551) (lf 1941739) (lf 9664552976))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 4058562945784431820814) (lf 1744981) (lf 16443547829)) (node (lf 10134659219) (lf 8254890043) (lf 16980386013) (lf 3293443)) (node (lf 6509830161) (lf 55531042021381) (lf 128108474179749) (lf 3342667)) (node (lf 57727649128485) (lf 7315497029) (lf 139104127590605) (lf 15436374118))) (node (node (node (lf 1140924423) (lf 16913358972) (lf 1140924423) (lf 1140924423)) (lf 11879702697) (lf 6308946002) (lf 16846119099)) (node (lf 12147925125) (lf 106115557187765) (lf 12913288357382577635406) (lf 3227941)) (node (lf 1859747) (lf 1468229558850871302) (lf 495453140528414790) (lf 3211615)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 140203773452495) (lf 15771959336))) (node (node (lf 13758505101) (lf 3557187603) (lf 6376104027) (lf 2089087)) (node (lf 1532059) (lf 1564735) (lf 17114587343) (lf 3244337)) (node (lf 125905424130181) (lf 15638077639) (lf 1621353597059760168) (lf 3244399)) (node (lf 1925293) (lf 53331750412305) (lf 1153052362330144944) (lf 14362869846)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 6107603027) (lf 2023603)) (node (lf 114908697043081) (lf 4228276263) (lf 12839492372788973043788) (lf 141304358772929)) (node (lf 12819062935) (lf 7121298999747529801888) (lf 1876069) (lf 3293509)) (node (lf 127005338443943) (lf 1925325) (lf 1941613) (lf 11275624488))) (node (node (node (lf 4764852231) (lf 138553498501216) (lf 4764852231) (lf 4764852231)) (lf 16040468655) (lf 50583239802948) (lf 16577781975)) (node (lf 1220629) (lf 12819341499) (lf 16980353229) (lf 3178765)) (node (lf 1843361) (lf 15369609413) (lf 8707908163813707907236) (lf 3260753)) (node (lf 468400752277372936) (lf 15906513101) (lf 69826438291535) (lf 16912769148))) (node (node (lf 2751602697) (lf 106114751766697) (lf 9076798002144061571270) (lf 68727664902204)) (node (lf 954862087049461892) (lf 139100906021045) (lf 123710025162959) (lf 3211559)) (node (lf 29139809902597) (lf 13893165191) (lf 128108608413863) (lf 3228003)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 9372022478413690945710) (lf 13087703092))) (node (node (lf 918828891648401540) (lf 12148170899) (lf 8255168603) (lf 69826438225983)) (node (lf 14698373275) (lf 12953575611) (lf 53332689952801) (lf 3178813)) (node (lf 6641602578041397330052) (lf 15638143173) (lf 1908967) (lf 3187075)) (node (lf 1532067) (lf 15101206735) (lf 1153051262549885104) (lf 1572971))))) (node (node (node (node (node (lf 1161947396767268868) (lf 14362894422) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 7315267629) (lf 14027448465) (lf 811059)) (node (lf 11745239183) (lf 32988906012708) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 14832279693) (lf 17114325179) (lf 53332488618016) (lf 3326269)) (node (lf 1368103) (lf 972891882010476680) (lf 15638241449) (lf 12886081552))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 12470404365078758055954) (lf 1859763)) (node (lf 7674638256168252850316) (lf 106115288703145) (lf 14832853205) (lf 1157564759124213952)) (node (lf 14966841487) (lf 9445602263833815416992) (lf 59930430971941) (lf 3293511)) (node (lf 1384489) (lf 1925339) (lf 13429788191944845393964) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 138553766936676) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 8117540287063797563540) (lf 8523833435)) (node (lf 5704425477) (lf 16845889723) (lf 53332690001999) (lf 3178773)) (node (lf 303139) (lf 125908377182341) (lf 61029942616135) (lf 3277139)) (node (lf 128104984289447) (lf 14832738445) (lf 13503584176538449985582) (lf 13087604776))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 9076798001593970114710) (lf 139104664527069)) (node (lf 262164) (lf 12953559213) (lf 17114603743) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 9076870068535266164902) (lf 3342697)) (node (lf 483375) (lf 14027448463) (lf 15906709713) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 15101206733) (lf 2056437)) (node (lf 13892706439) (lf 99517816152213) (lf 68725718605909) (lf 9445881518900173848766)) (node (lf 990879889287708812) (lf 106115691389105) (lf 9445746397716005126304) (lf 3309887)) (node (lf 6912548903) (lf 1044953874766004360) (lf 909419) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 14698602707) (lf 16980549845)) (node (lf 3422724115) (lf 1531963) (lf 15101305045) (lf 3227907)) (node (lf 999903581619568782) (lf 1859779) (lf 486445941139456036) (lf 3244363)) (node (lf 26940786663433) (lf 6241787981) (lf 16980484301) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 1369121227842879528) (lf 9003002018649834291348) (lf 16980598971)) (node (lf 12147925139) (lf 68723570810925) (lf 69825364418639) (lf 3293473)) (node (lf 1351843) (lf 47834057990151) (lf 61029808365607) (lf 3277149)) (node (lf 128105521160357) (lf 5436465223) (lf 17114718415) (lf 125355600674856))) (node (node (lf 1207006484530044932) (lf 1466419) (lf 15101272277) (lf 9445872513899808129212)) (node (lf 155035032051730) (lf 139100905971885) (lf 140202699579599) (lf 3326251)) (node (lf 125905692598437) (lf 14564253893) (lf 57731273498665) (lf 3342701)) (node (lf 1433773) (lf 16040845519) (lf 17248886993) (lf 139650057355316)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 1712273) (lf 2056439)) (node (lf 1771031555610981269512) (lf 9002839869819446395028) (lf 68725718556749) (lf 141304359002305)) (node (lf 990895282853150860) (lf 141300197728433) (lf 6913040483) (lf 3195205)) (node (lf 6912532487) (lf 1486246157188972620) (lf 1958123) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 51132995625029) (lf 16443416757)) (node (lf 10403094675) (lf 4228341811) (lf 139103053717709) (lf 3326211)) (node (lf 158336117121040) (lf 1459212463857246212) (lf 130307497435301) (lf 3178833)) (node (lf 216195324652584968) (lf 7315628109) (lf 139104127590573) (lf 1335403))) (node (node (node (lf 2751537159) (lf 17046683755) (lf 2751537159) (lf 2751537159)) (lf 106114751783057) (lf 5839142982) (lf 2072701)) (node (lf 14295408773) (lf 12953559227) (lf 123710025195735) (lf 3260709)) (node (lf 1351717) (lf 1468229559387742214) (lf 495453140528414758) (lf 3293535)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 11610988677) (lf 483379) (lf 6241869907) (lf 69827243663455)) (node (lf 1794203) (lf 8523341883) (lf 1843297) (lf 3260721)) (node (lf 99517413499013) (lf 14564253833) (lf 15638257893) (lf 3285391)) (node (lf 1433763) (lf 53331750395921) (lf 1071986469257216176) (lf 15033958496)))) (node (node (node (node (lf 1409392645) (lf 14227955796) (lf 1409392645) (lf 1409392645)) (lf 15906218125) (lf 5704933395) (lf 2056419)) (node (lf 114910844559501) (lf 4161159206) (lf 123709890978005) (lf 17249050849)) (node (lf 12819062927) (lf 9445602264933595545776) (lf 59930162520133) (lf 3342661)) (node (lf 127004935774343) (lf 1695939) (lf 68726792429645) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 50583239802900) (lf 2056315)) (node (lf 3556941843) (lf 12685107379) (lf 9298167940976811344076) (lf 3260685)) (node (lf 12953329809) (lf 15369674949) (lf 9003056068993060733092) (lf 3293521)) (node (lf 468400752277356552) (lf 14832738501) (lf 69826438291503) (lf 17046683683))) (node (node (lf 9740061023700435124228) (lf 11879686313) (lf 8191327264458147414166) (lf 68727664771132)) (node (lf 14429642899) (lf 16980091067) (lf 140202833862871) (lf 3227943)) (node (lf 55528894308389) (lf 15503909063) (lf 9076870068535266394310) (lf 3309923)) (node (lf 385069) (lf 4058707078566841466894) (lf 17248936173) (lf 116560312827956))) (node (node (lf 1215997189231337478) (lf 12550824083) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 10403094669) (lf 140200686117051) (lf 53332555735073) (lf 3195197)) (node (lf 8412526040113757855906) (lf 14564237449) (lf 15638257833) (lf 3219847)) (node (lf 1053944579064430754) (lf 1712335) (lf 1007715) (lf 1925312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6a42ec0c901cd 0xbb4148c2910c2a 0xa4242fc0d502ee 0x1a0a430c0d502e2) (w 0x106c22a48638c82 0x196c300843c90cb 0xbfc18181fe90cf 0xc0e300868285ff)) (q (w 0x1394098804d07e1 0xd22434c239047a 0x19ba435c6350c6e 0xa22337c6730c1e) (w 0x21b613886738192 0x21be31d84ef08b9 0x1564438c6070545 0x14f4308854290e7))) (q (q (w 0xbe40c4829e8a7b 0x1b4c374816903da 0x1aa435786ab0d62 0x189c2b04543800e) (w 0x188434348758c3a 0x180c15048778c36 0x139426d83a890f3 0x21f6304845490f7)) (q (w 0x111e2278613088d 0xa82227c6210891 0x192c334487f84e2 0x106c21f48818c5e) (w 0x2216320865e9107 0x73614c81cd0529 0x221e07980cf0219 0x117e22f861b08c9)))) (q (q (q (w 0x36c232c3410895 0x1b863bb86e09113 0x222e3f685a90fc9 0x223641e81411001) (w 0x223e17e830103fd 0x19b2448c5170aa9 0x114a449c64b0d2e 0x1dfc39648958836)) (q (w 0xb943188892912f 0x226e1b080509133 0x22763e285870ff1 0x159244fc5a90a71) (w 0xd7c23148a186be 0x2296320867e9147 0x19fa453c2710515 0x22ae22988a98c02))) (q (q (w 0x1a02456c33b0889 0x192c33548af8c82 0x22ce1b0845e9163 0xa5245ac56d1069) (w 0x9740ff48b78c3a 0x8c4116829e9173 0x8c619d8446845b 0x19ba45dc269064d)) (q (w 0x18bc3ef48bd8b52 0x1d6439948bf8c62 0x23060f683970dda 0xf661ec83dd1155) (w 0x5a1eec269063d 0x5b414848ab86c2 0x23162e885f49187 0x1bbe0f686b90ddd))))) (q (q (q (q (w 0xc7a463c41b0881 0x2326172816d05fe 0x19b2465c6070a61 0x7fa466c2f10c62) (w 0x18bc22448cf8c9e 0x130428248d18976 0x235610881fe91a7 0x235e25e85af0cdd)) (q (w 0x111a46cc36108c5 0x236e19d84b901a2 0x12ec46ec64b1199 0xa64314844c91bf) (w 0x238631b8173067e 0x14c2455c32b1155 0x167433748e38a2e 0x239e323868291cb))) (q (q (w 0x7b2474c6090881 0x12d446646ed8dda 0x23b61f585dc91d7 0x3e621980f9090d) (w 0x17f2477c2690649 0x76a478c5b104be 0x8c2479c58904d2 0x14c1c748f58972)) (q (w 0xcfc29f48f787e6 0x23ee32a862a91f3 0x23f61cb88970ee5 0x192c34348ff8b8a) (w 0x240e3bd86ae9203 0x7fa482c0070dd2 0x1224226490785de 0x241e16e89069213)))) (q (q (q (w 0xe5c00389030e5d 0x242e2ce865c9207 0x1cba486c271050d 0x17fc297490f8ef6) (w 0x3dc25484869223 0x2456138829e9227 0xb7e16f82f303fd 0x4c409582c50615)) (q (w 0xbce35c86b6858b 0x1ade21e86050a59 0x3ba35cc0b901c5 0x190432d40ad815a) (w 0x24661658322922f 0x17d41f085b30751 0x17ca48dc32b0bf6 0x16e448ec5fb042a))) (q (q (w 0x7140d1491f8be6 0x194c0ff4921846e 0xc94173888e9247 0x141a492c13b064e) (w 0x167432d492787e6 0x24ae300843e9253 0x1a496c13b0641 0xc7a357c6b10d5e)) (q (w 0x10fa358c23f046e 0xc8a497c28b0c12 0x16e2498c23f046e 0x24ce2fa85fb077a) (w 0x23ea49ac05d01d5 0xed432d48fb885e 0x24e605e8442926f 0x44a49dc19d03fd)))))) (q (q (q (q (q (w 0x324453493d81ea 0x241648281ec927f 0x7b24a0c6030511 0x181c14f46e98dd2) (w 0x251617a86909287 0x251e21f86010cb5 0xe5a4a4c5ff0a59 0xb540ff472f8e5e)) (q (w 0xbb416d81fe9297 0x197a4a7c7ff129b 0x254e21e89518c02 0x13b44aac0f7090d) (w 0x85c14a49578ca2 0x256e064828a92b3 0x14ea4aec26f0531 0x1aa400345b78b6e))) (q (q (w 0x3cc09646a98d56 0x257e26488948d57 0x1a42491c59b1245 0x258e328896189da) (w 0x1e324b2c4c10a05 0x2f4073496780ba 0x25ae325868892d3 0xa92490c1511241)) (q (w 0x9c4151496d85ea 0x25c630482a292df 0xd1c29f497388ae 0x25de09d811692eb) (w 0xc724bcc0c501d9 0x3cc088497b8276 0x25fe03980a692fb 0x111a4c0c6030cbd)))) (q (q (q (w 0x2f42264347868e 0x13243ec49838512 0x1ae409849858f96 0xc1c34846b9825e) (w 0x262607b8110930f 0x10fa4c5c0b70255 0x225c3aa498d817a 0x263e26a8897872e)) (q (w 0x24a4c3c653130d 0xb844a549918482 0x264e270850a9297 0x14ba4cac331088d) (w 0x266614589978c0e 0xef62fd83bd0be9 0x15524cdc45d0fc1 0xbfa4cec4570c0a))) (q (q (w 0x267e190832704c2 0x11724d0c0870151 0x135c22e49a389ba 0xb9c0ff49a5885e) (w 0x139c34549a785ae 0x26ae19885409353 0x1c5a4d6c5170aad 0x26be39c87178efe)) (q (w 0x7cc13d81810525 0x16f42df88c09363 0x26d630285589367 0x144a4dbc2590649) (w 0x26ee25889b98812 0x21ee3ee87eb10f5 0xc841938263111d 0x26fe2708510937b))))) (q (q (q (q (w 0x115a4e0c5bb0aa9 0x12d433649b5936a 0x271607a82c89387 0x157a4e3c9290441) (w 0x3d408849c98b76 0x8fc02581a29397 0x273e2d4866a939b 0x23524e8c6a311d5)) (q (w 0x1142b248d58472 0xa6c13d88d493a7 0xa4a14dc327052a 0xa5a46ac6110c4e) (w 0x17ea4eac6110c4e 0x1a4ebc5830826 0x18e42b042f385e6 0x276e26f845e93b3))) (q (q (w 0x15dc4eec63d0ac9 0x20c05449df8a36 0x278e2ce85f893c3 0xa5a4f2c4891105) (w 0x16ec348495992b2 0xb408b49e785ea 0x27ae28b855893d3 0x1a224f6c08907e1)) (q (w 0x11c05049ef9246 0x12b422449f18086 0x27d611e892293e7 0x27de17482d903fd) (w 0x157a4e4c34b1391 0x174449149f98a36 0x1a2a4fdc68f0d16 0x180c31f82a105ea)))) (q (q (q (w 0xe5c487871893fb 0x98c193490f8672 0x187c2a049ff85c2 0xc1c3454a018cd2) (w 0x19aa501c92303fe 0xa5414d86230b2a 0x1a3a14dc2e50642 0x602346c68d0c2e)) (q (w 0x2642347c02d0432 0x5444e64991808e 0x1a3e0a7868e939b 0xdaa2eec5970bb9) (w 0xca41a4436b8656 0x21ae194886a8693 0x6920d1c1510345 0x16542dc41a582a2))) (q (q (w 0x6060a781808b73 0x60a0bec14f02f9 0x53c0c24183829e 0x5fe0a7817e830b) (w 0x169a476c59711d9 0x16342d245a78b1a 0x6660a481988b4b 0x171a0b3c14702cd)) (q (w 0x163c2e145c78b1e 0x17162c785c48b87 0x5a228cc5910a31 0x51c0b54169828e) (w 0x253e3d1894e82d7 0x16da47cc63311f1 0x18cc4ba45b78c5a 0x28063168a0092eb))))))) (q (q (q (q (q (q (w 0x26c248dc1f51235 0x133c1ec49b183fa 0x26ce2c789b287b3 0x232211dc23b10d1) (w 0x51c2a14869829e 0x1ad635a80068a87 0x1a356c6ad000d 0x1b940f640078d66)) (q (w 0x1b9637381ec8d67 0xe5a0f6c6eb03d9 0x1cb41cb46e78e56 0x1cae39883968dd7) (w 0xe5a396c733072d 0x1d1421343978e6a 0x1cce3a384268e63 0x109a39ac749084d))) (q (q (w 0x1d7428c44278e86 0x1d163b085188e87 0x1b0228cc75f0a31 0x1df43a946c18efa) (w 0x1d263be87708e8f 0x1b9a359c77d0d65 0x1df421346e78efa 0x1bfe3bf86fe884f)) (q (w 0x1ab23a9c77f0ed5 0x1dfc37246ad8efe 0x1bae3bf86ea8dcb 0x1b52364c77b0d91) (w 0x1dec36f46d58ef6 0x1c663bd87188dbf 0x1d92391c77b0e45 0x1dec398475d8ef6)))) (q (q (q (w 0x1d0e3bd87428e63 0x1c6a36bc7770dad 0x1ddc35f471b8eee 0x1bde3bb86f68d7f) (w 0x1cf2392c7770e49 0x1ddc003473d8eee 0x7b63bb81ec800f 0x1b2a395c7770e55)) (q (w 0x1d6436746cb8eb2 0x1c763ac871c8d9f 0x1cfa393c7590e4d 0x1d643ab473f8eb2) (w 0x1ad63ac86b48eaf 0x1c42396c7590e59 0x1c4c36247118e26 0x1b6e38986da8d8b))) (q (q (w 0x1c1a366c7130d99 0x1c4c36847078e26 0x1bee38986fa8da3 0x5a389c811002d) (w 0xcb400b439f873e 0xca61948016865b 0x5a3acc80f002d 0xcbc00b432b8656)) (q (w 0xe6e1cd8016865f 0x5a1d2c3a5002d 0x202c00b475f8f8e 0x1d9640280168ec3) (w 0x5a3b5c7f1002d 0x205400b47719026 0x1dee40380168eef 0x5a3bec80d002d))))) (q (q (q (q (w 0x1f7400b477f9012 0x5e3c480168f8f 0xea200ac0150751 0x341d447898f4a) (w 0x4600883a8801b 0x1c4a1d4c7b90f11 0x1edc3ac47138f72 0xcbe0aa832e8eb3)) (q (w 0x14623a2c14d0e89 0x5343a14519829a 0x1d7e3ce875e8e87 0x1d923b0c7b30ec1) (w 0x1e8c3b547658f52 0x1dc63de87708ed7 0x1dea3bbc7c10eed 0x1ed43be477b8f5a))) (q (q (w 0x1dfe3d7877e8efb 0x5a3c4c79f0f8d 0xa9c43440178f02 0x1ee60af89988f4b) (w 0xa1a3e3c15f0a65 0xcb23eec15f1196 0x1124223842d0682 0xe3a3f8c62f095a)) (q (w 0x20162098583067e 0x201e2d5840f0be5 0x1422404c2710511 0x1740df480b8806) (w 0x1a3410989f4901b 0xc1419283210d16 0xa1a407c63b09e6 0xcc4226481182be)))) (q (q (q (w 0x20562dd86809027 0x112a434c26f0541 0xbc14948c988d6 0x26664d8827b1197) (w 0x45a4d8c715066d 0x17fc32d49f58d1e 0x10744814a058a5e 0x265c1504903883e)) (q (w 0x23a64748288940f 0x19bc3368215119d 0x25064a0865e919f 0xa52504c64b0d15) (w 0x7fa4ccc27b1332 0x2aa505c26104ae 0x55c34781bf00a6 0x13144734a0d834e))) (q (q (w 0x283e067876491cf 0x284607481af0549 0x2712509c18f1359 0x285e3278a1584f6) (w 0x241250cc3231416 0x51c0dc4a1b84ee 0x3044824a1d8292 0x3a40ad8161031a)) (q (w 0x244a482c1bf037a 0x244e32684eb085e 0x287e21880df0175 0x288606780f304fa) (w 0x1e42511c0ff13e1 0x21e43414a25827e 0xa62514c4fd144f 0x110a434c0bd10d2)))))) (q (q (q (q (q (w 0x21a40744a2b876a 0x21a631881bf02ae 0xbca516c0c101cd 0x3ac517c05b00ae) (w 0x9dc1504a31945a 0x6f40ad81890dde 0x9e41504a33837e 0x28d45178a32946b)) (q (w 0x28ce09980e6945f 0x140a51bc48b0879 0x282251cc48b098a 0x282251dc63b09e6) (w 0x18241504a3d8c76 0x2906327866c947f 0x28f2521c0830261 0x1a5c2798a45860a))) (q (q (w 0x29262358448948f 0x18c425d8a4b81b2 0x3841944a4d8852 0x293e30e827d08c2) (w 0xa6450682110301 0xd0428184c1149e 0x69c224844b0912 0xcda527c46b0852)) (q (w 0x2946296852f02c2 0x1562529c1390f0d 0xc143464a55831e 0x112252bc5bb0982) (w 0xf143364a5981b2 0x29761ac886e94b7 0x1daa52fc4b71159 0x29860068011002a)))) (q (q (q (w 0xa7a531c0710155 0x52c1514a658c06 0x63415141498292 0x31c0c68a1a8297) (w 0x28d450882a50542 0x3400887769423 0x1a40554a6790b2 0x18c4f04a6980e2)) (q (w 0x29ae244843e93c3 0x1a5c536c3050645 0x10de21b860a94df 0x51c0a6852f0f61) (w 0x294e09d8a5294e3 0xa8c13c80cd01d1 0x1b2636481bb02c2 0x29ce214846b08c1))) (q (q (w 0x22ca484c0bd1211 0x197442948b381c2 0xb4253ac58d0b26 0x29e63598a778dfa) (w 0x3043574a7b856a 0x10fc374818d018e 0x180c30086450546 0x197c1588a7894fb)) (q (w 0x1dc253eca1114fa 0x1b243744a7f8106 0x191429781b30352 0x7b43864a818bfe) (w 0x29ea541c2b105f6 0x29ee331865b0b26 0x2a1621486371495 0x263a543c5930cb5))))) (q (q (q (q (w 0x2a26442865f0c86 0xcda46cc0e111b1 0x2a2e0df853300b6 0x117a546c2770c15) (w 0x3841b0801109e2 0x12e41a08761151f 0x11ac224844b094e 0x36451088450852)) (q (w 0x191432f4a918c6e 0x2a5631d86909527 0x1b92444c6371111 0x94450886f305ee) (w 0x1a02508c2070b1a 0x284454bc2270452 0x1a843354a99826a 0x2a6417886310c7e))) (q (q (w 0x1a1254cc1490b3a 0x27c254dc2270452 0x20c070889b00e6 0x28643bb888f00c6) (w 0x1e6c350841714d2 0x288417887c110b2 0x2a7634b88b093e3 0x16741248a9913e2)) (q (w 0xbc409a81330c62 0x28844f0876a9533 0x2a7e3c3841714d2 0x4d409982491532) (w 0x2a8631f88149533 0x1db439f893507f5 0x140c1d883d10b4e 0x27843b84aa38a0e)))) (q (q (q (w 0x1e64510841714d2 0x4cc09a8a99154b 0x2a6612482071546 0x223c1d4835913d9) (w 0x17e42ca85af0b62 0x1172551c4170d42 0x185c31083750702 0x16c433585f90bea)) (q (w 0x2a8c3cb8781111e 0xbd443c86810b76 0x18c448986a10646 0xc8a1bac2f10266) (w 0x140451482f50d42 0x4d409983750982 0x29bc4f8437585e2 0x4cc1ba838185e2))) (q (q (w 0x4d40998a9f026a 0x27c62dd85f886eb 0x28a61fd8a310e81 0x1a02537ca31072d) (w 0xbfc51e4a9f8b1e 0x28a2553ca9d0b62 0x2aa61e88333126a 0x3aa555c2ad0521)) (q (w 0x29c45544aad80ae 0x141c2818a990d6e 0x2a92554c24906ea 0x29ba552c133026a) (w 0x29b2537c8531472 0x216c557c69b0276 0x20041e882e314de 0x2aa455285070a06)))))))) (q (q (q (q (q (q (q (w 0x2a6453886b70666 0x1d4c3794a6f8492 0xec4538c2510b4e 0x1da42d34a99840e) (w 0x81c1d88aa98dce 0x16345544ab18b1a 0xbd45508aa29553 0x2934191866b0f16)) (q (w 0xb9431889130d42 0x2a8609a81330702 0x293419187a9111d 0x165417286a10b62) (w 0x2ace44783229547 0x2a860998aa31541 0x25fa551ca4d0fe5 0x1ea4410888f024e))) (q (q (w 0x1a8452683230f16 0x130428083f305ca 0x4d40998aa31542 0x81c5544127954a) (w 0x8945328a969543 0x1a6c5364a65844e 0x94435986f09547 0x2ade0118532956b)) (q (w 0x49e5378249024d 0x2ae61fd86e70e6d 0x6a455a82f7053d 0x14b429986070406) (w 0x117255dcab9075a 0x169a55ec63d06be 0xbcc38f45a7840e 0x33255fc023066e)))) (q (q (q (w 0x2402066c6a90d8e 0x6bc15146c78d26 0x2b0e3038ac181d6 0x1c5c3a985a714a2) (w 0x14b22d3c3fb0e72 0x169c1d683b11586 0x141c537893507a2 0x2572093c1270a06)) (q (w 0x164429745a782ae 0x25763498a3c8ea7 0x5442cb8243120d 0x172450987fa94df) (w 0x1a4c31d89010b76 0x24d455d4ac59006 0x2aee53284c507a2 0x167c12886fb072d))) (q (q (w 0x196c54b82050b1a 0x190444284c50996 0x89c11282a48df7 0x81c53eca7d158f) (w 0x21e41138a7a9593 0x2b2e331865b040a 0x524565858d1591 0xacc3054ac98502)) (q (w 0x2ad415982a09597 0xa7a566c2071506 0x180c54081a9044e 0x198c32d8a05040a) (w 0x1914566865e9503 0x2b1c566c207156a 0x2a1a540c1491502 0x1bec5404a878b1a))))) (q (q (q (q (w 0x2a1c14081351592 0x2b2649a86fa9503 0x1cfc32d859f07f5 0x94455a86f90c8a) (w 0x2b461e88acf950e 0x1684569c2050cc5 0x1c0c39e83fa95ab 0x2a1c39eca8905a2)) (q (w 0x1ada544c50707a2 0x2a2256bc59f0666 0x141c56a8ad103ce 0x1cfc1fd4a8995ae) (w 0x2a240f282510df2 0x2b5c28383d115aa 0x2b54567473f926a 0xb42544c50707a2))) (q (q (w 0xa0439e4acf8dfe 0x2a8a39ec3d1150e 0x1cf42834ad1827e 0xeb44a4865a8e7b) (w 0x79c39e49498b3e 0x141c4a48ad51512 0x1c7437c41e79502 0x7942988251066e)) (q (w 0x79c0018147029a 0x2a04283894915aa 0x7964d783fa8007 0xa0f3caaf1049) (w 0xa04540873f126a 0x52455a4003824e 0x218c54d82b10df3 0x13cc401473d910a)))) (q (q (q (w 0x2a1c5668a7a8e7f 0x52409a8ac715aa 0xc28181350e7a 0xa040938a8715aa) (w 0x2ad413b8ac08007 0x1e6c09f8380824f 0x1724427438190b6 0x26be56288008e7b)) (q (w 0x2a0602d80c701d9 0x240a544c5170a5d 0x2a6e21f84430666 0x2a9e31882e5154d) (w 0x2b161ea83db0aa9 0x216a566c1b301d5 0xc8c0f38305149a 0xbec50341e785c6))) (q (q (w 0x9440f082070406 0x1c2e563870b0dea 0x200440188df0fe5 0x14ba0f3c13303ce) (w 0x2b1c0d986071532 0xcda46fc0eb1582 0x13cc42d4a07875a 0x1e6c09f8ab29533)) (q (w 0x277256ac7c110b2 0x21444eec57d06be 0x2b6e2e485fa95b3 0x2ada56ec5170a59) (w 0xe4c1fd4ab782c2 0xedc2994adf872a 0x30424e4ae18766 0x1cbc39586af0e9e)))))) (q (q (q (q (q (w 0x11dc058842695c7 0x81c53844278872 0x29c62148a488873 0x14ba572c2f11555) (w 0x2b345708aa11586 0x2a8627d84750996 0x181c21d8a110a59 0x6cc07482a30d92)) (q (w 0x80c12886f50352 0x1dcc38b83368d93 0x1c6c19b46f58b8a 0x1bd41ca849d0e9e) (w 0x6bc0748ab70876 0x181c2ff867f0546 0x10e4544852f0a66 0x4d40a486c915c2))) (q (q (w 0x10ec296449d94ca 0x24d446f46c994a2 0xa04550849d0a0a 0x16c4447449d8006) (w 0xa64311866c8deb 0x237e31882e50e37 0x28462c9858f0cfd 0x215a528c6490d05)) (q (w 0x2a8642987fd1132 0x2b0e34986a11005 0xa8a566c43b157d 0xf7a573cab504ee) (w 0x2b1c573435786ae 0x2a8409a82030352 0x1a6c42d4ae98912 0x3a2561cac31002)))) (q (q (q (w 0xd5a0d7c2a3035e 0x6ba03fc07f0b86 0x14cc297843b0c0e 0x79c5638ae10872) (w 0xc124813515d2 0x1fca0d7c49d1586 0xedc29641e7950a 0x10e6318871a86af)) (q (w 0x2a642e1c5c90d19 0x26ba38dc85b109e 0x16ec50949af8e7e 0x2a64182871b0d1a) (w 0x2f44d788df10b6 0x12240ab81b301da 0x2b342984ae99586 0x2b04073860704f2))) (q (q (w 0x2ba4560cae1155a 0x6be001849d035e 0x1eec3df88990f41 0x12740018489035e) (w 0x12761788298835f 0x15f43ddc35f0abd 0xbc421c47bf8b92 0x2ba6214844c959b)) (q (w 0xd7c575c4170711 0x2bb6428879b0afa 0x1484305842701d1 0x2ad415b82b10cba) (w 0x9444318a110de2 0x190454b813509f6 0xade0d980eb0406 0x132c28283d30cfd))))) (q (q (q (q (w 0x14862c68752884f 0x1d4e2d082050cb9 0x13ec55a82f710c5 0x2bbe3208a97026a) (w 0x1b9c378893504a1 0xadc2908aef084e 0x1d4c54b848d092a 0x10a452542b78c82)) (q (w 0x10a406c88129497 0x5343d385310c6e 0x2b3c53a4147828e 0x94457386f303d6) (w 0x195c1408135158e 0x80c2448493028e 0x5360d980eb0352 0x2b020d4c0330651))) (q (q (w 0x6ce2448493028e 0x1d4e2d089110ea5 0x1d240c6818f00fd 0x1bc415186eb0d82) (w 0x94439182770de6 0x1d4c563870b156a 0x6cc09a84ff09f6 0x51c15b814d0a42)) (q (w 0x6bc2498495091a 0x206a001c0030912 0x12240018493150a 0x39c05e8a4880ff) (w 0x18fc21341478852 0x1a8444988cd1092 0xbc451883970ff2 0x293440d84910916)))) (q (q (q (w 0x18c424487b11086 0x1bd450c414d908e 0x1e4417886a10cde 0x53409981350ff2) (w 0x1ecc244807f108e 0x1ad203fc003108a 0x119a0a6c6ed155a 0x443b041af8c7a)) (q (w 0x206a0d9c00d002a 0x196a15bc0031522 0x5341fb86450b4a 0x81c569414d84a2) (w 0x2894551884884a3 0x88c1258a651296 0x92e42287b30492 0x223a0a6c2510299))) (q (q (w 0x289409383230402 0x212451c839707ee 0x211c17286a1148a 0x21143d9824b029a) (w 0xf4426087f91086 0x1bcc518876f0a0e 0x2ab43d88a2d0d5a 0x49e54082490a06)) (q (w 0x536140825114f9 0x49c0a68375108d 0x210c3d8807f056e 0x1a42001c2490006) (w 0x16c0df407f8b92 0x11ac451412782c2 0x6ac151414d8852 0x192c349866c8497))))))) (q (q (q (q (q (q (w 0x18ec2e48566856f 0xe241e1834889ff 0x15f41af811714d2 0x20740a1841704da) (w 0xa8c0c78a710f16 0x39c05e80cd04f2 0x28741718aad0502 0x3ac0f3805d00a6)) (q (w 0x1d92360c489024e 0x29a4378ca210106 0x1bce20b826d0152 0x1b0431b878b0286) (w 0x3ac029805d03ce 0x200a360c0030912 0x1c2e4008ac311ba 0x19c42ce86c901cd))) (q (q (w 0x1c54213863f0bfe 0x1aa4178870b0e5e 0x20043fe86310d5e 0x1b2650e8aad0912) (w 0x9f40ff80850ee1 0x21642a87bd04f6 0x21414c80cf14fd 0x283405480ab00e6)) (q (w 0x50c20b826d14d2 0x17402982e30f32 0x237c3478976810b 0x2a7c397470b8d42) (w 0xe04191842705ea 0x1e040ff474985c6 0x1d243d3c26d04b2 0x16542d8863f0c9e)))) (q (q (q (w 0xb8c350866f119a 0x214449805d0276 0x2a045168aad0d5e 0x29fa042c2e3143a) (w 0x9b453480a91442 0x18c43cc8143082e 0x3ac029805d010a 0x122c5408a2d0d92)) (q (w 0xc36084930922 0x1bcc3c540858912 0x1b02364ca4b0d83 0x14c360c6c90c6e) (w 0x18c03487648d93 0x1bce5258a210f16 0x18dc40e857d1141 0x63c379860d0c22))) (q (q (w 0x1132360c1870d82 0x1b040de46f381b2 0x1224360c1e70d92 0xc04281350266) (w 0x22864fa8aaa8e93 0x233c1a485f10711 0x28c054823700ea 0x18c1b084171136)) (q (w 0x3543b5808301c2 0x288431882f11142 0x1e8c3ff87871002 0x2a92051c1350266) (w 0x226e09a879904da 0xe0419182f50d05 0x18fc32787a705c6 0x19bc46685950b62))))) (q (q (q (q (w 0x224c09982e30d42 0xe0609a82e31136 0x124c051889b0c62 0x21427d8749086a) (w 0x6a2042c1a70912 0x1ffc53041a9829e 0x1e2c0a186c88e93 0x292c364c0eb00ba)) (q (w 0x22860ab85328f4f 0x1b223d3c7a703cd 0x79e0f387a70c6e 0x1ade1d683b10d6d) (w 0x1adc1e8805d1451 0x287407585070a06 0x79c364c0850006 0x4cc09a86c083cf))) (q (q (w 0x3a2360c00303ce 0xac415047a7817a 0x83c38082d111bb 0x107c32d865f0d5e) (w 0x39421f86090c02 0x1e84488c28100ae 0x14ac3314977824e 0x1e9c55582cb12a6)) (q (w 0x28c4bb81bf02ae 0x1a0a051c435034e 0x49c4884a298996 0xa8415889049223) (w 0x14ac21e89530c12 0x6f4543818914f6 0x2444522c1bf02b6 0x2a6a525c2811223)))) (q (q (q (w 0x63c2908aed0996 0x182419882a30356 0x15c072843f0886 0x226c318889300a6) (w 0x1e6a526c13505c6 0xbdc4824a6184da 0x2984136879510d2 0xe0452681bd0312)) (q (w 0x226c31883751126 0x28740938a4b05c6 0x79c36080a3026a 0x792051c0850006) (w 0x13520f2ca07075a 0x79e442865f0c86 0xb4435682b11469 0x49c50e8a050b42))) (q (q (w 0xac415243818dfe 0x56c0d582d10d83 0x1bfc02b82810702 0x1ce439b874703ce) (w 0x140c1e8805d07f6 0x79e07585071292 0x61c56c8a3d0e35 0xa8c17a85150a2e)) (q (w 0x2b0c05782a10c16 0x131423d847d01ce 0x1ce426086ad0dd6 0x92a057c3d107f6) (w 0xec429685330c0e 0x79402b8a1d015e 0x2be09383d100ba 0xe062c685910a59)))))) (q (q (q (q (q (w 0xf4402e81e5015e 0x192434040af824e 0x79c05780ea83cb 0x21400185070a06) (w 0x79e52e8748815f 0x18c417785b11161 0x1c6e13782948dff 0x624040806f012d)) (q (w 0x1740df81bd02b6 0x1aa41fd86c30d7a 0x2ab451687410d5a 0x2ba04bca811462) (w 0x12e40f340af8d92 0x79e214846b094e 0x1fcc35ec9771489 0xa0440189af03ce))) (q (q (w 0x96c0ff41e78f42 0x26645558a0d0422 0x1d2444284070596 0x36425384b91002) (w 0x1e8c0d386370976 0xa0435e46c98ffe 0x26640ff46bd8f42 0xdd4178826504b6)) (q (w 0x1fcc35e88010c62 0x69c0f382ad0d92 0x4cc05180850006 0x4d43c387ff0f46) (w 0x236419441e7815e 0x283414c861d02a6 0x11ac20b88890896 0x364214863704da)))) (q (q (q (w 0x2a3c00b46bd9442 0x10a43cb846b1112 0x129c25c8a210d7a 0x2a235ec1350266) (w 0x2884378876500c6 0x9b420b891114d2 0x1e2a364c1330502 0x1b2409a82811222)) (q (w 0x223c50b46c98292 0x9643cb878103fe 0x226c1ba826304da 0xb8c09a86bd0d92) (w 0x172c1b283f086eb 0x1af62788089080e 0x28c057837503cd 0x51a042c003010a))) (q (q (w 0x5419540a38c6e 0x51e04287f8815f 0x79e1d683b110cd 0x4ec4fd82630645) (w 0xb8c1bac69b060a 0x1ecc24985030982 0x1b24051881a8d93 0x1bc631d8899108e)) (q (w 0x17f422e83710895 0x1e442ce846b04da 0x27f405e805d0cb6 0xfcc34d80e701d6) (w 0x18dc28184c10a0e 0x18ec364881b0852 0xdc4553884686e3 0x1bc424485030982))))) (q (q (q (q (w 0xdc642287b30d36 0x1b26396876d0b49 0x221432d81e7041e 0x190451c84930a0e) (w 0x83c1d886c88de3 0x140c442865b098a 0x206c54284890a0e 0x210c32084270de2)) (q (w 0x1712378c3711092 0x289455947378ef2 0xe5c248850707ee 0x2a1440d8a391462) (w 0x193c21381ff04b2 0x19bc33685b10c7e 0x1ec442188450f66 0x1d0631882e50d42))) (q (q (w 0x1743c88a25149d 0x1ecc07380eb017a 0x16c4110474787e6 0xc8c506888f00e6) (w 0xfdc3c88a2504da 0x1d1c40d8a31072e 0x140c1f983d1098a 0x1a843a084890a0e)) (q (w 0x1bc4423863105ca 0x21143d983711092 0x1cba1b8c7b11086 0x27843b046f18e46) (w 0x2884136841714d2 0x4cc09a87418f22 0xc042814706e2 0x1a444e684668007)))) (q (q (q (w 0x51e2498502810b 0x10a4235896508b9 0xc2b987f886e3 0x15940d081fe8e8f) (w 0x187c32785b10ec2 0x233433780d5019e 0x211c17186a10e16 0x1e0642287b30926)) (q (w 0x21427480110345 0x187c31283ff03de 0x157c2fd83bd1266 0x1a6c27f85c91132) (w 0x1a22042c35f0c7a 0x157c131861f05fe 0x18f434d85c9010a 0x2f4385408586be))) (q (q (w 0xeb4423844305ca 0xf44518839703ce 0x212451c85030a0e 0x28c40d8781010a) (w 0x210c42287b3034e 0x2161af863d0f62 0x98c37f83bd097d 0x1a2434382ff0902)) (q (w 0x1a6c2e4855f0c3e 0xc8c37a85fc8147 0xb94350826d09ff 0xfdc4238791144a) (w 0xfcc518839703ce 0x28e4281850707a2 0xdc440d80a31092 0x13dc3a380850912))))))))) (q (q (q (q (q (q (q (q (w 0x210c42287b30ad6 0x21041af863d0f62 0x21600185730ae2 0x4cc09a87410ff1) (w 0xe0018573010a 0x1fd2042c6430cbd 0xb8c55740a38006 0x174136878c86e3)) (q (w 0x1dea1b8c0eb06e2 0x20bc00a800d0022 0x1e3413680a88deb 0x1bd404780eb00ba) (w 0xcec1bc837f0ef6 0x18a4224844d0682 0x1a3c07b80f30532 0x36409d81170222))) (q (q (w 0x124c40b863705c6 0xb42385c1a70912 0xe5c3828a2f05ee 0x25242d087418e5a) (w 0x221432d84c51592 0x109c38585030a0e 0x20b43d582810c82 0x15cc05183711066)) (q (w 0x2a2385c0031052 0x1e341ff808b0286 0x964075805300ba 0x193c32686f503fe) (w 0x19bc33685af0b62 0x18c43d6882f0912 0x2aea045c6a105ca 0x20b43d58ab10ae6)))) (q (q (q (w 0x140c262850707a2 0x20cc41488310116 0x27ac415437186e2 0xfc40c3834b0aba) (w 0x174c04882470bf6 0x193437a81ff111e 0x19b42d785b10c9e 0x1a843d6882f0cde)) (q (w 0x130417286310976 0x15cc28383f30a06 0x9b449a878c8abb 0x1adc04b455d8aba) (w 0xf441b8855d102e 0x20c404585030a0e 0x15cc3d580a30e16 0x17da045c0031052))) (q (q (w 0x101c224844d06fa 0xa642dc86f50c52 0x1a3c039807501ee 0x18dc06c81170222) (w 0x124c33f88170b76 0x195c099848909f6 0x1bec3a040978c82 0x167c44284cb098a)) (q (w 0x19042b9865b0b42 0xbdc17c8a788147 0x196c2d080a310c6 0xa043208097110a) (w 0x20cc41687ab034e 0x1e3413682e3155e 0x25e41487f5026a 0x1bd4340840713e1))))) (q (q (q (q (w 0x19ac25e84a90c7e 0xbd444785b10cde 0x20c431886a11432 0x9b45578833012e) (w 0x4d43fa878d05c6 0x20bc3d6808b0266 0x187c34840038006 0x25e20e843c8117)) (q (w 0x27ea051c64f0ce1 0x27ba1b8c69b05fe 0x1a6c131825905fe 0x9b409f83228abb) (w 0x105c09f84fe8df7 0x156227fc6a104da 0x145c2b78a1307ae 0x17241de470b831e))) (q (q (w 0x1a6c2e4855d0afa 0x11ac2148abc8e83 0x15f41af838c8e8f 0x1e8603880a68f03) (w 0x196a3d5c64f0cd5 0x280a3d8c43d0a4a 0x1bfc51e8901048a 0x22662e6856690d3)) (q (w 0x7fc48385b10cd5 0x236600881a89137 0x1cb2482c30913f5 0x1cba488c4cb098a) (w 0x28da4a4c4cb098a 0x545334965883a 0x13cc412497790b2 0x26be1fb85069333)))) (q (q (q (w 0x9640ff49cd8922 0x53c14949ef84c6 0x1bfc17f49f182a6 0x27f613683268dff) (w 0x2ba503c2e313e1 0x432057c35906c2 0xcaa506c2990d1e 0x10a44444a1781a6)) (q (w 0x286631f865a9113 0x117250ec6430cb5 0x68a512c35909e2 0x28b62b2855f0486) (w 0x28be1c6802b0709 0x112a518c3490709 0xb2c3314a3781a6 0x232e4658294948b))) (q (q (w 0x55c525c18f0371 0x293e218832c949b 0x45a48fc5cf123d 0x12dc4404a6780ea) (w 0x21c05348818b5e 0xc243444a7184b6 0x2b142824a798ba2 0xce438e876c94f7)) (q (w 0x83c011871d8b4a 0xccc433476d887e 0x65c1514a7d8b3e 0x2a0637686b514ff) (w 0x2a3e2aa819706a5 0x29ec1e983cf0aa9 0x20c038876a8aab 0xa5a53dc0a90156)))))) (q (q (q (q (q (w 0x13a422e4a9182ae 0x2a7e06f87609537 0x1efa552c20b02cd 0x31c22147bf8c76) (w 0xcfc0c04aa7866a 0x13941fe85109557 0xa6e318829a9563 0x19a2559c69f0cd1)) (q (w 0x17242ae4ab58b52 0x10c4e94abb8c72 0x2af62d585fc93a7 0x14b2560c00d0ebd) (w 0x25aa562c5170b3a 0x445604ac98d2e 0xbfc1904ac1802a 0x6544d64acf93fe))) (q (q (w 0xcc29a818095a7 0x2aae1a08aaa8a6b 0x14fa3d8c6410f61 0x1c5419c49d593aa) (w 0x1cc0554ad98d52 0x2bb6215844c95cf 0x2bbe2d681790a75 0x1152578c51b0a75)) (q (w 0x12ec4494af38832 0x32421f4af585d6 0xf661ec83de95ef 0x269a1efc4290889) (w 0xc14190868d047a 0xc7257cc9250276 0x111257dc13f1416 0x17f257ec46f067e)))) (q (q (q (w 0x65450d4aff8826 0x286e15282a1146a 0x2c0623684130a21 0x2c0e23a847b087d) (w 0x2c162dd82f5115d 0x22ea583c0c90881 0x138458048bb854e 0x2c2e3528b09828a)) (q (w 0x1122586c51b0c55 0x6a2587c4450062 0x1134148829504fa 0x2c4e138860a9623) (w 0x142258ac5d10d19 0x111a58bc41308da 0x19b258cc0d70682 0x18e403f4b1b85d6))) (q (q (w 0x2c761ad855e80ff 0x1a1a58fc6390baa 0x2a32590c6390b92 0x18f43dd42b5856a) (w 0x2c960e085609647 0x2c9e2e784e30d19 0x112a594c63d08c5 0x5f2595c633067e)) (q (w 0xbac3374b2d8436 0x228e31e88a2965f 0xa42598c60d1125 0x1132599c173054e) (w 0x15e45164b358a6e 0x2ce6273868c966f 0x2cee2e784f50d19 0x16bc518ca2f1461))))) (q (q (q (q (w 0x2cf657f841308da 0x27ca59fc51b11f1 0xefc22549f38c5e 0x5142874b418892) (w 0x117402684609687 0x2d1e1b3845e968b 0x14325a4c5a90a75 0xcfc29c4b4b827a)) (q (w 0x2d3e13585fa969b 0x297a5a8c4291191 0x10a42358a5f8c5e 0x2d560c382a496a7) (w 0xe3a1b3c36708cd 0x13c44594b5787fe 0x2ad63168ab496b3 0x22ca5adc23b0151))) (q (q (w 0x2c025aec4e108da 0xb8c5994b0189be 0x2d86209850e96bf 0x2d8e0a282e30221) (w 0xa5a5b2c2690bf9 0x231a5b3c63502e6 0x1740764b69817a 0x2db6216844896d7)) (q (w 0x17e23d5c5a90f55 0x10b45954b6f8472 0x2dce28d853e96e3 0x273a5bac4e50a15) (w 0x18bc57a49cf8c5a 0xf8c1f2868c95eb 0x2de61ad838496ef 0x2dee31e835f0acd)))) (q (q (q (w 0x12cc5bec13d0a15 0x104403a80aa96ff 0x2e0e17888bc9703 0x2e1632582f1139d) (w 0x17d25c3c3ff0bf5 0x21a25c4c5fd07ca 0x23dc28348698d26 0x12ec22248f781da)) (q (w 0x160c19f83849717 0x14f25c6c35907fe 0x124c21e4b8f82ae 0x2e4e1b1855e9723) (w 0x14e21efc33f07bd 0x184c312853f165a 0x2e56209838e965b 0x192c2d486930cd1))) (q (q (w 0x8bc2e34b978c5a 0x2e6e24486709733 0x5f25cec635052d 0x4fc05542198432) (w 0xe64201891e8157 0x21f4151491f8d32 0x3400a8764973f 0x28525d0c8210022)) (q (w 0x248c4a68a15860e 0x2e8e132825b03fe 0x117c2308369149d 0x9ec1494a4f8c7a) (w 0x94c45c4ba582e6 0x2e9e20d84569173 0xe3c1f5804506d5 0x18e42af43eb870a))))))) (q (q (q (q (q (q (w 0xedc23a83969753 0x53631e814c9757 0x2eb62e486390acd 0x2ebe17b82f91181) (w 0x27b25d8c03302f9 0x50455149ed8802 0x1a740a0880e9767 0xbac350866e901f)) (q (w 0x7fc16f80a2976b 0x30c06582f28147 0x254e2498952976f 0x424c5c0b51315) (w 0xa825dcc3fd0812 0xaf40ff4bbb90fa 0x2ef63368669043a 0x2a6a1efc63307bd))) (q (q (w 0x22b254dc63b085e 0x52c0b448ad8956 0x1bb437486b50daa 0xa1c1058662977f) (w 0xfc22b4bc1859e 0xf3c1aa4bc38546 0x2a408180a4978b 0x40e2358888814b)) (q (w 0x1324444c1350a09 0x277e1af89de978f 0x1efa454c8a908a9 0x50445d4bc98a36) (w 0x2f360bc85b69797 0x2f3e214846b1655 0x2f462e4863912d5 0x1a323ddc51b0f75)))) (q (q (q (w 0x19fa5e9c5bb0982 0x220a5eac6410992 0x18e43454bd78926 0x2f6e2b8855697b3) (w 0x22625eec0530375 0xb545d24899833a 0x26da16ac2a70c6a 0x2b3c4ff894b05fe)) (q (w 0x27fe09a8502936f 0x2b3e319833f0899 0x15925c3c5cf170d 0x23925d2c19f06c6) (w 0x188422648e58596 0x265605e899497bf 0x144a5f0c5d113ed 0x27aa5f1c41308de))) (q (q (w 0xf942ee49eb8ada 0x29225f2c5f50bfa 0x12ec524c4290c5e 0x2fa617589ce97cf) (w 0x229a5f5c2eb11ad 0x1a4c5e84bed817a 0xf7e23583de97a3 0x20125f5c6a117d5)) (q (w 0x9b4568480588de 0x2bf63198afc95a3 0x2e123d5c62d0f55 0x11ac5c64b858d26) (w 0x2eae2c68baa971b 0x1fc244cc57f1131 0x15b454447f188de 0x29f624b8a7c97df))))) (q (q (q (q (w 0x1e9248fc3a3123d 0x18e43a047a58d2e 0x26de34d89b68e83 0x2c4237fc69b0dfd) (w 0x18c444d4b118c6e 0x2fc62b788e29137 0x29ea3a9c2030ea5 0x1a7c59e4a7b8272)) (q (w 0x158c30c8566967b 0x159e2b78a128ac7 0x2b5a3a0c39d0e81 0xebc35b4a13892e) (w 0x79e24b81e68d6f 0x2102434c63b10d1 0x229a56bc5710ae6 0x12441cb4bf382be))) (q (q (w 0x57c2984bf58916 0x12d45c14bf78a2e 0x10e43108b349707 0xbc425d866d0cde) (w 0x5446c4b3581b2 0xde42fd85d311b3 0xf040c081cf0392 0x113414a81ff0066)) (q (w 0x19340a7821b0892 0x166c31086230c9e 0xbc446684390cde 0x73e31784bb01b2) (w 0x25ba5fbc56d17ed 0x1d143054bf9831e 0x2fee0b2828a8e8b 0x2ff60c880570375)))) (q (q (q (w 0x17f256cc14915b1 0x23325ffc5b104ca 0x19ba600c64d0952 0x108c22b4c038782) (w 0x89c4a18556980b 0x1a5c5ec49438452 0x21140d94bd98c96 0x16c4177866e8367)) (q (w 0x104c237850885df 0x12bc0a28512980f 0x1a94604c41308de 0x30362b987d89817) (w 0x303e375875509a5 0x36c50b4c1190ae 0x285e13c82a281b7 0x304e24b89370879))) (q (q (w 0x1a42101c20302d5 0x5400b4c158bae 0x305e3cb8011001a 0x306631d84df08cd) (w 0x306e20784b30a1d 0x30761fe84e30a1d 0x1cca4d4c3051351 0xd7c4d2447b88f6)) (q (w 0x133433f49a58c7a 0x21e43404c1f8c8e 0x308e39483549843 0x52426684cf1181) (w 0x1844312844c984b 0x14141d78502984f 0x26ce0a489b2875f 0x1a354c1490d51)))))) (q (q (q (q (q (w 0x52435640078292 0x240e0a489028d5b 0x1aba179c14905e5 0x52435a46af8292) (w 0x1bb60a486ec8d6b 0x1ba2377c1490ddd 0x52435946e98292 0x1b960a486e48d67)) (q (w 0x23020f6c14903d9 0x52457148c18292 0x3360a480cc95c7 0x2a0a55fc149157d) (w 0x5245404a838292 0x286e0a48a1a9503 0x2eda5d7c149175d 0x5245df4bb78292))) (q (q (w 0x1ad437181988293 0x20a459f882a977f 0x1eee2bc87ba967f 0x1dd2614c6b50dd9) (w 0x57c3e54c2b8d5e 0x8442fb4c2d9052 0x1aa435d4c2f8436 0x1ad436c4c3180be)) (q (w 0x443bf4c3382d2 0x30d641d8015001a 0x155a61bc2f3072d 0x30ee1518c398c0e) (w 0xbe448a4c3d831e 0x46408b4c3f832a 0xefc6014115822a 0x300e0af828a8233)))) (q (q (q (w 0x45a5f0cbe11591 0x24ea620c21f043a 0x310e2b1893b82a2 0x1d2e373874b0931) (w 0xa1c14480211865 0x87410a83229867 0x131c261872e842b 0x187c31382c8843b)) (q (w 0x311e13487d4988b 0x104c2f94c498ae6 0x10fa625c5950b2e 0x19bc42a4c4d8926) (w 0x313e2ca84890926 0x165431985791699 0x13244314b4d8b32 0x314e136879698a3))) (q (q (w 0xdcc29c860d0abd 0x312442285f306f2 0x16642ca85970ad6 0x315617a887e86f3) (w 0x21d262bc5770ac1 0x55c0c382930afa 0x18dc2cb81bf037a 0x9a460b87d500ba)) (q (w 0xe8c1ce824904da 0x31543f5830f074e 0xde61888379061a 0x16642cb81cb1649) (w 0x72c29a8b928397 0x18a413e844b0352 0x7d414882950c3a 0x72e31b85990b2e))))) (q (q (q (q (w 0x14d62cc85971725 0xc341bc80d90395 0x72e62a87eb061e 0xda41bccba7105d) (w 0x15a2592c8210696 0x16642cb8b2516aa 0xb4432e4b2585ea 0xd2c1af83789727)) (q (w 0x15a40e381a298b3 0x16640fd859718b2 0xd2c5918378838f 0x16642cb81c70abe) (w 0x72c59281cb1042 0x1cbc3918354838f 0x304c5dd8b0306f3 0x162c4578ba707ae))) (q (q (w 0xd4320841b0a8a 0x215405e80cf0e26 0x232c14a882f10b2 0x183431e86390cd6) (w 0xbd42ca859b038e 0x1fac1868311061e 0x71e0e5882118aa 0x72e13782f50541)) (q (w 0x63c14f41c7838e 0xc460c781bc861b 0x311a186c2710619 0x174629466b8ae2) (w 0x9240c781bd0e27 0x9a43ea81c7109a 0xcfc3198538964b 0x2c92623c5990b2a)))) (q (q (q (w 0x71e0e3884d0cd6 0x313c592c1350a0d 0x311c61a882105c6 0x17cc5d883f31896) (w 0x165c0fa85390a76 0x9b460b85990b2a 0x160c1ce83a70746 0x17c4526853a989f)) (q (w 0x16642ca8249189e 0x14e2526c66b0faa 0x3240744c4f8b06 0x30d42498b2498a7) (w 0x160c2f98c4b07e6 0xe9c1d1839d0b2e 0xcc42214c598b2a 0x6e40ab82850a7a))) (q (q (w 0x21642498885031e 0x1a9434d85f1186a 0x1fac410885518b2 0x293431a86330c5a) (w 0x9241368c170cd6 0x16541d383a3073a 0x2e7a2f8c8450faa 0x1c4c3ea466b831e)) (q (w 0x1c4c2b783108e27 0x17c62f887d50492 0x2022389c67d0549 0x9a42f84a4d859a) (w 0x316631c86888be3 0x68c13380930d71 0x316e0e383a303f6 0x61c62ec34b0ac5)))))))) (q (q (q (q (q (q (q (w 0x30d42648b9f08b2 0x1664591882f1896 0x21641ce83a3074e 0x71c2f8884d18b2) (w 0x2e7a2cdc59b0b2e 0x61c31e882f0992 0x16642cb85630abe 0x17c42be884c9897)) (q (w 0x308a2cdc59b18bf 0x1a9441d4c2385e6 0xd2c42c84590992 0x166c2b085630c72) (w 0x166462f8b23105e 0x31862f8884d0b2e 0xa4c0dc815f0fd5 0x9240d981811892))) (q (q (w 0xe741d183a703ea 0x61c2cd8319062e 0x68c004861d0c1a 0xe763ea8c6103f6) (w 0x5f41988b690529 0x2d3429d85391042 0x18740d18009073a 0x16540fd81f50c1a)) (q (w 0x20bc2cd8319062e 0x165c2cc8c5f1646 0x7d663085f1109a 0x31840fa85350345) (w 0x17c44268c5f03f6 0x61c1a5897283eb 0x316a18bc5610abe 0x61c0cf8b9f0982)))) (q (q (q (w 0x20bc2cd81f50636 0x165c2cc8c5f1646 0x1ae218cc5f1109a 0xd8c22c80930982) (w 0x7ec18c85630696 0x71c0fa82670636 0x317c591882f0b36 0x17c442685970b32)) (q (w 0x2ec429c40938746 0x108c30541c78a76 0x7ee31c8ac883eb 0x12602680490589) (w 0xc601880b70655 0x110a18cca3f08ad 0x840b3431b8192 0x824107852e873b))) (q (q (w 0xe9e35789488747 0x1ba229ac3511369 0x123c32d45998daa 0x63c152459b8c86) (w 0x24e04987fe8be3 0x1ae62e386ef0ef1 0x26ca4dac6410cb9 0x55c1464ac9891a)) (q (w 0x2d3626485009647 0x17d2474c0c911d1 0x24c2ca85970b12 0x4d40754b698d36) (w 0x1e5c624c05d1763 0x24c2fc841718b7 0x2da43ea85950b2e 0x104c41d4b698d36))))) (q (q (q (q (w 0x165c34d85f916d2 0x2a025b4c0930b2a 0x1f5262fc0c5017e 0x17d42c4841718b6) (w 0x24c2ca85970bf2 0x165c2fc84131076 0x1e5a62dc0930b2a 0xd7c20b882f178e)) (q (w 0x132422c4bc787e6 0x17dc5e38c4a98c3 0x21642ca85970126 0x2a144174bc796d2) (w 0x122424984c91042 0x1e5c09a85070a0a 0x1402417c3f3082e 0x162c4a4872f091a))) (q (q (w 0x24c41785f6950b 0x2da442c85950b2e 0x1cc405880e6905f 0x311c42285170c16) (w 0x125426489491042 0x141c282848d0926 0x162c20b8797026a 0x24c2fb83f30c82)) (q (w 0x1fac13885950b2e 0x21345b48859105e 0x2154352883b178e 0x1cd2049c7ff0d42) (w 0x2a94296459585e6 0x2fc61b45978a62 0x208613982868f2f 0x20be26585bd0cfd)))) (q (q (q (w 0x256c14580c5066d 0x4d454b86f8954b 0x1abc02d8979024e 0x1c64552827304ea) (w 0x1ffc5b488590b16 0x12344ff412782be 0x2a144a4872f07f6 0x167c2d081270e76)) (q (w 0x57c5fb8bef17fa 0x2164320882f0b16 0x19aa093c7ff16d2 0x1fac00182738992) (w 0x21143ea884d024e 0x15ac2c185890afa 0x1a8441d88550126 0x2da442c8c5b0d4a))) (q (q (w 0x11a428540938ffe 0x25a093c4af09c2 0x1acc3b4458b891e 0x58419a85308df3) (w 0x6441a889ea82c3 0x1da657180e68323 0x264a3eac22f0ddd 0x18f43dd47eb88da)) (q (w 0x1ffe13c860a8f77 0x20ee374818d0d5d 0x211632282cd0cb9 0x24fa426c331118d) (w 0x11bc285485582ae 0xe401b897290b3 0x2cc15c80f09327 0xbcc51a82790167)))))) (q (q (q (q (q (w 0x1b72078c3970d9a 0x304a15cc1990dca 0x12d459749ff8836 0x35c1a34a858d46) (w 0x2a962ff8556868f 0xb4e35986fd05a5 0xe5a4d7c495135d 0xbac1914b698986)) (q (w 0x14d60cb8534978f 0x2ff611582330aad 0x1aba623c62d0a75 0x55c4534c4b8196) (w 0x318e02b80e898b7 0x319601c803f0379 0x940df4c6786aa 0xbcc1a8845698d3))) (q (q (w 0xce423a809698d7 0x270a636c71f072e 0x10f24e1c69f05e2 0x2b321abc33306ae) (w 0x182a566c69f096a 0xf5c452447988f2 0x31c6267845318df 0x2d8446b84e51581)) (q (w 0x4f434f82f11802 0x20c1b54ac18126 0xdae1c480a907da 0x115a1f6c3950935) (w 0x212632c2f318ca 0x168432e4085891e 0xe5c199843c98e7 0x285c2c78c3698eb)))) (q (q (q (w 0x1baa63bc18f0ace 0x285c39081ab0a42 0x264c63b8c2306aa 0x3a458183b3066a) (w 0x115c1ea843f0882 0x308a63bc8650836 0x31e606080c707aa 0x31ee25184b30e91)) (q (w 0x106c21f84fb01cd 0x115c01f81ba98fb 0x1c2417d4c7f80ae 0x8cc33e82771903) (w 0x17c42b382a30d5a 0x31c432818f0322 0x3202641cc770182 0x89c1ab86e5184a))) (q (q (w 0x181c13b81bd02b6 0x2f0c02b8c7f054a 0x31dc6418c79031a 0x31e6432841b08ae) (w 0xa64318865b10a5 0x55c21d82e304de 0x14841c087fd0c16 0x31e42c685930b22)) (q (w 0xe0620d8c77017a 0xecc19a899301e1 0x10fc22080e91606 0x219420d845707aa) (w 0x248c4e281fe81e3 0x26b40ca86ed0402 0xc8c346823d0b76 0x9bc13b83050d3a))))) (q (q (q (q (w 0x1f3430587d9028a 0x1ad4261847d099a 0x31ac1a88357072e 0xf543ce87d30a2e) (w 0x2194260841b08ae 0x12d45b043358126 0x2f62641c1450d46 0x1f344c28bd9860a)) (q (w 0x321626084511906 0x31ca643c63906e9 0x31ce2668baf0746 0xa946398c870fb1) (w 0x2f0c01f86030c0e 0x115c1ea879d1846 0x32143eb84c10836 0x31c06083350fa2))) (q (q (w 0x284c43287d301e2 0xcd43e88c850fae 0x3c406380c105c6 0xe043e987c510ca) (w 0x1dac0318a7a866b 0x19c431f867e8703 0x20fc34f8b82990b 0x160c1c44b839092)) (q (w 0x210c41c8795082a 0x16c02e84fb121e 0x39c1a583d500a6 0xcc41d9845701d2) (w 0x106c21f84411606 0x141a643c865066a 0x32265fa843d075a 0x3194179820318fd)))) (q (q (q (w 0x8ec1c046db8db6 0x1dac0ff8749082a 0x9ec13e80f700fa 0x44408b817b02f2) (w 0xbc409e8ae5052a 0x1e8c3fb88010c6a 0x125c11dc0930ff2 0xab424480bd0756)) (q (w 0xe5a572c335190e 0x115c1ea8ae50ffa 0x321c06380c10db6 0x11d420d8281066a) (w 0x1ff45fa4ae590ca 0x31c06086db15ca 0xf541408335190e 0x2b96432841b08ae))) (q (q (w 0x134c632c39318d9 0x200425a823a98db 0xe5c1d583b5122e 0x31b43fb87fd099a) (w 0xf5405e87fd055a 0x1b6c3ad886508ae 0xcd464380c70182 0x106c572843d0502)) (q (w 0x82410281be8477 0x141a636c64505a2 0x80c6334c8b81ca 0x1aa436b835118fe) (w 0x1b6c39486fd0e06 0xc4410181ba8daf 0x1ad461186d9031e 0x31fc1378a908407))))))) (q (q (q (q (q (q (w 0x322c15682031786 0x1ff431a8397075a 0x115c1ea80bd0ff2 0x321c06380c10db6) (w 0x2b9421e8281066a 0x8ec43284c30836 0x20d464188468407 0x7ac0f18b928477)) (q (w 0x1d441cb849b0b26 0x2f0c2d38c7e83c7 0xa8c33e8c388937 0x126c611818f054a) (w 0x8ee171823b0c6a 0x130436b81e3092e 0xf5423a84d31756 0xa0436d875b08ae))) (q (q (w 0x31c06080bd0836 0x134c48b823a83c7 0x130419c8393076a 0x1d6c38f845707aa) (w 0x106c21e82810db6 0x31c06080bd03c6 0x2fd42498aa083c7 0x178c346423b8912)) (q (w 0x18c434b8a9d0646 0x2124423813b060a 0x8cc17d45a785c6 0xa8c30382770aae) (w 0x308c384818f054a 0x169c31a849b0d5a 0x31b224dc45705c6 0x141c32d866301ca)))) (q (q (q (w 0x1b5c1d683b50936 0x1c7c22b80bd0672 0x8ec21e82810db6 0x1b6c10181e30992) (w 0x31c060845707aa 0x106c43284c1190e 0x2b62072c3350502 0x7448741e3803a)) (q (w 0x80e22b80e907aa 0xcd411dc8651606 0x10fc22083b30fa6 0x8ea24dc0e50836) (w 0x106c21f84410766 0x1f5c25a8ac08477 0x18e459b45a7922e 0x13343e887d90a36))) (q (q (w 0x2b64487803506a2 0xf541a587cf0fa6 0x1b5e64483968bc7 0x178a548c0e50f89) (w 0x106c22b80c1018e 0x39424d833510ca 0x3cc0bd875e8bc7 0xd45e1826f0532)) (q (w 0x11d45b1839705e6 0x1f4c2f1843d0912 0x115c1ea80c1018e 0x2f417188650836) (w 0xcd43e786350936 0x178e07287cd1522 0x1ab43aa85a709a5 0x1f5a2d3c7cd07aa))))) (q (q (q (q (w 0x18e44e887d9122e 0x146c2bc8a2d0c2e 0xd2c01a83510fa2 0x31c21d83b50b4e) (w 0x219420d84570182 0x2a443e683350f9e 0x178c1c980e50936 0x5ec20a807c8b4f)) (q (w 0x1a8c46f8c410a1e 0x125c08b87d7150a 0xeac2d3843d0912 0x106c3e681450bc6) (w 0x130405e83350f9e 0x126c54882e310ca 0x13ec21e45a781ca 0x1abc01c80eb0672))) (q (q (w 0x178e20d821d0e32 0x1c1416881df05f5 0x2f0c35686b50e12 0x198c301864510f2) (w 0xed45c287d713fe 0x13242f18491087a 0x219422b85a7130a 0x1f3c24d80c70182)) (q (w 0xa0419a80e50fa6 0xa32072c41b08a2 0x1fa410143358cb2 0x164413a860a8407) (w 0x3a411d81e30b26 0xecc5818c630406 0x31dc20d843f0882 0x27ea0f1c86501ca)))) (q (q (q (w 0x31e2101c37505ce 0x126e06483758fd2 0x133c32089ff072d 0x3243ed45a7899a) (w 0x1f22f1c1e301ca 0x19341fe8415001a 0x143c08b821f0b6a 0x2a14175862d0cda)) (q (w 0x24c0a286a3096a 0x1fa41ca8c64882b 0x237e1ea84568eab 0x27463f4841b072e) (w 0x1d544e8839109a5 0x10543f685a70eb6 0x126c3f286db0bc6 0x32406087e90fc6))) (q (q (w 0x39420d81e3017a 0x3a20f1c8650982 0x78c20ac0c700b6 0x1a5c155832083c7) (w 0x126e182813b05d6 0xb2c09a8ad10f09 0x126c3f686630a0e 0x10f41d683b50fb6)) (q (w 0xdd436d839717ea 0x1fbc63e80c70182 0x1324263841b0fd2 0x78c07288650986) (w 0x10fc27d885c86eb 0x78c43283750192 0x1f4c07841e38836 0x78c07287c30192)))))) (q (q (q (q (q (w 0x1f0c06487d30476 0x25aa072c0e503c6 0xdd631c85d70612 0xe121d6c69916c1) (w 0x178e2be849b8826 0x17f236dc2331359 0x23323aac5a90b06 0x7463448cd8d26)) (q (w 0x10e42ce88a092d7 0x840df44398cde 0x1a7c21c48a18032 0x10e641f8b8305e2) (w 0x26b62c985910c15 0x29424e8c57d1759 0x5642a14a5185ee 0x1a0a2a1c15f04e2))) (q (q (w 0x308a324c6490562 0x146c5d44a9187ae 0x150254ec5770b92 0x1462560c62d0b52) (w 0x123c39745198e5a 0x12d441a4ad1892e 0x16a42c1853c95b3 0x2cde25a87f695cb)) (q (w 0xfb2410c2cd1041 0x57445343ed8722 0xaec3054b638196 0x1fa25c1c29f0577) (w 0x180c32d4aa19542 0x2e4e13889ac970b 0x28025d5cbc50a01 0x16a445e82cb1646)))) (q (q (q (w 0x2c8e09e8b609403 0x2f1634f86a10fed 0x86261cc5a91769 0x1a8c41f402d805a) (w 0x1a5c34a87f68433 0x1a5410c88028d2b 0x63c33d87448433 0x316234ac2a30542)) (q (w 0x172462b47458b92 0x156a620c6390a36 0x1a7c3f1455b831e 0x318e011890e98af) (w 0x14e2632c61f0a71 0x15dc29c4c698c32 0x1fbc62087e698db 0x31044254c778fca))) (q (q (w 0x308a63cc84310ae 0x15dc2b14c878046 0x322e0c783549913 0x18b4636c51b18d9) (w 0x222e3f287e71116 0x7fa17fc09305fd 0x24c44741ff8126 0x1e9604987a4911f)) (q (w 0x24ca492c0931249 0x24c16f49338126 0x2536049894c85bf 0x269a4a5c0931295) (w 0x24c4de49a78126 0x27de04989f6937b 0x280a483c093120d 0x24c0064a038126))))) (q (q (q (q (w 0x267e049899e801b 0x282a467c093119d 0x24c0084a0b8126 0x5604980148023) (w 0x21a227fc09309fd 0x24c2ae48698126 0x226e049889a8abb 0x27ba1b8c09306e1)) (q (w 0x24c4db49ef8126 0x1bfe04986fe936f 0x2ba55dc0931575 0x24c57d40af8126) (w 0x2be60498af895f7 0x22e25dec0931779 0x24c5d148b98126 0x2ee60498bb89747))) (q (q (w 0x2362051c0930145 0x24c62148d98126 0x24ee049893a9887 0x2e0a049c09317c1) (w 0x2f643f34b8384ee 0x214a5ecc7db0fde 0xf541bc4be1950e 0x2a363228a8c991b)) (q (w 0x323e35282e31379 0xc82648c00d0f11 0x1c5c19c4c939586 0xe8c1684c958e12) (w 0x29de3598a76992f 0x197264cc2e30641 0x2f643f64c9b8c06 0x327e2e487e6993b)))) (q (q (q (w 0x34650c0150ee1 0x2ee620483fd1772 0x3400a80110ef9 0x78e0d381e29947) (w 0x3041998c6b072d 0x106c553843f087a 0x59c554852e994b 0xbec64b81df0cbe)) (q (w 0x1c1c301860704ee 0x2f0c15286d50e22 0xde401f872f072e 0x10f465284570666) (w 0x131c2618c7d018e 0x59e14081e30836 0xa9c34e83051931 0x1b6a388c83d027a))) (q (q (w 0x168450d86ed053a 0x9dc37e8c970cc2 0xd4430586a90d6a 0x1a6c477429d8a2e) (w 0x3ac152813305ea 0xa746118993007e 0x2a9c14082a70e22 0x106c21f80c108ae)) (q (w 0x247c60d87488cc3 0x1fdc34c8589027a 0x323a330c51d0cc2 0x1f0436dc141054e) (w 0x11f4330883f1006 0xccc1ea8c0f08e6 0x106c0b3843d08ae 0x2f2a0b3c0e50982)))))))))) (q (q (w 0x253c148466185c6 0x325c32f46fd817a 0x2f0c301860704ee 0xe5c65283790e0e) (w 0x3243f68a13174e 0x130c263841b18fa 0xa7464f470782ce 0xc1434e847d0d1a)) (q (w 0xf543f687e3181e 0x115c06480c10666 0x106c553843f087a 0xa7638381670982) (w 0x1fba383caf70fb5 0x1c1c14e871195ee 0xb3c41b02ce 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,220453289377796),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(22,98967322140813),(24,7342691439533838475398),(36,76774980796219570276008071),(63,1148555359436914878),(66,68725584339004),(69,9408947493957323702462),(73,77078356160925530878091426),(75,50583642480708),(81,76473561164703735578198178),(82,7674638250120938897544),(85,7674714826158011154568),(86,155035032051733),(87,8043748802220791185540),(89,85232591066094431952338963),(102,3099287203109908037636),(109,7859209291242790887558),(114,92365956767829),(120,477437091677642772),(124,1126021967399051411),(129,118211795656837),(138,1004423675800354956),(140,1153060606586691772),(147,1013428127954239648),(163,563003286044188704),(164,2150183023526203407002657047592964),(165,3355779079),(166,127008023158934),(176,3837377684775725506565),(179,5111479213050492460134781961298005),(180,10773348923201055662084),(181,10773348927599370608644),(190,810742502202318980),(191,1026919682631073957),(192,1026915284316102788),(193,1026919682362613892),(194,1026919682631049348),(200,463926292795170823),(204,10847144907794660253702),(209,95668787273862),(210,126455515504774),(212,108312969494662),(215,8523395679382683566230),(217,1026940575633997924),(227,604186074354943536044875022504),(229,1564851),(230,73751411787513494880026761),(231,1153060608130326709),(241,57180443811881),(242,69826370846779),(243,68725181653069),(246,1806001728584532012),(250,549493036447842323),(253,9408979019154983493822),(255,102266259734690),(257,77380661402821426129911970),(266,9445800424966601416864),(268,141304223744096),(270,14610298741271156154444),(278,3355828239),(280,990910679573176468),(285,477436541921828884),(293,27490542460937),(296,68725651152941),(313,572013784035156009),(328,846777897163456660),(333,633901771793477300343650123924),(346,53881573187643),(347,1148557009576755388),(348,262474118076930293647676858374),(349,441397847687389234),(354,76774980764684476340158606),(361,4575269945379467411500),(362,1031430430090764457),(367,139100905914530),(375,1153060607593193645),(377,224851335888900),(383,1148524020670759074),(385,69825297276990),(390,56629010014249),(392,468430989316923400),(395,9076870068535266394199),(396,5839044670),(397,50583239688245),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(410,4612176961917619044372),(419,1031445275444158597),(420,1026937276964839556),(427,3837377684775725842509),(435,74357129229057803783684231),(437,4706088545150464891001834642219144),(440,9408947485158948569250),(442,1153061709319823535),(444,32040297760945562395926534),(448,7674710322558450933892),(459,1837526928123871308),(461,923326993851793540),(462,10773132750418941878293),(463,932334193106534532),(465,468429893160902701),(466,986377388634980484),(467,314468810091802611544410341380),(468,119860593524899),(470,1148541614937571488),(471,53332622811168),(478,1153052362061488304),(492,38387453479846891496267846),(494,9445602264933595545769),(495,125908847091925),(501,72241878047170970334658756),(502,1567320846489067599),(522,5704589317),(531,572024229395554336),(539,4501446957881608413234),(540,5152358503485001156863009313521732),(547,990910679573102740),(551,9261364524272049627284),(559,999917878962077846),(562,9002984002601855647877),(572,441403896880578610),(573,14757823148216879308818),(589,1044958823105216708),(590,9335151479123860553876),(639,9335097442526072946833),(652,32040297805993104481304652),(656,58830852235300),(666,57181517570055),(670,1062977070777794724),(673,2576128480483470568411442668683268),(682,3837386691975785865248),(685,495453140528185385),(686,9408947493955041632418),(689,1071984270166769830),(691,60480052568105),(709,68725584339012),(714,27204004159657834113449988),(715,722988418740655753939327975428),(716,1319612968828518444),(717,68726725238869),(722,1639370194458083372),(723,123315119636695131959779413),(731,9335097462319832473764),(732,1135037413527748780),(737,1153061707843354814),(738,1648378493358686254),(739,1648386740299874350),(750,1144045712428351662),(753,1040455223477846212),(760,6912720937),(804,69825297096763),(816,1153045212618465449),(821,56631157776425),(823,1153060608667254972),(825,46733271146546),(838,1153061708313116862),(839,125355601207437),(842,123315119524099093088845865),(852,213856219611140),(853,999903581619536019),(854,216055242866692),(855,218254266122244),(856,9445602263833815408807),(857,1751958533056086060),(858,222652312633348),(859,468429892288651341),(860,38085258972469627871150124),(862,127008023109777),(863,3285261),(864,4094124070),(866,3350799),(867,1148557009711120606),(868,32947139744651717431099436),(869,3318043),(870,3350811),(871,3318049),(872,3350817),(874,3252517),(875,1010191112170163812991679184928),(877,1013416031178530978),(879,3252519),(880,3285287),(882,1769972931565568044),(883,1751958535203831884),(884,1783483730447679532),(885,1769972933713313868),(886,1819512527466643500),(887,1842030525603495980),(888,1472735358306861132),(889,9003002017000365523125),(890,981902380337037398),(891,3285297),(892,1643872141999194156),(893,1153027620231151761),(894,7084378486153384591381),(895,9408978994413287415970),(899,864790090676346962),(901,56631627472937),(904,9371756706652786171986),(905,69826438225958),(907,3219781),(908,3252549),(909,9002857885867424514099),(910,4021840609817492029444),(913,3252551),(914,3285319),(915,3318087),(917,1806001730732277836),(918,1824016129241759820),(919,1783483732595425356),(920,14647120165776485146642),(921,14757800630218742456338),(922,15052948535398095282194),(923,1837529677708247086),(926,1148556459484610662),(927,122609976475774),(928,1148544912331382946),(929,218259904036963),(930,1153061709118496958),(931,127008492937429),(932,119860593524928),(933,32040076413534074370113612),(937,563007134804353069),(938,1153060608197394608),(939,3318111),(940,80273342496875),(942,3252585),(943,756685010740740136),(944,1026900988382969956),(946,954843394345042004),(948,2515281262251981704483688329297924),(949,105562915258500),(950,269901155104287026273338302525),(952,1134987379439861884),(955,1143994578694602878),(957,963850593599782998),(958,1035908187637710950),(959,1008886589873487968),(960,1040450275608494216),(964,810728206269186100),(971,262470492037476325643882905604),(976,7674638256168252850309),(978,77078355922228152618000549),(979,1220616),(981,1153060608197230779),(984,38388006931716396070641746),(988,3984965149811403989012),(989,130857387729111),(991,140203236540631),(995,3984965149812410720297),(1002,15089936610131060293671),(1006,3837377668281373466665),(1013,1013430876867526816),(1016,9335065928322052685958),(1023,67076786634771),(1026,125909182619784),(1027,9445804950009323200717),(1028,4026966036),(1029,9445746397716005191887),(1030,468400752277356561),(1031,9408852905718483189922),(1032,454896551270432809),(1033,9003002017000365129797),(1034,131400163344446),(1040,68723436593188),(1047,572024229798355023),(1053,262460819450183666109136388100),(1058,68726724976693),(1062,108307734503444),(1066,11073658933),(1068,8302034753247149424800),(1070,5704687648),(1071,101167217877125),(1072,846777897163497605),(1073,69827377741886),(1074,6308946005),(1075,563009333223923780),(1076,9408979010357816631458),(1077,1103494072113733764),(1078,5704745013),(1079,9408812373322977894598),(1080,811046),(1081,57181517430822),(1082,1071984270166614182),(1083,1153061708313116883),(1084,1007678),(1085,1013432525396541492),(1086,6308945971),(1087,507957),(1088,1153061709319676109),(1089,50583374045204),(1090,69827377725500),(1091,846776246486589580),(1092,53332622835729),(1093,76471790025018298937933876),(1094,138549270642784),(1095,106115691282594),(1096,495453140528439366),(1097,9408979022452780179644),(1098,51682885673030),(1099,1580821749363753036),(1100,1108012515215138985),(1101,77380587633839737786450082),(1102,128105990357032),(1103,9335151507164830122180),(1104,468400752277233669),(1105,1040450275608510614),(1106,69827377872990),(1107,3557064724),(1108,69826371108951),(1109,968383332164452484),(1110,9003024536647971258573),(1111,69827377872958),(1112,9445881522748867313852),(1113,122060287959175),(1114,1026943867390058592),(1115,9113790554088039424148),(1116,869296994543542434),(1117,9445602263833614033056),(1118,1153060608197492924),(1119,139104663273524),(1120,32039854985043497118449708),(1121,6936804533563641110676),(1122,9445881513402212679855),(1123,47834460618772),(1124,9002979499002228670612),(1125,9002857885867424759941),(1126,1148557009979408565),(1127,633901773675207329297907171490),(1128,1139529467276443796),(1129,122602056712224),(1130,1022420481855627428),(1131,140754468577468),(1132,981897982156251301),(1133,118761551667347),(1134,4094124082),(1135,52232641462351),(1136,69219120699700039325655188),(1137,468430992873914404),(1138,1153060607592603709),(1139,69825498669118),(1140,46733808074805),(1141,1153060609606820021),(1142,1144045712428294318),(1144,9445872504002324045993),(1145,869295894495019144),(1146,118761551667348),(1147,70125667413847194112098324),(1148,1044961022799683748),(1149,74357940935341591244529842),(1150,1652879343401680972),(1151,33551602663466231273193518),(1152,9445881522749001547998),(1153,32039670540121858879045636),(1154,77380661402821424921804962),(1155,1139514621721690274),(1156,9002970490152766119957),(1157,130300517498940),(1158,4026966052),(1159,32040223973969267557703684),(1160,14942434715138039472204),(1161,16980336855),(1162,4161183782),(1163,69827377856604),(1164,9445602264932790042685),(1165,77380034150470326601253037),(1166,1153052362061512877),(1167,9408974512256620175567),(1168,101716705206406),(1169,1148555905367113890),(1170,1153027619828400290),(1171,114905475416096),(1172,130300517498972),(1173,67626139820052),(1174,1153027620231151800),(1175,414377898519330836),(1176,9445602263833211363488),(1177,77380550686333686760472748),(1178,2751725585),(1179,563017029805252677),(1180,81919790981188),(1181,1040433780048076967),(1182,990895284665188492),(1183,5704687652),(1184,563000534983155732),(1185,468430989384081446),(1186,9408965512754617892927),(1187,563009333223923732),(1188,14610393321811267543116),(1189,869298644079460514),(1190,103915996954786),(1192,68725651431484),(1193,563003285440069692),(1194,1126021967399051474),(1195,140202498285778),(1196,9002839869819446468756),(1197,46732801359908),(1198,1148557008100319422),(1199,572010484829167686),(1200,9408965512754617868478),(1201,1148553160883396798),(1202,53332421550148),(1203,963849490866184201),(1204,1220640),(1205,468412297619251205),(1206,1564710),(1207,434214),(1208,679974),(1209,5839044646),(1210,8560320698775009263749),(1211,1144034165945630846),(1212,29139205685253),(1213,869299194305118384),(1214,990895282853150867),(1215,7674638263316085088398),(1216,68725651243059),(1217,604181237950603217833564741682),(1218,9371909852130196578344),(1219,1148553160883421371),(1220,990912327162527892),(1221,999887088206897294),(1222,81919790981202),(1223,38085074455495893823635532),(1224,113260906021007),(1225,5838544903),(1226,990910679572062229),(1227,486445941139071012),(1228,1004420928631717972),(1229,609133602681335011797570863156),(1230,495453140528324678),(1231,633902376256405123706014400657),(1232,7674638264415596716168),(1233,74357239914028594649227462),(1234,1040455223679320279),(1235,106115557081250),(1236,9445881521099733999809),(1237,9003074083391569952837),(1238,7181320242),(1239,563003284902903825),(1240,1747442840008957956),(1241,38387490413869084560539692),(1242,69827377856572),(1243,9408708773487171616928),(1244,9445746396616225038496),(1245,9445872500154570481824),(1246,9445602263833815302304),(1247,9445746394417134698656),(1248,1076417492459208774),(1249,1139548161054613685),(1250,1126004373065261234),(1251,465518653890678143862354952284),(1252,9076843046387409870919),(1253,990895284665188500),(1254,436895898266763281),(1255,1153060609606852796),(1256,140203236311206),(1257,9076843046387410083975),(1258,604184865318294815096062640276),(1259,1153052361860325552),(1260,9408911461862038323366),(1261,9408852906269715513494),(1262,127008761372838),(1263,127008962699430),(1264,936845490254913671),(1265,1153052360450637933),(1266,121501874036756),(1267,9408965512753543241791),(1268,8117414159882596286597),(1269,56631627399206),(1270,1071978770998018193),(1271,106115355779234),(1272,1098981675520925859),(1273,9335065929974743187604),(1274,68916889132195395157622932),(1275,1139516821281816738),(1276,9076870068535266418886),(1277,77380661402821425928437922),(1278,9445602263833815285905),(1279,563017029469773901),(1280,77380587539282838314983444),(1281,77380661402821424854696098),(1282,4612172464368527310884),(1283,1098984424299995299),(1284,9445881522749001416894),(1285,869296994543485073),(1286,4949472500775113761823840770670740),(1287,7822234720708013883476),(1288,8523702366),(1289,563007134804648013),(1290,1148555356550946997),(1291,311315),(1292,137997098778716),(1294,68726725247067),(1295,968371786755506323),(1296,14429888659),(1297,53198897996225465208152199),(1298,1108004270019068111),(1299,8523595838),(1300,572024229395554366),(1301,490942942623146004),(1302,74357498236005667501834374),(1303,1044953874766020741),(1304,70126110225840185393381574),(1305,1318932),(1306,507923),(1307,73752444949314404689027219),(1308,572010485097603104),(1309,1153061709319692478),(1310,9445881522747390746814),(1311,679998),(1312,9445872510600199241915),(1313,8191210140627239051399),(1314,103912238317660),(1315,140204712845505),(1316,1139531666433941652),(1317,468430989316923428),(1318,68723436593172),(1319,69823657410009289765077124),(1320,8523595835),(1321,1318928),(1322,468430992672604201),(1323,1153061705292308575),(1324,9003002018649834406069),(1325,77380587633871627382005948),(1326,1148536666665402575),(1327,1139529467276443853),(1328,1144020420103487504),(1329,7674638256168252801157),(1330,8523227183),(1331,8117490733720645304465),(1332,936845490254913669),(1333,121501739794452),(1334,9445881489759759892640),(1335,1139542110049312935),(1336,936844940499099788),(1337,1108007568553975958),(1338,16912310332),(1339,3910984495093021786156),(1340,1153061709118619823),(1341,7674710322558450933896),(1342,68726255427661),(1343,6912622599),(1344,262474420308403212803259908100),(1345,4649056922774018572332),(1346,139104060448961),(1347,8389484636),(1348,486445941273698340),(1349,6571768138067424790125688861827108),(1350,68726054076475),(1351,807170154911494033511581073447),(1352,4095636590559383044100),(1353,68725651243067),(1354,9408965508355497582782),(1355,69827176046639),(1356,1135029716073300092),(1357,1148538315999994054),(1358,140203236565190),(1359,8412683654553561759844),(1360,990861195576434740),(1361,1148524020469465248),(1362,554003234286264358),(1363,55531511914501),(1364,4575283472122610548780),(1365,959375034069352613),(1366,2751725575),(1367,140200686092464),(1368,1153045214162182304),(1369,9335178535360133865692),(1370,1153060609606852828),(1371,3984965149810598518789),(1372,3911115112128344326160),(1373,1148544911525945506),(1374,9445777926760882086064),(1375,3099395315889445421062),(1376,1139536614974324900),(1377,17248010364),(1378,1067410293204492356),(1379,401455),(1380,2576175538225075449395465706487852),(1381,549493036112388155),(1382,1139534412930908308),(1383,1031445275242807444),(1384,14610384314611744284750),(1385,495453140528439343),(1386,633902074024950215651345022992),(1387,126459138875433),(1388,1139536064882180192),(1389,9445881511203122577584),(1390,486445941273698372),(1391,184724061036560),(1392,468429892825489444),(1393,2515281262251981704483687591100420),(1394,139103590449316),(1395,7674638263316085088392),(1396,9003002018100078477460),(1397,1044943978355630216),(1398,9003002020299101733012),(1399,9003056068993060610221),(1400,9003074085041173471396),(1401,14160740439),(1402,140204712829121),(1404,9445881505703014105250),(1405,58337681405932864185581713),(1406,1031448024491663570),(1407,1153051262550024368),(1408,1153061707440644256),(1409,52232909922324),(1410,131404458352765),(1411,46734747664437),(1412,140752589611201),(1413,15101255873),(1414,75566940623003906559590578),(1415,9003002018649834406021),(1416,544758000333941088814342766726),(1417,67076786634805),(1418,1153061707239112879),(1419,1153045214564942039),(1420,120960776315013),(1421,9445872513900345000129),(1422,9076870068535266394319),(1423,1148545463832297679),(1424,1153061709118496990),(1425,140752589668572),(1426,53332488618001),(1427,1153061707440578750),(1428,8523368657784919343254),(1429,1031443076219551892),(1430,70126147096801536703266948),(1431,1153060608667254977),(1432,9408979024102047621308),(1433,8449478083853298245780),(1434,9445872510600803426485),(1435,139103053545568),(1436,1153061708313141438),(1437,140754602811582),(1438,626467785988668793330532401328),(1439,70125593703468927250366550),(1440,9002984002601856114836),(1441,9445746397716005126337),(1442,9076798002144061571207),(1443,8191327264457945694343),(1444,9335151507164830122148),(1445,1153045214564942040),(1446,572010485164728400),(1447,9445804950007913455761),(1448,1098996520874180756),(1449,139102651064525),(1450,1368126),(1451,1044953874698895496),(1452,118761685901447),(1453,4564057206446336809721012212007047),(1454,15101255815),(1455,1031430429688012948),(1456,1153045214564941984),(1457,46732801286149),(1458,9445795942808658911401),(1459,8449437547608159887508),(1460,123314344747337198741340236),(1461,22542136016913),(1462,9003002018649833898131),(1463,9445804952206936891567),(1464,1031443076219043987),(1465,9003056070092773687460),(1466,8302025743848535875744),(1467,1153061706366836926),(1468,8560329700476370673860),(1469,1071984270166909094),(1470,1013431976714764496),(1471,1013431976446263501),(1472,923334691372802184),(1473,53881573171238),(1474,68726725247027),(1475,1153061707910340784),(1476,1153051262549876912),(1477,9335151498367663227076),(1478,125908511531215),(1479,1062977070777794597),(1480,563003285440184388),(1481,7181320245),(1482,1044958823105200264),(1483,140204712960220),(1484,1648386740299874343),(1485,9335178535360133562461),(1486,8449437547608159846548),(1487,6308945958),(1488,981901280825409620),(1489,1148517422661386385),(1490,9076843046387410346119),(1491,5839167558),(1492,9408911461862038323398),(1493,98531217871284161563123718),(1494,1148545463832068262),(1495,38387305887874955239481388),(1496,6509699080),(1497,1148541612991152304),(1498,139104060408001),(1499,1842018980395655174),(1500,1135030815786934396),(1501,6308945982),(1502,633901773896676362166604251298),(1503,30829305680793252013326340),(1504,563000534513369133),(1505,47834259144711),(1506,17249050720),(1507,9445872482560639369376),(1508,140203236565207),(1510,9335097462319832539309),(1511,125908511531156),(1512,140204712976574),(1513,1153061705090981983),(1514,572025879535558743),(1515,563003285574426644),(1516,9335052399378812420148),(1517,495452590436589606),(1518,617050326306177060),(1519,9261364524271848161428),(1520,16912310364),(1521,1153045214430666912),(1522,77380624464302782478155950),(1523,139102651064468),(1524,1153060609606852801),(1525,16980222145),(1526,9999654948),(1527,59380540940324),(1528,463926291520102436),(1529,55528894308372),(1530,15053020599040051159118),(1531,463926291520200745),(1532,6912647209),(1533,454892702778163205),(1534,468430992672546863),(1535,9445872504002324045969),(1536,140754468692149),(1537,454892702778335252),(1538,5839044627),(1539,1153045214564942037),(1540,140752589594817),(1541,15101239489),(1542,1144006672785416293),(1543,38085074460002242498510924),(1544,76771438557433324471173196),(1545,563017029335531597),(1546,77078245480481981489201327),(1547,981897982155816976),(1548,9408852905719624155286),(1549,1153045214564819104),(1550,9445881507354093674656),(1551,69826371084375),(1552,8523726910),(1553,3763487110841554223108),(1554,314468810017979606455237853228),(1555,1022438075987951764),(1556,32038674249289996760563716),(1557,201761591705604),(1558,8412679160296561352741),(1559,1071984268623061157),(1560,1475820599486753849348),(1561,247606143699950350403966746630),(1562,1008926177124515936),(1563,32039854985043494433767428),(1564,139103590645953),(1565,60480119693350),(1566,60480119693353),(1567,69825901010991),(1568,140203236565158),(1569,71939646596761015184359593),(1570,1022421581635739802),(1571,9335115478367811158180),(1572,6509895697),(1573,14647097629632178044934),(1574,563003285440184340),(1575,1099008066820260036),(1576,572025878663061566),(1577,5704687624),(1578,1564725),(1579,1157564204535513140),(1580,9445881521099197178046),(1581,11073396756),(1582,1071984270166507591),(1583,262474420308416725801299705877),(1584,69825498636358),(1585,32040223973969267557703701),(1586,9261364533069216522436),(1587,98531291680769657035685929),(1588,9113790580479540109508),(1589,15089900570890291265540),(1590,1099008066954502340),(1591,572025878461669447),(1592,572025877991931983),(1593,1416267481563032167379261100758977728989462591),(1594,1010191112317746775529590767694),(1595,6641575533349660557364),(1596,747666814557536356),(1597,123709890871488),(1598,436901396496424980),(1599,3837314625581896466439),(1600,1765480327390117934),(1601,139103322226881),(1602,626471413061253009550160543838),(1603,30830486412042050748956678),(1604,1071983720276738214),(1605,12027628455864977121286),(1606,32040297783470157602545670),(1607,8301904129064598519968),(1608,65894058146388948185825332),(1609,58337681405931763063046268),(1610,1436703261813415940),(1613,68726724984883),(1614,8191165085937522491444),(1616,76170370343991457789018236),(1617,1035947774888738918),(1618,262474421895012378518772949070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753601,get4 s2753601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2edc14ec2711785 0xc9c17082fe91df 0xbfc190494f864a 0x253c129825d1296) (w 0x161431a89d4929f 0x4ec4a749d582e6 0xcc434d89d50f66 0x394153841b1722)) (q (w 0x2d7c4234a1b817a 0x10fc07280bd1436 0x2f44ea4a1b8836 0x21245c88bd70662) (w 0x59c20d8a1b10b6 0x20d250dc0e5054e 0x18d45034af796be 0x2bdc34e894f0f66))) (q (q (w 0x39405e82a70276 0x2f45af884895ef 0x3940b38af716bf 0x269a50dc8831436) (w 0x9a43468aaf0ba2 0x1e7c57bc3050d36 0x1c4407284c10192 0x324250dca1b0836)) (q (w 0x220a5e5c0150022 0x2e743d94a1b9436 0x14f25cec153029e 0x32462c2816f0b5a) (w 0x252c45c83010649 0xa624a5c2d51666 0x14f4313859d148a 0x10f4198889d0a7e)))) (q (q (q (w 0x1f140b98801017a 0x106c383863503c6 0x220c0b38a1b0ff2 0x18c4172871a82cf) (w 0x32946438bd91786 0x2f420d843d08ae 0x32945ec471b8182 0x1c6e072871b054e)) (q (w 0x1c6c14e8bb718e9 0x131c26188830836 0xa6a38dc4c102ce 0x2be214dc631140e) (w 0x1a5c09d829b0f3e 0x320c3f1429b817a 0x286c153829a9437 0x10fc06480e50982))) (q (q (w 0xa6e0b3841b0e36 0x223c38dc8b90639 0x5b413d813b148b 0x1f0405e8291052a) (w 0x18c41728883054e 0x59c20d829b0e22 0x2e7457c429b81ca 0x1f9257cc697054e)) (q (w 0x2f40648af917d2 0x1a5c32580e50982 0x2be60b3829b1106 0x2be43888b5f087d) (w 0xa6e20d80e50536 0xa543d2827b1171 0x18c417289f10522 0xf7637f83dc8e23))))) (q (q (q (q (w 0x1bfe00680150ebd 0xb944f8869707b9 0xb9445d43dd8c62 0x321c652889c8f4b) (w 0xcc402989930716 0x106c21e84570696 0x32943fd4af98182 0x1b41c58581113a)) (q (w 0x2be407581350f0e 0x10f422b83310696 0x131c26184711106 0x1f14228843509ee) (w 0x1fda44ec41b03c6 0x1c1c44e821911d6 0xa6c401864b0836 0x29e4501416782ce))) (q (q (w 0x1c1e1848b148537 0x22da44ec30903fd 0x30463548b78c1a 0x23ba475c41b0fce) (w 0x180c14348ef8836 0x2cce2bd8b7295f3 0x2d7e00680111941 0x1fb25b9c5510331)) (q (w 0x2be432f4be98192 0x16142d4853c95f3 0x321e09e850e98eb 0x305631c83091829) (w 0x2bfa64bc5bb0d19 0x264c5714c998b12 0x11d464fc0c701d6 0x131c24884fb0926)))) (q (q (q (w 0xeb2650cc7d02ce 0x237c6074ca5827a 0x125c23a841b11bf 0x5144a74ca782ce) (w 0x1304652494f8d3a 0x59c653883d0912 0x59c24488cc994b 0x23366508ca50c96)) (q (w 0x2cce31a81731665 0x11d42498497181d 0x32865d383d502ce 0x13ec2488c9f18f9) (w 0x31f65d383d508ea 0x328463e813d0fc5 0x31f43f183ad02ce 0x59c24484c11942))) (q (q (w 0x15407543ad919a 0x95412f81fe919b 0x32962c481d7193f 0x9435780b31469) (w 0x9c4477828b0882 0x2ce366841b053a 0x7fa078c0f10475 0x44403986cd81ea)) (q (w 0x1cba653c2df022e 0x131c5fa84910166 0x32a60b38475075a 0xecc3ad8bb70881) (w 0x2ede23a8c0f09a6 0xfb43a880b30e99 0x106c14e8475176e 0xeb40b38ca11952)))))) (q (q (q (q (q (w 0xeb65b9860a8167 0x1fba1f6c0f50e35 0x2f421d80c90872 0x59c2448c7d01e2) (w 0x2ce0598ca110b6 0xc8a0b3c6231385 0x16241c5443984d2 0x1c6e30a89c48877)) (q (w 0x1d22059c0b310c9 0x13d43a4474d8952 0x105c3c249c389da 0x190e321847e96e7) (w 0x2ede20985890bf5 0x66237fc0110dfd 0x13244324c0f8456 0xb42650c0b318fb))) (q (q (w 0xce42d0851f1596 0x190421e8917110a 0xb8c1f681108a3f 0x122417a8c73173a) (w 0xfc303851f054a 0x31c09d82f31786 0x39420d84570182 0x1cb438285a7017a)) (q (w 0x27fc26786e70e2a 0xfb605984cd0c82 0xa946398b670ff1 0x2f0c01f826f0c0e) (w 0x115c06080c705e6 0x106c05e85a707da 0x19044ff84cf01ca 0x3d452243ed8166)))) (q (q (q (w 0xfb61f680f0948b 0x310a565ca450221 0x2b2c4d382d70b9a 0x12241528baf0402) (w 0xfc1a5851f0b02 0x31c47582f308ae 0x39420d80bd0182 0x1f8c0a085a70f3e)) (q (w 0x1cb438287db1942 0x27fc26786e70e2a 0xfb405984cd0c82 0xb2c48543ed81e2) (w 0x5cc28d82990a76 0x160463987f90c6a 0x1fec152826f0c0e 0xbcc635803f1786))) (q (q (w 0x115c05e80c1018e 0x133c20d82a701e2 0x2cc2d3864113fe 0x176403c800c9217) (w 0x3cc0ff8c430f12 0x45c08880f501ee 0xc545b045d98f3e 0x12245d782010bb2)) (q (w 0xfc28f82a50b02 0xd2c17988eb006a 0x115c05e80c1018e 0x1f8c3ed814101e2) (w 0x169c38287151216 0x27fc1f6872d0dce 0x3284072841b0c82 0x2cc26784cd0982))))) (q (q (q (q (w 0xf1c133807c862b 0x223c565810d063a 0x5b40b883c7948a 0xb8c09d8291029e) (w 0x59c14a43ed817a 0x1fdc400863105e2 0x1e920b3c0bd07da 0x59c07843ed8d46)) (q (w 0x59e0728ca1062a 0x147e3ed8a1b0fd9 0xc542608ca102ce 0x1f420280a882cf) (w 0xeb203ec16d0392 0xa84151867b05f2 0xa640e6807c8393 0x4404781c904de))) (q (q (w 0x1ab41cb86dd0756 0xa9c3b5803505e6 0xa8417a813080fb 0x340ff826f0122) (w 0x1e403b80e30532 0x3cc03e800902e2 0x45c08880f501ee 0x18c41788b37027a)) (q (w 0x200405e80c1018e 0x2e9c07887f70f46 0x78c20d8451054e 0x2cc26784cd0982) (w 0x130418a81670a3e 0x1de4328ca101ca 0x77203cc6a50cc1 0x5cc16a85871172)))) (q (q (q (w 0x23e12e888e80fb 0x39606080c705e5 0xa1a0b3c51706ad 0x100c28741718416) (w 0x1a7c40041cd8d3e 0x18b463243158d4a 0xd5e55a85850b52 0x1c9c305855106a9)) (q (w 0xa8c15086e30cf6 0x78c5d384cf0392 0x106c14e82710166 0x26a03bc86500ee) (w 0xc8a059c20d040a 0x1b6c3fe41c993de 0x1edc33f84c91072 0x1dc3e9858f0b26))) (q (q (w 0x83603b87e903c6 0x196c249894f1071 0xeb62c987b70b1a 0x214c244898d0e21) (w 0x106c3fe83ad1542 0x215c3f481e30fa6 0x1ff2106c077041a 0x78c3e987e9054e)) (q (w 0x2c4a0f1c077041a 0x1dc2c885930836 0x83c53b407783c6 0x1e8a106c23303c7) (w 0x10407143ad940e 0x218446183c681c7 0x17342b043c785c6 0x7fc4918a148a3f))))))) (q (q (q (q (q (q (w 0x9540cd81da8b4f 0x176627281cc83b7 0x7fa330c03f1845 0xa54148827b02da) (w 0x131c1a684588cf7 0x1c46079812e8db7 0x523d2c1950aad 0x1f6a430c4a30966)) (q (w 0xdc61848c385d6 0x74c0e880a891d7 0x74e2ed869083a3 0x2d2a485c037177d) (w 0x2414501494f896a 0x174412a89d6920b 0x16ac19e853c931b 0xb9c2e8893293af))) (q (q (w 0x12c45e54a03934e 0x16ec2b14a078942 0x183430c853e942b 0xa8c1ea8660948b) (w 0x2a8620d845710ca 0x225610e8bab1129 0x2302565c1870545 0x110259bc497091e)) (q (w 0x8ac54144418a46 0x21fc5a5c2a30a47 0x1be637c85a496cf 0xe225cec0c91105) (w 0x43a5d5c0530696 0xb3c5414c3181ee 0xbd409983209887 0xd441a68c3698cb)))) (q (q (q (w 0x30a60cb8c28986f 0x5a250ac34b1429 0xbd448c41698b32 0x31ce10482d28b33) (w 0x187405d4ca18562 0x32ae16f866c9953 0xc823a6c4bd0e99 0x1f0409d8925011e)) (q (w 0x150e0ae8542811f 0x224a467c239119d 0xfbc5044cad85d6 0x2daa504c64b0d12) (w 0x223c1914b6b826a 0x32c6165828c995f 0x239614688e50f71 0xe22659c5cb0ac5))) (q (q (w 0xbfa65ac0430692 0x27140ff4cb78b62 0xbd451983209973 0x9c4144887f0596) (w 0x32dc4584cbb8192 0x172c2fd4cbd97a2 0xc8c4e289ee997f 0x330e11b85629983)) (q (w 0x17245e88cb70be9 0x5ec29f4cb79576 0x12c2b243438686 0x15cc25a87cc998b) (w 0x2e2446c4ad995b2 0x14e432689ef067a 0x15cc41a4b898a76 0x18b45a44cc78f9a))))) (q (q (q (q (w 0x1e742b987b31693 0x33262b5814f02aa 0x273c3d5861f1711 0x21225c4c5a90c5a) (w 0x2e2465b8c0d981a 0x7ee2eb81fa9997 0x2312666c5d70ac1 0x273c16c89f713de)) (q (w 0x1ed42b58ad70b52 0x15cc3e142d98c96 0x15ac66548c58fca 0x214416c87d09997) (w 0x1e745c487ce85b3 0xba417f81fa999f 0x160c5c441fb93ee 0x1d5620987549713))) (q (q (w 0x3322668cb891069 0x332c16c4cc9834e 0x15cc6418cd099a7 0x13246694cd59992) (w 0x33242b881a719aa 0x2d82664c4c100ee 0x2192669c14114d6 0x223c0e44cc99992)) (q (w 0x33261758cc899ab 0xc8c20988f1111d 0x5144fa8acc91e3 0x27d63e680bd15b2) (w 0x91428f8bb7106d 0x189c13d81ff0d62 0x22dc148829502da 0x9a418f8631017a)))) (q (q (q (w 0x15b416c46b1854e 0x15ac3ce8ccf1996 0x2b365c4884885b3 0xaac3e681411379) (w 0x286e0648a1a95b3 0x1dc4538529118d 0x2d842e58a068a53 0x1f9c3f18141176e)) (q (w 0x332456c82690a52 0x219426084c91436 0x23c256cc0770ada 0x333c66882690282) (w 0x1f344fa8cd291e3 0x1ac451988ba93eb 0x13042b5841b13ea 0x1dc2b6851d0992))) (q (q (w 0x1dc2b588f115b2 0x1ac643284c91992 0x164c2c88b130fd1 0x23c620d80f11177) (w 0x1ecc316884d0a7d 0x15ac3cf8a1b0a52 0x53c26484c100ee 0xa9c4f8484d82aa)) (q (w 0x1ac43ce884d0c62 0x32ea358c8651992 0x213666487c30556 0x130464e80c911e1) (w 0x15b435888650cae 0x2bdc56648f180ee 0x213435888650982 0x2cc4345484d91e2)))))) (q (q (q (q (q (w 0x21fc5ce82f50912 0x21343e0879f0c96 0x213635888650982 0xa9c1ee82a7011d) (w 0x1ac4426807705b2 0x29ac1ab408f9992 0xb6620d88c70662 0x23e35082eb011d)) (q (w 0xd5e2fa85cd13ed 0x1d221eec7ab13dd 0x273c2fa864d0b96 0x14e410b82110232) (w 0x16a428d853b038e 0x15c43fc87fb0c5a 0x4662b581a70ae6 0x32ca294c0c90a51))) (q (q (w 0x14a43ed46b186b6 0xb643fc4529811e 0x1dc08c87c50a52 0x46604787db0192) (w 0x18e40ff893b1999 0x6740e086fc85b3 0x172c35885fb038a 0x300446b874907fe)) (q (w 0x7061ff8cbe833b 0x102c0e2c5af0bf9 0x193c64f81c10e92 0x19b2294c7a30c9a) (w 0x14a4318819d13ca 0x15cc3e2856d0ff6 0x23c03b81190ad6 0x17ca0cec11905e2)))) (q (q (q (w 0x7fc3a485cd07fe 0x1e8c4e787ab0c9a 0xdb466145298b52 0x241c2e685f30bea) (w 0x2f3429c833d0a52 0x1e8c2b887fb0a36 0x14a62d486310ad6 0x17f4537837b1949)) (q (w 0x241c16e82550bea 0x31d429d861f139e 0x16a429487c502e6 0x15ac3d1819d0ff2) (w 0x464318808f00ee 0x2b0c63e8bc4811f 0x25da047c657011e 0x7fa08cc5c90b96))) (q (q (w 0x96c4d0419d8b62 0x1bf62e58b1c8a53 0x19c23d5c56f1511 0x2852426c64d0952) (w 0xc1c44e48f1830e 0x22765fc8850860f 0x14124d0c57715e1 0x12f433449e587ea)) (q (w 0x13b437f45b58b6a 0x19a430f81c693eb 0x286e2b387e6838f 0x281c28689bb10f5) (w 0x13b4651487b9562 0x28ce0ac82869377 0x275a4d2c46d1349 0x15f435849d78b06))))) (q (q (q (q (w 0x29ae31a8b348d63 0x49a4d4c69d1351 0x18d41a14127827a 0x1d5634f87548687) (w 0x16d237ec57d0df9 0x13cc43445b58c5a 0xc462b8831090d3 0x1f2445c6571115)) (q (w 0x25342d3407d854e 0x263634c898c8b4f 0x19ea537c69b196d 0xa9c1e3467b93e2) (w 0x2a263aa8b3c878f 0x80a4a1c1951285 0xa9c4a54203860a 0x280e34d8a029297))) (q (q (w 0x11241bf837d03b5 0x6044f8827b03fe 0x14dc58880090436 0x188c3388629089a) (w 0xa4431884bb052a 0x73a0edc2f101b2 0x4ec1e341cf94d6 0x80e34d820286fb)) (q (w 0x14221bfc2eb1405 0x6721e3c4db0942 0x676336866f0c9e 0x174c2fd453785be) (w 0xd741c449f187fe 0x227e2c1889e9407 0x102620483fd0019 0xb22458ca5b1161)))) (q (q (q (w 0xd41bc40fd81fa 0x5760ae828a8593 0x1ac40e082370345 0x240068a5b8afa) (w 0x2b36029838894d7 0xc240e94ad981d6 0x198415241d389ea 0x28d420d80c708ae)) (q (w 0x1f3c2b687d08cc3 0x15c441b4af195ae 0x15c44284b118f9a 0x132422a4b138fb2) (w 0xff61fe8b74963b 0x2c84598c4c110c9 0x19862678660966b 0xb6211dc8650476))) (q (q (w 0x214216ccc9f1236 0x1f9a48dc8490ada 0x20da59ec7e50ada 0xb2c48648b5916a) (w 0x131c4c98c2296eb 0x19863308864973b 0x18c44838a4103fd 0x1ecc2b687b49483)) (q (w 0x1f042e489d8979b 0xcba4ecc15102aa 0x31d60088015001a 0x239264ec3d706f1) (w 0x193433448e582be 0x129425b86fe994b 0x34421688d09967 0x13042648bd891a3)))))))) (q (q (q (q (q (q (q (w 0x2cbe25d8b2e97b3 0x17ea449c1fb1125 0x13fc13689f70b9a 0x32ee0178446996f) (w 0x1f0420b857d196d 0x12ec3b24cb78f36 0x32fe009800b001e 0x14dc661c2590645)) (q (w 0x1a843e24cc985d6 0x33362b987b89997 0x333e03880d7022d 0x23e2668c0890261) (w 0x21ea669c51b0af2 0x233c193487b88de 0x8e40ff48cf8642 0x33662dd88a899af))) (q (q (w 0x25d628d817512e9 0x2aca66dc0391845 0x297e2d78a5f0c42 0x30842dd8c5d0631) (w 0x16040ec4ab396aa 0xa8c074818700a6 0x1f6c13888a702ae 0x108c5df41d98552)) (q (w 0x108c4d686e496ab 0xac40cc8bbf0dba 0x8ac00d89930412 0x21fc15180e91012) (w 0x21ea610c271114e 0x23c4454487b8d46 0x31766308b9f11e3 0x4cc43d87e317b2)))) (q (q (q (w 0x23c3ef854501ce 0x3376068878890f7 0x30842c0887b03b1 0x282266fc545034e) (w 0x129425b8bcb060a 0x1fbc34b86391126 0x1f7c3cf88bf19be 0x23c0d381d91842)) (q (w 0x92c61041d98a8a 0x21ea125c271114e 0x3a412587db0afa 0x7ec4cf487b8a8a) (w 0x1f6c43d87ef0d2e 0x1f0c3cf805d0f0a 0x3a407381330496 0x7662a281d90556))) (q (q (w 0x2d52125c0d112f9 0x2eec5cf845505f2 0x224e2648c5c90f7 0xf8c12386cd025d) (w 0xfc22c46cd87ca 0x32aa4cfc2a312fb 0x27ca504c62f0976 0x2f8a5aac62108de)) (q (w 0x336a62ec4ad027a 0x31422c88a907ae 0x233a655c4c9017e 0x2d5433648cf828a) (w 0x73609e81cc96ab 0x12ec326842b12a9 0xd43f887f699b7 0x69c2bf8bbf1126))))) (q (q (q (q (w 0x23c3f987a30a8a 0x1fdc5e28c5c8fe3 0x15ac1eb8c6699bf 0x132444984591152) (w 0x1c84376820519be 0x150c35686b5050e 0x1ff43f887c5031a 0xa8c17c82f70fe6)) (q (w 0x9c42a2808f10fe 0x1fc605e80c5017e 0x1f6a633c57d1565 0x1dfa3f8c1d90fe2) (w 0x18bc226824b0682 0x320c40c82eb0976 0x318422c81330982 0xdc01f841901d6))) (q (q (w 0x69c5df8035053a 0xbe413882a3011e 0x5640a44c8390fe 0x1a8c467414982be) (w 0x95c653415985d6 0xbac49648cf863a 0x320c155887f05ea 0x2fc06280bd0a8a)) (q (w 0x24b63f886a103b2 0x21ee5cf897d10f5 0x12b435082eb16a9 0x2f42bf88930fc6) (w 0x25f604788bf0fbe 0x5663cf84ad02b1 0x4fc17584bb119d 0x2eec3c282f5119f)))) (q (q (q (w 0x1f7c05e8bd91892 0x1f8a5aac79f011e 0xaac3e18b5502b2 0x24b43ef88bf12fa) (w 0x7642a2808f0fe2 0x1fc61d4832a82b3 0x50c187897f111d 0x5261388148925b)) (q (w 0xdd632583751411 0x86462e87af107e 0x13045dd497d82b2 0x2d565e88b2105ea) (w 0x8644be88250c96 0x115a10cc159011e 0x2efa4bec455173a 0x2f6614e8b9d8456))) (q (q (w 0x2b8a565c2711595 0x2b0c65b43cf879e 0x264c07581351006 0x233c4014ae38cae) (w 0x69c62482ab0f36 0xbd41158ae3177e 0x1f04138887f0546 0x3140ac80bd0a8a)) (q (w 0x76610c81d9017e 0x7660ec8c5517a1 0x2094325869316a9 0x7660ac808f03b2) (w 0x13b427a84b71795 0x2f445908a79177a 0x18e4325879f0d26 0x1fbc04788bf0fbe)))))) (q (q (q (q (q (w 0x115210cc1d902b2 0x22fe26684b78842 0x14dc467c3011991 0x29e621184548a6f) (w 0x2b8e17c81891229 0xee61dc83e50021 0x29e434a822b0ddd 0x150c2118a17146a)) (q (w 0x2024104827117e6 0xf96138814b114e 0x16740af89971021 0x150e55a8669106a) (w 0x23943ee80bd1025 0x265414646958c5e 0x1cda409c15f0fba 0x16c466a47378dde))) (q (q (w 0x2656336866f0c9e 0x26824cbc59d1355 0x9c440849ab8c5a 0xa3413a8abe96ab) (w 0x7ee0fd8cbc977b 0x22044e187071411 0x220657a87a30c96 0x26524e1c57d13b1)) (q (w 0xbac31784bb0276 0x1fba504c7c1132b 0xbfc0494c5d839e 0x12ec58d409385d2) (w 0x193455a4b1b8c5e 0x1a5431085429907 0xcc43e345438c5e 0x18842ce844d0d2b)))) (q (q (q (w 0x150c165866d0cde 0x150e31788e5017a 0x18bc22680bd1401 0x239626c8b208cdb) (w 0x2f8c4f9813312d1 0x6724f9c4ad08de 0x1ebc4ca419d93ee 0x2cee1828b3a9403)) (q (w 0x12b40ce8141119d 0x5045e348cf8c5e 0xa4a5e3c87f05ea 0x53c0a982e5054e) (w 0xf1c52f8748994f 0x12b4317846f0826 0x1b7e36f8774878f 0x73625684e50399))) (q (q (w 0x3aa3bac18f12e5 0x25ce43f82ab18ca 0xc644ce82f5192d 0x3196237880a94bf) (w 0x290264bc3a90659 0x130422c42ef85de 0x27da52fca5f1483 0x73c3f14cb784b2)) (q (w 0x335617a8bd2997b 0x1f124ddc4f51375 0x265266fc79d132a 0x2302670c7f90f66) (w 0x12ec2a14ce3845e 0x26522a1c7cd198e 0x28244014cc78f3e 0x25cc3fd48819102))))) (q (q (q (q (w 0x204416581591956 0xa041388bf917e6 0x25ce0e787da82b3 0x337c0ac81cf198d) (w 0x220466f815912e6 0x150c41a415999c2 0x5660ac8cbd02b2 0x19b22a1c57d0381)) (q (w 0x19b655a8621067e 0xb941748583038d 0x71e45e85a90c5e 0x19b40e382f10fb5) (w 0x5660ac84bb117a 0x230a0e3c25b03fd 0x1c4c5cf425b85e2 0x29a44f0875e8cdb))) (q (q (w 0x2fe43fd48c38272 0x20445de87dc92e7 0x16c4bc47dd82be 0x2ef65088856956b) (w 0x32ae27b86a102b1 0x171633f82330b89 0x25da181c6010606 0x1f6a200c40d0802)) (q (w 0xab40ed821912e6 0x2b620edccab0f8a 0xa3c56749738696 0x1a845b2428f8c56) (w 0x19d4349888096cb 0x31405f82f29103 0xebc21083ce9957 0x116422a85050a06)))) (q (q (q (w 0x2b0c19143cf977a 0x3d443f88b905ea 0xdf409d81110fde 0x1f0440184bb05d6) (w 0x264c00c83cf0992 0x195c07380eb017a 0x26521e7c88103b6 0x2b0c50448b98d42)) (q (w 0x31461049959006 0xfc1eb85531846 0x282445489949413 0x29e40ed81a70cae) (w 0x2b0c62e499588b2 0x1b7c0cc4a098cae 0x22a41eb85530606 0x76c0d389951412))) (q (q (w 0x66622c803f08aa 0x1b8a1bec0d906f9 0x8ac0cc46df8e4e 0x6664408bbb173e) (w 0x18404184010151 0x336c1338ccf0eee 0x1e6c17584bb0496 0x66426084c91006)) (q (w 0x76c1e78133026a 0xcfc1c440619102 0x24412341998b0e 0x161c47c41db8ba6) (w 0x2e7c2a58458879f 0x1fec2b687f88803 0x19c405e8cb08dc7 0x55c30f862f184e))))))) (q (q (q (q (q (q (w 0x1f345fc87e28e4f 0x1a7c0e74881906e 0x130457989f2932b 0x220434f84ad180e) (w 0x2f140ac488180c2 0x73c440415980c2 0x1f120acc1590d3e 0x10ac4ab48818282)) (q (w 0x2f140e683c692af 0x5045f141cd80c2 0x2f1450087f6878f 0x9a45e349f380c2) (w 0x233c653879e9403 0x27cc31781591402 0x27ca030c061178a 0x32030c061039a))) (q (q (w 0x11620acc3ff0816 0x73618c899d0cfa 0x2e92030c21900c1 0x233e312861b0b02) (w 0x186030899513e5 0x7f60fe81f905dd 0x274c43a823d03ad 0x9ec194893b03fe)) (q (w 0x117211ec61d04fa 0x29d243ac4df08da 0x187c3df493b8596 0x14824cac6991642) (w 0x15924e9c84302be 0x197a2c0c35f0b02 0x543ac49f38926 0x2f6a500c011001a)))) (q (q (q (w 0x27e2504c5910b1e 0x1a945a149f98b96 0x184e309845c95e7 0xa1a41dc1891075) (w 0x211a0a4c2710292 0x201641e8823100a 0x3145d2c83b0545 0x1c6a5dec271017e)) (q (w 0x13c0d1471b8c1e 0x27125e2c5610abe 0x11825e3c6170c3a 0x1843fa4bdb8c1a) (w 0x12845914c5d8fe6 0x329e31d89a89647 0x19ba122c2450615 0x2c8a185c5b105d2))) (q (q (w 0x23c3f04cb189ae 0x23c3b24cbd8fbe 0x2c00787ad00c2 0x136c5914cc78026) (w 0x202e26e880a9647 0x328c19480af0bc5 0x11b40088015001a 0x1f2c2b98828999f)) (q (w 0x1bd40478ba099b7 0x184e306861299bf 0x253a43ac63b10e9 0x253e351846d09c2) (w 0x2ea24abc4a712ad 0x114a2eac5d506ca 0x39a50ac8a5142a 0x223a670c0eb0032))))) (q (q (q (q (w 0x13c62042e985d2 0xd6c4fc4ce5953a 0xb3c51949f98c7a 0x339e10481b89467) (w 0x1562674c48d072d 0x33ae07580370072 0x33b630e862908b9 0x33be195832d08b9)) (q (w 0x2062678c0770fe9 0x1592679c08f00c2 0x18f41af815102aa 0x18465e4cf58f5a) (w 0x128c1d44cbd8fc2 0x1c845c186e499ef 0x6e267cc3531206 0x81e0ad87ab040e))) (q (q (w 0x1dcc15182770dc9 0x2ff415247ab8b8e 0x16a44d54cfb831e 0x33de2598cf69357) (w 0x13423a5c3b70e95 0x15f467a44d1912e 0x192c34989ce912f 0x5540a78ac0939f)) (q (w 0x312e0618c4a9583 0x23e267ec41f087d 0x33fe0aa814f0b06 0x10fa4dcc4ab1371) (w 0xbdc0f24d0192a2 0x32424e879e83cb 0x12760a78153017a 0x1bc63db86f106a5)))) (q (q (q (w 0x1e7a2abca8f0aad 0x1276064849d0c62 0x251a3dbc48d1439 0x127c2864a1d8926) (w 0x340e2ce8916951f 0x1ad2682c0c91841 0x112a683c0c1018e 0x1112684c4690c66)) (q (w 0x1cc0864d0b8c6e 0x18dc24486f29a1b 0x194c16c8ba88de7 0x17242bf861f0ca2) (w 0x115a16cc6991642 0x18dc5764ba98c02 0x343e206838895db 0x332688c0bf0d59))) (q (q (w 0x2042689ca3510fe 0x124c42d49819302 0x4641ff8c2e9a2b 0xcc65d411991b2) (w 0x37c070877691b3 0x2fb406c87ee985f 0x20945e78cbb82ae 0x135626a85009a2f)) (q (w 0x32662ccc51459 0x28268cc4b9094e 0x3124281879b0266 0x236426081250912) (w 0x11ac014842908ba 0x60c0bf821106be 0x1a3c3ec84510006 0xd944d1417f8c7a)))))) (q (q (q (q (q (w 0x127c00642118c7a 0x30bc4d1c8d90956 0x5fc41f84690422 0x12bc46c417f8852) (w 0x1fba68dc469185e 0x5fe0bf87d9113a 0x1f640bf84510005 0x60a0bfcd1b107e)) (q (w 0x345c3ec84510006 0xfa425c8976913b 0x183423184610902 0xcc21488d90896) (w 0x5fc44e846b005e 0x2f6a44ec8251a2e 0xbc4d1844b09ba 0x2d1a4d1c4690852))) (q (q (w 0x34c4bb877709ba 0x342c22584ab093e 0x10a44d181830c6e 0x2fc4428418388d2) (w 0x55c27087c1149e 0xcc423487d91092 0x227441f81830066 0x5fe4128d1702fe)) (q (w 0x228c428891b11c5 0xcc4424842902ae 0x345c2358033185e 0x2d46134033904a) (w 0x25dc3bb85810902 0x102c01480410386 0x1d1c1c2838b07fe 0x11ac31e814d06be)))) (q (q (q (w 0x28da0c1c56b1236 0x18bc5c541c38c6e 0x227665d88248b03 0x1564448822f0d71) (w 0xd2c1b288510a2e 0x184a35cc3cd10ae 0x129c4bb86b909e2 0x168457c82cd0972)) (q (w 0x122431b8a050fde 0x55c44e84470896 0x5fc01981830852 0x5fe4128d171092) (w 0x10a40bf858110b5 0x209423588250066 0x2d405c810c8067 0x60e5b4850282ff))) (q (q (w 0xc7406c82530cf5 0xa9c31b80e70266 0x19ec129897a8b03 0xa9c31b8581017a) (w 0x5b43e0888f104a 0x10b40e1458185c6 0x24341158c428cf7 0x1fbc138887f0546)) (q (w 0x216c0ab88570b02 0xcc419882500c2 0x1ae6166883a8b03 0x243451980bf018a) (w 0x227613882a3114e 0x216c0ab88570fde 0xe22451c7d900c2 0x158a4bdc36300c6))))) (q (q (q (q (w 0xd2c0c389a38bbe 0x2ea416582a30646 0x198c5c2813f111e 0x1ddc21686f30cb6) (w 0x1e6c530841712f6 0x1674605883f1892 0x5ec28d833f0a72 0x15ac5898c0d02f2)) (q (w 0x1f64030885b0f82 0x2b5251bc8a30c6e 0xb2c1a581871346 0x2e143318ba90546) (w 0x2984636859d0cb6 0xdac0c78bdc9347 0x105c09f89a310a2 0x20fc624879b14c2))) (q (q (w 0x2b3c0e1848908de 0x18442d842d01a6 0xcfc2c186371066 0x16c61585c686d7) (w 0x6e40dd8c3b158e 0x1dd40c7834d142e 0x25ee20b897a8eeb 0x1e6c6058c49107d)) (q (w 0xd43ba885112f6 0x160c19f836b0eee 0x20cc0ab817902f6 0x20fc23785e286d7) (w 0x15f44bd879b1892 0x323422b49a386c6 0x167c2398ac788aa 0x14c429981190c0a)))) (q (q (q (w 0x6044d183310676 0x55c42b8009006a 0x15f42a288490fb2 0x11cc0a58ac69347) (w 0x46430386050b3e 0x2aac19d85310a66 0x15f42a281570662 0x1e6c09f88868233)) (q (w 0x70c237883f1892 0x5dc10b8777085a 0x298420b80aa8387 0x11bc5ca40ab8f36) (w 0xa40558c49107e 0x268c08c81c30302 0x18442d88570afa 0x28dc1b5868f1092))) (q (q (w 0x2ae3ec88331146 0x2ac42881910ee9 0x1f640ab836b1092 0x16044198a371146) (w 0xce4018033104a 0x141c28183d107f5 0x4665a582a08157 0x646153826903a9)) (q (w 0x11220e1c35f0bc5 0x12bc42c4217894e 0xfee34c8ada86d7 0x160624981e70a0d) (w 0x178e2d585850bf9 0x2be05783590019 0x12041f183bb1795 0x1dd624f8bca8d1f))))))))) (q (q (q (q (q (q (q (q (w 0x2f2a42ccb850545 0x228e2fd83bd080e 0x2f2c03a841114e1 0x228e45181390ba6) (w 0x33ba0e2c4110389 0x268e52780e101be 0x2f2a4fec14313f9 0x224251bc403081e)) (q (w 0x16ec4524a4f8696 0x2aae4d3832294c3 0x80a56ac2771075 0xbe453b4b4789e6) (w 0xccc5d74b4b85ee 0x1824077843d08fe 0x20ec37682a30d96 0x6ac29840ef85f2))) (q (q (w 0x1304264899a88ff 0xb9c2e689329337 0x3dc0974933934e 0x1bec4d388a3010e) (w 0x228e3cf826d027e 0x228c5b4c1350f09 0x2e5607b8bca9147 0x269a208c4111795)) (q (w 0x4ec5edc9bd04b2 0x13c4904bdd924a 0x2492490c55f0ac2 0x27fc1644bf18f3e) (w 0xd2c1ea84cd145a 0x1fbc3208ba710ca 0x1e7c3f48bf11576 0x146c04787ed0ad6)))) (q (q (q (w 0xaac03b88c50fce 0x5045ed83248593 0x219417a84c90fc6 0xb2431c87ef0476) (w 0x69c3cf87e90556 0x1dc2b887e70ae6 0x22944e484528477 0x18ec3cf8b468593)) (q (w 0x8ee11d87e10fde 0xf72229c40b1579 0x2f2a1eec25913ee 0x8440e189a50676) (w 0x22b43ba41c38852 0x2cf431983df171a 0x70e23484290386 0xe12108c5ab18d9))) (q (q (w 0x1a3e3a3835f0d1e 0x2e3420584a71795 0x4d4076477587be 0x14c0368785115b) (w 0x2f3c05e8775071e 0x1f9c2b887c3067e 0x15ac19f83df0d1e 0x1b45d887848d1f)) (q (w 0x2f2a3bac78100a6 0x1dd420583e309d6 0x1a3c59e88c50e8e 0x70c3f1468f88d6) (w 0x12e422241c38d1e 0x1224017844c8d1f 0x16742d6891702fa 0x222c636853f0fda))))) (q (q (q (q (w 0x146c2a286330a3a 0xdec22347758aee 0xf3e0ba83ce86f7 0x249a3c0c4b50fc5) (w 0x2dca445c7e30912 0x222e3f1888b026a 0x222e44584a3146d 0x249e304841f1749)) (q (w 0x1e124e4c69b1641 0x2af61f98417164a 0x3b2437c87710dd 0x7e02c8099003e) (w 0x255204cc5ad18d9 0x2e22592c5050982 0x2c924fbc6a113ee 0xffc5e5842f0c9a))) (q (q (w 0x32f41f9888b0816 0x2dce4898bca964b 0x1a840e08b650b5e 0x15ac46287db04d2) (w 0x2c920e0cb3d197a 0x1f8c0e0841716d2 0x15ac3ed82691512 0x32f41af88c50386)) (q (w 0x320c5e541c1967a 0x114c2fe89f11116 0x1e7c35083dd13ee 0x7060e085a90ad6) (w 0x2a2627584f11795 0x32f43f18c571961 0x2da606f8788964b 0xf720e0c1c10fb5)))) (q (q (q (w 0x1e7c3ed83dd8d42 0x2f2c4458ca4974b 0x27dc22985fd13e2 0x160c5d287db0d42) (w 0x27de316879f0b52 0x1b1a5d2ca470fdd 0x2fac3ed46c78c76 0x1e7c48980af17e3)) (q (w 0x281c2844c0d997a 0x1f8c62b841308da 0x16245a74a07997a 0x13845034b4f882e) (w 0x281e65e87e30732 0x281c5e587811015 0x1f8c2368c57164a 0x22cc5b44781997a))) (q (q (w 0x281e260880b88be 0x2c9665e8bf116e5 0x1f0c2b3818f0e25 0x28bc31e85890fce) (w 0x1aba389ca071336 0x3044a48ab9119a 0x131428380e70d6e 0x744155499b954e)) (q (w 0x1a844de84ff0112 0x4d43ed825b0f0a 0xffc3c0879f0266 0x145c2ab41d1964a) (w 0x27b435e85bb0fce 0x1aba35ec3cd08a2 0x16fc51a8081003e 0x145c2ab8ceb0cfa)))))) (q (q (q (q (q (w 0x1a8429b401f8e46 0xfc4308811b0fb6 0x18f42e586fd08ce 0x1af43c2801f0fce) (w 0x124436289490e46 0x266c24484f917ea 0x1c4c23587df03a2 0x32f4228879f0fd2)) (q (w 0xffc1e68c0d0fca 0x27dc3c081c1164a 0x14de2e786c68103 0x2c9429b80810fdd) (w 0x223c65c4081997a 0x6742d8860f0c2a 0x1b1616f86a1176a 0x140c244879f0fb6))) (q (q (w 0x1e1404881350f02 0xffc60689ed07e2 0xeba389c781164a 0x1c842c486eb1146) (w 0x1f6c2ab87c30d42 0xbd42ff86470ace 0x172c342867f0fce 0x11443f487130b76)) (q (w 0xf344fb87e50382 0x32f459285370fde 0x13c404087138f02 0x1a0a040cb25197a) (w 0x122c488800501de 0x1bb43d58cf90c8e 0x2e0c4f58cfb1182 0x63c0b08567040e)))) (q (q (q (w 0x145c22887e90f86 0x1f9c0e0841902ce 0x1f7c30d86250dfa 0xf3465e80810852) (w 0x27dc3f28781164a 0x1b0c00f8784800b 0x1c8c37584f90d7a 0x7444a484c51336)) (q (w 0x116c29b87ef0e26 0x59c00285891462 0x1f940e084510fd2 0xf341cc8c0d13ee) (w 0x10a43ef841907fe 0x1bf43f38781197a 0x20430d8b250c4a 0x173c27786c6800b))) (q (q (w 0x2062bb89f8803f 0x2292077c5c50d05 0x2214158865b041a 0x298a0b0c64110c6) (w 0x222c286416780ce 0x1a6c2ee41c18a22 0xdc20e8c5f70bfa 0xc14521420d8c76)) (q (w 0x4d43c284f301c2 0xda4594445b8266 0x1941ae819886d3 0x2a2419d868e8a6f) (w 0xd84231845f0c1a 0x118e070842908d6 0x70626f869d0381 0x2a222e2c0d719b9))))) (q (q (q (q (w 0x12ac5e546478972 0x1af60708b688d1f 0x14ca07dc0fb143d 0x8c454446c38412) (w 0x121465446478c8e 0x202c35e80af08c2 0x1e7c23183410f12 0x1af2242c6470852)) (q (w 0x112430684610682 0x12163238429090a 0xa84152827719c5 0x5842628baf115e) (w 0x167c0b084cb0d8f 0x1f944428917041e 0x18bc31984890fda 0x1f8c242844b088e))) (q (q (w 0x1a02225c4290fd2 0x12bc225448597fa 0x121c05c83a48897 0x2e621480af0682) (w 0x183c3098461168a 0x112c22484470c1a 0x112e32384290f3e 0x118422383450d79)) (q (w 0x112c5a086470c1a 0x112e22584b90852 0x1712323c6a51371 0x2552225c44b08c6) (w 0xc42434713894e 0x129c6184031888a 0x4b40448b948f03 0x222c053480b8262)))) (q (q (q (w 0xb9c0868117023e 0xbf44478a0b00e6 0x1e7c09987db1016 0x45453889a685cf) (w 0x4fc3cf85c500ea 0x45404180a6822b 0x1224136813f00ea 0x282c4d3893c822b)) (q (w 0x11ac22548a384ae 0x1f942dd8a1a8897 0x183c3198691182a 0xac0338ae90f86) (w 0x3cc04387890142 0x13cc08b810f134e 0x1fbc3cf863b060a 0x702015c5c50896))) (q (q (w 0x19e22587ef08d2 0x116c3cf88a30055 0x19c3f1844b0fde 0x1af4173402b8266) (w 0x13cc015807500e2 0x19c3f1845b0b8a 0x1e1422587ef0266 0x4cc03387e3026a)) (q (w 0x183c19d80b88057 0x11742e28449088e 0x1e7c2358a7308c6 0x112c3f7863b0852) (w 0x28634d85c280cf 0x112c3f784f300cd 0x143f640678912 0xb9e07083668173))))))) (q (q (q (q (q (q (w 0x34421b3c49f0d1d 0x84c66b4463818a 0x7419b4213857a 0xff426d8b5e857b) (w 0x18d428d8aee8b87 0x18d4577468f8af2 0x1f2404787ca9147 0xb601683ca927b)) (q (w 0xf2e20e848f0c85 0x190e24f84ab0dfd 0x266319833f0131 0x197c0f1c2b103c5) (w 0x115411586010cb6 0x303a4aacbbb173e 0x2e8236fc3550dbe 0xbc409e85d911ae))) (q (q (w 0x23c0308b23096a 0x32d210cc2190d3e 0x2e2453586b106b6 0x21ba178ca5b0afa) (w 0x142467b85cf06b2 0x1a6420984df08da 0x16a42c18c468bb3 0x22420aac155029e)) (q (w 0x344a437c9eb1732 0x39c1528ce1007e 0x18cc586499b8632 0xa8460782a29373) (w 0x17fc4e0869093ef 0x8cc45249c18c7e 0x9040d149f990c6 0x11e2b183f1008e)))) (q (q (q (w 0x2cea120c0f5025d 0x15ec4ba4a078d36 0x171606c85c48af7 0x114a07dc27f01f5) (w 0x15f44bd44538b06 0x25ee2148d0892eb 0x7ea389c42b0e25 0x1a845c441fb8d2e)) (q (w 0x676350819c8d2f 0x78a4d1c63d1345 0xfc36f41e38b1a 0x1cde2c787368dbf) (w 0x333a2adc5710ab5 0x15bc1034a1b8752 0x15be3508cc8840f 0xa3a1f3c3e70d99))) (q (q (w 0x54c11e428f8c6a 0x1b362b68cea847b 0x211a521c0d10461 0xfea52dc84f0ada) (w 0x178c5e54a638826 0x15ac2098269170e 0x6b461045e38d3a 0x32413882a3114e)) (q (w 0x24ec14c4a6b80ee 0x24ee04788c7017a 0xd3c21e8ad11001 0xa9c20d808f174e) (w 0x1d9c05e80e5052e 0x14740d385750eba 0x228c11e893b0a8a 0x1dc2b5851b0686))))) (q (q (q (q (w 0x18d40b98b330662 0x8f65998331118e 0x1baa1a7c2cb1369 0x29ac3f7475d899e) (w 0x27fc266875c9277 0x1fb43f4864110ca 0xd2c520475d811e 0x270c49d8a9d05b2)) (q (w 0x1d7249dc23d0a8a 0x1d8c11e893b1a0a 0x1dc28e81a70aea 0xb44eb423d8a8a) (w 0x2a1c631402d8b56 0x1f6a3aec43d087e 0x2b443a1860b04e2 0x22ec32085450a3a))) (q (q (w 0x2e9a3a1c41b087a 0x1334487800106f2 0x151428e874310ca 0x31c445d864113fe) (w 0x122457940018836 0x106c26084cd0eba 0x31c400084550e87 0x104c20d864113fe)) (q (w 0x170c28540018a3a 0x24fc0d682a28a17 0x1f5c3f6827100ee 0x611e808f0002) (w 0x13942e1c35b008d 0x8423b1c4130b96 0x136c6434211867a 0x243e20988bb8946)))) (q (q (q (w 0x23c3b18b5f062a 0x84403b856b047a 0x3e249dc0010c6a 0xd41d28a2d0c2e) (w 0x1ff43d1834b06f2 0x106c43284570982 0x11cc2a280770ad6 0x106c638864113fe)) (q (w 0x31c4239875d0912 0x1d0c20d864113fe 0x19044ff841308aa 0x170a520c41b18e2) (w 0x13043a187490b96 0x104c03b856b08aa 0x106c638864113fe 0xd0c108893b1482))) (q (q (w 0x1dc2b580010c6a 0x611e851b0a3a 0x2142cd876d012d 0xe4e20d8393091e) (w 0x44006832b1539 0x15ac3b18977002a 0x44e1823d00ee 0x158411b8bc48b87)) (q (w 0x12cc01647638bee 0x170c19e82110c6a 0x239211ec23d0826 0x3922e1c6990ca2) (w 0x1d6c21f86031786 0x304426984971826 0x13dc4328ba707aa 0x134e047885b0836)))))) (q (q (q (q (q (w 0x411e84730b86 0x8f623984d28003 0x200418a888d1295 0x1f5c07880bd17d2) (w 0x1ef4429884f0ae2 0x4047807709ee 0x3c41a880e48eb7 0xd463fe87fb072e)) (q (w 0x2e9c4ff84cf0e86 0x8f43ad864110ca 0x11cc000851d0826 0x11ce3018c12847b) (w 0x1fec2a583510546 0x2e9c1ea841b00ee 0x1a64487435190ca 0x128c579423d847a))) (q (q (w 0x1fec2b887c48edb 0x1a641c984d291cb 0x1fba487c75b0a3a 0x3c4064880300f2) (w 0x3242f1493b90ae 0x7fc078876b05aa 0x54500800d0022 0x24ec4c68b870752)) (q (w 0x17f42d68453047a 0x243c20980770ad6 0xe4c000835085ab 0xb54134851d0eb6) (w 0xa8c2398c3685ab 0x3c42a580c70182 0x106c03b8393174e 0xc3e187868c88e7)))) (q (q (q (w 0xc3a2f1c4c115e5 0x11ca187cb870b9e 0xb54239c7d10fa6 0xb563ad80010a3a) (w 0x9a43a18a61176d 0x11cc1a884130d4a 0x27fc28e83930002 0x106c3ad8c710c82)) (q (w 0x1d0c47242d585aa 0x104c03b864113fe 0xf543ad80010a3a 0x328a1a8cba710ca) (w 0x5144db8c1b061e 0x243c58988e50f6a 0x15ac43284c106a2 0x29ac3f381a7047a))) (q (q (w 0x403b82d50ae2 0x16b412f8afe8003 0xbd409d8214847b 0x247c2dc8851115e) (w 0x17f40478a5b0732 0x2edc2dd84130ad6 0x403b8af104d2 0x2cc457942d58d4a)) (q (w 0x9a42fe83c50826 0x15ac352800115e2 0x1db2187c41300ee 0x16e40f785dd09b2) (w 0x23c16a830f1946 0x2edc209856b0bfa 0x403b8af104d2 0x166415042d58d4a))))) (q (q (q (q (w 0x1e43f2827110da 0x9a416a856d028a 0x403b8af10d4a 0x3a41988acc80f3) (w 0xd2c03b856b118e 0x1e437142d5974e 0x25a03cc0770002 0x123c2cd83930a4a)) (q (w 0x1ec43ae409780ee 0x211c2b987d6861f 0xe4e55d83fa86a3 0x16cc0a28933195d) (w 0xbd455944738bfa 0x11cc2dc4215842a 0x17f4000808f042a 0x1e420980770ad6))) (q (q (w 0x85635282690276 0x1ef450a8cf70bc5 0x9a42a1821502a2 0x1dc2b5841b011e) (w 0x85635280790826 0x1d0c57984890f61 0x31c44ff84550982 0x1dc10a83510c82)) (q (w 0x4209841b011e 0x168405989b4842b 0x3ac09b8661175e 0xb541bc8039007a) (w 0x1b4439c83f9174e 0x29f43fe83970dd6 0x106c27b809718e2 0x85403c85450826)))) (q (q (q (w 0x1fe410a808f1002 0x158201cc001042a 0x18e430f8923046e 0xfec48e8b35007b) (w 0x15ac42485c90d32 0x270c000841300ee 0x2c82000c0790072 0x1a641fd803d09ce)) (q (w 0x104c03b856b0b92 0x2ce03c80391386 0x2cc42d809709a5 0x2192059c08f0072) (w 0x215c20d84f711be 0xe442d8a7d012e 0x2472000c001011e 0x2cc00085c90d32))) (q (q (w 0x1dc2b5841300f2 0x26b428c860a8003 0x26d4105890c8073 0x15c43e44079859e) (w 0x23c40d40b3903a 0x1fcc00087f4846f 0xde615988dc85ab 0x223c4d380730225)) (q (w 0x3445b643f98602 0x5cc1b6876288e7 0x268428d863d0abe 0xdb631a857718da) (w 0x2072269c54b1541 0x1466415808f00c2 0x22922ccc3d518dd 0x11fa1e9c3d307a2)))))))) (q (q (q (q (q (q (q (w 0x181405882a3157e 0x11fe02b8ac70c12 0x178e3eb80610f91 0x2a3a330cc5b03ad) (w 0xefc518474389b6 0x63c439475b870a 0xaec51a47638ae2 0x1acc35482770162)) (q (w 0x8410585970da6 0xaee28b88e315ba 0x1aa607b84a3090d 0x1b4e215849f15f9) (w 0x1e62348c5df0d21 0x154c454476d826a 0x7360e684c90f63 0x44c0958481097d))) (q (q (w 0x463e883c897f 0x31ac4be80ea90e7 0x131c26186d70836 0x39c06380c110ca) (w 0x441e841b10a6 0xef42768b5e8daf 0x281c4d385d10e0e 0xc143de86fb04da)) (q (w 0x200409a87990ad6 0x1dc000883d0dae 0xe1236bc8010d36 0x21cc42d48c7882e) (w 0x152c36f46d78dae 0x1dc50b8a35174e 0x1b7e19e8d0e8a97 0x21ce32884ed0d15)))) (q (q (q (w 0x216a46ec69b15b5 0x20c441e8a9d1126 0x2dc45e7846f06ee 0x1a43b8817d01a6) (w 0x25d404c8cd30ad6 0x15c44278351067e 0x318442d43778fae 0x120c13e89b90c72)) (q (w 0xd0c06d8aed0ee2 0xd2c19f851b0f7a 0x129c56740db8856 0x36c0be802f11bf) (w 0x20c45af842b01b7 0x20141c4846b06b6 0x8444ba8377071e 0x18cc669833f0132))) (q (q (w 0x15cc1a8856b086a 0x1f5c20b8571109e 0x13ac662846686ef 0x2d7c402c42f0c7a) (w 0x146c040835f0dbe 0x1b7c0318a2c8dbf 0x1b5c418835f0c7a 0x146c2b583771046)) (q (w 0xd443eb8571109e 0x104c624883c86ef 0x1b7e3eb83770f32 0xddc472cc490f31) (w 0x2de45af43778fae 0xddc41e86d308de 0x18cc19f82110dbe 0xd442b586d71046))))) (q (q (q (q (w 0xdde3eb8571109e 0x2d7c19e840b0711 0x1b7e5168043100a 0x18f404089df06be) (w 0xddc418856b0a36 0x1f5c2b8884f06a2 0x20431e86de86a3 0x2e7a1bbc51b13be)) (q (w 0x172c02381870982 0x20f2023c6b107fe 0x11c5af86d31126 0x1b5c41186330422) (w 0x2a7442d83771062 0x10ac06d883c808f 0x2641088b5f0da6 0x1b5c411863319a6))) (q (q (w 0xd7c1ad83631062 0x5641c34047808e 0xd8e24a865a81b7 0x1f6a1bbc56d15b9) (w 0x1b4e260838795ee 0x16e236fc7c30f3e 0x26d210fc21f0792 0x5821e4c5a10746)) (q (w 0x27e2402c4c9091a 0x26cc242490f8992 0x25a45e749238a2e 0x90450587a09277) (w 0x2f2c40580890d7a 0x129c3c284f3060a 0xac09a888b0972 0x112c3f7879f0266)))) (q (q (q (w 0x28618280a08057 0x1e8631d879f0405 0x83c1bc87d50ef1 0x196c437889113d6) (w 0x24ec4e087e50cbe 0xd2c03387e9060a 0x18ec214846b08ba 0x1d1c3f3844b0fde)) (q (w 0x140c28383d10386 0x112c3f7806709e6 0x301a015c0b90056 0x1b9c4d840678d32) (w 0x1de627986868173 0x71a1a2c345088d 0xa447c41c784ca 0x166a132c625165a))) (q (q (w 0x16963b783970b4a 0x190448b81e30cbd 0x1dbe31989a083c7 0x1f7c1e3c6a5078d) (w 0x1a6c11d47d58002 0x16b464c480b8cea 0x24ee30a86709123 0xdaa4a5c4891a05)) (q (w 0x338461b4975827a 0x14041d8865a92ef 0x1b40cc497d892a 0x1a840e44199882e) (w 0x9b420b89e08393 0x132c3f486c6931b 0x1f7c24987e902c2 0x18245a582a082c3)))))) (q (q (q (q (q (w 0x83c32087e91826 0x197c32d820f02c2 0x1fb43ef84930c82 0x1f7c40587ef000a) (w 0x5863ed87e30f86 0x5f4445837311b1 0x334c54e8abb11ba 0x202e2c1879f0132)) (q (w 0x2e7c1828bd31875 0x1a6c40587e7031e 0x1f843f787e50f86 0x21cc5e5480b8056) (w 0x1a6c3cf86390e82 0x19aa46cc305140e 0x159c2dd868d0982 0x1f8418288d90fce))) (q (q (w 0x584405869b0056 0x1f6c3f787c30fc6 0x19ac2cc88fe9017 0x2f5448784c918c2) (w 0x26860c7820691b3 0x23624d6cbaf11fe 0x1f84264897d0fd2 0x1f8440286410896)) (q (w 0x202c3e187e90896 0x1fa402c1610fc6 0x2f2c11f865109da 0x1fbc63b8b1f0346) (w 0x84428d85730ad6 0x334c0be80090c66 0x1f0c2b887e70132 0x143f68805118a)))) (q (q (q (w 0x1064164400982c2 0x243ba84c90c36 0x1f9c19f851b0fc2 0x15ac2b888c50386) (w 0x58400287ed100a 0x1f82004c7e30f86 0x16243f1844b1126 0x7345cf41618012)) (q (w 0x1f9c0e6c4010387 0x112c3f084c902c2 0xbe40f141618fc6 0x2af42fb42c98926) (w 0x243f187db04d2 0x16ec48b859d0b12 0x1f7c24982c9115e 0x2400287ed02c2))) (q (q (w 0x16ac2fb41618fc6 0x104620384108593 0x1fbc004879f070d 0x1f8c28184c102c2) (w 0xe1c27e8954870f 0x32f43f687e30fd2 0x1b4c280438788a2 0x1fbc004879f070e)) (q (w 0x2f2a1c3c7e302c2 0x281c57b8411022a 0x1e7c09a87db0f0a 0x1fbc4ab80090fc6) (w 0x1b7c53c411582c2 0x39c6708993019a 0x124c3ef811501d6 0x1fbc00481a7070e))))) (q (q (q (q (w 0x114465e87ed02c2 0x1aac3c441158fc6 0x1f840b08ba4870f 0x1af41c34411822a) (w 0x1e14182826702ce 0x4cc09a845b07e6 0x124c0a384f30a02 0xac3ef84110fda)) (q (w 0x5843f780090fc6 0x263ed81150fc2 0x1f82015c18713bd 0x5843f781150f42) (w 0x263ed80090982 0x130426f8bbb0fc1 0x194465341158012 0x58600487db146e))) (q (q (w 0x2423481450381 0x281c1b341678fde 0x31920e0c0090fb6 0x243ed86a509c6) (w 0x1f6c3528c0686cf 0x11fc63b43878012 0xeac36e8c37181e 0x2f2c35681870842)) (q (w 0x29e45cf845908aa 0xe1c26084d9022a 0x39c0758ce11326 0xd9c21a80090fd2) (w 0x1f6c0b387e10382 0x4cc5f141158fde 0x70400486a5022a 0x201a08ac7ef0fb6)))) (q (q (q (w 0x1d0419d8b3d07d6 0x11bc03384d91796 0xd9c08a856b0826 0x24352879f0382) (w 0x4563ed87ef02ce 0x16ec3f28a4f0eb5 0x11b45db8589047a 0x1f7c00087e10d4a)) (q (w 0x222c3ed82690012 0x137c16c87e7041a 0x1fbc3cf80010fc2 0x4543ef823b0f86) (w 0x59e00487db0d4a 0x1a942b5823d1679 0x137c16c87db041a 0x1e7c3ef80010fc2))) (q (q (w 0x5845a141c18012 0x1f0c26f81c102ce 0x1f7c000823b0fc2 0x1f6c35287ef022a) (w 0x1f5400441158012 0x13843f041618fb6 0x1f820b3c00902c2 0x1a940b38161162e)) (q (w 0xc8a0b0c0090fb6 0x167413485f9160a 0xb2c4de89170556 0x143f686410cbe) (w 0x1f6c352879f0282 0x222c24481150012 0x139c4ba400582c2 0x4560a085108013))))))) (q (q (q (q (w 0x1d520b0c48916f9 0x259c188416787ba 0x59a0e0c24904da 0x2f7c58d423b8f5a) (w 0x256c40b423d8c5e 0x16743e38331047a 0x300c05e84b5150a 0x8ec4148cdb185a)) (q (w 0xc8a11dc2710f96 0x8ec175826918aa 0xb662568be28477 0x12d43d6830105dd) (w 0x337a177c2e50646 0x20ac25084b105e2 0xbbc4f781c103fa 0x1f2c17287ad0826))) (q (q (w 0x20aa0fec2d907da 0x15f41c942d997a2 0xb9400242ef8826 0xe1e1d9893686cf) (w 0x1bd21c9c7ad134d 0xdf21d9c4d909c6 0x223a1bec0610f7a 0x3643de863712b2)) (q (w 0x15e402341cb8396 0x1ef44f7831c87d7 0x50c49a879887db 0xa5413d83ed0266) (w 0x18dc0e582e301b2 0x2f3c41841cb8fae 0x1046472883c87db 0x39c0c78a170199)))) (q (q (q (w 0x3ac02d83eb109e 0xfae3eb8435155a 0xcda20cc0230171 0x308c298871f0722) (w 0x11640d5860505e6 0x2e7c335845514f2 0x2ada02dc05b00ae 0x26b406687370b46)) (q (w 0x62421080e907ae 0x16c4548a51031a 0x19ac5dd845514f2 0xc63084c9173e) (w 0x16e4298281108e 0x63c2dd8c89109d 0x2e7c454834b030e 0x3641f680cd98c2))) (w 0x179c7d71586 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,1026920227353051177),(2,1474612),(3,220453289377796),(4,140202833780944),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(15,140204712845519),(21,127008962699303),(22,69219120677191388044361896),(24,2787925302296982284059550938786404027631575174),(25,139649050722388),(28,302088200883787143912926838834),(30,631425288912419899384035377314),(35,9298203975272126283900),(36,76774980796219570276008071),(45,5111731775486714449300288615120937),(48,16980287575),(51,1148541614937571541),(59,6980034645),(60,69827377405997),(62,8449478080004202184840),(63,1148555359436914878),(64,127008962699471),(66,68725584339004),(69,9408947493957323702462),(71,16979255381),(73,9408979023550479835298),(75,68725584355413),(76,127008962683053),(80,140203236507841),(81,76473561164703735578198178),(82,7674638250120938897544),(85,12396648917279309037584),(86,155035032051733),(87,981902929958592674),(89,1035944473802907732),(92,32039855012066195602448388),(102,623990995489036090478053482537),(109,8043753302521682133125),(113,117657878806665),(114,224855832305670),(119,13503588686185123004494),(120,58279955439636),(124,1126021967399051411),(125,118210050556051),(126,9224358429639392583858),(129,118211795656837),(138,9445746397715736690881),(140,567511831259004972),(147,123709488275664),(163,563003286044188704),(164,262461424355855866338312601604),(165,3355779079),(166,127008023158934),(170,16980418723),(172,14631444613),(174,238718270792957957),(176,1013431976446263389),(179,1139536614907191458),(180,262473513614020486333089488900),(181,10773348927599370608644),(184,490925348289396781),(190,810742502202318980),(191,846764701010518156),(192,1026915284316102788),(193,1010191112170172821290177101856),(194,1026919682631049348),(200,8560158544446459527332),(204,1031441425945141393),(206,9335151500565344010402),(209,95668787273862),(210,126455515504774),(212,108312969494662),(215,8523395679382683566230),(217,1026940575633997924),(224,7896075755589462573097),(225,4685941425714831802455),(226,9445872504002122743953),(227,102266460979345),(228,76471679389625042964070560),(229,76170185817992933575819388),(230,572013784035213399),(231,140754468642997),(232,584377824726676274136057512110),(233,1148555360443424943),(236,1139537711398051893),(237,932349588282925222),(241,4686035995257410584622),(242,8523726907),(243,68725181653069),(246,1806001728584532012),(250,549493036447842323),(253,9408979022453518377122),(254,633901772974204035648227377238),(255,102266259734690),(257,1148553159809441954),(259,463926289976598566),(262,9408839394919600980130),(264,134155922612429),(265,105016045478050),(266,1013416027553980501),(267,9002997515050207035540),(268,139103724904535),(270,14610298741271156154444),(271,138554371768461),(278,3355828239),(280,990910679573176468),(283,1139536064278200407),(285,633901772974204035646817484853),(286,77380587498746593379098772),(288,999903583431557262),(290,1144045709878091962),(293,990909028627644563),(296,68725651152941),(301,16980090932),(306,574473397090852727759310225545),(313,572013784035156009),(327,5071211536631588105249930264092837),(328,846777897163456660),(333,77380661420849020724936866),(334,47834259169287),(346,53881573187643),(347,1148557009576755388),(348,262474118076930293647676858374),(349,17614380569795091068424546575303483398),(350,1459212463857246217),(354,76774980764684476340158606),(356,8781695140107338227888),(361,4575269945379467411500),(362,123709421158592),(364,9408979005958091751510),(367,139100905914530),(371,9076798001593970188423),(372,1139516821416157346),(375,1148544913673560226),(376,2854839789553124220374087205743644818112053410),(377,5213203259137141431769813113118814),(383,1148524020670759074),(385,13503588675189469765710),(387,140200551743650),(389,1153060607593291949),(390,56629010014249),(391,2576175536411280860074305299005516),(392,56628070391816),(394,17248821372),(395,9076870068535266394199),(396,5839044670),(397,50583239688245),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(410,4612176961917619044372),(417,1044961022799421573),(418,8117540287063461625989),(419,1031445275444158597),(420,1026937276964839556),(423,103912372674668),(424,138549740404841),(427,5192923327529889717900547305373858),(433,563017030879158349),(435,139101174472756),(436,8523368657784918950023),(437,1013431976244936864),(438,8781713155606768705717),(440,9408947485158948569250),(442,9445881522747994710178),(443,59380540940356),(444,499771),(445,8117540287063730061449),(446,7859182269645496221783),(447,77077581316609641717039266),(448,7674710322558450933892),(451,68727664648261),(457,963876435814367318),(459,1837526928123871308),(461,923326993851793540),(462,10773132750418941878293),(463,932334193106534532),(465,468429893160902701),(466,986377388634980484),(467,314468810091802611544410341380),(468,119860593524899),(470,134152768102563),(471,53332622811168),(473,9408852910117939150934),(476,1076480171736342663),(478,1153052362061488304),(483,123709823819969),(484,4686036001857030864941),(485,563001636575420442),(487,1031448573777354885),(489,69827377635407),(492,38387453479846891496267846),(494,1139536612759576738),(495,125908847091925),(498,38387305874353159697408020),(499,517521505343009488080813179040),(501,76170776203866484909703200),(502,9298190454572203343958),(508,66498041382293656504058001),(509,9408884439714115485872),(510,1013430876934627488),(512,57731273441367),(516,123709689569413),(520,1135030261064368169),(522,5704589317),(524,32039855012066195602448405),(531,572024229395554336),(539,4501446957881608413234),(540,9445602264933595422880),(541,972886384317898888),(544,3726688205987186515988),(547,990910679573102740),(551,9261364524272049627284),(553,140752857964720),(559,999917878962077846),(561,216057591799814),(562,9002984002601855647877),(569,1098999269854716051),(572,441403896880578610),(573,14757823148216879308818),(578,38387896273771601955930159),(589,1044958823105216708),(590,139099160354837),(603,6308978775),(607,41875225651924306781142901555891126412),(616,32040076422541273759072332),(617,259993705522772751507941113860),(618,866596112242166784197556568142),(639,9335097442526072946833),(645,623989789994725265754851377276),(652,139103657705574),(655,9076843046387410395302),(656,58830852235300),(657,4649056922774018555943),(660,936844940499099784),(666,57181517570055),(667,8449568166842706763911),(670,1062977070777794724),(673,140752992198832),(677,391859902060232723),(682,3837386691975785865248),(683,98531513050719486512644174),(685,60480052314153),(686,9408947493955041632418),(689,1071984270166769830),(691,60480052568105),(695,76473561092631299206955168),(701,1040457422299537541),(704,563003285440143392),(709,68725584339012),(714,27204004159657834113449988),(715,722988418740655753939327975428),(716,69827377619015),(717,68726725238869),(722,1010196854899893411803036221484),(723,1148517422460141730),(730,1153060609606852813),(731,9335097462319832473764),(732,1135037413527748780),(737,140203236532443),(738,117107988676660),(739,1648386740299874350),(746,9408884439714182652111),(748,140202833797283),(750,1144045712428351662),(753,756672912958324776),(760,6912720937),(777,1103503968993730758),(801,8302030245798761267240),(803,8302007727800557510816),(804,69825297096763),(816,70124191552762043513085972),(821,56631157776425),(822,69826438160422),(823,1153060608667254972),(825,46733271146546),(829,972894630655205523),(838,1153061708313116862),(839,127008962420909),(840,77682892875752679025655998),(842,7268503610982702424105),(843,1139536612759666850),(852,1126023616800710866),(854,216055242866692),(855,218254266122244),(856,15503843494),(857,1751958533056086060),(858,222652312633348),(859,468429892288651341),(860,2535563662182861605787519361892356),(863,3285261),(864,4094124070),(865,3984965149812410785837),(866,1139531664957227170),(867,2576175536713696791422050249375788),(868,32947139744651717431099436),(869,3318043),(870,463926293533294599),(871,3318049),(872,3350817),(874,3252517),(875,138546787311701),(877,56631359103055),(880,3285287),(881,126459139588201),(882,1769972931565568044),(883,1751958535203831884),(884,1783483730447679532),(885,1769972933713313868),(886,1819512527466643500),(887,1842030525603495980),(888,49267047950581860596768774),(889,959382182505652317),(890,981902380337037398),(891,3285297),(892,32947139744644019507281964),(893,1153027620231151761),(894,135255434215631),(895,981897982156013608),(899,140754602934447),(901,56631627472937),(904,999903581619511438),(905,137453853434069),(907,3219781),(908,3252549),(909,134702926627003),(910,4021840609817492029444),(913,3252551),(914,3285319),(915,626468994877572400713565511733),(917,1806001730732277836),(918,1824016129241759820),(919,1783483732595425356),(920,14647120165776485146642),(921,14757800630218742456338),(922,15052948535398095282194),(926,1148556459484610662),(927,122609976475774),(928,1148544912331382946),(929,9445746396066469290144),(930,1153061709118496958),(931,127008492937429),(932,119860593524928),(933,32947139726638968994431054),(934,139103053660352),(937,563007134804353069),(939,3318111),(940,80273342496875),(942,309515236361441714717917298764),(943,756685010740740136),(944,1026900988382969956),(945,6912786473),(946,954843394345042004),(948,2515281262251981704483688329297924),(949,105562915258500),(950,1134986279256858657),(951,1062976521022120100),(952,1134987379439861884),(955,1143994578694602878),(956,9445881521099734106327),(957,963850593599782998),(958,1035908187637710950),(959,1008886589873487968),(960,986405427121127564),(971,262470492037476325643882905604),(978,495453140528414767),(979,1220616),(981,38085258972469627065827366),(984,4685936917166730829863),(987,68726725288027),(988,3984965149811403989012),(989,130857387729111),(991,140203236540631),(1006,257522056647699677509469937670),(1013,1013430876867526816),(1016,65894058146399393546289284),(1023,67076786634771),(1028,4026966036),(1030,468400752277356561),(1031,9408852905718483189922),(1032,454896551270432809),(1033,544758907138607916221928480809),(1034,131400163344446),(1040,68723436593188),(1047,572024229798355023),(1053,32038674240281149647765508),(1058,68726724976693),(1062,1139544861982810300),(1066,11073658933),(1068,68726725247014),(1070,5704687648),(1071,101167217877125),(1072,123709890871443),(1073,69827377741886),(1074,6308946005),(1075,563009333223923780),(1076,1148557007630278818),(1077,1103494072113733764),(1078,5704745013),(1079,110621361542676137166618694),(1080,811046),(1081,1153061708849963198),(1082,1148541614467727558),(1083,1153061708313116883),(1084,1007678),(1085,4685932413567103205380),(1086,6308945971),(1087,507957),(1088,123706333732904),(1089,50583374045204),(1090,69827377725500),(1091,846776246486589580),(1092,53332622835729),(1094,138549270642784),(1095,106115691282594),(1096,9445764413760828973225),(1097,1044962115666583639),(1098,65803398119358245669280176910197424134),(1099,15503482966),(1100,1108012515215138985),(1101,77380587633839737786450082),(1102,563008231094689828),(1103,1139544861513105604),(1104,468400752277233669),(1105,1044961022799421613),(1106,69827377872990),(1107,3557064724),(1108,69826371108951),(1109,968383332164452484),(1110,53327656263688),(1111,69827377872958),(1112,77380661434362020106969276),(1113,122060287959175),(1114,1035953273654026336),(1115,1112492474403037332),(1116,139102516682914),(1117,140752589643984),(1118,1153060608197492924),(1119,8523571287),(1120,32039854985043497118449708),(1121,7674638260566366494760),(1123,1044953874094915729),(1124,9002979499002228670612),(1125,9002857885867424759941),(1126,2147622919),(1127,127007754363015),(1128,139102718173331),(1129,122602056712224),(1130,1022420481855627428),(1131,140754468577468),(1133,118761551667347),(1134,9408884439712974512304),(1135,1031444725486993556),(1136,69219120699700039325655188),(1137,468430992873914404),(1139,69825498669118),(1140,46733808074805),(1141,1475915176178910044164),(1142,1144045712428294318),(1143,1842020082055028757),(1144,70126220505419381507416103),(1145,869295894495019144),(1146,118761551667348),(1147,70125667413847194112098324),(1148,1044961022799683748),(1149,74357940935341591244529842),(1150,1652879343401680972),(1151,33551602663466231273193518),(1152,9445881522749001547998),(1153,32039670540121858879045636),(1154,9445881518899099697314),(1155,1139514621721690274),(1156,9002970490152766119957),(1157,30829305680793252013350916),(1158,4026966052),(1159,572025878663061551),(1160,14942434715138039472204),(1161,16980336855),(1162,4161183782),(1163,69827377856604),(1164,9445602264932790042685),(1165,1144040764491153513),(1166,1153052362061512877),(1167,9408974512256620175567),(1168,74357719601440902302081201),(1169,21103969144579846724001501168001212460),(1170,1153027619828400290),(1171,32039670540110861615570948),(1172,130300517498972),(1173,67626139820052),(1174,62871263923462413497802894),(1175,414377898519330836),(1176,9445602263833211363488),(1177,5192920850440848420526422031204514),(1180,81919790981188),(1181,9335178530961013309619),(1182,1139528367697362984),(1183,5704687652),(1184,563000534983155732),(1185,57181517258799),(1186,9408965512754617892927),(1187,563009333223923732),(1188,14610393321811267543116),(1189,130306959990909),(1190,103915996954786),(1191,139103322169537),(1192,68725651431484),(1193,563003285440069692),(1195,17114554581),(1196,9002839869819446468756),(1197,46732801359908),(1198,1148557008100319422),(1199,572010484829167686),(1200,9408965512754617868478),(1201,1148553160883396798),(1202,53332421550148),(1204,1220640),(1205,468412297619251205),(1206,1564710),(1207,434214),(1208,679974),(1209,1044949475913162784),(1211,262474421489161483201370390546),(1212,29139205685253),(1213,8449622213886928781460),(1214,563017030140936269),(1215,7674638263316085088398),(1216,4612140932571314167849),(1217,604181237950603217833564741682),(1218,9371909852130196578344),(1219,1148553160883421371),(1220,990912327162527892),(1221,999887088206897294),(1222,106113610686599),(1223,38085074455495893823635532),(1224,113260906021007),(1225,5838544903),(1226,1148544913673797847),(1227,9003042556540749717573),(1228,1004420928631717972),(1229,47834393460768),(1230,495453140528324678),(1231,51682885386247),(1232,56631627194409),(1233,8523395679932774629508),(1234,127008694296791),(1235,106115557081250),(1236,1148555360443572417),(1237,139103724937380),(1239,563003284902903825),(1241,38387490413869084560539692),(1242,69827377856572),(1243,9408708773487171616928),(1245,1148544363783618662),(1246,9445602263833815302304),(1247,9445746394417134698656),(1249,15503483006),(1250,1126004373065261234),(1251,465518653890678143862354952284),(1252,1148555359436914881),(1253,990895284665188500),(1254,436895898266763281),(1255,140204712960188),(1256,140203236311206),(1257,1026879545892315177),(1258,8449491592453157101716),(1259,15369609380),(1260,127558852305022),(1261,9408852906269715513494),(1262,127008761372838),(1263,127008962699430),(1265,1153052360450637933),(1266,436900846203306001),(1267,9408965512753543241791),(1268,8117414159882596286597),(1269,56631627399206),(1270,1071978770998018193),(1271,106115355779234),(1272,1153049061848645807),(1273,563017030140862524),(1274,9408843893572164190248),(1275,1324114368895713286),(1277,77380661402821425928437922),(1278,1153027620096901265),(1279,563017029469773901),(1281,8560226112736332939399),(1282,4612172464368527310884),(1283,17114456257),(1284,58830784634918),(1285,869296994543485073),(1286,4949472500775113761823840770670740),(1287,7822234720708013883476),(1288,8523702366),(1289,563007134804648013),(1291,311315),(1292,137997098778716),(1293,8302016736099391078502),(1294,563009333559468052),(1295,968371786755506323),(1296,14429888659),(1297,53198897996225465208152199),(1298,1108004270019068111),(1299,8523595838),(1300,572024229395554366),(1301,490942942623146004),(1302,74357498236005667501834374),(1303,1044953874766020741),(1305,562979093835259945),(1306,507923),(1308,572010485097603104),(1309,1153061709319692478),(1310,9445881522747390746814),(1311,679998),(1313,990910679573176467),(1314,1112516666678870180),(1315,140204712845505),(1316,1139531666433941652),(1317,468430989316923428),(1318,68723436593172),(1320,8523595835),(1321,1318928),(1322,468430992672604201),(1323,1153061705292308575),(1324,9003002018649834406069),(1325,1135033565236396137),(1326,1148536666665402575),(1327,9445881440825787473990),(1329,1148545463832289456),(1330,8523227183),(1331,8117490733720645304465),(1332,936845490254913669),(1334,9445881489759759892640),(1335,9408979015856448610466),(1337,1108007568553975958),(1338,16912310332),(1339,3910984495093021786156),(1340,6308945939),(1341,7674710322558450933896),(1342,68726255427661),(1343,6912622599),(1344,262474420308403212803259908100),(1345,4649056922774018572332),(1347,8389484636),(1349,6571768138067424790125688861827108),(1350,68726054076475),(1352,4095636590559383044100),(1353,68725651243067),(1354,9408965508355497582782),(1355,69827176046639),(1356,1135029716073300092),(1357,1148538315999994054),(1358,140203236565190),(1359,8412683654553561759844),(1361,1148524020469465248),(1362,554003234286264358),(1363,55531511914501),(1364,4575283472122610548780),(1365,77378373754329416970027168),(1366,2751725575),(1367,140200686092464),(1368,1153045214162182304),(1369,1044962115666501694),(1370,29139809861637),(1372,3911115112128344326160),(1373,1148544911525945506),(1375,3099395315889445421062),(1376,139103590449315),(1377,17248010364),(1378,1067410293204492356),(1379,32040297760950510600945670),(1380,2576175538225075449395465706487852),(1381,1368117),(1383,1031445275242807444),(1385,495453140528439343),(1386,32038415985864117714042884),(1387,126459138875433),(1388,1044949476048404512),(1390,486445941273698372),(1391,184724061036560),(1392,468429892825489444),(1393,69822545518633),(1394,139103590449316),(1395,7674638263316085088392),(1397,1044943978355630216),(1398,8117553797861740028052),(1400,126459139391593),(1401,1013431976714698945),(1402,140204712829121),(1404,563000534983155748),(1405,58337681405932864185581713),(1408,1153061707440644256),(1409,52232909922324),(1411,46734747664437),(1412,140752589611201),(1413,15101255873),(1415,9003002018649834406021),(1416,1035951070872674400),(1417,1144040760464621673),(1418,1153061707239112879),(1419,1153045214564942039),(1420,120960776315013),(1422,69825498636370),(1423,1148545463832297679),(1424,1153061709118496990),(1427,1153061707440578750),(1429,1031443076219551892),(1430,70126147096801536703266948),(1431,1153060608667197633),(1433,1040457421158785193),(1435,309517049787042102961060036652),(1436,1153061708313141438),(1439,70125593703468927250366550),(1440,9002984002601856114836),(1443,1148553159339679906),(1444,1139538264443338916),(1445,4685950410921437724716),(1446,572010485164728400),(1447,140753461649553),(1448,1098996520874180756),(1449,139102651064525),(1450,55529364168745),(1451,1044953874698895496),(1452,118761685901447),(1453,4564057206446336809721012212007047),(1454,15101255815),(1455,1135026966690889852),(1456,1153045214564941984),(1457,46732801286149),(1458,9335115478366401601705),(1459,4649056921673970106412),(1461,53329065574417),(1463,9445804952206936891567),(1466,12684009508),(1467,1153061706366836926),(1469,1071984270166909094),(1471,1013431976446263501),(1472,923334691372802184),(1474,68726725247027),(1475,1153061707910340784),(1477,9335151498367663227076),(1478,125908511531215),(1479,1062977070777794597),(1480,563003285440184388),(1481,7181320245),(1483,140204712960220),(1485,9335178535360133562461),(1486,30829932870091758138081284),(1487,6308945958),(1488,981901280825409620),(1489,1148517422661386385),(1491,5839167558),(1492,8255103046),(1493,1044949475913162761),(1494,1148545463832068262),(1495,38387305887874955239481388),(1496,6509699080),(1497,1148541612991152304),(1498,139104060408001),(1499,1153052361591488681),(1500,1135030815786934396),(1501,6308945982),(1502,3910970981544823693333),(1503,30829305680793252013326340),(1504,563000534513369133),(1505,47834259144711),(1507,135802438254779),(1508,140203236565207),(1510,126459139350633),(1511,125908511531156),(1512,140204712976574),(1514,572025879535558743),(1515,563003285574426644),(1516,2069021205924609869976410664353796),(1517,9445602261634322284704),(1518,140750441873570),(1520,16912310364),(1522,77380624464302782478155950),(1523,139102651064468),(1525,16980222145),(1526,9999654948),(1527,59380540940324),(1529,55528894308372),(1531,463926291520200745),(1532,6912647209),(1533,454892702778163205),(1534,468430992672546863),(1535,9445872504002324045969),(1536,140754468692149),(1538,5839044627),(1540,140752589594817),(1541,15101239489),(1545,563017029335531597),(1547,981897982155816976),(1548,9408852905719624155286),(1549,1153045214564819104),(1550,9445881507354093674656),(1551,69826371084375),(1552,459414994304696340),(1554,314468810017979606455237853228),(1555,1022438075987951764),(1556,262474420308385197304903254020),(1559,1144032512986611838),(1561,247606143699950350403966746630),(1562,1008926177124515936),(1563,262474421489161483201370275844),(1564,139103590645953),(1565,60480119693350),(1566,60480119693353),(1567,69825901010991),(1568,140203236565158),(1570,1022421581635739802),(1572,6509895697),(1573,1787975784867209222),(1574,563003285440184340),(1575,1099008066820260036),(1576,572025878663061566),(1577,5704687624),(1578,1564725),(1580,9445881521099197178046),(1582,139102583783508),(1583,262474420308416725801299705877),(1584,69825498636358),(1587,127002116546622),(1588,9113790580479540109508),(1590,1099008066954502340),(1592,572025877991931983),(1593,4575269945379467411493),(1594,124809201172684),(1596,747666814557536356),(1597,123709890871488),(1598,69825498636373),(1599,3837314625581896466439),(1600,1765480327390117934),(1602,626471413061253009550160543838),(1605,12027628455864977121286),(1607,8301904129064598519968),(1608,125907236135081),(1609,58337681405931763063046268),(1610,1436703261813415940),(1611,65894242622850078675615876),(1612,1153051262079860905),(1613,68726724984883),(1614,33551602663466231138934790),(1615,102266461036706),(1616,4575269946479180365861),(1617,1035947774888738918),(1621,224853684822022),(1622,1148557009576755393),(1625,9335047913926496157736),(1627,1139516821281841314),(1631,139103053307988),(1632,633900865099139614818897772704),(1633,9445602264933595472032),(1635,16980295843),(1637,141304224088104),(1638,486444288650321940),(1640,8191286718314249896081),(1641,127008962683044),(1642,1153061699789250623),(1644,131400163115095),(1647,9335034403677772824780),(1648,262149),(1650,140203236565127),(1651,3837197513300155637798),(1652,123315045764145496264917068),(1654,999917878962077875),(1656,117660629925973),(1657,139103254085719),(1658,127558852304982),(1661,468430992672415785),(1662,50583239294995),(1663,15369674915),(1664,563000536660934676),(1667,222656809050118),(1670,6936754982421592703121),(1674,9372080965826292457557),(1676,121510330744965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c17984c907d9 0x104413683231586 0x4ec06c82e3086a 0x16e3eb8351107a) (w 0x223a179c2f50be1 0x266c00143ed8f7a 0x1f5c140843507d6 0x20c421481ae87d7)) (q (w 0x24b41f983e1169a 0x48408e811f16be 0x4343c084890972 0x4d43cc8073022e) (w 0x213c182885b07d6 0x16c17a82f307da 0x1f5c3de883d0276 0x16e06c82e30396))) (q (q (w 0x11bc5dc88f50a15 0x36408880f7095e 0xb8c02d84af028a 0x476030823680b7) (w 0x1d8421582bf0175 0x21c04181b303fe 0x4863d981290112 0x6cc38982c103fd)) (q (w 0x1ecc0448125010e 0x2e7a092c07500e6 0x6be5058247030e 0x1ecc3fc89a705ae) (w 0x6cc4ab8848846f 0xafe2dd83ef17aa 0xb064ab84f50365 0x47442382bf046d)))) (q (q (q (w 0x484092812f0982 0x4e40398071020a 0x6ca11bc0750202 0x2a7a15fc4db09ca) (w 0x20d411b882901c2 0x484092812f057e 0x1c403a80730272 0x6ca080c101020a)) (q (w 0x1fe2082c4f109d6 0x1ecc0808121911e 0x2741f8410180e6 0x4962028b5a813b) (w 0x176c123809f07e1 0x11404e409f9092 0x2762538988808b 0x68c13985691081))) (q (q (w 0xaaa11bc2670f9e 0x2a418e806d141a 0x20d43b0827f046e 0x8de62281f91052) (w 0x99c42082730f9d 0x10402580a90ad2 0x2f1c6228129046e 0x20d409c80f50e36)) (q (w 0x6bc0ff42379052 0xfa44248829046e 0xafc08283ef07c6 0x22403884c10582) (w 0x4e4080809d0366 0x1cc3fc888f00ea 0xf9c05441af8f66 0x8de3b080410096))))) (q (q (q (q (w 0x4bc0988a0b01e6 0x1fe444781af0482 0x1ecc04e81b30112 0x1c403a80730272) (w 0x75c15541af8202 0x294191831d0bde 0x10403981850202 0x4a406c87f90096)) (q (w 0x1c406887610106 0x2960d780ff0272 0x99c15783e50f9d 0x20a43fc80a51416) (w 0x4bc16081051092 0x1d409c87b31086 0x36400280ff017a 0x6bc06887610106))) (q (q (w 0x21fc00240a580e2 0x29417a81af01b2 0x4144328828814b 0x29440d84c100ea) (w 0x282c11b81b281ff 0x90409880f701e6 0x1c403a8139025e 0x1ecc039888f01fe)) (q (w 0x195413f89c48203 0x6cc0ff89a70ec2 0x40404480870106 0x1d403987b3111e) (w 0x42c4e2410180e2 0x1d8432a80f904fe 0x21c04181b303fe 0x1d403987b30112)))) (q (q (q (w 0x27a085c0ff00e2 0x20a4092883518fa 0x384020804d0096 0x3cc0ff81b30ec2) (w 0x4bc120813101ee 0x1cc09c87b30216 0x29440d807100ea 0x31f4414404d81fe)) (q (w 0x1014028883501c2 0x8e402280a907c2 0x21240ff8245047e 0xfc2022c7b3060e) (w 0x20d43208405102a 0x20a40478c7d108e 0x7e402482c501c2 0xc1c42482f5008a))) (q (q (w 0x441a40458f66 0x206c424804998fa 0x1cc0268307014a 0x4ac07088290f66) (w 0x4e402281b301ee 0x3fc052881b00ea 0x116039804d0202 0x4ac06f80491051)) (q (w 0x4e4022876101e6 0x3fc03880a51036 0x1cc02683071092 0x41c24340458f66) (w 0x10cc16382c30176 0x47c0d981ff0ec2 0x48c04480870106 0x1c407f804d008a)))))) (q (q (q (q (q (w 0x1163d9807300ea 0x271a024c7b30241 0x2124320893f02ae 0x211c3fc8261060a) (w 0x11424484a90212 0x34440d80cf000a 0x1461fc87f8809b 0x1ecc0d98049009a)) (q (w 0x12604480f30272 0x282c1e288550441 0x223c17e83f9134e 0x11409c87b30ff2) (w 0x206c024804d800a 0x21c07980d1019e 0x4344d387f88093 0x4e43d980870092))) (q (q (w 0x6ca024c0f3008a 0x120405383bb07c6 0x1ecc086810f0426 0x12fc047882880e3) (w 0x4ac02282bf020a 0x132039c81b0272 0x1cc1dd80a70472 0x11409580710212)) (q (w 0x33c028881b0272 0x124095807101a2 0x3cc02281390f66 0x1fe418089a68093) (w 0x4e43d9804902fe 0xeec0d94049808a 0x2d41f1810f0902 0x95c0978129014e)))) (q (q (q (w 0x1ecc3fc89a7010e 0x12407980450272 0x1464418828809b 0x251c36483d30a01) (w 0x13cc424843f083a 0x210c4a082cf00a2 0x20d40d983ab0982 0x206c43084bd108e)) (q (w 0x2f406880890366 0x4a42448481000a 0x44c443810d025a 0x3cc024804d02fe) (w 0x902022c0450272 0x1265058261111e 0x2492026c27915a9 0x1b5c411405197b6))) (q (q (w 0x35c23240719062 0x1d60648bd680e7 0x20e30a860f1981 0x1aa204fc3131265) (w 0x25f45d740a589b6 0x29e320807910c6 0x3cc539861d143d 0x70a05ac0df01a2)) (q (w 0x250c11a40bb8992 0xbe411685bf032a 0x654532823481ff 0x40617c822d0b7e) (w 0x194427480f91155 0x31452682fa81f3 0x25f43968c370e1e 0x11643008421069a))))) (q (q (q (q (w 0x65443f845514f2 0x2a4a083c2710546 0x57c44e4109859a 0x436257850c8217) (w 0xa841bc822b18e5 0x12244c0410f8546 0x47e1da871c8227 0x122432c8695088d)) (q (w 0x94295871c8243 0x48e45389470886 0x21fc151822b1851 0x20bc460412584e2) (w 0x12ac118412b8202 0x6161ae838482ff 0xfc20d7c27503e9 0x24ba0d9c35909ba))) (q (q (w 0x441241c38192 0xcc45c741f59066 0x43d641f98b3a 0x11bc0bf42138f52) (w 0x20ac000881c82ff 0x8b644d80048443 0x8c626585c11149 0x26d411ac20b0519)) (q (w 0x269c4e54237859e 0x8e609d825913de 0x72a120c69b0df5 0x72e418807106fa) (w 0x209a122c489159d 0x474414425799e6 0x238c1da82bc823b 0xed455f426197de)))) (q (q (q (w 0x9d624a8ac884e7 0x30ca13fc0c50f2d 0x209a15ec289017e 0x2f409042bf811e) (w 0x4860af8a050f72 0x204a160c0e106d1 0xc00241138226 0x12cc251800c8587)) (q (w 0x12a425e8ba0858b 0x172c1b28562858f 0xd7606a8a0e85e7 0xda60478bd70dad) (w 0xdf613e80d30531 0xd121e2c4c3096d 0xe321a2c00d1a32 0xe361c585630772))) (q (q (w 0xa9215fc2bf1031 0x1ae2026c2a1009a 0x32e06180cb059e 0x4ba10bc42b042d) (w 0x3432043c0870612 0x3cc04385a7129a 0x21841954087819e 0x1024517412f858a)) (q (w 0xee60068c968613 0x106020804b0719 0xe41380030f95 0xe363f9808f0fe9) (w 0xca21dcc0110771 0x11145878487016e 0xf865d7887e816f 0x19721f1c1871759))))))) (q (q (q (q (q (q (w 0x10da0b8c2cf02e2 0x3843b543e58506 0x106c5c843e781be 0xfae25d8b1887d3) (w 0x129431780310891 0xb8c00240318c9a 0x191c55886fe87db 0x27121f7c8810e86)) (q (w 0xbf6171827b05fa 0x24f2071c0e30151 0x24a21fccaf5148e 0x101634385f90c7e) (w 0x13cc31d879d0405 0x10465e085228813 0xb2c171886d0009 0x10de37980048867))) (q (q (w 0xaaa204c4090fb1 0x27bc557844785c6 0x4ec3ce869b00a2 0x27da224c2af00a3) (w 0x1c3437586e1069a 0x25f422482fb0e12 0x115401f822b0c02 0xf1422c8b9f10fa)) (q (w 0x1f5c20487cb0fa6 0x21f415087d907f2 0x1d721fcc4090f96 0x106c4ff865b0a4a) (w 0x180c26982a28813 0x152c5d380230812 0x124c03b83e906d2 0x80c16b8bc68813)))) (q (q (q (w 0x1304182879d00a2 0x27d2028c3f90fb2 0x232c00242d789ea 0x11264f78aae87f3) (w 0xc92225c4f519a1 0x190a223c323088e 0x11bc288851309c6 0x458087ca88b7)) (q (w 0x116e209845b0f92 0x116a232c5ad03a1 0x1443e6869d1102 0x11bc1f740518fb2) (w 0x1443e582150f92 0x13fa10acb0b0d4a 0xfdc3eb878305d6 0x8543e6879d0b02))) (q (q (w 0x2ae446680e487df 0x141c1f780e7072e 0x1f340288a390fa6 0xbc457843ef842a) (w 0x124c3eb82eb0d2e 0xe841cc879d07de 0x1f242b583ff079a 0x7fa22dc2150f9a)) (q (w 0x25fc07dc98b01f6 0x9b404488c313e2 0x1f343ce81350f06 0x2bc223fc3ff042a) (w 0x116a243cb8d0e8e 0x121c2b5813b08fe 0x25fc2e980fa88b7 0x9b404489ed1186))))) (q (q (q (q (w 0x1f343ce81350f06 0x3ee1ac83ff042a 0x1a843eb849307de 0x4ec24387c908b6) (w 0x8543e6856b079a 0x23fc2a38c6088b7 0x2f5428183af091a 0x1c4446143af921e)) (q (w 0x4d43c1826d0112 0x218c17a83af0266 0x1f2c4c288650bc6 0x1f3433a87d308b6) (w 0xffc1e68051042a 0xf142a388fe875f 0x25c187445b88b2 0xc3e249864113fe))) (q (q (w 0x116a23fc4f1075d 0x19045ea890f12fa 0xf343e988650bc6 0x11fc3e583af0982) (w 0xebe10a87cd00a2 0x25f43e980bb11fd 0x243c5ea84c90c82 0xf1402880770bc6)) (q (w 0x1d1c1f787c888b7 0x230449187d10afa 0x140c1d884c50d92 0xb3409d80fb0a0e) (w 0x116c3e584f10fa6 0x245c1078641079a 0x1f3402883af110a 0x37c3af43ef842a)))) (q (q (q (w 0x11ac08188b308be 0x3ec2c086c688ff 0x1423f87c90276 0x245c442820f07de) (w 0x13c41ac80510fa6 0xf341d7845b0f96 0xe9a1f7c2150f9a 0x39c36686b70182)) (q (w 0x4ec07d85070a06 0x1f3c3e88aa70a2e 0x11fc34b87c905e2 0xe643ce87d305ca) (w 0x13c41ac83ff0742 0xf341d7845b0f96 0x1f5c66582150f9a 0x2f7207dc05107de))) (q (q (w 0x332c07d82e58556 0x3ee3ce83ef0fae 0x2d458c88b30ebd 0x332c17240b588d6) (w 0x2d43e484930fae 0x116c3e584f10f3a 0x8543e683cd075e 0x76a05ac0fb0912)) (q (w 0x1b14498830104b2 0xb8c3eb813b1996 0x2d423f87c90926 0xd6427880fb0912) (w 0x1f343ce845b0f96 0x2d61d783cd042a 0x1bfa07dc57d16f5 0x289c02841db9226)))))) (q (q (q (q (q (w 0xc9465b832085c7 0x76e5f581da85cb 0x10741e580ad1899 0x83c37688c10d96) (w 0x245c4f9897d0c92 0x19e40ed87d70926 0x1f3405a87d305c6 0x1442df85bd042a)) (q (w 0x182c15989b2815b 0x19f415042b39826 0x245c10782b30c12 0x19dc2a789f30926) (w 0x8543e680ad098a 0x76c3eb42a180a2 0x29da150c0b50542 0x27cc10789150d82))) (q (q (w 0x76c3eb8493122e 0x2b433e86770542 0x1f3405a87d30b7e 0x1c12056c051042a) (w 0x2d2c16888631222 0xa8406481228543 0x3ec0c387d30d82 0x168453e864113e6)) (q (w 0x8543e68493122e 0x2d40ed87d700a2 0x2b43e887bb0f9e 0x70c16840ad8b76) (w 0x1b24395852b0e06 0x2d2a150c20f070e 0xc6a159c0510fa6 0x83c15882b30542)))) (q (q (q (w 0x27cc45784cb098a 0x124c3208917114a 0x1f4c05681db0fae 0x14410a87cd016a) (w 0x1f5c2cc830e815b 0x24f403b895f0836 0x1f3421a80ad0f96 0x2302056c051042a)) (q (w 0x2614487897d0c92 0x83c33a87d30f96 0x144320865b0cbe 0xa865d7886283b7) (w 0x27431b8b410dfd 0xb3400285c50276 0x2bc428b85571366 0x13043a388b30fa2))) (q (q (w 0x1bac28e87210542 0x2d402887d30d92 0x10a4228820f0596 0xace05687c908d6) (w 0x1bfc3e784a707bd 0x76c15983ab0b3e 0x197c05687c9016a 0x190410a87cd0cb6)) (q (w 0x4d456f41db80a2 0x192411986e50e72 0x239c45285030a02 0x197c10787d3098a) (w 0x190410a87cd0cb6 0x132c28042b380a2 0x1f3415981db07a6 0x230a0edc051042a))))) (q (q (q (q (w 0x102c09a878304da 0x1e0a159c2150f9a 0x35c3af8135131a 0x92c15986ff013a) (w 0x1f2405a82150f9a 0x1e0a171c13b015a 0x16742fb8417026a 0xb2c4d3865d04b2)) (q (w 0x1f442dd857d05c6 0x132c4178427114a 0x122402886410f3a 0x96610a87cd03b6) (w 0x290c47a82b312d1 0x2b43e481db0912 0x13ec11b82a08567 0x2f406c80e7000a))) (q (q (w 0x29a171c495091a 0x18dc38980050982 0x1bfc17182170c1e 0x123402887d30566) (w 0x76c10a87cd04b2 0x29e05a80ad0f92 0x116c0778549173d 0x19d43e5898517aa)) (q (w 0x29a028c0510c82 0x1bac3b9805108d6 0x76c246849504b2 0x1f2410a87cd0fa6) (w 0x22cc05b4051815a 0x292437f864d09d6 0x1f2c214846b16a6 0x1f5c2f18cb30c5e)))) (q (q (q (w 0x2b402887c90f3a 0x11044ad4051816a 0x29e06486070c0a 0x1f12056c0770bc5) (w 0x15f4531405180a2 0x2de06c8004816b 0x3662e88b6f0d11 0x12077c4f31209)) (q (w 0x218406e41db84fa 0x207a10ac4af058a 0xc2a12cc85300c2 0x15f4449427d8d42) (w 0x2b417a84388567 0x2bcc260866b1776 0x1a8417586570826 0x23c25a8219103a))) (q (q (w 0x114405d82570282 0x11441c6808f103a 0xafc2648400815b 0x15b408e838d02ce) (w 0x1ea4228881d015a 0x86412b40ad811e 0x2b622880ad0566 0x1205dc2ed0009)) (q (w 0x5b4002411d82ee 0x5b6149800482cf 0x120bbc2970009 0xa54002421990be) (w 0xa5617080048527 0x1214bc2990009 0xa0406e42918522 0xa66435800481bb)))))))) (q (q (q (q (q (q (q (w 0x1206ac0d50009 0x34c00240cf819e 0xafe318800481a7 0x12162c6370009) (w 0xa9c00242e18c6a 0x9ee13d8004854f 0x1216dc2db0009 0x5cc00242dd85ba)) (q (w 0x5e60bc800482e7 0xaaa0bdc17b0009 0xa0415442ab8502 0x5f6140817c8553) (w 0x12171c8e10009 0x241c00242ed92b2 0xc2e46a800485e3 0x12187ca210009))) (q (q (w 0x26dc002439990d2 0xebe1408b2c874f 0x12081c1030009 0x300400243cb9746) (w 0x73e0e7800487bf 0x1203ec07d0009 0x275400243ef9666 0x10762d380048803)) (q (w 0x121d6c3ad0009 0xd0c0024439916e 0x76614081d88687 0x12147c28f0009) (w 0x6440024441991e 0x116e33d80048323 0xb223fcaed0009 0x228c002402d8502)))) (q (q (q (w 0xdb61b68004890f 0x12132c28104c9 0xdf400241cb8396 0xd761ae800486fb) (w 0x120fec1fd0009 0x1a3c002405b80b6 0x21e04380048953 0x12001c0030009)) (q (w 0xbf400244b394b2 0x8561408214800b 0xa0621688cf0659 0x8ea17ec1a70555) (w 0x9a4536423b8d46 0x8ec35181fc897b 0x29f446041fd8282 0x8bc1ed8b031052))) (q (q (w 0x245434088631122 0x9a419182f5111e 0x205c3d6882d0d4a 0xb2c06481410c82) (w 0x1c443682cf059a 0x12f211dc81703fa 0xb2c11d81f50d3a 0x8ee40b814110da)) (q (w 0x1a0443183db09a1 0xa9c22044bd8c82 0x8ee0a087ad0476 0x11060a087ad0881) (w 0x16ec30f857d1241 0x22944158005178e 0xc8c26081c113de 0xfb422086a516c2))))) (q (q (q (q (w 0x8ec3e581410f5a 0xbd40fe80710912 0x1a941558bdc8883 0x12f4220823b0f5a) (w 0x20b427b848f092e 0x110640b81fd00e2 0x13225fca3f1825 0x12fc25e8b03018e)) (q (w 0x8ec3e5882d09ee 0x110432f8917041e 0x1c4320881710c6 0xaac19040c783fa) (w 0xbd45a586a50987 0x8ec0a0882d018e 0x197c48b820f0596 0x7f403886410882))) (q (q (w 0x63c177882a818f 0x8ec3e587ad054a 0x20aa177c0c703ea 0xc8c0e0cabb0382) (w 0x8ec3e581410f5a 0xbd406381f50d3a 0x130a220c3ed05de 0xbbc17a84410866)) (q (w 0x8ec06381f50d3a 0x26d2063c8170282 0x8ee165831313c6 0xc9419383010725) (w 0xbbe13486a50282 0xc4e1778c55054d 0x1f2c177887f054d 0x1a942738b14864f)))) (q (q (q (w 0x15fc3b7809e8867 0xbdc2ce8a811056 0x10cc4198079136a 0x2fc1c98223064e) (w 0x202441881570042 0xc8c16582eb121a 0x31c3d6882d0626 0xa9c13882690d4a)) (q (w 0x27e0a087cb05de 0xa5a0aec0c502b9 0x5a216dc27b05b6 0xa8c14581950036) (w 0x11ac52e416984e2 0x3441cd42ef8852 0x104c09343139632 0x1a941348c98824f))) (q (q (w 0x4f409787ea864f 0x4f460d412f96ba 0x22a42a9881c8867 0x16245cf889308b2) (w 0x110640b84c90f92 0x2e7c0c782b31039 0xace22088170992 0x11065cf88f108b1)) (q (w 0x2e8432a827b01f9 0x172c4f782ab0756 0x17cc2fe8321175e 0x197c2ce82cb041e) (w 0x13342878489122e 0x50422084c1099e 0x2acc17a87f30d4a 0x104c3d4881f0afa)))))) (q (q (q (q (q (w 0x3f605688230c82 0x130e0c7866d1875 0x3f40d3881d0166 0xacc40c8817034e) (w 0xc9c4a58b608167 0x130466c40fd8d4a 0x50413480fd176e 0xacc40c87f30d4a)) (q (w 0x3f640b80ad1046 0xace559867d0881 0x2ce05980fd0f91 0x83207ec60714a9) (w 0x133641287a91332 0x18ec32884e90d0d 0x13661b3869689a7 0x2ab414f835301f9))) (q (q (w 0x23c36b40fd831e 0x10be21780a489b7 0x124c22183870245 0x28ac09144e38c82) (w 0x279c1524123928e 0x137c43a86211876 0x58432f44ed8c76 0x46c0d94161862a)) (q (w 0x58458b89bf18f6 0x16ec33c82cb0826 0xf9c61d82a507f2 0x138422f8ced0c26) (w 0x63c276880317f2 0x15c423681a7055a 0xd64209812e8237 0x313a08dc7a30236)))) (q (q (q (w 0x5f2097c33d0b56 0x15c0df41618436 0x161c0b9853c80af 0x160c0ac838e8367) (w 0xb9417489bc837f 0x9bc0bb42e58d42 0x8bc119891485d3 0x7b438682fa845f)) (q (w 0x4ec1c98322871f 0x9a41c9c69b060a 0x238c05f827289db 0x15b44ad852f114e) (w 0x1fd2139c2710a2e 0xe4a276c5d109da 0xfcc44443938ba2 0x16245a785fb0f1a))) (q (q (w 0xc1434684c10a17 0x9a4276809f104e 0x13b63fa869b034e 0xaae15581430649) (w 0xe27b85830005 0x1f2c1558c490f19 0x17ec182869b0006 0x1a6c59c40038d36)) (q (w 0xe1828003104e 0xfcc20b88890f19 0x103c1d942ab8982 0xc1434682ab104e) (w 0x1eb40e042ab8d36 0xaac00141c18f96 0x13b40e083930382 0x99459540038fea))))) (q (q (q (q (w 0x9e19f806b004e 0x4bc0328b570021 0x189421583af065a 0x33fc222834708e6) (w 0x7062c1833f0c66 0xebc19683ff0a6d 0xcfc67f842d0772 0xffc0c242658b06)) (q (w 0x4d447b41858022 0x1dfc1c28417002e 0x2cac05e80d10656 0x12bc2448cff04ca) (w 0x70425c84a7030a 0x6fa155c33f0b06 0x70425382ab004e 0xe7a013c583067e))) (q (q (w 0x18941dc81850686 0x2dc47a8b2b042e 0x116c2c1863319fe 0x1e6a013c33f004e) (w 0x1e3460b8957169a 0x2dc46f4185826a 0x11ac0c28506837f 0x70605b847e830b)) (q (w 0x85e19f8135182e 0x85c09a8bf90f25 0xffc0c280510912 0x9c1f984170816) (w 0x1e34264879a8557 0x14144ab898516d6 0x12242158acf017a 0xffc20b81850556)))) (q (q (q (w 0x9c23583f30816 0x23e40b085388557 0x18cc155815918ea 0xffc2058583067e) (w 0x54196843682c3 0xffc20581590022 0x61424481610382 0xfcc013833f19fe)) (q (w 0x5661ff840b082e 0x2b3c017817d016d 0x5f20b0c5070912 0x12245678217005e) (w 0x157c30d8161122e 0x16742d485e1008e 0x2a7463680990066 0x10d40ac851b19a6))) (q (q (w 0xfcc2c1833f0c66 0xdcc1ff840b082e 0x2fb45674159804e 0x6160ab89170912) (w 0x224c41841c199a6 0x16742d482810382 0x2a74636857b0066 0x33fc21a83ef19a6)) (q (w 0x11ac2c1833f0c66 0x7060ac802706e6 0x16740ac818502e5 0x1e4c11b8274830b) (w 0x14146138135017a 0x2d342648bd50912 0x4d4469871284eb 0x187c41082750f1a))))))) (q (q (q (q (q (q (w 0x18cc0c2853918ea 0x105c1f9846b0b06 0x70419f83ff0816 0x5640b98157004e) (w 0xc1448c890c830b 0x31a213ac13b0d36 0x1a6c34683710bc2 0x1e5408387928503)) (q (w 0xa042608505026a 0xa0664883f3060a 0xc14089570e91 0x2f412242818c66) (w 0x33fc140424595f2 0xffc20584170b06 0x9c23581c1067e 0x614019815902e6))) (q (q (w 0x9141464185886a 0xaa410b85048383 0x1a1c18284c10902 0x2dc56742178d12) (w 0x141c09a879a848b 0x2e7c2854281922e 0x130438942ab89f6 0xd1c1558504868f)) (q (w 0x7740c382170502 0x17b42f085eb03ae 0x14f430f8c750b3a 0x160c0c28a4511f2) (w 0xffc205841707e6 0x11ac19f81590706 0x4d43c64185804e 0x14e210bc76d00c2)))) (q (q (q (w 0x16a457281b30e4e 0xaae2c1833f0c66 0x2d7c264895710b5 0x141424482ab1062) (w 0xffc20583f30a0e 0x105c0c2821702b2 0xee20acc02708d6 0x237a0c2c42d0856)) (q (w 0xb340b442ab817a 0x202445380e90412 0x20e428e82ab1842 0x95c41e81a7186a) (w 0xffc0c28159104e 0x9c237846b0816 0xd1c03e87f6868f 0x6140ac838319fe))) (q (q (w 0x9c237840b07fe 0x17415580e880fb 0x105c3c78c350f9a 0x102c1ff818502b2) (w 0x2b3a0acc02708de 0x5621a3c4a701a2 0x13c330407d80fa 0x35c3bf80650712)) (q (w 0x1f42538347159e 0x160c15587f704d2 0x6fc013846f067e 0x27c40e986a6809f) (w 0xb6c1538c9f03fe 0x18cc67f80b70802 0x9c237846b04ae 0x187c19f8a451922))))) (q (q (q (q (w 0x5662c1817311f2 0x30d20dfc0651405 0x11bc0b989d702b2 0xe7a0acc04f004e) (w 0x6fc67f80d701a2 0x74e19f858300fa 0x1fdc134869b0bf5 0x245c41f82ab8b9e)) (q (w 0x16740e98acf0912 0xcfc4eb853d186a 0x95c41e807d0b06 0x9c237804f08d6) (w 0x1f42c182aa83a7 0x2712155c02708de 0x174c45781ff05ea 0x17dc30f86270b76))) (q (q (w 0x122448b859d0a72 0x1fdc13480d1159e 0x18cc41f81c10596 0x32442358257107a) (w 0x55c013846f02b2 0x160c03e81bf073e 0x74c0ba8cff067e 0x1a6c22940d18556)) (q (w 0x3094454417584d2 0x88c45782f700f2 0x17dc0e8883f0b76 0x16ac3fb826902ea) (w 0x34461a83ab0422 0x160c319804f02b2 0x20f4413883900fa 0x9c237846b04ae)))) (q (q (q (w 0xf3c1328172809f 0x189421588f9025e 0x13e2c18633009e 0x1bf4068cbf9106d) (w 0x10b4215812f0772 0x1f34319861b0c4a 0x566013846f009e 0xa41c4835b01a1)) (q (w 0x160c19f85ad02fa 0x11bc02787cd00fa 0x31b40684029804e 0x1f3419f86330052) (w 0xa6013846f009e 0x1f419f84b90059 0x98c232402d809e 0x2b3c06b817d03de))) (q (q (w 0x1fdc03e8583094e 0xb461a8159009e 0x5d6014802708de 0x120c48b89c9107d) (w 0xbc56784890902 0x31b404c859d02fa 0xa40168c3502ea 0x20f419f86330fee)) (q (w 0x11bc027846b04ae 0x2582014c159004e 0x342016c8730bbe 0x13c3e6802919a6) (w 0x7fa014c02708de 0x13d41f889870122 0x4bc61a402f8b9e 0x20da048c61f0ca2)))))) (q (q (q (q (q (w 0xbc1a5835b0ec6 0x13c3e6807d19fe 0xa92017c02708de 0x2e7c2dd84c1128a) (w 0x20dc588818f1876 0x76c31540998f9a 0x2a741a181850656 0x26428d821119ca)) (q (w 0x18cc67f802f0122 0x11bc23588270b06 0xbe014804f004e 0x2462d681790a79) (w 0x63c3b18bab0375 0x18e40ab88371622 0x1f3403e802f148a 0x244013846f009e))) (q (q (w 0xbe19f85830052 0x167448b84890489 0x18cc30c861b0a72 0x20fc0148583067e) (w 0x11ac12b883d005e 0x130a04cc02708de 0x3463e688371622 0x7fc3bf81a10a3d)) (q (w 0xa3c567865501a6 0x30d40c289170912 0x31b437e83430b3a 0x34428d8cd30422) (w 0x244017883f0132 0x95c41e804f0052 0xcfc3198cff104e 0x9c237846b0b06)))) (q (q (q (w 0x16642a988fe8053 0x2e7c6308a111152 0x245c17c8495091a 0x1f5a017c4c918a2) (w 0x16a42ce802f019a 0x814673404f8992 0xa204cc18f1366 0x229c05b404f809e)) (q (w 0xf340c28acf017a 0x147459f88ff02ae 0x9c235882d0b06 0x3342b88098819b) (w 0x2944452886305f2 0x156c33e80fc8133 0x612068caad06a6 0x146c0b0861b0dfa))) (q (q (w 0x160c28e882b167e 0x11ac2d685ab0052 0x15c406840d3804e 0x252427d872301a6) (w 0x26d404c84f90996 0x245c2448495091a 0x13c41688310f96 0x1674014802708d6)) (q (w 0x4aa027c5a90b56 0x19041388079108a 0x26648b848d092a 0xf82068c0b705c5) (w 0x8c406640d38996 0x26406982a1114a 0x26d416580d100f2 0x245c2448495091a))))) (q (q (q (q (w 0x9c235882d1062 0x16a42d5859d0052 0x1674017404f809e 0x213a017c029009e) (w 0x2e7c63088a90aa6 0x13c264802f1126 0xbe01485830b52 0x2e7c63087b110f5)) (q (w 0x2d943fa404f8992 0x31402740999062 0x2660d38099019b 0x13c4158c3f1501) (w 0x182c0588271018a 0x190403c8821150e 0x2f456784890132 0x69c0d98271114e))) (q (q (w 0xa403e802708d6 0x14e428a862518da 0xbc29e81570c66 0x156204cc583067e) (w 0x2c60c781bb1756 0x3463e5882b0ae2 0x327207ec5710985 0x31841e288a9031a)) (q (w 0x213c3208b9f12fa 0x14426480fd1096 0x55c04c80d100c2 0x14e4636853d0a2a) (w 0x160c19f8633005e 0xa403e802708d6 0x1fec1f68240805f 0x1e4c44e8091060e)))) (q (q (q (w 0x2c4425884f10a2 0x160c19f8cff1892 0x184017802900fa 0x4fc223409980a2) (w 0xc1c3fd869b04da 0x212c3c9889d0122 0x2c4c0288c490ae2 0xcfc67f809906a2)) (q (w 0x18401780290b06 0x2b1c1b1884e8133 0x115c15183c50aa2 0x164430285ff0c0e) (w 0x14545e185390b3a 0x18cc04c86070c0a 0x1840148583067e 0x115c27d89728133))) (q (q (w 0x2e7c1518609170a 0xc1c348829a8163 0x1fea095c7d905ae 0x63c42889bb0406) (w 0x4ae2ce80b10256 0x20044278bf900b5 0x187c2d6812b0fae 0x29144eb88f90a7a)) (q (w 0xcfc67f809902ae 0xbc014807d0b06 0x61c058405b80c2 0x11c019859d1882) (w 0x10d402d8cd318da 0x1f42c1833f0c66 0x11e030802f0052 0x14f428a815701a1))))))))) (q (q (q (q (q (q (q (q (w 0xcfc319853918da 0x11ac023807d0b06 0x1864045405b804e 0x55c43880d08117) (w 0x173c27a808b11f2 0x20ac0c789570dea 0x16ac3e58583067e 0x1f402d85ad060e)) (q (w 0x9c235802f1066 0x1bd204cccff008e 0x2c7c31c85c912c6 0x16b418380990a36) (w 0x11c419805b0b56 0x9c235858319fe 0x13d40454047805e 0xc419405b8b9e))) (q (q (w 0xbc013846b0133 0x324467f8306804f 0x16e02d833f008e 0x14f402d802d18e9) (w 0x187c30c858313ae 0xcfc0238c91060e 0x1044143402d99fe 0x16e0b9827102ae)) (q (w 0x16c4e284491001 0x21fc1438be10596 0x55c313861f12de 0x309c244817304e2) (w 0x55c0b988a7017a 0xbc67f8307005a 0x184023833f1922 0x664140402d804e)))) (q (q (q (w 0x11541a5897309fa 0x1f432d86011752 0xcc29e859d0052 0x216c2c1833f086a) (w 0x11c0138061005e 0x211416781688053 0x2f405b80e91012 0x16740148489184e)) (q (w 0x216c42b88510a7a 0x147428d802d0066 0xbc2c1833f086a 0x9c0308047034e) (w 0xb621582648053 0x213c0cb84631901 0x2b3c2448be100b6 0x8ac15881871882))) (q (q (w 0x2f443f896f050e 0xcc0ab8061114e 0xb41388435005e 0xf3c2c188f902e6) (w 0x18cc014812f008e 0x1c1c20e4027804e 0xb645680168053 0x11e28289af0439)) (q (w 0xdaa02dc4c91151 0x8ec191407d8826 0x1a6459340b1864a 0x4ae25b88fe81a3) (w 0x2ee05d811d052d 0x299a08ec22f0d01 0x138458b41598972 0xb2c339825a82c3))))) (q (q (q (q (w 0x5a633f8c850c06 0x10ba0b0c69f02c1 0xcd40e141758ca2 0x265c221418d8192) (w 0x68620f87fe8333 0x6ce54b82251549 0x29da0dfc1a90a75 0x64e1bc82a50326)) (q (w 0xb7a0e0c939052d 0x102c2d788d701b2 0x16327800483a3 0x110a0e9c20f0d85) (w 0x131c20442058cb2 0x209210ec4db10ca 0x253c419808f00c2 0x32b430689a88447))) (q (q (w 0x896111864b096a 0x253c11280ad018d 0x89425683c6844b 0x54c0a78296844b) (w 0x47617c811c8463 0xf4c2de84cf07b1 0x90624484048477 0x916412808f1065)) (q (w 0x142132c35f10e9 0xfb414841dd83ba 0x5ce0b980508503 0x136a147c021036d) (w 0x2b9c20e429b87d2 0x1da150c5290796 0xaae3b087650ae6 0xbe41f802f1031)))) (q (q (q (w 0x14216bcb551069 0xcac21d42db91e6 0x187c4e442df8652 0x282171c4ef0baa) (w 0x2ddc61a432589e6 0x1ebc55d83bd11ba 0x18e418286890ca2 0xcd62be869b0b92)) (q (w 0xc64152834b07c5 0x172418b808b05ea 0x181c1d143198c72 0xcfe63982d30516) (w 0xd1e27884eb1869 0xd46325863b0ef1 0x10a45a98031015d 0xbfc191403186c2))) (q (q (w 0x9542ee42ff8d36 0xdda1a9c5f30bfa 0x4421adc59f070e 0x22c21b0c0f3019e) (w 0x12ec16343638c96 0xdae316889e858f 0x46a1b8cbf90585 0x1df41b8877f044a)) (q (w 0x28b208dc05108a2 0x46c2be863d06be 0x6fc1b5411b865e 0x46c31685a90b06) (w 0x13741d4411b865e 0x17643e041bf89ae 0x1a943d14371922e 0xdc42448b1706e7)))))) (q (q (q (q (q (w 0xdc619e8329037e 0x14ec1708971160d 0x29fa1bbc3310b06 0x33ec37886ef04ee) (w 0x81c38589eb072e 0xddc3b08a130a2e 0xcbc3ac85710b16 0x1df40c781a90662)) (q (w 0x1d941948451112e 0x16e21bbc051024e 0xddc2ce83c106e2 0xca40f8811b0ee2) (w 0xf0419387a283e3 0x7c419481270692 0x17cc476861283e3 0x122448b859d0a76))) (q (q (w 0x17643bb83730a12 0xcf42c18771037e 0x11b420981f102aa 0x7dc0d4832f112e) (w 0x1e8a0f8c4510652 0x1d920fbc3291816 0x7c43bd81f70002 0x7de5fb82c283e3)) (q (w 0x1440a881910f45 0x4cc2aa8aa88323 0xb2c22181170926 0x64447480dd0192) (w 0x82c0fb80510b12 0x145c4b288e315ba 0xcc444b877d179a 0xeac3b083290352)))) (q (q (q (w 0x1dfc1a483c3077e 0xa6a06ec76503e2 0x1d940f8877f0662 0x33d45e640dd81ba) (w 0x225c19441918ad6 0x1b45d88016864f 0x9a419ec1d700a6 0x7c43bf81510352)) (q (w 0x1443d183290b12 0xcc4193877d03ee 0x1d840f8877f0652 0x181458e89c283ef) (w 0x57c5fb85310f6a 0x2dc1f68296864f 0x6a419883270532 0x1dfc3b0832902a6))) (q (q (w 0x37419d81f703e2 0xcf206ec3290f46 0x5440d482690b12 0x1dfc06e80510652) (w 0x37619487a303e2 0xa662b589d91799 0x15ac14c88931799 0x1dfc19481f701ba)) (q (w 0xb2c0e040dd83e2 0xc6c0fbc49312a6 0x1ef20a9c1530926 0xa6619480dd02aa) (w 0x124c0a9831b05c1 0x6a419887650532 0xca406e81f10efe 0x37619480dd19fe))))) (q (q (q (q (w 0x12743d4862f16a1 0x1b40164153817a 0x75c02981530353 0x9a40a8814f01ba) (w 0x1624112877f198e 0x33320a9c7710f46 0x2cbc11e859d017a 0x2b043b08cbf039e)) (q (w 0x1443d486a101ba 0x54e3d1877102a6 0x73e24e8bf30585 0x16240eb80530351) (w 0x12740e7805104d2 0x5440a7815309b6 0x1dfc06e8ac10ec2 0x54e3b887a3044a))) (q (q (w 0x2e2a0d4c0610ee1 0x18bc0d4877b08d6 0x54c196877101ba 0x162427f80168353) (w 0x57c0738051026a 0x3741b587610386 0x6a43b280c9065e 0x1dac175877102a6)) (q (w 0x7c63bf81cf8ee2 0x8f63b88489096a 0x1b4209802d0efd 0xcac16f838500a6) (w 0x16243b280c901ba 0xe940d48cdf0236 0x1dc40a9839f0736 0x22640ce876a8533)))) (q (q (q (w 0x337c08d832b0c7a 0xe6c3b883a50352 0xcfa16fc153073e 0x124424580d314a2) (w 0x1ddc07f80d3839e 0xa240b182cb056e 0xb7c3be856d114e 0x9c414c846d0efe)) (q (w 0x3741b587610eb2 0x337c3b280c9065e 0xe7c1cd83a50352 0x1420e7c77102a6) (w 0x8f40e742998b12 0x2264362876a839f 0x73c306832b1946 0x1dc40d48cdf0236))) (q (q (w 0x54c1d2839b073e 0xa243ac80d28237 0x3fc06488a702c6 0xdac3b0856d04e2) (w 0x6a43b2832f01ba 0x5843bf40d38ee2 0x6a466f811b01a6 0x54c1cf839b074a)) (q (w 0x104c0f840d38ee2 0x57c028858906a6 0xdac3b085450386 0x19d43b2832f01ba) (w 0x1dc40a9839f0352 0x3fc50d81f081ff 0x34c24486650cce 0xe6c1d281a919be))))))) (q (q (q (q (q (q (w 0x73c3b88153073e 0xcb443a81f081a7 0x337c06987770656 0x54c1cf839b074a) (w 0x3ba07fc1a90ee2 0x21b4165866f0b62 0x1a4c24481cf0c1a 0x337c069877701fe)) (q (w 0x54c1cf839b074a 0x34e0d487650ee2 0x54a07fc4db04b1 0xb141be411b8026) (w 0x58605b835c82a7 0xd1a0e7c4df0765 0x55434b41f189c2 0x8f609f898c82ab))) (q (q (w 0x136a12cc6991839 0x35c1a2407580ea 0xade16284b281af 0x2b216fc9ff09b5) (w 0x18ec07740ad80c2 0xc6e2c686f881df 0x136a193c5bf15a5 0x163c47f4097812e)) (q (w 0xcf62c686c88653 0x21a024c13b0091 0x8a40d940878026 0x8a62b6886e8367) (w 0x8ea041c13b0105 0x145c366423b869a 0x4860908112867f 0x14212ec25d00a1)))) (q (q (q (w 0x59c028425f84be 0x94e129805082cf 0x142133c26700a1 0x1614028426984d2) (w 0xd1e2bf8050868b 0x142153c2a700a1 0x954028426b84d6 0x1b6036805084ab)) (q (w 0x142032c06500a1 0x67c028419b8336 0x5be0b78050833f 0x142035c06b00a1) (w 0x75c02841d583aa 0x68e0d381a280a3 0x5f20c0c1a70301 0x69c156417d834e))) (q (q (w 0xa9c1348924834f 0xb0c08d876b0d42 0x1dc40d48765011e 0x8943b5408f81a6) (w 0xdac3b8808f0efe 0x23e3b880dd065e 0x1112069c9170eed 0x18cc4bd8469042a)) (q (w 0x157c12181a28237 0xcac197863d0aca 0x11b424d41a98b06 0x8562ce8b8483af) (w 0x63c17082a30a72 0x75c61a849317f2 0x6a43be80270eca 0xe6c19580dd065e))))) (q (q (q (q (w 0x23c2c1839f074a 0xb840b9853e8353 0xb2c17f87768487 0x167457c82ad922e) (w 0x14fc29c815702de 0xcbc06e8243011e 0x55c0e1416f84d2 0x16b4156866285ff)) (q (w 0x4ec17f853d0b3a 0x90c249876b04d2 0xab6047832f01ba 0x5bc2448bed0899) (w 0x14fc0ab832d0276 0x1d9406e82430c66 0x1dac2c1832f055a 0x20e447808282df))) (q (q (w 0x14fc29e86a50b5a 0x229c16581570ed6 0x1d9413880c90512 0x90c0b7877f0236) (w 0xcb406e832f0352 0x1d9208dc583073e 0x86c0be416f804e 0x3aa0d4c53f0a72)) (q (w 0xfcc56c421b80a6 0xe940eb8c350a0e 0xcac14c839b073e 0x1b457542ad81ba) (w 0x86c1c542ff8532 0xab4249876508d6 0x30d417f8017026a 0x23c06e829903ae)))) (q (q (q (w 0xe7c1d2839b0656 0x17f4562877c83af 0x1212156c69b11ba 0x109454043498b7e) (w 0x221416682830c16 0x19041a4872d091a 0xd14319853e8507 0xd4e11787a48693)) (q (w 0xd7657c89090519 0x15cc1b5c0270ec1 0x1224301898286e3 0x15042ce86630cba) (w 0xd76319835d02ae 0x90a11fc23f0345 0x2a740694373868a 0x57c0c68ccc81a7))) (q (q (w 0xde6064808f06ef 0xde43b088970235 0xde62288bf90efa 0x12243b586a5162d) (w 0x251c249877f037e 0x16ac04780c90b3a 0x37408d814f0a7a 0x75a0dfc379068a)) (q (w 0x157a0c8c4510322 0xcbc2e489d90656 0x814474437d8eee 0x636064818d0a56) (w 0x190448b83e51369 0x1dfc0eb85d90eee 0x634297852d143a 0x3240478191014e)))))) (q (q (q (q (q (w 0x6360df876106f2 0x1c6402e873b0155 0x1df45fb833701d6 0x196428184c10e8e) (w 0x1d8408981210b3e 0xdc455a802708d6 0x2ae047818d0eca 0x53c0a8821b00a1)) (q (w 0x2ac13481d70532 0x181c32c852e8157 0xd72090c28b051a 0x179417e89fd0596) (w 0x53c1a4853f0a82 0x3743b086330236 0x6343b28429065e 0x2ac09a8017011e))) (q (q (w 0x23c3ac810a837f 0xa0a102c76b037e 0xae41ad8517105e 0xdc16686ed0c82) (w 0x25bc404822b0a46 0x58c0b2875910fe 0x14740c8808f114e 0x3a43b581bf040a)) (q (w 0x16ec27d88a48323 0x18f41be8561110a 0x86e197808f068e 0x1c32f84770e65) (w 0x4940cb8645151a 0x58c10d877d0a2e 0x6342288759121a 0x25bc0c380bf018a)))) (q (q (q (w 0x6fc10280ab0322 0x1592003c08f0ed6 0xd1c31e82f30fe2 0x2740ac81250efa) (w 0x1c16582cf059a 0x31405f896f030e 0x5c1028191017a 0x1dac0558133026a)) (q (w 0x6343b2832f0eb2 0xd1c1be4007811e 0x1c093877e8157 0x1daa003c18d0eca) (w 0x17a42a0418d9816 0x9a413181a902fa 0x5c02e802c82fb 0xb2c19186fb04d2))) (q (q (w 0x23c62a813b1282 0x5c1b8880c805b 0xc8c37d824904d2 0x315409d82cb050a) (w 0x6460c6877f005a 0x25ba0dfc6330a81 0x49643f812517b2 0x82c0df87611302)) (q (w 0x55c30086450b3a 0x64457c865f0cc6 0x1d6401680c5017e 0x1dec047832f01ba) (w 0xb60c6877f000e 0x255c55783a9134d 0xab42fa840b0ba2 0x9a434d8299170e))))) (q (q (q (q (w 0x57c2ce85270a56 0x180405f81248323 0x2abc165865d1012 0x5941348191108a) (w 0x23c3ac816302be 0x4961b580070ef6 0xb2c2b98269155d 0x48604788090242)) (q (w 0x31fa0c8c26904e9 0x81614387dd0c12 0x14cc1248057157d 0x8141658659155e) (w 0x48405f819106e2 0x125409280270ec2 0x23c21a869b005a 0x6343bf80070ef6))) (q (q (w 0x1e45de88a6805b 0x1d643b5802d0eee 0x229a02bc08f1042 0xb43bb8057019a) (w 0x1dec0c6877f0ed6 0x5940274057800e 0xcbc06e83490ec2 0x1c3bd802d0eee)) (q (w 0x4860ab818d0efe 0x5f42f385e50161 0x1d8431981a9037e 0x15c0ab812102be) (w 0x218c2dd82f50276 0xb43bb84c917aa 0x1dfc047832f01ba 0x1dac003877b031a)))) (q (q (q (w 0x15e31c80aa805b 0x1dec00080750efd 0x1e0168765000e 0x2322016cb0b0ed5) (w 0x10a416280dd02c2 0x2872055c0070eca 0x8c42a080bd0b3a 0xb8408d83ed029e)) (q (w 0xcbc06e82c3034e 0xb43bf8451000e 0x263a055c0ab011e 0x1daa058c7b7122e) (w 0x2ae00380ab054e 0x5440ea82690ed5 0xb0c0eb8299029e 0xb43bf800708a2))) (q (q (w 0xeb408d41218156 0x1c055812105c2 0x1df419580d28157 0x14e42b8814f0b3a) (w 0x37417083730a7e 0x1dc2b58007065e 0x1dec000877f0926 0x1dda069c08f0156)) (q (w 0x1df463e805780ae 0x34c3b082ab0ada 0x10d403b80010efe 0x452069c0ab0ef6) (w 0x130423784130d4a 0x224c220877f0ed6 0x2ac3bd80d30eca 0x15b43be8057022b)))))))) (q (q (q (q (q (q (w 0x34c3b2856b06e2 0x15c1a381148237 0x2e605c859680af 0x1c1ce801b01d1) (w 0x98420c80e8822b 0x1c5405c811511c6 0x1d6439686e70db2 0x145c1e480d3000e)) (q (w 0x1df411d864106b6 0x1dec047811b00ae 0x2ac3bd88bf0156 0x456237849a8173) (w 0x115c1e2834b0efe 0x2ac3bd80dd0842 0x48614c80d30eca 0x1dfc09a835b12ed))) (q (q (w 0xd2c17f8017022a 0x180c304827908ae 0x34c3b280dd0eb2 0x15c3be81210532) (w 0x496055877b011e 0x39c4d784190575 0x45400b877f026a 0x1d641a5834d05fe)) (q (w 0x34c3b2800701ba 0x65429a81210532 0x15c3be81250546 0x2ac3bd808f0236) (w 0xd6c47e8228802f 0x26745d4845907b6 0x2e40908759002e 0x23c08d80570efa)))) (q (q (q (w 0xa9200bc0ab0ef6 0x63c2b3866b19aa 0x18e42be831680af 0xcbc02b877d0b92) (w 0x15e055877b002e 0x15e02b869b0ed5 0x31844be83d70255 0x1904264890f17aa)) (q (w 0x3f4633877c8173 0x2ac3bd80570eee 0x15f415940dd802e 0x4563be80ab0ef6) (w 0xe1c4da81d314ed 0x2a2a090c6410b3e 0x16843a9815b0e2a 0x133c0908c250dce))) (q (q (w 0xbdc08a8c1f114a 0x1ddc07e80dd05f2 0x1d6408d801700ae 0x2ac3bd808f000e) (w 0x5ba00bc76101a6 0x1e4200bc01701a6 0xa9c0e54045808a 0x3a400d828a80af)) (q (w 0x1db4076401b818a 0x15a40d18346811f 0x2c842e4861f0abe 0x183c06a80ba8157) (w 0x33f435a40bb8c46 0xdbc23040dd9a0e 0xa9c18f40ed88ce 0x97c12a81fe822b))))) (q (q (q (q (w 0x48627088168237 0x25ba092c0b70501 0x4ae30284570aa2 0x14620a7c0010165) (w 0x2c620a8c45103b2 0x129c07c416f9a32 0x3e6177816f1536 0x2f40648bcf1031)) (q (w 0x15cc54e883482fb 0x646679883c831b 0x11520d1c25f03b9 0xc6a0d4c45707aa) (w 0x58c29741bf876e 0xc9441b41cb8b42 0x22d20e9c83f0fee 0x18ec049420b804e))) (q (q (w 0x18ec3d78b468127 0x8a631d8b468437 0x45613483050229 0x4cc6708aad0d59) (w 0x15742e383230ee6 0xf5c119827905ea 0x30f415182a50b76 0xe62118c18f0ec6)) (q (w 0x8ce41e82570f5e 0x19a417883bb01b1 0xafc32585af06c6 0xbd4186883681b3) (w 0x95c2748a3d1642 0xb2c16b423b8c96 0x8ec61a88d70b6a 0x95c00f864b0466)))) (q (q (q (w 0x1d345cb4233907a 0x24e4e78093003e 0x77211dc5c906a1 0x66c02181ff02ce) (w 0x28654c80a08337 0x55212ac02714b5 0xf742bb85a906ae 0x12242ce8bb484c3)) (q (w 0x39a13ac4430a5a 0xcc417f879b026a 0x29e06480a704ea 0x3400880150059) (w 0x1fca13ac4b10942 0x97c2fe4279844a 0x14f212fc3450b5a 0xf2140c34502e6))) (q (q (w 0x17241fd803d923a 0x175c12e81fe8507 0x1a2c34683230ca6 0xa1e0a28aaa850b) (w 0x5a0cdc19b03a9 0x3600a8011001a 0x9a446e83bd0806 0x462e485c3068e)) (q (w 0x2ac2b4804b1831 0x187c2e488770c72 0x17e200ac4df1642 0xd94006840f0b66) (w 0x3c0034015802a 0x32003c0130016 0x142025c74309ca 0x11bc08640ab9596)))))) (q (q (q (q (w 0x12c288410d89ce 0x33c43f9404b8c8e 0xc1c2ef8a94851b 0xa04048861f01de) (w 0x2461a284f30486 0x110a077c47708f1 0x3240e18a1d03f2 0x21cc00641c38926)) (q (w 0xa06044800c83f3 0x100c2e7824104b1 0x4f42198175001a 0x5d631d84df0d32) (w 0x4c005800f0059 0x5860b08290805b 0x1072120c18703a9 0x4ec18e825d04a6))) (q (q (w 0x96615383ed060a 0x2eca016c02d101d 0x16ec54a42ab8596 0x244c0e8800c855b) (w 0x18ec3258693003e 0x9c45e0812283a3 0x74440084930247 0x7463fb80c9000e)) (q (w 0x9d215dc4130fd5 0x4f42884275803e 0x11b426f84130d32 0x7463f981d1057f) (w 0x15ac37181c300e1 0xb54146838d0fee 0x68a0e1c7f303a2 0x38407641a382ce)))) (q (q (w 0x76c121834301a6 0x3861a286270c52 0x3b620b806d0541 0x244070833103ed) (w 0x24631d817305c2 0x16843828a8d05a1 0x2c406e8903010a 0x51c19f8555131e)) (w 0x2a9c28b8a7d00ee 0x858926 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,17114513494),(2,139101174456372),(3,1335349),(4,140202833780944),(6,14631420108),(8,9445881510652963987496),(10,42540468468895521576820424262248939693),(11,9798992004),(13,3557179397),(15,140204712845519),(19,1876181),(20,9445881505701604638772),(21,127008962699303),(22,1148541614467588280),(23,1144040214466658388),(24,76472749417889753648914594),(25,139649050722388),(28,302088200883787143912926838834),(30,5192928283823740048429882445013154),(32,70126220915314025257164935),(34,125354191388688),(35,980486293957030775506220613649),(36,8191223660772775305358),(37,77379554463064067940032672),(38,477415648314859524),(39,572010484828798980),(40,8560081975006121230376),(43,9298122889581065306152),(45,69826371133527),(48,16980287575),(50,9195020328),(51,1148541614937571541),(53,9195003944),(54,9731907624),(56,138552828133500),(57,1098997070630109317),(58,53332153114677),(59,6980034645),(60,69827377405997),(62,123709958037664),(63,1148555359436914878),(64,127008962699471),(65,9445836453763486154914),(66,20937876497287605657332749321533554720),(67,9408839364679943987252),(69,1148548762098712766),(71,9297807599672186011656),(72,42373787587153792864157145507666755624),(73,1148557008570081442),(75,6107619413),(76,14362329174),(78,986405429000274068),(79,1013427576855248936),(80,77078319199895483877146748),(81,76473561164703735578198178),(82,137454054760658),(83,345768925643435161306464780321669658353704),(85,8560081973904729874472),(86,16979583063),(87,981902929958592674),(89,117661972291668),(90,140203236532400),(91,14295408692),(92,4686036002956609593431),(93,138000320208948),(99,1013427578131193942),(101,309517049491786097645614063637),(102,4685909891718393954325),(103,10000425012),(104,140202833731774),(105,80273342496853),(106,10000310324),(107,981903480318443653),(108,77380661434359818466115636),(109,8043753302521682133125),(113,529901207450737291282978316430),(114,224855832305670),(118,9408569148702166777896),(119,53882311630898),(120,58279955439636),(124,9408825884671951413410),(125,130857387614374),(126,69825901289513),(127,8322375767),(128,69825900986415),(129,118211795263540),(130,1026943325017047140),(131,311998672742952454156955869237),(132,68725651234869),(133,563008234316013609),(134,1153061707440627872),(135,558504632004263973),(137,534854476883333206077973372969),(138,9445881489759758876712),(140,567511831259004972),(141,102266460979240),(142,69827176079407),(143,490947339595644932),(144,1013432525932642388),(145,563000536660877332),(146,959372835851370548),(147,15101255893),(149,56631493320757),(151,134155788370125),(163,563003286044188704),(164,262461424355855866338312601604),(165,3355779079),(166,127008023158934),(167,1013427578130653271),(168,139095066730549),(169,959370085729984564),(170,139103590424764),(172,7859236316688711581841),(174,29140413915141),(176,6936804524215174332468),(179,95118829191208),(180,626471413061252976013914914901),(181,10773348927599370608644),(182,9002857885867223318580),(183,118761551675525),(184,563017027187785773),(185,125905154768936),(186,1148541614467448957),(187,9002839868169239298100),(188,125905692565556),(189,125905155432500),(190,8449617710279448502293),(191,123709353992340),(192,1026915284114505769),(193,1010191112170172821290177101856),(194,117112150016204),(198,77077544405109838929723433),(200,123153624596567),(201,3910989000341916581895),(204,604183958513105483256189067284),(205,4705979597358883394684320961953832),(206,9335151500565344010402),(207,127004801294376),(208,67076786659347),(209,8560118007649551155240),(210,126455515504774),(211,12886417449),(212,5839142991),(215,549493036447866899),(217,572014334193311791),(223,4021840619162602684460),(224,604171565252566992884712636468),(225,1148544363045322805),(226,9445872504002122743953),(227,102266460979345),(228,76471679389625042964070560),(229,4612154448320548741165),(230,572013784035213399),(231,1148541615004549206),(233,1008924522487529568),(234,8560118009300832780328),(235,7932829615108083712040),(236,139103723774005),(237,12013690932),(238,8560118009300698333224),(241,4686035995257410584622),(242,8523726907),(243,68725181653069),(246,1806001728584532012),(248,122609976574048),(250,1144038014773264510),(252,9445881518898026217662),(253,9408979022453518377122),(254,1139534415145738326),(255,102266259734690),(257,1148553159809441954),(258,2109620688964945342835172097466404),(259,463926289976598566),(261,1035951073892573280),(262,9408839394919600980130),(264,134155922612429),(265,123709421158563),(266,130300517253171),(267,7896165809441477500961),(268,101166680678452),(269,1148541064711774304),(270,436898647717355560),(271,138554371768461),(272,1035951623716372582),(273,1144053408674095230),(274,16980385985),(276,140202162528418),(278,77380587633839737316589620),(279,7449518127),(280,42540468488691076044788857716735795241),(281,9445881506797894500393),(282,490925348289355796),(283,572025875709927444),(284,990898032773185684),(285,1153061709319823575),(286,12953198727),(287,105014568730665),(288,8560118009300697546791),(290,1144053407936053374),(293,990909028627644563),(296,68725651152941),(297,106114751782952),(298,1135033564229763177),(299,139103255052384),(300,1148524018723618856),(301,16980090932),(302,106114751766568),(303,1153047412648288296),(304,9445872503453977682082),(306,1148544913673740498),(307,106114751537192),(308,12953460776),(309,11879456808),(313,463926290513428486),(314,1148557008301695191),(316,139103322144852),(317,12550823988),(318,139102986444973),(319,32039854985043496782700550),(320,119860458823823),(321,633902378396425620482678194338),(322,348491517859451388678909464449869545734184),(323,77379554359468629979152546),(326,117661972824168),(327,1771072099552969424901),(328,846777896022474804),(329,9002857885867223187508),(330,106115557072948),(331,9002857882567748780084),(332,1908776),(333,53332153114692),(334,47834259169287),(336,77076695575638383357132852),(339,106115287646248),(340,12886417461),(341,1148541612991053885),(342,9408965499558934593647),(345,1044962115666698327),(346,53881573187643),(347,990910679573217332),(348,262474118076930293647676858374),(349,123709823836320),(350,30225359338372845508296710),(351,17114603735),(352,1040450275608510599),(353,1026874047126208553),(354,16443416628),(355,139103053660244),(356,8781695140107338227888),(361,4575269945379467411500),(362,123709421158592),(364,9408979005958091751510),(365,869295894293446696),(366,139100906020916),(367,67076048461901),(368,16443547700),(369,9408884439713444389057),(370,1139516820946174112),(371,9076798001593970188423),(372,9002839860471583375411),(374,9002839868169843277876),(375,140202162692303),(376,1139514621251829812),(382,12415574057),(385,13503588675189469765710),(387,140200551743650),(388,8560302679978654875781),(389,1022420481855488052),(390,56629010014249),(391,14429610036),(392,56628070391816),(393,66498890031623878579757190),(394,17248821372),(396,1148545463832264791),(397,4021840609816753848364),(403,572014334193737775),(404,4095636601008770613294),(406,950348591616016516),(410,1148544913606451296),(414,4021840617514677665836),(418,15638241320),(419,15638257704),(423,103912372674668),(425,468430992672464943),(432,990895282853142580),(435,139101174472756),(436,53332153114644),(438,8781713155606768705588),(442,9445881522747994710178),(443,4612140928722553610260),(445,8117540287063730061449),(447,77077581316609641717039266),(448,7674710322558450933892),(454,139102583947456),(455,4649056922773817245740),(459,1837526928123871308),(460,1148557007630123060),(463,932334193106534532),(467,9408708773485896532020),(478,1153052362061488304),(482,6510305367),(483,123709823819969),(485,1148515222631358516),(495,140754468692020),(499,118210386124932),(501,139102718173317),(502,12953559092),(508,9002857885867223064628),(510,1013430876934627488),(522,5704589317),(524,32039855012066195602448405),(526,1148513574035144756),(531,572024229395554336),(537,140752589668557),(540,1112492474402766900),(544,1044962115666559063),(549,9408771827179080302737),(551,9261364524272049627284),(559,999917878962077846),(561,216057591799814),(573,14757823148216879308818),(579,1044961022799355956),(596,127008962355252),(606,314474552821491685660534865982),(607,563017029335490622),(614,7933054820930525577300),(616,32040076422541273759072332),(617,1153061708313092311),(618,866596112242166784197556568142),(620,1139536612759453748),(621,8322211925),(625,38388006895678800341073940),(652,139103657705574),(656,58830852235300),(657,4649056922774018555943),(660,936844940499099784),(666,57181517570055),(670,1062977070777794724),(673,140752992198832),(691,60480052568105),(695,76473561092631299206955168),(704,563003285440143392),(714,27204004159657834113449988),(715,722988418740655753939327975428),(716,69827377619015),(717,68726725238869),(722,1010196854899893411803036221484),(731,9335097462319832473764),(737,140203236532443),(760,6912720937),(838,1153061708313116862),(855,218254266122244),(856,15503843494),(857,1751958533056086060),(858,222652312633348),(863,3285261),(864,4094124070),(871,3318049),(872,3350817),(874,3252517),(877,56631359103055),(881,126459139588201),(882,1769972931565568044),(884,1783483730447679532),(886,1819512527466643500),(891,3285297),(893,1153027620231151761),(899,140754602934447),(901,56631627472937),(907,3219781),(913,3252551),(914,3285319),(919,1783483732595425356),(920,14647120165776485146642),(922,15052948535398095282194),(926,1148556459484610662),(927,122609976475774),(928,1148544912331382946),(930,1153061709118496958),(931,127008492937429),(933,32947139726638968994431054),(934,139103053660352),(939,3318111),(940,80273342496875),(945,6912786473),(948,2515281262251981704483688329297924),(950,1134986279256858657),(979,1220616),(981,38085258972469627065827366),(989,130857387729111),(991,140203236540631),(1028,4026966036),(1032,454896551270432809),(1053,32038674240281149647765508),(1058,68726724976693),(1062,1139544861982810300),(1068,68726725247014),(1070,5704687648),(1073,69827377741886),(1074,6308946005),(1075,563009333223923780),(1078,5704745013),(1082,1148541614467727558),(1084,1007678),(1085,4685932413567103205380),(1087,507957),(1090,69827377725500),(1094,138549270642784),(1095,106115691282594),(1098,65803398119358245669280176910197424134),(1104,468400752277233669),(1106,69827377872990),(1107,3557064724),(1109,968383332164452484),(1111,69827377872958),(1113,122060287959175),(1114,1035953273654026336),(1116,139102516682914),(1117,140752589643984),(1118,1153060608197492924),(1119,8523571287),(1123,1044953874094915729),(1126,2147622919),(1128,139102718173331),(1129,122602056712224),(1133,118761551667347),(1134,9408884439712974512304),(1139,69825498669118),(1141,1475915176178910044164),(1143,1842020082055028757),(1146,118761551667348),(1149,74357940935341591244529842),(1152,9445881522749001547998),(1157,30829305680793252013350916),(1158,4026966052),(1159,572025878663061551),(1161,16980336855),(1162,4161183782),(1163,69827377856604),(1165,1144040764491153513),(1166,1153052362061512877),(1167,9408974512256620175567),(1170,1153027619828400290),(1171,32039670540110861615570948),(1172,130300517498972),(1173,67626139820052),(1181,9335178530961013309619),(1183,5704687652),(1185,57181517258799),(1188,14610393321811267543116),(1192,68725651431484),(1193,563003285440069692),(1195,17114554581),(1198,1148557008100319422),(1205,468412297619251205),(1206,1564710),(1207,434214),(1212,29139205685253),(1214,563017030140936269),(1216,4612140932571314167849),(1224,113260906021007),(1225,5838544903),(1226,1148544913673797847),(1231,51682885386247),(1232,56631627194409),(1233,8523395679932774629508),(1234,127008694296791),(1235,106115557081250),(1237,139103724937380),(1239,563003284902903825),(1242,69827377856572),(1247,9445746394417134698656),(1252,1148555359436914881),(1254,436895898266763281),(1255,140204712960188),(1256,140203236311206),(1257,1026879545892315177),(1259,15369609380),(1261,9408852906269715513494),(1262,127008761372838),(1263,127008962699430),(1266,436900846203306001),(1268,8117414159882596286597),(1273,563017030140862524),(1277,77380661402821425928437922),(1282,4612172464368527310884),(1283,17114456257),(1284,58830784634918),(1288,8523702366),(1291,311315),(1292,137997098778716),(1294,563009333559468052),(1297,53198897996225465208152199),(1298,1108004270019068111),(1300,572024229395554366),(1303,1044953874766020741),(1305,562979093835259945),(1306,507923),(1308,572010485097603104),(1309,1153061709319692478),(1315,140204712845505),(1316,1139531666433941652),(1317,468430989316923428),(1318,68723436593172),(1320,8523595835),(1321,1318928),(1323,1153061705292308575),(1327,9445881440825787473990),(1332,936845490254913669),(1335,9408979015856448610466),(1338,16912310332),(1339,3910984495093021786156),(1340,6308945939),(1341,7674710322558450933896),(1342,68726255427661),(1343,6912622599),(1344,262474420308403212803259908100),(1345,4649056922774018572332),(1347,8389484636),(1350,68726054076475),(1352,4095636590559383044100),(1361,1148524020469465248),(1363,55531511914501),(1366,2751725575),(1367,140200686092464),(1369,1044962115666501694),(1377,17248010364),(1381,1368117),(1387,126459138875433),(1392,468429892825489444),(1393,69822545518633),(1402,140204712829121),(1405,58337681405932864185581713),(1412,140752589611201),(1413,15101255873),(1418,1153061707239112879),(1419,1153045214564942039),(1420,120960776315013),(1435,309517049787042102961060036652),(1436,1153061708313141438),(1444,1139538264443338916),(1445,4685950410921437724716),(1449,139102651064525),(1450,55529364168745),(1452,118761685901447),(1454,15101255815),(1457,46732801286149),(1459,4649056921673970106412),(1461,53329065574417),(1466,12684009508),(1471,1013431976446263501),(1472,923334691372802184),(1474,68726725247027),(1481,7181320245),(1485,9335178535360133562461),(1486,30829932870091758138081284),(1487,6308945958),(1491,5839167558),(1494,1148545463832068262),(1502,3910970981544823693333),(1503,30829305680793252013326340),(1504,563000534513369133),(1505,47834259144711),(1508,140203236565207),(1511,125908511531156),(1512,140204712976574),(1514,572025879535558743),(1518,140750441873570),(1520,16912310364),(1522,77380624464302782478155950),(1523,139102651064468),(1525,16980222145),(1529,55528894308372),(1532,6912647209),(1533,454892702778163205),(1534,468430992672546863),(1535,9445872504002324045969),(1538,5839044627),(1540,140752589594817),(1541,15101239489),(1545,563017029335531597),(1552,459414994304696340),(1554,314468810017979606455237853228),(1559,1144032512986611838),(1563,262474421489161483201370275844),(1564,139103590645953),(1566,60480119693353),(1567,69825901010991),(1568,140203236565158),(1572,6509895697),(1573,1787975784867209222),(1574,563003285440184340),(1577,5704687624),(1580,9445881521099197178046),(1582,139102583783508),(1583,262474420308416725801299705877),(1584,69825498636358),(1590,1099008066954502340),(1592,572025877991931983),(1593,4575269945379467411493),(1596,747666814557536356),(1598,69825498636373),(1605,12027628455864977121286),(1609,58337681405931763063046268),(1610,1436703261813415940),(1613,68726724984883),(1616,4575269946479180365861),(1621,224853684822022),(1633,9445602264933595472032),(1641,127008962683044),(1648,262149),(1650,140203236565127),(1652,123315045764145496264917068),(1662,50583239294995),(1664,563000536660934676),(1674,9372080965826292457557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc09a80ed0f0d 0x1cfc04887f9010a 0x1fec3fb83991002 0x70c33a87fd0f46) (w 0x189c0e04085851a 0xb8429e853b0662 0x21206ec59d0163 0x173c48e40e1857e)) (q (w 0x10cc45d841d001a 0xa6410984e70e0e 0x21407086990826 0x3c06940858386) (w 0x242069c0130016 0x24606986750e7e 0x38624989511899 0x1fdc40080910dc5))) (q (q (w 0x34c04281c30732 0x25c10e4091857e 0x2443fa87f7012f 0x275c0e7802881db) (w 0x104c34c817304be 0x4110856d1052 0x214069809101da 0x142014c7f30386)) (q (w 0x40634085830e 0x37616580dc8123 0x3b600382290051 0xc20d8b9301e1) (w 0x41a078c0c901da 0x269c4118b150982 0x1a6c33a8aaf05d6 0x21fc17a881f000e)))) (q (q (q (w 0x9a440c80ed102e 0x3b6078881d0052 0x174443f82f5050d 0xa6407684130bf6) (w 0x1c014869b04d2 0x3b634d8114800f 0x3b2069c0d30f51 0xa400380ed87da)) (q (w 0x10c4020832c800f 0xd7c13289db0612 0x8ea014c46d134a 0x3c633a88011586) (w 0x1c2e48acb01f5 0x15d41998894822b 0x23bc62587290ece 0x124c14e843d0246))) (q (q (w 0xe343fa88010836 0x4543fe87f7051a 0x1a2208ac0070a8a 0x104c141891d060e) (w 0x45434c85c90c72 0x4560698007068e 0x1a6c26982e30019 0x32450e41c18b92)) (q (w 0x18fc26089c88387 0x1c4249865b0a02 0x29bc1f9859d0382 0xcd446e85f5077a) (w 0x9a434d85c9068e 0x70608a800701a6 0x24406983470051 0x45600381150382))))) (q (q (q (q (w 0x1a4c06c84d30019 0x1b54380401f803e 0x25b404540d985a2 0x3ec3df818709e6) (w 0x17da045c0070b92 0x25c3fa40fb843e 0x130418c40978116 0xd1c04b882710ca)) (q (w 0x96204bc0070116 0x25e08a809701a6 0x34c1a3802905a9 0x2420e0c097000e) (w 0x25c0e082a7005a 0x267c5ce402d822a 0x130406280bf12de 0x9c418c8c2110fe))) (q (q (w 0xb42a2808b102e 0xc62048c007068e 0x4cc1f9881911a6 0x1a6c1d388dd0022) (w 0xd1c3f982a704d2 0x1c048808b102e 0x1fea003c02d01a6 0x30c67e4011948e)) (q (w 0x22e0d588a6805b 0xb34048c64513e5 0x30f417a82ac812f 0x2872061c18f054a) (w 0xa5a08ac4930332 0x21d20ccc0d513d2 0x1d8c061834b0c42 0x9ec47d40c389be)))) (q (q (q (w 0x30e2b880c28383 0xa941518277071d 0x74616c8070839f 0x15cc56b8bd1108d) (w 0x4bc00641f7800e 0x87611487fa8427 0x159c38582070f55 0x1474161423b831e)) (q (w 0x8a451d88008487 0xbd406986751586 0xbea114c4db0006 0x48a12cc6b50e1e) (w 0x996249825f8192 0x254c33188a1023d 0x5aa141c4931a02 0x2f8429181b901b2))) (q (q (w 0xa0c15886570926 0x25ac450844281b3 0x99412180d882d7 0xbea06cc49302d6) (w 0x254c33183b5192a 0x784249816b0373 0x79c26a424383be 0x1c5c3ab83390722)) (q (w 0x219c17d87090e1e 0x90c0f3c20f0b36 0x77c0f0849302d6 0x56c2d08a048487) (w 0x36624980d90486 0x254c3318023023d 0x2e12121c49301c2 0x249c151843d023e)))))) (q (q (q (q (q (w 0x195c2498be10a46 0x3642b982430562 0x9400e81b68507 0x110c00c828e803b) (w 0xa0c53b8189003a 0x124c5f082430562 0x3642b982650cae 0x124c33a81b88033)) (q (w 0x19d40f380070ae6 0x1c2b984510926 0x254a00ec1df03c2 0x219a012c0e10046) (w 0x941078a1d0046 0x114406c8019003a 0x8a424980070cea 0x148c08f88588033))) (q (q (w 0x124c5f086750486 0x8c03b85730cae 0x7600383690536 0xb7c1aa86030295) (w 0x1c9419c81a908ae 0xbec384870d0e2e 0x8c00e81e103be 0xda414d85710ae6)) (q (w 0x6400180770836 0x6600386750452 0x2f241a58ba7104d 0x15cc41b8835031a) (w 0x1fda012c0070ae2 0x38641380d98436 0x6600c802500ee 0x1a2c32884330019)))) (q (q (q (w 0x34434c863b09be 0x2d42be803c8313 0x104c34c85c90e8a 0x2d62448b16807b) (w 0x16ec2e48c3d0441 0x1a6417a81891672 0x4bc4204189800e 0x187c30780070186)) (q (w 0x1944006868d0b92 0x137c31d80d10d16 0x30e34c80010006 0x1fec32f82630555) (w 0x27ec0038567016a 0x17242dd863f01a6 0x137c31d868b0d1a 0x30c34c80010006))) (q (q (w 0x30e0c48018816b 0x183c30f86510425 0x137c014868b15ae 0x1a6400380d30c76) (w 0x882068c56b01a2 0x34c2b880d1007a 0x64061803d800e 0x1cf4346401985ea)) (q (w 0x13cc061c95d0be2 0x34600386751586 0x245404b802d1075 0xb632b849317c2) (w 0x187c32882130585 0x1a3434585cf0c1e 0x18ec00387fb0d36 0x2f840b5804c825f))))) (q (q (q (q (w 0x17c40e9816b8926 0x34432b80070cea 0x339411f41898032 0x1a4c41e418d9882) (w 0x4442741b78466 0x3c2008c007061a 0x442e489010142 0x4633a8ac30c76)) (q (w 0xb0c04983051001 0x1dc008800701a6 0xc143fd401189e6 0x4432b816a8127) (w 0x36400381890032 0x342050c0770006 0x4603b80030022 0x196a068c2711465))) (q (q (w 0x4ba078c65f041e 0x13cc03fc00300fe 0xa7c0c783070006 0x34407886030c7e) (w 0x6406980110926 0x1c03b80a10402 0x28603b800301b2 0x137c34c8275162d)) (q (w 0x137c05a80c281a3 0x1a6400380770006 0x2d44ca8092816b 0x137c00c80070be2) (w 0x28605080770006 0xc6a05acbc903ed 0x213a061cb851826 0x229c16580cb02aa)))) (q (q (q (w 0x2b5c48a81ad121a 0x1e4a06cc5711096 0xc141f686fb1892 0x643fd869b01b2) (w 0x1c05080250ae2 0x32c0fd807081b3 0x229c3fc835f0c22 0x31e45d68561121a)) (q (w 0x24540c381ad1882 0x15ac00c80d30cea 0x1c05085730ae2 0x32e06c85c90c72) (w 0x1c2288bc90585 0x31b410a829e825f 0x5ae62082e1030e 0x1a6c1828a0703f1))) (q (q (w 0xcc40b587f90e82 0xc26d829b0926 0x36431c80cb025e 0x15cc00c80d3004a) (w 0x24a00cc0070142 0x28401e80070ae2 0x63441440938032 0xf404980290197)) (q (w 0x15ac2b980190002 0x6600380d30142 0x273c00f85d105e1 0x8a4008401f8c76) (w 0xe3a008c007036e 0x2d8c04b802d044e 0x124c128865717c2 0x182413b80c28053))))))) (q (q (q (q (q (q (w 0x2a0c048402d8c06 0x250c016829f071e 0x94432b8be1031e 0x34c10e402d8926) (w 0x250c11d802c807b 0x124c5f08003007a 0x1dc00380190cea 0x1dc00880e10cae)) (q (w 0x273c5ba801e805b 0x7e26d884f1056 0xf600385710079 0x8c08f8b85053d) (w 0xc1b4829b003a 0x124c128803d003b 0x6d456b8025003e 0xb42b885730362))) (q (q (w 0x7e00c800701a6 0x140400683f30591 0x1fa011c4c109d2 0xdb4011859d1432) (w 0x9242bb8081031a 0x124c00f85c90a8a 0x4433a80290006 0xb0c03b80070032)) (q (w 0x6400386750052 0x209a008c01100ee 0x19d403b801103a6 0x742008c01f0a8a) (w 0x4ba011c5450196 0x8c05a82f5122a 0x6c42b9801f09b6 0x8e00380190022)))) (q (q (q (w 0xa648a82271505 0x90c014812f0039 0x195c2498be104a2 0x15cc00f86750046) (w 0x1c00c80110362 0xc8a008c011004a 0x2fe417a8295111a 0x13dc00c82490be2)) (q (w 0x344400820d0d32 0x34c000800309be 0x5200ec0070022 0x7bc34c85c90b86) (w 0x5400e884e802b 0x137c0688801041a 0x6412480d30006 0x5d200ac0110002))) (q (q (w 0xc00a80190492 0x812001c0110002 0xa54118401182be 0x19d431d84cd17f2) (w 0x1fcc2b8869b01a6 0x30f200ac0070006 0x5440b8b9f14ae 0x1a6c40e8571031e)) (q (w 0x1e00180070fe6 0x34c50387410019 0x1a6c1828c590ca2 0xc00385c90fe6) (w 0x1e06f80168007 0x4c005800f002d 0x22ac46d80ae8017 0xbbc235816f01f2))))) (q (q (q (q (w 0x18ec235845d0016 0x3e27980030852 0x1041dd831306f5 0xd7c0a6838b070a) (w 0x4e005833b08d6 0x564538c731011 0x4e45c082810151 0x76203800c8033)) (q (w 0x661358b810032 0x7e17c822f0d09 0x8e1448ca10515 0x24ea00cc1390031) (w 0x213400640258c46 0x2002014c5a90422 0xb63f987f70926 0x9f409d888f0add))) (q (q (w 0x3454412403d8016 0x4ec18083228083 0xbac041803c80ff 0x3201ec00b04fa) (w 0x36a041c4b9094e 0x1ac1a083a106b2 0x57408f409182de 0x10fc221865b0c12)) (q (w 0x24e064892b0192 0x223a04bc00b03fd 0x2c49240a18016 0x2d600589a68153) (w 0x8b2061c00b073d 0x2c05740cb8016 0x3460058afa815f 0x28a069c00b0795)))) (q (q (q (w 0x2c10140a38016 0x36e005837e81b3 0xdd2070c00b0339 0x2c45c40f98016) (w 0x4be00589a2823f 0x71a0b5c00b0391 0x2c5ee416f8016 0x626005823882eb)) (q (w 0xb92024c00b0091 0x2c26c418d8016 0x6b600582a0833b 0xa12018c00b0061) (w 0x2c08d41b18016 0x66e005819a8237 0x9820dac00b03ad 0x284190400b8016))) (q (q (w 0x6de054813b04ba 0x62e0c581b30379 0x32061cb590185 0x175c05a41b38956) (w 0x1a740a281b10d1a 0x9c45b341458c72 0x6e6307844e8363 0x2a02004c4130011)) (q (w 0x11bc02541bd835e 0x2332025c6a50826 0x14a405a41c7826a 0x2d20e4c417013a) (w 0x2a605481b704a6 0x9f407080a11985 0x281c0418188816b 0xf1461b40e19546)))))) (q (q (q (q (q (w 0x29e41388c610036 0x19400b41d18992 0x1d441f406b80d6 0x13240e64075904a) (w 0x14429481a4839b 0x74e0138848834b 0x17ca0ebc035002d 0x33461041e7882e)) (q (w 0x7de15c896e83df 0x205c4128021009d 0x9c4436890d0512 0x13e17b887e8043) (w 0x5a0fcc4f105cd 0x146442740d781ae 0x20c457a87f483f7 0x8061c7887e83ff))) (q (q (w 0x80e13881091782 0x81642982250ff9 0x208a0fec1fd0fe9 0x7f4418420d84f2) (w 0x83e64d828883fb 0x284252801d17fd 0x18bc09f86fb016a 0x1a840e282eb0d42)) (q (w 0x20aa05ac34704d2 0x20c20e2c851001e 0xc0a109c85b001e 0x856398847b072a) (w 0x29442cf84750979 0x86e422810905ee 0x8762c78bd51071 0x426422874b0211)))) (q (q (q (w 0x886401800f0fe9 0x896413800f107d 0x28d447385950569 0x55c08d8240844f) (w 0xa2445382af0d82 0x317a08dc271002a 0x3c42b422984e2 0x43c404422d905a)) (q (w 0x2002117c271114e 0x8d4107423198ba 0x824453420f859e 0x1a8400542099012) (w 0x8ce28b81ca8017 0x20620fec1fd104d 0x88c41f4235841a 0x88e10981fd001e))) (q (q (w 0x8e6424800f1051 0x24fa11dc06d00a1 0x906436823f821e 0x1fec138811f103a) (w 0x13c00a4243909e 0x1fd405a821684a3 0xdc07584bb1492 0x21fc17b81f712de)) (q (w 0x2d6121822f017a 0x2d408e82f910f1 0x150c163803c816b 0x2d43f982690d42) (w 0x23d4006403d8486 0x94405e84f109d6 0x1d1c23584c1003e 0x90c01e88311046))))) (q (q (q (q (w 0xf61388240803f 0x7a00cc06d0031 0x2c2c41b401f807a 0x2d4c0f840b58ff6) (w 0x8d210bc0b50e8e 0x85e13882170482 0x20f440083151611 0x7e00f81fd042e)) (q (w 0xd7c08f80a71049 0x3c111800b0472 0x71404c82130442 0x6c485400b803e) (w 0x207c0d0896f18a6 0x9c433f84c10e8e 0x1644425882d045a 0x2c2c981e90b1e))) (q (q (w 0x2344061800c8017 0x244c5a9846b0122 0x61c4ef8104803f 0x2f45f340a792de) (w 0x9c443f82f90046 0x244c2a1800c820b 0x1fcc13486a117d6 0x414138824103d3)) (q (w 0x13ac009800c820b 0x208a009c74709e2 0x41413880130482 0x416121800b0ad6) (w 0x23aa10bc9130031 0x314c4b7801b026a 0x1d1c40f81a110ba 0x81413884c11072)))) (q (q (q (w 0x164c2c8884b1422 0x4644364105820a 0x15ac1388013104a 0x714007822d0016) (w 0x47c3fa400b820a 0x205c11f8020820b 0x20c44168271020a 0x2c0fe86750016)) (q (w 0xc34980f88043 0x20c401080f99066 0x1f2005c00b1056 0x1c4220888d0982) (w 0x7ec1a381ef0322 0x99c11d402188a2 0x24340c881570eda 0x116426081b1028a))) (q (q (w 0x2efc4c9803f01d6 0x25bc17a81870456 0x308443f80c5017e 0x8442d834701fe) (w 0x544400845103f6 0x2f9c40e400b8016 0x82407fc0bd0192 0xd1c009411f909e)) (q (w 0x82406481e9028b 0x208a0a8c00b023e 0xd1c10480c90026 0x47e005811f02a2) (w 0x205a0a8c1ff1065 0x2c10480c9020a 0x68608f81fb03b2 0xfc22c84c101b1)))))))) (q (q (q (q (q (q (q (w 0x2fc4b78801177e 0x18e40ef8c21018a 0x20c40fd802110b6 0x2e005811f0342) (w 0xa243fd82cb02a9 0x9c407f8bf31082 0x294416988108043 0x2d4c26080a71422)) (q (w 0x29e57182710e8e 0x43a06cc1571355 0x229c14480d91086 0x63206cc27117e6) (w 0x32407fc7f30276 0x8405382fd01b2 0x1cc61740a78016 0x10a40a6846b0c5e))) (q (q (w 0x55c4d5823880e7 0x2094064893f17e6 0x2c01080a700e6 0x3fa010c00f08a2) (w 0x82405e80c917ce 0x86010800b05fa 0xa200ec40d0039 0x35a014c62d0102)) (q (w 0xb0451280df09d6 0x10a40a6874708d6 0xac42340738c7a 0x208c0648bf312de) (w 0x2c010884f00e6 0xae0ec81048043 0x15e406885b70141 0x20a43c682af0a36)))) (q (q (q (w 0x2dac1658c7302ae 0x324436893f17e6 0x1fd40fe802b102e 0x20b40058ae305fa) (w 0xae01081fb03b2 0x7ec01581d901f1 0x2a4402d402b8042 0x9c40a58c6102ba)) (q (w 0x20c400584c914f2 0x3a202dc02b0042 0x32039c96f0116 0x12bc16583fd013a) (w 0x2f405f817f0292 0x57417b888d00e6 0x214c138887f15c6 0x1c4418819108de))) (q (q (w 0xac010805b0016 0x55c669884680b7 0x324a045c90d16aa 0x1e640a1808b0596) (w 0x21fc62482fd05ea 0x8403881fb0016 0x2e015880100b6 0x64434e888d0219)) (q (w 0x20c403888010016 0xac02d885b0042 0x5401182268017 0x8a200ac2711012) (w 0x58c0b28015009e 0x40428b8a7f04e6 0x16c4050401584e2 0x4ec03f832317ca))))) (q (q (q (q (w 0xa64350826905d6 0x1fcc064811a8043 0x3c2a280210552 0x9c4080801f0532) (w 0x4cc42e402b8016 0x9a417a82cb0646 0x1ff4340886d0d42 0xac2c9858f103e)) (q (w 0x82408c402b803e 0x2094064886d00b7 0x3c138802b045a 0x85c3c3401f803e) (w 0x5401388288057 0x2c0a88435105a 0x1514010407f803e 0x7c03f80030fea))) (q (q (w 0x2b4122401f8016 0x7c22880610006 0x6d200fc00b17f2 0x22cc22f80df07d6) (w 0x2d4c23581f10062 0x8401e82348043 0x8410288388043 0x4030820c8043)) (q (w 0x2fe4010825703fa 0xc60be88348043 0x209201ec20b1031 0x1fe007883f024e) (w 0x7e005801f0041 0x214c0138015108d 0x7c41184510016 0x7c429822e802b)))) (q (q (q (w 0x7c00a8831019a 0x865348016802b 0x560058bf90029 0x144029806d011d) (w 0x8c0ab8915030e 0x324138893f0202 0x9a442980150016 0x2fe400f82991002)) (q (w 0x302c40040158016 0x7c00a8823107a 0x10d458580708047 0x54011883d1002) (w 0x36c5514015803e 0xaf428e82690532 0x1c2417d81e10562 0x14d41178bfd08c6))) (q (q (w 0x214c138887f0256 0x954400813b0426 0x542a2885b0006 0x8200ac01f0016) (w 0x7e09f826d047a 0x2e0058bf90029 0x5642581451059 0x7dc074803712dd)) (q (w 0x190408e8237149a 0x8e00580150043 0x22e2c681c3103d 0x8e00580230042) (w 0x3cc06f84eb0259 0x2443c981b50032 0x62047c46b13ba 0x1fd43c6806d0392)))))) (q (q (q (q (q (w 0x8543058515011e 0x61c01b80eb0266 0x71c3b982f512de 0x7b4374803510fe) (w 0x2fc00a81f70dca 0x474027807904e2 0x8c05e80c90c82 0x85430540158016)) (q (w 0x25bc0c385650a2a 0xd1c31e835f0ee6 0x205c37281ed0dd2 0x47400a808b103a) (w 0x19041388079009e 0x8c05f80c90016 0x13242cc8458802b 0x560f780148047))) (q (q (w 0x9c4116805b1011 0x209202dc015006b 0x2641a3800f0026 0x540e2805b0192) (w 0x13ec54382028027 0x2efc4c9899f01d6 0x31405f896f0456 0x4c1388c2110fe)) (q (w 0x2092009c00b002a 0x1ac02840158006 0x29fc02f80e880a3 0x7a02dc27117f6) (w 0x1143c8801f882e 0x105c0d240458ff2 0x1e2c134806d047a 0x16c02280270fe6)))) (q (q (q (w 0x4cc09a84e30532 0x229c35d80e702ae 0x4042a282290d66 0x16e027807904e2) (w 0x2c6412588b30eb1 0x4ec24482cb0982 0x29d4508808b08d6 0x16c41687fd150e)) (q (w 0xd601a805b8cae 0x32ac546848d0e69 0xd4c53f82290406 0x74c48d85170396) (w 0x2fc04c800f179e 0x9c42a28035017a 0xd621a805b045a 0xc412804104bd))) (q (q (w 0x2c32b805b006a 0x25f40e840358026 0x13dc320821d0992 0x7ac0d7825880b7) (w 0x9fc073405f8b26 0x80c26384fb092a 0x4ac43f805f020e 0x65c138801b078a)) (q (w 0x17e02d896f032a 0x32aa047c49519d1 0x23c0c14091838e 0xd2047c9af0122) (w 0x4e005801300be 0x209c419869d1811 0x4ba01ac07f002a 0xd7c270805f8612))))) (q (q (q (q (w 0x20fc41989a508da 0xd1c01a84350006 0x1fd203fc1c50442 0x8400540919816) (w 0x142010c01300fe 0x4b409880f31322 0x1fe05a882a80a3 0x27e413809f0fe9)) (q (w 0x2062053cb0b0fe5 0x2d641b8827028a 0xd7c236812100bd 0x3202fc127134a) (w 0xff40dc8185014a 0x4f4257846f02fe 0xd1c02f80b4814b 0x324009809f00fe))) (q (q (w 0x14c05540218042 0x1fdc14c826901d2 0x29a02fc8a702ae 0x17e02f807f824e) (w 0x37c4b7806b0109 0x1fdc14c826900a2 0xbd426080950576 0x12f44528133026e)) (q (w 0xf342de86cf01ce 0x55c244848f092e 0x229c0918b370dda 0x293410782710202) (w 0x20fa028c09f00be 0x14400782211616 0xd41104051813e 0xc9c10d8228806b)))) (q (q (q (w 0x1fc01e80310466 0x1440648035013e 0x4c00580210a8a 0x167c1a7809c8043) (w 0xbc3588835001a 0x1f41d58675106e 0x61c01b80eb0266 0x25bc15c8c250982)) (q (w 0xbdc17c80b310f6 0x2f4228887f00f2 0xbe61080c50192 0x1bc127809b026d) (w 0x1d4435f86f70da2 0xedc1e884990e9e 0x6c4100865d0212 0x11dc300845902e2))) (q (q (w 0x80c5e1803f01d6 0x8ac5df80370076 0x9c443f802f12de 0x308406480c5017e) (w 0xbe01080130016 0x1e417b801b0379 0x9c443f812b187e 0x6c4404401b8c82)) (q (w 0xe440844031841e 0x1c243a882fb0932 0xc406484631956 0x65c0ca820301de) (w 0x9c443f812b12de 0x2c010802f0036 0x2c2c416401b8026 0x12c40f40218ffa))))))) (q (q (q (q (q (q (w 0x20e40a080210002 0x4e009801b0ffa 0x19c48f849f0365 0x24200dc299004e) (w 0x1fc40b4021824e 0xc606387f4805f 0x24fc07481ab12dd 0x8401780358192)) (q (w 0x13c5de40218026 0x42c022883516d6 0x15cc421402f80f2 0xbe013802f13a6) (w 0x24a01bc0c906ed 0xee0648493041e 0x1ca01ac0351031 0xd4027808b177a))) (q (q (w 0x84009802f00f2 0xbdc5de40358016 0xf643f807300f2 0x1ff45438489078d) (w 0x11440a7403d807a 0x2c0098035007a 0x25f445f8328807b 0x2f54264805b0046)) (q (w 0x2062011c641121e 0x1cc0648023005e 0x4c0058035007a 0x9c08582388047) (w 0xdc01d402f845a 0x8940178003104a 0x8c009800b0042 0xbe16781b08043)))) (q (q (q (w 0x57c2b981130a42 0xd6000801508de 0xd401380091091 0x8c0108001002a) (w 0x42004c00b0026 0x15cc0af898115c2 0x8c009800b005e 0x11a008c4350042)) (q (w 0x23c55686af07ea 0x2dac09a8979017e 0x4441a804500ba 0x84009800b004e) (w 0xbf40ba400b8012 0x2c3fe88570d36 0x1d2005c0230026 0x84004800b0006))) (q (q (w 0x28bc00340098046 0xaec25180af08be 0x13845ae813d16fe 0xa64003c41308da) (w 0x1e2c180068017 0x32008c2eb02a9 0x702009c09d02b2 0x8e04b80218012)) (q (w 0x4a017c2a70249 0x38a009c00907da 0x2242258049010e 0x255c009801d09ea) (w 0x2418280b70286 0x76004802e8027 0xba2017c1cd0171 0x61c07482a3017a))))) (q (q (q (q (w 0x9a40ee81d500a6 0xa9c0b982e1068a 0x6a464540358012 0x1abc2118a17180a) (w 0xec419e40378e46 0x13dc10e802e8077 0x1fec0098792807b 0x26d2009c45110a2)) (q (w 0x20a01fc885037e 0x10a415b830f0186 0x2e6c05840478012 0x187c12d800905c2) (w 0x245a024c5a91692 0x15c4525404b81ba 0x12e02589f2809f 0x241a281730091))) (q (q (w 0x1734011800c8093 0x582011c7bb0422 0x774021800907da 0xd14153826903aa) (w 0x1e2a021c00902e6 0x10c013801f1892 0x240138817061e 0xea021c0270fe6)) (q (w 0x109c2818507098a 0x146187801e8077 0x44411802f0085 0xc412881f0fe6) (w 0x121c050402f804e 0xfb409d831d0616 0x5cc40082a704d2 0x10e0248009068a)))) (q (q (q (w 0x12a024c02f0926 0x12402180090c82 0x240178173068a 0x12600f87988087) (w 0x1db2025c4931892 0xc3c0254053803e 0x9c27b802d00e2 0x4a2025c0090926)) (q (w 0x16ec17a82471446 0x39c27d81690d06 0x2343c38a5302de 0xf9c00b80a316d6) (w 0xfe41878179017a 0x1fd40d3816d0526 0x22f431f864f0d42 0x16a412d8671004a))) (q (q (w 0x31f417084890096 0x12e0048043005e 0x4d42dd81e70f0d 0x167401d88af0b06) (w 0x27cc07889171696 0x147440086a70c82 0xbc5f0800309ee 0x12201dc009004e)) (q (w 0x39c072839707ee 0x140c2838aad0996 0x1c418780531472 0x12c01d802f17c2) (w 0xee00480270086 0x239c51484bf0679 0x27cc07889171696 0x14745f0803b0c82)))))) (q (q (q (q (q (w 0xee004804b005e 0x9400b82e70e99 0xa4c21c817b0c52 0x130407380bd0522) (w 0x2418782e10a06 0x13c1248380804b 0x2c43fd815702f6 0x16a42c18029082e)) (q (w 0x4d43c38009061e 0x1fd40d3825b004a 0x12c021802f18fa 0x674004803b0b52) (w 0x102012c0090076 0xa601384891872 0xa4418580bd0229 0x241708173054e))) (q (q (w 0x169423e80f08077 0xf4407380e5072e 0x51c2838aad0b02 0x10e00480508083) (w 0x15ac1a58331118d 0x20cc03b8ba70536 0x4d43cd804308e2 0x147442d803b0082)) (q (w 0x215c01483ed09ee 0x67400480270006 0xc01780251006 0x12012c009004e) (w 0x24a405840058012 0x4e40d640298012 0x1a400b402f8012 0x240bb403b80c6)))) (q (q (q (w 0x10e00482188083 0xa42024c0090525 0x2405b404b8012 0x14600481da809f) (w 0xb82029c0090589 0x2413d405b8012 0x18e00482dc80bf 0xbb2033c00906cd)) (q (w 0x2418740698012 0x1ce00480ca80df 0xb0a03ac00907d9 0x2408140798012) (w 0x20e00480d280fb 0x2d2a042c00907bd 0x242cb40878012 0x22e004836c8113))) (q (q (w 0x54a046c00903c5 0x24254408f8012 0x24e00480ce8123 0x64a04ac00901a9) (w 0x24153409b8012 0x27e0048360813b 0x15a051c00902cd 0x2407640578012)) (q (w 0x2ae00481a2814f 0x2ea057c0090335 0x240cc40b18012 0x2d62e680968013) (w 0x1fda045c0910116 0xfa008c0250022 0x123c25e82f7010e 0x9340ab8029092e))))) (q (q (q (q (w 0x17418881bb0316 0x1d4037801f0f1e 0x63c2b888390a3a 0x20f432087f7006a) (w 0xc41f84510022 0x942c180271032 0x3f401a87f68023 0xc41f8011104e)) (q (w 0x32008c027004a 0x193c0108671077e 0x18f4636808b00c6 0x20f441385a90102) (w 0x9440c805b09b6 0x8a010c51b004e 0x204048851b00b6 0x9400888370c7a))) (q (q (w 0x240eb80368047 0x12241378415013e 0xe4397803500ea 0x1fdc09d82f9011a) (w 0x31c455982df117e 0x190401188270836 0x4441b85770042 0x16c28e8003107e)) (q (w 0x9441c80271032 0x4604a80168013 0x12f2003c0070011 0xc2010c8af0b1e) (w 0x9c00181f5029e 0x2292003c009000e 0x125c24784d10652 0x8e00188328013)))) (q (q (q (w 0x9603e846b008d 0x2062013c7f50fe6 0x132c4f24025804a 0x6600c87868053) (w 0x3ac02a80590ed1 0x244c00c81350052 0x124c01684910916 0xa63fe87f7086a)) (q (w 0xfcc3c3826b14f5 0x1fdc2818501026a 0x252404d86ae805b 0x221453e80f1010e) (w 0x1aba018caa70c82 0x644e68949038e 0x30401888011226 0xb43fc8aa701ce))) (q (q (w 0x1fdc037806b0052 0x28d200cc0070ffa 0x22140788031010e 0xac40040318c82) (w 0xb400c81350062 0x1bc3fc806b0052 0x1e400387fd0fee 0x1fd400380270fee)) (q (w 0x4ec050831c8033 0x25c129802780ea 0x1d4051804900be 0x14c04e804f003a) (w 0xa604e82da803b 0x19c04e86a1036d 0x5c14c80ae8057 0x9c0f980a30086))))))))) (q (q (q (q (q (w 0x64134809d00de 0x940038079005b 0x1940cf8028804b 0x3c404388628053) (w 0x190424989f30062 0x4604980108063 0x2201ac00700f1 0x17da004cb371342)) (q (w 0x34205807b016a 0x45c07a80f7043e 0x15f403a81890222 0x1743d38039800e) (w 0x1c2c41b801f0f1e 0xbdc17c8009079a 0x29f4244848f0042 0x20d441c883d0276))) (q (q (w 0x21c0264009800e 0x19044428aa701e2 0x20f403780090043 0x1c01a88351072) (w 0x2c40fc80168013 0x28403986170c42 0x1bc002816b0602 0x2fac042800d0276)) (q (w 0x6400480670d42 0x72002c025005a 0x64002882700f2 0x1a840384009800e) (w 0x2440b80310152 0x1e404e882d1052 0x1c00c8005104e 0x136c2288230800b)))) (q (q (q (w 0x2002004c005007a 0x1a40c0400d80c2 0x11440158056802f 0x3f44274019800a) (w 0x15f4220402580c2 0x2400c84c9004a 0xf40024009800a 0x2b403840098012)) (q (w 0x26004800508a2 0x4401380a30095 0xa4008c09d00ea 0xf4004401984d2) (w 0x6440024009800a 0x243fb40258012 0x3c200ec01d0053 0x1ba4397815b15c2))) (q (q (w 0x338401b402b8ae6 0x172c07d402d955a 0x62401c811707fe 0x1d4027808d0912) (w 0x4cc003857d0cae 0xbe4267802b005a 0xacc559844103ca 0xa432088390afa)) (q (w 0x20dc41a8025117e 0x1c004800501fa 0x15cc00c401d803a 0x20d403b8029116a) (w 0x24002801d1032 0x2c2c3fc4005800e 0x260038829000a 0x206c00cc04f0149))))) (q (q (q (q (w 0x1c00480050002 0x2e00580048013 0x11b418a813d137d 0x1200ec0050826) (w 0x122415d402580fe 0x2c002813d0042 0x2c2c3fe400b804a 0x24002801d0016)) (q (w 0x31a005c7f50013 0x24002800b1816 0x2cc00c80048013 0x2422880050002) (w 0x1c00b80408003 0x26273801a800b 0x11640c3834b13a1 0x2e18c84c1173e))) (q (q (w 0x1940554017868e 0x27414c8011004e 0x46000880304d2 0x1cbc20c86d50111) (w 0x26bc36d80e719c2 0xba00dc517026a 0x6c3c3806d082e 0x5c3fd86e3078a)) (q (w 0x443fc87fd001a 0x29c0008007002a 0x4008800f0132 0x29c00487f6801b) (w 0x3c04c8061001a 0x2600080150022 0x4400484350005 0xa945fe81ce8013)))) (q (q (q (w 0x360048001031e 0x29a401d80510009 0x4ec0704005805e 0x7a007c075009e) (w 0x1e6c4018075011e 0xcc00480011892 0x6441f40118002 0x12008c0010022)) (q (w 0x1e1c5298083082e 0x240278053034e 0x114103800c800b 0x282452f8c3d0a9a) (w 0x15f4006c013031e 0x2403c8c490ad6 0x32009c001000e 0x1a6c009800b15ae))) (q (q (w 0x2403c8c49000a 0x160088001000e 0x44002800f0fed 0x1600080150032) (w 0x2400380790449 0x10d4002400b8002 0xc0008802801b 0xc424400f801a)) (q (w 0xe0008007001a 0x1dc0118b0b0015 0x3c00080030ae6 0x48005001a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h14 h15 h27 h28 h32 h33 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4077 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u100 Z2044 100),(R u57 Z2924 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1288,(R u101 Z2304 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z705 78),(R u79 Z1587 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z932,(R u100 Z1861 100),(R u100 Z2683 100),Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨Z400,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2358,(R u120 Z3305 120)⟩,⟨(R u79 Z766 79),Z1655,Z2548,Z3644⟩,⟨Z981,(R u101 Z1895 101),Z2771,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u12 Z463 12),(R u85 Z1482 85),Z2382,Z3382⟩,⟨(R u79 Z813 79),(R u100 Z1753 100),Z2592,Z3696⟩,⟨Z1016,(R u101 Z1937 101),Z2826,Z4016⟩⟩,⟨⟨Z173,Z1222,Z2219,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z556 79),Z1537,(R u79 Z2415 79),Z3503⟩,⟨Z899,(R u100 Z1800 100),Z2642,Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u120 Z2888 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3259⟩,⟨(R u78 Z716 78),(R u79 Z1599 79),Z2482,Z3608⟩,⟨(R u27 Z941 27),(R u100 Z1867 100),(R u120 (R u100 Z2692 100) 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z404,(R (R (R Z1443 u76 76) u91 91) u124 124),(R u78 Z2365 78),Z3317⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1692 65) 101),Z2557,Z3651⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u120 Z2790 120),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2166,(R u57 Z3118 57)⟩,⟨(R u12 Z475 12),Z1496,Z2388,Z3415⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,Z2601,Z3706⟩,⟨Z1026,(R u101 Z1941 101),(R u120 Z2837 120),Z4023⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1226 120),Z2250,Z3205⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1541,Z2420,Z3521⟩,⟨Z906,Z1811,Z2646,Z3810⟩,⟨(R u21 Z1052 21),(R u101 Z1995 101),(R u120 Z2898 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u120 Z2053 120),(R u121 Z2932 121)⟩,⟨(R u79 Z346 79),Z1335,Z2340,Z3263⟩,⟨(R u78 Z720 78),Z1641,Z2486,Z3612⟩,⟨Z946,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),Z2369,Z3322⟩,⟨(R u79 Z775 79),Z1712,(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z996,(R u37 Z1908 37),(R u120 Z2794 120),Z4001⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R (R Z1206 u32 32) u56 56),Z2170,(R u121 Z3143 121)⟩,⟨(R u78 Z492 78),(R (R Z1521 u14 14) u32 32),(R Z2404 u15 15),Z3475⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2610,Z3749⟩,⟨Z1033,(R u37 Z1960 37),(R u120 Z2841 120),Z4027⟩⟩,⟨⟨(R u78 Z284 78),(R u57 (R u27 Z1239 27) 57),(R (R Z2272 u76 76) u124 124),Z3209⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1545 78),(R u79 Z2426 79),Z3545⟩,⟨Z923,(R u100 Z1847 100),(R u60 Z2656 60),Z3818⟩,⟨(R u85 Z1061 85),Z2009,(R u120 Z2903 120),(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2064,(R u121 Z2936 121)⟩,⟨(R Z375 u136 136),Z1339,(R Z2351 u14 14),(R u120 Z3298 120)⟩,⟨(R u79 Z754 79),Z1650,(R Z2511 u33 33),Z3635⟩,⟨Z959,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),Z2124,(R u121 Z3036 121)⟩,⟨(R u65 Z443 65),(R u21 Z1461 21),(R u78 Z2373 78),Z3328⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1735 u33 33) u36 36),Z2588,Z3690⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),Z2804,Z4008⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4161,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1217 120),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3178⟩,⟨(R u78 Z504 78),Z1530,Z2411,Z3495⟩,⟨Z894,(R u100 Z1796 100),(R (R Z2618 u59 59) u179 179),Z3756⟩,⟨Z1039,(R u37 Z1971 37),Z2851,Z4033⟩⟩,⟨⟨(R u78 Z291 78),(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),Z3226⟩,⟨(R u78 Z651 78),(R u27 Z1571 27),Z2437,Z3550⟩,⟨Z927,(R u100 Z1855 100),(R u100 Z2676 100),Z3825⟩,⟨(R u85 Z1066 85),(R (R Z2032 u36 36) u56 56),(R u120 Z2909 120),(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4078 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),(R u120 Z2045 120),(R u57 Z2925 57)⟩,⟨(R u79 Z331 79),Z1293,(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z708 78),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z933,(R u100 Z1862 100),(R u120 (R u100 Z2685 100) 120),Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨Z401,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3306⟩,⟨(R u79 Z767 79),Z1656,Z2551,Z3645⟩,⟨(R Z983 u91 91),(R u101 Z1896 101),Z2772,(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z469,(R u85 Z1484 85),Z2383,Z3384⟩,⟨(R u78 Z817 78),(R u100 Z1754 100),Z2593,Z3697⟩,⟨Z1018,(R u101 Z1938 101),(R Z2828 u56 56),Z4017⟩⟩,⟨⟨(R u100 Z174 100),(R u120 Z1223 120),Z2220,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z562 u76 76) u91 91),(R u78 Z1538 78),Z2416,Z3505⟩,⟨Z901,(R u100 Z1801 100),Z2643,Z3794⟩,⟨(R u21 Z1048 21),(R u101 Z1986 101),(R u120 Z2889 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2049 100) 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z336,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3260⟩,⟨(R u78 Z717 78),(R Z1601 u91 91),Z2483,Z3609⟩,⟨Z943,(R u100 Z1868 100),Z2700,Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨Z405,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2366,Z3318⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1698 65) 101),Z2560,Z3661⟩,⟨Z992,Z1905,(R u120 Z2791 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,Z2167,(R u121 Z3132 121)⟩,⟨Z479,Z1500,Z2390,Z3447⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2604,Z3742⟩,⟨Z1028,Z1957,(R u120 Z2838 120),Z4024⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1227 120),(R u100 Z2251 100),Z3206⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u79 Z2421 79),Z3522⟩,⟨Z908,Z1817,Z2647,Z3811⟩,⟨(R u21 Z1057 21),(R u101 Z1996 101),(R u120 Z2899 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2933 121)⟩,⟨(R Z349 u69 69),Z1336,Z2341,(R u120 Z3292 120)⟩,⟨(R u78 Z721 78),Z1643,Z2487,Z3613⟩,⟨(R u27 Z953 27),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u121 Z2109 121),(R u121 Z2980 121)⟩,⟨(R (R Z429 u11 11) u137 137),(R u21 Z1452 21),(R u78 Z2370 78),Z3323⟩,⟨Z777,Z1729,(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨Z1001,(R u37 Z1910 37),(R u120 Z2795 120),Z4002⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z495,(R (R Z1524 u14 14) u32 32),(R Z2406 u15 15),Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1787 u33 33) u36 36),Z2613,Z3750⟩,⟨Z1035,(R u37 Z1961 37),(R u120 Z2842 120),Z4028⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1242 57),Z2276,Z3210⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1546 78),(R u79 Z2427 79),Z3546⟩,⟨Z924,(R u100 Z1849 100),(R u60 Z2662 60),Z3820⟩,⟨(R u85 Z1062 85),Z2011,(R u120 Z2906 120),(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨(R Z376 u136 136),Z1340,(R Z2353 u14 14),(R u120 Z3299 120)⟩,⟨(R u79 Z755 79),Z1652,(R u121 Z2516 121),Z3637⟩,⟨Z968,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1158 85),Z2135,(R u121 Z3037 121)⟩,⟨Z455,(R u21 Z1462 21),(R u78 Z2374 78),Z3351⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1749 100),Z2589,Z3691⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1933 101),Z2806,Z4013⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4167,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1218 120),Z2197,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z505,(R u78 Z1532 78),(R u79 Z2412 79),Z3496⟩,⟨Z896,(R u100 Z1797 100),(R (R Z2619 u59 59) u179 179),Z3757⟩,⟨Z1040,(R u37 Z1972 37),Z2852,(R Z4035 u32 32)⟩⟩,⟨⟨(R u78 Z293 78),(R u121 Z1268 121),(R u37 Z2287 37),Z3227⟩,⟨(R u79 Z656 79),(R (R Z1577 u15 15) u32 32),Z2439,Z3551⟩,⟨Z929,(R u100 Z1857 100),Z2677,Z3854⟩,⟨(R u85 Z1068 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2910 120),(R Z4072 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),Z2046,(R u57 Z2926 57)⟩,⟨Z332,Z1305,(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z714 78),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z934,(R u100 Z1865 100),(R u120 Z2686 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨Z402,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2361,(R u120 Z3310 120)⟩,⟨(R u79 Z768 79),Z1657,Z2553,Z3647⟩,⟨(R Z988 u91 91),(R u101 Z1898 101),(R Z2776 u56 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2164,(R u57 Z3112 57)⟩,⟨(R u12 Z473 12),(R u85 Z1487 85),Z2385,Z3390⟩,⟨(R u78 Z819 78),Z1756,Z2594,Z3701⟩,⟨Z1020,(R u101 Z1939 101),(R Z2829 u56 56),(R Z4019 u32 32)⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1224 120),Z2221,Z3196⟩,⟨(R u12 Z576 12),Z1539,(R u79 Z2417 79),Z3517⟩,⟨Z903,Z1808,Z2644,Z3795⟩,⟨(R u21 Z1049 21),(R u101 Z1987 101),(R u120 Z2896 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1084 21),(R u100 Z2050 100),(R u121 Z2930 121)⟩,⟨(R u79 Z343 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3261⟩,⟨(R u78 Z718 78),Z1634,Z2484,Z3610⟩,⟨(R u27 Z944 27),(R u100 Z1869 100),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R u121 Z2100 121),(R u121 Z2977 121)⟩,⟨(R u1 Z411 1),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2367,Z3319⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z993,(R u37 Z1906 37),(R u120 Z2792 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,Z2168,(R u121 Z3137 121)⟩,⟨(R Z484 u14 14),Z1507,Z2394,Z3449⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2606,Z3745⟩,⟨Z1029,Z1958,(R u120 Z2839 120),Z4025⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1228 120),(R u100 Z2254 100),Z3207⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1543 78),(R u79 Z2424 79),Z3524⟩,⟨Z920,(R u100 Z1845 100),(R u60 Z2649 60),Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u120 Z2901 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u100 Z2055 100),(R u121 Z2934 121)⟩,⟨Z353,Z1337,Z2343,Z3293⟩,⟨(R u78 Z722 78),Z1645,Z2488,Z3632⟩,⟨(R u27 Z954 27),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3912⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R Z1154 u151 151),Z2117,(R u121 Z2981 121)⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R u78 Z2371 78),Z3325⟩,⟨(R u12 Z795 12),Z1732,Z2583,Z3670⟩,⟨Z1002,(R u37 Z1911 37),Z2796,Z4004⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4159,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1215 120),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u78 Z502 78),Z1527,(R Z2408 u15 15),Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1788 u33 33) u36 36),(R (R Z2615 u59 59) u179 179),Z3752⟩,⟨Z1037,(R u37 Z1969 37),Z2849,Z4029⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1245 57),(R u37 Z2278 37),Z3211⟩,⟨(R u79 (R u78 Z647 78) 79),Z1553,(R u79 Z2428 79),Z3547⟩,⟨Z925,(R u100 Z1850 100),(R (R Z2670 u36 36) u56 56),Z3821⟩,⟨(R u85 Z1064 85),Z2020,(R u120 Z2907 120),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨Z392,(R u27 Z1352 27),(R Z2354 u14 14),Z3300⟩,⟨(R u79 Z762 79),Z1653,Z2541,Z3639⟩,⟨Z969,(R u101 Z1892 101),Z2753,Z3982⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z459,(R u85 Z1475 85),(R u78 Z2375 78),Z3372⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1750 100),Z2590,Z3692⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),Z2823,Z4014⟩⟩,⟨⟨(R u12 Z158 12),Z1219,Z2217,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z509 u76 76),Z1533,Z2413,Z3500⟩,⟨Z897,(R u100 Z1798 100),Z2630,Z3769⟩,⟨Z1041,(R u37 Z1974 37),Z2858,Z4037⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1271 121),(R u37 Z2290 37),Z3231⟩,⟨(R u79 Z660 79),(R u79 Z1582 79),Z2444,Z3598⟩,⟨Z930,(R u100 Z1858 100),(R u120 (R u100 Z2679 100) 120),Z3866⟩,⟨(R u85 Z1069 85),(R u100 Z2042 100),(R u120 Z2911 120),(R Z4073 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4084,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1080 21),(R u120 Z2047 120),(R u57 Z2927 57)⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3258⟩,⟨(R u78 Z715 78),(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨Z936,(R u100 Z1866 100),(R u100 Z2689 100),(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R Z2086 u33 33),(R u121 Z2943 121)⟩,⟨Z403,Z1431,(R u78 Z2362 78),(R Z3313 u124 124)⟩,⟨(R u79 Z770 79),Z1658,Z2554,Z3649⟩,⟨Z989,(R u101 Z1901 101),(R Z2777 u56 56),Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2165,(R u57 Z3117 57)⟩,⟨(R u12 Z474 12),(R u85 Z1488 85),Z2387,Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,Z2600,Z3703⟩,⟨Z1022,(R u101 Z1940 101),(R Z2830 u56 56),Z4021⟩⟩,⟨⟨Z179,Z1225,Z2222,Z3201⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R u78 Z1540 78),(R u79 Z2418 79),Z3519⟩,⟨Z904,Z1809,Z2645,Z3800⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R u120 Z2897 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨(R u79 Z344 79),Z1322,Z2335,Z3262⟩,⟨(R u78 Z719 78),Z1637,Z2485,Z3611⟩,⟨(R u27 Z945 27),(R u100 Z1870 100),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨(R u1 Z414 1),Z1447,(R u78 Z2368 78),Z3321⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨Z995,(R u37 Z1907 37),(R u120 Z2793 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1204 u32 32) u56 56),Z2169,(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),Z1518,Z2399,Z3473⟩,⟨(R u85 (R u65 Z862 65) 85),Z1783,Z2607,Z3746⟩,⟨Z1030,(R u37 Z1959 37),(R u120 Z2840 120),Z4026⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1235,(R u100 Z2260 100),Z3208⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1544,Z2425,Z3525⟩,⟨Z922,(R u100 Z1846 100),Z2651,Z3817⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u120 Z2902 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2935 121)⟩,⟨(R Z374 u136 136),Z1338,Z2346,Z3294⟩,⟨(R u78 Z723 78),Z1647,(R u57 Z2490 57),Z3633⟩,⟨(R u27 Z956 27),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),Z2122,(R u121 Z2982 121)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2372,Z3327⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R Z1734 u33 33) u36 36),Z2586,Z3689⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1913 37),Z2797,Z4007⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4160,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1216,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3158⟩,⟨(R u78 Z503 78),(R u78 Z1529 78),Z2409,Z3493⟩,⟨Z883,(R (R Z1789 u33 33) u36 36),(R (R Z2616 u59 59) u179 179),Z3755⟩,⟨Z1038,(R u37 Z1970 37),Z2850,Z4032⟩⟩,⟨⟨(R u78 Z290 78),(R u57 (R u27 Z1248 27) 57),(R u37 Z2281 37),Z3225⟩,⟨(R u79 (R u78 Z648 78) 79),(R u27 Z1566 27),Z2435,Z3548⟩,⟨Z926,(R u100 Z1853 100),(R u120 Z2674 120),Z3823⟩,⟨(R u85 Z1065 85),Z2026,(R u120 Z2908 120),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4118,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z395,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,(R u120 Z3304 120)⟩,⟨(R u79 Z764 79),Z1654,Z2547,Z3641⟩,⟨Z972,(R u101 Z1894 101),Z2770,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u12 Z462 12),(R u85 Z1478 85),Z2376,Z3376⟩,⟨(R u79 Z811 79),(R u100 Z1752 100),Z2591,Z3694⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),Z2824,Z4015⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1221 120),Z2218,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u78 Z1536 78),Z2414,Z3501⟩,⟨Z898,(R u100 Z1799 100),Z2641,Z3773⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),(R u120 Z2887 120),Z4039⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u121 Z1280 121),(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z702 78),Z1583,Z2450,Z3599⟩,⟨Z931,(R u100 Z1859 100),(R u120 Z2680 120),Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 (R u100 Z2043 100) 120),(R u57 Z2923 57),(R Z4074 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
