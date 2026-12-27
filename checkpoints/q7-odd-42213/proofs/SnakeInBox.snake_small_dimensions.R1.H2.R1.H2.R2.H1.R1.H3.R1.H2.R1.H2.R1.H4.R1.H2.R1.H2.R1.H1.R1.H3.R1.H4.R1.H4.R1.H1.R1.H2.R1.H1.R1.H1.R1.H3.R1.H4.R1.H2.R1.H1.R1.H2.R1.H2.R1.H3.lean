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
private def s2753598 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138552693194836) (lf 286725) (lf 286725)) (lf 7449468967) (lf 6107603027) (lf 2056315)) (node (lf 11745222791) (lf 12886417588) (lf 123709890928845) (lf 3178761)) (node (lf 999903581619568782) (lf 35738221944865) (lf 486445941139456036) (lf 3211601)) (node (lf 26940786647049) (lf 1695949) (lf 69826438291535) (lf 1753123))) (node (node (node (lf 4630618117) (lf 15301697636) (lf 4630618117) (lf 4630618117)) (lf 26941189333009) (lf 50583239688212) (lf 68727664902204)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 1576329145188302926) (lf 3326235)) (node (lf 15101075617) (lf 55531042086981) (lf 468430992672604198) (lf 3244383)) (node (lf 128105521160357) (lf 7315628109) (lf 16040960209) (lf 98967321215016))) (node (node (lf 13355835527) (lf 106114751766673) (lf 123709622509781) (lf 69826438225983)) (node (lf 14295670933) (lf 16980091067) (lf 17114587343) (lf 3244337)) (node (lf 55528894341157) (lf 14430101703) (lf 15638257893) (lf 3211631)) (node (lf 1433773) (lf 7449731143) (lf 1007715) (lf 123157382692916))) (node (node (lf 1207006484530069517) (lf 33538661834789) (lf 1810525) (lf 17249067201)) (node (lf 10403094669) (lf 69823350956079) (lf 9445746397716005191840) (lf 3227973)) (node (lf 56628003282983) (lf 14564237449) (lf 2056427) (lf 123154966773776)) (node (lf 7315365933) (lf 15101206735) (lf 2056419) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 15436791910) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 14295916691) (lf 8523833435)) (node (lf 1187857) (lf 4228358203) (lf 15101305037) (lf 3195149)) (node (lf 6509830161) (lf 35738154827808) (lf 130307497435301) (lf 3342673)) (node (lf 468400752277372964) (lf 1695939) (lf 13503516619794991923246) (lf 15301640227))) (node (node (node (lf 2508919334607006007301) (lf 15435915366) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35737416605713) (lf 9002984002601856041108) (lf 141304224768189)) (node (lf 945853788618653843) (lf 68723839311925) (lf 123710025162959) (lf 3309861)) (node (lf 417827) (lf 14295867589) (lf 128108608413863) (lf 3342687)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 17248919785) (lf 14362673192))) (node (node (lf 1140924421) (lf 12953460905) (lf 1794139) (lf 69826371108926)) (node (lf 172041) (lf 12953559213) (lf 53332690051105) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 14430036103) (lf 1908965) (lf 3342703)) (node (lf 1433763) (lf 4058707078566841466894) (lf 811059) (lf 15772057652))) (node (node (lf 13758505101) (lf 29140413874196) (lf 53332555767885) (lf 141304224555201)) (node (lf 14832607381) (lf 12953575611) (lf 1859683) (lf 3162439)) (node (lf 96218610196615) (lf 972891882010476680) (lf 13429720636300764741676) (lf 138548129792016)) (node (lf 11611185293) (lf 14027448465) (lf 1859763) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 17047404670) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 1744981) (lf 16980598971)) (node (lf 2951695233922430500872) (lf 8254906427) (lf 16980353237) (lf 3244303)) (node (lf 1319057) (lf 9445602264933595480224) (lf 9003056068993060733092) (lf 3277139)) (node (lf 97318121824421) (lf 1925339) (lf 16040911023) (lf 876579))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 11215908654132681342992) (lf 119311441748167) (lf 9445872513900345131196)) (node (lf 5704687637) (lf 11658900736126696767532) (lf 15101321423) (lf 3162411)) (node (lf 1466531) (lf 14295801989) (lf 9076843046387410583718) (lf 3342691)) (node (lf 385069) (lf 15906611405) (lf 17248886993) (lf 11275165736))) (node (node (lf 92918464454791) (lf 1466419) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 18925174811) (lf 139100905971885) (lf 53332622934048) (lf 3326269)) (node (lf 125906229469349) (lf 127008023044231) (lf 1925227) (lf 9663963152)) (node (lf 1925307) (lf 14966972615) (lf 2056437) (lf 116561118134336))) (node (node (lf 918828891648401540) (lf 9002857885867424759956) (lf 12839366271999406669900) (lf 3187075)) (node (lf 990895282853200020) (lf 17114341567) (lf 8634112179769926238370) (lf 3342663)) (node (lf 783718705347707014) (lf 1044953874766004360) (lf 15906676909) (lf 12080021539)) (node (lf 8707709976289488437388) (lf 15101206733) (lf 16980549845) (lf 16913031292)))) (node (node (node (node (lf 2483101701) (lf 15772418144) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 51132995510293) (lf 2072701)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 69825498701915) (lf 3195163)) (node (lf 15100813457) (lf 1630403) (lf 61029808365607) (lf 3277149)) (node (lf 128104984289447) (lf 6241787981) (lf 140203773452495) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 139654889193596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953460911) (lf 1108007568621101266) (lf 9445872510601273245884)) (node (lf 14295408787) (lf 12953559227) (lf 17114587355) (lf 3309867)) (node (lf 55528357437477) (lf 8412670172895966150788) (lf 57731273498665) (lf 3260781)) (node (lf 385059) (lf 5436465223) (lf 1071986469257216176) (lf 105565196386356))) (node (node (lf 9731907717) (lf 12550840499) (lf 14967087323) (lf 17249067261)) (node (lf 1794203) (lf 4362592315) (lf 123710025113761) (lf 3309887)) (node (lf 6641602578041397330052) (lf 15638077639) (lf 1007723) (lf 105562780467216)) (node (lf 4094042157) (lf 1712209) (lf 2056439) (lf 126456722931776))) (node (node (lf 96216999387271) (lf 417831) (lf 15101305051) (lf 3260675)) (node (lf 14966841487) (lf 1581121) (lf 55531981545509) (lf 3260747)) (node (lf 22542605918217) (lf 745551) (lf 139104127590605) (lf 1597475)) (node (lf 3288719375) (lf 15101206673) (lf 16443416757) (lf 125358553464916))))) (node (node (node (node (node (lf 17314365444) (lf 139652204838996) (lf 17314365444) (lf 17314365444)) (lf 4228243471) (lf 185823505580115) (lf 8523849851)) (node (lf 13892706439) (lf 12416614568) (lf 139103322218709) (lf 3227913)) (node (lf 122058542678158) (lf 35738289143856) (lf 468429893160960036) (lf 3244369)) (node (lf 57727649128485) (lf 1679555) (lf 69826438291503) (lf 1753251))) (node (node (node (lf 2483200005) (lf 15772450916) (lf 2483200005) (lf 2483200005)) (lf 35737416622097) (lf 9003002018649834406084) (lf 68727664771132)) (node (lf 10403094675) (lf 68723839311931) (lf 123710025195735) (lf 3293473)) (node (lf 1335331) (lf 55531042021381) (lf 495453140528185382) (lf 3277151)) (node (lf 128105521225897) (lf 6241755149) (lf 17248936169) (lf 105564391079976))) (node (node (lf 13356032135) (lf 12953460909) (lf 14564384981) (lf 69827176546398)) (node (lf 117110136283269) (lf 106115557138605) (lf 9371954918371161194702) (lf 3260721)) (node (lf 55528894275589) (lf 15503843527) (lf 1908967) (lf 3244399)) (node (lf 1417379) (lf 7449862223) (lf 1007699) (lf 125356405981236))) (node (node (lf 1207006484530044932) (lf 33538661720085) (lf 53332555817045) (lf 141304358772929)) (node (lf 10805747853) (lf 8523341883) (lf 9445746397716005126304) (lf 3260741)) (node (lf 6912548903) (lf 15638143185) (lf 1941613) (lf 125353990062096)) (node (lf 11879686309) (lf 1712335) (lf 2056403) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 1753195) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 14698602707) (lf 8523833403)) (node (lf 44533509398537) (lf 4094124083) (lf 16980386013) (lf 3244301)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 9003074085041039229124) (lf 3162451)) (node (lf 468396903785332744) (lf 1794255) (lf 13503584176538449985582) (lf 15302156388))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 35737416572945) (lf 9003002017000365523092) (lf 141304224719069)) (node (lf 1220629) (lf 68723839311917) (lf 140202833862871) (lf 3211559)) (node (lf 811043) (lf 15369609413) (lf 9076870068535266394310) (lf 3195235)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 17248919761) (lf 123156577386536))) (node (node (lf 2751537157) (lf 11879653521) (lf 6376104027) (lf 141304358985967)) (node (lf 270345) (lf 139101174472877) (lf 53332689952801) (lf 3244349)) (node (lf 99517413531813) (lf 15503777927) (lf 15638241449) (lf 3252619)) (node (lf 1532079) (lf 14027448519) (lf 679987) (lf 138550545711156))) (node (node (lf 11610988677) (lf 32988905898004) (lf 68725987057749) (lf 17248821441)) (node (lf 14832607373) (lf 140200686117051) (lf 6913040483) (lf 3211591)) (node (lf 127005338443943) (lf 1044949476048404616) (lf 13429788191944845393964) (lf 139647641436176)) (node (lf 15906218149) (lf 15101206733) (lf 1728691) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 125359358771296) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 51132995625029) (lf 17114816731)) (node (lf 2951695242168969035784) (lf 4501284810151336230938) (lf 16980353229) (lf 3326223)) (node (lf 1581217) (lf 9445602264933327044768) (lf 9003074083391570215076) (lf 3293523)) (node (lf 101716168335525) (lf 1053962173398220994) (lf 17114718415) (lf 1925155))) (node (node (node (lf 11074183301) (lf 16913358972) (lf 11074183301) (lf 11074183301)) (lf 106114751783081) (lf 122610110881991) (lf 9445872513900345000124)) (node (lf 46732801122309) (lf 11658900734477227950124) (lf 17114603743) (lf 3195179)) (node (lf 1859747) (lf 15369543813) (lf 9076870068535266164902) (lf 3178861)) (node (lf 368675) (lf 15906480269) (lf 17248886961) (lf 15771959336))) (node (node (lf 9731907719) (lf 434227) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 18925436955) (lf 16980091061) (lf 53332622835744) (lf 3211583)) (node (lf 99517413499013) (lf 14027382981) (lf 893035) (lf 10939924496)) (node (lf 1053944579064430754) (lf 16040714439) (lf 2007267) (lf 14362869824))) (node (node (lf 148437156888591) (lf 9002839869819446395028) (lf 12839492372788973043788) (lf 3195139)) (node (lf 990895282853200012) (lf 17114325179) (lf 1876069) (lf 3162443)) (node (lf 1035923583015338118) (lf 647245) (lf 16980484301) (lf 12080930868)) (node (lf 1433647) (lf 123709085556881) (lf 16980549813) (lf 17047249022)))) (node (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 50583239802948) (lf 68727732019293)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 69825498701903) (lf 3244315)) (node (lf 15101075617) (lf 1728707) (lf 495453140528414790) (lf 3293533)) (node (lf 101716168335497) (lf 7315529805) (lf 140203773452463) (lf 16912769148))) (node (node (lf 11208302727) (lf 11879702673) (lf 1108004270019068102) (lf 2089087)) (node (lf 117110136283283) (lf 139101174472891) (lf 140202699579599) (lf 3326251)) (node (lf 29139809902597) (lf 1630279) (lf 7047274537) (lf 3309933)) (node (lf 483375) (lf 6376005711) (lf 1153052362329948336) (lf 13087703092))) (node (node (lf 11342520453) (lf 12148170899) (lf 14832853147) (lf 141304359002337)) (node (lf 14698111123) (lf 69823350956091) (lf 141302345441441) (lf 3350935)) (node (lf 8412490009117514285188) (lf 14564335813) (lf 1941739) (lf 13087408144)) (node (lf 7315267629) (lf 53331750412305) (lf 2023651) (lf 12885778496))) (node (node (lf 11745239183) (lf 516135) (lf 139103053766869) (lf 3293443)) (node (lf 104464343318670) (lf 35738356260913) (lf 59930430971973) (lf 3293515)) (node (lf 57727112241189) (lf 876623) (lf 139104127590573) (lf 1597603)) (node (lf 7449485359) (lf 1712273) (lf 17114783975) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 15034138720) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 14430150867) (lf 8389615707)) (node (lf 13892968591) (lf 12886417576) (lf 15101305045) (lf 3293449)) (node (lf 1318945) (lf 35738289143840) (lf 486444291670442020) (lf 3260753)) (node (lf 57727649128457) (lf 1794253) (lf 69826438094895) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 8117540287063797563540) (lf 563017030879117372)) (node (lf 12013707411) (lf 68723570860085) (lf 140202833862875) (lf 3178789)) (node (lf 303139) (lf 1459212463857246212) (lf 495452590436827174) (lf 3293535)) (node (lf 128105521160329) (lf 14027432133) (lf 17248936145) (lf 13087604776))) (node (node (lf 891803995215036551) (lf 11879686289) (lf 15101272279) (lf 69827176546366)) (node (lf 954862087049461892) (lf 12953559221) (lf 1843297) (lf 3309873)) (node (lf 88253503491431971867082756) (lf 13893165191) (lf 15638257833) (lf 3285391)) (node (lf 1532077) (lf 6375989263) (lf 1007667) (lf 126455917625396))) (node (node (lf 9731940485) (lf 32988906012708) (lf 68725987057755) (lf 17249050849)) (node (lf 12684894357) (lf 8523341871) (lf 9445746397715736690848) (lf 3293509)) (node (lf 6912598055) (lf 14564335753) (lf 68726792429645) (lf 9664552976)) (node (lf 12685025453) (lf 14027448465) (lf 2056371) (lf 1753283)))) (node (node (node (node (lf 1597575) (lf 1925334) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 14430134419) (lf 17114833147)) (node (lf 1771031555610981269512) (lf 8254890043) (lf 139103053717709) (lf 3326221)) (node (lf 53330676293649) (lf 9445602264933595545776) (lf 9003074085041039229092) (lf 3195219)) (node (lf 468400752277372936) (lf 1925327) (lf 17114718439) (lf 15435874339))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681343016) (lf 9003002018649834291348) (lf 139104664527069)) (node (lf 3556941829) (lf 68723570810925) (lf 15101321431) (lf 3309863)) (node (lf 1351843) (lf 13758931077) (lf 9076870068535266394278) (lf 3228003)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 17248919729) (lf 125355600674856))) (node (node (lf 2751602697) (lf 12953460881) (lf 8255152219) (lf 9445881521099734106334)) (node (lf 2147647496) (lf 16980123837) (lf 53332555735073) (lf 3277117)) (node (lf 125905692598437) (lf 127008023109831) (lf 15638241449) (lf 3187075)) (node (lf 1925295) (lf 14966989007) (lf 67076786634802) (lf 139650057355316))) (node (node (lf 13758472325) (lf 6936804533563976614036) (lf 68725987057741) (lf 1157564759124213952)) (node (lf 846764701211852940) (lf 12953575599) (lf 13060772241828668530722) (lf 3227975)) (node (lf 127004935774343) (lf 1044953874094915720) (lf 16980484325) (lf 11274616867)) (node (lf 15906349229) (lf 1712333) (lf 9224480056518695862450) (lf 1597547)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 51132995624981) (lf 17114816699)) (node (lf 114908697043081) (lf 12819341499) (lf 9298167940976811344076) (lf 3178773)) (node (lf 1843361) (lf 9445602263833815416992) (lf 9003074085041038983332) (lf 3342675)) (node (lf 92919941079177) (lf 1679437) (lf 17114718383) (lf 1335403))) (node (node (node (lf 13221666949) (lf 17046683755) (lf 13221666949) (lf 13221666949)) (lf 11879702697) (lf 9076798002144061571270) (lf 9445872513899808129212)) (node (lf 1243039680132456452) (lf 11658900736126696718380) (lf 140202699612375) (lf 3244331)) (node (lf 1351717) (lf 125908377247941) (lf 1908841) (lf 3195245)) (node (lf 483373) (lf 8707854109071898083468) (lf 1153052362330144976) (lf 138549740404776))) (node (node (lf 11342520455) (lf 3959857203) (lf 6376087579) (lf 9445881518900173848766)) (node (lf 1269907) (lf 16980091053) (lf 53332488618016) (lf 3244351)) (node (lf 125906229502117) (lf 14564253893) (lf 909419) (lf 92368640737296)) (node (lf 1417261) (lf 16040714383) (lf 2007251) (lf 123158187999296))) (node (node (lf 148439304617999) (lf 9002857884217955877012) (lf 123709890978005) (lf 3227907)) (node (lf 990895282853150860) (lf 17114325167) (lf 59930162520133) (lf 3195211)) (node (lf 1384489) (lf 745549) (lf 16980484269) (lf 12885426211)) (node (lf 3288719399) (lf 14027432081) (lf 16443547861) (lf 14363033684)))) (node (node (node (node (lf 1409392645) (lf 139653010145376) (lf 1409392645) (lf 1409392645)) (lf 1450033) (lf 50583239802900) (lf 68726792364093)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 1576312652513886286) (lf 3277083)) (node (lf 12953329809) (lf 1859779) (lf 495453140528414758) (lf 3162463)) (node (lf 101716705222821) (lf 6241755205) (lf 9372022478413690945710) (lf 17046683683))) (node (node (lf 13355786375) (lf 106114751766697) (lf 1108007568621101254) (lf 69827243663455)) (node (lf 12147925125) (lf 12685107381) (lf 14967038159) (lf 3178801)) (node (lf 55528894308389) (lf 21878128711) (lf 7047258153) (lf 3342701)) (node (lf 876591) (lf 7449747535) (lf 1153052362061512880) (lf 116560312827956))) (node (node (lf 11342585993) (lf 12550824083) (lf 14967070875) (lf 141304359002305)) (node (lf 14698373275) (lf 4362592303) (lf 9445746397716005191888) (lf 3178821)) (node (lf 1368103) (lf 14027366537) (lf 1958123) (lf 116557896908816)) (node (lf 4094009381) (lf 53331750395921) (lf 2023635) (lf 15772155968))) (node (node (lf 13892722831) (lf 4161159206) (lf 14832853205) (lf 3326211)) (node (lf 122056529363086) (lf 35738356260897) (lf 59930162274341) (lf 3342667)) (node (lf 26940786663433) (lf 876635) (lf 9298226494919463764140) (lf 14227767331)) (node (lf 4228243495) (lf 15101206673) (lf 17114783959) (lf 14227955796))))) (node (node (node (node (node (lf 1335429) (lf 15302574180) (lf 1335429) (lf 1335429)) (lf 4058562945784431820814) (lf 14698586323) (lf 8389615675)) (node (lf 927837190414786694) (lf 1531963) (lf 139103322218701) (lf 3178765)) (node (lf 4362346513) (lf 35738289045536) (lf 486445941139210276) (lf 3293521)) (node (lf 216195324652584968) (lf 1925325) (lf 13503584176538450182190) (lf 15033720928))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 9003002018649834406036) (lf 68726725247036)) (node (lf 14161191059) (lf 35738221977645) (lf 15101321435) (lf 3227941)) (node (lf 319523) (lf 1459221259950268420) (lf 131407277777063) (lf 3318163)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 17248936113) (lf 116559507521576))) (node (node (lf 1122313) (lf 106114751733905) (lf 15101272277) (lf 69827176415294)) (node (lf 270357) (lf 139101174472885) (lf 53332690051153) (lf 3326257)) (node (lf 88255274378863047984037892) (lf 15503909063) (lf 15638257833) (lf 3309935)) (node (lf 1925293) (lf 7449731087) (lf 811091) (lf 12080472116))) (node (node (lf 11611021453) (lf 32988906012692) (lf 68725718605909) (lf 17249050817)) (node (lf 14832279693) (lf 11732696719620923932718) (lf 9445746396616225063072) (lf 3342661)) (node (lf 10847144907794660253730) (lf 1044953874766020804) (lf 68726792429613) (lf 15771762704)) (node (lf 15906250925) (lf 15101206735) (lf 1859795) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 16913186940) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 14698569875) (lf 16980599003)) (node (lf 2951623176328392572936) (lf 4228341811) (lf 14832804045) (lf 3211535)) (node (lf 1297089473536073744) (lf 9445602264933595545760) (lf 8707908163813707907236) (lf 3227987)) (node (lf 468400752277356552) (lf 1794243) (lf 16040911055) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 11215841098488869093392) (lf 122610110882003) (lf 9445872513900345131228)) (node (lf 5704425477) (lf 11658630518499585720364) (lf 140202833862863) (lf 3326247)) (node (lf 1368227) (lf 15369674949) (lf 8781695141208057757862) (lf 3309923)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 15906513073) (lf 126455112319016))) (node (node (lf 1188972292932182020) (lf 7084346957107568115856) (lf 6241869851) (lf 9445881521099734106302)) (node (lf 1269787) (lf 12685058221) (lf 53332622934096) (lf 3309885)) (node (lf 99517145063557) (lf 118211393151111) (lf 1908905) (lf 3219847)) (node (lf 1532067) (lf 16040730831) (lf 2023669) (lf 13087801408))) (node (node (lf 13758734477) (lf 9002857885867424759972) (lf 68725718556749) (lf 3162371)) (node (lf 990879889287708812) (lf 140200686117039) (lf 15504023779) (lf 3293511)) (node (lf 127005338427527) (lf 1044953874766020744) (lf 15906676941) (lf 11275624488)) (node (lf 15906218125) (lf 14027432081) (lf 16980549861) (lf 1925315)))) (node (node (node (node (lf 1409359877) (lf 15033262176) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 46734814781461) (lf 16846119099)) (node (lf 6493974569610265067656) (lf 12819325107) (lf 1826911) (lf 3277077)) (node (lf 12953329809) (lf 1614019) (lf 1892455) (lf 3178845)) (node (lf 101716705222823) (lf 5436448837) (lf 16040714415) (lf 1925283))) (node (node (node (lf 13221798021) (lf 17047576702) (lf 13221798021) (lf 13221798021)) (lf 106114751783057) (lf 999917878962176198) (lf 9335178535360133824700)) (node (lf 12147925139) (lf 106115557187765) (lf 14967070935) (lf 3260715)) (node (lf 29140078370853) (lf 125908377182341) (lf 7047274597) (lf 3244397)) (node (lf 876589) (lf 1695823) (lf 1153052362330144944) (lf 139649252048936))) (node (node (lf 92918464454789) (lf 483379) (lf 4501428942933745877018) (lf 9408965512754617893054)) (node (lf 1532059) (lf 1564735) (lf 123710025212065) (lf 3277119)) (node (lf 125906229436549) (lf 15637995717) (lf 876643) (lf 98965710602256)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 2007219) (lf 125357211287616))) (node (node (lf 9731956871) (lf 9002857885867424645268) (lf 139103322218715) (lf 3252619)) (node (lf 12819062927) (lf 1144019871287689390) (lf 59930162520101) (lf 3244363)) (node (lf 26940786663461) (lf 876621) (lf 15906480301) (lf 12886237248)) (node (lf 4228259887) (lf 1843409) (lf 16443547829) (lf 123159530176596)))) (node (node (node (node (lf 2483134469) (lf 126459138850916) (lf 2483134469) (lf 2483134469)) (lf 35737416622121) (lf 46734747664404) (lf 68727664902236)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1576329145255452750) (lf 3293467)) (node (lf 15100813457) (lf 1613893) (lf 4058752127208773959718) (lf 3211615)) (node (lf 101716168319113) (lf 7315497029) (lf 17248936173) (lf 17046986878))) (node (node (lf 11208351879) (lf 11879686313) (lf 1108007568553951430) (lf 69827243663423)) (node (lf 14295408773) (lf 139100906021045) (lf 17114587351) (lf 3211569)) (node (lf 55528088969221) (lf 21878325319) (lf 15638257893) (lf 3162479)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 1153051262549885104) (lf 14362771508))) (node (node (lf 756683911430455428) (lf 1482805) (lf 9224371956933029675162) (lf 17249067233)) (node (lf 12550627475) (lf 8523358271) (lf 8302034753247350751392) (lf 3195205)) (node (lf 3154452519) (lf 15638143173) (lf 1925347) (lf 14362476560)) (node (lf 7315234853) (lf 1513254010252525584) (lf 2023603) (lf 138551351017536))) (node (node (lf 113811198713999) (lf 106115288703145) (lf 16980353243) (lf 3350935)) (node (lf 122058542678170) (lf 35738356162593) (lf 486445941139456068) (lf 3178833)) (node (lf 57727649128487) (lf 1486246157188972620) (lf 1957999) (lf 14228414548)) (node (lf 3154436111) (lf 1728595) (lf 16577781975) (lf 15772319828))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b613685d704ed 0x9de05e8153059e 0x20ee05e814f04d9 0x106a41ec6030c8d) (w 0x74a41fc61f0b86 0x191a175c2eb05de 0x17e419c42ef8b86 0x174431a48418bee)) (q (w 0x2c413346358c72 0x10d2421c2530c73 0x1452422c5fd0976 0x9f2287c50f0ba6) (w 0x51c0df82e502be 0x19c433b86a50d6a 0x1456001866f0cea 0x193210cc219010d))) (q (q (w 0x1092423c5dd0bc6 0x109a212c42d0baa 0x1834317442d8bc6 0x17f421c48498be2) (w 0x213630186229097 0x213e13a819f04e1 0x214606a80b701d9 0x10de21b85dd0879)) (q (w 0x10a2429c4a90682 0x1fe242ac0c30662 0x1f7a42bc8010ada 0x74a42cc81b0236) (w 0x146a42dc2e905da 0x1974319485d89d6 0x165410d485f8c1a 0x218e3a786f490c3)))) (q (q (q (w 0x1c6638c87450e71 0x217a39cc60d0c65 0x74a432c2c70be6 0x12fc425486785ea) (w 0x21ae1a4804490d3 0x14c2436c56d0a15 0xd1c21d486f868e 0x21ce301864290e3)) (q (w 0x108a43ac25304d1 0x180c32248778652 0x21ee306863090f3 0x17f425f83490879) (w 0x54441181d2887b 0x10da43ec12d0296 0xb7c323487f8692 0x220e0b481d29103))) (q (q (w 0x1ce2442c16d0089 0x14dc40947398cb6 0x1a663a78698910f 0x74a444c5df04e1) (w 0x7fc13e488b847a 0xca421241ff8406 0x223612483148407 0x18d2447c2d7060d)) (q (w 0x1c9c37d48918ada 0x224e0df837f0d72 0x4a44ac25b04e1 0x19fc35d48978692) (w 0x101421346bb837e 0x226e17881029133 0x18ca44ec5c90a05 0x74a44fc2d30be6))))) (q (q (q (q (w 0x17c421348a18c22 0x125c26948a38922 0x229e2b98634914b 0xd2421d48a98926) (w 0x22b616f83069157 0x1244457c60d113d 0x9d42f5842a9163 0x22ce2fc8151065e)) (q (w 0x140a44bc319112d 0x182432348b589d6 0x22e6307845e916f 0x107a45dc48709b9) (w 0x1ae40df48bd8b96 0xf4e1e9859c8d73 0x36e20780db08bd 0x226e08d84b31135))) (q (q (w 0xdc245fc48f0405 0x9f2460c3d9008e 0x117426148c385be 0xf4608180fb07a2) (w 0x17b222ec32f0a21 0x172c13344c38c2e 0xdfc4318740918b 0x622464c589118f)) (q (w 0x183432648cb826a 0x233e3a58674919b 0x74a468c0030d6a 0x118421548d385a2) (w 0xafe15f88d291ab 0xdfc00188cf0ded 0x234e1298264919f 0x140246bc74b0ded)))) (q (q (q (w 0x11fc22f48d98b82 0x15e428548db81b2 0x237e129827c91bb 0xb0616082d503a5) (w 0xbda470c1510a19 0x238e08180fd0532 0x13fa33ec67f0cf9 0x225233fc41b0b8e)) (q (w 0x180c30f4895816e 0x239e16f88de91cb 0x23a62de81e70b69 0x5c2475c5b50afa) (w 0x74a476c209032e 0xb2442d48ef8c2a 0x23c608983150626 0x187a479c3d909a9))) (q (q (w 0x170c20e48f58ac6 0x23e6089830e91ef 0x19d633b86750005 0x19de13485cb0839) (w 0x23ee10782090621 0x16dc2de83a90af9 0x23fe06b80fe91fb 0x188a480c40b0985)) (q (w 0x1aec3a449038552 0x241e1cf861e920b 0x21d2484c0ab0841 0x23440df490b8162) (w 0x24362e2826691a3 0x243e48182a90162 0x2432488c7a30f42 0x6fa481c9030552)))))) (q (q (q (q (q (w 0x172413e46b58d6a 0x10742e1861e9227 0x245e2e084fe922b 0xdfa48cc1050199) (w 0xadc0e946f78dee 0xb3c15e81d29237 0x247e2e18622923b 0x36422f49218836)) (q (w 0x249630984b91247 0x9a2493c1110141 0x15ec28649298162 0x24b62e286469257) (w 0x118c467492f9186 0x19c433780029263 0x19c606a80fe8cdf 0x24a2477c56111dd))) (q (q (w 0x195a499c1250252 0x24de30989358972 0x1d7a49cc49709a1 0x1834327493b809a) (w 0x23b609788ec927b 0x8142c482db1209 0x3d2482c6430c8e 0x2b4066493f8226)) (q (w 0x250e089830a9283 0x2724a2c0d501e1 0x1714311494780ce 0x252e19b84249293) (w 0x253613380ab0855 0x9ca4a7c2f30cad 0x1244213495184a2 0x255606c80f092a7)))) (q (q (q (w 0x1c7a4abc0a301f9 0x1284431c37f10c6 0x185630a894e92b3 0xc22108c211010d) (w 0xb0c48d494f8456 0x256e25684de9237 0x10a24aec31f0849 0x1724280495f880a)) (q (w 0xea42db496184d2 0x1ec04f49638b7a 0x11141fb836892cb 0x25a6254843492cf) (w 0x25ae20584a30869 0x149e2dd85270b7d 0xae615c82c903a5 0x14724b6c4b30ca1))) (q (q (w 0x1d3c36f496f89d6 0x9ba4b8c7010dbf 0x25ce0e2825902b6 0x25d62c085831125) (w 0x25de24383eb09cd 0xc3c18a824310b5 0xf9c25484e492f3 0x25f624484e692f7)) (q (w 0xa724bfc48b0c65 0x23d40f8429d81ae 0xac016826c9303 0x26162b686309307) (w 0x261e2e985e904dd 0x19f400149898a1a 0x262e2fd852c8cfb 0x14fc4c6c5ff0a61))))) (q (q (q (q (w 0x1dc04f498f89de 0x264e255884a9323 0xf5a4cac4eb0a41 0x23bc327499780fa) (w 0xfdc2a1836e9333 0xec01f80969337 0x267e2418426933b 0x74a106c20d11dd)) (q (w 0x14aa15dc2cb0576 0xd2c4cd49a189de 0x19442ca88ee9347 0x235c37049a58caa) (w 0x269e19388d786fe 0x163430a88671349 0xbcc32848678bf6 0x19524d4c8ef03a6))) (q (q (w 0x56a329c6530bb2 0x862018c03103d2 0xfc10841e987aa 0xc60968030807f) (w 0x13c2108c55d0b39 0xc5c19c4219863a 0xf5618b88408673 0x5c2278c44510a5)) (q (w 0x4bc0b94171825e 0x15f62ad857c82e7 0x5620adc12d02b5 0x15741e94159825a) (w 0x15ae2a9856a87a7 0x59a2b4c5530ad1 0x4940a24167824e 0x162e2aa858a828b)))) (q (q (q (w 0x16222c3c5550b0d 0x155c27645898aaa 0x51e092814689db 0x11720a4c1250291) (w 0x17bc495445d8bea 0x19560e789728b3b 0x1452420c55512e9 0x19ec0014515824a)) (q (w 0x19ce33980028cf7 0x6fa001c6790005 0x1acc0df46798d62 0x6fe35b81be8d63) (w 0xdfa359c6f306fd 0x1be41bf46b78dea 0x1bd637d837e8de7 0x100a1bfc6fd06fd))) (q (q (w 0x1c3c20146f98e26 0x1bf638884028df7 0x100a387c7150805 0x1c2c201470d8e1a) (w 0x1c2e39684ec8807 0x13b2388c73109d9 0x1cbc27647138e56 0x1ba63a686e889db)) (q (w 0x1cfa38ac74d0e39 0x1d3433c471d8e9a 0x1ace3a686b28cf3 0x1a22201c74d0805) (w 0x1d3c39a46898e9e 0x19ce3a786728e57 0x1ada358c74f0d61 0x1d3c38646b78e9e))))))) (q (q (q (q (q (q (w 0x1c4e3a787128e1b 0x1a9a341c74b0d05 0x1d2c37046a78e96 0x1bb63a586ec8dc3) (w 0x1c2a37dc74b0df5 0x1d14371470b8e96 0x1b0e3a286c28dc7 0xa382c7450e09)) (q (w 0x1d140df40038e8a 0x1bce3a286f2837f 0x1a7a342c7270d09 0x1c9c351469f8e4e) (w 0x1b9639386e48d47 0x1c1a377c7270ddd 0x1c9c38d47078e4e 0x1c9639387248e37))) (q (q (w 0x1bd233dc7270cf5 0x1c9c37c46f58e4e 0x1a4e36d86928df3 0x1aba350c6db0d41) (w 0x1b6c36846af8db6 0x1a3636d868c8da3 0x4a363c6db0d8d 0xe2400946db8fde)) (q (w 0xc6e18d80128713 0x4a18bc3170025 0x1fb400947278ef2 0xc6618c80128e5b) (w 0x4a18ec31d0025 0xe3c00943838706 0x1cbe3d28012871f 0x4a398c7e90025)))) (q (q (q (w 0x1f3c00947358fc6 0x1d163f880128e7f 0x4a3a5c7f30025 0x1fac009474d8fca) (w 0x1de63f380128e9f 0x4a3d2c7bb0025 0x441c940138eb6 0x1d6e3bd83928023)) (q (w 0xe4a004c0090725 0x1e5c3ad400d801a 0x1b6e3cb86da8727 0x1c9a10cc1330431) (w 0x1e5439647278246 0xc76099831c8e5b 0x13b2388c12b0e21 0x4ac38944ed8256))) (q (q (w 0x1c2e095870a8e27 0x1cc2397c76f0e5d 0x1dfc39a47318f16 0x1cfe3bb873e8e6b) (w 0x1d2a3a2c79b0e89 0x1e0c3a6474b8f3e 0x1d3e3c7874e8e9b 0x1e923adc7870ef1)) (q (w 0x1d4c00947798ee6 0x1dee09e89608027 0x9923d2c13d0a0d 0x23423ddc13d113a) (w 0x94c13347cf84aa 0x1f961f384dc8fc7 0x8323f3c31f09fd 0xc3c328865303ca))))) (q (q (q (q (w 0x17f425f82f10626 0x1fa609e8264841b 0x10aa3f5c4910c69 0x15fc32247ed863e) (w 0x1fc622184288fdf 0x9643f9c03304dd 0xc407a46558caa 0x14042e0861e90a7)) (q (w 0x24ae20088ce913b 0x10fa4b0c1350a05 0x22f41334973892e 0x18cc0f388a092eb) (w 0x243431141e78c6a 0x24360b088d09143 0xaca4d5c60d0ca1 0x9c24d6c6790d92))) (q (q (w 0x74a32ac2590caa 0x28211bc241046e 0x4d4018818f008e 0x124c07949af82ea) (w 0x26ce0b1851c9363 0xb8c0c481390d71 0x22da4dac2e504f6 0x9ec0c648b78932)) (q (w 0x26e605b8734936f 0xa724ddc16312dd 0x26fe30889bd84b2 0x115a4e0c311046e) (w 0x4940c449c381a2 0x102c46d49c5824e 0x2a246dc60f096e 0x35412d89c7881a)))) (q (q (q (w 0x3844ce49c9816e 0x1944e4873081c3 0x273608b87629397 0x26dc025867b1369) (w 0x273e063841c936b 0x274626684cb05de 0x10724e9c39f0841 0xa4c06984630802)) (q (w 0x1ae434e82b50c16 0x9e433d80030d9e 0x4e409f815f018e 0x186412f818f031a) (w 0x334057867c93ab 0x2766025867c93af 0x4fc33e49db93ae 0x27664ec818f13bb))) (q (q (w 0x13424efc4630835 0x26aa4f0c4630932 0x27962fe89e3897e 0x195a4f3c5fd1355) (w 0x184431949e9897e 0x27b603b810293d7 0x12fc4f7c2f113cd 0x110c21349f18cba)) (q (w 0x12444fac0c113e7 0xc924fbc4050be6 0x27e627f8501027e 0x26b24fdc1110eb1) (w 0x124431b49fd83c2 0x28060b1852093ff 0x3042134a0389d6 0x281e1d88632940b)))))) (q (q (q (q (q (w 0x21da504c3411089 0x4439f4a0b891a 0x282506c009001a 0x171413e4a0f80ca) (w 0x284e065818a9423 0x1d2a50ac127024a 0x285e41b8009001a 0x286603280590141)) (q (w 0x1f642fe865d1355 0x280c41784bf105e 0x2642501c33b068e 0x1dc4354a1b80a6) (w 0xbc41884a1d80a6 0x20d4510c65d143f 0xc8c0144a238fb6 0x289609f804b015e))) (q (q (w 0x1e22513c4130b99 0x28a6092812b0a02 0x19d24fdc11313f5 0x10e2515c18b027e) (w 0x2352516c4050886 0xbc441748d58156 0x110c21a8a03068e 0x11ac26a4a03880a)) (q (w 0x15643108830945f 0x1b241574a318aa6 0xa3451ac6791467 0x54c1d881f0946f) (w 0x74c00480bd01ea 0x36406b87311396 0x3fc03b807d00f6 0x2724411878b0206)))) (q (q (q (w 0x28e603b87449397 0x6040bb8a2b0d69 0x28ee2e086070a02 0xa2417381bf0dad) (w 0x187c2ac8a36947b 0x17e44fa4a378c4e 0x156430f4a3f880a 0x188c30289589483)) (q (w 0xa243224a43909a 0x291637a89590d72 0x10da523c2570b99 0x29261a4800d097a) (w 0x11f424783310e62 0x101422184270852 0x17e406089c91046 0x293630386229497))) (q (q (w 0x2152527c5fd0cad 0x7ec32248558bf2 0x31c2104a5183ee 0x1afc35b832114a7) (w 0x76c2a98a510462 0x18c252ac1090216 0xb4c2f986010cce 0x126c24c8a5494af)) (q (w 0x29562b184cf14ae 0x295e0fb81fb0c91 0x15ac39e86c70462 0x76c52a839b0996) (w 0x2672265c1090216 0x14c03b886b00ce 0x28644e0874b10b6 0x20dc3b5866707f6))))) (q (q (q (q (w 0x26764e482d30f3e 0x267452ac65d10f5 0x17cc2b1821d0996 0x132e1698109020a) (w 0x28644e48a1b0e7d 0x132c52cc75907f6 0x4240858105043a 0x1fbe30087ee8997)) (q (w 0x13f40c581270cdd 0x107420d804d015e 0x1acc383840107be 0xeec2b587330e76) (w 0x154c26a84d10736 0x286450d874494b7 0x29763b489c907f6 0x296c08281090996))) (q (q (w 0x265a265c21d03b6 0x15d442d83930682 0x199c2dd855b0ae6 0x170c4e74a5b87f6) (w 0xd641b18434939f 0x16ec2db85d90bc6 0x1d4c42d85750c62 0x19142bf8a5b0ece)) (q (w 0x199c18882d7139e 0xb4c08285f311b6 0xb5c333831094bf 0x297c24b84cf13a2) (w 0x27461698109020a 0x26761698a211339 0x2964084810513a2 0x2746084810b020a)))) (q (q (q (w 0x1914510c57f0b75 0x6dc0de823094b3 0x29864ed870894bf 0x276c1bf4a6387be) (w 0x299e2aa864494cb 0xb5c4ed837f0ab2 0xb4c08986670622 0x13e40c54a6993c2)) (q (w 0x95c14985cd04f6 0x114c36686b9056a 0x2564001867b08aa 0xb4c12f81131446) (w 0xbac4f34a2385f2 0x288a535ca550aea 0x884066841714d2 0x874531804d044e))) (q (q (w 0x288e1dd83230642 0x2992534c0ab0199 0x29841ef822b0fb6 0x29b6142826c94c3) (w 0xad435c827b0525 0x8ac11382210316 0x1b3438483df009a 0x1724001867d0cf6)) (q (w 0x2ac53681350a02 0x100422a8453083a 0xb4c5118a6106fa 0xc84514817504be) (w 0xeec265867f0646 0x8744e884d509a2 0x4140848a5c86fb 0x20c44f08a6488ab)))))))) (q (q (q (q (q (q (q (w 0x19840898a1e9447 0xb14511883914bb 0x8ac5314a238776 0x13441dd8a230fbe) (w 0xc841be845509aa 0x8742658a290cfe 0x15ac39586be86fb 0x76c1cd84cb8462)) (q (w 0x1acc399856a9447 0x154c0ed839b14df 0x29ce025818a94e3 0x1b94118832503ea) (w 0x15ac39e873b0d8e 0x29d60ed84fd073e 0x296a537c55314dd 0x18c43ae82d70fde))) (q (q (w 0x236c33389f70622 0x4144ce82c70be6 0x1dfc42d47ef8212 0x199c2ba89f70622) (w 0xc4252dc55b058e 0x296c3f74a7790b6 0x27dc3e847ef820a 0x3e44a34a798216)) (q (w 0x1d743bf87ff10b6 0xb1c33389f70622 0x1fbc24b84cf07b2 0x1fbe084810514f2) (w 0x76c5374a7988aa 0x7d45088a5094f7 0x198450f4a1183ee 0x13ac2c4864294fb)))) (q (q (q (w 0x19e435e4a7f8b82 0x942834a818462 0xdf410e8a789507 0xf7c35986fe94f3) (w 0x2a04171827c950b 0x141c2e481d702ee 0x9f2543c39709fe 0x13fc28385c902ee)) (q (w 0x1c243638a5e9513 0x2a241cb83df150a 0x288c333831105ae 0x297e17c821d1422) (w 0x2a12545c2e31501 0x1d945118a87950e 0x297c08b8a110ea2 0xeec24c82c705f2))) (q (q (w 0x2a360ed856a94bf 0x200c41785ff1405 0x2a344fc84eb14fa 0xf7c38086df0e56) (w 0x280e10e82c705f2 0x75c0fb86c30461 0x12842838a890e46 0x280c1ba83970736)) (q (w 0x1b0e17c83bb092e 0x45c3b5866713dd 0x1b0e52f84970d86 0x1c8e192867d0dcd) (w 0x4fc4674a03804a 0x280c27f85070aae 0x297e24c8a6f1452 0x158c52a89f71005))))) (q (q (q (q (w 0x2d2547c2c70be6 0x4fc548c66f0d2a 0x2a3c5148a030a0e 0x89c1ee80cd14be) (w 0xeec12f86c3009a 0x27e2361c4d509a2 0x1cac5468a850aae 0x2a3e1ef87010dbe)) (q (w 0x29444618a8b1511 0x17242e081d702ee 0xe6c27f85071452 0x2a2e5478377072e) (w 0x89c1ee8a5f0199 0x12645458a5f809a 0x19644664a8b8776 0x2a5601280cc9527))) (q (q (w 0x19cc09f804b0a0e 0x1c043958a8d1452 0x1c7c250472b87be 0x28a409f8a978ce6) (w 0xdd41cb839b0a0e 0x28b254cc3bb0e56 0x1f443f08a9b8bfa 0x2a2c54c8a9d8456)) (q (w 0x125c26a837d0d86 0x1402361ca7909a2 0x19644f34a8b8aae 0x157410982be9533) (w 0x26ec3ec4a9f825e 0x17f4466857f0b1a 0x2a1a550c7e10cb2 0x284424c83bb14be)))) (q (q (q (w 0x1e6441882f914bf 0x2a1e1dd849914e2 0x1caa551c5890c89 0x8ac16f8a89072e) (w 0x12645388a870fbe 0x17242904a878776 0x2a1c54d8838954b 0x134424b86c31002)) (q (w 0xdf61be8a7909aa 0x159411886c706fd 0x187c52881d90aa6 0x180c42684990936) (w 0x1afc0fa82308d87 0xc8c27e86730316 0x76c06580c70842 0x273e4e7861e94f3))) (q (q (w 0x4240858a1514f2 0x31c014867494f3 0x18427a84f70196 0x1b0414586890b9a) (w 0x76c1188a810d7e 0xc09f818a8053 0x7d415786cd0196 0x181422880290376)) (q (w 0x76c2b289591486 0x7dc13e4061942a 0x171451d81770d13 0x189c30f889d03b2) (w 0x188c20180289477 0x8c454086bd0c0e 0x1b2a014c56503b6 0x188c09f82af0cea)))))) (q (q (q (q (q (w 0x9f406585c50316 0x2a1e0dd81f703ea 0x76c03083790052 0x2902030ca151476) (w 0x1b0c0304a3b8aa6 0x97c085810914f2 0x13436140619476 0x4a409288c30316)) (q (w 0x28ec1bf89db024e 0x159424c84d50776 0x2962520c6030c3e 0x87417c82fb0cda) (w 0x2966301863b0c32 0x95c2c484eb0b99 0x1bd43a38893148a 0x49c092818a948b))) (q (q (w 0x1bcc37e8a44954f 0x2964361804d154e 0x7642b185651482 0x213424c861f14a2) (w 0xf6451d84c50c06 0xf7a520c4d50776 0x181c383861f0aca 0x28ec1188a810d8a)) (q (w 0x189a52cc3bb148b 0x2aae2b38aa983b2 0xabc366870507bd 0xeec51d8aad9486) (w 0xc8433f4aaf89aa 0x6ec5574ab18aca 0x2ac426a8aab14b2 0x2abe38383de94b3)))) (q (q (q (w 0x29640dc82310d8a 0x2ac426a83bb1556 0x2abe55786b894b3 0xeec51d8a430546) (w 0x2ad61518a4c9567 0x16e2559cab309a9 0x147c3c6858d0a86 0x1ba438e833d0b16)) (q (w 0x28a42b183df0dfe 0x2acc093812b0f3a 0x2aac10e8a59043e 0x2ac426a83bb07b2) (w 0x62c13c85cc8a3f 0x100420d84fd09ea 0x2a9c4ac8a370c0a 0x147c026822b0442))) (q (q (w 0xeec5558a3b1562 0x2aac522451f89aa 0x2ab237fc4d50776 0x1c761dd8a3b04be) (w 0x1352522c11714f9 0x245c30f471d8e3a 0x1c7252cc565072e 0x296455586ff0376)) (q (w 0x1b1237fc06109aa 0x140c11883250dca 0x4092812b0372 0x135452c8aab0dfe) (w 0x28ec55746ff80c2 0x2ad426a8a590776 0x25c64b883de8e3b 0x4940958503064a))))) (q (q (q (q (w 0x1bfc10f871d0002 0x135452c83bb1556 0x297440146ff80c2 0x2abe2ff8a2c955b) (w 0x2ace5568a9b105e 0x13ac2e6845112b1 0x188c14f828b1566 0x2ade24b8a3b0c0e)) (q (w 0x19e436482af1485 0x2a7451d825f156e 0x1341158221154e 0x290428f8a590dfe) (w 0x125c03084d50776 0xdf4555821d04be 0xa2450a8a8080c3 0x1bfe426883d14ae))) (q (q (w 0x29b254ec4bf0fc1 0xde40144ab7826a 0x28dc362870707be 0xa65558a3b0462) (w 0x42c0148aab150d 0x29e450a8a590212 0xdf403084d1099e 0x7d44b7402984be)) (q (w 0x19cc35f406183f6 0x45c4ce437d8462 0x20b24cec8390ed6 0x2a843ef4a798b1a) (w 0x12c05780cc950f 0x2aae27585009543 0x107421083211255 0x17cc1638a6a9573)))) (q (q (q (w 0x1e643ce877514d7 0x146a55dc1230f26 0x2a2255ec3bf0786 0x2a344fc4abf951a) (w 0x4fc33e86e70e7a 0x140453a85029583 0x7d413e85c91582 0x1cf455f4a7583ee)) (q (w 0x4fc066867d1406 0x12c54a4abf8302 0x2b06031808e952b 0x2b0e09f80250a05) (w 0x2ab417889f71071 0x1f42556c2c50622 0x2ab43ef87e11162 0x2a3428048b1820a))) (q (q (w 0x2b161cb8324955b 0x20e2563c39b1519 0x288c5144ac9897e 0xb5c13e4acb8372) (w 0x150c1a3898c959b 0x16342de498d905e 0x2b4627584fe959f 0x29ca541c13f1505)) (q (w 0x1ccc39e866f13ba 0xde41ba83de94e7 0xe741d0850695a7 0x132e0ed84ca95ab) (w 0x29b256bc40513e5 0x4fc1be4ad985a6 0x2b760928adb83ae 0x141c2ab8a95119d))))))) (q (q (q (q (q (q (w 0x2b5453d8a290a02 0x23c1d1806295bf 0x19bc347868700ea 0x60409f8add0ce6) (w 0x126c56f812503ae 0x2b8626484c70896 0x191c065827b0315 0x2b5426585010b82)) (q (w 0x28440848a1515b6 0x1d0c1de858895b7 0x170454a86750c86 0x2b7455585010a0e) (w 0x288e5088a231596 0x27e64fc841909fd 0x1b9c3a48ac714fe 0xe640bb89dd14e6))) (q (q (w 0x2b7c13d88b693bb 0x33455389dd0316 0x134c511804d07b6 0xa45088ae115b6) (w 0x288e2ba885a93bb 0x2b1e13a85e50c65 0x29ea565c5f3058e 0x1d045514adb8742)) (q (w 0x155c44986b705b6 0x2b542808aab0b82 0x2ac142895095bb 0x6040bb80cd1186) (w 0x2b6c5148add026a 0xa40ba844b0936 0x89410f810b05f2 0x1cf24a8c5f313ba)))) (q (q (q (w 0x2b862a98a8d0d76 0x2b8e2ac85550c85 0x190a572c4630169 0x224c1de89f90b82) (w 0x1aec34b86e715ca 0xc1416d8ae1037e 0x3340558a6d053e 0x4d40928181027e)) (q (w 0x87c17c817504be 0x42c2698399044a 0xb6c45b4ae795c6 0x2412574cae115b6) (w 0x2ba42808aab0b82 0x2b84280490595c6 0x192432182db0b82 0x24161cc8905077a))) (q (q (w 0x2ba609381291185 0x25442698ae7120a 0x89410f810b0052 0x13ac4fc495193ba) (w 0xb6c30586450b12 0x1bdc44987410dc2 0x17e456b49f98d6e 0x2ac4fc84691002)) (q (w 0x2b6c56e8181019a 0x42c230844b0936 0x1e644188225043e 0x2bb6305864695d7) (w 0x2b9c4824aef85b6 0x1e64575890589a6 0x87c085802912a2 0x2b024a8c9dd044a))))) (q (q (q (q (w 0x132c39e83c50d1a 0x112c1d08a8d14f6 0x1f6c43288348d1b 0x199c3f049dd9062) (w 0x1a2c0314ac18cb2 0x75c1be8675011e 0x25641e28181027e 0x112c263846113ba)) (q (w 0x1c542504ae78992 0xdcc23480b50d2a 0x3345738aeb8896 0x97c09f84c90302) (w 0x10642e484fe95cf 0x29cc5468abf04fa 0x7dc0c080cd02ee 0x4fc0668aeb15ce))) (q (q (w 0x2afe264825f0302 0x23a573c44b12b1 0x1a3634684cb003a 0x1a32575c4191405) (w 0xf14575850703b6 0x1a3656a80cd15ce 0x19d436a82e704f9 0x14042e4837d036a)) (q (w 0x12c026817d0996 0x131c23089dd0d1a 0x1a3655f8ad50992 0x9f42e48a731559) (w 0x2b5434681f703ea 0x2b0455d468d957e 0x1a3624b868d0f32 0x4241188a2b0d81)))) (q (q (q (w 0x1b060bb818103ae 0x2774360893114e9 0x1b0609f810908c2 0x1b0419fc33f0791) (w 0x1bc403081f903f6 0x4240eb837d0cfa 0x2a221e4c13f099a 0x7dc1e4839d0742)) (q (w 0x4240eb813f06fa 0x1b9c23183248793 0x1b0633a867d0dee 0x2634458865908a9) (w 0x5743608021144a 0x277410e80cb0316 0x13a42838ad508c2 0x198441c40218a02))) (q (q (w 0x82360cac10fbe 0x22c42318adb1556 0xcfa010c21d0d82 0x1d0c37880730b0e) (w 0xc8c33a867d0d22 0x2b5426585071556 0x1cc0fa8a1280e7 0x13341e488b10042)) (q (w 0xa4346821d0212 0x1f42010c9510d82 0xe8427f4073947e 0xdfc2348a908793) (w 0x19f4001869715ca 0x17cc56344cb819a 0x1a362c686528b0f 0x1b5641c882d1592)))))) (q (q (q (q (q (w 0x26ea373ca9d150d 0xbc436a86530afe 0x1b9c56588391592 0x4d40c080cd0156) (w 0x200236ac6c108c2 0x1b4415a48b18bf2 0x2a34570873d0526 0x2a0c227844d03b6)) (q (w 0x33456a84cb15be 0x62c13c827b03ea 0x141c20c8722889b 0x2b5433a8737151a) (w 0x1c64239444f819a 0x113c5508a83151a 0x97c066844d06f2 0x113656a846113ba))) (q (q (w 0x7dc17381b506f9 0x2a3428085c904fa 0x5f40018a730dae 0x2b54226804b009a) (w 0xa44a880210daa 0x1e7443287748043 0xa423080210f32 0xb4c13a402192a2)) (q (w 0x113e1a3852a889b 0xdaa368c58d0a86 0xa7c18246d587f6 0x17f432c89e28e33) (w 0x1ad441888351263 0xa7c18282d705b2 0x334055867504da 0x87c09a8181027e)))) (q (q (q (w 0x106406649dd844a 0xb6413e817d0e46 0x14042e485570d72 0x19ec39e8a8d0a0e) (w 0x2b54112821f0cfa 0x112c39584d293c7 0x1cec38d847306f2 0x2a8454a8507151a)) (q (w 0xa144ee8ad513c6 0xbe44a8802902ea 0x86010822b0216 0x196430685630c5d) (w 0x1e643ce8a290be6 0xa423089510042 0x13dc20185cc8043 0x2a0414782890c42))) (q (q (w 0x8c441e8ae30d7a 0x119423581090992 0x1cae0eb860314a2 0x1cac4a8ca910199) (w 0x1cae2358181027e 0x8c419285670a0d 0x190a4eec6bd0dba 0x278e24d84d3077a)) (q (w 0x1882509c5531515 0x20f2512c56703b2 0x4242648a8105c6 0x2a8a515c60314a2) (w 0x1340c5816304f6 0x1adc35e87410462 0x284c51589e30d66 0x1194236825f0e56))))) (q (q (q (q (w 0x28ae3018a2514a2 0x29ce0c0813f12a1 0x187453ac2db0609 0x29cc5098add1126) (w 0x97c515810b13c6 0x2944232846d08d6 0x27d2515c603144a 0x3043f649f5880a)) (q (w 0x1df428185f9080a 0xdfa3f6c1250256 0x18433e86f1067e 0xdf40de81fb03f2) (w 0x11b408484cd0992 0x118423587ed08ca 0x17320fcc13f03ae 0x188219fc61b09ee))) (q (q (w 0x7e44a844cd922e 0x118423587ed04be 0x134a0fcc13f0302 0xcfa27bc4a107be) (w 0xa8c18284cd051e 0xc9427b837b0cf2 0x11ac3f6846508da 0x1b8c382871508c2)) (q (w 0x2d434a86970806 0x42c115821f019a 0x75c0c0813f03f2 0x1fb4515846504be) (w 0xc5a05ac46108d6 0x101450241f9806e 0x172416c827c851f 0x33428186b902fa)))) (q (q (q (w 0x284c54887230cf6 0xc1219fc225043e 0x62c283827b0c3a 0x42c19f804b152a) (w 0x11ac3f6846d04be 0xa401080b508c2 0x172434489dc867f 0x19bc066850302fa)) (q (w 0x34a266ca910e46 0x8c414986bf0d32 0x17040ed861d1502 0x141c0fa827904f6) (w 0x12c54a818b0a06 0x2aca266ca13099a 0x1cc4c684bf058a 0x2a5428184f789d2))) (q (q (w 0x3340ae81631522 0x97c266804d0316 0x1fb4232846d043a 0x2892266c46108d6) (w 0x173230dc56711b2 0x181c35f870d09ee 0x58c13c8a810462 0x32c0c5815d03ea)) (q (w 0x1334084861b043a 0x28ac05a8a13067e 0x8423584650fda 0x1fe2010c02908c2) (w 0x1184010846b147e 0xd2405d87308053 0x110c21d8855084e 0x10542e640b5880a))))))))) (q (q (q (q (q (q (q (q (w 0x5f40b180cd09da 0x95c182827d051a 0x89410f86b905b2 0x278a19fcaa10cf6) (w 0x217c44f88270c02 0xdfc19f87d70cce 0x11a423182d313b6 0x1e2441089f70ff2)) (q (w 0xcfe41285f308c2 0x199c31a8a231381 0x4243eb876305a6 0x209419f81050216) (w 0x208c3c584610052 0x28b43fc40298042 0x1336011818a867f 0x12c40f80cd02c6))) (q (q (w 0x1e2419f867b0bfe 0x13b63c488210d72 0xc1415189f71049 0x42c3fc84ed05b2) (w 0x1282276c225043e 0x16242e686450802 0x9f414681630e22 0x1d2416c8257060a)) (q (w 0x2a844ed88d10e52 0x135424b83bb09da 0x42c10f822509a2 0x10fa276c7891042) (w 0x207c1a884f78bfe 0x62c4e481630e62 0x5402580cd0046 0x9f234ac7890cfa)))) (q (q (q (w 0x148429185c90c82 0x207c34bc163067a 0xcfc2fe85ff104e 0x1fe420286950de2) (w 0x1cc219fc3bb092e 0x1a560048011001a 0x1a660108a4b0ff1 0xf7430385690c3d)) (q (w 0x2aa2371c23111a2 0x29f4413470d83b6 0x884508891b139a 0x208c3c5821d03e6) (w 0x1b8e38686e28e47 0xdf418881d510b5 0x27841bf83dd139a 0xb1c33389ef104e))) (q (q (w 0x1e2c39186e3104a 0x125c3eb88211046 0x276c39e84d50776 0x13443c486730d7e) (w 0xdfa1becaa1043a 0x126436380c713a6 0x273c37f82310936 0x2092371c1090e1a)) (q (w 0x209c39186e313a2 0xdf408282c514fa 0xa427687d70d32 0x8610e80211042) (w 0x29b2014c58d0cad 0x12c0c7437d8182 0x2b4c26944ed827e 0x128426946998896))))) (q (q (q (q (w 0x1a6423983730732 0x1b3c38a87050e36 0x11ce15986c90d9a 0x1a66202844310e1) (w 0x1b8e27689c511a1 0x1ff4509813506f9 0xbe40ba82ab0dc6 0x9ec0c4437d853e)) (q (w 0xdf423986e38272 0x26dc16e82df009a 0xc24183828904be 0x183432c863286fb) (w 0xaca37fc5f308e7 0x11ac00186cd0dc6 0x271414484ed06fa 0x8412f8309060e))) (q (q (w 0x1b8e4e2895086fb 0x22c238dca3f1005 0x13b437147238be6 0x17f42c685328fdb) (w 0x1cd41db800c9163 0x36403280690dee 0x3d43ff87fd0eba 0x44c1628ad701e2)) (q (w 0x9344c848d99392 0x2f43ae873507f6 0x44c4e488d90182 0x13402389c50cea) (w 0x97c27686e300e6 0x1dc39a48d988c2 0x27c50c89179392 0x4744a8c3fb049a)))) (q (q (q (w 0x1cc46c85f90eba 0x11943718047009a 0x13b4230825f08da 0x93452d863491b3) (w 0x27d43ae88010cce 0x1cc16287230226 0x13b412f86e3009a 0xdf4230802111b2)) (q (w 0x1b0445787e091b3 0x2ac55b48af8fbe 0x19224c6c0cd031e 0x126c26983bd136a) (w 0x1f6c33a88af0dee 0x1d12457c9c508c2 0x96412d81d300f2 0x28e203cc8330f36))) (q (q (w 0x19c03c8275016e 0x28644d7809f0142 0x1da408e83fb049a 0x1e60268047058a) (w 0x199c5658031127d 0xb5c53386f6927f 0xb144ce831113c6 0x8e43a981d29323)) (q (w 0x18444c889cf849a 0x227c2ad85750c02 0x44c16286670c6a 0x19d403c885f009a) (w 0x1e616289c51542 0x286404f89c91471 0x1da408e83fb049a 0x11c02680790be6)))))) (q (q (q (q (q (w 0x155c14986b480f3 0xad42b584ff0b82 0x4e40af827901a6 0x3340c7818d0832) (w 0x1b3439b8079136e 0x22bc00186750d3a 0x11a42318aa1138a 0x97c1be88d908d6)) (q (w 0x1ca001c4610042 0x25443ae40798216 0x9e215ac9f504f3 0x11c13cc2b50bf2) (w 0x14c02c8734856b 0xdf64fa89c90eba 0x17e43fd854310dd 0x58c1be85cf0ba6))) (q (q (w 0x10aa13cc15d04f2 0x1a76202837d8182 0x9e615a82790319 0x424082846100f2) (w 0x29b203cc0210006 0x16cc1b5473790a6 0x82403481e70672 0xfec4358099013e)) (q (w 0x1cfc03b80530692 0x17cc1698737017a 0x1f743ac87df1392 0x42408581050eee) (w 0x1da4126845483cf 0xb5c32344558212 0x273c162899d0622 0x156c2ba86010c22)))) (q (q (q (w 0xb143338635113e 0xb1422a885f020a 0x79c22a85f30212 0x132403c841108d6) (w 0xe0ba84610006 0x7e203cc9f50eb9 0x44403c41f9825a 0x97c27686e3009a)) (q (w 0x2f448b810290a7 0xb5c39b80790182 0x1b8c0268853092e 0xc1c27684d1053e) (w 0x5d412f80730612 0x263203cc0030042 0x1f74506485382ea 0x1c6c01487fa90d7))) (q (q (w 0x81417081fd12de 0xeec1ef87010d62 0x134416b8a59092e 0x1fb4026830709aa) (w 0x1f4418482ab0546 0x17e4391877d0ffa 0x97c03c85cf0ba2 0xad203cc0030042)) (q (w 0x1b8c026875d023a 0x27d415ac25f09da 0xad238dc0790042 0x8403c871b0bf2) (w 0xf7c33a870280f3 0x290a38dc04d056b 0x1c6c391c853053e 0xeec5508ab11476))))) (q (q (q (q (w 0xe5c1cd867e8fdb 0xc2416987de8cff 0x2a8438d8853053e 0x13441dd87ed0cfe) (w 0x187a3f6c9c509aa 0x1bdc20d845309fa 0x1c6c0c786751256 0x1c6e1dd8aa11476)) (q (w 0x19fc1dd804d14c5 0x232437c4d509a2 0x57c03183df00ea 0x19d434586910e06) (w 0x2a840c7818d0272 0x134433f83bb10de 0xbaa345c9c509aa 0x1a2a348c31100ce))) (q (q (w 0x1e4345c0030042 0x42413c807280f3 0x8403c81050216 0x2f450e873e84f3) (w 0x13f4313486f9392 0x21bc536829f1242 0x63c0c6813502ba 0x10440ba81e70196)) (q (w 0x79e084810b0eb2 0x294a437c49b0c8d 0x6340af8a3709fa 0x22be065818f0272) (w 0x254608588d984be 0x27524c6c24d0ed5 0x26341268765136e 0x17cc4e8885f0196)))) (q (q (q (w 0x27144a882c508aa 0x9e40f381090216 0x1e6001802100f2 0x1c8a0f3c9b7060d) (w 0x296426883bb1476 0xe5c4b8427989aa 0x7f44fe4723958a 0x27140c48a130a0e)) (q (w 0xb844d647658512 0x2b4c1ef84a106ee 0x1b2436687150e0a 0x27143b281390566) (w 0x13439182890776 0xc24183829f10a6 0x13441dd84ed04be 0x97c371437789aa))) (q (q (w 0xad61dd82b48e0b 0x5e413e89b5152d 0xe6c27f85070b92 0x1c8c4e282b506ea) (w 0x5e627683bb009a 0x5e42a9855709fd 0x13b41dd804d0e46 0xad6305864482f3)) (q (w 0x13440bc84ed0e09 0x5e6001802109aa 0x2332382ca0910d5 0x15d443d47158b26) (w 0x1d962f982d10e47 0x57c03a80630119 0x1340c7818d0272 0x19bc1ef868f0d0e))))))) (q (q (q (q (q (q (w 0x2a844ed87090ce6 0x236345817880c7 0x110c23e848f0e09 0x22bc3e84179880a) (w 0x97c3f086e702f2 0x74a343c10b0eea 0x29b44d781e30476 0x21341f4829f0caa)) (q (w 0x11f424787df10d6 0x5d42fc84910182 0x2362345c7dd0eee 0x19540e946e78eea) (w 0x274416982450476 0x1f4437387df0be6 0x5d434382850d16 0x41403c80030042))) (q (q (w 0x42c3ac87dd0eee 0xc5a343c08d0212 0x9d42ef81311156 0xfec42a8429135e) (w 0x10142fc824d0886 0x4a345c9c90182 0x1d9c22188551492 0x123c4e4868b080a)) (q (w 0x1a2e084810508fa 0x245c39a8053013d 0xfec4578a191392 0x42c082825f049a) (w 0x97c457875c8dcf 0x285437381090216 0x1c164e887ee8dcf 0x1d4c0e9885b137d)))) (q (q (q (w 0x90c12682390ece 0x1a2c37384550e0a 0xf5a22ac2c50212 0x1f41f4858f069a) (w 0x1154343468b897a 0x840018079011a 0x1e62fc80b48007 0x195a046c1111395)) (q (w 0x8ec47789a50b4e 0x1343b1808d048a 0x11ac268849703ce 0xc1c16b829f0f16) (w 0x2362fe810b0612 0x20942fe80790ff2 0x42c184829f0dfe 0x79e0088318816b))) (q (q (w 0x21545048435001a 0x1014221847d091e 0x208c3c5808d0ff2 0x118426884970bfa) (w 0x2092046c10b016a 0x134424b808d1532 0xc1c16b80b508c2 0xc3eb80210216)) (q (w 0x23416f8826811b 0x843eb810b060e 0xe6c41f408d8006 0x90c18840b5872e) (w 0x19841788113134a 0x134424b82c508ab 0x1fe22d3c78b08d6 0x219441285a700f2))))) (q (q (q (q (w 0xcfc26a46878bfa 0x169e2fe85a709a2 0x125c2d38a6b1049 0x1984343846109a2) (w 0x15a22d3c8230f16 0x784343c6f50e76 0x1354426861f016a 0x1b9e30189e108d6)) (q (w 0x12640f0839b0d0d 0x1354268884d0c3e 0x1b9c3fc8a3f08c2 0x209c410860313c6) (w 0x1d242c446e78b4e 0xf744e68a768e0b 0x276c1bf846909aa 0x8e451f87f913c2))) (q (q (w 0x180430889e303a6 0x1e2c31a86330aea 0x199c3c488211046 0xcfa384c5f3058e) (w 0x15d40f8433f8822 0x26bc42d875380ce 0x1d8c4e6824d0622 0x1fe44ed837f07ba)) (q (w 0xf641dd8499067e 0x1c2423084d509a2 0x1b9c41282c70cce 0x208c3c585a7104e) (w 0x1bda19fc7891042 0x286c39845a78dda 0x934373c3fb1432 0x424384c7631392)))) (q (q (q (w 0xc046833f020a 0x12fc21f40038042 0x163429585e70043 0x158c2df408d8bfe) (w 0x180c235866d0c3e 0x1cda19fc4c50c32 0xcfc41282d30222 0x23441380cd0156)) (q (w 0x614115876307f6 0x1e43fc8175043a 0x207c2ff83470fae 0x23629e85350a76) (w 0xafa0c2c46b09a1 0x196437f893d041e 0x10fc24b8185104a 0x22c42c6852b0bce))) (q (q (w 0xcfe2ff88230f16 0xcfc39bc8ad104d 0x14d403c87f9011a 0x14ec40f83470bfe) (w 0x236001853d0fae 0x101422189390869 0x272408886e6867f 0x14f410e822b0ec6)) (q (w 0x1fbe49c843e8dcf 0x17fc2c6852b0bce 0x23423086e70e6e 0x207c1a385350fae) (w 0x236001853d0a76 0x1cc4298816f03a5 0x2dc2f086110aea 0x24fc44f8635017a)))))) (q (q (q (q (q (w 0x11ac41282c50cce 0x5c20b7c8230f16 0x70421f84b5001a 0x258c47e85e707c6) (w 0x1634432852b0b7a 0xd1c2ff86611162 0x1784175864e8dcf 0x1634373852b0486)) (q (w 0x1b9e1a385ff0cc2 0x108416380ab127d 0xdfc05a8397104a 0x134426a83bb13b6) (w 0x5bc373882713c2 0x1e2c0ba80790ff2 0x17fc3c488211046 0x258c24a4079868e))) (q (q (w 0xbac22c82430eca 0x14ac2f0864f0c9a 0x16fa0b7c6610b1a 0x934373c3111446) (w 0x1d8c4e682c70cce 0xdfc05a83dd104a 0x13541dd83d913b6 0x5bc41389e109a2)) (q (w 0x1e4230833f0ff2 0x1e2c29a84c5011a 0x17fc3c488211046 0x14f429d881f068e) (w 0x1c243eb40798006 0x1e4082810b0212 0x188a001c0030a7a 0x1f9c21540798c0a)))) (q (q (q (w 0x19e2046c5e709d2 0x170436e86210546 0x6042838501064a 0x5be112821f0096) (w 0x5bc0668a831521 0x150c2c685b90ac6 0x1044405878104be 0x8ac3af83fb043a)) (q (w 0x4fc281416f8fa6 0x13ac0668a911406 0xc941e088d6867f 0x5f4281899512de) (w 0x13ac19f804b0302 0x1e0412f816f1012 0x5be208853d1016 0x5742a1858d0a59))) (q (q (w 0x4d455581891012 0xa7c30e8a6d011a 0x1194060816f0612 0x14f43e9817508da) (w 0xb5c49e408d8bf2 0xafc14f8595060a 0x23440786ff0cb2 0x2363e98783101a)) (q (w 0x162c10f8205060d 0xf0419e86ed0e86 0x20240b189bb132a 0x5be31d853d0bf6) (w 0x19644668595057d 0x89438e417d8dfe 0x14f4268822b043e 0x7f44658a6c867f))))) (q (q (q (q (w 0xaac026871d0182 0xc241838279053e 0x5f44078279867e 0x5bc04684d1092e) (w 0x1e043c1880d02ea 0x29d2046c53d0fa6 0x89435c433f8546 0xb844494709843e)) (q (w 0xc2438ec3070556 0x278c37a833f0e12 0x1cde301846d08ca 0x89410f853d1209) (w 0x6044fc80cc8e87 0x87c29e8a7b15ba 0x30456c4181844a 0x6023f3cad5026a))) (q (q (w 0x1cdc3a1844b0936 0x203c3f38181915a 0x202c3c081750e6e 0xc1a39bc53d0fa6) (w 0x290438e474385c2 0x1e044268ab514b2 0x126426a83bb1016 0xc403853d09a2)) (q (w 0x5dc2e488c28e3b 0x2a3c1cb850709fe 0x1c741bb822b14e2 0x134426a83bb0932) (w 0x104404688110e6e 0xc403853d0fa6 0x203c16986fe811b 0x5f4407437788d6)))) (q (q (q (w 0x1fb426884970a3e 0x97c31d816f06ee 0x14f43e98783101a 0xc04687f5100e) (w 0x1e04234818082fb 0xeec54241819016 0x134426a867f0456 0x20444f081810fda)) (q (w 0x202c04687f502fa 0xc403853d0fa6 0x1e040ba8278811b 0x5f629e87d309a2) (w 0x16340c0c9bb1011 0x196429e88cd0afe 0x5be407816f04f3 0x1184268849702fa))) (q (q (w 0xc40387d3011a 0x1cde32c876482fb 0x1fd43f6851f02dd 0x125c12f863b02fa) (w 0x1f4c046846109a2 0x5be00188070a7a 0x29820bec491101d 0x5f43fa87ed0cfe)) (q (w 0x5bc408871d0932 0x118426884d50776 0x14f43c087d3011a 0x2972046c003100e) (w 0x1a4407a416f843a 0x1343af824d023a 0x3040b784ed0dc6 0x11841bb87f5058a)))))))) (q (q (q (q (q (q (q (w 0x14f43c1880d04be 0xb1452e416f8cc2 0x1d7a28fc21d06ef 0x1b8c1bb804d049a) (w 0x14f420884ed04be 0xddc38d87f486ef 0x134426a8a590a3e 0x201c0b7853d0f02)) (q (w 0x17ec2bf818082df 0x60629e82790ca6 0x44004800d0e99 0x11642608279901a) (w 0x1d94175818086ef 0xddc40687830cc2 0xb1c4328a550762 0x201c0b7880f0be6))) (q (q (w 0xb8c30e829282df 0x1cac51288930a0e 0x11b4301853d1422 0x93404f418188ca) (w 0x13b4371804d0ebe 0x1d3413c80830302 0xcc4194835b06c2 0x17ac213842b063e)) (q (w 0x36406a827504a2 0x3d40788031019e 0x17e416280c10226 0x97c230846b0fea) (w 0xbe4405878102ea 0x201c29e860313c6 0xdfa067c16f1022 0x290452c818193b2)))) (q (q (q (w 0x33c26884d50932 0x202c3c0860313c6 0x14f4046816f1022 0x132a067c003100e) (w 0xdde29e80cd1506 0xf8c03f811d013d 0xddc023804d0ebe 0x9e40e989e30472)) (q (w 0x15d430086110c1e 0x18d431985630ae6 0x1e0c406825f08c2 0x17cc403880b0f02) (w 0x297a03fc667058e 0x19fc53243778a7a 0x202c3c08a7106ee 0x126426a83bb05f2))) (q (q (w 0x14f4407807f09a2 0xdde0b78811100e 0xcec29489951011 0x86c2de83d702ba) (w 0x74c42d8597010a 0x15d4308860f04f2 0x203431a86330ae6 0x17cc24886670f06)) (q (w 0xf642688497058e 0x1b8a265c53d09aa 0x132c126875f009a 0x14f4276825f0822) (w 0x1fd433f80628997 0x13541dd83770996 0x33c407807f09a2 0x1e04046816f1022))))) (q (q (q (q (w 0x18e00188070a7a 0x109c215835f0b71 0x15f413c85eb07d2 0x19c03480d904ea) (w 0x30407a80f10062 0x190c3fa857f0bf2 0x41423084c908d6 0x60203fc6030c32)) (q (w 0x159424d84990d86 0x236301853d0c3e 0x20f417182e51469 0x213430f8567011a) (w 0x5d412f860300fe 0x2974408880b0f02 0x4243af824d058a 0x1fe403810b0fa6))) (q (q (w 0x9e432283e91441 0x18c4249847f0c02 0xb5c42d85750c6a 0x203c2f986671382) (w 0x93452e881100fe 0x4243e9875f058a 0x1e0c03181050216 0x14aa001c003101a)) (q (w 0xd1c2c6843f0bce 0x1ca425040638a86 0x2362f0865680ff 0x224a031c5ff00c5) (w 0x100420d40cf95de 0x606308863682df 0xd7e33082eb1349 0x76428085c10c49)))) (q (q (q (w 0x26621bbc1db03ae 0x1984121823905d6 0x141e08b83108997 0x45c373451f849a) (w 0x14a6333824d07f6 0x14e44dd83c10a41 0x258a312c16309d6 0x163426585430b1a)) (q (w 0x1bc419e46918cc2 0x1b8e1a3836e8d87 0x187a373c6110c61 0xeec268471b89f6) (w 0x233410b89a88e3b 0x14ca394c76513ce 0x15d4318472b8b22 0x7e23b2c1d3057e))) (q (q (w 0xbd44d247e7801a 0x126c24c86f48fdb 0x126c24c86f690a7 0x22be20089de90cb) (w 0x232e41b8011142d 0x192246bc4bf1005 0xf7426a48d98afe 0x74a482c46911fb)) (q (w 0x9ba48bc2430472 0xc3249fc131025a 0xcec21f4951922e 0x10fc2f3853092e3) (w 0x26461268314931b 0x79a4ccc2c5127d 0x28fa0f3c3410692 0x2ec18c417982f2)))))) (q (q (q (q (q (w 0x21562028854933b 0x187a4d7c6010c3d 0xaac18449b58c0a 0x14ac1098170936f) (w 0x157c10c49bf8a62 0xdbc01783668433 0x270619c8366805f 0x9c24e5c0bb0851)) (q (w 0x58c0c447f38fe6 0xc6a4e7c135139b 0x164c47549d1881a 0x15cc246884891d7) (w 0x8ec03d809c9093 0x165417a864e93ab 0x30448e827093b3 0x195632a895093b7))) (q (q (w 0x26da147c28f0f4d 0x65c2dc437786ee 0x25461a3858d1162 0xce40f6803504e9) (w 0xdac2dc83ad0afa 0xa3c22187a693bb 0x277e0608274851f 0x27be16e8061060d)) (q (w 0x185411f823503a5 0x2af426949f78b72 0x27f62c689f693f3 0xdaa4a8c54f12a1) (w 0x213c2f683710862 0x2ac32585cd04a2 0x10744fb843189ea 0x8643c787fb02de)))) (q (q (q (w 0xec41d5829f12a2 0x1254521861f070e 0x2564224860508a2 0x17f431d84c51536) (w 0x125c1ec8a3b0a9e 0x125626a8a5909a2 0x10744fb831f0861 0x20ac3c787fb02de)) (q (w 0xa7c2b189510432 0x18142288a430c3e 0x18ec24a89f512b2 0xf6451d854f0bfa) (w 0x135452c84d1092e 0x10c619e851a8433 0x192e3a484958b16 0x173409486bb0de2))) (q (q (w 0x27bc4ac860508a2 0xddc55a8a3b09d6 0x18c10c881e86ef 0xdda10cc4d1092e) (w 0x11f40f3437794b2 0x21544fa8435091e 0x1cea504c4050886 0x28362b483270dca)) (q (w 0x10741558a15804a 0x11440b78a430c3e 0x1fe405a89590c0a 0x285e3c588231412) (w 0x17f431d821906ee 0x134424b84d51476 0x181438d816e8433 0x28243fd80b512b2))))) (q (q (q (q (w 0x28ec40f882b0f1e 0x78450a471b892e 0x5bc30f8623083a 0x2d44ac860508a2) (w 0x1e2c4118a090ff2 0x125c51d871b0a6e 0x125c03182190e37 0x17f431d84d509a2)) (q (w 0xdac0a788968433 0x944055884f04ea 0xa7c427c5cd083a 0x1594190883e942b) (w 0x275c0248674943b 0x275e1bf86f7150a 0x64c0cd85e913b9 0x2544458852b0b5a))) (q (q (w 0x17f41a3858d155e 0x272450a419b8a9e 0x1814228831f1486 0x28243e889d702de) (w 0x1f743bb87db0eea 0x134424b84d507b2 0x14dc2758a590b5b 0xf6424b819b0fb2)) (q (w 0x8643eb84d509a2 0x13142a7866d0bfa 0x1c7426a419b850a 0xb740b2827c8433) (w 0x66e10c819a8e3b 0x1adc3a386eb0929 0x254627585370dea 0x27e41de83b90a35)))) (q (q (q (w 0x13ac4f789510773 0x18c4a8c7fb0a6e 0x18ec3fc87fd11ae 0x1014221886893af) (w 0x11b4232807313ae 0x19b40cd846108d6 0x15144fe4073898a 0x1dc032873e8337)) (q (w 0x1cfa434c09f0142 0x21a24ebc05100ae 0x272412589d707f6 0x42c08487a30eb2) (w 0x1ce0018073020a 0xa3e230846b051d 0x18c3d7871b06ed 0x86426a84d1092e))) (q (q (w 0xc3d685fd0c76 0xc262866d051e 0x27763a0858a851f 0xc224fcc58d0b71) (w 0xc7c42749fd8452 0x1fec30f841b09ea 0x27243028451053e 0x1e3c4ac8a431412)) (q (w 0x28ec52c83771056 0x134424b84d507b2 0x125c031871b142e 0x86451d84d509a2) (w 0xdde2a785fd0c76 0x2474138883b1371 0x14ac0b5816d0bd2 0x17f41a3858d1162))))))) (q (q (q (q (w 0x25443ff877f0a9e 0x11944fa87f90ffa 0xddc230846b08da 0x2dc18e43778c76) (w 0x17a448e883b04e2 0x22c4295816b02da 0x153c2fe83470b1a 0x1cc1bb828e8e37)) (q (w 0x512147c4c50cda 0x8642d6437783be 0x14dc275846b1562 0x1c6c0bc87d90fa2) (w 0x1f743bb87d70bfa 0xa3c00187a30a9e 0x5e603984c50cda 0x52c0a78883071d))) (q (q (w 0x6b40d7861510d6 0x16c42d283f507d2 0x272412589d710d2 0x1ddc3ee8a9d0eb2) (w 0x41408581090f46 0x18ec001807302f2 0x1ce262866d0bfa 0x10820bcc5fd0da1)) (q (w 0x1472147c323015e 0x18042e086570afe 0xaa431045a58c46 0x16c616f83048b5b) (w 0x1b4625883e109c9 0x3fc07e8215010d 0x856332862e810f 0x132a38dc56d0c5d)))) (q (q (w 0x16fa265c5fb0b1a 0x158c27f483b8ade 0x197449e484f89d6 0x22c60b2896e9107) (w 0x254633786dd064d 0x10aa4ebc0670141 0x55428649f5880e 0xffc4b94a098ae2)) (q (w 0x285e277850c942b 0x217a510c0b70e5d 0x108a42fc2cd0922 0x8dc1854a23880a) (w 0x110444c4a25822e 0x28ae24186349133 0x51ac3f70b7d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,125356473065513),(4,1053962173398220933),(6,1053962173398220935),(8,1053962173398220947),(9,657604719426961424),(16,1148553159339819206),(20,9408965512754148131006),(23,1044953874766020741),(24,125355601207437),(31,113260906021007),(48,468430992873758767),(49,140203236507863),(57,5213203263671166810782469100380257),(60,68725651497020),(63,1837537923575791694),(67,8191282198221545406598),(70,9408947493957323702462),(90,563000536661106765),(103,21103644601263457654040081135638511650),(109,1126021967399051411),(112,53198897996225465208152199),(162,10773132750418941878276),(163,10773348923201055662084),(164,10773348927599370608644),(172,810742502202318980),(173,1026915284316102788),(179,1324114368627277863),(183,50583642480708),(184,95668787273862),(185,126455515504774),(188,140203236540631),(190,121510397911164),(192,9335151509363249086651),(194,563003286044188704),(205,5172623586765761839144990498168994),(223,14794766160564486242338),(243,70730204196258027511496836),(244,131401304367238),(252,108312969494662),(255,3355828239),(257,990910679573176468),(262,77380661263193894158614688),(264,1144045712428351662),(266,9335178535360133865692),(268,53332488609824),(283,8633945523490613641361),(310,846777897163456660),(315,101167217877125),(316,119861130412236),(327,55531511914501),(334,1126004373065261234),(346,69826370846779),(348,1053948428361777314),(349,9335106449725394895010),(351,9335106447525834768546),(352,1139539361270186146),(373,9408893426020367302818),(375,69825297276990),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(412,1026937276964839556),(415,572025876515348512),(431,77078097852481246535712930),(443,10773389459995748507652),(446,9003002017000365523125),(447,1837526928123871308),(449,923326993851793540),(452,932334193106534532),(455,986377388634980484),(457,119860593524899),(476,3837386691975785865248),(484,3837377684776262672452),(488,76775054650753708889211022),(489,1144045712428294318),(490,1103494072113733764),(513,213861052088403),(530,990910679573102740),(534,9261364524272049627284),(536,12027772589199156068430),(539,122060287959238),(542,140202229817479),(550,9335151479123860553876),(551,9076870068535266394327),(554,9408947485158948700322),(558,1044961022799683748),(569,1148557009576755388),(586,906270640860244891071377162286),(609,74357940935341590908985522),(613,9408893446911222489250),(614,3837107435808439205893),(630,468429889805295621),(632,15101255887),(635,1040453574143393990),(643,9445602264933595480209),(647,1062977070777794724),(650,314468810202316428508548866052),(655,1153027620231151761),(659,9445795942258902958247),(660,76473192211793020410151057),(692,1639370194458083372),(693,1639378441399271468),(702,1135037413527748780),(707,77380587498732848476881044),(708,1648378493358686254),(709,1648386740299874350),(718,9335097462319832473764),(722,42374132388109497791028127430919815206),(723,1472735358306861132),(726,563017030878896181),(728,69823350931488),(778,1148553160883421371),(781,4612154448317260341284),(786,56631627472937),(794,1153060608667254972),(796,46733271146546),(805,1010257604160216834162903597102),(809,1153061708313116862),(810,348489689927560832770705582666244473290914),(823,26105626628),(824,122058542678163),(825,26374062084),(826,26642497540),(827,414377898519330836),(828,14352044302795457003554),(829,27179368452),(830,27447803908),(831,3837377681477190950989),(833,3252489),(834,3318025),(835,32947139744651717431099436),(836,27491079413798),(837,127008023109777),(838,1153061707843354814),(840,77078097852486195143516322),(841,3350799),(842,8634103167071704154212),(843,98532140240017992436006953),(844,135255434125525),(846,9003002018100078477493),(847,3318043),(848,3350811),(849,3318049),(851,3252517),(855,3350823),(856,14499618255385133416482),(857,1751958535203831884),(858,14610298719827390726178),(859,1769972933713313868),(860,14905446625006743552034),(861,15089914065743839068194),(864,141295700901952),(865,27381055559),(867,3350833),(872,1153045214162182304),(874,1044943978355630216),(877,129202415255684),(879,3219781),(880,3252549),(881,8560329700476840444040),(882,3318085),(883,9445872510601272983739),(884,3187015),(886,3252551),(887,3318087),(889,1806001730732277836),(890,1824016129241759820),(891,1783483732595425356),(892,222657145110611),(893,218259098599507),(894,219908366041171),(895,1148557007965880501),(898,1837529677708247086),(899,3318097),(900,122105418783587037975224354),(901,218259904036963),(902,68725651152941),(903,224306412552275),(904,224307217989731),(905,216060880781411),(906,9445881522749001416911),(908,103908211408928),(909,9445872513900345073884),(910,56629211316271),(913,9445881522748866920621),(914,3318111),(915,80273342496803),(916,5192928284428498115144628307402914),(917,9076843046385531347110),(918,80273342496875),(919,756685010740740136),(920,1026900988382969956),(922,954843394345042004),(923,140204712566957),(924,9408979022453115945148),(927,864771401797632064),(929,571992890025566240),(930,1134987379439861884),(933,1143994578694602878),(934,117657543164036),(935,1035908187637710950),(937,9334899274795613192337),(941,1008886589873487968),(946,5192923331761572821916468500611234),(956,810728206269186100),(957,3984965149811403989012),(978,3984965149812410720297),(989,3837377668281373466665),(999,32038489804368359058587652),(1009,4026966036),(1010,9445746397716005191887),(1011,70730204155725630730969234),(1012,454896551270432809),(1013,1153060608667197628),(1014,77380661402821424921804962),(1015,74356870952116169260892192),(1016,9002979499002228670612),(1017,9002857885867424759941),(1053,9445777926760882086064),(1054,69827377741886),(1055,563009333223923780),(1056,314470321470415540719941156898),(1057,5704745013),(1058,9408812373322977894598),(1059,1153061708313116883),(1060,1153061709319676109),(1061,1148539965267435730),(1062,69827377725500),(1063,1067410293204492356),(1064,846776246486589580),(1065,14942434715138039472204),(1066,972895731307683973),(1067,1067469668241670228),(1068,1134995625105686592),(1069,1053948428495978658),(1070,495453140528439366),(1071,1148557009576698049),(1072,9408695258289840373902),(1073,1580821749363753036),(1074,14610393321811267543116),(1075,77380661348783180349800610),(1076,515041091276034266718643748928),(1077,981897982156210240),(1078,9335151507164830122180),(1079,572024229395554366),(1080,1108012516423426258),(1081,69827377872990),(1082,3557064724),(1083,9003002018649834406093),(1084,69827377872958),(1085,9445881522748867313852),(1086,6863004042621361627236),(1087,122060287959175),(1088,69827176415297),(1089,9408979023553499766974),(1090,8523287567698295324807),(1091,1026943867390058592),(1092,9113790554088039424148),(1093,70729281728435107755532450),(1094,9445602263833815359648),(1095,105007722922016),(1096,1153060608197492924),(1097,262470492037476328394340007970),(1098,1098981675520925843),(1099,968383332164452484),(1100,9003024538847128756372),(1101,140202833617038),(1102,4612172464368527310884),(1103,1153060609606779061),(1104,563000534983155732),(1105,1139529467276443796),(1106,122602056712224),(1107,1153060607593390268),(1108,140754468577468),(1109,1108004270019068039),(1110,69823350833184),(1111,53332421550148),(1112,495453140528439343),(1113,69219120699700039325655188),(1114,468430992873914404),(1115,69825498669118),(1116,9335052421375286984858),(1117,77380587521269540660576461),(1118,46733808001044),(1119,118761551667348),(1120,1044953873959755785),(1121,69823350849574),(1122,45633759518740),(1123,1652879343401680972),(1124,33551602663466231273193518),(1125,1144034165945630846),(1126,9445881522749001547998),(1127,3911115110478942322692),(1128,3910970977696532938756),(1129,4026966052),(1130,9002970490152766119957),(1131,1004420928631717972),(1132,131400163115070),(1133,16980336855),(1134,76473561146694288360972484),(1135,4161183782),(1136,73753182904656193364861097),(1137,9371945894126522990734),(1138,69827377856604),(1139,69823350874150),(1140,1153052362061512877),(1141,5192928284125823929379300795080908),(1142,101716705206406),(1143,1148555905367113890),(1144,9445786914167316676770),(1145,114905475416096),(1146,130300517498972),(1147,67626139820052),(1148,1153027620231151800),(1149,9445602263833211363488),(1150,436899746557460497),(1151,122058542899360),(1152,74357940935341591244529842),(1153,563000535318700052),(1154,436895898266763281),(1155,563017029805252677),(1156,81919790981188),(1157,5704687652),(1158,262474420308376188456381202436),(1159,563000536660975669),(1160,58035080926042198874169384),(1161,6644285478),(1162,563009333223923732),(1163,1053948428160475298),(1164,10804690952),(1165,8633945525140149616802),(1166,1053946228801650850),(1167,68725651431484),(1168,563000536661000252),(1169,1126021967399051474),(1170,140202498285778),(1171,936845489248239752),(1172,46732801359908),(1173,32039670540121858879275012),(1174,69825297104947),(1175,572008834085142566),(1176,140204712845502),(1177,5704687651),(1178,9408965512754617868478),(1179,1148553160883396798),(1180,122602056810528),(1181,117657408184329),(1182,9445881522749001547966),(1183,1098981675520925859),(1184,29139205685253),(1185,869299194305118384),(1186,990895282853150867),(1187,7674638263316085088398),(1188,68725651243059),(1189,8449599696438547349637),(1190,604181237950603217833564741682),(1191,292766963879641105),(1192,450401748809695236),(1193,9335151498367663227028),(1194,990912327162527892),(1195,999887088206897294),(1196,4649056940368151035980),(1197,8302025743849005645984),(1198,990910679572709445),(1199,9002984003701568995476),(1200,743151119899574340),(1201,1153052362061488304),(1202,7674638264415596716168),(1203,1013428126947508360),(1204,74357239914028594649227462),(1205,9076811514592278274246),(1206,9445881521099733999806),(1207,495453140528439334),(1208,1108007568553951303),(1209,1108003719927611487),(1210,382843355748802580),(1211,9445872500154570481824),(1212,77379886400860857776226464),(1213,9445746394417134690464),(1214,9445746394416664912032),(1215,9445872513900345041084),(1216,465518653890678143862354952284),(1217,846777897163235461),(1218,9445872513900345073852),(1219,1022420481855627428),(1220,604186074354943515154422603940),(1221,9408911461862038323366),(1222,74357498236003469619675302),(1223,1040457422433992870),(1224,9445602263833815285905),(1225,1148541614534877394),(1226,468430992873930790),(1227,8781650092566125265041),(1228,1098984424299995299),(1229,1040455223477846152),(1230,64382642513860942950875268),(1231,76473561115161943271424148),(1232,9076870068535266418886),(1233,1040455223477338247),(1234,77380661402821425928437922),(1235,32040223973969267557703684),(1236,633902378211967181993612247202),(1237,9445881522749001416894),(1238,307041168527758110209454997538),(1239,137997098778716),(1240,9334975842585475760268),(1241,495453140528414761),(1242,68726725247067),(1243,562985690770808864),(1244,7822234720708013883476),(1245,495453140528439337),(1246,1126004373065261237),(1247,74357498236005667501834374),(1248,574473094970082798742581854340),(1249,85233771711774290562662458),(1250,57177826205731),(1251,968371786755506323),(1252,14429888659),(1253,73752444949314404689027219),(1254,468430989316923428),(1255,743151120033382441),(1256,968389929234120836),(1257,490942942623146004),(1258,936844940499099788),(1259,7674638263316085088392),(1260,1153061709118619823),(1261,604185469190854767206947209378),(1262,1765480330611507246),(1263,9002970478057132277924),(1264,572010485097603104),(1265,572024229395554336),(1266,1153061709319692478),(1267,9445881522747390746814),(1268,9408965512754617835710),(1269,9445872510600199241915),(1270,999903581619495047),(1271,3837386693622905561120),(1272,140204712845505),(1273,9003002018100078592148),(1274,9003002020299101733012),(1275,42374132427737485717052598712913961122),(1276,9408902454662783434928),(1277,10805051408),(1278,292766964148076561),(1279,9335178535360133767356),(1280,468430992672604201),(1281,378344154771767317),(1282,9003002018649834406069),(1283,77380587633871627382005948),(1284,9003056068993060610221),(1285,9335151498367663227085),(1286,4021840609817492029444),(1287,7674638256168252801157),(1288,8523227183),(1289,58830852235300),(1290,1108003719121461331),(1291,9003074085041173471396),(1292,936845490254913669),(1293,936845490254913671),(1294,563005484933226573),(1295,9445881489759759892640),(1296,6678478041342865866792),(1297,9003002018649968648388),(1298,579414276066963901516975718545),(1299,4501446957881608413234),(1300,125351574175779),(1301,9445872506202488479932),(1302,135254830145749),(1303,563003285440167968),(1304,16912310332),(1305,14314961665113761153068),(1306,1153051262550024368),(1309,8389484636),(1310,311992928795602618697247981602),(1311,120960709206197),(1314,1148524020469465233),(1315,67076786634811),(1318,68725651243067),(1319,9408965508355497582782),(1320,69827176046639),(1321,50583239688225),(1323,69825296998447),(1324,4612154448320146317389),(1326,140200686092464),(1332,9999482888),(1334,7084396500551491420308),(1335,4575283472122610548780),(1340,1148556459484610662),(1342,1148524020469465248),(1343,110621398422651286210592814),(1344,262462633281657466569179283472),(1346,3911115112128344326160),(1353,1148557009711120606),(1356,1148557008100319422),(1357,140202632470741),(1358,1004420927289540672),(1359,1139542110049312935),(1360,46731995906053),(1362,468430990793400358),(1363,57177356394504),(1365,486445941273698340),(1367,127008492937429),(1368,4612154448320146350157),(1370,68725651284027),(1372,262473817100029646079395004420),(1377,3837377684772772552709),(1380,1135029716073300092),(1382,12818202662),(1383,9445881511203122577584),(1384,486445941273698372),(1385,184724061036560),(1389,4575283473772683313201),(1393,8523702366),(1396,8523358243),(1398,69825297104955),(1399,69825297129531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753598,get4 s2753598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc22510c0bd1441 0x139251bc2ab0e1a 0x107251cc44507ee 0x9f2520c44b08a2) (w 0x21e2521c1270252 0x107a524c57f05ae 0x9fc4464a4b8162 0x4842568a38911b)) (q (w 0x109a52dc66b14ab 0x194a52fc423006a 0x111426e4a618b2a 0xcc42124a6387ee) (w 0xb343194a65817e 0x29ae1fe84e294cf 0x17ec0144a718cca 0x29ce1a1852a8053))) (q (q (w 0x193253ac5fb0b32 0x291a53bc5fb0b1a 0x17fc2274a7b851a 0x66e2fd819a9507) (w 0x2a1e2c984af0ca5 0x2a262fa832f0851 0x17fc1a384ef137d 0x2a360f581589517)) (q (w 0x21c2547c2cd0c69 0x9fc13648718bfe 0x14242154a9182a2 0x2a5625986528a13) (w 0x2a5e2c984c10ca5 0x27024ffc5f113fd 0x11142b989c1805e 0x137a551ca3507ee)))) (q (q (q (w 0x1172554c11507ee 0x18344ec4aad89de 0x109c1d5842893b3 0x2ade11583069567) (w 0x139255dc6031101 0xaa44214abd8232 0x2b062b6850c957f 0x16f2562c11509c1)) (q (w 0x10143f84ac78496 0x282e2f88a0a9597 0x10fa56ac4050886 0xf8c1b8434f869e) (w 0x2b6625e887e95af 0x1c6a56ec349087d 0x111443f471b8bde 0xfac26f4adf895a))) (q (q (w 0x2b962558a3895c3 0x16fa573c3f709c5 0x1340664aeb8492 0x2bce25584dc95e3) (w 0x245a57ac409084d 0x15b43734af78c22 0x2be610585ba8dcf 0x261257dc4b109bd)) (q (w 0xb7c18149858bde 0x217e2f8885e95fb 0x2bfe1e683cf0ca5 0x2c062ff83470a65) (w 0x1224581c11509bd 0x2af62598abc960b 0x282583c2a904c9 0x2612584c3f500d2))))) (q (q (q (q (w 0x16da585c60d05a6 0x2762586c5bf079e 0x1ca24ecc5fd0cb2 0x230426a47298cb2) (w 0x124421148c1819a 0x15241978366961f 0x143a588c34107c6 0x165c2db4b13826a)) (q (w 0x2c5e1a5852a962b 0x142a511c32f1445 0x17542f38511151a 0x2c661fb8370951b) (w 0x18ba58dc88f0cad 0x17bc306856d0cb2 0x2c7e100858a963b 0x1932590c4610c6d))) (q (q (w 0x12bc38a4b238956 0x2c9615483048e2b 0x197c1c083e711d5 0x24008873491d7) (w 0x26f2593c7ff001a 0x23bc48e89bd85e6 0x2ca6122823b03a6 0x10dc21c835113a1)) (q (w 0x1dc44249d18bfe 0xb64468488586a2 0x9ba595c27d0e3a 0x222a596c15104b2) (w 0x17ec295488b8466 0xe84225837e965f 0x1a662ff86989663 0x2cce2c685fb0a65)))) (q (q (q (w 0x2cd617182e51125 0x265a59bc03702b1 0x46c53e499787ca 0x198c08d820c94fb) (w 0xb343338634841b 0x74c16081809673 0x2cee059867c8303 0x3259ec46b1241)) (q (w 0x2cc259fc3e107d6 0x99c31080230cfa 0x99a598c2650c46 0x17d451147cf8f9e) (w 0x21de24088769447 0xab413281df0c4d 0x4940948b069683 0x38c04d4b438ee2))) (q (q (w 0x160419e409b813e 0x1ba43c6851d0a42 0x159419286dd0a86 0x15243c48a290a06) (w 0x4ac0928001024e 0x110c42a40e38a6a 0x2d162b18a2890ab 0x14025a3c10909a5)) (q (w 0xd1c4c74b498ac6 0x142c23088f49697 0x2d3e2778178969b 0xcec1a389950f19) (w 0x1e225a8c36f024e 0x14ec29e878d1516 0x2d4e461879c9517 0x2a2e29a8a8b0ed9)))))) (q (q (q (q (q (w 0xb5c2fe84ab1355 0x49c4618a430f3a 0x11c5534b558252 0x196c5a9877496af) (w 0x443934b538cd2 0x2d4a393c009001a 0x1e025a9c129024e 0x1e325aacb5316aa)) (q (w 0x10dc19d83470a42 0x49c3c08445095a 0x8e451a4b598256 0x1844286815503a6) (w 0x48c2b686310bc2 0xb1c5a985f30f26 0x2d6429a8b550eea 0x1db408d888c96b7))) (q (q (w 0x2d645ad87890a7a 0x2d4c5aa8775058e 0x1dd413f876c96a7 0x1e742a488c30006) (w 0x1e0452182d713ca 0x2d4c3c28129024e 0x874283875096ab 0x49c0c589c5009a)) (q (w 0xd6c4554507824a 0x178c48b85270a16 0x1b9c4c785ff09de 0x15b41a4878d0c62) (w 0xc2838a8b0a76 0x1dd4163827f0eda 0x1e4c09182d705be 0x1e143c08b550be6)))) (q (q (q (w 0x2a22283ca4316a6 0x2792293c4050886 0x141c3ce8a4305ae 0x17ec49e45078f02) (w 0x27943c046318b1a 0x1952455c2d70f3a 0xb1c18689850492 0x141c2f987930246)) (q (w 0x22ae4558a428cab 0xc324c7c2d71485 0x1e4c091865515ee 0x141e4c782c70a0e) (w 0x141c32acae90ee9 0xa7c31b45079156 0x5442a689889157 0x221602888849313))) (q (q (w 0x113a545c6590a0d 0x199c3ba444f89de 0x141c09481271186 0x1e32283ca8b0f3a) (w 0x178c21f4a8b8a76 0x14725a9c65715ef 0x25c42924b558a76 0x25b45acc57f0bc6)) (q (w 0x17f409581270ca6 0x10da5adc65f097e 0x12fc5aec347088a 0x1e045ad878d16bf) (w 0x2d8625f806296b7 0x2d8e574879d0f02 0x49c3298b590ca1 0x23825acc5fd0256))))) (q (q (q (q (w 0x1db43c485d50bce 0xcec29d8537087e 0x167c2d185250a3a 0x149609581270afe) (w 0x1db40a883550a21 0xcec29085350a76 0x178c0398439087e 0x149432b85d10bc2)) (q (w 0x141c3cc812b16b2 0x1e0425f85fd05f2 0x290c16b8b5b0f0a 0x1ce574879d024e) (w 0x1ce0398b630f19 0x149603989430ee9 0x250a2d1c16b0e55 0x1cc3ba8a4305ae))) (q (q (w 0x48c12485a31236 0x9fc1a385ff0f26 0x1cae2a380730eea 0x17341ff89730c85) (w 0x15fc3ce860311c3 0x4ac094852b02f2 0xd1c2ff85070f32 0x2d5c4cd49438a86)) (q (w 0xc29e8785088a 0x1db44a184ef0f12 0x1cae3c083470e56 0x9fc2fb82b71659) (w 0x1dd41628524856f 0x222c13f898f00e6 0x48c0398775056e 0x1b1c11845258f26)))) (q (q (q (w 0x1341e0833d0de2 0x2714553851d0a42 0x6e40d9812b024e 0x14943b6853b00e6) (w 0xc920d9c72b0f1a 0x1bac36f86b70802 0x14842b283c1067a 0x173451485030a3a)) (q (w 0x409481270c06 0x1e643c8812b024a 0x6cc3c485370a0e 0x2d620d9c72b0f1a) (w 0x1e0452182d7097e 0x1e74330872b0f1a 0x1ce03987750366 0x140c28085650649))) (q (q (w 0x609581250002 0x13420d9c0731685 0xcbc21541b98212 0x13bc5a642318bea) (w 0x1e242fa832f0462 0x14d429d853d0f1a 0x5b41a585308a0f 0x1cc49987708a4b)) (q (w 0x49409482688d8f 0x10aa395c0730ee2 0x2ac4ae47858bc6 0x250e14f82648f23) (w 0x139a4aec5950575 0x134a4b9c3f7088e 0x42c184499b87b2 0x254e05589529453))))))) (q (q (q (q (q (q (w 0x2652393c7930e4d 0xf3c1084ae98a6e 0x1df21e7c5b70b7e 0x1dc42488b2d9266) (w 0xe943934b4380e6 0x8d42db85bf0b2e 0x1434285803702b2 0x178430782d50582)) (q (w 0x48c2b6871b1122 0x1c9e2f780730f26 0x1dc409281291285 0x2d0c393494380e6) (w 0x10ac18f85048e4f 0x2c43be84050be2 0x4ac092872b0156 0x158c03987710f02))) (q (q (w 0x1c9c3c489430c6a 0xfc42df47279686 0x17c44f949438ae6 0x2d0e24889f3880a) (w 0x10142f88441133d 0x18d44488b44933f 0x24cc14f877d0922 0x14d4092812904ca)) (q (w 0x1e6403987710e4e 0x2d1616688a88e4f 0x1c9a5a6c21d0b6d 0x263c1884b578366) (w 0x263e5ab87750492 0x1e045448b510f11 0x1d4407183fb0886 0x141c5538047009a)))) (q (q (q (w 0x4ac2e683ff0f02 0x24cc3be81290c06 0x263a071c0730ee2 0x1dd4071876d0226) (w 0x494132829f16ae 0x4a439380730ee2 0x2712071c72b0156 0x874265876d1516)) (q (w 0xb5c14f8311131e 0x48c0948a4304ca 0x1cc3b881250f26 0x38c3ce8b570eea) (w 0x38e5ab87750226 0x1dc43c084431659 0x1ba436e412380e6 0x265400083c1067a))) (q (q (w 0x6093853712de 0x21d2093c5f112a5 0x43c6412b8156 0x48c54486990f12) (w 0x1e643c0877d080a 0x2ac07186c70cce 0x1dd2000c6550e56 0x6ce3cc81b30cc2)) (q (w 0x494094812704d1 0x101403987710246 0x6cc3c086c70efa 0x6000879d01c6) (w 0x1ce08f83f91431 0x288a071c6590c61 0x199c5a241238886 0x49e2fc869c824b))))) (q (q (q (q (w 0x2912094c53712dd 0x17bc37341b3849a 0x18c632c8b0a8a0f 0x168a32ac4431621) (w 0x14dc55545a38a8a 0x1b1e2378a1c8d3b 0x262236ec38d11d5 0xb7c49746e78bee)) (q (w 0x1a462fd86908dd3 0x2ada393c5f913b5 0x17cc3b2472b820e 0x186e0eb861a8ea3) (w 0x2a8a3b2c11110d1 0x176c299476d8cca 0x14e44dd452f8a5e 0x1a461c386908a67))) (q (q (w 0x19fa3b8c46f1561 0xe6452c467f8732 0x2d623780b48eeb 0x207a394c5fd0e51) (w 0x21d23bec53b0a7a 0x11a41bf4781827a 0x4f4281478988c6 0x178c284478d89d6)) (q (w 0x124431986350b0e 0x1f9a284c0c105a6 0x16f42cb87938022 0x56c0d0819d06b6) (w 0x9c40e98037075a 0x4b40f584270856 0x178c2f286110c1e 0x227c2c386350ac2)))) (q (q (q (w 0x17c424880c105a6 0x67629b878c806f 0x9940fb828911a1 0x58c12988df0312) (w 0x76413241a18002 0x58c12981a10312 0x68400b82688343 0x58c29c818b04a6)) (q (w 0x14cc2aa81a1827a 0x1e360a182688b0f 0x23323ccc00112a1 0x197c535479d8cb6) (w 0x183c23f889e8fcf 0x227e383873a90d3 0x9f2475c3ad0c69 0x1472497c2890516))) (q (q (w 0x7ec0fb89139226 0x1a5641186949267 0xb462ba82d10c69 0x25461fb844709b9) (w 0x254e0008a030199 0x111c242812109cd 0x2626335812187ee 0x26724c7c46109a9)) (q (w 0xd5421340c38186 0x10fa061c0c30856 0x106a4cec5fd0816 0x19f43cc837f08ce) (w 0x241c20d49bb8002 0x75c0a449c588de 0x2876352814893b7 0x140c27f81df0ad5)))))) (q (q (q (q (q (w 0x440094a238b8e 0x290e3b3800d0012 0x10fa522c48b0c6d 0x138a52cc5fd0956) (w 0x138a535c3f10912 0x25b2545c3e1095e 0x114437e4aa385e2 0x27f608389fc8dfb)) (q (w 0x25ae2ff834712d5 0x10aa553c2550c71 0x1342558c5d30bce 0x21021ccc4d30732) (w 0x448648418002 0x19be000866e921b 0x24aa339c0010ce5 0x433e492b8002))) (q (q (w 0x19d600086748cfb 0x1ae233dc0010cf5 0x435d46b98002 0x1ad600086b48d77) (w 0x1ac233cc0010cf1 0x40df46b18002 0x2ae60008ab8837f 0x224a067c001019d)) (q (w 0x438448938002 0x2a060008a808e13 0x233a4d6c0011359 0x450148cf8002) (w 0x28f60008a3c9407 0x2caa468c00111a1 0x459a4b0b8002 0x1f3e00087ce9623)))) (q (q (q (w 0x2cea595c0011661 0x2e439740018002 0x19ec3568166965b 0x201c55688089663) (w 0x113e2a0844e955b 0x2cd654282291125 0x2cee403813d0f51 0x1a06027866f0d01)) (q (w 0x44004800d0eb5 0xfb42da4b459032 0xb643844b518ae6 0x237a5abc3050612) (w 0x23aa5acc16505ca 0x4f413448eb8756 0x25764ae888296b7 0x11c6359871708e1))) (q (q (w 0x224c43c820111bd 0xa9423784671622 0x5041324717855a 0x2d960fd858896c7) (w 0x1eca5b3c48b0c69 0xfdc2da4b698492 0x10725b5c55b0aba 0x18d44194b6d88d6)) (q (w 0x2dbe2ad846108d6 0x14b25b8c24d0ecd 0x157458b4b738a7e 0x58c13e4b178abe) (w 0x2dde0b1818c96eb 0x2da25bac25316e9 0x1345b84b698a76 0xcbc2fa850a96e3))))) (q (q (q (q (w 0x13525bcc55f0ab6 0xb145b78b7b8212 0x2dac5bc8b450ffe 0x14342da8b3707b2) (w 0x156c2ae81c70a16 0xe341268a430abe 0x2dbe2a483870722 0x2dbc2d989cf0a19)) (q (w 0x1ecc2af855b043a 0x152428549cf96d2 0x2d142358b7a96df 0x15242da8b6b07b2) (w 0xe441c683870aba 0xc7c2104b6b8ab6 0x62409a82630a1e 0x20dc235884d02c6))) (q (q (w 0x19ac33085b3168a 0x1f243ff883316d6 0x273c2fb85f50bde 0x8741268a4316d2) (w 0x156c1c8838d070e 0x13921c3c8230f66 0x2dc43d9438d888e 0xe4429c8b768723)) (q (w 0xe1e1c387b3043a 0xe1a1c8c2a50fc5 0x17ec32743878492 0x2da62ff880c939f) (w 0x2dae1c385431055 0x20ca5b8c0030f91 0x2c5c0b849ff93fe 0x2df6541880c962f)))) (q (q (q (w 0x2df25bfc55d0abe 0x20ac2ae855f16d6 0x2cdc2854387870e 0x2c5c2964b378a1a) (w 0x1c2e38585cc962f 0x2032441c5fb1105 0x157c58b4b6b868e 0x2e065b481cd0aba)) (q (w 0xc625c1c1110205 0x2e0201ac0350146 0x17ec58d4b818a86 0x1f7410e88ac9637) (w 0x2c6c41b4b85870e 0x157410e8561170a 0x1f7408583870fba 0x143258dc819070e))) (q (q (w 0x7440e6882310fa 0xc1a43ec55f0ab6 0x2e1e16f8b858216 0x1b6a496c92d04f9) (w 0xa7c13680bd016e 0x17ec32b82d70606 0x1f7410e855d0ac2 0x6440cb816d070e)) (q (w 0x2f418c4b899702 0x173c07f852b0146 0x944082826d04de 0x2bf44618307053e) (w 0x2e2441b82f705be 0x5740b681970322 0x7440e687970aba 0x1f745c0821d0abe)))))))) (q (q (q (q (q (q (q (w 0x2da42964191870e 0x6462af855d0322 0x20cc29685cf1489 0x237c14f82a902ba) (w 0x156c2ae85610606 0xe1c3ee821d0abe 0x20dc2fd8656832f 0x15742b082d705be)) (q (w 0x6440cb87c883a3 0xe1c3ee81d11636 0x15145c041918a86 0x7463748836832f) (w 0x65e2ae81970a5d 0x5740cc8b2f03a1 0x1f742af855d032e 0x64424b8b81070e))) (q (q (w 0xa9c5b1419196d6 0x92c0838766832f 0x87416f8199860e 0x27fa0e8c3870fba) (w 0x156c2b0829f0552 0x20dc2fe880c8f2f 0x2c421041d183a2 0xb7c4f4883693ff)) (q (w 0x27a616b855d0ac2 0x21f641185f710f9 0x29160ee81e10a01 0x1f7410e89e90331) (w 0x66640681d1070e 0x27a416f85fd106d 0x14dc5bc882283a3 0x15842fe8b2293d3)))) (q (q (q (w 0xa9c35d4b1b8aba 0x19d44324b238542 0x58c55288c296c7 0xcf433e86f0954b) (w 0x191400c83c116d3 0xb7c5bb8aa50312 0x20cc29d860302c6 0x20641fe85b50cca)) (q (w 0x93c10e855b0aba 0x6643d981cd038e 0xe1c3ee81911056 0x1f7410e8b8696d7) (w 0x16d25b5cb6b070e 0x156c2ae83fd0cbe 0x8740e88b849703 0x74640683870fba))) (q (q (w 0x2dac41b8b811032 0x7340e38199049e 0x119c30f41c7870e 0x16cc0e3424f8c0a) (w 0x2e0616b8a9496d7 0x20645b58b1b1019 0xcec55241d183a2 0x64441581c70a6a)) (q (w 0x1ecc3ee81d1106e 0x177c1374b1b870e 0x17541374b6b8b9e 0x4d45b5843f04a2) (w 0x2dd40c4829f0f92 0x87458d8afd1186 0x20dc16f81c70a6a 0x58c1c387dd03a2))))) (q (q (q (q (w 0x64441581990f66 0x2c6c24b892c9637 0x20ac0cc87b302c6 0x74441b82df0322) (w 0xa120c8c3870fba 0xe1c0e381910346 0x1aec3a44191901a 0x243a0e3c58b0333)) (q (w 0x180c31041d188d6 0x2c6e2328840870f 0x273a5b5c0b112e9 0x1574330856105e2) (w 0x2e262a785b6970f 0x19840c8855b0aba 0x62c09e8b709717 0xfec4118767009a))) (q (q (w 0x16dc2dd85350a92 0x58c2ad855d0322 0x20ac3308b8b0f66 0xfdc40c4b87970e) (w 0x157433085bb170e 0x23425c3c1910ab6 0x10dc4064b8b815a 0x1d9c08484d3092e)) (q (w 0x16dc1ac836307f6 0x156c2ae85bb07b2 0xfdc1acc8190322 0x6442ad855d0b76) (w 0x1ffc51f880c86c7 0x42426a846108d6 0x2e361ec83fb0ece 0x219437b8465099d)))) (q (q (q (w 0x2e342dc4b8f8aa2 0x2e362ad855d0322 0x208c27586fb0b99 0x11b443287ff16f2) (w 0x1354269846508d6 0x15441fd87670212 0x6442dc83d90c06 0x1f24129855b0aba)) (q (w 0x20ac5c38837171a 0x20cc335881916fe 0x1c3a5bfc7dd0cce 0xddc27f4b8d8cfa) (w 0x95413243778a06 0x2e4e12b827c9723 0x2e5624d85810c85 0x24a413480ad0649))) (q (q (w 0x4245288a80972f 0x19d4025894109da 0x15443708b9704aa 0x4f43ee8b87106e) (w 0xf7c23281b89503 0x1c0c5c788650dee 0x1a742b285671502 0x2e542a8813d033a)) (q (w 0x1f745c388370c06 0x208c3d9882b16e2 0x14d42a4854f0a86 0x199c40c883316fe) (w 0x6e63ee83630cd6 0x1f76256844109bd 0xc1c2c1861b11a1 0xcfc2a882df10f2)))))) (q (q (q (q (q (w 0x1f7624287dc8c37 0x5ba0a2c6a90289 0x19e43994a8188ce 0x4e4112818e96ff) (w 0x1f2416b8b24970f 0x15842fe8a3f0cae 0x125c3ff880d0aba 0x1354269846108d6)) (q (w 0x206433685618216 0x153c2dc83d907ee 0xbe40c8855b0aba 0x254c0ce4b8f8c32) (w 0x208c5b8810b03a2 0x188c1548b70972f 0x134542860508ca 0x13ac3ba83b9172e))) (q (q (w 0xf642dc85491046 0x15442ae853b0ac2 0x158608581910ab6 0x20ac2fd8543162d) (w 0x1574262866d0ac2 0x186417c855f039a 0x6320e6cb8f0f66 0x154433d890d0e12)) (q (w 0x13ac0668b871586 0x4f4058826a8ac3 0x12c30d47758552 0x20ac3d9833f0ac2) (w 0x1dd44e487c88ac3 0x1f7456f87ff0db6 0x1d9c08281911432 0xc8c281461b820e)))) (q (q (q (w 0x186c40646db827e 0x208c40c87b30ac2 0x20dc29a85490a86 0x20641fb865f0b72) (w 0x156c2ae8b8f039a 0x7361b181b90322 0x154455089e1119d 0x1ffc3cb85b086c7)) (q (w 0x67434e839f06c6 0xee400187c9027a 0x150c411882b09d6 0x156c2ae85b90a92) (w 0x196441b87b30322 0x199440c81b90216 0x233a1b1c1cd1066 0x24c066801d0746))) (q (q (w 0x112c24d822b009a 0xfec26a84d30ece 0x1ecc2a8836307b2 0x6e40858659106e) (w 0x73441986651032 0x14ec5be882a8127 0x157c2ae80930a6a 0xfdc2dd40938f66)) (q (w 0x6442ad855d0126 0x233a049c09306b2 0x11a42a88359815e 0x33405589f30ffe) (w 0x2d8a1b1c4611066 0x2b4441143a38aa2 0xe741d087ff16f2 0xd8c02483a308d2))))) (q (q (q (q (w 0x126c4068a831056 0x135426987670896 0x153c2dc83d907f6 0x6442af855b0aba) (w 0x20640858659106e 0x107a1d1c8330cca 0x1e244958001134e 0x21f43ff87c908d2)) (q (w 0x124415853713d2 0xfec1b18a830ece 0x14d42dc855f0aa2 0x20342ad855d0322) (w 0x1354269844b0936 0xe8c29a85b907b2 0x199441b88190216 0x6442ad855d0cb2))) (q (q (w 0x7340498b891066 0x6442ad855d0372 0x24e16d82b48003 0x113a0c8c44512b5) (w 0xfe426f41b98bfe 0xd8e1d084d4839b 0x18821d1c4910245 0x242a227c607054a)) (q (w 0x42c5924551826a 0x59c35886aa8ab7 0xb8416d86b88abb 0x158603880f48abf) (w 0x186e334848b151d 0x147234ec0bf1295 0x1b2415847678b82 0x11b447e47758cf2)))) (q (q (q (w 0xc0c0bb88de8f2f 0x7f4102851c8f67 0x237c0bb82648f93 0xda23ffc2530606) (w 0x43455b480d87b2 0x208e2f7850c9033 0x20ae16b815d11bd 0x26aa419c027031d)) (q (w 0x112c0b748378cb6 0x1994169897e90fb 0xc841e4841a91fb 0x24361e088728793) (w 0x1e24a5c11909cd 0x19fc26a407988ce 0x25fe2b3862092b7 0x3641fc8b3f03d1))) (q (q (w 0x226c07f84e30ca6 0x408d84b30cc6 0x1cfc029876483d3 0x18dc30086429137) (w 0x27a630386209357 0x63255bc2df0c89 0x1e624edc18b13b6 0x6c0664ac3873a)) (q (w 0x2c9630e826a962f 0x115622a82c91349 0x9aa59fc10b09a9 0x25fa5b8c2a70282) (w 0xbd449e497f8556 0xd9a49ec5fb0b36 0x2df62a18b7987ee 0x16fa0f4c2f103d1))))))) (q (q (q (q (q (q (w 0x14ba5c3c56d0a92 0xa8c4f448d991b2 0x2e26333889093d3 0x1b9635486e5064d) (w 0x1332419c01b1065 0x8c0c744cd802e 0x150c599418f802e 0x88611086b4971f)) (q (w 0x2e5e09b82a704d5 0x1452576c2e315d9 0x145609e8253026e 0x191a5ccc0770089) (w 0x2cba5cdc60b0512 0x2e7629f858d09de 0x2e7e2f7856d0a25 0x204a110c2270441))) (q (q (w 0x15242874ba18916 0xa945c84ba38ada 0x1074561841e9723 0x2cc09d88749587) (w 0x2a8e2fd8aa2974b 0xa4613e82910b99 0x187a551c6631545 0x4545734ba78b8a)) (q (w 0x199433387d49753 0x2eb62b68b389757 0x15a25d7c58d139d 0x2dca5d8c627073e) (w 0x2dce2fd84ef0b1a 0x20725d9c1630a45 0x1f025dac6590cca 0x157c15a4bb78cca)))) (q (q (q (w 0x2eee01289a69773 0x142a5dec5e10a15 0x2dcc4144bbf8a7e 0x194a5e0c821106a) (w 0x14842bf85c9159a 0x2efa5e1c1631766 0x41754bbf89de 0x74e00081d285d7)) (q (w 0x23c242dc00110b5 0x416048f18002 0x2476000891c8583 0xae248dc0011235) (w 0x44bc42b98002 0x219e000886692f3 0xafa15dc0010575 0x44d442bf8002))) (q (q (w 0x2600080089353 0x3211bc001046d 0x4008400d8002 0x14a600085288023) (w 0x1d42394c0010e51 0x41af47518002 0x1c9e000872686bf 0x245a0cdc0010335)) (q (w 0x44fb49178002 0x132e00084ca93ef 0x28920f3c00103cd 0x44454a258002) (w 0x2ca60008b289117 0x1e4a0c0c0010301 0x44ae47938002 0xa4612b82908003))))) (q (q (q (q (w 0x20524aeca3b1061 0x181c5234bc596e6 0x19ac1628978948f 0x2f260048778978f) (w 0x2f2e36986df064d 0x20b25e6c2dd0d71 0x2f3e0ae816316e6 0x1882519c6791465)) (q (w 0x22ac1844bd18b8a 0x2f4e00887449157 0x24008800d0e9d 0x46c13f8bc697ab) (w 0x29742ca82b897af 0xbc433082490ca6 0x440068bc897b3 0x5342b8850e9793))) (q (q (w 0x443974bdb8a96 0xb1c4464bdd8012 0x2f7e17a8a60911b 0xbd40e94be1857e) (w 0x22262e7888897c7 0x9925f2c2a90c4d 0x345e94be78b8a 0xa9c35c4bd38012)) (q (w 0x2f9c3114be98542 0x51a5f6c4fd17d7 0x45427146e58dca 0x28d62a78a3497df) (w 0x1bfe32c8be10dfd 0x74a5f0c2a30609 0x74a5f8c235047e 0x3d4078806701ae)))) (q (q (q (w 0xe7420f40d78582 0x2036023880c81e3 0x21aa5f9c54f06d9 0x13044354bf588fe) (w 0xfec3ab486b8972 0x2e3c41580e297ef 0x115e30284569057 0x1de2447c21d111d)) (q (w 0x153c2de4bf981aa 0x12cc37f4bfb87ee 0x2f760068bdc97fb 0x22325a4c1351691) (w 0x222c0d7488d8cd2 0x2ffe0a882b70a9a 0xc22600c0af0cf9 0x13ac1e44c0383ae))) (q (q (w 0x23f62f988fc8793 0xc0a602c10b0199 0x138a603c64516ca 0x1f7a271c66507ce) (w 0xc0a604c66b0cca 0x17bc5de4c0b94a2 0x303638d854b0ada 0xc42607c1dd028d)) (q (w 0x7845194c11922e 0x1dda60ac2051827 0x5342ce49999332 0x30662c8852c982f) (w 0x26f60e988ef1379 0x1c6a271c4b109c5 0x152c2864c1b8cca 0x15ec0e94c1d8ada)))))) (q (q (q (q (q (w 0x19142bf852c8af7 0x30860b2851c983f 0x308e23c84890021 0xe2612c2cd0f71) (w 0x68c04f406b80d6 0x122c56241a3834a 0x1fb63f689a8834b 0x1e762cc85fb0f39)) (q (w 0x309e2b7832b0a1d 0x30a623b84871791 0x25d2605c2e11815 0x176c2884c2b804e) (w 0x119c4494c2d8b9e 0x13e420f4c2f88de 0x7f60fe8a3c89f3 0x23fa5bfcb7f0ad1))) (q (q (w 0xcec1b548ff85e6 0x3640774c31808e 0x30d603e809e9867 0x99c13482a7028d) (w 0x2f3616c8bcc828f 0x15e41958bbd0c5d 0x7743ba4bbd8bde 0x3ca61cc289186f)) (q (w 0x177c0544c3b81aa 0x30fe1608632987b 0x30725fac49317e9 0x4ec28a4c1d825a) (w 0x2bc60848af08a2b 0x14ba620c29f04d5 0xce41b54c438b1e 0x15d41754c458076)))) (q (q (q (w 0x312614e81d2988f 0x21ea625c57510b5 0x16f2626c0e3188e 0xa7448b4c4f8b1e) (w 0x311c2db4c518622 0x311e265858d01c6 0x314e19981570a21 0x245c1958b0d0f25)) (q (w 0x1e4e286850b0c1e 0x1e2c560c5ef1581 0x4b4099876f0a7a 0x17843c94b0d8a6a) (w 0x15b42f789850a0e 0x166e2cd88828f27 0x220e3e1853d0f41 0xaec16582eb0b35))) (q (q (w 0x1e4e2a487928b37 0x30425c3c3f7170d 0x303c4214c5590b6 0x141c48b4c0f9216) (w 0x310e1a18c428a0f 0x313a46ec32b11b9 0x163c4654c4f87c6 0x15d40e94c578b1a)) (q (w 0x316e17981d298b3 0x117a4b2c23b12c9 0x3762ea85d101ba 0x2f22539c58f14e5) (w 0x14e45554c5d87c6 0x2cdc0f1850c9557 0x183c23f8636966f 0x190c16d884098bf))))) (q (q (q (q (w 0xbcc5f142db8c8e 0x285e29f8a1697c7 0x332630c3db09a5 0x2fa2631c04d020e) (w 0x18442bd4c658cf6 0x15e4249862e8af7 0x31a616b896c98cf 0x18d2635c2551125)) (q (w 0x15ee16086330af6 0x1a41da4c6d8916 0x15e4195849307de 0x31be09b82648af3) (w 0x26724b5c44512d5 0x1524613499d896a 0x310e2a18c42984f 0x142238ac65b0e29))) (q (q (w 0x19944a145098bee 0x1f7608a87dc9287 0x314a60ec1331839 0x19945c34c538bee) (w 0x29ce2a18a72970f 0x1ca2633c5ef18cd 0x14ec5bb4729897e 0x26362ff898c96ef)) (q (w 0x26f25ffc27f17fd 0x198462349bd923a 0x15ee2f7857a988f 0x30a636c5ef18d9) (w 0x2e1c3b640c38bf2 0x24ce0b289328edb 0x26ea22ac2f108a9 0x142401b49bb9256)))) (q (q (q (w 0x14262f78c1c806f 0x1d4222ac66108a9 0x184462c42f385e6 0xb0460ec6330c6a) (w 0xf8c2cb85bc98e3 0x21b62a4886c98e7 0xfae1f583e10011 0x183449e82f301c5)) (q (w 0x281c43d42f38cb2 0x281e09d826890f7 0x310c627820902e1 0x140048c758a86) (w 0x31de2bf8532800b 0x1eba63cc2570d69 0x31ee3be87ad0a6e 0x13421f0c3e115f5))) (q (q (w 0x20ba57dc41d018e 0x1f1263ec8270a6e 0x205263fc7c30a6e 0xa7c4694887910e) (w 0x87447985be9903 0x27ac0e94c838612 0x1e3a4f5c5f3057e 0x262a642c78b0a6e)) (q (w 0x4bc099879f0b1a 0x44004831c9317 0x174c3194c87801a 0x50c3e74c898bc2) (w 0x18ba3e7cb7104d6 0x12345ee4c8b8c1e 0x10244514c8d88f6 0x124454748a38172))))))))) (q (q (q (q (q (q (q (q (w 0x2c2488734991f 0xc42648c00f000e 0x324e1668c710472 0x1d0a64ac6670f45) (w 0x14f43bd4c97843e 0x11dc2438b269933 0x327610581d29937 0x852281c01b0a05)) (q (w 0x8562b98a0b0bc6 0x99a64fc2231709 0x2e43bc425584aa 0x251605c89449943) (w 0x300e1538c0304d5 0x30fe2f88491187d 0x17642f08601183d 0x340088316983f))) (q (q (w 0xcd619b83350726 0x30fa19bc10b0609 0x4249ec60d127a 0x12345e44ca381b6) (w 0x44406b448d88f6 0xb940af88de81af 0x26603b8098994b 0x4f43dd879104d5)) (q (w 0x1c1635d87048f23 0x18d4308857518a9 0x17bc50b47bb8c66 0x329e12987e898ab) (w 0x32122cdc59b1899 0x2182586cb0d0a12 0x2f7c61f486180f6 0x1ddc306884910d6)))) (q (q (q (w 0x44c3dd486b90be 0x1eee16685f10922 0xbac0004c3f8f3e 0x17844c240018596) (w 0x17c42488a66989b 0x3034307833494cf 0x183c38d4c0d8e36 0x32ae18f87a49953)) (q (w 0x29da656c5e30845 0x13045ef4caf894a 0x307615d8c1c9963 0x74a659c2f1152d) (w 0x184460b8bf1162a 0x2c562a5856d0bc2 0x1e7260bc3930635 0xb444f5479d895e))) (q (q (w 0x27ae04183d685a3 0x1ae265ac2390575 0x32c462d4cb785c6 0x87c1834a97952e) (w 0x30fc3f04c5b85ba 0x18942c5486b90d6 0x4a22c5c7410a66 0x313a0bbcaab02ee)) (q (w 0x8ec0e94c3f8a86 0x30961698c248477 0x32b62f88cad0c65 0x1cba49fc93f0ee5) (w 0x32c60888a191436 0x220265cc04b1281 0x15fc2dc4cbb8c12 0x190c1028588997b))))) (q (q (q (q (w 0x2f722c4c5c305de 0x2baa1f7c3ef07ca 0x124458e4aeb8cce 0x118414f8c82997f) (w 0x2c7432c8c83930a 0x1f34660c56d0c1a 0x18ec32c886a9987 0x3316056867c90d7)) (q (w 0x1eea1f2c3e51869 0x29144fe47bb8cce 0x1534197836a986b 0x25040a18502998f) (w 0x165c042821a8a07 0x15b46418b1c9993 0xe942854c838c1a 0x14dc3eb43a58752))) (q (q (w 0x2ac62043a98fb2 0x17842f88ab10c6e 0x160c3224ab1826a 0x17c410a4c4185c2) (w 0x249210ac4470906 0x46c4b94ccb880e 0xf8c1f68008999b 0x73608f81cc999f)) (q (w 0x26b2668c21d15f9 0x151c2924cd3948a 0xb42292c5e70bba 0x1af20e7c1cf0396) (w 0x335e1178cd58cf2 0x5e266cc2df0f6d 0x336e32f8a770bc2 0x284e410813d1425)))) (q (q (q (w 0x151c2984cdd8a7e 0x11ac3114547868e 0x1014220843499bf 0x1f1c2d687da99c3) (w 0x3396086894e99c7 0x2d562ab855516a9 0x10d24d0c58f1341 0x231420e4ce78baa)) (q (w 0x33a60af88d0918b 0x19d2675c5630b59 0x10c0b84ced815a 0xa72677c52d0a56) (w 0x2b12678c5d90bbe 0x173c21c4ac588ee 0x2ea623b8ba899e7 0x17b217bc21705ed))) (q (q (w 0x18d22f6c1310266 0x2ea267ac5750596 0xd0421a4ba98946 0x1f9625487e499ef) (w 0x33da67cc7670c89 0x25ea67bc4a9088a 0x79c5be497b888a 0x440048bd5062e)) (q (w 0x201a67dc445001a 0x33fe3d48cfd8a7a 0x2b12680c5e70869 0x173c6734ac58946) (w 0x111425681a499cf 0x11f46654d038cd2 0x16641a68b2e9997 0x28dc55a86b48b33)))))) (q (q (q (q (q (w 0xfec12280a0965f 0x17f425588369a0b 0x341e1478ab8906f 0x2dca165c2cb10b5) (w 0x2682684cb9d0086 0x31ba4d0c5ff0686 0x158c3134c6f855a 0x34360ee81889a17)) (q (w 0x108420e801b1255 0x88c5424d0f819a 0x17e406088989a23 0x177c2f584349133) (w 0xb7c41b874a9a27 0x49c39a4d1585ae 0x253a093c46108d6 0x33ac287494f820e))) (q (q (w 0x9ac13381350b8a 0x4cc2984ceb8552 0x1e0c2ff8347025e 0x12ec25a8bc89a2f) (w 0x346e23c83929a33 0x24ac37582910d61 0x76c0c44291867a 0x2962555c1391556)) (q (w 0x347e2558d1d908e 0x17b262ac56d18a9 0x346a2f6c4050be2 0xe842384d1b8912) (w 0x17b630685ec88e3 0x345a431c8630939 0x17f42f64d218a86 0x12d425d83928bdb)))) (q (q (q (w 0x183432c89849a47 0x4cc0968b9e9a4b 0x2b862448ae0973f 0x4cc096854908b9) (w 0x34a648f841c9a4f 0xad24efc9df0ee5 0x11343b94d2b85c6 0x4b409880ab0162)) (q (w 0x1e542d3833c889b 0x11342f987728b4f 0x11944da444d8162 0x26d623589148f2b) (w 0x4c414f82a913bd 0x11144c949df825a 0x151e2ff85469327 0x64244cc4851131))) (q (q (w 0x2bc33d4d2d87f2 0x11042fa84289a5f 0x112c23788629a63 0x34d603380ec9a67) (w 0xdf62fc846106f9 0x2624fac5f913e9 0x25243f4409980a6 0x252623588388fd3)) (q (w 0x17cc2f2862904e1 0x2c1e1298b068c53 0x4d409580c10f99 0x34e640185271a6f) (w 0x22250c4a1099d 0x25a269dc48f08fa 0x22d24b4c5ff069a 0x4d4438882f18fa))))) (q (q (q (q (w 0x110c18f8827080a 0x31f269ec8031a72 0x17e44e54d3f8d32 0x35062f88b0e9397) (w 0x71a69bcd371005 0x13ac290885d0402 0xcec1a6882f038f 0x339a6a1c3b7106a)) (q (w 0x11f44658d43097a 0x159c5f582a5091e 0x11842fc889d0f9a 0x4d469b84250852) (w 0x209c69e8d3f080a 0x20e269bc8031a72 0x34f42028d371a82 0x34de40184431006))) (q (q (w 0x34e60f081db0611 0x20424e5c4091395 0xa946744d379a6e 0x8bc16c8cd49a7b) (w 0x13441dd83de99ab 0x9240d34d3f89aa 0xd1c5be4d4184fe 0x350e23e842696fb)) (q (w 0x13526a2c65f159d 0x226a3c46b016a 0x2f220f3c1e70682 0x352622c83cd074e) (w 0x2f2223ac4751791 0x352e2de896307d2 0x2f2403483f513a9 0x352c1fac1110b2e)))) (q (q (q (w 0x264608e89909a97 0x35361f383f11791 0x11526a7c1d90609 0xb945194d51897e) (w 0x3640804d5385c6 0x147c15c8d4b00f6 0x352e3b9824d022e 0x352c6aac1090ead)) (q (w 0x25e411c82b89a97 0x23b26abc8f10226 0x10e295852d0086 0x1f342fe87731aa1) (w 0xfb441d48ed8f7e 0x8e415d85069077 0x25ac1948bc88a0f 0x25a6202896916fa))) (q (q (w 0x48c32a887708e9 0x10144b48c7f0bea 0x15bc5df44758882 0xd1c6a4836690ef) (w 0x11f45e44969955e 0x3526091865507da 0x1d5c6acc1090199 0x35241b8804700ba)) (q (w 0x1e8419785270156 0x48c4b487c50a76 0x21c24b4c535065e 0x110c4b48c7f080a) (w 0x21c423a87c090e3 0x21c6247842288eb 0x23ca4b4c48b0f81 0x2fda479c7c108c2))))))) (q (q (q (q (q (q (w 0x23ce3e088f30212 0x23ce47984791a99 0x1d5a5fbc66114ed 0x2dee1ec83fb16f6) (w 0x354a422c8471089 0x740664d4985be 0x2ef200ec049011e 0x31fc1a08bc91852)) (q (w 0x19945be8367158a 0x1efc29a83f7088a 0x2ef646d87be811f 0x354e26984971245) (w 0x1e4a68ccd1914ed 0x346215dc6670576 0x183432c858d16a2 0xb0268cc7bf0a6a))) (q (q (w 0x220c2ff85a30ee6 0x356e63f87bf068e 0x2f24205860f1aa5 0xf6447983ed07c6) (w 0x10fc3df4d538f7e 0x18dc2cf86329abb 0x179c54185e31abf 0x118424b8d5d0baa)) (q (w 0x17fc29a84d509a6 0x31fc08587bf068e 0x16c1d5836a9abb 0x2a0c3bc8bc91abe) (w 0x1034205852514e6 0x14d42f185d50bce 0x31fc1a385ff1106 0x1fbc3df45258f7e)))) (q (q (q (w 0x57437447ef8216 0x14ba6b1c5311ac3 0x174c6b085e11abe 0x1fbc23084c71ac6) (w 0x42c6a98d5d0a4a 0x356c1a385ff0a6a 0x31fc68c87cd0f7e 0x23c47589c08a4b)) (q (w 0x1f045db83f7088a 0x11d429a8d5b0a4a 0x23e3df8c7f068e 0x15cc292c8db1791) (w 0x9243338c4f15d6 0x14d4441808f0f72 0x354a3f7cc7f0f7e 0x1f043f783fb1aaa))) (q (q (w 0x23c3dc82490eda 0xd1c44184750a6a 0x2f22047cc7f0f7e 0x31cc47984759952) (w 0x141c15d883b0b7e 0x15b429a87730cce 0xf8c23a47ef811e 0x14d441d85bf11e6)) (q (w 0x2f2223ac08f0ada 0xfb41f188eb977a 0x28440ec89ac977b 0xb7c6958b85060a) (w 0x15fc3e3810b0c32 0x14d42b68bbd0b72 0x1f0423a86590f9a 0x1fbc3dc808f170e))))) (q (q (q (q (w 0x12dc25e8bc888eb 0x14ec27787c4977b 0x313e29a87a1166e 0x2ea2654c10d060d) (w 0x2ea63df87c1176e 0x32a4661c2df1985 0x13c45e44d19821a 0x1f045d48c1b090e)) (q (w 0x15b46278bf10c22 0x1efc3b9808f0bde 0x92c3ab8d1908ea 0x1ee423a821d189e) (w 0x23c2f7856d0fde 0x199c283408f8a6a 0x48c32a848c88eb 0x330c5c2448d8f7e))) (q (q (w 0x30a23f7c10b0a0f 0x1efc3f787c119ee 0x2cdc2f385db043a 0x1ee42b685490bde) (w 0x28a23f7c77308ea 0x306c31b87c1053e 0x17bc59b85e10fde 0x1ee410e85490ada)) (q (w 0x22aa3f7c77308ea 0x3462455c56d0bde 0x1dcc23a87b9043a 0x22ac4b4824b0eae) (w 0x2fc43ab8611020e 0x11d43dc87ef0496 0x1fbe2a48773043a 0x2e1c3e085490a0d)))) (q (q (q (w 0x42c3e045078fde 0x1492455c7ef170e 0xedc1ed87570af2 0xe642698a57166a) (w 0x141c3df87c715de 0x152466087cd13c2 0x1fbc5c387c11156 0x2ada52bc48d0f7a)) (q (w 0xe5c5dd4b378b86 0x2cdc5ddc41b083a 0xf6426385b90afe 0x269a5f8c49b0f8e) (w 0x35a4d3c419162e 0x1efc46d877307ea 0x88c5dc889281af 0x35c2dc42298452))) (q (q (w 0x2ac114875707f6 0x35e3e38b37083e 0x15fc2dc83ed18b9 0x214c46d89a701ae) (w 0x2fc44c784d508d2 0x126c4f087bf0f8e 0x141c66087cd14ae 0x1fbc5c387c11156)) (q (w 0x15b42a4848d0f7a 0x23cc64540d789e6 0x20ec2df8c731792 0x35c3dc86670576) (w 0x1dcc2b685490fde 0x27c43e640d78bde 0xaee23089388453 0xfd602e8069124d)))))) (q (q (q (q (q (w 0xed2246c2570525 0xc22283c32d00da 0x2bbc0678b35148a 0x134426987cd08c6) (w 0x8040438497097e 0x43442e83b90a42 0x23c3e381910f82 0x1f1427583410676)) (q (w 0x1d5c06b87c3068e 0x1ee456a87bd072a 0x141c3bc80d5024a 0x79c1f685730926) (w 0x1efc1a4877311b6 0x1adc06789dc810f 0x2a4a067c4d108c6 0xc8c56847ef8bfa))) (q (q (w 0x27844328a6f0cea 0x33c24b87ef0f9a 0xee44f7857f186a 0x41408a87c110ba) (w 0x4943de87b9010e 0x236c0f3839515aa 0xcec04787730f8e 0x1efc1a387c509d6)) (q (w 0x1d5c06b87c30c32 0x111461484dc810f 0x1efc3e08bb707ee 0x153c0b187a0819f) (w 0xfec333824d0b7a 0x15fc2758521010e 0xcec06b87c310ba 0x1efc1a387c5011e)))) (q (q (q (w 0xfec2a78ac69077 0x1f3455287a09157 0x1f0c42e857f0fde 0x1f14047833b01ae) (w 0x20ec3dc87bf068e 0x16e45a481a89077 0x20ec2a7824b00ba 0x2174290857f02ba)) (q (w 0x1f14275833b011e 0x35c3e187bf068e 0x6a241dc08707f6 0x174125854f12c2) (w 0x249c0ae8994924f 0x1741b8831f09d6 0x35c3e1808f0a9e 0xfec1a387c50676))) (q (q (w 0x1efc41d8433010e 0xcec0478a00810f 0x1efc1a387c509d6 0x21c3d080d70f86) (w 0xe0425680ce810f 0x1f92067c7bf0f82 0x2ea40678bc912d2 0x1efc3e08445176e)) (q (w 0x18d406e8c58819f 0x22a45e4847f18e2 0x1fbc10b87730582 0x1f3432c87bf1532) (w 0x3763df87cd097e 0x3ca10bc2df1031 0x1a4088809917f2 0x10ce14f82170eae))))) (q (q (q (q (w 0x27543bc82c11875 0x1d5c03481110132 0x124c283843319ca 0x33c2b983ed0ee6) (w 0x107a04cc0dd0f42 0x30041b5831f1446 0xb7c38c443380aa 0x173c2ec86370e33)) (q (w 0x10cc3bc840d087e 0x126c39d837f0216 0x1f1c24b88530932 0x33c04387c30f7e) (w 0x153c30c80d7011e 0x6c453f8a448867 0x88c59a42b38566 0x1b243a082b30612))) (q (q (w 0x2bbc35986b7150a 0x92c1fa42b389a6 0x134c15983db0eae 0xe543e3810b13c2) (w 0x124c283843307da 0x15cc56a87bd0132 0x23c3df839507da 0x33c30c80d70f86)) (q (w 0x125c21b409981ba 0x26604c88ea81bb 0x149404c81250f71 0x19fc5b140998f7e) (w 0x10ce14784d507eb 0x14a403e81a30505 0x30943ab866712f2 0x41408581090f72)))) (q (q (q (w 0x2641f180cf0ee6 0x1f1427584308347 0xedc4cb868b0afe 0x1d400e86748a0f) (w 0x1bb427584310b06 0x149427b87c48a4b 0x219437685070eae 0x131c3c484690d26)) (q (w 0x110c3de81a30866 0x1f0c3df87c701ba 0x23c04c83b7010e 0x1fba06ec0d7019e) (w 0x3743e644f78b26 0x3763df809909ee 0x17442eb885b1891 0x199c59c8c1d0aea))) (q (q (w 0x32ec159467f8582 0x1dcc3e3867f0f72 0xe6404c83b70f86 0x35c04784d108c2) (w 0x21408480cf0c32 0x21c4cb83d70eae 0x26427b87cd07c6 0xe62159c0cf0f7e)) (q (w 0x1bac2a786b71a96 0x1ee421887a10cce 0xb7c2e086090a66 0x192432187c505ae) (w 0x1f1c159857f0b1e 0xedc06b87c3011e 0x1efc04c84f70f9a 0x12f406e82b3819e)))))))) (q (q (q (q (q (q (q (w 0x2ba206ec0990f7e 0x58c36d858f96d2 0x1f1404784eb0f42 0x1ef42ee85e714e6) (w 0xedc3df80dd080a 0x1a2e06b87c30132 0x141c34785250ead 0x10cc37686b7098e)) (q (w 0xacc0d188650932 0x270421784f70f9a 0x1f1c1e4868b0a9e 0x21c06b87c3011e) (w 0xffc1f183b70702 0x33c3df84050f7a 0x2642f38a730f8a 0x1fba043c0dd0bba))) (q (q (w 0x2682047c5930976 0x305443940998a7e 0x20f442682890c3e 0x15c50740cf8c06) (w 0x2bc495841a80af 0x16fc330821081af 0x17f41af40dd8b72 0x12fc17889ec8347)) (q (w 0xace08281090eae 0x33a1e4c10b0b61 0xd1466340cf8216 0xca4438442f80aa) (w 0x10ec21b85cf177a 0x10ce20284430692 0x2ef227bc0bf1941 0x37c4e34507891e)))) (q (q (q (w 0x141c1018bbc81bf 0x10e422d8c3c8a0f 0xcc43bc843703ce 0x141c20287730866) (w 0x116c679842688b7 0x10a222dc507080a 0x141c202845b19e6 0x116e3e486448853)) (q (w 0x10a4559850719e5 0x33c2684429880a 0x10a421984f6819f 0x10ce23e89228853) (w 0xd6211803508bd 0xc1a283c47d1865 0x110c214452583b2 0x16c6330868c8853))) (q (q (w 0x1f2a345c6591091 0x184468468d810e 0x1a3e056867280c3 0x1ace14a81e51939) (w 0x2504056801910e9 0x17dc2778a088e77 0x103c26147e58a82 0x20662fb8a088987)) (q (w 0x142a01cc0bd0071 0x115a19ac5f5066a 0x232222bc40108ce 0x19140fd83c30896) (w 0x186451883030c8e 0x213430185ad0742 0xe6c449483b8552 0xc24182862703ee))))) (q (q (q (q (w 0x304a424ca37156a 0xd0c62248718512 0x150c3c980051886 0x1714461400598ea) (w 0x301c1d088c691d7 0x112c301884d0c42 0x20f41e186030c46 0x17e43b948c790f2)) (q (w 0x2112491c9df0552 0x137468d85930682 0x197c1fb84ab088a 0x15b42a48822924f) (w 0x2172099c133025a 0x1f9a411cae9163e 0x82c47747e7823e 0xc1249ccd4514ee))) (q (q (w 0x35c2104941818e 0x2d94508819881af 0xc0c0ed86208333 0x198465949618556) (w 0x263e2418c9a92d3 0x37a27bc0c109ed 0x17bc46e40df84ba 0x1c8e32c872291bb)) (q (w 0x2df24cac1191a59 0x101469849a1888a 0x10ce2038432934f 0x1e4a2cdc65d0b35) (w 0x142458a465d8cce 0x1e4e3338c1c8a13 0x21c2422c4bb1089 0x155438248718aa6)))) (q (q (q (w 0x27561c98cfa8e0b 0x324a29cc5391555 0x6f468849dd8cce 0x28ec59741bd966a) (w 0x212651d884893bf 0x80a030c53700c1 0x14dc41249ed8172 0xfdc6a24a09905a)) (q (w 0x2fac2b18b12941f 0xaa418f841917ca 0x288e2a98ce28833 0x2fba43bc32b10ed) (w 0x33ba52bc479094e 0x29fe2dc852d0412 0x2a4e32f8613195d 0x14b2555c2ab13f9))) (q (q (w 0x17ec2f088ef0412 0x2c4e2598a76958f 0x234a58ac107060d 0x2c5e156838703be) (w 0x2644b5832b13a9 0x188a58fc5171342 0x332302c6050896 0x15dc1da4b2f9802)) (q (w 0x75c280406f80de 0x1a263448188966b 0x2cde2a083330a21 0x216c15c806701e5) (w 0x19945154b3985da 0x2bd605c8af49457 0x14ac0a8835314fd 0x2efc50b84ef0bfe)))))) (q (q (q (q (q (w 0x218a50bc5f70a7e 0x12b44044a7f9482 0x20220d2c665034a 0x24320d2c1a5088a) (w 0xeec439490d877e 0xeac4e04b49877a 0x19bc3524b6986ce 0x13ac45a802306ee)) (q (w 0x2b8657081e686ef 0x2df606c847908bd 0x54415b888b034d 0x4243b442b784fe) (w 0x2e140ec83369117 0xade2a582b69753 0x19425dbc0671a09 0x2b3a5dcc6130972))) (q (q (w 0x12dc21f4acf8cc2 0x2f2620585ff177b 0x2fbe552833b086d 0x31925f8cccf06d1) (w 0x1d245b24bf98e76 0x24c43781670d5e 0x24e4d6828d125e 0x21e4151886f0331)) (q (w 0x24c0ec82df0c06 0x22b45088bf903b2 0x24e08583c905be 0x26da0ccc53715a1) (w 0x10a43de46af844a 0x15f25fcc7bf136f 0x116a0f7c1ef0766 0x16c21d9c4eb1082)))) (q (q (q (w 0x1dcc22a445b85e2 0x23a449c45b18bfa 0x163454986531a9a 0x254249cc65f0ee6) (w 0x12fc32649518cbe 0x304e0858a2e980f 0x25f211dc2450475 0x17443264245822a)) (q (w 0x3056085818492fb 0x179c546802d08b9 0xdfc2b4824e9837 0x34e41c3473d8e7a) (w 0x23944388622983b 0x19ac66648718c06 0x30ce31d88ec9853 0x1a3261ac5711469))) (q (q (w 0x264a61dc4d108d6 0x25b632f896d0bc6 0x1efa4c9c5d70c6d 0x212426a4c3d8852) (w 0x133c1cd861e9093 0x199c6084c4588da 0x9341fd8a1a9823 0x312635d873c9437)) (q (w 0x1f1c0678499119d 0x126c24c8687051e 0x1ef423587c7019e 0x31661cf8a52989f) (w 0x784627846b1a8e 0x11ac30186230c3e 0x21c3e58c4f8f7a 0x30ce3e08c330f9a))))) (q (q (q (q (w 0x14ec4418b4f0f89 0x42c3dc48838f42 0x31746a3879898bb 0x107420d84cd0f7a) (w 0x31760b187bd08d6 0xffc2e389710a41 0x1334312858e92e3 0x58c4b8841d18ba)) (q (w 0x17f423580630f8a 0x220c3de87a1097e 0x19e22c7c7bf0f9a 0x313c2c7488385ba) (w 0x163e3e08c330d1a 0x123630582e30919 0x21c22c7cc3d0b1d 0x21c623582df05ca))) (q (q (w 0x1ee41248b7b0b71 0x1d5a5bdc58f0f82 0x16dc455821d1952 0x153c5bd82f90cda) (w 0x21e42bf88e50ac6 0x30f43de846b10e2 0x18ec2c780870f96 0x15bc2dc48718f82)) (q (w 0x19c6338877896f7 0x8a63df88710451 0xbc412380570ce1 0x42415983d90eae) (w 0x61425f84cf020a 0x1ef411487cb08d6 0x1f342c787c10852 0x30ea114c7bf10e2)))) (q (q (q (w 0x8a43dc89b70216 0x2342114c7bf0f82 0x2bc51b82b3956a 0x4a44dd46719a1e) (w 0x1f1c2a789f70afe 0x66c3e287bf0bfa 0x21c43e6858f0ee6 0x19c40b28229092e)) (q (w 0x93c2b1819b0f8a 0xeec6878959015e 0x11ac6a38c1307b2 0x1f342c787c70ee6) (w 0x42c114849710e2 0x1a343e087b917f2 0x66e0ae8b4a8253 0x21c43e685b10f7d))) (q (q (w 0x4a60948229092e 0x8a638281f319dd 0x2a0a2c7c53b17dd 0x17fc1a385431a02) (w 0x12b42bf858f0f8a 0x21c22287cb10f2 0x1ee409482df0f7e 0x12ac3df45b18f42)) (q (w 0x150c49c46718252 0x16c43e681290ce2 0x1de65c081288ce3 0x28043df833b14b1) (w 0x1de4423827d0b92 0x4a40b184b30a76 0x29642f18c688f83 0x17243df827d0bfa))))))) (q (q (q (q (q (q (w 0x15fc291851d0676 0x14ec0b181290f82 0x1f3432f86710f8a 0x148e09487a10b62) (w 0x12ac32f87731351 0x5ca2d8c5fd0252 0x5340d381af0076 0x1372338c23f0a96)) (q (w 0x153c2228ce116d2 0x31fc42e833b07ee 0xa042d886710f86 0x16542bf865f0a46) (w 0x1f142fe81290956 0x2c543ab45b18f7e 0x148c5fd88ab043a 0x16c4094865f0ef2))) (q (q (w 0x27a461745b18f72 0x25842c1858111ca 0x19c630188790ac6 0x92c45681070ead) (w 0x1d5e3dc8523043a 0x153c3e586710b71 0x1ef43ab808707ee 0x148c09487c70852)) (q (w 0x16c43e682df0f8a 0x21e434644298f72 0xb7c3df84290afe 0x10a63dc85b10f9a) (w 0x4a43df84ad16b9 0x148e47684298852 0x16c609484ad0f7d 0x19ac2d88a630f7d)))) (q (q (q (w 0xc422d8c1290852 0x158c12485bb1492 0xa7c4bc88e50506 0x21c3e586030c46) (w 0x10a433587730236 0x23cc23085230252 0x111457040878b62 0x10a62308b028253)) (q (w 0x2e1a291c15f0d11 0x2a8c404447588ea 0x18d435985ba8b63 0x24ec5bb46718ae6) (w 0x21a344c21d049a 0x1e0c23a468d9236 0x17c43c28a6688eb 0x1d5c49487f48eaf))) (q (q (w 0x186c2b187a5063e 0x2cec5ad80ab0916 0x1ea423a880719fe 0x312c31a447584a6) (w 0xb3412483110f06 0x50c55c461b88ea 0xedc058880b0cee 0x201c28489848ee7)) (q (w 0x11dc24382790ee6 0xb343fa861b08c2 0xbb43c9461b88ea 0xc4430d85f10906) (w 0x1e0c16684750492 0x186e241897288eb 0x122c3c182ed05a1 0x9e2168c2c70622))))) (q (q (q (q (w 0x202423b8487000a 0xb4448b8689039e 0x1ea4163878307ee 0x20220e7c61b111a) (w 0xefc28d42d181c6 0x136426b86708c37 0x16343ce8a7704f2 0x18343c180e31526)) (q (w 0x1366163808689af 0xae21cec39d120d 0x12bc13c46718f06 0x23ac32244af894a) (w 0x62a3b9c2df02c6 0x199445d47798192 0x129c25886948f0b 0x12f425b86948963))) (q (q (w 0x2541eb479d900e 0x11f44aa403d807a 0x1e86034879c812b 0x1e76088879d01f9) (w 0x19c42d87a11705 0x97414e47a58f16 0x74c15c87310c2e 0x1f403d80770d2a)) (q (w 0x19c3c5885b0f4a 0xa723d2c06500d2 0x185c06d825d01d6 0x1dc34a81d30e62) (w 0x19c3c5807d00f6 0x40c3d0806500d2 0x11206dc7a10222 0x82c01e809f0796)))) (q (q (q (w 0x2f8c0e982f7041e 0x72c471403d8f16 0xf63c58be3007a 0xf434a80d901f9) (w 0x1e943d080690222 0x3f201ec06701b6 0x44401e873101aa 0x117a01ec7a100ca)) (q (w 0xa6c14b80a901ce 0x1a540e98731081e 0x1f403d807701ee 0x1943d080db007a) (w 0xf63c5806700d2 0x11fc40981d11049 0xa5414d80f316fa 0x1e2c42d81d30fae))) (q (q (w 0x3e403d803d0222 0x242c09a898080cb 0x90417888270c06 0x209440981d10fae) (w 0x118423f8c2301d2 0x1fe405b8087007a 0xf0c34340678172 0x20842d6883d0c8a)) (q (w 0x18043eb890f08de 0x328c59c8827104a 0x75403389251172 0x1e2c34a844900ca) (w 0x1f416b80d50222 0x2e43fc80a701f2 0xed2032c0b7010e 0x2840e981ed06c2)))))) (q (q (q (q (q (w 0x3cc26f86b3052a 0x7c2033cc2307e6 0xae411b83b10aa2 0x1f5c42d82e91672) (w 0xf4088878b03a2 0xb044d84077810e 0x19c4098077104a 0x2e405b87f900ca)) (q (w 0x35401e81110f16 0x19607c807b00fa 0x123c033c1d10ff1 0x36e61180a79026) (w 0x36c34a8ccb00cd 0x2094409884d104e 0x118461180870fae 0xa7c48e82b90582))) (q (q (w 0x1ec03280ed01de 0xf4088878b00fa 0xf3434a406581aa 0x1acc22c809d074e) (w 0x19e3c580ed01de 0x274412820b00ed 0x12241d384931026 0x1fe4088803d0f3a)) (q (w 0x204c1f984b080ef 0x25c04e8047180a 0x3cc59c86b30fae 0x2ac05c80b700ee) (w 0x1e2c03280fd00ce 0x19606a803d0222 0x116461180a70d29 0x2474043807d01fe)))) (q (q (q (w 0x3ec03d82c1104a 0x19e3c5811101aa 0x204c03bc4ad100d 0x3bc05c87f903a2) (w 0xb04043882500ce 0x3fc07d807b123a 0x35401e81110f16 0x1ec07d406780ca)) (q (w 0x1e2c03387d70572 0x19e03280d50222 0x24543438b49099d 0x12fc413841d0802) (w 0x208445082ad100e 0x204c34a8395092e 0x1fe46118493104a 0x2ac05c807d0d2a))) (q (q (w 0x3ec2308459010e 0x3cc42880ed01fe 0x44406a806500ce 0x1bbc19e403d807a) (w 0x19e2358d0680cb 0x25e2eb85d118a1 0xb8c28a877910e9 0x2df204ec16311be)) (q (w 0x177c4e340a7894e 0x36e05c80d5145a 0x160c0b28933040d 0x19d2073c2e503fe) (w 0x284410340e98e76 0xb940ff858302ca 0x3b61528a4c81d7 0x1fa2077c48509c1))))) (q (q (q (q (w 0xe7c50640f788c2 0x2fac31384fd01f3 0x170c059841b1682 0x94c2358cdf1142) (w 0x1874655842481fb 0x13f4506416588c2 0x21d448a8421004e 0x3ac5ca88928397)) (q (w 0x7c6240820283db 0x13520ffc34506cd 0x341a101c0cd101a 0x30bc20e42078432) (w 0x8661d8857c8417 0x7c211bc0b10ced 0x100434341f1888e 0x4f420e8421073a))) (q (q (w 0x2454311867703c2 0x1d4404342418c06 0xa6e166851e852f 0xbde24d858510e5) (w 0xe1c1b0c1df04d5 0x227c2b443b1855a 0x8c21dac39b07be 0x1a6413c43cb88c2)) (q (w 0x79c21f43cd9886 0xfce4cd85ba87bf 0x2c6a207c39f1405 0xa84553442588da) (w 0x129e26180108903 0x592258c5c50b59 0x4f444e877b0156 0x130e15586ba82cb)))) (q (q (w 0x1e42258c4b104cd 0x247413840f781ee 0xd3425e843e89c3 0x147e00180868a2b) (w 0x22270c0ab09c1 0x2c9a2a8c48908f2 0x147a23fc47f0926 0x2f44dc458583a2)) (w 0x177e245894a8b87 0x263230bc2d917c1 0x1a56473867782ba 0x8a628b857f0451))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9408979023550479835298),(1,125356473065513),(2,2854839789553124220374087205743644818112053410),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(14,360305563516649477),(16,1148553159339819206),(20,1148555359436914878),(23,1044953874766020741),(24,125355601207437),(26,2787925302296982284059550938786404027631575174),(27,140754468642997),(28,7231938918596048126085),(30,125354191757412),(31,113260906021007),(33,74357719601440902302081201),(43,7674638261117061832837),(48,32040334703962308787666948),(49,140203236507863),(50,27179728967),(51,37782843027617682517770260),(53,7231902889799566033029),(55,990906280989720749),(57,123706870472837),(59,125359426887780),(60,68725584339004),(63,1837537923575791694),(67,1474612),(70,9408947493957323702462),(71,140204712845519),(73,4685950432364330491944),(74,986405429000274068),(75,77380292229231579166425248),(76,127008962699471),(77,7674638250120938897544),(78,4685950433464244674601),(83,137454054760658),(90,68725181653069),(97,66498779337645340180627590),(103,38388006936217796809031732),(107,3911124121526622322756),(109,122060220833939),(110,584377824726676274136057512110),(111,118210050556051),(112,53198897996225465208152199),(113,140204712976574),(115,572014334193319983),(116,26642653216),(117,69825900986415),(118,68725651234869),(119,9445746397715736731808),(120,418881500093194260),(123,534854476883333206077973372969),(124,490947339595644932),(126,563003285440004149),(144,140752589594817),(145,125908847091925),(146,16980222145),(147,4361203391989789400602839052197981),(148,68010268689594547740885152),(149,9999654948),(153,16980418723),(162,14905203422929881440260),(163,722987208486467894123423760388),(164,10773348927599370608644),(172,810742502202318980),(173,1026915284316102788),(178,4381527874628413211676686955225129),(179,1324114368627277863),(183,50583642480708),(184,95668787273862),(185,126455515504774),(187,4058770141607484596265),(188,140203236540631),(190,121510397911164),(192,76473561164703735578198178),(194,563003286044188704),(199,468400752277233669),(200,1013430876867526816),(203,454899300049502253),(204,59380540940356),(205,127008962699303),(206,463926291520200745),(208,477438192128532521),(209,9408839394919600980130),(210,139103657795686),(217,140200686092433),(220,130857387729111),(222,262470492148165809932731891761),(223,1806001728584532012),(227,2555846084784310768201623002365996),(229,37782326446714477592543252),(230,1013431976714764433),(231,77380587521265141070340256),(232,563003285440045109),(233,102266259734690),(243,981902929958592674),(244,140202833838273),(246,21103969149531606733569069677921321004),(247,138554371768461),(248,123709353992340),(252,108312969494662),(254,38085074315869460290175015),(255,8560262142083846406279),(257,65289300052602023869415444),(259,32040260898990309553471508),(261,2535563669437486587763303213531156),(262,9408852905718483189922),(264,1144045712428351662),(266,139103322153165),(267,572010483352412177),(268,1135037413527888044),(272,14610298719827592028177),(276,4990047236500344108470494095163436),(280,1031445275242807444),(283,50583239565348),(285,102266460979345),(288,2576175536713512292456114218672148),(290,1153045214162190541),(295,68726725238869),(298,32989308690452),(310,846777897163456660),(315,101167217877125),(316,119861130412236),(327,55531511914501),(328,17614258830764676715899002450214174724),(331,77380587633839737316589620),(333,1153060605781328017),(334,1126004373065261234),(345,37782842987067691067867140),(346,69826370846779),(347,8449478080004202217634),(348,106115557081250),(349,122610378350624),(351,1139514621721690274),(352,139100905914530),(357,1139516821416157346),(360,1148557007563243622),(365,314473646016437503046470606892),(373,1148524020670759074),(375,69825297276990),(377,1148557008704020642),(379,572025878662996015),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(410,71335183677961896652873934),(411,53330676531260),(412,1026937276964839556),(415,572025876515348512),(423,9076798001593970188423),(428,3911115114327367581717),(431,9408947485158948569250),(432,490925348289355796),(433,490945691066671136),(443,31435871794160491959746581),(446,959382182505652317),(447,1837526928123871308),(449,923326993851793540),(451,69827377856572),(452,932334193106534532),(454,9445746397715535364256),(455,986377388634980484),(456,68723436593172),(457,119860593524899),(460,53332622811168),(462,68727664648261),(465,139103590605013),(466,9003056068993060839629),(468,1035953271506542656),(472,572025875709927444),(473,21103969144579846724001501168001212460),(474,4021840612566875078672),(476,3837386691975785865248),(484,69825498456124),(485,1031441426750275677),(486,1040451374985871526),(487,77380624464302782478155950),(488,76775054650753708889211022),(489,1144045712428294318),(490,1103494072113733764),(495,74357129242571351646634146),(496,1013430876934627488),(498,932341890627543176),(501,123709689569413),(503,981899629007347752),(505,77380034168461628520775712),(506,2576128494387888633644223761620996),(513,213861052088403),(519,59929021423637),(524,574473393843658247406673633301),(530,314474553005990655443782287404),(532,1013431976446263389),(534,9261364524272049627284),(535,8449568166842706763911),(536,12027772589199156068430),(537,137453853434069),(539,122060287959238),(542,140202229817479),(550,139099160354837),(551,68726724976693),(554,1148553159809441954),(555,563001636575420442),(557,140203236507841),(558,1044961022799683748),(568,32947139726638968994431054),(569,1148557009576755388),(570,77380587521265141070168117),(575,1139532215988371540),(576,46733606740021),(582,69823015378970),(586,906270640860244891071377162286),(592,105785658232686375024066638),(595,609140252142259762632718696595),(599,1148541615004631244),(600,4612172442925298786324),(609,123617277219031559224901678),(613,1148544911525945506),(614,468396903785209861),(619,77380661434351573471510689),(620,139101174472756),(624,73751264213560905539272725),(625,1139534415548506272),(630,468429889805295621),(632,15101255887),(635,117107988676660),(636,3726688205987186515988),(641,3837377684773577949189),(643,986405427121127564),(644,9445872514449094074537),(647,1062977070777794724),(650,1108012516356276431),(655,125350835552297),(657,468401852191678500),(658,292768064733552672),(659,125908511531156),(660,9335097442526072946833),(663,1071984270166769830),(665,60480052568105),(668,463926289976598566),(675,1040455773166313638),(680,123709890871429),(685,563003284097843253),(686,32040297616812779986288679),(687,14905541226988472623148),(688,544755279439118145865087320196),(692,1639370194458083372),(693,1639378441399271468),(700,139103590523025),(701,9445872502353861918882),(702,1135037413527748780),(706,8412278300896995581993),(707,56631627259945),(708,13503588675189469765710),(709,14462814863972964352041),(711,67103352950395507508256809),(716,9408884439714182652111),(717,9408979022453518377122),(718,9335097462319832473764),(721,1108012515215138985),(722,42374132388109497791028127430919815206),(723,734136222519754823),(726,563017030878896181),(728,9408965501208134951014),(737,954862636805177428),(751,9445872500154570506385),(758,1148557007630540963),(770,68725852823612),(778,1148553160883421371),(779,68723839295520),(781,4058752127208774164559),(786,56631627472937),(788,9482766002593493065876),(792,140204712960181),(794,1153060608667254972),(796,46733271146546),(805,1010257604160216834162903597102),(809,1153061708313116862),(810,125908511531215),(814,1139536612759666850),(823,3186692),(824,117660697731246),(825,3219460),(826,3252228),(827,8560329703775375245351),(828,1751958533056086060),(829,3317764),(830,3350532),(831,1139531664957227170),(832,21991306371076),(833,3252489),(834,3318025),(835,32947139744651717431099436),(836,963876435008479273),(837,140204712829133),(838,869298643609600052),(839,26374217749),(840,1148544912331382946),(841,3350799),(842,574474001885821943895133003829),(843,98532140240017992436006953),(844,15503909077),(846,1031445275444158597),(847,3318043),(848,3350811),(849,3318049),(851,3252517),(855,562985690569449504),(856,1769972931565568044),(858,1783483730447679532),(859,1769972933713313868),(860,1819512527466643500),(861,1842030525603495980),(864,141295700901952),(865,27381055559),(867,68726255427661),(872,1153045214162182304),(874,1044943978355630216),(877,3837377684775725506565),(878,9408974512256620175567),(879,3219781),(880,3252549),(881,8560329700476840444040),(882,30225949706237499448532996),(883,8707894630472018731177),(884,69825297129510),(886,3252551),(887,3318087),(889,1806001730732277836),(890,1824016129241759820),(891,1783483732595425356),(892,222657145110611),(893,218259098599507),(894,219908701585491),(895,9408979010358152175778),(898,4095636594410358423596),(899,3318097),(900,14905446628855839596585),(901,14647264289761727758386),(902,68725651152941),(903,224306412552275),(904,224307217989731),(905,216060880781411),(906,1148557009711014095),(907,314474552821478172112336691253),(908,103912372183072),(909,1153060609606852828),(910,56629211316271),(913,1148557009576493229),(914,3318111),(915,7859141737249454276770),(916,1148557007630278818),(917,35738288988177),(918,80273342496875),(919,756685010740740136),(920,1026900988382969956),(922,954843394345042004),(923,140204712566957),(924,9408979022453115945148),(925,3557031941),(926,1010196854899893411803036221484),(927,864771401797632064),(929,571992890025566240),(930,1134987379439861884),(933,1143994578694602878),(934,117657543164036),(935,1035908187637710950),(937,9334899274795613192337),(939,77380587498746593379098772),(941,1008886589873487968),(946,62871226962398830050476096),(947,554003234286264358),(950,76473118393303624419164336),(952,563007134804648013),(953,572017632728326185),(954,37480611406061045989883948),(958,126459138875433),(960,55528894308372),(962,9335065933273479381197),(964,15053020599040051159118),(966,454892702778163205),(969,9335151500565344010402),(970,68726725288027),(971,563003284902903825),(972,54980682227716),(985,2398355985748044619813),(989,139102516682914),(996,468430992672546863),(999,32040260754857527144202260),(1006,123709488275664),(1009,4026966036),(1010,127008962420909),(1011,1148541614937571473),(1013,1153060608667197628),(1014,9445881518899099697314),(1015,1148557009174118615),(1016,9002979499002228670612),(1017,9002857885867424759941),(1023,292768064666509353),(1036,1044961022799421613),(1041,110621361542676137166618694),(1045,1148557008704159797),(1049,468412297619251205),(1051,1148557008301646014),(1053,4686036000755103023157),(1054,69827377741886),(1055,563009333223923780),(1056,38387490413869084560539692),(1057,5704745013),(1058,77380661366789332052598982),(1060,309514329667076999896604573728),(1061,1148539965267435730),(1062,69827377725500),(1063,1067410293204492356),(1065,14942434715138039472204),(1066,118211795656837),(1067,1067469668241670228),(1068,1134995625105686592),(1069,106115691282594),(1070,495453140528439366),(1071,140204712829121),(1072,9408695258289840373905),(1073,3911142141423495266380),(1074,14610393321811267543116),(1075,9445881510652762488994),(1076,140754468692149),(1077,140204712828992),(1078,1139544861513105604),(1079,572024229395554366),(1081,69827377872990),(1082,3557064724),(1083,134155922612429),(1084,69827377872958),(1085,77380661434362020106969276),(1086,52232909922372),(1087,122060287959175),(1088,69827176415297),(1089,14352044306644888666156),(1090,1040449722765156487),(1091,1035953273654026336),(1092,1112492474403037332),(1093,1134986279256858657),(1095,105015239254048),(1096,1153060608197492924),(1097,32039854985043497118449708),(1098,1098981675520925843),(1099,968383332164452484),(1100,123709488275637),(1101,62871226962398830050443328),(1102,4612172464368527310884),(1105,139102718173331),(1106,122602056712224),(1107,1153060607593390268),(1108,140754468577468),(1109,140753461649553),(1110,69823350833184),(1111,53332421550148),(1112,495453140528439343),(1113,69219120699700039325655188),(1114,468430992873914404),(1115,69825498669118),(1118,46733808001044),(1119,118761551667348),(1120,70125667413847194112098324),(1121,69823350849574),(1122,414377898989232148),(1123,38388006936220543641698364),(1124,33551602663466231273193518),(1125,1144034165945630846),(1126,9445881522749001547998),(1127,477431043759636484),(1128,477413449425846276),(1129,4026966052),(1130,9002970490152766119957),(1131,1004420928631717972),(1132,70126220825214540153864254),(1133,16980336855),(1134,1139538264443338957),(1135,4161183782),(1136,609131486396694058987760140338),(1138,69827377856604),(1139,69823350874150),(1140,1153052362061512877),(1143,1148555905367113890),(1144,1153027619828400290),(1146,130300517498972),(1147,67626139820052),(1148,1153027620231151800),(1149,9445602263833211363488),(1150,139104999973045),(1151,140202632241312),(1152,74357940935341591244529842),(1153,563000535318700052),(1154,436895898266763281),(1156,81919790981188),(1157,5704687652),(1158,69827377619015),(1159,563000536660975669),(1160,58035080926042198874169384),(1161,495453140528119846),(1162,563009333223923732),(1163,106115355779234),(1164,10804690952),(1166,103915996954786),(1167,68725651431484),(1168,563000536661000252),(1169,959356339216719933),(1171,140202833797283),(1172,46732801359908),(1173,3911092595229719101444),(1174,69825297104934),(1175,4094124070),(1176,140204712845502),(1177,57181517258799),(1178,9408965512754617868478),(1179,1148553160883396798),(1182,9445881522747994710178),(1183,1098981675520778292),(1184,35738289143829),(1185,1139538264174731440),(1186,990909028627644563),(1187,7674638263316085088398),(1188,9372080965826292457557),(1190,604181237950603217833564741682),(1191,35738154770449),(1192,1148541614937571541),(1193,378344154771750920),(1195,999887088206897294),(1196,4649056940368151035980),(1197,31435797989182994966487072),(1198,16912310364),(1199,9002984003701568995476),(1200,563017027993190445),(1201,1153052362061488304),(1202,936844940499099784),(1203,1013428126947508360),(1204,17114456257),(1205,127008694296791),(1206,1148553160010948798),(1207,495453140528439334),(1208,74357129228999522687541286),(1209,1153045214430666912),(1210,382843355748802580),(1211,9445872500154570481824),(1212,9445602263833815302304),(1213,1153045214095073440),(1214,9445881518900643741918),(1215,563017030409134125),(1217,846777897163235461),(1219,1022420481855627428),(1220,15101239489),(1221,127558852305022),(1222,8560329703775375245478),(1223,1139534415615606868),(1224,1153027620096901265),(1225,9335178530961013309619),(1226,123709823836305),(1227,1071978770998018193),(1228,1098979476296196160),(1230,140202431144134),(1231,1139534415213011092),(1232,127008694264004),(1233,1040455223477338247),(1234,77380661402821425928437922),(1235,8449622213886928781460),(1237,626471413061253009550160543838),(1238,37480611392548597437677612),(1239,137997098778716),(1241,495453140528414761),(1242,563009333559468052),(1246,1148517422460141730),(1247,74357498236005667501834374),(1248,70126110225840185393381574),(1249,85233771711774290562662458),(1250,563017029335531597),(1252,14429888659),(1253,972894630655205523),(1254,468430989316923428),(1255,9445881521099197178046),(1256,8523395679932774629508),(1257,490942942623146004),(1258,8302016736099391078502),(1259,7674638263316085088392),(1260,140204712845487),(1261,722988418703555085364703068164),(1262,76473561092631299206955168),(1263,14610384306913283522592),(1264,572010485097603104),(1265,572024229395554336),(1266,1153061709319692478),(1267,9445881522747390746814),(1268,68726725025851),(1269,8781650092566125265031),(1270,990910679573176467),(1271,3837386693622905561120),(1272,140204712845505),(1273,1139531666433941652),(1274,8117553797861740028052),(1276,9408902454662783434928),(1277,10805051408),(1278,35738154803217),(1279,50583239688245),(1280,468430992672604201),(1282,9003002018649834406069),(1283,238718270792957957),(1284,1135033565236396137),(1285,1139529467276443853),(1286,4021840609817492029444),(1287,1148545463832289456),(1288,8523227183),(1289,1026879545892315177),(1290,1108003719121461331),(1291,8781713155606768705717),(1292,936845490254913669),(1293,106113610686599),(1294,14315123789751604518916),(1295,9445881489759759892640),(1296,815243901531111464),(1297,864790092891242603),(1298,58337681405932864185581713),(1299,4501446957881608413234),(1300,53330676514864),(1301,1139540463198052540),(1302,135254830145749),(1303,563003285440167968),(1304,16912310332),(1305,32038895677780574549164076),(1306,1153051262079860905),(1307,563000535318634528),(1308,1153045214564901024),(1309,8389484636),(1310,38085074315869460290191404),(1311,120960709206197),(1312,52232909922324),(1313,981897982155816976),(1314,468429893160902701),(1315,68726054076475),(1317,46734747664437),(1319,9408965508355497582782),(1320,69827176046639),(1321,50583239688225),(1322,140752589611201),(1323,140752589643984),(1324,1148541614467727558),(1325,15101255873),(1326,140200686092464),(1327,9003002018649834406021),(1328,1153061707239112879),(1329,1153045214564942039),(1330,120960776315013),(1332,9999482888),(1333,1153045214564819104),(1334,7084396500551491420308),(1335,4575283472122610548780),(1336,9335065933273747423377),(1337,135255434215631),(1338,1148545463832297679),(1339,1153061709118496990),(1340,1148556459484610662),(1341,53881573187643),(1342,1148541612991152304),(1343,32040076422538524443115540),(1344,68725584339012),(1345,1071984270166999255),(1346,3911115112128344326160),(1347,1153061707440578750),(1348,1031443076219551892),(1349,9445881507354093674656),(1350,70126147096801536703266948),(1351,1153060608667254977),(1352,8449478083853298245780),(1353,140203236532443),(1354,1153061708313141438),(1355,1153061706232332450),(1356,1148557008100319422),(1357,140202632470741),(1358,1004420927289540672),(1359,1139542110049312935),(1360,46731995906053),(1362,4685941425713019625513),(1364,123709958095064),(1365,68723839180817),(1366,8560253137630484283492),(1367,127008492937429),(1368,626468994877572400713565511733),(1369,9002984002601856114836),(1370,68725651284027),(1371,69827176546369),(1373,69827377741889),(1374,9445881507353825247377),(1375,68725181521973),(1376,1139538264443338916),(1377,450406697484320772),(1378,9445872500154771898583),(1379,631425288912419899384035377314),(1380,1135029716073300092),(1381,1098996520874180756),(1382,12818202662),(1383,9408884439712974512304),(1384,486445941273698372),(1385,184724061036560),(1386,139102651064525),(1387,1044953874698895496),(1388,118761685901447),(1389,4575283473772683313201),(1390,1108007568553951367),(1391,15101255815),(1392,557140121105163047491534602400),(1393,8523702366),(1394,1153061707440644256),(1395,1153045214564941984),(1396,56631627399206),(1397,9335115478366401601705),(1398,8523595835),(1399,69825297129531),(1400,53329065574417),(1401,77380661308244735987212496),(1402,1098999269854716051),(1403,1130538761300140230),(1404,9445804952206936891567),(1405,436900847076155474),(1406,69823350931504),(1407,1153061706366836926),(1408,1071984270166909094),(1410,1013431976446263501),(1411,68723839246372),(1412,923334691372802184),(1413,32040334541828323820224516),(1414,139103657287785),(1415,9335151498367663227076),(1416,38387305887874955239481388),(1417,1153061709118496993),(1419,69827377405997),(1420,1044958823105200264),(1422,140204712960220),(1423,127008962781399),(1424,9335178535360133562461),(1425,15089914069593136472110),(1426,4612176961917619044372),(1428,1148517422661386385),(1429,309521885969980943390615183410),(1430,7859069662060277170216),(1431,224855832395784),(1432,459392453443903492),(1433,1148545463832068262),(1434,3984965149814423953453),(1435,9003051565393433100421),(1438,563003285440069692),(1439,53332488618049),(1440,563000534513369133),(1441,139102651064468),(1442,1008926177124515936),(1443,53332622835729),(1444,69827377635407),(1445,127008962699430),(1446,1153052362330144817),(1447,140203236565207),(1448,1153060608801571021),(1449,77078097870495646521802942),(1450,58830784634918),(1451,14905446628855973748768),(1452,69825901010991),(1455,140203236532439),(1456,17114652887),(1457,4685950429615417294852),(1458,1648378493358686257),(1459,1153060608667295932),(1461,46733808074805),(1462,563003285440184340),(1463,1099008066820260036),(1464,454899300049461268),(1465,140203236565158),(1466,56629010014249),(1467,56628070391816),(1468,1044958823105216708),(1469,8781695140107338227888),(1471,32947139744644019507281964),(1474,53330676531248),(1475,139103590686896),(1476,1139536614571647164),(1477,3910970981544957935637),(1478,49483661074436),(1479,140203236311206),(1480,68723436593188),(1481,4161232934),(1482,572024229798355023),(1483,292763115857453076),(1484,891803995416363143),(1485,69825297096763),(1486,140203236565190),(1487,139103590449315),(1488,1139536064882180192),(1489,139103590449316),(1490,46732801286149),(1491,68726725247027),(1492,53330676531245),(1493,141304223498304),(1494,139103590645953),(1495,1153061709118496958),(1496,110016861721360227189096492),(1497,495453140528185385),(1498,141304223744096),(1499,95118494408840),(1500,1153061708849963198),(1501,262473514868597264271750602830),(1502,1108005919286509766),(1503,1099008066954502340),(1504,747666814557536356),(1505,77380661294670157846200361),(1506,9408870925062982385760),(1507,8301904129064598519968),(1508,127008291610822),(1509,1436703261813415940),(1510,1819512527936544812),(1511,9408974510600371904551),(1512,68726724984883),(1513,1135026966690889852),(1514,1035947774888738918),(1515,1013416031178530978),(1516,1148539963723554978),(1517,125907236135081),(1518,981897982156013608),(1519,140754602934447),(1520,562985691710447648),(1521,140200551743650),(1522,563009333223759925),(1523,67623992074276),(1524,14905446628856040955950),(1525,563000534983155748),(1526,37782953708079374922121269),(1528,8043753302521682133125),(1529,972886384317898888),(1530,1139532215585603648),(1531,1148555359436914881),(1534,9408979012007419617442),(1535,8449478080004202184840),(1536,27448221717),(1537,292763115857379348),(1539,9445881521099734106327),(1540,141302344679488),(1541,572024227247915055),(1542,77380587539282839457087657),(1543,10773348945741916471300),(1544,76471679389625042964070560),(1545,563003285440168001),(1546,563003286044188737),(1547,65894242622850078675615876),(1548,9076843046387410395302),(1549,574473397090852727759310225545),(1550,4686035980413802225696),(1551,9261310487120478986302),(1552,495453140528414767),(1553,123709890871443),(1554,139100905013300),(1555,15369609380),(1556,123709823819969),(1557,3136216737647807332357),(1558,1112516666678870180),(1559,309517049787042102961060036652),(1560,1044949475913162761),(1562,9445764413760828973225),(1563,37480611406061045989883941),(1564,37480611406062145702838309),(1567,140752992198832),(1568,572024229798092847),(1569,15503843494),(1570,563017030140936269),(1571,9408979015856448610466),(1572,2535563673971069091792501285961772),(1574,1153060608197550268),(1577,1044961022799421573),(1578,139103724937380),(1579,1076487319165960318),(1580,490942942623146017),(1581,35737282355232),(1583,1139544861982810300),(1584,436900846203306001),(1585,35736879530001),(1586,3911002511140865818628),(1587,1153060609606852813),(1589,262470492037476325645896499244),(1590,9445872502354197463202),(1591,562979093835259945),(1593,1153049061848645807),(1595,131398552559657),(1596,1783483729977917484),(1597,126459139391593),(1598,1144040764491153513),(1600,12684009508),(1601,633902378470212595669413666848),(1602,126459139350633),(1603,124809201172684),(1604,1153060608063275196),(1606,9335047913926496157736),(1607,1153060608667197633),(1608,139103053307988),(1610,1157564203729944616),(1611,571992889958408224),(1612,486444288650321940),(1615,436884902143975441),(1617,9224371956932157210771),(1618,69822545518633),(1619,55529364168745),(1622,77380587498748243787415740),(1624,7674638260566366494760),(1626,1139516821281841314),(1627,14905541226988338266156),(1628,29139809861637),(1630,1062977069368344687),(1631,140204712960213),(1634,27447959573),(1636,932349588282925222),(1637,17114554581),(1639,14631444613),(1640,97315302416444),(1641,2515281265576933626857288125284398),(1642,262462935697579810963568525328),(1643,32038674262801896899411984),(1644,1144006668691431464),(1645,1148544913673797847),(1646,8597223128693425479721),(1647,563017030140862524),(1650,436884902009708561),(1651,1103503968993730758),(1652,3910970976596820025348),(1653,70126147029208501911461908),(1654,26642653205),(1656,135802438254779),(1658,1153060607593291949),(1660,4685968447862754230310),(1662,125358687723561),(1665,139103322169537),(1668,140203236565127),(1669,130300517253180),(1670,3837197513300155637798),(1671,32039928803546090067722260),(1673,999917878962077875),(1674,626465669888513292906875330623),(1675,15571148963),(1677,123709890871459),(1678,77380661366794280324751558),(1679,9445881514501254865094),(1680,1892515),(1681,1148540514956050595),(1682,140204712960188),(1683,15369674915),(1684,563000536660934676),(1685,8523726907),(1687,27179786261),(1689,37782843005098585406218318),(1690,6936754982421592703121),(1691,139649050722388),(1692,59927746158624),(1693,121510330744965),(1694,309517048606306348362734297092),(1695,12396648917279309037584),(1696,8560158544446459527332),(1697,9002997515050207035540),(1698,9408884439714115485872),(1699,563003285440143392),(1700,4685950410921437724716),(1703,292768063928246304),(1704,1148553159339679906),(1707,140750441873570),(1708,53327656263688),(1711,9335178535360335151292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34f2359c2a90ffd 0x350a3a8c0b3055a 0xb7c3594779880e 0x1ec17a81008ef7) (w 0x26f448e8d3480f7 0x1ee05b80d500f6 0x4062a88c230631 0x305a17ac3eb005d)) (q (w 0xc3d443eb8012 0x2a844684003900a 0xfaa3c5c33f192e 0x97425343eb801a) (w 0x117c051831684bb 0x1f8a051c42314be 0x2e2c3f1445f8552 0x289a253c25318de))) (q (q (w 0xb64441426184c2 0x17c401a84268f23 0x21a01ac60f08f6 0x11845474427858a) (w 0x19ec3548c0e88f7 0x964174829c8d53 0x180447a429d858a 0x1152174c64d0b76)) (q (w 0x115625f85fd0ede 0xa7c1628843010d 0xdf61be80868f3b 0xa0a22ac4550f6d) (w 0x11543d447a1858a 0x1e963f9808688ab 0xc4a3dcc91714b9 0x1ea23d0c3110f42)))) (q (q (q (w 0xb3429447bd94b6 0x351c1ee87b50eaa 0x1efe3de87ab0ede 0x1efc3e0c3591a1d) (w 0x11544f087b109aa 0x31ea3dfc7bd0f56 0x1ed4166865d000a 0xe043b787bf08d6)) (q (w 0x14d41f183b70716 0x163de87ab0f4e 0x37e4ab80df03a5 0x1f46588c73128e) (w 0x1dbc0848755049a 0x1f0e1f187bd0f56 0x195632a8aaf18f5 0x14d408987c30009))) (q (q (w 0x165c06f40058caa 0x1f44cb8cb1128e 0x1dbc0848755049a 0xd041f187bd0f56) (w 0x1ed423587bf01bf 0x19543d380050cce 0x1eac29a83b70226 0x1ea425e87a90f7a)) (q (w 0x2abc3df87a6800b 0x224c1d987af0a86 0x13441cd84990d0e 0xa9408980df09aa) (w 0xedc3d484bd0f62 0x213447281e10c06 0x1ef43d58455000a 0x165e22184368767))))) (q (q (q (q (w 0x44c06f8d470f81 0x33c24c85970f4e 0xd0422a87b10766 0x1eac1db87a9097a) (w 0xfd426840cf8f7a 0xa3c08980df09aa 0x165c32e87a70f5a 0xd043b787b1058e)) (q (w 0x1eac00287a9097a 0x115406787b50f7a 0x37e1418d56800b 0x33c3da8c95000a) (w 0x1cba002c2f90ede 0x110c06d8a6510fe 0x1ed464a80de819f 0x1dbc06787a708d6))) (q (q (w 0x1eac3d484bd05f2 0x33e00284610f7a 0x23ec17682391991 0x1ed40898c950cfe) (w 0x165c3d3846b058a 0x12f40028461019e 0xbe43b787a90682 0x2c02002c7bd0f56)) (q (w 0x236c5ee40cf8a86 0x325423d857301b7 0xbbc3da8afb05f2 0x1ef43d58005107a) (w 0x32d418740df88aa 0x49406d42c58626 0x1a7c068845681b7 0x2e6c0f086b91126)))) (q (q (q (w 0x11ac4728cdf188a 0x37c31f80db0f6a 0x1ef43d580050f62 0x34622a85830b02) (w 0x27142e6828b1081 0x11ac1ce8a5281bf 0x24aa145c7bd0f56 0x351a163c687051e)) (q (w 0x16043d882c70516 0x11ac47281e101be 0x126431e851919be 0x11543de87ab01a2) (w 0x37c06d87b481bf 0x24bc51940df800a 0x239466f81e111be 0x37c06d87b508d6))) (q (q (w 0x160c06886410c7a 0x1eac00282f90f62 0x1b3a068c4550f7a 0x3524157883d10a6) (w 0x37c05881ca81bf 0x57417c87b1125e 0x1b1c3018cdf019e 0x1eac23588e50ace)) (q (w 0x36c3da84550f7a 0x1ebc0dc87ad000a 0x1082068c57f01a2 0x8dc15740df89fa) (w 0x1a1c37984fd0d9a 0x3522145c1e1073a 0x27fa163c4550f62 0x78414482c70516)))))) (q (q (q (q (q (w 0x337c43c849b0932 0x11ac30188e510e6 0x1ec406880db0f6a 0x1ef43d5800505f2) (w 0x20f2068c7a908aa 0x2acc5ee40db9622 0x13dc08980950bf2 0x10c442082a5010e)) (q (w 0x21fc3d78c7b09d6 0x1bac06d8497155e 0x1ec434386b709e6 0x78414f800508aa) (w 0x3443d38443080a 0x1eb423e81228517 0xa2c1ca856517ba 0x3443d380050f52))) (q (q (w 0x1154301861f0c46 0x1c040848ad28247 0x133c5cd82050d62 0x126445b887309a2) (w 0x187c31181e10f62 0x115430187bd0f56 0x2d2424d84ce8517 0x1ef43d5828b0246)) (q (w 0x934658412388aa 0x1eac1f681090eaa 0x286c3aa428b8f7a 0x25405f872f0212) (w 0x1eac4a2828b17ba 0x3443d380050f7a 0x4243aa40bf8226 0x8e42b185b907f6)))) (q (q (q (w 0x2fc14f82b90c42 0x21cc3d7857f0a86 0x1dbc24d8b9513c6 0x48c23084550c06) (w 0x2a205fc7bd0f56 0x2a605c8af50bae 0x25428382c900e1 0x19d204ac3850226)) (q (w 0x2ac06682398092 0x286c3aa8109012a 0x101c06c80a90e5e 0x11b423280bf0dee) (w 0x1ef43d581130f62 0x3443d3812308c2 0x1041a483d0812b 0x216c066804706d2))) (q (q (w 0x1bc145872f0156 0xfb419489ed117e 0x18ec3b7809517ba 0x11843de811308aa) (w 0x1406887a70246 0x11843d4844314ca 0x10606887a70246 0x183c25b887f0145)) (q (w 0x110c56a89f317ba 0x32342f887a9080a 0x1043d3876f0f6a 0x24a2002c00501a2) (w 0x2c42e485c709f2 0x1be60e855e8083 0x2561548be70b59 0xd5c1a98cbd10b9))))) (q (q (q (q (w 0x150c50740a38676 0x2fe44c80868153 0x193a060c0c1010d 0x1fb206cc59515f2) (w 0xfbc6584123897e 0xa2e33a80490eaa 0x21a163c4bd17b9 0x31ac133425b84b6)) (q (w 0xc1418481f71806 0xd4e23284d08593 0x12142a88c230189 0xe163338cf486af) (w 0xc242d681d717cd 0x21a1d9c2a71a72 0x54c04342cf859e 0x52e0a5808682a7))) (q (q (w 0x21a137c26f010d 0x9dc043427384e6 0x9c6138808684ef 0x21a161c2c3010d) (w 0x9b4043427584ea 0x31612f80c484db 0x21a1e8c3d5010d 0x2dc04340bd817a)) (q (w 0x2ee05d8086816f 0x21a1eac5f3010d 0x17dc04343ef8bf2 0x9fe13f808687eb) (w 0x21a0a7c14f010d 0xaf4043425984b2 0x5460a88086857b 0x21a0aac155010d)))) (q (q (q (w 0x97c141415782ae 0xa0612f82808507 0x21a0acc25f02b1 0x22cc04342d385a6) (w 0x11ee12f891088af 0x21a27bc91d010d 0xafc04344f99306 0x141e4c38086857f)) (q (w 0x21a28cc9c9010d 0x1ca404345d78e6e 0x17de53680868be7 0x21a2fcca9f010d) (w 0x28fc043463d8e4e 0x190651080868c7f 0x21a32aca91010d 0x1b9c04346318c62))) (q (q (w 0x1b9e12f8a8c8d9b 0x21a380c855010d 0x30c04347279652 0x1ca643480868187) (w 0x21a01bc037010d 0x1bfc043472f91fa 0x1cde5ff80868dff 0x21a3dec9bd010d)) (q (w 0x266404347bf97ae 0x1f0e44480868f83 0x21a3e2c895010d 0xbcc04347c797fa) (w 0x1f2e629808685e7 0x21a3e6cbc7010d 0x18a40434127824e 0x1fa66a080868c53))))))) (q (q (q (q (q (q (w 0x21a3f6c9cb010d 0x97c51147f393ea 0xe601c8086901b 0x21a40cc819010d) (w 0x97c60d4847942e 0x170e2e1808690a3 0x21a270c4e1010d 0x1f9404341cf839e)) (q (w 0xade15b80868fcb 0x21a03dc07b010d 0x281404340038006 0x21e14e808690ab) (w 0x1e3212fc25f06ad 0x24a214ec323117a 0x64191c41f0b96 0x5d414143578036))) (q (q (w 0x21a43468a7c90d3 0x1dfc1af82430382 0x5d414284ab0bfa 0xd7e2778b368383) (w 0x287a346c66908e9 0x19a40e748718492 0x224a0e7c11b0d1a 0xf0c52088070d8e)) (q (w 0x191441e8c350402 0xc4416b885b11be 0x1e0c405866b0492 0x2c408d86030fea) (w 0x210c15682a5053e 0x19a63fa81cf101e 0x19a4408866310e1 0x1fd408d8843053e)))) (q (q (q (w 0x20f41e188628cd3 0x1f32346c6030c8a 0x46c3c1866904fe 0x46c3c187cc8cd3) (w 0x17842a180428f9b 0x20240438cf10afe 0x125c344891710e6 0x1f343358ae70622)) (q (w 0x1ea408d8783084e 0x73c40784610cd2 0xa0c6ab404385ae 0x10c33487830cd6) (w 0x1314233846f0d1a 0x1fd40e7880f1016 0x1c8405786748087 0xdd41ce849d0842))) (q (q (w 0xabc27a8a468f9b 0x19d460086cb0e7a 0x1004520816f015e 0xbe426287cd0d1a) (w 0x188c47281e11016 0x191441e83c30086 0x73c40786030fea 0x237c3a882408f9b)) (q (w 0x191441e83c30f9a 0x188c33487a91016 0x73c40786030086 0xa0c18742418fea) (w 0xb5c6a4866b0f9b 0x19a408d880b0482 0x188c47281e1053e 0x73c40786030086))))) (q (q (q (q (w 0x202c17c8a328087 0x1e0c14387b88483 0x21c614f80431022 0x1ea40af81e10482) (w 0x4ec33a42418cd2 0x203c120875110ea 0x57c35a87f5039e 0x78440586690f52)) (q (w 0x1b3c157424190e2 0x9f42e5841d1a5e 0xbe40f0824111be 0x16c2120c8710fea) (w 0x2e9c300827d02c6 0x73c40782410c3e 0x10c40886690f52 0x90423081e88483))) (q (q (w 0x1ee20f4c0431022 0x46c3c184b311fe 0x90621380431022 0x181c52384150c45) (w 0x329c33e8ce90e22 0x2dd43f180b318de 0x7a4120825311be 0x1fd40e7880f1016)) (q (w 0x20220f4c6690f52 0x1f3220ac4cb0d12 0x7a416b82410f3a 0x19a402188110cc6) (w 0x9aa021c7f50236 0x19c20f4c0b31856 0x46c189831505da 0x1272120c2490cd6)))) (q (q (q (w 0x9e435c84490e4a 0xe3459583e7054a 0x80424b83c314d6 0x7543018879107a) (w 0x204423a885b101e 0x131416b82f104fa 0x19ac02187831016 0xc56120827f04a6)) (q (w 0x21e441e85811655 0x12cc5ec438d8c06 0x9f4598838d1022 0x8c12987831016) (w 0x7cc14f87e311a6 0x9fc166880f0ce2 0x19ac18a83110482 0x29821c6c7a90492))) (q (q (w 0x234223ac66b0966 0x204458b85b185c6 0x19c40f9838d08ea 0x234c3f1880f0046) (w 0xc54188829f059a 0x9fc124866b1016 0x46e08d87a90482 0x281a0f9cca511a1)) (q (w 0xb8c0f94241815a 0x7ce09d813711be 0x9d218ac4450dc5 0x1b321c6c259057a) (w 0xa8c261447584fe 0x129423c87e68987 0x19a61fb87dc894b 0x1a2633582491469)))))) (q (q (q (q (q (w 0x1dfc16f87bf0fa1 0x45408081908d9b 0x2b8401746e395be 0x14640c8873508f2) (w 0x4543bf844515be 0x153c41e84970fea 0x10da017c6cd07ee 0x45426f847915c2)) (q (w 0x11141fb84ad0efe 0x1e7632f8abc8d9b 0x11c23dcc22b1159 0x11c642683870c0a) (w 0x28023dfc11514d5 0x2cd23e6c27d0b92 0x235c0d147dd83b6 0x19323f3c8030efe))) (q (q (w 0x21c62fe8613096a 0x2e12441c4d90cb9 0x1fdc336857f169a 0x1f4416f802f156e) (w 0x186431d854b08ea 0x10943fb44758c06 0xbc55b89e90556 0xbe47286030c42)) (q (w 0xac13780a50e69 0x1cdc13f86550076 0x158c01787d1056e 0x5441fa877f08ea) (w 0xf2426186c2814b 0x21e41df87f70b06 0x14ec55286cd107a 0xade16f87f50ffa)))) (q (q (q (w 0xf0c15582a30451 0x13bc41e8879118e 0x1fec2ff87fd0a7e 0x147c36687f68453) (w 0x1e9c15b877b0452 0x1cd2114c2df0fea 0xff4125888500ae 0x284418381070eba)) (q (w 0x180c4b087fb0e0a 0x1fd428c87f7022a 0xf0c23882a31076 0x20f40ba809310f2) (w 0x265202bc7fd05be 0x15c114442588c2 0xc1414f80a480af 0x1fdc3d3810b0ab6))) (q (q (w 0xb7c3fa86cd056e 0x159401740a580ae 0x126415582a91082 0x21e441e830517c2) (w 0x8a43fb87f90216 0xb7c02b86cd014a 0xe6437b402f8fea 0x15e05680c70cea)) (q (w 0x72a052c40b014d 0x180c2358421073a 0x24544e981ca8453 0xade0b187cc8397) (w 0xe7622284ad086d 0xe741a083f70dc5 0x15bc5b7439d8eee 0xf7400e44718656))))) (q (q (q (q (w 0x56200ec22f00ea 0xaa40be407583d6 0x16b41d0856882fb 0x239a0f5c2a90c46) (w 0x278c449447582c6 0xb6e43182da8ad3 0x15362a681510a1d 0x19561ba8a0d049d)) (q (w 0x1b362a48ccf06e1 0x199c16282cb12f1 0xaa45b3880e858b 0x106459e42cb853e) (w 0x106623589030552 0x1b8e100820511bd 0x1b5e0df86d705cd 0xbc408986710621))) (q (q (w 0x1cde12486718cc2 0x140443a840f1169 0x94c27585371252 0x165439b87d2881f) (w 0x19c62ca86708e6f 0x16f43af83d9168d 0x125c3e6c54f1156 0x46c40282f10ca6)) (q (w 0x19840ba82490e6e 0x47418947378fa6 0x1524001411d8506 0x119402b4003898a) (w 0xb3457883db101e 0x1ea4405811d0ebe 0x13440018283061a 0x1984329849709a6)))) (q (q (q (w 0xc08287a08007 0xe33085bd05e2 0xc40286611529 0x2d1c3af400385e2) (w 0x15e24b83d907f6 0x15c40283f1095d 0x15e33082f10ca6 0x4763d487830829)) (q (w 0x19c408e80570005 0xe3e98737023a 0x201202bc17d0fa5 0x2144544411d8906) (w 0xae197805b0056 0x11c402a8ad70019 0x179c20386e70636 0x349c211869d15ea))) (q (q (w 0x5f62a4832f0bea 0x1b9c18d83e3085d 0xcbc693840907d6 0xf8c0ff42838a92) (w 0x42446041ff801a 0x1d6c1b383fb0026 0x2a2405580b90632 0x12142308d270506)) (q (w 0x5f4247847d03fe 0x1b32141c32f0a92 0x5f423e82830056 0xe22015c549065e) (w 0x179c1f581ff0f96 0x30445f8a890ef2 0x1fb42a485f51a4e 0x1d7a015c32f0056)))))))) (q (q (q (q (q (q (q (w 0x110c26a817d8212 0xa0e06087f283ff 0xc4e19781091486 0x2ac3d48af10ebd) (w 0x7fc23084070462 0xac22183d907f6 0x117403a850a882b 0x17d420a8ccf190e)) (q (w 0xf8c1f68549065e 0x4418d837c80eb 0xf8c1f68ccf001a 0x7fc23080750506) (w 0xf64015832f1a4e 0x564060407587f6 0x135423082310066 0x118409582308067))) (q (q (w 0x1d40a8813511ca 0x229421941598ac6 0x321c2f0875f0212 0x15242fa81590a16) (w 0xfb41fd83d90886 0x566015832f07c6 0x33ac5f580ab0795 0xcbc2a480030552)) (q (w 0x54409a802b0886 0x10440ac8d3700ea 0xa0418984d282b3 0x1934178849708b2) (w 0x4243b541ff8c9e 0x1f32141c8e509aa 0x125c21943138992 0xdf418984d286fb)))) (q (q (q (w 0x16ac0d781ff0506 0x321c2b185af0b42 0x30b422e850f0bc2 0xfec1ec854902b2) (w 0x1d41b283e307da 0x5660158443065e 0x2e8c2a68ab10a15 0x152419785f50ada)) (q (w 0xf6426a8461101e 0xfec0ac817d00ea 0xfaa03ac02b0886 0x20120acc409080e) (w 0x56403a817d8886 0xac22383ed07c6 0x2ee42cf893480eb 0x185404281d283ff))) (q (q (w 0x2162c984c107ae 0xa0e2b881550a1d 0x5f6015844702f9 0x58c42081d91a19) (w 0x2ac43a80c08627 0x4d41db81590462 0x15242798aad1192 0xd9601584431016)) (q (w 0xb941b2853b0625 0xc4e5768873107a 0xcc2ee8a7302b1 0x13cc4048aad09de) (w 0x15c42b7817d0a92 0x1a5a019c02b0886 0x132437680330a76 0xc4c263849b10ca))))) (q (q (q (q (w 0x11842368465070e 0x202c40787a911ca 0x158c0be802b0886 0x7b2019c56d0ade) (w 0x180c1298b17089e 0x7b6472846508da 0x3a2189c0c108ad 0xd921bec8650992)) (q (w 0xdf406d887305ee 0xa7c1898b1703da 0x11842368465070e 0x110c405880f11ca) (w 0x15bc2b1817d0056 0x15a019c0330ada 0x234206dc80f15d6 0x28ec056880916b2))) (q (q (w 0x118406d8b171722 0x21d4055823104ca 0xac221854d04a6 0x142c2f38bbf00ea) (w 0xcc28781350bea 0x148206dc549065e 0x14ec0b1818b1862 0x36c0bec7a91012)) (q (w 0x2efc28784e9026a 0xcbc2fa80330a16 0x1d401584430a92 0x13a409a817c8067) (w 0x17d42858bbf0a1e 0x110c03a8549065e 0x176c04640758056 0x89402588d0811b)))) (q (q (q (w 0x4d40c4818b1266 0x164c260808d08ba 0x58c29d8ccb04f2 0x15bc3d485491012) (w 0x15c45f1856313d2 0x202c65f880f00ea 0x110c01988110006 0x9e206dcd270056)) (q (w 0x29d42fd858d126e 0x15c45f180db09de 0x349c40880750ade 0xcc01584430a92) (w 0x4d4583815080eb 0x164c260808c81b7 0x143c2f081ff04f2 0x36c6168c2708ba))) (q (q (w 0xc65f880f17c6 0x110c2a48d271022 0x1d45ed80330056 0x342c287402b865e) (w 0x36e5ef87bc80eb 0xc120becd590025 0x197c543406f80de 0x7fe33487a883db)) (q (w 0x9d2118c0050f45 0x9d20a9c2cf02a6 0xb643d1426582aa 0xc4e51687a885ef) (w 0xe640de83db045d 0xc4c24b835309a6 0xecc17b86790d7a 0x42c2ad830903ee)))))) (q (q (q (q (q (w 0x11542fe87a30552 0x7fc3d587b10f6e 0xcfc2b442f78f52 0xc24236846503b6) (w 0x21342d6810b1816 0xd4a0edc6030552 0x76c11843138932 0x1ec40ff87ab05ee)) (q (w 0x8c6371864483ff 0x18fa163c4b7058d 0x165a17bc7a9091e 0x1dbc17b82c703ce) (w 0x18fa17bc1ff0f52 0x7fc3d482f708fa 0x7fc24887b483ff 0xb1c43f8b2c85ef))) (q (q (w 0x282c17b89f314be 0x7fc3da85f10886 0x20f20ffc7a9080a 0x298a163c63b19b2) (w 0xb1c3da42f7895a 0xa7c31c82d2858f 0xcbe32189ab0b8a 0x210416f8d4f1709)) (q (w 0x42c4f08399065e 0xb1c577856d0bde 0xbda1b2c1ff0f4e 0xd943d582f78cca) (w 0x1e8a163c7a9058e 0x1e9c16380d181a2 0x30543da42c783fe 0x11543d187b7163a)))) (q (q (q (w 0xd960ff87a7058e 0x1edc32f84ab14c5 0x1ea41b287ab058e 0x29630980a4858f) (w 0xd960ff8c150f4d 0x2f721ccc1d711a5 0xb0404c859f18be 0x6e4109876f0af6)) (q (w 0x23742f787a91696 0xb1c3d784ef0a82 0x1eac3d183650f6a 0x1ebc00287a9163e) (w 0xd1c5e442c7858e 0x237404c8bdc86cb 0xd961b2854109de 0x17ac1ff84e116d9))) (q (q (w 0x11ec1fa8285087e 0xd943da846b000a 0xd1c58f82130f56 0x125c3b781b91696) (w 0x7fc3d385ff058e 0xf2e1dd873c86cb 0xf5e0588b25046d 0x143418f81350645)) (q (w 0xc12191c0b10a16 0x125c55443e38a4a 0x7fc3d3846b0f56 0xb1c23587ab088a) (w 0x12721f5c1ff0f4e 0xdd41cd871f1826 0x1ec45bf86b106e6 0x1e9c00287a3156a))))) (q (q (q (q (w 0x143d18c4103fe 0xfac31188e503c2 0x1ebc16384f30c06 0x11c41ef436586ca) (w 0x17642f085e30c1e 0x125c3b7856d0c6e 0xd943da85ef058e 0x1704375843087bf)) (q (w 0xfae15a86450d62 0xffe52881f50ecd 0x298a1efc29f07bd 0x336418244078cca) (w 0x1e8c20387ab0216 0xb1c24b83df000a 0xd961b287b50c76 0x79a1efc1f90a19))) (q (q (w 0xb41b68371074a 0x102c2f385d50a22 0xb63b785490666 0x1034016887f0635) (w 0x212c16384970ede 0xd943db82c7092e 0x101e58e87b4805b 0x2bc3cc44159826)) (q (w 0x1ec44ac8d0f02de 0x101a0b7c1ff0f4e 0x13cc263816f016a 0x42c0ff87a70f6e) (w 0x1eac1b284550f46 0x101e163802d088a 0x1354231846912b1 0x42c16387b1080e)))) (q (q (q (w 0x11543d184450f56 0xb40ff87a706ca 0x1edc1dd8414880f 0x11543d181ff0f4e) (w 0xb422287ab06ca 0xb63d48407058e 0x343a022c0830089 0x1d52041c421072e)) (q (w 0x87465880d707ba 0x2c420b8519115a 0xf6424d8bbb0106 0x13544f084d10f52) (w 0xb423084f30f62 0x35e0ff87a70216 0x5bc1ba8c0100fd 0xb423084d109e6))) (q (q (w 0xeec04181ff0f4e 0x11843d8810b09a2 0x7fc3d380d7005a 0x1fe0168461167e) (w 0x34206bc90904e9 0x1fe0ff87a700fe 0xb4244847917b9 0x1ea4278807f0f56)) (q (w 0x2cf2016c07f0f56 0x11ac1548be517da 0x22a406c82c080ff 0x1252068c3ed0ae6) (w 0x1ed20b7c6eb0e82 0x2c433a85f313be 0x31ec4f7828f040e 0x1ec425f80630f5e))))))) (q (q (q (q (q (q (w 0x42c01687ad0ede 0x7fc3d380050f46 0x157c0de8b84858f 0x28dc55a8853037b) (w 0x126c4f084d50d8e 0x2d8a1b2c10b09a2 0x171c28243758f62 0xdd4190839b0836)) (q (w 0x1ed416985f7026a 0x135405580b106ca 0x1edc147820709a2 0x1eb43d88461058e) (w 0x143d1810b005a 0xdd21cbc1ff0f4e 0x3d4088875507ba 0x2c416985f70062))) (q (q (w 0x134426a87b50156 0x1ec41b2828f040e 0x1e8c085802d0f5a 0x7fc3d38397000a) (w 0x1d541ed88ce86cb 0x17dc01880f50222 0xb43d880ab015e 0x11ac3da82d308d2)) (q (w 0x233a018c1ff0f4e 0x7fc3d384690f62 0x2f742b9832e86eb 0x7fc3d383b7077a) (w 0x2a140248374880f 0xf5401880cd080e 0x11a408589e10f62 0x1e9c263846b0f6a)))) (q (q (q (w 0x6f2018c7a303fe 0x1a142af41bd8dea 0xef41ed8649009e 0x3345b8829d037a) (w 0x131c57780310162 0x278401687ad0f62 0x1e9c23487a30216 0x327c591403183fe)) (q (w 0xa74164804f0abe 0x278405880cd16e2 0x874145404f8216 0x6f63d8855f170a) (w 0x3340de8cd91751 0x1a0c02785190c76 0x126c429878910ca 0x1ed446d803109a6))) (q (q (w 0x11a4085839708d6 0x1eb400287a306ca 0x1ec40ff87a7005a 0xc4269849b06b2) (w 0x11ac23487b511b6 0x42c3d889e106ca 0x7fc3d380050f46 0x22a45ee402d872e)) (q (w 0x276404786590582 0xb1c23587b511b6 0x1e9c3b7802d0f6e 0x122c17b402d83fe) (w 0x13e01687ab0063 0x190414f828504e1 0x339c689890f109a 0x64423084790252))))) (q (q (q (q (w 0x1edc2568adf022a 0x1e8c0ff87a70ede 0x1eac1fb8445000a 0x1602787b5005a) (w 0x2f740f385931089 0x197c26e848908f2 0x11141fb80050956 0x163b7802d0f56)) (q (w 0xa72016c611010d 0xb04391404f8166 0x21e2fe89d90246 0x2ce0578d2f0289) (w 0x1ea20a2c61d0841 0x12b43c24005800a 0x7fe24388a6837b 0x2b144bd89771195))) (q (q (w 0x340c408428b888a 0xb066818042853b 0xb0616084831851 0x9d2163c1f31215) (w 0x8c2164c131025a 0x1184174423185ca 0xb9458b8cb685d3 0x1c6c2848c0c86cb)) (q (w 0x4644a7875e86eb 0x19942418891053e 0x1a2c2578950872f 0x1c643e943bd8906) (w 0x29cc4044407839e 0x183c18f82790332 0x18cc65685630bb2 0x4142038a2b1912)))) (q (q (q (w 0x201c4b98447042a 0x204433285f10906 0x125c5384215877a 0xc14083875f1102) (w 0x14300829f072e 0x8541ba871b1122 0x120c1de881105be 0x8560e787d30cca)) (q (w 0x183c271847104f1 0x17bc245871b0bc2 0x1d0a1bac1150cca 0xdfc03784c314a2) (w 0x4343cb83130dea 0xc408406f8c06 0x6be0d78004821b 0x31221cbc42704d9))) (q (q (w 0x54400243bd938a 0x101e011818682a3 0x259439389d70f79 0x207401987f6882b) (w 0x106e65388128067 0x2fca0d5c1ab0009 0x2fda217c3170632 0x115625d85990bc2)) (q (w 0x2d1222bc4bf08b5 0x132c4b18acf15fe 0xbc432786130f0e 0x150c330858d0bf6) (w 0xb7416c88d088b3 0x236046817888bb 0x11ee327888f12c5 0x2d1215ac2890569)))))) (q (q (q (q (q (w 0x301a241c4bd096e 0x79a24ac60d0bfa 0xd242028ad5006a 0x19841758310806b) (w 0xd261e1870485d7 0x16d42df82350421 0x119c237868c8423 0x130608587608977)) (q (w 0x7fa263ca410939 0x183443d41ff8cca 0x11fe248847e8997 0x147a269c5ef10d9) (w 0x11143ad84e18342 0x147a282c7310e5a 0x24644bb45098b0e 0x2b541c18735089a))) (q (q (w 0x177c02f45218cca 0x141433283f712ce 0x1cc43a785090eb6 0xcec15b405f800a) (w 0xb041ce8d1500be 0x14f43a785090eb6 0x26fa02fc0050e62 0xe762a185ff068e)) (q (w 0x19a41fb81bd0671 0x17c28285090eb6 0xe743a780050e62 0xf7c269405f863a) (w 0x17c2f7856d0a92 0x12a41c9405f863a 0x249c3cf41bd8946 0x163c3bb439d91ca)))) (q (q (q (w 0x298c32f866b0e96 0x11140de839d08c2 0x292a1cec32b062e 0x6f42e783f512e2) (w 0xc7c2a4832b0a1a 0x18942d38ae887bf 0x2a041ef87310ee2 0x7e418f831d0a76)) (q (w 0xc5c690874f02c6 0xf7e00286690e6a 0x158c1d6839d0af9 0x70c02f874507be) (w 0x1418b8d210e9e 0x1e1425582108387 0x21721c0c3810cca 0xcfc16d8841121a))) (q (q (w 0x197c082874b0c06 0x2a042568a6309be 0x13fc0ef83810e8a 0x153c3448777116a) (w 0x1114262831f0e5a 0xe5439884eb07ee 0x1d3c19c83ad0756 0x348464286690e6a)) (q (w 0x339a0e1c1c3062e 0x158c28685b507a6 0xb6e26e846111ca 0x243c2b183d10a19) (w 0x19ac3bb842911ca 0x6f4493874b05b6 0x4cc19585490e8a 0x11141fb87350386))))) (q (q (q (q (w 0x7e418e8d210cd2 0x2bca0e1c3170392 0x70c3a642db8cbe 0xcae0ce851e8387) (w 0xee453780b300cd 0x4bc3f487770216 0x2ce00281df09d6 0x11ac08283b914dd)) (q (w 0x2c414f842101ea 0x153c0598b6b018a 0x2b440ef832b000a 0x321427588af116a) (w 0xc7c3968d210e9e 0xe54398831703f2 0x1d6c19c83af0756 0x1faa059c7350386))) (q (q (w 0x1ddc0858309053e 0x70c3ad821d0492 0x153c1e740c5862e 0x158c05981c9018a) (w 0xc7c18b874f0332 0x2bbc33c40c58e62 0x15ac53787330932 0xce41cd83628673)) (q (w 0x1ddc08589ef0772 0x13ac39680c50cce 0x1d3c0cc88b503be 0x1cc418b879b063e) (w 0x140e1875b0e96 0x1cc418f874f0656 0x1d6c3a680b30bda 0x348418b879b0386)))) (q (q (q (w 0x345c58640c5862e 0xc5c3cd80c50a6a 0x14d468b8c84818b 0xd8e69083168673) (w 0x1adc1a9c60506a5 0x248c184822f0d7e 0x19f21c0c10b13de 0xc4c066837f0046)) (q (w 0x19841db874b0627 0x4c2df80dd0212 0x6a4023805d06ba 0x4bc0fc872d0492) (w 0x153c0e1875b0392 0x348c21a40dd862e 0x1bc051879f0bfa 0xee41848381043a))) (q (q (w 0x3743bb810b1246 0x158c2b283290886 0xcac56881df000a 0xd8c3a784eb116a) (w 0xc7c39680c50672 0x1cc40e1875b062e 0x28e059874d080a 0x11ac59e829f01ad)) (q (w 0x4c423589ff0167 0x28c099879a818b 0x27fc1fa40dd862e 0x1cd406e846b018a) (w 0x70c3ad81f9063e 0x28c69383170146 0x17c3c140a3862e 0x12446840c58e8a))))))))) (q (q (q (q (q (q (q (q (w 0x2e140098a450512 0x6a410e824b0612 0x42c39680cd008e 0x1dfc2f88aca81bb) (w 0x372098c0ab089a 0x376275810b13de 0x11c1a085210725 0xfdc58c8ac506ce)) (q (w 0x3743ad8665088a 0x153c3a783390262 0x1cc4097812d1a42 0x1ddc06280a3173e) (w 0x5f2062c7830e8a 0x11c09880dd80ba 0x4bc09680a30352 0xb043ad87830492))) (q (q (w 0x4c63a280c50a9e 0x1d5c2b180ab1931 0x1cc46488037191e 0x1dfc33380a3173e) (w 0x3143a28131000a 0x11343c0851e806f 0x6a402380dc8263 0x4c400282490a9e)) (q (w 0x4bc0968037089a 0x1d6c0518b9f0e62 0xde3a280c50582 0x2c3a062c5f30e95) (w 0x28c2f8874d0886 0x37601b831b0e8a 0x4a098c10b0405 0x14084854f0a52)))) (q (q (q (w 0x1cb411b813d040e 0xc7405184d30e62 0xdc06e87350162 0x1cfc16681c38e8a) (w 0x2c418c80a30262 0x1d1401b80dd0e6a 0x1d14230848b0eb6 0x70c085873e8263)) (q (w 0x1cb4462829f040e 0xc7405184d30e62 0x1d1406e87350162 0x11140e4c75b0387) (w 0xe0c1c782790262 0x4c623080370712 0x1741fb817d0eb5 0xc642178367008e))) (q (q (w 0x153c39a80b10146 0xe3c06e827900be 0x1d1401b83890706 0x574473873e82fb) (w 0x168c2988c570f26 0xc6418e85ff0a56 0xe3c13c805f0a9e 0xdc1c483830e8a)) (q (w 0xdf457688d083f3 0x39c0e1c1c308d2 0x50414f84730e96 0x14dc3c6887504ce) (w 0x11143ad81f90e9e 0x1cc4396825302fa 0x2c418e80a309a6 0xe3c06e82790e6a))))) (q (q (q (q (w 0x1d1401b83890706 0x7e62a7800482fb 0x1cfa098c13102f9 0x151c0ae867f1186) (w 0xc6418e8bd50b46 0x17c12981310b9e 0xe0c1c4874504f2 0x70a02fc037071e)) (q (w 0x21d40a0878d0e5a 0x14dc12980e70162 0xc7405184d30e62 0x5f63a280dd0e6a) (w 0x17c0be82f70eb5 0xe241c1838f04f2 0x72202fc745006e 0x142a7821107ee))) (q (q (w 0x1cc428b8237027a 0x1cd418e80a309a6 0xdc1c480dd0c76 0x27540e4417d8e8a) (w 0x1184315862d02fa 0xe0c1c7827900be 0x4c43a280370712 0xc6c52c81c880bf)) (q (w 0x9e402f874b0632 0xdc1c48383071e 0x18d42ba812282fb 0x4c42e78843053e) (w 0x1d2c0be865908c2 0xe0c1c7827900be 0x1cd43a280370712 0x3c01b405f81ba)))) (q (q (q (w 0x4c606085c2806f 0x120a0bec4ab095d 0x41c26041c3895a 0x4ce099865c8393) (w 0x286a101c5591019 0x197c5454211822e 0xca61f78854862f 0x1d4a080cd1b0201)) (q (w 0x17f409142d585aa 0xcae2a98b7e8247 0x49a1aec6690ed9 0x160c45841278146) (w 0xdf62aa88c886c7 0x135a1c0c5530d0d 0x3c03d43938cb6 0x7ee0fd83fe80f7))) (q (q (w 0x208a1cec2a90961 0x180c60543ab8a6e 0x25e0898096875b 0x3da1abc0af06ad) (w 0x8f4002416582ca 0x8fe11f8004847b 0x120a5c14b0009 0x91c00242338466)) (q (w 0x9261248004848f 0x121d7c54b0009 0x9fc00243d18a8a 0x92e125800484ff) (w 0x1211ac2350009 0x144002405d80ba 0x15602a800480a3 0x120a7c14f0009)))))) (q (q (q (q (q (w 0x5ac002416982d2 0x5b60b6800482d7 0x120a6c14d0009 0x64c002405b80b6) (w 0x6560ca80048327 0x120cfc19f0009 0x6b400241a7834e 0x160d48004835b)) (q (w 0x56a0b8c17502e1 0x5d4142415b82ea 0x66456d842082eb 0x343a0d4c53706ee) (w 0x6a420b84130642 0x17fc3a784eb14f6 0x2bbc4378497087e 0x2ea450889ad0c16))) (q (q (w 0xb7c456830513c2 0x9e418d83190216 0xdc1c18389071e 0x1cb402f851f0e62) (w 0x23c206ec0dd0e6a 0x1cfc333827f0492 0x1d1428f803701ba 0x9e402f80c500be)) (q (w 0xdc1c18389071e 0x176439740c58e8a 0x12b418d8319087e 0x9e4062875b00be) (w 0xdc1c18389071e 0x28c18e84d30e8a 0x97c211405f8e8a 0x3162fa89a70882)))) (q (q (q (w 0x14c4295821302e1 0xc6418e80dd8bfe 0x78419542138a92 0x337c102825f8c3e) (w 0x20f46228aed08d6 0x180c24b81c310e6 0x337c622825e850b 0x81452d8b4508d6)) (q (w 0x21cc41e8aed0e7e 0xe241c783831576 0x25c2102c05f0c06 0xe0428589c50b9e) (w 0x126430f81e10ac6 0x13cc2358cdf172a 0x11145bc425f8c06 0xa1412f820486ef))) (q (q (w 0x13cc02f831d02c6 0xddc5a282130e9e 0xe3c05183190a92 0xac39a83830712) (w 0x1d2c2fe8020840b 0x8618d8319040a 0x8161fa81510a21 0x239414f82eb0e95)) (q (w 0x5342b18beb0427 0x17c288850b026a 0x92418e80a3040a 0x8de09a8236829b) (w 0x158c2b882130c4d 0x92408982370a1e 0x81423584190e7e 0x84e02f831d0146))))) (q (q (q (q (w 0x534230812b0855 0x144409a831b0226 0x1cd405182050bea 0x4ae2a4831d0426) (w 0x4d409580950e7d 0x17d419a85110ac6 0xe241c782130e6a 0x28c2a4820500be)) (q (w 0x216c04b4095863a 0x143c3358571012f 0xaa409a873f0a22 0x2c41338875053e) (w 0x1d6c062873504a6 0xc740108205012a 0xe2418d805f0146 0xddc3ad40218a92))) (q (q (w 0x2542a483190146 0x14ec06e874e812b 0xc6418e8021012a 0x29a44af40218a92) (w 0x2542e7843a812b 0xc640518a2f0e6a 0x10fa04ac05f0636 0x19a062c3190636)) (q (w 0x17f43a589e106b2 0xf740c28497018a 0x110c009873507b6 0xf641b5836700ba) (w 0x84398872d09aa 0xe3c1bb8b4500be 0xc640fc83830712 0x17436a40678146)))) (q (q (q (w 0xf6404a40c583f2 0x110c1b68367008e 0x424033846b0e6a 0xddc5a280c50026) (w 0xc6402f80a303f2 0x19e1c4838f0706 0x2561d785f50a21 0x2c1a062c11112c9)) (q (w 0x308206ec05f026a 0x2354135412b8dc6 0xac398414d97d6 0x17144a642138a7a) (w 0x158c313862108c2 0x17d40a681350a26 0x83e1078170829b 0x23e211bc3af0409))) (q (q (w 0x21a43a582d70cc2 0x1cb429d809d16ea 0x17c154873f053e 0x326212fc0b10fc6) (w 0x17c142c13d07ae 0x348401042eb8162 0x97c3a782eb0e62 0x1cfc3358a6284bf)) (q (w 0x1d6c0de846119d6 0x2c42b1891508d6 0x4b4287856f00be 0x97c1d780a30042) (w 0xbae19c8066837b 0x16344c583190a55 0x2daa18dc74b063a 0x2c41eb84fd028a))))))) (q (q (q (q (q (q (w 0x23941308386828b 0x19c493874b0c06 0x140427f89b50eb6 0x17c1758041028a) (w 0x6f4398825f0162 0x1343818d3e828b 0x67419289530dc2 0x134424b8aaf0e9e)) (q (w 0x3dc0b285650c3a 0x32e401584430e62 0x17c0a287350426 0xc4c19e83aa82cb) (w 0xee420786eb0e82 0x334009868f0f2e 0x1d3c023805d09d6 0xce468b8731000a))) (q (q (w 0xac0fc812d025e 0x51439a872d00ce 0x6760b2824900be 0x21a44c8829f0299) (w 0x25428885130b52 0x1cc42fa8021025a 0x1cd4202831d0146 0x424009805f028a)) (q (w 0xd9443c414d833a 0x1ad452e86e30e96 0x19d433d829f054a 0x4c126872d0fc6) (w 0x21d40a081430212 0x17c39f814d033a 0x53639f819d018e 0x233a0cec3d10635)))) (q (q (q (w 0xee4281884908da 0xd4c0ce874f09d6 0x37404a873105d6 0x5940ed874b0bfa) (w 0x1cb40a6810b0552 0x1cd402f831d0146 0x19a43ad4095828a 0x2560a28735012a)) (q (w 0x1d3206ec5fb0339 0x296c39f4095812a 0x5362fe896c828b 0xb5c0a282df0e96) (w 0x1d2c32f8ae482cb 0x1cd469786b91422 0xa8c15580bf022a 0x1cb41838305019a))) (q (q (w 0x5140b2805f012a 0x5165288cd6817f 0x4c2568d1b0399 0xc641a081f9009a) (w 0xfdc222836906e2 0x2fe05f80470146 0x163c0fc805d06e1 0x28e43a7865f0e96)) (q (w 0x41405189a1088a 0x12b4083801307fa 0x2fe52d873f017e 0xfbc05181310fe1) (w 0x59604a8735080a 0x13541dd86051091 0x2ac2b189b4837b 0x109c09682c90a26))))) (q (q (q (q (w 0x147c0ba83f50042 0x1d6c04a831d0146 0x76e0b2805f017e 0x84e3ca88e512b1) (w 0x97e4f7867513bd 0x1d3c04985ff0339 0x1cfc147810b04be 0x8dc13f873105d6)) (q (w 0xc74051872d03b6 0x1d6c0b28095024e 0x97a0cec05f017e 0x924009873f0212) (w 0x6ac0d3874f00ba 0x7e4690812d025e 0x147c175828f00ce 0x59404a81270e62))) (q (q (w 0x67402f80bf0eb6 0x4b60de84d08027 0x24fc3e0829f0216 0x67400983f50042) (w 0x25405f875b024e 0x3743a5401380be 0x4e009874c8043 0x33201ec03d0ec5)) (q (w 0xfdc18a405f9116 0x49e1f7827481bb 0x17942e880bd02a5 0x10fc1aa8438825f) (w 0x59613f830c82a7 0x67611f823503a5 0x1fd20d5c46b17c9 0x3041cb41bd895a)))) (q (q (q (w 0xc2c26d830c83b7 0x98669d8a64846f 0x3de29e82a901ed 0x2ac05885270fed) (w 0xbae16b80288593 0x15fc2e48acd149d 0xc360b18bb31402 0xc4e1a5816d0a5d)) (q (w 0x16fc2dd8c7703f1 0xc6611f81ae862b 0x309c53a89371689 0x204c40a84ef0b1a) (w 0x14d429e853b026a 0x21d218dc18d030e 0x2e4a18ec027004a 0xc961128709179a))) (q (q (w 0xcd60ae81631789 0x188219cc3a10655 0x160c43c43558b82 0x504280435985c2) (w 0x115c40a43658ace 0x221a1b3c81d0faa 0x17f400043698056 0x17f43c38d508003)) (q (w 0xdc62fe8d5086db 0x59612482f102c9 0x206c40287870be5 0xafc1d380d886ef) (w 0x18342b984cb0c5e 0x2dd440a40d987aa 0x12d44f38a7705ae 0x106a1c1c60d100a)))))) (q (q (q (q (q (w 0x2d144548c67053e 0x23c30683770706 0x2d121bbc81b100a 0x18343c388db01a2) (w 0x206c40285fd011e 0x23c5fa8b1c8707 0xda000cd250002 0x125201bc0070016)) (q (w 0x1634189438f8b1a 0x52c0d7439783f2 0x5a60b4803b03a6 0x30621d0cac908b5) (w 0x28f21d3c3d102d6 0x140ae88df0f92 0x1dac08480cd008e 0x1f8412488350a52))) (q (q (w 0x21d409a87e303f2 0x1f8443a82cd0282 0xeae01b80b109d6 0x244a1e9c40b1779) (w 0x4405f43d782c6 0x121c23b8009001a 0xffe16087d087bf 0x16fa205cc4d1581)) (q (w 0x10661d78571047e 0x106e1d781510a1d 0x2f4c0f385931a3d 0x12ac531848908f2) (w 0x173c4be4423806e 0x10ae4748ac68853 0x252217c58d1a8a 0x184c0048011001a)))) (q (q (q (w 0x17f425581ed0ca2 0xcec2bf8d1c8877 0x11062558bc307ae 0x4a0b4c169034d) (w 0x26008800d0012 0x36255858d1a39 0x241f885770b75 0x252006c00d069a)) (q (w 0x4600780070016 0x256259844701dd 0x3be154846b0259 0x4b632c83af1905) (w 0x23421a6c0d90011 0x1cec226c71d1806 0x3bc41680b10902 0x97c07c40ef84a6))) (q (q (w 0x115e540824f015e 0x48c5f1859f149d 0x81420d82830bc2 0x2e9a091c3af097e) (w 0x88c0fa827d076a 0x1cf435d82dd060e 0x351c51b84d50776 0x11ac51d8ab509a2)) (q (w 0x206c32c838283eb 0xecc22e83048447 0x69441642838552 0xe0e03e8008834b) (w 0xf9c2c982e9062d 0x4543df80a50012 0x2962fe84ab0cbe 0x3c003800b017d))))) (q (q (q (q (w 0xba6098826c817f 0x108218bc15d034d 0x2fc10643b3863a 0xed614f8a7c841b) (w 0x221f3c5e30869 0x196404788db01a2 0x72a068c5fd0c1a 0x20a20e5c2531682)) (q (w 0x2f341bd85550862 0x8743788041060e 0x6bc33e867b028e 0x19bc09a80470d4a) (w 0x1cec48580cd1806 0x94c0fc810b0162 0x20a45e640418502 0x51c10e8537060e))) (q (q (w 0x11c352867b035e 0x300c066866f026a 0x42c058873b1216 0xa0412980410a6a) (w 0x51e23581ca8083 0x2c400880d10fbe 0x34440d40418082 0x4402087d5157e)) (q (w 0x77c27e86e48083 0x7a4135897508de 0x2c4154890f073a 0x6461fb819083d3) (w 0x13921bdc08f07bd 0x12ac1fb865f022a 0xdec211445b888a 0x108e255865f14c6)))) (q (q (q (w 0x2002020c45b0081 0x42c39d80d10506 0x3463e887fd0022 0xa0e1c8832b0739) (w 0x34602080d10fed 0xc1416b84890875 0xdec40082a90cbe 0x197c16d8ae5020a)) (q (w 0x1f44068844507ee 0x1bbc32540418082 0x27bc1dc8be91646 0x27bc3e740d189d6) (w 0x203c096880701a2 0x202c08580b103a2 0x34631d88051012 0xaa44078d25100d))) (q (q (w 0x202429b8843053e 0x9e2068c04101a2 0x22a42ba8a57152e 0x203c421829f0596) (w 0x441fb865f03d2 0x1043e9804101a2 0x9e2020c0410fea 0x28404f806900fa)) (q (w 0x104c0cc40698232 0x115c4ac407d95b6 0xeec05a8a370106 0x52c18c40a1830a) (w 0x17ac0a9820481a3 0x2120ccc3af0bd2 0x179c00480859032 0x10f421f899d06b6)))))))) (q (q (q (q (q (q (w 0x1464199889700ce 0x5446138ac90246 0x17cc41281f900cf 0x74601b85fd0c76) (w 0xb645e68065038d 0x81a032c33713fa 0x100403e81a9082e 0x334c16c8a7b170a)) (q (w 0xde01b85f280fb 0x42c1dc89ef00f9 0x1f7466a407d89d6 0x196184833700ca) (w 0x42c4f783b900fa 0xdc416883109d6 0x105201bc63b03a2 0x7240d4c3fb00ba))) (q (q (w 0x9432a41d1820a 0xeec4ac80831502 0x304c0c28d47146e 0x257431d810b03d3) (w 0xe2102c61908d6 0x225c0f3814f00da 0x16c009406d86d6 0x1464036820780aa)) (q (w 0x97c18f878f03f2 0xeec4ac84491502 0x304c0c2828f07b2 0x257410286c70216) (w 0x18ec01b861908d6 0x179c0428b44806f 0x10dc1ad843f133a 0x48c1998519112e)))) (q (q (q (w 0x17f40a88c27097e 0x8ba036c1f90f0e 0x34bc35e80cd0472 0x1f7435c86b50cf2) (w 0x216182830905b2 0x19d400d80191169 0x1ae435a8d2f019a 0x27bc04282ab0546)) (q (w 0x1b440981d109d6 0x1e1c40a85f31036 0xde0208037102e 0x48c0cc831f0165) (w 0x2ce2fe815107ea 0x159c3678a47055d 0x84c33d892b00f2 0x1b1c0c283b912b2))) (q (q (w 0x666235828f09d6 0x41408481a90eb1 0x2a7405987d70332 0x1f643ea85f30fbe) (w 0x18ec01b87db0eee 0x27bc04240378082 0x4b4403807d09d6 0x1f6085880b101e)) (q (w 0x1f423580a11825 0x202440588050216 0x10431d80370fa6 0xdbc23c8128806f) (w 0xfe402e81cd023e 0x35a03ec445017e 0x143c286831f0bd2 0x2862b1808587ea))))) (q (q (q (q (w 0x23a205fc45b006d 0x295c3de80090b26 0x1e0c2598bdf0f7e 0x2fc32f83f703f2) (w 0x282201bc041006e 0x17f429a863b00ce 0x12fc059806c80cf 0x42c23581e880db)) (q (w 0x18ec03688871042 0x84c27d8a8080db 0x134460983bb12b2 0x221c414810b08d6) (w 0x1b427985370d8e 0xdc2f9863b00ce 0x2c00940678082 0x19c003c00f000e))) (q (q (w 0x18ec54e80b28017 0x247c5b6400f800e 0x3c1d4406788d6 0x17cc00587d50fbe) (w 0x116c00380370082 0x248418f80748017 0x1b629b8806801f 0x202203ac8090c62)) (q (w 0x42c0fa406d80da 0x203c03684f3100a 0x2c01b804100ea 0x36a036c00b0fa6) (w 0x54420c8c2702fa 0x14dc40383f70cbe 0x1c005806d1012 0x27aa005c041006e)))) (q (q (q (w 0x26741ad80090b26 0xccc0518897087a 0xde0a88123184e 0x13ac1dc89ef00c9) (w 0x1b0c0e340658216 0x19415582a30986 0x1fe427589ef0772 0x18ec46b8519006e)) (q (w 0x1f4408587fd0efe 0x1dfc2f988010ff6 0xda032c00b0082 0x1dfc31d88d70a32) (w 0x19429b87f90082 0x2c3fb800b0ff6 0x2e00587f508b6 0x28201bc4b50011))) (q (q (w 0xdc40054041853e 0x2c17c80030022 0x19633081648023 0x192036c4b90011) (w 0x2c0088065884e 0x4607486b48017 0xe3a03ac6590929 0x28631d87df0d82)) (q (w 0x18ec03a8ac900c5 0x1d655f800b0b1a 0x1f5405881470141 0x1b203ac00b00ea) (w 0x23345a8882b0686 0x16342fd880f0cb2 0x2012036c00b07a2 0x1d403682a901fa)))))) (q (q (q (q (w 0x193a036c0750fa6 0xfdc21788e917c6 0x1b432f858d0bf6 0x1b6003800b07a2) (w 0x198443884550011 0x2c44da40758b1a 0x180424b8bf68147 0x203c235861f099e)) (q (w 0x311c1ec856300ea 0x116456785b712c6 0x924330858d07a2 0x1d6036800b000e) (w 0x1b403a8b5f0085 0x21c400440758016 0x2ce047865901b2 0x8205fc25904dd))) (q (q (w 0xc1a06bc05500b6 0x1bd45978bcd0116 0xf7408583db06fe 0xabc35386ca8117) (w 0x2e1447782ea81b7 0x16e410e823f046a 0xeec4ac824f0ac6 0x13446a383d9092e)) (q (w 0x163431d810b1826 0x3f6235895d07a2 0xf4411a816b0359 0x4a65b0800a8247) (w 0x1d400382f3101d 0x82096c00b0252 0xe9c53a81d304ba 0x5441fa887706be)))) (q (q (w 0x17ec31d84ef0fca 0x3f2010c39707a2 0x4b430c800b000e 0x4a440281290fa6) (w 0x2e62032c07500ca 0x1461a8816d00a2 0x3f632f87150699 0x3ca010c0070041)) (q (w 0x197c3e9847b020a 0x2ebc0f78299052a 0x10bc2da819d0432 0x241f8896311d2) (w 0x2d7c07e80210dba 0x16341e88a930cbe 0x1d400585fb000e 0xb80ca)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9408979014206107172928),(1,17114513472),(2,8560081975006121230376),(3,163),(4,14631420108),(5,1148534466097618984),(6,5192928279894472848732961946075309),(7,70126146885093315647807548),(8,3910970981544957935648),(9,9798992004),(14,413828221588305785956144592261692193505285),(20,1148555359436914878),(21,1876181),(22,139101174456372),(23,954832948380205121),(24,16980386007),(25,1144040214466658388),(26,76472749417889753648914594),(27,1148540514956067020),(28,7231862344207974834228),(30,125354191388688),(31,113260906021007),(32,574473395282612384192801513524),(33,123709421158593),(34,932353985658028167),(39,55531041890309),(40,1040449721154461736),(42,9195020328),(43,8154424768010752860213),(45,9195003944),(46,9731907624),(47,9297807599672186011656),(48,32040334703962308787666948),(49,140203236507863),(50,1148541064509562920),(51,563003285440004116),(52,68010121097623709720649864),(53,7231902889799566033029),(54,9408794346271694823464),(55,38388006936217795735068689),(57,123706870472837),(58,1148534458916708392),(59,125359426887780),(60,68725584339004),(61,9408839364679943987252),(62,8560302682177610588200),(63,4612140935321771057205),(65,32039928803547739469381652),(66,584377824689692690899568074804),(67,9445881522748867141794),(69,262472608100423056806730104849),(70,9408911461311678439614),(71,140204712845519),(73,4685950432364330491944),(74,1153061707440627872),(75,9445836453763486154914),(76,127008962699471),(77,7674638250120938897544),(78,4685950433464244674601),(80,9408879927316179812416),(81,563009333559468085),(82,1148541614467448957),(83,137454054760658),(84,140203236532400),(89,77078356160950271567216692),(90,68725181653069),(91,10000425012),(93,117107988783156),(94,10000310324),(95,9002857887516893413428),(96,14295408692),(97,66498779337645338905329716),(98,114360954527880),(103,130857387614374),(104,8560118007649551155240),(107,1040411787466358824),(108,77380661434359818466115636),(109,10810080291108946346028),(110,1044962122244219016),(111,4021845122214286106644),(112,53198897996225465208152199),(113,140204712976574),(115,572014334193319983),(116,26642653216),(117,69825900986415),(118,68725651234869),(119,623991296945606139250590785568),(120,418881500093194260),(123,65289853135170858824146985),(124,490947339595644932),(128,1013431426019287174),(134,14362329152),(141,123709421002792),(142,1139532216122646624),(144,140752589594817),(145,1040432680737505320),(146,16980222145),(147,7859159749997756579892),(148,140202162683944),(149,468430992672464943),(151,138000320208948),(152,81922609545268),(153,139103590424764),(162,314473646126955815360006520848),(164,10773348927599370608644),(165,95118829191208),(166,140202833797310),(167,90718635196456),(168,125905154768936),(169,1108007568553951429),(170,125905692565556),(171,125905155432500),(172,117112150016204),(173,1026915284114505769),(179,1324114368627277863),(180,4705979597358883394684320961953832),(181,127005338427432),(182,127004801294376),(183,118479379370171226600882222),(184,95668719894569),(185,126455515504774),(186,12886417449),(187,4058770141607484596265),(188,140203236540631),(190,140202833862860),(192,76473561164703735578198178),(194,563003286044188704),(199,468400752277233669),(200,123709823836320),(201,101716034101288),(202,91820295004200),(203,454899300049502253),(205,127008962699303),(206,102266460979240),(207,101715899654184),(208,477438192128532521),(209,9408839394919600980130),(210,126458937704550),(211,8560118009300832780328),(213,4612172460519162650677),(215,8560118009300698333224),(217,140200686092433),(220,130857387729111),(222,123710025138260),(223,1806001728584532012),(224,77077323003656259718774825),(225,122609976574048),(228,123154966519841),(229,563000536660877332),(231,139103322161345),(233,102266259734690),(237,959372835851370548),(243,981902929958592674),(244,2555893127110155823988240577732640),(245,110016861820443816769265708),(246,140202833731774),(247,138554371768461),(248,123709353992340),(249,4685950405422537293861),(252,1908776),(253,572014334193311791),(254,38085074315869460290175015),(255,139103322087612),(257,105561505751093),(259,9799016488),(261,2535563669437486587763303213531156),(262,1148541614467588280),(263,105014568730665),(264,12953198727),(266,139103322161365),(267,572010483352412177),(272,14610298719827592028177),(273,140202765942880),(276,38388006895678800341073940),(280,69827176079407),(281,106114751782952),(282,11879702568),(283,68010084109550075327742128),(284,26642358281),(285,102266460979345),(286,106114751766568),(288,29140413915141),(290,1153045214162190541),(291,106114751537192),(292,12953460776),(293,11879456808),(295,68726725238869),(298,32989308690452),(300,12550823988),(301,12013690932),(303,309516445693139242411752685572),(304,118761551675525),(306,73752924452052736723288116),(310,846777896022474804),(311,9002857885867223318580),(312,9002857885867223187508),(313,9002839868169239298100),(314,9002857882567748780084),(315,101166680678452),(316,119861130412236),(319,106115287646248),(320,12886417461),(321,309515235771033296773925142548),(322,4612140928722553610260),(325,77380624540860126845993086),(327,55531511914501),(328,17614258830764676715899002450214174724),(331,77380587633839737316589620),(333,1153060605781328017),(334,1144053408674095230),(345,37782842987067691067867140),(346,69826370838587),(347,468430990793490473),(348,106115557081250),(349,122610378350624),(350,12685107252),(351,1139514621251829812),(352,16980385985),(353,106115557072948),(354,1139516820946174112),(355,4685950423015528669222),(356,8449617710279448502293),(359,12684992564),(360,1148557007563243622),(361,16980090932),(362,1139507474359156881),(372,6936804524215174332468),(375,69825297276990),(377,1148557008703864884),(378,8560302679978654875781),(379,139103322210519),(390,631424986090592554350415495209),(393,1071984270166253608),(394,9445795929612371157093),(395,8560118009300697546791),(397,5172623583137360458740998118621192),(398,4630945797),(401,73753182904656193364074549),(402,14905446628855235551270),(404,990910679573217332),(405,4021840609816753848364),(407,626471413061252976013914914901),(410,9408870925058284265511),(411,53330676531260),(412,4021840619162602684460),(415,572025876515348512),(420,4095636603756207259692),(423,9076798001593970188423),(425,563003285842657312),(426,68726725304380),(427,46732801024005),(428,572025879065534511),(430,9335097460120071225520),(432,490925348289355796),(433,572014334193737775),(434,4612154448320548741165),(435,8265109688217842221120),(436,1035951073892573280),(438,1148541064711774304),(440,140202162528418),(442,139103590686934),(443,9445881506797894500393),(445,1148557008301695191),(446,4095636601008770613294),(447,1837526928123871308),(448,4021840617514677665836),(449,119860458823823),(450,139102986444973),(451,69827377856572),(452,932334193106534532),(454,1098981124422664244),(456,68723436593172),(457,9408979015306290315425),(459,140203235794984),(460,32988906004525),(464,77078319199895483877146748),(465,139103590605013),(466,9003056068993060839629),(469,2832539026906569338626000698989966186254868520),(470,572025876515356719),(471,15638241320),(472,572025875709927444),(473,414377898519199749),(474,1148541612991053885),(476,3837386691975785865248),(478,20771662150584470628220521474433597484),(484,69825498456124),(485,8275532635339926874530317626605612),(486,1040451374985871526),(487,77380624464302782478155950),(488,15638257704),(489,135254628819142),(490,16980549684),(491,495453140528119849),(495,1139534415615680718),(496,1013430876934627488),(497,35738289020960),(498,932341890627543176),(499,9261373532570816012486),(501,2576138398512776533970430170873900),(503,16443416628),(505,77380034168461628520775712),(506,16443547700),(511,1139534415010627648),(513,213861052088403),(515,1771072099552969424901),(517,9445872504003733455012),(519,56631627259940),(525,1062975419294580776),(529,140202833797244),(530,123709487718493),(531,12953559092),(532,1153061708783010014),(533,5192928283823740048429882445013154),(534,9261364524272049627284),(536,12027772589199156068430),(537,137453853434069),(539,122060287959238),(544,633902377437118297628939370537),(550,2150190453282354483043582441848836),(551,68726724976693),(557,17114603735),(558,477417298857394180),(559,68723839246356),(568,134155788370125),(569,1148557009576755388),(570,572013781887393833),(575,139103053660244),(576,46733606740021),(582,69823015378970),(592,105785658232686375024066638),(594,140202833830033),(595,37782842842948655171092521),(605,38388006936217246986051646),(611,12913153249393420910612),(614,468396903785209861),(620,139101174472756),(624,8412192735803684429865),(625,1139534415548506272),(630,468429889805295621),(632,15101255887),(635,103915527094324),(636,846777894210412596),(643,1022420481855488052),(650,1108012516356276431),(652,14429610036),(655,125350835552297),(657,468401852191678500),(659,125908511531156),(663,1071984270166769830),(665,60480052568105),(668,463926289976598566),(680,123709890871429),(685,563003284097843253),(686,32040297616812779986288679),(688,544755279439118145865087320196),(700,139103590523025),(702,1135037413527748780),(706,8412278300896995581993),(707,56631627259945),(708,13503588675189469765710),(709,14462814863972964352041),(717,9408979022453518377122),(718,9335097462319832473764),(722,42374132388109497791028127430919815206),(728,4685950410920431026180),(747,140204712501300),(764,1139542110049198132),(779,68723839295520),(781,4058752127208774164559),(786,56631627472937),(788,9482766002593492795444),(792,140204712960052),(794,1153060608667254972),(798,7859141735599918301236),(809,1153061708313116862),(820,15101255893),(823,3186692),(825,3219460),(826,3252228),(827,8560329703775375245351),(828,1751958533056086060),(829,3317764),(830,3350532),(832,21991306371076),(837,140204712829133),(838,38388006936217246784651326),(840,1148544912331382946),(841,3350799),(842,574474001885821943895133003829),(844,15503909077),(847,3318043),(848,3350811),(849,3318049),(852,450406695538327556),(855,562985690569449504),(856,1769972931565568044),(857,562985691710398505),(858,1783483730447679532),(859,1769972933713313868),(860,1819512527466643500),(861,1842030525603495980),(864,141295700901952),(867,68726255427661),(872,1153045214162182304),(875,38085074315869460088864812),(877,3837377684775725506565),(879,3219781),(881,7449518127),(884,69825297129510),(886,3252551),(889,1806001730732277836),(891,1783483732595425356),(892,222657145110611),(893,218259098599507),(894,219908701585491),(895,9408979010358152020020),(896,118211795263540),(898,4095636594410358423596),(899,3318097),(900,14905446628855839596585),(901,14647264289761727758386),(902,68725651152941),(903,224306412552275),(904,224307217989731),(905,216060880781411),(907,314474552821478172112336691253),(910,56629211316271),(914,3318111),(915,1148515222631358516),(916,140754468692020),(917,35738288988177),(918,80273342496875),(924,9408979022453115945148),(925,3557031941),(926,1010196854899893411803036221484),(936,309517049491786097645614063637),(946,62871226962398830050476096),(952,563007134804648013),(953,572017632728326185),(954,37480611406061045989883948),(957,572025876515299369),(958,126459138875433),(960,55528894308372),(964,15053020599040051159118),(965,314474552821442132317919584288),(966,454892702778163205),(968,1751958533525987372),(974,1148541614534819985),(978,9002857885867223064628),(985,2398355985748044619813),(988,571992889555681297),(989,139102516682914),(990,1148513574035144756),(993,1112492474402766900),(994,1098981675520647220),(995,9408979012007419461684),(1009,4026966036),(1010,127008962355252),(1011,7933054820930525577300),(1015,1148557009174118615),(1023,292768064666509353),(1036,1044961022799355956),(1049,468412297619251205),(1051,1148557008301646014),(1054,69827377741886),(1055,563009333223923780),(1057,5704745013),(1059,8781713155606768705588),(1062,69827377725500),(1063,1067410293204492356),(1065,14942434715138039472204),(1067,1067469668241670228),(1068,1134995625105686592),(1069,106115691282594),(1071,140204712829121),(1072,9408695258289840373905),(1073,3911142141423495266380),(1074,14610393321811267543116),(1075,9445881510652762488994),(1076,12415574057),(1077,140204712828992),(1079,572024229395554366),(1080,1153061708313092311),(1081,69827377872990),(1082,3557064724),(1083,134155922612429),(1084,69827377872958),(1086,52232909922372),(1087,122060287959175),(1089,1139536612759453748),(1091,1035953273654026336),(1093,1134986279256858657),(1096,1153060608197492924),(1097,32039854985043497118449708),(1101,62871226962398830050443328),(1102,4612172464368527310884),(1105,139102718173331),(1110,69823350833184),(1114,468430992873914404),(1115,69825498669118),(1119,118761551667348),(1121,69823350849574),(1123,38388006936220543641698364),(1126,9445881522749001547998),(1127,477431043759636484),(1128,477413449425846276),(1129,4026966052),(1131,1004420928631717972),(1132,70126220825214540153864254),(1133,16980336855),(1135,4161183782),(1136,609131486396694058987760140338),(1138,69827377856604),(1139,69823350874150),(1144,1153027619828400290),(1146,130300517498972),(1147,67626139820052),(1152,74357940935341591244529842),(1153,563000535318700052),(1154,436895898266763281),(1157,5704687652),(1158,69827377619015),(1164,10804690952),(1174,69825297104934),(1175,4094124070),(1176,140204712845502),(1177,57181517258799),(1179,1148553160883396798),(1182,9445881522747994710178),(1184,35738289143829),(1185,1139538264174731440),(1186,990909028627644563),(1188,9372080965826292457557),(1192,1148541614937571541),(1196,4649056940368151035980),(1197,31435797989182994966487072),(1198,16912310364),(1200,563017027993190445),(1202,936844940499099784),(1204,17114456257),(1205,127008694296791),(1207,495453140528439334),(1208,74357129228999522687541286),(1211,9445872500154570481824),(1215,563017030409134125),(1220,15101239489),(1222,8560329703775375245478),(1223,1139534415615606868),(1225,9335178530961013309619),(1226,123709823836305),(1227,1071978770998018193),(1231,1139534415213011092),(1233,1040455223477338247),(1234,77380661402821425928437922),(1238,37480611392548597437677612),(1239,137997098778716),(1241,495453140528414761),(1242,563009333559468052),(1248,70126110225840185393381574),(1249,85233771711774290562662458),(1250,563017029335531597),(1254,468430989316923428),(1255,9445881521099197178046),(1256,8523395679932774629508),(1261,722988418703555085364703068164),(1262,76473561092631299206955168),(1264,572010485097603104),(1265,572024229395554336),(1266,1153061709319692478),(1268,68726725025851),(1271,3837386693622905561120),(1272,140204712845505),(1276,9408902454662783434928),(1277,10805051408),(1280,468430992672604201),(1288,8523227183),(1289,1026879545892315177),(1290,1108003719121461331),(1292,936845490254913669),(1294,14315123789751604518916),(1298,58337681405932864185581713),(1300,53330676514864),(1303,563003285440167968),(1304,16912310332),(1305,32038895677780574549164076),(1308,1153045214564901024),(1309,8389484636),(1310,38085074315869460290191404),(1312,52232909922324),(1315,68726054076475),(1322,140752589611201),(1323,140752589643984),(1325,15101255873),(1329,1153045214564942039),(1330,120960776315013),(1333,1153045214564819104),(1337,135255434215631),(1339,1153061709118496990),(1340,1148556459484610662),(1341,53881573187643),(1343,32040076422538524443115540),(1344,68725584339012),(1345,1071984270166999255),(1353,140203236532443),(1354,1153061708313141438),(1355,1153061706232332450),(1356,1148557008100319422),(1357,140202632470741),(1358,1004420927289540672),(1360,46731995906053),(1362,4685941425713019625513),(1365,68723839180817),(1366,8560253137630484283492),(1367,127008492937429),(1370,68725651284027),(1371,69827176546369),(1373,69827377741889),(1375,68725181521973),(1376,1139538264443338916),(1377,450406697484320772),(1378,9445872500154771898583),(1380,1135029716073300092),(1386,139102651064525),(1388,118761685901447),(1390,1108007568553951367),(1391,15101255815),(1393,8523702366),(1394,1153061707440644256),(1396,56631627399206),(1398,8523595835),(1400,53329065574417),(1403,1130538761300140230),(1406,69823350931504),(1410,1013431976446263501),(1411,68723839246372),(1412,923334691372802184),(1413,32040334541828323820224516),(1417,1153061709118496993),(1419,69827377405997),(1420,1044958823105200264),(1422,140204712960220),(1424,9335178535360133562461),(1431,224855832395784),(1432,459392453443903492),(1433,1148545463832068262),(1438,563003285440069692),(1440,563000534513369133),(1441,139102651064468),(1444,69827377635407),(1447,140203236565207),(1449,77078097870495646521802942),(1450,58830784634918),(1451,14905446628855973748768),(1455,140203236532439),(1457,4685950429615417294852),(1458,1648378493358686257),(1462,563003285440184340),(1465,140203236565158),(1466,56629010014249),(1467,56628070391816),(1469,8781695140107338227888),(1474,53330676531248),(1475,139103590686896),(1476,1139536614571647164),(1477,3910970981544957935637),(1478,49483661074436),(1479,140203236311206),(1483,292763115857453076),(1486,140203236565190),(1488,1139536064882180192),(1490,46732801286149),(1491,68726725247027),(1493,141304223498304),(1494,139103590645953),(1495,1153061709118496958),(1496,110016861721360227189096492),(1498,141304223744096),(1499,95118494408840),(1504,747666814557536356),(1505,77380661294670157846200361),(1509,1436703261813415940),(1510,1819512527936544812),(1511,9408974510600371904551),(1512,68726724984883),(1519,140754602934447),(1521,140200551743650),(1528,8043753302521682133125),(1530,1139532215585603648),(1536,27448221717),(1537,292763115857379348),(1540,141302344679488),(1544,76471679389625042964070560),(1551,9261310487120478986302),(1554,139100905013300),(1555,15369609380),(1559,309517049787042102961060036652),(1563,37480611406061045989883941),(1564,37480611406062145702838309),(1567,140752992198832),(1569,15503843494),(1578,139103724937380),(1580,490942942623146017),(1581,35737282355232),(1583,1139544861982810300),(1584,436900846203306001),(1585,35736879530001),(1586,3911002511140865818628),(1590,9445872502354197463202),(1591,562979093835259945),(1596,1783483729977917484),(1598,1144040764491153513),(1600,12684009508),(1615,436884902143975441),(1617,9224371956932157210771),(1618,69822545518633),(1619,55529364168745),(1634,27447959573),(1637,17114554581),(1639,14631444613),(1640,97315302416444),(1645,1148544913673797847),(1646,8597223128693425479721),(1647,563017030140862524),(1650,436884902009708561),(1652,3910970976596820025348),(1654,26642653205),(1660,4685968447862754230310),(1662,125358687723561),(1668,140203236565127),(1670,3837197513300155637798),(1682,140204712960188),(1684,563000536660934676),(1685,8523726907),(1687,27179786261),(1689,37782843005098585406218318),(1695,12396648917279309037584),(1699,563003285440143392),(1700,4685950410921437724716),(1711,9335178535360335151292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753598 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c13f820d0085 0x1fd2005c07500ca 0x1942005c00b0252 0x2f0c16b833b15ee) (w 0x1f62010c5fd16ea 0xcec186406593e2 0x17f421c84370bc6 0x3ce3038cde80eb)) (q (w 0x2b2432940fd854a 0x1d625580748253 0x4b61fa82cf04c9 0x1d20a3c2591201) (w 0x59629d8075888a 0x25dc1fb817d09c9 0x1a944ed41998cb6 0x6a6266866f0192))) (q (q (w 0x20920d6c2d1101d 0x2c29e877d01c6 0x20545a78812838f 0x2dea0e6c53b0a7a) (w 0x11c400441d1874a 0x8161b887d883eb 0x20c2106c9311059 0x2e5c00842139262)) (q (w 0xb6400580b10216 0x86616b821305ba 0x14ec0e38b4f0419 0x36401b420d8016) (w 0x17f432c8a99011e 0x2f3c68689ac806f 0x86401b851f1452 0xb5c0038213041a)))) (q (q (q (w 0xde16e82d90016 0x2cf4637839f0655 0xaa4129807f0356 0x3663c88a1c80ff) (w 0x6ae2358bb11679 0x351c26883cb09a9 0x1aec39981ab05fa 0x257416e82d90f22)) (q (w 0xa42106c61908d6 0x13ac57485390db6 0x832109c1630c4a 0x147c51484f30556) (w 0xb6416e803700fe 0xaac51440378016 0x234210cc53d041a 0x6416e82d9026e))) (q (q (w 0x2ddc29d81630312 0x1ac42c580d8847f 0x201a12ec2dd05b2 0x8fc12e85390c62) (w 0x2ddc0b181890032 0x6b4407880b0a76 0xdc00582d70c76 0x996279851e847f)) (q (w 0xb6416e807f041a 0x1ef40ae8860841b 0x1d7c0ef87270312 0x7541558ce50c4e) (w 0xdc16b8007041a 0xb7411f807f08d6 0x8fc10c800b05b2 0x27943ef40378016))))) (q (q (q (q (w 0x1c31d86c106e2 0xdc106c00305ae 0x8fe05881ca8433 0x63c07c429188d6) (w 0x11ac6948b3d0c4e 0x36e06d8148852b 0x11ac4ae81fd0312 0x52614a82890c32)) (q (w 0x63e419818f0841 0x37e23580df1369 0x63c14882650291 0x2f2c173414988d6) (w 0x99659e8627073e 0x6c40da846b031e 0xdcc05a84a0852b 0x1b6436f8725064e))) (q (q (w 0x93c41f82e70da6 0x63c14a80b583c2 0x93e0d881b508d6 0x93c09c85671139) (w 0x3e209cc46b0292 0x19c59e8627004a 0x14f406d414988d6 0x26d407c842081b7)) (q (w 0x36c0c380c908d6 0x1864235895d03fa 0x14f40a482890522 0x6c0c340db8272) (w 0x5c203401b804e 0x28cc0af801b0842 0x25740a4828901b6 0x14f4148861908d6)))) (q (q (q (w 0x18ec13240178272 0x2d4005853d08d6 0x2c29e846b0c76 0x2cf200dc1b1036a) (w 0x20fa033c067004a 0x19c0f089b5004a 0x18ec09c80170036 0x86423580370016)) (q (w 0x15fc4d98814802f 0x18042e086570052 0x1884237832a8037 0x6406c40258c46) (w 0x7ac19a831b0312 0x1ccc00582d71026 0x23201bc8170f22 0x1894033c8150b1a))) (q (q (w 0x17f425f801b006e 0x2c00b82d70446 0x224c20089c2811b 0x18ec046849f185e) (w 0x1c9434f82dd05b2 0xdc3b88817179a 0x20142fe84bf0036 0x2c16b80170446)) (q (w 0x5c0058805039a 0x77c19a8188806f 0x6c4bf86211026 0x2c40285fd097e) (w 0x2012046c2230556 0x14f440a8813169e 0xda05ac00b0a76 0x20141b687d5011a)))))) (q (q (q (q (q (w 0x5e16b8017016a 0x2ebc05485430855 0xde1fb865f0b1a 0x20b2046c46114c5) (w 0x6458540d982ca 0x58c28e81890b92 0x15fc2c6880916ee 0xb5c0a6880b152a)) (q (w 0x2a06dc00b0cbe 0x55413740d981b2 0x594238881e8273 0x16342f085d10016) (w 0x194430980090ca6 0xc25585fd03da 0x90c1da414d8cbe 0x14cc04687d90c46))) (q (q (w 0x180400389a50016 0x1944329858d0afe 0x197c00184ab0bfa 0x163406c808d829a) (w 0xc41b84ab0ca6 0xb5c00b865f01b6 0x178430981f481b3 0x2d7c328877d0ba2)) (q (w 0x197c00585fd0956 0xdc40440db83da 0x2c003853b01b6 0x17f425589a4806f) (w 0x4dc3de40db8cbe 0x219c40481630312 0x75406d84b317be 0x5c32f803701b2)))) (q (q (q (w 0x5e005800705ae 0xcec5a940d9970a 0x17f41eb82b70afe 0x2c06c806701b7) (w 0x194a033c4bf002e 0x53654c80db14f2 0x2c31d86c1097e 0x237c07e8ce882bf)) (q (w 0x59630c846b12ba 0x178430981f50a3d 0x194c32885930ba2 0x17f400587d90cc2) (w 0x63c0b28063030f 0x18ec06d836708d6 0x5c033815f0016 0x63e1b687d480cf))) (q (q (w 0x83a033c4bf00cd 0x206a0d8cb731a12 0x2dda0dac3770cb2 0x32c0c641cd8196) (w 0x6c440984ed19d2 0xc1c03381cd102a 0xc0c0da82a3102e 0x32e06c80170016)) (q (w 0x2c5ba80651059 0x23341d080a080cb 0x1b042fe80650b1a 0xbc43ef40658c76) (w 0x2c003851f0002 0x1f62000c4bf00ca 0x25c45b6406585e2 0x2865bb81630192))))) (q (q (q (q (w 0x17f4050806300c9 0x18e00580170002 0x18ec03182f11539 0x32c0c780cb00ce) (w 0xc5c2880480c7 0x6d2031c01700c6 0x2c18182ab170a 0x57a033c063002e)) (q (w 0x31ba000c0030002 0x78430f40a184a6 0xa40c340c98c46 0xc25f80cb8006) (w 0x180413e816317c6 0x11ac05080c90b8a 0x75400b80070002 0x63c005806700c6))) (q (q (w 0x2b92031c0670006 0x5c32f8307020a 0x1784539406780c6 0x17ec5498a7704f2) (w 0x197c53581cd1012 0x2c0338307020a 0x18c259801700c6 0x197c1bd8a6280cf)) (q (w 0x2340a6415f8956 0x197c00580030956 0x23466d8064811b 0x12ac00b800b0882) (w 0x18c32f80670006 0x19e5a781c680c7 0x2365d389c50655 0x36603180d90169)))) (q (q (q (w 0x1c3ec83710005 0x36400580630a76 0x1d442cd880e829b 0x21d43eb83470ba6) (w 0x2f04599852d11a6 0x237c0ae817b16e6 0x14d400b80070c76 0x2c031853d0a76)) (q (w 0x5342c685fb01b2 0x61e5a7851e82f7 0x71e001818f8016 0x2d406c814d02f6) (w 0xc1c03240d980c6 0x5c4048ae5020a 0xdc005865f0a76 0x201a00bc0d900c6))) (q (q (w 0x5c5af80658362 0x18c29e80d9006e 0xaec58e40178016 0x351c69f40379532) (w 0x1c1c39981ab0602 0x11ac55a86b90cf2 0x2d5401b80ee80c7 0x2dd40b182d705fe)) (q (w 0x21a01bc00b002e 0xdc41686590bde 0x165415f4037800e 0x21e2fe8d250166) (w 0x19ec5e788310649 0xdc043810b1542 0xde0058017000e 0x1e0206cc4bf0041))))))) (q (q (q (q (q (q (w 0x36440f80ef8162 0x5dc41440d98016 0x5362a985551042 0x196441681a11049) (w 0x2c00b814d01b2 0xde00580370a3e 0x3494318829f1085 0x364270880681b3)) (q (w 0xdc404880b101e 0x201bc00b036a 0x2c0da8037041a 0x7dc03f86d6806f) (w 0x25745d280fd02ca 0x1fe235870d0c32 0x87c03184f30b09 0x1c3430c895d0456))) (q (q (w 0x2c00b80d988d6 0x172c12b808c81fb 0x28f4079408d8b8a 0x24cc046827d0dae) (w 0x1c3430c895d02c6 0x1c10240f388d6 0x5963638212829b 0xc0a6893301e6)) (q (w 0x18ec235895d01fa 0x3ce30c800b002e 0xbec01284bf0035 0x8942fe82d705b2) (w 0x30bc046401b8faa 0xadc13e83c104ae 0x58c40b801b07ae 0x5943ea82251266)))) (q (q (q (w 0x2054402836d1266 0x5c01b80f3102e 0x320404340258016 0xde41688091a4a) (w 0x1c34115821f00c5 0xdc0a6806388d6 0x20a400381830efa 0x2c00b853b0a7a)) (q (w 0x20a401b80630006 0x14f40c1877d016a 0x2c00380250a76 0x17440e84025802e) (w 0x2b2449b80290012 0x13bc0d8809901c6 0x874005863b0a7e 0x942c685fb002e))) (q (q (w 0x15cc18083f2806f 0xb5c24b80090ffe 0x38c05987ef10e2 0x17ec10e8659011e) (w 0x3bc28f40878b1a 0x1c01b8087104a 0xde0058025002e 0x6c440380ef05e5)) (q (w 0x1c01b81ad101e 0xde00580250a2e 0xc16b80e30251 0x18ec01b86c10002) (w 0x2c0da80250b1a 0x241ec8b7a8003 0xde24b84b5099e 0xdc2b189af0195))))) (q (q (q (q (w 0x14fc04c81b1108e 0x942c68517043a 0x1fc06c800308d6 0x2c00b80010c76) (w 0x2c31d807f0a3e 0x1eca01bc001002e 0x2c1c15480ef0036 0x5c10f800106da)) (q (w 0x9428b863b06ce 0x6e01b800b100a 0x2430984b50051 0x2640d888470ade) (w 0x27a4468407f8b1a 0x13a42dc86db0ac6 0x8742a1817907f6 0x89410f88170b1a))) (q (q (w 0xd9c00b822b0ec2 0x1fc40985170c76 0x9400088050036 0x6b2000c0370016) (w 0x63a00dc51700ca 0x6c03382d711be 0x40bf853d004a 0x28f200dc00b002e)) (q (w 0x5240e388df03ee 0x11ac4ae870d00c6 0x9431d801b0c32 0x5c000817f0a7a) (w 0x600080b50016 0x116c000401b8846 0xc54190884e804b 0xff405488090426)))) (q (q (q (w 0x1d7c1ba8cfd100e 0x87c00d880b101e 0x197c00b821d0456 0xc4200dc00b0002) (w 0x8416b82c310b2 0x131400b821d0882 0x57c3ef81a30cbe 0x1c00d80030956)) (q (w 0x3201bc00b0002 0x3632f858d1526 0x34416853b006d 0x12ac0af87df0346) (w 0x2c003801b0006 0x6e0008017043a 0xde00b821d0149 0x1ec03480530025))) (q (q (w 0x47c25280730966 0xff400d821d157e 0x5c11580250ebe 0x6a00bc00b0002) (w 0x400b8003006e 0xcac1aa83b88003 0xb5c1eb40039126 0x5e3f78a990afe)) (q (w 0xb7416c82a9094d 0x624025825c8037 0x1692012c16316ee 0xbec1a9800308da) (w 0x6c28f84f3004a 0x18ec16b82d905ba 0x1abc0b180010ffa 0x4e2001c00b0216)))))) (q (q (q (q (q (w 0x2f8c14f825107ea 0x36c19b827d0a3e 0x20040ba80030ab6 0xbe40008007002e) (w 0x235c00581630bfa 0x1fec3fb80010c76 0xe00087f50002 0x18ec32c88d71199)) (q (w 0x7aa00bc58d0bf6 0x1e4401487330c02 0x28409e87b305ae 0x200425f8b070552) (w 0xc00087fd002e 0x5e00087f50016 0x5c00181870fe9 0xe000800b0fee))) (q (q (w 0x1fe40f6898f1639 0x2c5ba81a105ae 0x263a00bc0010ffa 0x5c2eb87c7152e) (w 0x4400865f000e 0x5c58987fa802f 0x197c00088010c1a 0x1d400140178006)) (q (w 0x6e00087f50016 0x5d40f281e304dd 0x17942c68429001a 0x1fd432f84b314ee) (w 0x2a5443382d70d66 0x6c3fd858d0966 0xbe40008007002e 0xe001865f0016)))) (q (q (q (w 0xb5c19d83e70ca1 0x17f425584411786 0x2dea006c65f0016 0x82449b800907da) (w 0x17ec29a81b102e2 0xd0c6848b730b1a 0x1fec29e87f9173a 0x400580030a76)) (q (w 0x18ec46b80208007 0x2bc40d9875c802f 0x147c16184f30352 0x198431d87e7002e) (w 0x400187d10a76 0x1fec3fa800b02c6 0x2200dc0010fee 0x184c00389690d22))) (q (q (w 0x1f4433082f1139e 0x400d858d0006 0xb5c12182368037 0x11043f381c10586) (w 0x198431d800d002e 0x1fec29d80030fa2 0x6c3fa800b0002 0xbc454a400b8002)) (q (w 0x6c005858d0cc2 0x600080030fa2 0xa8408582530899 0xe085873b0fc6) (w 0x2e0a883af0009 0x3625f8a9b0001 0x1f8a00bc3d113f1 0x51200dc875186e))))) (q (q (q (q (w 0x27a010c33f00de 0x960888b090706 0x22014c6670535 0x92c584802507d2) (w 0x15642aa8ab6806f 0xb9437186488097 0x196092800880c7 0xdc0cf82d510b5)) (q (w 0x91c46d82c50052 0xad43ba4029800e 0x9a409b82b080cf 0x31943ff406984ce) (w 0x9a2037cca505be 0xda03ac2671872 0x17944c940378222 0x1fe2bf80ce80f7))) (q (q (w 0xc8a043c4b70011 0x236277853f0ada 0x15b443b8c5f0011 0x1f5423587de811f) (w 0x216c4ee409f8fa2 0x28600383850226 0xc42052c9491005 0x282054c11305da)) (q (w 0x1c1c282cd012e 0x123c23e8008812f 0xa9415686b48143 0x2fc205ac6750167) (w 0x16c198838b0682 0x90407c40cb84c2 0x1074210861f0b96 0x33e05888f70162)))) (q (q (q (w 0x216a06cc00703a5 0x1c47840db800e 0x3ce00384f681df 0xe2207cc0070571) (w 0x1c14b40fd800e 0x47e003863c8223 0x2892094c00703cd 0x1c0c04139800e)) (q (w 0x30e00380c2828b 0x31b20a4c0070dfd 0x1c49e414d800e 0x59600387ba82bf) (w 0x30420b8c00713a1 0x1c11d4177800e 0x5ee00382c482f3 0x2a5a0bfc0071105))) (q (q (w 0x1c01a4181800e 0x60e003819c806b 0xd72003c00702d1 0x199456289430252) (w 0x36c1874169888a 0x61e0778113047a 0x6320c4c48111a1 0xb1a0c7c16103f6)) (q (w 0x2b6407e419d82c6 0x67e2e8842c81fb 0x3e2022c3450089 0x3be07781870466) (w 0x3e6002896502e5 0x16d20b9c02b104d 0x59c497418787f6 0x19cc15886ab0376)))))))) (q (q (q (q (q (q (q (w 0x6860ee866f0d92 0x1a6a0d1c94104cd 0xa4c24c80d30cea 0x8c3058aed05c6) (w 0x8e129826711a6 0x12f41a741ab894e 0x203c42f87d2835b 0x3b45a088d08363)) (q (w 0xb043ed41b384a6 0x155441a8831156e 0x73c3e941b58ab2 0x7061c888d08377) (w 0x203a0e3c3ff1001 0x267c40141bb8376 0x99a0e6c0ab0162 0x3440441cf97a2))) (q (q (w 0x17bc04641d1905e 0x20e4006880e811b 0x6960d2881483a7 0x1bec37e83790b11) (w 0x1594225868c83ab 0x113c07682e315da 0x1f8400687d281db 0x2014006881c83bf)) (q (w 0x22dc5c68a7a83c7 0x4d40c1831683cb 0x99c43a8287125e 0x102a0f3c2530036) (w 0xa9401141eb875e 0x7d6150825483db 0x39c16f8c650345 0x22073c0ad04a6)))) (q (q (q (w 0x1c7446841f789c6 0x88c40e41fb84a6 0x202c006883483fb 0x73600681cc840b) (w 0x73e1568361039d 0x2760b18b550139 0x7360e981cd03f9 0x7763f181dd10e9)) (q (w 0x826153839915f9 0x29ea106c4eb06c9 0x132438984210df2 0xc7405686ab0d5a) (w 0x237c59881670e76 0x2bb417180230932 0x1f8c3c681a082cf 0x237a107c25310ea))) (q (q (w 0x6ec40242139662 0x71e0e387f68377 0x8664088b431005 0x6ec006829d1039) (w 0x1034103421f83a6 0xfdc256843506de 0xd1c1e885ff088a 0x8962ae88e68447)) (q (w 0x237a008c1f50021 0x1f8c00882fd0aba 0x3440341f583ea 0xa3c0d04237904e) (w 0x25c0998461103e 0x1fec421890b053e 0x20b43ec866702ca 0x83c0b3801a8477))))) (q (q (q (q (w 0x201c014876282cf 0x50c08281090fae 0x4d462a81a10e76 0x84a014c8750fc6) (w 0x8ec01480ad0b62 0xe5421983cc841f 0x237c662837f02ba 0x180430484970936)) (q (w 0x83c118806305ca 0x25a107c23b0052 0x9243338c3f08fe 0x25e11d820f0fa2) (w 0x12f425b88bf0011 0x125c03181670156 0x203c4008aaf0886 0x237a04bc23b012e))) (q (q (w 0xb941a384970cee 0xa40b3880f00c6 0xda014c0b107a2 0xa404b403780ba) (w 0x296c40a40298476 0x2b540e140978fb2 0x204a0b3c097155e 0x68402787d70582)) (q (w 0x71c421890b011a 0x2952046c09702ce 0x23440d87df1812 0x192014c0290376) (w 0x92461f834707a6 0x1b040e981df0bfe 0xa601481d1021a 0x1d7c3b086651471)))) (q (q (q (w 0x4d40d3824b0ed2 0x41408380c710ea 0x18c5088497060e 0x68c0ae82a1044a) (w 0x94c16f88e70502 0x24c0d283d105f2 0x327c34040638052 0x2c406681f505ba)) (q (w 0x42c39d86991006 0x11ca032c1d1001a 0xb5c19b829f00ae 0x204400080e30be2) (w 0x15e0e882f900ca 0x37414580471231 0x2ed40fe800d039a 0xe4c04a406583a6))) (q (q (w 0x2ed403288110002 0x74c1e8805703fa 0xa6014806303a2 0x94c1a385ff11c1) (w 0x155c414880b040a 0xa601485590aaa 0x32c45180fd0011 0x15e46d8ad50886)) (q (w 0x49446d8c3f0011 0x18e3e882490cce 0x1a540ae849711b1 0xda032c2df11ce) (w 0x2560e4808d91b6 0x57a065c1650fa5 0x204406ec0010cb2 0x2c45a187fa81c7)))))) (q (q (q (q (q (w 0x20b40ee815f8156 0x19434c806282cb 0x77405580b10432 0x5941a383d1001a) (w 0x1a6440040638052 0x59403181dd0162 0x82406540638052 0x234c09a8aac82cb)) (q (w 0x20440d882a7032e 0x77405887f502ca 0x18c40483d10052 0xa6031880f04a6) (w 0x99c3ec829f0265 0x21d440f813b00de 0x20a40e8815f0f02 0x904037406384a6))) (q (q (w 0x4d462a406f84a6 0x2bb450a8ac28277 0x4ec41087f90eea 0x17fc3c0887504ce) (w 0x94c1208ca5068e 0x44c0bd413b8d32 0x4ec058815f8fa2 0xa4031869910d2)) (q (w 0x1bc29a8cdc8277 0x18c09d834700ca 0x315411b40658052 0x2c44858781026a) (w 0x18c03286991006 0x57a031c00d0052 0x2ac058806f1686 0xa40db886903ba)))) (q (q (q (w 0x2c410c406580c6 0x19443a813b8156 0x340148063026e 0x17bc04c808e80c7) (w 0x7cc0cd882480cb 0x2004058890b0f02 0x20b40e988310d32 0x36a031c02900c6)) (q (w 0x13bc2a081390b3a 0x4d4403875f050e 0x1e04578829f186e 0x1fd405888431216) (w 0x21a43e981bb0196 0x202c014806f194a 0x202407180631012 0xa6031880f00c6))) (q (q (w 0x1f8c00d807503c9 0x98c011401b84a6 0x5040a1801b1716 0x94c07584eb081e) (w 0xf3c2ba80da8037 0xb3408980a90622 0x8e0fc86670492 0xa043e880b103cd)) (q (w 0x7e400685170046 0xa412980eb00ae 0x14dc13d896e80c7 0x210c14f81331042) (w 0x15543fe87db0c8a 0x15c01480630ab2 0x15e41f2800880c7 0x4243b5824700ba))))) (q (q (q (q (w 0x44c11b86a90e76 0x1bc29b83aa80df 0x18c0ef880311b6 0x15e0148057001a) (w 0x1d62012c8db0049 0xac4034063811a 0x1044405801b00df 0x2340d88810811b)) (q (w 0x8a046c0570052 0x23400087d30a2e 0x8da011c02900ae 0x161c04e88110746) (w 0xa4011886b0a76 0x1b24144806880af 0x200c33780b11086 0x94c5ba809d0482))) (q (q (w 0x8c02b80010a76 0xa840fd40238052 0x12c16f8209060a 0x81409d800280af) (w 0x34085873b00ae 0x2e2a02bc0230052 0x94c38e82a70542 0x75c16c8b8a80d3)) (q (w 0x1a4184830511a6 0x94c38e810b0006 0x2042034c80b0007 0x15c034408d8002) (w 0x10da011c0230052 0x2b5422181c3006a 0x19cc0278812806b 0x7e40b4871f03d6)))) (q (q (q (w 0x60c520849d1756 0x30dc2c0828715da 0x3ac14f813500ce 0x94c421890b03ba) (w 0x13e01a81c70162 0x18ec02781b5102d 0x14ec04e404f8376 0xb9467c404f809e)) (q (w 0x15e29d858302c2 0x13e027821f03bd 0xfac32485c10c35 0x19e16f804b156e) (w 0x1fda034c2c91025 0xd60118031006a 0x10c424e86ed0e41 0x1704304851b077e))) (q (q (w 0x160c17086450c92 0x100424e82ee811f 0x9c2c08725083e 0x242c0c480670d72) (w 0x23c02582df0412 0xd4013c4810162 0xd60148023009e 0x9c40282150fe9)) (q (w 0xa4011804f006a 0x23e1b487f6806b 0x5a404ec2350299 0x23c33286690ff2) (w 0x14dc29a80230a2e 0x1aa2054c029006a 0x32e05880cd06ae 0xfdc27883df09cd))))))) (q (q (q (q (q (q (w 0x41404a84450cca 0x8c02780a90196 0x2a601480350a6e 0x201c332809d170d) (w 0xd429b80a9100a 0x13a01ac0290046 0xa4011803508ea 0x20743348802806b)) (q (w 0x3940f8409d801a 0x6641fb84dd02fa 0x111c40887390cb6 0x23440285f1023a) (w 0x4140c840a9813a 0x27bc00840e38916 0x38c0658c030a6e 0x10440368811103a))) (q (q (w 0xbe405480b1040a 0x26543b54011809e 0x2044631881d0916 0x104405880110002) (w 0x8c02780350152 0x6c41240118052 0x200401488310056 0x20c4001401b8022)) (q (w 0x6e00880290036 0x17a011ca190025 0x574002804700ba 0x3ac03a813511be) (w 0xa405882531216 0x1f7c12488310036 0x20c4001801103f2 0x67201ac0290022)))) (q (q (q (w 0xa400d80351062 0x19a4407401b8022 0x4400d88011036 0x1f7c52d880e806b) (w 0x12b403e404f9036 0x14dc06581070ed2 0x206c02780270a6a 0x6c01a819d101e)) (q (w 0x6e00888310052 0x45c12682110045 0x4400d81d2804f 0x20a434c880a8023) (w 0x1e340ea870a8037 0x1ac40df87410382 0x94c1d883910166 0xa630182310fc6))) (q (q (w 0xd600884110036 0x13e2a980a30ff9 0x13c1d882290051 0x21a014c011006a) (w 0x6c4684035897a 0x180c11881ed162e 0x6e0088029015a 0x8c400d804f11a1)) (q (w 0x443018b1703da 0x1aa200dc029015a 0x200c05280df0766 0x4430c800d0d32) (w 0x6c0e8810d10ea 0x3434c88028053 0x74401480b1021a 0x1cec22e40298036))))) (q (q (q (q (w 0x2c1c51481d70ab6 0xa408580110552 0x200a00dc01b040a 0x81c00240298002) (w 0x1b63c681c080bf 0x1d658b825301d6 0x1d8c013c3fb004d 0x3e201ec7d7007a)) (q (w 0x92402e821107f6 0xf401587d10eba 0x42411481f900ea 0x21d40748135020a) (w 0x3ac28b8b8b0d6a 0x1760f68b1704a6 0x29944a2887f0e59 0x44c230829f092e))) (q (q (w 0x28c4571804f0886 0x17440582031476 0x4ac468405d8c32 0x5cc29b84eb0f1a) (w 0x7741c8810d001a 0x1d602e820504a6 0x331452384650e1d 0xd940958b8b0366)) (q (w 0x149c0b98c7d09d6 0x2ac056810d001a 0x174102851700ea 0x29411f40758822) (w 0x17403a80011006 0x17600d80110c32 0x17417c82030005 0x702001c01b0022)))) (q (q (q (w 0x73c301801b8462 0x2044331812080bb 0x1d604e8029100a 0x12b403ec2f502e1) (w 0x20444b58445068e 0x1d42088001103a 0x21e0e881df07a2 0x6a051c9890fa5)) (q (w 0x440e786030e76 0x17a00dc003010e 0x3fc08180d5007e 0x17e04b8808807f) (w 0x25e402811b0fa5 0x2441e283c710e5 0x7540e587171692 0x1af42e6810f045a))) (q (q (w 0x7c3a487110d46 0x1ad433c81bf0032 0x1743c686bb0d72 0x94c3f188750462) (w 0x21c1c881cf0c06 0x6600180110036 0x1fda00dca5b0fa1 0x7e40a88050d32)) (q (w 0xd1c22281bd00f9 0x2202ec66912d6 0xf840cf8159014e 0x454242844703e2) (w 0xf4402e801e80fb 0x2c4001809700be 0x1b440940198032 0x6a019c2530066)))))) (q (q (q (q (q (w 0x3ac019401b8cd2 0x73c31d801b04a6 0x7e4124803e8067 0x125c04481910faa) (w 0x21cc082810f05ae 0x160435180e90d1a 0x1184233846f076e 0x30bc35c86b5026a)) (q (w 0x94c07588750396 0x25c0198391039e 0x77c52d881c8067 0xce04b8033001a) (w 0x2e2a01fc07503bd 0x1a4106836301da 0xfc04b801b011e 0x6428b80330162))) (q (q (w 0x202a00cc0030022 0x205c019c7db14b6 0x1f200cc0030032 0x176014803f8156) (w 0x64058803f005d 0x5f44a8403f8022 0xa4242881103e2 0x2ac001803f013a)) (q (w 0x14dc073403f8162 0x20140f18069003e 0xc058803f102e 0x117c00c40038032) (w 0x1ba001c0030022 0x28c223866901ee 0x6633480110006 0x9ac1d6813d0505)))) (q (q (q (w 0x2c4481846f039e 0x2ca00fc02f0552 0x6c3fa403f99da 0x10c3e9401b803e) (w 0x8c401981c080bf 0x6c05881cf174a 0xc00c801f0c06 0x32940e040198022)) (q (w 0x2c40e78ba50037 0x90405a8ca6803f 0xfc0d5403384a6 0xcc01e881315e2) (w 0x14f4410403d994a 0xf6015803d1426 0x94c1208b170035 0xf63bd803c8037))) (q (q (w 0x33a01fc0b10509 0x1a6058846b039e 0x7e40b801f0fed 0x13c35a8ced0035) (w 0x329458b801f03da 0x4400c8003007a 0x20443ce875e8033 0x6e1fb8669088e)) (q (w 0x20443b584251205 0x6e631801b0002 0x7e00c80b100b9 0x6c0ef8a5b0219) (w 0x640018011003e 0x94c29180328037 0xac11b813d0a7a 0xfc034401f840a))))) (q (q (q (q (w 0x78c00f80011006 0x6400180110036 0x4633a82208007 0x64423c8129086d) (w 0x11142568115160a 0xcc4009401987ee 0x7e41038b191346 0x2e403e401b888e)) (q (w 0xb34099401b8036 0xce0808ca2803f 0x7fc4a1829f19a1 0x1f4410b875c807b) (w 0x3640018146807f 0x17613f81da809f 0x9ca034c5ff0a29 0x2e12036c25b0176))) (q (q (w 0x42c4b0886f0042 0x172010c60305be 0xc036405d8006 0x1be1cd838080db) (w 0x1d64268339070d 0xca428c80fd0141 0x212043c003080a 0xb4c00183f51642)) (q (w 0x2262b68ac10bc2 0x104472408f8006 0x3e001800f0083 0x337a048c53b1399) (w 0x17a409640418082 0x4a04bc0031032 0xa7c1e4409d82da 0x54a051c0011006)))) (q (q (q (w 0x18dc23084d1092e 0x176c2f085e70146 0x200442b8ac10836 0x13cc3fa8803005e) (w 0x42c015800107ea 0x28e00183af02a2 0x11c26a8b2f0f11 0x5742de800b07b2)) (q (w 0x34ac49789e30afe 0x8433689ad051a 0x23c10e8a1103b2 0xb7c456804b060a) (w 0x42c17c8001098a 0xac05183af02a2 0x544044400b8006 0x7a2044c003075e))) (q (q (w 0x20d40448839014a 0x427980a30016 0x26a005c10b0056 0x2041fd817900a6) (w 0x55439581450eba 0x1844314826f0262 0xb4c31a863700f6 0xb7c001802b07ea)) (q (w 0x13cc01788571002 0x23e01580011006 0x15fc19d8997007d 0x1fec29d8773154a) (w 0x118426884970132 0xbe40ba87f5011e 0x4401810b0016 0x13c004403f8056))))))))) (q (q (q (q (q (q (q (w 0x13e0dc88770b22 0x2004047803f08fd 0x5d40008803005e 0xfe17c802b0016) (w 0x34ac0b189e316c9 0xc143848325051a 0x42c16f804b115a 0xfec062408f8e8e)) (q (w 0x3340a2876b008e 0x9bc055815518c6 0x15b431b807b0c52 0xfd423080a51122) (w 0xc085802b0002 0x17ac56e8012808f 0x9b43e1827102ae 0x125c1dd80830156))) (q (q (w 0x146402384d109aa 0x204441a8b57053e 0xfc550867b011e 0x5d4085800107ea) (w 0xc17c802b0016 0x2cbc024822e8017 0x214c3c486750d8a 0xa3457689e310ca)) (q (w 0x7642358469135a 0x1b14117403f8006 0x126c041808b1a5e 0x76401f84d109aa) (w 0x22b44f083051422 0xfe08582df0096 0xec001842705d1 0x9fc12481a7035e)))) (q (q (q (w 0x11e0018151075e 0x2ac00a80970ac1 0x9c3ae8af10cea 0x109c0158549184e) (w 0x280200ac0030226 0x11c43fd84e90a76 0x2ac07a807110ee 0x1d740aa815715e2)) (q (w 0x1bac19e8027002a 0xfd44f186b70dee 0x109c30180470ffa 0x200c3fa85190226) (w 0x56001802b0002 0x5408480270eb9 0x200423684650a32 0x118401587f50fa2))) (q (q (w 0x13645c440158006 0xac3e88461002a 0x126403740158006 0x11e4f184d109aa) (w 0x1d74024c519004d 0x23940f080470212 0x200c2798603109a 0x54001802b0002)) (q (w 0x1f4400f88010fea 0x206406d40158056 0x109c089830b0a0e 0x5443ef827f0492) (w 0x1be0448003075e 0x1c6005801508d6 0x1bc00186030081 0x540a883af00e2))))) (q (q (q (q (w 0x3182020c0030016 0x1be33a88cf10ca 0x1bc038c0270ed1 0x20c423484631542) (w 0x9c445406f88d6 0x203c28c806f0117 0x11ac01584c5013e 0x278c467406f8006)) (q (w 0x38407d408f9542 0x191c2bf82d70436 0x5e404784c9065e 0x2bc4040875913f6) (w 0x5540558013028a 0x9bc13887a50a32 0x199c3ed87d302ea 0x1ec44886010c22))) (q (q (w 0x1bc2b68c250c6e 0xfd4230846308d2 0xc020800b002a 0x15fc0c3875880df) (w 0x11c43c85490212 0x3244728d490ac6 0x1f7c336860319be 0x257400084c509e6)) (q (w 0x206001802b002a 0x30041bf83dd00e1 0x134426a849b0106 0x203c28c808b13c2) (w 0x1bc040801512ba 0xe02038c0030016 0x11c45b886f18b2 0x337c06488e51a92)))) (q (q (q (w 0x13cc4ae80710c06 0xc037800b002a 0x4c1a78bf4808f 0x1f0c0ab85eb00f6) (w 0x20c055826d04e2 0x134426a84970936 0xc28c87db07ea 0x24410e889a80e3)) (q (w 0x2143ec813502ae 0x15b42a4806507f6 0x4243ac80030a32 0x1f4c0ba8c2500e2) (w 0x1bc020800b002a 0x5fc00180470ada 0x292020c003008e 0x11e0158461175a))) (q (q (w 0xdfc39e84530191 0x351c1dd80831802 0x122032c18509aa 0x4243b588110006) (w 0x11c279883900ca 0x5fc0158001106a 0x400a80410fc2 0x2e001800b0056)) (q (w 0x109c3e284f90025 0x69c0d7803b0006 0x5441d7827f0492 0xb200ac00307ea) (w 0x23d4042402d8006 0xaf405f403b8006 0xc7c54040418006 0x14c02c8012808f)))))) (q (q (q (q (q (w 0x14e00182768093 0x9d202cc00304e1 0xc13640658006 0x1c600180c080df) (w 0x96a03dc0030175 0xc15740818006 0x21600183d48107 0xfd2045c00307dd)) (q (w 0xc12c408f8006 0x25e00181568123 0xb4a04dc00309b1 0xc07940a38006) (w 0x29e0018518814b 0x442054c0030bad 0xc4d640ab8006 0x2c60018426815b))) (q (q (w 0x147a059c0030bf1 0xc08f40b58006 0x2ee00187a48173 0x30a05fc0030e01) (w 0xc39440c18006 0x31600181488187 0xe2065c0031a91 0xc3f240398006)) (q (w 0x2de00180b6819b 0xe3205ec0030179 0xc0a840cf8006 0x37e001827e81ab) (w 0x52a070c003029d 0xc06840e38006 0x1e001800681a3 0x4ba072c003024d)))) (q (q (q (w 0xc0d440e78006 0x172c12b83bc8007 0x230c1ac890d12c2 0x180c0b18aa505be) (w 0xaac1a440e98a76 0x231c41e88790546 0xac04487f681d7 0x29fc078841c8113)) (q (w 0x24b41df85cb0006 0x58c29d8aa51186 0x205c27982df0112 0x2c3fb8001103a) (w 0x7c3ea40898056 0x3a00fc00b0112 0x3541d783c31a66 0x13cc0748abb156e))) (q (q (w 0x206c30187f7102e 0xac000881d003e 0x32c03a40898016 0x11bc233868d05c6) (w 0x63c11381350076 0x1d840268b770316 0x13cc05880a7004e 0x540b1853b102e)) (q (w 0x206c30180890faa 0x1fdc000881d003e 0x5600585490056 0x172c12b80030415) (w 0x54402400384fa 0x23c02740158016 0x17fc04c80cd09de 0x20140058015102a))))) (q (q (q (q (w 0x112c32340158016 0x12ec007401f8c12 0xac01788790aaa 0x4a007c2df0016) (w 0x6400a403b817a 0x14ec1ac8002809f 0x180c4b0855502c6 0xb7c43c8abb0786)) (q (w 0xd2c01980128007 0xce2978c1f1886 0x172c06389c514fd 0xcc0ae80759186) (w 0x1e2c001880910ee 0x1524007809701aa 0x1fd4005808f09e6 0x180c4b085550afe))) (q (q (w 0x21e455d83c3092e 0x204416f8375101e 0x13c00a802b0002 0x3e36880088017) (w 0xce43c85550d19 0x2c027802b00bd 0xdf4439400b802a 0x56237846710c6)) (q (w 0x3e08a8a57001d 0xa8c24686a101a5 0x192015c89306fe 0x362027c0d90122) (w 0x5ac027405f8122 0xc40e9404f8166 0x3e122800e8113 0xfec05380490049)))) (q (q (q (w 0x110c43f8012804b 0x110c043408f817e 0xd40474087817e 0xd65a18ad500f6) (w 0x1a4c33e801d0de5 0x100c38786fd0d7a 0x76005810b016a 0x7453d84eb0125)) (q (w 0x2b43058aed13c6 0xc1450888b703b2 0xb7c017801d970a 0x2d404387f90ffa) (w 0x72017c00b0216 0x201c40582df0042 0x2c05a810b005e 0x1f4c04387d0803b))) (q (q (w 0x21c3fb401d803a 0x7600e88050043 0x256a017c0bb02b5 0x126c630407b88d2) (w 0xfe05a803e811f 0xc8445a40938016 0x10040028863026a 0x24bc5768a7b02ba)) (q (w 0x30bc147400589d6 0x160400280ad00c2 0xf8c182804b00ce 0x22b4508821d05be) (w 0x34ac0ae807e800b 0x3ac0568061925e 0x29c1038005102a 0x22b418283e31422))))))) (q (q (q (q (q (q (w 0x7e416f88130096 0x15f42df40058016 0xfec584866d176e 0x254053824b0092) (w 0x7e400281050392 0x2c00e80930c76 0x1d84012881a800b 0xf8c10e822b0f16)) (q (w 0x102012c2df115a 0xbe0058091005e 0x1b1c1e180c714fd 0x21440d8abb10f2) (w 0x259406c80a5005e 0x29c02483fb176e 0x5d401281050392 0x24c16f8813000a))) (q (q (w 0x16005801d0096 0x34bc43c83c3098d 0x1ae405686e90e4a 0x28440ec80610aba) (w 0x12c16f88ad060a 0xfec0288022804b 0x4140e480a70496 0x221c29b853d004a)) (q (w 0x740498813000a 0xdc3ac40058016 0x1bdc11c8b2e8047 0x8c084808f0f12) (w 0x27c234846311b6 0x963ed87d50822 0xf643ac824b0ec9 0x1f5426884cf0212)))) (q (q (q (w 0xa3c3638b62805f 0x8c4828b628083 0xa3c02087df11b6 0x81c012802f0fae) (w 0x2c3ed87d5014e 0x10403187de8047 0x9401780230212 0x1f5405387d7040e)) (q (w 0x1f5405a800b0fb6 0x16005801d000a 0x1f4c00e803f1009 0xc2a002c00b000a) (w 0x76058811301b6 0x16404880d90466 0x1c402e80b101c6 0x1a011c08b01be))) (q (q (w 0x38c029801303f2 0x37c053801d038a 0x2d4003c0050492 0x20f2010c0210016) (w 0x337c02080c90196 0xea012c60308d6 0x2c05a402f816e 0x63409f80108077)) (q (w 0x1d84026827b0316 0x2c40b8813004e 0x14f4233803305c6 0x2c409881b0d8e) (w 0x1b2c52380828023 0x114443e867509ea 0x324065883d0d1a 0x180c426828f0c3e))))) (q (q (q (q (w 0xbe405380110d8e 0xec40988171036 0x6b400940118016 0x2ac2ec85e301ce) (w 0xb40bb82ed01b6 0x30c0048113014e 0x4404d8667024a 0x1e0108007000a)) (q (w 0x1c40280b50045 0x203a008c00b000a 0x1fd401280ef0cce 0x37c40588070022) (w 0x140038805016a 0x17c05c40058016 0x1e1e8812301a2 0xbc00e80e300dd))) (q (q (w 0xbda008c0df0162 0x1400584c51742 0x2c412800b100e 0x8e33480048043) (w 0x4c4e083410aa1 0x4540538b050322 0x2c56f83f7088a 0xc0fc8077004b)) (q (w 0x8c3fc8021000a 0x1f5a001c00b100e 0x201c001802394b6 0xc1a001c00b000a) (w 0x1314508820100ea 0x2aec1e182df000a 0x1c12013c603156e 0x13140138015156a)))) (q (q (q (w 0xb7c4b088210006 0x1455b8abb0786 0xe00580210c06 0x201c00186690ff1) (w 0x14011800b000a 0x92001c00b100e 0x1c403e40158a86 0x8e0fc80248043)) (q (w 0x31e200cc0190009 0x1b6c46185390cea 0x14f4275816300ae 0xbe08387b8805b) (w 0x7c05780c704bd 0x1b1c01580eb14fe 0xf0c00284c5004e 0x258443c8555107a))) (q (q (w 0x7e16f80030c06 0xde403c82a30e09 0x1b1c01389610066 0x1426288790aaa) (w 0x9e30182df0006 0x122c061811503ed 0x1433281f9007a 0x7da015c019101e)) (q (w 0xf4332848b0186 0x1d7c40481190a86 0x1fd4015802f005a 0xc002880f042a) (w 0x1fd2015c0191016 0x1f4c002801f0042 0x9c00d87f4803f 0x7c29b853d1012)))))) (q (q (q (q (q (w 0x1f4c0158003000a 0x262402140038032 0xe00c80050006 0x16001800b046d) (w 0x124400484b90189 0x1a2c32c80a90302 0x74c00180351022 0xc0b740198006)) (q (w 0x118c14786728037 0x27bc1dc801b0d6e 0x13ac0f1810b00f6 0xc41a80050a6e) (w 0x4014808d0112 0x1d7a00cc0030032 0x6c01b86b11556 0x21c4088ccb040a))) (q (q (w 0x42c1dc89ef0006 0x97a00dc53709d6 0x42c29b846b051e 0x7c00d8028803f) (w 0x1400c810b0c2e 0x12b401140058006 0x140f18021011a 0xa3c15940058006)) (q (w 0x242498d5e8033 0xc4c29880450bc2 0x29c009820702da 0xf441a380a311b6) (w 0xc40880850bfe 0x6e0018005105e 0x1ac19680690011 0x17ac5418531009e)))) (q (q (q (w 0x236c05e80650bd2 0x16c1e883470146 0x6c07080850bfe 0xc4088005105e) (w 0x1434c882e8013 0x263200dc0031022 0x61424b80a7013a 0x88c1a381e30216)) (q (w 0x14417800307a2 0xc00d80291022 0xdac0238958803f 0x61451783d90776) (w 0x88c1a381e30216 0x20bc41a805b07a2 0x7c0018811000a 0x6c014401f8d8e))) (q (q (w 0x7c41c401b8006 0xc00d88270012 0x28406040098016 0x39200dcb8f1886) (w 0x6c0c9816b014a 0xe5c03880810812 0x60c0f78016803f 0xcc466780cf0072)) (q (w 0x7c103801301c2 0x2c038808b072e 0x1b40ca801a802f 0x1c1cb80d70812) (w 0x37400b80030116 0x140e880011996 0x342002c0090006 0x7e4008801d00aa))))) (q (q (q (w 0x143f0824901be 0x3408640078006 0x160018005000e 0x2072003c00b016a) (w 0x2600180070042 0x24003800d1009 0xc01480078042 0x3662d80048013)) (q (w 0x1400580b503c5 0x41c00640118006 0x58c29c80190ed6 0x4c417846100e6) (w 0x3c2d981911072 0x45401880a7002a 0x12b44138835004a 0xc1fb8adf088a))) (q (w 0x2c00380050012 0xc3f0808d0022 0x60038001000e 0xc0468a5b0021) (w 0x70002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h11 h12 h14 h15 h27 h28 h33 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753598 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1142 21),(R u57 Z2070 57),Z3105⟩,⟨(R u79 Z343 79),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2366,Z3351⟩,⟨(R u79 Z774 79),Z1620,(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨Z1001,(R u101 Z1889 101),Z2823,(R Z3997 u43 43)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1188,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z405,Z1501,(R (R Z2408 u15 15) u43 43),Z3449⟩,⟨(R u78 Z819 78),Z1729,(R (R Z2618 u59 59) u179 179),Z3753⟩,⟨Z1030,(R u37 Z1913 37),(R u120 Z2888 120),Z4017⟩⟩,⟨⟨(R u65 Z127 65),Z1222,Z2250,Z3231⟩,⟨(R u78 Z504 78),(R u78 Z1536 78),(R u79 Z2428 79),Z3547⟩,⟨Z901,(R u100 Z1796 100),(R u100 Z2676 100),Z3820⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R u57 Z2923 57),Z4041⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1293,Z2329,(R u120 Z3299 120)⟩,⟨(R u78 Z702 78),Z1562,Z2484,Z3635⟩,⟨Z943,(R u100 Z1859 100),(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨(R u21 Z1085 21),(R u100 Z2042 100),(R u121 Z2939 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨Z353,(R u21 Z1449 21),(R u78 Z2370 78),Z3373⟩,⟨(R u12 Z795 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2586,Z3696⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1894 101),(R Z2829 u56 56),Z4001⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4148,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1196,Z2167,Z3188⟩,⟨(R Z455 u75 75),Z1513,Z2413,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),Z2630,Z3757⟩,⟨Z1038,(R u101 Z1934 101),(R u120 Z2896 120),(R Z4024 u43 43)⟩⟩,⟨⟨(R u12 Z152 12),(R u120 Z1226 120),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 (R u11 Z567 11) 12),(R u78 Z1540 78),Z2439,Z3598⟩,⟨Z908,(R u100 Z1800 100),(R u120 (R u100 Z2685 100) 120),Z3825⟩,⟨(R u85 Z1065 85),(R Z1983 u167 167),(R u57 Z2927 57),Z4045⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,Z3306⟩,⟨(R u78 Z716 78),(R u79 Z1582 79),Z2488,Z3642⟩,⟨Z968,(R u100 Z1866 100),(R Z2776 u56 56),Z3916⟩,⟨(R u85 Z1108 85),(R u120 Z2047 120),(R u121 Z2943 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4132 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),Z2117,(R u121 Z3138 121)⟩,⟨(R Z376 u136 136),(R u21 Z1462 21),(R u78 Z2374 78),Z3385⟩,⟨(R u79 (R u78 Z805 78) 79),Z1656,Z2591,Z3703⟩,⟨Z1016,(R u101 Z1901 101),(R u120 Z2839 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1206 u56 56),Z2198,Z3206⟩,⟨(R u12 Z475 12),(R Z1524 u14 14),(R u79 Z2417 79),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1753 100),Z2644,Z3774⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R u120 Z2902 120),Z4028⟩⟩,⟨⟨Z173,Z1235,(R u37 Z2287 37),Z3260⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),Z1544,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨Z924,Z1811,Z2700,Z3898⟩,⟨(R u85 Z1073 85),(R u101 Z1995 101),(R u121 Z2931 121),Z4068⟩⟩,⟨⟨(R Z296 u69 69),Z1337,(R Z2351 u14 14),Z3318⟩,⟨(R u78 Z720 78),(R u79 Z1589 79),Z2537,Z3651⟩,⟨(R Z983 u91 91),(R u100 Z1870 100),(R u120 Z2792 120),Z3983⟩,⟨Z1128,(R u120 Z2051 120),(R u121 Z2978 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),Z2135,Z3158⟩,⟨Z401,(R u85 Z1487 85),Z2385,Z3443⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1698 65) 101),Z2607,Z3746⟩,⟨Z1022,(R u37 Z1907 37),Z2849,Z4013⟩⟩,⟨⟨⟨Z87,Z4167,Z87,Z87⟩,(R u120 Z1217 120),(R Z2219 u75 75),Z3210⟩,⟨(R u78 Z492 78),(R u78 Z1529 78),(R u79 Z2424 79),Z3524⟩,⟨Z896,Z1763,Z2651,Z3814⟩,⟨(R u21 Z1049 21),(R u37 Z1959 37),(R u120 Z2908 120),Z4035⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1268 121),(R u101 Z2304 101),(R u120 Z3292 120)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u27 Z1554 27),Z2470,Z3611⟩,⟨Z930,(R u100 Z1850 100),(R u37 (R u21 Z2720 21) 37),Z3903⟩,⟨(R u21 Z1078 21),Z2011,(R u121 Z2935 121),Z4072⟩⟩,⟨⟨Z332,(R u27 (R u11 Z1355 11) 27),(R u78 Z2359 78),Z3323⟩,⟨(R u79 Z770 79),Z1606,Z2551,Z3666⟩,⟨Z992,(R u37 Z1879 37),Z2796,Z3990⟩,⟨(R u21 Z1132 21),(R u100 Z2055 100),(R u121 Z2982 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z4123,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,(R u21 Z1143 21),(R (R (R Z2086 u9 9) u33 33) u43 43),(R u57 Z3106 57)⟩,⟨(R u79 Z344 79),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2367,Z3353⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3691⟩,⟨Z1002,(R u101 Z1890 101),Z2824,(R Z3998 u43 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4143,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1190,Z2164,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1504,Z2409,Z3473⟩,⟨Z830,Z1732,(R (R Z2619 u59 59) u179 179),Z3754⟩,⟨Z1033,(R u37 Z1914 37),(R u120 Z2890 120),Z4019⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1223 120),(R u100 Z2251 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1537,Z2429,Z3548⟩,⟨Z903,(R u100 Z1797 100),(R u120 (R u100 Z2679 100) 120),Z3821⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),(R u57 Z2924 57),Z4042⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1305,Z2330,Z3300⟩,⟨(R u78 Z708 78),(R u27 Z1566 27),Z2485,Z3637⟩,⟨(R u27 Z945 27),(R u100 Z1861 100),Z2753,Z3910⟩,⟨(R u85 Z1103 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2940 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4127 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨Z372,(R u21 Z1452 21),(R u78 Z2371 78),Z3375⟩,⟨(R u12 Z796 12),Z1653,Z2588,Z3697⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R Z2830 u56 56),Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1199,Z2168,Z3196⟩,⟨Z459,Z1515,Z2414,Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),Z2641,Z3767⟩,⟨Z1039,(R u101 Z1936 101),(R u120 Z2899 120),Z4025⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1227 120),(R u37 Z2278 37),Z3239⟩,⟨(R u12 (R u11 Z570 11) 12),Z1541,Z2444,Z3601⟩,⟨Z920,(R u100 Z1801 100),(R u120 Z2686 120),Z3854⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u57 Z2928 57),Z4048⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2341,(R u120 Z3310 120)⟩,⟨(R u78 Z717 78),Z1583,(R u57 Z2490 57),Z3644⟩,⟨Z969,(R u100 Z1867 100),(R Z2777 u56 56),Z3917⟩,⟨(R u85 Z1109 85),(R u100 Z2048 100),(R u121 Z2944 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),Z2122,(R u121 Z3143 121)⟩,⟨(R Z379 u136 136),(R Z1470 u157 157),(R u78 Z2375 78),Z3390⟩,⟨(R u79 (R u78 Z806 78) 79),Z1657,Z2592,Z3704⟩,⟨Z1017,(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4159,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1213,Z2201,Z3207⟩,⟨Z479,(R Z1525 u14 14),(R u79 Z2418 79),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1754 100),Z2645,Z3810⟩,⟨(R u21 Z1045 21),(R u101 Z1941 101),(R u120 Z2903 120),Z4029⟩⟩,⟨⟨(R u100 Z174 100),(R u57 (R u27 Z1239 27) 57),(R u37 Z2290 37),Z3261⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R u78 Z1545 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨Z926,(R u100 Z1845 100),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R u121 Z2932 121),(R Z4069 u43 43)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u15 15),Z1338,(R Z2354 u14 14),Z3319⟩,⟨(R u78 Z721 78),(R u79 Z1595 79),Z2541,Z3661⟩,⟨(R Z988 u91 91),(R u37 Z1873 37),(R u120 Z2793 120),Z3984⟩,⟨Z1129,Z2052,(R u121 Z2979 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166⟩,⟨Z402,(R u85 Z1488 85),Z2390,Z3445⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u59 59) u179 179),Z3747⟩,⟨Z1023,(R u37 Z1908 37),Z2850,Z4014⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1218 120),(R Z2220 u75 75),Z3211⟩,⟨Z495,Z1530,Z2425,Z3525⟩,⟨Z897,Z1765,(R u60 Z2656 60),Z3816⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),(R u120 Z2909 120),Z4037⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1271 121),(R u101 Z2311 101),Z3293⟩,⟨(R u78 Z651 78),Z1557,Z2480,Z3613⟩,⟨Z932,(R u100 Z1855 100),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u21 Z1080 21),Z2020,(R u121 Z2936 121),Z4073⟩⟩,⟨⟨(R u79 Z334 79),(R u27 (R u11 Z1358 11) 27),Z2361,Z3325⟩,⟨(R u79 (R Z771 u75 75) 79),Z1608,Z2553,Z3668⟩,⟨Z993,(R u37 Z1880 37),Z2797,Z3992⟩,⟨(R u21 Z1133 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z3036 121),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨(R u79 Z346 79),(R (R (R Z1445 u76 76) u91 91) u124 124),(R u78 Z2368 78),Z3357⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3692⟩,⟨Z1008,(R u101 Z1891 101),Z2826,Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,Z2165,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u65 Z440 65),Z1507,Z2411,Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1734 u33 33) u36 36),(R (R Z2620 u59 59) u179 179),Z3755⟩,⟨Z1035,(R u101 Z1932 101),(R u120 Z2893 120),Z4021⟩⟩,⟨⟨(R Z139 u75 75),(R u120 Z1224 120),(R u100 Z2254 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z509 u76 76),(R u78 Z1538 78),Z2435,Z3550⟩,⟨Z904,(R u100 Z1798 100),(R u120 Z2680 120),Z3823⟩,⟨(R u85 Z1062 85),(R u37 Z1973 37),(R u57 Z2925 57),Z4043⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,(R u120 Z3304 120)⟩,⟨(R u78 Z709 78),(R u27 Z1571 27),Z2486,Z3639⟩,⟨(R u27 Z954 27),(R u100 Z1862 100),Z2770,Z3912⟩,⟨(R u85 Z1104 85),(R u100 Z2044 100),(R u121 Z2941 121),(R Z4084 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4128 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R Z374 u136 136),(R u21 Z1456 21),Z2372,Z3380⟩,⟨Z797,Z1654,Z2589,Z3699⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2837 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1204 u56 56),Z2169,Z3201⟩,⟨(R u12 Z473 12),Z1518,(R u79 Z2415 79),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1751 100),Z2642,Z3769⟩,⟨Z1040,(R u101 Z1937 101),(R u120 Z2900 120),Z4026⟩⟩,⟨⟨(R u12 Z158 12),(R u120 Z1228 120),(R u37 Z2284 37),Z3258⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1542 78),Z2450,Z3602⟩,⟨Z922,Z1808,(R u100 Z2689 100),Z3866⟩,⟨(R u85 Z1068 85),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4049⟩⟩,⟨⟨(R u78 Z291 78),Z1335,Z2343,(R Z3313 u124 124)⟩,⟨(R u78 Z718 78),(R u79 Z1587 79),(R Z2511 u33 33),Z3645⟩,⟨Z972,(R u100 Z1868 100),(R u120 Z2790 120),Z3981⟩,⟨(R u85 Z1111 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2945 121),Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u85 Z1169 85),Z2124,(R u121 Z3144 121)⟩,⟨Z392,(R u85 Z1475 85),Z2376,Z3412⟩,⟨(R u79 (R u78 Z807 78) 79),Z1658,Z2593,Z3706⟩,⟨Z1018,Z1905,(R u120 Z2841 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1215 120),Z2217,Z3208⟩,⟨(R (R Z484 u9 9) u14 14),(R Z1526 u14 14),Z2420,Z3521⟩,⟨Z883,Z1755,Z2647,Z3811⟩,⟨(R u21 Z1046 21),Z1957,(R u120 Z2906 120),Z4032⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1242 57),(R u37 Z2291 37),Z3262⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1546 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3609⟩,⟨Z927,(R u100 Z1846 100),(R u37 (R u21 Z2716 21) 37),Z3900⟩,⟨Z1076,(R u101 Z2000 101),(R u121 Z2933 121),Z4070⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z1339,Z2356,Z3321⟩,⟨(R u78 Z723 78),(R u79 Z1599 79),Z2547,Z3663⟩,⟨Z989,(R u37 Z1875 37),(R u120 Z2794 120),Z3987⟩,⟨(R u21 Z1130 21),(R u120 Z2053 120),(R u121 Z2980 121),(R Z4114 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4140,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178⟩,⟨Z403,Z1496,(R (R Z2404 u15 15) u43 43),Z3446⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u59 59) u179 179),Z3750⟩,⟨Z1026,(R u37 Z1910 37),Z2858,Z4015⟩⟩,⟨⟨(R u65 Z118 65),Z1219,(R Z2221 u75 75),Z3225⟩,⟨(R u78 Z502 78),(R u78 Z1532 78),(R u79 Z2426 79),Z3545⟩,⟨Z898,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u43 43),(R u60 Z2662 60),Z3817⟩,⟨(R u21 Z1052 21),(R u37 Z1961 37),(R u120 Z2910 120),Z4039⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1280 121),(R u101 Z2317 101),Z3294⟩,⟨(R u78 Z654 78),(R u27 Z1558 27),Z2482,Z3632⟩,⟨Z936,(R u100 Z1857 100),(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨(R u21 Z1081 21),Z2026,(R u121 Z2937 121),Z4074⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u78 Z2362 78),Z3327⟩,⟨(R u79 (R Z772 u75 75) 79),Z1609,Z2560,Z3670⟩,⟨Z995,(R u37 Z1885 37),Z2804,Z3995⟩,⟨(R u21 Z1140 21),(R u120 Z2057 120),(R u121 Z3037 121),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4125 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1154 u151 151),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R Z349 u69 69),Z1447,Z2369,Z3372⟩,⟨(R u12 Z794 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3694⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1892 101),(R Z2828 u56 56),Z4000⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2166,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1511,(R u79 Z2412 79),Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1735 u33 33) u36 36),Z2627,Z3756⟩,⟨Z1037,(R u101 Z1933 101),(R u120 Z2894 120),Z4023⟩⟩,⟨⟨Z141,Z1225,(R u100 Z2260 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 (R u11 Z566 11) 12),Z1539,Z2437,Z3551⟩,⟨Z906,(R u100 Z1799 100),(R u100 Z2683 100),Z3824⟩,⟨(R u85 Z1064 85),(R u37 Z1974 37),(R u57 Z2926 57),Z4044⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,(R u120 Z3305 120)⟩,⟨(R u78 Z715 78),(R Z1577 u15 15),Z2487,Z3641⟩,⟨(R Z959 u3 3),(R u100 Z1865 100),Z2771,Z3913⟩,⟨(R u85 Z1106 85),(R u120 Z2045 120),(R u121 Z2942 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4131 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨(R Z375 u136 136),(R u21 Z1458 21),(R u78 Z2373 78),Z3384⟩,⟨(R (R Z801 u14 14) u15 15),Z1655,Z2590,Z3701⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2838 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u56 56),Z2197,Z3205⟩,⟨(R u12 Z474 12),(R Z1521 u14 14),Z2416,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1752 100),Z2643,Z3773⟩,⟨Z1041,(R u101 Z1938 101),(R u120 Z2901 120),Z4027⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1229,(R u37 Z2285 37),Z3259⟩,⟨Z618,(R u78 Z1543 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨Z923,Z1809,(R u120 (R u100 Z2692 100) 120),Z3868⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),(R u121 Z2930 121),Z4066⟩⟩,⟨⟨(R u78 Z293 78),Z1336,Z2346,Z3317⟩,⟨(R u78 Z719 78),Z1588,(R u121 Z2516 121),Z3649⟩,⟨Z981,(R u100 Z1869 100),(R u120 Z2791 120),Z3982⟩,⟨(R u85 Z1112 85),(R u100 Z2050 100),(R u121 Z2977 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),Z2126,(R u121 Z3150 121)⟩,⟨Z400,(R u85 Z1484 85),Z2382,Z3417⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1692 65) 101),Z2594,Z3742⟩,⟨Z1020,(R u37 Z1906 37),(R u120 Z2842 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4161,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1216,(R Z2218 u75 75),Z3209⟩,⟨(R u78 Z491 78),Z1527,(R u79 Z2421 79),Z3522⟩,⟨Z894,Z1758,(R u60 Z2649 60),Z3813⟩,⟨(R u21 Z1048 21),Z1958,(R u120 Z2907 120),Z4033⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),Z3263⟩,⟨(R u79 (R u78 Z647 78) 79),Z1553,Z2465,Z3610⟩,⟨Z929,(R u100 Z1847 100),(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u21 Z1077 21),Z2009,(R u121 Z2934 121),Z4071⟩⟩,⟨⟨(R u79 Z331 79),Z1340,Z2358,Z3322⟩,⟨(R u79 Z764 79),(R Z1601 u91 91),Z2548,Z3665⟩,⟨Z990,(R u37 Z1876 37),(R u120 Z2795 120),Z3988⟩,⟨(R u21 Z1131 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2981 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4141,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z404,Z1500,(R (R Z2407 u15 15) u43 43),Z3447⟩,⟨(R u78 Z818 78),Z1712,(R Z2617 u179 179),Z3752⟩,⟨Z1029,(R u37 Z1911 37),(R u120 Z2887 120),Z4016⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1221 120),(R Z2222 u75 75),Z3226⟩,⟨(R u78 Z503 78),Z1533,(R u79 Z2427 79),Z3546⟩,⟨Z899,(R (R (R (R Z1789 u3 3) u33 33) u36 36) u43 43),(R u120 Z2674 120),Z3818⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u120 Z2911 120),(R Z4040 u43 43)⟩⟩,⟨⟨(R Z188 u76 76),Z1288,Z2325,(R u120 Z3298 120)⟩,⟨(R u79 Z656 79),(R u27 Z1560 27),Z2483,Z3633⟩,⟨(R u27 Z941 27),(R u100 Z1858 100),(R u101 (R u85 Z2745 85) 101),(R Z3908 u43 43)⟩,⟨(R u21 Z1083 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2938 121),Z4077⟩⟩,⟨⟨Z336,Z1431,(R u78 Z2365 78),Z3328⟩,⟨(R u79 (R Z773 u75 75) 79),Z1614,(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨Z996,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2806,Z3996⟩,⟨(R u21 Z1141 21),Z2064,(R u121 Z3039 121),Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
