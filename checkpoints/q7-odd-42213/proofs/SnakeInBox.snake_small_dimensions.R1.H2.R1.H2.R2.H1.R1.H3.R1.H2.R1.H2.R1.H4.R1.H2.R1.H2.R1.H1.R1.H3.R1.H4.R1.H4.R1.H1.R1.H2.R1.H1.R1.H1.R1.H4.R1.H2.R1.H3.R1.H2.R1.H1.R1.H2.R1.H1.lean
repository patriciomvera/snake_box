import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2754805 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449600047) (lf 52232641470535) (lf 1153060608667254972)) (node (lf 11745239183) (lf 12416622761) (lf 14967038159) (lf 3260747)) (node (lf 4093911067) (lf 55531042086981) (lf 68727060930637) (lf 17046986878)) (node (lf 783718705347707014) (lf 6376005711) (lf 9445818463007429755056) (lf 138554572243056))) (node (node (lf 2483200005) (lf 11216124826914660876304) (lf 1777876) (lf 141304359002353)) (node (lf 3025491222364862709779) (lf 8389107771) (lf 1876069) (lf 3342701)) (node (lf 270353) (lf 56630687883271) (lf 130307497500845) (lf 125356405981236)) (node (lf 128104984289445) (lf 8781650092566125265038) (lf 2056419) (lf 128104984289445))) (node (node (lf 2617434119) (lf 1466419) (lf 68725718605909) (lf 3244303)) (node (lf 3556941829) (lf 1564859) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 55528357437477) (lf 647245) (lf 140203907735783) (lf 14227865684)) (node (lf 1532077) (lf 131955422773452) (lf 17114783975) (lf 1532077))) (node (node (lf 2751537157) (lf 522450545680875540) (lf 138553297944780) (lf 3211569)) (node (lf 14429642887) (lf 1153025970829459632) (lf 132506789404901) (lf 14228414548)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 62129856716849) (lf 1925216)) (node (lf 15906250925) (lf 14430134419) (lf 9372081034554964132026) (lf 15906250925)))) (node (node (node (lf 1335429) (lf 11745419407) (lf 51682885648406) (lf 69827243532351)) (node (lf 1187857) (lf 4094124083) (lf 53332690051105) (lf 3227987)) (node (lf 4093911053) (lf 117111747289221) (lf 68726792429613) (lf 117659019165736)) (node (lf 22542605918217) (lf 5302181903) (lf 958515) (lf 22542605918217))) (node (node (lf 10000343173) (lf 11879702673) (lf 6376087635) (lf 141304291885296)) (node (lf 10403111059) (lf 8389107757) (lf 59930162274341) (lf 3285391)) (node (lf 1319057) (lf 127007486173319) (lf 1957999) (lf 138550545711156)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 1728691) (lf 6789194545579406164104))) (node (node (lf 11208302727) (lf 483379) (lf 68725987057749) (lf 3326245)) (node (lf 5704687637) (lf 2089151) (lf 61029808136231) (lf 126453501706256)) (node (lf 55528894341157) (lf 1679555) (lf 140203907735727) (lf 131955623329876)) (node (lf 1925295) (lf 1728595) (lf 8523849851) (lf 1925295))) (node (node (lf 139273) (lf 846777897163571364) (lf 53332690001999) (lf 3277119)) (node (lf 2214780937) (lf 1153024871049330848) (lf 131957033582820) (lf 1335392)) (node (lf 3154452519) (lf 3984911095072614285324) (lf 62129789599792) (lf 126459138850916)) (node (lf 12684992653) (lf 522464291522641940) (lf 68726792364093) (lf 12684992653)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 135804250415255) (lf 69827176415294)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 53332622934048) (lf 3318163)) (node (lf 414364153214615564) (lf 1026937276495052932) (lf 13429788191944442740780) (lf 15771959336)) (node (lf 22542538801160) (lf 14027448519) (lf 811091) (lf 22542538801160))) (node (node (lf 13221601413) (lf 132503030833321) (lf 14967087323) (lf 3227907)) (node (lf 1220629) (lf 12685058221) (lf 522476937181429796) (lf 3187075)) (node (lf 417827) (lf 5436399685) (lf 69826572574799) (lf 1597536)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 958549) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 12550824083) (lf 8389402717) (lf 3309863)) (node (lf 188435) (lf 12819341489) (lf 60480052314150) (lf 139647641436176)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 131407143362735) (lf 125358687682646)) (node (lf 1417261) (lf 6107619411) (lf 8523833403) (lf 1417261))) (node (node (lf 92918464454789) (lf 846777897163456660) (lf 69825364418639) (lf 3227973)) (node (lf 2147663880) (lf 1859779) (lf 1941739) (lf 15436374118)) (node (lf 56627600613383) (lf 14027432077) (lf 141303419347177) (lf 139653278580836)) (node (lf 1433647) (lf 119311307415701) (lf 563017030879117372) (lf 1433647)))) (node (node (node (lf 1089541) (lf 62125695672361) (lf 9076770979996205891734) (lf 9445881521099733975230)) (node (lf 1204243) (lf 9224227824150620029082) (lf 6913040483) (lf 3178861)) (node (lf 999903581619568782) (lf 6912925767) (lf 139104396091597) (lf 13087703092)) (node (lf 92919941079177) (lf 16040714439) (lf 2056439) (lf 92919941079177))) (node (node (lf 1105927) (lf 11879653521) (lf 1810525) (lf 3326211)) (node (lf 3556941843) (lf 1564735) (lf 130307497435301) (lf 10939924496)) (node (lf 1466531) (lf 5369282628) (lf 13503584177088541540430) (lf 16107724912)) (node (lf 385059) (lf 62128917192721) (lf 8389566517) (lf 385059))) (node (node (lf 1122313) (lf 270245118056103956) (lf 8389369933) (lf 3260715)) (node (lf 712727) (lf 17248526513) (lf 8781695141208057757862) (lf 12080930868)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 138552827412566)) (node (lf 7315267629) (lf 14430150867) (lf 16980598971) (lf 7315267629))) (node (node (lf 112161729912964) (lf 4161159206) (lf 140202699612375) (lf 3342663)) (node (lf 12550627475) (lf 5167947781) (lf 1941613) (lf 16107462768)) (node (lf 96218610196615) (lf 15906611405) (lf 9445818464107210014896) (lf 139653412798566)) (node (lf 4228243495) (lf 972894631594852500) (lf 1153060609606910172) (lf 4228243495))))) (node (node (node (node (lf 1161947396767268868) (lf 4058562945784431820814) (lf 52232641470487) (lf 2089087)) (node (lf 13892722831) (lf 12416614568) (lf 17114587351) (lf 3293515)) (node (lf 6241394715) (lf 55531042021381) (lf 68727060930605) (lf 98967321215016)) (node (lf 1035923583015338118) (lf 7449747535) (lf 1007733) (lf 139654083887216))) (node (node (lf 4630683653) (lf 11879702697) (lf 1794139) (lf 17249067261)) (node (lf 10134659219) (lf 4094074925) (lf 59930162520133) (lf 3211631)) (node (lf 794657) (lf 12027736550504854511622) (lf 139104127393965) (lf 126455917625396)) (node (lf 101716168319113) (lf 1712209) (lf 2056403) (lf 101716168319113))) (node (node (lf 4764917767) (lf 434227) (lf 6241869909) (lf 3178789)) (node (lf 5704425477) (lf 17114325179) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 29139809902597) (lf 745549) (lf 132507192058063) (lf 125358553464916)) (node (lf 1925293) (lf 114912791199888) (lf 17114783959) (lf 1925293))) (node (node (lf 73733) (lf 99517816152213) (lf 1826911) (lf 3244337)) (node (lf 117657878806662) (lf 1153025970829459616) (lf 128108608659625) (lf 14362001443)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 62129722499121) (lf 16107044960)) (node (lf 12684992677) (lf 1744981) (lf 2072701) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 47834259308566) (lf 69826438225983)) (node (lf 26940249612297) (lf 8254890043) (lf 53332689952801) (lf 3277139)) (node (lf 6241624097) (lf 125908377182341) (lf 13429788193594314358860) (lf 11275075624)) (node (lf 26940786663433) (lf 7449862223) (lf 1007715) (lf 26940786663433))) (node (node (lf 11074084997) (lf 16174686383) (lf 8255168603) (lf 3162371)) (node (lf 12013723795) (lf 12685107381) (lf 522476937181675588) (lf 3309935)) (node (lf 1335331) (lf 127008023044231) (lf 69826572574823) (lf 139650057355316)) (node (lf 8560118009301034123428) (lf 6510223437) (lf 1126035161941164210) (lf 8560118009301034123428))) (node (node (lf 13355786375) (lf 417811) (lf 6510321749) (lf 3162407)) (node (lf 117110136283283) (lf 17114325179) (lf 60480052543558) (lf 15771762704)) (node (lf 55528894275589) (lf 1794253) (lf 132507191861423) (lf 138552693194836)) (node (lf 1532067) (lf 5839167571) (lf 8389615707) (lf 1532067))) (node (node (lf 2751602697) (lf 846777897163571348) (lf 69825498701911) (lf 3309887)) (node (lf 2214764553) (lf 1614019) (lf 128108541542568) (lf 15301640227)) (node (lf 56628003282983) (lf 14027432133) (lf 62129655382064) (lf 15772450916)) (node (lf 15906349229) (lf 522468140014665748) (lf 563017031416119388) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 1450033) (lf 9076798002144061571270) (lf 69826371108926)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 53332622835744) (lf 3195235)) (node (lf 14966595727) (lf 1630279) (lf 139104396091621) (lf 131952670539816)) (node (lf 26391030841352) (lf 14966989007) (lf 811059) (lf 26391030841352))) (node (node (lf 11074183301) (lf 11879686289) (lf 16846135515) (lf 3252619)) (node (lf 172051) (lf 16980091061) (lf 125909316706469) (lf 3219847)) (node (lf 811043) (lf 4765294601) (lf 69826572574767) (lf 15302418532)) (node (lf 8560118009301034107016) (lf 7584096337) (lf 958517) (lf 8560118009301034107016))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 68725718556749) (lf 3162411)) (node (lf 5838659603) (lf 12819308721) (lf 135805189808295) (lf 11274616867)) (node (lf 99517413531813) (lf 1925327) (lf 140203773255855) (lf 126458199326806)) (node (lf 3288703013) (lf 5839151123) (lf 13946306041455445753914) (lf 3288703013))) (node (node (lf 79174032212100) (lf 4228276247) (lf 12913153249393756520526) (lf 3293509)) (node (lf 2147647496) (lf 1613893) (lf 1958123) (lf 1925155)) (node (lf 6912598055) (lf 14832738501) (lf 141303419314385) (lf 15772467302)) (node (lf 3288719399) (lf 121510330671253) (lf 563013732344234044) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 62125695639569) (lf 9076798002144061472918) (lf 9445881521099197104318)) (node (lf 1543675923) (lf 1548349) (lf 1594330349893869602) (lf 3195245)) (node (lf 999903581619536014) (lf 5839052807) (lf 139104396091565) (lf 116560312827956)) (node (lf 128104447402149) (lf 13893165199) (lf 2023651) (lf 128104447402149))) (node (node (lf 1543577607) (lf 16174686377) (lf 53332555817045) (lf 3350935)) (node (lf 172037) (lf 8523341883) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 1859747) (lf 4698177544) (lf 13503521126143398363182) (lf 16913031292)) (node (lf 1342104577880981538) (lf 101553901350691461298487312) (lf 7852564565) (lf 1342104577880981538))) (node (node (lf 2751537159) (lf 522450545680990244) (lf 139103053766869) (lf 3309867)) (node (lf 5838659603) (lf 17248526497) (lf 9076843046387410583718) (lf 1597475)) (node (lf 125905424130181) (lf 1679437) (lf 1974385) (lf 139652339056726)) (node (lf 4094009381) (lf 14698586323) (lf 17114816731) (lf 4094009381))) (node (node (lf 1216014781417381894) (lf 4161159190) (lf 14967070935) (lf 3162443)) (node (lf 14698111123) (lf 6778691653) (lf 68727060930661) (lf 16912449571)) (node (lf 127005338443943) (lf 15906480269) (lf 8892402629997261095088) (lf 16108052592)) (node (lf 3154436111) (lf 990909030104334484) (lf 1153060609606910140) (lf 3154436111))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 52232641372183) (lf 69827243663455)) (node (lf 113811198713999) (lf 1531963) (lf 17114587343) (lf 3342667)) (node (lf 4093911061) (lf 11953940565911115702276) (lf 62129722466349) (lf 13087604776)) (node (lf 1384489) (lf 6375989319) (lf 958563) (lf 139654889193596))) (node (node (lf 4630814725) (lf 97318524493969) (lf 6376104027) (lf 17249067249)) (node (lf 10403094675) (lf 68723570810925) (lf 59930162520101) (lf 3244399)) (node (lf 6509830161) (lf 127008023109831) (lf 8855504637150434525356) (lf 15772057652)) (node (lf 128104447385737) (lf 6510223439) (lf 2056371) (lf 128104447385737))) (node (node (lf 4765048839) (lf 3959857203) (lf 8389369947) (lf 3227941)) (node (lf 5704687637) (lf 1564847) (lf 1892455) (lf 9664462864)) (node (lf 55528894308389) (lf 181425459019852) (lf 132507192058031) (lf 126458065109076)) (node (lf 1433763) (lf 131955422773392) (lf 16577781975) (lf 1433763))) (node (node (lf 2751537157) (lf 101716973625493) (lf 53332690034775) (lf 3326257)) (node (lf 2214780949) (lf 1153025970829394080) (lf 132506789404841) (lf 14362632278)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 62129789829200) (lf 16912449632)) (node (lf 11611185293) (lf 522468140014780484) (lf 68727732019293) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 51682885550102) (lf 69827176546398)) (node (lf 2951623176328392572936) (lf 4228341787) (lf 53332555735073) (lf 3211615)) (node (lf 6241296397) (lf 954875284410613892) (lf 13429734148748914294828) (lf 125355600674856)) (node (lf 26940786647049) (lf 7449731087) (lf 1007699) (lf 26940786647049))) (node (node (lf 13221568645) (lf 132503030849681) (lf 6376087579) (lf 3187075)) (node (lf 14161240211) (lf 16980091067) (lf 522476937181675556) (lf 3342703)) (node (lf 303139) (lf 963883583311200390) (lf 62129856897103) (lf 14228676692)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 1024117) (lf 8560081976655523119240))) (node (node (lf 10134610055) (lf 12550840499) (lf 68725987057741) (lf 3211559)) (node (lf 117110136283269) (lf 17114325167) (lf 60480052543526) (lf 131951059927056)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 140203773452495) (lf 139652204838996)) (node (lf 1925307) (lf 6107603027) (lf 8389615675) (lf 1925307))) (node (node (lf 335881) (lf 828761849185206420) (lf 69825498701903) (lf 3350935)) (node (lf 2147663892) (lf 1630403) (lf 131957033582760) (lf 15302156388)) (node (lf 2751782919) (lf 14832771277) (lf 132507192107241) (lf 131956697071716)) (node (lf 15906218125) (lf 121510599237829) (lf 563017031416119356) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 26941189333009) (lf 8191327264458147414166) (lf 9445881521099734106334)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 53332488618016) (lf 3228003)) (node (lf 855771900466610318) (lf 5839118407) (lf 132507057823949) (lf 138549740404776)) (node (lf 26391030824968) (lf 16040730831) (lf 679987) (lf 26391030824968))) (node (node (lf 13221666949) (lf 16174686381) (lf 14832853147) (lf 3260675)) (node (lf 3556941843) (lf 16980091053) (lf 130307766132901) (lf 3342715)) (node (lf 1351843) (lf 5436399625) (lf 69826438291535) (lf 15436636262)) (node (lf 385069) (lf 6510223377) (lf 8389566565) (lf 385069))) (node (node (lf 13356032135) (lf 1482805) (lf 6241820749) (lf 3195179)) (node (lf 188423) (lf 17248542905) (lf 9076870068535266394310) (lf 11275624488)) (node (lf 125905692598437) (lf 1794243) (lf 8855513644349823500462) (lf 15772336214)) (node (lf 4094042157) (lf 6107586579) (lf 17114833147) (lf 4094042157))) (node (node (lf 92368171745412) (lf 3422871575) (lf 12913288357932669026382) (lf 3342661)) (node (lf 1269787) (lf 5704884293) (lf 1925347) (lf 1925283)) (node (lf 6912532487) (lf 15906480325) (lf 141303419314353) (lf 131956831289446)) (node (lf 4228259887) (lf 990910679573217476) (lf 141304224653533) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 3422724115) (lf 4094124085) (lf 15504023779) (lf 3244397)) (node (lf 999903581216882830) (lf 6912794631) (lf 139104127590605) (lf 117659824472116)) (node (lf 128104984289447) (lf 16040845519) (lf 2023635) (lf 128104984289447))) (node (node (lf 2617319431) (lf 132503030800529) (lf 68725987057755) (lf 3244301)) (node (lf 434197) (lf 8523341871) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 1351717) (lf 5369282568) (lf 13503584177088541343790) (lf 17047249022)) (node (lf 1433773) (lf 132505178595473) (lf 7852564533) (lf 1433773))) (node (node (lf 73735) (lf 522450545680990228) (lf 139103053717709) (lf 3326251)) (node (lf 5838659591) (lf 17248493745) (lf 9076870068535266164902) (lf 1597603)) (node (lf 125906229502117) (lf 5436448837) (lf 62129856946257) (lf 15301640288)) (node (lf 7315234853) (lf 14295916691) (lf 17114816699) (lf 7315234853))) (node (node (lf 1216014783430647814) (lf 3355754518) (lf 17114587355) (lf 3195211)) (node (lf 119859250946194) (lf 5704818693) (lf 62129722662989) (lf 16912769148)) (node (lf 127004935774343) (lf 1695823) (lf 9445818464107209818288) (lf 16913358972)) (node (lf 7449468967) (lf 990910679573102740) (lf 1153060609606779068) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 51682885648454) (lf 69827243663423)) (node (lf 11745222791) (lf 4228358203) (lf 53332690051153) (lf 3178833)) (node (lf 6241394709) (lf 125908377247941) (lf 68726792429645) (lf 116559507521576)) (node (lf 26940786663461) (lf 7449731143) (lf 958547) (lf 26940786663461))) (node (node (lf 9463472261) (lf 132503030849705) (lf 6241869907) (lf 17249050865)) (node (lf 14161191059) (lf 8389107765) (lf 55531981545509) (lf 3260783)) (node (lf 6509830161) (lf 118211393151111) (lf 9298240007368015970476) (lf 131953475846196)) (node (lf 128105521160329) (lf 7583965263) (lf 1859763) (lf 128105521160329))) (node (node (lf 10134560903) (lf 3557187603) (lf 53332555767885) (lf 3309861)) (node (lf 3556941829) (lf 17114325167) (lf 56631493189671) (lf 125353990062096)) (node (lf 55528088969221) (lf 1695949) (lf 140203907735759) (lf 15772319828)) (node (lf 1532079) (lf 131955422757008) (lf 2056315) (lf 1532079))) (node (node (lf 2751602697) (lf 103915996881045) (lf 69825498701915) (lf 3244351)) (node (lf 1543675913) (lf 1153025970560958624) (lf 132506789388457) (lf 786467)) (node (lf 1368103) (lf 7315628109) (lf 62129789829168) (lf 17046683744)) (node (lf 15906218149) (lf 522468140014780436) (lf 68727329366077) (lf 15906218149)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 119311441649815) (lf 69827176546366)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 53332622934096) (lf 3244383)) (node (lf 270233571573268492) (lf 1026932878448541828) (lf 13429788193594314162220) (lf 126455112319016)) (node (lf 26391030841380) (lf 4058707078566841466894) (lf 1007667) (lf 26391030841380))) (node (node (lf 11074117765) (lf 11879686313) (lf 4501428942933745877018) (lf 3195139)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 522473088689405988) (lf 3252619)) (node (lf 319523) (lf 1035941177349128326) (lf 62129856897071) (lf 14362894422)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 958565) (lf 8560118005452542083208))) (node (node (lf 13355835527) (lf 12148170899) (lf 6510321741) (lf 3227943)) (node (lf 1237015) (lf 12819341497) (lf 56631426072614) (lf 138548129792016)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 140203773452463) (lf 14362083414)) (node (lf 1053944579064430754) (lf 5704933395) (lf 8523833435) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 69825364451415) (lf 3178821)) (node (lf 1476558856) (lf 1728707) (lf 131957033566376) (lf 15435874339)) (node (lf 6912548903) (lf 15906513101) (lf 132507192107185) (lf 138553766936676)) (node (lf 8707709976289488437388) (lf 121510599237781) (lf 563017031415988284) (lf 8707709976289488437388)))) (node (node (node (lf 873787397950718084) (lf 62125695688745) (lf 9076798002144061571222) (lf 9445881521099734106302)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 1859683) (lf 3309923)) (node (lf 999903581619568790) (lf 6912860231) (lf 132507057823917) (lf 139649252048936)) (node (lf 97318121824421) (lf 14966972615) (lf 549502932790951986) (lf 97318121824421))) (node (node (lf 13221798021) (lf 132503030833297) (lf 14698569883) (lf 3293443)) (node (lf 5704425491) (lf 139100905971885) (lf 128108474179749) (lf 9663963152)) (node (lf 1368227) (lf 5436383241) (lf 69826438291503) (lf 1925315)) (node (lf 483373) (lf 7583965201) (lf 8389566549) (lf 483373))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 8389369941) (lf 3244331)) (node (lf 5838659591) (lf 17248542897) (lf 9076870068535266394278) (lf 12080021539)) (node (lf 99517145063557) (lf 1925339) (lf 9372026984762365821102) (lf 131955757547606)) (node (lf 3288702989) (lf 12470404365078758055954) (lf 16980599003) (lf 3288702989))) (node (node (lf 9887797121270329483268) (lf 4228177943) (lf 12913288357382577635406) (lf 3211591)) (node (lf 6107389979) (lf 6778626117) (lf 2056427) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 9445818464107210014928) (lf 138553901154406)) (node (lf 7449485359) (lf 990910679573217428) (lf 141304224653501) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 11216124826914795126800) (lf 1777878) (lf 9408965512754617893054)) (node (lf 5570207763) (lf 68723570860085) (lf 8634112179769926238370) (lf 3309933)) (node (lf 1318945) (lf 56630687948871) (lf 139104127590573) (lf 12080382004)) (node (lf 128105521160359) (lf 16040714383) (lf 2023603) (lf 128105521160359))) (node (node (lf 4764803079) (lf 16174686353) (lf 6510321755) (lf 3211535)) (node (lf 696341) (lf 1432213954964701230) (lf 1044961022799544484) (lf 13087408144)) (node (lf 29140078370853) (lf 5369266184) (lf 13503584176538181550126) (lf 117661971955796)) (node (lf 1417379) (lf 132505178579089) (lf 7852433461) (lf 1417379))) (node (node (lf 2751537159) (lf 522446697188851732) (lf 121510666338508) (lf 3178801)) (node (lf 14429642899) (lf 855787295642878112) (lf 9076870067985174806694) (lf 14227767331)) (node (lf 125906229436549) (lf 6241787981) (lf 62129856946225) (lf 15435874400)) (node (lf 7315365933) (lf 14698602707) (lf 16846119099) (lf 7315365933))) (node (node (lf 9731956871) (lf 4161060886) (lf 140202699579599) (lf 3244363)) (node (lf 2214813717) (lf 6778560517) (lf 62129722662957) (lf 17046683683)) (node (lf 127005338427527) (lf 5436465223) (lf 9445818464106941382832) (lf 17047576702)) (node (lf 4228243471) (lf 1761367) (lf 1139548160517701820) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101a3c3c319080d 0x18423c4c31f08d2 0x16341f2478b8b92 0xb1c0e7478d8bd6) (w 0x1634308478f8586 0x16fc062825c8f23 0x11fc20947938486 0x164c13e47958b86)) (q (w 0xc642064797899e 0xaf40b482788f33 0x190c32b814f0376 0x18ac318862d0c66) (w 0x169c26b479b8006 0x364076479d8b3e 0x1e862c7827a8f3f 0x9ea3d1c5950811))) (q (q (w 0x17542fc47a58486 0x1ea61e583e68f4f 0x106a3d5c5c90bdd 0x97220ac4150b3a) (w 0x144c390441b817a 0x17e23d6c7270e52 0xb140e747af8b32 0x126426547b18582)) (q (w 0x175431185fc8f67 0x1ede359867c8f6b 0x18623dcc2b30f69 0x164425747bb8592) (w 0x1efe2e4860c8f7b 0x18323e0c24304bd 0x1f1620387c38b1a 0x112c1f5c5b107d5)))) (q (q (q (w 0x1f262e4860e8f8f 0x73a3e5c5d50bf5 0x4d40a981590ed6 0x1f3e0be80568f9b) (w 0x73a3e8c59f04d5 0x16cc3e047d3845e 0x1f5e00e801b0fab 0x7ee0ff81fb04f1)) (q (w 0x7fe130858904b1 0x17ea12cc5130c01 0x59c13c42618b4a 0x196c34886828fb3) (w 0x73a3edc1bb068a 0xab415a84f30a92 0x32c127826a8fbb 0xe241c687c48fbf))) (q (q (w 0x1f1611d82e0871b 0x19723f0c2b30bf9 0xfa232ec1bb0c76 0x164c25747e38796) (w 0x1f9e2ec81ce8fcb 0x124a3f4c223045e 0x146430047eb88c6 0x1fbe24c84ae8fdb)) (q (w 0x1f8a3f8c4f90c01 0x173c30847e38b62 0x29605281148fe7 0x6ea3fac59507d1) (w 0x14ac309465b8cb6 0x126429584ca8fef 0x114415385ee8ff3 0x16aa3fec5b90ff7))))) (q (q (q (q (w 0x1edc35145df8bbe 0x200629d87ff868a 0x1852401c2f30671 0x1abc31848058baa) (w 0x20260018657100f 0x149c0f081e70365 0x17dc1f882709017 0x17de0ac84bd097e)) (q (w 0xfea406c2b7039d 0xabc406480f8872 0xc403867e901b 0x90c12d4807868a) (w 0x204e2c584ac9023 0x18e240ac24304f1 0x93c05746398c76 0x205e2c884aa8c77))) (q (q (w 0x17242f5481987ca 0x20762c883e89037 0x12ba40fc5d70b55 0xecc24a4821828a) (w 0x20962ee81ce9047 0x3c2413c0d90819 0xee42494829819e 0x20b617d83e49057)) (q (w 0x16dc25e84f90bd5 0x18cc3188002905f 0x18ce1e185768c63 0xcea2efc3df0bbd) (w 0xbec390483180da 0x20d627c857a9067 0xfaa41bc3650bd5 0x5ec0e748398162)))) (q (q (q (w 0x1b41d9833c9077 0x1f0606287c0907b 0xce2404c8090375 0x195c0dd483f8766) (w 0x21062c982788caf 0x210e1f3858d0bd5 0xd12422c58b0955 0xaac0e7467f8cfe)) (q (w 0x21262c685ee908f 0xbec19c484b87ca 0x213e3fa825e909b 0x97a428c1e304d5) (w 0x9ba429c5bf018a 0x1a435d48558482 0x147c25e485780da 0x216e2c7861090b3))) (q (q (w 0xa42ec44707c9 0xf9a315c62d0c56 0xa6c16f462d8896 0x2186225849090bf) (w 0x2092431c1230921 0x19c361482589ee 0x219e06a80f090cb 0x3b2434c12905bd)) (q (w 0x175430b486b8162 0x21be09486c290db 0x9f2438c06301e5 0x10e41fb48738486) (w 0x165413e48758162 0xc2c25f48778816 0x16d427d85ea90f3 0x21f606080f290f7)))))) (q (q (q (q (q (w 0x105a43fc1450321 0x163c2f7488188c6 0x1b443f488384ba 0x1c242358716910b) (w 0x16fc22587a8910f 0xdc41e047a98192 0x16aa1b8c095011e 0x17b214ac297052a)) (q (w 0x1a3214bc503054a 0x11dc3dbc3450f6e 0x211e15888469113 0x12f2445c0670d89) (w 0x164c256488d89f2 0x15e2448c25f111f 0x64a449c57f06de 0x1644265489580da))) (q (q (w 0x211a44cc40b112f 0x226e17382e30452 0x183244ec0810129 0x115c1f3489f8a56) (w 0x228e2a781ce9143 0x16ec17d87bd07d1 0xacc3be8846914b 0x22a617984c0914f)) (q (w 0x17ba455c4990999 0x22b62db85c908ae 0x155a457c13d04e1 0x14dc3ed48b18732) (w 0x164426748b38a6a 0x22de29584cc916b 0x132a45cc22b05cd 0x8d43d848bb8b16)))) (q (q (q (w 0x17b245ec2e305d2 0xc4c26f48bf89f6 0x230e27d84b09183 0xb9a462c3b7067d) (w 0xac442387b1040a 0xba411987b0918f 0x20410848c985c6 0x231c3d882291197)) (q (w 0x231e46482b1108e 0x2c42fe85a504d5 0x23361f283e90872 0x233e24c8319099d) (w 0x102a3d5c5ad0f55 0xac13848d1916a 0x2c445748d38052 0xc6445a8406915f))) (q (q (w 0xf2c2d683e6916b 0x16c43a548d588ae 0x144c2fd48d78b5a 0x236e18c840a91b3) (w 0x228246ec04b09b5 0x118c3c548a18b62 0x238601684be91bf 0x9a244ec2d91139)) (q (w 0x169c13648e38b4e 0x239e2e284de91cb 0xa474c37b00f1 0x170426b46398c72) (w 0x13842e284da91d7 0x1ac19f48ed893a 0x23c61db856a91df 0x23ce3c1821b0da1))))) (q (q (q (q (w 0x46a47ac31909a1 0x57c13648f78102 0x2146428826c91f3 0x133a47dc52b0acd) (w 0x171c2fd48fd8932 0x209430b48ff89f2 0x1b0410d87489203 0xad415681ce9207)) (q (w 0x241e24e84d4920b 0x187430c85491049 0x9ec15c86189213 0xba2485c58f0b8e) (w 0x1302486c2b1046a 0xb2c30c490f8b42 0x1872488c825039e 0x1dba30dc61b0b32))) (q (q (w 0x7940b1461d85f6 0x94a489c135005e 0x13dc2f042538272 0x156627985588bc3) (w 0xcba2aac4f30aa9 0xbc424f432f85da 0xcb6176832c893f 0xc3a186c2eb0619)) (q (w 0xbac188430f85d6 0x60609b81808623 0x155a0c1c1370305 0x13c4292455789e6) (w 0x149e27885268a4b 0x5820b1c13502c5 0x4d40b24161826a 0x22c627988b082cb)))) (q (q (q (w 0x5320bbc12f02ed 0x4b40a7414d825a 0x5460968150829f 0x20823e0c5bf0f81) (w 0x13c440548218b7a 0x232609488c89017 0x231a1c6c4710719 0x4b43cd48c78252)) (q (w 0x18de31b80028f37 0xa317c62f0005 0x194c0dd40038c6a 0x194e32a81ba8c6b) (w 0xd120ddc6590375 0x19f41a246558cf6 0x19ee34083448cb3 0xd1233ec6830689))) (q (q (w 0x1a241eb43458d0a 0xf5e34583d68d03 0x126a341c6950935 0x1a5c24d46858d26) (w 0x174e35a85d28937 0x18d2325c6b10c95 0x1ac432a46358d62 0x1a26359869a8cab)) (q (w 0x194a317c6b30c5d 0x1acc32c46538d66 0x1a1635986848cb3 0x193a322c6af0c89) (w 0x1abc338464f8d5e 0x1a0635786808ce3 0x1a9a341c6af0d05 0x1aa4001468b8d52))))))) (q (q (q (q (q (q (w 0x6ee35481ba8007 0x19ca33dc6a90cf5 0x1a4431b46738d22 0x19f6348867c8c6f) (w 0x1992324c66d0c91 0x1cdc00b46658cda 0xd3e1a780168cdb 0x5a177c2ef002d)) (q (w 0x1b6c00b42eb85d6 0xbb617680168d23 0x5a178c2f1002d 0xd5400b43498692) (w 0x1a4e382801686ab 0x5a34ac733002d 0x1cec00b46978e5a 0x1a9e39e80168d37))) (q (q (w 0x5a354c739002d 0x1cd400b46af8e5e 0x1ace39880168d63 0x5a35ac719002d) (w 0x541ac40178d7e 0x1afe36e8358802b 0xd62005c00b06b1 0x1bd435f40118022)) (q (w 0x19b637a866c86b3 0x1a4224fc13b093d 0x4ec17846918256 0x126e099849a85e3) (w 0x1a0a342c1330d09 0x1b5434946838266 0x1a5637686948d27 0x1a6a34bc6e10d2d)))) (q (q (q (w 0x1c04353469b8dfa 0x1aa637c86a88d4f 0x1ac2357c6e50d5d 0x1ba435946b18de2) (w 0x1ad636c86b48d7f 0x97a00bc6b9002d 0x51444846b98b26 0x1b760a284b08db7)) (q (w 0x1c160a287e504b5 0x1c6612382451011 0x1cb60ff825d0286 0x9b4428802b02c5) (w 0x1c162de87048057 0x17f2397c5b5117d 0x972398c52503d6 0x93c13647338486))) (q (q (w 0x16bc3a1473582b2 0xd943ed47378b62 0x1ce625684af03b2 0x18c239dc3190e45) (w 0x102420683d30636 0x1c9c29587228e7b 0x22fe0ab826c9123 0x1dba398c7310bf1)) (q (w 0x1c8248ac5ad0b5e 0x96a48bc5af0b66 0xfea48cc1450b7a 0x14a4307491b85e6) (w 0x247e120827a923b 0x17aa490c03304d1 0x248e2da84ad0b16 0x24961e783cd100d))))) (q (q (q (q (w 0xcfa493c0bf07d5 0x2fc07949298766 0x24b61d784949257 0x9c4497c13d095d) (w 0xfac1f280b10b22 0x79c29249318b76 0x24d602d89249267 0x9a4499c3791265)) (q (w 0x16642cf85fb0bfa 0x1fd63fa825c926f 0x18042fe81e10fcd 0x24e62ea86188fcf) (w 0x24ee1198229039d 0xb7a49ec0d10c61 0x1b4079493f8572 0x14ac0b784cc9283))) (q (q (w 0x13bc3ce49438932 0x195c2e8860f0a52 0x5a4318826f0e8a 0x51c0b3816f04ee) (w 0x35404d813d0282 0x1b407881950326 0x1b7c3a181850162 0x196a4a2c74d0ab6)) (q (w 0x9dc15d818f0282 0x119c3f94947857a 0xea41d783448fe7 0x11b427e83449293) (w 0x1fcc4a484930ad6 0x34431c8637128e 0x3cc076806100b6 0x1d3436f8743128a)))) (q (q (q (w 0x251e2e7842e928b 0x25124a5c24b0141 0x173c30649458246 0x253e27e8564929b) (w 0x15844a484671299 0x182c4a78344929b 0x2534249846d08ce 0x19724a6c2bb0cba)) (q (w 0x15844a4860f0ba2 0x2ec07949518fe6 0x3440c5863112a7 0x92413d827901aa) (w 0x113c33e867f0cb6 0x254424a849308da 0x48c4a6c94d0fe6 0x1d0c4a282170432))) (q (q (w 0x22aa4aac74d0dbe 0x188c4aa495782de 0x3c413b819292ab 0x201e068880692b3) (w 0x124429484630c29 0x17f427c84390ace 0x25142e185d50f96 0x13bc26b49458246)) (q (w 0x61c256849712b7 0x20224aec18502ce 0x64413c81470492 0x14a42af895c92bf) (w 0x23fc307495d8ab6 0x17144ae48ff8aca 0x1cdc3a1816f0e8a 0x257c0c684ac92bb)))))) (q (q (q (q (q (w 0x9e406a80d10b26 0x1d0c2af895d04fe 0x86410b87370dbe 0x23fe4a888fe92bb) (w 0x257447f82c90e99 0x84c36f82e50572 0x240c0948219042e 0x1cfc4aa855b128a)) (q (w 0x4b40c748ff8566 0x37c0574903825e 0x4a436340af87c2 0xf9c0308934928b) (w 0x24d622580bf01e6 0x12524a8c3a9075e 0x39413d49558896 0x39448f826e92bb))) (q (q (w 0x1a7c288491f8162 0xd941f5495f8cfa 0x258e06a863892c3 0x3cc07880c3016e) (w 0x34405b80ec92cb 0x18402d863892cf 0x25964b3896512d3 0x18e412480d104f5)) (q (w 0x5040b681690cba 0x25ae0ca8193028e 0x3444b6c24b04f5 0x25bc4b4896a92df) (w 0x25ae21d83e492d3 0x12424b8c06d12b1 0x25d621d897388ce 0x25de2e184831271)))) (q (q (q (w 0x14924bcc5c31271 0x9ea4bdc5fb06f2 0x17642fe497d8b2a 0x2606041809292ff) (w 0x25e2496c4471259 0x188c24189838592 0x25ce21f8972930b 0x18e24c3c37700f1)) (q (w 0x63c0ca816d00c2 0xd144b4895f03ba 0x124c21f844f0716 0xecc2b58569092a) (w 0x240c2f1897112de 0x2cc07649698246 0x5bc267497181a2 0x262e164861a9313))) (q (q (w 0x1b40ca498d88c6 0x26461bc85fc931f 0x12524c9c0b30c6d 0x24b422589350752) (w 0x654254856a8753 0x24b603683b3067e 0x9e24cac5bb0751 0xbec19f49978b1e)) (q (w 0x5b413e499980da 0x2c00886a69337 0x188c49c499d8efe 0x268627c8564933f) (w 0x188c4d1c2c905c9 0x12b437549a58eb6 0x25444d3c12d0266 0x23fc4b489550ac6))))) (q (q (q (q (w 0x24f247fc1230e6e 0x1b4078493d81aa 0xbcc058880e92ab 0xecc19f80f3092a) (w 0xb2449c480f80da 0x93c2d549a98c46 0x26b61ec880e9357 0x1b8c10c82171299)) (q (w 0x84c4d68751134a 0x253609188ff12d2 0x48c4a689ad10dd 0xacc47f89690436) (w 0x3c405d896290df 0x125247fc0f312e2 0x19744a4494d8892 0x17ac24a85cb0516))) (q (q (w 0x112449149638be6 0x4b437586fb09f6 0x25464a8849492d3 0x48c4b489150751) (w 0x48c22889628753 0x1d2c3a186df09f6 0x86410b89150752 0x6ec33443a990de)) (q (w 0x1dba4b4c287057e 0x25424cac903132a 0x245409189950892 0x25461d4890310de) (w 0x1d0a4cac4510bd5 0xea61d48951125a 0x203a4a8c0b107ed 0xb92407c3d90246)))) (q (q (q (w 0x172c44449a58572 0x12524d6c7ab0bde 0x48c22889630ac6 0xea640783a892c7) (w 0x17ba407c2490b2d 0x187a4d7c2a10b9a 0x8644b149b18b86 0x1d6449686e3042e)) (q (w 0x21bc48a83a90ea2 0x7d40fb860e8753 0x24b631187ca90df 0x258e30785290af9) (w 0x24b428d878f12f1 0x26d605880f29367 0x16c07880410321 0x143c3448660936f))) (q (q (w 0x1a260ec8361043e 0x26e632a86990a1d 0xb924ddc0610321 0x7644dc49bd8f62) (w 0x7cc4cb886e937f 0x114191499783ea 0x74c39c81910932 0x19dc4cb821f036e)) (q (w 0xe1423386590cc2 0x270631289a28e73 0x270e10f86350cbd 0x1a1a4e2c0230961) (w 0xaec13c46878caa 0x27260ec850e938f 0x20124e3c249138d 0x62c13e49cb8c42)))))))) (q (q (q (q (q (q (q (w 0x3ca4e7c0f1139b 0xbfc41849d18046 0x3541a287390c72 0x1b407980f10136) (w 0xeac23383810b5e 0x265c34489a70e73 0x18e24e9c3b50b5e 0x7cc3508191028e)) (q (w 0x764344850f0372 0x165c09e885493ab 0x75408849d7895a 0x6440f9821f03ae) (w 0xbfc3178661094e 0xc8c31c867883af 0x75c2588831028e 0x10b421589d70932))) (q (q (w 0x27544d388890852 0x3c4058809b01aa 0xe042d7806d01e6 0x274c1da83ab0566) (w 0x25e20ebc491092a 0xea40eb49d38c42 0xed439c41d78246 0x27024eac6fb0e73)) (q (w 0xb2409489090562 0x84c31283b50d9e 0x27543c285c30dfa 0x124423181d70f02) (w 0x75e1d48123092a 0x141c10f86650689 0x11b42f5886f03aa 0x16bc2e487ab08ce)))) (q (q (q (w 0x7d40f9827e93ab 0x276e0fa827893b3 0x2776097812d0321 0x12541d483b513a9) (w 0x277e0ea85f293ab 0xc0440c49e18a12 0x1b44ee49e38a0e 0x27844d789c293bb)) (q (w 0xc8c41849e18b5e 0x3544ab86390cf2 0x64406881470952 0x172c2f5806d01e2) (w 0x19e61c085af1112 0x12524f2c1291381 0x21142f546798cf2 0x19e24f3c50706ba))) (q (q (w 0x279c4f081f703e6 0x27742d78123092a 0x48c24a89d5076a 0x75e43181d70752) (w 0x273a33cc043099d 0x1984124862f01aa 0x1dda4f4c21f1386 0x30c07949eb8a82)) (q (w 0x126425649ed80c2 0x24924f8c5af13df 0xc061f383eb0602 0x132a4d9c2b31365) (w 0x27424f9c3850716 0x26c31c49d180c2 0x6340a380f301e2 0x19e6020867893eb))))) (q (q (q (q (w 0x6342c986890959 0x27de07889cf13b2 0x87c0fa885504f1 0x61c0a386310cc6) (w 0x1e1242ac13d03a6 0x4a44de49f98906 0x26f6380877f0da2 0x6e60dc8689134d)) (q (w 0x15fa4fdc2b904f1 0x126425549fd8a82 0x2806036819093ff 0x26ea4e2c1471389) (w 0x1a64350862b13ea 0x27d61d2867e9377 0x12c2501c2b30f95 0x18c2502c36306ce))) (q (q (w 0x232503c67f0166 0x3443174a09821a 0x87c078866101aa 0x4b40e9818d028e) (w 0x274440389ce9417 0x269c25684b10b26 0x201e4db8a05137e 0x18bc31f807d1411)) (q (w 0x3c407980d501a2 0x4b40c681471416 0x121c212846d100e 0xe0c29d407d8912) (w 0x2744318860d0d4a 0x12c44db80d10b16 0x282c4fb89f1095a 0x265c2d786890372)))) (q (q (q (w 0x1f40918493076a 0x75c2d783a9132e 0x9bc2d285fc80fb 0x184231fc2b30373) (w 0x189c3c146898ba2 0x28244f448078c46 0x26fe07880f30136 0x1e124e7c4251111)) (q (w 0x201e40387810c4a 0xd124fbc3670955 0x35431c843f089e 0x186a504c0f101a2) (w 0x1ddc4fc8a0b8a82 0x255a506c7810f0a 0xb24506861b0a52 0x2c431f878513f2))) (q (q (w 0x10e409e818d01e6 0x2ec504418d900e 0x1e3c5064a0f81e6 0x283637e877d0f0a) (w 0x283415987b51379 0xe2404689bf03a2 0x84c1d2833d021a 0x7cc07988070872)) (q (w 0x283c05d819102de 0x6dc4f4408d81e6 0x164c13c81f5057e 0x26ec33489c9095a) (w 0x184033818b0006 0x28144aa80d1011a 0x16bc091818d136e 0x2361d481d700fa)))))) (q (q (q (q (q (w 0x23437d87b90dfd 0x1f603e81d70872 0xfea046c4990cf1 0x1844a9410d87b2) (w 0x6de036833c831b 0x11b424983830c19 0x14240ea85ec8713 0x211642285ec9377)) (q (w 0xbaa4dec3a50679 0xed419f49bf806e 0x142440989ba9393 0x75c228807c9377) (w 0x75e03088fe80fb 0x35433f83450c62 0x113c4aa89710712 0x17f43b885c7087e))) (q (q (w 0x1bac15986270f6a 0x16c4334a058872 0x283e2e38388941b 0x11440918a050edd) (w 0x28161d4807d0eda 0xeac19d89d10609 0xf6420e831300da 0x840c849d18e86)) (q (w 0x19140a889b69423 0x26de32d86570c6e 0x119c2f583610689 0x27442e187710b92) (w 0x284e1c084630cea 0x283437581d70c71 0xeac1a241d781a2 0x170c3b88467142b)))) (q (q (q (w 0x33c0eb867513a2 0x25540ebc38108c6 0x285e248849513a3 0x2c00a80110d29) (w 0x28140918a169433 0x14342f54a1b80fa 0x87c4db83b10b9a 0x277e0ec89de936f)) (q (w 0x211c4a289c10ee1 0x84c0f88215132e 0x26da10ac76b0dda 0x7443d849b793be) (w 0xec44a289e905ca 0x260c3b88975068a 0x26dc3b782b30c4e 0x1dac3768255042a))) (q (q (w 0x1a8424a838108c6 0x259c317866112ca 0x1db42488a0d0dd6 0x48c2d889ed0426) (w 0xea403e8a051436 0x856179810c80fb 0x1860a380610329 0x9f21d8c0b11281)) (q (w 0x33434d49458312 0xacc37e88a692cf 0x17f4507874c914f 0x19fc31382b30f6a) (w 0xc8a4c1c7490e96 0xbcc19f833b074a 0x64c058816f021a 0x19dc4c1806d01e6))))) (q (q (q (q (w 0x113c4b886310c5e 0x240c0308451087e 0x10e403e83a9141a 0x26fa4c1c1230896) (w 0x15420e49b7826a 0x27062318414937f 0x18f421680770221 0xed43188639068a)) (q (w 0x26c0a083ab074a 0x64c24a84910082 0x3c40798061032a 0x4f4258442d80da) (w 0x26b614d89ac93bf 0x27a61ae83611031 0x1eea4e0c3131381 0x14ea3ddc78513f2))) (q (q (w 0x8fc3c14a058d4a 0x17443074a0f8da2 0x26bc0b4865a9437 0x275a50ec1931206) (w 0x195c14d828b0852 0xe042d7842d068a 0x2c424a83ab0922 0x18c431c81950282)) (q (w 0x3c402080f30136 0x240c030806d0326 0x5a41918831094e 0x143c317867702de) (w 0x12441c08637143a 0x26c31586990b5e 0x64c078804101e6 0x12541d580611206)))) (q (q (q (w 0xa2e03681950282 0x10b64c1807d0752 0xadc4c1c51b0f95 0x150c19283a0856f) (w 0x275e2408083077a 0x1e32216c1230859 0x24d450ec35d06c2 0x112424a84910702)) (q (w 0x284c24849358dd6 0x8431c8451092a 0x3cc0ca8a0d01a2 0x24d44aa80cf00da) (w 0x1bac3dc89150ede 0x16b449a8a169427 0x24d44d9876e926b 0x284c21c849108c6))) (q (q (w 0x24d63b586ed0c4a 0x114424a81d70921 0x1a7c28641d792aa 0x284e0ef89b38cfa) (w 0x12543d585eb143a 0x17242d689750892 0x1dc42e4838903ae 0x14ea0ebc76d126a)) (q (w 0x183c0b789758d5a 0x1b44ac819311fe 0xe240e781f10dd6 0x17f428d85c70bb2) (w 0x189c3b586ed0c02 0x274247fc2b30eda 0xd74493495987c6 0x25643a18965068a))))))) (q (q (q (q (q (q (w 0x1254248838108ce 0x75c3b788ff0872 0x1db437589350ee2 0xea403e842d0246) (w 0x75e224849080fb 0x1d4a216c5cb0bdd 0x14a42a088ff92ae 0x1d6249ac621100a)) (q (w 0x256621c87b908a2 0x211c0c88a0d10a9 0x2c404d81f103e6 0xed407880f313c2) (w 0x1b8c372875500da 0x21563a88959092a 0x1d4442a89590515 0x170429488fe90ab))) (q (q (w 0x1aba47fc9350c36 0x1d5400a800b0022 0x25662188485126b 0x189415b878f11fd) (w 0xde44ac87550dca 0x1d6415987b9125a 0x21563a8875710aa 0x18450689710c61)) (q (w 0x119c4ea89e70cfe 0xe242288491092a 0x1d6c2d786e30b92 0x1f43a883a910aa) (w 0x3cc4e28a0891ff 0x171c1c4806d0b5e 0x10e430085fd09f2 0x189c15987510dc6)))) (q (q (q (w 0x1254371873892b3 0x1d5c3ac89590922 0xa2c42a875b0ea2 0x1d6c47f875912b2) (w 0x1d441d4875710aa 0x187a03ec12300fa 0xf6420e428b8b42 0x1ce61e683e48753)) (q (w 0x2156312878f1211 0x8d4115878f1201 0xbfc19d48ff8c4a 0x256609482e49203) (w 0xc4c20a4965847e 0xfe41b9830e93a3 0x275600380cb07ee 0x17ea4f0c35108c1))) (q (q (w 0xe042484a098bb2 0x203428d85fa942f 0xbcc19d4a1f839e 0x288e00889b69443) (w 0xc3a512c4510921 0xfe41b98a278016 0xb344844a2987ee 0x11b4233867c9213)) (q (w 0x11b4233867e9457 0x25ae1e6896a945b 0x26763bf80151339 0x15aa517c4830e99) (w 0xe441e04a3189f6 0x226c10688468783 0x226e09488c9118e 0x8d611a822b039d))))) (q (q (q (q (w 0x9a2463c3b50925 0x1e3a519c139026a 0x169413642b7856e 0xc8e33b8322946b) (w 0x33c33bc3130839 0x24c414d884a946f 0x1d1c44d86c09473 0x120c42a4a3b8dc2)) (q (w 0x1dac44d86c6947b 0x5400886a8947f 0x32c1764a418ef6 0x4e440f83589487) (w 0x602522c2f105da 0x291e26d84d50416 0x9aa24fc4f5093d 0x8342aa49219242))) (q (q (w 0x292e4bc88051493 0xbba526c4330bc1 0x11743d343e187c2 0x2040494a4f8a32) (w 0x294e1f9826e94a3 0x124a4e4c0691391 0x29561d28339070a 0x228252bc05d01e1)) (q (w 0x4c413e4a59817e 0x141c2554a5b825e 0xc3a52ec5b505ee 0x27cc2494a5f86ea) (w 0x298e339869e94c3 0x12524f1c5b513c5 0x5cc13c4a17942e 0x299e0ba827c94cb)))) (q (q (q (w 0x196c32b8637127a 0xe0c1bf84ca94d3 0xce2530ca6106ff 0x9042cb4a6b8626) (w 0x29be351853c94db 0x24a51cc5b51471 0x104a538c095004e 0x7740a64a7388f2)) (q (w 0xc0c06183ea94eb 0x187c29484cc94ef 0x29e62f785c70b16 0x231a53dc399065d) (w 0x9c03c48c7824e 0x17e2013c093012a 0xbec51c4a7d8a26 0x13ec2da88449473))) (q (q (w 0x23fa53fc2fb108b 0xcea540c5c10a82 0x12446e4a8385f6 0x2a1627c84aa91bb) (w 0x2414170856f1259 0x21b22b7c86d0a92 0xecc2494a878c46 0x2a2e1dc856a9513)) (q (w 0x132a546c3b90929 0x2a462968a8f862e 0x2a4e486878f05c5 0x2a5601b84b702c5) (w 0x58a54bc3190671 0x123a54cc26d10a2 0xa6c3d54a9b88a2 0x145c0ae84bc953b)))))) (q (q (q (q (q (w 0x2a762288a9c953f 0x20b2550c3b3091d 0x127425e482d8b76 0x2a961ec84189547) (w 0x249a2b7c2b70add 0x84c2b3492785f6 0x2aa6298860c954f 0x1cf406980d70c71)) (q (w 0xe3a555c67f068a 0xe362988315071a 0x12ba1c7c3190679 0x24ec16f4aad85f6) (w 0x3f408e4aaf8252 0x231603488c4823b 0xfaa40bc81707d1 0x11942484ab185f6))) (q (q (w 0x10a41f34ab3887a 0x4c413c4ab5884a 0x3642054ab7825e 0x2aee24e85aa9573) (w 0x1252495c1231255 0x93c4db4abd8246 0x3b255fc27104d6 0x2b0e0918ac1817a)) (q (w 0x1f1a562cabf07f5 0x152430d47c7817e 0x186c107811a958f 0x2b2e14d841a9593) (w 0x2b362e085410c29 0x9c2567c19709ad 0xfea568c1590502 0xc945234ad38972)))) (q (q (q (w 0x2b5e242861a95ab 0xad42fd4ad98a8e 0x97256dc51f0baa 0xfe256ec0bd054e) (w 0x105a56fc3f706e6 0x1052570c41300a6 0x6b2571c0e1064e 0x1072572c059047a)) (q (w 0x144c25e4ae781c2 0x2bae03480f095d3 0x292630a8a490c31 0x9fa576c0d901e1) (w 0xc9c20e4aef82ce 0x2bce1da807695e3 0x2b8257ac43910c5 0x1f2257bc5990b46))) (q (q (w 0x8ec2c04af98a56 0x2bf603380f295f7 0x186a504c5131411 0x15a257fc393072a) (w 0x7ac2934b01876e 0x2c161ef8ae09607 0x106a583c3950af1 0x2c26121841b8b66)) (q (w 0x17e2585c18109ad 0x2c362ea85130c42 0xa62587c1fd0a79 0x4a404b429981f2) (w 0x2c4e3d1827c9623 0x105420b832b07c1 0x1fc3e743e18b8a 0x93413447cf8656))))) (q (q (q (q (w 0x88c3e94b1582b2 0x5ec11381b08fa7 0x2c661e5840a962f 0xcb258dc5c109a9) (w 0x2c7626b84d90b8a 0x2c7e1b384250689 0x2c862a085c109b9 0x2c8e15d82bd0fb5)) (q (w 0x124a592c03702c1 0x212a593c33d01d2 0x32c31d484b8892 0x1e8c13d463b87ba) (w 0x73a594c0d90f47 0x17f42fc81eb0526 0x1dec0058a408527 0x1c6638c825c9483))) (q (q (w 0x29ce2e183df14e5 0x17ba3fdc5c90ff5 0x14842604b2b854a 0x3744cd814e8a43) (w 0x196c32b86370c8a 0x2cbe0ee85f2965b 0x2cc6107839f0aa9 0x2cbe1528b2f04b5)) (q (w 0x37413e80450815 0x2cd612786909667 0x269a59bc5cb0b2d 0x22dc3774b3989f6) (w 0x1b4c27184e70dee 0x2cee099812f13ba 0x1b4a45fc0cd117d 0xffc03e4b3d93ba)))) (q (q (q (w 0x4cc0968aac967f 0x2d0610d8902955b 0x10225a1c4fb1245 0x36452d47c38f86) (w 0x84c4ac86b6968b 0x4bc0c8890300ce 0xacc14086d3025a 0x21b24accab70572)) (q (w 0x2ada5a3c5410b82 0x1f4c1708b498572 0x2564379812b162a 0x1fa42fd4b4b8566) (w 0x12b415c84f905c2 0x2d2c37585af156e 0x4cc09686f30256 0xb823f4c2b312b2))) (q (q (w 0x2adc48182b90426 0x256415987e90da6 0x1f3e03787ce8fd3 0x2cf24acc6230fd1) (w 0xd9419c4b4b8502 0x19ee33d83d6969b 0x124c430897306be 0x36400081230922)) (q (w 0x84c4344b4f8dce 0x2d065a089030d6e 0x182c3038b4f0b2d 0x4c42988ab714b6) (w 0x1bfc31386f70266 0x1ada303c7e912b2 0x84c11c85690772 0x4a441586b694b7))))))))) (q (q (q (q (q (q (q (q (w 0x240c3694b4f823e 0x165a481c21314b6 0x182422583670cf6 0xee455b8565092a) (w 0x1adc233846b08da 0xb7c08f8129169e 0x1bdc30389031692 0x1bfc5a582b30c4e)) (q (w 0x4cc000813112b2 0x2202303c7e90dce 0x2cec5a786e30bee 0x167c2d482df01b2) (w 0x2c5413488e30fa6 0x33c5a086d302b2 0x1bac55b827d0572 0x1bfc2d885af0dbe))) (q (q (w 0x4c409782b30c46 0x1fa437386f30256 0x1bda2fbcb4b0c0e 0x17de3f485f70c4e) (w 0x181e29484630c35 0x107236fc3750619 0x240e30f87e98b46 0x22da4acc463113d)) (q (w 0x183245bc133025e 0x125252dc5c908d6 0x1adc1da8b3b88a2 0x2d062e086188d6f) (w 0x5ec4238b15039d 0x4ac11d85170356 0x56425e82810de6 0x1ca5a5c4e3093a)))) (q (q (q (w 0xac446e802d155e 0x2d2c293880b0382 0x56425e84bf06ea 0x1bcc095849d09c6) (w 0xa0455b82b90b8a 0x7062fb89dd0da6 0x211c13488d31669 0x6ac0d9817d02f6)) (q (w 0x202e14086f30256 0x47c09486b70dcd 0x1ade2fb86fb05be 0x844025808100e5) (w 0x5ec2a28b1709ba 0x202c0ab86b7108e 0x13ec37b823b09ca 0xa040e086eb134e))) (q (q (w 0x2adc4ee82b90da6 0x1bec2d686f30256 0x10720e0c5c50bee 0x48c0eb480b819e) (w 0x16b459c86ea83af 0x1b8a469c5f70df6 0x2c520e0c1c1168a 0x3ca4d3c2810556)) (q (w 0x11443734b158242 0xa6c2e1848314f2 0x1b8c45b86b70dfe 0x1bec2d6812f168a) (w 0x1b9e0e086ef0bee 0x1b9a45bc3b31535 0x269c3e982811692 0x292373c6f30256))))) (q (q (q (q (w 0xa40798691023e 0x1a42052c0590162 0x12439a88e511c2 0x1bdc27381ab0366) (w 0x4ac4d387d30dce 0x1cd60ac82810de6 0xa434880a30149 0x60c10382090e6a)) (q (w 0x139c0d981ab0092 0x269c3e986e70dee 0x1bcc095828102b2 0x28f2014cb3d0382) (w 0x28e379812b0b86 0x1eac2cb84270cf5 0xac405186ff0b92 0xa0411d86b70536))) (q (q (w 0x133c15c86d3070e 0x2adc4ee8aad099a 0x4c409789f10a0e 0x16b4099812d0002) (w 0x2d1437185f70df6 0x1bdc0e086ef0dd6 0x22e2000c02911a6 0x2a4c48688470f1e)) (q (w 0x28e14d87f08053 0x2961bd81ed0a49 0x1b5c096813104bd 0x168c1fd412b8002) (w 0x4be2a48904825b 0x1b5c2d980bd0255 0x78429240018002 0x4c63388a2c8257)))) (q (q (q (w 0x15e42c083950ab1 0x70601b830c8267 0x2b6a2fbc4631511 0x18845a346918c46) (w 0x1b4e11f89e48d6f 0x2c5a36bc0e10f9d 0x16f436e46e389ca 0x1b9e22989e28dbb)) (q (w 0x1fd2375c5b90ff5 0x16ec40c45bf8b7e 0x1bce2dd89e88ddf 0x292a37bc5871091) (w 0x1bb451f46fb8b86 0xa631280288dff 0x1b6a15bc625056d 0x16d44f346db8b7a))) (q (q (w 0x1f3e2db8a1c8e6b 0x27823fac1d31375 0x11c41c647fb868e 0x15be312856e871b) (w 0xf161e383470789 0xf1e26c859b09b9 0x1cca26cc3dd13a9 0xd7c37944dd8b66)) (q (w 0x1cce1af87348de7 0x1fd239ac4530f9d 0xe9c1c647cf8b6a 0x1fd60a287d4871b) (w 0x10ee21d84470689 0x270a40cc4991041 0x2126000829f054a 0x22e600080bb1325)))))) (q (q (q (q (q (w 0x18040dc85a315a5 0x5451148d38bfa 0x24362d9825c91c3 0xa1c04d86791011) (w 0x63c12f825b03ea 0x5bc121881504fa 0x75412d48098002 0x5bc1218809031e)) (q (w 0x202400d825e9013 0x14f2404c1910486 0x4352865709fe 0x26ee0a5825e9327) (w 0x27560b8805b0321 0x8de28d82370b01 0x18024eec16f04f9 0xe8c19e49e186ea))) (q (q (w 0x7061b981c093c7 0x27961e980d30815 0xa1c53449e78632 0x413e827b02e6) (w 0xa1c144827893d3 0x210642084cc943b 0xc3a511c1f703ea 0x28f656f8037096e)) (q (w 0x126451fc3190995 0x29e606c80ee9497 0x2a4e2ea86231681 0xf9a50cc76b1431) (w 0x1ae2556c5910b0a 0x34c20445858b0a 0x196434684748d73 0xbdc27e84aa956f)))) (q (q (q (w 0x290a569c5910b0e 0x92c13e4a43819a 0x74c0a84adb81b6 0x2cd606c8b12962f) (w 0x11441da81250929 0x2cf627d88f09673 0x13ec409c8130e5d 0x289651287589683)) (q (w 0x170426f84f31145 0x3bc011833e9147 0x103418a8aab00c6 0x143a555c00101b2) (w 0x161c25784ab03ba 0x5400b4b458b22 0x2d1e36580110016 0xf9c1f582fd1249))) (q (q (w 0x2d2600085e90a02 0x2d2e2138429091d 0x2d3e0f981fd0ad1 0x257a554c58d1551) (w 0x2d462b2856903b2 0x10525a9c42907ad 0x1f6a5aac0470096 0x12bc256836509fe)) (q (w 0x11bc3064b578002 0x1e843074b598b9e 0x11bc23887da8f43 0xd7c2484b5b8002) (w 0x44594b5d8926 0x1cb6000872c9167 0xa315c0010c55 0x431740038002))))) (q (q (q (q (w 0x249600089248c5f 0x18c231cc0010c71 0x431b46318002 0x196e000865a8c6f) (w 0x195a32ec0010cb9 0x431a46578002 0x194e00086528c6b 0x1cf20ddc0010375)) (q (w 0x4180473d8002 0x1f6e00087da8603 0x281a4e1c0011385 0x44b44a078002) (w 0x24f6000893c92d3 0x2c8a534c00114d1 0x438c4b238002 0x60008b2c8e33))) (q (q (w 0x2cb631b865102ed 0x2425afc6370cb5 0x18dc3234b61873e 0x15a25b1c14f0c8f) (w 0x4435f4b658766 0x2d9e3b080150016 0x233a5b4c6390689 0x164c2664b6b82de)) (q (w 0x2dbe0b78b6d84fa 0x2dc60b982bd1029 0x117a4f0c37313c1 0x2dce2fd86010bae) (w 0x20ea097c12f150d 0x10dc07e483b826e 0xcbc20a40ad815a 0x845b1443787c2)))) (q (q (q (w 0xb925b1c25b04ba 0x15925bac1eb03c2 0x2dde298860d0702 0x2de62388315080d) (w 0x2dee2d9814904b5 0x17140be832b09b5 0x11a4232867e96fb 0x115c064888296ff)) (q (w 0x2e0617a8b689107 0x23025c1c0cd07f5 0x36413d48c182ce 0xfaa5c3c243170b) (w 0x13dc2fd4b898192 0x59c26f4b8b89e2 0x6dc4608894971b 0x135a5c7c4f509e6))) (q (q (w 0x17ec3be4b9182ce 0x2e56235878a9727 0x2e5e365823f0ef5 0x13725ccc3b50766) (w 0xae45c34b9b854e 0x1dfc46f8416973b 0x2e7e0b3881491bf 0xf1c535c2f314d5)) (q (w 0x1dac13c81670976 0x13cc12188f109f6 0x2e861db84f509e2 0x2e842718b3d1431) (w 0x8e45a382b90426 0x1dec1a6835706a6 0x13c427b8b930476 0x2e2a59ec2d705a2))))))) (q (q (q (q (q (q (w 0x1d825c9c2d105ae 0x1304179833f0766 0x65409e81450ed6 0x2e8627a84f100da) (w 0x6525d1c4e109ad 0x138450c8ba5828a 0x2d1c03583c30aee 0x1c445d0877b047e)) (q (w 0xd342798213167a 0xb5c278835706a6 0x19b4195841e8aef 0x167c12780cd09be) (w 0x4f40b3826904e2 0x13d427981950326 0x9a41208b84967b 0x1c440358b3c9743))) (q (q (w 0x84c11f823b168e 0xb4c1ab8353069a 0x2cf616885770e4a 0xf1c03681a10e21) (w 0x2ae4058831301de 0x9042ca816704d6 0x13cc06c827b04fe 0x12f25d3c7551742)) (q (w 0x13ec3b587cd09c6 0xecc5c7856b0e22 0x724109841f0b8a 0x2d9c27a84f1039a) (w 0x1c941ab834d06a6 0x1df459e877b0aee 0x2cf616b82d11716 0x13d427981a1159d)))) (q (q (q (w 0x135c02a84d4959f 0x26dc5678a95171f 0x167c2d4824f07f2 0x13cc0e1827104d6) (w 0x13cc5c74a9589ea 0xae43ec4b8f89ea 0xcac5d087548fb3 0x2e843ec84de9743)) (q (w 0x13cc2cf824104c6 0x29e2131c2b909ea 0xf643aa87d980da 0x13dc56785ab0e22) (w 0x17145d34acf89ea 0xae41318269159e 0x32c066866d0162 0xb4c1688b3d152a))) (q (q (w 0x2ae2131c5770e4a 0xc4c19587550796 0x4f413443cb8e8e 0x59c0ce8711031e) (w 0x13cc10983cb09be 0xf2e3928b8f09ea 0x9ac2d580a70cd9 0x29e27a84f71242)) (q (w 0x29a46ac0b111a9 0xb4c16882630796 0x1df2053c5770e4a 0x17ec135875511aa) (w 0x13c427b80a70b8a 0x1c9416882d705a6 0x29e13187470aee 0x10821e5c32b15cd))))) (q (q (q (q (w 0xb2446f426384c6 0x98c15c827b019e 0x1df42d482410b3e 0xb5c27b82d10bf6) (w 0x1d52131c0a709e2 0x29c1208263170a 0x5bc13c40a78572 0xb460b7819284c7)) (q (w 0x2862131c24304c5 0x2e2c3be42d7828a 0x13cc11f86328aef 0x18ce2788353069a) (w 0x2e5a46ac1271519 0x1f240c9852b00ce 0x84c164877f02de 0x1c4405387730572))) (q (q (w 0x1dfc57c877b0476 0x29c3b982b90592 0x22a2053cb930efa 0xacc2fd48df827a) (w 0x16b42d9877d0e4a 0x3ba490c4f109ee 0x118c5504a8d818a 0x2a860368710952b)) (q (w 0x2cd2567c5030fb5 0x2a841684ae782de 0x9fa550c7110426 0xa6c5844b3d8c16) (w 0x2e4e06c8798971f 0x186c2e184630eaa 0xa7c26e4b978c2e 0x1d5406c8aea9743)))) (q (q (q (w 0x124c231861f0b86 0x2d1c5b383b9024e 0xd341ab83530472 0x29c550823b0ef6) (w 0x2c025d3c4f709e6 0xd4c11c8b470426 0x1dec295834d06ae 0x2e9c3bf8aa10476)) (q (w 0x2c0605e81fe9543 0xf1a5d3c5c10c2d 0x11ac59a4ba98626 0x13540b385c50eaa) (w 0x2eae27a84f3078e 0x1c4403482390d95 0x2eaa5d6c1b7067a 0x1dec1d98bad0626))) (q (q (w 0xd4c1a68b670c66 0x1dcc5d3877f06ae 0x13dc27980a71542 0x2ebe44a87108c67) (w 0x605a82bb0001 0x2ec6034812101e1 0x84c0b3819d175d 0x65446f833a975f)) (q (w 0x25d246fc4ef00da 0x2eb25d9c65d0a02 0x171426f83131732 0x2a843b984f509e6) (w 0x11342fc877c976b 0x2e642478aab0872 0x36420483d109e2 0x1dcc5d3877f08d6)))))) (q (q (q (q (q (w 0x13dc27980a71542 0x2d9c5d78bb50eaa 0x18cc1a6835306ae 0x2d1c1db8bac814f) (w 0xd5c1a9834d0472 0x13d427888de8c67 0xd418648df8e22 0x4fc0a180009733)) (q (w 0x1c945c38a790486 0x17143bf82690eaa 0xc4c26f88a30b3e 0x5a40ca813d11be) (w 0x225403684a102ce 0x70c109871109de 0x13d40e686f509e6 0x1dcc2ba82dd05b2))) (q (q (w 0x231a000c0a71542 0x1dfc3aa8b6708d6 0xc4c26f88a30b8a 0x8e40ce8633168e) (w 0x70c2ba877b0002 0x13d40e686f509e6 0xd341a98357014e 0x21ca000caa10ee6)) (q (w 0x9a43aa872501b2 0x59c0cb859f0b8a 0x2eb418983c709aa 0x8ec5a3877b076e) (w 0xb6427a84f30472 0x1dcc053800105ba 0xd341a983571542 0x12f416b87248387)))) (q (q (q (w 0x59c09e879d04d2 0x1c440368193032a 0x13c427982130386 0x29c16e82d909ea) (w 0x1dcc1a6835306ae 0x1c92000c0011542 0x36443b40a7828a 0x7244538b8a8387)) (q (w 0x2c9425d42d78efa 0x27c2cb42d9897a 0x15d6304859686af 0x472319c5c1150d) (w 0xcac585411d809e 0x1e761c08b688deb 0x7243b587cd0979 0x73627a84f1039a))) (q (q (w 0x2ae23e6c85b04f1 0x237e06c885b92fa 0x532550c25707d5 0x77c2564b0b8042) (w 0x3744684b2583b6 0x191432b48d18642 0x17aa5d6c14d168f 0x9a25d7c5cb0882)) (q (w 0x1541974bb58b3e 0x2ee629787da976f 0x10325ddc5c90bd9 0x2c9e1d98319164e) (w 0x123a5dec46b1511 0x2f061d98bbf88d6 0x2f0e27f84fd0fb5 0x2e9a5e2c04f065d))))) (q (q (q (q (w 0x13cc31284f70592 0x106e14d841a978f 0x48c59d4b8b9716 0x2f2e1d187611793) (w 0x13cc27b82c9172d 0x2e5e3128bc70ee6 0x11ac247843d1555 0xcfc17b82d700fa)) (q (w 0x15da555c76b00da 0x6540b4829b1092 0x514121887f04b6 0x1dfc0368aab0e4a) (w 0x1c441d18921172e 0x1d84270876b09ca 0x15f41a983c30112 0x13cc0008579069a))) (q (q (w 0xb5a2bbc77b09e2 0x18c49e42d79796 0x1324516833d1093 0x20543e4879104f6) (w 0x2d45344aab8486 0xa6c4868b7b0182 0x2aac15c82bb05ca 0x29745b885970252)) (q (w 0x90c5c5877d0b92 0x1dac24c82d70e4a 0x24841e183a309ce 0x1dcc3b08b970efe) (w 0x13cc2be83530af2 0xb5e1a6800109e2 0x198415d896f0c5d 0x288c10f80251386)))) (q (q (q (w 0x64419f831d03a6 0x5bc03681b70326 0xf0c04482d70e22 0x15f41d18353069a) (w 0x13c427980010ee6 0x2263bd8b970efe 0x58210fc93d0cad 0x15dc04440338066)) (q (w 0x19b41ec89aa8113 0x134c02a8157065a 0x1d1c02c81b10366 0x73419c82fb067a) (w 0x13d41a984f70502 0x58618983a30002 0x12ea16bc46b104d 0x195a1a6c4f509e2))) (q (q (w 0x24f43ea825d03b6 0xf0e121806301ce 0x9f415e82bb067a 0x2df458e8167102a) (w 0x13cc0b087250486 0xc4c1d184f506a6 0xb5c3aa85c50dea 0x13d40e48bab0626)) (q (w 0x13c427980010af6 0x2e4a0b0cb970efe 0x10f4247435388d6 0xd5a269ca2d0cfe) (w 0x24f431880ef0496 0x6ca1abc33f05fe 0xd5c02c8333125e 0x418e831709a6)))))))) (q (q (q (q (q (q (q (w 0x16b424c8a5d0b92 0x59c02c81b08aef 0x7342bb88fd067a 0x42bd83a30502) (w 0x2e5c3bf84f109e6 0x7362d681610ee6 0x2dea2bbc0d101d9 0x22cc54746f5854a)) (q (w 0x2aac15d86f50fb6 0x12642cb8a5d1696 0x17245b882430b5a 0x39c5d083c28deb) (w 0xa944f443c38b5a 0x4f43ea825b016a 0xf0c13e8167035a 0xbcc19f805900c6))) (q (q (w 0x2dc437a876b069a 0xe8c0e687250486 0x13c427980010af6 0x5843b98b970efe) (w 0x1f405341ad8b5a 0xbcc09e84c30ed6 0xd4c036833f0322 0x1dcc0d6871102de)) (q (w 0x16b45cb877f02c2 0x13cc000857b0746 0x112451c40a789e2 0x1dfc375872482c3) (w 0x1d84313877d172e 0x29c3b041ad8ef6 0x29e3bd86270efa 0x12aa0e6c6eb0efd)))) (q (q (q (w 0x18c19984af14ea 0xc5c269864506ae 0x126452e85c9063a 0x1fc336434d8b5a) (w 0x4a431880950132 0x6a436584d302ae 0x16403180690a6a 0xcf4265816702ea)) (q (w 0x614000834d11fa 0x1c94140849914ba 0x92459287da869b 0x1a0424385970bde) (w 0x1fcc3c585370cfe 0xb7c15c896f0f92 0xed43658129153a 0x5841a9834d074a))) (q (q (w 0x29740e687250502 0x139c3b9876b0932 0x15cc2e4800109ca 0x1dfc313877d0b5a) (w 0x96a000c761172e 0x271c4e14161848a 0x130417989c9039b 0x288c0c8813d03a6)) (q (w 0x1314275816f05a2 0x2e5c3bf84f509e2 0xd36388806d0ef6 0xd5e29d8a5d0ffd) (w 0x102418a859107a2 0x80406c82d70787 0x1f42358a5b0f16 0xd343b984e10ed6))))) (q (q (q (q (w 0x29c0008711035a 0x2e5c3bf86270efa 0x1832000c77b0ec2 0x222053c46d0a6a) (w 0x19d418240018002 0xbec2df40898c72 0x110439c41ad818a 0x134e31a8698869b)) (q (w 0x3ba1ddc6870775 0xc0c25744eb816e 0xc8447e44f3828e 0xd8c24a44f582e2) (w 0x125229ac3ab067e 0x16fe1d582f713ee 0x281c336c93d01d9 0x1a1e0b784d08d03))) (q (q (w 0xcfa365c16f1401 0x7e40c946eb80da 0x195c0b686308deb 0x1ce615d8a1a8e23) (w 0x10942f547478fb6 0x10f44a447558b96 0xb823b5c4910926 0x35c31c47738592)) (q (w 0x14cc32b477b81a6 0x209e0ea87da8fff 0x1d84490c1231511 0x7642b2492f8002) (w 0x218a4e3c5691357 0xbdc19c49e988a2 0x29e419987e29473 0x1f8e06c80bf1632)))) (q (q (q (w 0x9ea53ac4470929 0x11b45168b23127a 0xf443b4a8f925e 0x125254ec0d9007e) (w 0x2c661d78aab889e 0x17fc58ec4391045 0x13c40e484f7114e 0x1d843be81230002)) (q (w 0x2b0606c8ac08393 0xebc151801d151d 0x125426e80f30faa 0x1dfc21c80bd08ce) (w 0x90c20d892d0bfe 0x1d8409181c90e4a 0x24bc00084f109ee 0x194c32641c98efa))) (q (q (w 0x17ac1af85648837 0xe1419c44f18a02 0x1c9617984f78702 0x208a20dc41b02ed) (w 0x1dfe091877d88a2 0x600081c90ec2 0x7260ff813f0e59 0x2f02396c5b31105)) (q (w 0x162c26647618872 0x24be295889f1107 0x15a2547c5730129 0x3743184b4b8402) (w 0x23460ba88d096e3 0x2dee0fc82010999 0x51417d85851041 0x20860ef856a8b0b)))))) (q (q (q (q (q (w 0x20260a284991011 0x3ba3dec2fb0f79 0x15a25bec05b01ae 0x2ada5c5c38b0702) (w 0x940ca4b938eaa 0x18e4190840a972f 0xe1c3df43218ef6 0x2eae17d83e89743)) (q (w 0x17b25e0c425140d 0x16c45d54bc78a12 0x2f2e02d80ee9757 0x2a4a5e6c0450321) (w 0x17342f64a938592 0x2f4610982e4979f 0x64a5e9c1d50ad5 0x18b258bc191162e))) (q (q (w 0x940c8462d8b62 0x2e5e00f8b9697ab 0x18040dc84f913bd 0x277e00d8a108373) (w 0x1e6a344c2bb0d11 0x1302508c243027e 0x5145084bd78a3e 0x15e03f80569423)) (q (w 0x2f662e882870c21 0x13842a0849d1635 0xc6433e849a97b7 0x126c2cb4bdd862a) (w 0x86410b86568937 0x2f861b3851097bf 0x195a0b0c29f02c1 0x92413982750406)))) (q (q (q (w 0x1c7c3dc8764853f 0xa3c2cb4be38ece 0x163c2f54be584f2 0x2f3601f8bcc97cf) (w 0x102c020803b0321 0xd942b54bcd979a 0x1d9a5f4c949068a 0xa8c0ff4beb8c46)) (q (w 0x36c0504bed827e 0x12742a08ba28143 0x14ac24d4ba38b82 0x168425d449b8c0a) (w 0x2fbe27084ba8c0b 0x2fba4b6c0db12d9 0x1eb43938bef893a 0x1e3a5f8c7210e46))) (q (q (w 0x40e7478f8002 0x1ec600087b0839f 0x22f2423c001108d 0x446448bd8002) (w 0x241600089049193 0x2442406c0011019 0x400549118002 0x1f9e00087e68017)) (q (w 0x4249dc0011275 0x400a40118002 0x23fe00088fe802b 0x28a250fc001143d) (w 0x442a4a298002 0x289e0008a2690ab 0x226a2b7c0010add 0x411a489b8002))))) (q (q (q (q (w 0xa60008028846b 0x2a0215bc001056d 0x45574a818002 0xa4e0008292955f) (w 0x23823e9c0010fa5 0x441d48e18002 0x6000812e9077 0x1c8a097c24917c9)) (q (w 0x1a1a549c72b1526 0x7740a84be58632 0x37418d840a82a3 0x203e2e6880e97e7) (w 0x1ad25fac21305bd 0x2c8c55b4bf78016 0x5400886b097f3 0x18943b14bfb8016))) (q (q (w 0x2ffe2728b2097fb 0xb9c17482b10f1d 0x211c3c782e29803 0x30066008223045e) (w 0x2fde00a801117ed 0x1a4a15bc2b70f89 0xada3e2c00b002a 0xade1598a330c46)) (q (w 0x1ca2601c2cd158d 0x31438f40c98192 0x186c598811a980b 0x24440e785c10596) (w 0x2b261668ac88597 0xb2a603c5290c35 0x20404742cb9592 0x10be2e5842e9593)))) (q (q (q (w 0x5da3e2c0110f89 0x1640d44c0983f2 0x1eb427385789817 0x2e02606c7270e42) (w 0x30c31c4b8185fa 0x14cc30740b7816e 0x5960f28164981f 0x1812608c5330acd)) (q (w 0x181653e84e70a26 0xce2609c1db029d 0x8d4172435f86be 0x21660aa8858982b) (w 0x15f260bc54509ad 0xd8419c4c198a96 0x22ee29588ba9837 0x307628984e70979))) (q (q (w 0x159a60fc86f1821 0xd436f4c2183a6 0x73a01ac4bf097a 0x9ac138824d02a6) (w 0x14bc0b984cc8dbf 0x2b3e2808ace8a5f 0x2cb2611c50916b5 0xe0c2b34c25969e)) (q (w 0x154c30f4c278ad6 0x242648489109853 0x2ed222fc43108bd 0x174077491182b2) (w 0xf1a616c0d71857 0x2cc430f4c2f8a52 0x166c25f4b318236 0x30ce0b3827c9863))))))) (q (q (q (q (q (q (w 0x30d622984410fb5 0x24fa253c4a707d1 0x134c286493f8536 0xa96152896889a7) (w 0x53a617c313185d 0xe8c19c414f968e 0x30e61da833c986f 0xcb2508c1431421)) (q (w 0x1a443c7404f809e 0x185c1ce89389877 0x25ec3f34c3d8baa 0x24ec11482330bb2) (w 0x49c57e423385ca 0x7fc05186da92f7 0x2bf628d878e8147 0x17ec170851b0f61))) (q (q (w 0x1adc57e87ca987f 0x1adc57e85789883 0x136a57eca810a82 0x153c3194c4380a2) (w 0x1f4c41d81aa8c67 0x12744d3815910b2 0xad43c786329077 0x35c0e44633920a)) (q (w 0x311622a83e690b3 0x1e4a4d2c11f1349 0x8d2623c7c11826 0x14642c04c499412) (w 0x15042a1899c8a33 0x313628d81ce9897 0x2a8a617c167185d 0x168416c4aa389c2)))) (q (q (q (w 0x284412d4c4f8bf2 0x314e02d80f098a3 0x64a5dcc52d1771 0xc44c34c5580be) (w 0x206e2d6881a930f 0x2caa15bc281056d 0x16f44dd4b2b8b72 0x26ee2f18bf08b7b)) (q (w 0xa5a279c5bb09e5 0x92c05042978b72 0x230e2da88c28143 0x2bf25f8c2811801) (w 0x28cc36f4afd8c4a 0x212e2db884a8dbf 0x20ea597c5b9165d 0x16b42f7483b89c6))) (q (q (w 0x288e0b98a229803 0x2d22180c5bb0601 0xf4c05045e78bce 0x1cb6153872c8143) (w 0x26e241dc2811075 0x1945b44b498756 0x17646264c57875a 0x3ca626c5fd0c02)) (q (w 0x4ac1744c5980d2 0x77c2b3412b8bf6 0xce462b833a98b7 0x26464c887ca98af) (w 0x30a262ec14304bd 0x1a1a614c485059a 0xdac1864c5f8a52 0x2a8c0f182d898c3))))) (q (q (q (q (w 0x25fc0e74c63893a 0x1504475497f901a 0x23ae09b813b0e02 0x28a632c5a10bf9) (w 0x91c12f40a3828a 0x116c22e87c4848f 0x118c2358a9298cf 0x31ae31987b498d3)) (q (w 0x1f9e17282290fcd 0x1c4a636c22b05c9 0x20c08d4c6f9512 0x147418384c098e3) (w 0x4a444580f298e7 0x11ac57a4c75823e 0x11bc1e8894698ef 0xa74151865a928f))) (q (q (w 0x16f417f87e498f3 0x2b4c33f47e58296 0x102439e83d118f7 0x31fe1b5830e98fb) (w 0x11a4232844f16d1 0x2a2441180d301ae 0x14a45d488de81a7 0x36457780d90f42)) (q (w 0x1740ed841a95df 0x29e426e828703f2 0x90c3ea827b04fa 0xf4c5964ba981b2) (w 0x320e091871e9903 0x3642628ba901da 0x30bc3e14c85830a 0x322616b8b13190f)))) (q (q (q (w 0x2ea2645c2c91879 0x36412187d5128a 0x25143ec8702928b 0x25162628c8514f2) (w 0x2c4c20482bd1901 0x3222594c0d91652 0x23a640c46b01b2 0x23e3d8807f03da)) (q (w 0xbaa642c0450819 0xc1c1ac8011002a 0x2f44a24c898616 0x1cf41c38a04991b) (w 0xcea39ec40d0f86 0x35c6294a0586ba 0x1024100879098a7 0xb5a39ec73d0f86))) (q (q (w 0x3645898b29008a 0x32145944c8f88d6 0x24a2594c0d91626 0x131464780230036) (w 0x3216393871f030a 0x32142728c810e3d 0x32460918954990b 0x1c0c38f8c9381b2)) (q (w 0x25164a28c8d190a 0x1caa642c2431865 0x323436c894518d6 0x2fdc2428a92992b) (w 0x131464a845b08ba 0x1f8c38d89450e56 0xf442044945991a 0x15a428287fe9527)))))) (q (q (q (q (q (w 0x19fc5ef83ad0ad6 0x1ae61e986b88fff 0x2d74249897313e9 0x325615d87fe93eb) (w 0x27d464bc1051231 0x11ac39e80dd0c62 0x326605c80c70486 0x266a64dc63718f1)) (q (w 0x223c48c499b81ba 0x2c448d488f828a 0x327e0518705193b 0x22a24bac65d12e9) (w 0x90c48c48a989f2 0x328e15189689943 0x3102652c1231581 0x90c4ee4c418c66))) (q (q (w 0x1ed43ee861a994f 0x293c3e28c6708fa 0x28623eec2c915b2 0x17543da88d908b6) (w 0xe8c54b4ca9949e 0x137c1cb832c9957 0x32b600781370276 0x318e28984e118c5)) (q (w 0x2f407680bd10b1 0x48c3cf48598b66 0x15046568acc995f 0x31062e085d51882) (w 0x118c23e8ae717f5 0xb2456c89051806 0x5144f78bfa9963 0x24b4654845b09f2)))) (q (q (q (w 0x293c2d98cb10f6a 0x32c63ee82c915b2 0x2162659c0d9194d 0xa6c48281f10246) (w 0x327436e4cb58e02 0x28e61d58a38993b 0x32de11d828105c1 0x300a65cc2b90f45)) (q (w 0x1b645fb81cf08fa 0x2b6415982b5055a 0x2dac3ee4cbb8592 0x2fec5fb8359056e) (w 0x32ec3da8ca908b6 0xffc5278c4115b2 0x2dac3894ca98592 0xacc25089370502))) (q (q (w 0x1c4a49bc5c10eea 0x1a440e789a717ca 0x154c3ba89370eda 0x30f430d85c10a52) (w 0x116c22e8a41090a 0x32a439386f90f72 0x54c13449378592 0x294c2604be58502)) (q (w 0x1ec42d28be494a7 0x8ec1408cb7187e 0x324c38b4c3f8566 0x24dc3958701187e) (w 0x32f620f83f69977 0x615a878f0001 0x270a52fca5f07e9 0x2f40794cbf83e6))))) (q (q (q (q (w 0x175c6444cc180da 0x136a302ca7d0c0a 0x48c6604c339866 0x2f45be81c89987) (w 0x72614d890503e2 0x72238ccc2d0e31 0x2e7417041c98dda 0xb9c08f885896fb)) (q (w 0xa6c38f870b0f62 0x7c41568235056a 0x1d7a5cec6e9120a 0x31245be438f871e) (w 0x1c7c3748283173a 0x130401983fa96fb 0x241411a8c188067 0x1ec44b24b9d855a))) (q (q (w 0x306637481210d8a 0x15f427083a3071d 0x1ba40e7854b0af2 0x2d9c0368a5302ba) (w 0x16842d285d708ba 0x23646248a0904b2 0xe3e28986e90566 0x21aa2a5c4851805)) (q (w 0x246c0dc486b823e 0x6e63f085a30566 0x12ba504c0b10fb1 0x3132601c14705fe) (w 0xb2456c4c2d920a 0x2e1c4d280ec95b3 0x11745b349a581b2 0x18163028c4d88b6)))) (q (q (q (w 0x7fc0a487e50e31 0xacc14082688293 0x9f238cc1350272 0x12ac2c98499165a) (w 0x2cc54e83fb05e6 0x3b407880b10176 0x2d7a3f2c5af01b2 0x23442978cc58492)) (q (w 0x27c40a3827d15b6 0x1e8a663c16f0932 0x246c62b4cc988c6 0x1a1c56d80b10a5a) (w 0x90c0b7899b09ba 0x1ba4635875f0632 0xf6c21187b50536 0x2f8c3d3851d16ce))) (q (q (w 0x1c2c3b385e3189a 0x2f8e2948ad69237 0x1d7c0b780d916da 0x246c3858c3d0b82) (w 0x1d9c3748c3b0ec6 0xacc14089109237 0x315e06c8cc69223 0x331e389888f0ed9)) (q (w 0x5bc665c3190385 0x5fc19484de999b 0x14a454345518aa2 0x2c41fd859d1496) (w 0xae46034ccf89ba 0x334606c88df1132 0x15f2669c59d07f5 0x146c2be4cd58ab2)))))))))) (q (q (q (q (q (w 0x3344231840c99af 0x5bc4044cd181b2 0x336611589049013 0x32c266dc6d50fb9) (w 0x33761ff8c410de2 0x1e1c0fe89f31325 0x8c3188a4b119e 0x7fc2ca809d048a)) (q (w 0x13e4496829b1232 0x51427a8819095a 0x2762d986030932 0x337404e86ed1961) (w 0x24dc1ff8c4119b6 0xae430344f58ab6 0x1e1c13b87908c0f 0x1c5c44388b50f32))) (q (q (w 0x16cc404870b07fe 0x1de464c87f49013 0x9544a2855b0e1e 0x264c4a2875e9327) (w 0x1c3a404c2551012 0x13d44044993928a 0x231c4b286c69013 0x1e1c3c882b90392)) (q (w 0x1da2363c46b0b66 0x1c343b886c7128a 0x95427a88090eba 0x1b1e0fe87da89eb) (w 0x3b23b4c55b1975 0x323c09187878176 0x3c21a9c35301b2 0x310606c88098246)))) (q (q (q (w 0x323e0de822d004d 0x18042d180cd14bd 0x297e15987e10372 0x13d43b48c9306a5) (w 0xef411f8cd686a7 0x31343628c190a86 0x36452f8bb101e2 0x2dac3af841f00da)) (q (w 0x1c7c159870b07fe 0xd4e2d7835309ea 0x1c3227ac3ab1555 0xd4e1a9875d1926) (w 0x1f7636a87dd0e2d 0x22aa52fc09d0ebd 0x2aae2d789ef030e 0xbcc6448cab1739))) (q (q (w 0xacc63180330e1e 0x16842d185d7056a 0x1b542898a7d04b2 0xd4c3ee846b15ea) (w 0x3294654872a8fbb 0x2e7412a8768973b 0x1ae415d8c508ed3 0xa6c2d982431336)) (q (w 0x29f42e3861104b2 0x30da5cec76908d6 0x8d4179857d0e76 0xad463186d90066) (w 0x168412c85130566 0x2e7453e85d90b46 0x29f42e3860d0a52 0x9a019c76908d6))))) (q (q (q (w 0xca0f4c09303d2 0xce3b4846b15ea 0x168415a82b305b1 0x8d62898a7d04b2) (w 0xce1a980330fb9 0x2df216cc3191061 0xcc3858353071e 0x31ac667870e8067)) (q (w 0x1b5438b87030f1e 0x14941ba829b0e1a 0x2c4669435383d6 0xe3e3c784dd150e) (w 0xe3c29483b30ac9 0x331c44786ed0ee2 0x14941ba84f90536 0x2dac391438f83d6))) (q (w 0x1c8439586d918d6 0xd4e48b8353071e 0x1aec1c7c93b14a1 0x1b541568905024a) (w 0xe3c35e4769823e 0x1b641568905024a 0x2040948092871f 0x7dd9276)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9408979023553701060770),(1,220453289377796),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,62871669684270893737582734),(20,9408924946269285400736),(21,68915560935102388437680265),(25,9445872508950461874263),(26,8560320698774942154901),(39,117661570228367),(43,7305658333200229924999),(48,55528558764037),(62,1026920227353051177),(68,30226244885681618611650564),(70,56631627014151),(71,586841311323140433901335412871),(78,77078355516860199715905577),(80,47830500802579),(81,77380587498685011130130452),(82,131957302001805),(83,572024229798355023),(86,14161494171),(87,968371786755506323),(91,224855832305670),(100,1135006070466060309),(105,4169401057653117083652),(134,990910129817288852),(142,549711271242537766875483488391),(149,5192923331761425220952177134469280),(150,1130524467044843668),(151,522471438348148774),(152,1463739704394113100),(153,633902075796053850299794063534),(164,35062575402973291883118612),(166,10773132750418941878276),(167,30225285519868054475153412),(168,10773389486384832880644),(176,563013729055580196),(177,1026915284316102788),(178,1026919682161090692),(187,10847144907794660253702),(192,95668787273862),(193,126455515504774),(198,2751725573),(214,55531041947701),(219,5369282601),(220,633901772789732084712219770981),(221,220455974060076),(224,121510263562405),(225,5839044646),(228,626466575623512185362320891945),(230,38387527064138660698177552),(231,102266259734690),(235,68725987065941),(244,62871669742819887916654734),(253,3355828239),(255,32988905898004),(266,990910129816895557),(271,261234070107906052),(281,5192923328738667778912251490336913),(282,77380587593332633129156776),(283,77380587593332631719485585),(291,522446696249196563),(297,102266662445202),(300,9445872508951536042172),(304,1153060608666992819),(305,56629010014249),(325,9408947493957323702462),(329,77380587633858430155210914),(330,1108009767241474203),(331,563017031214342189),(332,9224227824150620029075),(335,119687714655254476625207310),(338,4649142491166938669102),(347,1148557009375109289),(357,633902377990552182424973082774),(360,56628070391816),(363,69825498636358),(364,56630687858729),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(384,30528771529027799841030148),(390,116561924366468),(391,125358017388676),(392,125358554259588),(400,15089900570890291265540),(401,14462706768234515324934),(406,117661570228358),(407,126457663250566),(418,224306412503116),(420,923326993851793540),(422,563013731203326020),(423,932334193106534532),(425,2821370978069372237604958075886896483826147415),(426,986377388634980484),(427,2535578532576713813189424635822126),(428,119860593524899),(431,51132458647620),(440,72543150028157623897014408),(447,56631426162767),(452,572024229395554336),(454,69826572378191),(455,5131964669908601860763689257697313),(468,9076798001594171441302),(472,9999556640),(477,33853465129440271045066768),(480,131955422757063),(481,20771459338868439557629750568408170518),(482,16107839632),(483,1071984270166769830),(485,9076838537839242788999),(491,14757800630218742456338),(496,69823657410009289765077124),(501,50583239688212),(522,999917878962077846),(525,30829748429675369062522886),(534,563013731270484028),(535,4612109407376003186714),(539,549710667369995814319500083332),(541,1837521980522930254),(559,122610379292876),(589,8194407951708271570803958917775410),(591,15436906723),(595,35062575457030233252995092),(617,33853944789819433645621292),(620,1026939476591943827),(622,4026966036),(629,46730720731144),(632,4612235521361185718349),(633,454917444138770437),(634,6510190624),(635,6375989316),(652,77380587593332631719747760),(656,8449626711987856973988),(658,1080994217999302828),(659,1135039063399170220),(663,62129319985199),(666,53331481591816),(677,1153061708514320559),(680,9076838540037728886919),(682,1080995317645164718),(683,1144046262788145326),(684,1144045712428351662),(695,77078356160951918754439330),(698,38387674858794572700966962),(699,2147647507),(706,454910295165706260),(734,454892702778163205),(735,4280099542545560346656),(745,15053110685878018850874),(751,9076816018191838306482),(752,1144052860663316666),(755,309519165997522238921022537734),(763,122603130593312),(770,633901773564567410998137659488),(771,1153061699789250623),(781,1153061708313116862),(782,1135032458745126981),(789,213856219611140),(790,53332018872340),(791,216055242866692),(792,218254266122244),(793,1148557008704086178),(794,213858904293420),(795,222652312633348),(796,224851335888900),(797,959366236768223379),(799,9445872497403442266260),(802,3252517),(803,161079661477892),(804,3350821),(805,3186983),(807,3252519),(809,216057927548972),(810,213861052039244),(811,217707194990636),(812,216060075294796),(813,222105241501740),(814,224854020571180),(818,3350833),(822,218255205761028),(824,3252549),(825,3318085),(827,9076798001593969721415),(828,56631425687559),(829,27204004159657838140555282),(830,222657145061452),(831,217709342736460),(832,119989208362007767833165828),(833,218259904036963),(834,216060880781411),(835,60480052314153),(836,8523595835),(837,3285359),(840,140204712960173),(841,756685010740740136),(842,1026900988382969956),(843,954843394345042004),(845,1134987379439861884),(851,1143994578694602878),(852,1080944183911415920),(855,963850593599782998),(856,1035908187637710950),(857,729663412976517216),(858,810728206269186100),(859,1148557009375518910),(860,6308945939),(863,80273342496864),(867,33551012259561783586816039),(869,6912548900),(873,140203907317905),(875,1040449722765156487),(877,486444288650321940),(878,486444289657053225),(879,6936804533563708219540),(881,8892371076208741654664),(883,68726255427661),(885,5369266217),(887,486444291267928132),(889,55531042119757),(890,283753167957860360),(891,68725651431484),(893,633902378470248625024578281678),(895,9445759887621548179472),(898,454900949786730537),(904,17531121683047830522052612),(908,139100369002659),(914,13221224527),(918,8389304373),(919,563017031214735420),(920,77380587633869427754893516),(921,68726255394893),(922,68725181653069),(923,15302557813),(924,8523726907),(925,1035926876180766772),(926,38387527302855832113430532),(931,38387453461827544915755052),(938,563013732344258651),(944,995365344221339735),(948,626460530994648321387974164513),(949,15053106176229332729888),(953,1153061704957362352),(957,224855966539780),(958,68727060832288),(959,8389533793),(963,2147663877),(964,463924093772251215),(965,69827377741886),(966,4612208495363965493316),(967,140200551743650),(968,69825297276990),(969,5704745013),(970,9408812373322977894598),(971,56629546762262),(972,56631157776406),(973,2576113625202888476894500503994372),(974,28715308994614063085436932),(975,5838733332),(976,69826370846742),(977,51682885484566),(978,4161183766),(979,1153061709319864540),(980,53332153114677),(981,69827377725500),(982,8744567407048492089396),(983,1153060609405583580),(984,12819202210),(985,60480052568134),(986,140204712886460),(987,192970331111500),(988,140204712886453),(989,77380550740384577997488252),(990,522473087817113636),(991,69827377872990),(992,5704687652),(993,572017632124526614),(994,981897982156013608),(995,6510256196),(996,69827377872958),(997,1153061709319864508),(998,69825297104934),(999,68726255132717),(1000,1112492474403037332),(1001,102266461036706),(1002,3557064724),(1003,3556843525),(1004,5838807060),(1005,3320765255823988736044),(1006,7674683300412004638860),(1007,959370087072440467),(1008,1153060609606779061),(1009,712789),(1010,4462657538732693546664849452630048),(1011,633901772789628505770020831377),(1012,9261373532570748764310),(1013,122602056712224),(1014,9445872508950931939516),(1015,522474188402360356),(1016,1153060607593250925),(1017,69825498669118),(1018,55528894308372),(1019,572019281996005438),(1020,572019281996062790),(1021,16913244367),(1022,68727664812085),(1023,119688342123799251673104425),(1024,33854018585810625662386222),(1025,13221101638),(1026,9445881522749001547998),(1027,141295700902000),(1028,6509740040),(1029,9076798001593970114583),(1030,1139514621721690274),(1031,563013731673063483),(1032,63775701377060),(1033,37783212016548400624795684),(1034,4161183782),(1035,4280131069391414001684),(1036,463926291520200745),(1037,69827377856604),(1038,522471988305362964),(1039,9335160511064878760114),(1040,508950742452011053),(1041,62128917282848),(1042,1148555905367113890),(1043,27203708975711765798461486),(1044,10133700616),(1045,508960090515308561),(1046,55531511914578),(1047,574473397570256365456716431445),(1048,4698177577),(1049,1026919676791791668),(1050,8892402627796626964589),(1051,4612235521359776161861),(1052,81919790981188),(1053,9335092958717185171618),(1054,62128917102633),(1055,62128917102660),(1056,60480052248614),(1057,4612208495363965493268),(1058,563012082606833724),(1059,103915996954786),(1060,26642407433),(1061,563003285440069692),(1062,55531042111558),(1063,4280027468455894876180),(1064,828761849185280148),(1065,46732801359908),(1066,9408947495606255190178),(1067,11275468809),(1068,3210003713943249690656),(1069,47833453936662),(1070,4280081520999218651204),(1071,855785096082620477),(1072,53332622876704),(1073,6510329948),(1074,963849490866184201),(1075,2147549191),(1076,855787295642878097),(1077,10805747734),(1078,9445881522749001547966),(1079,69827176046639),(1080,2147647493),(1081,3557081110),(1082,972894631594008597),(1083,47833453740054),(1084,8560320698775009263749),(1085,563017031214735452),(1086,29139205685253),(1087,454892702174330888),(1088,9076770979996205498463),(1089,67627347927078),(1090,55528894308390),(1091,9371909852130196578344),(1092,4649007398023202455628),(1093,79171279986697),(1094,1044961022799282285),(1095,4280131069389736157225),(1096,8855473082259450224692),(1097,9445818464106941358256),(1098,3221561382),(1099,60480052420678),(1100,495452589698629654),(1101,1153022671824634001),(1102,77681158607051135227404424),(1103,572024230469492830),(1104,68725181661204),(1105,631419243840446821342454792354),(1106,55531041751060),(1107,103915996954748),(1108,1031448570488528965),(1109,60480052568102),(1110,69827377668156),(1111,846777897162416149),(1112,1144046262788087982),(1113,38387490413869084560539692),(1114,56631157776422),(1115,68727060832350),(1116,27179261958),(1117,572024780225306694),(1118,9445818436615929086112),(1119,7859141737249454235781),(1120,9076870067985173766183),(1121,563012082606833700),(1122,7583858705),(1123,6510329873),(1124,1153024871049216145),(1125,8781505959783715618961),(1126,5192923313021008769871601545658436),(1127,56631627538470),(1128,6912925703),(1129,633901773121805020831254225044),(1130,62128917282833),(1131,16913170549),(1132,9445872513900143747260),(1133,56630687973398),(1134,9076843046387410083975),(1135,5839044670),(1136,981897982156251301),(1137,1022420481855627428),(1138,1022418282630906004),(1139,8781690634858913120422),(1140,130303671771268),(1141,1085495069048594558),(1142,8892371100950437871782),(1143,43985028849681),(1144,62129655119889),(1145,9372026932528314458153),(1146,60480052453414),(1147,8191210148874247389329),(1148,8449437547608159715461),(1149,572019282331623472),(1150,56631627399206),(1151,9408947495607328972962),(1152,55530034888709),(1153,631423777755100336306609701014),(1154,139100905914530),(1155,9076870068535266418886),(1156,77380661402831873436385442),(1157,9445881518899099295766),(1158,32988906012692),(1159,1130533264211607716),(1160,1139546510780178601),(1161,125355601207437),(1162,16913301621),(1163,15302295669),(1164,454896551270432809),(1165,5192923328738704775972192806240343),(1166,131400163344446),(1167,6936791013411459964949),(1168,7584096350),(1169,563009333827960868),(1170,3136320334185749331972),(1171,6778749013),(1172,62128917086216),(1173,6510256136),(1174,140204713017532),(1175,572019281996005414),(1176,56826302738913760392159300),(1177,1080994217999442085),(1178,981902380337037398),(1179,77380661434341670282518580),(1180,9445881522749001416894),(1181,102266460979345),(1182,26642407428),(1183,828759099197349949),(1184,2751725588),(1185,572019281996062761),(1186,139103724535895),(1187,572007736318550042),(1188,1837530776884428881),(1189,369309464572100627),(1190,563003285440167968),(1191,508967237811044429),(1192,990910679573217301),(1193,2147549189),(1194,2751725590),(1195,60480052568105),(1196,1004372544080191591),(1197,609139043659274608960014188710),(1198,34088216174613),(1199,37480722248671019093557292),(1200,490942942623146004),(1201,633898146602546530435076145214),(1202,1153054008510218385),(1203,76170185763930494244798588),(1204,567488191758975020),(1205,522470889196527684),(1206,5838979091),(1207,507923),(1208,262163),(1209,69825498669088),(1210,33854018585804027250196524),(1211,1153061709319692478),(1212,9445881522747390746814),(1213,53329065574417),(1214,5570543638),(1215,77380587498728999716487330),(1216,7674777876553801015436),(1217,9445881522748665594029),(1218,17114833111),(1219,13221855373),(1220,56631426072617),(1221,140754603065566),(1222,140754603065439),(1223,3221561380),(1224,9445881522749269713084),(1225,9334863241595782357032),(1226,563017031416119393),(1227,8523227183),(1228,55531042111529),(1229,47832111587335),(1230,1144034165945630846),(1231,1148557009710989502),(1232,130299712094288),(1233,1153061704957296800),(1234,9445579739232098230292),(1235,125906632220841),(1236,140204713099486),(1237,508967236401504301),(1238,467979118061809218722101575756),(1239,68727262117947),(1240,9408965508355497582782),(1241,33853944789827131569438764),(1242,9999482888),(1243,108312969494662),(1244,37480832969667857997201452),(1245,76471790025011701868167220),(1246,53331616120840),(1247,74357129229057801099329671),(1248,972895727079120967),(1249,4132331908230449299472),(1250,4280131069388460826629),(1251,62129789599789),(1252,6510116881),(1253,9408979023553701462238),(1254,225206922155048969),(1255,4649007399672469897292),(1256,999917878961684551),(1257,9408979020803647135934),(1258,56627600588807),(1259,1085494518219399313),(1260,3288719382),(1261,27491079413798),(1262,56628204609558),(1263,22542538678277),(1264,1153060606586691772),(1265,14026326024),(1266,5839044627),(1267,6912925715),(1268,8389402718),(1269,9408974517205159870566),(1270,46731995906053),(1271,522476937315917860),(1272,59380540940324),(1273,56631426277455),(1274,1783495277937410080),(1275,4280099542545291911236),(1276,1135029716073300092),(1277,12818202662),(1278,77380661380308928101482672),(1279,522476937315917892),(1280,2751774756),(1281,1153061709319864501),(1282,44535388880904),(1283,3320765255821505380356),(1284,9999933481),(1285,9445881516150925017278),(1286,2751725575),(1287,1144011620587798544),(1288,38385534833790349327089670),(1289,33853944789827131569438781),(1290,1837521980321570894),(1291,53332488609824),(1292,1026940575633997924),(1293,69826370846779),(1294,4094124070),(1295,633901773896662832675353378978),(1296,13221019656),(1297,6912614447),(1298,9298122836802494185504),(1299,1026940575633998021),(1300,68916815471344631917691028),(1301,1824027674583752780),(1302,1783495277937418316),(1303,1004420928631717972),(1304,563012082606932016),(1305,103366442524835),(1306,1130504673687797908),(1307,9076798001593969074199),(1308,55531847393350),(1309,9445687830027510120464),(1310,70427898945374174525563028),(1311,60480052543575),(1312,1080983771162443888),(1313,7859209291242790887558),(1314,5132058759699407531524040141357188),(1315,74357498236005667501834374),(1316,633902378359595187678180262094),(1317,60480052568151),(1318,1144052860663341242),(1319,9445881522748665798861),(1320,7674638264415596716172),(1321,4787215711312250152694669966196900),(1322,53331616104480),(1323,2147663879),(1324,8389304402),(1325,572025879535558743),(1326,68726255534157),(1327,631425893079591755745008721961),(1328,463924644199129120),(1329,2990405),(1330,56629009989679),(1331,56628204453895),(1332,31131979902594524645572612),(1333,13356277840),(1334,806211411294044242),(1335,14462814868921438027822),(1336,7674638256168252850309),(1337,1148538315999994054),(1338,436895898468458528),(1339,55531511914501),(1340,5838635016),(1341,131407076188294),(1343,563012082606972988),(1344,1148550411634221218),(1345,55531042029576),(1346,1067416890140016708),(1348,62128917299232),(1349,508966138030718993),(1350,46732801130504),(1351,636374026570292702559656329352),(1352,62129319985231),(1353,51683154124822),(1354,122603130593372),(1355,56630687957060),(1356,68915560935102388437680260),(1357,68725987065936),(1358,5838544903),(1359,8892375604550803300525),(1360,3394583752918373408805),(1361,1085497268072390820),(1362,9076770979996407218326),(1363,97314363261036),(1364,572019281391935567),(1365,4058770141607484596265),(1366,54432000286740),(1367,7010609527006506008721),(1368,55531511914516),(1369,563003285842878496),(1370,522469789684899860),(1371,4649011904371877331020),(1372,5839142982),(1373,9224480049372071608498),(1374,6510313552),(1375,7268863942938726662278),(1376,5838905376),(1377,6509994006),(1378,544758000333941088814342766726),(1379,9445881516150320775343),(1380,6494042131851214160008),(1381,103911633887282),(1382,9445881521099398504670),(1383,37783101318059662709833774),(1384,1031427680908943508),(1385,62129185644621),(1386,609136625549358437523493552262),(1387,1153061708312993982),(1388,140754603090127),(1389,5838782483),(1390,68727261798450),(1391,972894631594926228),(1392,9076798002144061571207),(1393,999917878962151559),(1394,72846340682231216505757705),(1395,56631157776425),(1396,9335137996365948010660),(1397,2147663889),(1398,5838733320),(1399,1044962115666501694),(1400,74357129229057803783684231),(1401,81001608947363808570089476),(1402,14831853662),(1403,1130525566757953671),(1404,572025879736934462),(1405,9445818463007429755049),(1406,9408979020804318355618),(1407,1153061706366836926),(1408,4026966052),(1409,1135039063399170237),(1410,9076798003793396162695),(1411,77380144848956864620781744),(1412,491573),(1413,10773132750418941878293),(1414,1148557009375502556),(1415,13503584177088541343783),(1416,936845489248239752),(1417,51682885287958),(1418,1342316552),(1419,88255274414892394825711620),(1420,62128917159968),(1421,9408911461862038323398),(1422,121503618965536),(1423,1837528577726980174),(1424,9408924972660920205478),(1425,4685878361574743728172),(1426,522473088689348653),(1427,508963389252026455),(1428,4685932413567103205380),(1429,563017029805056045),(1430,30829305680793252013326340),(1431,563000534513369133),(1432,5172633493308612027649046307143830),(1433,47834259144711),(1434,6308945958),(1435,4612208489866340220978),(1436,8389402641),(1437,68725986951200),(1438,572018181947047958),(1439,1026938924687958057),(1440,4612208498113348337700),(1441,563012082607030308),(1442,110016824881920224040419396),(1443,161082346160172),(1444,307042983687550624507871477804),(1445,508950742586228783),(1446,59928753053766),(1447,62127776063527),(1448,307043285955912527111399260236),(1449,14757823148216879308818),(1450,999917878961578119),(1451,2353039319001465177594693394219044),(1452,69826371084375),(1453,38386900045993434027507756),(1454,53332622811168),(1455,2140029502323630850052),(1456,72240992499850645983035528),(1457,2353007120167293719528285115924486),(1458,62129789739056),(1459,119860593524832),(1460,3320765255821304053764),(1461,56631627538473),(1462,60480052051990),(1463,60480052076566),(1464,1787976882365546500),(1465,9445872506201615990972),(1466,1153051809486839968),(1467,572024230469533775),(1468,69824827506767),(1469,56631426015279),(1471,1783478785128718412),(1472,3320796782121629925382),(1473,8117526774614708363397),(1474,5838979122),(1475,5838979125),(1476,50583239688245),(1477,62128782958640),(1478,9076870067985174806567),(1479,1548341),(1480,9076870068535266394151),(1481,311998673111909853079594975308),(1482,572025878663061566),(1483,37936372719621),(1484,116561924366485),(1485,8389042196),(1487,11207688245),(1488,572025878461669447),(1489,1148550411634647206),(1490,454892702644117512),(1491,9445881521099197178046),(1492,459414994304696340),(1493,55531042127892),(1494,17531343052985563626119172),(1495,563013732344225877),(1496,180241),(1497,2535576056092172229027221800861740),(1498,1112492474403037348),(1499,126457663250599),(1500,34156250045217882449068076),(1501,572025879938302012),(1502,572019281593294880),(1503,572010485164728400),(1504,28715419661567706661961732),(1505,34156176249234388490338350),(1506,126457663250575),(1507,4612235521360380002349),(1508,8389402704),(1509,22541464928263),(1510,391858250309730311),(1511,563013732343971899),(1512,1153025970829262897),(1513,508966136889974829),(1514,310770916827136005),(1515,9335083949869669654692),(1516,69825297096763),(1517,1148550411634647238),(1518,3689794720588882346055),(1519,1783487578738401321),(1520,13429788191944442880044),(1521,1153061706232479855),(1522,846776247694762153),(1523,563013732344234035),(1524,123314603001751481291939888),(1525,141304223744096),(1526,29140078370836),(1527,1085497268072390852),(1528,9445881483161414942880),(1529,5839142919),(1530,855787295642746929),(1531,981897982156111924),(1532,29017724957491957525372972),(1533,1035947774888738918),(1534,141304357847136),(1535,9408924972108949561510),(1536,68727664771132),(1537,522473088689184773),(1538,98962489647125),(1539,1153061707239112815),(1540,10847144917140509089798),(1541,6789194545579406163977),(1542,5192886172401683367290121199845428),(1543,572024230469156911),(1544,572019282331172911),(1545,10773348932546904498180),(1546,77380144641767090962055328),(1547,74357830281905344559308966),(1549,59928551669828),(1550,9335137994716478775460),(1551,572024230469533743),(1552,508967238280519717),(1553,2576175537620538743601358491303982),(1554,279805279438555332391464910852),(1555,62129655373872),(1556,1148555360443424943),(1557,1476558855),(1558,9445872508950931685538),(1559,1044962114592628775),(1560,1112516666678870180),(1561,74357498236005667500867606),(1562,37782363340203724858834988),(1564,53331011706888),(1565,1148557008569884834),(1566,9445881522749001294014),(1567,9445872508948314398882),(1568,6510272520),(1569,74357498236005667501695111),(1570,522464291522715668),(1571,10773348945741916471300),(1572,77380587593330981109899426),(1573,8892407130847169839230),(1574,1139532216055480416),(1575,5192923327529889708908190853595304),(1577,47831507533831),(1578,26391030841351),(1579,34156139364759488243793961),(1580,2147647505),(1581,508967235126427693),(1582,4279883343371408932869),(1583,131398552305705),(1584,116562259910788),(1586,1153060608063275196),(1587,9335047913926496157736),(1588,76471199377912325420539956),(1589,1148557008704340130),(1590,9445818437715709255840),(1591,8855193813450605527072),(1592,8191286718314249896081),(1593,9335083949870810767524),(1594,88517128822804),(1595,121504558489687),(1596,222105442885678),(1597,14610330268667235426382),(1598,34155881069802362478182404),(1599,125358352932996),(1600,1044962115666583639),(1601,12080021537),(1602,11207614486),(1603,574473998380395573308752715798),(1604,1031444175731146949),(1605,1153061709319946447),(1606,127005673316405),(1607,72845455396146612939137166),(1608,6509895702),(1609,6510272553),(1610,119688342123799251673145385),(1611,3726481021160122490901),(1613,2250741493062791380996),(1614,544758000333580755205829763093),(1615,5192923322693485368541051275878441),(1616,55529364168745),(1617,567488191759032366),(1618,6510272565),(1619,56628405936150),(1622,9076870067984973611171),(1623,6510272532),(1625,56630687735849),(1626,628950011488500571691467317289),(1627,9445818437715709305001),(1628,105009669398550),(1630,990909580061589652),(1631,4132331908230315040784),(1632,3557105696),(1633,6509994025),(1634,1881775085291697127428),(1635,594280133827329053717621604405),(1636,122601385476118),(1637,6912925734),(1638,6912925737),(1640,1153061699252314182),(1642,5192925804921273132636621099106478),(1644,1139543209560907938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754805,get4 s2754805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac14d8a89198d 0x24143ee86bc94fb 0x1c9c36c882b055a 0xdbc27c891714fa) (w 0x11ac0f5852506f6 0x223c0e4435386a6 0x47c3b4838f0536 0x14941b7837b06a6)) (q (w 0x7ae48b84f903d6 0x1dc438b8c9f0e55 0x13540bf832c86a7 0x1c3c0bfc4ef09ae) (w 0x1b54389889f120a 0x15743b6437b87fe 0x124c14d8a7d193e 0x2a24393438f88d6))) (q (q (w 0xa6c64f81c88ed3 0x22440bf89048393 0x14a41bd81c90db2 0x171c1a9846b0c1a) (w 0x17e42cc85a10b46 0xffc48b81eb0f4e 0x2ec503417f8536 0x23ec2958aaa83d7)) (q (w 0x17e60918bbc86f7 0x5fe01982b302fd 0x9c1c884ef09a9 0x264a3eec93b010a) (w 0x20ae2358713113e 0x245c1c789451121 0xd4c235860d1056 0x171c2ea829b0b46)))) (q (q (q (w 0x1af21c7c3470e62 0xad448281250fba 0x47c0e486d91122 0x1834294882b071e) (w 0xa6c48b835308d6 0x171c2d185a10b32 0xd1c39885d50bb2 0x5fe019817f0566)) (q (w 0x726163855315ad 0x1aec49d8085004d 0x123c08f81250746 0x24140e488870922) (w 0x1b5463382ad056a 0x21622e843907fe 0x267404e863317f5 0x27650c835917ee))) (q (q (w 0x24143c785530c35 0x328436c4125856a 0x72614d81250dda 0x164c12281f116ad) (w 0x1e0c0a28919120a 0x7243b887010e56 0x119448b829b013a 0x276231846b08d2)) (q (w 0x218a0e4ccb50e55 0x117404282b3013a 0xcc0bf843908b6 0x5fe08f89a2813b) (w 0xee435d81291301 0x7b40bf84950746 0x10e4633852503c2 0x1c4c3e587b506f2))))) (q (q (q (q (w 0x80409187e4848b 0x168c2e386110c1a 0x1c3430085fd09f2 0xffc12288870e2e) (w 0xe3e169809486a7 0x91438b876106a5 0x327405142458e26 0xd4e0588cae8147)) (q (w 0x16bc051872b0372 0x17f43b884f90b46 0x2dd2376c7b50c02 0x1f2c29287318592) (w 0xecc3c14761823e 0x1d86248848f0ec2 0xd145e680b90c71 0x12b44e2835d0b22))) (q (q (w 0x11a40a286db0dba 0xa0c17046db88ca 0x14940f082c90dbb 0x1641c741e18f96) (w 0x20c09481950466 0x1b6c36885631192 0x267439581450772 0x7843b887010f06)) (q (w 0x4aa0f0c9170746 0x4ae08f85d50506 0x1cac1218c970fe9 0x78424a812b0ee2) (w 0x117422d84390ec2 0x9ba095c2450dda 0x79c4cf859f0762 0xb2422e87cb0a4a)))) (q (q (q (w 0x47c39841e188c6 0x11743e5852503c2 0x914376812b15ea 0x32bc05d86308257) (w 0xae45bf896d141a 0x12540948233075e 0x1e0c46a81230da2 0x2bd421c812b0e02)) (q (w 0x32f2095c2450dda 0xffc2fe85a306a6 0x2dd429241e1813a 0x916235886283cf) (w 0x2740958c7703c1 0x30845b1409d8066 0x2344294825b0172 0x118c30d824309ba))) (q (q (w 0x2143d384f91512 0x18cc381870f0b66 0x1c4c38b82b31876 0x21614d84a10daa) (w 0xcc1598ca50e4d 0x78609481e88257 0x96e2b285291315 0x31c05c86391291)) (q (w 0xd4e12184dd1336 0x96a0f0c93b03c1 0x118c232829b06a6 0x1a1c2028b6c84b7) (w 0x30ec0b7861b0a52 0x118c12d86d918d2 0x96e3d384f90566 0x2a2412d82b30391)))))) (q (q (q (q (q (w 0xcc04e80850256 0x125414d83528393 0x2fda12dc49108ca 0x96c15986d9024a) (w 0x782092c49108c6 0x267436882ad0106 0xe8c1dc81250e02 0x10e422d845d092a)) (q (w 0xcc042812b0392 0xb92042c123013a 0x186c0948529154e 0x12441dc84630d76) (w 0x2f8c2b34125892a 0x319c092817f0426 0x1f2c3da84f90872 0x1b5438987171876))) (q (q (w 0x159c10986dc824b 0x4ae164861b0a52 0x90c3ba80cf13b9 0x30f42e084850596) (w 0x47c37c8a411876 0x4ac21c8a9482ff 0x17542fe87cb09f2 0x49412a8ac102fe)) (q (w 0x1f2c28e851f0066 0x17542fe845b013a 0x17f2095c937010a 0x21409585d5163a) (w 0x2a2c368412b8246 0x1f9a0bfc78311e6 0x147c3d8817f0252 0x2c74380860109f2)))) (q (q (q (w 0x4ac09181250f06 0x21604e8033010a 0x216204ec5f90e25 0xa6c37c890503e2) (w 0x11ac3b4846b1512 0x21409182b3013a 0x11ac637409d8066 0x107c4a88940824b)) (q (w 0x124421c85fd0b46 0x274092846b07fe 0x24ba042c033010a 0x48c042409d82de) (w 0x49651986d8810b 0x1c7a095c3a3004d 0x1ba4159863314be 0x246c042875d0e16))) (q (q (w 0x5fe01980850ece 0x23ec27c84ed189d 0x61c47a41c9898a 0x14ac0e481879602) (w 0x32843ae89450ebe 0x5fc15a82b30e3e 0x1c2c01987630536 0x5c431c41c9810a)) (q (w 0x2fb40c780b9018e 0xd841a2895f027e 0x14ac47d8b590ad2 0x25143af852b030e) (w 0x32840e48c4d06fa 0x1c2c2f182b30e3e 0xa6c01980850ec6 0xae4664413f82fe))))) (q (q (q (q (w 0x17042a68ba7100a 0x175406c8c570ebe 0x1c2c3ae852503a2 0xde427c80330ec6) (w 0x17542fe8c4d0f96 0xcc48d8085027e 0x23a0b8c0850ece 0x47c36282331276)) (q (w 0x29e4076805900ce 0x32c06686bf01b2 0x28c38f81b90162 0x17f427c85a30bb2) (w 0x4fc38586e90c02 0xcc042875d0b5e 0x4a444580f0811f 0x13bc57740a3823e))) (q (q (w 0x28c0f3817f8572 0x13e41bd875f01b2 0x61e3ae87630e16 0x6e62d0859912b5) (w 0x59c0e4cb3d1669 0x6e606c85290372 0x78627e84ff1645 0x6e45ac85670c1e)) (q (w 0x1d8c38589430ebe 0x6e62e3837d0eba 0x61e0dc81870bf5 0x61c109817f05c9) (w 0x250c06c875f0146 0x1d74047845d189a 0x4fc01987630e16 0x1d7a047c08502e2)))) (q (q (q (w 0x1c2c12a89451966 0x23ec3af417f810a 0x25fc5b386bf0aa2 0x16642eb80cb019a) (w 0x234c27c851f0a3a 0x1ba430085fd18ca 0x6e62958b6e830f 0x12d40f3ca0904dd)) (q (w 0xc4c26f83c70b3e 0x364589840d02ce 0x9040f34233893a 0x182c577827b096a) (w 0x13e42b385290466 0x79e06c81b90ebe 0x19c17282290d89 0x5740ca87b1039e))) (q (q (w 0x16942ec8a53027a 0x1d7c24e81e70bf6 0x1ba406c80a30372 0x18020c3c71f030e) (w 0x147c0ae824114a6 0xb9415c87b104f6 0x6e43af80a3093a 0x61c10986e901b2)) (q (w 0x1c2c047817f0e3e 0x5c409f80330ec6 0x16c5034033810a 0x16e3bd80ed01e2) (w 0x216296831f0f65 0x323a02dc05b0689 0x13d402d408f8102 0x16e2348465031a))))))) (q (q (q (q (q (q (w 0x13b209fc3d30815 0x4f426084c3093a 0x15ac0ca82f309f2 0x1ae10d806b11de) (w 0x1c4a0b8c62b0cdd 0x8e40d4417f8c4e 0x124421f8948830f 0xc5463e41e78926)) (q (w 0x96e3138afa8467 0x29ba06dc0db16e1 0x292c467865903fa 0xce400f83048597) (w 0x19c45bf4353867a 0x125419c836306a6 0x18c406d813e86f7 0xce417f82f716fe))) (q (q (w 0x30ca09fc31911a2 0x137a1c7c313080a 0xc6466843b18b42 0x124c19a840c8773) (w 0x2cc31884f516fe 0x3b40788a9d0036 0xdea25ac12301b2 0x30fa1bdc319027e)) (q (w 0x100426545258c4e 0x7c25845518b22 0x2f45d445f9803a 0x1b760678ac28db7) (w 0x1a1a376c6270065 0x1c2c0198beb0a56 0x1d7c3b184b50632 0x2692376c6ed096a)))) (q (q (q (w 0x16bc05e81490536 0x1cc637485248293 0x28fc46781fd0291 0x8ec398871f0932) (w 0x12d431386ed0eba 0x1c6638c86d88293 0x1fe45f58cd10ecd 0x12d43ae87630632)) (q (w 0x2f465184dc8e63 0x15d23b0cb870c06 0x52439845758802 0x1cc64be88da8293) (w 0x24023b4c1d311f5 0x9dc26847a780c6 0x2c1c30247cb9132 0x144c313823b04b6))) (q (q (w 0x131c2ba460589ce 0x1d9c29587cb0f86 0x90c13e81730ec2 0x16cc25a80d9170e) (w 0x15d625a86050ec6 0x70c53c81671815 0x1f4c56880b10632 0x5644d382b30502)) (q (w 0x12d437485750e3e 0x1e6430588988aeb 0x1bb42ba81488c0b 0x36430288de8293) (w 0xcea302c3190aeb 0x1a3431782f900c6 0xf441c58475156e 0x234455c8899081a))))) (q (q (q (q (w 0x1bb64f3831901b2 0x52625a81490ebd 0x1ffc1e48bf30c61 0x31f415d83f708de) (w 0x2bbc05880bb0166 0x1d861c687d901b2 0x18c408d803901c5 0x11bc36287ff0106)) (q (w 0xae415d8c4d08c6 0x2cc0518c7d1762 0x36457787610176 0x107c26c838d0fb2) (w 0x1c2c3b183ff09de 0x2fac3138149128a 0x136625a875d0066 0x137c1cf839d0231))) (q (q (w 0x9ec07e81670572 0x169c127824d04fa 0x2f923b0c59f0482 0xae43d8827b0482) (w 0x1f7611c88688f97 0x1f2c3ee8bb10d89 0x2514159828101b2 0x12d4374814909b2)) (q (w 0x1f2e4a2814889b3 0x18da119c2330819 0x9ba3f2c8b910e2 0x168c2d485ff0972) (w 0xacc20f83f707fa 0x18c464a891e87fb 0x22540ca816d027a 0x4ac37547e780da)))) (q (q (q (w 0xfe413782f302ba 0x38a095c59d0b3e 0x46c26f80a900a2 0xe4c1e083950232) (w 0x9e04187b1004e 0x93c3b0832905d5 0x7bc52984c10062 0x1274095802702ba)) (q (w 0x251c3f340278106 0x2ec05980ff0426 0xffc5d886c5004e 0x28c21c87630dd2) (w 0x1f6406c806d01e2 0x117462685f5083e 0xffc1c683fd08b6 0x2fac38584d90292))) (q (q (w 0x189c3b187cb0566 0x1c2c50484b50066 0x20ec4a24027896a 0x12d437484d90292) (w 0xc2c2604027804e 0x18d432f403382be 0x2a606688f88147 0x241a08cc4491801)) (q (w 0xcbc20e412b8a86 0xca606086308293 0x14321c9c1690e21 0x1540c0439586ca) (w 0xcf21fec4d709aa 0x1c8226cc0f1146e 0x16aa2a1c833102e 0x18022cec1390276)))))) (q (q (q (q (q (w 0x1c722fac51b056a 0x1b02388c71b0fc6 0x1f8c34b47cb80d2 0x3c37287e7804e) (w 0x6523fcc0130012 0x514036887f03e6 0x1f2e3e580f29057 0x20ee1c88011065d)) (q (w 0x1c6a42cc29d0f35 0x2f9a438c5b10b66 0xaa44b4487f8b12 0x17c42c185f29117) (w 0x11b429886128be3 0x15341928b1a911f 0x234e1538b08919f 0x23be28184fb16c5))) (q (q (w 0xa62479c2b50f61 0x2e8a14cc5d9055a 0x21e202acbdb00aa 0x249247ac15f11ca) (w 0xfac1f3803b003e 0x133a01dc0ed01e6 0x234078803d007e 0xbb41778412811b)) (q (w 0x1ae1db806a91f3 0x144632e86a10a21 0x1b121d7c3af129d 0x9c3a04901876e) (w 0x211c36f49078fc6 0x4ec26d49178502 0x9c3884919826e 0x255434947118e3a)))) (q (q (q (w 0x27bc0ec818e9237 0x4dc473491f8282 0x144c55148e78276 0x253e1ec859c926f) (w 0x253a1afc36306bd 0x1edc239494f8baa 0x1ede1b38c2288e7 0x254609d81350979)) (q (w 0xce24adc2770f31 0x253a1bfc37f062e 0x170c2ce494f8b86 0xf7c1ac495f8b8e) (w 0x175431088d886b3 0x4d428984c092fb 0xe143ed497f8276 0xe6c1cf89029303))) (q (q (w 0x13421cfc11b0b86 0xf9a4c5c175063a 0x151c0a44993879e 0x170c30c861b0b46) (w 0x1b6415981248293 0x267623189a8824b 0x268e076884901e5 0x137c19283591489)) (q (w 0x4dc00780090026 0x268426043598276 0xc4c40184c09343 0x8724d2c51d1007) (w 0x113443d40a38146 0x1a8c30f86590b8e 0x1bc429f82c90b82 0x16d43aa8463027e))))) (q (q (q (q (w 0x7dc490838b0a52 0x13ec1d9856b0aca 0x199410e413f8c06 0x13641a2806d00d2) (w 0x19962318489089a 0x21ec2c58a5d1111 0x1abc1ec85c30cca 0x240098603027e)) (q (w 0x1f3c2da8755001e 0x15940fb89210716 0x4fe27d83b30ad6 0x1bc41ec85c50cc9) (w 0x11ac40d852b0d5e 0x24009813f0e02 0x1f3c2da8755001e 0x15940fb89210716))) (q (q (w 0x4fe27d83b30ad6 0x1a52332c4511035 0x3c0048013027e 0x1404444413f8dfa) (w 0x171c49089951353 0x2435783d90b3a 0x1bf42d6800f0026 0xe2c64489a0932b)) (q (w 0x268609d813506fa 0x3a44b78cc504f5 0xbcc19f806300ba 0x13e428189690982) (w 0x10f43aa84950bde 0x180c09d8135132a 0x176c4d085ad0b8e 0x1abc2e183d90b3a)))) (q (q (q (w 0x4fc00780130012 0x26561d989210dfa 0x15924eec43d1579 0x27744d4856b03ee) (w 0x24841d989a1132a 0x16742ed86030dfa 0x2435785c307b2 0x265609f800f0026)) (q (w 0x20c4d0cc890981 0x46c2f5801709f2 0x4c08f8489024e 0x4ec09a800f0012) (w 0x21d43cf49a988c6 0x171c2ed89a9092a 0x26823cfc5ad0b3a 0x1bc42b2854d09f2))) (q (q (w 0xf6c30f88db0a52 0x3643cf85a30792 0x3c009841f01c6 0x118c1d9813b026a) (w 0x248416483ff027e 0xdea1edc6fd132a 0xf6c2e086b10246 0xecc00780090026)) (q (w 0xdee490899507c6 0xaec15e8acf0ac9 0x4c358852b0f92 0x1c0437e800f0012) (w 0x149c40184de87b7 0x17841a8834b0aae 0xf641ed85c50b3a 0x119c235846d0d5e)))))))) (q (q (q (q (q (q (q (w 0x156c09f837b0e02 0x3c0048013037e 0x71409d8137026a 0x4fe49083b30396) (w 0x138c06781231235 0xd644588919083a 0x118c0e2855b0b8a 0x4fc09d813518e6)) (q (w 0x1c0423586af07b2 0x3c00980091242 0x198414386528397 0x87438c84dd0f42) (w 0x1bac27680eb01d2 0x208c46a8951067e 0xd9c28284f906ca 0x15a45a885651446))) (q (q (w 0x4fc2f183b30ab6 0x248423684670942 0x4c0e586b10a56 0x3a6380800f0012) (w 0x72e4a780270dc9 0x14bc2b287391785 0xecc35884990a56 0x1a54380846d08ce)) (q (w 0x248409f81cb01d2 0xd2e00780090026 0x78630781e10ac9 0x194440a803d02ed) (w 0x28ac19e81850e32 0x135c1ad831309de 0x14cc305835909be 0x4ec09b81e10a52)))) (q (q (q (w 0x1a5423684670766 0x16742e384c501d2 0x1abc1ec834b0b8a 0x156c0e5870108d6) (w 0x3c00980091242 0x6c5b440e9827e 0x20b455883cf15a6 0x248427b85bb12d6)) (q (w 0xbec19f884d007e 0x3c00480130d2a 0x4fe1d980e90dc2 0x111c33f80630d01) (w 0xcfc01f813f0912 0xbec4b5884d09ee 0x2400986950b76 0x1b8449083b3001e))) (q (q (w 0x26941ac413f81d2 0x112c370417789be 0x4d40bb434b81d2 0x11da0bbc13b026e) (w 0x1a340bb86b10a56 0xecc5a886590a52 0x1abc09f84a11242 0x1bf400780130012)) (q (w 0xbd407583ea82ef 0xd2c24a87e302ee 0x5de07486e10766 0xd66236899d0e01) (w 0xdee23389850e01 0x1bf41bd835902ed 0x3a437087e30d5e 0x248400780130012))))) (q (q (q (q (w 0x15944b08b5082ef 0x1c04236852b01d6 0x5dc2e285c30d62 0x128449086fd06f6) (w 0xecc1a58495027e 0x4c00487e30d5e 0x5de07486e1001e 0x206c15d82bd159d)) (q (w 0x1c0457c846708da 0x4c2e285c30d62 0xce21acc00f0012 0xc4c1e7805f1702) (w 0x138c26f880f0d26 0x1a0c2948acf09ae 0x2be43078c0f0de2 0x140c280867f1646))) (q (q (w 0x24009881b0b92 0x128409d8137001e 0x14043c6405f8b62 0x17c44443db85ea) (w 0x17e2d883db0fc6 0x1592244c4f90981 0x4d41c584f71152 0x4fc49083b30276)) (q (w 0x17c0758ab489ef 0x1abc0bb835909ee 0x4c3f185b1092a 0x24841d9800f0012) (w 0xd2c09f80e90dc2 0x3a43f186e080bf 0x206c3aa888882ef 0x4ec09a84490912)))) (q (q (q (w 0xbcc2d88177027e 0xcf41c2833f05ea 0xecc02f80e90dc2 0x311c38c434b9242) (w 0x14a447384ed030a 0x12fc33f8b510c8a 0xe141a586fd06f6 0xbcc17a82fd0626)) (q (w 0x4d42ad833f067a 0x1b8449083b30276 0x17c09f84a101d2 0x4c00481770d5e) (w 0x137435a405f801e 0x4ee22885f081d3 0x4ea09fc5ad1085 0x17c37441778536))) (q (q (w 0xd2e27c881a80bf 0xd6622b86f71141 0x61e09b8135030d 0x164421c87f10955) (w 0x122606a87a486f7 0x14ac0b384df0d61 0x33c3d0827f0a52 0xbbc17682f1083a)) (q (w 0x171435844f780be 0x1072282c4f715f2 0x17c17782ed0bee 0xf6e22983da8bc3) (w 0xa3c0ec8a910fb5 0x227c2b281f90b16 0xa3e295892f0ad2 0x2c7c0c288d50439)))))) (q (q (q (q (q (w 0x194c32e84ed0cc2 0x286427c81d90976 0xecc5b281e10aca 0xbac1aa82f10ab6) (w 0x14ac02f8349069e 0x78623684670d62 0x78201dc0bf0075 0x171430482bd0576)) (q (w 0xd241aa834f16ce 0xd9c24741e180be 0x1acc1d98565051e 0x14ac0f0889f0b9e) (w 0x78602f85c50d62 0x231c46a846d163d 0x1bac5ea893c851f 0x8740dc816f00da))) (q (q (w 0x194c32e8661051e 0x2d942b281d90cae 0x114e5b3852b0766 0x17c1a48355069e) (w 0x1aca304c2bd0576 0x943cd468180be 0x34444a81910432 0x2024139827701aa)) (q (w 0x1b449484a10576 0x1ace05f86968d07 0x138c349868316cd 0x17c1a48355069e) (w 0x135410585568d07 0x5ec277478d89b6 0x180c0f0878d0d06 0xbc402f82ed069e)))) (q (q (q (w 0x3942f0479b8ab6 0x1786121827d019e 0x178435a884704e1 0x5a2f0c05f0162) (w 0xb7c3ee811f18b2 0xa6c42380e88f3f 0x67434085e10f3e 0xae40c0819b033e)) (q (w 0xd3c30181e10f1a 0x156c178805f05da 0x872074c79b02ce 0x194c32e8661051e) (w 0xecc5b2856503b2 0x7c429481850d02 0xaec07484df0aae 0xbb41a7860303c2))) (q (q (w 0x13bc2ad82f100be 0xbc42ad878d0d06 0x180c02f834f05da 0x182435840e983c2) (w 0x11445b340e981d2 0xa6c159869b0f56 0x17c1a48355069e 0x1ac42e284f68337)) (q (w 0x1e2c2318504833b 0x6720cfc0e90d36 0x184430784630a56 0x2f0c4f7419d81d2) (w 0x24445da8695027a 0x5cc0b786930502 0x13dc2e282790d62 0x223c0cf819b08c6))))) (q (q (q (q (w 0x17442c780e90fe6 0xd245b3819d0b06 0x66e02f8355069e 0x171426f81670f99) (w 0x1fdc30986b10a52 0x3a417682f10336 0x286c229419b80be 0x14ac307858b0a5e)) (q (w 0x17c1aa834f0692 0x67607485c50d62 0x1ac42948b9f09bd 0x66c3fb86130d6a) (w 0x67417682f108c6 0x67427b805f01d2 0x120c35340e981d2 0x2c741fd419b81d2))) (q (q (w 0x1acc02f82ef05d6 0x107406780ed0162 0x17c17782ed0336 0x48c07486a70b86) (w 0xd541a7834916ce 0xb243ee40e980be 0x107c23083f48337 0x1f8c34b82ef05d6)) (q (w 0xd3c07489350fce 0x3a602f83550692 0x24340cec58f1801 0x1f6a0cfc2a7017a) (w 0x111415082a9183e 0x30020f0c72f08b2 0x1d54203428f820a 0x1634205434987a2)))) (q (q (q (w 0x2e2c29887be87eb 0x2b3c15485ec88a7 0x2ddc0f044618cba 0x78627d85c91036) (w 0xf9226fc0b50c5d 0x125227bc5bb0f7a 0x155e1d58505889a 0xfe2095c3250255)) (q (w 0x78c3d84583947a 0x4a4464823905ce 0x37c07086a683c7 0x178605e87d48b1f) (w 0x1e143c18b410ee1 0x6543d88bf48bdb 0x4f43808941023e 0x994133871700da))) (q (q (w 0x996058815902ba 0x4f413287d50e55 0xe5c64442658162 0xf641f084190862) (w 0x2a243c143978b8a 0xfe401b858e8c13 0x1a063a6826507b2 0x1a0e2ad8a0f0af5)) (q (w 0x10561cc839d0829 0x1a4e36883bd0d05 0x1ace19c89c1091d 0x10dc03c8b550121) (w 0x10c40de822d041e 0x1a0c20a88e10ab2 0x1acc1d183b30f06 0xbcc56f89c90da2))))))) (q (q (q (q (q (q (w 0xe5c2c184390972 0xfe41fb80370d02 0x1c043a6826507b2 0x1b2c38b40798ece) (w 0x234c3958159041f 0x18c2116c13d0ef2 0x1a9c02e80630132 0xc4c195867f0676)) (q (w 0x1714625841d0846 0xe8c3c18683045a 0x12544118a5509ea 0x1e144e4812308a2) (w 0x12e401b82f30ece 0x2663a683d9060e 0xc4c20e88070f5d 0x12e417989290676))) (q (q (w 0xf6403c876707da 0x26604c85e30e9a 0x1c5c0ac85e10e55 0x26609e809900da) (w 0x84c11e898f0e2d 0xe5e1ce8692845b 0xe5e1cb847b11c1 0x12e41cb81230c11)) (q (w 0x1d9c23182f31392 0x2663a683070132 0x1f6c38b81691401 0x1254395838102b2) (w 0xa9c27a82a90922 0x172c2e6813d0246 0x1e142d685eb0be2 0x43421c84f90a26)))) (q (q (q (w 0x1d343b3809904ca 0x17402080f0872f 0xca605a8328873b 0x14f4352839d0faa) (w 0xc4c26784cb03fa 0x124423189f3083a 0x4f40ac872b0246 0x83c2ad843907b2)) (q (w 0x2fbc2cd84970ef2 0x43409e83970976 0x1d343b3809904ca 0xe5e1d98abc841f) (w 0x43421c820f0f06 0x1d343b382650132 0x83e09187668133 0x1c5c27388230f05))) (q (q (w 0x4f42e287790d96 0x12dc08684390ece 0x83c132874d0132 0x8c04d8088873b) (w 0x25044ea833b01e2 0x107438b831300da 0xeac3c1846309ce 0x4f424a88230922)) (q (w 0x10e43b384a107b2 0x1d3404c84b7021a 0x9961ce820f04ca 0x118c1f6c06d09b1) (w 0x1e0c30487170766 0x1de21fbc4e109c6 0x83c1ce83f704ca 0x1d343b383d90132))))) (q (q (q (q (w 0x1cac65387168133 0x33c2c7815f02b6 0x321426d42658132 0x33c0ac84e30e56) (w 0x1e404c840f0822 0xe761328779093a 0xfda20acc43148d 0x1d9c1ec84150246)) (q (w 0x9943bc839d093a 0x1e404c8411081e 0x33c64840798e9a 0x9963f787788133) (w 0x1c5c59f8cc30e55 0x2c421cec76700f2 0x1641d98783045a 0x1b44189833b0672))) (q (q (w 0x44c04b422d9392 0x8f43c640918122 0x66426d41138342 0x10740898091034a) (w 0x1b443bc85c5045a 0x12bc4e484970932 0xbcc2d783d9027a 0x16bc13241138ece)) (q (w 0xdac2c781128333 0x1dc4187834706ee 0x6643b84113806e 0x1e4089839c8333) (w 0xa9c0ff41138e9a 0x2a2421e850e8343 0xcc43f584d8834b 0x109c248422d8666)))) (q (q (q (w 0x694248426596a6 0x3c413a84ce834b 0x12542cb83370662 0x9940d28b1f0856) (w 0x18c400186390cfe 0x16fc17f897114c2 0x12644f8808d0332 0x1d9c1ff813d098a)) (q (w 0x1a7c03c87710b5e 0x196c0f88916811b 0x90c12480b10e56 0x696380827d01da) (w 0x1252132c265166d 0xf5c1d285970bca 0x174a1b5c2650cfe 0x2d4c2128597025e))) (q (q (w 0xdac2878a891046 0x24f413980030c72 0x61460481a501a2 0x219a097c69f0ca2) (w 0x10e408641a580ba 0x16bc2578337092a 0xf5e0598b2c86d7 0x164c24c827d03f2)) (q (w 0x3b407880b106d6 0xfde0d281850f0e 0x18ec14d80f5021d 0x13d435387dd00ee) (w 0x18f439581570502 0x1b4449e825f0dae 0x4f4034806301ce 0x2bcc0884077819e)))))) (q (q (q (q (q (w 0xafc4b48495051a 0x24f40f884390c7a 0x2ec48b83fb0cd6 0x2c4380872b1172) (w 0x25c017816481eb 0x14d405e80f4805f 0x12643bc807701e6 0xae42d781a507b2)) (q (w 0x4f43b883f704e6 0x18dc046812e81eb 0x12b425785bf05fe 0x4f41fb80d101ea) (w 0x44c0d2876707fe 0x1dc42d7874d073a 0xa7c13240f580f2 0x1ec11085390a1e))) (q (q (w 0xe941da83b30cfe 0x1a9434e86630c82 0x1b5c521872a80f7 0x118c36887d5083a) (w 0x124c03480e706d6 0x12bc116807b067a 0xffc09e8701095a 0x33c3b3818507b2)) (q (w 0x1de42e28003127a 0x3d44b78637011a 0x1d341ce8113034a 0xe03c87710b5e) (w 0x1dc2c082d50361 0xce419d83a300b2 0x164c2d784f90946 0x139426d83130476)))) (q (q (q (w 0x1caa03bc4970b8a 0x39c0d887d50502 0xa04017407b80b2 0x10f4491402f8346) (w 0x4a401781e3100e 0xe941da867f0da2 0x1dc03d833d0746 0x139411d84db0626)) (q (w 0x7cc0fe8b650f06 0x125c13c8167165a 0x4f438080030b26 0x171449e8767030a) (w 0x25bc31b808d0ef2 0x1d341ce81a501ea 0x2d72001c0790ee2 0xc1a0834308ee))) (q (q (w 0x1d9c1ff893d0d1e 0xc03189528007 0x164c058836a8007 0xc13d80ed01e2) (w 0x1dc43b3813d01ea 0xe3a680790226 0x164c24c83d704f9 0x3b407880b106d6)) (q (w 0xbe0d281850f0e 0xdac3c2858b178d 0x1f7414d82670566 0x1b443ea872b0502) (w 0x1ec42d7806901ce 0x74409e81b5005e 0x4a447b40778e02 0x12441da84630da2))))) (q (q (q (q (w 0x245c1fd8439092a 0x3cc05880bd0e56 0xbc06787b100ee 0x1c0400181d1036a) (w 0x1dc43b383d9027a 0x1d3403c839d0226 0x682001c7670246 0x21ac36f402f817a)) (q (w 0xa040cb817905be 0x4843ee86d080ef 0x160a03cc28101da 0x3c402c81b1083e) (w 0x16a411182df023e 0x1e4058826b0dbe 0xc3ad80d900ee 0x1d3414087df0d4e))) (q (q (w 0x54c38087b102ae 0x10341c5853c80ef 0x66424c8333147e 0x18bc37186a30ef2) (w 0x1e1c0598059153a 0x36409e80ed01e2 0xc3ad81f10ee2 0x16b42f6820f0ab6)) (q (w 0x211c14d82810f0a 0x9c0ac80770e02 0x4f4001875b0e9a 0x20440fc82a480ef) (w 0x1cac1218b8704fa 0x1e142d6813d00ee 0x1d6c06c874d004e 0x83c07840778006)))) (q (q (q (w 0x1dc38b806d01b2 0x17c2001c0030eb6 0x261a03bc2a90a06 0xd74182407983ca) (w 0x23623d8c8880f7 0x3d6140823b0355 0x7fa087c2b31605 0x1252088c1d503a6)) (q (w 0x1032089c4490e6a 0x1b4a06bc31b01ae 0x1b4495412f8536 0x65e1df851882cb) (w 0xf8407080df11f1 0x6861cd8bc48333 0x13fc47d81d313dd 0x9241c941a38b5e))) (q (q (w 0x74610c856a836b 0xea0f1c87b0e41 0x312201dc94d0702 0x4aa0f2c22b120a) (w 0x13e4332412b8b8a 0x886091894083ff 0x20f449481230459 0x2c14197422b80da)) (q (w 0x174318422d94e6 0x154196426580c6 0x33c5d8426797b6 0x9ec3268c0884e7) (w 0x1894566429f84fa 0xb561d18abc854b 0x79218dc67914cd 0x30ec61e41e58c4e))))))))) (q (q (q (q (q (q (q (q (w 0x2040f443338b86 0x1caa0f4c2290252 0x188c1994229930a 0x104c18984ca8667) (w 0xa421a1c3c90b22 0x170c4e542918492 0xe765a283e886d7 0xdae2a3847f06d5)) (q (w 0x4aa1ebc2f510b9 0xe1c19c412b89c2 0xf8623683a50c1a 0xfde23683a5091d) (w 0x103e061892507c9 0x27e214809f0cf5 0x15ec2c086250ab1 0x10562e188548823))) (q (q (w 0x170c20a80011305 0xebc3a344278c4e 0x14ac24c81a30a5e 0x2be07c80ae8347) (w 0x25a07cc1db0961 0x1b1a1d7c129047e 0x1f2413d827f0492 0x10c643184671646)) (q (w 0x19fa1c4c1230711 0x28b221bc063127a 0x13d407984931092 0x11de38f812301da) (w 0x25cc076843701e5 0x11dc1d283ab0246 0x49c57544378e3e 0x128e51689f488ef)))) (q (q (q (w 0x17405984f50c62 0x10dc091878701e2 0x24f451644ad8e3e 0x12b407280e70a6a) (w 0x43225cc71f086e 0x10e431880431442 0x12e438f849113ea 0x39c04d80b10176)) (q (w 0x10de21b84ad01ca 0x2be444781a316a1 0x1c8c39388910766 0x1fc04941a38fe6) (w 0x12b62d68bba8127 0x1c9c3c785f712f1 0x1ed43118001056a 0x170c36c84510e52))) (q (q (w 0x10e464184370e56 0x12e62ed8a488003 0x282a265c30b0219 0x438f44ff8c4a) (w 0x143e3108a4e8003 0x1864149820d1009 0xa4e310820d8baa 0x19fa28cc0e115e1)) (q (w 0xddc186452f84ca 0x13ec40b430d8062 0x30426f453985f6 0x162c18d88ee89bf) (w 0x137405c85ef0be6 0x151e15382430b5a 0x1ea2c1c7d710f9 0x774254839514c6))))) (q (q (q (q (w 0x1f8c3574395804a 0x17c49b86f88b1f 0x1f8c3a045bf826a 0x16fe2df86fc8ba7) (w 0x178625f887905d5 0x57c2f2c0e90d51 0x17c37c45e18bc2 0xf7e1ef881e80bf)) (q (w 0x228a2f6c3791605 0x11742ff45f38bba 0x14860ae85208bef 0x2f5a1acc0bf06b1) (w 0x322425d460982ba 0x190617d86ee8c7b 0x10be1e68441085d 0x199c15f828d0141))) (q (q (w 0x302424a864f01d6 0x25b40fc89e7066a 0x28635c846b15b6 0x24da146c0bd1629) (w 0x7062898bef0382 0x110617f85f9067d 0x9ec2fcc59517e5 0x36e4b680db0c6e)) (q (w 0x193647e8b0f0f65 0x193e13d8c0904f9 0x306a207c40f07d5 0xd7c31b881b05f2) (w 0x194629b88b30cb6 0xe0c28682ff0671 0x2eca332c67d071a 0x1a8432d86650682)))) (q (q (q (w 0x11041a943418cba 0x206c1af867d0706 0x196c33986370682 0x100c328878b057a) (w 0xf4c2d687e301ba 0x206c1b08b4c81bb 0x8043df434186be 0x23ac02f43d38f16)) (q (w 0x11064bf805e8807 0x2ba328c62515b1 0x33447a40af84a2 0xa6616082988cbb) (w 0x30b2332c5b7175d 0x12141cf46678c4e 0x6662e28198873f 0x8d2242c5a10be5))) (q (q (w 0xbec27b42358c4e 0x91e05a824689ef 0x1aa2f9c3510ec1 0x8141fe406b830a) (w 0x1792102c57b09ae 0x16b423043fd8016 0x17ba230c3450b92 0x29d22bdc5cb084a)) (q (w 0x3403a466b8756 0x276c0c74673800e 0x16e62dc8adc831f 0xa26144828704f5) (w 0x189c289890f11b1 0x56463082048cf7 0x2a8c24e85c502be 0x1d12102c4e117de)))))) (q (q (q (q (q (w 0x1592340c7e3004e 0x2ad423946838a22 0x1a4e34087528d1f 0x1eaa34ec3851741) (w 0x1efa34fc105020e 0x1f72354c3830702 0x9c38346b38502 0x80426846b58e2a)) (q (w 0x1ec19d46c783f2 0x3145d5407b867a 0x1b7e0b787968daf 0x5644d387d30355) (w 0x13243e146e38502 0x3642ba846b0df3 0x138c24e838e8e6b 0x1d3439b838f8b82))) (q (q (w 0x1a062c48681004e 0x1e1448a838f0eed 0x102c46d86b50d02 0x16242c385ad0812) (w 0x11f430c438f81b2 0x24ec56445898bb6 0x1d1e31289fc8d03 0x18c431c8b7f03cd)) (q (w 0x19045a4849483cf 0xf341e78b808ec3 0x1d2a3c7c3eb07ce 0x11ac20447978896) (w 0x2e8c3bb45878b0e 0x15da3cdc16702de 0x16bc4ff45779172 0x2eac1b389248f3f)))) (q (q (q (w 0x14121b3c2fb07d6 0x11a423283451292 0x2c9425645058ed6 0x4043d5476b8a12) (w 0x11ac21e89470922 0xf4e23583d28f5f 0x10b23dec2c909fd 0x1c9c35e8889025e)) (q (w 0xffc41183ab076a 0xe0421b872b0b5a 0x409184950922 0x1c9c2418426825f) (w 0x436c84950766 0x1ca409184370e56 0x114446a4001825e 0x994502833c825f))) (q (q (w 0x14f435186a50cb2 0x128405f8542884f 0x5b41b3442d8b5e 0x158c0308895017e) (w 0xd9e4cc83a7085a 0x2bb2216c0010e3d 0x10b438e454380da 0x48c1b3871b0a86)) (q (w 0x10b606c840886cf 0x2da21b3c3670e3d 0x292c39143498692 0xa3a2a1c5290a82) (w 0x1a7c078428f8872 0xbdc399833e8cb3 0x1af618a89bc85ef 0x187a36cc3a50925))))) (q (q (q (q (w 0x2c5a2aac555104a 0x2f644ba46478c8e 0x7ba3e6c3f70f56 0x10e41a541ef861a) (w 0x7cc0fb84d0861b 0x123c1b085ea8697 0x189c60a4361889a 0x13040ad84ec89a3)) (q (w 0x59438d47dd8976 0x4141f547e78e06 0x112408982f50fe3 0x19fc49e84308fef) (w 0x26cc53b886308ce 0x1124431846d08ce 0x1f9c38f44318e36 0x9f451b84ce8fcf))) (q (q (w 0x133e2ca83c90b22 0xa462e882bb0521 0x14fa0e8c50303a1 0x19c435583530632) (w 0x11a42328b7f0cfa 0x15ac2b281f71536 0x5c229fc3b307c6 0xd4c54e80650d72)) (q (w 0x5c618a86bd08d2 0x5a45b2820104fd 0x10144078acf042e 0x19c41a9840117ba) (w 0x5c445b846516fe 0x1c0c2d683e30a7e 0xbe406d44018766 0x42432d888b06d2)))) (q (q (q (w 0x15ac2e682170cae 0x140424a85eb0be2 0xecc0e88401089a 0x317a06dc7030b5a) (w 0x99c30d87230e76 0x1c7423186510592 0x2f6c39d41098c4a 0x194413343698626)) (q (w 0x101c2c889890e46 0x36c393810906d2 0x438e872b0e06 0x2c451440db8e42) (w 0x168c084c41f0fb2 0x19441648589174e 0x18943f380010e3a 0x1c8c2e087030e3e))) (q (q (w 0xd9c393854316d6 0x438e80db0942 0x1cac381871f0fce 0xd9e2288bbe81b7) (w 0xecc29881d11645 0x3743b5817083a3 0xc541d28591081a 0x744573880116f2)) (q (w 0x1ebc3c5868906c2 0x1c7423583d314b6 0x16b406d84370b92 0x1f9c1f187030e3e) (w 0x376000871081b7 0x1f9c06e80db0e51 0x1cd458940db8e3e 0x1f6c080842e81bb))))))) (q (q (q (q (q (q (w 0x1e2c2478383057a 0x12441b086890f7e 0x11242d6881b03be 0x1fc2080c5c90232) (w 0x77c591811306ca 0x172408c84491036 0x406080846d08ce 0x10dc40d81df0861)) (q (w 0x156c3fb85c91802 0x10dc2e48c010e36 0x2e4450e41718e3e 0x2b3c2e2849d09c6) (w 0x1c9c44881e30a66 0x206c3e4852902e2 0xfdc06d85c91802 0x12ea0b8c71f0fe6))) (q (q (w 0x171424e84d514d6 0xf5a0e8c5291122 0x2d440f1c60f0b1a 0x21c438d84a103a2) (w 0x1c9c1d987f3086e 0x2ac4075892883a3 0x125438d87211066 0xda621b87270766)) (q (w 0x138c44881e30345 0x1c6c06d836903a2 0x1c7c21b887107ee 0x1d820d1c4f902e2) (w 0x20b40ee859512ba 0x156c3908ab109ee 0x189c11d8c0c83c7 0x36c2c6860f0a52)))) (q (q (q (w 0x78c250855b0e52 0xfdc3f981710346 0xda638f84370e36 0xf5c32a86990a15) (w 0x156c0f184a106d2 0x1fcc1fb871b0346 0x5c438f843710e2 0x26c33c8b808347)) (q (w 0x5d41258b8083c7 0x125c0f1827f04f6 0xbcc27389bb0976 0xf9c1f287210f5a) (w 0x21c438d80db105a 0x24920bac55b0e52 0xce419d83ab0036 0x132447687228037))) (q (q (w 0x6c39081670626 0x1045c0878f0c82 0xf3c13c827b0c1e 0x1c6c0ba85950b1a) (w 0x10dc43887f307ee 0x6e0d181710e3e 0x2fdc13c824107bd 0x135c28e832502ce)) (q (w 0x127427181d109aa 0x14a444887210b8a 0x1c9c1d985650c82 0x5c439481a30036) (w 0x10dc1fb871b01b6 0x22c10e401b8e3e 0x194c17a86611252 0x15940ec8bc30a22))))) (q (q (q (q (w 0x123c233860b16ca 0x1061fb83b3092a 0x1eb427382d504b5 0x1ca4393871f0e42) (w 0x7745d6408b81b6 0x22c32084f714ee 0xaec06d81850082 0x6c38f8101057a)) (q (w 0x1c6c22584370e36 0x12b200dc71f086e 0xd845678b2317a6 0x1ebc15d82bd071a) (w 0x11ac39383b30f16 0x22d2020c5c90b5a 0xd9c394408b92b6 0x1c7c00d871d0e22))) (q (q (w 0x296c0458801074a 0x1e2c3d782bd06c2 0x156c2e485ad08d6 0x1c7438887290082) (w 0x103200dc71f0036 0x1c7c23480d9062a 0x18e405089e48083 0x3640788a9d0f0e)) (q (w 0x10406d8185142a 0x1c44394871f1566 0x2af438f812307fe 0x1c4439484510e3e) (w 0x8a2020c71f07fe 0x6e020871d0036 0x1c6c00d81d70e51 0x10438e871f0002)))) (q (q (q (w 0x320c089803a8117 0x1c6c43887290892 0x1c7438f80010036 0x23a2000c08b0082) (w 0x1240c1401b83da 0x5540d581b30077 0xcfa020c23109ce 0x2fc58a408b80c6)) (q (w 0x36e06a8c2a8143 0x28a080c3510971 0x28e2b2856903b2 0x44e03686590fb1) (w 0xfa20b8c0d90391 0x22744234175924a 0x63e0b4818e8347 0x84c11f886505a1))) (q (q (w 0x74642380008393 0x20ebc9a70001 0xd8c41b41d98566 0x1e142cf861e83c7) (w 0x15d41368a350a52 0x2c415c84630aa2 0x1cc446d87990632 0x138c02c877714f2)) (q (w 0xa0406c86e30352 0x1bf44d387d302b2 0x32c0bc869a83db 0x9a413688bf114e) (w 0x7b40b3827d0482 0x564140802701b2 0x245c3ef896683db 0x8a614086fd108e)))))) (q (q (q (q (q (w 0xf443188c7b084d 0x279c1c587a70c16 0x237c44c840d0816 0x36446881c302e6) (w 0x1ddc18c81ed0ede 0x1a453c41ed804e 0x1d9212dc6cf0162 0xb56013878508d6)) (q (w 0x211c48b819b04b5 0x66e01386fd0502 0x8a60be817b0451 0x66c35982d51971) (w 0x2c407681210d9e 0x1bf406c8847122e 0x18c53c419b804e 0x1ae40228b2d0176))) (q (q (w 0x13140c2840d166a 0xe6c027425b81b2 0x153c30f8211090a 0x118c16a85c1058e) (w 0x6f40f8822304b6 0x1bf41ff82290336 0x642027c1ed004e 0x32c4b3419b81ce)) (q (w 0x2c41108764837b 0x1bf442887b083db 0x1d92114c71503da 0x9c40ae825b80fa) (w 0x1bf416287b1108e 0x1d620f6c1ed07fe 0x90415c81ed170a 0x17b20f6c7150452)))) (q (q (q (w 0xcc265827109c2 0x1ddc12d815f0cba 0x9e406c816f0eb2 0xffc12d422984f6) (w 0x364648876484b7 0x96e12d8759058f 0x74c15d80d114d1 0x1b2c168878504fa)) (q (w 0x1ddc30b806d02de 0x2c0c27085710ada 0x2e0c453837903e2 0xc2c32e803304e2) (w 0x64114825b02be 0x169c2d4824f0d36 0x6f42cf82410b4a 0x1d9459f841e8067))) (q (q (w 0x3c408f81168453 0x364204846300da 0xf64056875901c6 0x8a41fc40ad8792) (w 0x1c0548037015a 0xcc136826b0556 0xe5c3b240ad837a 0x29340c8879b0f02)) (q (w 0x9ac15585c51576 0x1b421c826d027a 0x3c4091876481c7 0x1ddc071875901b2) (w 0x2a641ee806d0d96 0x9b409e80ad0d36 0x6f438a81ed0066 0x48434086ce815b))))) (q (q (q (q (w 0x3222071c6fd023e 0x1d6407d85c515aa 0x3c406780d90c76 0x1e4365877701c6) (w 0xfec33984b70966 0xaac054869b07ba 0x9ac453826d027a 0x6f438a81ed0066)) (q (w 0x3643ac40a9815a 0xdc071810d01e2 0x2a40158a991226 0x9ac45382ab04da) (w 0x6f438a81ed0066 0xae38a806d015a 0x1ea019c5350945 0x27e42e1841d0626))) (q (q (w 0x18e433a80330f0a 0x48c4a080bb127a 0x12841ec803907c6 0xffc3b2807d00da) (w 0x1d9464880d1019e 0x1c52015c02b0e2a 0xae0158759058e 0x1ee24e84e1153d)) (q (w 0x266a054c5451195 0x24f44aa40ad8bf2 0x48c01989410176 0x2aa459140e380da) (w 0x22ec44f40fb8f22 0x6d612581b483db 0x8a63ac87e30e95 0x4ca080c4790201)))) (q (q (q (w 0xb4c3d882c50a2e 0x28440cd87d48267 0x329c15d80d101aa 0x80a0cdc16f102a) (w 0x7ec29b81731446 0xec430f41fb857a 0xd7406a879c8407 0x3cc1e783cd003e)) (q (w 0x1f1c43080ed092a 0x48c22580bf0c5a 0x1ee449982708483 0x67212dc2b3125a) (w 0x6762dc82a708a2 0x287c00042ab8f02 0x144c0f28580858f 0xaa0f2c62709c2))) (q (q (w 0xae3ac8229009e 0x13e3c5893f0f55 0x1d3a169c5d30e9d 0x18e428242d5920e) (w 0xc94240841c86bb 0xda603e800086cf 0xe0e27d85b51025 0xe3612780cb04dd)) (q (w 0x6621cdc4651525 0x18bc19143b18906 0x9ec0da827e8647 0xf5e4988000836b) (w 0x1afc35782d70805 0x1c221efc31305da 0x441fe407d80fa 0x1f603e874e87cb)))))))) (q (q (q (q (q (q (w 0x22ba1f2c01507c9 0x29fc29c88c30536 0x20121fcc2fb0b76 0x21fa1fec54d08fe) (w 0x6d613d81b50a06 0x28344f680b70cd9 0x116c22e83e48803 0x59c590440598d6)) (q (w 0x1aec42b8c38883f 0x165c1ea8630885f 0x13ec280835287ab 0x1e541cc880486a7) (w 0x1c4a218c5c308fe 0x141c33f44378efe 0x31c599863116c6 0x17c42c685cb0172))) (q (q (w 0xa9c5978c0109ba 0x1e2205cc5ad0486 0xa9c05c8c010b1a 0x261438a40b988a2) (w 0x259459c86ba818f 0x1b542318ac7108e 0x2e400086250592 0x1ad44f482410d6a)) (q (w 0x26344f440b98482 0x189405c870f0a82 0x10dc38482410d6a 0x2e612087090d6a) (w 0x105435d82b10da5 0x42318713076a 0x6744f48823092a 0x31c09186d508a2)))) (q (q (q (w 0x2d2a05cc7170172 0x30407740c793b2 0x2e4385443780c6 0x12164f486b48173) (w 0xb8e1738cd905c5 0xf4c1b08bd90fb5 0x77c3018709110e 0x17242d685eb1802)) (q (w 0x129c42944b38172 0x129e06285930b22 0x11dc07980bb1279 0x295a25bc12300d2) (w 0x268c05d8a07127a 0x48c58c8a2d0973 0x12ee05c846708da 0x4a404a8a7100e9))) (q (q (w 0x8fc0d083270722 0x11ec1df883a8997 0x14c094811b012a 0x8fc265832f0096) (w 0x14e18981a1085e 0x12120f6c4bb03d9 0x1c2444384858fc6 0xe9425c45058c06)) (q (w 0x13d44b9849313ea 0x9944f144b98246 0x28b4094896f012a 0xae4197804b0972) (w 0x141427a80530996 0x10bc11f81a10246 0x1c4a029c3130172 0xc4c387805303da))))) (q (q (q (q (w 0x2dc31640538172 0x119c2368345124a 0xbd417e805d1242 0x2e41d98339067a) (w 0x464509881a816f 0x119c2e484490682 0x70411a411988da 0x1c3427081190e2a)) (q (w 0x46638983e30172 0x1741d58487081d 0x46417d8a830672 0x4662d880b908da) (w 0xeac4928a071755 0x25ac19c805d074a 0x16c417d87a71506 0x206c29488348383))) (q (q (w 0xe8c0f287150f7e 0x1c34270844b091e 0x1c4c11f81190382 0x14c21786d5016e) (w 0x18f205bc3130172 0x26cc270849d0846 0x46638984f90e1a 0x1fcc3df82010f99)) (q (w 0x2c8c05c41c188ce 0x7f449e827e83cb 0x19fc0f287c91002 0x4643d384c50382) (w 0xd0440d87ab03be 0x2e405b870707ee 0x12cc19280530626 0x14c1fb84c50382)))) (q (q (q (w 0x2e440d87ab03be 0xd4c098848e8233 0xd0440d81190766 0x46605b80b90626) (w 0x134417182b30505 0x199c0e38131858a 0x319c1cb871302fe 0x1c5435a8709064a)) (q (w 0x10bc36a81290232 0x2dc383831300a6 0x71c094813080a7 0x1b54389817f0cce) (w 0x2de38a8439085e 0xecc09184bb0925 0x14c18980b70233 0x1ad2029c05308a2))) (q (q (w 0x120c48440b78fc6 0x7064f3852e8263 0x8b20e3c4690db1 0x1f120f2c35108f2) (w 0x93c00041ed8902 0x8d621e8490845b 0x93e299886f0ad1 0xffc06c858705a9)) (q (w 0x24e428e845e8683 0x1ee4311892d0b82 0xacc1a0874d1876 0x9c37088710e6e) (w 0x47c5e842b38fc6 0x14a42318a8916ca 0x1adc43689390e92 0x170437086330c46)))))) (q (q (q (q (w 0x9c1ff82c905aa 0x300c3a143418fc6 0x13142ad84e10e7a 0x2e5c10c80fa86a3) (w 0x18c4032892905f2 0xf1c1a887490ffe 0xc4c1c3852902ce 0xe6c3e18b130b22)) (q (w 0x1f8c0138409081a 0x11ac34486b901ae 0x1d34159890701b2 0x1963f180270682) (w 0x251429289210e91 0x241c1a0874d08d6 0x1b842f18065016e 0x17d2032c7e3004e))) (q (q (w 0xeb419f40b78c4e 0x54c00040d783c6 0x94e12a825282a7 0x2134c2690001) (w 0x9ac000426d84da 0xac6158800084d7 0x2137c26f0001 0x32c000427184e2)) (q (w 0x33606680008197 0x2140c2810001 0x934000415782ae 0xabe1578000849b) (w 0x20acc1590001 0x57c000415d82ba 0xa0e12a828282bf 0x2159c8cd0001)))) (q (q (q (w 0x238c00042f9901a 0xd4647280008683 0x21a9c7b90001 0x28ec00043c78c7e) (w 0x10be2b78000881f 0x2243c89b0001 0xa400044b38dfe 0x12e656280008053)) (q (w 0x225dcabf0001 0x290c00044cb8fc2 0x14165c1800089a3 0x3012285cbb50001) (w 0x2fc4000451d84aa 0x14ce3e880008a5f 0x323215bc2b70001 0x294c000453984aa))) (q (w 0x150e65b80008a7f 0x2292c5250001 0x197400045518be6 0x43e08780008adb) (w 0x7ac0f50001 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,139649050722388),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,15905955972),(19,16980287575),(20,9408924946268010315828),(21,1135024766191050876),(23,8389042212),(25,1783495277936902152),(26,8560320698774942154901),(29,126455515504777),(32,72846267165480795585749161),(39,55617081676832655555674204),(41,109412682047528),(42,1148550411634647175),(43,7305658333200229924999),(45,436901396496064544),(47,1966243),(48,55528558764037),(50,16980435031),(53,1080989812233936913),(59,68727060791341),(60,13221798029),(61,1085494519158710445),(62,1026938374932725846),(66,508963389520404559),(68,30226244885681618611650564),(69,5369266181),(70,8449613206687674122437),(71,8892267504412428337297),(72,8228184702363708260488),(73,7674638256168252833927),(76,10134233129),(78,572019281996005417),(79,28715161434176124608938005),(80,5704392712),(81,34156213048129349400985616),(82,131957302001805),(83,572024229798355023),(84,72846303883324159557943441),(86,5838807047),(87,118210050556051),(91,139104395952301),(92,11275321384),(99,508950742586220566),(100,1135006070466060309),(101,117107988783156),(102,117107988668468),(105,4169401057653117083652),(107,4612235521361185447944),(109,163847),(110,4685936918816468164630),(113,8523620393),(116,80273342496881),(122,8892375571561427796020),(124,4280131069390273093677),(125,38387564160312983222321196),(128,77380661402831324217827543),(132,564566552267468248374886195241),(134,990910129817288852),(135,1080994216388567092),(136,29140346839060),(137,572025877991596054),(140,92366560829480),(142,549711271242537766875483488391),(146,139100570279988),(149,1085494519158989007),(150,1130524467044843668),(151,68727060832273),(152,77380661402831872966623394),(153,5192925804921125558695575288225954),(157,68726725287996),(159,563009333223923732),(164,5192928280801130306443336580513926),(166,10773132750418941878276),(167,30225285519868054475153412),(168,10773389486384832880644),(169,95119098552372),(171,92919806599220),(172,125905424130100),(174,125905692565556),(175,125905155432500),(176,563013729055580196),(177,1026915284316102788),(178,6510256169),(184,69826438160422),(186,287227781665909421101667106820),(187,103912238317665),(191,1157564203730337832),(192,95668787273862),(193,126455515504774),(195,828755251108651144),(198,2751725573),(199,27490945146916),(203,77380587593332631518183569),(204,8523395679932774629508),(205,69825901010985),(206,8389402677),(207,8389361717),(208,15436669071),(209,636364051308989922481179598984),(210,262151),(214,55531041947701),(218,37783101241483073398423556),(219,5369282601),(220,572019281995571222),(221,220455974060076),(222,9298118379386046562428),(224,3800434650984621899785),(225,5839044646),(227,53332153065504),(228,8892294511161953140777),(229,140204712829091),(230,38387527064138660698177552),(231,102266259734690),(232,103915527094324),(235,125906632122420),(236,16980090932),(240,69827377897573),(241,563017031415865413),(242,9408947489558740271319),(243,279803768539697356875224891396),(244,936860885364105361),(245,405366852517273606),(246,8228229759804418359336),(247,71334445664062866655125668),(253,69825900986415),(255,130300651741281),(257,631423777755140872551546732710),(258,596759038729724023150615363765),(262,77380661434359819607441570),(263,17046683681),(266,990910129816895557),(271,261234070107906052),(272,6509895700),(276,138552828133500),(277,9076766473641289064489),(278,12013690932),(281,4169419075903608242180),(282,563003286044237856),(283,77380587593332631719485585),(288,794709),(290,69825498677335),(291,63775231475731),(294,12550823988),(295,572024230469304367),(297,102266595065909),(300,9445872508951536042172),(301,77078356133923174164635796),(304,1153060608666992819),(305,56629010014249),(306,26642366473),(307,9408924972111030304974),(308,846777896962129972),(309,846777896961998900),(310,828760198978109492),(311,846774597487591476),(312,846777896022474804),(313,1237009),(320,12416524340),(321,12416516149),(324,4094124054),(325,9408947493957323702462),(326,3556909064),(327,995364245313167381),(328,69823015378970),(329,77078356160951921304895650),(330,1108009767241474203),(331,563017031214342189),(332,139100771729555),(335,14462706748440755486726),(338,1148555360108077278),(341,1135039055009685557),(343,139100906020916),(344,12684992564),(345,5192923313021008477120583134904372),(347,1148557009375010868),(355,633901773896662832674883518516),(357,311994743623349231121865490508),(360,56628070391816),(361,14363033696),(362,16980295776),(363,69825498636358),(364,56630687858729),(369,77380587593309540364599456),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(379,68726255362056),(380,1139514621251829812),(384,30528771529027799841030148),(390,130306959990909),(391,125358017388676),(392,125358554259588),(397,56631425908743),(400,15089900570890291265540),(401,30830781591473526803578884),(404,218256615055366),(406,117661570228358),(407,126457663250566),(409,9408979014206107541666),(416,1022420481855488052),(417,74357129233564145680179283),(418,224306412503116),(420,20771540461074679608144308315275444228),(421,56629546852399),(422,563013731203326020),(423,932334193106534532),(424,1022418281489924148),(425,140204712886324),(426,986377388634980484),(427,2535578532576713813189424635822126),(428,8389304380),(430,309519165554809363059594805252),(431,6241755206),(432,4612235521360111845453),(435,9076838533990616522902),(436,1026874047126208553),(437,1148557009375387855),(440,72543150028157623897014408),(445,633901771608703570846797160516),(447,56631426146372),(449,563012082606768164),(452,69827176439887),(454,959370086870974611),(455,567517880318066728),(457,2140020493476518051844),(458,4132561611055247695909),(459,7584096348),(461,53332421566486),(462,7383104139921932103032028166389780),(463,9408807865323961450646),(468,9076798001594171441302),(471,1085481869137510536),(472,9408879927867479441540),(476,140754601959511),(477,33853465129440271045066768),(480,131955422757063),(481,20771459338868439557629750568408170518),(482,16107839632),(483,9445872497402301284404),(485,9076838537839242788999),(489,572025878663061551),(490,982961267710176212354966011908),(491,56826302378620841930293300),(493,563013732679721037),(495,70126220897290277409046660),(496,572024229395554372),(498,131956026753228),(501,50583239688212),(502,74357129229057795259965472),(506,67625804152854),(507,69825498677327),(508,6789217039384729919573),(510,77380661434359820211380431),(512,1842190506357235744),(513,127558852305022),(514,77078356133924825378439330),(519,9445687830021000298512),(520,596758434119235748101247860910),(522,9408924967162288111778),(525,30829748429675369062522886),(527,9408924972660920205351),(531,311994743918447590107106361362),(534,6308946002),(535,77078356160951918754283572),(536,77380661434343326463181007),(539,3556950021),(541,1837521980522930254),(544,139103590449315),(553,572025879736737840),(559,122610379292876),(560,314474553079719074496963362862),(569,3542202753600629358668),(571,6509740049),(578,756658070021136424),(579,1153022670549426228),(580,4161183751),(589,8194407951708271570803958917775410),(591,15436906723),(593,1783495277937262624),(595,522473088756654133),(598,69827377856572),(601,9445759887616111968272),(602,794711),(603,26643013649),(604,544758000333941088812128059444),(605,7268863942936511954996),(613,1153060609606778932),(615,9076798001586788524070),(616,7859209280796557885492),(617,33853944789819433645621292),(620,74357129229057795259891720),(622,4026966036),(623,216057591799814),(629,46730720731144),(632,4612235521361185718349),(633,454917444138770437),(634,6510190624),(635,55531511914532),(639,1148550411634589886),(642,8117526774614707970100),(645,1112492474402897972),(647,1148557009375371469),(648,37480722248663321169739820),(652,9076798001593970188423),(654,52782262820885),(656,8449626711987857039533),(658,1139543208218607668),(659,1135039063399170220),(663,9445881476563875397684),(665,1112492474402766900),(666,53331481591816),(668,15502860341),(671,4787215711312250152694669764755508),(673,9445818437715709206580),(675,4612194981816304050216),(677,1153061708514320559),(680,69823103926602493841539094),(682,42374132432687432042625728914939805858),(683,68725986926624),(684,1144045712428351662),(694,8560320691626237272116),(699,222653252263942),(701,563013731471810620),(705,3557031941),(706,454910295165706260),(708,1153061708849963198),(711,963850593599782997),(718,137455463973027),(732,8389042226),(734,454892702778163205),(735,127008962273404),(745,14227865687),(751,9076816018191838306482),(752,4868352778273971378819967776604294),(754,131951194325124),(755,309519165997522238921022537734),(760,68726725247036),(763,9335178530960543686844),(770,8523669591),(771,1153061699789250623),(772,9335083949869669720237),(781,1153061708313116862),(782,1135032458745126981),(789,213856219611140),(791,216055242866692),(792,218254266122244),(794,213858904293420),(795,222652312633348),(796,224851335888900),(798,71335183677961896652873934),(802,3252517),(803,247603725405535205885260906500),(804,3350821),(805,3186983),(806,110621361578704934185582662),(807,10847144909993683369990),(808,17114734799),(809,216057927548972),(810,213861052039244),(811,217707194990636),(813,222105241501740),(818,68726725238869),(819,1139543211641258146),(821,53332018831392),(822,218255205761028),(827,9076798001593969721415),(829,9335137994714465665188),(830,222657145061452),(831,217709342736460),(833,2515298598550835377058386100469804),(834,216060880781411),(835,60480052314153),(836,8523595835),(837,3285359),(839,287231106839147705184037732372),(840,140204712960173),(841,139103657705574),(842,1026900988382969956),(843,954843394345042004),(845,1134987379439861884),(846,69827377619015),(847,69827377242133),(851,1143994578694602878),(852,69827377635407),(855,963850593599782998),(856,1035908187637710950),(863,80273342496864),(867,56629546967087),(869,6912548900),(873,140203907317905),(875,55531042127925),(877,56080931921960),(878,10134233141),(879,56629546786838),(883,68726255427661),(885,5369266217),(886,69276145549399),(887,486444291267928132),(889,55531042119757),(890,283753167957860360),(891,68725651431484),(892,38387195225429858958237718),(893,633902378470248625024578281678),(898,454900949786730537),(908,139099563647028),(914,13221224527),(918,8389304373),(919,563017031214735420),(921,68726255394893),(924,8523726907),(931,9408924972660920287408),(938,563013732344258651),(948,4685981960860659458085),(953,1153061704957362352),(957,224855966539780),(958,68727060832288),(959,8389533793),(963,2147663877),(965,69827377741886),(966,628947897750361596845895565510),(967,4280059003000812896262),(968,69825297276990),(969,5704745013),(971,1135023662652203101),(972,56631157776406),(975,59380540940356),(976,69826370846742),(977,51682885484566),(978,4161183766),(980,53332153114677),(981,69827377725500),(984,12819202210),(985,60480052568134),(986,140204712886460),(987,2576175537620538743604657764384814),(989,77380550740384577997488252),(990,140203907670238),(991,69827377872990),(992,5704687652),(993,572017632124526614),(994,981897982156013608),(996,69827377872958),(997,954842291477151764),(999,68726255132717),(1002,3557064724),(1003,3556843525),(1004,5838807060),(1005,3320765255823988736044),(1006,72544257076034364935536773),(1007,959370087072440467),(1009,712789),(1010,222653252255750),(1012,9261373532570748764310),(1013,122602056712224),(1014,9445872508950931939516),(1015,522474188402360356),(1018,55528894308372),(1020,16980295843),(1021,16913244367),(1022,68727664812085),(1024,33854018585810625662386222),(1026,9445881522749001547998),(1027,141295700902000),(1028,6509740040),(1029,9076798001593970114583),(1032,63775701377060),(1034,4161183782),(1036,463926291520200745),(1037,69827377856604),(1038,522471988305362964),(1040,508950742452011053),(1041,62128917282848),(1043,27203708975711765798461486),(1044,10133700616),(1045,55528894357545),(1046,55531511914578),(1047,574473397570256365456716431445),(1048,4698177577),(1052,81919790981188),(1054,62128917102633),(1055,62128917102660),(1056,60480052248614),(1058,563012082606833724),(1061,563003285440069692),(1063,4280027468455894876180),(1065,46732801359908),(1066,9408947495606255190178),(1067,11275468809),(1068,21103522825090609554189205278069669892),(1069,47833453936662),(1071,855785096082620477),(1076,855787295642878097),(1079,69827176046639),(1081,3557081110),(1083,47833453740054),(1084,8560320698775009263749),(1085,563017031214735452),(1088,9076770979996205498463),(1089,67627347927078),(1090,55528894308390),(1092,4649007398023202455628),(1093,567522276753776686),(1094,1044961022799282285),(1097,9445818464106941358256),(1098,3221561382),(1099,60480052420678),(1100,495452589698629654),(1103,572024230469492830),(1104,68725181661204),(1106,55531041751060),(1108,1031448570488528965),(1109,60480052568102),(1110,69827377668156),(1113,38387490413869084560539692),(1116,27179261958),(1118,9445818436615929086112),(1120,9076870067985173766183),(1122,7583858705),(1123,6510329873),(1124,1153024871049216145),(1127,9408884439714182652111),(1128,6912925703),(1129,1024053),(1131,16913170549),(1132,9445872513900143747260),(1134,9076843046387410083975),(1135,5839044670),(1142,8892371100950437871782),(1144,62129655119889),(1145,139101040255138),(1151,9408947495607328972962),(1152,79172421288017),(1153,631423777755100336306609701014),(1154,139100905914530),(1155,16979329111),(1157,9445881518899099295766),(1158,32988906012692),(1159,1130533264211607716),(1162,16913301621),(1166,131400163344446),(1167,4280108551390592573478),(1170,3136320334185749331972),(1171,6778749013),(1172,62128917086216),(1174,140204713017532),(1178,981902380337037398),(1179,1139543212379906212),(1180,9445881522749001416894),(1181,102266460979345),(1182,26642407428),(1184,2751725588),(1185,572019281996062761),(1189,369309464572100627),(1191,1148557007630540963),(1192,129757943210147),(1193,2147549189),(1194,2751725590),(1195,60480052568105),(1196,1004372544080191591),(1199,1148536116573659259),(1201,633898146602546530435076145214),(1202,1153054008510218385),(1204,567488191758975020),(1205,522470889196527684),(1207,507923),(1209,69825498669088),(1210,33854018585804027250196524),(1211,1153061709319692478),(1213,53329065574417),(1214,1148557009375502524),(1216,28715308972093318854197292),(1218,17114833111),(1219,13221855373),(1220,56631426072617),(1221,7382818823),(1223,3221561380),(1224,9445881522749269713084),(1225,522468140014272531),(1227,8523227183),(1231,1148557009710989502),(1237,508967236401504301),(1238,467979118061809218722101575756),(1239,68727262117947),(1240,9408965508355497582782),(1241,33853944789827131569438764),(1242,9999482888),(1243,108312969494662),(1244,37480832969667857997201452),(1247,74357129229057801099329671),(1249,4132331908230449299472),(1250,4280131069388460826629),(1251,62129789599789),(1252,6510116881),(1254,225206922155048969),(1255,4649007399672469897292),(1256,999917878961684551),(1257,9408979020803647135934),(1259,1085494518219399313),(1260,3288719382),(1263,22542538678277),(1264,1153060606586691772),(1266,5839044627),(1267,6912925715),(1268,8389402718),(1269,9408974517205159870566),(1272,59380540940324),(1273,56631426277455),(1275,4280099542545291911236),(1276,1135029716073300092),(1277,12818202662),(1279,522476937315917892),(1281,1153061709319864501),(1283,3320765255821505380356),(1286,2751725575),(1291,53332488609824),(1297,6912614447),(1298,9298122836802494185504),(1299,1026940575633998021),(1302,1783495277937418316),(1303,1004420928631717972),(1304,563012082606932016),(1306,1130504673687797908),(1307,9076798001593969074199),(1308,55531847393350),(1311,60480052543575),(1320,7674638264415596716172),(1324,8389304402),(1325,572025879535558743),(1326,68726255534157),(1328,463924644199129120),(1330,56629009989679),(1332,31131979902594524645572612),(1334,806211411294044242),(1339,55531511914501),(1340,5838635016),(1341,131407076188294),(1344,1148550411634221218),(1346,1067416890140016708),(1348,62128917299232),(1350,46732801130504),(1351,636374026570292702559656329352),(1352,62129319985231),(1355,56630687957060),(1358,5838544903),(1360,3394583752918373408805),(1361,1085497268072390820),(1362,9076770979996407218326),(1364,572019281391935567),(1366,54432000286740),(1367,7010609527006506008721),(1368,55531511914516),(1370,522469789684899860),(1371,4649011904371877331020),(1372,5839142982),(1377,6509994006),(1381,103911633887282),(1382,9445881521099398504670),(1389,5838782483),(1392,9076798002144061571207),(1393,999917878962151559),(1394,72846340682231216505757705),(1395,56631157776425),(1396,9335137996365948010660),(1399,1044962115666501694),(1403,1130525566757953671),(1404,572025879736934462),(1406,9408979020804318355618),(1407,1153061706366836926),(1409,1135039063399170237),(1412,491573),(1413,10773132750418941878293),(1414,1148557009375502556),(1417,51682885287958),(1419,88255274414892394825711620),(1420,62128917159968),(1425,4685878361574743728172),(1427,508963389252026455),(1428,4685932413567103205380),(1429,563017029805056045),(1430,30829305680793252013326340),(1432,5172633493308612027649046307143830),(1434,6308945958),(1436,8389402641),(1437,68725986951200),(1441,563012082607030308),(1443,161082346160172),(1447,62127776063527),(1449,14757823148216879308818),(1453,38386900045993434027507756),(1454,53332622811168),(1455,2140029502323630850052),(1456,72240992499850645983035528),(1458,62129789739056),(1459,119860593524832),(1462,60480052051990),(1463,60480052076566),(1465,9445872506201615990972),(1467,572024230469533775),(1469,56631426015279),(1471,1783478785128718412),(1472,3320796782121629925382),(1475,5838979125),(1476,50583239688245),(1477,62128782958640),(1478,9076870067985174806567),(1479,1548341),(1481,311998673111909853079594975308),(1482,572025878663061566),(1483,37936372719621),(1484,116561924366485),(1485,8389042196),(1489,1148550411634647206),(1490,454892702644117512),(1491,9445881521099197178046),(1492,459414994304696340),(1493,55531042127892),(1496,180241),(1499,126457663250599),(1500,34156250045217882449068076),(1504,28715419661567706661961732),(1508,8389402704),(1509,22541464928263),(1511,563013732343971899),(1517,1148550411634647238),(1519,1783487578738401321),(1520,13429788191944442880044),(1524,123314603001751481291939888),(1526,29140078370836),(1527,1085497268072390852),(1532,29017724957491957525372972),(1534,141304357847136),(1535,9408924972108949561510),(1536,68727664771132),(1537,522473088689184773),(1539,1153061707239112815),(1543,572024230469156911),(1544,572019282331172911),(1545,10773348932546904498180),(1547,74357830281905344559308966),(1550,9335137994716478775460),(1554,279805279438555332391464910852),(1555,62129655373872),(1556,1148555360443424943),(1559,1044962114592628775),(1560,1112516666678870180),(1562,37782363340203724858834988),(1566,9445881522749001294014),(1568,6510272520),(1570,522464291522715668),(1571,10773348945741916471300),(1577,47831507533831),(1578,26391030841351),(1580,2147647505),(1581,508967235126427693),(1582,4279883343371408932869),(1590,9445818437715709255840),(1592,8191286718314249896081),(1593,9335083949870810767524),(1594,88517128822804),(1596,222105442885678),(1599,125358352932996),(1600,1044962115666583639),(1603,574473998380395573308752715798),(1604,1031444175731146949),(1605,1153061709319946447),(1609,6510272553),(1613,2250741493062791380996),(1616,55529364168745),(1617,567488191759032366),(1619,56628405936150),(1622,9076870067984973611171),(1623,6510272532),(1631,4132331908230315040784),(1632,3557105696),(1633,6509994025),(1637,6912925734),(1638,6912925737),(1640,1153061699252314182),(1642,5192925804921273132636621099106478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3222b7c7df0001 0x178400040c984aa 0x1486290800084ab 0x22bac6090001) (w 0x28d40004205840a 0xae01580008b03 0x20d1c1a30001 0x6f4000438d871a)) (q (w 0x161e5018000837b 0x203dc07b0001 0x1f4000425b84b6 0x61fc800080fb) (w 0x7600f801d109d 0x11ca1fcc0d51795 0x1724307878b0716 0x1aa434e833c8b6b))) (q (q (w 0x174649e80ee8b9b 0x72654081c90ea5 0xa32035c55b00d5 0x16e43ac428d80d2) (w 0x17860608c5c8b73 0x1d54143886f104d 0x1f242568b770ace 0x17242d684f10f7e)) (q (w 0x177412685aa850f 0x7a60f481d08bdb 0x18da1d4c5c30751 0x5422f9c39318aa) (w 0x54627d8503168e 0x17d65898c870819 0x5c60b7817116d9 0x17d22fcc4591035)))) (q (q (q (w 0x182606c8aef0c16 0x2622089c0d90225 0x105213cc2790b26 0x1d343a486e1145e) (w 0x176c23c8614882b 0x2e6413744798b86 0x236433d83730b4a 0x9660ec862704b2)) (q (w 0x9e230ac5631129 0x301c343427982de 0x22f2316c2790572 0xb8e31382e311e6) (w 0x18ce0fe82011029 0x6ee0dd8669057d 0x87a15fc9250dad 0x2434076829d0546))) (q (q (w 0x160c05e811f0486 0x2b2c172421f823e 0x87e12182c9043e 0x87c14081d10ee5) (w 0x1d5c11d86250dca 0x14a445581730b5e 0x1d5c2a087530a92 0x160e1218aca843f)) (q (w 0x1d5c2c1897d0b71 0x73a2dcc2430b66 0x16e414081d70082 0x15042a4821f0ea2) (w 0x2892020c7570dca 0xadc164861b08c6 0x1b94312852f023e 0x24d20ebc7570e9e))))) (q (q (q (q (w 0x224c10fcaff08fa 0x87a15bc61b0afe 0x160c172421f877e 0x1a921dfc23b023e) (w 0xcdc32680f1127a 0x27c40128a610662 0x13e430184990f3e 0x231c361821f0afa)) (q (w 0x186c23184930eae 0xcc427387508663 0xadc2728753077e 0x1d3c0eb85b30592) (w 0x1d5c312823b0082 0xa0c2c182e08083 0x8449e41d78b66 0x25544a083a50cfe))) (q (q (w 0x1d643a9843d0d96 0x1c2403e835309c2 0x2d7424881d70872 0x189430d84630926) (w 0x18942bf82c90246 0x231c361407d8e9e 0x186c3a78463043e 0x7220ebc6250592)) (q (w 0x1f20e4c7090dca 0x191a03ec1c903ae 0x47c361818d00ce 0x16e40e882e50da6) (w 0x34416489570ea2 0x1d4c0b78b6d01aa 0x1f429485410a92 0x1b9402087090392)))) (q (q (q (w 0x2002020c7570c4a 0xb5c3e1869d0992 0xaf4226843d166a 0x3642358b951036) (w 0xb5c37c8b2880cf 0x30423580d9166a 0x5c606c817080fb 0x17aa0e4c59b0515)) (q (w 0x2cc0f341d78b5a 0xc7c44b8406843f 0xd72145c4690a5a 0xf4421642b78f0e) (w 0x2f4077431f9002 0x2e423584848663 0x119c11a435d8e16 0x7b623d81ec877f))) (q (q (w 0x20c1de80530741 0x1c240f6870b0f8a 0x254c318405386ba 0x2c8c4b781a504ca) (w 0x30041fb8a2d03be 0x27a44b984f51036 0x2e42e484510246 0xa0c17140838e16)) (q (w 0x1aec09486d50e26 0x247402941ed851a 0xb1c219845d0b8e 0xb043d882c5016e) (w 0x2e436a89650572 0x14e041871503b2 0x1aec42b84b70065 0x1c4c0bf81ed00a6)))))) (q (q (q (q (q (w 0x48c04187150232 0x1362019c0b90e16 0x172c6004053876e 0x12b428187db186a) (w 0x2e6120870a8107 0x220a08cc3a70ac9 0x5fe295824f169e 0x7b617a83ab0671)) (q (w 0x7ce43781f31105 0x93e1c089ab1715 0xce01980b90e0d 0xd0a05cc83904dd) (w 0xa0e295858d12b2 0x190c19f803f0c55 0x26e40a686f303da 0x20b40ef8021079e))) (q (q (w 0x25ac37783f709ee 0x2c2c258403f8b76 0x16ec21d89b90c92 0x2a142ff414d888e) (w 0x3e20f6c5c70b16 0x1a641ce40f983be 0x7b41f08655029a 0x25ac2f18439088e)) (q (w 0x5362dd80f90536 0x178c0a6803f07d5 0x53655084f6807f 0x12bc4dc858b07c1) (w 0x26e425541ed8962 0xfa42c6859107c2 0x53422381ed04ae 0x25ac2f180f9007e)))) (q (q (q (w 0x243c2fd403f8b76 0x11043d8851f02ba 0x27dc15f40f983b2 0xbec253814b029a) (w 0x28603680a08297 0x15d20a6c5290741 0x17cc32d415d83de 0xf5c1bd82b283db)) (q (w 0xdfc0a541ef85f6 0xc6c17d81ad0f82 0x18aa0a5c2430932 0x193a12bc0d101aa) (w 0x95c4398a8d007a 0xf662386430c96 0x1d2a159c4510f2d 0x90c01e42e3833a))) (q (q (w 0x18c49e84a2807b 0xc6e07980ed09ea 0xb9e49d812905cd 0xca12dc42f04b5) (w 0x76413541b38366 0xd4c1bc892c8687 0x169c135435d83b2 0x5660ac803286f3)) (q (w 0x9b21bdcb390da1 0x2ce400b439d845a 0x23c427d875c8743 0x4ea1e7c21b00d6) (w 0x6bc019413b854e 0xa9e5cd8764835f 0x99c54083910afd 0x13843128bdb0a82))))) (q (q (q (q (w 0x233c2d082a484cf 0x120c3de439188fe 0xf5c374826687af 0x1d1c57f8b6684cf) (w 0x176c3748a811126 0x15042e082c90c2e 0x194408443e18c4a 0x168c01987e30e82)) (q (w 0x170416486170bb6 0x1d3c13386250a82 0x4261f084e507ae 0x135c189816710ed) (w 0x107a133c0d909aa 0x237c13f83d78626 0x36413381c90572 0x2d9a0e4c5c10a82))) (q (q (w 0x303a133c48108f6 0x17544c843e1857a 0x101e48785fe87ef 0x179220fc81906d1) (w 0xd1c66a442d8476 0x1794216830f18fe 0x1ac43cf84f9038a 0x189c34a82f305d6)) (q (w 0xcc17586fd0bca 0x1a5417986b1083e 0x1afc3578311129e 0xca216c2eb0dfa) (w 0xa6c0ec84e50e0a 0x189c11f89e1032e 0xc3c4e4801705e6 0x1a5417985e5085a)))) (q (q (q (w 0x10b617586fd0d7e 0x20c40198ae50675 0x136c4e48313002e 0x26dc17982f10bca) (w 0x10be35f82eb026e 0x58441581df1385 0x514382898f0962 0x139401983691392)) (q (w 0x3a42f285c5085e 0x1a542d786af05e6 0x26d20b0c6bf085a 0x61c2c0812300b2) (w 0x26dc0ce82810b3a 0x61e35f83d905d6 0x18e211ac57b0469 0x3cc1a280d10042))) (q (q (w 0x13a1dfc3bf01e2 0xc741df848d0916 0x1640d3833b067e 0x170c3538129012e) (w 0x141c3f78311030e 0x12641bf8c7f13fe 0x5c11e830f06ee 0x16bc35882f31392)) (q (w 0x179401986bf0d2a 0xd1c00b823d0822 0x17941878c7f1392 0x13e401982eb038a) (w 0x16bc17986bf13fe 0x1ac420f86950d62 0x1afc179842d02c2 0x5a027c6af0d2a))))))) (q (q (q (q (q (q (w 0x1d41bb89c9075e 0x17940c2830f18fe 0x1a9a0b0c6bf05e6 0x1bc45ff84e51902) (w 0x25c02c833b0632 0x8ec17581370252 0x31fc2f281610066 0xbcc4e4801706ee)) (q (w 0xc3c1a3832d0d7e 0x2e2027c04f07fe 0x2e24224884b0536 0xca05cc1390892) (w 0x179437e8c1d02ca 0x13c35f89b705e2 0x1a5c05c869705d6 0xbac35f89b705e6))) (q (q (w 0x171403386ae8173 0x2a8c201842f09f2 0x26dc07485e509c2 0x19e35f804f05d6) (w 0x13e405e817704dd 0xbac35f80b10272 0x114435f4161936e 0x30044af870082ef)) (q (w 0x9bc14d81770f56 0xf641758139136e 0x14340eb41398172 0xd1421e85cb1656) (w 0x2d406086390d42 0xc5c18e83ab0272 0xb6441886eb0d5e 0x5844a884e70066)))) (q (q (q (w 0x179405880670d62 0x128435f82f301d2 0x1afa033c2eb009e 0x139c07a4139833a) (w 0x88401940f5826e 0x26dc2f2813901ea 0x19c35f804f05d6 0x3d609186be80cf)) (q (w 0x15f44c38b610ab1 0x5c1d18627047e 0x253c03a89c90dd6 0x307428987f90066) (w 0x179403386fd0b7e 0x6fc4db82f305e2 0x13c17580b9038a 0x2f418d40178d7e))) (q (q (w 0x1c64033c123009f 0xca05cc69b0d7e 0x110401383691982 0x1afc0918033002e) (w 0x2e634d80b90dc2 0x4de05f858506d1 0x1c6417d803f0359 0x2e43f181370066)) (q (w 0x5c220869501d2 0x1aba01fc69b0d7e 0x1c043f180b9930a 0x1b8209bc69b007e) (w 0xfc38081370396 0x9c05c403f8d36 0x38c01940b98d36 0x1afc2f286270a86))))) (q (q (q (q (w 0xca09bc69b03b2 0x189c29280f906d2 0x5c2f28067026e 0x2e435386bf007e) (w 0x1a5a01fc69b004e 0x94414c40b98482 0x4de311858681f3 0x40209cc48115c5)) (q (w 0x17041fe41018b86 0x61e2e181e482c3 0x4c20d3c5b70699 0x17c12a41318b86) (w 0x6fe0fb81f2835b 0xf6a092c12504b5 0xb6c0d141c58b6e 0x76061801c8347))) (q (q (w 0xca061c22f0065 0x54c01941cb8462 0x796111803282a7 0xca0f9c2390065) (w 0x139c01941f78476 0x88e27180328443 0xca117c4e50065 0x8f401942318502)) (q (w 0x89e11380328473 0xca112c2250065 0x1bc019407180e2 0x55e0ab803280df) (w 0xca0bcc1790065 0x5f4019417b82f6 0x5560aa803282fb 0xca0adc15b0065)))) (q (q (q (w 0x6a401941ab8356 0xce0d880328353 0x58a0c0c1850301 0x6142774163830a) (w 0x8ee0c284ec8363 0x7ba03ac18500e9 0xfc05c41858b76 0x206c353403f8d7e)) (q (w 0x5dc40d40b98872 0x15c428b81310d4e 0x1b2c09e84c109f2 0xbc411084e10d62) (w 0x5de01f85e5002e 0xbc4365813d097d 0x6020f7c177002e 0x171426d84d50416))) (q (q (w 0x6060bb82ed05e2 0x6060c081ef0d61 0x1cb40f7c159097d 0x8f601f82f1002e) (w 0x13e400b813b03dd 0xbc411e86970c7a 0xfc0bb8355069e 0x1a9a09dc1810d7e)) (q (w 0x18942f24177848a 0xfc35f845102ee 0x60609483a082ef 0x7dc14d87b105be) (w 0x179435387ab0462 0x54c31286bf007e 0x5dc357813b06d2 0x1afc09a85e508a2)))))) (q (q (q (q (q (w 0x8840f74177807e 0x100c17684d4847b 0x1a9c17885e50a82 0x6443e78cbe848b) (w 0x8bc1224195832a 0x234c01f42458bca 0x9162e0824484a3 0x52616484ff0291)) (q (w 0x8c413880b10635 0x13e414d84c106d2 0x1894353881b0f56 0xbc400b85e502ee) (w 0x1afc128845107fe 0x6041744177807e 0x94411886bf007e 0x1ccc4d685e503ee))) (q (q (w 0x5c2f2823d0d2a 0x11441ff85ad05e2 0xe04128803f0d7e 0x25c00d84c08303) (w 0x1d409a823f0252 0x6041b4813b0742 0xbc400b85e5007e 0xe8c12886bf07fe)) (q (w 0x3d4248849502ee 0x3d635f803f08a2 0x163a09dc2450d4d 0x320435f417781ea) (w 0x1abc2f2822f0276 0x27cc165413b81ea 0x2ae4206860b07a2 0x28fc18c80d910b6)))) (q (q (q (w 0xc8435641818932 0xc64165864d07a2 0x29740c0424593ce 0x4ec358849901d2) (w 0x4ee07a86af007e 0x255c573860704fd 0x4b20c0c0d902de 0xfc566890b051e)) (q (w 0x5dc34b80170bca 0x170407a86af01b2 0xbb45c6412d8162 0x4b42318cad166a) (w 0x170403687d901e2 0x17940c086b10a82 0x1abc06c813b05e2 0x4b62f2862501ea))) (q (q (w 0xb5c1b08387063d 0x172423583d314b6 0x7f42c983568303 0x9fc13d847108de) (w 0xfc07487a30f42 0x4b4353817101b2 0x7f609d80f50d5e 0x3a430583c30819)) (q (w 0x3d435780d9007e 0x141c2fc4255857a 0x1f3c0a0898e84b7 0x9543df825b16b6) (w 0x5c40fe82bd0576 0xfc09d812d0d4e 0x4b634a80f50d5e 0xbb41fd8bdb0171))))) (q (q (q (q (w 0x13e425f813505de 0x1ac40588bef09c2 0x4b411e8ccd0fb2 0x3d435781770d2e) (w 0x179400b82f104a2 0x1943494017807e 0x8c4015403f87fe 0x2e62d8899280cb)) (q (w 0x11418c84371659 0x3b408580b881eb 0x4b606d82570c56 0xb8209accc30ec9) (w 0xc1c261413b8462 0x14b408c41418a2a 0x5c61128a508233 0x36455c84c710e5))) (q (q (w 0x21143b141fd8b22 0x27ec4d842518eba 0x1a1c4c485290b26 0x56c43c425582de) (w 0x2a920adc223093a 0x1d9212dc0470096 0x72c0d94281920e 0x9401187d48397)) (q (w 0x102c1c284088047 0x14041af81d6804b 0x279c13241d797f2 0x1efc5bd8980851f) (w 0x1264459860f0f66 0x261416a42998b92 0x1ba415881308597 0x4ea098c76511a6)))) (q (q (q (w 0xb660fb82d78592 0x47c3c38a0d0c5d 0x23fc29e82e50d46 0xe1c100824b0572) (w 0x2dbc13e827f0a52 0x8060b7855b0dbe 0x186431685a30ced 0x80406784830592)) (q (w 0x1d7c37488d305b2 0x1d9409885c30212 0x73c0a981b28263 0xea216cc1790092) (w 0x162407085dd023a 0x343dd89f90592 0x118c573400d8b86 0x52208ec3190c5a))) (q (q (w 0x6a20a4c0cf13f2 0xb1c0bc83ef04b6 0x169412680170bfa 0x142c1388269019a) (w 0x7dc0ec8231071a 0x8bc0bd8c1684b7 0xb860ec85fa85b7 0x1012174c5c31915)) (q (w 0x5bc420416182c2 0x8840ac84c285d7 0x44005801685db 0x145c551400b802a) (w 0x5f4039401182aa 0x8f40d981ab005a 0x56117849d02b2 0x55628f81550979)))))))) (q (q (q (q (q (q (q (w 0x13a2177c1d51041 0xbc60d4803302b2 0x4b6623812d0c85 0x168c57b8a7b0825) (w 0xc1e2e186190c36 0x2a4408c85e91559 0xc3e49e894a8233 0x2fc06d81190f1d)) (q (w 0x1d9208cc5b108ae 0x26143b243118596 0xd74174800a862f 0x90418b42e98c46) (w 0x1d8c08c8358862f 0x11241cb41198482 0xc5c08c875f0eea 0xb2424183068233))) (q (q (w 0xc1a18bc625060f 0x464183c6250842 0x4b609687928233 0x26c216bc2b105ad) (w 0x1f5c494431f8a52 0xacc2a343218046 0x1d043a489850e96 0xc1e18381190e8a)) (q (w 0x1d24159c2b3072d 0x10840c3874105d2 0x108418b8119060e 0x3140a5812c8233) (w 0x1d3c3ab87530642 0x52e08c85b30fc6 0x52c2ad87e30081 0x3ac088414b8232)))) (q (q (q (w 0xd8c1a58823043a 0x18e43318b7f17d2 0x1a4147805d08ca 0xcf400f8b2713ca) (w 0x1d041d9828b152e 0x1894668401f8632 0x1cfc18c801f0e92 0x7e08c814b0e8a)) (q (w 0x4463f182410e9d 0x78c0e0414b8232 0xecc1458a97067a 0xe2c21341878632) (w 0xfd42068065030e 0x188c1c789e70736 0x70c0b983b91132 0x1cfc3a0831901b2))) (q (q (w 0x464301814b0e8a 0x33c598401f803e 0x102401284748233 0x54c0e540258b96) (w 0x2400781768297 0x9043b241738026 0x61e24b888c82ef 0xccc08083f70015)) (q (w 0xc4202fc05f0c46 0x76402f41018e5a 0x7060ed85f080bf 0x1b820e1c1231631) (w 0xecc612417382e6 0x27e420941cb8642 0xce41f483130792 0xecc2d8861d0192))))) (q (q (q (q (w 0xa2e4c2878083c7 0x3240f184a10259 0x17043018321130a 0x1cb41458421003e) (w 0x2a064c1110202 0x150431284790722 0x171c23182a4825b 0x8a422485eb091e)) (q (w 0x2bf41d184f9025a 0x4243a385791126 0x7dc3128541045e 0x16c400f81730192) (w 0x89c0bd80328193 0x43c13841e3845e 0x12f425f803506ea 0x8c424e822302b2))) (q (q (w 0x8bc449812c806b 0x43e0fb86250a82 0x1d9431181d90309 0x8c401a875d0002) (w 0x32408782410ec6 0x15a000c111003e 0xcac0be806f01c2 0x1d044c282e280af)) (q (w 0x14e439f40c98002 0x326000801f0192 0x1d043a489850565 0x117c49c412d8002) (w 0x188c1ae83530592 0x616064801f0b82 0xb3404082250421 0x2f3a112c54f02f6)))) (q (q (q (w 0x87433086530512 0x13ec51889d90f9e 0xd41d984770e86 0x235c3a580d90e92) (w 0x1d04096873f030a 0x4b60648001003e 0x4b20c2c3751605 0x722087c01f021e)) (q (w 0x47c1d187410fd6 0x8c40fb80290e8e 0x4b4087873f045e 0x40b9801f0192) (w 0xc4c3f486188003 0x329c31682b9019e 0x1a0a00fc5c304c6 0xbbc4b440299772))) (q (q (w 0x40612081008193 0xc7a087c93d17bd 0x5bc13f8b6f0572 0x89e2f681ce825b) (w 0x4662e181190259 0x4b60bb82410595 0x8a609684491045 0x69e0d388a90cc9)) (q (w 0x2962114c1230451 0x170c3af816f099e 0x98e114812d0002 0x13040af84210761) (w 0x13e4179875d093a 0x163409f83eb10f6 0x98c05f88a108ae 0x8a4096810102e6)))))) (q (q (q (q (q (w 0x7b40a881c08203 0x120c080412d931e 0x54612685de8203 0x6dc2b481b1185d) (w 0x86c1db806b112a 0x40b287628383 0x20f2080c1110202 0x2643a0842113a2)) (q (w 0x43a48741145e 0x2c5a04cc6030202 0x277c12b80e70c86 0x188c08e803e81cf) (w 0x40439f80010e96 0x62456d403f8132 0x36462980f1056e 0x1cfc3a480010246))) (q (q (w 0x40401f80990e82 0x6ea01fc001131e 0x44613f827d0492 0x864088818b1011) (w 0x1d0406c803f042e 0x1cfc00087490c06 0x9201fc1010132 0x25dc0bb40258d1a)) (q (w 0x1f8c0208603100e 0x26615c803f0ab6 0x40630186250261 0x33c48141318e9e) (w 0x9e413f85290626 0x5de2e1816f05d6 0x274c0bb89eb0c35 0x156c30188070906)))) (q (q (q (w 0x1041648001007e 0x6263f1803f0ab6 0x62e60081df0bd5 0x4c204cc0990311) (w 0x1f8c04c85e30482 0x28bc00f4099807e 0x1b4c360401f8c06 0x128410080e712f6)) (q (w 0x105400f83690562 0x5cc30183ff0b86 0x26401f86250ab6 0x1cfa00fc00102de) (w 0x18943a2801f023a 0x2643a08001007e 0x120c3de803e8003 0x2304206401f8002))) (q (q (w 0x2e9c23185a1166a 0x189406c82c909fe 0xfc00085410b82 0x604c801f0e7e) (w 0xc4c19a88290751 0x1bc03885e4803f 0x47622d800a8133 0x170c287836b0526)) (q (w 0x2edc028841c8263 0x62606f801682e7 0x4c004800f002d 0x3e31186fa8013) (w 0x30c0f282c90aa9 0x12c17840138012 0xbc20efc32f176e 0x77c20e8173008e))))) (q (q (q (q (w 0x2d941e2814c82e7 0x11c178821303e6 0xc9c20e8051009a 0x8c400083d90b86) (w 0x1b3c0948370808f 0xcbc19e804b00d2 0x1d941d983130342 0x12c36e841c8097)) (q (w 0x3c00083d90eca 0x12e46985c30026 0x12c026c2ab0ec5 0x2ac129404b801e) (w 0xb0c1cc85ab083a 0x188c4cf8805093e 0xf642e185d50666 0x273c41140518012))) (q (q (w 0x1d940918b191512 0x1441be860307fe 0x13446980010096 0x12e000804b00a2) (w 0x83409283ef0861 0x170c02f8623001e 0x1d72026c00907b2 0xa6c09e81590706)) (q (w 0x32c116856f04da 0xbc4040818280bf 0x7cc094817306e2 0x1a444486cf06fa) (w 0x1364212844f00b2 0xecc0918a89092a 0x170c30183ff0eca 0x4118804d07b2)))) (q (q (q (w 0x1f7427440ab8096 0x6a40d584f9005a 0x187c294820b0aca 0x9c42c0835103a2) (w 0x37c2f280cd02ae 0x4c0ef8173083a 0x8c400083d90b86 0x20fa092c0090592)) (q (w 0x2418984d1042a 0x160461481d0829b 0x179406681570972 0x1fec0a6841d01be) (w 0x170c1d98125008e 0x4118804d07b2 0x68a023c0090096 0x1b1413884870132))) (q (q (w 0xe8c1db80cd02ae 0x4c0b981250bca 0x411883d90b86 0xa6c12840138012) (w 0x33417984bb0616 0x14643fd85e50a0a 0x2ac023805f0026 0x8c402683d90b86)) (q (w 0x8d2009c0010096 0x22240f9812910be 0x13d459d86cd0702 0xb240918b3913d2) (w 0x4c3b187810b5a 0x8c4026860307fe 0x3162009c04b0002 0x12240e54047824e))))))) (q (q (q (q (q (q (w 0x582025c96f102a 0x80a026c0090c46 0x1e9443982b902ce 0x1534192841d019e) (w 0x2ae00083d90b86 0x15a40fa80c91611 0x170c301861f0a52 0x7d45c541258592)) (q (w 0x137421f88891946 0x48c05e88231512 0x4942ed83e506b6 0x180c1ff83b30096) (w 0xaac00984c50156 0x2ae0008013009a 0x13405588d30ec9 0x2222055c0010026))) (q (q (w 0x10e4227810d0e4a 0x48c5448495084a 0x430183ff037a 0x2ac1d98bc90766) (w 0xf6400983cb009a 0xb7a092c5c30002 0x7cc094822503a2 0x53600482c90462)) (q (w 0x1b14034812100a5 0x41ec85c3024a 0x14e00980ab029a 0x1b343b18b390f01) (w 0x4c026814d00a6 0x2b0a009c0ab0002 0x4301800d0292 0x171c3fe800d8c4a)))) (q (q (q (w 0x409882c90c32 0x2400985c30c4a 0x400981310202 0x24f443940538012) (w 0x189416b88548157 0x14c00985c303ee 0x15dc3f240138012 0x1ec0bd822680a7)) (q (w 0x4960048ba3093a 0x170c6538a3704a9 0x5263b2875f0baa 0x20f2007c051001d) (w 0x1ddc3c08ca7146e 0xf642e18149001e 0x3e46980130002 0x170c1d9812307d9))) (q (q (w 0x146009800107b2 0x3c028804d0f01 0x1343b240518002 0x234c000800f00a2) (w 0x3c098800c801f 0x4040ce80090002 0x24000800f0262 0x6d406381ba801b)) (q (w 0x33c06f80e90032 0x20c40c68088801f 0x14d4506801f01a2 0xf8c2e183ed12aa) (w 0x1284036800107b2 0x48c00983ff06d2 0x1484113404d801a 0x204644800b093a))))) (q (q (q (q (w 0x107408d839f0342 0x14600483d90b86 0xc12044c04d0595 0x19bc2e5844510f6) (w 0x95c31c83451062 0x2cc1d383ad003e 0x6941f680f1031a 0xf641f185c31282)) (q (w 0x4043b1806d0eca 0x13400980010112 0x1d740678050803f 0x85c445872f0222) (w 0x5dc2e385db03a6 0x4640b786cb05a2 0x4a416486030ebe 0x1d8c1e786c500da))) (q (q (w 0x2243b280130202 0x31e0268001001a 0x172c08285d10cfd 0x21ec5a181470be2) (w 0x10d4028875d09f6 0xe9c1d6810d0872 0x134441881b705e6 0xb2420e81170626)) (q (w 0x1d8c1e786c50252 0x31c1e5801f0202 0x2243b2800d00da 0x41ec804d0026) (w 0x1852006c0090b86 0x1dc2f8800f0726 0x2ec0838105135e 0x3406780ef0166)))) (q (q (q (w 0x1d8c00f80c70796 0x1d942d6806d0202 0xf642e186030112 0x3602680130002) (w 0xcc2007c3950321 0x120c006401380da 0x7e225874c801b 0x19141328c13048d)) (q (w 0x742368a2d057e 0xcdc0ba401d80ba 0x1372026c493074a 0x3cc33585b3003a) (w 0x1e3a00ec04d018a 0x19ac00e801f142e 0x2f4079806300ba 0x1d3200ec5b3001a))) (q (q (w 0x76006801d009e 0x184a00fc3bd0015 0x12a026c2bd0c66 0x13e39c82bb0a56) (w 0x59400ec1230039 0xa64e3802880a3 0x12f203bc5a50bfd 0x120404640898446)) (q (w 0x31e0378016811b 0x17141e5815b002d 0x24f407840e987b2 0x17141e5410184ca) (w 0x22e17e808a8223 0x17ac1e682f51365 0xcf208bc3e707d6 0x240e74045808a)))))) (q (q (q (q (q (w 0x4c600487b08233 0x22f20a3c00903a1 0x2446441498012 0x596004890482c3) (w 0x24ea0b9c00905f1 0x2416341758012 0x60e0048aae82ef 0x199a0d0c00909a1)) (q (w 0x240cc41b58012 0x4ce00481328333 0x121a0d1c0090345 0x240f441bb8012) (w 0x73e00482e68397 0xb620e8c00904b5 0x6fc0c940098012 0x1474558416b82d6))) (q (q (w 0xec0d941938e82 0x50c017403b8356 0x11641a280130ef6 0x12740444013888a) (w 0x2260618118805f 0x31b20a1c2f31861 0x6d605b81b50262 0x6cc25e80c30a4d)) (q (w 0x1d343d48766837f 0x37623580dc83d3 0x53a038c071018d 0x11413e40c7857a) (w 0x195c49e82650c62 0x13c1d9804b057a 0x13c06340458486 0x462027c04b0642)))) (q (q (q (w 0x3e4094811b0102 0x272407486cd01be 0x554179808d0262 0x1d5c111849d097e) (w 0x20609e804f0eea 0x202063c1230635 0x90c2d9825f03b6 0xecc17780448103)) (q (w 0x202022c0b50182 0x13c12f4081817a 0x1161d9804505de 0x90c2d980810f02) (w 0x13e40fa856a809f 0x88c24e84bd0192 0x1de400183b30096 0x1f45d440818f06))) (q (q (w 0x1f4469804e80fb 0x1dc2027c3e30102 0x16cc027876d008a 0x55408c40458486) (w 0x6c1e082a702e2 0xfc4094841d015e 0x3a40cc86c501be 0xdd4179808d118a)) (q (w 0xf642e284bd097e 0x2ea412f874f027a 0x88c3b182430b66 0x2f43af849d02b6) (w 0x2aa00dc0450eba 0x7d45b240458836 0xecc02580c90c66 0x195a025c0670f06))))) (q (q (q (q (w 0x13f42394045808a 0x265c2158b8b1822 0xa7402283e1009a 0x36c12f85bd03b6) (w 0x11612185b31752 0x12c3b18767017a 0x1cfa00dcb090036 0x12e00e807d0482)) (q (w 0x7402581e90eb5 0xf3407d404b8036 0x6641f483ad08c6 0xf400c80230116) (w 0x214c022874f03b6 0x14743af87e30f26 0x12c3b187410ece 0x6c21082430b66))) (q (q (w 0x18cc5118b648033 0x12244b78c9a8037 0x6c58482ef12d2 0x19c3c183b30642) (w 0x29a40ee87688037 0x204412e8021016a 0xf52010c2430b66 0x1f6c2de84990b9e)) (q (w 0xe9c1d685670a22 0x16cc14680a3043a 0x18d432f86571316 0x14ac39c824303f6) (w 0x7ec32b832911a6 0x14ac39c898b0486 0x8c0ea8c5a8047 0x14ac0fd87390042)))) (q (q (q (w 0x90c00d87630ece 0x118c26c40198032 0x4c40e7401b918e 0x860b082ad056a) (w 0x2162011ccc30031 0x1f5406880d50bc2 0x16cc12187f509ba 0x2f407780bd17da)) (q (w 0x8c3b3801900da 0x85c37a8c0e8033 0xf624085188047 0x2b0c079806301a5) (w 0x1a4c3bb4045817a 0x1d645c787b48097 0x1144118439001a 0x1e02022c1230032))) (q (q (w 0xfc0228757004e 0xfe0ce8019001a 0x3640d284df053d 0x343a782431752) (w 0xeb41e88ab6808b 0xcf455c840d074e 0x3ac43981f901ea 0x2ea406c8b87016a)) (q (w 0x1d3c3b18603008a 0x11601f8019001a 0x13618a83a7036d 0xb543b28013033d) (w 0x343a78045009a 0x4e01f87630032 0x2a441e8829703ad 0x7f455c879907ea))))))))) (q (q (q (q (q (q (q (q (w 0x1d9418c80d9170e 0x1d8c006874f05aa 0x4e01f80190026 0x5a00cc1e50111) (w 0x19c3af403f8222 0x13e03386c4808b 0x4c422d801f046d 0x189c0948965036a)) (q (w 0x8bc3138197003f 0x1d9203ec29b03ee 0xa34027807d00ce 0xed400d404f89ba) (w 0x5ec054401b824e 0x7c0108165059e 0x8bc0fb8627032e 0x11405e804e803f))) (q (q (w 0x743a940458026 0x7439f404f8ebe 0x74361407d8e82 0x10e405b401d8d8a) (w 0x25943ae81310326 0x31c3b28627126e 0x1f4062804f0026 0xa3409e801d0536)) (q (w 0x11403e87930f82 0x1de40068752803b 0xa3400f86d0808b 0x1d6a00fc00d0f0a) (w 0x156c00f80418082 0x1443ad401f808a 0x7c000874d0ece 0x1d6200ec013003a)))) (q (q (q (w 0x7200fc785001a 0x1d7c661801d8db6 0x59c18988ec809f 0x4f417981911062) (w 0x1b4289893717de 0xa240ea8b5e80a3 0x5b412380c101ca 0x1fd44158ca1174a)) (q (w 0x33043ae8885028a 0x7403685b31986 0x13c00e801300a2 0x13c66182d4809f) (w 0x4d400e404f803a 0x6a00ec8d3009e 0x343b3401b80d2 0x884099404f8e9e))) (q (q (w 0x9ec49e85bd0eba 0x844b286570572 0x1b1414d82a3053a 0x90c05e828d121a) (w 0x4c03387650c4e 0x90c0fd8603098a 0x299463c4021803a 0x18dc09482e50572)) (q (w 0x90c26e80d10536 0x3cc368805d00c6 0x2f4091804701da 0x201c0fb800d0ece) (w 0x4c2ad80210082 0x912010c8d3003a 0x109a023c3191472 0x226436383d113e6))))) (q (q (q (q (w 0x2e1c0fe8ab90f32 0x18144f3831901b2 0x7400980210ab6 0x104006820e8043) (w 0x4c0cd89410ab6 0x165a009c021003a 0x2f4009405d96a6 0x4e00e8021199a)) (q (w 0x1e0a00ec45d0239 0x31c2010c757001a 0x43a640638902 0x5cc2a5801c80cf) (w 0x1d6c310897d161a 0x206009815080fb 0xb6c11e8c890232 0x171424e807b0256))) (q (q (w 0xf741ef40898026 0x1704110815b024a 0x156009805517b6 0x1240de839d002d) (w 0x7dc2b681ab0366 0x4c11881590442 0x70c0bf80288093 0x14ac09183b312e6)) (q (w 0x128429587390eca 0xa60248781003e 0x6fc2b788dd002d 0x56c0f783751606) (w 0x171424e8223005e 0x22e009823102b2 0x12404580290eed 0x38c3b240298eb2)))) (q (q (q (w 0x19200fc029003e 0x4c00f83ff1926 0x189c0e8401f8eca 0x17fc1f9826e8053) (w 0x16842d381d90026 0x144c176822115d2 0x196009804982b2 0x8c413880b1018d)) (q (w 0x22e009815903b2 0x77c2ba81e50231 0x2b8428c841d07e2 0x142c1ec826701c2) (w 0x9a4126834118e6 0x8c413880cd002e 0x4c0ac81d9071a 0x5f446e81ae8147))) (q (q (w 0x33400b80a30446 0xe341a0850b04e2 0x4c0ac81d90462 0x22e00f80650116) (w 0x118c06789bf0351 0x2a2407681f30132 0x33409186d1002e 0x142c138801b0162)) (q (w 0x13c0ec8231071a 0x9c032808b0042 0x341ec8159003e 0x12400f40658026) (w 0x10e41a940498026 0x48c06388230eb6 0x76411882710162 0x9c024875705aa)))))) (q (q (q (q (q (w 0x4c0328159003e 0xc2c046803e8093 0x4440c4403f87b2 0x4e2032c48100c6) (w 0x33400b801d07de 0x3f2045c0130196 0x28e08a847b052a 0x4c4a080e712a9)) (q (w 0x38c3bc816f0246 0x3400f80510942 0x154413740a98092 0x194031815f019e) (w 0x4c1ec810d003a 0x19603f80a280c7 0x208c02183851781 0x13d44a089551512))) (q (q (w 0x8441e8123031a 0x7c01380a901c6 0x168429f40438092 0x76446c82610c02) (w 0x144c365813d0c4e 0x10c028875f0026 0x6b2028c01f0092 0x125c1c6811b00fe)) (q (w 0x4f406784630572 0x27411d82eb099a 0x14ac0b786cb0372 0x19da051c013098a) (w 0x23401f883101be 0xfe2e283d905e6 0x5c06780650221 0x2c406580cd01de)))) (q (q (q (w 0x19600985c507b2 0x18c08683250039 0xfc2ba813100ca 0x4a4051875f093a) (w 0x7643b1806b0d8a 0x10c024806d003e 0x10c027801300a2 0x122021c01f004e)) (q (w 0x10c03e805181c6 0x18e009801f004e 0x46449e828517bd 0x14a42a98b6f0ace) (w 0x118c2e0861b0096 0x48c0c68491187a 0x1a4427c8439003a 0x4dc31183530592))) (q (q (w 0x1d6c02480630eae 0x10c00f802700a2 0x7c013874f0026 0x4c014401f8086) (w 0x9bc04585fc8053 0x10e009859f0b32 0x12f2024c5c506cd 0x12e14d84f90682)) (q (w 0x88c0178185097d 0x4c0ac801f0bc6 0xe8c094808e80a3 0x6cc0bc8bc900e6) (w 0x7dc2b681ab0076 0x50c4e440638462 0x7ac18d401b8036 0x48c4b98557034a))))) (q (q (q (q (w 0x32c136406b803e 0x29c035407d845a 0x46a045c01f0b92 0x1cc00b812901be) (w 0x6cc0bc8209040e 0x7dc2b681ab0076 0x8840a082670462 0x13140ac808b0ec6)) (q (w 0x50403140738026 0x1cc3a787570442 0x4c00f8159098a 0x17241c4806a80c7) (w 0x2243b1406b803e 0x1ae031806b0ebe 0x1d3c3a981ff005d 0x7c0ac806300d6))) (q (q (w 0x72c1c640638026 0x5e45e480170746 0x8c42b681ab0076 0x22400d86d10472) (w 0x13c00f83d9001a 0x18c01082210282 0x18c020801302b2 0xee3bf801e8037)) (q (w 0x1b1409088b918b1 0x140c11881bb0cb6 0xaec15e898b050e 0x18e0098af90a56) (w 0xdd41c6826701d1 0x88c017805103de 0xec031875f093a 0x4c2ad801f02b2)))) (q (q (q (w 0x1443bf874e80a3 0x7c2f186030c52 0x13a028c01b0ab6 0x7c00d80510efe) (w 0x16b406e81808037 0x21a400a405181b2 0x12b411881f70536 0xbc00884f90262)) (q (w 0x1443b186050ebe 0x46009801f02b2 0x155c0e381a5140d 0xe6c0918caf0176) (w 0x6c00ac0d9003e 0x154376875e805f 0x4401787670ec6 0x79a008c01b07fe))) (q (q (w 0x2ec07880b3153a 0x36409181c3195e 0x59c665875e80a3 0x2640d981a90446) (w 0x17c5d886c503e6 0x442ad802f0462 0x56400f801b01b2 0x93408c40118026)) (q (w 0xb7c13481e50186 0x114c5fc857b0536 0x198408f8121043a 0x140c32d865300a6) (w 0xaf415d82b9050e 0x8c42d685c909e2 0x1f200dc98b0026 0x1a1402e402f8026))))))) (q (q (q (q (q (q (w 0x1e2c29d86a30d16 0x1562e485cd0f92 0x9d40b78169008a 0x3c404d80e704ee) (w 0x4c03685ad1282 0x5ac0e981cc808b 0x1b40b786cb05a2 0x4843af804f00bb)) (q (w 0xf8c25080450246 0x16b402a4045803e 0xc01f84be80ab 0x2e8c02a804100bf) (w 0x59c0b4827704ea 0x2504078809b01ce 0x1b400f83e30942 0x114270849d098a))) (q (q (w 0xc3408640558026 0x4c401f806517de 0x1274036801f0d8a 0x4843a7801300f6) (w 0x17a031c11f0246 0x1540318041001a 0xf8c022849d09c2 0x840718762808b)) (q (w 0x14c24d4021808a 0x9d43e4878b013e 0x250407880e704ee 0x35c2e683e3034a) (w 0x4c2d6806d0b92 0x128400f80210246 0xa1c0c384cc808b 0x5bc365852b027a)))) (q (q (q (w 0x154022875e80ab 0x156c11d801f0042 0x1d52022c0110042 0x118c23983ed0aba) (w 0x39c13b87c90f16 0x35c2e6894101e2 0x4c2d6806d0b92 0x158c5cb812c80ab)) (q (w 0x43421c881b135e 0xc4c0d08831036e 0x8c2d6841d0222 0x17141ec806d0b92) (w 0x157c40d405f8026 0x9dc2308895088a 0x118c3c587bf0d12 0x33c068803f00be))) (q (q (w 0x8ac02a869f01de 0x173425083d90b8a 0x1b42e480d70046 0xfe00f85ad0042) (w 0x11401f80e30e9d 0xec027403f8022 0x8601f80110042 0x7c01081130021)) (q (w 0x5600a80208077 0x18bc60086f70049 0x2cc05d8107020a 0x2b43ec80f1002a) (w 0x8406c801100da 0x16a008c03b003e 0x1d7a00ac9e90246 0x12c40d401f999a))))) (q (q (q (q (w 0x9643a584510f56 0x1d340ac82210462 0x8600980110002 0x4012c0e30e99) (w 0x8612080210022 0x1d2c314812f081d 0x4c11887490002 0x1b0409387ca8077)) (q (w 0x2c400881310306 0x564134824d04e2 0x57201fc0130462 0xd0401f851f0186) (w 0x564118803b03b2 0x8401280130022 0x8612080110002 0xa6c0098341105d))) (q (q (w 0xee0098268804b 0x9ba01fc01304d5 0x4c13840458026 0x15600980ca8097) (w 0x93202dc0130199 0x4c157405f8026 0x196009815e80c7 0x51a035c01303b1)) (q (w 0x4c1a040738026 0x226009817680fb 0xf1a045c01306a5 0x4c1b4408d8026) (w 0x26600984b2811f 0x132a04dc0130971 0x4c285409f8026 0x29e00985328147)))) (q (q (q (w 0x15ba054c0130aa1 0x4c2ba40ab8026 0x2be0098204815b 0x68a015c0130055) (w 0x4c1c640b58026 0x1ee009807a817b 0x962060c0130375 0x4c0ac40c38026)) (q (w 0x3260098230818b 0xde2065c0130685 0x4c0ab40cd8026 0x356009815281a7) (w 0x52a06bc0130275 0x4c17040db8026 0x26009800881bb 0x77a01ac0130069))) (q (q (w 0x4c07340e38026 0x4e009814c81cb 0x1ec05785450231 0x1b2c062407b8022) (w 0x2be00880c3027a 0x32422b80250bdd 0x443a080c50442 0xd940fd84d2804b)) (q (w 0x62c4d783eb0b2a 0x2fc22b8a591036 0x2bc3b285c90b62 0x43b387630942) (w 0x2be00880210e82 0x2042ff83730015 0x2fbc03d80630bb2 0x1d3c289812b0b8a)))))) (q (q (q (q (q (w 0x843a087e30eca 0x45a031c49d0022 0x173405f84570316 0x16c4250802500da) (w 0x1d7c03185c90e82 0x43b38763015e 0x1592012c0210022 0x4c427c81831202)) (q (w 0xbcc21c80ad080e 0x16c414183e907ce 0xd43af84210a56 0x28c01d80b100be) (w 0x1ac064807d0096 0x1d04012855b018a 0x11ca031c0210022 0x2ad41c28591188a))) (q (q (w 0x14ac04e8687099a 0x5bc0dc80e50b62 0xf24440879080f7 0x309c4e38be08103) (w 0x1a645ef83a70a62 0x18ac31882911702 0xbf408581030886 0x6da04ec3e907ce)) (q (w 0xc4c44a860d0ac2 0x105c20c827708c6 0x2742c683c90102 0xfe407780cf01a2) (w 0x1d7c2e280bf1282 0x12842d8842100f6 0x1b41ff80110e82 0x843b28063004a)))) (q (q (q (w 0x2be400d889e80c7 0x156c01a875f0a56 0x9403185c90022 0x66200dc021018a) (w 0x16d423181a700ca 0xffc00887410c22 0xd6010849d0b92 0x115c09f83f90bcd)) (q (w 0xd415d8083017e 0x1b40e280230b9a 0x128403d875f0842 0x44010874107fe) (w 0x6c01280630b92 0x6e010801105a6 0x8e10c82170cb5 0x13a012c0d109d5))) (q (q (w 0x19c3f180210036 0xe4a008c0110036 0x1b44c781910432 0x2ec08084a28037) (w 0x31c05980c709ea 0x16c00b40218246 0x24019403580aa 0x7dc31380d68013)) (q (w 0x354098403380d6 0x12a014c0290066 0x15600b805b01a6 0x14c39c89c70cb5) (w 0x84409083b70a52 0x7940bc80870d8a 0x4c408c818303e2 0x32c025805f01aa))))) (q (q (q (q (w 0x16e01c80c900d6 0xb7c27482c10011 0x4a40f9800980ae 0x316407986c500b2) (w 0x2202bc0110192 0x48436281f300de 0x16c0588057023e 0x443b180c900d6)) (q (w 0x1ac055802900aa 0x9dc3e440098192 0x1b1429488ab1762 0xb6c0c182110ebe) (w 0x4640988179010e 0x334053805f01aa 0x7dc064803f0096 0x443ae81e10ec6))) (q (q (w 0x4c42b980da8053 0x30403f82df012a 0x16403486c50252 0x36a01fc1f70192) (w 0x4c403f806f151e 0x4840a482df0d8a 0x2c401f80f3023e 0x1d8c0fb80c90052)) (q (w 0xa6008875d03c2 0x151439c82990ebd 0x111422c85090a52 0xb140bc80870422) (w 0xa6c03985ef095a 0x7dc2e485af0052 0x443ae81e10ec6 0xfe05580548053)))) (q (q (q (w 0x17343af805903c5 0x16d415d8b230532 0x12b422284590a12 0xfc14d80730bde) (w 0x17240f087630052 0x1d042d780090eca 0x4406480210eba 0x120402185188013)) (q (w 0x27c28d801d02c6 0x1403583d901ba 0x58a025c0110c4e 0x4405b83fb006e) (w 0x1efc15e8974806f 0x23c00440558f16 0x1fb400540578022 0x16642eb803d003a))) (q (q (w 0x1ac1ec86270096 0x24c16e807c8017 0x294291836f02c6 0x1684094809f0bee) (w 0x1e34362801d04ce 0x70402481110656 0x6c44a1875f0b8a 0x14070800b0ec6)) (q (w 0x1ac3ae83d90c06 0xdc02240058022 0x169408f89410162 0x189c035809f036a) (w 0x2ec4021880a8017 0x1b2c02e8313027a 0xde1ec84991312 0x275c02482730d89)))))))) (q (q (q (q (q (q (w 0x7424080370ebe 0xf642ad86270016 0x2e008806b0eba 0xb404682dd012d) (w 0x5e00b89b70062 0x10740ba80790121 0x37c07c80bd00ea 0xe8c1898017000e)) (q (w 0x26c17986eb1062 0x4a403583d907f6 0xa4409e801a800f 0x2cc08280ff008a) (w 0x3c407780a90176 0x740248325019e 0x1b140948035000e 0x250c3af85c50382))) (q (q (w 0x1ac002800b0ec6 0x44036875d07b2 0xa8407b8290800b 0x14c49e865b0cfe) (w 0x297460181211762 0x247c24c805d0a6e 0x7842d7816f12ae 0x62a003c06d0b9a)) (q (w 0xaf402a8801088a 0x1e2c34487bf06b6 0x1d7c088846304ce 0x17242d78039000e) (w 0x1b43ae85cd03c2 0xc74003400b8022 0xc8a003c4991312 0x2ec40c68a0d01a2)))) (q (q (q (w 0x1d404b40178242 0x108c513830906ee 0xeec094823f13ae 0xe8c39980170d8a) (w 0x1d7417986eb1062 0x6e008875f0ec6 0x3444188393001d 0x2ec400b818d07da)) (q (w 0x112007c06d0242 0x65409e84a514da 0x118c2398429001e 0x62c283829b00aa) (w 0x10e42f585ef135e 0x1d7c2e2801b07f6 0x17340058035000e 0x143b285c903c2))) (q (q (w 0x1d041ec85af00da 0x4400480570eba 0x146c130803a800b 0x189c019813101aa) (w 0x12003c06b0192 0x47c33640098482 0xae415e82df0cae 0x1d8c1e681f70b6a)) (q (w 0x26bc14d82a914ee 0x22b422b81e114b2 0x16c43b286e7017e 0x1406480090eba) (w 0x13e403b400b8022 0x4f42c8803b0956 0x249c4528bab0872 0x2c03580bf05f6))))) (q (q (q (q (w 0x1d7406480050b62 0x23a004c0110012 0x63c32d400b8022 0x17ac2ca86370952) (w 0x2e41f582a914ee 0x115c52c89af07f2 0x1d942e480bf115a 0x44005875d0b62)) (q (w 0x1e840878b8a801f 0x5e29887390c26 0x171c5b9836d12c5 0xb040da80890a36) (w 0x31d415c82c50262 0x1d8c313823f12ca 0x1b1405f806b07c6 0x2494187401b8142))) (q (q (w 0x8c08180610c72 0x19fc33e86890802 0x110c1fc868f068a 0x162c279401d88aa) (w 0x5e29880170c1e 0x8e181881d09e5 0x24f412589cd0049 0x2e2c32d86570c6e)) (q (w 0x2aa45d54025849e 0x1ce400b82bd004a 0x8c1fc801d0a62 0x1ce401240178b62) (w 0x1634554853107c2 0x8c00b83e70602 0x3c05f83f90036 0x24005875d0b62)))) (q (q (q (w 0x1d3a002c011000a 0xa04002c0050042 0x181400240098042 0x1eac3db84ac8017) (w 0x4400280210eba 0xa6c014803e801f 0x17d439c82bd001e 0x1d7c117860915de)) (q (w 0x3643b180c90016 0x44c01080050012 0x240f08009000a 0x174c00880210eba) (w 0xaa002c021000a 0xf5c206400985aa 0x8bc0e48463166a 0x1fc01f400b81b2))) (q (q (w 0x30403880b5012a 0x2f241bd83a30252 0x3240fb80070f0a 0x640714007800a) (w 0x17c1be8111083a 0x1d6c44480e10b52 0x9c01f80a30076 0x118c212878500d6)) (q (w 0x1e0c544877d1046 0xbc09184f5000e 0x1406480670006 0xe00287670482) (w 0x189407880690131 0x1043b680d90246 0x1e0028011001a 0x2c1dc80c10d91)))))) (q (q (q (w 0x1dd2005c0c90c4a 0x4c3c381c7008e 0x11dc00586cd0246 0x104064800701b2) (w 0x1e0028003001a 0x10e4228808b0055 0x3240068123092a 0x1e00383b30006)) (q (w 0x10408483b90ebd 0x140018bfd001a 0xd22005c0070ec6 0x234418c8a5d05fe) (w 0x126404289e70f3e 0x1d3a007c4fb0b5e 0x443ae4017801a 0x3c009875e8033))) (q (w 0x6406c8bb10d8a 0x340648009002e 0xe00580070006 0x23c01380150f09) (w 0x1d9c0088003000a 0x7800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089172),(1,40),(2,127),(3,2080981),(6,2089175),(8,229),(15,126450280357929),(19,16980287575),(32,117656200806486),(38,62128246087721),(39,8456503382),(40,7584096343),(51,14228111444),(71,125350835830825),(132,140203907670112),(198,2751725573),(225,7584096333),(271,279803768539697356875426217988),(281,4169419075903608242180),(320,8322285655),(379,68726255362056),(602,794711),(1009,712789),(1162,16913301621),(1250,4280131069388460826629),(1340,5838635016),(1481,311998673111909853079594975308),(1568,6510272520),(1577,47831507533831),(1623,6510272532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0xc25a8109003d 0x1c002800d0082 0x23a003c00500ce 0x1c3b1806d1882) (w 0x13a003c0110006 0x140018011011e 0x70c629821e8013 0xa040918caf031a)) (q (w 0x2e0018009000e 0x8ca006c051000d 0x36453c89c51726 0x343ae84fb05ee) (w 0x9c48a804d0016 0x240368067000e 0x1e0088003000a 0x1f8c047400987c6))) (w 0xc00380050ece 0x480010022 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h60 h64 h79 h91 h96 h100 h112 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2754805 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1144 21),Z2181,(R Z3210 u122 122)⟩,⟨(R u79 Z334 79),(R u96 Z1431 96),(R u79 Z2426 79),Z3666⟩,⟨(R u14 Z674 14),Z1729,Z2767,Z4016⟩,⟨(R Z983 u91 91),(R u37 Z1960 37),Z2911,Z4163⟩⟩,⟨⟨(R u1 Z43 1),(R Z1208 u32 32),(R (R (R (R Z2275 u76 76) u100 100) u112 112) u124 124),Z3292⟩,⟨(R Z429 u137 137),(R u14 Z1510 14),Z2541,Z3817⟩,⟨(R u14 (R u12 Z788 12) 14),Z1785,Z2798,Z4042⟩,⟨Z1028,Z2009,(R u121 Z2939 121),Z1028⟩⟩,⟨⟨(R u1 Z102 1),Z1235,Z2335,Z3385⟩,⟨(R u12 Z473 12),(R u96 (R u79 Z1582 79) 96),(R Z2592 u122 122),Z3907⟩,⟨Z896,(R u37 Z1873 37),Z2837,(R Z4115 u112 112)⟩,⟨(R u85 Z1062 85),(R (R Z2058 u100 100) u112 112),(R u121 Z3036 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1314 u28 28) u154 154),(R (R Z2379 u78 78) u112 112),Z3546⟩,⟨(R u79 Z556 79),(R u96 Z1654 96),Z2674,Z3996⟩,⟨Z930,(R u37 Z1908 37),Z2869,(R Z4136 u112 112)⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),Z3155,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227⟩,⟨Z353,(R u21 Z1452 21),Z2439,Z3701⟩,⟨(R u14 Z685 14),Z1756,Z2771,Z4024⟩,⟨Z992,(R u37 Z1971 37),(R u57 Z2918 57),Z992⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1216 96),(R u37 Z2287 37),(R (R Z3311 u112 112) u124 124)⟩,⟨(R u65 Z443 65),(R u14 Z1520 14),Z2560,Z3823⟩,⟨(R u96 (R u79 Z811 79) 96),Z1810,Z2806,Z4048⟩,⟨Z1036,Z2019,(R u121 Z2944 121),Z1036⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1248 27) 57),Z2341,Z3496⟩,⟨(R u14 Z478 14),(R u96 (R u79 Z1589 79) 96),Z2613,Z3911⟩,⟨Z901,(R u101 Z1890 101),Z2841,Z4120⟩,⟨(R u85 Z1068 85),Z2064,(R u57 Z3106 57),(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1336 u122 122),Z2387,Z3610⟩,⟨(R u12 Z570 12),(R u96 Z1658 96),(R (R Z2694 u100 100) u124 124),(R Z4000 u112 112)⟩,⟨(R u27 Z941 27),(R Z1931 u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4141⟩,⟨(R u85 Z1110 85),(R (R Z2141 u44 44) u170 170),Z3178,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,Z2206,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z402,(R Z1470 u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1762 u100 100),(R Z2778 u53 53),Z4029⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u57 Z2926 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1221,(R u101 Z2304 101),Z3321⟩,⟨Z459,(R u96 Z1537 96),(R (R Z2567 u52 52) u178 178),Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1819 36),Z2814,(R Z4086 u112 112)⟩,⟨Z1040,Z2026,(R u60 (R u57 Z2949 57) 60),Z1040⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),(R u14 Z2345 14),Z3505⟩,⟨(R u27 (R u12 Z515 12) 27),(R u96 Z1634 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3917⟩,⟨Z908,(R u101 Z1895 101),Z2851,Z4125⟩,⟨Z1076,(R u57 Z2076 57),(R u57 Z3118 57),Z1076⟩⟩,⟨⟨Z179,(R Z1340 u122 122),Z2399,Z3635⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨Z946,(R u101 Z1935 101),Z2896,Z4147⟩,⟨Z1129,Z2158,(R (R Z3182 u64 64) u190 190),Z1129⟩⟩⟩,⟨⟨⟨Z35,Z1195,Z2220,Z3260⟩,⟨Z406,Z1496,(R u57 Z2490 57),Z3810⟩,⟨(R u79 Z774 79),(R u36 Z1773 36),Z2793,Z4037⟩,⟨Z1018,(R u101 Z1996 101),(R u121 Z2935 121),Z1018⟩⟩,⟨⟨Z88,(R u96 Z1225 96),Z2329,Z3327⟩,⟨(R u14 Z465 14),Z1553,Z2586,Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2827 u53 53),Z4096⟩,⟨(R u21 Z1049 21),Z2031,(R u57 Z2953 57),(R u21 Z1049 21)⟩⟩,⟨⟨Z141,(R (R Z1309 u28 28) u154 154),(R u14 Z2349 14),Z3522⟩,⟨(R u27 (R u12 Z522 12) 27),(R u96 Z1647 96),Z2643,Z3984⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2858,Z4131⟩,⟨(R u21 Z1080 21),(R u121 Z2093 121),(R u121 Z3138 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2420,Z3651⟩,⟨(R u79 Z656 79),(R u36 Z1725 36),Z2753,Z4010⟩,⟨Z968,(R u101 Z1939 101),Z2907,Z4153⟩,⟨(R u21 Z1140 21),(R Z2167 u122 122),(R Z3205 u122 122),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z1154 u151 151),Z2183,Z3211⟩,⟨(R u79 Z335 79),(R (R (R Z1444 u76 76) u91 91) u124 124),(R u79 Z2427 79),Z3668⟩,⟨(R u14 Z675 14),Z1732,Z2768,Z4017⟩,⟨(R Z988 u91 91),(R u37 Z1961 37),(R u57 Z2915 57),Z4164⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1213 96),Z2276,(R u96 Z3294 96)⟩,⟨(R u65 Z434 65),(R u14 Z1517 14),Z2547,Z3820⟩,⟨(R u14 (R u12 Z790 12) 14),(R Z1791 u33 33),Z2799,Z4043⟩,⟨Z1029,Z2011,(R u121 Z2940 121),Z1029⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1239 27) 57),(R u14 Z2336 14),Z3488⟩,⟨(R u12 Z474 12),(R u96 Z1583 96),(R Z2593 u122 122),Z3908⟩,⟨Z897,(R u37 Z1875 37),Z2838,Z4116⟩,⟨(R u85 Z1064 85),(R (R Z2059 u100 100) u112 112),(R u121 Z3037 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1322,Z2382,Z3547⟩,⟨(R (R Z562 u76 76) u91 91),(R u96 Z1655 96),Z2677,Z3997⟩,⟨Z932,(R u37 Z1910 37),Z2875,(R Z4137 u112 112)⟩,⟨(R u85 Z1107 85),Z2117,Z3158,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨Z370,(R u21 Z1456 21),Z2444,Z3703⟩,⟨(R u14 Z687 14),Z1758,(R Z2774 u53 53),(R Z4025 u112 112)⟩,⟨Z995,(R u37 Z1972 37),(R u57 Z2923 57),Z995⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1217 96),(R u37 Z2290 37),Z3317⟩,⟨(R u65 Z446 65),(R u96 Z1527 96),(R (R Z2562 u52 52) u178 178),Z3824⟩,⟨Z830,Z1811,Z2811,Z4049⟩,⟨Z1037,(R u36 Z2022 36),(R (R u121 Z2945 121) u122 122),Z1037⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1251 27) 57),(R u14 Z2342 14),Z3498⟩,⟨Z495,(R u79 Z1595 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3913⟩,⟨Z903,(R u101 Z1891 101),Z2842,Z4122⟩,⟨(R u85 Z1069 85),(R u57 Z2067 57),(R u57 Z3111 57),(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1337 u122 122),Z2388,Z3611⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u100 100) u124 124),Z4001⟩,⟨Z943,(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4143⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u170 170),(R (R Z3179 u64 64) u190 190),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u79 Z759 79),Z1765,Z2790,Z4030⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u57 Z2927 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1222 96),(R u101 Z2310 101),Z3322⟩,⟨(R u14 (R u12 Z460 12) 14),(R u96 Z1539 96),Z2577,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1822 36),Z2815,Z4088⟩,⟨Z1041,(R u36 Z2028 36),(R u60 (R u57 Z2950 57) 60),Z1041⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),Z2346,Z3517⟩,⟨(R u12 Z516 12),(R u96 Z1637 96),Z2640,Z3981⟩,⟨Z920,(R u101 Z1896 101),Z2852,Z4126⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R Z3129 u53 53),(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u27 Z1353 27),(R Z2404 u15 15),Z3639⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1712,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨(R u27 Z954 27),(R u101 Z1936 101),Z2902,Z4149⟩,⟨(R u21 Z1130 21),Z2161,(R (R Z3184 u64 64) u190 190),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1201,Z2221,Z3261⟩,⟨(R u1 Z408 1),Z1500,(R (R Z2511 u33 33) u53 53),Z3811⟩,⟨(R u79 Z775 79),(R u36 Z1774 36),Z2794,Z4039⟩,⟨Z1019,(R u101 Z1997 101),(R u121 Z2936 121),Z1019⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1226 96),Z2330,Z3328⟩,⟨(R u14 (R u12 Z470 12) 14),(R u27 Z1566 27),(R Z2588 u122 122),Z3900⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4100⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2035,(R u57 Z2954 57),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1310 u28 28) u154 154),Z2361,Z3524⟩,⟨(R u27 Z528 27),(R u96 Z1648 96),Z2644,Z3990⟩,⟨Z925,Z1905,Z2859,Z4132⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R u121 Z3143 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3661⟩,⟨(R u79 Z657 79),(R u36 Z1726 36),Z2764,Z4013⟩,⟨Z969,(R u101 Z1941 101),Z2908,Z4155⟩,⟨(R u21 Z1141 21),(R Z2168 u122 122),(R Z3206 u122 122),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2188,Z3225⟩,⟨Z336,Z1447,(R u79 Z2428 79),Z3670⟩,⟨(R u14 Z683 14),(R Z1737 u33 33),Z2769,Z4021⟩,⟨Z989,(R u37 Z1969 37),(R u57 Z2916 57),Z4167⟩⟩,⟨⟨(R u1 Z45 1),Z1214,(R u37 Z2278 37),(R u96 Z3299 96)⟩,⟨(R u65 Z437 65),Z1518,Z2548,Z3821⟩,⟨(R u14 Z792 14),Z1808,Z2802,Z4045⟩,⟨Z1031,(R u36 Z2016 36),(R u121 Z2941 121),Z1031⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1242 57),(R u14 Z2339 14),Z3491⟩,⟨(R u12 Z475 12),(R u96 (R u79 Z1587 79) 96),Z2594,(R Z3909 u112 112)⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839,Z4117⟩,⟨(R u85 Z1065 85),(R (R Z2062 u100 100) u112 112),(R u121 Z3039 121),(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1328,Z2383,Z3551⟩,⟨(R u12 Z566 12),(R u96 Z1656 96),Z2680,Z3998⟩,⟨Z934,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4139 u112 112)⟩,⟨(R u85 Z1108 85),(R (R Z2138 u44 44) u170 170),Z3166,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z375 u136 136),(R u21 Z1461 21),Z2450,Z3752⟩,⟨(R u14 Z689 14),(R Z1760 u100 100),(R Z2776 u53 53),Z4026⟩,⟨Z1001,(R u37 Z1974 37),(R u57 Z2924 57),Z1001⟩⟩,⟨⟨(R u65 Z65 65),Z1218,(R u37 Z2291 37),Z3318⟩,⟨(R u65 Z450 65),(R u96 Z1530 96),(R (R Z2563 u52 52) u178 178),Z3825⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),Z2812,Z4082⟩,⟨Z1038,(R u36 Z2023 36),(R u60 (R u57 Z2947 57) 60),Z1038⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),Z2343,Z3500⟩,⟨Z505,(R u79 Z1599 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨Z904,(R u101 Z1892 101),Z2849,Z4123⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),(R u57 Z3112 57),(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1338 u122 122),Z2390,Z3613⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u100 100) u124 124),Z4002⟩,⟨(R u27 Z944 27),(R u101 Z1933 101),Z2886,Z4144⟩,⟨(R u85 Z1112 85),Z2154,(R (R Z3180 u64 64) u190 190),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1188,Z2218,Z3258⟩,⟨Z404,(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),Z2791,Z4032⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u57 Z2928 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1223 96),(R u101 Z2311 101),Z3323⟩,⟨(R u12 Z462 12),(R u96 Z1541 96),Z2580,Z3872⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),Z2823,Z4090⟩,⟨(R u21 Z1044 21),(R u36 Z2029 36),(R u57 Z2951 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u14 Z2347 14),Z3519⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 Z1639 96),Z2641,Z3982⟩,⟨Z922,(R u101 Z1898 101),Z2855,Z4128⟩,⟨(R u21 Z1078 21),(R u57 Z2083 57),(R u121 Z3132 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u27 Z1355 27),(R Z2406 u15 15),Z3641⟩,⟨Z618,(R u36 Z1723 36),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R u27 Z956 27),(R u101 Z1937 101),Z2903,Z4150⟩,⟨(R u21 Z1131 21),(R Z2164 u122 122),Z3198,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1203 u32 32),Z2222,Z3262⟩,⟨(R u1 Z414 1),(R u14 Z1506 14),(R u121 Z2516 121),Z3813⟩,⟨(R u79 Z776 79),(R u36 Z1775 36),Z2796,Z4040⟩,⟨Z1022,(R u101 Z1998 101),(R u121 Z2937 121),Z1022⟩⟩,⟨⟨(R u1 Z91 1),Z1227,Z2332,Z3375⟩,⟨(R u14 (R u12 Z471 12) 14),(R u27 Z1571 27),(R Z2589 u122 122),Z3901⟩,⟨Z883,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4102⟩,⟨(R u85 Z1060 85),Z2047,(R u57 Z2955 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1311 u28 28) u154 154),Z2372,Z3525⟩,⟨(R u27 Z532 27),(R u96 Z1650 96),Z2645,Z3992⟩,⟨Z927,(R u37 Z1906 37),Z2862,(R Z4133 u112 112)⟩,⟨(R u21 Z1083 21),(R u121 Z2100 121),(R u121 Z3144 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3663⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1727 36),Z2765,Z4014⟩,⟨Z972,Z1958,Z2909,Z4159⟩,⟨(R u21 Z1142 21),(R Z2169 u122 122),(R Z3207 u122 122),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),Z2437,Z3689⟩,⟨(R u14 Z684 14),Z1755,Z2770,Z4023⟩,⟨Z990,(R u37 Z1970 37),(R u57 Z2917 57),Z990⟩⟩,⟨⟨(R u65 Z62 65),Z1215,(R u37 Z2281 37),(R u96 Z3305 96)⟩,⟨(R u65 Z441 65),(R u14 Z1519 14),Z2551,Z3822⟩,⟨(R u12 Z795 12),Z1809,Z2803,Z4046⟩,⟨Z1035,(R u36 Z2017 36),(R u121 Z2943 121),Z1035⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),Z2340,Z3495⟩,⟨(R u14 Z476 14),(R u96 Z1588 96),Z2610,Z3910⟩,⟨Z899,(R u101 Z1889 101),Z2840,Z4119⟩,⟨(R u85 Z1066 85),(R (R Z2063 u100 100) u112 112),Z3105,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1331,Z2385,Z3609⟩,⟨(R u12 Z567 12),(R u96 Z1657 96),Z2686,(R Z3999 u112 112)⟩,⟨Z936,(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4140 u112 112)⟩,⟨(R u85 Z1109 85),(R (R Z2140 u44 44) u170 170),Z3176,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),Z2205,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1761 u100 100),(R Z2777 u53 53),Z4027⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R u57 Z2925 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1219 96),(R Z2299 u173 173),Z3319⟩,⟨Z455,Z1533,(R (R Z2565 u52 52) u178 178),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),Z2813,Z4084⟩,⟨Z1039,Z2025,(R u60 (R u57 Z2948 57) 60),Z1039⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R u14 Z2344 14),Z3501⟩,⟨Z512,(R u96 Z1633 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨Z906,(R u101 Z1894 101),Z2850,(R Z4124 u112 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u57 Z3117 57),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,(R Z1339 u122 122),Z2394,Z3632⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R (R Z2699 u100 100) u124 124),Z4003⟩,⟨(R u27 Z945 27),(R u101 Z1934 101),Z2889,Z4146⟩,⟨Z1128,Z2156,(R (R Z3181 u64 64) u190 190),Z1128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1189,Z2219,Z3259⟩,⟨Z405,(R u85 Z1493 85),Z2488,Z3773⟩,⟨(R u79 Z773 79),(R u36 Z1771 36),Z2792,Z4033⟩,⟨Z1016,(R u101 Z1995 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z1016⟩⟩,⟨⟨(R u65 Z71 65),Z1224,(R u101 Z2320 101),Z3325⟩,⟨(R u12 Z463 12),Z1544,Z2583,Z3898⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1831 36),Z2824,Z4094⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),(R u57 Z2952 57),(R u21 Z1046 21)⟩⟩,⟨⟨Z139,Z1305,(R u14 Z2348 14),Z3521⟩,⟨(R u12 Z521 12),(R u96 Z1641 96),Z2642,Z3983⟩,⟨Z923,(R u101 Z1901 101),Z2856,Z4129⟩,⟨(R u21 Z1079 21),(R Z2086 u33 33),(R u121 Z3137 121),(R u21 Z1079 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u27 Z1358 27),(R Z2408 u15 15),Z3644⟩,⟨(R u14 Z628 14),(R u36 Z1724 36),(R u101 (R u85 Z2746 85) 101),Z4009⟩,⟨Z959,(R u101 Z1938 101),Z2906,Z4152⟩,⟨(R u21 Z1133 21),(R Z2166 u122 122),Z3199,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u32 32),(R (R (R (R Z2274 u76 76) u100 100) u112 112) u124 124),Z3263⟩,⟨(R u1 Z415 1),Z1507,Z2537,Z3816⟩,⟨Z777,Z1782,Z2797,(R Z4041 u112 112)⟩,⟨Z1024,(R u101 Z2000 101),(R u121 Z2938 121),Z1024⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1228 96),(R u14 Z2333 14),Z3384⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1577 u15 15) u32 32),(R Z2591 u122 122),Z3905⟩,⟨Z894,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2832 u53 53),Z4114⟩,⟨(R u85 Z1061 85),Z2053,(R u57 Z2956 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1312 u28 28) u154 154),(R (R Z2377 u78 78) u112 112),Z3545⟩,⟨(R u79 Z551 79),(R u96 Z1653 96),Z2646,Z3995⟩,⟨Z929,(R u37 Z1907 37),Z2863,(R Z4134 u112 112)⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),(R u121 Z3150 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2425,Z3665⟩,⟨(R u14 Z672 14),(R u36 Z1728 36),Z2766,Z4015⟩,⟨Z981,(R u37 Z1959 37),Z2910,Z4161⟩,⟨(R u21 Z1143 21),Z2170,(R Z3209 u122 122),(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
