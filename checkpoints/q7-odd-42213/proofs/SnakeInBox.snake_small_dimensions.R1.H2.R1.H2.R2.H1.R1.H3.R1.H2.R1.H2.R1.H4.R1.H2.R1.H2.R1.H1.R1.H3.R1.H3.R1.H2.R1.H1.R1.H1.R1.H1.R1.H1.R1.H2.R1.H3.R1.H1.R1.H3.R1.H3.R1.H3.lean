import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644177936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 1080987069898670284) (lf 1126035161941164210)) (node (node (lf 11611021453) (lf 117659824472116) (lf 11611021453) (lf 11611021453)) (lf 1387141674136125460) (lf 12765696389844703002650) (lf 141304359002305)) (node (node (lf 1253527) (lf 131956831289446) (lf 1253527) (lf 1253527)) (lf 1581247) (lf 15101272273) (lf 3375401)) (node (lf 15100813457) (lf 745549) (lf 139104396091565) (lf 3318163))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 114908697059469) (lf 15772155968) (lf 114908697059469) (lf 114908697059469)) (lf 2039989) (lf 16980386005) (lf 141303419248833)) (node (node (lf 1261021641035644936) (lf 17047683198) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1441187619047702560) (lf 61029808365607) (lf 3506485)) (node (lf 11611218085) (lf 1712333) (lf 132507192058063) (lf 3539303))) (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 1540282755446358086) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 2031683) (lf 14161240211) (lf 14161240211)) (lf 4228341787) (lf 69825364451415) (lf 3350935)) (node (lf 1269909) (lf 5704884293) (lf 9076870067985174806694) (lf 3178821)) (node (lf 15503581351) (lf 7449731087) (lf 13577312605488510992432) (lf 3359091))) (node (node (node (lf 2751537159) (lf 11274838056) (lf 2751537159) (lf 2751537159)) (lf 8855301943827497287824) (lf 136903762043093) (lf 141304358985967)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 12953559227) (lf 17114587355) (lf 3408153)) (node (lf 53328528744465) (lf 118211393151111) (lf 909419) (lf 3178833)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 1007699) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 1728595) (lf 2040055)) (node (node (lf 1216014783430647814) (lf 15772057652) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12685058213) (lf 1794203) (lf 141304358904033)) (node (node (lf 14429659287) (lf 16107044971) (lf 14429659287) (lf 14429659287)) (lf 1564859) (lf 141302345441441) (lf 3506473)) (node (lf 417827) (lf 1679555) (lf 9298240007368015970476) (lf 3440993))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 1531270608053633044) (lf 8523833435)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1384601) (lf 2072801) (lf 9482770506746634698944)) (node (lf 14563877013) (lf 17248559281) (lf 13208337187768711561254) (lf 3211583)) (node (lf 11611185285) (lf 15906480325) (lf 132507191861423) (lf 3162479))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 122610110882003) (lf 16980599021)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 16845856923) (lf 12913288357382577635406) (lf 3514795)) (node (lf 1548449) (lf 13758931077) (lf 7047274537) (lf 3408201)) (node (lf 26940786663461) (lf 16040730831) (lf 13577312604388730732592) (lf 3449251))) (node (node (node (lf 1677860873) (lf 123156577386536) (lf 1677860873) (lf 1677860873)) (lf 3557187603) (lf 136903762043033) (lf 141304358887615)) (node (node (lf 117108257235077) (lf 16644751446) (lf 117108257235077) (lf 117108257235077)) (lf 12953559213) (lf 17114587343) (lf 3522841)) (node (lf 1297089473536073744) (lf 1035941177349128326) (lf 1958123) (lf 3473749)) (node (lf 1433763) (lf 7584096337) (lf 679987) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 6107619411) (lf 16577781975)) (node (node (lf 13892722831) (lf 139650057355316) (lf 13892722831) (lf 13892722831)) (lf 1466535) (lf 16846119067) (lf 141304224751841)) (node (node (lf 1237127) (lf 16912449643) (lf 1237127) (lf 1237127)) (lf 17114325167) (lf 1892579) (lf 3244331)) (node (lf 1466531) (lf 1925327) (lf 62129856897071) (lf 3539297))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 35737416622121) (lf 119311307530437) (lf 16980598971)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 16711590057) (lf 2072781) (lf 3187075)) (node (lf 155035032051730) (lf 581699) (lf 128108608413863) (lf 3350935)) (node (lf 56628003282983) (lf 1695823) (lf 140203773255855) (lf 3342703))) (node (node (node (lf 13355835527) (lf 2031651) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 122609976533143) (lf 1153060609606910140)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 68723839311931) (lf 123710025162959) (lf 3244303)) (node (lf 855771900466610318) (lf 5839118407) (lf 15638257833) (lf 3539273)) (node (lf 10920940888539839889416) (lf 13893165199) (lf 141303419347121) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 131952670539816) (lf 92918464454791) (lf 92918464454791)) (lf 1532083) (lf 1117015867454570708) (lf 9445881521099734106302)) (node (node (lf 117110136283269) (lf 15033262176) (lf 117110136283269) (lf 117110136283269)) (lf 16980091061) (lf 193520556818512) (lf 3277089)) (node (lf 1843361) (lf 5436399625) (lf 68727060930637) (lf 3408215)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 2023635) (lf 98965710602256)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 14295916691) (lf 17249018089)) (node (node (lf 927837190414786694) (lf 117660629778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 1107989973884518550) (lf 16980336853) (lf 141304224555201)) (node (node (lf 1253401) (lf 16644964464) (lf 1253401) (lf 1253401)) (lf 35738356260913) (lf 127558517031076) (lf 3375413)) (node (lf 24741763391493) (lf 5436448837) (lf 69826438291503) (lf 3408231))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 62125695672361) (lf 119311307415701) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 16711491737) (lf 69825498701915) (lf 3252619)) (node (lf 12550627475) (lf 1630403) (lf 9076870068535266394278) (lf 3473729)) (node (lf 127005338443943) (lf 6375989319) (lf 1974385) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030800529) (lf 9076770979996205891734) (lf 1720444884832075870)) (node (node (lf 10268876947) (lf 16644735060) (lf 10268876947) (lf 10268876947)) (lf 68723839311917) (lf 15101321423) (lf 3277077)) (node (lf 999903581619536014) (lf 6912794631) (lf 16175145129) (lf 3260747)) (node (lf 97318121824393) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 3506557))) (node (node (node (lf 92919001325701) (lf 105565196386356) (lf 92919001325701) (lf 92919001325701)) (lf 33538661834773) (lf 1117015867454554264) (lf 9408965512754617893054)) (node (node (lf 1252013892092182534) (lf 138553498501216) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 69823350956079) (lf 1585320401457250336) (lf 3326245)) (node (lf 15101075617) (lf 1477224662940811272) (lf 16980517101) (lf 3539287)) (node (lf 3020201997) (lf 132506252353741) (lf 2056371) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 1008921229322190992) (lf 17114800375)) (node (node (lf 13758505101) (lf 123157382692916) (lf 13758505101) (lf 13758505101)) (lf 1387137825643986964) (lf 1827035) (lf 141304358969585)) (node (node (lf 14429659287) (lf 16644882534) (lf 14429659287) (lf 14429659287)) (lf 17114341567) (lf 17248821465) (lf 3408169)) (node (lf 15101075617) (lf 745551) (lf 16980484301) (lf 3342687))) (node (node (node (lf 9463472261) (lf 16644243480) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 1744981) (lf 8523849851)) (node (node (lf 114909770817679) (lf 131954281152576) (lf 114909770817679) (lf 114909770817679)) (lf 1581225) (lf 1843413) (lf 9482770506747171700960)) (node (node (lf 1261025489527685128) (lf 139654889193596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1441187619047604256) (lf 61029808136231) (lf 3522869)) (node (lf 12148088997) (lf 15906513101) (lf 132507192058031) (lf 3178861))) (node (node (node (lf 79187223900077411688054791) (lf 15033720928) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446929) (lf 1540282755446358038) (lf 208915598884924)) (node (node (lf 7748434236364146507923) (lf 2031811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 69825364418639) (lf 3416479)) (node (lf 12684845197) (lf 5704818693) (lf 1908841) (lf 3227973)) (node (lf 15503515783) (lf 100949364644900102929432590) (lf 111225344864161882050265136) (lf 3391859))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 8855301943827363070096) (lf 119311441764505) (lf 141304358985951)) (node (node (lf 10268876933) (lf 14362173526) (lf 10268876933) (lf 10268876933)) (lf 12685107381) (lf 140202699579599) (lf 3424537)) (node (lf 53330676293657) (lf 127007486173319) (lf 876643) (lf 3375445)) (node (lf 1433773) (lf 6510223437) (lf 1007667) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 5839167571) (lf 17114783975)) (node (node (lf 9731956871) (lf 131953475846196) (lf 9731956871) (lf 9731956871)) (lf 12148056213) (lf 16846151899) (lf 141304358904001)) (node (node (lf 1237139) (lf 16108052592) (lf 1237139) (lf 1237139)) (lf 17114325179) (lf 9445746397715736690848) (lf 3522857)) (node (lf 811043) (lf 1794253) (lf 1957999) (lf 3473761))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 1531270608053633044) (lf 8523833403)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2039977) (lf 16980287693) (lf 9482770504547611443392)) (node (lf 14563942553) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3277119)) (node (lf 12148056197) (lf 13758931085) (lf 140203773452495) (lf 3211631))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 119311441748167) (lf 139105067180221)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3547567)) (node (lf 1548429) (lf 14295801989) (lf 7584161833) (lf 3424585)) (node (lf 57727649128457) (lf 14027448463) (lf 141303419363565) (lf 3187075))) (node (node (node (lf 2751602697) (lf 126455112319016) (lf 2751602697) (lf 2751602697)) (lf 1482931) (lf 136904298930389) (lf 140204578824415)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 16980123837) (lf 9371954918371161194702) (lf 3195163)) (node (lf 1319065) (lf 1035945575395639430) (lf 1925347) (lf 3490133)) (node (lf 1532079) (lf 6510223377) (lf 1666398938913718322) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 5839151123) (lf 2023655)) (node (node (lf 11745222791) (lf 12885450816) (lf 11745222791) (lf 11745222791)) (lf 1564839) (lf 15101288661) (lf 141304224751809)) (node (node (lf 14429642887) (lf 16913358972) (lf 14429642887) (lf 14429642887)) (lf 2089151) (lf 15906709669) (lf 3260715)) (node (lf 1859747) (lf 1794243) (lf 69826572574799) (lf 3162467))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 14295916741) (lf 17114816731)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 16711590041) (lf 1135030266031145164) (lf 3195139)) (node (lf 1269907) (lf 680003) (lf 127008828350631) (lf 3375425)) (node (lf 56627600613383) (lf 5436465223) (lf 8855513644349823500462) (lf 3375473))) (node (node (node (lf 11208417415) (lf 2031779) (lf 11208417415) (lf 11208417415)) (lf 132504104607917) (lf 9076798002144061571270) (lf 2089087)) (node (node (lf 46732801122309) (lf 14227955796) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860085) (lf 140202833862871) (lf 3457297)) (node (lf 999887088542466190) (lf 6912860231) (lf 136905372803303) (lf 3162443)) (node (lf 10920940892388331929608) (lf 16040845519) (lf 9445818464107210014928) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 16644374568) (lf 92919001325703) (lf 92919001325703)) (lf 1466515) (lf 1008925627905638552) (lf 9445881521099733975230)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 16980091053) (lf 1585320401457250336) (lf 3178789)) (node (lf 10805780625) (lf 7047094341) (lf 68727060930605) (lf 3424599)) (node (lf 4094042157) (lf 132506252353743) (lf 2023603) (lf 105562780467216)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 14698602707) (lf 17249018073)) (node (node (lf 44533509398537) (lf 123158187999296) (lf 44533509398537) (lf 44533509398537)) (lf 1581237) (lf 1794261) (lf 141303956250849)) (node (node (lf 18143619768341) (lf 138554572243056) (lf 18143619768341) (lf 18143619768341)) (lf 35738356260897) (lf 129757540286628) (lf 3391797)) (node (lf 29139809902597) (lf 7315529805) (lf 110620845065368920025317422) (lf 3424615))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 972894631594852500) (lf 2072701)) (node (node (lf 10403111059) (lf 1597547) (lf 10403111059) (lf 10403111059)) (lf 1116998272785121432) (lf 53332690001999) (lf 3260675)) (node (lf 10805797013) (lf 1728707) (lf 8781695141208057757862) (lf 3506497)) (node (lf 11342766215) (lf 7449731143) (lf 62129856946257) (lf 3482023))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 9076798002144061472918) (lf 1720444884832075838)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 68723570810925) (lf 17114603743) (lf 3211543)) (node (lf 999903581216882830) (lf 56630687948871) (lf 16712016041) (lf 3293515)) (node (lf 11879653541) (lf 1712209) (lf 9445818464106941382832) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 29140480991253) (lf 1794139) (lf 141304359002361)) (node (node (lf 1252047976952643590) (lf 139653010145376) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1432179870104240174) (lf 193520556703776) (lf 3227943)) (node (lf 10805780625) (lf 1477237857080344584) (lf 16175177933) (lf 3359067)) (node (lf 7315234853) (lf 123709085556881) (lf 1859795) (lf 123154966773776))))) (node (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 1080987069898670224) (lf 16712130791)) (node (node (lf 13758734477) (lf 126455917625396) (lf 13758734477) (lf 13758734477)) (lf 11363464594523139899412) (lf 1794259) (lf 141304358969569)) (node (node (lf 10268893319) (lf 138553901154406) (lf 10268893319) (lf 10268893319)) (lf 12953575599) (lf 15101272225) (lf 3424553)) (node (lf 303139) (lf 12175328519692063703106) (lf 16980484269) (lf 3375457))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 186922681647172) (lf 8389615707)) (node (node (lf 6493974569610265067656) (lf 16644571200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1581209) (lf 16980385997) (lf 9482770506747171700928)) (node (lf 1261025489527668744) (lf 1441187618913386528) (lf 13208364209916567371846) (lf 3178813)) (node (lf 11342749829) (lf 14027432077) (lf 140203907735759) (lf 3309933))) (node (node (node (lf 9597689991) (lf 15435874339) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 16845889723) (lf 12913153249393756520526) (lf 3449251)) (node (lf 1269901) (lf 11953868503918561476612) (lf 7584161895) (lf 3342661)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 13577312605488510795824) (lf 3506547))) (node (node (node (lf 1677795333) (lf 116559507521576) (lf 1677795333) (lf 1677795333)) (lf 1466419) (lf 136904298930391) (lf 141304358953199)) (node (node (lf 12147957909) (lf 15772336214) (lf 12147957909) (lf 12147957909)) (lf 139100906021045) (lf 14967038159) (lf 3473689)) (node (lf 53330676293649) (lf 127008023044231) (lf 1007723) (lf 3391829)) (node (lf 1532077) (lf 7583965261) (lf 811091) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 6107603027) (lf 17114783959)) (node (node (lf 96216999387271) (lf 16644472884) (lf 96216999387271) (lf 96216999387271)) (lf 846776247694688404) (lf 14967070875) (lf 141304358772929)) (node (node (lf 14429642899) (lf 2031723) (lf 14429642899) (lf 14429642899)) (lf 17114325179) (lf 1859683) (lf 3162411)) (node (lf 1351843) (lf 1695939) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 8781505959783715618958) (lf 186922681532436) (lf 17114833147)) (node (node (lf 7674638256168252850312) (lf 14228676692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2039961) (lf 1745101) (lf 9482761497348356702400)) (node (lf 14563877001) (lf 1597507) (lf 131407277777095) (lf 3309887)) (node (lf 6641602578041397330052) (lf 1941709) (lf 140203773452463) (lf 3244399))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 97318390276241) (lf 122610110881991) (lf 17249050861)) (node (node (lf 29138736029701) (lf 117661971955796) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 140202833862875) (lf 3358983)) (node (lf 846764701211852940) (lf 954875284410613892) (lf 16175145191) (lf 3457353)) (node (lf 10920688686960707141640) (lf 14966972615) (lf 132507192107185) (lf 3219847))) (node (node (node (lf 2751668233) (lf 11275165736) (lf 2751668233) (lf 2751668233)) (lf 12550840499) (lf 136903762026649) (lf 140204578824383)) (node (node (lf 14295408773) (lf 139652339056726) (lf 14295408773) (lf 14295408773)) (lf 12685058221) (lf 1843297) (lf 3293467)) (node (lf 1319057) (lf 5436399685) (lf 2056427) (lf 3539285)) (node (lf 1053944579064430754) (lf 7583965201) (lf 2056439) (lf 10939924496)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 14430150867) (lf 2023639)) (node (node (lf 13892706439) (lf 13087801408) (lf 13892706439) (lf 13892706439)) (lf 1564823) (lf 16980386011) (lf 141304224686305)) (node (node (lf 1761431) (lf 17046683755) (lf 1761431) (lf 1761431)) (lf 17114325167) (lf 129757943185604) (lf 3309867)) (node (lf 1351717) (lf 1053962173398220994) (lf 69826572574767) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446959) (lf 117112149942421) (lf 17114816699)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 16711688361) (lf 1826911) (lf 3219847)) (node (lf 1532059) (lf 811075) (lf 131407143297191) (lf 3408193)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 9372026984762365821102) (lf 3408241))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 8191327264458147414166) (lf 69827243532351)) (node (node (lf 10182836929063844724740) (lf 15772319828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35738221977645) (lf 15101321431) (lf 3522833)) (node (lf 999903581619568790) (lf 6912925767) (lf 136904835915945) (lf 3195211)) (node (lf 10920940892388331913224) (lf 14966972559) (lf 9445818464107210014896) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 1482805) (lf 1117012018962530456) (lf 9445881521099197104318)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 193520556818464) (lf 3227941)) (node (lf 12953329809) (lf 5436383241) (lf 13429734148749316948012) (lf 3473751)) (node (lf 7315267629) (lf 123709085573265) (lf 2056419) (lf 13087408144)))) (node (node (node (node (lf 2483200005) (lf 10201423896) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 14430134419) (lf 16712016089)) (node (node (lf 82208726765350394861289480) (lf 126456722931776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482921) (lf 2072795) (lf 141303956250817)) (node (node (lf 13745439023113) (lf 139654083887216) (lf 13745439023113) (lf 13745439023113)) (lf 35738356162593) (lf 129757942939812) (lf 3424565)) (node (lf 10773096719422698307588) (lf 7315497029) (lf 110621361574202983892762670) (lf 3457383))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 1761367) (lf 68727732019261)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 69825498701911) (lf 3293443)) (node (lf 12684894363) (lf 1859779) (lf 9076843046387410583718) (lf 3522881)) (node (lf 15503532199) (lf 5302181903) (lf 62129856946225) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 98967321215016) (lf 22541666164743) (lf 22541666164743)) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 1720444884831944766)) (node (node (lf 12147925139) (lf 139652204838996) (lf 12147925139) (lf 12147925139)) (lf 11658630518499585720364) (lf 140202699612375) (lf 3277079)) (node (lf 1318945) (lf 56630687883271) (lf 1117024664621465768) (lf 3342667)) (node (lf 385069) (lf 6510223439) (lf 9445818463007429755056) (lf 3359103))) (node (node (node (lf 756688309476966532) (lf 13087703092) (lf 756688309476966532) (lf 756688309476966532)) (lf 33538661720085) (lf 6376087635) (lf 141304359002353)) (node (node (lf 10268893331) (lf 15435915366) (lf 10268893331) (lf 10268893331)) (lf 1432213954964701230) (lf 15101321433) (lf 3309863)) (node (lf 15100813465) (lf 1477237857751449608) (lf 16175177901) (lf 3391835)) (node (lf 7315365933) (lf 132505178579089) (lf 1859763) (lf 126453501706256))))) (node (node (node (node (node (lf 1335429) (lf 10200834072) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 1080987069898653840) (lf 16712130775)) (node (node (lf 1171471) (lf 12080472116) (lf 1171471) (lf 1171471)) (lf 1387141674136010772) (lf 2056411) (lf 141304358969537)) (node (node (lf 118207768879239) (lf 139653412798566) (lf 118207768879239) (lf 118207768879239)) (lf 17114341567) (lf 17248821457) (lf 3457321)) (node (lf 319523) (lf 1695949) (lf 15906480301) (lf 3408225))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 186922681647124) (lf 8389615675)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2040001) (lf 1843405) (lf 9482770506747171569856)) (node (lf 14563877015) (lf 17248559293) (lf 13208364209916567371814) (lf 3326269)) (node (lf 12148121765) (lf 1679557) (lf 140203907735727) (lf 3342701))) (node (node (node (lf 10134560903) (lf 15436374118) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 1540282755446259734) (lf 141304224768237)) (node (node (lf 29138736029715) (lf 16913031292) (lf 29138736029715) (lf 29138736029715)) (lf 12550824091) (lf 12913288357932669026382) (lf 3482023)) (node (lf 1548443) (lf 14295867589) (lf 62129454243881) (lf 3375433)) (node (lf 1384489) (lf 14966989007) (lf 13577312605488242360368) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 3959857203) (lf 123709622509721) (lf 141304358887647)) (node (node (lf 14295441557) (lf 131955757547606) (lf 14295441557) (lf 14295441557)) (lf 16980091067) (lf 17114587351) (lf 3490073)) (node (lf 1297071879269580816) (lf 963883583311200390) (lf 1941739) (lf 3424597)) (node (lf 1925293) (lf 62128917192781) (lf 811059) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 5704933395) (lf 2089207)) (node (node (lf 11745239183) (lf 138550545711156) (lf 11745239183) (lf 11745239183)) (lf 1564851) (lf 14698569883) (lf 141304224751857)) (node (node (lf 14429642899) (lf 2031851) (lf 14429642899) (lf 14429642899)) (lf 1564847) (lf 13060772241828601151522) (lf 3195179)) (node (lf 1368227) (lf 1794255) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 14564368595) (lf 16980599003)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148088985) (lf 2072789) (lf 3162371)) (node (lf 7969714099905612644488) (lf 565315) (lf 131407277777063) (lf 3326271)) (node (lf 1368103) (lf 15906480269) (lf 131407143362735) (lf 3285391))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 132503030833321) (lf 119311441649815) (lf 16980484285)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 35738222026805) (lf 15101321435) (lf 3383707)) (node (lf 14966595727) (lf 1630279) (lf 16712016103) (lf 3490121)) (node (lf 10920940892388331929636) (lf 16040714439) (lf 141303419363537) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 15771959336) (lf 84122371432583) (lf 84122371432583)) (lf 12148170899) (lf 136904298930329) (lf 9445881521099734106334)) (node (node (lf 14295670933) (lf 126458870415456) (lf 14295670933) (lf 14295670933)) (lf 139100905971885) (lf 53332689952801) (lf 3211553)) (node (lf 1581217) (lf 4765294601) (lf 1941613) (lf 3359063)) (node (lf 1417261) (lf 62128917192721) (lf 2023651) (lf 92368640737296)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 14698586323) (lf 16712130793)) (node (node (lf 13892968591) (lf 116561118134336) (lf 13892968591) (lf 13892968591)) (lf 1368215) (lf 1843419) (lf 141304224686273)) (node (node (lf 14429642887) (lf 17047576702) (lf 14429642887) (lf 14429642887)) (lf 1581121) (lf 129757943185572) (lf 3326251)) (node (lf 29140078370853) (lf 1679437) (lf 69826438291535) (lf 3359079))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 14564368581) (lf 16846119099)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 16711688345) (lf 53332690034775) (lf 3227907)) (node (lf 1794203) (lf 1614019) (lf 9076870068535266394310) (lf 3440961)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 9372022478413690945710) (lf 3441009))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 9076798002144061571222) (lf 69826438225983)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 68723839311925) (lf 140202833862863) (lf 3178773)) (node (lf 999903581619568782) (lf 5839052807) (lf 16712081641) (lf 3244363)) (node (lf 11342766245) (lf 16040714383) (lf 8892402629997261095088) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 33538661834789) (lf 1117015867454570648) (lf 9445881518900173848766)) (node (node (lf 47830433718279) (lf 16644833376) (lf 47830433718279) (lf 47830433718279)) (lf 69823350956091) (lf 1585320401457250336) (lf 3309861)) (node (lf 15100813457) (lf 1477237857751449668) (lf 13429788191944845393964) (lf 3490135)) (node (lf 4094009381) (lf 132505178595473) (lf 2056403) (lf 116557896908816)))) (node (node (node (node (lf 4630683653) (lf 15771828248) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 14698569875) (lf 1153058410315186392)) (node (node (lf 82209907429036952849072136) (lf 12885778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482905) (lf 15101239501) (lf 141303956119745)) (node (node (lf 1261025489527685140) (lf 16913465468) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1441187619047702576) (lf 1892455) (lf 3473717)) (node (lf 10773132750418740527108) (lf 14027432133) (lf 140203907735783) (lf 3506535))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 52232641372183) (lf 208915598884972)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 4228358203) (lf 69825498701903) (lf 3326211)) (node (lf 1319067) (lf 1613893) (lf 9076870068535266164902) (lf 3547567)) (node (lf 11745419399) (lf 7449862223) (lf 13577312605488510992464) (lf 3539313))) (node (node (node (lf 1677795335) (lf 105564391079976) (lf 1677795335) (lf 1677795335)) (lf 8855301943827497320616) (lf 123709622509781) (lf 1720444884026638398)) (node (node (lf 14295408787) (lf 123159664394326) (lf 14295408787) (lf 14295408787)) (lf 11658900736126696767532) (lf 14967070935) (lf 3375385)) (node (lf 35736342700049) (lf 127008023109831) (lf 893035) (lf 3359055)) (node (lf 483373) (lf 7583965263) (lf 1007715) (lf 3383707))) (node (node (node (lf 9731940485) (lf 116560312827956) (lf 9731940485) (lf 9731940485)) (lf 1387141674136125476) (lf 8255168603) (lf 141304359002337)) (node (node (lf 10268893319) (lf 15772467302) (lf 10268893319) (lf 10268893319)) (lf 12953575611) (lf 17248821471) (lf 3326247)) (node (lf 12953329809) (lf 1477237857751433224) (lf 139104396091597) (lf 3211615)) (node (lf 11879686309) (lf 132506252353681) (lf 1728691) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1102492c3550881 0x1e22493c35b0976 0x24ae37189298f92 0x188c32e492d89ea) (w 0x24c62058442925f 0x24ce10182050299 0x24d631f85e10849 0x111a49bc5e10cb9)) (q (w 0x48c36f86cf0ede 0x24ee06882809273 0x24f630684e308a5 0x1d1c49fc7df0edd) (w 0x15241bd84471283 0x1f4c3e8494386aa 0x18fc4a3c787128b 0x24a5c4f51293))) (q (q (w 0x14e24a6c05d00c6 0x196a2f9c5f30bfa 0x17dc337494f8b1a 0x24fc36f49518be2) (w 0xe524aac44312a7 0x109a4abc4d9099e 0x183422b49598816 0xda24aec10312b7)) (q (w 0x257e22a84570c22 0x1f3c4b0c7df0fb9 0x4cc06e814c92c7 0x3f407f801492cb) (w 0x11542f8845a92cf 0x116e4a287b488ab 0x223a2f8c5bf0c7e 0x226a4b4c88b0af2)))) (q (q (q (w 0x7b24b5c6930d22 0x1d8a4b6c2ff060a 0x25c63b7896f8fbe 0x25ce47b81791149) (w 0x229a4bac7d30e69 0x22a24bbc6870cf6 0x25de4bb89230d26 0x1e124bcc7cd0ea9)) (q (w 0x25f63ee897b8fbe 0x1f042f5497f89f2 0xacc43947c18d9e 0x19ec30f42af855e) (w 0x26063e4871c8567 0x139c4c1c3070ce5 0x248434088a4930b 0x1dd24c3c977123e))) (q (q (w 0x1d924c4c79d0f76 0x26363c3898b8fa6 0x11044bdc97b0edd 0x26463c7878c931f) (w 0x265627c89938e76 0x1d9a4cbc9750e35 0x135422b49998f92 0x26762f086589337)) (q (w 0x1f2c392499f8882 0x217415c888c9343 0x18b432842af855e 0x26963ef87329347) (w 0x1f3a4d3c7cd0dd5 0x1b6c07c49a98fbe 0x1b6e0b5815081f3 0x229a4d5c16b02a5))))) (q (q (q (q (w 0x163431188a30d1e 0x1eca4d6c65f0cba 0x26c63cb89af8fbe 0xe1438a87810eb5) (w 0xf044cf49b383c2 0x1b0438b43bd877a 0xbd419143c183c2 0x2576273895c8e2f)) (q (w 0x21fa4cfc16b025d 0xe524dac0e501ce 0xc8a4dbc49b095a 0x1c6a4dcc4f91326) (w 0x230c00a49bb8fa6 0x1e3c39048c390a6 0x10a414189bd8ed6 0x27064c684fa937f))) (q (q (w 0x1f72185c30b03d9 0x270e19189a5934a 0x1daa4e0c9c10859 0x17fc22c49c58f1e) (w 0x272626a8454938f 0x19724e5c7df0f2d 0x15e42e949cd8c52 0x274624e8394939f)) (q (w 0x7824e9c5e90851 0x26bc3ee47158e2a 0x275609b8152935f 0x253a4ebc31302b1) (w 0x24dc22149d9934a 0x20fc458896693b7 0xd2c00a49678206 0x277e4c087d493bb)))) (q (q (q (w 0x277c32149e18502 0x145a4f1c28713bf 0x10ea4f2c1950ade 0xe8c28a49e78696) (w 0x20324f4c401073e 0x20524f5c2ad0542 0x27942e449ed855a 0x1a1c46e49e5839e)) (q (w 0x25d43e849ef912e 0x1c0a4f8c32112eb 0x1cda4f9c71b0fa6 0xc944fac7050f92) (w 0x123624684ea93ef 0x27e60ac8151079a 0x9fa4fdc6370c01 0x17a414049fd93be))) (q (q (w 0x2806149815a93ff 0xfa411f854b13c9 0x18e4164815a9407 0x1ed450188210d06) (w 0x190c3e886c30e06 0xa4c407880b05ae 0x209414b82a70556 0xe3c1e883cd095e)) (q (w 0x6bc19c8621136e 0x181430f881f0a66 0x190a501c80d0a62 0x28163b786cf0f9e) (w 0x12f43118a078882 0xd9c1e68679104e 0x18042048415102e 0xce416b82930522)))))) (q (q (q (q (q (w 0x20344128057069e 0x26de19c89b69413 0xa9c40784af1411 0x280c30285330a6a) (w 0x57405687ea9407 0x282e0de880a9413 0x1dca506c1950a2d 0x28463f18a0f8f92)) (q (w 0x9d44f54a138882 0x5b40ac4a039406 0x174c100825d142b 0x286618b8a178bb6) (w 0x1b1c38287b913c9 0x286e39b87390d8a 0x1e2450ec7c90e95 0x13e4510c37d143f))) (q (q (w 0x1fac0b2806b1447 0x20841f4854b142a 0x704149880b1432 0x286625e82970556) (w 0x209c512c2930ced 0x19ba50cc6051432 0x1ac5044a278c5a 0x1e141be84f900b6)) (q (w 0xa9c4074a098e8e 0x286630d8a191453 0x1ada515c06b0fd5 0x43888a2d8f8e) (w 0x28c619f8514945f 0x81c2c44a338ade 0x7b251ac5150a32 0x1f243824a3785de)))) (q (q (q (w 0x28da51dc7b71473 0x28b43ab4a3785ca 0x166a516c3850002 0x188c497865905f2) (w 0x28fe2b78640947b 0x13c2520c2c90c71 0x17e433c49499292 0x1b0c3e886429487)) (q (w 0x291e4a38642948b 0xd2c51a4a4989f6 0xf141e68a189497 0x118440b836707a2) (w 0x15c1a783391406 0x1102501c5350a62 0x15bc28a4a19897a 0x1094519863e949b))) (q (q (w 0x1dbc36787630f9e 0x102c25e86230882 0x1fac0b284fa949f 0x80436180a90f0e) (w 0x109428b87650b12 0xd3401680290066 0x205440f8a35067e 0x1d943e9874894a3)) (q (w 0x20841f48a5094a7 0x209c3438683101e 0x102c19c8825149e 0x982527c34f102a) (w 0x1b3c2a58a09142a 0x704149876f1016 0xfa422082970556 0x1a3c4138821097a))))) (q (q (q (q (w 0xf1452786930cf6 0x102c1b3838707a2 0x15c1a78339087a 0x280c40a85330a62) (w 0x207c19c89d09413 0x2856504881706be 0x8fc1bb8a330b91 0x160c28a4a338a96)) (q (w 0x1c244f24a4f867e 0x1d3c36286c90f6e 0x152c11f83770e96 0x29462c1851693cb) (w 0xd3c4f2880b03ae 0x293c2998531035e 0x203c2998531142a 0x1a3c41083e90d26))) (q (q (w 0xb9c17981ec93cb 0x274625889d0942b 0x1afa527c97d0cb9 0x9bc06146bf8d82) (w 0x45430d895e8d83 0x27aa52ac4250812 0x9c43004a5785ae 0x7b420d863714b3)) (q (w 0x14542bd857d072a 0x295252dc81f067e 0x190c3ea86c50ece 0x188c34e880f14ae) (w 0xce452d8683104e 0x14c402b818f0c0a 0x205440b835f0a66 0x27944128a091406)))) (q (q (q (w 0x26442784a098382 0x1aa252dc7e714ab 0x297e2768a5d854e 0x29863a487b51465) (w 0x17842b78a310849 0x1d943e886430c8a 0x203c52b8a610d86 0x20841f48a5f0d0e)) (q (w 0x14cc298834f1412 0x202c5018815104a 0x1f3a4f2c9e5037a 0x1e3c3bb4a09927e) (w 0x190c18d892e9463 0x1e143e787e309ea 0x1dbc3b986cf0d8a 0x297e311840b0882))) (q (q (w 0x1f3c52bca570c85 0x2ce059813094c3 0xe142068481084e 0x1b1437587550ece) (w 0x190c3d587d50d6a 0x13d41ee831b147a 0x24bc17b862309e2 0x1b0c3e88a568d6b)) (q (w 0xe541cb86b50f0e 0x204440e881f09be 0x1dec3ee8623096a 0x297c40b8a610d9e) (w 0x203c41388250c46 0x16e434e86830d1e 0x205428f834f0672 0x27941e684b51406))))))) (q (q (q (q (q (q (w 0x209c311863e8d6b 0x203c19f8687149a 0x202c2a58a3306ee 0x14c41a78825037a) (w 0x1e1c36187d10a66 0x1ee43c486c50e96 0xfa4278878b0d8e 0x279425a86b51042)) (q (w 0x203c5198a0a8dd7 0x1d2c3dc86eb0d26 0x1e243c586c50d8e 0x14c41a783e909e2) (w 0x20844f284b50a66 0x65428c46b58d6a 0x1802375c27f0d8f 0x11cc30f49e58c5e))) (q (q (w 0x14c427686051417 0x280c21e86b51467 0x295e19f8518947b 0x2092530c5830729) (w 0x298e40f82d713a2 0x13e2532c6230c85 0x286c1924a6787d2 0x286e11f83e90a96)) (q (w 0x18fc534c94709f5 0x15bc1ca862f104a 0x176c2ea83db0746 0x2092535c621103e) (w 0x80432081ed0c62 0x13ec1ed85d30ade 0x1b0c36487d10f1a 0x8bc19287350e76)))) (q (q (q (w 0x6bc50d882114d6 0x6f4405881f0a6a 0x704153880f14c6 0xce40c7835f13d6) (w 0x112c14886010c42 0x14c430286b50c3e 0x286e2998a3d102e 0x5544e881371481)) (q (w 0xa443008a1b02ba 0x112c227844d0526 0x14c430283390c3e 0xd7c35a881f0a66) (w 0x289250dca3d102e 0x205c51ec61f089a 0x281c40b4a638816 0x19c425a844d0c42))) (q (q (w 0xd3c16b82930cee 0x298c15389eb101e 0x14d450188151436 0x1ad429886050c3e) (w 0x13d44c983209407 0x18b41498670940f 0x298c501882494c7 0x14d430286b51436)) (q (w 0x263e4c784f48d6b 0x18fa501c33906cd 0x109c3b386c50faa 0x298e1f484fa9437) (w 0x2562535c43d08e5 0x291c27a4a6d81a2 0x176c10085d294df 0x29ce4bd84f494e3))))) (q (q (q (q (w 0x289253ac4610c3d 0xce451e8367079a 0x29343204a2580ae 0x28f639a86c30fa2) (w 0x181429885351449 0x29361e68366944b 0x190231ac63503d9 0x29de16b832512ea)) (q (w 0xa8444c888102c6 0x174c117856f054e 0x27dc0e94a798bb6 0x152c0b1823f05ae) (w 0x219c44c888100da 0x239c0de82a70542 0xf1431181af14f2 0x15c19c88ed06ce))) (q (q (w 0x27e24fbc5310a6a 0x15cc3204a7982ba 0xb241e8815a94f7 0x110420486010c72) (w 0xf343c286cf0ede 0xd9c27c838f0722 0xd3c19c816307d2 0x13e253ec4bd0c76)) (q (w 0x1d2c362878914f2 0x152c1b3837d07a2 0x29f442f83e900da 0x12f4276834f0672) (w 0x29e62768a7894fb 0x29c40f6813502b5 0xd9c1e883c5079a 0x29fe19c88a11146)))) (q (q (q (w 0x4d43ff8a7103d9 0x1e1427c83eb02da 0x290652086009503 0x1b3c3b784410812) (w 0xf141e6815b1502 0xce41b3838f0722 0x13b44fc863b069e 0x29fc0b1836707a2)) (q (w 0xa4c14b829114fa 0x63c19c84bd0382 0x27dc153853300ae 0x27de29885350c0a) (w 0x29c410f813503d9 0x29f648b818f0bb6 0x1c2453fc78f0e9d 0xfa40e9837d1507))) (q (q (w 0x2802542c23f0a96 0x2a1448e8a7d052e 0xf441e283cd00da 0x27dc43b88a906ce) (w 0x6bc1a78339054e 0x6f4298853500ae 0x12440b6815493ef 0x17541d183950806)) (q (w 0x280646a84ed0bb6 0x1b0c38d8a0d04fd 0x29dc192856f0e6a 0x121c1ca4a7d85ae) (w 0x8bc2ed85d50746 0x2a1e0b188d514fa 0x494374c6cb0dd1 0x49413d81cc9513)))))) (q (q (q (q (q (w 0x1cdc36286e30e0a 0x2a1c500822f064a 0xa84300887f05ae 0x2a1446b82930522) (w 0x18141a7833902c6 0x14cc29a8531035e 0x6f4432806d0c46 0x2806153889684f7)) (q (w 0x113422788dd04f6 0x27dc1af8a750896 0x1ad429886050c3e 0xfbc27c427b944a) (w 0x2a1e4cc87d493ef 0x15bc19f863f085a 0x109a545c5170a32 0x1f543b586430bc2))) (q (q (w 0x1c7439086c50d92 0x1ae435b80008ed7 0x2a3e0ca8a8a951b 0x1dac14082870bc6) (w 0x1d9c2134a9185ae 0xa043ea85e90d8a 0xde23b3c76b0c86 0x492549c42d14a6)) (q (w 0x1b0c0ae8a958dc2 0x2a6615388a8952f 0x289429985311522 0x2a6e13d86b501a2) (w 0x2a762b781950a39 0x102c21389711431 0x9ec2118a32953f 0x2a8615388a29467)))) (q (q (q (w 0x344311876705ae 0xe5431b81ec9547 0x176c2ea83a30afa 0xe541d685148747) (w 0x7b40d686370066 0x228430083a303fe 0xe8e0c782a70522 0xe8a552c17f0655)) (q (w 0x187c545844b0382 0x14d429886050672 0xb5c13a835f0a66 0x34454d86230ece) (w 0x28cc13d86b5037a 0xa0c2f484268747 0x742519c71b0eca 0x1c0c03681af0a96))) (q (q (w 0xe8c5518a330d86 0x9ec35a80d11536 0x2a8e49681248747 0x14cc2988a8f0745) (w 0x188c13d86b501a2 0xa9c42f43a39536 0x188c1d1876705ae 0x9ec0de80d11536)) (q (w 0x124406143a38d6a 0xe2c0f28638951f 0xd343008889035a 0x145401982910542) (w 0x188c31f856f0a2e 0x224254dc63b031e 0x1f4454d8aa78542 0x4d40aa4a9b8846))))) (q (q (q (q (w 0x1fc40f6816d1553 0x222c1ed83eb14e2 0x21e40b18a8509f6 0xa9c15082931112) (w 0x6bc0c7806d0382 0x113c54d86c30f0e 0x187c239844b089a 0xe8c1a784ed0846)) (q (w 0x289413d86b5037a 0x181429885350a66 0xa8442e427b8672 0x6f41d1827b089b) (w 0xcc1cf834c84f7 0x27ea1d1c5170bae 0x7b41ca8a9b8836 0x2aae2b3857d0af6))) (q (q (w 0x2aac1d1c3a30a29 0x108c0c781c10522 0x7fc01981ac955b 0x174428b85150542) (w 0x1aa40c78605155a 0x13b4329863b062e 0x34416b8766955b 0x2ac61e087b0955f)) (q (w 0x2ace1ed856f0bad 0x14d429883391559 0x6f413d835f0a66 0x2ad61ce863e955b) (w 0x1d4c35887a30ae9 0x24a43824ab7870a 0x1c2e365870a9253 0xdf20dcc1b903d9)))) (q (q (q (w 0x1b455cc3e90a96 0x1b2e36587229577 0x782391c3e91525 0x8bc1d14a2f945e) (w 0xa440368aab039a 0xa9c354885f0382 0x75c51986c30e06 0x18140688a8b032a)) (q (w 0x194c31d81af031e 0x21e255ec4230c46 0xce455e8abf854e 0x14cc29a853109da) (w 0x2ab41af827b0d6a 0x2af62b7863e955b 0x13ea556c2a11559 0x6545194ac1943e))) (q (q (w 0x1d2419f86c30a32 0x1a7448e8ab90e46 0x1b40688a911152 0x28ca391c8771122) (w 0x2a144454a3381a2 0x295a548c06d10f2 0x28cc2168ac3832a 0x228a519c0d10eca)) (q (w 0x1d240928ab902c6 0x34451986c30dc2 0xa02562c06d1522 0x344563c5e30ed6) (w 0x2174557caaf05ae 0x1a0c5628ac990be 0x6f4391c7230d0e 0x6bc1a78aad0542)))))))) (q (q (q (q (q (q (q (w 0x9ec35a85330a62 0x2b1638881e0955b 0xe12565c06d06f5 0xb8c0f647578eae) (w 0x17843214acd85da 0x1b0c3b287d1084a 0x1ee63dd87b8959f 0x13ec2e48ad18f16)) (q (w 0xfa45608ab895a7 0x2b5e50f837695ab 0x2b6633d86831235 0x2b64491868f1239) (w 0x7b43188a5895b7 0x63c2ed8a71043e 0x2b760368a84843f 0x2b7e38d87d30dc1))) (q (q (w 0x145401983a70699 0xa443004ae18846 0x160c1ca862f15c7 0x112c19c8ae10ace) (w 0x14cc29886050c3e 0x1c2c0e84ae186be 0x1b42a58ab90ea2 0xa0a572c85f1146)) (q (w 0x2b9e38d876513a6 0x4943708ae98d86 0x2bae0368a9101a2 0x34427c8ae90f0d) (w 0x2bac438885d07d2 0x257c25a8515067e 0x14c402b82a1052e 0x75c57281630a66)))) (q (q (q (w 0x1ad41a781af032a 0x1a3c30d833906be 0x14520ebcae10d26 0x75c20e80150066) (w 0x14c402b818f0672 0x106c53041d78a66 0x75c2b386470c02 0x14cc30283390522)) (q (w 0x1f20ebcae106be 0x3441414647804e 0xfa452b837892bf 0x1d363dd874c94af) (w 0x49452b8a618dca 0x2b86040820c94af 0xe52574ca610249 0x294c2144aeb94a2))) (q (q (w 0x2bbe50f84f895db 0x21bc1af833913a1 0x27461a781af15ba 0xa40168401015d) (w 0x1fcc28c8a51069a 0x74c0ae8161045e 0x13b419c80d114ae 0x1c242a585b90846)) (q (w 0x1b455c874f0d92 0x21e2364c34f10be 0x27443648a518542 0xd7c2998531035e) (w 0x1b260de81d70d6a 0x27460368ae91571 0x13ea364c2a70d91 0x2ba60928a579256))))) (q (q (q (q (w 0x145a578c62f15d5 0xcfc2144af38b0a 0xe8410f4af58a32 0x18042b68af0843f) (w 0x14c430283390522 0x2baa578c35f0a66 0x112c30f868f1216 0x181457883390836)) (q (w 0x1b241af85330a62 0x262c37041d783ae 0x2575c4290d93 0x145a357c6b10d5e) (w 0xce457381951556 0x2aac28a46b181a2 0x1b8436186b1067e 0xa4444780d1024a))) (q (q (w 0x1b40c783390542 0x58c0de81c110ea 0xd7c29985310c0a 0xa9c45346b19236) (w 0x2b9a358c6b115cf 0x6f4578c87515ba 0xd3c55681d70d62 0x1c1a0ebc6b5035e)) (q (w 0x1c1e37286b18f76 0x248c33b8add15b5 0xd3c2208a19096a 0x2ab629a81af0c0a) (w 0x1b7c57bc06d0249 0x58c556876f0d9e 0xa9c1498875114e 0x2ab6068840b037a)))) (q (q (q (w 0x223a57cc9530889 0x75c47582a1155a 0x12f452f4aad8d6a 0x2bee079844694bf) (w 0x217231ac56d0c69 0xa844458afd95ba 0xd3c0d78683037a 0x1b2408f4aff954e)) (q (w 0x1b242134b01884e 0x2a9c3438a509607 0x26843d44aff95fe 0xedc2dd859b05ba) (w 0x7f415f855f043a 0x190c31f892f0cb2 0x1e143e787e309e2 0x1dbc3b986cf0d8a))) (q (q (w 0x188c25e8a5f1432 0x102c28f834f15fe 0x6140c4895e85bb 0x6bc1a787228f53) (w 0x2a7c0de85330a62 0xd3c16e827501a2 0x1c8e153889885bb 0x75c13d82dd155e)) (q (w 0xa8444049a18d6a 0x2ab413d82dd1342 0xbea16ec6b503ae 0x34454f49a18e52) (w 0x25dc1508879155b 0x75c31d834f1132 0x2bfe16e86930d6a 0xd3c0de8add10cd)))))) (q (q (q (q (q (w 0x2c1e56e8876960b 0x18ec0d78adb037a 0x13e2584c34f0cf6 0x1e14092842906ea) (w 0x1dbc36786df0ec6 0x102c58484bd1432 0x2c260688163069e 0x1b8a585c1370729)) (q (w 0x2c3e39b8b0d8f92 0x9c41654b11823e 0x2c2458288e69627 0x2bf2582c68f035e) (w 0x6bc1a7888b037a 0x1a3c57f8b050542 0xb7635a81d705ba 0x2bf625e8a731431))) (q (q (w 0x286257fc62d0ce1 0xb745054b058816 0x13b4302842303ae 0x10bc30041d78a62) (w 0x166c17b8ab085bb 0x10be32c865d043a 0x10bc3ee86cf1501 0x188431881ed03de)) (q (w 0x12f40ac815b05ba 0x176c484884d123a 0xec41e883c5079a 0xce423983670722) (w 0x187c29984ed0a3e 0x2bfc1488297087a 0x15c0c781c10526 0x58c30285350a62)))) (q (q (q (w 0x1e1453342dd8d6a 0x33403281248723 0x1adc36280010dc6 0x1c4427c86b90f12) (w 0x20a442e81e107d2 0x15840f681ef15ba 0xbdc17c856d0c62 0x24dc07b86010cb2)) (q (w 0xccc20485e10826 0x1dbc3ee8441088e 0xd3c25e83910d9e 0xa441508533035e) (w 0x1ad40b18605031e 0x6bc1a782dd160e 0x7041498aff0d6a 0x2ae216ec6050a6a))) (q (q (w 0x176c45183e915de 0xd9c1e883c514f2 0x217c454806d097a 0x1ad41a7833905ba) (w 0xa4c57f8297087a 0x181429a853100ae 0x97c0ff8af285bb 0xce41b383c5139e)) (q (w 0x7042998057087a 0x6f416e85350a62 0x18bc10f839485bb 0x112c56e860111ae) (w 0x225c432847306be 0x13b41a7833911aa 0x14cc29a8531035e 0x273c473421f8522))))) (q (q (q (q (w 0x219c50183c515ba 0x6f410f84611132 0x15c0d7834f05ba 0x187c0eb86b50a6a) (w 0x87e15385310c0a 0xd3c0de8add10c9 0x225c34788d7035e 0x1ad40eb821f0d26)) (q (w 0xb763c284f4843f 0x26da10fc4af043d 0xd2c28c439186be 0x282e5878122939f) (w 0x29aa53cc9f50399 0x2b744f74a6b89da 0x9ec35a81af069e 0x27be10f81d711b6))) (q (q (w 0x13b44f7865314b9 0x236c13d81bd10ca 0x27be2dc81d7043e 0x19e252ec23f14ed) (w 0x3340924a818626 0x44a686e315df 0x1ae43c486b70d8a 0x7841db871109f2)) (q (w 0xbe453e8237085e 0x147c497865905ee 0x58c46988ab1072 0x2374311869d112e) (w 0x2aca35bc8d70d06 0xc9427c8641045e 0x1ae639987850f9e 0x17a420980f70d6d)))) (q (q (q (w 0x1dbc3ee8441088e 0x188c25e86b90d9e 0x225c46e816305ae 0x27bc46b869d0d06) (w 0x14c41a781bd10ca 0x21fc35a85330a6a 0x75c46d827b0542 0x2b7450046b7843e)) (q (w 0xce41d146b9869e 0x18141488aaa8747 0x732371c1c1031e 0x1cdc3628705141a) (w 0x1b8c1d1822f064a 0x1a7444b816305ae 0xce403686b911ae 0x14cc29a8531035e))) (q (q (w 0x9ec150887f0d6a 0x23341af821f11b6 0x21921d1c1d70d6e 0x75e0eb83a3037a) (w 0x521d1c0571405 0x1a760ad81331496 0x190a35bc0810155 0x1c6c3e882810bc6)) (q (w 0x25ec27c46b98d86 0x48a388c4470dc7 0x1b455d894d94c2 0x283612a80aa93df) (w 0x56a53ec97b1431 0xa4c4fc8aab827e 0x26dc1e883cd052e 0xa9c45081d709da))))))) (q (q (q (q (q (q (w 0x2ec4ee86c69567 0xf340ab815915ca 0x5744db831307a2 0x6bc0c7834f0672) (w 0x1ad4299853100ae 0x2ee0de88a103ae 0x1a724f7c0f313dd 0xce41c383d1079a)) (q (w 0x27bc14989b71142 0x2acc34188a30176 0x14c402b818f069e 0x75c10f86b50a66) (w 0x6f4153885f1142 0x75c15388a10722 0xd3c2048afc8177 0xa4c148815b1482))) (q (q (w 0x2b6c25e893901e6 0xf3456e806d15b2 0x18141a7838f07a2 0x2ec0b18533035e) (w 0x6f443a89130d6a 0x75c4db821f11d6 0x244c1c8821f1226 0x29ba1c8c1d7043e)) (q (w 0x115c30084b50c42 0x118420a82970522 0x58c0eb85330c0a 0x2ec1c882d70d6a) (w 0x198c24584ea8d3b 0x188432144eb879a 0x17a422287f88cc7 0x654015827f0152)))) (q (q (q (w 0xd2c27d809b0a32 0x16c117810b002a 0x1e1c38e8123064a 0x1b143b786e10e6a) (w 0x1f443ea86cf0d86 0xce407986630f9e 0x26e16b8163069e 0x4fe0ad813f02b1)) (q (w 0xf441e2809b0526 0x63c27684eb0746 0x75c299853100ae 0x1a7405d83910d6a) (w 0x1aa414986788137 0x1baa1d1c31709da 0x1baa275c6c30e36 0x175c2b786410bc6))) (q (q (w 0x1ccc3e78325045e 0x2012361c2d70e32 0xbd411e815902da 0x1cd2362c321064a) (w 0x111407986c509d6 0x145451f85e10bc6 0xb5c39a87d30fa2 0x2b4011801489d7)) (q (w 0x1b140b6810b0156 0xc9411e8805045e 0x63c43b88ed09d6 0x1b0c3ef876f05ae) (w 0x3cc0ac402382c6 0x1fe4036816d0246 0x1b0e25e84f489d7 0x1b163e887d30f0e))))) (q (q (q (q (w 0xf441e6823d09d5 0x1b8435a816306be 0x15bc32087d10fa6 0x1aa4298822f0bae) (w 0xf14276821f062e 0xe4431182d70a6a 0x15bc32086c510ce 0xc9417a822f0bae)) (q (w 0x188c0b182d70642 0x87c18b86a90046 0xf141e8835f09da 0x14cc29a86b5079a) (w 0xd3c19c80570a62 0x8c3118a3d0722 0x15c19c834f0d52 0x13b429a85330a62))) (q (q (w 0xf441e283cd043e 0xb5c35a831706be 0x26c1d140238722 0x14d430280230d06) (w 0x21da011c3cd043e 0x18021c8c867097a 0x27741d1c41904e6 0x18140c780230136)) (q (w 0x75c29980570672 0xb643f3842e8047 0x13d43c68a6f0f1e 0x30a04dc4bd0c46) (w 0x1b1606f84eb8266 0x2b74341809b1121 0x20b4443885d1522 0x58c0118881111e)))) (q (q (q (w 0xd3c28f81af062e 0xec4150821f0d6a 0x8e0de80bb06be 0x246a04dc2ab15e1) (w 0xa4c14b809b142e 0x9ec15581c1054e 0xf341e283d10046 0x14d4298834f035e)) (q (w 0xd9a011c21f0d6a 0x1e4204dc33914ea 0x22244db40bb9512 0xa8419c83670d3a) (w 0x14c40eb80230136 0xa02011c60500ae 0x264c27d41d78bc6 0x8e1568022843f))) (q (q (w 0x1c0213dc075014d 0x5ac0ac469d8fbe 0x166c0c58ab08d6b 0x9e41db821d0bd6) (w 0x157c0fe85bb05a6 0x190c2788659125e 0x1e143f187c50c7e 0x1f7c3e4878f0f9e)) (q (w 0x2a7c3b787730eee 0x9e6311840b160a 0x1802367c41508ad 0x9e2163c2c9058e) (w 0x11445264279897a 0xb6c32042c98672 0x25ec27844518ae6 0xe144bc877e8dd7)))))) (q (q (q (q (q (w 0x9ea264c4c90e37 0x89404c427b80fe 0x1dde09981528e3b 0x17023c6c23d0649) (w 0x187a3e2c659135e 0x2a5c05347d18c0a 0x10a4014802d0eca 0x7323b2c33f069a)) (q (w 0x14640ca828713e6 0x15e449182d70eca 0x29c42e9822f04ba 0x237406888a90bb6) (w 0x28ca3b2c87700da 0x152c0e987030fa6 0x1b43b2891d047e 0x102c1c383c507a2))) (q (q (w 0x11ac476836711ba 0xa9c454861f08ca 0x70443b82a11122 0x289441388fb037a) (w 0xce430281af055a 0x14d4299853100ae 0xf4458543678046 0xce44ab815902aa)) (q (w 0x57414b84a70ecb 0x1cdc18f832505ea 0x152c0e987050f92 0x8fc16b891700da) (w 0x2474454892310ee 0x1a4434f869b035e 0x6f41b3802311f6 0x14641d485168e0b)))) (q (q (q (w 0x25e615688268ff3 0x2a0c1bd47058e0a 0x1c163828aa693bb 0x28d24f7ca3b03a5) (w 0x19ec47985330a62 0x1d3c1bd833f070e 0x1b40e987090f1e 0x152c343889b047e)) (q (w 0xab440c868311ea 0x1a1401181af069e 0xc92299c3670e0a 0x2abc46749f39622) (w 0x19ec47c88f3136e 0xab440c86871136 0x8c1b387050d0a 0xa8444145338a66))) (q (q (w 0xd9c38286850a66 0x105421d45338046 0x14cc0de8868936f 0x8c1b387050d0a) (w 0x14ce543864286cf 0x152c0e987070249 0x1b40e9470580da 0x1492512c54b142f)) (q (w 0x28f62228a338bca 0x55a51fc3ed06f9 0x14cc2134a41812e 0x293604780ac8a67) (w 0x171a543c58d0cb1 0x1f8a544c659135e 0x144429e4a918f92 0x7b254bc6050a9e))))) (q (q (q (q (w 0x294c1bf4ab18b5a 0x2b6626884529567 0x24ba56ec1ab1185 0x1dce3b987c90fc6) (w 0x109a3b7c69d0edd 0x1e7a572c93112e2 0xba40f64af18f1e 0x136c33942e185c2)) (q (w 0x2c262ab888a960f 0x1d3a4d4c9a90f2d 0x26a4292474f95e2 0x2bc61e785b49353) (w 0x2c2e2cb85991365 0x1492588c5e50a51 0x14e258ac5c11362 0x1f243db4b178a22))) (q (q (w 0x2c6e3d985c69633 0xd544ac89710889 0x177c29249718816 0x2a46548879a963b) (w 0x2a223eec96f0fb9 0x22244ab496f8c46 0x1eec3ce495790fa 0x2a2626a850a8f3b)) (q (w 0x2c7e1f984d10a15 0x150234ec69d0f2d 0x2c643a54797869e 0x2c6609a82ca8e97) (w 0x1942367c45f0d9d 0x19444894b218af2 0x2c961aa88e69647 0x25ba593c04b0a79)))) (q (q (q (w 0x116c2e44b298b1a 0x1afc0004b2b8c7e 0x2cae3118b2a8d7f 0x146a596c4d308a9) (w 0x1ac1bf4b2f8402 0x2cce1aa852a9663 0xc2a59ac08f02b1 0x1d2c1be430b8622)) (q (w 0xfb42c685c7166f 0x2cee269895a9673 0x170259ecaed06f5 0x8f43ff4b3f8b1a) (w 0xb0c3004b41847e 0x1cf639f873c9687 0x97a5a2c3ff015d 0x8f44004b4783fe))) (q (q (w 0x1fac12088209693 0x1e6e3e4879a9697 0x14da3e4c3ed0fd5 0x102c5724b4d8a22) (w 0x2d3e014843a95cb 0x2d463f982411145 0x18d25a9c6230cb5 0x2d5633b86730b4e)) (q (w 0x19ca5abc5f50a35 0x2d6631a81ed061a 0x19d633a85ed0ced 0x18e233bc04f0e39) (w 0x15a42db46398ada 0x16ce2b485b28b6f 0x10821b4c33906d1 0xcdc1a644218676))))))))) (q (q (q (q (q (q (q (q (w 0x7160c781c4869b 0x16d21b5c33906d5 0x159c2c445b58ad2 0x6b60c681ac8b13) (w 0x2bc238ec60714e9 0x157c2bb4a758ad2 0x15d62af85748aef 0x6da0dac1870369)) (q (w 0xcbc1a241b7830e 0x16762b0859c868b 0x143a2cdc5610b35 0x6140ce450f8ac6) (w 0x67e0c2819e833b 0x1d9213dc17b04f5 0x130c1de476582e2 0x2bc62b08b0a877b))) (q (q (w 0x2585c5451671 0x1acc00046bd8d7a 0x635d80008d67 0x782021c6cd0085) (w 0x1c3c0f046bb8e1a 0x78638981e08d9b 0xe12386c7530709 0x1d641c2470f8eaa)) (q (w 0x1d4e3ad83848e27 0xf0a1c2c75d0709 0x1dec24043c38ebe 0x12063be84808eab) (w 0x143a3acc7950a1d 0x1f0c2f5450f8f26 0x10e3ef80428bd7 0x1d521e1c7df0785)))) (q (q (q (w 0x1f4c24047558fbe 0x17ae3e985ea8903 0x1b9a369c7bb0da5 0x1cfc36a46e78f1e) (w 0x1aee3e586ba8dab 0x143a386c7cb0e19 0x1f34359450f8f96 0x1b363e686cc8d67)) (q (w 0x1bd2387c7cd0e1d 0x1f1c37d46f58f8e 0x1cfe3e387428df7 0x23a1c7c70eb1) (w 0x1ebc0f040018f5e 0x1c4e3d7871283c3 0x1af2376c7810dd9 0x1e043a946bd8f02))) (q (q (w 0x1cbe398872e8ea7 0x1bfa37cc7310df1 0x1cc439346ff8e62 0xe361c680148e4f) (w 0x5219dc33b0029 0x22ec00a4337866e 0xcb619680148e63 0x5219cc3390029)) (q (w 0xe2400a433d867a 0xe4e1c980148713 0x523acc8630029 0x225400a475b915a) (w 0x1d7e46380148ebb 0x523bdc8cb0029 0x22c400a477d917e 0x1e3e45c80148f03))))) (q (q (q (q (w 0x523c9c8130029 0x21f400a4795916a 0x563fa80148f5f 0xe52009c0130729) (w 0x241ca47bb906e 0x3e00783948013 0x1cc21cac84b0f75 0x20d419647319092)) (q (w 0xcf60c9833c865b 0x1d0a287c18b0a1d 0x20ac3ac47438316 0x1d6e41d875a8eb3) (w 0x1d7a3aec8330eb9 0x216c3bd475f90ae 0x1df6427877c8ef7 0x1e3a3c0c83f0f01))) (q (q (w 0x20243c9478f908e 0x1e5642187948f27 0x523d7c82f0f5d 0x99c51740158fda) (w 0xa040cd87bb84d2 0x4c46147c3850e 0x1f1e4878009001e 0x6f43e5c6130a79)) (q (w 0x15ec1fc85d28f9b 0x1f7e1aa88848fa7 0x111c20983571519 0x163444247ed8886) (w 0x28ec2e447f59116 0x90403383ef03aa 0x20d60b18a629027 0x20de207840d1459)))) (q (q (q (w 0x10b2425c3e906fd 0xdfa364c1250d92 0x1c2c0ea48639582 0x262c4e9828090fb) (w 0x2b1c3b348959376 0x6c40d98a2e8ecf 0x22c63168672915b 0x91e128824703d9)) (q (w 0xe1245ac4b91399 0x11621f0c3e107ce 0x9b458c48b98bee 0x162c25a866e9177) (w 0x171c32b84f8917f 0x232e11f8324918f 0x27362af85610b81 0x274e0c38185039d))) (q (q (w 0x1074516c10d0185 0x28be06e813304de 0x214c48782471001 0x1e443df88c69477) (w 0x3ec00086dc918f 0x1d4c3d2857681f7 0x22d44be84f48dbb 0x12e427a48b58972)) (q (w 0x183427388b09583 0x2ce630688b0958f 0x171a5adc4dd0f8d 0x8845a34b5d8b16) (w 0x139c1838b3896bf 0x436c4b398d02 0x1b6627384528003 0x2d8627284df0f8d)))))) (q (q (q (q (q (w 0x2400780130eb9 0x24007877a96c7 0x1a04458477b922e 0x2d962c685248d03) (w 0x16fa5b3c3e709f5 0x48a5b4c55f0ac2 0x159431f4b6b80da 0x2dbe272845496db)) (q (w 0x1f1a5b8c6270c85 0x44c4614b73895a 0x85432d4b75821a 0x9ac14642158426) (w 0x1c36386876096ef 0x22c23b0c67d144d 0x43c3af4b798626 0x157c5b64b7b822e))) (q (q (w 0x7ce0f9864496db 0x35a5bec2d116e1 0x139c45440018002 0x2dfe01f852881af) (w 0x2e0603180cf0249 0x2dfa021c0430dbd 0x139c3394b7f807a 0x2e1603681d09707)) (q (w 0x2e1e2b285610cb1 0xdf25c4c2cd0641 0xedc32c4b8b80da 0xdf21dbc4bf09f2) (w 0x2c40004b8d87ba 0x2e3e01983368003 0x2d606480b5084d 0x7ca5c8c5750c7d)))) (q (q (q (w 0x1c1c0ea41f383ea 0x6345c74b93824a 0x2e5608a8298971f 0x2d8a5cbc4b508a9) (w 0xd3c5cb4b639142 0x2725ccc0f3172f 0x1eb42cd40898112 0x1eb625f865c813b)) (q (w 0x2aa5cdc62b0cb5 0x24d25cec09107ee 0xcaa5cfc3990736 0xc1c0b78b5504a6) (w 0x18c458c4ba18d16 0x2e9649581229747 0x1c525d3c6250c85 0x14e25d4c231046e))) (q (q (w 0x1e025d5c5a30382 0x23940098009001e 0x2eb650f837e91cb 0x1cac17e4baf89f2) (w 0xc8c4fa81d285fb 0x2ec62fa86788e57 0x13ea5d9c41508b9 0x6cc2944a219442)) (q (w 0xa640d781d0976b 0x12743e34bb78e16 0x1ba45c04bb98962 0x1b943a6837e9777) (w 0x2efe34e81d0977b 0x2a925e0c9610cb9 0x10242124aa584b6 0x2f162c586589787))))) (q (q (q (q (w 0x2f1e079834f08a9 0x2aa5e4c2f5126d 0x5b40534bcb80fe 0x29925e6c09107ee) (w 0x18c432849f193e2 0x28dc2c08650979f 0xcfc1bd4bd183da 0x2f563118a6e97a7)) (q (w 0x14e25ebc00f171d 0x1a0c2cf866f0bea 0x17d429b4bd98aa6 0x2f642cf80230cde) (w 0x2d525ecc6830aa6 0x12e43a94bdb862a 0x12e43ab4bdd897e 0x4c3bd4bdf897e))) (q (q (w 0x264c27a477b922e 0x2f8e33d89a297c3 0x1c1e0e987070245 0x7b25f2c3c50801) (w 0x245a124c2530492 0x2f9e2b4856d0cde 0x4945f4c92b09f1 0x2eb65d684f097d7)) (q (w 0x242c009800f0ef9 0x25d64ba832497db 0xe52136c26d0519 0x109a5f7c3390936) (w 0x196a5f8c4f5131a 0x8a42d94bf392c2 0x2fde1d68be297eb 0x276631189d90645)))) (q (q (q (w 0xcea5fcc4870c71 0x25f432c4bfb883a 0x188c32c4bfd89ea 0x92c04780aa97ff) (w 0x169c18a86709803 0x301604580a49807 0x301e30186830c3d 0xa32604c3c90b69)) (q (w 0xd3c2294c0b81de 0x303e1a78378981b 0x3046198832f06ed 0x14e2609c4dd08a5) (w 0x194c1b3c53706ce 0xb5c3204c158c06 0x30661e78368982f 0x2419c4c1b8a5a))) (q (q (w 0x10ec24f8493016e 0x1541644c1d80aa 0x2fe05f84208593 0x13e260fc3e909e1) (w 0x17c2610c16107d6 0x1f122f8c58d0c46 0x2bfa3e2c58d0c46 0xd545854c238c1e)) (q (w 0x309602583689617 0x110a593c049164d 0x1f824bdc4f512f6 0x17845374c27948a) (w 0x30ae04781509853 0x2b4a616c93f1249 0xda2617c24307de 0x30c622c8457079a))))))) (q (q (q (q (q (q (w 0x1492619c607083a 0x197a61ac58f06a6 0x2b4427d4c378b1a 0x191261dc5c71873) (w 0x2040574a6994d2 0x2c465888924987b 0x30fe2be81a70a2d 0x310629b80230a71)) (q (w 0x14a2621c5110a2d 0x190c27885df06e6 0x2514567879d0f0a 0x24943b88775127e) (w 0x14521b9c3550816 0x15bc622c54f0a22 0x105422c4c47867e 0x312e06e87589893))) (q (q (w 0x111a626c1c3152d 0x293c27a4c4f86aa 0x153c2888c40949f 0x3442134c518c0a) (w 0x31562c9865898a7 0x1fb407a80f70d7d 0xf0a62bc757070a 0x24fc2c98351077a)) (q (w 0x262429243bd92c2 0x14a262cc4470787 0x26bc2df4c5b9312 0x317630188b0935f) (w 0x28f262fc0691615 0xdf251ec93f1396 0x3ac6254c618e8e 0x298c4a386449897)))) (q (q (q (w 0x7cc19249478ae2 0x11f421341f385b2 0x318e288860088fb 0x3142632c98b0849) (w 0x169c33a4c678b16 0x19d4115815898d3 0x31b604b815898d7 0x169426bc4d70ce9)) (q (w 0x142c1e5815898df 0x31ce10381ac98e3 0x31b263ac5ab0a81 0x136c33a4c6d89b2) (w 0x1694274867498ef 0x31ee365828098f3 0xc9263ec58517c5 0x186428b4c7f8e7a))) (q (q (w 0x320e1fa850a9903 0x321622b83cd08b1 0x321e303846108ad 0x266a644c3fd0bb9) (w 0x19ec62e499b88ca 0x322e1d3843a98bb 0x1492646c4e3190d 0x1a1430f4c8f8b16)) (q (w 0x2a442924c918c06 0x154c30f4a91950e 0x153c3e84c938c0a 0x325e2a7861e992b) (w 0x3266229805508ad 0x44c64dc36108a9 0x10542308c98993b 0x1a6c30f4c9f8c0e))))) (q (q (q (q (w 0x145a650c60708ca 0xd3428c4ca38af2 0x329e2c381ac994b 0xcbc19980d10851) (w 0x32ae03481229953 0x180c3378bf50ce5 0x32be0438158995b 0x32c62f685f71931)) (q (w 0x326a5e7c579179d 0x144428c4107820e 0xf1c1e486749937 0x32d62ad861e9967) (w 0x171a53dc2d914f5 0x142a65bc24307da 0x8242c44cb982e2 0x32f620d8c989977))) (q (q (w 0x3042631c60518c5 0x1514292879f14fe 0x1e7e2c683350662 0x171a608ca1d0e6d) (w 0xb5c13f4cbf847e 0x330e4bf865e9983 0xff4662c083015d 0x18b41788b20998f)) (q (w 0x332e2cf8c509993 0x33362ee83c90ba9 0x115a667c5a90ba9 0x115a668c41b09be) (w 0x31cc28a4cd38836 0xab44604cd58a32 0x3366189829899af 0xa6238bc7170531)))) (q (q (q (w 0x183c5404cdb8c2a 0xcd41988b649503 0x337637d81b696cb 0x336266fc2050359) (w 0x162c5218cd98c1e 0x290e2948525035e 0x1d6a670c2d70641 0x235400780090026)) (q (w 0x22ee18688ba99c7 0x92c0f68635159a 0xd945fd4ce584aa 0x2fee308845508ae) (w 0x14da673c2210b69 0x184c52c4ce98c16 0x33ae235861e94b3 0x6b24a5c6231295))) (q (q (w 0x14541018ced8066 0x6d2678c51719df 0x33ce29285290432 0x2ff23e6c5110f99) (w 0x151461a4cf58c46 0x32c06986be986b 0xc5433d8b8299ef 0x4c3c94b838c5a)) (q (w 0x33e640f8009001e 0x33ee20c80e10d81 0x235a611c30b1845 0x2fb267ec0d1095e) (w 0xa025f6c90b0012 0x106c60947bb8f76 0xb6c3214c138c1a 0x34062c3851a99ff)))))) (q (q (q (q (q (w 0x19423e6c5510f99 0x1912681c5f505d6 0xf5c2d94d0583f6 0x341413f4d078456) (w 0x34164a289bb05b6 0x33060c281891981 0x2882684ca8306fd 0x61c5c24d0b87d2)) (q (w 0xa844284187830a 0x2c5e0e08b16970b 0x110a686c11508b9 0x19c092499d933a) (w 0x344611f89d29a1f 0x2bfa689c1a715e5 0xd3268ac59f0c16 0x17dc22e4d178752))) (q (q (w 0x12d45434d198cf2 0x188c25e86589a37 0x347e1f584fa9a3b 0x14e4690c3cf1405) (w 0x2e14660882c9a47 0x349e15388509a4b 0x34a64dd8d251062 0x2112695c6b1030d)) (q (w 0x33ac42085491996 0x150c2a5884d0d06 0x299442c4ccb830e 0x1f6c16b87031996) (w 0x34a44288cc10d96 0x20a441c8b85105a 0x20c442882ab0c12 0xab44284ccb9a4e)))) (q (q (q (w 0x332e66588071a4f 0x3052688c54b1a21 0x21142888d298b3e 0x150c2a58549109a) (w 0x1ac41558829030e 0x2e1441687a90e3e 0x1c643d44845900e 0x2162696cb85105a)) (q (w 0x34b43e08623108a 0x201c205818b0312 0x62e4288ccb1a4e 0x109a422c67d1641) (w 0x1ea4665c721138a 0x102c156880701a2 0x349e5c2882d10a2 0x20b43d482ad100d))) (q (q (w 0x152c4e94d2d970a 0x20e24e9c71f0d62 0x62c42a8d27095e 0x349e21b8c448317) (w 0x178450c4d2f8af2 0x2c5a1d9c3b70766 0x154c6944b178c26 0x3440b18af69a53)) (q (w 0x11942348841100e 0x2e14416818b107a 0x34ce2ab861e9a63 0x181c39086e71a62) (w 0xaac414818b107a 0x201c2348d328e43 0x20f430387210f52 0x1c865c2882d0316))))) (q (q (q (q (w 0x1ea631187db0c85 0x215442c86cb05ae 0x1c8434786831a5a 0x1ea2390cb85105a) (w 0xb5c66087a98d96 0x1a3c341885510b2 0x1c7242ccb85105a 0x20e442c8cc18aae)) (q (w 0x1c860c5883d0e42 0x20c242cc2ab1051 0x1c863908d31854e 0xfa40368d09030d) (w 0xcfc2518841030f 0x1c8442680c50876 0x62c41e8461082a 0x62438e82830a86))) (q (q (w 0x20b40c5883d030a 0x152c0c34d09970a 0xa0c062843b067e 0x624684869f1082) (w 0x1054390884d030a 0x20b40c5883d08c2 0x12bc42a4185970a 0x61441881879a4a)) (q (w 0x614695871e830b 0x2164390884d0a96 0x8fc4e98186830b 0xadc15c88311052) (w 0x1c844268185100e 0x1c84688884c830b 0x34c442c871f0d62 0x6146968838830f)))) (q (q (q (w 0xf242db4185830e 0xd320c3c5d50bba 0x145425881898066 0x2c842fa818b8a2e) (w 0x6160c288508d3f 0x1d0a38fccd71021 0xcd42874721866a 0x1d0e20a8c868a1f)) (q (w 0x3452403cca90e3d 0x182c5ec48118cfa 0x20b63028c409053 0x266a418c4151919) (w 0x18345c148398c0e 0x210633e8cc8907b 0x1b72426c00b1865 0x130c1de46dd8abe))) (q (q (w 0x9840f18262877b 0x101c1c3840484c3 0x14ec2f7853e84c7 0xef61ef83bc880b) (w 0x28aa203c01317ad 0x2acc212453b80da 0x214633f8a268a7f 0xa1a42ac2550bb9)) (q (w 0xb342138859937a 0x15e434f499b8ca2 0xe9c0c4469f8d1e 0x3d422241898a2e) (w 0x19ca4dec3550826 0x183c5bc49d38626 0x47c4a989309457 0x2e0e1aa852496f3)))))))) (q (q (q (q (q (q (q (w 0x2e16316860f0c01 0x131a5ebc0f50885 0x1112263c70f0efe 0x106c22e477f86aa) (w 0x2ad42124bd98c1a 0x352619c9451316 0x3560c286af0dae 0x18020f8c1f1033d)) (q (w 0x19e2332c6650cc2 0x15a455846d78b5a 0x289a558c60b0a82 0xd0c41b4c418cf6) (w 0x6142b88427085a 0x1834269845c990f 0x84410c85c6991b 0x31562f08c549953))) (q (q (w 0x1b72664c307160d 0x335e2df85c703ea 0x190a4bfc97f150d 0xc545204d0985b2) (w 0x14c02b84549483 0x11c02584549a23 0x18a426086589a2b 0x34ae0bb81529a4b)) (q (w 0x61426084c31365 0x24ee133893a9a5b 0x34c61fd83f50011 0x187a69ac67f1455) (w 0x10ba69bc6070d1e 0x614578442f830a 0x1f0e0c287c295e3 0x1aba456c1851159)))) (q (q (q (w 0x61435946af830a 0x20de0c288368d67 0x2a3235fc1850d7d 0x61435e4a8d830a) (w 0x1c560c287148d7b 0x2b121e0c1850781 0x61435d4ac5830a 0x1b360c286cc8d77)) (q (w 0x1fb20f0c18503c1 0x61407d47ed830a 0x26ce0c289b281f7 0x25d4c1851751) (w 0x61462b4001830a 0x1eee0c287ba98af 0x29920c2c18519ed 0x118c4744cf785ae))) (q (q (w 0x11b440b4d399046 0x205269ccd3908c2 0x235a69dc8cd08d2 0x230a69ec82108da) (w 0x9fa06cc0d901c6 0xd642944997932e 0x34e669c8d3a9a7f 0x14440de85510a71)) (q (w 0x35061f588029a77 0x350e0ce86bd0ded 0x6d656286fb0369 0x171a6a2c6031881) (w 0x12dc5f84d4787d2 0x180c30289069a93 0x2400787949a97 0xe126a6c8f30026))))) (q (q (q (q (w 0x127467c4d4f8d7e 0x43c22b4d518962 0x355620e86151aa7 0x6e23e4c7c91041) (w 0x6a428e41b9831e 0x3e635980f89aaf 0x3520f0c1e105f9 0x12dc3ab40d58162)) (q (w 0xc2c33c42fd8976 0x356e1a08d4e9ab3 0x1e5a6aec34d0a35 0x6bc2a04797835e) (w 0x35863098d3a9abf 0x14e26b1c04b1405 0xc1c48b4d658a9a 0x35a650185409acf))) (q (q (w 0x4826b5c623129d 0x1ba40904d6d81a2 0x35c62b989b29adf 0x19c252aca550f79) (w 0x24926b9c6870c06 0xd541bb49899312 0x35de03381d29aeb 0x2bee14c834f15f5)) (q (w 0x14526bcc0310699 0x79c6bdc51719da 0x17aa0f3c56b0ace 0x13c35a456b8826) (w 0x3ac19c45eb80a6 0x35fe2328a029afb 0xf026c0c4db0cdd 0x24926c1c2cf05aa)))) (q (q (q (w 0x361649f8961126e 0x11526c3ca8d17bd 0x50c0a84d89822a 0x2c461aa8b109b17) (w 0xc8a4dcc1631371 0x189431f4d8d82c6 0x183c1898b069b1f 0x11a408184549b23)) (q (w 0x365603681d49b27 0x15b416682d71645 0x309409745678ace 0x32c07c4b2388b2) (w 0x1240ec81c4984b 0x24fc4e58b108093 0x2c461e087b083b3 0x26ca6cbc05706d1))) (q (q (w 0x9f41924d998b22 0xa8415581e69b37 0x15b43018d8083cf 0x1af437e4d818ad2) (w 0x153c0f34d9d99e6 0x245c6b38d729b3f 0x2e0a6b3c5690ada 0x283c3cd89250bca)) (q (w 0x35ce25e8d1d0fc6 0x242e0f385571215 0x36861f484bd09e1 0x2e0a44ac0d11129) (w 0x39c21d49b19362 0x36965f083249b47 0x2a1a6c0c6851b01 0x1e6c5c14da79426)))))) (q (q (q (q (q (w 0x369c3f185e51b53 0x36ae1aa858d150e 0x21bc11f83e91371 0xbd45f384b50556) (w 0x186430b89170ce2 0x242c2b4856d03ce 0x23ca2b4cd671142 0x15a648b85691b02)) (q (w 0x15a62b482ad103d 0x15b619289f503a9 0x351a30bc0bb14c5 0x23ca48bc83515a2) (w 0x23fc2c689170952 0xaac437823f0a9e 0x207c2b481e70a86 0x245e15388a11216))) (q (q (w 0xc944ec873d118d 0xc7a463c16307d2 0x29924dccd6b134a 0x2f9e39a89f5928a) (w 0x23cc2518aaf11a9 0xa844448567118e 0x8fc6cf88ff0c32 0x245c48982ab10de)) (q (w 0x79c2a185691216 0x79e40f82a71142 0x79a2b3c05106d1 0x99c13f41e7855a) (w 0x12fc2cb86588ad3 0x21be00f8000903f 0xfc2444c6bb0f45 0xbd467043f18e1a)))) (q (q (q (w 0x9cc08586c48e1b 0xf8c27d46c58832 0x231e17b8b9a9143 0xdfa46ac0b501f5) (w 0x8fc18f48f380da 0x242e2098a8c91ff 0x244e07a80f70d7d 0x245e31382d30c81)) (q (w 0x2a1a6b3c0551405 0x7d42df4d818c46 0x58c6704d9f8b8e 0x185408a86ce99c3) (w 0xbe417b87149b5b 0x36c633b81589b5f 0x30ca6d9cb1d129d 0x6bc2954c338816))) (q (q (w 0x36de2ef85269b6b 0xb7a6dcc58d150e 0xd32392c6bb0e4a 0xd0c2164dbb8052) (w 0x36fe0698a8c9b7b 0x4820f3c1e7121d 0x171a487c05d01ee 0x34d21dfc3bf076a)) (q (w 0xd742224d3589b6 0x7126e0c9130d7e 0xc4c0ac804f044a 0x370e26d817119b2) (w 0x7440ea8211036d 0x37160ee81b68423 0x74a6e3c5bf1211 0x7c40e94dc9847e))))) (q (q (q (q (w 0xdbc09041f183a2 0x4d40a84dcb888a 0x159460b889e9b9b 0xba45aa4dcf8abe) (w 0x1cbc17d4b559742 0x16b418a8afe8e5f 0xd446a74ba18c16 0x6c44d94d4f8686)) (q (w 0x337666e8ac49ba3 0x7526e9c1c30a79 0xa1a6eac017003a 0x30926ebc19705aa) (w 0xe12612c71f01a6 0x7d40ea4dd98c52 0x3e638f80f89bb7 0x35601f871f01a9))) (q (q (w 0x197202cc08b00b1 0x170a315c62b057e 0x86611981d30432 0x15342cf851119d1) (w 0x33a630782988b87 0x377611c82331589 0x15a26efc4a91135 0x2c407c456985a6)) (q (w 0xe1437f81b68163 0x146a37fc35106aa 0x178c31f4de18c9e 0x379625488f09bc7) (w 0x353e1a083571a9d 0x379e0ac83d70cf1 0x1a0266fc02b19bd 0x3592340c60f0606)))) (q (q (q (w 0x167e30585110b3e 0x14524c1c60f1305 0x153428a4d658bea 0x37ae2c281ac9bd3) (w 0x37a26f6c23f0b91 0x79c0f64de98a22 0x25b60f3896c83db 0x2852525c1e71495)) (q (w 0x79c5664a1583ce 0x28d60f38a34959b 0x1d92170c1e705c1 0x79c185476583ce) (w 0x28de0f38a368617 0x225acc1e716b1 0x79c123400983ce 0x3e0f3800e848f))) (q (q (w 0x2f42009c1e70025 0x79c1244bd183ce 0x30760f38c1c8493 0x3392611c1e71845) (w 0x79c6984ce583ce 0x101e0f384069a63 0x6e26acc1e71ab1 0x7f42ba41b983ce)) (q (w 0x37be00487ae83cf 0x1e3a6f8c0130ebd 0x37ce0048013001e 0x4c6f7c00f1bdd) (w 0x37de3dc85c09beb 0x37e600480130eb1 0x28dc634c31518d1 0x37f62c289a29bf7))))))) (q (q (q (q (q (q (w 0xd2679cb7f19e5 0xb5c322403580fe 0x38062f1827e9bff 0x37c264dc5511935) (w 0x1c526f8c009001e 0x220a701c2cf05aa 0x190a702c81901a2 0x15e428e4e019c02)) (q (w 0x341c0ac4e078ab2 0x31aa705c6751c13 0x37ec5904c6b862a 0x2084068888a9bf7) (w 0x182c18a86d69c1b 0x383e2c586748daf 0x916122824f03d9 0x93e187830903d9))) (q (q (w 0x2c1a708c49d16c5 0x18942404b078bf2 0x384e2c58cb68903 0x37c270ac0d11849) (w 0x3c6fc4e1787f6 0x8416a8d429bf3 0x38662c885c69a87 0x386e25e811b09e9)) (q (w 0x356a70ec2cb03d9 0x33c35f4d5b8686 0x165432d4e1f8192 0x1f3453a8d3a9c43) (w 0x16f418f4d3b8c26 0x19042288daf0cb6 0x7b2228c62305ae 0xc7a2dec24f1552)))) (q (q (q (w 0x15e46b24215842a 0x1b3636689a09acb 0x230a4d0c2a110a5 0x14f2711c1110216) (w 0x2b442e34d239a46 0x264470d893095a3 0x356c2144e1b9462 0x389e68381569c4b)) (q (w 0x2a1c32c8c671109 0x38ae0d08af29c53 0x38b6155829d1119 0x1f1a717c5a30a71) (w 0x129c1f98e31892e 0x18d445d4e338a16 0x59468f48bb83da 0x38d626c87c69a3f))) (q (q (w 0x318271bc4e10f8d 0x2c72630c3bd06a2 0x156428b4e398b1a 0xe9c1a64e3b8af2) (w 0x2bfe33f8afe9c7b 0x38fe28c8d170a2d 0x1efa720ca8d05f9 0x26346d04e438e7a)) (q (w 0x29f653e8da09c8b 0x345a6b7cd6f0ef1 0x345e28c85170062 0x1eba6b8c5711ae1) (w 0x129c00940fd81fa 0x390c1914e47892e 0x392e171828c9c93 0x19e2726c2ed0519))))) (q (q (q (q (w 0x2ef40914e4f8b62 0x39461a68a34977b 0x2d62729c74d06f9 0x129c7184bdb97b6) (w 0x38de2748e369c63 0x37be24b8e471bdd 0xe1210ac2f90429 0x341c33c4e559226)) (q (w 0xefc2634e5782b2 0x396e55788229cb3 0x397648f8e2d0552 0x1eda72fc1331185) (w 0x36a43f149819302 0x2fce17a8bf29b53 0x6d272ec2ab1cb9 0x8bc4b74e6185f2))) (q (q (w 0x299450489309cc7 0x5946174e65897a 0x319663287e0985f 0x3974733c2a31149) (w 0x222644485749cbb 0x249272ec2ab1cb9 0x16fa375c3e90dd6 0x177c1e14c47988e)) (q (w 0xf0e6d58355124a 0x13ea734c58d097a 0xd321f7c16107de 0xaa44114e6b87f2) (w 0x2aa61868aa89cdb 0x39be2d2857d0bb1 0x34ec738c30f0531 0x182c71341bd837a)))) (q (q (q (w 0x109c4c684f09a77 0x39ce26c8e30931b 0x34ec6644e339c66 0x32cc3e386330912) (w 0x19d40bc850b0742 0x6720bcc30709b6 0x3326140828305aa 0x261c34c84bd11ed)) (q (w 0x109a69dc63b114a 0x12a472e4e759316 0xa046a1895e9cef 0x39dc47b4d4381a2) (w 0xf940328e549cef 0x1da43a6837706f6 0x3d42058d5b0852 0x6f630981bc9cf3))) (q (q (w 0x2a0273dcb671c81 0x102c5804e7d8b16 0x39b40b18e2d01a2 0x34ee72e8e771a76) (w 0x34ec07b843f1cf1 0x12dc490867d1232 0x397473b84bd0976 0x38b473680d11182)) (q (w 0x2b960688ae49a77 0x240c61b8e611b71 0x2584220834f0f9a 0xb3c3b1893f1396) (w 0x350c140842905aa 0x38b406881c70816 0x1a6445286951232 0x397447b867f1242)))))) (q (q (q (q (q (w 0x3dc07a88c11a76 0x102c6654e619cda 0x39d43f04ccb81a2 0x178c0de8903150e) (w 0x3cc6658e6104ca 0x38b4068840b15ca 0x19fc49086951232 0x39b469d8e5d11ee)) (q (w 0x3440b18b78837b 0xdc427c467f9cce 0x24fc3c38125160a 0x1db43b1898b0dd2) (w 0x102c33e8921084e 0x262c3c38a668d2b 0x11041f086e295cb 0x1b8e00d836f1226))) (q (q (w 0x1b7c49f8d4f0881 0x230420586e3024a 0x2464572842901ea 0x3440b18d490d2a) (w 0x399c33fc67f0816 0x38b47368d3b037a 0x12543e341bd9cba 0x28546fe81ec8d2b)) (q (w 0x333a371cc6b1552 0xb9e1738a15048a 0xb9c5e782451999 0x1efa122c5590af2) (w 0x28ac49042e798fe 0x2fc4572c4b5097a 0x2c160b180d10816 0x39b40de8e5d1cee)))) (q (q (q (w 0x7dc39241bd9c5a 0x201c7124725857e 0x1e1c3c2898b077a 0x102c6a483e909f2) (w 0x2c2e1218b0a98d7 0x31aa1e1c58d0785 0x58c5bc80f501ee 0x31fe2748b5898d7)) (q (w 0x28543288d510b02 0x300e404862d1806 0x19446a8858518fd 0x31fe404862d142a) (w 0x213a665c4b11c21 0x20b2666c18d1c76 0x65457a4bc5978a 0x24a649481d495eb))) (q (q (w 0x280a64bc473192d 0x39142134d3b80a2 0xab44074d518816 0x22c2708c2a71bfb) (w 0x22c6316867107a6 0x22144418e691115 0x38ee3dc8d469c4b 0x24ac687c1611a1d)) (q (w 0x24c24fbc16113ee 0x6bc54b4e459ade 0x1bec6ee4e5d869e 0x356a108c21103aa) (w 0xd5444e4e61865e 0x10f42118a9f192e 0x384406884ed0232 0x162c4164c97854e))))) (q (q (q (q (w 0x12f40368e449ccf 0x3446a84e6d81a2 0x1a3c4518e111ceb 0x16ca64bc2a7192e) (w 0x13a46654e778aae 0x325c4bb88a91456 0xa9c6ef82a70c76 0x25ea4bbc2a714a2)) (q (w 0x25da4bdc4bd0816 0xa9c44f49778c12 0x2c6658c81ec94a3 0x6b264bc2ab10bd) (w 0x16842ed4ccb8406 0x377e04981ec8bb7 0x145273fc4830f8d 0x14442bc854d0312))) (q (q (w 0x3a0e1d887c69d03 0x3a164bb82a51045 0x1462743c85312d9 0x9226f5c5151bd6) (w 0x16b429c4bcf979e 0x272c4b08db89d13 0x4d43188b129b73 0x28ee25e89f71476)) (q (w 0x2c62110c221162d 0x2c4e30982990382 0x246258cc853179d 0xc041958b191476) (w 0x268a51dc88d01a2 0x1a063408e370b06 0x23da56fcadf050d 0x240c1aa8a9f1c66)))) (q (q (q (w 0x22340b780d11d02 0x46421e842308ea 0x31c258cc9771d0a 0x129434a4bcf89b2) (w 0xbac51d88f7179e 0x108c23a8e4501e6 0x1b4180816f087a 0x3a1408c888d01a2)) (q (w 0x3cc6e5469592ee 0x1d8c5e786e9127e 0x25643e3853f0eda 0x142c24a84a507b6) (w 0x102c25a84bd11ee 0x46421e842308ea 0x2c6448c854b0d2a 0x344036816f0602))) (q (q (w 0x1a567428977111a 0x1a5451dc2a310e5 0x39d447b469592ee 0x3a144bb888d1232) (w 0xa6c34a86990d2e 0x1a662a289028d2b 0x261c49082eb0d01 0x1a0634a89770c76)) (q (w 0x182c0f681b91d11 0x25dc34088a48373 0x1a561278b128d03 0x2fc24bbc24b1499) (w 0x209a4c3c0d102c6 0x193c4cd80d11806 0x39fc339464f8816 0x15fc611830b0b4a)))))))))) (q (q (q (q (w 0x18b442989a30b02 0x28aa2bfc60f0cfa 0x7fc2ee499b9c6e 0x14440c48c44949b) (w 0x33c459041898aae 0x1a3c2bc85ed0bde 0x293428b4b138aae 0x7fc28b4a4d9af6)) (q (w 0xab42394b199af6 0x31c6304861f1807 0x197432c82f715e1 0x372e156881a99e3) (w 0x17d43188bab03d9 0x1a7e2ab869e9c67 0x155c21e84a918e1 0x56273ac4230d1e))) (q (q (w 0x14440c54e7f849e 0x92c024418b8a9a 0x162c17a85d90532 0x196432e812f07ee) (w 0x1f9c08088010f8e 0x208c0ae81650962 0x314068898f1462 0x248454f84bd1432)) (q (w 0x17b42fc86210c5e 0x1a042058b211346 0x108c23888f70af2 0x1264818355087a) (w 0x5941ed8c011001 0x5240a5898f09e2 0x249449f8785142a 0x1a04429840b15ca)))) (q (q (q (w 0x124481835511ee 0x39d444684231d02 0x15e4211818a8093 0x544040824e8293) (w 0x1bc1c68133029a 0x404048812f04f6 0x59441183db1002 0x13c43e380c502ba)) (q (w 0x12c454f898f130e 0x1a0425e88530816 0x10f42118471093a 0x249449f878506aa) (w 0x12f444681491206 0x23dc024867d1242 0x30020a5c40b1cea 0xf6c400808f1b16))) (q (q (w 0x13c4080816b02ca 0x2a7c0688823131e 0x52c1798a15049e 0xd54492893f0f0a) (w 0x248425e81491206 0x102c47b80490cfa 0x39d4446868110a6 0x153462140498952)) (w 0x17d43108bc48293 0x62e25a8a2a8297 0x19e033815f1725 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416324768745963524),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(17,1121523314164293729),(26,7231862348606625349765),(33,84929621543246900267909127),(36,1139543208956190805),(44,7305658333200229924999),(51,257511174986999933356833144849),(68,45199228300413280565343183557747605510),(77,633900564823228747904940826758),(78,14610325770565971460142),(88,108099036849946628),(89,155035032051733),(90,1531270604228059155),(93,1589788262325714952),(95,981902380739747991),(106,2619671858843062804484),(107,1004420927289540672),(108,136349710721158),(124,108099036648620036),(125,3173137230899041058820),(126,6641517000300547833908),(131,8191327264457945718919),(159,122058542596238),(164,132506990731428),(165,945862059296734858826667008094),(188,77380661411838523136999617),(194,15089819494550180372486),(195,633902075796053850299794063534),(196,1121528814205984980),(197,140754603188319),(206,1315075283132653572),(207,1315079681447600132),(214,810742502202318980),(218,32038674249289998237229062),(219,1324114368627269638),(220,631419546256495266526410383522),(222,74959636293042663605313601),(226,1035923583082487942),(235,1387176309222187028),(236,15237479035876493942822),(240,4649056922773817245740),(243,1639371844329504829),(246,102266259734690),(248,732948758678933967724783665156),(249,14020966716623856967712),(264,49183728018801824099406388264465137670),(266,115464222261428487545389103),(268,7464659628803211030386869069488136),(271,176478126473248),(272,127558852419759),(290,9445872508950059229346),(291,869296994543485073),(292,1085473625552068770),(295,12819202210),(304,1080969475564830864),(305,131956429430928),(310,846779546430898324),(316,314474552673922235021151223861),(343,10268082216),(345,9408979025203304399064),(355,1108009767241474203),(356,14966907031),(366,226505905651744),(368,106115557081250),(371,1661864000654540832),(382,119687567288493311217205314),(389,140200551743650),(406,80273342496835),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,1459212463857246212),(422,116561924366468),(435,75264709141079201391853694),(436,126457663250566),(437,126458200121478),(441,309516143240291881925116133414),(450,15053020595190753755202),(452,923326993851793540),(454,932334193106534532),(456,9371909852130196578344),(457,986377388634980484),(458,119860593524899),(465,1126035161941188755),(473,7748752081750438496603893685411872),(475,115465402853049207104331808),(478,1860056472676393039),(479,13577312602189103489072),(480,1842030525603495980),(481,38387564205356127059894354),(496,123314603042287727034376258),(503,1585329197751148561),(504,2271892347914856037619194541916176),(514,1071984270166769830),(515,981897982156251301),(528,981902380739747986),(535,63473212966840620113051787592276123692),(550,136900472373288),(552,67133762608537995128238390456628027445),(554,999917878962077846),(557,3121521),(574,1531276106215890964),(576,15385147559110341443610),(582,9371954918370892693659),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(619,9445881514501254799550),(629,945853788350218387),(647,26106183779),(665,4612235504316674703380),(669,83572547723273),(671,3837305618385259233288),(691,126457663250575),(692,1387177408666705956),(693,15385134050510213890067),(694,257511175429753319072771342344),(698,1639371844329504812),(699,1639378441399271468),(703,1148557009845362876),(708,1135039063399170220),(717,13503521126143398363182),(718,13503584176538181550126),(719,140203907670182),(729,1080995317645164718),(730,1144046262788145326),(731,1144045712428351662),(734,8191138089631076319382),(737,140203907670214),(749,77380144830941916288377008),(757,999903582089322631),(760,38388006967749042185756752),(761,1071984270166614182),(779,4169401027416077533192),(789,1720444882952626235),(794,1148555905367113890),(796,1144052860663316666),(803,756695457309204614),(807,2854839792710608689626942502077756404868227108),(817,208924054626364),(818,9482775003198496850098),(826,1153061708313116862),(827,113260906021007),(831,2865990164976004922440382173463720151791083545),(832,139094060081216),(842,75566386968450975256559766),(844,136354877808745),(846,2941225),(847,1139547611097366716),(855,1751936540138848260),(856,3481897),(857,1769950938648330244),(858,999903581149773966),(859,7674638263316085088398),(860,1878069768117198868),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,7748447747163028619411),(865,1585336894333050912),(866,1745043),(867,127558517030949),(868,3136252754899148898312),(869,3547445),(870,3910998008641085620268),(871,9076811516241478590614),(873,3481873),(874,3547409),(875,1148555359436914863),(876,9408947481861890392262),(877,855768601864618126),(878,37480722203628425615786028),(881,77380661434346621440884886),(883,3514649),(884,3547417),(885,4169428084752600719442),(886,3318043),(890,3252517),(892,3350821),(893,3252519),(895,2150158273491089234897139394732038),(898,34153925476212827893211156),(899,257506036793998641153001570312),(901,3547433),(902,11806776463426780045344),(903,14499618272979467206722),(904,29319919505397767626555414),(905,14794766178158820032578),(906,1819512527466643500),(907,792355980648338245876162363424),(909,12950091770787864870978),(910,1153058409375523029),(911,548888),(912,26643054691),(913,136903559659584),(914,37480611406062145702838309),(915,3350845),(917,257511175503540295367743766536),(919,1842007436194955310),(920,80273342496875),(926,3547457),(927,3252549),(929,1121518367436087446),(933,3023177),(934,3481929),(935,2941257),(937,14942340130748496445506),(938,15237560095721782919194),(939,14610298737421724516418),(940,756685010740740136),(941,954843394345042004),(942,864771401797632064),(943,1134987379439861884),(944,9408979023553701462238),(946,1013422079700615318),(947,562996686692458516),(949,1391681010038964244),(951,2810153),(953,1544804499565822014),(955,999887088274006158),(957,1144034165945630846),(958,1080944183911415920),(959,1540287703248683030),(960,963850593599782998),(966,11806208974137992675345),(967,1035908187637710950),(969,684627416702812184),(970,1008886589873487968),(971,9076870067985173766183),(973,3449191),(974,3481959),(975,572019281995890755),(980,169883070341180),(982,14093884496543492988990),(983,810728206269186100),(988,3481969),(989,51177427936563469212387987540404125700),(992,1860053722890649650),(993,51177427936563469212387987541813526534),(994,314474553079800153585719427120),(995,136354073264332),(996,1080947483116970008),(997,1044962122311188646),(998,15503769769),(1000,1153058409375654104),(1001,9445818464106941522125),(1006,3137877),(1007,1035926876180766772),(1014,119998505593084561080893444),(1018,8855473082259450224692),(1020,127558517104804),(1027,186922681524277),(1032,1148557009375518910),(1033,279807093712985176152765308945),(1039,14093884496543895789647),(1044,9408961006405741690977),(1046,9187550532977523703905),(1048,9408960992110882447510),(1050,1585329197751476249),(1051,262468981064678267941168398340),(1052,1121520016703504534),(1054,1148557009912258735),(1056,140204713058485),(1058,1148557009979580604),(1061,12101573076292473487368),(1062,9187514495383337353363),(1064,9408979023553500029150),(1066,77380144848956864553394321),(1068,1535760461839237140),(1073,3837359660480470450184),(1079,25389988159855548839403526),(1086,15975348768584749056008),(1092,33853944816841031409844268),(1098,15384967400829514850329),(1104,193520556679200),(1110,2150190453584585897409895756611588),(1112,9445881522749001294014),(1114,572010485097414688),(1116,9261373529272213880982),(1117,9408686253839297642658),(1119,9445881521099733065823),(1121,136349240836228),(1123,1720444884026400827),(1125,11806425149670160670752),(1130,841825221755424045310129782788),(1138,981902380337037398),(1145,12101532530699741241369),(1151,11806425149670295044137),(1157,14647106653327127003140),(1159,10330568516986596392967),(1161,15089828501747556081668),(1163,1711436585125765173),(1170,1540287703718486098),(1171,12618036870511105556559),(1172,13023869716791220797448),(1173,2892057),(1174,154487894032416),(1175,1720444885033271358),(1176,1540282755446382614),(1177,779213455983067284),(1178,14021056788619290386500),(1179,1720444882952806462),(1180,28412966809682178847457288),(1181,11363577188362718978073),(1182,9408812373322977894598),(1183,3383639),(1184,2810185),(1185,31133308234813112372609032),(1186,3416445),(1187,4612194978516762591264),(1188,4612235516962065334352),(1189,4686036004055785652256),(1190,1481701871268839432),(1191,14093884496544566927422),(1192,1153061708313116883),(1193,2810137),(1194,1265563178176757782),(1195,1013432525396541492),(1196,186922815889428),(1197,9408839395470833500310),(1198,1148536666665402521),(1199,11363577184513824161817),(1200,3383679),(1201,3137917),(1202,846776246486589580),(1203,84122774044758),(1204,1067452076055724084),(1205,1157564209166024768),(1206,106115691282594),(1207,314474553079809160784370073648),(1208,463918596079403028),(1209,136350247157824),(1210,1715907196182986784),(1211,8892267488468502978696),(1212,139654687866904),(1213,4685909891720541372438),(1214,3137889),(1215,314473646385412920766806753312),(1216,3023157),(1217,1153061709118423233),(1218,9445881521099733917889),(1219,29319919496391667548069913),(1220,1616848897383784530),(1221,3416405),(1222,3579091735399373602836),(1223,3579091736498885148704),(1224,3514721),(1225,2892097),(1226,1445708813008764960),(1227,1445688469291941924),(1228,3449173),(1229,1153061709319962828),(1230,115465033918161135642271766),(1231,972861642219094152),(1232,1482915),(1234,3137857),(1235,3219739),(1236,14056914437307206746182),(1237,999883789940473998),(1238,7748516845037847180157902568030270),(1239,14130714927699797540944),(1240,13614192579538177507415),(1241,262470492037476332793191841836),(1242,84122639433780),(1243,972895731307806868),(1244,314474553079777614144354091056),(1245,3416373),(1246,1540287703248216083),(1247,25692699239112873404039188),(1248,3579051200253008281620),(1249,1724914395571945504),(1250,3514709),(1251,9076770979995400429718),(1252,1013428677844189334),(1253,3383655),(1254,1657386792460812336),(1255,1044959372659425413),(1256,34155733387738089890455572),(1257,1153061709118619870),(1258,999919524538138766),(1259,1148539961508806798),(1260,314474553079777614144353992736),(1261,115465033918152339079282710),(1262,1337626268631859208),(1263,169882936098876),(1264,1715904446934171668),(1265,4612235490570833002516),(1266,9335160511064878760114),(1267,972894631594459269),(1268,8855482114753982767310),(1269,16710533144),(1270,136903425425432),(1271,13614165527149926465544),(1272,4686035980413936566304),(1273,19647258394216945212899348),(1274,229256698241084),(1275,34155733495824480477544465),(1276,628941247698974383220416757902),(1277,9076816018191502762162),(1278,4612235490570833117220),(1279,1387154318989631508),(1280,136903425425472),(1281,117661570228358),(1282,188574633771068),(1283,3579091724402914983968),(1284,3121495),(1285,1445673074249875464),(1286,72845455256526777146785932),(1287,3449175),(1288,3137879),(1289,1724930340168548422),(1290,139100905914530),(1291,10920940892388331929625),(1292,12618144956902162448454),(1293,4612235516961259929620),(1294,3449161),(1295,2892105),(1296,3837359660480604667912),(1297,31435650401713008331194376),(1298,10920981424784978264089),(1299,9445881522749001547998),(1300,136899398729752),(1302,7933045805483725848723),(1303,14429888659),(1304,3514711),(1305,13208364209916567248966),(1306,9298240004618700030148),(1307,1139514621721690274),(1308,3449129),(1309,16644579368),(1310,124825649627337670324174870),(1311,12101573076290661130248),(1312,9408839390520346411162),(1313,59488125434957518210237524801441513542),(1314,229256563998780),(1315,194072191909948),(1316,4612235510913610252320),(1317,76171182117836391251017861),(1318,633898146602654644319360024744),(1319,4686022487209387999264),(1320,16710983744),(1321,2793801),(1322,202866405654608),(1323,154487893917728),(1324,1126026915603955899),(1325,210562987049040),(1326,309521886228293900070409281568),(1327,38388006895679902000398401),(1328,2695449),(1329,193521630584864),(1330,208915733127228),(1331,1585329197751713824),(1332,4612172460518827065376),(1333,977397677573283927),(1334,1531271707766464537),(1335,4612235510914549776416),(1336,9445818464106941382829),(1337,188572754493472),(1338,1144046262788087982),(1339,37783433354935644281241632),(1340,11843025890646184722440),(1341,14020088513050473668653),(1342,4685981954812272066630),(1343,3514697),(1344,140204511707358),(1345,2695465),(1346,34155733387751284634075144),(1347,14093884496544566927454),(1348,9445746394417134698656),(1349,70126036204628875403763732),(1350,1787965337157812228),(1351,75868175800576053846638739),(1352,2576168111189560932868859259240518),(1353,3136306818988283953160),(1354,1873515038850056200),(1355,136904701427878),(1356,139654687866944),(1357,9076816018191838306482),(1358,127556503052325),(1360,136905304703040),(1361,3579091706258489769992),(1362,9445818439365111021713),(1363,139654687866932),(1364,1148539963320828054),(1365,999903581686644878),(1366,38386973832974677473402905),(1367,562996687028002841),(1368,631419243840446821342454792354),(1369,1535784652907249672),(1370,1711436586065436741),(1371,277331515939624790701357154348),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,208923115102330),(1375,136901277777972),(1376,1585336894333083680),(1377,127558515990565),(1378,1783483730447679532),(1379,1153061709319692478),(1380,58035080926042198404038681),(1381,12101532525202183102489),(1382,103915996954786),(1383,1878069769795043388),(1384,13023910283276955811888),(1385,34156139369260888378179616),(1386,4169401048307872301064),(1387,1589827848435712068),(1388,74357239914028594649227462),(1389,1157562001888608368),(1390,1116992224464355462),(1391,1265544484197007380),(1392,8707709976289488437393),(1393,1126035161941164199),(1395,138555176222784),(1396,3579028655863706583048),(1397,1265558230038773780),(1398,1481731012152557588),(1399,10330415389651463372805),(1400,314470321470415540720478142508),(1401,1139538264241578148),(1402,102767254974353931615117332),(1403,1261030437799796756),(1404,1265559329550417942),(1405,846825343151766330858523050071),(1406,4685909891720340357152),(1407,9408979023553500029118),(1408,3136315805293932101652),(1409,154487088627732),(1410,5192923331151685907266804958797849),(1411,9445881518899301171379),(1412,1121524412400402484),(1413,38387564200843729392771080),(1414,3449113),(1415,2629913),(1416,1652879341253935148),(1417,9335174033410109112488),(1418,279807698323500495343442247728),(1419,130857454854319),(1420,8707908162161353302184),(1421,15200626083974682902576),(1422,13208422760010325221446),(1423,77380144799408473029337248),(1424,1153060609606951100),(1425,40878426359450087458638480498427609236),(1426,1080981565830127687),(1427,9076843046387410083975),(1428,314474553079782138636850036784),(1429,38388006967749042185568304),(1430,9408852906269715513494),(1431,1017921279804940452),(1432,12101532530699741241361),(1433,13208364209916567281702),(1434,8191210148874247389329),(1435,1661885442473639944),(1436,140204712845505),(1437,9408852906269715611798),(1438,31435207625806546081054728),(1439,111225861386506744800010288),(1440,1080943079768596521),(1441,9076816013242291151026),(1442,72846082459336082153635976),(1443,8855301943827497287845),(1444,1116971876787560489),(1445,8855121781692070961176),(1446,1108016365787996358),(1447,7969952822021810364549),(1448,8855301925678172479529),(1449,1720444885033402430),(1450,633902378211998707192279056546),(1451,138004548583588),(1452,77380661402821424854696098),(1453,9408956492909435797708),(1454,13577880060690558484528),(1455,8855513621256522236069),(1456,136354408882380),(1457,981897982156210240),(1458,13208440776058102145091),(1459,1585329197751574560),(1460,1657386792460812368),(1461,1261030437799796758),(1462,25502392427),(1463,972895730905170070),(1464,208915598377019),(1465,136354073321678),(1466,136353871487108),(1467,103366241058964),(1468,28412966877236173258014740),(1469,1135025313731870844),(1470,208915598417979),(1471,13208337187768711176199),(1472,10330559509787811454981),(1473,13208364209916567371863),(1474,1148557008368713906),(1475,210015244607582),(1476,1441255788969967648),(1477,12101532530699875459097),(1478,12101532540046328512520),(1479,108312969494662),(1480,114861382656092463298084908),(1481,257506036793989633953746812936),(1482,1108003718585270438),(1483,972895727079120967),(1484,972895723387936791),(1485,1720444884026376251),(1486,8892262985418631422092),(1487,14021056788617746849869),(1488,1153061709319823535),(1489,1139515171947372722),(1490,1589788262325731336),(1491,208915598630972),(1492,14905446628855839596585),(1493,9076883579334148505775),(1494,3837359668177857445896),(1495,31435650401713008196976648),(1496,9408947493957323702462),(1497,9076798001594171441302),(1498,108202698242201285109817351),(1499,8782892482311045848846658036858888),(1500,16980574414),(1501,15975263196342934249477),(1502,31435023095294520595759112),(1503,13245230641827243393032),(1504,1860056473280430142),(1505,186931137388612),(1507,999917878961037335),(1508,1720480069539577939),(1509,7674638256168252850309),(1510,1085481319381696648),(1511,77379554463060768196919446),(1512,633901773896662832675353378978),(1513,1477288986652753928),(1514,4686035998008270094368),(1515,12617996332616565071891),(1516,9408839397120100843670),(1517,77380661402831873436385442),(1518,122408425186410819356295234),(1519,119688342092277903713206338),(1520,176478126587936),(1521,1148557009912430780),(1522,1080987069898653895),(1523,176480140107836),(1524,1265564827913945120),(1525,29319919473846178935898120),(1526,1080983771162443888),(1527,64382900871881107077906564),(1528,3579091735399373209620),(1529,1860091657988292718),(1530,1080995317645164735),(1531,1148557009912176828),(1532,139654890217658),(1533,69823657410009289765077124),(1534,4686022494356415168544),(1535,1720444885033402462),(1536,8892267488468502978700),(1537,1121519467081941204),(1538,6493974569610130817159),(1539,1148554810352271576),(1540,1144046262788169902),(1541,959370086871089316),(1542,9076798002144061571143),(1543,1477290084553752584),(1544,2695489),(1545,1148538315999994054),(1546,9408961004756541432034),(1547,14020088513050138124341),(1548,131407076188294),(1549,131407277514886),(1550,4564077015301645584507787325751447),(1551,193521630584926),(1552,1585320401456799761),(1553,9445881522748464136354),(1554,3136185196506557620230),(1555,210564866326588),(1556,4612122919273859874848),(1557,7010550965915685666961),(1558,1860043277261791314),(1559,4169450606599229415441),(1560,74357424381469331744276614),(1561,15385147574503235821645),(1562,1612350795918622799),(1563,14093884491596093440062),(1564,202866405539872),(1565,34156213156237183216386080),(1566,7674638263316085088392),(1567,1085495068713197741),(1568,9408979025203304448222),(1570,136905037242564),(1571,911199133069215622283706105925),(1572,9076770979996407218326),(1573,815243901531111464),(1574,136904701427847),(1575,1540287703718486038),(1576,136905171460193),(1577,1531270608053510169),(1578,14093884491595489370191),(1579,56826646987983072070380302455355416580),(1580,272378244514564324466885181462),(1581,12654934865557425012774),(1582,1148557009912316094),(1583,38387564200843728251985937),(1584,38387564205347330027282440),(1585,1126036811544150194),(1586,210562181644356),(1587,136904700715105),(1588,1153061708514443439),(1589,172882219891452808143764372816120856649748),(1590,8301967182757513920662),(1591,9445881516150522241214),(1592,9445854489604888641748),(1593,1067452079008948356),(1594,77078097838972647616594086),(1595,1153061708313141438),(1596,1153061708514320574),(1597,1950091627557437460),(1598,1148557009912037549),(1599,77380661434359816385658904),(1600,1157562009271419044),(1601,77379554490087314904318097),(1602,9076770979996205965462),(1603,56494725401866777075387826720672481286),(1604,77380144848956864352092305),(1605,972894631594926228),(1606,9408852905719624155286),(1607,13208945174268498165830),(1608,1148554809748234456),(1609,1153058409979633880),(1610,140754200355032),(1611,136902083084328),(1612,9076798002144061571207),(1613,127006747730084),(1614,999917878962151559),(1615,1121518367436087431),(1616,1121528813937500375),(1617,1139543212446990500),(1618,8560307180278941778052),(1619,8744680027829260558468),(1620,13577312602188096593959),(1621,1261025489527685137),(1622,633902378359608698477062373582),(1623,999903581619535887),(1624,1130525566757953671),(1625,1153061706366836926),(1626,1153058410315055273),(1627,13577312605488242237457),(1628,1153045214564909264),(1629,1135039063399170237),(1630,9076798003793396162695),(1631,111225344864159681416273961),(1632,1153058409979502805),(1633,38387453493361538668937248),(1634,7674768869354546274440),(1635,8892253978219376681096),(1636,762659318182941565120581632004),(1637,851279296895164548),(1638,1139534961881407600),(1639,77380144848956864486310063),(1640,1108005919353659542),(1641,9076798003793396162710),(1642,8560307171481238175876),(1643,61147003104704681136571173945312116802),(1644,140199679279254),(1645,968378385436033174),(1646,32040297616812779986280454),(1647,98967322140813),(1648,96718677692073663508422681),(1649,981901280825409620),(1650,9408924944619749523601),(1651,1144046262788145329),(1652,1148522370530853014),(1653,9445854497302006997205),(1654,887308094182588581),(1655,71335183664430754255143077),(1656,63473212966837899587181743815665393708),(1657,886453928013460644046087454743),(1658,4686036005155297280032),(1659,1711437685778292789),(1660,981897982155882520),(1661,959366236768223379),(1662,9335133426783810166805),(1663,1711436586065240109),(1664,1017926228882333860),(1665,1153060608667312321),(1666,1878069767647412269),(1667,131957436235919),(1668,1711436586065338413),(1669,4169432588350617026568),(1670,1108007568553951430),(1671,10330613552982870097937),(1672,999917878961823879),(1673,1139538264241643693),(1674,999917878961578119),(1675,1044959372592316565),(1676,631423777755100336306609701014),(1677,14094316844858177626215),(1678,14093884498193632993367),(1679,193520556580881),(1680,131406002446470),(1681,74357498236005668575559814),(1682,1720444884026613847),(1683,1121526065091256533),(1684,1148554810352263394),(1685,8302034716959037333646),(1686,2576128491667288936085707345477676),(1687,9335174030110903443669),(1688,1013429776952729733),(1689,1153058410315260120),(1690,17114833121),(1691,9335174030110970544343),(1692,1121515609998917656),(1693,117661570228367),(1694,9187559531922454118424),(1695,13208337187768711299079),(1696,1134986279256858705),(1697,419242000493701092102178197566111518703622),(1698,1148557009912447198),(1699,13577312605488242499632),(1700,29319808824936074953621524),(1701,136905774579814),(1702,1008926177124515936),(1703,262470492369558261266127536146),(1704,4685981954812272091156),(1705,9076798002144061571219),(1706,122060287959187),(1707,1062977068563013765),(1708,77078245480485829779751074),(1709,262470492295739758674184388614),(1710,8707881132868618190980),(1711,9076870067985174806567),(1712,15973802153),(1713,117661570228361),(1714,1139548710609158340),(1715,117661570228375),(1716,609138438938087858917432672390),(1717,14093884498193834369086),(1718,10330559516384411435016),(1719,1544748417559986184),(1720,2535581007852476998544656895000622),(1721,38388006954236044213231703),(1722,12101532543345400348740),(1723,89464347790445215167488017),(1724,116561924366485),(1725,8707908162161353261224),(1726,7342619381939397869702),(1727,9187491977934352736390),(1728,14093884498193834369118),(1729,15089914069593136472110),(1730,15237582618667923464254),(1731,2576128492272046993798198600974340),(1732,122060287959238),(1734,11806353092076257017881),(1735,208915598770267),(1736,140754603163873),(1737,1121518367435964569),(1738,10920940892388331913241),(1739,126457663250599),(1740,18777597050402363529304283675741339692),(1741,96716463884617087231197205),(1742,59485062437019034444379781391863300100),(1743,13577312605488242360365),(1744,1585336895406874711),(1745,972894631594852505),(1746,3579091724402780667936),(1747,314473646385412919117069566022),(1748,14130701413602044952663),(1749,38387896287282400838008919),(1750,123709958054101),(1751,14905541226988472623148),(1752,67102983902946036691419280),(1753,7748766872050630666602952947974206),(1754,13208620918393929523270),(1755,13208422760010325221414),(1756,124826276857169123925016614),(1757,116561924366473),(1758,186922681139205),(1759,119989023840511190087385094),(1760,8296352310013454361379438493581316),(1761,9408875429213171417238),(1762,1324114368560160774),(1763,111230030337156604477898832),(1764,89464680084053315413131272),(1765,136904633532440),(1766,855786744276238478),(1767,1711473419906539573),(1768,17614360255192095367082413534394785831),(1769,9076843046387410583687),(1770,10920940892388331790341),(1771,11363487112520941248532),(1772,123315119627687931564097602),(1773,89464532510089730620424200),(1774,14610330271413866733609),(1775,837764099563708551),(1776,1139534963693559972),(1777,208915598770227),(1778,16979419232),(1779,631424986976067851716553605270),(1780,132506990731460),(1781,76473118397796776538341508),(1782,111225344855152482161532969),(1783,1013423179547705396),(1784,1135026966690889852),(1785,1035947774888738918),(1786,981897982156111924),(1787,15680241429891399876656),(1788,981897982156013608),(1789,633902378470293667068165660834),(1790,136902083084312),(1791,1711436585125814325),(1792,14020912673427993042980),(1793,14905446628856040955950),(1794,8264952076524132671509),(1795,1139543210030604452),(1796,72544367756494956485935254),(1797,633902377990588238711661789334),(1798,8855247886883912065045),(1799,1153061707239112815),(1800,16710631448),(1801,13577880060690558361617),(1802,382835106928304134),(1803,76170628652454438862200956),(1804,111225344837137533896097839),(1805,1062190940680720776838831611925),(1806,619027450555899340452879679642),(1807,15089819494548301324294),(1808,14093884496544566591535),(1809,16644235396),(1810,4868347825000959474973896247754804),(1811,72544367756494956485935258),(1812,7748497017140850126479068299509812),(1813,1139538264241578153),(1814,1384500),(1815,74357830281905344559308966),(1816,16644841678),(1817,626473529050466816413817733282),(1818,1117016417613070540),(1819,140204377366732),(1820,108203546882508916916019270),(1821,15680241429891131383856),(1822,14228693124),(1823,1044959372592316548),(1824,2150175607069896720337864199553028),(1825,3023169),(1826,28412966877232324765974536),(1827,15101182099),(1828,1661864000788758560),(1829,842272648067317908),(1830,815249400700108948),(1831,77078245480477032680243375),(1832,76171182117836391183908996),(1833,1914087021606387720),(1834,2150158273491163044391430960373764),(1835,5172633493308612027649046307143830),(1836,500916581740729790579666428359038732877872),(1837,9150269676428479438901),(1838,136904700387367),(1839,136349844816004),(1840,32039855016569794759639046),(1841,438269161913992367455987286096),(1842,38388006895679902000316438),(1843,9187523510829667180641),(1844,38387564205356127261220946),(1845,8892344070006422151300),(1846,314466089639728548515462455318),(1847,77380661380295732351074477),(1848,1107983376613425302),(1849,16644841695),(1851,9187555037126839615662),(1852,10323037394717444201683115529471369147576372854790),(1853,479136350120297425563032888821832329773060),(1854,140204511576175),(1855,8191129076934129139854),(1856,139104396042452),(1857,136354073247823),(1859,136352395419820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ea13dc735063d 0x3d437487871702 0x2c043b6898b01ee 0x2f8a4d1c40b084e) (w 0xc545ac8585142a 0x2a7e3018a2b98ba 0x2b962a3858d1bed 0x2f1607b805d1c89)) (q (w 0x32fc2e0839b0db9 0x362e02e81229887 0x7340ea8547036d 0xbe437e8daf03ee) (w 0x47419183250d7a 0x25ec39d870901ee 0x58c70d80c9019e 0x6de25e8681047e))) (q (q (w 0x4944808c2d0dbd 0x11cc0b1806d192a 0x25ee276843d1042 0x12c437184e117d9) (w 0x314409581270b56 0x1f46427854f0fa2 0x1dc45f6c98b12b1 0x24046fbc925185b)) (q (w 0x108c48e897b0fa2 0x2faa3e8c40b0d02 0x206a70dc16300da 0x10f42398c950dd6) (w 0x153c6384e4589da 0x13b4638c43d0846 0x39ee20586ea9ceb 0xfa470d82ad1c89)))) (q (q (q (w 0x1a0420584230fa2 0x39161568e0c8fa3 0x2f8c2b78a550b91 0x22c42708df294ab) (w 0x295450a831518ba 0x352c48388470962 0xfa411f8e751cf6 0x1a043e88e450a96)) (q (w 0x31f61798c7c8fa3 0x12d44278a9f1239 0x3a165f687b4953f 0x3a26620858b197e) (w 0x356c424858516b1 0x10945f181d500c2 0x262c18f82cd04fa 0x1efc3da873d0e16))) (q (q (w 0x58c4e84e8b997e 0x241c1aa89791d1b 0x180c7444e8f8d02 0xfa42a584b51d1e) (w 0x3444bc4e898d02 0xbd41148e8a9d1f 0x180c6208c5d0b16 0x344065871f1d1e)) (q (w 0xfa411f8e751d12 0x12ec25b8a9f0a96 0x1a0420587d1096a 0x16ac24e8df88fa3) (w 0x21aa54fcc510962 0x2a7e2058a9f0dd6 0x180c54f84b51455 0x1f44415887110ee))))) (q (q (q (q (w 0x11be2378c948fa3 0x23ea515c1810159 0x353254fc7d10952 0x16ac25884a9093a) (w 0x1f442a78511182a 0x16141854e75953e 0x31741148a1517c6 0x30b422084b51882)) (q (w 0x180c42188ef06aa 0x3812620cd350816 0x31042548d35855a 0x1f463e88e75153e) (w 0x386a54fc4a910d1 0x11cc64a4c4187d2 0x39a470d881a9ceb 0x12f44bd854b07d2))) (q (q (w 0x108c2058681055a 0x3a262a58e6892f7 0x310a4bdcc7112f5 0x1da436587b91bae) (w 0x1304213823f0eda 0x23bc2c683c30986 0x22cc2a58c711887 0x1f4431d897b11ea)) (q (w 0x39c24bdc40b0d02 0xd346f54e718382 0x25ee254897a9d17 0x1c2c54b81af1449) (w 0x10a459e876d069e 0x280a59ec06d0a96 0x3a4629c85370386 0x23f273cc0f71cf1)))) (q (q (q (w 0x15842b189cd1362 0x10f42118e749363 0x24fc6128930939b 0x368453e878506ae) (w 0x29f625e80d10816 0x38347028e891035 0x1f4463882ad0816 0x25ee254897b01a2)) (q (w 0x31c24e6c4a91399 0x27364e6846f88de 0xab44058e7912e1 0x15141e184c30982) (w 0x102c4e6886b06aa 0x25ec438886110da 0x11bc40549cd8fa2 0x39a454f446f81a2))) (q (q (w 0x2734237886b0a8a 0x102c3e8897b10e2 0x6bc54b890688df 0x3a34382834f06aa) (w 0x2b6c4bc823f02c6 0x1a4447d86810c76 0x18455c47d18cf6 0x12dc6ad8d4f12f7)) (q (w 0x264421284f10976 0x1edc3de898b143a 0x32c1f4840b0f6a 0x19ec74787d0939b) (w 0x3d46ad8aea8fa3 0x2f146a4812507ba 0x1b40b18e1b1cda 0x208254fc40b097a)))))) (q (q (q (q (q (w 0x23d454f8aeb855a 0x39143408909117a 0x2a7e23787d10d22 0xcfc5e2c64d1889) (w 0x1db259ec23f167a 0x2bc214805b10fa 0x5ec040833f032a 0x311428b8d7b1632)) (q (w 0x32dc1ed856f0ff6 0x102c7428cbf0b82 0x153c340823f0a96 0x73a43ecd510a22) (w 0x1dc4385898b15ea 0x6a45794af58ef2 0x88c1c685bd184b 0x5ac4d589f90266))) (q (q (w 0xf441e680571086 0x6bc57a844501e6 0x14e41a780571406 0x206443e858b0a6e) (w 0x18142a78511167a 0x8fc2a5867b087a 0x1a0434887d11aa2 0x35444598c430816)) (q (w 0x1f44348863b0816 0x2c6a111c6810a96 0x21f61ef83bd0b26 0x2a7c1118a7d1a69) (w 0x88e23787d10d22 0x380a3e8c4bd18d5 0xab440549ab846a 0x1a4443487d1153f)))) (q (q (q (w 0x21b4438867b10ee 0x11be111868108de 0x11bc3e8c0d1153d 0x285452a42238446) (w 0x12d4371446f905e 0x16b4093812b08de 0x10f464a8c5108e6 0x13b433d823f105e)) (q (w 0x11be3758884824f 0x12d4371c31318b9 0x49a237c89108de 0xfa4448854b0846) (w 0x102c340888b08de 0x11be2548882824f 0x124111885d024e 0x1a0470d89ea824f))) (q (q (w 0x295644583e9097a 0x5c6ea8a831095 0x24c41ab80b0802f 0x1c2c49f8dd51432) (w 0x162c6a387bf0f66 0x221c52a81b718a2 0x12f4340823f10f6 0x222c2a584ed1c4a)) (q (w 0x2174093846f0816 0x2c5a058c0490446 0x268c4c341278b5a 0x2a02111c1630816) (w 0x12c43e38e370b56 0x36624c3c62d093a 0x382454049a38b1e 0xc9252ac3130202))))) (q (q (q (q (w 0x65c13f4995932a 0x88e11186809507 0x2bd605889871241 0x27ca58dc4a911ed) (w 0x58c7468e1b087e 0x29524f9c3e9047e 0x39ec41184b502d6 0x2464460890d0446)) (q (w 0x2c6c48189210c5a 0x2234439804915ea 0x184c73842238162 0x88c6a88b1a967b) (w 0x88e05880491232 0x306060848f0841 0xb2e1388a590596 0x39f2247c06f1185))) (q (q (w 0x39ec4e68d47096a 0x2c6c2a588c1121a 0x18b448c8681047e 0x1244908af51206) (w 0x2c4446822310e6 0x24c1158d68939b 0x13745ec4093812e 0x29062748a40812f)) (q (w 0x2eaa57ac1931999 0xccc41b4bab8c26 0x2f663078d58906f 0x35c245dcacd1175) (w 0x1a340bc4c438abe 0x268e2b089a282f3 0x2d52049c2250125 0x15146d54b55860e)))) (q (q (q (w 0xf0e2a283c298d7 0x1bfa630c3df18c1 0x2e1c21746ff86ae 0x2d563458b54885f) (w 0x321a37fc3310dfd 0xa840584c718abe 0xc361868bd08163 0x24025e8c1a7049d)) (q (w 0x2c2643c54b0a92 0x1a40924ccd8556 0x13047304d4982be 0x17b42fc82989a9f) (w 0x35662678e349aa3 0x266c0ca83a71c0d 0x246433e857f0c9e 0x183c4c389030a8a))) (q (q (w 0x6f444689210c5a 0x2c122bfc90d0d02 0x23dc2bf84bd0cfe 0x208c3408223111a) (w 0xaa42548ccd121a 0xf3c6b342238446 0x93c16581ec8aff 0x2cf46898a371c66)) (q (w 0x153413585110c26 0x24fc492864f9206 0x10f403681250dbe 0x88c429840b0846) (w 0x33343408163097a 0x19fc62089188cff 0x208c0b18b7901e6 0x333449088f7097a))))))) (q (q (q (q (q (q (w 0xa7c111467f8d02 0x21cc14e8222930f 0x19fe66689870cfe 0x110c49280f30c9d) (w 0x214c2058423087a 0x19fe254867e8c9f 0x261e1278b350b79 0x204238bc1af0e2d)) (q (w 0x19f43168ba1061a 0xc346fb8902861b 0x88c33f88530816 0x12d46fd430d999a) (w 0x19f43168853061a 0x3334111867f1232 0x386c21f8e8c861b 0x33341f4829f1046))) (q (q (w 0x2c6c18682230d02 0x2c442ce467d999a 0x1bfc36e82188b3b 0xd040fb86b10f72) (w 0x12dc5de8b930dca 0x47c74687050976 0x58c70d89f300da 0x7de1f4823f0a96)) (q (w 0x18ec0fb829f1045 0x88c34088c1121a 0x2c6c666867d061a 0x9b20fbcccd10e6) (w 0x2bcc68b81b905ca 0x151448181a30a22 0xc340fb81bd0a86 0x3334429890d0846)))) (q (q (q (w 0x68e33f82230d02 0x14aa0dec13702a9 0x66c14141f78f36 0x9b6589861e8447) (w 0x6dc48c8a730c9d 0x208c0688163111a 0x21cc460890d0346 0x24620dbc681097a)) (q (w 0x68c446804914fa 0x23dc49081b7053e 0xa844e640498162 0x6de02480b18ca6) (w 0xa642a082c917b1 0xb2c0f681c10b5a 0xc36185860f0a22 0x6bc03683551509))) (q (q (w 0xc344818e2319b2 0x18b4211843d04d6 0x210448c82f110a6 0x2ddc0d381ab0d02) (w 0x68c062882305e2 0x21cc0248653139a 0xc5472741b7836e 0x1d4097430d89d2)) (q (w 0x273414f81b6862b 0x30520dbc0490ca6 0x193e288854f0b56 0x1240db80b111ed) (w 0x36dc4a740498952 0x6de3478c928163 0x122159c6030565 0xaa4024429d853a))))) (q (q (q (q (w 0x33340d180d11046 0x12414e888c8093 0xc6c0eb4049999a 0x75e1cf834c8347) (w 0xa762888cef0291 0x162c14c82f50cbd 0x3cc29e84050bfa 0x258450c8443069e)) (q (w 0x19f625e8613127e 0x1a5207ec0ff01f9 0x233a07fc6510b02 0x255408f45818952) (w 0x13aa33fc41301ea 0x1a4467544eb8832 0x21cc43288690d03 0x15e469384729023))) (q (q (w 0x1e443614841836e 0x58c03681250dd2 0x24740c584f48d87 0x1ba43c886c315b6) (w 0x58c31d806d024a 0x3a3472e87048317 0x62c361c23f02c6 0x62e21e84ed1082)) (q (w 0x15e44208ceb0311 0x6262a786050d1e 0x1602420c34f17a5 0xaec0c58049095e) (w 0x380c140418b862e 0x1942f182f90d7a 0x49432c865f01ee 0x1ba43658961023e)))) (q (q (q (w 0x13e433f87910f0a 0x218421e88770722 0x37e21c8c16310da 0xe4432784990956) (w 0x6242c5887107d2 0x18142a78811105a 0x10f40c5887310ca 0x222a0c5c5110092)) (q (w 0x1a040c488830d86 0x21fc42e86050a9e 0x12421e818b111a 0x12425788148317) (w 0x13e20c5c18b0723 0xa9c44d467f95a2 0x2046495811e8d03 0x62c02484af1401))) (q (q (w 0x1b41f48bea8317 0x12425788d892ab 0x2ea0c5c18b1337 0xecc27c40bb80da) (w 0xcc41998a188767 0x27ce0e081ec939b 0x36bc19089ab0645 0x29ce04881589357)) (q (w 0xf1c0564a7d89b2 0x146a568c09102b2 0x236256dc583068e 0x2c1625780490556) (w 0x12ac3e3418b8316 0x394c3724b138932 0x2cd66a4806907da 0x2bea5bcc23b1b5d)))))) (q (q (q (q (q (w 0xbd42c584050be6 0x19f42f089370cb2 0x258449f8613097a 0xc845bc8324880b) (w 0x17cc0ee8e028be7 0x17ce35e81dd9356 0x19f618582710531 0x1eba4d5c2670501)) (q (w 0x11ac64a4afb81be 0x8f40ea4b798d22 0x3c00983369727 0x2ef61a58347072a) (w 0x33407b811b0be5 0xccc22045f3818e 0xeec04e43338662 0x276223899d0fda))) (q (q (w 0xeee02f83571271 0xeea3f6c0f71b15 0x87449b43bb81ee 0x27604e899d0886) (w 0x1cec49bcd9b03a9 0x48c37286e70d62 0x24b45b5499d847e 0x17ca496c4bd02c6)) (q (w 0x13e419787910e7a 0x47425e83e9175e 0x16022f9c54b0236 0x17cc4964baf8092) (w 0x235c43288d3175e 0x285407f45f38092 0x52c0e08291052e 0x154c3478961080a)))) (q (q (q (w 0x58c16e84bd1336 0x28042f98baf097a 0x266c02484af1076 0x27207fcb050316) (w 0x338a04ec93f12c2 0x1784714414b893a 0x1e144b0893f0886 0x101625e83e909f2)) (q (w 0x7c2f9c54b11e5 0x3dc155800110ba 0x13e43c48a1d080a 0x101625e887b07d2) (w 0x220c2028163157d 0x1016024887f16f2 0x1014445843d0311 0x3fe07f899b0316))) (q (q (w 0xc9419082f71751 0x1b42a5899c8313 0x1cf438589368317 0x2aec21f84f8880b) (w 0x62c20287510f22 0x1b41f48163047e 0x2fa4091418b8a96 0x16ac2748d44925b)) (q (w 0x28545fb814a926f 0x19ec41d8ba1126e 0x3fc02484af11ba 0x12ac6fa40ff9336) (w 0xa4053414b8932 0x10442214937805a 0x7c00b44438982 0x8fc4ca40178a96))))) (q (q (q (q (w 0x3fc1c8499587d2 0x8fc12187ee81ff 0x266e15288a48723 0x230a4cec08b014d) (w 0xadc4544b058696 0x155c6034b79904e 0xa762a6829c9743 0x12340ac4baf8af2)) (q (w 0x2b460478ad102a2 0x1802034c0691001 0x2b7c0924bd3882e 0x25364a6837c95bf) (w 0x35420dbcd2f036d 0x13a46344bd981e6 0x31061fb87fa97d3 0x6e2649c30718f1))) (q (q (w 0x15144354ccd8aa2 0xbf2671cc8710e2 0xc8a677c4f507c6 0x1ac5c942318462) (w 0x8c617c82309727 0xf0a693c24b03d9 0x7821e1cc6b0bc2 0x18c4894c6b843a)) (q (w 0x356e0318aee9a5f 0xece4b0893f0765 0x166e32c821d0b35 0x146c28e85110ab9) (w 0x75419f856f032a 0x9040358b310b92 0x35a635787409663 0xcea568c24b15a1)))) (q (q (q (w 0xf8c1c24d71801e 0x36662c68d249b17 0x366e2af85611b8d 0xdf41bb801b0689) (w 0x36ac39f82fc9b57 0x33406386be9b57 0x371e088833a9b6f 0x196a565c3551595)) (q (w 0xbdc4564df78b32 0x38262ef8a869bf7 0x111a712c1110531 0x2f5a719c0f706ba) (w 0x26f46ce4bd78826 0xd7451e4d9d86aa 0x12d44924e3581ee 0x2ac02286469c8b))) (q (q (w 0x70c7124e4f815e 0x6ac1a5851a9c4b 0x1a3c34b88a49ca7 0x24fc4e58d9c9cd3) (w 0x17c03287851b3b 0x39b61aa8a2309f2 0x13e2738c18b1d19 0x8f41f5806b1252)) (q (w 0x1c5c512492982ca 0x1b9437386b10e76 0xf3c2d94717847e 0x354422e82270a6a) (w 0x183c33986750bee 0x140424484b29ceb 0x39e6057814d0742 0x366e48483e91b35)))))))) (q (q (q (q (q (q (q (w 0x1a0c4888a5d1211 0x29762b2855f0cf6 0x2fba73dc8f102c6 0x1164004800f0026) (w 0x10542308c8b09ba 0x34446987431062 0x11844f34bef818a 0x1cc406888d3082a)) (q (w 0x4240878117103a 0xab440e49e7818a 0xa8444389e717de 0x279e48a88e30c2a) (w 0xa9c6488e7b113d 0xab440e854f192a 0x24243618a5097df 0x119447885111a52))) (q (q (w 0x21b4156881d17de 0x3242361c9150556 0xa844434bef88ca 0x238c4f386c31cf7) (w 0x1cc2361c8fd121a 0x279e00780090026 0xc2c62e88b109ba 0x185442484b118fa)) (q (w 0x2abc488816314ba 0x1ba4202812498fb 0xfa411f8b690f7e 0x58c2ab890900da) (w 0x31f4469871d0a86 0x221c44f816314ba 0xaac15082a710da 0x20744718915121a)))) (q (q (q (w 0x2da6153890c94bb 0x129400780090e61 0x134c30a8d5519a6 0x23c4232890c98fb) (w 0x21441e78c7c9cfb 0x214659684d30c2a 0x2fba63ec2a11219 0x272c292890d0a86)) (q (w 0x31f44438c170f9e 0x2cb41a788511222 0x15842b2855f1cfa 0x23c45b4889f0ac6) (w 0x2da64a28c1690a3 0x39f620a845f08a5 0x238c52e811510a1 0x2432361c6c3122a))) (q (q (w 0x1b0e3618851855a 0x2d3252ec4ed1bc9 0x305c73d4b4d8b42 0x8fc2e087b5128a) (w 0x15842b2855f10da 0x37962a289110556 0x379447e835f1b11 0x32e26c4c90d08ca)) (q (w 0x362448483f30d36 0x2434153889f08ca 0x36262a785369973 0x29764718a5d1971) (w 0x327c60e834b0e61 0x212420a86cf1cfa 0x258c60b46cf88ca 0x221c44f82f50cb6))))) (q (q (q (q (w 0x17fc15082a719b6 0x1cc408b8d111932 0x18542b085650abe 0xeb428d48499aaa) (w 0x221c0688287032a 0xb5c3ed86cb0542 0xa9c443889f182e 0x17ec4f383490542)) (q (w 0x212408a883919a6 0x11946aa86cf11a6 0x244430a85650abe 0x1b0c428881d121a) (w 0x1172367ca5d11c6 0x12944f3484986d2 0x135452e86cf092a 0x45422c44a591c6))) (q (q (w 0x1b3e30a841508c2 0x29424b1c98b0859 0x2c0c09249e782c6 0x25fe1f4897e94bb) (w 0x45422e8409084d 0x262c3c884f5096a 0x279c09286e10dd2 0x1b436788d301a2)) (q (w 0x221c30a82ab10da 0x2abc52846cf921a 0x27fe4ff8426983b 0x1a7c4dd898b059a) (w 0x21b403681250dc2 0x221c46980d10556 0xaac4e8886c9973 0x30744888cb91212)))) (q (q (q (w 0x4543a188d301a2 0x27461a78887096a 0x27442b0856517f9 0x159648686cf13ce) (w 0x1b3e11f85471629 0x15924e8c0d1023d 0x207425288f118fa 0x129647186c310a2)) (q (w 0x159647c869b1235 0xa62361c54b1a8d 0xe742ba48518212 0x2c5612a81ec93cf) (w 0x171260ec16509f1 0x64c3004c7d9c86 0x15c14c4cb98322 0x21fc02488809a23))) (q (q (w 0x260e26689829bcb 0x35ea721c2a710a5 0x27ca102c517040a 0x27ce2888541031e) (w 0x39ee1e2800f06d1 0x22e2641c4d11905 0x1b45d245ed8bda 0x12fc2c9865e9173)) (q (w 0x49400d842c974b 0x262c3c886e9019e 0x15146ba4e7d8f0e 0xdae227836a9aeb) (w 0x113e08b810f066d 0x58c11b82d90ad9 0x9ac71182988adb 0xb641688d2c9d0b)))))) (q (q (q (q (q (w 0x7cc5be8ac49d13 0x18142888d889d1f 0x170c02b859e9b13 0x167e16d8a8280af) (w 0x109c01c801b106d 0x6e08f8125085a 0x28b620e82731459 0x2a0e19c833b08a5)) (q (w 0x2cc2749c69b1929 0x1e9c2bb4b3187da 0x12f41e145778782 0x2f065e087329d2b) (w 0x2ffa74bc54f0a31 0xfac5114e679cce 0x3a6e16b831e9d33 0x111a74ec23f1371))) (q (q (w 0x22fe49f8a3d117e 0x2ffa74fc15f0f19 0x13044924ea1896a 0x64c29e4ea38822) (w 0x13746fa4ea5831e 0x155c66a4ea789c6 0x3aa624b839499ab 0x1d62755c2ad10a5)) (q (w 0x3aac4044ead847e 0x5262bc81489013 0x3aa2755c4151971 0x346914ea9894e) (w 0x3aaa691c193031e 0x1c6c2624eab8c5a 0x3aae3068eaa8e37 0xe52757c5830a35)))) (q (q (q (w 0x21121cac4dd09c6 0xf5c68c48458c5a 0x34660ac860d07a2 0x230a6dfc0cb1b7d) (w 0x12d46064eb188d2 0x17dc2d28848981b 0x212630686730cea 0x1fe2759c3c506d1)) (q (w 0x3ea3fcc193031a 0x39246a34eb58082 0x2aec60883229c93 0x36ba608c163047e) (w 0x1c4614eb797ba 0x392275cc00d0022 0x3af61558ebb9d5a 0x3400380110a8a))) (q (q (w 0x216a75fc80902c6 0x1b8e25a84bd0dc6 0x3400380111d79 0x35142c5880902c6) (w 0x151442984b510b6 0x3400380110f1e 0x3af42c68ebe9d7b 0x4400388530f1e)) (q (w 0x30443ac4ebd801a 0x14e42a08555069e 0x63c00680070022 0x3aea75fc8090326) (w 0x1c00885430aaa 0x15564048163001a 0x18b4159844b1971 0x15547528a750897))))) (q (q (q (q (w 0x181c75e8ebf0b16 0x442dc86e30f02 0x214c0f4800d000e 0x3a94225885a8dc7) (w 0x162c2aa865f1a46 0x3572225c6051d7e 0x16cc2df83870ade 0x64c0c685b90b16)) (q (w 0x443c7854503d2 0x2fda0c9c00d000e 0x64c6a283951712 0x102449287811d56) (w 0x216c301862d1972 0x1ee4225878f186e 0x1e2c39e893f12c2 0x1b8c27c87910f0a))) (q (q (w 0xfa400680070022 0x64e429880902c6 0x441588ead1b19 0x20bc404800d000e) (w 0x20243c8873d19c2 0x64e0c9885710a6 0x7a673882ab1055 0x298a158c2a1105d)) (q (w 0x64e40481630326 0xbd40c781911729 0x3ae442386050323 0x153c69143958326) (w 0x3ae44238605072a 0xd540f482b0872b 0x7a61ca8eb91012 0x7a43c086070321)))) (q (q (q (w 0x3ae40068011000e 0x45466d41918326 0x64472188328327 0x7a63dc8cd68323) (w 0xac61a085711269 0x2a5c29c8c9114e9 0x1eba1cac6050a9e 0x20ec3ae8857155e)) (q (w 0x2024008800d000e 0x210c25182a71342 0x12a4421444b8322 0x33620c8c44b0322) (w 0x644461444b822a 0x6460068011000e 0x114a2aac115130d 0x230c2d9c60708ca))) (q (q (w 0x64419d833909aa 0x119c08189c88dc7 0xce47588458908f 0x230a49ac1910676) (w 0x259c49a89c98c0e 0x1b8c6a6816319f2 0x6441c4838d0726 0x3ac467c46e3887a)) (q (w 0x259e273845c926b 0x230a5c4c67b0e39 0xce436c4d5d8542 0x3ad236cc60d0676) (w 0x2aec50b81230192 0x2e0403689550a96 0x28741558759047e 0x1e443c486e90e16))))))) (q (q (q (q (q (q (w 0x35343ad83e909f2 0x116441c84b508c2 0xe4c196811508ba 0xcec1c4838d0672) (w 0x181c371843d0322 0xe2449a86e39186 0x24d60c88393071a 0xcec19c810308b1)) (q (w 0xe341c486e319f2 0x272449a81910726 0x32406786bc8dc7 0x14dc11385b4926b) (w 0x118421d49558a7a 0x2e060368d6c9393 0x1b8c5b182a70f8d 0x6441c98389071a))) (q (q (w 0x35b61538b628dc7 0x1e4a2d9c4d30b65 0x1243af87af155e 0xe4c1c486e311ca) (w 0x1d741568191071a 0x2cba721c2a1054e 0x128c3ad4b2f83fe 0x11b46d14eab9c86)) (q (w 0x1e4c7388d6c9b47 0x153c3c783551b46 0xcf42dc863b146a 0x3aac6a6833b066e) (w 0xaac3ac86e311ca 0xa843d78e430eb6 0x6441c9838d0712 0x1d7473887929adb)))) (q (q (q (w 0x1e3c1aa82a7055a 0x35b43af8deb0a9e 0xaac3ac8eab1a9a 0xcdc19e82a10f5e) (w 0xe241c686e311ca 0x2e0a1c9c1910726 0xe4c4614d6d8b1a 0x11162f084448727)) (q (w 0xd7c30084910025 0x21bc0924da38a22 0x153465d486f8246 0x6ac7298b770a32) (w 0x23626f5c5110696 0xb1a589c0491626 0x2c4a721ccfb0832 0x18c40f689f30b5e))) (q (q (w 0x1aaa755c61310a6 0x2c4c32885ab0942 0x150429e854d0a26 0x3aac1d188c30386) (w 0xa240d381ab0a22 0x93c7424b138c26 0x3aae0e18e8590a6 0x2f4a756c1ab1186)) (q (w 0x152c48c4bd38c66 0x10945298d749d63 0x37140cf4d758816 0x1abc35e86f30dfa) (w 0x48c01e801d01ea 0x1b450b81d5024a 0x2362379c23f0a96 0x1bf6411888d01a2))))) (q (q (q (q (w 0x14ca359c0c70d65 0x1dac14285e30bd2 0x14ce0b2878c850b 0x1dae4dd89451c01) (w 0x1e36032805f1b39 0x2d32496c06d1259 0x81c0c34d9d86be 0x24820c3c1e303fe)) (q (w 0xf343bd4aa7954e 0x126c25684590e86 0x10540b1812301e6 0x182403686e11532) (w 0x1dee54c8920879b 0x12bc49182d70ed5 0xf343bdc77b1b8b 0x23ec4138877032a))) (q (q (w 0x1dea1e6c9210946 0x33bc27d477b832a 0x2bbc06380f7151a 0x22a40b181250246) (w 0x1dec3708787054e 0x232448a83cd11da 0x23ec413887700da 0x2b7a1e6c9210946)) (q (w 0x61a3bdc16305ae 0x1dec0c5891d0aae 0x1b40ca84af1246 0x11844768c450c36) (w 0x6b421b8207104e 0x22a425188fb04ea 0x2f344024aef90ee 0x12b439a80090a66)))) (q (q (q (w 0x62c48e8dc50936 0x1b447d877b05ae 0x12bc491418b904e 0x2bbc013802b0316) (w 0x22a423088ed0946 0x292015c877032a 0x62e0bf80af0796 0x1dee531876b0f0d)) (q (w 0x1452015c2a70055 0x33be2ab8aef8af6 0xae490802b0799 0xf361f5821f0a65) (w 0xaa6e2c23f1d35 0x1c42015c921055a 0x2722388c4bb07ba 0xbc4e44e01882a))) (q (q (w 0x2482017c4150066 0x2374553802b0556 0x14dc1e984528057 0xf4c22a49c98c22) (w 0x2e5c2784aa7879e 0x126c0044e9b86ee 0xd7c56c4eb5895a 0x53c0574ad98c22)) (q (w 0x84c0f04eb98152 0xf945d3875683c3 0xd1275dca8d07be 0x132c6694ebd8732) (w 0x3a5e2888e969d7f 0x9b2760c4df1779 0xd9a136c5570d1e 0x2cb21b3c5111a96)))))) (q (q (q (q (q (w 0x19cc33782950a5a 0xa5433a4d4b89a6 0x2cec2d98c1b1d87 0x352c2d9c5f71962) (w 0x134c23286850c12 0x119434285b29a97 0x2a9c73b45b389a6 0x19cc3378311052a)) (q (w 0x1a143048d4b0b66 0xc465f784d308ca 0xc4c07d80371091 0x3cc21e86831052) (w 0x1b0c63583228b67 0x139c2d9888b047e 0x58c443887b0ca6 0xfc54285748b67))) (q (q (w 0x1aec54687a3007a 0x188c118863f1d1e 0x221c43d85b31122 0x1b40b181f316fa) (w 0x22342398b6b016a 0x39f439e86e90f72 0x108c08c87910f16 0x25144c5816309da)) (q (w 0x8c45ee87148b67 0x15ec2ac85dc9a97 0x2f5625e8bd49cef 0x15144428511139d) (w 0x37d2762c02f0a86 0x3b1e24183c70742 0x37d2764c1630cfd 0x218a765c3fb07ea)))) (q (q (q (w 0x22c2766c16500d6 0x19ec301814b0626 0x19ec563414b911e 0x16c46a24ecf8626) (w 0x285424e8df509c6 0x37944178be30962 0x2d62768c88f0296 0x3a9c62e8d450452)) (q (w 0x180c41785830b0a 0x223c0a58de50cf6 0x12746fa414b9da2 0xd3c4e382989da3) (w 0x271e2938525035e 0x223c21e84af1bc9 0x3b561a084249da7 0x253c5cd85e11366))) (q (q (w 0x1e1c3c2898b12c2 0x30ec27d823b046a 0x330c25f88b50a8a 0x30025cdc3e90b1a) (w 0x3b5e0418cc387fa 0x295e1f58a571a91 0x2fec089810d1505 0x1fd41f48cbe9db3)) (q (w 0x3b6e44285491116 0x21742a58c671875 0x3b7644583e90556 0x3a6c19f8bc51929) (w 0x1edc3de8a1d1322 0x11a40818c67197e 0x223c76e8163101a 0xfa42a58ed31102))))) (q (q (q (q (w 0xaac42e888b047e 0x16842588ed0978b 0x2afc4478bc518a2 0xd3c55d89ea957f) (w 0x3b4c440811508aa 0x20325e2c2ab10ba 0x13945e28469106a 0x28744c8849d1bea)) (q (w 0x160c76d87b70f7a 0x52c448857912d2 0x3b4c44082ab10ba 0xa9c43c8abf111e) (w 0x2f162c68c3a92d3 0x22142a483e9047e 0x319e406816310ba 0x12741258ccf1be9))) (q (q (w 0x28541e684b10fe2 0x222c34f8557059a 0x11a4406816318ce 0xaac42e882f08c2) (w 0x2afc4478ed31102 0x52c44882a710f2 0xab4633496992d2 0x25a41368c679116)) (q (w 0x21e455f888f0556 0x9b60a58891054e 0x21e4136868f18cd 0x52c448888f054e) (w 0x37d20a5c2ab157e 0x74a136c3f307f2 0x52c2374969847a 0x129c6fa414b911e)))) (q (q (q (w 0x11be0c084971906 0x27c08a8171195d 0x1efc17a84b50daa 0xfb465b89d912de) (w 0x1fd423787f102be 0x1b411f83111122 0x187c442855b10ba 0x20340a585b9192a)) (q (w 0xc4643c8607055a 0x5c458f84a71bdd 0x2212188c3111116 0x6a4640446f992a) (w 0x17ec1b0824f1506 0x115c22a87651bea 0x129c2858ebf0ab7 0xf6c6aa8171022a))) (q (q (w 0x20bc3e2896f0ade 0x1fd423286070296 0x8fc44285470b72 0x11ec2ad47c590ba) (w 0x355408a84a70a16 0x15bc2b883db0e36 0x1ee42e085c7077e 0x221c43d882f0fca)) (q (w 0x181c21e814b09da 0x151c2dc87f508ca 0x1f1442e823f110a 0x365c14c455b82e2) (w 0x11540ac85ff07a2 0x5c417a811508ae 0x1f142ad8d6a8f8b 0x221423286070296))))))))) (q (q (q (q (q (q (q (q (w 0x159e1e885668ab7 0x1f163c289611c51 0xfa40a5862309e2 0x52c31187c49507) (w 0x2afe3a7852a8f8b 0x13c2633c5491576 0xb841954a47948e 0x320e06082c69903)) (q (w 0x2d52657c2a71119 0x2ec5314b5589ce 0x333e1208d768177 0x37d26bbc4e51d81) (w 0x8e42e44def826e 0x127c6fa42398a96 0x36763088d9c9c53 0x2ef46f4c57b1bd1))) (q (q (w 0x204640884fa9d37 0x38a2265c4cb1c51 0x117c20a8ad90926 0x304c65e836895b3) (w 0x45430a845c86d3 0x19402f8a8c9827 0x4540b78154997b 0x24c400f80d49c53)) (q (w 0x24fc21384250882 0x13c43c387851316 0x280a06ac40b097a 0x54a02bc5c300ae) (w 0x5ec03f814501fa 0x170e0818cd281fb 0x54a713ce270cf1 0x3b0675980550116)))) (q (q (q (w 0x3b461ac83531cc1 0x1fc41218c5f08dd 0x141c1368ecb1116 0x21e4156880d0a02) (w 0x90e24b888d195e 0x187c62fc5430621 0x223412188810c0e 0x90e2808507195e)) (q (w 0x32ca280c4971105 0xe842808df50626 0x220c12188910a0e 0x187c2ab8cac8487) (w 0xe3c2438603192a 0x25a280cec7111a 0x217204bc34f022a 0x32b644685078556))) (q (q (w 0x25c65685491715 0x22042008829110a 0x13b41c7880d14d6 0x126c3c48a1d0742) (w 0x14041ed84fb1d8e 0x3f204bc88d0486 0x4a4201814d0142 0xc8416680970256)) (q (w 0xe8427d87910e7a 0xbd42808489071e 0x3b1c24386030ce6 0x22341ed8caf10f2) (w 0x27aa04bc24309da 0x32bc43c809702c6 0x304a04bc88d0486 0x1b42d98341181e))))) (q (q (q (q (w 0x1e2450e82ab10ba 0x118427d887f0f0e 0x52c2428ec707b6 0x32bc43c824302c6) (w 0x45466940a1911a 0x223476386070142 0x24c424d887e8143 0x28c20140fd897a)) (q (w 0x3f4079815502b6 0x24fc4b0892f05ea 0x220425e84f70f0a 0x3b1c1ed81630142) (w 0x21e412184ed0742 0x2244244838f195e 0x286446814b012e 0x170a07ec2ad1019))) (q (q (w 0x2202094c60708d2 0x126c43f812901aa 0x25c44880a1101a 0x22341218ec707b6) (w 0x28607e888c812f 0x181c230841508a5 0x1fb443788f281ab 0x3144442412b80da)) (q (w 0xaac42e812b0a92 0x1e443c486e9143a 0x58c06a888109f6 0xf241e284230142) (w 0x21ec04b8df50966 0x18ec1d08ec707b6 0x22340a5824309da 0x279a04bccaf10f2)))) (q (q (q (w 0x342431f83450ae2 0x1abc2ef87a50e82 0x17c032878d0d7a 0x1e1c4a28a2106ee) (w 0x24fc4de8789143a 0x4ae0b184fb0f0a 0x1aa41e5816d13ad 0x98e1d0840104c6)) (q (w 0x55209fc3cb027d 0x100c244815b0146 0x24bc17a813f1bea 0x98c3418891097a) (w 0xe847638b6b01e6 0x1ba404b84ed0c76 0x13ec3c289610f22 0x52c121816307b6))) (q (q (w 0x141c6578879111a 0x12ca050c0a1111a 0x2f941c780a381aa 0x28a09fc3a10802) (w 0x28e1d0838f078a 0x173c0b68c511d81 0x45422e84890806 0x37d42428097027e)) (q (w 0x18ec12184ed0146 0x181c1d08ec70296 0x25e0508881111a 0x16344e589611b65) (w 0x137c2728df48143 0x114c1a785248147 0x1d8209fc4090bca 0x90e2d284e30c1a)))))) (q (q (q (q (q (w 0x67c1a1801d0851 0xf2e2a68d9c84c7 0x267227bc59b0cb9 0x5b42aa450180de) (w 0x12fc1ee84f08aab 0x16ce04b850a8b37 0x170e06788370849 0x165c492890b0ead)) (q (w 0x3a45a745cf897a 0x132e26884ca81d3 0x115c1a784b51445 0x120c5de476188b2) (w 0x12c3d780db1c02 0x1d0c0748459190a 0x118c20a888d0c0e 0x26d44cf40db8206))) (q (q (w 0x118c08180db0846 0x150c657831081b7 0x4543a140e98e3a 0x52c311897e8623) (w 0x11bc657887902c6 0xc4425a8cc11116 0x36c40680e91106 0x32bc56c86a881d3)) (q (w 0x194c0a5863b01d2 0x21e4155855a8623 0x3a465786a91116 0xc44329814b0c76) (w 0x32bc32986a90996 0xc46074814b0c76 0xce2265c0ed15f5 0x35464f8743016e)))) (q (q (q (w 0x49403685068f1b 0x58c27a87910dd2 0x132a437ccaf10f2 0x31443784b5193e) (w 0x1a6c44180db101a 0xce2074c0e90622 0x35464f8743021a 0x10ec1a580a3105e)) (q (w 0x223420a80e91916 0x26cc16c82fa81d3 0x19745ff821d0c56 0xc463a9872d0c46) (w 0x2e72265c73f0689 0x300458a472d8102 0x32aa39fc07f1796 0x2446f7486f82c2))) (q (q (w 0xdea485c15902aa 0x2aa498c37d1d7a 0x1184446497f8116 0x5b405240e981d2) (w 0x2fbc3428c5e933f 0x306c30c8ec2936b 0x144405e866493cf 0x3b1444287af18a2)) (q (w 0x380419f83770a8a 0x1ba450e811f018a 0x298c1f487910f12 0x105430f8c071116) (w 0x224430680db101a 0x279c079846101d2 0xd3c4da888302c6 0x35464f874310f2))))) (q (q (q (q (w 0x20344468caf08c2 0x2f6074889101b6 0x16d206dc06b02cd 0x154471540e98452) (w 0xeac1a641678a22 0x33435949e7805a 0xece25e83b28d67 0x5b412382ff1b99)) (q (w 0x74c2c58d5e85ff 0x542535c23f197e 0x9c409a82990cee 0x18ac10e8b1095b3) (w 0x1304692892f09ee 0x36d45ca462b8c46 0x115c22a85ff069e 0x107c4fd4afb822a))) (q (q (w 0x27ee14b86c0883f 0x2c5c588c2290531 0x1f2a58ac6130382 0x107400585111a42) (w 0xb2c1448e3e97cb 0x10642fb80050a22 0x2f9429c42cb883a 0x144430982cb0526)) (q (w 0xf3c0878a028597 0x2c3e585390532 0x9ac1658601058a 0x345a20cc6130a22) (w 0x10644fd80e10516 0x144430982cb058e 0x82406e828c858f 0x7040f681a70a2e)))) (q (q (q (w 0xb1c008826b0a22 0x145c2be80e88597 0x18040f6828b0cda 0x2dc05c8b150532) (w 0xf3c163801104d6 0x144416585390f96 0x82414640b78c26 0x2c5205cc1a70a2e)) (q (w 0x2dc05c81ed0216 0x9ac2888011058e 0x7b42108b42816f 0x345c2be838f051a) (w 0xc0d585171406 0x15e471e85148413 0x1541b18b150b6a 0x184c0e187cb0a72))) (q (q (w 0x1e02163c51104d6 0x2dc163875b0092 0x6440a4884e858f 0x280c3e54149831a) (w 0x28dc0e08b170b5e 0xc0d58d17051a 0xb1e1358511058e 0xa342c482e503d9)) (q (w 0x145c68b83490172 0xce40d582090a32 0x14dc58b818f0386 0x9ac28886130a72) (w 0x28dc70e418f816e 0x18b42d6830b0182 0x144468982c7170a 0x2e2104c18f04d6))))))) (q (q (q (q (q (q (w 0x9ac28881a71a2e 0x18042428420858f 0x1f2c02a8299058a 0x9ac28886130386) (w 0x7b405b8d5d016e 0x121400442cb858e 0x162416185a10c02 0x145c68b8349051a)) (q (w 0x7b416581ab0a32 0x63c13585110c26 0x1f2a104c2c70412 0x7042d78b151ace) (w 0x63c13585110412 0x2bbc007418f9342 0xb143008417177a 0x14d450180550532))) (q (q (w 0x2eac61f81ed04d6 0x184c0c78d230a22 0x70c56e42098b42 0x14644e783368597) (w 0x106415082ca8833 0x2dc104853d0386 0x184c0c78d230a22 0xce40d584188413)) (q (w 0x144429c85370386 0x184c0c78d23016e 0xe4e1c9877c8597 0x146229ac4190356) (w 0x18040d380b9086a 0xa6453a866d0616 0x70c3e58055162a 0x2dc13585110a6a)))) (q (q (q (w 0xb2c309818f1a46 0x357205cc2cb0412 0x2dc20c818f8356 0x374a104c9a10a22) (w 0x1622165c61306ca 0x145c00482e50b42 0xc45c78349051a 0x146220cc511066e)) (q (w 0x7b454d8419031e 0x14dc75281c1058e 0x2dc13586130a7a 0x144405c82cb0412) (w 0x38bc3258588831f 0x106c0f686010382 0xd2414680091536 0x6ac28c85171a2e))) (q (q (w 0x9ac30982c70672 0x14441658209016e 0x2de05c818f06be 0x1c0c687f91949) (w 0x2e41658209016e 0x64442740b78a22 0x160c18586388173 0x63e1c582c50b0e)) (q (w 0x28b2104cbd10a35 0x153c48c428b8516 0x2792163c0b70a9a 0xd2475744198836) (w 0x259221ac1ab0012 0xc8c18f815d059a 0x1b41bd87510e7a 0x22944118873047e))))) (q (q (q (q (w 0x28aa29ac33f13ce 0x14d410443fb87f6 0xa7c66d858305ea 0x1b8c08780130536) (w 0x14443098419086a 0x15442a7854304d6 0x14c41a7854d0172 0xb1c1af8365016e)) (q (w 0x14d60d38e4c8413 0x180409c86390616 0x107406e86c119b6 0x9ac2888613021e) (w 0x4e605b854d0172 0xa34176824f1729 0x4e419c81ab01d6 0x153405c826b0c26))) (q (q (w 0xe2c1b280b70a62 0x32ec28d41398412 0x1b06176824e8c97 0x282c465475b8172) (w 0xa343ad8b948f97 0x184c0d5851b0062 0x14c42a6826b0a22 0xa2c28d4031816e)) (q (w 0x1b8c1a6841d1b46 0x9ac28886130062 0xc609c82c706ca 0x32ec14680dd1af9) (w 0x9ac09c80310a26 0xd9405b854d0172 0x153c46c40318412 0x5dc0534139816e)))) (q (q (q (w 0x98435689e70052 0x32ec11686750a36 0xb0c1788acd0c72 0xce40d580eb051a) (w 0xe3c1c382c90172 0x15450183c507a2 0xa24178864a8413 0x1804085820884c3)) (q (w 0x154501838f017e 0x153c1358511052a 0x1534298852d0aa2 0xa6c0188613016e) (w 0x374130828c817f 0x2c5018387069a 0x5c40524209800a 0x80410588f71002))) (q (q (w 0x22947428c11166a 0x153c2a1882310e6 0x14c414f834f0aa2 0x80614d8613016e) (w 0x82e09b84cf1a55 0x2fc14c82f50401 0xce4028804b018a 0x14c4018820901d6)) (q (w 0x2e4288826b0c26 0x18e2100c0b70a9a 0xb14474804919b2 0xd341c584210c02) (w 0xa6407582010a36 0xc409c8209017e 0x15342a786130a62 0xc6288826b016e)))))) (q (q (q (q (q (w 0x2e401886c10519 0x14c405f82990a9a 0x2f441358613016e 0x14c413580bf0532) (w 0x184c05b854d0172 0x2dc2a7854d1232 0x15408583388063 0x6ac0d3824f0532)) (q (w 0xd2c13040bf84d6 0x280c1c3810b0672 0x1444187829900aa 0x14c4309803104d6) (w 0x2b3405b854d0172 0x4e605b854d0172 0x14c413580bf1815 0x184c05b854d0172))) (q (q (w 0x49209cc1390062 0x2fc28d42018e2e 0x121c1d68008817f 0x63c05f42099ca6) (w 0x33ec66d8da3068e 0x18041048339021e 0x4e41b2835f082a 0x144430985310062)) (q (w 0x2dc2a680b904d6 0x12ac27386388063 0x139400940bf8922 0x390c22e8491017e) (w 0x1804018810f19f6 0x184c288826b082a 0x4e6371877c817f 0xa3432483ad1975)))) (q (q (q (w 0x3a20c7c1ab1ca6 0x150466d83d30cd6 0x184c08b81c308ba 0x63e078818e8413) (w 0x8240c780bf0271 0x144430984150c02 0xc405b854d04d6 0x69c177828c817f)) (q (w 0x27cc0e08b108273 0x2e4135861303da 0x63e01880b70a9a 0x3841358e430a6a) (w 0x38608585110c26 0x82631c838f0b69 0x1f1a130c26b0a69 0x27cc0f68adb0b5e))) (q (q (w 0x18bc31881391626 0x2e413585110c26 0x2fc47480310a9a 0x3a12145c0b70a9e) (w 0x16b431c838b1bd6 0x184c4f981ed0a5e 0x153c2a680310172 0x3ab414642c5816e)) (q (w 0xa2c13082c50586 0x180407080b70a9e 0x986309851104d6 0x35c2145c4ad1975) (w 0x146c145843515b6 0x105c5de80b90512 0xa340d58dc68517 0x63c0f685af0516))))) (q (q (q (q (w 0x9ac288861313e6 0xc405b854d0172 0x3892145c26101c2 0x372447342c58c26) (w 0x69c68042c790ce 0x16d418582c48593 0x184c0e1854105df 0x2dc2a680b904d6)) (q (w 0xa2c0f583870062 0xa6c28883470592 0xcec0d58e4a8673 0xa6c130828b0672) (w 0x2dc2a680b904d6 0x14441a382c901c2 0x9ac0f582ee84c3 0x4440c741eb8172))) (q (q (w 0xe240e1854103d6 0x2e4309826101e2 0x38401880b70a9a 0x14441a382c9070e) (w 0x3c5e980e883d7 0x2c4c51b8c0a81d3 0x2e414d803104d6 0x153c2a680bf11d2)) (q (w 0x128c47b40bf816e 0x1fa439e8d8d04c3 0x2fc48f86230cb6 0x21cc48c8921047e) (w 0xa6c45280e90b56 0x154413582f50452 0x15042c581eb0a9a 0xc428886130386)))) (q (q (q (w 0x9ac16280b70a9e 0xa7c05b854f1046 0x1614172828a817f 0x394c6f5829b051a) (w 0x2fc1c980f10356 0x1534135851103d6 0xe4a05fc0e1016e 0xbb40c740e181d6)) (q (w 0x3c614680e985c6 0x1a5206ec0dd01c1 0xa3406181a70bee 0x2e413580e90266) (w 0xe4a061c0b70a9a 0x184c0d581a71d56 0x38605b854f0a9a 0x30e13580c301e2))) (q (q (w 0x58c074ce3111ed 0x150456685af0f96 0x184c1468297059a 0xc405c826b0a22) (w 0xa6c452854d1232 0x21cc14f882300da 0x3cc05b854f0aa2 0x6ac71140f18186)) (q (w 0x2dc2a780c301e2 0x15bc4f3851a8187 0x11c02685c1014e 0x23dc06e858b0302) (w 0xf6c1f481950a82 0x29ac6ca8801035e 0x1d343dc8b31142e 0x3cc09086e50d62)))))))) (q (q (q (q (q (q (w 0x1b448c823f0a22 0x1702023c0c510e6 0x150401b858b18e2 0x29ac0d783df01ba) (w 0x262c35887b9142e 0x230430986e10dca 0x3140368919047e 0x2ac1a68b2e809b)) (q (w 0x16d46048081070e 0x22c2a08cd91d0a 0x2cf407580dd0386 0x4946a4815d1002) (w 0x30c0628047009a 0x247c14f882300da 0x184c46c8873114a 0x15342a1826b0a22))) (q (q (w 0xc405b85510a9e 0x2c6a018c29b017e 0x1b4100404782c6 0x9ac30980c5008e) (w 0x153448c855110e6 0x208c018829b114a 0x11e05b854f053e 0xa34300841d01c1)) (q (w 0x4e40c782e50c62 0x9ac2888613008e 0x2fc46c804911d2 0x45405b854f0062) (w 0x153c46c804911d2 0xc601880bf016e 0x11e40a8049102d 0x136432804910cd)))) (q (q (q (w 0x2d4205bc5030ca1 0x2fe29d81d31682 0x19441d38ccb1bc1 0x30e2c1862d0cd2) (w 0x15041b284ab0841 0xa6418581670186 0xc42888613170a 0x12ac23840dd8386)) (q (w 0xe9c28d40b7816e 0x14e42a780b71996 0x184c18581670186 0x160c31680310a22) (w 0x14b457f84708187 0x144428b8adb0a9e 0x2fdc05b40e18b06 0x80c66640f18c5a))) (q (q (w 0x30c07080f11996 0xc4288861306ca 0x1172061c5830386 0x18b432880b70cce) (w 0x2a5c2a08ab105e6 0x3742ff82710186 0x160c0e185110c26 0x128423b40b7801e)) (q (w 0x41408b8a9708ea 0x2de0e180b700aa 0xa62061c313160d 0x3a06ec6010cda) (w 0x3362070c393095a 0x32c75d40f184ca 0xa0413f8cbf003a 0x1ce44dd89450f72))))) (q (q (q (q (w 0x3a200ec2d70e6a 0x4b402c88010a66 0xb5c078801d0576 0x162c2a18037114a) (w 0x21cc48688c10a82 0x1444309853d0f9a 0x2a5c446891f1232 0x11e200ec0310386)) (q (w 0x17fc1528475191a 0x2362074c3030532 0x70c54b80e9003a 0x2dc08880e10c26) (w 0x145200ec3930172 0x3a62c380b7977a 0x14b42d681ed08ea 0xa643388271054e))) (q (q (w 0x184c181868d1aa2 0x19f40f640f18a22 0x326c09381a1020b 0xaec096c6130aa2) (w 0x3c40188475177a 0x70c007836500aa 0x108406180dc81e3 0x11ac342854f182a)) (q (w 0x70c288861301e2 0x7402a83650172 0x31cc62240c38726 0xaac5de80f19d2e) (w 0xc4061847708e6 0x30e1c9801d06ca 0x14520b3ceb110e5 0x11c20c7c587074e)))) (q (q (q (w 0xd9400780e1094e 0xe4c00e80c3055a 0xc4c26d86b4803b 0xe4c02a805101c3) (w 0x23dc494880083d7 0x27a40548873114a 0x12c18986b5096a 0x654156816700a2)) (q (w 0x154154803119be 0xe4c28881ff03d6 0x3c2c38517054a 0x49c08285110726) (w 0x1540e180b90c26 0x12447441058726 0x12c4007416791b2 0x38435641eb8726))) (q (q (w 0x184c6a8867103d6 0x15415282ad00a2 0xe4c082852d0386 0x3c415d40e18626) (w 0x39c446b40f18062 0x225c40a887f119e 0xfa4766410590ca 0x217444187f10a96)) (q (w 0xf320f5c8791116 0x203c41287eb05ae 0x26fc0688e051016 0x416082840b03d6) (w 0x205c4758aaf1131 0x57408288cd1102 0x9940ca80a902b2 0x199428b8b190cd2)))))) (q (q (q (q (q (w 0x3054648867b0cce 0x144415d8c950a9e 0xe7c19f80310842 0x3c07883ab0752) (w 0x12c1b2834f003a 0x3841c9805100aa 0x2941d280ac803b 0x8b2078c24702ea)) (q (w 0x4162d686710652 0x208c47b89f71001 0x13fc43989190dfa 0x14b433c8671096a) (w 0x161c28883a70a2a 0xa9c078810503da 0xc0c6a8829904e2 0x2e40188613003a))) (q (q (w 0x154025800f0386 0x12b4070839300a2 0x4b200ec393001e 0x6840dc40e1977a) (w 0x3741d482710a2e 0x15442888613025a 0x7407084211ac2 0x70c05c836500aa)) (q (w 0x31d200ec393001e 0x3860e1861306c6 0x2ef405b8ca71d2d 0x3112078c54f0a22) (w 0x1b0a082c3af0756 0x14ec5a58ab90e96 0x2d7c054412d9042 0x4b62c5880b025a)))) (q (q (q (w 0x26ca0dcc40d0901 0xc8432282130736 0x7ae0f98b7d064a 0x29aa100c54f06cd) (w 0xd3c29188850a22 0x285c036837d197e 0x170c216428b847e 0x3a3c11a8e18858b)) (q (w 0x177c64786788593 0x7d432042e38c42 0x2ffa0fac2d9063e 0x10a2172c92f043a) (w 0x4d40ab42ef90b2 0x6460c88af48673 0xdaa1b2c68b1925 0x147c100436780aa))) (q (q (w 0xdae26a8dac8403 0x29f2094c4df0251 0x18cc4c143a582ee 0xebe30a88508757) (w 0x9121e2c54d1699 0x13a468c41918322 0x10d62af8576848b 0x3b62240c35f1391)) (q (w 0x152456544878c22 0x13fe2a28d6c8923 0x261a289c3011c51 0x14441ca452d82da) (w 0x14be1a88710872b 0x295a033c23d00cd 0x3214591453182c2 0xf360b283cc8a6b))))) (q (q (q (q (w 0x271a2bbc32f1a85 0x2e1c18845c38c2a 0x7ae5b681ea8623 0x18c641280d1111d) (w 0xcfc6ff8a9d0ed5 0x2f6a324c2d7128a 0xfcc1ec464b8c1e 0x1996004839287b3)) (q (w 0x1ec41c284c109ed 0x7d45c8466d9bb2 0x25143f4873d0c46 0x2d5c59041f58fc2) (w 0x328233ec6970af2 0xe8454446958aae 0x1ad623e871a8d2f 0x1b060b188b91069))) (q (q (w 0x87610b821d0a55 0x1384371c16b0379 0x1c4615588748dfb 0x311238bce5d0881) (w 0x39841bd475b875a 0x1ec63b781d28efb 0x2e023e6c2a10295 0x213e205877f12a6)) (q (w 0x21462058aed0921 0x110242cc4c31cc1 0x22e61aa840b185a 0x3d445c84c110b1) (w 0x344428884f01ee 0x36442fc8dc290b3 0x3cc30d88591246 0x71c4888905109e)))) (w 0x209423288eb0e22 0x22e623588db055a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389877416324768745963524),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(11,4169401036213244305413),(13,6896712543703238274698767224741908),(14,631421964108098477984668860548),(17,1121523314164293729),(21,139649050722388),(23,1121514519010779269),(24,1892533),(26,7231862348606625349765),(33,84929621543246900267909127),(35,1139528367697231896),(36,16979255381),(38,1139528367697362984),(43,1148550411634524366),(44,7305658333200229924999),(51,31434469571377318393446417),(52,136349105725449),(68,45199228300413280565343183557747605510),(73,9076838540038198648975),(75,14027227188),(77,633900564823228747904940826758),(78,8376949636931804880066890956980228),(80,124826276857169123924820030),(81,1004420928095289396),(88,7748766872050630666602952947908646),(89,155035032051733),(90,1531270604228059155),(91,8707908162163903733966),(92,1966243),(93,4169401032364349661204),(94,999917329071898676),(95,732933045890356351110408904742),(96,117661972979867),(97,5172608729973542781193851900149892),(106,1121518367436087494),(107,1004420927289540672),(108,136349710721158),(109,10625612839375056601097),(110,631423777792011836102416842902),(112,1148544913740783751),(116,70126036447871639431520429),(120,5050891985501732191076794517225604),(124,108099036648620036),(125,3173137230899041058820),(126,136901277679640),(127,1139537711398584407),(130,136904701485197),(131,8191327264457945718919),(147,140203303690415),(148,136903896260761),(149,1393938149488581111636086461207268094990680089),(150,21925189782161602340493705162420649492135044235288),(156,1139510223473844372),(159,7261711771709979369254528056352851),(164,16980435107),(165,136901278269492),(179,139104865665236),(188,9408956502255955804353),(194,15089819494550180372486),(195,77380624486820780614983845),(196,1000352270494106844473351020576),(197,7637821338010592051336),(199,127558517104813),(200,1153060609002692777),(201,118210252128422),(206,1315075283132653572),(207,1315079681447600132),(209,93091826302137192954470420),(214,810742502202318980),(218,32038674249289998237229062),(219,1139547611097522389),(220,15385147559110341468186),(222,999919526551486614),(226,1035923583082487942),(235,116562259910788),(236,15237479035876493942822),(238,1000352270494138392211066626080),(240,4649056922773817270316),(243,1639371844329504829),(244,70617752574672206731010799249809571906),(245,63144820480368886138476753365068382240),(246,102266259734690),(248,732948758678933967724783665156),(249,14020966716623856967712),(250,948372087028222228081026801726),(251,15532653963203970646054),(256,136905171460222),(258,8707908162161353228429),(260,76776087835077566113726638),(261,1013430322749120654),(264,49183728018801824099406388264465137670),(266,115464222261428487545389103),(268,7464659628803211030386869069488136),(270,13208337187766832455727),(271,176478126473248),(272,127558852419759),(273,11363433067675876753413),(280,11806488200064071442464),(284,13577312604387119833129),(289,1148557009375387855),(290,9408807865323961450646),(291,869296994543485073),(292,1085473625552068770),(295,12819202210),(304,16644743264),(305,102769467948633578021421093),(310,8892344073304956895284),(316,314474552673922235021151223861),(317,1873533183275270192),(322,4612068857384620294164),(325,4103783616181460691803591852441504528447381529),(334,8892393620046341374120),(343,10268082216),(344,14021056788619625930829),(345,1148557009912398040),(354,841831266384576189692098322438),(355,6004187518583481351833409825325064),(356,4416064839657761695187001122425816376028962848),(357,1044962122311327879),(366,226505905651744),(368,106115557081250),(369,7261734061884462672133291944763462),(370,1720444885033271343),(371,1661864000654540832),(375,25692699239116721896062996),(382,119687567288493311217205314),(383,7121240438656440869006),(389,140200551743650),(390,1148555360443424943),(392,7748194943147316844747545991725117),(394,65287897906426778783719557),(406,80273342496835),(409,188022797295683),(411,887298196832829572),(412,999903583431557262),(413,950348591616016516),(414,124804368744580),(418,1459212463857246212),(422,116561924366468),(434,140203907473601),(435,126458401448087),(436,631423777459952433327488295118),(437,15101255893),(441,309516143240291881925116133414),(450,15053020595190753755202),(452,923326993851793540),(454,932334193106534532),(456,756683909819277361),(457,131951194325124),(458,75264487748621270187884710),(465,1126035161941188755),(466,1013423728363749521),(469,1153061707440677057),(471,968378385436033177),(473,124834577955048838641868832),(475,115465402853049207104331808),(477,423386195876323335),(478,1860056472676393039),(479,13577312602189103489072),(480,1842030525603495980),(481,572019281996005463),(482,1108018014988132550),(485,132506655056079),(486,436884902009708561),(492,72846562295392469364818062),(496,123314603042287727034376258),(503,1585329197751148561),(504,2271892347914856037619194541916176),(509,8301958167859664371848),(514,8782540869556344792471200375939080),(515,981897982156251301),(524,9335160511064878801074),(527,9076816018189959184531),(528,981902380739747986),(535,7748194942241286616875219410231340),(538,4575283464424686731308),(545,1540300897656692758),(546,1540298698364862486),(549,140202162405542),(550,136900472373288),(551,968382232652865668),(552,67133762608537995128238390456628027445),(554,999917878962077846),(557,3121521),(567,9445854480805841911860),(574,1531276106215890964),(576,70126220951342823417462991),(579,8523395679932774629508),(582,9371954918370892693659),(583,9150274191577006022788),(584,12101528030948404568089),(594,876630),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(613,1787975236655292420),(619,9445881514501254799550),(629,959364587232329875),(635,945896811412547764048678862926),(639,13208440776058034995287),(640,7674566194725924208775),(643,136901277679656),(647,26106183779),(649,122060220670106),(662,999893686149103761),(663,436896997912608790),(664,436884899660726289),(665,11806353092076122742801),(666,4990042280206309504203040901742740),(669,83572547723273),(671,3837305618385259233288),(682,999917326320287889),(685,338959457322225397126340036512628498505780),(690,9482761497890326970464),(691,15436669071),(692,1387177408666705956),(693,15385134050510213890067),(694,2535558721303479567159450793091080),(698,1639371844329504812),(699,51177002013390943920313896783812116486),(703,131406002446487),(704,139102448779348),(708,1135039063399170220),(717,193522570109007),(718,311994441502579288907440308268),(719,11363757328498919055401),(729,77379554490087313092378676),(730,1144046262788145326),(731,1144045712428351662),(734,8191138089631076319382),(737,7261637493191042538686624377397346),(743,3813600310836321025920709897248486133677998084),(749,77380144830941916288377008),(757,999903582089322631),(758,1130522268155822230),(760,38388006967749042185756752),(761,12101573063096387575833),(779,4169401027416077533192),(789,519972560685205588777075241721917551910956),(792,9297969744653746610197),(794,1148555905367113890),(796,1144052860663316666),(803,756695457309204614),(804,15385629461311423782965),(805,9445881516150320627874),(807,140204444541135),(817,208924054626364),(818,8855419053362740609158),(822,67798375979969928268801065987965812802),(826,1153061708313116862),(827,113260906021007),(830,9335137976572322480292),(831,279807698175895012607363776544),(832,136904230830144),(842,136905372737751),(843,9445746394417134674080),(844,136354877808745),(846,2941225),(847,1139547611097366716),(855,1751936540138848260),(856,3481897),(857,14499438108649850052614),(858,56494339993990114379708428226505752596),(859,7674638263316085088398),(860,1878069768117198868),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,4169401045559093174294),(865,13577312605487772336169),(866,1745043),(867,127558517030949),(868,3136252754899148898312),(869,3547445),(870,3910998008641085620268),(871,279807698323495988993156718633),(873,3481873),(874,3547409),(875,1148555359436914863),(876,77076990962235442539315332),(877,855768601864618126),(878,37480722203628425615786028),(881,999919526551429270),(883,3514649),(884,3547417),(885,4169428084752600719442),(886,3318043),(889,402940847706408464073411983526922234888217),(890,3252517),(892,3350821),(893,3252519),(894,1148538314254655638),(895,32039855025575894637199399),(898,34153925476212827893211156),(899,257506036793998641153001570312),(901,3547433),(902,11806776463426780045344),(903,14499618272979467206722),(904,138555176222760),(905,14794766178158820032578),(906,1819512527466643500),(907,103372345095982698602315815),(909,262472306053458114634320543810),(910,1153058409375523029),(911,548888),(912,26643054691),(913,136903559659584),(914,37480611406062145702838309),(915,3350845),(917,257511175503540295367743766536),(918,8892262985419503960209),(919,1842007436194955310),(920,80273342496875),(926,3547457),(927,596749969941091719748711989381),(929,1121518367436087446),(933,3023177),(934,3481929),(935,2941257),(937,14942340130748496445506),(938,15237560095721782919194),(939,14610298737421724516418),(940,756685010740740136),(941,136904701485252),(942,864771401797632064),(943,1134987379439861884),(944,40878142403238242885338575753988800520),(946,1013422079700615318),(947,562996686692458516),(949,1878069768117198884),(951,2810153),(953,1544804499565822014),(955,999887088274006158),(957,37783101263999972829069344),(958,54500498020118270004719266001252843526),(959,1540287703248683030),(960,963850593599782998),(966,75263823593770421912248452),(967,1035908187637710950),(969,684627416702812184),(970,1008886589873487968),(971,9076870067985173766183),(973,3449191),(974,3481959),(975,572019281995890755),(980,169883070341180),(982,14093884496543492988990),(983,810728206269186100),(984,12654934835317029781512),(988,3481969),(989,51177427936563469212387987540404125700),(992,1860053722890649650),(993,51177427936563469212387987541813526534),(994,874060930009149370561939095604),(995,136354073264332),(996,1080947483116970008),(997,279794096136858633875023380488),(998,16711122996),(1000,9187235200177556226069),(1001,9445818464106941522125),(1006,3137877),(1007,1035926876180766772),(1014,10330568516987066195975),(1018,8855473082259450224692),(1020,15570935971),(1027,186922681524277),(1028,1335320),(1032,3579028655863706599444),(1033,279807093712985176152765308945),(1039,14093884496543895789647),(1044,9408961006405741690977),(1046,9187550532977523703905),(1048,9408960992110882447510),(1050,1585329197751476249),(1051,32039670540121858879045636),(1052,1121520016703504534),(1054,1148557009912258735),(1056,1477290092405784584),(1058,140204713058492),(1059,123709488152729),(1060,5192928280801130306443336580513926),(1061,12101573076292473487368),(1062,9187514495383337353363),(1063,31133049971380634846961686),(1064,31133049971388881184170004),(1066,77380144848956864553394321),(1068,314468810313127516582057418777),(1073,3837359660480470450184),(1079,1261061223655587857),(1086,4685981958660562739248),(1092,33853944816841031409844268),(1098,15384967400829514850329),(1104,193520556679200),(1110,2150190453584585897409895756611588),(1112,9445881522749001294014),(1114,572010485097414688),(1116,76171514150221969280172085),(1117,1148517422460141730),(1119,68626588210679803741823939762308300822),(1121,136349240836228),(1123,1720444884026400827),(1125,11806425149670160670752),(1130,841825221755424045310129782788),(1138,981902380337037398),(1145,12101532530699741241369),(1151,11806425149670295044137),(1157,549707039670082672056675213364),(1159,10330568516986596392967),(1161,15089828501747556081668),(1163,1711436585125765173),(1170,1540287703718486098),(1171,12618036870511105556559),(1173,2892057),(1174,29319919473851127208026134),(1175,1720444885033271358),(1176,99143871166979901547937796),(1177,779213455983067284),(1178,14942245541958624911366),(1179,7674732831760427630725),(1180,28412966809682178847457288),(1181,11363577188362718978073),(1182,9408812373322977894598),(1183,3383639),(1184,2810185),(1185,31133308234813112372609032),(1186,3416445),(1187,4612194978516762591264),(1188,4612235516962065334352),(1189,4686036004055785652256),(1190,31435023104301719850500104),(1191,14093884496544566927422),(1192,1153061708313116883),(1194,628947897750361596845895565510),(1195,1013432525396541492),(1196,186922815889428),(1197,9408839395470833500310),(1198,1148536666665402521),(1199,11363577184513824161817),(1200,3383679),(1201,229253879201812),(1203,9408947481311798935702),(1204,89464347867006408832720904),(1205,1157564209166024768),(1206,106115691282594),(1207,314474553079809160784370073648),(1208,463918596079403028),(1209,136350247157824),(1210,1715907196182986784),(1211,8892267488468502978696),(1212,139654687866904),(1213,12101573072442370629639),(1214,3137889),(1215,7674638256168252833927),(1216,3023157),(1218,9445881521099733917889),(1220,1616848897383784530),(1221,3416405),(1222,3579091735399373602836),(1223,3579091736498885148704),(1224,3514721),(1225,2892097),(1226,34155733495837676966060064),(1227,1445688469291941924),(1228,3449173),(1229,16644251712),(1230,7674566190327542120583),(1231,792713258540826760),(1233,279808000370424893023302664236),(1234,3137857),(1235,3219739),(1236,14056914437307206746182),(1237,1387141674538803220),(1238,7748516845037847180157902568030270),(1239,14130714927699797540944),(1240,8486011239495138730032),(1241,262470492037476332793191841836),(1242,631424683969822679763875430452),(1243,972895731307806868),(1244,314474553079777614144354091056),(1245,3416373),(1246,1540287703248216083),(1248,3579051200253008281620),(1249,1724914395571945504),(1250,3514709),(1253,3383655),(1254,1540300898059345987),(1255,1044959372659425413),(1256,10330559516384881221654),(1257,1153061709118619870),(1258,999919524538138766),(1259,1148539961508806798),(1260,314474553079777614144353992736),(1261,115465033918152339079282710),(1262,1337626268631859208),(1263,169882936098876),(1264,1715904446934171668),(1265,4612235490570833002516),(1267,14228693133),(1268,8855482114753982767310),(1269,16710533144),(1270,136903425425432),(1271,13614165527149926465544),(1272,4686035980413936566304),(1274,229256698241084),(1276,628941247698974383220416757902),(1278,4612235490570833117220),(1279,12545173125540996358164),(1280,136903425425472),(1281,117661570228358),(1282,188574633771068),(1283,3579091724402914983968),(1284,3121495),(1286,72845455256526777146785932),(1287,3449175),(1288,3137879),(1289,1724930340168548422),(1290,139100905914530),(1291,10920940892388331929625),(1292,12618144956902162448454),(1293,4612235516961259929620),(1294,3449161),(1295,2892105),(1296,3837359660480604667912),(1297,31435650401713008331194376),(1298,10920981424784978264089),(1299,9445881522749001547998),(1300,136899398729752),(1303,14429888659),(1304,3514711),(1305,13208364209916567248966),(1306,9298240004618700030148),(1308,3449129),(1309,16644579368),(1310,124825649627337670324174870),(1311,12101573076290661130248),(1312,1148531716178313370),(1313,59488125434957518210237524801441513542),(1314,229256563998780),(1315,4612235510914549940284),(1316,4612235510913610252320),(1317,76171182117836391251017861),(1318,633898146602654644319360024744),(1319,4686022487209387999264),(1320,16710983744),(1321,2793801),(1322,77078245453459833968918681),(1324,1126026915603955899),(1325,210562987049040),(1326,3136315805293932085256),(1327,38388006895679902000398401),(1328,2695449),(1329,193521630584864),(1330,208915733127228),(1331,1585329197751713824),(1332,4612172460518827065376),(1334,1531271707766464537),(1335,4612235510914549776416),(1336,9445818464106941382829),(1337,8191286718314249896081),(1338,1144046262788087982),(1339,37783433354935644281241632),(1340,11843025890646184722440),(1341,14020088513050473668653),(1343,3514697),(1344,140204511707358),(1345,75262273670896483157393460),(1346,34155733387751284634075144),(1347,14093884496544566927454),(1348,9445746394417134698656),(1349,70126036204628875403763732),(1350,1787965337157812228),(1351,75868175800576053846638739),(1352,2576168111189560932868859259240518),(1353,3136306818988283953160),(1354,1873515038850056200),(1355,136904701427878),(1356,139654687866944),(1357,9076816018191838306482),(1359,136900472274968),(1360,136905304703040),(1361,3579091706258489769992),(1362,9445818439365111021713),(1363,1076479072627450006),(1364,1148539963320828054),(1365,999903581686644878),(1366,38386973832974677473402905),(1367,562996687028002841),(1369,1535784652907249672),(1370,1711436586065436741),(1371,277331515939624790701357154348),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,208923115102330),(1375,12138453053641413148710),(1376,1585336894333083680),(1377,127558515990565),(1378,1783483730447679532),(1379,1153061709319692478),(1380,58035080926042198404038681),(1382,103915996954786),(1383,1878069769795043388),(1384,42207877481547381159018757182532493448),(1385,34156139369260888378179616),(1386,4169401048307872301064),(1387,1589827848435712068),(1388,74356538820644806855934096),(1391,18135842811238431282331656),(1392,8707709976289488437393),(1393,1126035161941164199),(1394,128453054316015210472013865),(1395,138555176222784),(1396,3579028655863706583048),(1397,136905304703000),(1400,314470321470415540720478142508),(1401,1139538264241578148),(1403,1261030437799796756),(1404,1265559329550417942),(1405,7261711771709979369298508924125287),(1406,4685909891720340357152),(1408,3136315805293932101652),(1409,154487088627732),(1410,1117009818797883526),(1412,1121524412400402484),(1413,38387564200843729392771080),(1414,3449113),(1415,2629913),(1418,1044962119089774742),(1419,130857454854319),(1420,8707908162161353302184),(1422,13208422760010325221446),(1423,77380144799408473029337248),(1424,1153060609606951100),(1426,1080981565830127687),(1427,9076843046387410083975),(1428,314474553079782138636850036784),(1429,38388006967749042185568304),(1430,9408852906269715513494),(1433,13208364209916567281702),(1434,34155991642168315493908497),(1435,1661885442473639944),(1436,140204712845505),(1437,9408852906269715611798),(1438,127005539819670),(1439,111225861386506744800010288),(1440,1080943079768596521),(1442,72846082459336082153635976),(1443,8855301943827497287845),(1444,1116971876787560489),(1447,7969952822021810364549),(1449,1720444885033402430),(1450,9408947495605785600162),(1451,138004548583588),(1452,77380661402821424854696098),(1453,9408956492909435797708),(1454,13577880060690558484528),(1456,136354408882380),(1457,981897982156210240),(1458,13208440776058102145091),(1459,1585329197751574560),(1460,15385147574504644943925),(1461,1261030437799796758),(1462,25502392427),(1463,972895730905170070),(1464,208915598377019),(1465,136354073321678),(1466,136353871487108),(1467,103366241058964),(1468,1144051203006005272),(1469,1135025313731870844),(1470,208915598417979),(1471,13208337187768711176199),(1472,10330559516385485201430),(1473,13208364209916567371863),(1475,210015244607582),(1476,9408979025202364735701),(1477,12101532530699875459097),(1478,12101532540046328512520),(1479,108312969494662),(1481,10920940901734180749329),(1483,972895727079120967),(1484,972895723387936791),(1485,21103786607845173868512730657434615840),(1486,8892262985418631422092),(1487,14021056788617746849869),(1488,140204444623064),(1489,1139515171947372722),(1490,14093884491595690663998),(1491,208915598630972),(1492,14905446628855839596585),(1493,1085495069049110703),(1494,3837359668177857445896),(1495,9335137995813507465384),(1496,9408947493957323702462),(1497,9076798001594171441302),(1498,108202698242201285109817351),(1499,8782892482311045848846658036858888),(1500,16980574414),(1501,15975263196342934249477),(1502,119861063303365),(1503,13245230641827243393032),(1504,1445725307562344510),(1505,186931137388612),(1506,314470925970277394523451949088),(1507,999917878961037335),(1508,1720480069539577939),(1509,7674638256168252850309),(1510,1085481319381696648),(1511,77379554463060768196919446),(1514,4686035998007800332320),(1515,1540282755445891091),(1516,138001461329943),(1518,122408425186410819356295234),(1519,119688342092277903713206338),(1520,176478126587936),(1521,1148557009912430780),(1523,176480140107836),(1524,1153061708514320559),(1525,29319919473846178935898120),(1526,229254013558804),(1528,3579091735399373209620),(1529,1860091657988292718),(1530,1080995317645164735),(1531,1148557009912176828),(1532,139654890217658),(1533,69823657410009289765077124),(1534,4686022494356415168544),(1535,1720444885033402462),(1536,8892267488468502978700),(1537,1121519467081941204),(1538,6493974569610130817159),(1539,1148554810352271576),(1540,1144046262788169902),(1542,9076770979996205047879),(1543,1477290084553752584),(1545,122060220809414),(1546,9408961004756541432034),(1547,14020088513050138124341),(1548,131407076188294),(1550,12986944728737795022865),(1551,193521630584926),(1552,1585320401456799761),(1553,9445881522748464136354),(1554,1139538264241578117),(1555,210564866326588),(1556,4612122919273859874848),(1557,7010550965915685666961),(1559,4169450606599229415441),(1560,74357424381469331744276614),(1561,15385147574503235821645),(1562,1612350795918622799),(1563,14093884491596093440062),(1564,202866405539872),(1565,34156213156237183216386080),(1566,7674638263316085088392),(1568,8892339564757392293904),(1569,309519165997544756919495245870),(1570,136905037242564),(1571,911199133069215622283706105925),(1572,9076770979996407218326),(1573,815243901531111464),(1574,136904701427847),(1575,1540287703718486038),(1576,136905171460193),(1577,1531270608053510169),(1578,14093884491595489370191),(1579,56826646987983072070380302455355416580),(1580,272378244514564324466885181462),(1581,12654934865557425012774),(1582,1148557009912316094),(1584,4685981958660562739208),(1585,1126036811544150194),(1586,210562181644356),(1587,279807698139001511263187812377),(1588,1153061708514443439),(1589,4649079464411789738028),(1590,8301967182757513920662),(1591,9445881516150522241214),(1595,1153061708313141438),(1596,1153061708514320574),(1597,1950091627557437460),(1598,11843318662559812943920),(1599,77380661434359816385658904),(1600,77378373754329416970027168),(1601,9076816015442857910427),(1602,9076770979996205965462),(1603,131956831232041),(1604,77380144848956864352092305),(1605,972894631594926228),(1608,1148554809748234456),(1610,140754200355032),(1611,136902083084328),(1612,9076798002144061571207),(1614,999917878962151559),(1615,1121518367436087431),(1617,1139543212446990500),(1620,13577312602188096593959),(1623,12953485364),(1624,1130525566757953671),(1626,1153058410315055273),(1627,13577312605488242237457),(1628,137455463973027),(1630,1787965337627672585),(1631,111225344864159681416273961),(1633,8892253977669620867212),(1634,7674768869354546274440),(1635,8892253978219376681096),(1636,762659318182941565120581632004),(1639,89464680084040121072164881),(1640,1108005919353659542),(1642,75264524619575474135564420),(1643,61147003104704681136571173945312116802),(1644,140199679279254),(1645,968378385436033174),(1646,32040297616812779986280454),(1647,98967322140813),(1648,96718677692073663508422681),(1649,131956831748201),(1650,9408924944619749523601),(1651,1144046262788145329),(1652,1148522370530853014),(1653,9445854497302006997205),(1654,887308094182588581),(1655,1121528813534683332),(1656,63473212966837899587181743815665393708),(1657,886453928013460644046087454743),(1658,4686036005155297280032),(1659,1711437685778292789),(1660,981897982155882520),(1662,9335133426783810166805),(1663,1711436586065240109),(1665,1153060608667312321),(1666,1878069767647412269),(1667,131957436235919),(1668,1711436586065338413),(1669,4169432588350617026568),(1670,1108007568553951430),(1671,10330613552982870097937),(1672,9076694405056497369223),(1674,999917878961578119),(1677,14094316844858177626215),(1678,14093884498193632993367),(1679,193520556580881),(1681,1108013067185864867),(1683,8892168410377017901201),(1684,1148554810352263394),(1686,2576128491667288936085707345477676),(1687,123615875086324775648419849),(1688,1013429776952729733),(1689,1153058410315260120),(1690,9187487453986377342997),(1691,9335174030110970544343),(1692,1121515609998917656),(1693,117661570228367),(1694,9187559531922454118424),(1695,13208337187768711299079),(1696,1134986279256858705),(1698,1148557009912447198),(1699,13577312605488242499632),(1700,1261043631469527057),(1701,3568292112821534112498423335988793390680842272),(1702,1008926177124515936),(1703,2576128491667288976624701799546886),(1704,138001461330070),(1705,9076798002144061571219),(1706,122060287959187),(1707,1062977068563013765),(1708,136354543165644),(1709,10330415394599735599109),(1713,117661570228361),(1714,1139548710609158340),(1716,1463706163987136516),(1717,14093884498193834369086),(1719,1544748417559986184),(1721,38388006954236044213231703),(1722,4169428079254438543428),(1723,122609976647877),(1724,116561924366485),(1725,8707908162161353261224),(1727,9187491977934352736390),(1728,14093884498193834369118),(1729,15089914069593136472110),(1730,15237582618667923464254),(1731,2576128492272046993798198600974340),(1732,136905171460294),(1733,123314344747334449559617602),(1734,11806353092076257017881),(1735,208915598770267),(1736,140754603163873),(1737,1121518367435964569),(1738,10920940892388331913241),(1739,126457663250599),(1740,14093884491596093415511),(1741,1657456611449176161),(1743,13577312605488242360365),(1744,1585336895406874711),(1746,3579091724402780667936),(1747,314473646385412919117069566022),(1748,14130701413602044952663),(1749,446468079780826202061856875920495798173762),(1751,14905541226988472623148),(1752,67102983902946036691419280),(1755,15089733919008555704326),(1756,124826276857169123925016614),(1757,116561924366473),(1758,186922681139205),(1759,14647097636781151133702),(1760,8296352310013454361379438493581316),(1761,9408875429213171417238),(1762,96718677764131257546350633),(1765,136904633532440),(1767,1711473419906539573),(1768,17614360255192095367082413534394785831),(1770,10920940892388331790341),(1771,11363487112520941248532),(1773,89464532510089730620424200),(1774,14610330271413866733609),(1775,837764099563708551),(1777,208915598770227),(1778,1139528367697461300),(1779,631424986976067851716553605270),(1780,132506654974148),(1782,111225344855152482161532969),(1784,1135026966690889852),(1785,1035947774888738918),(1786,981897982156111924),(1787,14093884496543895502895),(1788,981897982156013608),(1789,172881056756032506483387056553678235385860),(1790,136902083084312),(1791,1711436585125814325),(1792,1121514519011033236),(1793,14905446628856040955950),(1794,8264952076524132671509),(1795,1139543210030604452),(1796,14093884491596093481054),(1797,633902377990588238711661789334),(1798,8855247886883912065045),(1799,1153061707239112815),(1800,16710631448),(1801,13577880060690558361617),(1802,382835106928304134),(1803,76170628652454438862200956),(1804,111225344837137533896097839),(1805,29319919473864321951539220),(1807,15089819494548301324294),(1808,14093884496544566591535),(1809,16644235396),(1811,5172633493308612027649046307143834),(1814,1384500),(1816,16644841678),(1817,12618036868861837647879),(1818,124825649627337670323806215),(1819,140204377366732),(1820,108203546882508916916019270),(1821,15680241429891131383856),(1824,2150175607069896720337864199553028),(1826,1540353675020132434),(1827,15101182099),(1828,279807698175894996663237214240),(1831,515036255277630428717780181132),(1832,76171182117836391183908996),(1834,2150158273491163044391430960373764),(1835,5172633493308612027649046307143830),(1836,500916581740729790579666428359038732877872),(1837,9150269676428479438901),(1838,136904700387367),(1839,136349844816004),(1840,32039855016569794759639046),(1841,438269161913992367455987286096),(1842,38388006895679902000316438),(1843,7748497032860723172618638864425054),(1844,141304224686144),(1845,8892344070006422151300),(1846,141574580437472461531079393264545567080473),(1847,77380661380295732351074477),(1848,279803768539670353421751623705),(1849,16644841695),(1850,77380661375799829842083990),(1851,9445818447612454764713),(1852,41875083675052245073449614340533616776),(1853,1035947775090065607),(1854,1589817399853654021),(1855,8191129076934129139854),(1856,139104396042452),(1857,136354073247823),(1859,136352395419820),(1860,21104029996757999467943174895263260718),(1861,626467785914823264191076696196),(1862,34155733387751284633968660),(1864,74357719601440902302318798),(1865,1121528813870391512),(1866,572019281996030039),(1867,136904701411492),(1868,31435650401707508222795784),(1869,8892371094902989766861),(1870,314474553079777614144354091049),(1871,11806208974137992618001),(1872,1720497661725876334),(1873,1540300898462031959),(1875,9408843898519966613556),(1876,15101182115),(1881,126457864577158),(1882,14295875717),(1883,2576128492272046993798201755557932),(1884,8228184702363708260488),(1887,9076811514592278274198),(1892,2292184663456931943279525198430233),(1893,8302016732799110881332),(1895,140204713124055),(1896,32040334654437557770166290),(1898,186922681647181),(1899,1085480221883498641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x364431984a71be1 0x37c2494c64f0d0a 0x14e41058ce707f6 0x358c0e1805100aa) (w 0x153c30489551afe 0x1f3445c89290a22 0x15ec526420b88ca 0x1a6c1ff84971be2)) (q (w 0x9d438881c70416 0x1f3445c85110a9e 0x14e414b852c8417 0x182434d85a114e2) (w 0xd32494c3f509b2 0x2444948a35126e 0x200c105838707ea 0xab4412885702be))) (q (q (w 0x22e4288854f08d6 0x1b82105c15d0f9a 0x254e09288b997da 0x1c440368ae70416) (w 0x2094068846511d6 0x11ac46d87cd055a 0x2c540e183948417 0x35a449849658a9e)) (q (w 0xd8470b899c9307 0x24da4c3c4d51a2a 0x18646f88a350122 0x1d7c6988a89094e) (w 0x15542fd8081130e 0x20e475f84551aaa 0x57c401811509aa 0xab4412885702ba)))) (q (q (q (w 0x18661058ae70c12 0x45441c85ff0325 0x1b9c39d832305ea 0x18643828125035e) (w 0x16e403682a10c62 0x236c3888ae7047e 0x186615688250946 0x254a42bc2a10c61)) (q (w 0x2094388895380da 0x236c42b861911d6 0x36424c3c2ad0946 0x3dc6a749a18d0a) (w 0x213c1e1885101ea 0x26fe036854b18c2 0x24c6b183fb0ec9 0xe5454b83a50442))) (q (q (w 0x24142a78291051e 0x223c4d08923137e 0x24442fc85fd04d6 0x23ac2dc86090e22) (w 0x128c46d88570c32 0x2b9c4c3815f1006 0xa3e15688250416 0xe941fdca0312a9)) (q (w 0x2c544b283950526 0x17e6304854f0a22 0x17e448289bf0f99 0x16e438889111246) (w 0x236c42b861911d6 0x261c0af88030946 0xab4412820b15ce 0x32546e145f9851e))))) (q (q (q (q (w 0x71c14785f90d0a 0x2e02147c20b0e22 0xa8444786311172 0x1864475828f01e6) (w 0x209438884a311b6 0x1594699428f855a 0x13b4105828f1236 0x151c59f420b8c12)) (q (w 0x1ba43c883b2851f 0x82c48f43b38dbe 0x244c5dd876c8acb 0x18cc09b8e268bf3) (w 0x229c153891e8c33 0x1f363e6891e8e23 0x200e31984e10ce5 0x247a42bc19b0d7d))) (q (q (w 0x58c4a9488f855a 0x23e444788250c62 0x1c443e682750aca 0x174383456590ea) (w 0x247a318c1b301ee 0x304a2b2c5650556 0x3982383c41b09be 0x10b4213840d081e)) (q (w 0x223e2078ed48e23 0x1fb245cc06d1545 0x387c489805d0086 0x17e45804043819e) (w 0x85c10d8043084e 0x1d4c4d98ba91b1a 0x12ec2058163070a 0x18844e94043896e)))) (q (q (q (w 0x224431f86830c06 0x12f41cd888b111a 0x13d427d8b67096a 0x262c4e287870fb2) (w 0x15942058ed502c6 0x17643f88811bca 0x85c03682630399 0x1bdc38a8ba91b1a)) (q (w 0x1c2c0f987ed126a 0x21ec443873d0dd2 0x2df4205842702c6 0x22046f2887f0aca) (w 0x20a4360888a839b 0xe146e08913110a 0x12ec25b888d1122 0x1e4427a84b5097a))) (q (q (w 0x21ec44381cd0ef2 0x33c064805d02c6 0x21fc440840b084e 0x1fb472084f4839b) (w 0x1f6c3ec86e91322 0x109c06480cf039a 0x102c0b1887b110e 0x73602e887f1102)) (q (w 0x10fc1c28e1f023d 0x2df402184bb096e 0x1f640f987ed09ea 0x271439e86e90f0e) (w 0x1740e6876d1316 0x221c43f8de50aca 0x10e440816310f6 0x17608f8d2f0249)))))) (q (q (q (q (q (w 0x13d425b83e109f5 0x85e25e82e4839b 0x16ca10dcb190ba9 0x268c5c1426389b6) (w 0x10e211804287c3 0x98a2eac16309f5 0x6c4293426382ba 0xd445c645278b22)) (q (w 0x17e618986748b23 0x221449f8e450b65 0xc8c64a873302e2 0x98c155885d047e) (w 0x102c65788790d0a 0x74c1588dd084c7 0x1f3c38087630982 0x2841e182d105b2))) (q (q (w 0x221c44287df1372 0x21e411f887d10f6 0x20a62a5814b195e 0x1c2c507871703a5) (w 0x1c5e49787e90fc6 0x196c32085bb0515 0x251450e8a390f72 0x1cd439b873912c2)) (q (w 0x21e411f831f0e66 0x52c311854b195e 0x2a5c4208e968517 0x74c6ca81af032a) (w 0x21060368a1d1472 0x3a241f283410a7d 0xa2c42087e31c42 0x221c31188290e2e)))) (q (q (q (w 0x102c0a5860910f6 0x32bc43c823f10fe 0x355a145c06d0a96 0x2d643d7861d126e) (w 0x2442d881110216 0x129c2b78df51216 0x19d4765858b0b82 0x136c4d083130c66)) (q (w 0xc8c0ae815f0fe2 0x203441787370f6e 0x21e411f8609055a 0x2f622d8c685195e) (w 0x6bc3bf89a10626 0x28e442081d3110a 0x224413185b1141e 0x102c2a5806d0516))) (q (q (w 0xab440684a310fe 0x141c6578879047e 0x8140c08e4e84c7 0x1fc41ed85171632) (w 0x170465b85c70ade 0xa2e42e854b047e 0xd3c0d787b10881 0x8046c485390cae)) (q (w 0x21043db828b0b16 0x8fc13185110a9e 0x152c3048caf10f2 0x2174156880d00da) (w 0x11ac43f840b0556 0xbd43428c768403 0x29ec69645b184c6 0xa2c3da89451866))))) (q (q (q (q (w 0xbe417b87f50786 0x21e443d88870c46 0xab413185b9195e 0x52c235887f0556) (w 0x12422e3c201110a 0x1c2c50e8d951586 0x16c238bc7bf0f6e 0x171c14588910b16)) (q (w 0x152c10088850e2e 0x21746578879047e 0x16c6156880d0556 0xf0c36785731a59) (w 0x221c17c82f70fea 0x16e4657887910f6 0x26822e3c8850296 0x15c436747178bea))) (q (q (w 0x1c5c44887f50b8e 0x16e465788790a1a 0xaac42e814b04c6 0x80610088850fbe) (w 0x25146198e890c81 0x130462185c10f6a 0xbe417b887d0786 0x18742d845c78c46)) (q (w 0x128c43f42018402 0x8fc43d88870b8e 0x52c155885d0a8e 0x1fd41318caf10f2) (w 0x16ca2d8c8850b72 0x224434284db02e2 0x1d92100c2010b62 0x70c14b8a03070e)))) (q (q (q (w 0xa2c2c58d890a72 0x20342a588410f6e 0x32bc43c823f055a 0x21742a785110c12) (w 0xaac10082f5087a 0x954693420184c6 0x125c4948df484c7 0x154c288882f0af6)) (q (w 0xffc52682011116 0x222c2a982ab0d36 0x37d22d8c5110402 0x15f42bd825d0bb6) (w 0x25c2888497149a 0x154c2888bab0b62 0x804445869b195e 0x21c4ea40978556))) (q (q (w 0x27c079817112ae 0x57c11e86d5129a 0x9b45c587f10ea2 0x1b41ed83ff07f2) (w 0x22142a487df101a 0x6c40fc808884bb 0x1b540ea81d3033e 0x16942fc40898e16)) (q (w 0x249473084c11122 0x2243a887790922 0x24d454686f70da2 0x21ec44380cf0192) (w 0x1524318840b00da 0x125c6fa8a5d0762 0x129c4ab840b00da 0x80444588850d36))))))) (q (q (q (q (q (q (w 0x32bc43c815f047a 0xab4155885d101a 0x37d412a872c8113 0x20bc24b852d094e) (w 0x16dc3e941f982ee 0x255c26c80831802 0x222c12e869b09b6 0x2243f881770402)) (q (w 0xaac42e8caf10f2 0x191c28e426d855a 0x24dc1ec80a70b9a 0x1ebc048807f1796) (w 0xd9c088810b1bea 0x9b42d981f9094e 0x2243f88177092e 0x21e4675887f04ba))) (q (q (w 0x804445869b195e 0x1824155885d055a 0x8044458557012e 0x22434a88808113) (w 0x11943038cb4812f 0x156a053c0891102 0x26d444881f989aa 0x32bc43c80a7192a)) (q (w 0x222c044888108ca 0x7e444040a7812e 0x29c34288910112 0x25c4458caf10f2) (w 0x6a41a48e96814f 0x3afc1af85bd1bea 0x5c42438d89162e 0xa2c2c584d5022a)))) (q (q (q (w 0x153c42085110f6e 0x217411f854b014e 0x181c6578879105e 0x220404b888b08ca) (w 0xaac156880d0112 0x2a1c354846e8113 0x22431d85750b72 0x52c4488623195e)) (q (w 0x1aec3d180a3072e 0x1cf44b082d10462 0x1e443c28a6f03fa 0x20340b184f51296) (w 0x21e40448883110e 0x12d4155885d195e 0x52c27388910c46 0x6e40598bf0812f))) (q (q (w 0x36bc57886ed081a 0x33d43c382d105b2 0x188c27a8a6f149e 0x25e15680968147) (w 0x58c3608bc71441 0xab4406806d07d2 0x217465788791116 0x22444180970556)) (q (w 0x12ca053c5570a86 0x17ec20d8515075a 0x6e660388908167 0x2df40f9888b1a96) (w 0x1f6455d84f51142 0x271439e874d0f0e 0x58c3b687691316 0x29c08a8455069e))))) (q (q (q (q (w 0x220c43d8879110e 0x21744f5814b0112 0x7e604b8caf0556 0x7e4212833f0165) (w 0x21fc08a84570812 0x181c04b80a7017a 0x25e0a580890c76 0x22446038ad51115)) (q (w 0x21e4440816315fa 0x2244418097195e 0x6e444540a780da 0x31445c8e8d097a) (w 0x220405384090876 0x21e4021887f02c6 0x2244418097195e 0x1bcc2e5888a8087))) (q (q (w 0x1ba43858c51188a 0xd541b684fb0f22 0x21ec30f80430fbe 0x2204304833f02c6) (w 0x220c04b8caf10f2 0x153c3ef40438112 0x4940008b6a814f 0x220c0b1887b0fda)) (q (w 0x1b465788790112 0x28841f48b088167 0x58c0218543014e 0x25c65788791102) (w 0x141c03680891106 0x28742f985068087 0x21e40b18a630f12 0x220c1f48043195e)))) (q (q (q (w 0x85a021c88b0112 0x15b2053c231134a 0xf8c4d985cf0332 0x38cc0b185491446) (w 0x2f650c8411097a 0x58c053887b110e 0x207c49782f7127e 0x2ffc2c58c51110a)) (q (w 0x25843118881097a 0x10c2ab8c071122 0x32bc43c82ab10ba 0x224441814b012e) (w 0x2ffc2c58c510fbe 0x301c44884bd12c2 0x220c0a580430aae 0xb7404b88810112))) (q (q (w 0x301c44884bd02c6 0x32bc43c80430aae 0x25c44080891106 0x3f4155885d00da) (w 0x1e1c2f08a448087 0x15f42fa821a812f 0x13a45f48b590cde 0x21043db40fd8b4a)) (q (w 0xfa4628858b197e 0x21740ccc54b047e 0x34a40dcc88b0556 0x203465788791106) (w 0x1f1453341f98112 0x12f4657887902c6 0x2ff2100c0891106 0x222c2a9882d0b16)))))) (q (q (q (q (q (w 0x224431184bd0402 0x58c0a5888103f2 0x21e40448883101a 0x25847334201995e) (w 0x13d444587850aa6 0x22444181631506 0x86e0a58caf10f2 0x7d44a28d091b5d)) (q (w 0x7d63d286230fc2 0xb642aa83cd0fe1 0x7d432d8daf03de 0x21ec443882f17ba) (w 0x220c25a814b0c46 0x32bc43c885d0112 0x1c1c50e8c0e83eb 0xd044508df50f12))) (q (q (w 0x224441839707c6 0x7d4021846110fe 0x21e40b1885d00da 0x162c406821b195e) (w 0x16e4044888318a2 0x22440dc82ab0796 0x32bc43c80891106 0x6e60fc8201101a)) (q (w 0x7e61ee83511445 0x6e615685110371 0x387c36483711381 0x10444c7420186b2) (w 0x5c000421b896e 0x8fc746894d0c62 0x15141f4816300da 0x224441887b0a0e)))) (q (q (q (w 0x62118caf10f2 0x1b7c67785f5117d 0x15245b58bbd1bea 0xc4c42e80fd1006) (w 0x220c0b1882f0556 0x155c65788790112 0x2034000888b0d06 0x6bc5df8b8281fb)) (q (w 0x6543388cd90b16 0x14742fa85fd0a1a 0x15ec677806d0a92 0xaac5de8df510ba) (w 0x3cc1898c791006 0x222c2ab868301fa 0x1242000c80d0002 0x1d1c0598125003e))) (q (q (w 0x22444181630dbe 0x7e0368caf10f2 0x24fc6c282f70179 0x288c6b983dd003e) (w 0x21740368549014e 0x58c0a5887b110e 0x12f46578879101a 0x224415580891106)) (q (w 0x1f7c23984230002 0x2241568043087a 0x2152000c1b9110a 0x1a0c6348b590afa) (w 0x7e2ab882f09ce 0x27c416882d915e1 0x28c25c81f50cae 0x222c3f8801f1122))))) (q (q (q (q (w 0xf6c1f183e907d6 0x217403685491442 0x58c43d88870556 0x22444182ad101a) (w 0x6e44428caf10f2 0x4440846110fe 0x2ada00fc14b0086 0x27143ec863f1a12)) (q (w 0xdb405182c50972 0xd4c1ac816307c6 0x37dc38a40a38c46 0x258438889351b5e) (w 0x1e1416882d91316 0x58c2ea8a490f0e 0xfa405140a78c46 0x28e1a98359014e))) (q (q (w 0x1f646c781f30ae9 0x27143d383850e7a 0xdb416282010eda 0xd4c1ac816307c6) (w 0xe142ba8d8e814f 0x102468640b38f4e 0x2cc1cb8ed51d4e 0x251438881f31c3e)) (q (w 0x1e443c3873d1316 0xd3c0b180a70baa 0x28c448835306b2 0x220c021846110fe) (w 0x52c65788790112 0xb22051c88710f6 0x1c4406780c9151a 0x1cf44c589450f72)))) (q (q (q (w 0x298c3c887870f16 0xd4c05183e90a8a 0x118443f801f06b2 0x6e444280011102) (w 0x221c156880d02c6 0x52c044888310f6 0x18240218caf10f2 0x7e0408a0c8003)) (q (w 0xeaa021c48d02a1 0x18d452c40898d1a 0x45473a40a383da 0x2ce0718314814f) (w 0x18fa05ec60f1485 0x8e207ec4f10736 0xd9402b414b8ae6 0x6e6032837e80af))) (q (q (w 0x19fa000c0011119 0x18cc33941f58b1a 0x30ac17042018c16 0xb8211cc16d0286) (w 0x25b419c425d860a 0x2d6a123c24704a2 0x3a6c5b1425189c6 0xa2e018800084db)) (q (w 0x236a162ce39150d 0xe4a164c8eb0aca 0x1d9a16ec0ed01be 0x173458c430581a2) (w 0xdc605a88ac86cf 0xeae0aa83d502a1 0x15aa14dc29b0001 0x43c1c943d584d2)))))))) (q (q (q (q (q (q (q (w 0x134c32543d9822e 0x6fc046822c87f3 0x1f408883aa811b 0x2e740568bcb028a) (w 0x1622237c3f70122 0x144474b8517068e 0x39aa246c1ad0a9e 0x31f419244b38066)) (q (w 0x150e529842c8a0f 0xfa42a58c471095 0x153c288882d0b16 0x6de0db8e808aa7) (w 0x352c4d983dd1c35 0x24ea2adc1630462 0x2b042ad856b859e 0x1cec3c88dd71142))) (q (q (w 0x1b8437386e91376 0x58c2adc0d1024a 0x8c41e0456d80da 0x1cec3368dd7118e) (w 0xecc1f189bb12c2 0x386c37086df0dce 0x12f40368163024a 0x8c470181888767)) (q (w 0x31c35e8be10313 0x12f41dd83b3019a 0x15b446d846111d6 0x20940b18911118a) (w 0xaac64a8875055a 0x162c01880010a3e 0x248c2dc854f105a 0x2da1d9c5111a52)))) (q (q (q (w 0x15b446d85758936 0x248c48888c50b42 0x20b41d985cb1a52 0xc4000854f0a22) (w 0xab441282ab10ea 0x10c454783a28767 0x42c1a684070872 0x17740198b8f073e)) (q (w 0xd9c2d086050a2e 0x144441680310556 0x107c00944078a9e 0x2454d8472883f) (w 0x7b420f83370696 0x1814203857d0af6 0x20b42d08bab09da 0x101e08c854f0a22))) (q (q (w 0xb2c20fc43708e5 0x153c28884ed080e 0x2332203c61b0232 0x1f3c20b89611a3a) (w 0x2a6c31b8c170c02 0xac00481ed0c46 0x3354677856f0afa 0x18142038c451d2e)) (q (w 0x16845d58d290b16 0x153c288882d0556 0x101e0188001155e 0x100c5938051133d) (w 0x17741028b8f073e 0x2a5c2be85150a2e 0x9cc138829103da 0x13b4302861b080e))))) (q (q (q (q (w 0xaac1b385a11756 0xc42a78511105a 0x20ec2308d2280a3 0x153c3028aaf00a2) (w 0x3472028c0310002 0xe7e4138623184e 0x100e00082d708da 0xe7a203cd3913da)) (q (w 0x153c416858b055a 0x416b85111a52 0x191c73c439f8062 0x144428b829d040a) (w 0x155426f8cf8840b 0x5b4102857d0af6 0x205c16583cd0fd6 0x20241b385a11016))) (q (q (w 0xb5c3b380c50846 0x34a4203839f0002 0xaac02880310b16 0xecc2a78511105a) (w 0x3a842434051855a 0x1dac3f08d1d102e 0xc4000882705ae 0x145c0198195031a)) (q (w 0x15d446642058a22 0xd9e2458638853b 0x9cc20e8c6308ae 0xa74165844f171e) (w 0x2abc0b1802b17aa 0x63401981e5040a 0x172c28a85171af6 0x14415582ad192a)))) (q (q (q (w 0x34a42d083b305ae 0x162c01880010c0a 0x1462a78511105a 0x235c1f4823f0a0d) (w 0x219a102c34b10ca 0xd2c3ad429d8332 0xe7e2a785111496 0xece432819911ad)) (q (w 0x2abc02882ab073e 0xeca21cc0310002 0xece0188001155e 0x3134245c49b0039) (w 0xecc1d183930aeb 0x198415586050872 0x193c2a78511105a 0x13b40288c950d52))) (q (q (w 0xe7c1c943b3862e 0x10e628886050746 0x246c2d8c19910e9 0xece02882ab0766) (w 0x1ed42d9c649159d 0x205411f82d70d86 0x42c584390b8f 0x144441686610062)) (q (w 0xc5c2768c950d52 0x202c41280511042 0xaac2a782ad0766 0xcfc50e83768b9b) (w 0x122c2e345cf8f6e 0x17340058003189a 0xecc41088251016 0xab464a86a90c9e)))))) (q (q (q (q (q (w 0x13b401880010556 0x153c288882d0b16 0x28d21d9c051062e 0x152c1c58cbf0b9e) (w 0x101c40580c307d2 0xc4211846d1a7a 0x153c288882d0b16 0xd8c00583b300a2)) (q (w 0x13b46018c4d069e 0x3c467c44078766 0xe8c20186330c9e 0xe4c1568473102e) (w 0x13b40188605080e 0x153c288882d0b16 0x2092201c3b300a2 0xaac2018407855a))) (q (q (w 0x193c07880128807 0x18141d182090c66 0x12340f281e30a22 0x186c10040f18062) (w 0x30c245c31309c2 0x31341b18a750187 0x12340f180f10726 0xaac201811908e6)) (q (w 0x144441684ed0062 0xd8e1d980510a9e 0x1172201c5891af5 0x16d406e866b0046) (w 0x2c543008e51070e 0xf641c98273083a 0x18141b184610596 0x1442a78511105a)))) (q (q (q (w 0x186c33940238766 0x18d4185844901bb 0x144430281270146 0x2abc46b43638a9e) (w 0x188c46e43d99236 0x16c40b18aaf14ee 0x2a409683d90722 0x2554673822b069e)) (q (w 0x11a423083630b6a 0x2e418b882d0c0a 0xe1c4f481050766 0x144288854f09da) (w 0x9c62285870ade 0x8c1a48e97034a 0x265a096c0310002 0xb5c53b83250bc6))) (q (q (w 0x141a224c1630b62 0x1fac3e482d702ca 0x162c1c88449080e 0x6940ca856f105a) (w 0x11b401880011d2e 0x161c4aa80a30842 0x14f40e08349188a 0x181400183871406)) (q (w 0x14405c85110a9e 0x8c002812d0716 0x29e429944498766 0x1ffc16b853b1682) (w 0x654224891b10e2 0xc40008e97034a 0x28c210846d035e 0xd24622858712aa))))) (q (q (q (q (w 0xe1c501853d0382 0x14442a786050006 0x4b41c580510172 0x11261d98023000a) (w 0x2bc054814f01b9 0x18d41858b470892 0x280c29e89550382 0x161c0d28027025a)) (q (w 0xd244f48c451d2e 0x14443028387020a 0x2e418b84ed0a9e 0x8c00183b300a2) (w 0x2424585b481bb 0x153c288882d07ae 0x53e1e48400825b 0x20b40a7812d0151))) (q (q (w 0x4b6276854f0a22 0x202a1d9c3d91041 0x8121e4c4070b8e 0x58c2d882d7155e) (w 0x20b42c583b30792 0xaac28b856f1496 0x144406e8a35171e 0xc00280510a9e)) (q (w 0xab401880010046 0x14609380a28047 0x16f2051cc390b89 0xe441f480a302ba) (w 0x9c5a380a3825a 0x3a5c2b7858519be 0xc5c416858b188a 0xaac0188e8b0292)))) (q (q (q (w 0x376288854f0046 0x2bcc2b7825f0145 0x2e3c014802d0a2e 0x1174745841d01ba) (w 0xa5c1c38aa707a6 0x181429e89550382 0x52418b882d0b16 0xb2c01882ab0046)) (q (w 0x22016c54f0a22 0x35ec2c18e8b093a 0xb41af8a7503c6 0x8c2a78511105a) (w 0x11a016c0310556 0x2f8a026c04d0332 0xd8c57985850406 0x13401680a38566))) (q (q (w 0x5242a785110556 0x1444051402d8046 0x21c2026c1490a9e 0x445e82ab0ada) (w 0xa5c55340a38062 0x134051891c81bb 0xb4473882111ae 0x8c01880ff094a)) (q (w 0xaac14e402d855a 0x78c3268d7a809b 0x1c7420a84810b6a 0x153c01882ab08c2) (w 0x13447340a38a22 0xc401180ff102e 0x1345c480a2809b 0x1444416802d055a))))))) (q (q (q (q (q (q (w 0x8c0db80230a9e 0xaac5d7869e8047 0x2a6c004402d8062 0x7b40d6857b04e2) (w 0x75c526404d9af6 0x1342be81a90a2a 0x203c23980d11516 0x43028c95055a)) (q (w 0x20cc2a78bab0062 0xb44538623112e 0xa9c2888d291152 0x9cc20e8c62809b) (w 0x153c28882cb171e 0x102c6328d1c8147 0xe2c31c80a31132 0xcfc019834d03ca))) (q (q (w 0x172c28a85171af6 0x16842c584ed009a 0x34a4454854f105a 0xb445380310a22) (w 0x9b2016c2a7112e 0xaac2d0802d0936 0x8c2a78511105a 0x15d421c402d854e)) (q (w 0x32541cf866101e2 0xc408c80ff0556 0x193c2a78511105a 0x3ae440987f2809b) (w 0x1b1c0828b470ade 0x292c4e78027016e 0x19cc3ae84170862 0x49c2a583a318c6)))) (q (q (q (w 0x14f4149829113d2 0x186c302864f1406 0x228c27682ab10be 0x2d8a05bc54f0a22) (w 0x3a631a863301d2 0xe8c05b80030185 0x193c093804d01d2 0x3fc21e80b90c0a)) (q (w 0x153c28880310232 0x28743dc8552809b 0x22a205bc7e30fca 0x1b405b8d1d009a) (w 0x20b42c582ab10be 0x229c451854f0a22 0x136018811901fe 0x217a05bc4e10379))) (q (q (w 0x217c03688a30aa6 0x1da43a687b90556 0x4026889714da 0x1322026cdfd0062) (w 0x2eb4549840d0772 0x161c28a833f0a7e 0xe5c2da865306c6 0x2e4288882d070e)) (q (w 0x4068889f1126 0x228c2a583e90062 0x203c155885f00da 0x153c0268899055a) (w 0x14fc2f08a8a8187 0x28d4728833f0352 0x228c1f48897114e 0x4146128e8a820b))))) (q (q (q (q (w 0x416451885f0a96 0x49405f815d1795 0x1efc0d786e90e16 0x16d42df853d07ae) (w 0xd8c2b78e8b14ea 0x4146bd840304be 0x13b430280c3029e 0x2e4288882d0b16)) (q (w 0x41f4889701a2 0x1b4451854b0062 0xab440782ab10be 0x2fe2a7804d1132) (w 0x30e2df874b1575 0x35ec4aa856f069e 0x2fc0f185ad0b5e 0xaac1f4885f0a96))) (q (q (w 0x20b42c580310c0a 0xab440788a30a22 0x152c06140bf8a9e 0x25542b7834f07d2) (w 0x78c2d685af1af6 0x217c451858b0a22 0xcfc36382108187 0x2e0455d85f3007e)) (q (w 0x1edc374870b143a 0xfa403685bf0f7e 0x7b42b782bd113e 0x217c2a580011af6) (w 0x145c33080a2825b 0xe1c2c385b50a2a 0x30c036812d020a 0x2fc1558c9510be)))) (q (q (q (w 0x181428f889701a2 0x20b42c580310002 0x203c45180b90a22 0xb40268899055a) (w 0x10e205fc0230a9e 0x30c2da80e90566 0x118420a82ab0902 0xb2c156880f017e)) (q (w 0xc4302804d1132 0x8c2a78511105a 0xfea011c02d0172 0x81c0d683870006) (w 0x18146228e97146a 0x8a016c54f0a22 0xeb451a4023854e 0x1362a78c450a22))) (q (q (w 0x2a405fcb350ff5 0x233c4f480d10a96 0x21a447a889b1032 0x88458b822b092a) (w 0x18bc20d8a5903da 0x2e428885830012 0x337c00082a7055a 0x81c0d68027005e)) (q (w 0x153c74b8031188a 0x136026835f069e 0x3254333829708a9 0x181429b853d06c6) (w 0x19a061c5110a9e 0x233c3fd80d10a96 0x21a447a889b1032 0xf5c05480dd08ca)))))) (q (q (q (q (q (w 0x2d1c06189551812 0x13429e85370382 0x81c0d6802f004e 0x311474b819519be) (w 0xc400085110c0a 0x153c15680b9054e 0x106475f86a8805f 0x19e1a48008809b)) (q (w 0x3442a58eb9017d 0x21a447a8819119e 0x79431c869112d6 0xea43008b191af6) (w 0x1f40eb8bfb083a 0x279c0338393069a 0x3254148804d177a 0xa9c15682cb0172))) (q (q (w 0x45401780310002 0xd7c1a78c150a72 0x14442a786050a6e 0x152c4ee8a24809b) (w 0x226c40c823f00da 0x134232886911ea 0x14e429b81af069e 0x153c15685110c0a)) (q (w 0x136017833f054e 0x1c0a033c0d10a85 0x14f40d78a2512c6 0x152c033837b069e) (w 0x233c11f80d100da 0x21a447a889b1032 0x1444302846508c2 0x198453a40678a9e)))) (q (q (q (w 0x35ec05181e30bda 0xc42a785110a2e 0x33446a640a9992a 0x25540f18a74817f) (w 0x2fc3488c910806 0x325455380a90752 0xcfc08a804d00ce 0x144430282ad005e)) (q (w 0xa9c01880010a9e 0x3040ad402f8046 0xf4c1eb84390c02 0x82462682910526) (w 0x79453a83950b6a 0x1a44201804d83c6 0xc42a785110c0a 0x3fc3544067992a))) (q (q (w 0xea403340a991be 0x19c0268d7a80cf 0x144430280a90d22 0xa9c2a782ad192a) (w 0x178c60b404d8062 0x145c140856f00cf 0x27140ca86cb0fb2 0x102c21482ef0eda)) (q (w 0x2da054c2d701a2 0x210439b832502ba 0x2a44678bbd0a96 0x206446f823f05ae) (w 0x23e443488f51136 0xacc32786850cd2 0x153c1568511009a 0x32540188001054e))))) (q (q (q (q (w 0xa5c2bf8a96809b 0x144016404d809a 0x28d41cf838b0842 0x1405c854f0a22) (w 0xc46228207035a 0x1a4446f40519d2e 0x1472840bf81fe 0x18e430084390842)) (q (w 0xe1c1c7840303ca 0x30540e182911406 0xcfc02685390a6e 0xab464a80bf00a2) (w 0xc42a785110c0a 0x108431c8ae2809b 0xd34201800503ca 0x35fc0168387071e))) (q (q (w 0x70c29b803108d6 0x1444302854f0a72 0x318c0f2863880a3 0xe1c1c784310806) (w 0x1444302809b005a 0x1aa414884730a9e 0xc4153804d00a2 0x153c29c81c30a6e)) (q (w 0x23e2028c5110c0a 0xf3c6bf409b8416 0x10841488c62817f 0x39440f280050412) (w 0x7041c3838f0806 0x1444302853d12aa 0x30623580310a9e 0x78c6bd83a90805)))) (q (q (q (w 0x144401680c114ea 0xb2060c0310a9e 0x78c6bd84030752 0x30e2a7851114ea) (w 0x82446784310c01 0x100c19f81e50152 0x7041488387146a 0x2064061853d12aa)) (q (w 0x181402880c11136 0x26c026854f0a22 0x1460188001054e 0xd1c52580f10725) (w 0x144419f80a9119e 0x226c01880010a9e 0x1702060c09b054e 0x15bc2a588410f6e))) (q (q (w 0x162c62680c1188a 0x226c47a8869047e 0xc50140c1854e 0x311474b8207035a) (w 0x2ef2061c64f0062 0x30406184730916 0x3054327804d1032 0x3062a7851100a2)) (q (w 0xc728838b0039 0x305432780bf0016 0xe235854f0a22 0x3942005c4cd0401) (w 0x63c31a401d8012 0x136c34280b90ce6 0x14f4149800b003a 0x30423586850006))))))))) (q (q (q (q (q (q (q (q (w 0x1814028864f024e 0xbc026854f0a22 0x39741bd40038046 0x22543818749058e) (w 0x239c433854b00da 0x49c31a89a0803b 0x311451a802d0b0e 0x11ac466801d067e)) (q (w 0x226440b88df05ae 0x42a785110006 0x13405c82a70062 0xab4011809b005e) (w 0x7625488de8007 0xbc00182ad01fe 0x3ad2001c0230062 0x1cf474f87fb179a))) (q (q (w 0x337c0138c170fb6 0x311474b8cd50ade 0x23ec16b8623086e 0x11ac434889b1032) (w 0xa9c0188001055a 0x6dc04d85111a52 0x1b2c69a8286805b 0xb5c3118c170fb6)) (q (w 0x444d88fb119e 0x241e883c4805f 0x141427e84970672 0x6540f6802f049e) (w 0x33bc2b7857d031a 0x18146228e9719aa 0x2eac69482a70062 0x6dc04d85110a9e)))) (q (q (q (w 0x12cc526402f805a 0x1214631404d8a2e 0xb0c0a640518c6e 0x1414028842114b2) (w 0xd3413880051906 0x15f42bd81ed1af2 0x1a6c4f38d23009a 0x2eac018860508ca)) (q (w 0x237a002c5110a9e 0x266423484250816 0x299455787d51032 0x226c47d88cf05ae) (w 0xb4017833f000a 0x34a415380310002 0x160db809b0a22 0x28c227836717f5))) (q (q (w 0x15f428a85170066 0x1444694854f03ca 0x9c454d8d4c805b 0xb46bd81ed0af6) (w 0x2eac01886050796 0x210c0db85110a9e 0x1802016c0051d26 0x9fc46782650866)) (q (w 0x145c19f81950152 0x7942be8bf90a2a 0x23ec53287db0d96 0x11ba017c09b05ae) (w 0x9c40288d4d02da 0x7b4127857b0ba2 0x3a7c3fd802f1af6 0x237c53287db0e7a))))) (q (q (q (q (w 0x226c47d82d7005a 0x3a4c40c884310d2 0x26c00282ad192a 0xc6948bab036e) (w 0x153c2888605054e 0xaac01180310002 0x165ee81dc8007 0xa02011c2d90781)) (q (w 0x10fc3e5402d80ce 0xc62b78be2805f 0x3cc4968c0d1299 0x22019c06d0ec2) (w 0x2f72026c497094e 0xcea028c4f51142 0x19e09780b300de 0x121a037c625148d))) (q (q (w 0xb5c2d940a389ce 0x2fe2d584d68153 0x1402060c10316dd 0x3c33240c382e6) (w 0x35625a80d481bb 0x129c723849701b9 0x37600980dc81d3 0x2262078c3411a59)) (q (w 0x310a082c89b08ca 0x262c38841278b26 0x52625880dc825b 0x12ac06e418d893a) (w 0x2abc466418f8932 0x343c49583ee8333 0x6f60be850a836f 0x1d720ebc41d1aa5)))) (q (q (q (w 0x20f1c10d0226 0x155c67541e58542 0x80e52d8d808403 0x8162f28c350e21) (w 0x289a104c5e117f9 0x1834271893d079e 0x8861a589b68423 0x8ae0bf825b1989)) (q (w 0x29ca12fc4e91bcd 0x17dc21d426d89d2 0x53c014867904e3 0x53e15388728053) (w 0x19603280cd0241 0x1adc052804b1d65 0x7aa148c5670102 0x58c40541eb974e))) (q (q (w 0xa7631383d48527 0x215ec34b0eb1 0x217c16b80ef81de 0xa861508ac88587) (w 0xa9c23482c79016 0xa9c15042cb90ca 0x2a7c432887505df 0xb5c35c86e086c7)) (q (w 0xe2e4c88d1e86cf 0x21d415382ad058d 0xd8e25683628723 0x41cac2d70ecd) (w 0xa9c42f887501ca 0x39c43240e5818a 0x137c6fc40e581ca 0x44c625439f990a)))))) (q (q (q (q (q (w 0x11541b08c4a8227 0x44c6688df909ca 0xd8c43a8aaf0002 0xa9c42f80e51016) (w 0xe7c3a141138c0e 0xd8608a84150c0e 0xd821cfc0ed0f19 0x44e089886506c6)) (q (w 0xbbc1b0c49b10c9 0x56c09d81588747 0x1d6404a83130277 0x37e427480ed01be) (w 0x25617788650746 0x219442f836701dd 0x37e15380c505de 0x3cc04a8bd510ed))) (q (q (w 0x219416180df023e 0x58c062886705de 0xb2a04ac2a710be 0x202c04a811308c2) (w 0x25643a836301ca 0x11a442680670a69 0x58c3f7880b0206 0xc415815d02ca)) (q (w 0x37e30382a710be 0xaba072c1730629 0x1cf40b581590e1a 0x3943f78d1f0f22) (w 0x30408385670eb2 0x40c6fc884d09ca 0xa9c42f80030252 0xd8c04a80df10ea)))) (q (q (q (w 0x21d415382c708d2 0x13741b440c190ca 0xfa456b40e5871e 0xc4388ce3106a) (w 0x37e2083c2a710be 0xaf2089c48309ca 0x44c3a18c9f021a 0x2540608e0106c6)) (q (w 0x3061378000812b 0x492094cc29131d 0xabe0b1826f86ce 0xa9c42f8163153d) (w 0xd84177880a857b 0x2e82161cdf9055a 0x1a0c63c42c788e6 0xd541f4812a8597))) (q (q (w 0xc4c165887119c6 0x218416b8bd510ee 0xa9c42f800310d6 0xb0c1c882ad1016) (w 0x219c43a82bd06c6 0x200a04ac44d012a 0xf941bf412b8626 0xbb400042bd956a)) (q (w 0xa3614680008587 0x2075c0eb0001 0x9ac000429f853e 0x69e0d3800084d7) (w 0xaea0d5c1ab0001 0x9d40d642bb84ea 0xa261448000835b 0x2176c2f10001))))) (q (q (q (q (w 0x28bc00042ef959a 0xc565bb800085e3 0x33b21b0cce50001 0x9d4702436384ea) (w 0xdfe45d800086d3 0x3fa1c7c2751c19 0x4e400040ff84ea 0x236400188d08003)) (q (w 0x9d623380e48273 0xe460e9879706f9 0xa1a01ac0e30069 0x12b406e40e3832e) (w 0x359459043a38936 0x33411143a98aae 0x4e402488e08447 0x22c09983888273))) (q (q (w 0x9b40ac81550f8e 0x183c1898e230c32 0x18345d943898172 0x8e1688022875b) (w 0xf1624183a10f8d 0xb64dd89450059 0x27fa024c0490ac9 0x376a1e4c9bb1316)) (q (w 0x40c22e43cf832e 0xf5616b864287a7 0xf543ec899100a1 0x58c028cbe70312) (w 0x28521eac2d70c46 0x18b4328818d061a 0x26541668be287af 0x351461184b50b0a)))) (q (q (q (w 0x163465f43d98cf6 0xfee15688e887df 0x1eea060c0c109d5 0x65c0cd85e70a4e) (w 0x3862200c2870502 0x15468844038466 0x105e2f78bb080ab 0x2c7220cc29b1149)) (q (w 0x108632286430b76 0x17602e87ed1b6d 0x28cc22041cd839a 0x163c1ad893f1396) (w 0x1a2463744298976 0x10de397866c8867 0x307221cc1a70519 0x8440c7444987d6))) (q (q (w 0x11363cc84fe8423 0x252227c2ad10e5 0x21cc2518869095e 0x1206304861e88df) (w 0x3b22235c46b0aae 0x21a440583e90476 0x1042328469036a 0x272c6dc82c50b86)) (q (w 0x177c463887310da 0x45417c82f5150e 0x6d6433858d0cbe 0x8ec13f81fb0b81) (w 0x8421541fb85aa 0x1bd43e88cc90506 0x1d8c3d981fb158a 0xbe40f281b50e32))))))) (q (q (q (q (q (q (w 0x197c46385e30bc2 0x21cc2c6886d150e 0x7ee23788650092 0x28542968ed70225) (w 0x219c43a882b05e6 0x44e23788650092 0x3522162c14f10bd 0xa4c283442b81a2)) (q (w 0x79457d82d508d2 0x20ac0f7823b049e 0x272c153885f0c2a 0x37a149c5bf0f66) (w 0xd04450842d018a 0x262c4c882931366 0x21b42df87b50f7a 0x21941f4854510c2))) (q (q (w 0xf240f2429388de 0x1e1c1ac8319126a 0x20d40838b9b1876 0x21b438a84350682) (w 0x16342a285b910c2 0x18ec237886507d2 0xa9c42f8163012a 0x7f41738d46820f)) (q (w 0x202c0b181070476 0xa9c42f8293055a 0x41e435858d0a8a 0x284405834f1b25) (w 0x351c72487b302c6 0xa9c42f82f9046a 0x2bea0fec58d0a8a 0x5b408942358c2a)))) (q (q (q (w 0x25604a88728227 0x117211dc1ab0519 0x43e30a841d021e 0x202c25482a110e9) (w 0x21cc2378865062e 0x252149c2c5089e 0x25614988690c76 0x202c048810313ad)) (q (w 0x13ec41a87ef02ba 0x138c0a7885f1a3e 0x2854018414f87d2 0x338c2c582290b7e) (w 0x21cc0018c5d1a8a 0xfa40a7878b0f72 0x37e4271824310e2 0x21a4415849d0962))) (q (q (w 0x12443388750526 0xc62378865012a 0x12e446381fd020d 0x217c0fd858d096a) (w 0xc153886b19c6 0x219c3c2896110e6 0x16e423788650092 0xb3c1e487e0829f)) (q (w 0x16340fe8107118e 0x37c435885f018a 0x1244338003054e 0x13c425c84b509f6) (w 0x12c46fc83b1029e 0xfa404a8875093a 0xa4c434846f10ca 0x37e439803110ee))))) (q (q (q (q (w 0x44a083cdbf0e21 0x34429887ef022a 0x1a7c42f84691016 0x21cc15385571a6e) (w 0xa4c43480df10e2 0x11bc432804910ce 0x6d206fc09510ea 0x1e140a78961097e)) (q (w 0x1244388ce314c6 0x21dc2378865012a 0x58c001886b0062 0xa9c42f844f1016) (w 0xc6149886910e6 0x21cc01882ed0d3d 0x11bc04a887501be 0x10b41cc801a8063))) (q (q (w 0xed416b81ea812b 0x178468d813e81bf 0x12bc0b341138b1a 0x53e62788e8827f) (w 0x6d63e380031be5 0x6220b3c4a102cd 0x230a0f5cd5b0d7a 0x7ee018807700e2)) (q (w 0x208441282d71195 0xc3c66d41fd901e 0x2c208bc117037e 0x2c62c689cb12c2) (w 0x34fa114ce2d0061 0x9a40cd8401115a 0xa0414385e704ce 0x25444ad42678a92)))) (q (q (q (w 0x1a1423284d3052a 0xa545538bf484d3 0x9a6001846504d2 0x1c02143c3b31145) (w 0x17d432840b18162 0x155c34785170527 0xb1617682a18af2 0xa841d4818706c5)) (q (w 0xb343478003108a 0x2b7a0c3c1c70aae 0x2332031c0cd00c6 0xfec40b80d1095e) (w 0x58c0368ade8543 0xfec40b84a911be 0x14720c3c2a1030e 0x61c0ca8579083e))) (q (q (w 0xfec254868f0902 0xa8616281878aae 0xa8425782890d3d 0x76c73b4187830e) (w 0x1a3c1d383a11c0e 0x64424e88e483b7 0x61c018868f03b6 0x162c61d41878e46)) (q (w 0x151c41f83d907d2 0xc411f800311c2 0x205c0b1818711ce 0x646153889907f6) (w 0x30ea0edc20917e1 0xc411f854707d2 0x22641fd881702c6 0x61c473858d054e)))))) (q (q (q (q (q (w 0x23b20c3c00311c2 0x1b920c3c1870322 0x1c1409285231c76 0x8fc2a3806d1d1a) (w 0x61c00e419182c6 0x22c44018148803b 0x196a0a4c67b0c06 0xaac00e4187935e)) (q (w 0xd8461e837e803b 0x1cc018420992ee 0xa2615a803080e7 0x6d2150c7d70c85) (w 0x137c6a641b5893e 0x8dc1e042b589ca 0x360c190832505ee 0x22c72f42318462))) (q (q (w 0x12241d08008858b 0xca40a6818b015e 0x832167c07f064e 0x15c42f8420d84a6) (w 0xa7c0f2882284a7 0x38b41358dc285ab 0xc9e0f288f685cf 0xb9e16a816305ce)) (q (w 0xffc754807d0411 0xc4c00a83930866 0x3ac11d40159c5a 0xbbc0a38a408413) (w 0x1340ae80070412 0x444085801504d6 0x57c0b182e7064e 0xa2c0ae82d50232)))) (q (q (q (w 0x136041899c802b 0x38c2104c3810989 0x93c0408255173a 0x388c19c873e8477) (w 0x38c46ac83a50122 0x200411d83ff094e 0x55c14a81528477 0x7940ae823a82a7)) (q (w 0x79442982d502be 0x15540ff831482af 0x5140a084750156 0xfd40a9850b028e) (w 0x57407484d90122 0x5435280b9053e 0x79418b84a902ae 0x57c0f288010946))) (q (q (w 0xb540b188f705aa 0x138c06e401583ca 0x1d24248414189ba 0xe4c2ab88c2828b) (w 0x54e34d846a828f 0x55e19b88530726 0xe4c2ab87f90699 0x55e19b815710a6)) (q (w 0x12443108b690e91 0x1c7421887811972 0xf5442d8683180e 0x1cc415386091066) (w 0x55c3ca833f065a 0x1d7c001878f1012 0x155c28b856f1946 0xcdc5c7833d0726))))) (q (q (q (q (w 0xd340f282ab0062 0xcdc1c985570ff2 0x40c4b341579186 0x139464e41ff8c1a) (w 0xa561e383c48477 0xad2095c60f0255 0x297c02442b589aa 0x2ce0bd80b285ab)) (q (w 0x8aa072c60d01c9 0x1d401a422b87fa 0x9e613c8048806b 0xfe2173cc330091) (w 0x183413a42ef8d12 0xc562b0859c84eb 0x100a193c55f1111 0x157c55b43298a8e))) (q (q (w 0x91e0b78246865b 0x8e20fcc4bb03f1 0x1654093423984ba 0xb616b802c824f) (w 0x2b6212ec3730091 0x188c10a43378612 0x19e0bd8066842b 0x18aa05cc0b907ad)) (q (w 0xae401843398706 0x93612680308573 0xc212bc2570061 0x1544018434d8ab2) (w 0xaae155803086c3 0xc2151c2a30061 0x1ec018425984b2 0x1e603c803080f7)))) (q (q (q (w 0xc203bc0770061 0xaa4018407180e2 0x6860d080308553 0xc20d2c1a50061) (w 0x71c0e240318376 0x6b60e381ac8377 0x1f20e2c1c70ab9 0x71c15d407d838e)) (q (w 0xaee15588c2838f 0x81c15d81ad03c9 0xcf446185150a32 0x6b20a3c14702ae) (w 0x155c28a8519040e 0x55c1c988c30556 0x6045a241ad867a 0x36c20c0c07f04b2))) (q (q (w 0x45466c8313048a 0x206c15b889c840f 0x159c1e942bb8006 0x139c72b81590bee) (w 0xcf60b581030c1a 0x23321b1c3871771 0xd1c28e437389aa 0x152c51d43478af6)) (q (w 0x20040348a3e8703 0xe4e04581ba8707 0x7540d980211305 0x283c51c89bd142e) (w 0x2874248806d06aa 0xe8618b81c68043 0x482012c02500f9 0x81a01dc03b007e)))))))) (q (q (q (q (q (w 0x148c05e420789ce 0x12b46a640bd8a42 0xc07288310753 0xea627183a88783) (w 0x26dc086834b0db1 0x210c1d48c99073e 0x105400180e50c06 0x8421d4c8f70782)) (q (w 0x6944e74211882a 0x1f020d2c3610a22 0x44e4e589610226 0xad206ac34f01a9) (w 0x159c0ac42b5895a 0x2e5c05043c188aa 0x32fa050c961186e 0x270c32d43c59302))) (q (q (w 0x1361fe804c878f 0x1054618804b1891 0x74a025c6070006 0x2c611f85470162) (w 0x4cc09a8ddf028d 0x39621e9c15502b2 0x1f6c49282b1174e 0x22cc3b687790f7e)) (q (w 0x102c024854911e2 0xb8e171864287af 0x23da1ecc39907e1 0xb4c4d543f5855a) (w 0x15a442b838487f3 0x16fa200cc430ae2 0x301218ac14b062a 0x16645a9407180e2)))) (q (q (q (w 0x2be4487440385f2 0x2d521aec0f706ba 0x4c0a3441f8c1a 0x6f2004c009001e) (w 0xd245ab400f87e6 0x372009c5870352 0x39ba005c0bf0016 0x60c64041a987e6)) (q (w 0x124c58f8008837b 0x23c1c943498d2e 0xd2622f83488727 0x17a4208822318ad) (w 0x1e40d643f3924a 0xc4c72b407380e6 0x29a03cc60f09ce 0x114a053c4e70626))) (q (q (w 0x19d42fb8cb11832 0x22218c60d0ce6 0x244205bc245016e 0x129c00444359b9e) (w 0x1a242338275001e 0x200c004400f89a6 0x2213ac6890866 0x340a3444f8122)) (q (w 0x3542003c011000e 0x139c218400d8062 0x12740044011860e 0x29a018c2430962) (w 0x9b400442438d5a 0x19120b9c1730dfa 0x11565d387570ae2 0xb8e4a289cb05c5))))) (q (q (q (q (w 0x2ba1fac3f51031 0x9360b68081049a 0x19da22fc35912f5 0x9140ac8d510726) (w 0x1e6189811500f2 0x19e467482270375 0x5c403c422780aa 0x8940dd424589a6)) (q (w 0x35440ac85eb08d3 0x90a235ca550202 0xc5c121446f854a 0x10e616184388487) (w 0x2cec59685f7044d 0x12066ea8dbc844f 0x1bfc16984b700dd 0xd541f48ca919ba))) (q (q (w 0xa74357448386ae 0xd143a086bb0a1e 0x28940e882330336 0xfa40a5806d0906) (w 0xc5214ec35706aa 0xa742b889170432 0x2aec479859106aa 0x8664a283e900da)) (q (w 0xc8a14ec04f08d1 0x201a18acdc5002a 0x13c0dd43459316 0x17fc33c844b0b4e) (w 0x7fa234c60d0bee 0xeba0ffc4690ace 0x167c0e78265035e 0x139c0ff43af832e)))) (q (q (w 0xe761ce832683ff 0x398213ac4a704e9 0xf74096446980c2 0x19cc31980088907) (w 0x134c30686890866 0x2a416b827a8867 0x2b3c5be839c84f7 0xe7616b89451bfe)) (q (w 0x4240bd81ff02b1 0xb4c5b841ff89ce 0x122616b89fc890b 0x4cc05780750359) (w 0x2141fe82630116 0x2aa40ac852d02aa 0x2160b6810102e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139508573870653492),(1,2040039),(2,435582533445409076593525453312685498605600),(3,163),(4,14631420108),(5,77380661375804778315612350),(6,1130507970142068776),(7,9408924971561006063769),(8,9445881510102604374209),(9,138002468020357),(10,4362502177),(11,4169401036213244305413),(13,6896712543703238274698767224741908),(14,139104932773974),(15,8892267487368991350926),(16,8539151965798574574463154324316185),(17,15089999660526313381934),(18,684629066171596841),(20,23295425663328979656730324974697896842064867434629),(21,139649050722388),(22,15385147566805177770004),(23,18777272484797311280757845317650685960),(24,140204713058519),(25,40878142403238241188206586426852376601),(26,882795697186939013),(29,1261046930004410375),(33,5152286703870634715870868393869454),(35,1139528367697231896),(36,8322211925),(37,9187451444438664134793),(38,8892253969422276952199),(40,172884214057987323002627103539950235492384),(42,1107994922492248199),(43,1148550411634524353),(44,7305658333200229924999),(46,1012719580152844824450391343129),(49,18135842833758628912242693),(50,1261037034399776773),(51,534853873785703163543575216273),(52,136349105725449),(55,4612122919274396909628),(56,6493974569610130808872),(57,689131016530862120),(59,79723788017704),(60,77077876473537964987908137),(61,84122371432488),(62,684622468900487209),(66,631422266007385863333281407029),(68,140202833830081),(70,8781505959783715446919),(73,9076838540038198648975),(74,6896712543703238288210665618481172),(75,194072191590460),(77,138555176222816),(78,8376949636931804880066890956980228),(80,8377170021390408568896684271919166),(81,9408879927867479441540),(83,140754603081943),(84,15385629461312497524789),(88,314470925933212750346121953288),(89,972861642219069573),(90,1531270604228059155),(91,9408807863674694008982),(92,9445881522749001564396),(93,4169401032364349661204),(94,7261734054629726982674217320636455),(95,9445881510652964102334),(96,959349193935314996),(97,936832844864520327),(106,1121514519010205767),(107,1004420927289540672),(108,136349710721158),(109,10625612839375056601097),(110,131956026753228),(111,7708107968795214513634915515801632),(112,1148544913740783751),(113,11363464594522804396052),(114,1148544363515281623),(116,16107970766),(117,10000310324),(119,14295408692),(120,21103644603738431296469023098658996268),(124,108099036648620036),(125,3173137230899041058820),(126,114860939934234693262360653),(127,1139537709519003701),(130,9187455935386055524416),(131,983027153798351774229889196038),(135,122060220711059),(137,562187348295793554798136455917598445158450),(139,118209446797447),(147,314474553079813667132507963450),(148,37782510954693659789328416),(149,17181958363),(150,15385061985768746156038),(156,1139537163924963430),(157,999903580948439182),(159,16980574422),(160,1148549861341847756),(162,15348154987921285652505),(163,9798992004),(164,1148557009912463550),(165,13577366650331427348521),(167,12618689956779578343446),(169,136905372737749),(171,108311694327940),(179,139104865755350),(185,9408758316379728429201),(188,9408956502255955804353),(192,8892344033167883149352),(194,15089819494550180372486),(195,314473646385444452012183388222),(196,1000352270494106844472881258528),(197,7637821338010592051336),(198,16980508878),(199,139104328786126),(200,34155954870277359087591444),(201,118210252128422),(204,64685353331867150480482329),(206,1315075283132653572),(207,1315079681447600132),(208,11611185192),(209,93091826302137192954470420),(210,127007888285736),(211,11611185204),(212,77380661380305078199910573),(213,11074052148),(218,1013429777221664870),(219,4169401032363879858193),(220,12101532530699741110277),(221,1035923583015108649),(222,77379554359468629979152546),(226,1117024664621465641),(227,1116998270905131049),(230,479164097896708586432611495425655628365849),(235,1108007568621101203),(236,15237479035876493942822),(237,38387453493361539004235796),(238,1000352270494138392211066626080),(240,4649056922773817270316),(241,968379483135443008),(242,2039860),(243,1639371844329504829),(244,70617752574672206731010799249809571906),(245,3568500369119495685656052648375407914512433158),(246,102266259734690),(248,732948758678933967724783665156),(249,14020966716623856967712),(250,2576145825548512415943817095938080),(251,15532653963203970646054),(252,3837359664329499344904),(253,1116972981668618280),(254,6490995067490967778500007690502168),(255,631422266302646373896481284137),(256,9445854497302610976981),(257,38388006967746292936851536),(258,7261944471490077648134444408799238),(259,1148536114426151056),(260,12913153249393488019533),(261,138555177050236),(262,72846488364282292471103628),(264,77380661434356520669864149),(266,115464222261430136812830767),(267,14093884498192760496175),(268,20942667468151899768765938646470885204936253879857407871754265),(269,436899197473046560),(270,13208337187766832455727),(271,176478126473248),(272,972895731307413637),(273,11363433067675876794373),(275,347128892685738967856649460709226756358185),(276,426024),(277,1085480223091335304),(280,1012731670886960647221872500768),(282,886432171481282706970367557735),(284,7121294481851969314957),(285,118761685901447),(289,77078319276470423518896193),(290,9408920467961378693161),(291,8191223660772775305358),(292,1085473625552068770),(294,936843839980765224),(295,12819202210),(296,1148554259388358860),(297,38388006967746843095203917),(299,132504104607784),(300,132503030603816),(302,31133418946813200335077414),(303,77078245480468785201938582),(304,16644743264),(305,1085469776657268881),(307,487335527000796358573901588477979444715540),(308,9408961005855583166655),(309,1466420),(310,9408771827179080302737),(311,37781330178395118065844232),(312,1130522268021588116),(314,1148553161084772542),(316,38387158345452511361024053),(317,70122309606508626136440880),(322,4612068857384620294164),(323,76171182027745702911541301),(324,16711688232),(325,1892404),(326,846774597487591476),(327,111225861386506744732450857),(328,8486398587000874860689),(329,1153060608667312316),(330,16644825297),(333,1581108),(334,126455045546025),(335,1253428),(336,233104854695996),(337,1581096),(340,1253416),(341,2039848),(343,37782510824070575877685256),(344,14021056788619625930829),(345,1148557009912398040),(346,122609976647776),(348,16711360552),(349,136896043286552),(350,940933566386332928226974343176),(353,12684992564),(354,1116977929470992516),(355,77078208564471987105857688),(356,138552828133500),(357,1148554810352066750),(359,77680605074109690333429893),(362,4685909891720541683777),(366,131955690741894),(368,106115557081250),(369,567659614592031335871745183804539561099324),(370,1720444885033271343),(371,1878068120661958733),(374,16980090932),(375,9408924968811555553442),(376,14429610036),(382,119687567288493311217205314),(383,7121240438656440869006),(386,562996686692458521),(389,140200551743650),(390,1148555360443424943),(392,7748194943147316844747545991725117),(394,96718677764131257546309673),(403,4132561606655657492524),(404,13577312601638340780073),(406,33853944744784538091667500),(409,188022797295683),(411,9076725928603413561488),(412,63473212974268260348764067593007374380),(413,950348591616016516),(414,9408920467960707399833),(418,229253879193653),(419,1085495067840979108),(420,9445818456958974992544),(422,16175145000),(430,31133049957863237821300743),(432,15638257704),(433,16980574413),(434,140203907473601),(435,1265580219130355732),(436,8264825944947502260245),(437,15101255893),(440,3791270980589315025942299066359079866242097156),(441,1013432525932642388),(447,1148513574035144756),(448,136352394780777),(449,99141067442040627991724057),(450,15053020595190753755202),(452,631424382291833152558794416260),(453,235851754250257),(454,932334193106534532),(455,8855121764102300934165),(456,446499651826177397732060170598082555486216),(457,1035919733248090153),(458,562996687028002836),(462,1032479775828323620644530274348),(463,9187478466036428456085),(464,1116976274834104361),(465,16107872462),(466,1013423728363749521),(468,9408848402670088265824),(469,932349587209011350),(470,9408839394920943370390),(471,419277061843628757120237297551784349638697),(473,76171182027723709994246197),(475,115465402853049207104331808),(477,423386195876323335),(478,1860056472676393039),(479,13577312602189103489072),(480,69521425955105634350530710),(481,572019281996005463),(482,93393689024843901089357865),(483,38387896273750158727315488),(484,1878047777884643348),(485,132506655056079),(486,436884902009708561),(487,89464532510094128935411720),(489,67102393526068135914029188),(490,2576175536713696674321311568568345),(491,588045150979127058151523619398018518089769),(492,2271892347914856037619194072154128),(496,487303126885849985666127102890797844348972),(503,911162256478245238451875618857),(504,2271892347914856037619194541916176),(505,3813846674439143418487930540430831094952435737),(506,15033171992),(508,1387177408666705940),(509,14362550358),(512,28135300469020532069232304747031250388287192449030),(513,14093884498193162969135),(514,8782540869556344792471200375939080),(515,138555176222744),(523,1148548762098712766),(524,16643522612),(527,1148550410560610466),(528,7708202052238864388925594861617212),(532,124825760307802113252712527),(533,10330559522983360274449),(535,7748194942241286616875219410231340),(536,77380661330763833635692734),(537,9408924968811555815614),(538,1711506409751666741),(539,34894767841059528587228249382283094105910736797742),(540,97868145918004),(545,1540300897656692758),(546,1540298698364862486),(548,1585320401457127441),(549,140202162405542),(550,15348263088608342982743),(551,119860458823823),(552,67133762608537995128238390456628027445),(554,980563363679079550956335546428),(557,3121521),(559,12101573075742717452295),(564,262470492295739758672506667017),(565,631421964071222995437049028649),(567,77078319276470423518896281),(574,1531276106215890964),(576,102769615608156209616855045),(577,126034427841464616423161862),(578,208915598368821),(579,8523395679932774629508),(580,4612235493319612186660),(583,9150274191577006022788),(584,12101528030948404568089),(594,876630),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(613,1787975236655292420),(635,945896811412547764048678862926),(639,13208440776058034995287),(649,122060220670106),(662,999893686149103761),(663,436896997912608790),(665,11806353092076122742801),(666,4990042280206309504203040901742740),(673,180875367579668),(682,999917326320287889),(685,172881056634385090885275160872789202903048),(691,15436669071),(693,11363577191111498047513),(694,2576128492271678013880180729520153),(699,51177002013390943920313896783812116486),(704,139102448779348),(712,12101532540046865457160),(717,193522570109007),(719,11363757328498919055401),(731,1144045712428351662),(734,8191138089631076319382),(737,7261637493191042538686624377397346),(746,1585320400517603353),(760,38388006967749042185756752),(779,4169401027416077533192),(817,208924054626364),(826,1153061708313116862),(827,113260906021007),(830,9335137976572322480292),(832,136904230830144),(842,136905372737751),(844,136354877808745),(846,2941225),(847,1139547611097366716),(856,3481897),(857,14499438108649850052614),(858,56494339993990114379708428226505752596),(859,7674638263316085088398),(860,1878069768117198868),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(865,13577312605487772336169),(866,1745043),(868,3136252754899148898312),(869,3547445),(870,3910998008641085620268),(873,3481873),(875,1148555359436914863),(877,855768601864618126),(878,37480722203628425615786028),(881,999919526551429270),(883,3514649),(884,3547417),(885,4169428084752600719442),(890,3252517),(892,3350821),(893,3252519),(894,1148538314254655638),(901,3547433),(903,14499618272979467206722),(904,12544263398417475207174),(905,14794766178158820032578),(909,262472306053458114634320543810),(911,548888),(912,26643054691),(913,136903559659584),(914,37480611406062145702838309),(915,3350845),(917,257511175503540295367743766536),(926,3547457),(929,1121518367436087446),(934,3481929),(935,2941257),(937,14942340130748496445506),(938,15237560095721782919194),(939,14610298737421724516418),(947,562996686692458516),(949,1878069768117198884),(951,2810153),(953,1544804499565822014),(955,999887088274006158),(957,37783101263999972829069344),(958,54500498020118270004719266001252843526),(959,1540287703248683030),(969,684627416702812184),(970,1008886589873487968),(973,3449191),(974,3481959),(975,572019281995890755),(980,169883070341180),(982,14093884496543492988990),(988,3481969),(992,1860053722890649650),(993,51177427936563469212387987541813526534),(995,136354073264332),(997,279794096136858633875023380488),(998,16912449588),(1006,3137877),(1014,10330568516987066195975),(1032,3579028655863706599444),(1039,14093884496543895789647),(1048,9408960992110882447510),(1050,1585329197751476249),(1051,32039670540121858879045636),(1052,1121520016703504534),(1054,1148557009912258735),(1058,140204713058492),(1059,123709488152729),(1060,5192928280801130306443336580513926),(1063,31133049971380634846961686),(1064,31133049971388881184170004),(1068,314468810313127516582057418777),(1073,3837359660480470450184),(1079,1261061223655587857),(1086,4685981958660562739248),(1095,186922681606163),(1098,15384967400829514850329),(1104,193520556679200),(1110,2150190453584585897409895756611588),(1114,572010485097414688),(1116,3579091711206761898004),(1121,136349240836228),(1125,11806425149670160670752),(1130,841825221755424045310129782788),(1145,12101532530699741241369),(1151,11806425149670295044137),(1161,15089828501747556081668),(1163,1711436585125765173),(1170,1540287703718486098),(1171,12618036870511105556559),(1173,2892057),(1175,1720444885033271358),(1176,99143871166979901547937796),(1177,779213455983067284),(1180,28412966809682178847457288),(1182,9408812373322977894598),(1183,3383639),(1184,2810185),(1185,31133308234813112372609032),(1186,3416445),(1187,4612194978516762591264),(1188,4612235516962065334352),(1190,31435023104301719850500104),(1191,14093884496544566927422),(1196,186922815889428),(1197,9408839395470833500310),(1198,1148536666665402521),(1199,11363577184513824161817),(1200,3383679),(1204,89464347867006408832720904),(1206,106115691282594),(1207,314474553079809160784370073648),(1208,463918596079403028),(1209,136350247157824),(1210,1715907196182986784),(1212,139654687866904),(1214,3137889),(1215,7674638256168252833927),(1218,9445881521099733917889),(1220,1616848897383784530),(1221,3416405),(1222,3579091735399373602836),(1224,3514721),(1225,2892097),(1226,34155733495837676966060064),(1228,3449173),(1229,16644251712),(1232,140204511797473),(1233,279808000370424893023302664236),(1235,3219739),(1236,14056914437307206746182),(1238,7748516845037847180157902568030270),(1240,8486011239495138730032),(1241,262470492037476332793191841836),(1244,314474553079777614144354091056),(1245,3416373),(1246,1540287703248216083),(1248,3579051200253008281620),(1250,3514709),(1253,3383655),(1254,1540300898059345987),(1256,10330559516384881221654),(1260,314474553079777614144353992736),(1261,115465033918152339079282710),(1263,169882936098876),(1264,1715904446934171668),(1265,4612235490570833002516),(1267,14228693133),(1270,136903425425432),(1271,13614165527149926465544),(1272,4686035980413936566304),(1274,229256698241084),(1276,628941247698974383220416757902),(1280,136903425425472),(1282,188574633771068),(1283,3579091724402914983968),(1284,3121495),(1288,3137879),(1289,1724930340168548422),(1290,139100905914530),(1291,10920940892388331929625),(1292,12618144956902162448454),(1293,4612235516961259929620),(1294,3449161),(1295,2892105),(1296,3837359660480604667912),(1297,31435650401713008331194376),(1298,10920981424784978264089),(1299,9445881522749001547998),(1300,136899398729752),(1304,3514711),(1305,13208364209916567248966),(1308,3449129),(1309,16644579368),(1310,124825649627337670324174870),(1315,4612235510914549940284),(1316,4612235510913610252320),(1319,4686022487209387999264),(1320,16710983744),(1328,2695449),(1329,193521630584864),(1330,208915733127228),(1332,4612172460518827065376),(1334,1531271707766464537),(1335,4612235510914549776416),(1343,3514697),(1344,140204511707358),(1346,34155733387751284634075144),(1348,9445746394417134698656),(1350,1787965337157812228),(1352,2576168111189560932868859259240518),(1354,1873515038850056200),(1356,139654687866944),(1360,136905304703040),(1362,9445818439365111021713),(1364,1148539963320828054),(1365,999903581686644878),(1366,38386973832974677473402905),(1367,562996687028002841),(1369,1535784652907249672),(1370,1711436586065436741),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,208923115102330),(1375,12138453053641413148710),(1378,1783483730447679532),(1379,1153061709319692478),(1384,42207877481547381159018757182532493448),(1385,34156139369260888378179616),(1392,8707709976289488437393),(1394,128453054316015210472013865),(1395,138555176222784),(1396,3579028655863706583048),(1397,136905304703000),(1400,314470321470415540720478142508),(1403,1261030437799796756),(1409,154487088627732),(1410,1117009818797883526),(1413,38387564200843729392771080),(1414,3449113),(1415,2629913),(1426,1080981565830127687),(1428,314474553079782138636850036784),(1429,38388006967749042185568304),(1433,13208364209916567281702),(1435,1661885442473639944),(1436,140204712845505),(1438,127005539819670),(1444,1116971876787560489),(1447,7969952822021810364549),(1449,1720444885033402430),(1454,13577880060690558484528),(1456,136354408882380),(1458,13208440776058102145091),(1461,1261030437799796758),(1462,25502392427),(1465,136354073321678),(1466,136353871487108),(1468,1144051203006005272),(1469,1135025313731870844),(1470,208915598417979),(1471,13208337187768711176199),(1472,10330559516385485201430),(1473,13208364209916567371863),(1475,210015244607582),(1477,12101532530699875459097),(1481,10920940901734180749329),(1484,972895723387936791),(1486,8892262985418631422092),(1487,14021056788617746849869),(1488,140204444623064),(1489,1139515171947372722),(1490,14093884491595690663998),(1491,208915598630972),(1493,1085495069049110703),(1494,3837359668177857445896),(1498,108202698242201285109817351),(1499,8782892482311045848846658036858888),(1500,16980574414),(1502,119861063303365),(1504,1445725307562344510),(1505,186931137388612),(1506,314470925970277394523451949088),(1508,1720480069539577939),(1509,7674638256168252850309),(1510,1085481319381696648),(1511,77379554463060768196919446),(1514,4686035998007800332320),(1515,1540282755445891091),(1519,119688342092277903713206338),(1523,176480140107836),(1525,29319919473846178935898120),(1529,1860091657988292718),(1531,1148557009912176828),(1533,69823657410009289765077124),(1535,1720444885033402462),(1536,8892267488468502978700),(1545,122060220809414),(1547,14020088513050138124341),(1551,193521630584926),(1552,1585320401456799761),(1555,210564866326588),(1559,4169450606599229415441),(1560,74357424381469331744276614),(1562,1612350795918622799),(1565,34156213156237183216386080),(1568,8892339564757392293904),(1569,309519165997544756919495245870),(1572,9076770979996407218326),(1577,1531270608053510169),(1578,14093884491595489370191),(1580,272378244514564324466885181462),(1581,12654934865557425012774),(1582,1148557009912316094),(1584,4685981958660562739208),(1587,279807698139001511263187812377),(1589,4649079464411789738028),(1590,8301967182757513920662),(1595,1153061708313141438),(1597,1950091627557437460),(1599,77380661434359816385658904),(1602,9076770979996205965462),(1603,131956831232041),(1604,77380144848956864352092305),(1605,972894631594926228),(1611,136902083084328),(1615,1121518367436087431),(1620,13577312602188096593959),(1627,13577312605488242237457),(1630,1787965337627672585),(1631,111225344864159681416273961),(1633,8892253977669620867212),(1635,8892253978219376681096),(1639,89464680084040121072164881),(1640,1108005919353659542),(1643,61147003104704681136571173945312116802),(1644,140199679279254),(1645,968378385436033174),(1648,96718677692073663508422681),(1652,1148522370530853014),(1655,1121528813534683332),(1656,63473212966837899587181743815665393708),(1657,886453928013460644046087454743),(1658,4686036005155297280032),(1659,1711437685778292789),(1662,9335133426783810166805),(1663,1711436586065240109),(1665,1153060608667312321),(1666,1878069767647412269),(1667,131957436235919),(1668,1711436586065338413),(1669,4169432588350617026568),(1677,14094316844858177626215),(1679,193520556580881),(1686,2576128491667288936085707345477676),(1691,9335174030110970544343),(1693,117661570228367),(1696,1134986279256858705),(1700,1261043631469527057),(1703,2576128491667288976624701799546886),(1704,138001461330070),(1708,136354543165644),(1717,14093884498193834369086),(1719,1544748417559986184),(1721,38388006954236044213231703),(1722,4169428079254438543428),(1723,122609976647877),(1728,14093884498193834369118),(1730,15237582618667923464254),(1731,2576128492272046993798198600974340),(1733,123314344747334449559617602),(1734,11806353092076257017881),(1738,10920940892388331913241),(1739,126457663250599),(1740,14093884491596093415511),(1741,1657456611449176161),(1743,13577312605488242360365),(1744,1585336895406874711),(1746,3579091724402780667936),(1747,314473646385412919117069566022),(1748,14130701413602044952663),(1749,446468079780826202061856875920495798173762),(1751,14905541226988472623148),(1755,15089733919008555704326),(1757,116561924366473),(1759,14647097636781151133702),(1760,8296352310013454361379438493581316),(1762,96718677764131257546350633),(1765,136904633532440),(1767,1711473419906539573),(1771,11363487112520941248532),(1774,14610330271413866733609),(1777,208915598770227),(1780,132506654974148),(1782,111225344855152482161532969),(1789,172881056756032506483387056553678235385860),(1791,1711436585125814325),(1792,1121514519011033236),(1796,14093884491596093481054),(1797,633902377990588238711661789334),(1799,1153061707239112815),(1800,16710631448),(1801,13577880060690558361617),(1802,382835106928304134),(1809,16644235396),(1816,16644841678),(1818,124825649627337670323806215),(1819,140204377366732),(1827,15101182099),(1834,2150158273491163044391430960373764),(1837,9150269676428479438901),(1840,32039855016569794759639046),(1841,438269161913992367455987286096),(1842,38388006895679902000316438),(1844,141304224686144),(1846,141574580437472461531079393264545567080473),(1848,279803768539670353421751623705),(1849,16644841695),(1853,1035947775090065607),(1854,1589817399853654021),(1855,8191129076934129139854),(1856,139104396042452),(1857,136354073247823),(1859,136352395419820),(1860,21104029996757999467943174895263260718),(1864,74357719601440902302318798),(1866,572019281996030039),(1868,31435650401707508222795784),(1870,314474553079777614144354091049),(1873,1540300898462031959),(1882,14295875717),(1883,2576128492272046993798201755557932),(1887,9076811514592278274198),(1895,140204713124055),(1896,32040334654437557770166290),(1898,186922681647181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22057c10102e5 0x1a2424b84a70352 0xc4c13a413384aa 0x16441f941738c1e) (w 0x20c03841a980da 0x1c675a8009028e 0x11720d6c34b04e1 0x1c2029cd9700a6)) (q (w 0xcb448b407182da 0xa4460941df83be 0xa460b180d684eb 0x2b2245c4ad0011) (w 0x2b60b68cc7089e 0x331c05683f70011 0x68c32f444f84b2 0x279c28e41a38cb2))) (q (q (w 0x6862be81a1041a 0xfba246c4e50aa9 0x123406e43ef87d2 0x1c2c18585093a) (w 0x32fc6358dc481bb 0x17dc1798650891b 0x50c66180088927 0x23c2aa815109ca)) (q (w 0x45450a82f3061e 0x50e003849d02da 0x24400f84e51cfd 0x1c0b6811507ee) (w 0x13bc118838482a3 0xdf2118c4b907c6 0x2f0a179c37708d2 0x65401a43779cc2)))) (q (q (q (w 0xdc020833b03a2 0x109419f8e6106de 0xd3c22e810f0812 0x12d425c823105e6) (w 0xd600381090c2a 0x1172020c19705bd 0x43e1a7835906ee 0x10614080410505)) (q (w 0x12740a884b10011 0xb7e09a83aa83a3 0x1b0a19dc59f064d 0xa0a1b7c5950466) (w 0x22da1bbc2810e4a 0xc2c1e944698f3e 0xf4e003807f0102 0x16c227c16d089d))) (q (q (w 0x12566a481251002 0x1c224bc2b91035 0x1c6362825902a2 0x51a24cc2b91029) (w 0x151440d410d821a 0xd861b085168943 0xfc65480c70801 0x285c09285c9077e)) (q (w 0x28e458687b91572 0x1cdc39c89bb143a 0x1f2c46589950e6a 0xb5c2a5823f07d2) (w 0x3542255c16300da 0x19cc42485f700a6 0xc18981150596 0x2ca2029c6830c0e))))) (q (q (q (q (w 0x12ce410823f07d2 0x7aa262c4050f21 0x7d2266c73d0dd2 0x7d62a4823f07d2) (w 0x68e36589610345 0x22029c4e700a5 0x16dc2e944d78b06 0xff4041857b1802)) (q (w 0x9d42aa44dd82da 0x1c0b6841b09be 0x1386273807884eb 0x2bda190cbc10641) (w 0x61a271c323161e 0xb6c07141878b1a 0x13ae51d88a481c7 0x3a620d2c1a5028d))) (q (q (w 0x6e227ec80100d2 0x2cdc1df41b98686 0xfb44b7871b0772 0xe421dcc54b0482) (w 0x29a1c8c6b10e9a 0x4dc28945018d1a 0xf9e1f389b28a0b 0x141e207840d1da1)) (q (w 0x142e256849b0011 0x200403483eb15d1 0xb4c16d8ac48a1f 0x12bc67b891e8a27) (w 0x246441a8787128a 0x1ab228bc8a511ee 0x5b405380b706c6 0x145c49083638626)))) (q (q (q (w 0x58c287881101e6 0x23dc452891907d2 0x1b140d286988a2f 0x17c091803f1a16) (w 0x21bc4004037806e 0x10f408a80fb06c6 0x77449088f71182 0x33406380370d7a)) (q (w 0x1cf437481630a2e 0x229448c88350f22 0xde48688c111ee 0xe405a85e90aed) (w 0x27044e88427024a 0x262c01b88d901a2 0x1e443c386e90d96 0x24640b183e9106a))) (q (q (w 0x235201bc8f7114a 0xfe3c38e7d1316 0xde4118a3b006d 0x1e4427a80df09f5) (w 0x1b9c37489450e76 0xf4c5ce40df8dc2 0x12b403b800916ea 0x96424d816d015a)) (q (w 0x13ec40084b507b6 0x1c203bcd1f09ea 0x29241f588010936 0x12bc48f82d70c46) (w 0x1c647b88a502c6 0xc9424281f303c1 0x1e1c39e894519c2 0x58c48680770f22)))))) (q (q (q (q (q (w 0x2484018891f05ae 0xc647b88a500e2 0x143c48f81511771 0xc446c80d1155e) (w 0xdc47b88a502c6 0x3772018c8231476 0x28746ca82bd0996 0xb4c13e870b128a)) (q (w 0x3343c887870f12 0x2ec53188631492 0x152c1f4806d121a 0xbfc04883a2806f) (w 0xa540554071800e 0xba411c808f0aaa 0xc04038832b05c2 0x5740b08801022a))) (q (q (w 0x247c3518623006e 0x24640188921095e 0x1c41188f70846 0xeb4256825080e3) (w 0xd3c3748b6b01e6 0x1b45318d0b0f22 0x45405b40778a96 0x1dc0ae8307095a)) (q (w 0xc447b882300e2 0x2e6427840719232 0x1d243c38b811576 0x135a03bc3e90dc2) (w 0x1444229851b06be 0xafc0c389030c22 0xe1425a87270082 0x24342cd84f10dba)))) (q (q (q (w 0x152c1f4863b1182 0xddc3d687108083 0x1ee455d836f0076 0x1e2c3748961143a) (w 0x1043c887850f12 0xd044af8195032e 0x1784204840d067e 0xf24213842d0bd2)) (q (w 0x11e403b89bb1316 0x344486863b093a 0x1c447b891911b2 0xee4118031114a) (w 0x115c19584b51cc5 0x49c30a81150602 0x109c31f8409081a 0x152c03b898b128a))) (q (q (w 0x5fc460847907d2 0x188c06881b71002 0xc418282d3059a 0x1a8c47b882311b2) (w 0x2464490803b123e 0x256a01dc8a500e2 0x109c2738409022a 0xc423c80771316)) (q (w 0x208c46c80d111ee 0x246445280710076 0x20d42a584c48077 0x8fc0b180bb00da) (w 0xc448c803b0083 0x261201dc82311ee 0x228419640718c1a 0x25143c880e30c7e))))) (q (q (q (q (w 0x12fc37086e91376 0x1b445c81250972 0xc0455240ab8c46 0xf741188920815b) (w 0x2ee257891e816f 0x240ac83d108b9 0x105424d84ad16c2 0x5bc18081150c2a)) (q (w 0x188c028417f914a 0x2e74245405185ae 0x139c1e98aa904c6 0x5b402889210936) (w 0x2dac1e680f31002 0x12bc48f80df05ae 0x1c0b188c1121a 0xc447b882302fe))) (q (q (w 0x18fc48f417f8076 0x6540cb867d065a 0x17a42f083dd12be 0x109c23e82cd09f6) (w 0x262c4a283c90f22 0x1ba419f83411376 0x2bdc45c86c90dc2 0x1b406885b91182)) (q (w 0x39a417580ac834b 0xd0419640ad914a 0x18fc2cd81dd881a 0x25143c88427085a) (w 0x188c37086e91316 0x10b40ee863e83c3 0x7764c58945084e 0x9c09a820d03d9)))) (q (q (q (w 0x3004012807d029a 0xff4041857b12fe 0x96003825b0456 0x18540a88cd10011) (w 0x2e040798025004f 0xc1416d82cd03c2 0x107c49080ad123e 0x6940ae81611002)) (q (w 0x16e401888c108f2 0x236406888f70076 0x1c452882302fe 0x13ec42280b6804b) (w 0xf2439d8791059a 0x22e437086e70dd2 0x344460890d15ee 0x94557891f02c6))) (q (q (w 0x208c01d817f11b2 0x128c012c03111ee 0xd0c2a181b88063 0x1f628089208077) (w 0x14740e285110a35 0xcfc2b7895f032a 0x109c216863f0bd2 0x1b844dd898b128a)) (q (w 0x336a056c62301a2 0x159c60985ff053a 0x103409383b8816f 0x2d741c8414d8ae2) (w 0x53421387690f72 0x152c12083ed1656 0x20041d28e30829b 0x56405b8511029a))))))) (q (q (q (q (q (q (w 0x243421e84d50602 0x12a448f84ed1182 0x109a0a6c6150306 0x1f8c4c5879b040a) (w 0x5320bfcd810fc2 0x1b40568b8101e6 0x3443b382d31232 0x247c01888d91046)) (q (w 0x9403e80250952 0x7b203ec8a509d6 0x1c4b640ad800e 0x6960038a14829b) (w 0xe320dcc00705c1 0x1c12441c5800e 0x7b60038bfa83c3 0xdfa0f9c007049d))) (q (q (w 0x1c2de4205800e 0x8ae003852c841b 0x121a11cc0070aa9 0x1c1854249800e) (w 0x9460038262849f 0x19a051c0070145 0x1c1234067800e 0x98e00382ee848f)) (q (w 0x6f214ac007073d 0x1c04241bd800e 0xd340d08e86800f 0x23640688767059a) (w 0x3443b382cd0656 0x247c0c1834911b2 0x95c01286a10952 0x21641188a500fa)))) (q (q (q (w 0x5643e383cb016d 0xc0408a8505094e 0x60c042807d09aa 0x8e203ec025114a) (w 0x12a4012408589aa 0x60e55788d8804b 0x1f4012891f0062 0x32140c740259046)) (q (w 0x2dc0ac4031882a 0x2de4cd802480fb 0x920d0c2a50049 0x223c01a42578552) (w 0x41c25c88010eae 0x13c422f8d1f11b2 0x243446084630b36 0x1c2c39e83e9004a))) (q (q (w 0x28743da898b0f7e 0xfbc3de89910f6e 0x12d4704429d8a8a 0x28417a807d0b86) (w 0x1ecc4e58961053a 0x5ac081825707de 0x94490858d016e 0x23dc48c89030a8a)) (q (w 0x94189833c853b 0x25f42cd429d853a 0x1b8c3e342bd903e 0x107403342bf96c2) (w 0x101409640678a6a 0x1e443c3835906a6 0x8f40b28d1f1442 0x4b62a4806b07d6))))) (q (q (q (q (w 0x243409681d11001 0x74c030810683a3 0xc741d788ad158a 0xd432e82f505ee) (w 0x25844cc8a1d0806 0x1f5439e870b0d96 0x32c06987db0f9e 0xe540288a65057a)) (q (w 0x74448f82d70c46 0x95c2a4812d1002 0x2434460846311b2 0x240c49080b7004a) (w 0x40c30a853480c3 0x94073841502d6 0x31430a806681cf 0x5ac48f8103072a))) (q (q (w 0x236409681d11002 0x2434030825701ce 0x18605b8903004a 0x4b4400831303fd) (w 0x23640308903121a 0x2dc12b802508c6 0x139c18983c080cf 0x184012816b0206)) (q (w 0x18647b829d00ce 0x38c4097823b01b1 0x940be84670206 0x159c3bb807280cf) (w 0x40c26a884700ce 0x19e012806102fa 0x12a473d86a51511 0x3afc0be8847094e)))) (q (q (q (w 0x119c0d081090c2a 0x184122802500c2 0x5445a4407380ce 0x40c1e082f5063e) (w 0x1f6c39e8e3109a2 0x3c49082d714ca 0x247c0d088a500ce 0x119c0be80730952)) (q (w 0x26ca007c061004a 0x262c4a284850562 0x19e1698c4280c3 0x139422e84930455) (w 0x184406e818d06be 0x1e2c2c5839080e7 0x1ac0b28d1f1876 0x37611f854b07d2))) (q (q (w 0x1aac2588313015d 0x374400831700e6 0x184447b89190a22 0x1ce0128103001e) (w 0x1c2c4cc8a1d0069 0x1f6c3ea84bf0e7a 0x24843118a65148e 0xb5c1ca80cb08de)) (q (w 0x24344608073123e 0x118c46c854b07d2 0x9428880dd1002 0x3c30888f71232) (w 0x7b42588b60806b 0x9400781030166 0xb342b7829280e7 0x20041e68c2f01ba)))))) (q (q (q (q (q (w 0x24642a5861100e6 0x2cc1034073801e 0x5ac4ae80a30bfe 0x2cc12440a38206) (w 0xf345238801096a 0x1cc48f82d70c46 0x40c05189210d56 0x24641f4800f004a)) (q (w 0x2dc01a88f7062e 0x40c15f403584ae 0x10546428b7280e7 0x3a051c61119a2) (w 0x2de25780351d02 0x28e08184630145 0xf6c17981cb06f1 0x14742ee834f067e))) (q (q (w 0x4dc2be893308ba 0x1f1c115847b0836 0x376117890d16c2 0x8bc06e857b1911) (w 0x8e425a865881bb 0x17742e982550b16 0xbd4039857b07fa 0x166c35380dd04f6)) (q (w 0x5ac30886530c46 0x1d241e580cb0206 0x200405487e10f0e 0xe5406282d7079a) (w 0x28c46c88f7114a 0x3c2a6891f004a 0x1e189800680e7 0x2004039892109ce)))) (q (q (q (w 0x2dc48f82d7079a 0x23dc01281a1114a 0x38c201ac03504ae 0x3c012884706be) (w 0x12e40f4400f806a 0x76c1a0878b097e 0xd61448c96804b 0x109c00d800518a9)) (q (w 0x163461a8cd6800b 0x1034002881b0942 0x1ee421384a50bca 0x1ba44c589cb12c2) (w 0x1e1c3c2878b0e7a 0x270427d83410f22 0x3a002c3e908d2 0x58c002401b8556))) (q (q (w 0x17c01f400581a2 0x13ec3c886e9024a 0x3a01fc1631022 0x2abc0024073806a) (w 0x23440c88a00800b 0x3ec5b540a38006 0x342c3c883590dd2 0x334063806d14c6)) (q (w 0x2a40b18a008153 0x22ac4688c870146 0x27ba051c8d70006 0x2a619482330362) (w 0x1452051c0a31029 0x204681818b1b76 0x91c195814d0b0a 0x63425884e50122))))) (q (q (q (q (w 0x1ff434982eb0c3a 0x2de2308003113a 0x16fc1a084b90db9 0x23cc2cd84f11b3e) (w 0xfa43a487870f6a 0x61c252837681bb 0x257c15e81970dba 0xd042f485e1081a)) (q (w 0x26ec4c5842d084e 0x2dc2c680a901ba 0xfa42348c870c76 0x5740db8003000a) (w 0x28c068806d0c2e 0x227205bc43d08c2 0x19a06ec003054e 0x17c43b382bd0972))) (q (q (w 0x2a457386230406 0x1b400280b701ba 0x11840518c8701a2 0xc1f48469087a) (w 0x13ec01289c0800b 0xd0441b402587d2 0x109c18d8ba508be 0x258450e8481085a)) (q (w 0x1edc385898b0792 0xfbc3df87b50f66 0x9440e8a29047e 0xc40d858d0c76) (w 0xfa423480a3190e 0x1451440258006 0x12e408782f280cf 0x26442cd84f1096a)))) (q (q (q (w 0x1ef408a898b143a 0xfa41f787b50f6e 0x32c03380b7903a 0x28c6438607004a) (w 0x1440d843d08c2 0x36c61d40678006 0xb4c4d982330152 0x1bbc1f483950ece)) (q (w 0x163440e84690e1e 0x12e431182bd04a6 0xfa410185f10ae6 0x6cc55f40db9036) (w 0x36c6df835908be 0x36e101825317be 0x206c2c68067104a 0xfa42348005103a))) (q (q (w 0x11840518003190e 0x45403e4005887a 0x39e587823080cf 0x3ee45c812507ba) (w 0x10f45508163007e 0xfe0368909117a 0x13cc20783591b0d 0x1d343c884271716)) (q (w 0x1b8437286e91316 0x1b436481250682 0x17945da41038076 0x262c4e584270e22) (w 0xdb437086df07ba 0x1b436481250206 0x20dc1968a1a8207 0x13c41a083590972)))))))) (q (q (q (q (q (q (q (w 0xaf401d88f31716 0xe3c01f41078c46 0x10f405180051042 0x2acc216400588c2) (w 0x4262328680807f 0x285c6eb856b06e1 0x1c2c365898b1702 0x32fc3df87b50dd2)) (q (w 0x22cc01d8109047e 0x118446780d111e2 0xc23288ef0b1a 0x272c5198426821f) (w 0xdb437086df1316 0x2a4209bc6c9024a 0x109c1b685e10bca 0x4220a6c58d085a))) (q (q (w 0x18a45f94109800a 0x1ad438d807d0ec6 0x1d8a0c5c43d096a 0x62c0a6876d0346) (w 0x4dc0ae8109022a 0x321c08783e507be 0x1b406888f11166 0x163423088cf1032)) (q (w 0x119400288ef11ea 0x141c5c540058006 0x1b944c5874d084e 0x426036803f0dc2) (w 0xd645bf874f05e5 0x2d438885e5081a 0x1a7451240b5884e 0x1c441b681b30a56)))) (q (q (q (w 0x2a62087c3df085a 0x247446e80d10322 0x14413890711f6 0x119423080030036) (w 0x1c444b4005801e 0x1614127407182c6 0x53662e80b98172 0x19ec30380b9158d)) (q (w 0x64411f84c48173 0x1c444b88350317 0x1c603688d111ae 0x227448081630c2d) (w 0x4de09b8108831b 0x504513858b094a 0x1b841e482cd17ee 0x19ec303843d024a))) (q (q (w 0x5320a0c0d100da 0x3440c681410522 0x194c303806d00e2 0x19ec3168003190e) (w 0x181c41e8c7e80e3 0x118459c80710cf6 0x20d40b1818a8283 0x53603688d1112e)) (q (w 0x2ba406b815d00f1 0x534068818d0322 0xa1c1f4865300da 0x35e10f81fc80f3) (w 0x1c0c6df894508a9 0x2a140e9835906a6 0x13820a6c23f05ae 0x1e406bc0d702ba))))) (q (q (q (q (w 0x504153828707d2 0x1e60018c8708c2 0x41405c8aaf11f1 0x1e440c88cf054e) (w 0x118423280050036 0x1e4a002c00f087a 0x75c64f82950442 0x13c203cc60709ce)) (q (w 0x1d343c88abb01aa 0x3561f486e50dd2 0x712018c6070061 0x63c6bb81d70476) (w 0x48406282210876 0x181c06a803101e6 0xaf2018c41500da 0x48421380b50bc2))) (q (q (w 0x227403b81091316 0xa9c25288a9112e 0xc21e8ae902c6 0x28c06883e900da) (w 0xc643843d0062 0x2d633d82108063 0x2d4038cb3900e1 0x3ec01940318062)) (q (w 0x181c15388a302c6 0x105448488bd00da 0x321c05a8cfd123a 0x58c55040b58006) (w 0x22f400189010206 0x247207dc0d11212 0x2d446b80fb00e2 0xc60188003190e)))) (q (q (q (w 0x12d455d8a1f09e1 0x181c6248743069e 0x327c086407187d2 0x10ec19f8bad096a) (w 0x3cc09080c50442 0xfa403680d500e2 0x1c60018c87082a 0x22b44d1835318cd)) (q (w 0x25145b683f900c2 0xa0c0cb840f081a 0x26ec4c584270bd2 0x3740548ae701a2) (w 0x2ba4197834102c6 0x1dc068803b007e 0xc643843d0146 0xfe1f4803100da))) (q (q (w 0xfa008c6870021 0xf54550403f80e2 0x2a82030c909117a 0x22f4036812501be) (w 0x58c00888a280e3 0x1c448d40118006 0x29845b540718022 0x20c41a780f306f6)) (q (w 0x10ec19f8bbd127a 0x3940088071018a 0xc6438061123a 0x4620a891b00da) (w 0xfc00882a7050d 0x3adc4dc40118062 0x203c11f82d70966 0x94c2f88573054e)))))) (q (q (q (q (q (w 0x207438f8c87104e 0x20841f480031036 0x1e400884af104a 0x2dc51440318022) (w 0x321c21e80250196 0x205441080031036 0x9630380110062 0x440128ecf104d)) (q (w 0x1c7c2c680da804b 0xfe1f4881b103a 0xfc41382a701ad 0xc440a8025104a) (w 0x321c008882107d2 0x1400780030036 0x227455788d08023 0x237455788a8804b))) (q (q (w 0xfe55788a28063 0x75c3ca82dd0441 0x18630382b5193e 0x65c5b286cb04cd) (w 0x190c4f187990fb6 0x182038c6230d72 0x3c00880050946 0xc6c0d987c280c3)) (q (w 0x49450b8dd705f2 0x1ba438586cb0142 0x8fc036876d0ec6 0x32fc08987b280ef) (w 0x43c2f485e10bca 0x8fc08a8077084e 0x23c447d88f50b1a 0x233c1b486811166)))) (q (q (q (w 0xc643860711de 0x1e61e48a9480ef 0x6c03084a900ed 0x28600780050022) (w 0x28e03681370249 0xdcc08a817100f9 0x225c16b8e9d05ea 0x35aa03ec43d004a)) (q (w 0x102417a84270fba 0xc08a88390782 0x129406880a302ba 0x7da051c58d087a) (w 0x5fc3f183590366 0x34405184b51b02 0x10f42c684a500fa 0xa9c0188003004a))) (q (q (w 0xfa018c003190e 0xc401fc8d7054e 0x1403b80a10136 0x184007801b0022) (w 0x4425488188063 0x135417a83c080c3 0xb5c4dc811502e2 0x203c11f80610136)) (q (w 0x208440c8827054e 0x4400280311036 0x6e00780030036 0xc600880050752) (w 0x233c1538aaf1135 0x206405c809b0062 0x4600d8011001e 0x134c34282690861))))) (q (q (q (q (w 0x1400d80110006 0x1600782ad001e 0x464918aaf11b9 0x272c4b08d1b0469) (w 0x35dc3a1401b8b1a 0x11841108e0103c6 0x186153800e8063 0x30c4025804d004d)) (q (w 0x5740b081150fe6 0x118420a86070006 0x2ac06280308097 0x155c69b88a70096) (w 0x142dc800f08c2 0x203c03988a91126 0x50c34f403180c2 0x19742cc86cc8097))) (q (q (w 0x1f8408384ef17fe 0xb6c0ee87490f0e 0x188c18282bd05a6 0x5843f9804b114e) (w 0xc444b80d10206 0x227c44980050b72 0x22a40398549101e 0x3c0018061113a)) (q (w 0xc434a889a8063 0x14c002800f00c2 0x26a018c005001e 0x144482404d955e) (w 0x492030c8b7120e 0x1b40b188b901ce 0x2dec013407387ba 0x1cc06282211916)))) (q (q (q (w 0x105446289231a82 0x26a203bc43d094a 0xcc419a8a6f0cae 0x14431189f114ca) (w 0x9a028c2d70a92 0x37c1a38b6b01e6 0x144464802b100a 0x152401983eb00ee)) (q (w 0x108c303800300c2 0x155c2308d37082a 0xaac0b1843d094a 0x45415a87428057) (w 0x1cc574402b8056 0x22dc2ad88d08067 0xca039c06d02c6 0x1fda019c06d02c6))) (q (q (w 0x22aa025c0d10096 0x49401986e1068a 0x1b40b183cd0096 0x1e2019c69f059a) (w 0xb3401988dd01a2 0xaac03681630d3e 0xce21e802b094a 0x144462856d11b5)) (q (w 0xcc008816300e6 0xaac001843d094a 0x31042e940118056 0x2437085a90856) (w 0x694258849d0792 0x1a3c34f8579059a 0x13434a88cf0aae 0xac00888cf06d2))))))) (q (q (q (q (q (q (w 0x321424540118d2a 0x1054230811519a2 0x954115402b8c0e 0x30c2019c4df04ea) (w 0x17f42fd845900aa 0xc2430383a719de 0x30042db85d704a2 0xff42bd816d0106)) (q (w 0x54400180330012 0x2426e861b0aae 0x1fac08a81510066 0x20640158815025a) (w 0xaac008881d1036 0x3c00186950aae 0x2412008c031000a 0x42015c8d1155e))) (q (q (w 0xab4007800500a6 0x3a5447b4005801e 0x23a407f84a91206 0xe4c0ac400f800a) (w 0x130c6d34011852e 0x4d4056403186b6 0x2464007891e8097 0x843db400f9242)) (q (w 0x172026c23f197e 0x10fc090405182d2 0x26446d0826080a7 0x188c32180558fb2) (w 0x246400288e91242 0x29b446c4073801e 0x190c3ea899900e6 0x188c411800511d2)))) (q (q (q (w 0x982039c921001e 0x1449088e9097a 0xfb41f4805080ef 0x1bc43f4896f0dd2) (w 0xe142ca82e50466 0x1b463089b30e26 0x2434460807709d6 0x1448c892111d2)) (q (w 0xb4c45289190702 0x1cc007882305b6 0x15c402a863e80a3 0x23a448c89210c46) (w 0x146028800f000a 0x9dc036854b03a9 0x84c39087c10546 0xef45a989b30eae))) (q (q (w 0x15c4093870b12c2 0x256450d876d0ec6 0x14446c80d10816 0x230403982d305b6) (w 0x144748823121a 0x248400786231232 0x269c0984051914a 0xb9416082fb0e52)) (q (w 0x25843aa8bd7125e 0x130431187cf127e 0x15600288e90822 0x258449782e50d99) (w 0x314c46c40738982 0x1e146d088f70946 0x121467f80730ec6 0x2464411890d00aa))))) (q (q (q (q (w 0x1044490800f0c46 0x14600288e900a2 0x100413f81c9051d 0x35ac2f3821d0546) (w 0x1ee44de84ff1666 0x24fc4e589611c6a 0x1f6c3e787d70d96 0x188c48688c10c86)) (q (w 0xd5428f86990b1a 0x23a41e184c30982 0x3a541304055800a 0x310c1f2818680e7) (w 0x1de31189b30d9a 0x1ce002807311d1 0x272c4b0821d1ad5 0x236406889590ec6))) (q (q (w 0xb4c16d807700e6 0xd5426084c300aa 0x243446083c30d32 0x2294411800511d2) (w 0x248400780510a3e 0x128c0c140519232 0x1f644c8883511ee 0x248416b891914ca)) (q (w 0x3e0288823001e 0x14028c13f123d 0x1a3424f800a80ab 0x9f46ca400b91ee) (w 0x1b4374870b0242 0x1de0bc88f680e7 0xa8c03680531575 0x23a435c86e10e92)))) (q (q (q (w 0x3845824053800a 0x16ac33c841704e2 0x14c06286c50746 0x1448c88f708ee) (w 0x3c181860b1046 0x2fc0da4053896a 0x240c029868d0112 0xb3a029c00f0606)) (q (w 0x388c2fb82dd169e 0x9b433a86790222 0xc0c30583a30b56 0x18f4569407982de) (w 0x20040b08241006e 0xfa4151854b00f2 0x3c48c88f708ee 0x12d42118823000a))) (q (q (w 0xde48180530946 0x1ee4151854b0431 0x1e243c5870b143a 0xfa427887910f0e) (w 0x14474890d1182 0x3c32989191046 0x108c00783030016 0x2aea005c903006e)) (q (w 0x5e447b8c1f087e 0x1d343c382a31702 0x1db43b4898b0dd2 0x236423a80d112b2) (w 0x3c48c88e90016 0x1544118005114a 0x2940148bca8017 0x1fc1c38091048e)))))) (q (q (q (q (q (w 0xc0c1c48eb501da 0xa8a014c16f0c1e 0x1d34374878b039a 0x20041c181610ea2) (w 0x147c48688c10052 0x12d448c854506aa 0xde00288e911ee 0x14e400816109f9)) (q (w 0x3c01484e90745 0x23dc02984770a3e 0x23a41aa89190a8a 0x11dc01b8823000a) (w 0x128c0078823000a 0x3952014c8a50016 0x25c41a084b70976 0xfa46ba898d0076))) (q (q (w 0x34403b840b0a8a 0x2c01488d908ea 0x14474890d1182 0x229400789191046) (w 0x15bc28883608017 0x1043bd8a69032a 0xb5c0b1891907d2 0x1447480ff123e)) (q (w 0x3e48188230016 0x17c6db8367023d 0x86c297894d070a 0xaba014c35502c6) (w 0xbf41c28cbd1b6e 0xd540b1821b0976 0x4742f38c7a806f 0x13e45118e6d0f22)))) (q (q (q (w 0xa407b80f5006e 0x39c405d82d7128e 0x243446083e906aa 0x1a640b1800511d2) (w 0x122014c51f1232 0xa446c803b955e 0x208c00288e9001e 0x2a007c2610016)) (q (w 0x3c46c80491cb6 0x12a005c00511d2 0x388c46183ab011a 0xfdc048801f1796) (w 0xa624882a2801f 0x1b14020c00f0a15 0x162c17a825b0097 0x30845ff892f1002))) (q (q (w 0x28c43c287e702de 0x2c25e814f127e 0x12bc48f8823114a 0x98400288e91206) (w 0xd9428540559242 0x2294005805500bf 0x21bc4958c2080ab 0x276c10b843680ef)) (q (w 0x25843c883f901fa 0x1ba44dd8945127e 0x1b409086e10dbe 0x147c2dc83510546) (w 0xa8a03cc4bd0c46 0x1de4374812100da 0x24344608079088e 0x247c41188a50016))))) (q (q (q (q (w 0x23a449084bd01fe 0x28442214079800a 0x36dc3d5838509ee 0x1f61a883570d66) (w 0x1f9c5ff858b0081 0x3f403e84471462 0x96c04e87cf0f0a 0x1dc03c8801019a)) (q (w 0x188c25e816f0d8a 0x16e448688c11242 0x247c28f88230016 0xc0400288e901fe) (w 0x2c02b88a500aa 0x98402a8005114a 0xa8c5818b808083 0x10446c80d10816))) (q (q (w 0x208c00288a511d2 0x23c021822a8083 0x2a9400781b905d2 0x35cc029858b04b6) (w 0x13b41808921097a 0x17c0b788e906aa 0x208c002800b0d8a 0x6a2021c9030a92)) (q (w 0x24fc3a6879101fa 0x1b9437489bb128a 0x1562a486e10dbe 0x162c12d81750095) (w 0x248425e8d7300a6 0x12bc48f80430d16 0x240c1aa84eb0a92 0x10418080f30016)))) (q (q (q (w 0x1445288e91046 0x8b42fe80928087 0x6e42d181c1167a 0x5bc30983010656) (w 0x4d41d583368097 0x5bc180825b03c2 0xfac0b08bea80a7 0x142c2d0800e80bf)) (q (w 0x14c362816f0602 0x3a0c27b40778c26 0x258425687ab0936 0x308402f87850d66) (w 0x23044908623097a 0x2c2dc800511d2 0x2004345882300da 0xa8c029804b00ee))) (q (q (w 0x147c07f8613123e 0x3dc079800b0086 0x1447488230082 0xa2021c261114a) (w 0x249449384b71cc2 0x1d8c3b4893f0e9a 0x3dc452890d14da 0x23a4205882301ea)) (q (w 0x2f3c7184029800a 0xa447b89730d42 0xc04079800b1206 0x11d446c88a50082) (w 0xc42014c0050086 0x258416d833907c6 0x1d8c1a88305131a 0x3445368279097a))))))))) (q (q (q (q (q (q (q (q (w 0x6f2025c0490816 0x12c47b86a100a6 0x153428889211756 0xa428f861300ae) (w 0x3cc180804311b2 0x23a448688c10082 0x2c2dc8823000a 0x58c5ea4029914a)) (q (w 0x388c006404185ae 0x2a04138834b02ae 0x126c25687c70b4a 0x1252006c6c50626) (w 0x208c0b1800b06ce 0x38dc00640438052 0x126c02180c5095a 0x2abc46c80411242))) (q (q (w 0x23dc23b800b00a2 0x1447488230052 0xe146db88b8801b 0x13343bc404187c6) (w 0x288c07a80411d46 0xd5425e83bb1272 0x58c036854903f2 0x58c06f8b6a8083)) (q (w 0xa41d0800c8087 0x140b3891e801b 0x27d4370404b801a 0x15e1878c6c80a7) (w 0x1adc0fd80911c8d 0x236202fc22b049a 0x3413780d10946 0x12e01488230096)))) (q (q (q (w 0x42c71181fb0301 0x39cc0b8805e80ef 0x20041ff825900ee 0x208c005804b02be) (w 0x1daa025c00d0052 0x6246d78735032e 0x9bc06680c70d7a 0x188c16b83bb0642)) (q (w 0xc5c0e3804a80bf 0x133c11540298052 0x16c227824d00ee 0xa403483ff00da) (w 0x2e005800d1046 0x2a006c6c5028d 0x34ea014c8a5054a 0x24a025c9f907a2))) (q (q (w 0x16e30586d70bea 0xcea034ce651241 0x1c643c2864101fa 0x39846ba40778f9e) (w 0x13c404b86ea80f3 0x284c32c407d87d2 0xd542a48a228113 0x23e2a481d8811b)) (q (w 0x5640aa80b30589 0x8fc5e083148127 0x49c4a440978c46 0x25bc037809705ee) (w 0x8fc1f482d70c46 0x246415480510a96 0x12f4014800b1182 0x1be00288e91242))))) (q (q (q (q (w 0x14ca04bc2a90015 0x16204ec4491326 0x2f2422040598386 0x258449f834f0096) (w 0x28603a848e8097 0x1fc051cbcd0a15 0x28402c8147014b 0x12c400806f0d8a)) (q (w 0x25c04e816b0202 0x248401484bd0016 0x12e00288e909da 0xb541ab8e150729) (w 0x23a446c804900d2 0x1660148921000a 0x12bc3e78a65123d 0x12e49080590096))) (q (q (w 0x1b6a02cc30f15a1 0x7cc056808b026a 0x28c03f80811186 0x236436280a100b2) (w 0x12c481835505aa 0x274400816b0202 0x23a449084bd0016 0x25c03784ed000a)) (q (w 0xb5c028404b8052 0x12e00280290096 0x1b0a028c005027d 0x1ce43dc83131c1e) (w 0x8fc4ca88cb096a 0x24c285847080b3 0x1ee4246406984da 0x178c313873d1a0a)))) (q (q (q (w 0x291c3c887870f16 0x40403484b5183e 0x5740b288010626 0x247c35682d700b2) (w 0xfa404b854b00a2 0xc5c005890d1232 0x14014804b0ca6 0x1ec227405189da)) (q (w 0x2c03a80a480b3 0x14401481651002 0x1b4c043809e80d3 0x14cc25a873902b2) (w 0x1ac1f5823d013a 0x28404180a280df 0x1b140378801015e 0x2c0b583130202))) (q (q (w 0x144257891f05ae 0x1be01480970096 0x1e1c10982370739 0xb5c27a8a071b4a) (w 0x12d400340758092 0x25c1e6880100ea 0x1bc46c804905ae 0x23a4014804b0016)) (q (w 0x1e02885b9000a 0x20c06180690019 0x12c18980af07fa 0x1c0b2880100a2) (w 0x6ea006c00b0052 0x9cc66c83a71bd2 0x34238812f0142 0xff40618c0101b2)))))) (q (q (q (q (q (w 0x1bf405780590106 0x59440083130202 0x2c028800702ba 0x14014804b09da) (w 0x11402d8098800f 0xa60038260801b 0x2e9c3a9404591b2 0x1da43f284510562)) (q (w 0x12e16b87390fae 0x184c2888e130721 0x1ac1f68b0b1206 0x1463dc823f0a96) (w 0x200447f82f50749 0x12c3ed80510e7a 0xa9445282d714ca 0x243446080e90762))) (q (q (w 0x25c48c80491242 0x14474800711ee 0x14600580450202 0x11ac0748503017d) (w 0x1660be831309b6 0x9942c583c50501 0x4bc66c8541018a 0x183c0068d3b0cee)) (q (w 0x36080831302b2 0x16ac31083910541 0x1ac1f6800d04be 0x144402c80931002) (w 0x40426d831308d6 0x8fc0be860f0a96 0x14415288a505ae 0x2464005800711ee)))) (q (q (q (w 0x1447480450092 0x65c678400d812e 0x25143f38b93174e 0x1de43b88a310e16) (w 0x12d46ac8925072e 0xb5c311840b1182 0x152401488d90092 0x229400288e9012e)) (q (w 0x2c00388f7054a 0xc7c6fd81d2808b 0x83439e870b03de 0x15c3ed80cb01a6) (w 0x1147188a65072a 0x236402482d70202 0x2304035823d0052 0x5f400288e9121a))) (q (q (w 0x1c47b82a5114a 0x240c2a489210016 0x7c1154029812e 0x38c40808d590122) (w 0x2004022c3ff094e 0x23dc006817d0052 0x2ffa014c00b000e 0x1444748858b184e)) (q (w 0xb5c25a84d90a9a 0x247c01486130c46 0xa94452800502ce 0x248400388f7001a) (w 0xbdc07840518016 0x85418f842f084a 0x1cf44b0899903de 0x1f3c3ea840b041a))))) (q (q (q (q (w 0x23641d880570fb6 0x1442518e3114ca 0x2304400823d0202 0xb5c2dc8097121a) (w 0x59c48f862311d2 0x2294490800502fa 0x1c47b800d054a 0x114014851f0016)) (q (w 0x1c47b800d02fa 0x5cc006400b8016 0x1e00388f70016 0x225a005c19b00c5) (w 0x205a006c815056e 0x130c621402987f6 0x310c572804a808b 0xbe417b887d0982))) (q (q (w 0x8fc16b83c31d3a 0x7447540518a8e 0xd601a8006803b 0x229a02bc2a7000d) (w 0x1245008057095e 0x1660028007003a 0x39c202dc2ab000d 0x12bc482806386aa)) (q (w 0x14003801d0006 0x26a034c05900b6 0x522035c007095e 0x1a4035406f8626) (w 0x1ae0018dca80d3 0x25e40034075800e 0x1a4257840680f7 0x18c02d4069800e)))) (q (q (q (w 0x236c0018139119e 0x74024806900b2 0x11a03fc005000e 0x1a446d807f055a) (w 0x14003801d0092 0x242445e8040808f 0x2472034c0031202 0x16402d806900de)) (q (w 0x74023891b11ea 0x11c5758005000e 0x12a41054047800e 0x366a023c007008e) (w 0x2e9a02ccdcf08b6 0x64425584050fb6 0x226416b8163047e 0x22bc023806d00ae))) (q (q (w 0xc470854711c6 0x1a034c005000e 0xbc4ca406f81ba 0x1bc16b81631ce2) (w 0x2a32017c04700da 0x378c222822301ee 0x12145628c430c7e 0xa9c449407f896e)) (q (w 0x366c0a58c1f00fe 0x10a43de878b137a 0x1d343658945127e 0x1d443a4874714fe) (w 0x1b40318abb0152 0xc643835507d2 0x11c003802f00ff 0x37b2017c05b00d2))))))) (q (q (q (q (q (q (w 0x299426383e50ae2 0x1f543db8ba7077e 0x226c16b823f0042 0x23c44598423054e) (w 0x1a600188ef0a8e 0x15c4365893f07e5 0x37b43a887470b1e 0x1edc1aa8b8b009a)) (q (w 0x1362a3823f0042 0x190c21085e11311 0x8fc01087d5009a 0x1a4153889b05ae) (w 0x23c4459842306aa 0x237c00188ef0a8e 0x1c0238005005e 0xf8c510402f80b6))) (q (q (w 0x3d407b8037009b 0xa9c45181630086 0x24040368909117a 0x1746c540378006) (w 0x176036808d0436 0x228c16b81630251 0x2c946438037054e 0x1c0018901008e)) (q (w 0xbc47a800511ce 0xc24b402f80b6 0x1d241718746806f 0x37b422d8dfe80d3) (w 0x12d40348dab0ae2 0x1f416b835507d2 0x3a54413871f0626 0x28a2034c81d05ae)))) (q (q (q (w 0x1c1568007005e 0x209c301806880fb 0x321c00280291d2a 0xab402380070006) (w 0x1f4034c00700d6 0x108c01783f500b6 0xbe017800715d6 0x1ae00380050e45)) (q (w 0xba03eca3d0f9d 0x1fc340402f8946 0x11c003806b01ba 0xc4c235407f806a) (w 0x12d4514816b0103 0x3a542058b790dd6 0xfd4014800d0576 0xc002803500fe))) (q (q (w 0x1f0a03fc02f000e 0x1b2c51280e30362 0x3441eb835d0e16 0x23c446780510816) (w 0x16c031823f1166 0xc00281990056 0xb5c017863b000e 0x1a031c04700fe)) (q (w 0x37fa01bc063006e 0x27140ce87d90ae6 0x20e16b8959050a 0x12142b985df07c1) (w 0x25143ce8dff0c86 0x151416b87710eea 0x12dc1f48d750682 0x33ca043c40b0dd6))))) (q (q (q (q (w 0x25144e586430bbe 0xe41be87490e8e 0x20c0c280870efe 0xbf41c286f50df6) (w 0xd041a184b70976 0x12642058d750dd6 0x15141aa83e900b2 0x1c38f82d7062e)) (q (w 0xfd4023807f005e 0xdc00280630052 0xe401e814c806f 0x1dfc06584b700f2) (w 0x21c1ca86eb124e 0x1c7c1f480690816 0x321c02c80050052 0x11c18b80070006))) (q (q (w 0x18c1fa803700ea 0x2a84003403780fe 0xae40034039806e 0x11c31d80390766) (w 0x97201ec037005e 0x65c19688ad0976 0x3b546ff8485174e 0x102c4c589450ed6)) (q (w 0xe5406980cb05ae 0x249425a808080b3 0x1ffc0bd80590ee2 0x2c9416a812d123a) (w 0x22f400380031202 0x239c46b840b1212 0x18ec47a83b3000a 0xf401b802f008e)))) (q (q (q (w 0x280400340378072 0xc46a74039805e 0xf620586230786 0x1a1426d83131c15) (w 0xa9c44f803d1152 0x3cc07a81710006 0x102c1ae884f10a2 0x1c03580dd01a2)) (q (w 0xd401c8037008e 0x13fa01ac0071c22 0xa0402585e70f3a 0xc406882d70f52) (w 0x1132018c40b0c46 0xe61978335112a 0x157c2b1802d0899 0x34416b80390062))) (q (q (w 0x233406880708063 0xbc00288e311c2 0x321c01a804705ae 0xe6003800300b6) (w 0x22ac01087d514c9 0xbc01c80250062 0x11c11f82d7062e 0xc02d8c87006a)) (q (w 0x140cc4031800e 0xe60238035005e 0x9618b80030049 0x843ea86631341) (w 0x321c11f88ab11ba 0xe40128aaf0006 0xdc16b802f0062 0x1c02d8035008e)))))) (q (q (q (q (q (w 0x142012c0750043 0x944f6823f1362 0x321c01a8047005e 0x1c7c003800300b6) (w 0xc600280210052 0x56432180f300f9 0x188463b858b1a0e 0x136c00189a10626)) (q (w 0xb5c4bc81710d0a 0xa4018802506aa 0xc0028c870042 0x11c02d8037000e) (w 0x1141474021806a 0x25843dc8d811b32 0xfa012c7cf0fae 0x1c0238021005e))) (q (q (w 0x86003802115d6 0x16c47188af07a9 0x1ac0028007003a 0xc4c165850a805f) (w 0xd600380210063 0x14466802f11da 0xbc0a988de805f 0x140108007119a)) (q (w 0x740cc806a805f 0x1c0178423000a 0x237423982b2803b 0x2af42ec402f91b6) (w 0x25143a68b8b07b6 0xa0201bc7710eea 0x1c64111403993be 0x144c3668a8d1b0a)))) (q (q (q (w 0xe601c82d305b6 0xf60048bbd19dd 0x16c0b184af00c1 0x1c00188fd0ca6) (w 0x1a6c100403f80de 0xc01f88ef008b 0xfe00386090042 0x251411780730c85)) (q (w 0x111c3bc8771006e 0x28640d78c5a808f 0x9942f385e90532 0x3d42cc80388097) (w 0x165c02e811b01ee 0x188c02a85491ae6 0xda01cc4bd06aa 0x12c50c830904a2))) (q (q (w 0x11c07980390bd2 0x188c2a48d730b16 0x1aea01bc4bd06aa 0x24c43a0848519fe) (w 0x1dc43ba89450e9a 0x11e036844700ca 0xbd451887e71359 0xe42f4804b1432)) (q (w 0xd542a4860901e6 0x11c44f8893097a 0x1740b087f3006e 0x35cc02a85990b2e) (w 0x224c44f88a70c46 0x8425e84af00ae 0x152421180070c12 0xfc00e835500b6))))) (q (q (q (q (w 0x15c022889a806f 0x1c3048021006e 0x27344a08490806f 0x36a45c34039865e) (w 0xe402085610ac6 0x1d4a01cc549097a 0x1cec24881890732 0x48c37286e70e9a)) (q (w 0xd542a4806d129a 0x7aa020c4c30982 0x14c07a80f717ce 0x1b402f82d70082) (w 0x12441ec8b8a8083 0x130c53287d5143a 0x11e1aa85490982 0x24bc1e782f7064d))) (q (q (w 0x1f9c60b8ab5042a 0x28c439e870b128a 0x250c22387790ee2 0x188c16b83550a92) (w 0x29942f489e080a3 0x1f0a029c2d7124a 0xb43f383cf042a 0x28c439e870b0d96)) (q (w 0x14c16b87790ee2 0x152403680f70236 0x1040af804700a2 0x12bc04d802d85ae) (w 0x1b401085b9000e 0x16c01f80370072 0x1144594041803a 0x11e00386090042)))) (q (q (q (w 0x11c020804511e1 0x16c01080370072 0xfc00e80070c12 0x15c5568896806f) (w 0xdc00e806f06aa 0xe409c802a807f 0x1c0018005007e 0xae01b805b003a)) (q (w 0x1bc5008a5110b1 0xdc00e805b000e 0xdc01585808073 0xfc01682c8807f) (w 0x1446888d31156 0x842dc80070006 0x7401c802b006e 0x7401d805b00da))) (q (q (w 0xd6c044402b8072 0x22a2016c4c30b2e 0x1c01080570062 0xde0038a010056) (w 0xa9c4548173058d 0x4640108007000a 0xde01b84230056 0x840158031120d)) (q (w 0xc46880070006 0x1341c24031800e 0x86c00580431226 0x7e4257892305ae) (w 0x58c036802b122a 0xd5402d8549006e 0xe1201cc01d0062 0x1d240268945086a)))))))) (q (q (q (q (w 0x7e448987451262 0xb5c10d80430016 0x58c03683170c76 0xac01c88dc8017) (w 0x155c0174035806a 0x1c002800b006a 0xdc01581190042 0xd5402d854909da)) (q (w 0x2f2005c01d0062 0x149429480f3096a 0x24fc4e58b6b0666 0xc4c3a887470dd2) (w 0xcbc19a88c90922 0xc42a483550016 0xac02d801d02c6 0x11447d400b806e))) (q (q (w 0x2edc3d0402f91ba 0x162c62c852501e6 0x19cc3388195096a 0x17d42fe850d068e) (w 0x4ac165803d0012 0x1a0c30485570626 0x1824015802f0a92 0x16c036803106aa)) (q (w 0x1c0058021003a 0xac0b9802e8063 0x233c00380210c12 0x72005c00b0062) (w 0x2e01b800b0076 0x760058a29000d 0x111a015c007055a 0x188c16b84bd140a)))) (q (q (w 0x14005802906aa 0x3e40cd8488805f 0x1dc07e81de8063 0x6cc04787cf0f0a) (w 0x3a8c50c84130062 0x12f438f80210b72 0x165c2cc862305ae 0x2c01483551ae6)) (w 0xc60178549000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139508573870653492),(1,2040039),(2,1761333),(3,2031669),(4,14631420108),(5,434201),(6,1121512861085466648),(7,5030634340743273893329068308447377),(8,69521425837985653746442281),(9,138002468020357),(10,4362502177),(11,4169401036213244305413),(13,8377170021391884308427529442361447),(14,10201071669),(15,8892267487368991350926),(16,1966133),(17,15089999660526313381934),(18,518611431217524309896052434413621493481513),(19,8892303539258707329169),(20,14362001432),(21,524341),(22,4686022490507453284431),(23,38388006922706995980443670),(24,6936898559001582100701031734591529),(25,8892366591853251969169),(30,9187564040476998410446),(36,8322211925),(37,40877614899631255926946155452758016051),(38,3837359658831337226248),(45,434216),(51,8486502191233921974313),(58,6845538328),(59,4594123672353767642172445292335061995740315689),(61,139646432878616),(66,123709487939729),(74,6896712543703238288210665618481172),(83,140754603081943),(86,12483674284),(88,314470925933212750346121953288),(96,959349193935314996),(117,10000310324),(119,14295408692),(139,118209446797447),(149,17181958363),(153,1148550411231535249),(157,999903580948439182),(162,15348154987921285652505),(163,9798992004),(168,132505581248657),(169,136905372737749),(185,17114734817),(200,34155954870277359087591444),(201,118210252128422),(207,1315079681447600132),(211,11611185204),(213,11074052148),(214,1130522268021194885),(221,1035923583015108649),(242,2039860),(243,1639371844329504829),(248,732948758678933967724783665156),(249,1564844),(250,314470925933356883127994490912),(252,3837359664329499344904),(258,140199410892852),(259,1148536114426151056),(260,12913153249393488019533),(269,436899197473046560),(275,347128892685738967856649460709226756358185),(276,426024),(284,122060220498065),(289,77078319276470423518896193),(304,16644743264),(305,1148550411231879340),(309,1466420),(325,1892404),(326,846774597487591476),(333,1581108),(335,1253428),(353,12684992564),(355,77078208564471987105857688),(357,1148554810352066750),(362,4685909891720541683777),(367,932349589020999830),(371,1878068120661958733),(374,16980090932),(376,14429610036),(377,54500498020118270004728277602044026898),(390,1148555360443424943),(394,96718677764131257546309673),(403,4132561606655657492524),(406,33853944744784538091667500),(419,1085495067840979108),(430,31133049957863237821300743),(437,15101255893),(450,15053020595190753755202),(453,235851754250257),(458,562996687028002836),(475,115465402853049207104331808),(481,572019281996005463),(483,38387896273750158727315488),(486,436884902009708561),(499,18777495616067495222860172621615841324),(504,2271892347914856037619194541916176),(506,15033171992),(524,16643522612),(537,9408924968811555815614),(540,97868145918004),(549,140202162405542),(577,126034427841464616423161862),(581,14631477454),(594,876630),(612,311992929939422362203222278210),(624,9408920467960707153961),(625,19647332181198188323217428),(638,614061784652414411177441099801),(645,1745102),(746,1585320400517603353),(856,3481897),(863,1842008532686258180),(865,13577312605487772336169),(866,1745043),(883,3514649),(884,3547417),(890,3252517),(892,3350821),(901,3547433),(911,548888),(917,257511175503540295367743766536),(949,1878069768117198884),(951,2810153),(953,1544804499565822014),(958,54500498020118270004719266001252843526),(959,1540287703248683030),(995,136354073264332),(997,279794096136858633875023380488),(998,16912449588),(1014,10330568516987066195975),(1064,31133049971388881184170004),(1086,4685981958660562739248),(1114,572010485097414688),(1121,136349240836228),(1161,15089828501747556081668),(1175,1720444885033271358),(1180,28412966809682178847457288),(1183,3383639),(1186,3416445),(1190,31435023104301719850500104),(1191,14093884496544566927422),(1200,3383679),(1204,89464347867006408832720904),(1210,1715907196182986784),(1212,139654687866904),(1221,3416405),(1224,3514721),(1228,3449173),(1246,1540287703248216083),(1260,314474553079777614144353992736),(1270,136903425425432),(1272,4686035980413936566304),(1284,3121495),(1291,10920940892388331929625),(1292,12618144956902162448454),(1294,3449161),(1304,3514711),(1308,3449129),(1319,4686022487209387999264),(1330,208915733127228),(1335,4612235510914549776416),(1344,140204511707358),(1365,999903581686644878),(1370,1711436586065436741),(1378,1783483730447679532),(1392,8707709976289488437393),(1396,3579028655863706583048),(1400,314470321470415540720478142508),(1403,1261030437799796756),(1414,3449113),(1466,136353871487108),(1470,208915598417979),(1473,13208364209916567371863),(1481,10920940901734180749329),(1487,14021056788617746849869),(1488,140204444623064),(1489,1139515171947372722),(1491,208915598630972),(1506,314470925970277394523451949088),(1565,34156213156237183216386080),(1569,309519165997544756919495245870),(1627,13577312605488242237457),(1639,89464680084040121072164881),(1652,1148522370530853014),(1658,4686036005155297280032),(1667,131957436235919),(1668,1711436586065338413),(1669,4169432588350617026568),(1686,2576128491667288936085707345477676),(1719,1544748417559986184),(1721,38388006954236044213231703),(1734,11806353092076257017881),(1760,8296352310013454361379438493581316),(1802,382835106928304134),(1809,16644235396),(1860,21104029996757999467943174895263260718),(1870,314474553079777614144354091049),(1873,1540300898462031959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc3f382f7125d 0x16e4018893f1462 0x188c16b84bd0042 0x2c0148d730b32) (w 0x1dca018c549000a 0x17a40258a1905ea 0x209401780f30062 0x15241aa8609095e)) (q (w 0x1c00188151036 0xa425e802b00b6 0x1c15680050016 0xc61568006805f) (w 0x2c003802f12f1 0xd62368ba0805f 0x84005800d003a 0x2342006c007005e))) (q (q (w 0x2c001881b006a 0x76003802f0042 0x162c5c1876b0f31 0x17d428681950ce2) (w 0xb2c004803d068e 0x2c01483130256 0x155c3018683000a 0x209416b8021000e)) (q (w 0xd40058549095e 0x34003802f0042 0x1c4f6801d00b6 0x54c01040098016) (w 0x24003800b07ea 0x1c00589ec8013 0x2c03a40098012 0xd5416a807a801b)))) (q (q (q (w 0xa4004802b001a 0xb1a006c0050016 0x108c0108007000a 0x24276800d0062) (w 0xfc40d98968801b 0xbcc70a834106ea 0x2874751877f084a 0x32c385893f1332)) (q (w 0xe543ed87cf0faa 0x16e4311802d14ca 0x34205871f0042 0x24024802b05ae) (w 0x140148355103a 0x1c001881b0a92 0x209a001c05b0016 0xfd4010800302e6))) (q (q (w 0x1c156800b001a 0x1626a80668007 0x1e0a880330915 0x2b2004c1f30325) (w 0xfdc00f81f305be 0xc14f400b8122 0x4541458006801b 0xc3e640078006)) (q (w 0xc14d401d895e 0x860018228803f 0x302014c00303c9 0xe6c196402b8006) (w 0x6fc0888ce8805f 0x208a018c00304d6 0x2002019c003053e 0xa341668007079a))))) (q (q (q (q (w 0x9ac1b588f70042 0x1c2201ac00301de 0x1c4008b930716 0x842a48035032a) (w 0xdac47b828b1206 0x1e48c88e90006 0x248201ac3e91789 0x8fc3568035014e)) (q (w 0xc5c00a80070b72 0x842a4801d0c76 0xdac47b828b1206 0xc20c800311d2) (w 0x2c125800e800f 0x10e4015850b03e6 0x162c079816d01de 0x12f46b9893909fa))) (q (q (w 0x7400a854904d6 0x1c145890306aa 0xc019802100da 0xc340d688c28017) (w 0x1b1410287c70062 0x3bc21c84ad0936 0xc189860f04d6 0x13b423b800b1242)) (q (w 0x1c0198119087a 0x5c489894c8017 0x246411f819107d2 0x7e402683850016) (w 0x1b4460890d0436 0xd5401980210a92 0x541458903000e 0xc20c82610006)))) (q (q (q (w 0x1b41aa8d0a800f 0x1a005c1630a8e 0xba003c00303ca 0xedc27a84fb0972) (w 0x79c321400f8c7e 0x15f457040178c7e 0x2ba424186e0803b 0xc178402b824a)) (q (w 0xc600182c2805f 0x9aa01ac0030519 0xc0cf40378006 0xee00181a68073) (w 0xbb201ec0030355 0xc0f8403f8006 0x10e00182048083 0xa2a000c0030001))) (q (q (w 0xc07540458006 0x560018014808f 0x247a001c0030871 0x6cc020404b8952) (w 0x5a020c6f90d7e 0x32402040178f4e 0x35bc4de4041819e 0x3a8a028c6bf1226)) (q (w 0x1441c280171412 0xd7442883430682 0x1b42058623005a 0xb9c55a814480a3) (w 0x1043b78dc080a7 0x10606480cf0816 0x34b202ac053002d 0xb6416881b105ce)))))) (q (q (q (q (q (w 0x253c74e80b10fc2 0x14c74440578c46 0xbdc62180250c82 0x21f4260805705f2) (w 0x8fc2a386230786 0x5dc008402580da 0x15e00388d880a7 0x2e8c05640598052)) (q (w 0xdc0178147022e 0x454258802680b7 0x9e010823d1002 0x6bc06280010011) (w 0x5401b872b09c6 0x114481854900da 0xf402d40098042 0x2bdc0628001006a))) (q (q (w 0x6bc50b87090dce 0x9c00482f50326 0x1c23c8549007e 0x240c00a8021006e) (w 0x247c0068823008a 0x6a000c04b1232 0x7d417a87b30caa 0x208c23c80090d86)) (q (w 0x5400388f7001a 0x842a3891f047e 0x402289030b1a 0xbd40b88004800f) (w 0x344118009000b 0x8fc022891f000e 0x2aaa003c0210002 0x139c2708a811a0e)))) (q (q (q (w 0x8402281150626 0x248431680010b72 0xa000c91f000e 0xec00e4007818a) (w 0x8bc11e88010472 0x2e7c57840098042 0x262c4a289910baa 0xc8c1e387350e76)) (q (w 0xb3416c82d10012 0x293c45a89f1096a 0x208c31188c1002a 0x240c02c8001001a) (w 0x4200dc8f7008a 0x29bc25a801d82da 0x5411e83191002 0xbd40c980210c46))) (q (q (w 0x401b89190036 0x3a013c8f7008a 0x1c244a289611322 0x3e31187030e02) (w 0x73c0e980190071 0x8456286f5001e 0xb644ba8d08801f 0x6bc013800f0033)) (q (w 0xbd417c82f70326 0x5401b88f70036 0x188c460843d094a 0x22007c9190002) (w 0x3c26a80850062 0x8411e88011232 0xc9c3c182088013 0x34245be863f0046))))) (q (q (q (q (w 0x25844a2892f13e2 0x1ccc39a85990b2e 0x540048323078e 0x4311843d094a) (w 0x3c27680451206 0x8402280528013 0x3c00280088037 0x842a48021008a)) (q (w 0xf9a002c0451206 0x30ec00c84bf0972 0x188c46088f719ea 0x1c2c3df8cb68013) (w 0x135400d8801199e 0xbdc0c981af0012 0x151c4ec82f505f2 0x208c002823f0b1a))) (q (q (w 0x540108037001a 0x240c000843d094a 0x139c0084005808a 0x20040b683130896) (w 0x840228037047a 0x5a004c0051242 0x11fc5d3820f0046 0x31400184c90086)) (q (w 0x13d41da8b9f012a 0x251458689910baa 0x1cd439b873b1316 0x3441180091b1a) (w 0x10f42528015006e 0x23dc00289211182 0xa004c0590002 0x6ec021804f0276)))) (q (q (q (w 0xe0108045006e 0x56c01e813d0069 0x45c11281470276 0x454103802f0006) (w 0x7427380370896 0x2417a844b09ce 0x24840108045006e 0x4cc4004009800a)) (q (w 0x2448c8263047a 0x3e01080051242 0x138a003c037000d 0x208c0108015001e) (w 0x3448c8263000e 0x4600289210012 0x4c0d78b7519d1 0x1ac42198673142e))) (q (q (w 0x442a486e505ea 0x208c003800f15ee 0x34269868904c6 0x8401b89190012) (w 0x1144818615002a 0x90a003c0051242 0x16e400289210c76 0x2002004c0070002)) (q (w 0x112c0d7801b199e 0xc5439b8a390626 0x151c000823f006e 0x840228903000e) (w 0x24006882309a6 0xd2000c0051242 0x89a007c03d008e 0x45405384e10a12))))))) (q (q (q (q (w 0x24269800105ea 0x1449080070b72 0x18540108045006e 0xa4000c8e90052) (w 0x1e01b800e800b 0x28743f68ea30ef9 0x1f3c3ea86e9127e 0x32402080550fb6)) (q (w 0x84036835500a2 0x124311840b005a 0x11448188c1002a 0xcc02b8005121a) (w 0x8402289030a92 0x1041ae802a8013 0x7e410d804d070a 0x23dc03683550a92))) (q (q (w 0x102c0198021002a 0x11448188c100ae 0x24640b98005121a 0x1601480091242) (w 0x230402480250065 0x402b8903121a 0x260108005008a 0x208c022800b1205)) (q (w 0x40108005001a 0x56411280028003 0xe189803719d2 0x1b43e582cd000d) (w 0x5c400180f31c46 0x208c00088f709b6 0x840048921001a 0x22940148005002a)))) (w 0x29003e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3915 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R Z2058 u100 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u78 Z287 78),Z4040,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1311 u28 28) u58 58),(R Z2299 u46 46),Z3294⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4150,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R u91 (R u79 Z1585 79) 91),(R u110 Z2472 110),Z3508⟩,⟨(R u78 Z818 78),(R u37 Z1875 37),Z2794,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2112,Z3105⟩,⟨⟨Z383,Z4074,Z383,Z383⟩,(R u92 (R u91 Z1424 91) 92),(R u110 Z2367 110),Z3310⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4166 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1629 u28 28) u64 64),Z2607,Z3569⟩,⟨(R u114 Z922 114),(R u110 (R u101 Z1933 101) 110),Z2838,Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R (R Z2191 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4097 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1461 21),Z2394,Z3328⟩,⟨(R u110 (R u78 Z704 78) 110),(R u36 Z1723 36),Z2646,Z3632⟩,⟨(R u91 Z980 91),(R u37 Z1974 37),(R Z2881 u64 64),Z3833⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4020,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1233,Z2252,Z3239⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u78 Z1529 78),(R u79 Z2424 79),Z3433⟩,⟨Z795,Z1809,(R u37 (R u21 Z2716 21) 37),Z3689⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,(R u57 Z2924 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),Z2064,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4045,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u92 Z1325 92),(R u110 (R u101 Z2311 101) 110),Z3298⟩,⟨⟨(R u91 Z548 91),Z4154,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 (R u79 Z1591 79) 91),Z2480,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2803,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,(R u92 (R u91 Z1428 91) 92),(R u110 (R u78 Z2371 78) 110),Z3314⟩,⟨(R u92 Z607 92),(R u92 Z1650 92),(R Z2618 u59 59),Z3608⟩,⟨(R u114 Z928 114),(R u101 Z1937 101),Z2842,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2197,(R u110 Z3192 110)⟩,⟨⟨Z463,Z4101,Z463,Z463⟩,(R u85 Z1493 85),(R Z2408 u15 15),Z3337⟩,⟨(R u110 (R u78 Z713 78) 110),(R u114 Z1757 114),(R u36 Z2657 36),Z3653⟩,⟨Z990,(R u101 Z1987 101),(R Z2885 u64 64),Z3861⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4025,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u57 Z1245 57),Z2259,Z3246⟩,⟨⟨Z500,(R Z4130 u60 60),Z500,Z500⟩,(R u78 Z1540 78),(R u79 Z2428 79),Z3439⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3712⟩,⟨(R u85 Z1065 85),(R u36 Z2028 36),(R u57 Z2928 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z335 79),Z4049,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 (R u91 Z1369 91) 92),(R u101 Z2322 101),Z3302⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4158,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,(R u91 Z1597 91),(R u121 (R u114 Z2516 114) 121),Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),Z2813,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,Z2145,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1435 92),(R u110 (R u78 Z2375 78) 110),Z3318⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),Z2630,Z3613⟩,⟨Z943,Z1958,Z2852,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,Z2214,(R Z3206 u122 122)⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,Z1504,Z2413,Z3385⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),(R u114 Z2677 114),Z3660⟩,⟨(R Z1013 u28 28),(R u101 Z1997 101),Z2900,Z3874⟩⟩,⟨⟨⟨Z173,Z4030,Z173,Z173⟩,(R u121 (R u91 Z1274 91) 121),(R Z2270 u100 100),Z3259⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,(R u78 Z1545 78),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3472⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1825 36),Z2767,Z3718⟩,⟨(R u21 Z1077 21),Z2035,(R u121 Z2937 121),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u92 Z3096 92)⟩,⟨⟨(R Z349 u69 69),Z4069,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1393 91),(R u110 Z2361 110),Z3306⟩,⟨⟨Z565,(R Z4162 u60 60),Z565,Z565⟩,Z1608,(R (R u114 Z2591 114) u122 122),Z3563⟩,⟨Z895,(R u37 Z1906 37),Z2824,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1195,Z2158,Z3155⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1440 92),Z2385,Z3322⟩,⟨(R u78 Z650 78),(R u101 (R u65 Z1698 65) 101),Z2642,Z3617⟩,⟨Z969,(R u37 Z1969 37),Z2859,Z3829⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,Z1227,Z2220,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u78 Z486 78),(R Z4121 u60 60),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1515,(R u79 Z2417 79),Z3417⟩,⟨(R u79 Z775 79),(R u36 Z1775 36),(R u114 Z2686 114),Z3666⟩,⟨Z1021,Z2009,Z2909,Z3878⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,Z1294,(R Z2275 u100 100),Z3263⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4139,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1562,(R (R Z2460 u44 44) u64 64),Z3496⟩,⟨(R u79 Z813 79),(R (R u36 Z1840 36) u44 44),(R u114 Z2790 114),Z3724⟩,⟨(R u21 Z1082 21),Z2051,(R u121 Z2941 121),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R Z2059 u100 100),(R u121 Z3026 121)⟩,⟨⟨(R u78 Z288 78),Z4041,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1312 u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),Z3295⟩,⟨⟨(R u79 Z545 79),(R Z4151 u60 60),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u91 Z1586 91),(R u110 Z2473 110),Z3509⟩,⟨(R u78 Z819 78),(R u37 Z1879 37),(R u114 Z2796 114),Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3937 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),Z2117,(R u57 Z3106 57)⟩,⟨⟨Z388,Z4075,Z388,Z388⟩,(R u92 (R u91 Z1425 91) 92),(R u110 (R u78 Z2368 78) 110),Z3311⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4167,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1631 u28 28) u64 64),Z2613,Z3570⟩,⟨(R u114 Z924 114),(R u101 Z1934 101),Z2839,Z3810⟩⟩,⟨⟨⟨Z113,Z4000,Z113,Z113⟩,Z1202,(R (R Z2193 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z455,(R Z4098 u60 60),Z455,Z455⟩,(R u85 Z1482 85),Z2399,Z3331⟩,⟨(R u78 Z705 78),(R u36 Z1727 36),Z2647,Z3635⟩,⟨(R u91 Z982 91),Z1983,Z2882,Z3835⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,Z1234,Z2253,Z3240⟩,⟨⟨(R u78 Z496 78),Z4127,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u78 Z1532 78),Z2425,Z3434⟩,⟨Z796,Z1810,(R u37 (R u21 Z2719 21) 37),Z3707⟩,⟨(R u85 Z1060 85),(R u36 Z2022 36),(R u57 Z2925 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 Z1328 92),(R u101 Z2316 101),Z3299⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4155,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u91 Z1592 91),Z2486,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2806,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R (R Z2142 u46 46) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,(R u92 (R u91 Z1429 91) 92),(R u110 Z2372 110),Z3315⟩,⟨(R u92 Z610 92),Z1656,(R Z2619 u59 59),Z3610⟩,⟨(R u114 Z929 114),(R u101 Z1938 101),Z2849,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,Z2198,Z3193⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,Z1496,Z2409,Z3339⟩,⟨(R u110 (R u78 Z717 78) 110),(R u114 Z1758 114),(R u36 Z2666 36),Z3654⟩,⟨Z1008,(R u101 Z1988 101),Z2887,Z3866⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4027,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 (R u91 Z1265 91) 121),Z2261,Z3251⟩,⟨⟨(R u78 Z502 78),Z4131,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u78 Z1542 78),Z2429,Z3443⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1815 u100 100),(R u101 (R u85 Z2745 85) 101),Z3713⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u79 Z343 79),Z4065,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 (R u91 Z1372 91) 92),(R u110 Z2356 110),Z3303⟩,⟨⟨(R u79 Z556 79),Z4159,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u91 (R u79 Z1598 79) 91),(R u114 Z2580 114),Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),Z2814,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,(R u110 Z2148 110),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1436 92),(R u110 Z2376 110),Z3319⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R u1 Z1677 1) 37),Z2636,Z3614⟩,⟨Z946,(R u37 Z1959 37),Z2855,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1223,Z2217,Z3211⟩,⟨⟨Z479,Z4118,Z479,Z479⟩,Z1507,Z2414,Z3395⟩,⟨(R u79 Z772 79),(R u36 Z1771 36),Z2678,Z3661⟩,⟨(R Z1014 u28 28),(R u101 Z1998 101),Z2906,Z3875⟩⟩,⟨⟨⟨Z175,(R Z4031 u60 60),Z175,Z175⟩,(R u121 (R u91 Z1277 91) 121),(R Z2271 u100 100),Z3260⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u78 Z1546 78),(R (R Z2457 u44 44) u46 46),Z3488⟩,⟨(R u79 Z808 79),(R u36 Z1830 36),Z2768,Z3719⟩,⟨(R u21 Z1078 21),Z2045,(R u121 Z2938 121),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u121 Z2102 121),(R u92 Z3097 92)⟩,⟨⟨Z372,Z4070,Z372,Z372⟩,(R u92 (R u91 Z1421 91) 92),(R u110 (R u78 Z2362 78) 110),Z3307⟩,⟨⟨Z566,Z4163,Z566,Z566⟩,Z1609,(R (R u114 Z2592 114) u122 122),Z3564⟩,⟨Z897,(R u37 Z1908 37),Z2829,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,(R Z2167 u122 122),Z3158⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1446 92),Z2387,Z3323⟩,⟨(R u78 Z698 78),(R u101 (R u65 Z1703 65) 101),Z2643,Z3618⟩,⟨(R u91 Z970 91),(R u37 Z1970 37),Z2862,Z3830⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1228,Z2221,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,Z1518,(R u79 Z2418 79),Z3424⟩,⟨(R u79 Z776 79),Z1782,(R u114 Z2688 114),Z3668⟩,⟨(R u92 Z1026 92),Z2011,Z2910,Z3879⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,Z1296,Z2276,Z3291⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4140,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R Z1574 u15 15) u27 27),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3501⟩,⟨(R u78 Z814 78),(R (R u36 Z1842 36) u44 44),(R u114 Z2791 114),Z3733⟩,⟨(R u21 Z1083 21),Z2052,(R u121 Z2942 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R Z2062 u100 100),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z293 78),Z4043,(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1313 u58 58),(R u110 (R u101 Z2307 101) 110),Z3296⟩,⟨⟨(R u91 Z546 91),Z4152,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u79 Z1587 79),(R u110 Z2474 110),Z3510⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z400,(R Z4076 u60 60),Z400,Z400⟩,(R u92 (R u91 Z1426 91) 92),(R u110 Z2369 110),Z3312⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R Z2615 u59 59),Z3598⟩,⟨(R u114 Z925 114),(R u101 Z1935 101),Z2840,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,(R u85 Z1488 85),(R Z2404 u15 15),Z3333⟩,⟨(R u110 (R u78 Z706 78) 110),(R Z1737 u50 50),(R u36 Z2653 36),Z3641⟩,⟨Z985,(R u101 Z1985 101),(R Z2883 u64 64),Z3840⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4023,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1235,Z2255,Z3242⟩,⟨⟨(R u78 Z497 78),Z4128,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1533,(R u79 Z2426 79),Z3436⟩,⟨Z797,Z1811,(R u37 (R u21 Z2720 21) 37),Z3708⟩,⟨(R u85 Z1062 85),(R u36 Z2023 36),(R u57 Z2926 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨⟨Z332,(R Z4047 u60 60),Z332,Z332⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3300⟩,⟨⟨(R u79 Z551 79),(R Z4156 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1595 79),Z2488,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2811,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,(R u92 (R u91 Z1430 91) 92),(R u110 (R u78 Z2373 78) 110),Z3316⟩,⟨(R u92 Z611 92),Z1659,Z2626,Z3611⟩,⟨Z930,(R u110 (R u101 Z1939 101) 110),Z2850,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1220,Z2201,(R u110 Z3198 110)⟩,⟨⟨Z473,Z4114,Z473,Z473⟩,Z1500,Z2411,Z3340⟩,⟨(R u78 Z718 78),(R Z1760 u100 100),(R u114 Z2674 114),Z3656⟩,⟨(R Z1010 u28 28),(R u101 Z1995 101),Z2889,Z3868⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4028,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u121 Z1268 121),Z2265,Z3252⟩,⟨⟨(R u78 Z503 78),Z4132,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u78 Z1543 78),Z2435,Z3447⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1819 36),(R u101 (R u85 Z2746 85) 101),Z3715⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2030 36),(R u121 Z2935 121),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u79 Z344 79),Z4066,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 (R u91 Z1373 91) 92),(R u110 Z2358 110),Z3304⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4160,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u79 Z1599 79),(R (R u114 Z2588 114) u122 122),Z3524⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2815,Z3769⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,Z1191,Z2152,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z421 1),Z4086,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1438 92),Z2382,Z3320⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1678 1) 37),Z2639,Z3615⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),Z2856,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,Z2218,Z3227⟩,⟨⟨(R Z480 u14 14),Z4119,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1511,(R u79 Z2415 79),Z3399⟩,⟨(R u79 Z773 79),(R u36 Z1773 36),Z2682,Z3663⟩,⟨(R Z1015 u28 28),(R u101 Z1999 101),Z2907,Z3876⟩⟩,⟨⟨⟨Z178,Z4032,Z178,Z178⟩,Z1288,(R Z2273 u100 100),Z3261⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,Z1553,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3491⟩,⟨(R u79 Z811 79),(R u36 Z1831 36),(R Z2776 u50 50),Z3721⟩,⟨(R u21 Z1080 21),Z2046,(R u121 Z2939 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3934,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u92 Z3098 92)⟩,⟨⟨Z374,Z4072,Z374,Z374⟩,(R u92 (R u91 Z1422 91) 92),(R u110 (R u78 Z2365 78) 110),Z3308⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,Z1614,(R (R u114 Z2593 114) u122 122),Z3566⟩,⟨(R Z906 u50 50),(R u37 Z1911 37),Z2832,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,Z2170,Z3167⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z2388,Z3325⟩,⟨(R u78 Z700 78),(R u101 (R u65 Z1704 65) 101),Z2644,Z3619⟩,⟨(R u91 Z971 91),(R u37 Z1971 37),Z2863,Z3831⟩⟩,⟨⟨⟨Z149,Z4017,Z149,Z149⟩,Z1229,Z2222,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u78 Z491 78),Z4123,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1521 u14 14),Z2420,Z3427⟩,⟨Z777,Z1785,(R Z2698 u100 100),Z3670⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),Z2911,Z3880⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4037,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1305,(R u37 Z2287 37),Z3292⟩,⟨⟨(R u79 Z539 79),Z4148,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1579 u15 15) u27 27),(R u110 Z2462 110),Z3505⟩,⟨(R u78 Z816 78),(R (R u36 Z1843 36) u44 44),(R u114 Z2792 114),Z3735⟩,⟨(R u21 Z1085 21),Z2053,(R u121 Z2943 121),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R Z2063 u100 100),(R u121 Z3028 121)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,(R (R Z1314 u28 28) u58 58),(R u110 (R u101 Z2310 101) 110),Z3297⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R u79 Z1589 79),(R u110 Z2475 110),Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u114 Z2798 114),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,(R u92 (R u91 Z1427 91) 92),(R u110 (R u78 Z2370 78) 110),Z3313⟩,⟨(R u92 Z601 92),(R u92 Z1645 92),(R Z2616 u59 59),Z3604⟩,⟨(R u114 Z927 114),(R u110 (R u101 Z1936 101) 110),Z2841,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,(R (R Z2195 u44 44) u59 59),Z3186⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,(R u85 Z1490 85),(R Z2406 u15 15),Z3335⟩,⟨(R u110 (R u78 Z707 78) 110),(R u114 Z1755 114),Z2654,Z3652⟩,⟨Z989,(R u101 Z1986 101),(R Z2884 u64 64),Z3854⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,(R u57 Z1242 57),Z2256,Z3245⟩,⟨⟨(R u78 Z498 78),Z4129,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u78 Z1536 78),(R u79 Z2427 79),Z3437⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3710⟩,⟨(R u85 Z1064 85),Z2025,(R u57 Z2927 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3925,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u57 Z2074 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 (R u91 Z1368 91) 92),(R u101 Z2320 101),Z3301⟩,⟨⟨(R u91 Z554 91),(R Z4157 u60 60),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 (R u79 Z1596 79) 91),(R Z2511 u50 50),Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2812,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1182,(R u110 Z2144 110),(R u121 Z3137 121)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,(R u92 Z1434 92),(R u110 (R u78 Z2374 78) 110),Z3317⟩,⟨Z613,(R u37 (R u1 Z1666 1) 37),Z2627,Z3612⟩,⟨Z936,(R u101 Z1941 101),Z2851,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1221,Z2205,(R u110 Z3204 110)⟩,⟨⟨Z474,Z4115,Z474,Z474⟩,Z1501,(R u79 Z2412 79),Z3341⟩,⟨(R u79 Z759 79),Z1765,(R u114 Z2675 114),Z3658⟩,⟨(R Z1011 u28 28),(R u101 Z1996 101),Z2893,Z3873⟩⟩,⟨⟨⟨Z172,Z4029,Z172,Z172⟩,(R u121 Z1271 121),Z2268,Z3258⟩,⟨⟨(R u78 Z504 78),Z4134,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1544,Z2444,Z3470⟩,⟨(R u79 (R u78 Z806 78) 79),(R u36 Z1822 36),Z2753,Z3716⟩,⟨Z1076,Z2031,(R u121 Z2936 121),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R u92 Z3087 92)⟩,⟨⟨(R u79 Z346 79),Z4068,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 (R u91 Z1375 91) 92),(R u110 (R u78 Z2359 78) 110),Z3305⟩,⟨⟨(R u91 Z558 91),Z4161,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1606,(R (R u114 Z2589 114) u122 122),Z3525⟩,⟨Z894,Z1905,Z2823,Z3784⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,Z1193,(R u110 Z2154 110),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4089,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1439 92),Z2383,Z3321⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1692 65) 101),Z2641,Z3616⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),Z2858,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,Z2219,Z3231⟩,⟨⟨(R Z484 u14 14),Z4120,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1513,Z2416,Z3412⟩,⟨(R u79 Z774 79),(R u36 Z1774 36),(R u114 Z2684 114),Z3665⟩,⟨(R u92 Z1017 92),(R u101 Z2000 101),Z2908,Z3877⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,Z1293,(R Z2274 u100 100),Z3262⟩,⟨⟨Z521,(R Z4138 u60 60),Z521,Z521⟩,Z1557,(R (R Z2459 u46 46) u64 64),Z3495⟩,⟨(R u79 Z812 79),(R (R u36 Z1839 36) u44 44),(R Z2778 u50 50),Z3722⟩,⟨(R u21 Z1081 21),Z2047,(R u121 Z2940 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R Z3099 u122 122)⟩,⟨⟨Z378,Z4073,Z378,Z378⟩,(R u92 (R u91 Z1423 91) 92),(R u110 Z2366 110),Z3309⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4165 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1628 u28 28) u64 64),Z2594,Z3568⟩,⟨(R Z908 u50 50),(R u101 Z1932 101),Z2837,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2188,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4096,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1449 21),Z2390,Z3327⟩,⟨(R u110 (R u78 Z701 78) 110),Z1712,Z2645,Z3620⟩,⟨(R u91 Z979 91),(R u37 Z1972 37),(R Z2880 u64 64),Z3832⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4019,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1230,Z2250,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u78 Z492 78),Z4124,(R u78 Z492 78),(R u78 Z492 78)⟩,(R Z1524 u14 14),(R u79 Z2421 79),Z3432⟩,⟨Z794,Z1808,(R u37 (R u21 Z2710 21) 37),Z3680⟩,⟨(R u21 Z1046 21),(R u36 Z2017 36),(R u57 Z2923 57),Z3881⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4039,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3293⟩,⟨⟨(R u79 Z543 79),Z4149,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u79 Z1582 79),(R u110 Z2464 110),Z3506⟩,⟨(R u78 Z817 78),(R (R u36 Z1844 36) u44 44),Z2793,Z3752⟩,⟨(R u85 Z1103 85),Z2057,(R u121 Z2944 121),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
