import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685025453) (lf 14430150867) (lf 13946306041455445753914)) (node (lf 13758734477) (lf 29140413874196) (lf 53332555817045) (lf 3326211)) (node (lf 1761463) (lf 12685058221) (lf 123709890961569) (lf 3178845)) (node (lf 12148056197) (lf 6241787981) (lf 69826438291503) (lf 1490998))) (node (node (lf 11074084997) (lf 4228243471) (lf 121510599237829) (lf 141304224768237)) (node (lf 7674638256168252850312) (lf 3691397158) (lf 123709890928845) (lf 3260709)) (node (lf 14698373275) (lf 140200551833775) (lf 15839297700) (lf 3162479)) (node (lf 96218610196615) (lf 1695823) (lf 1144045712428351662) (lf 2080894))) (node (node (lf 13355786375) (lf 62125695672361) (lf 14564384967) (lf 69827176546366)) (node (lf 46732801122309) (lf 136901614280857) (lf 69825364451415) (lf 3244337)) (node (lf 1269903) (lf 6912925767) (lf 7584161895) (lf 123154966773776)) (node (lf 468396903785332744) (lf 16040714439) (lf 1153054011731837104) (lf 138553498501216))) (node (node (lf 1677860873) (lf 3557187603) (lf 1117015867454554264) (lf 141304224751857)) (node (lf 14295408773) (lf 12685107379) (lf 17114587355) (lf 3227973)) (node (lf 15100813457) (lf 5436383241) (lf 16175177901) (lf 1376296)) (node (lf 483373) (lf 101553901350691461298487312) (lf 1859763) (lf 483373)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 14430134419) (lf 17114816731)) (node (lf 11745239183) (lf 101716973740181) (lf 68725987057749) (lf 3277077)) (node (lf 2147688468) (lf 1135011022429913260) (lf 9445746397716005191840) (lf 3342685)) (node (lf 25841275035655) (lf 7315628109) (lf 140203907735783) (lf 126456051843126))) (node (node (lf 13221601413) (lf 11879702671) (lf 972894631594852500) (lf 141304224653533)) (node (lf 1220755) (lf 12416639143) (lf 15101305037) (lf 3211559)) (node (lf 12684894357) (lf 5704884293) (lf 495453140528414790) (lf 3285391)) (node (lf 127004935774343) (lf 6375989319) (lf 62129856946225) (lf 131955623329876))) (node (node (lf 1630343) (lf 97318524493969) (lf 136903762043093) (lf 141304358887615)) (node (lf 99516071190675) (lf 1116994424628740248) (lf 12913288357382577635406) (lf 3244349)) (node (lf 1318945) (lf 56630687883271) (lf 7047274537) (lf 98966247473176)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 1153054011597390000) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 12282405043) (lf 8255152219) (lf 1157564759124410608)) (node (lf 1253523) (lf 12550824091) (lf 17114587343) (lf 3211591)) (node (lf 29139809902597) (lf 57179973926920) (lf 16980484301) (lf 126455112319016)) (node (lf 1532077) (lf 132506252353741) (lf 141303956054201) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 50583239802948) (lf 2072701)) (node (lf 927837190414786694) (lf 846777897163571348) (lf 12839492374438441861196) (lf 3326235)) (node (lf 14563877001) (lf 1432179320012849198) (lf 1859683) (lf 3342687)) (node (lf 56627600613383) (lf 15906513101) (lf 140203907735727) (lf 139650191573046))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 52232641470535) (lf 1153060609606910140)) (node (lf 14161240211) (lf 101717107974313) (lf 16980353237) (lf 3162411)) (node (lf 990895282853200020) (lf 14295867589) (lf 127008828350631) (lf 3187075)) (node (lf 819750800968704134) (lf 6375989263) (lf 508967238012370992) (lf 123159664394326))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 136903762043033) (lf 1153061708313116862)) (node (lf 117110136283283) (lf 4228358203) (lf 123710025162959) (lf 3211583)) (node (lf 1319065) (lf 127008023044231) (lf 8121032745) (lf 117657945423896)) (node (lf 101716168319113) (lf 62128917192783) (lf 811091) (lf 138555109113976))) (node (node (lf 92919001325701) (lf 12282388627) (lf 4501428942933745877018) (lf 1157563659344281824)) (node (lf 1499289) (lf 68723570860085) (lf 53332689952801) (lf 3195211)) (node (lf 95119098552453) (lf 745551) (lf 1135039063399170220) (lf 139649252048936)) (node (lf 3288703013) (lf 1080987069898670284) (lf 16711876792) (lf 3288703013)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 119311307530437) (lf 68727664902236)) (node (lf 6493974569610265067656) (lf 1499191) (lf 15101305051) (lf 3293473)) (node (lf 155037179789339) (lf 12819325111) (lf 15839543492) (lf 3342691)) (node (lf 10846928735012546469894) (lf 13758931085) (lf 131407143362735) (lf 1884262))) (node (node (lf 4765048839) (lf 1450033) (lf 6308945990) (lf 2089087)) (node (lf 46732801122323) (lf 136901614297257) (lf 69825498701915) (lf 3309867)) (node (lf 12819112091) (lf 116561924366468) (lf 127008761233574) (lf 92368640737296)) (node (lf 22542605918217) (lf 14966989007) (lf 132507192107185) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 1080961229026328720) (lf 136904298930329) (lf 141304359002337)) (node (lf 99516071190661) (lf 4228341787) (lf 15101321423) (lf 3326271)) (node (lf 15100813465) (lf 5436399685) (lf 1639371844329504812) (lf 138548666662936)) (node (lf 828755251310133384) (lf 62128917192781) (lf 2056419) (lf 828755251310133384))) (node (node (lf 95117487743109) (lf 29140480991253) (lf 14967070931) (lf 3227907)) (node (lf 1499283) (lf 1423205656064114732) (lf 53332488618016) (lf 3342667)) (node (lf 11342749829) (lf 1794255) (lf 62129856897071) (lf 123157382692916)) (node (lf 7315234853) (lf 5704933395) (lf 8389615707) (lf 7315234853))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 14698586323) (lf 17114833147)) (node (lf 918828891648401540) (lf 32988905898004) (lf 68725987057755) (lf 3350935)) (node (lf 963870386017157254) (lf 139100905971885) (lf 123709622460577) (lf 3244381)) (node (lf 810742502202318980) (lf 7315529805) (lf 13503521126143398363182) (lf 116560447045686))) (node (node (lf 13221568645) (lf 7449600047) (lf 119311307415701) (lf 141304224768189)) (node (lf 7674638256168252833928) (lf 4161200166) (lf 139103322218709) (lf 3309861)) (node (lf 12684845197) (lf 17114325175) (lf 1892455) (lf 3211631)) (node (lf 127005338443943) (lf 5436465223) (lf 1974385) (lf 117661971955796))) (node (node (lf 11208351879) (lf 62125695639569) (lf 14430134471) (lf 69827176415294)) (node (lf 10182836929063844724740) (lf 136901614182553) (lf 69825364418639) (lf 3326257)) (node (lf 1564827) (lf 5839052807) (lf 62129454243881) (lf 126453501706256)) (node (lf 468400752277372936) (lf 13893165199) (lf 1085498367919390896) (lf 139653010145376))) (node (node (lf 2751602697) (lf 3959873587) (lf 1794139) (lf 141304224751841)) (node (lf 14295670933) (lf 12685107355) (lf 140202699579599) (lf 3293509)) (node (lf 1351717) (lf 57179973926980) (lf 139104396091597) (lf 116559507521576)) (node (lf 483375) (lf 132506252353743) (lf 1728691) (lf 483375)))) (node (node (node (lf 1204359) (lf 12684992653) (lf 981902380739747986) (lf 17114816699)) (node (lf 13892722831) (lf 103916265447589) (lf 68725987057741) (lf 3326229)) (node (lf 1677885448) (lf 1564735) (lf 9445746397716005126304) (lf 3211615)) (node (lf 56628003282983) (lf 6241755149) (lf 132507192058063) (lf 131953610063926))) (node (node (lf 11074183301) (lf 16040468655) (lf 990909030104334484) (lf 141304224653501)) (node (lf 1269907) (lf 12282388647) (lf 16980386013) (lf 3227943)) (node (lf 14832607393) (lf 5167947781) (lf 495453140528414758) (lf 3309935)) (node (lf 127005875364007) (lf 7449731143) (lf 508967238281003088) (lf 136353669906516))) (node (node (lf 13356032135) (lf 132503030849705) (lf 119311441764505) (lf 1153061709118554334)) (node (lf 117108257235091) (lf 1116994424628641944) (lf 123710025195735) (lf 3277117)) (node (lf 53328528744465) (lf 12027736550504854511622) (lf 8121098345) (lf 100065759117336)) (node (lf 101716705222823) (lf 1712209) (lf 1007715) (lf 136355548954736))) (node (node (lf 92919001325703) (lf 12550840499) (lf 6241869851) (lf 1157564759124410592)) (node (lf 12282175635) (lf 16845856923) (lf 1843297) (lf 3227975)) (node (lf 1315075283132653572) (lf 57179973910536) (lf 16980484269) (lf 131952670539816)) (node (lf 1532079) (lf 123709085556881) (lf 17181909208) (lf 1532079)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 50583239802900) (lf 68727732019261)) (node (lf 26940249612297) (lf 828761849185206420) (lf 12839492372788973043788) (lf 3178785)) (node (lf 14564139161) (lf 1432213954964701238) (lf 23757373539) (lf 3162467)) (node (lf 30239724199943) (lf 14027432077) (lf 132507191861423) (lf 1736788))) (node (node (lf 1105927) (lf 16040583343) (lf 51682885648454) (lf 1153060609606779068)) (node (lf 1220629) (lf 101717107974297) (lf 16980353229) (lf 3195179)) (node (lf 990895282853200012) (lf 117111747289221) (lf 131407143297191) (lf 3219847)) (node (lf 1035927981531652230) (lf 7449731087) (lf 508966138500743216) (lf 126458199326806))) (node (node (lf 1677795335) (lf 132503030833297) (lf 136904298930389) (lf 1148555359906676926)) (node (lf 10268876933) (lf 4094124083) (lf 140202833862871) (lf 3244351)) (node (lf 1319057) (lf 117661570228358) (lf 1941613) (lf 123155503644696)) (node (lf 6789194545579406164104) (lf 6510223437) (lf 811059) (lf 139654620758136))) (node (node (lf 92919001391241) (lf 12550824083) (lf 14967087323) (lf 3162371)) (node (lf 1761433) (lf 68723570810925) (lf 53332622934096) (lf 3244363)) (node (lf 11611218085) (lf 181425459019852) (lf 1957999) (lf 100067638165556)) (node (lf 4094042157) (lf 1728595) (lf 140754200232120) (lf 4094042157)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 119311307530389) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 34638307680295) (lf 139103053766869) (lf 3178789)) (node (lf 1269907) (lf 140200551866551) (lf 15839543460) (lf 3178861)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 140203773255855) (lf 1966192))) (node (node (lf 315272865576452103) (lf 26941189333009) (lf 119311441748167) (lf 69827243532351)) (node (lf 29138736029701) (lf 136901614297241) (lf 53332690001999) (lf 3326251)) (node (lf 1319055) (lf 1630279) (lf 130857387475110) (lf 1179664)) (node (lf 26940786663433) (lf 16040730831) (lf 141303419363537) (lf 126458870415456))) (node (node (lf 1677795333) (lf 1466419) (lf 1008925627905638552) (lf 141304358969585)) (node (lf 117108257235077) (lf 8254906427) (lf 17114603743) (lf 3350935)) (node (lf 15100813457) (lf 7047012421) (lf 1639378441399271468) (lf 139648178307096)) (node (lf 828759099802173576) (lf 7584096337) (lf 2056403) (lf 828759099802173576))) (node (node (lf 11611021453) (lf 33538661720085) (lf 14698569883) (lf 3252619)) (node (lf 1761427) (lf 12685107381) (lf 123710025212121) (lf 3211601)) (node (lf 99517413499013) (lf 14631420108) (lf 69826572574799) (lf 126455917625396)) (node (lf 7315365933) (lf 6107619411) (lf 8389615675) (lf 7315365933))))) (node (node (node (node (lf 141838207991812) (lf 12684992677) (lf 14295916691) (lf 16980599003)) (node (lf 9731956871) (lf 103916265447603) (lf 68725718605909) (lf 3211529)) (node (lf 1253401) (lf 16980091061) (lf 9445746397716005191888) (lf 3277149)) (node (lf 1368103) (lf 6241755205) (lf 13503584177088541343790) (lf 117659958689846))) (node (node (lf 10000375941) (lf 4058562945784431820814) (lf 990910679573217476) (lf 139105067180253)) (node (lf 3422724115) (lf 101717107957927) (lf 15101305045) (lf 3326245)) (node (lf 14832328845) (lf 17114325167) (lf 56631493189671) (lf 3244399)) (node (lf 100616656707719) (lf 6376005711) (lf 62129856946281) (lf 123159530176596))) (node (node (lf 13355835527) (lf 11215841098488869093392) (lf 999917878962176198) (lf 69826371108926)) (node (lf 10182981044251920580612) (lf 833265998702641304) (lf 12913153249393756520526) (lf 3277107)) (node (lf 12819062927) (lf 6912794631) (lf 8121032807) (lf 138548129792016)) (node (lf 468400752277356552) (lf 16040845519) (lf 9445818464107209818288) (lf 131956831289446))) (node (node (lf 2751668233) (lf 3691405331) (lf 6376104027) (lf 141304224686305)) (node (lf 117110136283269) (lf 16845873339) (lf 14967038159) (lf 3342661)) (node (lf 29140078370853) (lf 43985163288584) (lf 139104396091565) (lf 117659019165736)) (node (lf 163831125229612) (lf 123709085573265) (lf 137454121795762) (lf 163831125229612)))) (node (node (node (lf 9798992004) (lf 15906349229) (lf 1744981) (lf 16846119099)) (node (lf 13892706439) (lf 101716973625493) (lf 68725718556749) (lf 3277083)) (node (lf 2147688456) (lf 69823216705591) (lf 9445746397715736690848) (lf 3277151)) (node (lf 30239321546759) (lf 14027432133) (lf 132507192058031) (lf 136351656640566))) (node (node (lf 13221666949) (lf 12819226791) (lf 990910679573102740) (lf 141304224522429)) (node (lf 1466515) (lf 12819292327) (lf 139103053717709) (lf 3309863)) (node (lf 846764701211852940) (lf 5704818693) (lf 468430992672604198) (lf 3342703)) (node (lf 127005338427527) (lf 5302181903) (lf 508967238281003056) (lf 138552693194836))) (node (node (lf 1122313) (lf 132503030849681) (lf 136904298930391) (lf 1153061709118554302)) (node (lf 12147925139) (lf 1116994424494424216) (lf 140202833862875) (lf 3309885)) (node (lf 158331889188880) (lf 127008023109831) (lf 66528037642281) (lf 1245208)) (node (lf 101716168335497) (lf 6510223439) (lf 1007699) (lf 138554572243056))) (node (node (lf 84122371432581) (lf 12148170899) (lf 6376087635) (lf 1157564759124345056)) (node (lf 14429659283) (lf 9224227824150620029082) (lf 53332690051153) (lf 3342663)) (node (lf 1315079681447600132) (lf 647245) (lf 15906480301) (lf 136350717116456)) (node (lf 12483674284) (lf 132505178579089) (lf 17181909176) (lf 12483674284)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 46734747664404) (lf 68727731888189)) (node (lf 44533509529617) (lf 846776247694688404) (lf 123709890978005) (lf 3211553)) (node (lf 7969822190145161560200) (lf 1432213954964701230) (lf 1892579) (lf 3228003)) (node (lf 56628540203047) (lf 14832738501) (lf 140203773452495) (lf 1753174))) (node (node (lf 2617319431) (lf 16040452239) (lf 6308946002) (lf 1139548160517701820)) (node (lf 29138736029715) (lf 136901614297269) (lf 1826911) (lf 3244331)) (node (lf 990895282450497676) (lf 13758931077) (lf 130857387704518) (lf 3309947)) (node (lf 1384489) (lf 4058707078566841466894) (lf 141303419363565) (lf 131955757547606))) (node (node (lf 2751537159) (lf 132503030800529) (lf 123709622493337) (lf 141304359002361)) (node (lf 12147957909) (lf 8254890043) (lf 15101321431) (lf 3277119)) (node (lf 1843361) (lf 126457663250566) (lf 68727060930637) (lf 126454038577176)) (node (lf 828759099802173604) (lf 7583965261) (lf 679987) (lf 139654889193596))) (node (node (lf 756688309476966532) (lf 837769598330101906) (lf 14832853203) (lf 3187075)) (node (lf 12282175623) (lf 1423171021246464044) (lf 53332622934048) (lf 3260747)) (node (lf 99517145063557) (lf 1695949) (lf 69826572574823) (lf 1474612)) (node (lf 7315267629) (lf 5839167571) (lf 2056315) (lf 7315267629)))) (node (node (node (lf 9463472261) (lf 3154436111) (lf 121510330785989) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 34088551858214) (lf 14832853205) (lf 3195173)) (node (lf 1532059) (lf 17114325179) (lf 15168209060) (lf 3309933)) (node (lf 10847144912193109417990) (lf 15906480269) (lf 1080995317645164718) (lf 2031736))) (node (node (lf 1122439) (lf 62125695688745) (lf 14564384979) (lf 69826438225983)) (node (lf 46730922074117) (lf 101716973658265) (lf 69825498701911) (lf 3178801)) (node (lf 1564833) (lf 5839118407) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 26940786647049) (lf 14027448463) (lf 141303419347121) (lf 131956428636256))) (node (node (lf 2751537157) (lf 3691421747) (lf 1117012018962530456) (lf 141304358969569)) (node (lf 117110136316053) (lf 4501284810151336230938) (lf 140202699612375) (lf 3178821)) (node (lf 10805780625) (lf 4765294601) (lf 16980517101) (lf 98967321215016)) (node (lf 828759099802157192) (lf 6510223377) (lf 2056371) (lf 828759099802157192))) (node (node (lf 13758505101) (lf 32988906012708) (lf 9224371956933029675162) (lf 3260675)) (node (lf 1499271) (lf 139100906021045) (lf 123709890961617) (lf 3162451)) (node (lf 12148121765) (lf 1679437) (lf 69826572574767) (lf 131953475846196)) (node (lf 3984766962290204639244) (lf 5839151123) (lf 8523833435) (lf 3984766962290204639244))))) (node (node (node (node (lf 1106053) (lf 11611185293) (lf 14698602707) (lf 16980598971)) (node (lf 113809185431687) (lf 101716973740197) (lf 53332555767885) (lf 3178773)) (node (lf 18143619751945) (lf 16980091053) (lf 8302034753247350751392) (lf 3293533)) (node (lf 30239724216359) (lf 7315497029) (lf 13503584176538181550126) (lf 123157516910646))) (node (node (lf 11074117765) (lf 11879702695) (lf 990910679573217428) (lf 139105067180221)) (node (lf 369322658980069395) (lf 105015777091751) (lf 139103322218701) (lf 3162407)) (node (lf 14832607387) (lf 1613893) (lf 61029808136231) (lf 3260783)) (node (lf 127005875314855) (lf 7449747535) (lf 62129856946257) (lf 126458065109076))) (node (node (lf 1368199) (lf 11216124826914795126800) (lf 123709622509781) (lf 141304358985967)) (node (lf 10182981059645083369476) (lf 1116994424628740264) (lf 12913288357932669026382) (lf 3178813)) (node (lf 999903581619568782) (lf 56630687948871) (lf 66527500754985) (lf 139647641436176)) (node (lf 97318121824421) (lf 16040714383) (lf 1153054011731607728) (lf 138553901154406))) (node (node (lf 79790579942186610048679940) (lf 11289668611578937106450) (lf 6241869907) (lf 141303956250849)) (node (lf 7822230218758660702340) (lf 12819325107) (lf 17114587351) (lf 3162439)) (node (lf 24741763391493) (lf 57179302821896) (lf 132507057627309) (lf 123156577386536)) (node (lf 1433773) (lf 132505178595473) (lf 2039929) (lf 1433773)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 51132995510293) (lf 1144052860663316666)) (node (lf 13892968591) (lf 846777897163571364) (lf 12839366271999406669900) (lf 3293467)) (node (lf 17593863929864) (lf 69823216672815) (lf 9445746396616225063072) (lf 3318163)) (node (lf 56628540153895) (lf 14832771277) (lf 140203907735759) (lf 138550679928886))) (node (node (lf 13221798021) (lf 11745419407) (lf 1761367) (lf 1153060609606910172)) (node (lf 12013756563) (lf 855785096552530086) (lf 14832804045) (lf 3326247)) (node (lf 990879889287708812) (lf 1459212463857246212) (lf 495453140528185382) (lf 3252619)) (node (lf 127005875298439) (lf 7449862223) (lf 4169459615997977296944) (lf 139652204838996))) (node (node (lf 1140924423) (lf 97318390276241) (lf 123709622509721) (lf 1153061709118423230)) (node (lf 14295408787) (lf 1531963) (lf 15101321435) (lf 3326269)) (node (lf 158336117121040) (lf 127007486173319) (lf 7584161833) (lf 116558433779736)) (node (lf 101716705222821) (lf 7583965263) (lf 1007667) (lf 139654083887216))) (node (node (lf 92918464454789) (lf 12550856883) (lf 8255168603) (lf 1157564758855909600)) (node (lf 1253511) (lf 1548349) (lf 53332690051105) (lf 3162443)) (node (lf 99517413531813) (lf 745549) (lf 139104127393965) (lf 138549740404776)) (node (lf 1417261) (lf 132506252353681) (lf 140754200232120) (lf 1417261)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 50583239688212) (lf 68726792364093)) (node (lf 97316511015053) (lf 846777897163456660) (lf 139103322218715) (lf 3244321)) (node (lf 155035032051730) (lf 1432213954964668462) (lf 15906414757) (lf 3309923)) (node (lf 56628540137479) (lf 15906480325) (lf 140203773452463) (lf 1835104))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 5839142982) (lf 1153060608667254972)) (node (lf 46730922074131) (lf 101717107875993) (lf 53332690034775) (lf 3260715)) (node (lf 990895282853150860) (lf 14295801989) (lf 130857387704486) (lf 3342715)) (node (lf 26940786663461) (lf 14027448519) (lf 132507192107217) (lf 138552827412566))) (node (node (lf 1140924421) (lf 1080961229026328744) (lf 136903762026649) (lf 141304359002353)) (node (lf 14295441557) (lf 4228341811) (lf 140202833862863) (lf 3309887)) (node (lf 10805780625) (lf 126458200121478) (lf 68727060930605) (lf 131951596797976)) (node (lf 792726454291169416) (lf 5436448785) (lf 67076786634802) (lf 792726454291169416))) (node (node (lf 9731940485) (lf 1482805) (lf 16846135515) (lf 3195139)) (node (lf 14429659271) (lf 1423205656064114740) (lf 53332622835744) (lf 3293515)) (node (lf 12148088997) (lf 1794253) (lf 62129856897103) (lf 116560312827956)) (node (lf 4094009381) (lf 6107603027) (lf 8523849851) (lf 4094009381)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 117112149942421) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 4161200178) (lf 16980353243) (lf 3227941)) (node (lf 1794203) (lf 12819292335) (lf 129757540286628) (lf 3342701)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1144046262788145326) (lf 2064508))) (node (node (lf 11208302727) (lf 26941055115281) (lf 122610110881991) (lf 69827176546398)) (node (lf 46732801155093) (lf 136901614280873) (lf 69825498701903) (lf 3211569)) (node (lf 14966595727) (lf 6912860231) (lf 66528037642343) (lf 117657408552976)) (node (lf 468400752277372964) (lf 14966972615) (lf 1153054011731837136) (lf 136354475212896))) (node (node (lf 22541666230281) (lf 3959857203) (lf 1117015867454570648) (lf 141304358904033)) (node (lf 12147925125) (lf 12819341499) (lf 14967070935) (lf 3195205)) (node (lf 15100813465) (lf 5436399625) (lf 16175177933) (lf 100066832859176)) (node (lf 385069) (lf 7583965201) (lf 1859795) (lf 385069))) (node (node (lf 11610988677) (lf 32988906012692) (lf 1810525) (lf 3293443)) (node (lf 1761415) (lf 16980091067) (lf 141302345474265) (lf 3277139)) (node (lf 11611185285) (lf 5436448837) (lf 69826438291535) (lf 139650057355316)) (node (lf 11879686309) (lf 12470404365078758055954) (lf 8523833403) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18d23ebc3410865 0x1f6e17787d98962 0x37c0bd8301052d 0x37c0ba829682f7) (w 0x1f7e2fb86428fbb 0x4b23f0c3f50869 0x10423f1c205040e 0x190a3f2c6190b9a)) (q (w 0x2fc13f47e78b9a 0x11123f5c25d0fd3 0x174c15047ed89c6 0xd0421c47ef8a5a) (w 0xe641ca81348fe3 0xc3c0c3829c8fe7 0x1a6c35a816b03ca 0x19cc33c86750cf6))) (q (q (w 0x178429b47f5800a 0x1fe62ba86408fef 0x178c20f81770529 0x1ff62ed864a8ff7) (w 0x18143ffc55d0c5d 0x200e030810c9003 0xdea402c5cf053d 0x10d2403c4d9099e)) (q (w 0x33c00648098baa 0x1094213802d1017 0x203e2ed8426901b 0x18ba408c25d053d) (w 0xfd420948138c06 0xa540e88290902b 0x3a4077800c902f 0x8b415381b29033)))) (q (q (q (w 0x207616187609037 0x1954409481f8f3a 0x208e33187969043 0x109a412c2bd0ec1) (w 0x19543cf482781ba 0x204a415c7a11053 0x1e84416c79b0aba 0x1ccc378482f8f3e)) (q (w 0x20ce30186329063 0x17aa41ac32503d9 0x14fc2d848378caa 0x20ee0ac87969073) (w 0x1e0241ec82b0f39 0x20fe3a68761056e 0x18fa420c81f0e99 0x211621988438b9a))) (q (q (w 0x18c2423c8250e99 0x196441948498c06 0x88410e829c9097 0x213612e8280843b) (w 0x213e23f85530c69 0x1dd2428c55d0c6d 0x1c3c37b4853904a 0x21560f283730d72)) (q (w 0xa4242bc59103d9 0xecc422485984da 0x1a0c35d43ad875a 0x100421343b383ca) (w 0x216e18286328d77 0x1dde06a80d70eed 0xdea42ec4b1084d 0x218624e885f895e))))) (q (q (q (q (w 0x32431c3f50829 0xc1414848658236 0xc6e18d81ec90cf 0x190a434c2bf0bd9) (w 0x15742df486b8bfa 0x21be2ae85c090db 0x1052438c49f06f5 0x1ae40f248738baa)) (q (w 0x21d62ba86448d73 0x219a43bc4ab10b5 0xcdc006486784d2 0x21ee430880c90f3) (w 0x32e06d80cb0019 0x187243ec5530a35 0xe4428c487f8bee 0x220e1f88881871a))) (q (q (w 0x22161e5855f0b85 0x221e1bd83310849 0x15c2444c0d30229 0x18342f2488b872e) (w 0x223e2ea827e911b 0x160c1b988310e45 0x224e25e84329123 0x12c1a9840110f5)) (q (w 0x2256193836290f7 0xa7244bc30b0539 0x180c325489984ba 0x227639786789137) (w 0xcba44fc0050d6a 0xdcc37786750dba 0x147410485709143 0x8240ee48a38a32)))) (q (q (q (w 0x1792452c5710406 0xc0c0f648a78c1e 0x178c316842a9153 0x22a2316c293052e) (w 0xcec1b148a985fa 0x1444e86f29157 0x614150489d86e6 0x22be19b88a2915b)) (q (w 0x9f2458c0f90019 0x9a414948b384ba 0x22de08f847c916b 0x22e608f849f08f9) (w 0x179245dc5690a35 0x7b445ec2730c0e 0x146c19a8173001a 0x7b245fc5690a32))) (q (q (w 0x21c2460c2ff060e 0x1a0c34048718966 0x80c2de888a8d03 0x5dc28d81dd0a3a) (w 0x2cc20b45bd857e 0x21f643e86188d07 0x1794461c5f50c31 0x231e2a98618918b)) (q (w 0x1792464c0cd0019 0xa9416248cb84de 0x2ac08148cd850e 0x216606688588157) (w 0x13ca467c5f70c31 0x58c28e48d187b6 0x23562e8841491a7 0x7b246bc6050bc9)))))) (q (q (q (q (q (w 0x1814303837b0ade 0x21c446086370c66 0x236e193851c91b3 0xdea46ec5cf0539) (w 0x58c14048df8ad2 0x238e1ed84f691c3 0x17aa472c3bf06a5 0x12c47288e7887e)) (q (w 0x17ac21f845a91d3 0x23b61ed84f891d7 0x6c40e4848910f9 0x19442fa822d0bda) (w 0x14cc02588e90c96 0x23ac32848e98a62 0x23ae20684eb054e 0x23be2e382030b7d))) (q (q (w 0x14cc47488eb0bd9 0x239e473865091d3 0x1e4c475c4490bd5 0x1e02479c79511e3) (w 0x194418582a70546 0x12c0c28353077e 0x14cc2f688f3085e 0x89c0e581b091e7)) (q (w 0x2396472865091eb 0x7b2474c8e911e5 0xf6c1b448f38c16 0x23e603288f78a9e) (w 0x97415048fb8676 0x23fe25e843891fb 0xd4c1db85c70f35 0x23ee47d87609203)))) (q (q (q (w 0x6c411389019202 0x14cc15489038096 0x241e2a781c2920b 0x23fc3c888fd0efd) (w 0x24140d382bf0f23 0x23c40c2833b0f2a 0x23a62f688e90e9a 0x19e633d86790009)) (q (w 0x19ee14085d50825 0x105a478c14b09f1 0x7a43074905864e 0x154c19387e49213) (w 0x116a485c51b0a3a 0x103427585eb0882 0x101c44648e991d2 0x24360178182911b))) (q (q (w 0x1562487c3870c31 0xdcc37786750e36 0x244e46385189223 0x3248ac269051d) (w 0xa443ee891784da 0x246e0d181ec9233 0x213248ec4410be1 0x17dc489491f817e)) (q (w 0x2fc20b49138912 0xc9c24487751243 0x227c0f249139226 0x244e2988912913f) (w 0x1d32491c06506d1 0x60448b49139226 0xe5c19c49178522 0x1474493c023124b))))) (q (q (q (q (w 0x24a60bb85bd0a36 0x7ac0d882b51239 0x9b41bb85e50c1e 0xbc00683390812) (w 0x247602585190a36 0x231a495c2b51169 0x2472496c5f70912 0x244c496851b02ee)) (q (w 0x184420685310c72 0x23c61ed88f09227 0x89c04e879b0e76 0x182c32d81ed045e) (w 0xe341cc85e5123a 0xce403a840904da 0xbc0bb817d001a 0x1d602585190a36))) (q (q (w 0x34204826d1189 0x23162a9804b0302 0x79c2b8865b0f41 0xce4016892b0362) (w 0x24a4462851d072e 0x1d6308804b00ea 0x236a33dc0bf0cf5 0x2fc33d841702c6)) (q (w 0x9fa462c4890eea 0x1d446248db84ba 0x10343a685311226 0x79203ac8e90912) (w 0x174c14e46b58d6a 0x104c2e68618918b 0x247603283669227 0x7b2379c6f306e5)))) (q (q (q (w 0x1872494c30105f6 0x24b6208892b8b9a 0x24be42d85dd0529 0x24c630484e1116d) (w 0x7b4499c56d0a35 0x182430581c906f6 0x8b4153864b0362 0x17ac2f688e7087e)) (q (w 0x102445e49358096 0x5e40b9800d03da 0x24de0178338917b 0x18dc14582050305) (w 0x14640178339072a 0x23360e488cc9273 0x7260e4840d1271 0xdec30288cd0bc9))) (q (q (w 0x10ec2f681c90ad2 0x7261a685310bd6 0xcec3b088f90f35 0x1d340e486610877) (w 0x14c402588bc8393 0xa020e4c1c90346 0x19843cd48bd817e 0x2be0578274919b)) (q (w 0x24e62f286210a35 0x7b249dc07b0421 0x15ac23e85e505d2 0x146c1bd86290c42) (w 0x22ec1bd4629917e 0x12c31488bf880e 0x18a60d1834d0a62 0x18a445d84df06f5))))))) (q (q (q (q (q (q (w 0x23640e4834d0a62 0x1d32314c34d0346 0x1ce247dc62911f6 0x1ce6087806500c2) (w 0x24e249ec56b0a35 0x11042f585f1054a 0x22fe1a68531117e 0x1e6a49cc8cd0bd9)) (q (w 0x89c29985e910de 0x22fc49c804b0362 0x7260e4862911f6 0x23ec0e488cd0bd5) (w 0x18a624384108393 0x19ce33a86730009 0x1d603a81c90f3d 0x72624480bf1029))) (q (q (w 0xcec33ac3f5086d 0x1d445fc79510df 0x2336368831080eb 0xa8a47dc6030c99) (w 0x112448149398616 0x14cc0d181ab0f26 0x240e2f580750e9a 0x1d3249fc0bb021d)) (q (w 0x14cc025842f1202 0x95c0ff893c9203 0x10bc1a983b710da 0x14cc48185310096) (w 0x226c3c8486d9202 0x10bc19d8353077e 0x61443681a7057e 0x1e462f685330096)))) (q (q (q (w 0x13ac22d834d11b1 0x1e52436c5eb1206 0x17ac3c8886d0892 0x1d603a87928f23) (w 0x109a436c4bd0f29 0x240e059890188fe 0xe5424dc49b06f5 0x126a4a0c429084e)) (q (w 0xb42128943895a 0x10044a080a9001a 0x21b4025834d0892 0x2034200879490db) (w 0xcec21c804b0962 0x1e52436c07510da 0xcec436844911fe 0x112443d486d80ea))) (q (q (w 0x1844436882a90f7 0x60400647918f22 0x25162ea82a090db 0x252619d8947886e) (w 0x324a5c3370a39 0xc8c329494d805e 0x25461a6887a929f 0x4c24a9c04b06a5)) (q (w 0x1ec04f49558236 0x9fc2e7861c92af 0x21ee43d895292b3 0x1e524a4c1851291) (w 0x1e0403a894912a2 0x254e129809e92a3 0x1d344adc0650219 0x25764a881a70ec2))))) (q (q (q (q (w 0x47403b895303d9 0xab407c8147001a 0x21ec1e183b7077e 0x25740a4814b0e76) (w 0x1d3402584eb0cda 0x25440d580750f22 0x1d432d843a80eb 0x1d64a881a70e9a)) (q (w 0x1792156c3370859 0x194a21dc40504e2 0x69c3b0487b863a 0x1e7a4a9c78112a3) (w 0x1d63c8807511d2 0x1dd23c8c8eb06a5 0x11442f848e98582 0x7024afc2bb12bb))) (q (q (w 0x1b404d496191a6 0x258e22b85f080db 0x21724b2c90d0a31 0x44c2f54967880a) (w 0x47c09841138bda 0x25ae026836892d3 0x17924b6c2c312c5 0x186a175c2eb05d2)) (q (w 0x1c2a4b7c55705e6 0x1324418c3731062 0x1b603b806c8993 0x21ea171c2e30611) (w 0x1c4006487b8c16 0x246117809092e3 0x1e024b9c48909f1 0x1e4c4b182bb128e)))) (q (q (q (w 0x1d419d81850f2a 0x1d603a80f3117e 0x1e8245fc2c10be1 0xa4a4bac3f51126) (w 0x239c47249778302 0x239e22c85ea91cb 0x25e63c389470f61 0x114c3ca86750f25)) (q (w 0x6142f5833b12f2 0xd3449a497980ea 0x14c6299853112f2 0x12c29882a711c9) (w 0xa0a298c5ed0a66 0x14c43d0453382c6 0x239603289068a63 0x146a483c3970a35))) (q (q (w 0x24d62b888a3121a 0x10b24bcc459117d 0x1d43cb497b864e 0x14c629887a10cba) (w 0x116a4bec4010851 0x1744294497f869a 0xda24c1c4371303 0x23c0a3498587be)) (q (w 0x261e04480a0811f 0x17b24c4c5750c7d 0x145429c498b8cce 0x263e03d8136931b) (w 0x11124c8c59703d9 0x132c222499389a2 0x136c3274995880e 0x1b7e39986de932f)))))) (q (q (q (q (q (w 0x21524ccc3c10b3d 0x14b24cdc57f0b02 0x145429b499d8ba2 0x26860c7852e933f) (w 0x14324d1c5f70c7d 0x134428649a589aa 0xcec29e49a787c6 0x26ae23f842c9353)) (q (w 0xdaa4d6c4590be1 0x26c603189af87be 0x10da4d9c1ab055d 0x47417649b5933a) (w 0x26e608e8130936f 0x18c24ddc5530a3d 0x10429c49bd8aba 0x270606e8428937f))) (q (q (w 0x19324e1c5751345 0x178414749c58bb2 0x2726193836a938f 0x27024e5c5e10525) (w 0x1a0400249c18802 0x2736031836a8d03 0x14ba4e7c341086d 0xc8418d49d18682)) (q (w 0x274e2ba85ac8637 0x28a4eac2e50bc9 0x9c09b49d787de 0x95e0ff825693b3) (w 0x27424edc08b0791 0x1244c649dd8aea 0x2786251842693bf 0x19024f1c5150a69)))) (q (q (q (w 0x164447949e58bee 0x193a4f3c6510c9e 0x173c2fa829f0616 0x21ec41a89e693d3) (w 0x176428f49eb8b12 0xc7432749ed8c5e 0x2424f7c8f303da 0xba405740438086)) (q (w 0x2be22589c08123 0xeb2036c15d00d9 0x15044ee42e98986 0x19fe33f8004875b) (w 0x1233bc6770009 0x1ac40f240058cfa 0x1ac635981e48cfb 0x99a0f2c6b703c9))) (q (q (w 0x1bbc1b942678d8a 0x1ade37883728d67 0xdca362c6f506e5 0x1be41b946ef8dee) (w 0x1bc637f83fe86e7 0x144a1ffc6fd07fd 0x1c6428946f58e2a 0x1be638b85128def)) (q (w 0x1802289c7130a25 0x1cd430046fd8e6e 0x1a9e39886a68c03 0x1c82373c7310dcd) (w 0x1cc433e46ff8e62 0x1ace39886b28cfb 0x144a1ffc73107fd 0x1ccc34e45138e62))))) (q (q (q (q (w 0x19de39986768d3b 0x1ada358c7330d61 0x1cbc34f46b78e66 0x1aae39786aa8d3f) (w 0x1baa370c72f0dc1 0x1cbc37a46eb8e5e 0x1a8639486a08deb 0x12389c7290e4d)) (q (w 0x1ca40f240058e52 0x1b1639486c483cb 0x1a62347c70f0d1d 0x1c3c37146998e1e) (w 0x1c1e38787068dc7 0x1bba33fc70f0cfd 0x1b6c36c46ef8e1e 0x1a9636d86a48db3))) (q (q (w 0x1aba348c6db0d21 0x1b6c34546af8db6 0x1b3e36d86ce8d17 0x26c2361c6db0d85) (w 0x3ac00646db8a9e 0x26ec30f40f581ea 0x10b4214847f0bbe 0x1c560d385388e1f)) (q (w 0x16fe2af83e90b7d 0x1c5e26684d706f5 0x170238cc20d0c65 0xd0c33c47218b12) (w 0x10d421c83fd0e4f 0x1cbe0ba82928e53 0x209c398c4050019 0x90c02f81c48e67)))) (q (q (q (w 0x1cd6193842a80bf 0xa7a39bc5730c81 0xac14749b184b6 0xfe41fb889c9383) (w 0x27c61ed836a93bb 0x227a439c87304fd 0x193a44fc18b0322 0x12e443549f38c06)) (q (w 0xf441ec837290d7 0x13e442785b293eb 0x27de13589b6909f 0x27e62b984b50c95) (w 0x181426f84071171 0x2cc4d882949173 0x1bbc38e855a9363 0x27f6132829e93f7))) (q (q (w 0x27ca4ffc4810821 0x78c18b4a0189ce 0x13741bd41e38626 0xc5e2ea829e8627) (w 0x1a22501c6070c65 0x54c39d4689800a 0x281e0c7852c940b 0x282625880e3084d)) (q (w 0xa82505c39b0c65 0x154c2d54a0d831a 0x284603d8098941f 0x16aa509c3af0b55) (w 0x6341a54a158aea 0x19f436382f4942f 0x1b5250dc2d51433 0xb4450ec31503ca)))))))) (q (q (q (q (q (q (q (w 0x187c50d8618943f 0x288613185d69437 0x1a8a511c5fb0c39 0x289e0b68a258cfe) (w 0x3ec514c0ff0019 0x85c10c86409457 0x85c10c8644945b 0x85446e8a2c945f)) (q (w 0x19f435e48dd842e 0xa72519c2471463 0x226a51ac263061a 0xc8c4f94a378cae) (w 0x28ee32b89f29473 0x14b251ec2311151 0x8541514a3f8ba6 0x85c14e4a41842e))) (q (q (w 0x29160f9861e9487 0x1e82063c689018d 0x16243e3468989ce 0x292616d8314948f) (w 0xa52525c5890b8d 0x2dc2494a4d9152 0x1bcc36286790e0a 0x29461888640949f)) (q (w 0x1e6a529c5ff0c85 0x1e7c3d08a558cae 0x2966200842a94af 0x12fc27b83a70c7d) (w 0x29761e6836894b7 0xdaa52fc065021d 0x1440864a6187ba 0x299600b81c094c7)))) (q (q (q (w 0x19c2522c1f51489 0x299e32786530b12 0x10aa534c1b90541 0x29b62008a6b81c6) (w 0x1902537c7250b05 0xf9c04f4a718bfe 0xd341e44a738116 0x139404583e70b16)) (q (w 0x29de32b883294eb 0x187253cc72d0b05 0x6ac29b4a7b8bf2 0xc6c3274a7d8b1a) (w 0x2a060c281c094ff 0x7b2541c3f70821 0x181c31a43198632 0x2a1e0c781c0950b))) (q (q (w 0x18fa544c60506f5 0x4ec04e4a8b8ae6 0x1dc04f4a8d8146 0x2a463038630951f) (w 0x24a4549c32513cd 0x12e43774a958602 0x12e43794a97897e 0xfdc4ff4a99897e)) (q (w 0x1004224842693ff 0x23ae32d88ea9537 0x2a7626f84e506f5 0x16b254fc6551091) (w 0xf043294aa18b0e 0x2a962ee82929547 0x6c2553c6e90695 0x2aa629c85350462))))) (q (q (q (q (w 0xa42555c2ef0c3d 0x8cc2ce49c19382 0x282e5058a9e955b 0x4da557c4770c1d) (w 0x12b44094ab180fa 0x22404f44ad8ac6 0x2ad6192864c9567 0x2624d9c31f1365)) (q (w 0x196c2f54ab7810a 0x29860308a609573 0xf341b183a909ed 0x19fc0cb82a09577) (w 0xe8c2944abd8d72 0x1dc0064abf874e 0x2b0605080a3010a 0x2b0e034806f0019))) (q (q (w 0x1112562c19f055d 0x14c429b4ac789ba 0x2b2631c85318a6a 0xdea565c3c106a9) (w 0x10ca566c4a1092a 0x128c2164acf896a 0x2b4e2a9852095a3 0x14824dfc03f137d)) (q (w 0xcfc2944ad58abe 0x15143b44ad78aee 0x2b6601e81148ed3 0x1f5a56dc4030855) (w 0x15cc43d499d933a 0x15840be851a95bb 0x2b862a5876a95bf 0x18d4571c5170855)))) (q (q (q (w 0x2b9614885dd0bc6 0x2b9e29a80750a6d 0x17b2574c5150a35 0x145428c4aeb8cb6) (w 0x2bbe072897695db 0x17b2578c1af1319 0x14545734af38cc2 0x2bde05f841295eb)) (q (w 0xed257cc7290de5 0x15ec19e82e985d2 0x2bee34f86f2876b 0x25da57ec3270849) (w 0x111c35d4aff81be 0x26be03089ae9603 0x2612581c4a30c6d 0x37c464498580c2))) (q (q (w 0x119423684129193 0x2c1e28a85e4960b 0x109a584c5f70bad 0x2222585c425005a) (w 0x9b44a6488980e2 0x1422586c2970522 0x15cc57a4b0f82b2 0x16462c886509623)) (q (w 0x141a413c455104d 0x5dc14b4b1382b6 0x192a58bc2bd162b 0x135c3284b198b12) (w 0xd9a58ec58f1637 0x8240c14b1f8aa2 0x2c8e2ca853c9643 0x2c962c784e90ca1)))))) (q (q (q (q (q (w 0x21da593c69f02d5 0xcdc5684b298c06 0x2cb632a89f29657 0x1112597c4a10859) (w 0x10042248b318092 0x6b41e2859e9667 0x2bd259ac5390a6a 0x17aa39bc5f70e6e)) (q (w 0x2ce62268b378cce 0xd44023c0470a71 0x2cf62ae851a9677 0x2b2259fc1550a11) (w 0x5dc1494b418bb2 0x2d16145851a9687 0x2ab63258aad0c9d 0x112c5a3c0d710b9))) (q (q (w 0x176c3194b498802 0x2d362ed8b309697 0x2d0a5a7c57513c9 0x10142134b4384b6) (w 0x2a462ae8a9096a3 0x14725a9c20f0ae1 0x13642834b558a2a 0xee41dd865096af)) (q (w 0x2d6e0aa850696b3 0x11f25aec20d0ae1 0x101c5984b5f8932 0x2d8e211829296c3) (w 0x2d961f6807d0145 0x17025b3c30510a1 0x17025b4c5c90776 0x163c2e34b6b8b26)))) (q (q (q (w 0x2dbe1aa844496db 0x1aea5b8c4890821 0x17c235dc0dd0896 0x19944284b738576) (w 0x157432b862e96eb 0x19644094b778c06 0x258a5bdc4a316f3 0x11fc31a49638576)) (q (w 0x5dc064829296fb 0x81e103818296ff 0x2e0615881771169 0xa82211c4230a39) (w 0xc744fb4b839012 0x27de0f688f31252 0x167a5c2c253049a 0x9ac1474b878456))) (q (q (w 0x92c2e04b8982ee 0x2e2e31b88c10b1a 0x2e360d1824b03b5 0x2e3e1c4846506e5) (w 0x21525c8c5890a75 0x17aa5c9c30d061e 0x8144864b9588a6 0x176428d890d8a32)) (q (w 0x19842ae88510c5e 0x1c5628a8714972f 0xf5430c838506c5 0x150456b4b998aaa) (w 0x7b44608a8495af 0x2e40608680950b 0x2e76244892c9737 0x2e7e2ed8659132d))))) (q (q (q (q (w 0x2e862a2854b0f89 0xa7a5d1c31b11f5 0xb7c0f648099012 0x2e96319862f041a) (w 0x186c00b8681171d 0x2e9e13e861d04fe 0x76013801d03a5 0x1872563c407158d)) (q (w 0x15b428f4ba985e6 0x1a7c506816a9757 0x2eb635c86b50cfe 0x16725d7c1f90c3d) (w 0x9f22cec235078e 0x10da5d7c2f3175e 0x1f825d8c2a10072 0xe342e14bb3897a))) (q (q (w 0x2ede23f887e976b 0x10d2397c0e50e5d 0x267a5dcc653096a 0x11fc463499f8356) (w 0x210e42184349777 0xce25dec5e30525 0x5f449e4bbf8302 0x2f0e2c488fa9783)) (q (w 0x26225e2c38706c5 0x19742f64bc7896a 0x17dc25e863e9793 0x2f362af83389797) (w 0x146c28e83971149 0x2f461e08352979f 0x16245644bd38a6e 0x2f5e15c85f097ab)))) (q (q (q (w 0x17b25ecc6650ffd 0x12c43194bdb8572 0x2f7e25e87f097bb 0x10aa5f0c34111f1) (w 0x180c5ee4be38bb6 0x1cc124898697bb 0x2f962588850930f 0x124a1dcc3b90a1d)) (q (w 0x17344494be78702 0x26da449ca5b0746 0x12244ac4a5b84de 0x2fae19d896a97d3) (w 0x24da5f6c4b30c5d 0x18dc28d85190966 0x1722259c9bd0bb2 0x27825f7c56307d2))) (q (q (w 0x229a4f0c401088e 0xe745a948a7823e 0x2f0e32b8bc296a7 0x282a5bfc2bd16fd) (w 0x295c4174a0b8c06 0x2b060a98ac0905f 0x2dfa1dac4c30769 0x19545054b7f84da)) (q (w 0xed61e783b49417 0x2fc61ca83990265 0x2fce240848706e5 0x2b8a5b3c4ab16cd) (w 0x18cc31b892f0bb6 0x2b8e07183050962 0x1e023b4c5510ed1 0x1bdc2eb4bf58202))))))) (q (q (q (q (q (q (w 0x64402881c097ef 0x2fee32c889a97f3 0x216a5fec18f0541 0x21425ffc605093e) (w 0x12ca600c3050cc2 0x12c418284b38aba 0x12ca600c6611802 0x19408544b38cc2)) (q (w 0x30161ca89369807 0xd04603c3fd086d 0x302e22e85089813 0x303616882d30539) (w 0x86410b88c50a55 0x303e1a08528918b 0x10cc1b183f30e69 0x30462e884128e6b))) (q (q (w 0x304e3ac80f10f1d 0x305603581a503b1 0x305e35b870b098d 0x104260cc2650541) (w 0x161a60dc48d121e 0x1a1c0614c1d843e 0x7c40b64c1f8ce6 0x2fc05b8a269843)) (q (w 0x70408581f1017a 0x14ea513c0650386 0x191c2f24c238b2e 0x309e2cb8652984b) (w 0x14224c8c9910a79 0x195444d43b98772 0x30ae24484f29853 0x30b61f484a90a15)))) (q (q (q (w 0x30be233846d09e5 0x30c610a821f0b61 0x16ac2d881f513f5 0x11b623686f09867) (w 0x18fa047c325011d 0x1902378c5fd0982 0x130c42a4805900a 0x97c3f44c358982)) (q (w 0xfac1f2837a8fd3 0x30e632c8a38986f 0x13d261dc5df0855 0x17aa61ec4f70702) (w 0xf3442a4c3f8cc2 0x310e3308bda9883 0x311633f86ad0335 0x2f9c623c6c50e09))) (q (q (w 0x14540d3853697cf 0x8240ff85c29893 0x2896512816a9897 0xd8a626c3db0b61) (w 0x14aa627c3cd067a 0x63c628c2a10ba6 0x654187889898a7 0x26ee2f089ba98ab)) (q (w 0x315e0ed802103a9 0x3166107820d026d 0x316e3598701091d 0x5c512446b88d6) (w 0x16aa62ec27d04fe 0x317e2bd863f074a 0xd041a18b9b0ded 0x2456158891498c3))))) (q (q (q (q (w 0x318e0d483510a71 0x319625d84b70de5 0x25da2c1c2190b05 0x227206cc0d90566) (w 0xac43974c678652 0x26a60c289a88e5f 0xd4a634c4bd0fbd 0x12c29a40418082)) (q (w 0x1bd43794c6b8a6e 0x9740c7829c98db 0x31c605f810a98df 0x23f2639c55710a9) (w 0x63c0e14c75831e 0x31e631e82a298ef 0x14ea63dc34106c5 0xcec21c4c7d8676))) (q (q (w 0xce2640c53d18ff 0x259428d4c83805a 0x32161fe85d692cb 0x142a643c63b0bad) (w 0xc5c21b4c89894a 0x323622683529917 0x323e35481f70d61 0x2672376c6810dd9)) (q (w 0xd244da499d8682 0x32460c7899c936b 0xa72649c69f0d69 0x71251fc18f147e) (w 0xecc3964c9580ca 0x32662bc8854992f 0xeb264dc5f70c35 0x12f427943ad831e)))) (q (q (q (w 0x21ca64fc3db193b 0x1141aa4ca1817e 0x2ec05a8abc9947 0x329e0158182994b) (w 0x2272654c48309e5 0x97c13e4cab816a 0x32be375834a995b 0x18fa51aca351465)) (q (w 0x141a658c4bf0afe 0x32ce25284d5088e 0x1c6a541c4851505 0x2dc0854cb58cfa) (w 0xdac1c284f8996f 0x1a640a74cb987a6 0x32f6032836a9977 0x19e265fc21b0385))) (q (q (w 0x1862660c6b5031a 0x27d2661c5f908ca 0x331627a84f70906 0x331e2fd82f10c35) (w 0x7cc42a4cc990aa 0x333602483529997 0x16c4667c1f50b55 0x1b14382849099a3)) (q (w 0x334e1a183688e0b 0x13e266ac3850e09 0xd44a34cd7890e 0xb6408c4cd9806e) (w 0x336e35886a885b3 0x316a66ec3810b65 0xe042d54cdf8aaa 0xd8a670c5550c32)))))) (q (q (q (q (q (w 0xc9c671c3a50752 0x336e66d819a99cb 0xce2673c3f51835 0x3841564ce98012) (w 0x33b60c282a299d7 0x14aa677c47f193d 0x1b1c17c4cf18b96 0x88c2d84cf38cfa)) (q (w 0x2c9e59386b499eb 0x14aa67bc1971369 0x187267cc21b0446 0x7ec2d94cfb8912) (w 0x33fe060867899fb 0x16c2680c0390385 0x30e2681c3af074a 0x6c0e24c3989b6))) (q (q (w 0x341e1d484369a0b 0x34263408349086d 0x268a234c4690bad 0x130c2198d0b8756) (w 0x343e1b884909a1b 0x1a0421b80511a01 0xc8c32f86509a03 0x2f0a688c58909b6)) (q (w 0x121453d4d138646 0x18d4507879a9a2b 0x29de3d0860314ee 0x1e5c3c08c390f41) (w 0x71410a819c9a2f 0x12a41bd4d198382 0xea435944a98932 0x2c1424886750e02)))) (q (q (q (w 0xfd42098415070a 0x104c27781089a37 0xe40e04d1d87ea 0x14602884371a3f) (w 0x348631a85f50c7d 0x186a5b3c66516cd 0x77c0ce4d238bf6 0x3464610816d0386)) (q (w 0x1a0461080509a4b 0x32f2028c6a51a02 0x2dc02883730702 0x10dc1d48277017a) (w 0x103c3f0846507ea 0x18042eb4d019806 0x1aa43518d248c03 0xd0c693c6770cfe))) (q (q (w 0x2dc21b80650682 0xfd413b8c03017a 0x34ae19483729a53 0x165c4944d2d8982) (w 0x61412d853d0522 0x1bdc51385150bae 0x11bc1a083430f32 0xb2c69684c70f42)) (q (w 0x4142f38d290532 0x10dc1d4833b0166 0x2dc02887110fc2 0x104413b8c03017a) (w 0x34aa513c3f51a02 0x2dc02884370752 0x104413b8c03017a 0x1f8425b83f51a02))))) (q (q (q (q (w 0x30840e14051944e 0xd740854a278382 0x30861fa8415086e 0xc52028c0510ec1) (w 0x1b4436682f503be 0x1b2a680c6770cfe 0x7cc67946cb83ca 0x34b605f87749a53)) (q (w 0x130c2fb8ce706e5 0x1446964d2f8982 0x196459440519842 0x1d243a9875b0eb2) (w 0x30e661c874a9a5b 0x23ee2cb832511f5 0x219a605c65f1815 0x3492433c0d50566))) (q (q (w 0x144c37b869b0d5e 0xcb419e889c9a63 0x1e7c4338780913b 0x29de1828a769a67) (w 0x341269ac2d50bad 0x34cc3a64d05802a 0x34de0d785389a67 0x712532c01114c9)) (q (w 0x16aa69cc011002e 0x289a69dc3a30756 0x8ec35a4d3d8d46 0x3506028874c9a7f) (w 0xc626a1c1f50389 0x646934319863e 0xd741a08d18863f 0x35161868a529a4f)))) (q (q (q (w 0x1fd612e81650fe9 0x190a699cd330ee9 0x16ba321c5ff05a2 0x351e11e81c3043e) (w 0x1aca6a4c58913c5 0xe142488701067a 0xcf41a08c6c8923 0x18546a6c5d71a97)) (q (w 0x18026a7c3850922 0x180619e8d4b0dde 0x3546120823d0d69 0x354e24684850de5) (w 0x1e5a11fc23f1a7d 0xbc46564d3f8956 0xd041ae831e995b 0x343e1b68d0e863f))) (q (q (w 0xd041b986af0339 0xb5437e419d867a 0x30346a881be85ab 0x355e0c381be9aab) (w 0x356606081691099 0x187a6adcd2b0821 0xb6c2eb4d5d870e 0x35862e786189abf)) (q (w 0x9fa416c82d0f3d 0x227413086011a6a 0x1e7a69ac3f51a96 0x1ef2526c775149a) (w 0x34d26b1c6590cae 0x14cc4f64d358686 0x14ce2ae885105de 0x27b619483431139))))))))) (q (q (q (q (q (q (q (q (w 0x347a6b2c3f5086e 0x104268fc437006e 0x19943cb4d679aca 0x35ae1c385b29ad3) (w 0x3376382838919b9 0x81a61ccc390eb5 0x119466e4027804e 0x35ac1b942079a06)) (q (w 0xe1c4fd4cdd93ea 0x1e8432c87969ad7 0x180c4a787809adb 0x1e026b8c7a11adf) (w 0x3c43a64d739472 0x35de02887811aeb 0x10da248c491086d 0xe1424884bd1a6a))) (q (q (w 0xfd42098415160a 0x14bc11185848923 0x318437c818f18de 0x9741b8846f0bae) (w 0x1bf21b8c72d07ea 0x14bc37b85d705b6 0x175a16dc25d1132 0x6e437b827d05aa)) (q (w 0xebc1b482db031e 0x97426383a9074a 0x234c13e42d58e22 0x14bc2bc8315181a) (w 0x144437c818f18de 0x11bc1b885d718c2 0x1b5433f8b9b05aa 0x97419380b9000a)))) (q (q (q (w 0x130c69542db87ea 0xb6e5cd82db0982 0xb565cd83f505a9 0x63c37ec63b17ed) (w 0xb5469ac2a1053e 0x2e6c16d841108ca 0x2ec46ac87e10922 0xb566bb83f504ba)) (q (w 0x31945f983290821 0x2e6c33c82d50976 0x35643f084910172 0x35dc1fa825d1762) (w 0xb6e681855885ab 0xfd4130889d086d 0x131c4cd852e8923 0x215437a870b0316))) (q (q (w 0xda244ec6f30d6e 0x35e637b852f0372 0xda40de81b90449 0x35e436c83b303c6) (w 0xe941d883af0986 0x18546a785d7113a 0xa0413f816505e2 0x104c24684890922)) (q (w 0xec61fa8415160a 0x70c11e823b07c1 0x15437d818906d2 0x341c35b88550686) (w 0x8ee68f816504be 0x9fc1f0cd4f086d 0x123424483b10476 0xfd420a8b050826))))) (q (q (q (q (w 0x1aa469384368477 0xfd413c8d1f0cee 0x354a1d8c0b90182 0xfd468f86791a0e) (w 0xec420880b90182 0xec611d83f504f2 0x27b4630846f0bad 0x12461fa80b9086e)) (q (w 0x185628a85890a6d 0xec611d83b10921 0xfd4248cd07182d 0x1f841d882d48df7) (w 0x2e6c68383728763 0x1541b3489d87ea 0x123444e8d278686 0x8ec1d8841108ca))) (q (q (w 0x8ee1fa82d50fc2 0x2c1413f848907c1 0xfd412e8413082a 0x103c6718d528763) (w 0x2ec41d880b90cf2 0xf866ac83f504ba 0x34540c7827b1aa9 0x11bc1b885d70dee)) (q (w 0x356405c86790cfe 0x2ec41d88b9b1a5e 0x1ae21b8c3f504ba 0x9ec178823f1aae) (w 0x13e45d7861f029a 0xdcc263837f070e 0x187a11fc71104ba 0x9f40b281bd05b6)))) (q (q (q (w 0x6fa0dec36d04ba 0x1ae40c38899042e 0x17ec0de827b05e6 0xda44d086f70bae) (w 0x8fc1d483a5075e 0x1a4c1f0841106e2 0x19fc33c871f1a5e 0xec405c8b9b0ce6)) (q (w 0x356416a87e100a2 0x8ec1fa825d1762 0x273c1ae8d24837b 0x7e40e2423b886e) (w 0xb5637186a2847f 0x8ea16dc343086d 0x10da11dc6a30d5a 0x8ea18fc3f5063e))) (q (q (w 0x6419482db0dde 0x176428c423b87ea 0x1e1c332878a86e3 0x6f40288d328763) (w 0x22a42cb8bfa87c3 0x18cc3ff87c50d5b 0x1ffc3de489d8c06 0x22763018d63113a)) (q (w 0x1f3c28a855d0a31 0x1e6244ec89d0f92 0x1e5c3d0884b0d5a 0x305c1d483af1342) (w 0x321c4fe46ad896a 0xcb4340484b84ca 0x321e1fa86f91096 0x1a0400d80150381)))))) (q (q (q (q (q (w 0x63c6434d259832 0x1bbc1b98c879a4a 0x1ab426183f505b6 0xe1423f8b050eea) (w 0x1e7c1fa8413082a 0x1dec30a877c8d5b 0x441b5477b8efe 0x10dc01b8a268eff)) (q (w 0x34ce34e8677031a 0x19426a7c56b0305 0x14b42b985d3112e 0xdea44bc18f1342) (w 0x129c3cc8bfb0b2a 0x1dec44e87a10f2e 0x354411f85ae8ef7 0x61c60e86b50ef6))) (q (q (w 0x175c5138263030a 0x19e433986f70d36 0xd0c1ac835d0d02 0x1c8c263846308de) (w 0x12d41fa8d330e16 0xc2c4f9423f864e 0x6425a823f13fa 0xfd44e787a11ada)) (q (w 0xdea11fc3f5086e 0x8fa2d7c497094e 0x1bba11fc3f51a0e 0x27b442586f90652) (w 0x8fc26184c107ea 0x1dfc699477b8d5a 0x1c2c4f9830b13fa 0x12d460b84c70702)))) (q (q (q (w 0x104423287a11ada 0xf843f086ad047e 0x6d40de861107ea 0x6f4356823f19c6) (w 0x6d430883e10fc2 0x307c1c0877e847f 0x130c2608d270e0a 0x1ab41fa8411047e)) (q (w 0x1f840de861107c2 0x7f23bfc1b500a2 0xbdc1b581bb0372 0xe241c086cf0766) (w 0x34d40c3830d0716 0x29460c89fd0e0a 0x13040de86ad0efe 0xf84208823f0986))) (q (q (w 0x6d43f083f50c22 0x6e43bd84368373 0x18440de83e107ea 0x307a0dcc1b50fc2) (w 0x30644da81fd94ca 0x1f8435681b9031e 0x18441f08051037a 0x8642c341b9836a)) (q (w 0x359211fc5ab0b66 0xbde3f081b9096e 0x18021c5ca490bad 0x10dc1948d4b1abe) (w 0xfd417b80a513fa 0x12dc25e861107c2 0xbde0da87e10372 0x180660c8a650185))))) (q (q (q (q (w 0x63c60e8a770ee9 0x1cac34386010d5b 0x13b424386ef0d66 0xfd417b841108fe) (w 0x18441f08051037a 0x6e425b84bd0976 0x349217bc1b50fc2 0xb6c5f9872b0d5a)) (q (w 0x11fc27684870dde 0xfd417b8413082a 0x12ec30883e1037a 0x1f840dc84b7097a) (w 0xe2c4fe41b9836a 0x34943408187014a 0x1bd416d86d90032 0x12f425d837318ca))) (q (q (w 0x1f841fa8329096e 0x12dc25d81bd0476 0x5b217bc1b50fc2 0x2dc43cf438b83f2) (w 0xbde0dc83f505ee 0x144c2eb82d304cd 0x34541c5869b0d42 0xf8411d846f1986)) (q (w 0x341c68f80030032 0xfd40da87e1037a 0x175c1ae8d3084cf 0xfd418f80a5086e) (w 0x11bc00c81b5037a 0x6d40de87e10476 0xfd43f08d0704ce 0x1a1c68386b28477)))) (q (q (q (w 0x600180010186 0xea46a58b09182d 0x30e60f8437014a 0x34643548d070d6d) (w 0x40618011002e 0x161c11e85b28003 0x123400040c38b56 0xf8411d841108ca)) (q (w 0x1f8402881bd07ea 0xb6a000c2f7036a 0xb4430e423b87ea 0x175c37b86d9062a) (w 0x2e4a133cc1708de 0x130443f88cf03f6 0x30644fe818704ce 0xea411d8c1f014a))) (q (q (w 0x6f43f083f5086e 0x417b81b500a2 0x6e43cf8019081e 0x12343cf40a58652) (w 0x160a133c465182e 0x34e461a86410482 0x175c60f82630536 0x6340c3872b1096)) (q (w 0x1a2c30086ef0dea 0x34bc2fb848d1aa6 0x119402881bd07ea 0x99c3cf81b50fc2) (w 0x104417b81b90fc2 0x61fa8001014a 0xea41d280a506c5 0x2882000c7e10002))))))) (q (q (q (q (q (q (w 0x6d46bb40a58bf6 0x6f402881fc84cf 0x63c60c89b5036a 0x1242000c2670002) (w 0x104c244848d160a 0x1f840dc879f0002 0x1bbc643405187ea 0xb6c02884c31a5e)) (q (w 0x104c20a8b05091a 0x1f841fa879f04ce 0x2792000c0010372 0x305a028c21f0436) (w 0x2bdc3a641b99726 0x2ec20fec775037b 0xe94509426784ba 0x99c5cd429b982e))) (q (q (w 0xa4c4dd861e85ef 0x13c1b4431f85de 0x5cc2b08520809f 0xe2e5d7885486bb) (w 0xa5218fc31f052d 0x14842f085531556 0x2cc20883270a3a 0x43b081770f3e)) (q (w 0xf8640a83f503fa 0xc7e4128177063d 0x1e041338b9b1a55 0xc7c3ba83f501e2) (w 0x160e3b080b3064e 0x2dc2300c0f10f01 0xfd425d84b70b06 0x1e622c1c79f0002)))) (q (q (q (w 0xfd44f5868b939e 0xd743cb865f096a 0x1d841fa8411064e 0xf842c1879b0002) (w 0x15e429746a18f42 0x1ab663086f9032a 0x175c23786130535 0x317417886b50d5a)) (q (w 0x99c5d786790cfe 0xca4078878104ba 0xc7c3ba80b90032 0x1a841fa8411064e) (w 0x43b0879f0166 0xa6e40a83e10b06 0x359a18fc3051629 0x1d3425b8815016e))) (q (q (w 0x21dc3cb43e187ea 0xfd40fe83e11ada 0x7f614d87a10c06 0x74a1f0c3250b21) (w 0xc945dc822b147a 0x1c40ba82971152 0x180c07480ef001a 0x2e6c6ad446f8f42)) (q (w 0x3c43c082670b07 0xfd4059846f0eea 0x11be40a80010ec2 0x20fc13385830825) (w 0x12ec25b846f10a6 0x41414d800107ea 0xe44317446f83fa 0x2e7c5ac893106f6))))) (q (q (q (q (w 0x20cc4608603064a 0x12d469f883b0a16 0x15ac42445838f2e 0x7f42c187a08b23) (w 0x7f6237829b1ada 0x177413588570ca5 0x1dcc05f874a8537 0xbde1fa82f688df)) (q (w 0x35022c1c0770061 0x66a159c2b30562 0x2fc3bc46a18a4a 0x24a43ee46ad8ea6) (w 0x3e40cf86cf801a 0x9a419182af01fa 0x22a419289f2833f 0x1d5c05f877c8db3))) (q (q (w 0x1dce1928c268e57 0x19423bdc07f0019 0x2304419477f8ae6 0x43466c8a4e904b) (w 0x11943c0874d017a 0x12ec24384ef0912 0x2c5c3b0483383fa 0x1e7c059883b860a)) (q (w 0x7f424480011066 0x20fe68e874c9067 0x51c11480430039 0x48c03b8325011e) (w 0x5d43ee80311252 0x3a4077800d00e2 0x1dbc15e80d502a2 0x10e06a883a803b)))) (q (q (q (w 0x1054193883f003a 0x12d400083f51066 0x245200ec1fd0912 0x67c6a0408f82ee) (w 0x219c60941238566 0x7414c8123020a 0x19d200ec1fd0912 0x119437d41238752)) (q (w 0x67e3cf81fd091a 0x2f405b8d090b0d 0x81c20a87130432 0xe1438687110b56) (w 0xea438284c70702 0x18d46b186750aa6 0xfd4182885b1a5a 0x740fe846508fe))) (q (q (w 0x740cf86030c22 0x1234021879e833f 0x7f42328001182e 0x76091819f003a) (w 0x2b12021c17716a9 0x743ba41238636 0x23041248098803b 0x1dc09781370282)) (q (w 0x81e0448098833f 0x1e5a114c6591049 0x7b237dc1fd0912 0x1d2a382c24b04a2) (w 0x11be13b846f1a3a 0x19e44fe82d9014d 0xbdc14084150036 0x1a441fa826704ba)))))) (q (q (q (q (q (w 0x1d5c2b98c3285b3 0xc8c30186570ca6 0x2fc17bc7591472 0xb6423784ed096a) (w 0x121c63284bb17e6 0x1a4600e81fd08ca 0x12ec25a8d1d05ed 0x2fcc16c846f0d22)) (q (w 0x12ec276848718ca 0xbde00e81fd08ca 0xbdc3a986ad1841 0xbde37d801d04ee) (w 0x1ec237c11d03d9 0x13b646081370262 0x121c37982d90f01 0x7f423284bb17e6))) (q (q (w 0x1a4617b80f1003a 0x1a4417b80f10f0d 0x1c445cd841485ef 0x119460b84c7070a) (w 0x1c2416c87028d5b 0x99c23286ad1a1e 0x1a4417b82d987ea 0xbde00e81fd0df6)) (q (w 0xa0c348c1630a41 0x1e6c2d585530c2e 0x119460b83af074a 0xc9c0aa8c0b09d6) (w 0x10343a680bf082a 0x12d42f383f5085e 0x123417b801d08fe 0x2fc68d46ad83fa)))) (q (q (q (w 0x1bee17b84eb003a 0x1ab437d8c390eb1 0x1c543cc46ad85ee 0x1c0e19d83410df7) (w 0x1d82356c6010d59 0x119424847098002 0x7f424683f509d6 0x1a842eb449185ee)) (q (w 0x7f424882d88d43 0x7435682f709d6 0x7f606a8b80803b 0x1e0200ec01d0f41) (w 0x1f82159c7750566 0x52c39d401d803a 0x1384274837a85b3 0x1246102863685ef))) (q (q (w 0x237a356c0bf0e99 0x10ca386c4d7099a 0x354c20847038e06 0x1c4e2bc85b08e23) (w 0x1dbe46089b903d9 0x27f43eec21b0335 0xcb41b348259832 0x20ee2428d4c9067)) (q (w 0x1b3a41fcbb30039 0x1e6401989b301f2 0x2f41348d090d02 0x1d343c08d2f016e) (w 0x1b3e00e870907ea 0x2f43408b431761 0x1b3c697874d016e 0x7438483f50166))))) (q (q (q (q (w 0x212e07e800c8d9f 0x1b3c42bcc210e99 0x216e054800c8d9f 0x1a02367c6cf0ee9) (w 0x10dc05b80bd0686 0xfd442388679842 0x227600e8d2f0002 0x34bc44e88670e91)) (q (w 0x1b3e00e83f50d9e 0xc7e059831f0f3d 0x215a3a4c0fd1161 0x1dd43678709063e) (w 0x20c1f280a0863f 0x1a8242bc16f039e 0xa7c150863b061e 0xa5440b88568c77))) (q (q (w 0xdec046863b04b6 0x19dc1b986a906fa 0x23600680330d02 0x46c04680070205) (w 0x55409b8131023e 0x2dc05e83051a7e 0x30843cb879f0166 0xfd421788470cea)) (q (w 0x7426184c10002 0xc7c15987750532 0x1f8441f87090d9e 0xace37c80a4811b) (w 0xaca0fec1fd0f01 0x1e6c2ab8c35139e 0x2e3426184c10dde 0x3403889cf0f32)))) (q (q (q (w 0x24a410980ef01d2 0xfd458b82ef0c36 0x740fe85f719ce 0xc1448c41fd81aa) (w 0x3540fe879f01de 0x23400088530e12 0x11fc428408d8eea 0x23604687e083fb)) (q (w 0x319a159c00f0d01 0x2f4340431f865a 0x24a414a46a1816e 0x1c262be86408d9f) (w 0x20ea40bc38106d5 0x105241dc3f50bee 0x180404683f50d5a 0x20fe0fc827c8d5b))) (q (q (w 0x1994423c3e30a15 0x219e332879e90af 0x12f426184c119a9 0x98441d489d803a) (w 0x339c260843713da 0x16b241dc3f50bee 0x20ec35648b18afa 0x18040de801d011a)) (q (w 0x1ab20dec3f5011a 0x35920dec1bd113a 0x205405c86ad0982 0x6f6046801d037a) (w 0x6f60de83f50e05 0xdc63ff855d06e1 0x1e02356c6b11199 0x6f60008761037a)))))))) (q (q (q (q (q (q (q (w 0x1bf2381c1f702d5 0xd0431d829f0d5e 0xd8a31dc25d07ea 0x18ec21b46af8702) (w 0x6f41fa82670002 0x63f0801d011a 0x14da00ecbd30a71 0x2d4c018408d9332)) (q (w 0x644f841bd8a42 0x7ec50c463b8022 0x273a41dc2230dfb 0x43ce489d87ea) (w 0x245603f812c919b 0x104a48cc04103b5 0x5cc49e49b58912 0x26ee2c685369373))) (q (q (w 0x215a4f5c4d906f5 0xe0c1b149ed89b2 0x28862b581ec9427 0x2e244e3893d03d9) (w 0x7640ee82271152 0x1b6636c82969493 0x32527c5971591 0x146a53bc07100d6)) (q (w 0x249428d488b9116 0x35449482969557 0x7740ec8227158b 0x2c260bb8b7f14ee) (w 0x7258ac67918c9 0x2d0e0d181d900d6 0x292653b81771491 0xdca458ca2d1161)))) (q (q (q (w 0x249c28d4a778d42 0x145402185ed0b7a 0xb449245bd82ee 0x303a492c51d0a36) (w 0xfd434549278aea 0x116c331840d0b7a 0x10bc20685f110d2 0x7522decb09119a)) (q (w 0x2b9c4548a3d0456 0x7b2584c9cb052e 0xa4414b826b02de 0x15546394b599252) (w 0x2e262b98a0e96e3 0x17ca2dec5bd0ee9 0x166c3294b8d88b2 0x16f415f879c8b37))) (q (q (w 0x19742f545bd8002 0x2ee619c88a2973f 0x27ba2dec5bd0ee9 0xf2c4554a939526) (w 0x29265bf8a489157 0x2cf25bfc59517f5 0x9ac0f64bd38a2a 0xaf615e8a4897f7)) (q (w 0x2f52524c06106d1 0x246c4dd4c0b8a2a 0x17643038c1383da 0x30d6029810a984f) (w 0xd4a61cc5730a75 0x69c00e4c618b2a 0x26b2639c51518cf 0x6c43949ad8586))))) (q (q (q (q (w 0x15d41a0898290e7 0x3356024800c990f 0x7640d9c2270365 0x102c5834d0783ba) (w 0x3a4444800c9a1f 0x222622c815901de 0x1e5a5e7c515179d 0x6d440f88cd1112)) (q (w 0x1c073481f8002 0x1e62073c0a90206 0x10bc07e8c8718e6 0x146c5a981369113) (w 0x247c27f82ef02c6 0x1e642f885150fd6 0x22240738781113a 0x9dc217840d02aa))) (q (q (w 0x199c3cd865d0f42 0x2152073c5bd0e9a 0x233227fc48d090a 0x72073c81f01ce) (w 0x207e150818513be 0x10bc44e87990a2a 0xae43c085bd04ba 0x39e3cb80e7119a)) (q (w 0x1a6c0b5801b0829 0x86c50f48898cfa 0x2044639c2a113bf 0x32d665a85589a37) (w 0x39c68ecbb30f41 0x30ae1ed8c2a9a3f 0x1c40bc8bcf1a0d 0x3c407780e9001a)))) (q (q (q (w 0x1d3400081b51082 0x2bdc4668d1f0cb6 0x16f41fa879f0912 0xfa419c40e781ce) (w 0x341e17787ea979f 0x4ba68fc0fd18cd 0xc9c6504d258416 0x23340738bda9943)) (q (w 0x21045c6874c9a57 0x233407381b50002 0x2cfe26d8b3e971b 0x2222696c11f025d) (w 0x247c40882a10436 0x9743f582f105e6 0x6d41fa8d2b0f02 0x1e7c2de8b8d017e))) (q (q (w 0x442085ec9113 0x2bdc46680e7036a 0x16f41fa87970912 0x3192073c79f1112) (w 0x58c45e48898d56 0xcec61c4af784ba 0xbe418786ca971b 0x8a625582288d97)) (q (w 0x2daa61cc2ef026d 0x2dae17f88c10e0a 0x2dac548870516d1 0x7dc67947058aba) (w 0x23325b4c2d11523 0x20aa5b5c0e71046 0x39c30888cd097a 0x17ba073c7e116d6)))))) (q (q (q (q (q (w 0x230431948cd8572 0x34ae185881096d7 0x2104073c0e70bd9 0x2332697c5e7036a) (w 0x34ac32748cd88b6 0x34c630187e1096a 0xce2647cc8f0335 0x2d5445d801d000e)) (q (w 0x247c1508163030a 0x22743cc8515003b 0x974697842f081a 0x16f407382b90f02) (w 0x16f60b487f481cf 0x142a3fac3d306d5 0x7f2697c3bf076e 0x44c3a641fd85de))) (q (q (w 0x34ce1ee89cc8227 0x180c32683c513e5 0x193c17385e48c9b 0xdec0f6847308ea) (w 0x212450586330ad6 0x2aa2239c8c10c06 0x2f46077884997a2 0x350657a8515085e)) (q (w 0x167c1a982311319 0x1e640788d409a9b 0x20ac41184bd0fae 0x44c308874d07ea) (w 0x129c49b411381ce 0x15745cb8aed0a36 0x35564c487989a83 0x19326abc2131181)))) (q (q (q (w 0x26f443888c10642 0x180c308879b105a 0x16542cb84728643 0x31c2239c51515ea) (w 0x44c3b0864d80ca 0x2a0429b482d81ce 0x1941d687990b32 0xad43c0856906f6)) (q (w 0x58c104829103da 0x18dc2ec85dd0c0e 0x1e5c69f8877125e 0x30043cd80e70ec2) (w 0x44c5ff83050166 0x300c5d9882d0eea 0x39e07387610226 0xc94454859113dd))) (q (q (w 0x12d43f0411393e6 0x1e8441687750226 0x2ecc41540e781ce 0x39e07388230c22) (w 0x2bd45cb858b10e1 0x153c2a4879b0f32 0x179c2f682c31082 0x44e13b874d01ce)) (q (w 0x1e6c073854f0ec1 0x1b412c45918cc2 0x7745a183bb078e 0x206407781791a9a) (w 0xb0c31c842f0222 0x14544dc8af50a2a 0x19842c882c30be2 0x4462a0879880db))))) (q (q (q (q (w 0x44c330879b00da 0x2c22036c74d01ce 0x1e640bb8515124a 0x1e6c2a785410ec2) (w 0x1e62089cc010582 0x153c2a4879b1816 0x20ac3d085ed1082 0x1d34089877500da)) (q (w 0x39c2f38611081a 0x1dd4698878080db 0x10bc2068869119a 0xb12089c10509d6) (w 0x150c3cd8c010642 0x11cc3cc81130ec2 0x2ecc41587a10bda 0x39c308806d020a))) (q (q (w 0x1e6c6008d4080db 0x44e28a81b50a9e 0x1454217840d0039 0x2f6c3ba878104ba) (w 0x1034089876110d2 0x17ac3cb84590e9a 0x76073806d1046 0x2fc3f581fd1029)) (q (w 0x21a45ed87750f02 0x15242a087610f36 0x11643a6801d0f32 0x1b441185eb0f2e) (w 0x30043ba401d81ce 0x14646a7851c80db 0x44e2cb853681cf 0x14e20fec17717a5)))) (q (q (q (w 0x1c0c3f5408d811a 0x162c1bd4259923e 0x7b448d81128643 0x11ce2a287988227) (w 0x7b448d85990a6d 0x1646302860706f6 0x1e74381c5510001 0x92c2e147e1803a)) (q (w 0xe34542858d102b 0x14640bc8339072a 0x1e6428a89b9167a 0x15743f087610a8a) (w 0x743ce8001081a 0x20b62a5879a8fc3 0x743ce80010fc2 0x127e24f8632803b))) (q (q (w 0xd4a2b2c56503d9 0x176453e47e181fa 0x11f243bc635150a 0x296c0f641218242) (w 0x146c0ff85c8919b 0x6145c641ff92ca 0xc7618e8834937b 0x2e8a107c20f0259)) (q (w 0x12d451c48358b2e 0x28863038a2093e7 0x18d42b583191199 0x296e2b48bec919b) (w 0x265a540c5bd04f9 0x1c42449978616 0x18cc51086369613 0xce40734a219182))))))) (q (q (q (q (q (q (w 0x15ac248893c9687 0x2e8e102851e8923 0x3132587c4b5161d 0x5fc49e4bdb8a9e) (w 0x2ffe2b98c4c97db 0x267a698c4ab1441 0x15dc64c4d418b2e 0x35360b2827c9933)) (q (w 0x11ee058847b0815 0x1cba6a7c0550385 0x9a406c472f84d2 0x305615b8c1481b3) (w 0x32ca5f7c66517dd 0x14fc4e94cb382aa 0x31de2a38c7693a7 0x2092462c1951189))) (q (q (w 0xc3453848258006 0x16462ec85909ab7 0x34020cec3430339 0xc1442c4d0185a2) (w 0xa5c2588ae490b3 0x2332572c30501c6 0x54c0cf48cd9182 0x357e1db8534833f)) (q (w 0x358e2a785490f89 0x18cc31b86070ac9 0xf0466645659182 0x359e62487151acb) (w 0x161a6bbc1fb0b59 0x5a41404c97992e 0x13a4192859a9af3 0x14542ca8ac88b37)))) (q (q (q (w 0x1c5e52d87169af7 0x35f63b385470f75 0xce2570c55115c1 0x24345744d7f871a) (w 0x12f421a490d8a2a 0x18540e387209b03 0x71e2ae8ae90cae 0x19942ae84ab1715)) (q (w 0x360e2a287ba8e43 0x280e4548a0303d9 0x1df26c2c54b0f15 0x984140477d8a96) (w 0x36263318b949b0f 0x362e2ae890d16e9 0x267c2cc87e10a71 0x1f8628a8d310356))) (q (q (w 0x10ac3b785e31365 0x36363a4833701c2 0x259a5ffc54f17fd 0xac2164967819e) (w 0x1eba6c7c3371296 0x204a689c7a91a26 0x1e4a38cc6030e32 0x224c27b4d91803a)) (q (w 0x364e0b48d189127 0x365603b80e1026d 0x47c0a08c370135 0x1d826cbc12f0283) (w 0xcc428f4d999806 0x7c42d94d9b8ad2 0x36643a64d9d83f2 0x67e070819e9b33))))) (q (q (q (q (w 0x252a6cfc9b90225 0x14ea6d0c51502f2 0x173431f857318fe 0x67a63fc4bd1b02) (w 0x3f407c800d1586 0x320cfc73b0962 0x2b0e07e80f91b42 0x20d26c0c01d0f26)) (q (w 0x128c32c82290e32 0x20d66c08d988453 0x50603b81550281 0x13041fd85fd08e1) (w 0x20d641a878088e3 0x31fa6c0c42f1acd 0x97c13f4d99834e 0x14f42f082ae9b47))) (q (q (w 0x1f9c19d85730616 0xabe21a84391086 0x20142b98c7d1915 0x14c647480599da) (w 0x42c46d82d10436 0x974426829f0542 0x6d42918775191f 0xff46224ced906a)) (q (w 0x2e0c4de88429b4b 0x29a464749bd91fe 0x1d72534c25d109a 0x33b40858a691806) (w 0x25523aec8350a46 0xc3c6d24835819e 0x25564048b83086a 0x1d324dec4bd1379)))) (q (q (q (w 0x30c4112475d8eba 0xc3c10e88dd0afa 0xf6c17c86c70cfa 0x29a625e86430a96) (w 0xa84676c0390871 0x2dae2588b6a9b4b 0xedc1bd4da791f6 0x246c19885391b53)) (q (w 0x176c30386050856 0x2b0c3c64dab8a2a 0x36be2a585aa9b5b 0x14da6d8cd670f15) (w 0x36b46d88daf0ae6 0x18bc2a982ff1236 0x142c1e58dab0c66 0xbfe25185150922))) (q (q (w 0x14e429b83c106f5 0x1814215891b0662 0x36ae28a85db0c0e 0x1c8417fc15505fd) (w 0x12d43ae80b3085e 0x36b456187869b5b 0x17d45458c809587 0x15cc4224a8b8bb2)) (q (w 0x211638a8c490676 0xbfc6d58a5b100d 0x2cc25185150922 0xbfe390842f0eba) (w 0x2b0c17f88450f0d 0x1d7c4d98d3085ff 0x142c1e58cbd0923 0x1774215832702aa)))))) (q (q (q (q (q (w 0x1ad2403c4a30bb6 0x5942eb85ff1aae 0x1aa437c8d1904f2 0xd0c33b867f0cf2) (w 0xfcc248892300ca 0x2d405d85230bc6 0x1f843af449195c2 0x12442158327197a)) (q (w 0x2b844038633085e 0x55428583cb0166 0x3632248c4a3096a 0x1e34698815503ce) (w 0x1d746c584a30922 0xaba248c4a3059a 0xabe3af88c10356 0x10ac3afc3f30869))) (q (q (w 0xf2c0598cbd064e 0x128c0aa82af0a16 0x2cc403863315c2 0xdea157cae10946) (w 0x296c1bd47e18662 0x133c3f0842b0bb6 0x2cc15784a309b2 0x128c0aa8d8c855f)) (q (w 0xabc3c68d3103ce 0xabc2518d8a855f 0x1e5c3ae82cd0922 0xabe00e879305fe) (w 0xbfe1578d990f01 0x176c2f189b31199 0x10bc22f84b110ba 0x1e0427580b30923)))) (q (q (q (w 0xabc3ae82ff059a 0x29ba157c01d0f26 0x10e442187290756 0x201e6c0878085ff) (w 0x212a422c0530219 0x1dbc09b883500fe 0x21e4215407f9182 0x26cc2f1827101fa)) (q (w 0x12ac059815500fe 0xb343ae86390cde 0x1e4c40382af0f02 0x177c68f407f803a) (w 0x1e94217845f10ba 0x12443d24807803a 0xec440382cd003a 0x2cc03f85a30cca))) (q (q (w 0x217203fc2af0eba 0x2cc217845f0ebe 0x1fc3c984bd09d6 0x25ea03fc75d003a) (w 0x1942a789f108be 0xb361bf8366855f 0x2a2a03fc07f0ee9 0x88c3f344918356)) (q (w 0x1d7e17f8843086a 0x10ac193854b06cd 0x33645d8803907e6 0x1e4c3cd8c450962) (w 0x7440882a1061e 0x41c4ad480784ba 0x16f433c8d51038a 0xc343cd818d0a9a))))) (q (q (q (q (w 0x2cc40388110542 0x1e7405a80bb04ba 0x1c843cb48078a46 0x362c3cb4721937a) (w 0x12f417f48cd8962 0xc3c3c98721119a 0x168c291801d1022 0x1d743ba80bb100e)) (q (w 0x5945d6407f80fe 0x2e0c67689548e43 0x23366c48796900f 0x2c44421495580fe) (w 0x1e4c4aa807f097a 0x127c1bd407f803a 0x25562a78cbc893f 0x1e043cb82290f41))) (q (q (w 0x974390422980fe 0x19644cb88108e43 0x1fc3cb87a10c06 0x12ac59f42298452) (w 0x1ebc3d2845d0cb2 0x1fc00e842f0452 0x25ee3018da68453 0x23b43918b8f047d)) (q (w 0x41c33b8681086a 0xc9c4f88c4f05b6 0x117c42e842d07e6 0x2cc217854b07b6) (w 0x12c427580b50176 0x8a4291879d0f36 0x743c9875d00fe 0x8fe03f87a08453)))) (q (q (q (w 0x8a411f865712f5 0x202468987828ebb 0x2f0c58c830b096a 0x1d743d786030cae) (w 0x1fc00e82290b46 0x16542748c288453 0x8fc32a897a8ebb 0x282c24f423f8452)) (q (w 0x180c47d875d1182 0x7411f87af0caa 0x1dd403fc22900fe 0xa4011809a8453) (w 0x13e1ef804e847f 0x130424fc3fb0869 0x23ee114874c8ebb 0x31633986870189))) (q (q (w 0x1a1e062801704f9 0x13b24cbc3fd0869 0x265c0624a0b82a6 0xc3c0c3889894df) (w 0x1e6c36d873a9517 0x3406d8b2a9587 0x23ec22a80e901de 0x34d410d83b281df)) (q (w 0xff460c89fd132e 0x236c0fb825d0b7a 0x2c4612e8a0d109a 0x2c44595c30d053d) (w 0x2cac2de4b1184ba 0x1e5a595c25d141a 0xfa41bd40ef81de 0x29e61d98a78971f)))))))))) (q (q (q (q (q (w 0x1a1e12e868711b5 0x12b417b83e116d5 0x157448643e18c06 0x2dae2e88432921b) (w 0x14625d6c4030bc9 0x18143f04bb18842 0xdc638287ff06e2 0x162c21088010fc1)) (q (w 0x30fc2ae8af515da 0x200645685388e0b 0x14ca5e1c59715e9 0x10aa614c42b0166) (w 0x2c62640c51f194e 0x128c1b84ca7899a 0x11542018b4686e3 0x63c1a08946968f))) (q (q (w 0x11540af83b8928f 0x6b41a7853c99b3 0xc2c3bf4ced8b32 0x2d123bfcc8b1306) (w 0x2bcc4288b970bb2 0x2bf2579c55d0ffe 0x4443cd4b4587e6 0x2e5e059810a8223)) (q (w 0x10e25bfc4d716fd 0x1ae2689c77f096a 0x34a469c4d19861a 0x2a2c3218997018a) (w 0x190e12e8a0d097a 0x12c42d18611105d 0x265c1868a809a53 0x1e62540c25d141a)))) (q (q (q (w 0x214413b890d0fe2 0x1dd2694cd29097a 0x34a66948d3195c6 0x9f45068a530b79) (w 0x294e12e89971502 0x7b2540c4b11a51 0x55c0508201049a 0x18c3a987410116)) (q (w 0xd9c1e5804d00ca 0xc9c3f0834106c6 0x24343dd8d7d1852 0x176c540876704ee) (w 0x55e3ff86050c0e 0x2a040ab8ae30ef1 0x29fa0abcbe50962 0x1e62100c78105ee))) (q (q (w 0xc143ba474192f6 0x80463a87408ef3 0x204c2b487190c06 0x1d8425887a10ef2) (w 0x10d2100c7a117ba 0x1e6438cc9890b9a 0x294c300827711f6 0x1d843cd82ef097a)) (q (w 0x1d063bc81570402 0x153452986431621 0x12443c08d31097a 0x181c4c481ed0f32) (w 0x18dc319856b0bea 0x41425e801d0c22 0x17d46aa449199de 0x12c4571863311f6))))) (q (q (q (q (w 0x1d843cd84bd0922 0x55e0ab82010e82 0x1e5a100c0dd0855 0x15d4629415782ae) (w 0x124e62384928923 0x1e6202cc059127d 0x934542464391f6 0x1e6457485c31896)) (q (w 0x15cc1ee87d70e76 0x745f383fb0de2 0x13d423f88930aba 0x295c25e84f70796) (w 0x13ac0ab86110b46 0xd8c02e832e849b 0x27ea3a0c3db11ee 0xd04061858703be))) (q (q (w 0x1adc36e87230e82 0x161e1ed8c330d66 0x1d0630888e314ad 0x179c3a086390cdd) (w 0x9362758157049a 0x12ec25b858714ad 0x74308824d097a 0x9363b084eb02ae)) (q (w 0x1c8c33b8c191ae1 0x1740dd83410186 0xdb465c83631a4e 0x15cc2d98385096a) (w 0xf6427c83890b56 0x184461e84bd14ae 0x1d842758157049a 0x1c92126c7610aa2)))) (q (q (w 0x27c4061805d0e52 0x10ac2c383270712 0xd0419e83f307f6 0xf6c279847f0e6a) (w 0xc9c2a9869087b3 0x27342d981c50d23 0x30a394c24300c6 0x16cc39181bb0a5a)) (w 0x17402a83870cee 0xff421888f706c6 0x6ee25d84bd0ba2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,220453289377796),(14,16979255381),(19,98967322140813),(32,117661570228361),(33,127006747828393),(35,127008761233543),(39,508963937195270151),(40,69827377356839),(44,238713322386694149),(47,4169432557562009690129),(54,139104932995124),(58,1121523314164293729),(63,76473081297118850762317849),(70,9372026980363782176934),(71,103366375415977),(72,100067639189659),(82,563003834994483255),(85,963870386218532998),(87,968391031027835033),(97,7423673909982550660257605707481129),(98,3099161102320341663748),(99,3099287203109908037636),(101,117108257235078),(108,100617461899397),(115,9335070422577039343748),(119,9335092949921024442455),(122,12282175620),(136,16108011625),(137,9408879933363091505321),(144,9224371956933029675195),(145,77075810226508335091646633),(160,1013395138041413765),(171,77380587516760990008942679),(189,101167217877125),(206,27204041017110589860069415),(207,1139527815995400208),(217,1035927981732978822),(220,237713202851774116047855476780),(221,2292169806060766515890783397716009),(222,76171181955672715442585733),(227,1148557009375518889),(228,4612122915425703338009),(241,174830805049398),(242,220455974060076),(254,1139543212379513001),(255,77380144848953566018568360),(256,8117526774614708363417),(259,6494042131851214160008),(263,8744603462786767601812),(270,30239925592079),(276,9335092931777203462169),(285,5839167495),(287,7674732831760427630725),(294,76472417160271959931150368),(299,1080961229026295973),(300,88254721026087579625398276),(307,391858251249393671),(333,77077913330979720920457388),(342,990910679572709509),(343,337597330832112948921198924468339047997465),(345,224859053506566),(350,139100369002649),(358,468418896635412488),(362,2662693),(364,79171347030041),(365,5839142919),(369,1135011022027194523),(372,38387453479846891496267846),(373,124258908332187),(379,17114587340),(383,38387527302855832113627140),(393,1148540514956067020),(395,5570543671),(396,12819292332),(397,140200551833772),(398,17114325164),(399,3320796782121629925382),(400,1085498917339742412),(430,132504305901737),(440,9445872508951267549353),(441,224306412503116),(453,2535529008627396288674104045092910),(470,4685981958110806728745),(472,9482765964655509372982),(473,224854020571180),(474,69826572378191),(476,9445746396616225054880),(492,2375230831742584792353086648069839750506897449),(496,1153061709319905493),(511,14351972260597132320786),(529,1017932827092877461),(541,1126024165952250003),(564,441403896880578610),(565,3542193743102302847003),(566,14757823148216879308818),(567,11678351515),(568,572007736318550042),(569,15436030057),(573,117661972979867),(584,4685981958661636284457),(585,4575211414528975290444),(589,1139532216055480524),(591,6308978775),(596,15101305038),(598,9445881522748665798861),(601,1139547611097366716),(612,4649007398023202455628),(630,9335043388883304874129),(639,37782363340203724858834988),(649,26106183779),(664,1121527164602957950),(665,77380587593326033843429396),(690,1153060609002799278),(705,7231862348606625349765),(707,171522918254257457842152859605641447702569),(712,9335183031810787737769),(717,140204511453359),(718,131957436235919),(727,139103322218702),(734,314454301432251563378183651334),(735,1153054011731747021),(768,1253430),(778,140203907670182),(788,436895898602676292),(790,636377652609971868687901425812),(797,508963939007242245),(801,1139509671972618327),(806,46732801286169),(825,213856219611140),(826,5839167558),(827,216055242866692),(828,218254266122244),(829,414377898519330841),(830,213858904293420),(831,222652312633348),(832,224851335888900),(833,81919790981188),(835,25389656068923175989297158),(836,14967038078),(837,15435751506),(839,3318043),(840,7315431461),(844,3318049),(846,3219749),(847,3252517),(848,1842018978516606982),(850,3350821),(851,3186983),(853,3252519),(854,283758665985802284),(855,468425493705179204),(856,216057927548972),(857,213861052039244),(858,217707194990636),(859,216060075294796),(860,222105241501740),(861,990910129817165977),(865,3350833),(866,220458121805900),(869,38387969849055071787474988),(871,815249400767217812),(876,633902378470167534939766292628),(877,62126970707985),(879,3219781),(880,3252549),(881,3318085),(883,3187015),(885,3252551),(886,179771359150084),(887,222657145061452),(888,69826371084375),(889,217709342736460),(890,26643054691),(891,27381252195),(892,27112816739),(893,108863933456486),(894,490925898380771374),(895,3187055),(897,66526292647977),(898,77380587629366378084606049),(899,3318109),(900,572024230469156911),(902,1148557009107034335),(903,65289853454961072554352700),(904,14610384303066133938244),(905,4169432591649823129647),(906,127006882062505),(907,9445881522749269876959),(908,572019281996005463),(912,143617669242685872977993678852),(915,1787976885586771972),(916,508963937866555409),(917,8855247886883912065045),(919,959367338091946117),(920,117112149426308),(921,66498890031610683836121220),(922,544757998046166471821327204422),(923,9187518950048657055806),(924,756683904383131668),(932,1499268),(942,8523571287),(943,4685977453961893568516),(948,126455112474729),(951,9335043388884110278804),(953,1148555359436914863),(955,84122639433780),(956,16980090932),(957,95117554851974),(958,1080962874736451636),(959,633902377325937933077214445623),(968,9445854479158320095366),(1003,56631157776466),(1004,1139548160517644476),(1005,1139548160517644349),(1006,10847144917140509089798),(1007,69827377741886),(1008,119861063303365),(1009,779213455983067284),(1010,563009333223923780),(1011,69825297276990),(1012,382838957635182617),(1013,382838957366747161),(1014,9408812373322977894598),(1015,468430990793433126),(1016,6912983127),(1017,923346238124015764),(1018,468427692728418312),(1019,130857387319462),(1020,572024230469492798),(1021,7859263343236157448361),(1022,1153061708313116883),(1023,1153060609606951132),(1024,1040455772024528946),(1025,2147688465),(1026,1040401338749927479),(1027,38387158331941710465400836),(1028,51682885484599),(1029,117107988676740),(1030,990910679573217414),(1031,1130524467246309524),(1032,4161200181),(1034,8892402629995650212009),(1035,468425493705162760),(1036,1253508),(1037,1035932930072174726),(1038,136901614051368),(1039,1040455773098270770),(1040,1148557009912430812),(1041,141304224751712),(1042,1324114369231257619),(1043,8302025742199402438809),(1044,141304358969468),(1045,141303955308668),(1046,16107118697),(1047,120954735788144),(1048,192970331111500),(1049,468421095188398085),(1050,990909028627644563),(1051,140204713124056),(1052,4464621033075656753200),(1053,4095668111361614233652),(1054,141295700902008),(1055,490925348289396781),(1056,101712878960664),(1057,69826371108951),(1058,2147688455),(1059,77380144799411771899764896),(1060,72241841135667322746634374),(1061,12282118276),(1062,30240126828564),(1063,5132068656567198261872026636910624),(1064,1153060609002799292),(1065,101715093651496),(1066,3320765255823988736044),(1067,76473450434700800018735264),(1068,139100570427539),(1069,10000318596),(1070,1139529467276443796),(1071,121510666346702),(1072,14832804046),(1073,47834460618772),(1074,10402971780),(1075,141303419248764),(1076,140754199945385),(1077,69825498669118),(1078,99516876472454),(1079,13355376725),(1080,16980353230),(1081,3136216737647807332357),(1082,572019281996005438),(1083,626470506366937855770460872876),(1084,117111210000518),(1085,140203706269883),(1086,1017903684128817244),(1087,69827377725500),(1088,15168315597),(1089,1080988170416955598),(1090,1085498365838753873),(1091,8117549295912521187534),(1092,1328615222764298316),(1093,9298240001318218727588),(1094,1017933926738911410),(1095,45633759518740),(1096,33854018585810625662386222),(1098,108308875313222),(1099,633902377325937933076073472041),(1100,34088551882790),(1101,1153061709319880926),(1102,6912925781),(1103,31131979875570177766735876),(1104,3320792278522472734724),(1105,1135039062660972740),(1106,76171182140342292813521032),(1107,76776087722471079198212251),(1108,139100905971886),(1109,114912320618564),(1110,11207630898),(1111,9298240001319292731525),(1112,4686022496006420889647),(1113,32989040255012),(1114,828762948898160788),(1115,1126021967399051474),(1116,16980336855),(1117,139103389196452),(1118,382835108740366361),(1119,136903694655641),(1120,16980091054),(1121,137997098778716),(1122,468430989786751023),(1123,130300517498972),(1124,12147925126),(1125,1126024165750956215),(1126,139104932765792),(1127,69827377856604),(1128,62128917299292),(1129,15168208933),(1130,54431530385428),(1131,1139534965237235890),(1132,140754468585646),(1133,32989040254996),(1134,69822679752751),(1135,139104127500494),(1136,90713266470932),(1137,62128917299232),(1138,508933148923707417),(1139,140754200305817),(1140,136901614051380),(1141,1148554810352132309),(1142,62128917282848),(1143,1153054011731607725),(1144,508960090381033489),(1145,140204578291884),(1146,833265998501306502),(1147,508960088904769544),(1148,508960088904769561),(1149,1139537711398584407),(1150,3691421734),(1151,69825498636358),(1152,972894631594459229),(1153,972894631594008597),(1154,108308070047764),(1155,124258572869796),(1156,1144052860663316653),(1157,1017903684128571477),(1158,9335137995813507465384),(1159,563017029805252677),(1160,4132561614353581309996),(1161,563009333223923732),(1162,6936754982421592703109),(1163,6936804533563104067718),(1164,64685132304258521911074982),(1165,1040433780048076967),(1166,468412848717242393),(1167,382836208453320729),(1168,414377899526103065),(1169,468418346409599001),(1170,124259042361493),(1171,4685981958661636636759),(1172,12685058222),(1173,68725651431484),(1174,563000536661000252),(1175,77380587498732848476881044),(1176,140202498285778),(1177,124258572673188),(1178,76171182090802696644034728),(1179,116561924366501),(1180,12818243622),(1181,8707709976289488437393),(1182,139103388934308),(1184,9335025395928628052116),(1185,139103053717710),(1186,5570486310),(1187,56630687752233),(1188,109412614856759),(1189,124259109470341),(1190,108312969494662),(1191,1148555359906676919),(1192,127005875298344),(1193,127004800630824),(1194,508950742921715737),(1195,7674638263316085088398),(1196,563000534983155732),(1197,2751725593),(1198,136903627571353),(1199,136903627563161),(1200,8338811084021038366728),(1201,136903493345433),(1202,1062973768954380456),(1203,139102718173331),(1204,990912327162527892),(1205,75323526479942),(1206,136903493230745),(1207,563017031214342189),(1208,761192459464155270),(1209,563003285440167968),(1210,1143967637505220678),(1211,828761849185075333),(1212,136904298635417),(1214,972895731307806868),(1215,69823731201487537983512728),(1216,495453140528291910),(1217,495453140528324678),(1218,508963937195335697),(1219,7674633757517434527889),(1221,136905372737720),(1222,15503769766),(1223,8117414164280642797713),(1224,77077544414117043620905126),(1225,8302007728900404797638),(1226,1013430327178879174),(1227,6308945939),(1228,1144046262788087982),(1229,38387490413869084560539692),(1230,468430992404308006),(1231,130857387352239),(1232,4058752127206894788649),(1233,69827377872990),(1234,9445746394417134698656),(1235,77380144799408473029337248),(1236,1071983720074371111),(1237,972894630654935133),(1238,136904298537113),(1239,508963937061117969),(1240,6936791013411460145173),(1241,1040432681274720431),(1242,563003285440184340),(1243,1126004373065261234),(1244,139103388934313),(1245,1085494518957334694),(1246,1040401339421220919),(1247,127008760733831),(1248,846777897163571333),(1249,572025879736934494),(1250,1153061708313157822),(1251,1022420481855627428),(1252,108308875313160),(1253,1022418282630906004),(1255,6912925778),(1256,495453140528324646),(1257,4686017992406793510960),(1258,1017928977191755954),(1259,72846082459336082153635976),(1260,8117414159882596286597),(1261,8781650092566125265041),(1262,3136320334185749331972),(1263,567488191758958631),(1264,1139534415213011092),(1265,15973802182),(1266,69827377872958),(1267,9445881516150320775340),(1268,1153061707238563895),(1269,123710025187532),(1270,9335137992517053178016),(1271,1153061707238981804),(1272,508963939007627272),(1273,1153061709319430239),(1274,1837530776884428881),(1275,140199880671404),(1276,1153061709117513823),(1277,4575283472122610548780),(1278,4161200147),(1279,53332421550148),(1280,1153061709319692478),(1281,9445872497403442348204),(1282,1318928),(1283,3837386691973973729321),(1284,1139529467276443829),(1285,1139531663681945745),(1286,30239925542919),(1287,1067415241476603984),(1288,6494033124651959435400),(1289,490949539155984452),(1290,4685981960860727042128),(1291,807167736395659412763515887655),(1292,274751466596843564),(1293,4612172457768168833068),(1294,567488191557648428),(1295,567488191758975020),(1296,140754468700334),(1297,68725651243067),(1298,1623493642813708484612),(1299,88255421988844984502124548),(1300,14429601924),(1301,1761412),(1302,69827176046639),(1303,69825296998447),(1304,167679415926828),(1305,4132331908230449299472),(1306,314470621930798349222781698064),(1307,1148557009375576286),(1308,1153061709319749815),(1309,1148557009375445182),(1310,1139542110049312935),(1311,3837386676580274069545),(1312,3691388975),(1313,247725470584791078),(1314,68725651152941),(1315,9408974517205159870566),(1316,468418346409467921),(1317,9445881516150924902576),(1318,6567824606745649446964),(1319,1148554809681133743),(1320,96114288681857373186736174),(1322,141304359002224),(1323,141295700902000),(1324,990910129817288852),(1325,140754468946125),(1326,468427692862652424),(1327,22542136057876),(1328,468427692124086289),(1329,22542136057863),(1330,468396903785209861),(1331,631425591586668718407550746814),(1332,21104009751492037530006843346913738796),(1333,990909030104334517),(1334,990910129817288885),(1335,28412966872728175315566596),(1336,69826370846779),(1337,8892262985418631422092),(1338,1085494518219399313),(1339,27203967239144241109311494),(1340,33854018585804027250196524),(1341,68725651497020),(1342,1085494518957400239),(1345,68725584339012),(1346,1139540462862188716),(1347,3837386668332527419400),(1348,139105066926284),(1349,571987392802971689),(1350,936845489248239752),(1351,7674638256168252850309),(1352,558479892791279653),(1353,1153061708514443436),(1354,9445881516150320767157),(1355,1824027674583752780),(1356,1783495277937418316),(1357,1121517267924459668),(1358,14967038156),(1359,1148557009912430780),(1360,7423673909982550660257605573017646),(1361,9408965499558397796542),(1362,1130504673687797908),(1363,14462706768234515324934),(1364,8523413684433464918150),(1365,1017930077240066180),(1366,77380661420845722727334094),(1367,1144052860663341242),(1368,8117490733720645304465),(1369,7674638264415596716172),(1370,1153061709118554287),(1371,6493974569610130817159),(1372,140204444623064),(1373,468427692862636064),(1374,255033179546539802133392408580),(1375,468430992672694351),(1376,936845489315389576),(1377,131951059566633),(1378,828761848916770969),(1379,1148538315999994054),(1380,1148554810150936802),(1381,131407076188294),(1382,123709890928846),(1383,122601385640006),(1384,9335065929974743072916),(1385,13154680941),(1386,132504910069924),(1387,62129319985231),(1388,7969822190145161560199),(1389,990912328840544404),(1390,140202632241263),(1391,132506319233197),(1392,131952670613609),(1393,140754468642997),(1394,139102516609205),(1395,1121527164602957921),(1396,15839584420),(1397,140204444623032),(1398,15839584452),(1399,959367887847833733),(1400,127006882062471),(1401,9445872513350387859624),(1402,136905171460193),(1403,743140671451734041),(1404,3468393257657849970692),(1405,161084493905996),(1406,990910679573217349),(1407,101167217918085),(1408,1013430876867567764),(1409,9445872506202488479932),(1410,52232909922324),(1411,137454457340082),(1412,72241841135667322746634373),(1413,990910679573217413),(1414,7268863942938726662278),(1415,9445746396616224612447),(1417,8302034753247350751377),(1418,29319956398883712532529156),(1419,846776247090618516),(1420,9445881521099398504670),(1421,9445881514501254799550),(1422,9445881516150522241214),(1423,544974042382540808),(1424,1067452079008948356),(1425,9408879933364501004454),(1426,1153061708514320574),(1427,2140029502325107499012),(1428,1153061709319774389),(1429,4685720721841541390354),(1430,1148557009912316094),(1431,8302007727800557535380),(1432,999917878962176135),(1433,1121518367436087431),(1434,76775645023140106882039943),(1435,136905372737752),(1436,136905372737751),(1437,127008761372807),(1438,139104396001444),(1439,1153061707440685272),(1440,1148555910400819431),(1441,76472896973821895287046276),(1442,990910679572176965),(1443,1139534415481446553),(1444,139102651064473),(1445,1153060607593439420),(1446,1130525566757953671),(1447,572025879736934462),(1448,990910679572709523),(1449,138554573168781),(1450,15503753380),(1451,8302025743848535875744),(1452,828761848916811924),(1453,1013431976714764496),(1454,1135039063399170237),(1455,9224385468831423414426),(1456,999919528296767623),(1457,65592084914379326806704292),(1458,8892253978219376681096),(1459,139104395993269),(1460,558480992504234021),(1461,54432134520902),(1462,9445881516149381390512),(1463,69521425955105635693084806),(1464,37783101318059662709833774),(1465,136903694672025),(1466,1139543211977179324),(1467,140204713058524),(1468,1148557009039925468),(1469,1148557009039925461),(1470,1139548160517439581),(1471,1148557008704381135),(1472,100617462030484),(1473,51682885427238),(1474,1148550408278778001),(1475,1144046262788145329),(1476,1076490610653593680),(1477,77380587593334832286630057),(1478,127004733988935),(1479,1085491219885859022),(1480,1148550411634393254),(1481,38386715538020300621275180),(1482,140754200305877),(1483,9999425544),(1484,4612235519711314026566),(1485,1842018980395655174),(1486,563003285440069692),(1487,140204444491992),(1488,131956831363177),(1489,1062973770028261549),(1490,9445872513898734149806),(1491,2535603286540910613948541442342918),(1492,563017029805056045),(1493,1017926228882333860),(1494,1126024166355148978),(1495,563000534513369133),(1496,1062973771706212565),(1497,69825498636373),(1498,8892402629995449065648),(1499,121504558719036),(1500,9298240001319225622660),(1501,130306959974522),(1502,950360688592978068),(1503,954875284410507429),(1504,139103388999853),(1505,1148554809680715873),(1506,490949539357368390),(1507,1004372544080191591),(1508,140204444491960),(1509,572025879535558743),(1510,1085497816552874116),(1511,8892344070006422151300),(1512,72241841135667322746634393),(1513,139104396042404),(1514,1148554810352263394),(1515,136903694672041),(1516,1139548160853287132),(1517,508967237542346793),(1519,69825901371479),(1520,4169428084752130580505),(1521,1130524467044843668),(1524,4612122914324513988628),(1525,109410601730128),(1526,139103388934277),(1527,1139543211977056432),(1528,923346238124064922),(1529,1837521980522930254),(1530,1761334),(1531,1837535725022232626),(1532,3837386660635610390535),(1533,99517816225964),(1534,56628540227625),(1535,1076422439858470953),(1536,139104932995253),(1537,2751668244),(1538,121510263562405),(1539,5839044627),(1540,6912925715),(1541,140204444623079),(1542,33539064520742),(1543,495453140528414807),(1544,54432000286740),(1545,8892371099299224060073),(1546,824251651548455047),(1547,4649011904371877331020),(1548,3691298835),(1549,563017029335531597),(1550,13503584176538181550119),(1551,1918569481602930360324),(1552,47834460266516),(1553,1148544911861473446),(1554,9482775003198496850098),(1555,9335183037310157815977),(1557,563012082338611285),(1558,9445818456959444689056),(1559,53332421533776),(1560,508963937866604583),(1561,307043285955930541509908742220),(1562,1677885447),(1563,123709689569425),(1564,990879888884990013),(1565,1022438075987951764),(1566,53332622811168),(1567,139104932995288),(1568,29319771904421380357472300),(1569,1139547611097129129),(1570,30829305680793252013326340),(1572,130857387352233),(1574,508967238012510256),(1575,468427693399597124),(1576,495453140528062502),(1577,495453140528062505),(1578,572013781216305199),(1579,828759099802173573),(1580,1067474069577007252),(1581,3542193746401240399948),(1582,18135842874295424141901830),(1583,4686022496006420889679),(1584,9408915964910768808070),(1585,1040455773166313607),(1586,1783478785128718412),(1587,8523413693229625057414),(1588,572025878663061566),(1589,130857387704455),(1590,459421593857802316),(1591,463904850171043881),(1592,46732801155080),(1593,4648863266890127392812),(1594,56628540252201),(1595,4464575966839121977352),(1596,572018181947187238),(1597,468430991934488644),(1598,130857387212871),(1599,1040422781911310423),(1600,4787208281858330549579496553808040),(1601,116561924366485),(1602,549493036447842323),(1603,572019282063188055),(1604,9445746397715535364256),(1605,47833453936695),(1606,9187491977934352736390),(1607,3763383518155996602388),(1608,3837386689776091324457),(1609,161082346160172),(1610,468400752277356569),(1611,38085258954455229361668140),(1612,34156250045217882449068076),(1613,69827377856572),(1614,572010485164728400),(1615,572019281593335895),(1616,887255859863134233),(1617,126457663250575),(1618,2089231806845364757556692634509333),(1619,77380661420846272550281435),(1620,563003286044237904),(1621,222852783928994738480156295172),(1622,68723436593188),(1623,14647174208971610841094),(1624,572024229798355023),(1625,123709488275664),(1626,4132561606655657492524),(1627,46730922057736),(1628,468427692728123400),(1629,222657547345936),(1630,468418346275381273),(1631,3837206520499544596488),(1632,143617668984422448746939432964),(1633,68726725271643),(1634,15053106176229332729888),(1635,68726724976693),(1636,309517654139239919536151314476),(1637,27203708975711765798461486),(1638,14362984647),(1639,4169459613797343174701),(1640,508967238012370989),(1641,468422195371114503),(1642,13355860100),(1643,436895898468458528),(1644,9445746396616023728281),(1645,30829748429675369062522886),(1646,1010193228048634083570570797104),(1647,309519165997571786765207502926),(1648,4612235519711716900941),(1649,57180980633668),(1650,108308875436111),(1651,563017029469773901),(1652,116561924366483),(1653,120960776315013),(1654,1040455772629491847),(1655,995365344221339735),(1656,554003234286264358),(1657,558479892791279660),(1658,4169432579004298559535),(1659,468430991934283783),(1660,468430992672546863),(1661,563017030140862524),(1662,4169432579004164341805),(1663,14647097629632178044934),(1664,38083487882362272186679300),(1665,508963938873499696),(1666,468412297619251205),(1667,851227062508625945),(1668,15089900570890291265540),(1669,572025878461669447),(1670,572025877991931983),(1671,75566387103578757971460242),(1672,1148550411634614455),(1673,77380660763244850986926135),(1674,68725584339004),(1675,139096677417014),(1676,14905541203348301398060),(1677,4648854256392203550764),(1678,139644487000149),(1679,1040455773099319465),(1680,76473265944723366846775390),(1681,68726724984891),(1682,8117418667880270217364),(1683,468422194566078471),(1685,12818243637),(1686,990912325283381388),(1687,9445746396615621009568),(1688,140754468642868),(1689,468427692124217361),(1691,1040455772025577607),(1692,468400752277233669),(1693,508966138500735047),(1694,122105344938054601393897476),(1695,16980353120),(1696,140203236188335),(1697,4021858607171692167176),(1698,69825297080375),(1699,34156139369251540314693640),(1700,140203907670214),(1701,445905846972022855),(1702,270245118056177705),(1703,468400752277372935),(1705,1783494178157273166),(1708,382836208453361669),(1709,69826370822199),(1710,563000536124137532),(1711,1071983720075501775),(1712,68726725247027),(1713,131956831232041),(1714,16040771783),(1715,127007955804329),(1716,141304224686176),(1717,4575283472122610491436),(1718,141304223744096),(1719,1148557009174118454),(1721,1153061709319749686),(1722,1499160),(1723,4169459613796068098093),(1724,238718270792957957),(1725,140204444541135),(1727,116562259910788),(1729,1035951067718557792),(1730,1080963974248079414),(1731,29139474219027),(1732,139104932864213),(1735,1017934476562047109),(1736,16980279383),(1737,5963285945831363350983996258435077),(1738,8117526762517664243845),(1739,68010194641372637251600520),(1741,1139534964834541732),(1742,508963937866588197),(1743,9408979015306357194921),(1744,127007888580741),(1745,32989308690452),(1746,423386197420032007),(1748,119860794851527),(1751,544997684701659216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd402e834105fd 0x173431f822306d6 0xfcc21583270fce 0x1acc349814c85ff) (w 0x313c69982ff07a6 0xfcc1fd842b064e 0x295c25880d7086a 0x93427581570c22)) (q (w 0x10d217fc761020a 0x19bc31c80d707b2 0x7430882ff0b46 0x1d8427581570bce) (w 0x16ac56e81ec85ff 0x180c3b985530ad6 0x282c3b9868a87b3 0x1ca439d84b101ae))) (q (q (w 0x1e842c386030376 0x12ec25b84f114ae 0x1d8417f84b5097a 0x13ac0ab801d0c22) (w 0x2bf41b341bb849a 0x9363eb834107e6 0x2f0418288770f01 0x1e6428a88fb137a)) (q (w 0x1e6c25e855d049a 0x936258861114ae 0xabc1a080e30c85 0x194258824d11f2) (w 0x6ec22f87610e9a 0x13ac0ab85e7085e 0x9362a887608377 0xf9c1bd41bb8376)))) (q (q (q (w 0xbfe0c28938855f 0x1cec06b898709d9 0x1dea276c47f02a2 0x23043b78137106a) (w 0x161e25881a90346 0xf2c2dd8c7d0e69 0x16344608d208b77 0x312345c5730b6a)) (q (w 0x13b40dd463b8c76 0x13d427b83dd0796 0x16ec40a876e89db 0x2e2c2c389b90d16) (w 0x20bc3f887990a2a 0x52430884b101ae 0x13b40dd85a30aba 0x1e8428a8d9e8b0f))) (q (q (w 0x4c45348799023a 0x1cd417781f70682 0x12c406b88db109a 0x36943cd83db0c76) (w 0x41400e861104ba 0x13b42c38149132e 0x2c5c3ba44ed8376 0x7427687770ef2)) (q (w 0x161c3cd44ed8376 0xd0437d87808b0f 0x11fc06b87350676 0x13b42c383db09e6) (w 0x12c441744ed8376 0x161e2d184bd0c22 0x5419745bb89da 0xa8231dc36906c6))))) (q (q (q (q (w 0x30cc31d8341183a 0x319435b86e10e46 0xf6c25b84bb097a 0x1e640c2898c8d17) (w 0xd8c19d83410542 0xf6c27c868b070a 0x16ec00e86110f36 0x20622ddc4ed04ba)) (q (w 0x37436c862d066e 0x214c3ba87a102ee 0x12f42dd862d836a 0x16ee0dd84ed096a) (w 0x1b6625a86571ae5 0x1bee31d86e118c9 0x19da2ddc5bb0c01 0x19e0338685180e))) (q (q (w 0x1a2c1c385b30126 0xda400a85870f36 0x18441a08cf706c6 0x4140dd81b5003a) (w 0x97427685bb09e2 0x161e19d88008127 0xd8c19383d90a31 0x14540e3879b0b0e)) (q (w 0x12d40dd80930f32 0x97427685bb09e2 0xda400a80668127 0x561a08cf706c6) (w 0x12d40dd80930c59 0x14f2033c4ed097a 0x19c3d040938bb2 0x19e30084ed097a)))) (q (q (q (w 0x184452b83e10f35 0xd0468941c78c72 0x273c5a2836287b3 0xf6c3cc83410962) (w 0x179c217845f038e 0x19c13b88fb09d6 0x16ac1c48492838f 0x2ec05a868087c3)) (q (w 0x1adc00c87f489db 0x66c02d86a90216 0xe41a0833d188a 0x28243fd842c8337) (w 0x1dd422f80e30962 0x179c21781c70ef2 0x71e03381bb09d6 0x1e821f0c3e109f1))) (q (q (w 0x19c3a6453d897a 0x86c1fd819a8b0f 0x2e0c4cb8439086a 0x161c0dd81b51012) (w 0x22a20cdc1c70a7a 0x9a415883030246 0xac45724123811e 0x17442188528838f)) (q (w 0x1fc403386428607 0x29544f9878a8863 0x12dc25d83e08a53 0x2ec05a8d088a7b) (w 0x27d429e45bb8212 0x15cc18185bb096e 0x184436c85291ade 0x161c25a819b003a)))))) (q (q (q (q (q (w 0x10c425e87750f42 0x1f141ed83e08607 0x180c32986570ae6 0x1e243e483231472) (w 0x12f425d84b70606 0x184447d8431096a 0x19e0cd8067003a 0x212a181c19b0f01)) (q (w 0x1e043978b8101a2 0x19e033819b0376 0x19c0a5819f0375 0x1514033c3030b0e) (w 0x67e2a587ce8337 0x1d320cdc19b0f31 0x1f6c13e42bd857a 0xcc43ba859104ba))) (q (q (w 0x2ba44dc851902c6 0x6ec15e855d0a2a 0x8a215ec7810336 0x66c15e810503fa) (w 0x20b403341fd8376 0x359c0cd406783fa 0x19e03381bb085e 0x55a0cdc5450f91)) (q (w 0x24720abc0671ad2 0x2e8c64041bb8682 0x1f840aa89ec83fb 0x17642ed860503fa) (w 0x128c2ae8b7517b2 0x55c3328ae302ae 0x7f6033879682af 0x6441b982b301cd)))) (q (q (q (w 0xed4607852f0a22 0x3024491832706fe 0x15d437883410376 0x33645a3837a8453) (w 0xace2518b7b0ad2 0xacc3d08b0f0e31 0x345a15ec4a308aa 0xaf43a689470452)) (q (w 0x1e6457080670f36 0xaf63b081fd02ae 0x363c1e5889501cd 0x1d3422a81590a0e) (w 0x12d460785110452 0x1e6c2ba83410e32 0x1d8415e8d6d0f32 0x128c0ab8ae100ce))) (q (q (w 0x1e6a073cae303fa 0x35b43cc8229990e 0x55c570806701ce 0x55e201893081cf) (w 0x273a159c2b30e99 0x7c44e942bd862e 0xc5e1a489828607 0x35b40fe82b30f41)) (q (w 0x35a41b842b380ce 0xacc03380e70452 0x19941b8422983fa 0x8a62a282288567) (w 0x345a1a4cd130f41 0x19c6b6834900ce 0x1fc431e898286e3 0x10c61a0881107c3))))) (q (q (q (q (w 0x19dc1ea805b06d1 0x86c0cc86a90d6e 0x303c29785cb0c82 0x15d41da83170de2) (w 0x30241b884310f36 0x7f415981b50682 0x1e041a083488333 0x35b43ba87a10246)) (q (w 0x39c114819900ce 0xc5e1f08c8a8247 0xc5c3ba81c70f01 0x8a409181990682) (w 0x7f41598ba101ce 0x16c1b340e781ce 0x1c2c33b832b0247 0xfec1d784c7182e))) (q (q (w 0x33dc21b89830872 0x1e620cccc090682 0x19c07740e781ce 0x145c14a406781ce) (w 0x2b920e3c63501df 0x145c31a42298596 0xdec67688a9149a 0x100c1988337001a)) (q (w 0x2b442ed85e3080a 0x184422a80dd104e 0xace13b84a30a2a 0x19c15985e70451) (w 0x8a614c80e703fa 0x147a1a4cae300cd 0x3f4145800d066e 0x188c454843b1366)))) (q (q (q (w 0x9a407385150c56 0x58441a884a86e3 0x58c0c0805f0e76 0x1e6c1348371052a) (w 0x19943b0878115c2 0xacc251874d0692 0x8a407381fd00ce 0x75a114c06701c6)) (q (w 0x7b44df87f70456 0x9b4135800d1236 0x10c18281c68567 0x36842c882b301c6) (w 0x5dc6cd84a31372 0x7f411480670a2a 0x19843ce406781ce 0x71e2268b9e81cf))) (q (q (w 0x7f620084470889 0x104a114c58b13c5 0x198438242b3911e 0xdc605d86788693) (w 0x3121f0c1871981 0x1562218c6791aa6 0xe945b544c7870e 0x11046664529957e)) (q (w 0x14f629b85390b16 0x2d405d83e10541 0x12c0d8458784ba 0x1e522c8c5370a6a) (w 0x188e3c985bb80ce 0x4cc09880250105 0x14742ef8444804b 0x18b626a85088107))))))) (q (q (q (q (q (q (w 0x190e25f857b0c89 0x31ea0abc49d02ad 0xd3429a46458a82 0x2e3421946858b2a) (w 0x44084468b9346 0x238c3cd46d9821a 0x180c33747058f2e 0x75a385c6370c6a)) (q (w 0x1cbe0bc851d0046 0x1d066a4804b0c29 0x1dbe3f084a10849 0x252a3bbc2f31a99) (w 0xdca3bdc1811396 0x38c580478b8906 0x1f9e00087948fb7 0xf7c39447f58c46))) (q (q (w 0x1c6625e87188e53 0x1fde2fd85f916e1 0x1fee4c189f90871 0x20061fd84c10fad) (w 0x25c2404c0231149 0xadc0d381d9182a 0x19c3d242b781d6 0x138c1894813803a)) (q (w 0x147459085188627 0x1abe1c286ae902b 0x1312417c38918b5 0xcfc1b144c59062) (w 0x15a428f4831957e 0x223e05c8cfe90ef 0x224e0cb83450a5d 0x2e444ac3f90825)))) (q (q (q (w 0x246e1db8354914b 0x2cc08389c914b1 0x24c65188244923b 0x24e619485550fc9) (w 0x266249fc4a50859 0x25c64c68537173e 0x14221c7c38f0a11 0x12943ed497b892a)) (q (w 0x2fc3ae848e8fb7 0x34bc1a949878e0e 0x2d4c61c861a9313 0x123449c49b38aa6) (w 0x2dc05e867e9273 0x27262238428937f 0x14e429a82310b3d 0x273622484288463))) (q (q (w 0x26aa4f6c07b0259 0x11fc53549ab8166 0xf6c25b84f293e7 0x24fe22a893e93f3) (w 0x2cc2518c17d13ed 0x173421b4a398996 0x29563048bac94a7 0x19da3e5c54f0f95)) (q (w 0x197459f4a69816a 0x2094444899694d7 0x222619e86ee904b 0xf4c53fc48b09f1) (w 0x2afe1a682289503 0x2620ddc5490375 0x14621dec0a3077a 0x12ec21c4ad18abe))))) (q (q (q (q (w 0x273620089cc95bb 0x2bf63f084af0849 0xf1629a83c50889 0xdc2543c065150d) (w 0x11c5544371816a 0x264e1a68992808f 0x4fe04e813f0145 0x3252580c2f107c1)) (q (w 0xb8c09b4b0f8aa2 0x31cc14f42e3825e 0x2cfe1bf832e9623 0x14122f9c6670be5) (w 0x22fa5a2c3e30cce 0x137c3f0445188a2 0x2d1e24e8426917f 0x109a49fc0d7127d))) (q (q (w 0xa0a5b5c40501a2 0x14c25bac1f303e2 0x8c39845318a2a 0x24fc56c8115084e) (w 0x292a49fc15f094a 0xcc45974a4b8cbe 0x17ce22c85f295b3 0x322d0ca730b41)) (q (w 0xf8c5c74b2f81f6 0x2e061e18ca296f7 0x146c28e83971011 0x2714573480982f2) (w 0x2e2e23d82ea938b 0x28625c6c26307c1 0x22fa5d1c30d061e 0x154c4b248bf89ca)))) (q (q (q (w 0x16ca5d6c5ab03ce 0x26225ecc54f0482 0x14544f185370096 0x14dc02588f49313) (w 0xbac4534bdd8a6a 0x2f9608e812c914f 0x17923b7c76f06f5 0x2a42138477015a)) (q (w 0x2bb2054c5150802 0xdec3f084778abe 0x301e0a5810e97cf 0x1dbc24a8a391019) (w 0xdea3b7c4011326 0x22341bd480d95fa 0x1dbe223876e95fb 0x2b1e5638b6106a9))) (q (q (w 0x2d8602d80530cf1 0x303e200844b0889 0x30566a4874106a5 0xa8414f86a90fb9) (w 0x307619484168d53 0xeec1db87fd0fd9 0x112420084448fdb 0x2b4e569861e8ffb)) (q (w 0x28de2c784e3146d 0x5b419680170829 0x18a619486289853 0xf3431f83ab06c5) (w 0xdc1a54c39897e 0x13ca623c36306d6 0x268a625c4bf079a 0x21fc16886191076)))))) (q (q (q (q (q (w 0x318a41dc5f70fbe 0x27742084c4f8a2a 0x3844054c7b817a 0x216e599885a9017) (w 0x22da599cb331015 0x127469648b7893a 0x200e0a5880298fb 0x2cfe1b48b3f06cd)) (q (w 0x2ab2640c085013d 0xcdc52c4c8b8c12 0x1f842af839e9947 0x195c256439f80fa) (w 0x2e94119889a895b 0x2a6a5d2c6030c9e 0x10042248b0b10b6 0x195e32b8ba490b7))) (q (q (w 0x26e2660cb610de5 0xe6419c49b98a2a 0x2ec5344cd98052 0xe8e1d1852894d3) (w 0x14a61a983bf1545 0xa52551c28d1249 0x33fe0be851b041a 0x25de0c0892512ed)) (q (w 0x335429c81af0019 0x3e4134851512ee 0x7b420589d49a13 0x24942b08379052a) (w 0x1c0c0851b06a6 0x6bc024853893ab 0x3468bc5151a27 0x1d9a694c0f91a43)))) (q (q (q (w 0xac45e587a50e06 0x1f4a696c7950f3a 0x1ee43b887af0e06 0x1dc668482b11a5a) (w 0x267c2cc83530a71 0x249414a88a90356 0x145469480070302 0x1dc43cf8d0984d2)) (q (w 0x15c417e81ec8ee3 0x249419a8cff052a 0x6044ea851d0a36 0x14d44cf81af001a) (w 0x3e413485150a6e 0x228c5df851a933f 0x179420583770ae2 0x3e4134851511e6))) (q (q (w 0x27564cf85891a12 0x14540be892519fd 0x11d42824d2d84d2 0x16dc2f2837b08f2) (w 0x15c4172858b0b6a 0xcd414a877108ba 0x147428d8925056a 0x34a406c818112ee)) (q (w 0x9a428a81ed13aa 0x34b4684899f0ae6 0x1664666853881b3 0x267c28a80d90356) (w 0x6044a5800c81b3 0x1454689845d801a 0x117206cc0d901f2 0x2c7a23cc51501f2))))) (q (q (q (q (w 0xd4469b45b780ca 0xbf42c585708ee3 0xcd414a851b06f6 0x1454006802d129a) (w 0x25dc436851c92ef 0x6ac69681ed111a 0x3e413485390a6a 0x145406c877108f2)) (q (w 0x26ec313857090db 0x101c0f685e50356 0xcd414a837b111a 0x60428e851b124a) (w 0x3e41348d2d001a 0xd3428a877108f2 0x235a06cc0d910da 0xcd443b4479880e))) (q (q (w 0x2642313c18106f6 0xde42cf486d8c16 0x5f45d548778c1e 0x165452a837a91af) (w 0x1d8c00e876492ef 0x267e578800c8ecb 0x2bb24eac7e10a31 0x29563f08b551642)) (q (w 0x1db24cfc049133d 0x1e4a3b6cae10f96 0xd3c59147cb8fce 0xe6457647e7835e) (w 0x7ac3074399873a 0xb4437e439d9332 0x2bb46028bd28dfb 0x68c4944ae18aba)))) (q (q (q (w 0x5dc4928b170a6e 0x182c0894af18a2a 0x245c14b4b178bb2 0xb6e2ea82da922f) (w 0x13d427b84831881 0x1f741504b1f987a 0x19645d247dd853e 0x31ec20b4b218956)) (q (w 0x233c1958a129647 0x266c35c86af0cfe 0x265c3eb83fb0b02 0x33dc15e830d0c7a) (w 0xe0c5e2432b8682 0x268a509c6af119e 0x51a5d5c7df0446 0x3943bd4bc5823a))) (q (q (w 0x28e62038a388ef7 0x1fb24e4c4011391 0x100c45b47ed89c6 0xf161a683c4916f) (w 0x21b2493c541124d 0x151c4d0486d8bb2 0x25c628a89709343 0x2a1a56ec33d15b9)) (q (w 0x2d46c34a878a92 0x12462a18490980b 0x3d615b817901e9 0xade5a98c5905c5) (w 0x170c29b82270b21 0x197c3048ca69883 0x1c4633c871098f7 0x176447982270a6d)))))))) (q (q (q (q (q (q (q (w 0x31ec5bd88ee844f 0x193a5bdc65f0b12 0x13340eb81dd1036 0x1c1bd80230c12) (w 0x17241f183e90672 0x9442b0835d02e6 0xd7632f8b7b0ed2 0x279c000840d063a)) (q (w 0x426d840d06ba 0x152c3e6435d8cbe 0x152c1ae879a8ed3 0xbfc29b435d8002) (w 0x232436742ff8ca2 0x96c12e877d02ee 0x11c2367c5e70eda 0x1a3c3778d53022e))) (q (q (w 0x175c18686f90dea 0x68c60c86cf053a 0x17dc29183f5030a 0x1db42178c671b0a) (w 0x1da45d085150bce 0x175a08bc001003a 0x5dc445447198da 0x1b3c3be81e70086)) (q (w 0x1a2c260847104ba 0x10bc6338d85022e 0x2e8429185150eda 0x34342fb8ce70bce) (w 0xfd4000801d0ed2 0x10c0bb8aaa822f 0x3f46c2468f8a2a 0x1a3c3be847104ba)))) (q (q (q (w 0x1c0d4868b0982 0x17dc6738d0d022e 0x2e843b4819f0a46 0x179c00e840d0eda) (w 0x156208bc00107ea 0x10c438f88cf1752 0x17dc06080b91736 0x218c1ad8674833f)) (q (w 0x29dc08544318002 0x2f405b87108d17 0x10dc610833d06b6 0xd6e11d800107ea) (w 0x146c01185b903b9 0x10c0bb868f15e2 0xd743d045b98a2a 0x10c40cf88528d9f))) (q (q (w 0xfd468680010aa2 0x1dd2388c5f719ce 0x1c442dc8431033e 0xfd468685a3081a) (w 0x9343a685f719ce 0xd6c11d86cf0002 0x743cf835d022e 0x67c2398000833f)) (q (w 0x326c0fc88b2833f 0x123c467423b85e6 0x936359870116e2 0xd6e2fc84650c39) (w 0x4221aec3d319ad 0x43402984318d42 0x12ac18281368b73 0x1e4c0cf87948d67))))) (q (q (q (q (w 0x6fa388c79d0d9f 0xb4414f476d9486 0x251c3dd477d85a6 0x27345aa881b8f62) (w 0x222e0c0833701ca 0x2b441bd834f0451 0x114c53549cd8a2a 0x134c5984a43894a)) (q (w 0x29de3328b0294d7 0x3102067c0cf16a1 0x14540c081771afe 0x17c2555caed15d2) (w 0xe3c4d24af1857e 0x19c3d3438f89aa 0x2d345b749a5803a 0x342a581c5db06ea))) (q (q (w 0xe944d14b518752 0x23043ec43a7874e 0x86c111852e96f7 0xb0616085ee9737) (w 0x365a2f7c4cf12f5 0x216a4bdc07701c2 0xe6c5764ba9894a 0x30862cb88f28737)) (q (w 0x8c2620c1010f1d 0xddc2054c6786a6 0x151c0c787ee98db 0x47e08f8b5e994f) (w 0x14f25afc5271085 0x1c5dc41a7834e 0x14541188aa906ea 0x196c2c489c48a7b)))) (q (q (q (w 0x1824270864e999b 0x33640b982e289c3 0x145415b8aed0a36 0x14ec022823699af) (w 0x12544134045835a 0x1194249453b8806 0xfdc1fc831e8927 0x29fa673c4170826)) (q (w 0x12ec25b837313ea 0x12f45d54a7f998a 0x2d841668368998b 0x161439187250d6e) (w 0x1c9619e8a5c859b 0x335a52ec3330859 0x5e4492851b1776 0x145430881551456))) (q (q (w 0x2ffe5ff8af49777 0x187266bc8450d01 0x34262fb88cf0dfa 0x326a491c5511245) (w 0x32ec3514d0b905e 0xfcc56786529a1b 0x16fc1bd4acf8bb6 0x16fe2c48c7b0cbe)) (q (w 0x344e0f688f31195 0x19c2694c56d13a9 0x33641084d2d8c06 0x85410c852e9a5f) (w 0x13cc1c186188a5f 0xca465e4d358916 0x155c5ec4d3787a6 0x2dc26a6cb9317b3)))))) (q (q (q (q (q (w 0x273c4124d518972 0xdaa412c68107fa 0x12945894d5580b6 0x322e1bc8c8a9627) (w 0x16ac2d881f51261 0x24c663c8b8283eb 0x1db2176c60d05d9 0x135c423476d830e)) (q (w 0xe161c2890e908f 0x193a487c51515bd 0xb6c5064c798c12 0x271c211829685b7) (w 0x355e6d28a6e8847 0x51a4b4c49d12d1 0x21526b3c31d09d2 0x3643ba4d69870a))) (q (q (w 0x2e361328b8c9adb 0x2fa26b7c52711fd 0x16242984be9817e 0x47e267811e8a63) (w 0x8ec3ef8d351725 0x231411244cf8bee 0xc3c10e8581032a 0x35c646e82248b03)) (q (w 0x2a42511c2f11445 0xa8414f877d0436 0x24e04986529ae7 0x32126becb0d12f9) (w 0x31c43d74c8584c2 0x67c3d74d818eb6 0x7e41414d858f72 0x1eca6c3c2f31936)))) (q (q (q (w 0x204c3d849a5934a 0x146c19885709b17 0x60c6c6c51516aa 0x146c106820e9b2f) (w 0x34a41bd420d8fc6 0x16444cc853c841f 0x17ac32e86670a2a 0x34a613a84788fc7)) (q (w 0x26e46138ae10ffd 0x36665708af2984f 0x2f3a6cdcbdd0b8d 0x140c6cd4bcf805e) (w 0x146c0c089648a07 0xdd445185710672 0x14d40f381ad06a6 0x367e28a85910a6e))) (q (q (w 0xf061e080491919 0x27da655c0bb1955 0x14540d348d791ae 0x22bc19b839a834f) (w 0x31721cdc5151b1e 0x3262ec27f016a 0x363e28a843b0736 0x21dc3048d7b14a9)) (q (w 0x7a40f385150876 0x344a52ac0d91b2e 0x10f628a8d41087a 0xf1c441813b0145) (w 0x4ee28a8ae709d6 0x2721e3c3bb07e1 0x145457383c70276 0x110468f413b89d6))))) (q (q (q (q (w 0x1c5628a8bd70e2a 0x24f42b58205153d 0x81628a8837087a 0x364621890d0965) (w 0x157c1378afc921b 0x7fa49ec96503da 0x15840bf85191afe 0xaec22d887d127a)) (q (w 0x29f406c85ed0bd6 0x1e84486879f0bee 0x2c1a49ec51517aa 0x1dc44a682710812) (w 0x2f2c3ca42718a2a 0xddc3078271153f 0x2594017833903d2 0x24f42da85190a36))) (q (q (w 0x2b9c2c5857309d6 0x36428a8bd50f42 0x1e4c486879f0912 0x69e0d38bd6927b) (w 0x2b9c2b98449153d 0x2f543d083490f3e 0x2a44a64a9f8a2a 0x146c5e587950ee2)) (q (w 0x2a7c2f585b50a32 0x24f41a48be70f3e 0x2f543d0858b0ae6 0x1e0428a8ae7034e) (w 0x29544cf8d8e834f 0x1c542f5839b0c8e 0x2b9c06c810511f6 0x6144b043498a2a)))) (q (q (q (w 0x3429c8337127b 0x191c21d8d1706a6 0x25366bd854f0a2a 0x95c09f805f0e75) (w 0x252c01088d30732 0x193c0068419115e 0x35042a7843b160e 0x14e415382a51106)) (q (w 0x25342f68d7b06a6 0x13ac38a876100ca 0x8628a8ae70f36 0x17e4798609041d) (w 0x10ec01080071a41 0x35ec6a0834900be 0x36408288fb085e 0x15cc5e587a10a2a))) (q (q (w 0x23ec3cf851515ce 0x1e4a010c0d9020a 0x23ec3cf80210392 0x8606c8775020a) (w 0x80c36d813b0e75 0xc9c0118029066a 0x1e6c0bf8b550a36 0x3ac00680f50ec2)) (q (w 0x843a685151a2e 0x24d46368d128053 0x19b40758d410052 0x1e4c2f680f5003a) (w 0x843a682bb12c6 0x13ac06c8515085e 0x146424489048043 0x10f4102856d0f3e))))))) (q (q (q (q (q (q (w 0x145457383750b3e 0x1d3406c8775017e 0xa6010879512be 0x5fc20885cd10f9) (w 0x228c5dc8489064e 0x2d0a075c7930f3e 0x2592075c0eb17da 0x15cc01480eb141e)) (q (w 0xf6c3c9851515ce 0x1d843cd854f01b2 0x1d842a78bad0e2a 0x15cc06c871507b6) (w 0xa63cd851515ce 0x154c1ed854f0b55 0x14540f380f592ca 0x4ee3b0879b0ae6))) (q (q (w 0x9c207ac0f50ec1 0x167c28c851b0c8e 0x3d407583750ada 0xa45eb85eb0276) (w 0x1454573857301b2 0x69c01087950f36 0x20dc6c740298f02 0xf1409d859f00be)) (q (w 0xa4224840117ae 0x36401087950ee2 0x69c28a8ae70f02 0x1ea436d873c8043) (w 0x1c63340298ec6 0x228c104818306ea 0x3ae28a8aed16aa 0xdea07ac44d0f2d)))) (q (q (q (w 0x2fc431413b866a 0xaa46b2898c827f 0x198c3d8417f8be2 0x245dc41a791f6) (w 0x183c2f28d8f0816 0xdd41bc893503d2 0x2b240d782a506a6 0x69c0bf85370a6a)) (q (w 0x14545b985eb0be2 0xaac2f2417f81b2 0x240f4840b0c1e 0xdd41bc8339126a) (w 0x3642298c8d01d6 0x145429b81af0a6a 0x24d44848b06840b 0x3ac1ba83790832))) (q (q (w 0xa9422d85150f22 0x5fc102866d0bda 0x14dc0d7853501b2 0xaac58341af8a2a) (w 0x7a400488770816 0xdd41bc89351772 0x145429c82310356 0x24d2102c45301b2)) (q (w 0x26640f38965072e 0x36428a80eb040a 0x24d41cb80ea840b 0x2664075c1e712ca) (w 0x10642f2420f8a2a 0x7a409f88770f4a 0xdd44518935064e 0x14e411881ab054a))))) (q (q (q (q (w 0x1d4c33685ed041e 0x5fc28a81af040a 0x2b220d5c0d90eea 0x31e20d7c5150782) (w 0x153c0e04205899a 0x1cac431420f80ca 0x4fc3b142578f52 0x95c3a68775041e)) (q (w 0x146428d832702c6 0x114c32788f30ada 0x8141bd84db0cba 0x6bc29c8185054e) (w 0x35043cb8bc90cba 0x5fc28a81ab1af6 0x1e0406c802117ea 0x1e5a09fcbf50f2a))) (q (q (w 0x2fd40bf813f08b2 0x1ec209fc7810042 0x11644b18793003a 0x6ac47d87948357) (w 0x3645fa817f027e 0x243209fc7810042 0x157461f8af31762 0x1e5a0bfc5150cc2)) (q (w 0xf0c11441ab88a6 0x13ec24c8bc506f6 0x55417141af8a02 0x7b43cb8319035e) (w 0x2b442b080270056 0x3645768b55102a 0x9e0bf851514fa 0xae28d8bcf03fd)))) (q (q (q (w 0x5fc0aa80d905c5 0x15842af8c8319b2 0x145406c86670056 0x183423a8b0682ff) (w 0x232c172812c835f 0x5fc28081af0816 0xce413780091716 0x15842af81ed1906)) (q (w 0x11343338cd90056 0x1e5c28a8a7d01b2 0x1e5a013c1ab004e 0x1e0409f8027166e) (w 0x863c087150042 0x32013c1a31845 0x335a015cd95106a 0xf1a06cc0bb016a))) (q (q (w 0xfac287413f8726 0x264c2ef804682ff 0xaec3a641ff869a 0x36606c8108840b) (w 0x30f424183cd06e6 0x2a6a107c4f509ee 0x218458542298962 0x740e4879e84af)) (q (w 0x2e2c3f98bbe84df 0x7b449485190a36 0x145456f858d0b6a 0x1f8c59b80ea84e3) (w 0x1454010829908b2 0xdec0048d2881d7 0x198c2f540099686 0xa9e33685ea854b)))))) (q (q (q (q (q (w 0xaa613680d10529 0x127a155c04d0219 0x16d428d42bb896e 0x100422484248633) (w 0x2d644e58a4e866b 0x92448c434981c6 0x2c5c0d180270b36 0xd24071816f16b2)) (q (w 0xd265a08652804f 0x4742f282e10265 0x82415b81ed0836 0x2d540218399095e) (w 0x17c3f0837b13aa 0x14542988d7b149e 0x9a08ec7a102ae 0x281408e4027857e))) (q (q (w 0x10bc22d827700fe 0x1dd208ec4eb020a 0x116c3d0811d004e 0x1cec2758105085e) (w 0x73c05140279006 0x27543f08b5316aa 0x13428a8d7b1106 0x200c085873b140a)) (q (w 0x7243c9815709d6 0x2bc43ba85f10f3e 0x1e840138ab9106e 0xdec25782b6823b) (w 0x35ec0ab8a0513aa 0x7243c988030a2a 0x2cc41b8ab90f3e 0x9c578811d0eea)))) (q (q (q (w 0x218452e40278f42 0x13a41a4411d86f6 0x4e409a41338b2a 0x2062578081026e) (w 0x1a3a09cc08b1421 0x10e20e4c5151012 0x5dc21141cf8686 0xd264b6874c8413)) (q (w 0x1e4a1bac96f1991 0x26b43a643498692 0x202440c43938f2e 0x2ecc3d08aeb0a2a) (w 0xe4c1a486110586 0x743ca42c38f2a 0xd2416183938f3e 0x19dc55342c38e9a))) (q (q (w 0x11e41738b2c8693 0x9cc58342e789ba 0x25743a642738c0e 0x179c0da82c31082) (w 0xf0e07b800c8587 0xa646cd84fd1311 0x17ac2f685150042 0xa7c5c682a2878f)) (q (w 0x106641185ea87d7 0x164220dc79708b2 0x10ee0f384258b3e 0x199c22c839b1031) (w 0x10f44bc80ea887b 0x1e5c20d80f311ce 0x106e2ca8b1a81d7 0x3ac3cb8459173d))))) (q (q (q (q (w 0x1dd2075c2c30e9a 0xa645e8443d9afa 0x2bd428a82c30042 0x2c02075c0f301d6) (w 0x116613e82c385e6 0x1ff223ac0ed0785 0x1d3223cc34d09ca 0x100c5a340eb81d6)) (q (w 0x165c5fd8c248933 0x13ee4838b5489eb 0x13da27ec1ad1321 0x19545d244938926) (w 0x22419281468a1f 0x27dc49489ec8a63 0x336066811b0a62 0x14c4096807b13ed))) (q (q (w 0x167c11a809e825b 0x394156409f970e 0x13f2072cb6b001a 0x8d6494830105f6) (w 0x146c31085b50cd9 0xa241468c25160e 0x14542f885eb084e 0x162c3f089cc8513)) (q (w 0x178c20f80ee89fb 0x10b41468b5481df 0xbf407786348adb 0x33fc4bb81ed0cda) (w 0x13f42b6841f0662 0xa242ed85e30806 0x14544f1898d035a 0x3be07285f10bd6)))) (q (q (q (w 0x100c2f887e10ad9 0xbf607280ef069e 0xbf428a82890a6d 0x39607280ef0096) (w 0x79c213828d1b19 0x12c3f089710806 0x2dac28a845d069e 0xa942f8856d166e)) (q (w 0x2cd41dd8b5a8097 0x2e7c025823113c6 0x2cdc5b5851508ba 0x2aba025c77501ca) (w 0x9b42c88b0703d6 0x8414c800d1092 0xd3c02340e58a2a 0x10743f0899301ca))) (q (q (w 0x197428a839b1146 0x2cdc57880210532 0x17ac25184a1092a 0x7b414381ae81cb) (w 0x16342da8ae913aa 0x2c1a077c90f0a2a 0x7ac1368405155e 0x162c6358591001a)) (q (w 0xa643b3888b06f6 0x3ba0d7c5150042 0x17c40d78af50b16 0x39457885eb0cb6) (w 0x19b46bd87e081df 0x3bc28a85eb1146 0x394258849d095e 0x5fa025c7750096))))))))) (q (q (q (q (q (q (q (q (w 0x2c245dc40e582c2 0x235a077c5151b3e 0x3bc2088597064e 0x12241fa85151b3e) (w 0x8414c87970f26 0x12c2f5866d0f3e 0x5fe3ca877515e2 0x5fc0d7cd910f29)) (q (w 0x12c3c9417f8096 0x19d419d853c8513 0x2e7c57880210532 0x12c0bf82a50eea) (w 0x2d520bfc7950512 0x1d82144c1810276 0xc9c0118a8d1586 0x2d540068b530406))) (q (q (w 0x30940be826d0a36 0x11c1a8844309ea 0x19746bd8ac91106 0x17ac010829915e2) (w 0x7ac2c842fd8a2a 0xddc583839d0c1e 0x14540068bb904da 0xd3e01082990a7a)) (q (w 0x146c1bb843b0ae1 0x110c1a781810512 0x19b429e81ff1676 0x8414c851505fa) (w 0x1dd402585eb15e2 0x17f426241ff82fe 0xdec1cc809e8513 0x11a04fc5151106)))) (q (q (q (w 0xd4459742fd869a 0x22e417e86270462 0x5fc0ff88370a2a 0x1dd457880210532) (w 0x2ba40c08a2a82ff 0x1e5c2f58af50b6a 0xa3413841ff966e 0x17c457a85b515d2)) (q (w 0x12c3ba81ff0bd6 0x2a8c138428d82fe 0x1e9433a833b13c6 0x14540ff828d0f62) (w 0x5fc59b85eb0be2 0x4c2025c7750096 0x7b45c581550952 0x2a8c487858b0b1a))) (q (q (w 0x3ac082845b1316 0x5fe3ba85150096 0x8414c8503078d 0x2d520ffc6670a2a) (w 0x1c145851b179a 0xafc0ff884902fe 0x1dd401082991316 0x3ac082845b0a2a)) (q (w 0x145427d417f8096 0x30841ce853c83ff 0x7fc0be8287160e 0x2c07783770816) (w 0xa6428a82bf1092 0xa2c31b40ef8042 0x9c645d8569094e 0x280c31985991511))))) (q (q (q (q (w 0x125c3128d0e851b 0x2bb4143828b051a 0x2f04138833916aa 0x2124005800701de) (w 0xafc28a80210532 0x2c1c23d814681df 0x2bb44c485010c4a 0x3419c826d02aa)) (q (w 0x14dc117822d04e2 0x31ac64683bf0b22 0x3bc6cf89e30a2a 0x3ac082845b0bd2) (w 0x8414c82bf0096 0x1b6c39f42718eea 0x274014801d0f6a 0x2d541938cd90046))) (q (q (w 0x8bc1db82710302 0x14dc5ee8765191a 0x367c4f18c6b0b22 0xa6415f85e901de) (w 0x116c28a87750042 0xa602580eb020a 0x72429e83c11b3d 0xa42f68bc90cc6)) (q (w 0x8414c845b02fe 0x12c3ba80eb020a 0xdca014c04b01ea 0x11343ca409d87ae) (w 0x138c44d40ef8f2e 0xb845b1417f8b2a 0x82402181771826 0x2b8a0e4c515121e)))) (q (q (q (w 0x6ac01442098bd2 0x26f43d040298096 0x12f432787a08357 0x176c1f98435096a) (w 0x122c412422f8052 0x1f82138c4f914fe 0x1654430842b09c2 0x844de87a1138a)) (q (w 0x10bc22d80e3045e 0x13ac02580eb020a 0x9c2117c7750052 0x256c08686d900a6) (w 0x256c3b5427187b6 0x26f43d08ccd04e2 0x1e7c01480eb0042 0x1dd411785e915ca))) (q (q (w 0x3ac082842f08b6 0x8be01484eb0096 0x1f409b8bc31251 0x4cc0ab837b095e) (w 0x6ac3ba80e30052 0x414217845b0042 0x1cec0a484eb0096 0x3ac014822f0296)) (q (w 0x6ae1048ae48267 0x9c31c81c90cd9 0x116c0d582bf10d2 0x13ac0758105085e) (w 0x4cc3ba804b0052 0x9ac17582ec804f 0x13f449481ed0806 0x243c57a88490b1a)))))) (q (q (q (q (q (w 0x8414c84490a2a 0x4ce014804b0eea 0x52405981530e71 0x24a41758bf10fe6) (w 0x223455f837b139a 0x1dd448781ed04d6 0x41422d8af50b1a 0xa4275804b01d6)) (q (w 0x176c4db41c98a2a 0x4cc13589290392 0x16343ba890f03da 0x2aa20e4c02915ea) (w 0x8414c81c90882 0x414099845b0a2a 0xa4275804b01d6 0x7265ff80288267))) (q (q (w 0x1cec04f897f008d 0x22e40e48243140a 0x1d843cd851515ea 0x1dd408281ab08b6) (w 0xa6407584eb0096 0x11e01486390042 0x16ac35c8555152d 0x8f412089a31ab6)) (q (w 0x153c57a81c90ae6 0x1d843cf879b07b6 0x11e02380290042 0x1c586409f8266) (w 0x228c5dc85e91906 0x1dd41bb84dd18f2 0x1e28a804b0892 0x1c1bd8a3103fd)))) (q (q (q (w 0x165c49487951af6 0x1dd4014802715ea 0x2362003c09f0f42 0x35ec2cb80070caa) (w 0x27c3d0802915ea 0xa404f87a1199a 0x5dc18c8af4800f 0x1dd443480290a2a)) (q (w 0x116a04fc007004f 0x4ce07188c918c6 0x320d5c3050cd9 0x104336835110b2) (w 0x165c62b853903b6 0x2d640d1822b0b32 0x165c0d540418266 0x2bd2099cb590522))) (q (q (w 0x3ac08285150082 0xafc01484eb0096 0x27c003877510d2 0x4cc07f88c8800f) (w 0x38c22d409f8bc2 0x8cc0208b59013e 0xafc434802715ea 0x12c3ba80eb020a)) (q (w 0x9e003802909d6 0xdea020caf50051 0x38c18e81570102 0x16543ba82331252) (w 0x832025c041000e 0xc745028957028a 0x72411c82430e76 0x12c55187610f36))))) (q (q (q (q (w 0x19242ca85ed1106 0x9c01484eb0eea 0x1060208515000e 0x9c02080470f41) (w 0x1e7a020cc0b004f 0xa43ba8c010e6e 0x9c02087a10616 0x298c2184007800e)) (q (w 0xa63868ba4804f 0x1062018605160d 0x9d402088df13a9 0x11e20282728083) (w 0x1c13b807f0f29 0x3662025c0eb020a 0x12c2248661184e 0x44c22082308103))) (q (q (w 0x12c04085151372 0x79c4108424813f 0x15a45768965072a 0x8414c809f0012) (w 0x12c224800704ee 0xdea004c0810a2a 0x16442b4859f05ce 0x9dc010829912ca)) (q (w 0x7ac0f48515000e 0x10fc438847c813f 0x101c17382eb0462 0x20400486070a2a) (w 0x102413941138096 0xdec0ff8179001a 0x2404f8c4f0226 0x1e4a004c0810096)))) (q (q (q (w 0x22b44c640819242 0x414004897f013f 0x3ac010800704ba 0x260258449089a) (w 0x2a43f0404b8bd6 0x102089c335001a 0x167c1a981eb0016 0x32020c5150462)) (q (w 0x2340f681a9008e 0x8414c80410b32 0x2461f800704ee 0x1066d089b90a2a) (w 0xf1462789430225 0xb146d080410802 0x195428a85f115ea 0x8414c88cd0096))) (q (q (w 0x1c13b80eb020a 0x27a020c7930012 0x1c010825d069a 0x33a457b81fe808f) (w 0x2e1c397800d081a 0x2bd4023823100ea 0x313c28a88370082 0x9dc0108299058a)) (q (w 0x3ac08285f1000e 0x2c1a04fc009187e 0x27c5768621015a 0x1d4397800d0812) (w 0x313c0238231170e 0x20dc57a8515187e 0x8414c85eb058a 0x242f8800704ee))))))) (q (q (q (q (q (q (w 0x1fc3ca80eb020a 0x3ac003810504ee 0x7fc023837a8013 0x4140d388b915ee) (w 0x3ac003804104ee 0x2602580090042 0x10612e84590541 0x1004224847904ad)) (q (w 0x12e004879e808f 0x3ac45183270101 0x1d628a8009000e 0x1d40ff8179165d) (w 0x1d84244840d189e 0x1c07585a30c9a 0x17dc470887c80eb 0x1d43cd8bd50f42))) (q (q (w 0x2fc010825d0a2a 0x12c00380eb0912 0x2a442f80ce8097 0xf141628c4f001a) (w 0x100402385150be2 0x8414c87930892 0x1c13b80eb020a 0x33c00640478096)) (q (w 0x2cdc5dd404b9b42 0xa6422685f1058a 0x41400382770042 0x71c3d085f701d6) (w 0x1d4252804a80eb 0x113459d85f1058a 0x11c3cf85150f2e 0x3ac08280210532)))) (q (q (q (w 0x1e54004800704ee 0x11e2c38c028013 0x207a025c343167d 0x1c010842f04ba) (w 0xdea003c5150012 0x39428483b9099a 0xbcc41f861a8013 0x1d605f87928043)) (q (w 0x11e12e8777008d 0x9743bb858711b5 0x20615f877480ff 0x16b42d983811931) (w 0x101c26f8120813f 0x1c2668c8a8153 0x3962aa863a815b 0x19fc075c6a304b1))) (q (q (w 0x48625783348227 0x216a099c8bf10b5 0xcdc4be4145978e 0x17142fa88c6834f) (w 0x27cc3ba41ab8c96 0x7a65208cf48393 0x10a20f5c9c10ee9 0x2ec08541ff8bb6)) (q (w 0xc3c126420980b6 0x27946ad8ce10986 0x8362fb86f11346 0x8be2be8a2f0b61) (w 0x3212118c8611945 0x1f6c3ba42338bf6 0x38e0718774849b 0x330212bc4e71525))))) (q (q (q (q (w 0xcc421642719812 0x3543ba4273895e 0xde426e8ac681ab 0xa1e07d887884eb) (w 0x2d82136c26d0ee9 0x196c592428b9812 0xafe19184e0851b 0xb162be8a2d0b61)) (q (w 0xbc4170c25f18b9 0xc5a173c5f712de 0x274a175c3410a8a 0xf6c5ec42ed83f2) (w 0xe141ea836a85fb 0xc061808774860b 0x1dd20b7c16f0ee9 0xa4c3ba428f851e))) (q (q (w 0x5ee0bd87748527 0x1dd2148c2910ee9 0x3743ba42b5856a 0xa5614a877481bb) (w 0x1dd214bc2970ee9 0x3243ba40df81be 0x34606887748193 0x1dd20bac1750ee9)) (q (w 0x9a43ba42b18562 0xa16142877484d3 0x1dd2135c26b0ee9 0x5dc3ba42fb85f6) (w 0x5f60be877482ef 0xb220c0c1810ee9 0x9dc16342c984ee 0x60e13b8182858f)))) (q (q (q (w 0x1dd2184c2770611 0x9dc04843179252 0x2be05787748123 0x1dd218cc8a90ee9) (w 0x272c3ba434f938e 0xdde504877486a7 0x1dd21c0c9b10ee9 0x29b43ba43958e66)) (q (w 0xe6e54a87748733 0x1dd21cec92f0ee9 0x23243ba43b9947a 0xf1e41387748783) (w 0x1dd2202caff0ee9 0x1aec3ba4409916a 0x10465c287748817 0x1dd220ecb670ee9))) (q (q (w 0x10c3ba429b8536 0x107e4fb87748087 0x1dd2047c08f0ee9 0x2b943ba4425958a) (w 0x10ee59487748863 0x23ea21fc77b0ee9 0x11443ba444184ee 0xb8e13b82e28887)) (q (w 0x1dd2100c2010ee9 0x33fc3ba445188ba 0x117656f877488b3 0x1dd223cc9170ee9) (w 0x9dc15b447b95de 0xade29d877484ef 0x1dd223ecaab0ee9 0x2a943ba44958d66)))))) (q (q (q (q (q (w 0x12765de8774892f 0x1dd2211c4230ee9 0x243c3ba42a98552 0xb0616087748943) (w 0x1dd2066c0cd0ee9 0x8d43ba412d825a 0x128e1f680a2846b 0x129e3d580070f4d)) (q (w 0x19043ef83af0989 0x2d441b444cd8bee 0x21cc14144df874e 0x152c39444f58182) (w 0x70c4d4836889f7 0x140618685bc89fb 0x157c2e4838d0a41 0x142605d8d788a07))) (q (q (w 0x330c1688a2d1995 0x279464d8c5f0b5a 0x14ee2fb8ce11346 0x14f63298d2d0ca1) (w 0x153e253801d0f65 0x15b6305826b0bc9 0x161e18b898f083d 0x164613582fb0529)) (q (w 0x16662238401110d 0x24fa2cfc3530a39 0x14c418b45bd88aa 0x36c156412d825a) (w 0x14c60aa8c2c855b 0x8322e2c93118a1 0x2e4c4f2420d9796 0x181e2ae8a768bfb)))) (q (q (q (w 0x1eda307c42f0c45 0x40431146219882 0x1e7a312c6210f02 0x189631286278c1e) (w 0x6ba319c01d0f3d 0x1e04206879f0202 0x191e079874c8c6f 0x189618786370c49)) (q (w 0x248a31bcda11455 0x4340a485070796 0x2b3431b876100ca 0x264c26a81fd0676) (w 0x1c3ce8401088e 0x47e203811e8c6f 0xf544ee831f0245 0x48e1fb83f9079e))) (q (q (w 0xc9c19681130085 0x44e1fc812306c6 0x96434d86a70fb9 0xc9c196804304ba) (w 0x148c3b08113082a 0x1c3ce854b186a 0x19e434b814e8227 0x44e60181128247)) (q (w 0x1de418f8a7b0f3d 0x248c23c83cf05de 0x103c02187610596 0x4141a8833b064e) (w 0x2cc003879d0f36 0x125220ac0b7017e 0x118c3cf837b00fa 0x58459183731aa6))))) (q (q (q (q (w 0xd8c39d83cf07aa 0x1a8433c8415135e 0x2fc059854b069a 0x1e7408980b7017a) (w 0x1e0419d879b000e 0x324a20ac6370f26 0x289c10b82d70482 0x63415182a10386)) (q (w 0xd9c19380430ec2 0x2fc05e841500a6 0x1e0431b87930226 0x1e743cd854b0676) (w 0x5946a14043800e 0xb5e1c485588227 0x230220ac2c51aa1 0x18bc31888710b36))) (q (q (w 0x88c44c44638c06 0x8f42d88223843e 0xb5c66346318a9a 0x8f438942d783c2) (w 0x100e201837a8c93 0x198e2b0817d0a41 0x2e0c47f8b5f100d 0x1a3e05d8675897a)) (q (w 0x17162a3818f0b89 0x15dc1a389810865 0x12f442144338976 0x1a8e57d816a8d43) (w 0x2242359c65f1639 0x5f414a449f893e 0x104403b8a728d77 0x1b6e11186408db3)))) (q (q (q (w 0x1f82378c4af1561 0x182408f470d89c6 0x1c4e1ed8dae823f 0xd5238ac3cf0b55) (w 0xd5622689951472 0x15d41628c3119e1 0xca41e983628e57 0x14145818da88e5f)) (q (w 0x33c2399c5db088a 0x340a39bca2d042a 0xd521d2c3a5199e 0x2bea1aac00706f2) (w 0x6c0b583f70652 0x2fc33d8413082e 0xa8c0c98a1886f3 0x30437641938efa))) (q (q (w 0x27c462383f9006e 0xca4314872f082e 0x223c67340c187b6 0x1a0e34182948c53) (w 0x357a376c5511a9d 0xd0444b472f8776 0x1cf600e86228e73 0x8c236dc30f0db5)) (q (w 0x130c174423181c2 0x34c2174c3a70afe 0x1cfe07189e10cde 0x1d8200fc01f12f9) (w 0x240c30e47639892 0x23e04787608ecb 0xc220d5c47f0355 0x122448942df85be)))))))) (q (q (q (q (q (q (q (w 0x31c401a87dc8ecf 0x96434d86a711fa 0xc3c11d8d18806b 0x14dc63085388d4f) (w 0x10e02187968ed7 0x1dc61bd813b15a9 0x141e28383271155 0x1d8201ac25d0069)) (q (w 0x7743b0417782ee 0x324136829283bb 0x1dd656586528193 0x2148c5dd0521) (w 0xe9c39a477b8a9a 0x66c00047358986 0x1ac3b0419b8fa6 0x15262a48c9080d7))) (q (q (w 0x16f23b2c76511b5 0x7643b045bd81ae 0xb0e16188fc83b3 0xd9a3bec3fd02d2) (w 0x17400c83051112 0x21343b680c50d72 0xfec34382f10efa 0x28342a885cd07fa)) (q (w 0x1bba343c25d0eee 0xcf41ea85d70bf2 0x63c1b3836b0dee 0x1bde02e8a650032) (w 0x184c37783d50185 0xea45fb85f70bf2 0x19e44cb8437139e 0x1ae41d9872d0dee)))) (q (q (q (w 0x1db44598cad0d6a 0x1ddc5068551109a 0x1fdc550461384ba 0x1cb40db85d70bee) (w 0x1ad41d98c190dea 0x1bde0b4825d0e42 0x29bc2aa84651a95 0x331c05288db0c3a)) (q (w 0x97450682f10bf6 0x8f41af81c2814b 0x29437b8631030e 0x9743bb85510682) (w 0x14da052c1690d0e 0x29c2396c5351292 0xebc53c477d85a2 0x1ea631287088f23))) (q (q (w 0x2a0a3d5c5551429 0xcf439a47db864e 0x2b5c32683788e6b 0x19ec1598c1103ee) (w 0x2d8408547dd817e 0xfe419486f30fc7 0x104c20b8b0515ae 0x197c5ca47f39822)) (q (w 0x201e3308d308ffb 0x2a2404c0070f31 0x197405640a98c1a 0x153e4d2854e815b) (w 0x47240ac65f108d 0x1c556411d81c2 0x1162c68044903f 0x299a2a1c5430c91))))) (q (q (q (q (w 0x196421d4649800e 0xae0a9802a8877 0x1cda004c1610011 0x1c29e42198432) (w 0x4b60a9812c8a7b 0xba22c3c1530b0d 0x5a439042e9868e 0xcae2a2832a868f)) (q (w 0x1d82390c6111365 0x9443b0424f849e 0x5c60b8876084a3 0x1d820b7c16f0ec1) (w 0x9543b042b98572 0x92e125876084ab 0x1d82124c2490ec1 0x1cc3b041cb8396))) (q (q (w 0x1c6038876080e7 0x1d82037c06f0ec1 0x5d43b0406980d2 0xac6158876082eb) (w 0x1d820d0c1a10ec1 0x6a43b041a38346 0x5ce0b987608353 0x1d820bcc1790ec1)) (q (w 0x7443b041cd839a 0x6960d2876083a3 0x1d82040c0810ec1 0x74c3b041d583aa) (w 0x76e0ed876083a7 0x6c20ebc1d70ec1 0x6d40c141b1836a 0xb2e0da82ca8307)))) (q (q (q (w 0x8320dac1b5058d 0x44c64d420d8002 0x5dc28e411385e6 0x1e040d2800c858f) (w 0x12ec50f8ba68e6f 0x1ddc2e58c190446 0x63c4d0854918de 0x151467b8341140e)) (q (w 0x8b40d8476184ba 0x208615c85ec845b 0x23fc69a83ab093d 0x17dc25e8cc51796) (w 0x127e217873c8757 0x31120b0c16113ad 0x208e01c83410412 0x2ec08580130501))) (q (q (w 0x209e2b08ae8904b 0x1e4127806f0145 0x128e12a84a2906b 0x20fe19285970a79) (w 0xc740a183011229 0x107a09ec0df027a 0x37c0bd84970b36 0x26fc44a867e8287)) (q (w 0x94412581ec9087 0x1c562bb8714908f 0x1bcc37283cf0c75 0x16c0298b610d02) (w 0x21661248ab29093 0x174421b852511f9 0xf541e786f290bf 0xc9c693836b0cf2)))))) (q (q (q (q (q (w 0x42c05980b5085a 0x1d3a431c20900ca 0x153a434c75900ce 0x1106217844100ce) (w 0x1e622a7c0b31391 0xdc08548738c6e 0x1004271880c90ef 0x2ccc143897c89c7)) (q (w 0x1c13a84e31662 0x138e3df82878802 0x252a057c337015d 0x4823dfc51502f2) (w 0x1f02090ca9d0662 0x5dc149480d97a6 0x259c070800c90f3 0x8c00f42298452))) (q (q (w 0x214c1368878803f 0x7740d981d890f3 0x10260bb84088367 0x21f600d80191099) (w 0xd1a309c6870c25 0xd1e42688db05e2 0x10d2441c2f11b45 0x16aa1d4c4370752)) (q (w 0x6e2443cbd9192e 0x339460b48899732 0x185428a893c9117 0x226e1c48cb4912b) (w 0x2ada451c9511319 0x93c03d88a980d2 0x28dc4388b769157 0x6b41a8886c90e3)))) (q (q (q (w 0x21b61968a24835b 0xfc0f6816f03b9 0x12d42a4403f8342 0x171a456c341112e) (w 0x26ea2e3c58f0fda 0x2fbc49b48af8346 0x17644238519167a 0x157442887ff05ca)) (q (w 0x5fc2d78ba485cb 0xbbc650417f89a6 0x14ce05f88510a66 0xbc0c1474b8e96) (w 0x60e0bb8520805f 0x21462698a6b16dd 0x162452588ef044d 0x7b40b98932916b))) (q (q (w 0x1944305837b0b2e 0x232628a864f18f2 0x752465c18f0545 0x269c1bd403f807e) (w 0xe3e223838f0bde 0x17541fd850915f1 0x17bc4f548cd8fae 0x209e0b988268bdf)) (q (w 0x8e4050813f0131 0x16762b9859d1072 0x20e623f88c10c69 0x5cc03d824f0421) (w 0x15ac0b9851a91a7 0x1c6038800c91af 0x2fd43fa406b80d6 0x237e5d087ca91b3))))) (q (q (q (q (w 0x23863c180010f09 0x33f247dcbf511bd 0x3cc46f48ff83e6 0x240e0bb81d291bf) (w 0x1f2a0b7c16f0849 0xaac2ce490581e6 0x12246b942ab8ca6 0x1fac3ee88bd120f)) (q (w 0x1e4c3cc879b0e9a 0x1e5c47d825d11be 0x96c0ba82948fbb 0x3fc14f83c1001a) (w 0x22f6185817581f6 0xebc1d2855b0e29 0x25cc23284c90e3e 0x1c141ae85b909f2))) (q (q (w 0x1e6c1ed80010f32 0x1bc515435d9742 0x1e6432983a58b3a 0x1de445e855b8f36) (w 0x34041c045b98c06 0xda430e834505de 0x2dc05e810713d2 0x122461587f302ee)) (q (w 0x1cec2dc86710f3e 0x1a241ae81490296 0x1e6c3a687cb07b6 0x2e8431c87930f32) (w 0x1f742f388df11f6 0x2d34565844486bb 0xe0632786510bb6 0x194a1aec35d0f2d)))) (q (q (q (w 0x176412b831d0b6a 0x139c16381830cc6 0x119e23384688307 0x92c01f807103b9) (w 0x32406a84250b22 0x32064c17710a6 0xdec3b883ed1902 0x5dc0c18cd914e6)) (q (w 0x21c41ae418384aa 0x11a63cc85450f96 0x24122dac08b06f5 0x105a2dcc7990a8a) (w 0x2fc33d87670d22 0x28140c146638912 0x198c401873b01f6 0x16e4230874d04ea))) (q (q (w 0x15143e584690f3e 0xd742f387930f32 0x1c5c59041838f2e 0x1c4213ac6030cb2) (w 0xd760c185e701e6 0x174c4b78ad70d45 0x345413f82830b9e 0x3042234c93909ea)) (q (w 0x13d656b87150c2e 0x14bc1ac88d50a55 0x326404f85ab042a 0xde4242861709fe) (w 0x220c23482f309ea 0x2fc13a879f1272 0xd743cc879b0e9a 0x45204fcba10306))))))) (q (q (q (q (q (w 0x3540af80f700e2 0x1c60768853089e 0xdea06ac0ff0781 0x3204050807d010e) (w 0x4b40378140810f 0x3ec26980ff001a 0x1c6038874c81ef 0xd1419f80b7063d)) (q (w 0x1844d783690216 0xf0407b873b07be 0x10ec3cf8d1501fe 0x1c43cd87991742) (w 0xa8447f89de80e3 0xa5439d825b07be 0x18e407f83c101ee 0x1e040bb82ef0f36))) (q (q (w 0x2e8403882ef011e 0xbbc047878102ea 0x60c2f3871100e2 0xb92038c793013e) (w 0x23e32f8a370b5e 0x197c35984e106f5 0xdec1f18b6c813f 0x3de32f81770a06)) (q (w 0xf8c2c781ab1029 0x554298811f06f6 0x9440a0c4d30cbe 0x5bc20f417584ae) (w 0x23c388416f90a6 0x5d43cf408f8bce 0x1c432f8711011e 0x752038c5e70306)))) (q (q (q (w 0x21f420b408f830a 0x194a0bac0bf006a 0x4442641838ae6 0x4643e89f10026) (w 0x19141b4838504e1 0x4e1a083db0866 0x2264127818503a5 0x234a0d5c30b063a)) (q (w 0x178434141d38ad6 0x856290851b064e 0xc9c56942718aa6 0x12240ba4275925a) (w 0x9c6177827082eb 0x2af464c88c50b59 0x9f405d82f30c2e 0x9744268c05195a))) (q (q (w 0xbcc593431f8a7e 0xd6646d884d1106 0xef4108839107e1 0x27ea108c07b0146) (w 0xc9c67189ff0182 0x154c41c851909e6 0x14f42b98cd10b56 0x184430188d7063a)) (q (w 0xf6c41f85150a46 0x19c469588c88183 0x10bc27385e70182 0x1c428a86850f02) (w 0x3063cb882d0f36 0xd763cd854b0f95 0xa645fa40c18182 0x3061ae80c106f3))))) (q (q (q (q (w 0x6f20bfc65902fd 0x34c25485390a0e 0x5e447e815f030a 0x113c23a817f00d6) (w 0x1e6c2a584d301da 0xd2069c5150d0a 0x148c069874d104a 0x304038878104ba)) (q (w 0x34c36780c081a7 0x179c06087110202 0x194c41388f28183 0x97414e830b0d12) (w 0x1854457818512a6 0x3042c486390a2a 0x21bc6a440d380e2 0x30403880d30f2a))) (q (q (w 0x22d43428b8e8183 0x197c2698b190bb2 0x3a403540d398f6 0x5d43a8406b822a) (w 0x5d62a5875681d3 0x242a0bfcd6d0f01 0xa4a0dec51502ee 0x22bc49281ed04d6)) (q (w 0xe4628a84a102ee 0x7b221dc26b051d 0x1374203856d107e 0x235c34288bb06f6) (w 0x1c4060851502ee 0x93c05144078f3e 0x1c2051c15300f6 0x11a624480c1037a)))) (q (q (q (w 0x101a254c4890379 0x107a203c79708d2 0x11a628a84a1115e 0x138645785d90ee5) (w 0x1c420380c108d1 0x30403884a90726 0x1cb43c343938f2e 0x2de2203c5151ada)) (q (w 0x19645bf85af0052 0x3162014c39300e2 0x6f423f8155124a 0x146c28e83970ae2) (w 0x304038851502ee 0xa61c980290f3e 0x185407b81cb0721 0x304038802918f6))) (w 0x298726 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,220453289377796),(3,2040039),(4,9445881507354093748369),(8,4169432588349610565637),(9,2535603291982036226585181542866969),(10,257522661221307960915172458512),(14,16979255381),(15,972895731307323525),(16,563017027187785773),(18,66498447197157976790220944),(19,1842018979590438937),(20,1148534461332889640),(21,990909028627521670),(23,887303695665373225),(26,30830744594392693826854916),(31,56221839806623085169639464),(32,37780961243518592415318020),(33,72544072541023137801437209),(34,8892371079507343696007),(35,4611947257445902262297),(37,97926828703411642344464388),(39,508963937195270151),(40,69827377356839),(44,238713322386694149),(47,9408970005357451133102),(51,139102516093015),(52,79723788034088),(53,7969822190145161560104),(54,139104932995124),(55,79723788017704),(56,1148544363044741160),(57,84122371432488),(58,116551789518869),(63,37781145733485025370120217),(64,136901613223976),(65,8191327264457342091428),(67,65894131807253458274287751),(70,9372026980363782176934),(71,828759099465596967),(72,100067571884085),(73,77077802691065268636467366),(78,1837518131426869265),(79,1148550411231789246),(81,936843839980765224),(82,1393961290350863898657256338555434745291120664),(84,120960977658043),(85,963870386218532998),(86,1148554810285105371),(87,968391028141760564),(97,7423673909982550660257605707481129),(98,3099161102320341663748),(99,3099287203109908037636),(100,132501419229224),(101,117108257235078),(102,9408839364679943987252),(103,120960776315027),(104,117107988783156),(105,1148550411634614487),(106,14429626420),(108,224853684912153),(110,117108257234996),(111,10000310324),(113,14295408692),(114,802222928558244485494326558790),(115,141304224686200),(116,35559932123022095662882227213973233704),(117,122104643975297196517171204),(119,136903761068118),(122,136903762042976),(136,16108011625),(137,38388006927186405009727496),(139,1144046254868324437),(142,981903480318443653),(143,140202833830103),(144,136904164696277),(145,3541923490836615577604),(150,9408839361381476212788),(153,1121517267924459717),(156,7637744775168665985160),(157,119860593467525),(158,140200551424052),(159,1080995317242536077),(160,9408924968811555586173),(161,9408771823880813715508),(162,616560638417257469747286384743),(171,17114554581),(176,8892344050210917417096),(183,1148513572759175208),(184,95118829854760),(185,11611185192),(186,1080947481573662744),(187,11073388584),(188,11074052136),(189,101166680678452),(190,11611185204),(191,15502590004),(192,11074052148),(193,1148555358832672879),(201,2287671014957313785863),(204,38085000704551694606196761),(205,9372063008604333727829),(206,27204041017110589860069415),(207,123703179010133),(208,96218475716648),(209,127005338427432),(210,100616522227752),(211,972895731307413637),(212,127004801294376),(213,5172487397642821860797395763634216),(214,77078282306407335250460807),(215,16980295892),(216,819750800901324841),(217,69520023849405603923410984),(218,1116994424627699753),(220,237713202851774116047855476780),(221,463918594938707993),(222,8522958762590473715752),(227,140204444491991),(228,959382182504931380),(230,101716033871912),(231,6308945927),(232,101715899654184),(233,1139514071428767784),(234,828759099600830504),(235,792724804889280552),(236,828753601908244520),(237,828759099600601128),(238,828759099466383400),(241,174830805049398),(242,220455974060076),(244,4169432579004298616879),(245,846777896961876020),(250,279807698175818431620207411216),(254,1013431976379195590),(255,1130522268021588116),(256,8117526774614708133940),(258,136901614297112),(259,6494042131851214160008),(260,3556974597),(262,314474553374970580061811040311),(263,4612122919271846379545),(264,4868332958840008307124918316834952),(266,8707709969686982205492),(268,572014334193311791),(270,30239925592079),(273,61026586763311),(275,9408970011955728621740),(276,9335174016365934321798),(278,860287595594170409),(279,4685981958661032509487),(280,118211795861637),(281,4612127419023585878035),(282,77077544414117043821928500),(285,572025875844210733),(287,7674732831760427630725),(292,97318524297256),(293,132503030849576),(294,123709488275508),(295,97318390079528),(296,132503030833192),(298,132503030603816),(299,1153061708514386092),(300,88254721026087579625398276),(307,391858251249393671),(308,12282388532),(309,12550823988),(310,12013690932),(311,436896998315434009),(312,6051022999119355945012),(313,118761551667348),(314,738659064540209212),(315,76171182140351087295758389),(322,103916265431092),(323,1148554808674410709),(324,38387933104204405648506956),(325,1787985682753593353),(326,1148554810352066750),(327,846777896962129972),(328,1130506872912248884),(329,828760198978109492),(330,846774597487591476),(331,846777896022474804),(333,77077913330979720786182196),(338,139104932864216),(339,9372081033455855206616),(340,959370085729984564),(341,1563332545817874441690309526166356162934242922670917419033),(342,990910679572750469),(343,1085487370991141009),(344,101717106917416),(345,414377898989232148),(346,136901614297140),(347,1013430326977044532),(348,136901614297128),(349,6510305367),(350,56630687809591),(351,140754602909879),(352,1153058408301273140),(353,37781182613461273589989380),(354,4686022496006152257583),(355,124257967702056),(356,1116994424628510773),(357,1116994424628510761),(358,20937612838342158098752097202355773458),(362,2662693),(363,13429792697192867651637),(364,79171347030041),(365,47832447131655),(367,1135012122142801973),(368,18136064248735107538690054),(369,76170443977821176980406325),(370,77380587593328784234414120),(371,314474553079579449162203340806),(372,572025879065714767),(373,572023680042459191),(374,38387859393793699971702821),(379,17114587340),(381,12685107252),(382,563012082338209833),(383,77380661366797579128127543),(384,12684992564),(385,38387859393796452441759781),(386,4612235519711314026504),(388,1135011022429847605),(393,140202699579596),(395,12685000756),(396,139100905914420),(397,140200551833772),(398,17114325164),(399,170161290326072807555842582317547299045401),(400,1085498917339742412),(405,314474553374961569013124489260),(410,1121517267924459716),(419,37780961243521341529948178),(420,30830781591473526803578884),(423,1022420481855488052),(425,1022418281489924148),(426,136904298946775),(428,37780961243521341462839300),(429,68725852823612),(430,131955758366841),(440,1787958190802116614),(441,224306412503116),(442,2535603291982183741980529763196974),(443,1139529467276443700),(444,1761463),(448,77380661330763833635692734),(450,68727664648261),(453,2535529008627396288674104045092910),(455,9445818456958974992544),(458,66498890031595289398247476),(460,990910129817288756),(461,9445881516150320767028),(462,77380587498732847335899188),(463,596753597899371894327016530065),(465,468430991934496847),(466,2676414771986299865085485774600807752089075752),(467,69827377635407),(468,5839142991),(469,4686036006255144476759),(470,4685981958110806728745),(472,9482765964655509372982),(473,224854020571180),(474,69826572378191),(476,1139542110049198132),(478,7637744768020833730696),(480,10000318516),(481,118207768838276),(482,8523413694331284504783),(483,8302025742199402209332),(492,9445881440825787473975),(496,17531453724441157293981700),(501,279253416419860484),(511,14351972260597132320786),(513,117112150016204),(514,101167016222772),(515,8781690633751414628404),(516,828762946682650664),(517,990910129816936500),(520,1148550408010080308),(522,172884214058004657791356654391719614857274),(524,139104932790368),(525,9445881510652964102334),(526,139104395993140),(527,140199410892852),(529,8006846298077017702452),(530,828757999954894900),(536,139102516609076),(537,4169432591650964299855),(541,846779546632224820),(542,534855084593248318369779728436),(543,117110337478708),(544,9334737114967692730421),(545,136903627317300),(552,1017930623573082164),(556,1017911383931650100),(558,132506319167540),(561,140754603188460),(563,53882311630898),(565,3542193743102302847003),(566,14757823148216879308818),(567,11678351515),(568,36876001039406278252265522),(569,15436030057),(570,14429659268),(571,132506654974148),(572,846777894948618292),(573,959367887646138420),(574,72846562344937013403631668),(584,572019281995685929),(585,307038449625372706996845379616),(586,9335065899184054960180),(587,1130504672546816052),(588,120411020501140),(589,1139532216055480524),(590,950360687451996212),(591,16979533911),(592,132506654711860),(593,72845344517507293060857896),(595,116556286443604),(598,1148557009375371469),(601,1139547611097366716),(610,3542202753600629358668),(611,1639371844329447468),(612,4649007398023202455628),(614,38388006891177951707627582),(615,314474552489441285133971152949),(623,572025879132758024),(624,9408924972110560223272),(625,77077286114673363073826912),(630,1842001386330562566),(637,66528037117969),(638,589329282504320495348472946696),(639,37782363340203724858834988),(640,314455812589526081664652034054),(644,238718270792998917),(647,1148557009912316124),(649,26106183779),(660,9408965495159814340742),(664,1153054010859307213),(665,77380587593326026394345497),(669,4686036006805437251688),(670,77077876509571710413684926),(673,508963388110790697),(676,463922444504588329),(679,1013428127954141205),(685,23295470264820373679553121824575620754665577775144),(690,1153060609002799278),(694,1148542163887808564),(704,4685941425712012869679),(705,7231862348606625349765),(707,9408830365177337749556),(712,102815344263220),(716,8302025744948517314766),(717,140204511453359),(718,326710787595983853626409625164066079957072),(719,882806693041438772),(720,5152328798668263857952305454391436),(730,119860458823823),(731,544974042382540825),(733,139102583955577),(734,123709353820313),(735,1148550411634614478),(738,4686017986907825692713),(739,77380661380300130934710448),(759,77379554494590914934702240),(761,1121528813467402393),(766,314474552969038610054706028588),(768,1253430),(771,1139543211977121980),(775,139096341798996),(777,20771641885502098480616574748557869080),(778,140203907670182),(784,138546787303478),(785,139102583201876),(786,572025330517663791),(787,68177841807444),(788,14647129172425581174790),(790,9445746396616225120416),(792,36574175367821401210085417),(793,8322211925),(795,1040455223410860057),(797,11953958580309893677126),(801,572019281593229374),(802,508963388580823108),(803,1761304),(804,77078319285472674971369662),(806,46732801286169),(811,1148557009375445212),(825,213856219611140),(826,4685909891718528172036),(827,216055242866692),(828,218254266122244),(830,213858904293420),(831,222652312633348),(832,224851335888900),(835,20771641885502098480742676638441218072),(836,14967038078),(837,27203967239144241109204998),(839,314466089639593440526574231573),(844,3318049),(846,3219749),(847,3252517),(848,69826371133527),(850,3350821),(851,14905541237433698803765),(852,14462706751190205792262),(853,3252519),(854,283758665985802284),(855,57180846399558),(856,216057927548972),(857,1148550411231813822),(858,217707194990636),(859,216060075294796),(860,222105241501740),(861,846774598091571252),(865,3350833),(866,220458121805900),(869,38387969849055071787474988),(876,77077913263409231419187252),(877,572024226576769071),(879,3219781),(880,3252549),(881,3318085),(883,3187015),(885,3252551),(886,544961945942671367),(887,222657145061452),(888,7859236316688711581841),(889,217709342736460),(890,26643054691),(891,11419241675325809988081166678840985017983135195173),(892,27112816739),(893,257520848127757985293758201926),(894,490926998093725742),(895,3187055),(897,66526292647977),(899,3318109),(900,572024230469156911),(901,76473708756679523212951740),(902,9408843900169972523205),(903,65289853454961072554352700),(904,136354543091924),(905,544997684701659233),(908,572019281996030039),(912,72544293924448577694703738),(914,468427693399597064),(915,1787976885586771972),(916,62129386627089),(917,4685981958661636489263),(918,1071983720074502199),(919,127008761323727),(920,117112149426308),(921,5192918373956085552022920720220375),(922,544757998046270071656327864399),(923,752181410978512936),(924,633902377325937933077214322729),(926,139102583201879),(927,76776124715054913040326708),(928,140203907670151),(932,1499268),(933,5192923329040604049862136034672693),(942,8523571287),(943,4685977453961893568516),(944,2555893131643738328004791447756841),(945,130857387352104),(946,534854480019374285745644036149),(947,563009333559468052),(948,1135039055815188585),(949,9408879933364970504326),(950,3837170492802037260324),(951,127008694264021),(953,1148555359436914863),(954,77078245408419438105444486),(955,562979093835259945),(956,16980090932),(957,544997683157966889),(958,69826370838587),(959,633902377325937933077214445623),(965,15053106167432971141196),(968,33854018585813373099032620),(980,4686031508154350444591),(981,38388006967746843095203917),(991,127007888285736),(997,117661972242536),(1003,56631157776466),(1004,1139548160517644476),(1005,108310284689493),(1007,69827377741886),(1008,119861063303365),(1009,218254735998994),(1010,563009333223923780),(1011,9408879933364500881543),(1012,382838957635182617),(1013,382838957366747161),(1014,9445881502405955821775),(1015,468430990793433126),(1016,6912983127),(1017,34155954861285006192615444),(1018,139102583201896),(1019,4612240023311276949550),(1020,572024230469492798),(1021,77380661420770947412713542),(1022,1148554810352214229),(1023,1153060609606951132),(1024,69825901322327),(1025,6509764625),(1026,1040401338749927479),(1027,1139547611097374772),(1028,2039910),(1029,14295408774),(1030,8892371098198235644000),(1031,1130524467246309524),(1032,4161200181),(1033,1139533859148005463),(1035,468425493705162760),(1036,1253508),(1037,8486511197877111808041),(1038,136901614051368),(1039,77380661420850671200747726),(1040,140754199961640),(1041,215423027224516386889220169746),(1042,29140413784069),(1043,132506654711848),(1044,141304358969468),(1045,141303955308668),(1046,16107118697),(1047,4021822604766240997454),(1048,468430992672677956),(1049,468421095188398085),(1050,7674624745369370665000),(1051,140204713124056),(1053,572025878461775924),(1054,141295700902008),(1055,9408920468511067455663),(1056,101712878960664),(1057,14942277077601376845828),(1058,2147688455),(1059,132503634845736),(1060,2292169803944740453648814313717769),(1061,12282118276),(1062,30240126828564),(1063,5132068656567198261872026636910624),(1064,77077507516135194125549774),(1065,101715093651496),(1066,3320765255823988736044),(1067,76473450434700800018735264),(1068,7674633752568625463336),(1069,1121518367771648213),(1070,1139529467276443796),(1071,463925193283657781),(1072,14832804046),(1073,36558151411956187992970516275562618905),(1074,10402971780),(1075,141303419248764),(1076,5608368711287790272536),(1077,69825498669118),(1078,25692219515673418200662022),(1080,140204713058519),(1081,1013428127953371161),(1082,572019281996005438),(1083,39034340671495),(1084,689132116713570344),(1085,140203706269883),(1086,37936842579973),(1087,69827377725500),(1088,15168315597),(1089,68723436593172),(1090,1085498365838753873),(1091,171523084407766836593014130278595991814185),(1092,1393962651480676413090071849113427286925172780),(1093,59544245663954205842030668),(1094,1017933926738911410),(1095,1787975784867209222),(1096,33854018585810625662386222),(1097,495453140528062471),(1098,77077913371515410933161992),(1099,633902377325937933076073472041),(1100,34088551882790),(1101,4132561616001506328620),(1102,6912925781),(1103,31131979875570177766735876),(1104,3320792278522472734724),(1105,127006882062376),(1106,50583239565331),(1107,9372081020809457844379),(1108,6493974569610130808872),(1109,779210706197209128),(1110,77380660763244850986803241),(1111,1085494518957334568),(1112,4686022496006420889647),(1113,32989040255012),(1114,77380661425349872177651920),(1115,137453853434069),(1116,16980336855),(1119,122609976647877),(1120,16980091054),(1121,137997098778716),(1122,468430989786751023),(1123,130300517498972),(1125,56629010030633),(1126,255044061059634071796221026329),(1127,69827377856604),(1128,62128917299292),(1131,139103388934184),(1132,139096341938230),(1133,32989040254996),(1134,69822679752751),(1136,7896161326732369788982),(1137,62128917299232),(1138,508933148923707417),(1139,140754200305817),(1140,136901614051380),(1141,1148554810352132309),(1142,62128917282848),(1143,1153054011731607725),(1144,508960090381033489),(1145,140204578291884),(1146,833265998501306502),(1147,508960088904769544),(1148,508960088904769561),(1150,3691421734),(1151,508963937866719277),(1152,972894631594459229),(1153,6789194543928124538920),(1155,29319882602891974585761829),(1160,4132561614353581309996),(1165,126457864577158),(1166,544758604907153001017950543893),(1167,382836208453320729),(1169,544979540074897433),(1170,124259042361493),(1171,572019281996038231),(1173,68725651431484),(1181,8707709976289488437393),(1184,9335025395928628052116),(1186,5570486310),(1187,56630687752233),(1191,1148555359906676919),(1192,127005875298344),(1193,127004800630824),(1194,508950742921715737),(1195,7674638263316085088398),(1196,563000534983155732),(1197,2751725593),(1204,986405429000274068),(1205,75323526479942),(1207,563017031214342189),(1210,1143967637505220678),(1213,68010194880070014571970693),(1214,972895731307806868),(1217,495453140528324678),(1218,508963937195335697),(1219,8214690355266556165292223898001429),(1222,15503769766),(1227,6308945939),(1229,38387490413869084560539692),(1230,468430992404308006),(1233,69827377872990),(1234,1139537163924217958),(1237,972894630654484501),(1239,508963937061117969),(1242,563003285440184340),(1245,1085494518957334694),(1246,1040401339421220919),(1247,1824004580007124998),(1249,572025879736934494),(1255,6912925778),(1256,495453140528324646),(1258,1062973771504853198),(1260,8117414159882596286597),(1261,8781650092566125265041),(1263,567488191758958631),(1264,1139534415213011092),(1266,69827377872958),(1267,9445881516150320775340),(1271,1153061707238981804),(1272,508963939007627272),(1274,1837530776884428881),(1276,508960090381574231),(1277,4575283472122610548780),(1278,4161200147),(1280,1153061709319692478),(1282,1318928),(1283,3837386691973973729321),(1285,1139531663681945745),(1286,30239925542919),(1287,1067415241476603984),(1289,572025879132741702),(1290,4685981960860727042128),(1291,807167736395659412763515887655),(1292,274751466596843564),(1293,4612172457768168833068),(1294,567488191557648428),(1295,567488191758975020),(1296,140754468700334),(1297,68725651234869),(1299,88255421988844984502124548),(1300,14429601924),(1301,1761412),(1302,69827176046639),(1305,4132331908230449299472),(1306,314470621930798349222781698064),(1307,1148557009375387855),(1309,1148557009375445182),(1311,3837386676580274069545),(1313,140204444491989),(1314,68725651152941),(1315,9408974517205159870566),(1316,468418346409467921),(1318,6567824606745649446964),(1320,96114288681857373186736174),(1321,8255103046),(1323,141295700902000),(1324,990910129817288852),(1325,140754468946125),(1327,22542136057876),(1328,468427692124086289),(1329,22542136057863),(1330,468396903785209861),(1332,1769943792292634630),(1338,1085494518219399313),(1340,33854018585804027250196524),(1344,68725986926624),(1346,1139540462862188716),(1347,463901000940683289),(1349,571987392802971689),(1351,7674638256168252850309),(1352,558479892791279653),(1355,1824027674583752780),(1356,1783495277937418316),(1358,14967038156),(1366,77380661420845722727334094),(1370,1153061709118554287),(1372,140204444623064),(1373,468427692862636064),(1374,255033179546539802133392408580),(1375,132506655056079),(1376,936845489315389576),(1383,9408911450314413629510),(1384,132506319429828),(1387,62129319985231),(1388,1013428677710028948),(1389,990912328840544404),(1390,6510272591),(1392,1139543212379840724),(1396,15839584420),(1397,140204444623032),(1398,15839584452),(1404,3468393257657849970692),(1410,52232909922324),(1415,544961945942655001),(1416,567487091844726828),(1417,8302034751048126169233),(1418,29319956398883712532529156),(1420,9445881521099398504670),(1423,37782510954677715259981856),(1425,27808430148951558582378502),(1427,2140029502325107499012),(1429,4685720721841541390354),(1432,999917878962176135),(1433,1121518367436087445),(1436,136905372737751),(1438,139104396001444),(1439,11953958580309222031364),(1442,75264524615086170844102863),(1444,139102651064473),(1445,1153060607593439420),(1447,572025879736934462),(1448,69827377619015),(1449,138554573168781),(1451,8302025743848535875744),(1454,1135039063399170237),(1456,218254735982601),(1458,8892253978219376681096),(1460,558480992504234021),(1464,37783101318059662709833774),(1465,136903694672025),(1466,29140346839060),(1469,1139548160517644462),(1470,1139548160517439581),(1472,15436669071),(1473,51682885427238),(1476,1076490610653593680),(1478,2029371555881054167044),(1479,1085491219885859022),(1480,1148550411634393254),(1481,38386715538020300621275180),(1482,140754200305877),(1483,9999425544),(1484,4612235519711314026566),(1485,468430990793498671),(1486,563003285440069692),(1487,140204444491992),(1488,131956831363177),(1489,4685756755037546512428),(1490,1153061709319749852),(1491,2535603286540910613948541442342918),(1492,1121520017173307605),(1493,69827377741871),(1495,563000534513369133),(1497,69825498636373),(1498,8892402629995449065648),(1499,121504558719036),(1506,999903583431557262),(1508,140204444491960),(1509,572025879535558743),(1513,139104396042404),(1516,563012081197359145),(1517,508967237542346793),(1519,69825901371479),(1520,4169428084752130580505),(1521,1130524467044843668),(1522,846779545021481100),(1523,1085494518420775118),(1524,4612122914324513988633),(1525,109410601730128),(1529,1837521980522930254),(1530,1761334),(1532,3837386660635610390535),(1534,56628540227625),(1537,2751668244),(1538,29139474259987),(1539,436862909092601864),(1540,6912925715),(1542,33539064520742),(1543,999917329072046233),(1546,1148550411634524366),(1547,4649011904371877331020),(1548,3691298835),(1549,563017029335531597),(1550,50583239761940),(1551,1918569481602930360324),(1556,10773281390098171396133),(1557,563012082338611285),(1559,53332421533776),(1560,508963937866604583),(1561,307043285955930541509908742220),(1562,1677885447),(1563,123709689569425),(1564,4686022491057880162372),(1565,1022438075987951764),(1567,139104932995288),(1570,30829305680793252013326340),(1571,98531291680774055686422596),(1573,69825498677327),(1574,508967238012510256),(1576,495453140528062502),(1577,495453140528062505),(1578,572013781216305199),(1581,3542193746401240399948),(1582,18135842874295424141959174),(1583,4686022496006420889679),(1586,1783478785128718412),(1588,572025878663061566),(1589,130857387704455),(1591,463904850171043881),(1592,46732801155080),(1593,4648863266890127392812),(1594,56628540252201),(1595,4464575966839121977352),(1598,986405427121127564),(1599,1040422781911310423),(1602,549493036447866899),(1603,572019282063188055),(1604,9445746397715535364256),(1607,3763383518155996602388),(1610,468400752277356569),(1612,34156250045217882449068076),(1613,69827377856572),(1614,572010485164728400),(1615,572019281593335895),(1617,990910129816895621),(1618,2089231806845364757556692634509333),(1619,544992184458731561),(1620,563003286044237904),(1621,27203708975707365537128454),(1622,68723436593188),(1623,14647174208971610841094),(1624,572024229798355023),(1625,123709488275664),(1626,4132561606655657492524),(1627,46730922057736),(1628,468427692728123400),(1629,222657547345936),(1630,468418346275381273),(1631,3837206520499544596488),(1633,68726725271643),(1634,572025878663061551),(1635,68726724976693),(1640,508967238012370989),(1641,468422195371114503),(1642,13355860100),(1644,14228693133),(1645,30829748429675369062522886),(1646,1010193228048634083570570797104),(1647,309519165997571786765207502926),(1648,4612235519711716900941),(1651,414377900196921350),(1653,120960776315013),(1654,1040455772629491847),(1655,995365344221339735),(1657,558479892791279660),(1659,468430991934283783),(1660,468430992672546863),(1661,563017030140862524),(1664,38083487882362272186679300),(1666,468412297619251205),(1667,851227062508625945),(1668,4686035995257410584622),(1669,314474552452543293387327520828),(1670,161084896190480),(1672,1148550411634614455),(1674,68725584339004),(1675,15503646855),(1677,4648854256392203550764),(1678,139644487000149),(1681,68726724984891),(1682,8117418667880270217364),(1687,71334445664062866655125668),(1688,140754468642868),(1689,468427692124217361),(1690,563017030140936269),(1691,3837359663229853573145),(1692,468400752277233669),(1693,508966138500735047),(1694,122105344938054601393897476),(1695,16980353120),(1696,140203236188335),(1698,69825297080375),(1699,34156139369251540314693640),(1700,140203907670214),(1702,21104030014087648602418576122127507497),(1705,1783494178157273166),(1706,468418346275250181),(1707,232759024621528839717696741380),(1708,382836208453361669),(1709,69826370822199),(1710,563000536124137532),(1712,68726725247027),(1713,131956831232041),(1715,9408771817283475685518),(1716,309521885379608566890307633196),(1717,4575283472122610491436),(1718,15503646772),(1719,4685972950912223338535),(1720,38387453335714109019439118),(1721,558479892589985829),(1722,1499160),(1723,4169459613796068098093),(1728,9371900836136794628104),(1729,1035951067718557792),(1730,9371959417022582866041),(1731,572025875709927444),(1732,139104932864213),(1733,1139533865389334624),(1737,5963285945831363350983996258435077),(1742,508963937866588197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a060c24f0271 0xe5c5ae40298052 0x4e60c886ec81ef 0x2fd40c8cc750f31) (w 0xe465fa87948397 0x33ea1c9c8ff143d 0x12a617884698bf6 0x1ad227ac3e111f9)) (q (w 0x140e45286791446 0x3cc014864d0e99 0x14ae11e8bda8a0f 0xa43bd85070f29) (w 0xa43bd87948a5f 0x16b638187b48a7f 0x141e01485070a5e 0xa8c629830b0305))) (q (q (w 0x15b40f64183831e 0x4040c187808a5f 0xa43cc86030a9a 0x23920c1c6390d12) (w 0x60c3cf456d831e 0x107c0bd8a2a8307 0x35b40bdc2cb107e 0x3cc28380290bce)) (q (w 0x307a0c1c4e70306 0x16a46b045af9832 0xdc62982a118ee 0x25144da8a650b5e) (w 0x19c4300818f112e 0x141c2f381050f32 0x122430880290a9a 0x16a450d40378306)))) (q (q (q (w 0x15b411e824118a6 0x15343cc874d17ea 0x141c01480370912 0x5fc01bc4e70306) (w 0x179c0bd417f8a0e 0x3cc0bf82990052 0xde2738507006e 0x5ee06f89d90529)) (q (w 0x5fe00684611661 0x70201bc0370f2d 0xc0435d418380aa 0xd3e1a7892488c3) (w 0x342cf81430275 0x2a1c0b180ff0782 0x191c3cc811f01f6 0xa6407985070596))) (q (q (w 0x179c014803717ea 0x4ee1e08478823f 0x125c0d681810019 0xc0418b80d50ee6) (w 0x2e5c14b40d581f6 0x7040c285388287 0x1454032814302c6 0x6b6135888c8287)) (q (w 0x191c02180d50285 0xa6426984eb0596 0x47c014854d17ea 0x3cc2f38507006e) (w 0x298c4df8a5e806f 0xde01b879a8087 0xa401b85ad0a7e 0x12dc65440378f26))))) (q (q (q (q (w 0x3561ed8c31033a 0x19f428982330ce5 0x8f40b4832f0dba 0x19406a88e50382) (w 0xd0c1a083db17b2 0x47e6a3888681ab 0xd0406a8555198e 0x19447c8cbd0e4a)) (q (w 0x3141a3414387b6 0x22ca062c25d141a 0xff4238419d836e 0x61c5c683870fee) (w 0x16cc69c80c70e4a 0xb6c4728cbd17b2 0xaec1ed8c0300ca 0x34ec62d8618818f))) (q (q (w 0x8ce438879e836f 0xc0601b86330f2a 0x17d430c855308f9 0x1e52283c5890c92) (w 0x14e60148bf50e06 0x12245ce84c70c3d 0x295c500879e898f 0x1e5418585a30c72)) (q (w 0x13d229fc0370c66 0x97425488a50eee 0x1db22b6c4891ab2 0x1c7c33e86a51852) (w 0x24ac2e785fb0e36 0x131e244861d098e 0x5b434f86c905e9 0x131c16889df037e)))) (q (q (q (w 0x341469c841682db 0xbd42b6816c85eb 0x53427c416d8912 0x210c031c36100c6) (w 0x63418a86d70d32 0x187c0fc81bf038a 0x78424482f5173a 0x1a64031436183be)) (q (w 0xc5468086d7016e 0x7143b387e5031a 0xd840fb81fb037e 0x77c0f0848905ea) (w 0x18e2a8856d02da 0x18a05bc5510051 0xa401b85a30c72 0x1e62031c53f0a72))) (q (q (w 0x18c3cb416d8c92 0x27e298809e80c7 0xdc32f830b09b6 0x5f4147406380c6) (w 0x524013874c837f 0x1414285871f089e 0x187430d847f0ab2 0x9e1f4837d0b46)) (q (w 0x19442c4844f0701 0x6fa0e2c65f09a6 0xa643cc82cb18ea 0x179c01382ef038a) (w 0x16242fa85dd0052 0x193c304837b0ca2 0x1e5426989e70d66 0x9e01b865f033e)))))) (q (q (q (q (q (w 0x6fe32f84d313cd 0x28ec4658a470ca1 0x18e452b84e7038b 0xa3e01480370b46) (w 0x226425488a507c1 0x141c3cc43158912 0x1e5c24482f5062a 0xa414c80371196)) (q (w 0x18c5fa828f0c22 0x8cc01b428f89ce 0xd8619187808467 0x1d04116428f851e) (w 0xe063cc822d8c2a 0x8cc24482f507d5 0x1e5c147802900c6 0xbd61928586851f))) (q (q (w 0xa3e000828f0f29 0x1e521f0c0010721 0x1dda119c0010466 0x7ec30c43e984ba) (w 0x18440b641fb8c3a 0xe043ca84e702db 0x173c2fa829d031e 0x18c119848903f6)) (q (w 0xa640008037051e 0xa3e3cb83e10052 0x1acc327860906f5 0x197c29884d30cbe) (w 0x43ca803709a6 0x9a1b0c361051e 0x134c0df81c503de 0x197c01480010f2a)))) (q (q (q (w 0xa641164027806e 0xa446580270f32 0xdc147806306c2 0x18e191822c804f) (w 0x6fe6b08c1b1969 0x2872013c0b7004d 0x35642548315042e 0x6fa0e2c489148a)) (q (w 0x6fe2e785d504c6 0xa7450e8a1f08d1 0x29140c788c5037e 0x168c31c87990912) (w 0x1e5c0148027006e 0x2de05b85390466 0x6fe304847706f5 0x1374279888506f5))) (q (q (w 0x15845da4217896a 0x182447981bf06f6 0x18443c08d410c92 0x16242448abf042e) (w 0xdc0138239016e 0xa4180879500c6 0x18e01b80b70002 0x85c2a988c302d9)) (q (w 0x8e455f822d08fa 0x122405b85890a46 0x18e40e287950532 0xa4013830100c6) (w 0x15443cb8001006e 0x8e40a040298052 0x67c3ca8301004e 0x27a013c0370052))))) (q (q (q (q (w 0x1e4a014c65f0646 0x2cc43ba4027804e 0x18e2258401181e 0x166c46080ff0055) (w 0xaaa04fc4b10c06 0x20441ed830b140a 0x1e6408680610e76 0x2de301879b0f2e)) (q (w 0xc9418e856f16f5 0x55c04f855b06f6 0x2dc0a4814b0e76 0xf6c3a68603004e) (w 0x3cc3c087970f36 0x179204fc6390d12 0x2b5c4818511050a 0xe2438584c90772))) (q (q (w 0x31342d582390aa6 0xf6c5d085e70ae6 0x91205bc46508fe 0x2d8442786c1118a) (w 0xc744fe831903de 0x2dc329830b064a 0x12d4086804d00c2 0x10bc31c88e311da)) (q (w 0x27c01386030802 0x1e642f386710f02 0x1d343cb879b07b6 0x156a05bcba101e6) (w 0x1cec07184b105ea 0x2dc0a4814b0d12 0x1e6c3cb874d07b6 0x179c3388603013e)))) (q (q (q (w 0x2de07980270c72 0x132455d83270731 0xc7412789568283 0x193c325808b0776) (w 0x1bc006416d955a 0x38c14a41bf80d2 0x58c0d58650838b 0x2a04502831f0b3a)) (q (w 0x179c164809f0f3e 0x11943c08799016e 0x18439d804d11da 0xf6c47184b5021a) (w 0x3cc3a687970f36 0x1e7c5408140813f 0x119423f809f174a 0x18e447188ed096a))) (q (q (w 0x1e6c05b8027085e 0x194204fcba10f2e 0x1e6c1ed8799074a 0x204409e41418f2e) (w 0x1cec0a0830b1456 0x27c0a4814b0d12 0x2dc3cb87810e9a 0x27e08080f30c72)) (q (w 0x12b451b849b0cad 0x1bc432812e816f 0x2d94257807d00d2 0x7c08a412f84aa) (w 0x21e421e800d0256 0x102c06e88531662 0x7fa00fc4010896 0x32c1858063066e))))))) (q (q (q (q (q (q (w 0x2cc4076800d1022 0x1e043a6844b003e 0x75a00fc0270802 0xedc659406382ee) (w 0x111c200885103fa 0x17a04fc027013e 0x192429e85d90b2a 0x9c41f88110616)) (q (w 0xc2c0c2809280bf 0x16541a6881111fa 0x32e62d838a8127 0x27c01387bf1455) (w 0x45624984f8813f 0x1cec502807d0945 0x4ac1d0837a8257 0x120c02680610992))) (q (q (w 0x10bc27c810d09ee 0x1bc095413d9502 0x4ae39d837b1456 0x4ac0458a8f1455) (w 0xf7439d8a0504aa 0x2fac05041418796 0xf9c2c7808b0792 0x52c39d812b04aa)) (q (w 0x55c0a0813d0292 0x1e5c31c801f0f3e 0x7e013809f016e 0x2de01380b70f3d) (w 0xf2c1f682d90279 0x18e41bd85670b86 0x55c04f887b108e 0x2dc3c080930e9a)))) (q (q (q (w 0x21ec0f6802701e6 0x7c04f84e10b12 0x12840f640b78f2e 0x7c2c484e110f6) (w 0x7e239809f016e 0x138443d882703d9 0x7e00f809f0b12 0x145425081a30a5d)) (q (w 0x40400f40b78c2a 0x182c42385c6803f 0x1004428858f0c96 0x7c069865f088e) (w 0x1e0200fc027013e 0x34e00f809f8322 0x11d406dc0db034d 0x2962095c0270896))) (q (q (w 0x2184070ca2b01c2 0x9c1ed8955064e 0x1e04049874d003e 0x1e5c3cd80d30256) (w 0x36c00640d386f2 0x10042258b3101da 0x2f9a06dc74d004e 0x1e040ab809f0126)) (q (w 0xde4069801f004e 0x27e16584308127 0x3fc096812708f1 0x1cec193839901c6) (w 0x1943cd872913e2 0x7c08282cb004e 0x154404986470bce 0x7a450e40d3803e))))) (q (q (q (q (w 0x49e4ad801e81db 0x28ac0a986d90461 0x9c093814b0e76 0xde406980930c8e) (w 0x34e2f3809e8127 0x42a049c0930f2d 0x16dc03283270a9e 0x7f419d801f01b6)) (q (w 0x7e27380270126 0x236a049c7e114b1 0x28206dc84d1522 0xabc0a98b650b6a) (w 0x1e82050c25516ca 0x9744834127803e 0x105a095c91f0fd6 0x7dc09588a510da))) (q (q (w 0x2fd43f5891f186a 0x4ae3c98647017e 0x2042096c30d1021 0x23740fa413d8c7a) (w 0x4f6096813d0b62 0x17dc1ed84151855 0x12a44678c4b0f36 0x1df467941418912)) (q (w 0x122409680da8323 0x6340c141ab9516 0x2e4c5f981650d02 0x1a5a0c1c4870902) (w 0xdac0a68055111e 0x34cc0c183cd1576 0x2fc05c8811081e 0x7c3d08d590356)))) (q (q (q (w 0x303202acbf50256 0x236c06d8ce7031a 0x60e161887e8173 0x312c05c80bf0c8d) (w 0x35640c181271516 0x4ac02a8127114a 0x15f4295405597ea 0x9fc5b482808173)) (q (w 0x1b8c1978c388307 0x32b438e81691222 0x17dc0f08cc705ae 0x1e4a0b4c4830916) (w 0x296c18941ab80aa 0x7a628786550c06 0x7f625f83d109ed 0x134050c1530141))) (q (q (w 0x8c62ee8634842f 0x17642c9888106f5 0x1ffc45c85c90b82 0xcd2119c24b0aba) (w 0x22fc19a41338266 0x4ce23f81328473 0x15840b98d2f0a41 0xbc28c417384a2)) (q (w 0x15743ff85d9167a 0xd545c7402f8cc2 0x1fb4399881e84a3 0x197405684d30a0a) (w 0x74e18381d2815b 0x2b622680070159 0x2b42828b4504a1 0x2b6226865d09a6)))))) (q (q (q (q (q (w 0xe3a128c2a50f3d 0x278430386650252 0x14c442b837a8253 0x181433284d502aa) (w 0xb92131c6650ffe 0x58c5e942858cca 0x1e4c23f8238851f 0x1e5c244879e8473)) (q (w 0x8e661f8239054b 0x18bc2e485d91101 0xbc1258a9d0ac6 0x39c23f856503ce) (w 0xabe15287928557 0x8e611c84490556 0x15940f3802f0465 0x216c15780e708fe))) (q (q (w 0x30ca017c47f0472 0x15d430888f9067e 0x1482073c54107b6 0x9241c6809903a2) (w 0x1f454288590112 0x5240a5873b03a6 0x17c454e856911c6 0x1c3cc84b501ce)) (q (w 0x31bc187818280fb 0x1844080878104ba 0x18440fe8c328113 0xf6c2ba84870902) (w 0x246c04d40998a82 0x18ac09b409b9702 0x20c2ef802d0a36 0x1dc0bc809b088a)))) (q (q (q (w 0x1cec0df8a2b01fe 0x3ec04c81490296 0x11fc03e80890bd6 0x120400387990f36) (w 0x1d343cb80bf090e 0x39c3cc402d8f26 0x81a03ec0070f36 0x17a451080838492)) (q (w 0x5e403b806f0366 0x52c39d8a2b01fe 0x1f408080990292 0x121c240879908fe) (w 0xb43cb879b000e 0xbc09987930e9a 0xabc2fb8144805b 0x11fc3cf879b0f32))) (q (q (w 0xb6017802d000e 0xbe23f81e90f41 0x216c19a84dd0e19 0x1f623f87a1055e) (w 0x22619f83451955 0xb6016802f00f9 0xa02017c01b065d 0xbe197802f0176)) (q (w 0x1662016c02d0f39 0x355203ec4cb09a2 0x11341284099865a 0x9fa04dc02d0f3a) (w 0x13141e785ab0c2e 0xae43c0825d1386 0x1134275842f0be2 0x1e8400387990aea))))) (q (q (q (q (w 0x2fc2468485015a 0x44423f885b0f26 0x26c26a80070f36 0x26e016879d0e9a) (w 0x72a056cc7517e9 0x2ce43ce809b000e 0xb6079802d0f3a 0xc3c10e8c311ae1)) (q (w 0x9623780248137 0x39e17882f30d69 0x2442099ca330385 0x105c30c83f70652) (w 0xe41b441378826 0x4246868258828b 0x6ce12e80bf104a 0x72e25581290509))) (q (q (w 0x7b20e8c4ab04c5 0x74e04188c117ca 0x230412781710421 0x74e03b808303a6) (w 0x3aa0f4c2f116e1 0x3ae2798c1d152e 0xf6c04c82b90f02 0x26407541fd817e)) (q (w 0x1e6c5fa80bf07b6 0x1c3a687930222 0x1e8422687970892 0x39a075c79d005a) (w 0x81e12c8c550d3e 0x17341fb8cb11865 0x15d420b84130652 0xf6c6b186111012)))) (q (q (q (w 0x11243c980bf000e 0x32c425c81e88423 0x17dc4e18a1512b2 0x84440485430f3e) (w 0x11243c98d63017e 0x8463a6800707b6 0x62e0c582190385 0x1e8407a82110f35)) (q (w 0x3ae3ce802d01d6 0x2804231856b0639 0x3ae075879d0caa 0x283a07ac1791455) (w 0xca41fb85211932 0x5e620b8413064e 0x5e2108cc7313f9 0x2fa417882f301ea))) (q (q (w 0x1e643cf811101eb 0x1e742248793000e 0x1e6c1ed80eb005a 0x1d343ce844900ea) (w 0x3ae3ce842f01de 0x1d340bcc64d0f25 0x3ae3ce80eb0892 0x1e743c980ff0451)) (q (w 0x7f43d0421981d6 0x20242a082190be2 0x1e6c016879d01d6 0x13ac075879d054e) (w 0x20dc3ce41fd8e9a 0x1e7a10cc1fd01d6 0xa1c3c980bf01ea 0x7f401687990a82)))))))) (q (q (q (q (q (q (q (w 0x8643ce800701d6 0x17c207ac79b07b6 0x1e7407581fd9082 0x69c51540f581ea) (w 0x19408580b3034f 0x3ac07a874d02f2 0x86661b850c81eb 0x1e7407580f50831)) (q (w 0x19b426a8ba88453 0x2e7c27142338bd6 0x3ac07a82290466 0xf7c04c42338f3a) (w 0x2fc46d82070366 0x1e843c085410f26 0x1c2f882b90f32 0x8a407581fd0f3e))) (q (q (w 0x1e6c119879d01ea 0x6cc5cf87968367 0x5e407a80eb0f3a 0x3ae079874d0466) (w 0x12e454b89f50f55 0x2fc17782b281eb 0x30fc22487930966 0x39c61a862882f3)) (q (w 0x31543c980bf17d2 0x69a0d9c5f71962 0x48459941a78892 0x1e7c0d98121834e) (w 0x2fd4003879902f2 0x2ce43a687970f42 0xb63ce80eb005a 0x1e4c12b8d0702e5)))) (q (q (q (w 0x5cc410878082e7 0xb432d88eb0e9a 0x1e6405680eb0f3a 0xb6079879d000e) (w 0x268a048c091114d 0xc42056c57b0986 0x2be405d88db1106 0x1b1436a8bab0fbe)) (q (w 0x1f7c5d586ac81d7 0x1ab43fc41738982 0x2d8466941798bee 0x4241b980b509da) (w 0xf6c2778add18ca 0x13b456e8372834f 0x346a0d9c8db039e 0x2ba20e7c2f304ba))) (q (q (w 0x176429441fd8aa6 0xc8c5c885370092 0x82c184420792a2 0x22dc63e89690c1a) (w 0x8a647f8cf28417 0xef4018833307e1 0x93c41a807902e2 0x1ce03980a08063)) (q (w 0x1e62014c4db0051 0x321a03cc79b0e32 0x1e43d041718a82 0x1e5400387970467) (w 0x180c1a087fa8473 0x8e4414879f0222 0x1e743ca80071012 0x4fc0434239805a))))) (q (q (q (q (w 0xac12480830ca2 0x55c18489ef063a 0xe34215425182a6 0xef4454837b1016) (w 0x94403d80a3049e 0x55c0b685db0c16 0x4fc11b40a382a6 0x7b41248083010e)) (q (w 0x2140a9831d178a 0x40a042c1531156 0x25c5e24087819e 0x1dc01882e2812f) (w 0x115c0a8806a8063 0x36243cf406b81ae 0x1e5431982390f26 0x236a03bc79d005a))) (q (q (w 0x12e425f837503d2 0x31541ed85410f56 0x39209fc9c30bee 0x2a640448a150dc2) (w 0xf6c2a087ab0972 0x1e52072c13f1386 0x20243ce413f805a 0x46c692830882a3)) (q (w 0x1a40df880b0056 0x28e0b680a30c16 0x33c0df8085010d 0x25c171408782ae) (w 0x202c01582df03da 0x76c0428249049e 0x17a44b5809782ae 0x1c01680a3010e)))) (q (q (q (w 0x1e7408280770c22 0x3040558d66810f 0xa644b5808b010a 0x28c43080868147) (w 0x29240c2873b140a 0x55c1a083db0542 0xa6412e82330222 0x20240828007005a)) (q (w 0x21e09f84b50f3a 0xc2051c3411491 0x1e040d287371016 0x6fc15c8097037e) (w 0x20a018c78101f2 0x51c5e281ed024a 0xc4430808b0182 0x28c39d8a05037e))) (q (q (w 0x4443c0832301f2 0x202430880070466 0x4fc25a879d00ee 0x20243f883db010e) (w 0x1e6c3cb879d027e 0x4fc5f081508063 0xc63cd87970062 0x1e74420806b0e99)) (q (w 0x22ca03bc03100d7 0xc43a6408782d6 0x3c463a87808063 0x1e7403b80311012) (w 0x1cec1e58a488063 0x1e8432e80090a0a 0x1e64088834102e2 0x114c003802d0f2a)))))) (q (q (q (q (q (w 0x2601884a50f3a 0x1e7409f87f11011 0x16f2004c009096a 0xc4004874d1082) (w 0xeb452187a080ef 0x8142de40979012 0x1e5404b87810e9a 0x1e7401680770012)) (q (w 0x1f0a004c79b0062 0x1e4a018c7af04de 0x227440440098012 0x2403bc13f0f3a) (w 0x25e4a387808013 0xdec3f08c3b15a1 0x196c15f8323051a 0x1a846b78b828147))) (q (q (w 0x2f7c3cc40ab897a 0x4fc00387970183 0x85c39d40cf8f3a 0x1e840ab88030216) (w 0x184050873a8223 0xf9c4ed411b809a 0xbdc1bd83570b1e 0x1cec050812f00d2)) (q (w 0x1c01681490296 0x4340ab80090f3a 0x2cc3d081570236 0x1e4c3cb80090222) (w 0x1c06040a1819e 0x30609f87a10f3a 0x2843338b950f25 0x1de03b879d0012)))) (q (q (q (w 0x4fc03b809702a1 0x28622d8ab8812f 0x4fa067c6671729 0x1e5a088c15117be) (w 0x1e740048111019e 0x1ec2d085c08223 0x1ee0f382530ac2 0x4fc0a8889d0f25)) (q (w 0xfb41cf41118222 0xc8c146837b10c2 0x1e8439d865b057e 0x1e7404b8009180e) (w 0x1de03b80650222 0xc8c14688610145 0x44403b80b30f42 0x1e7400480970f26))) (q (q (w 0x1e843fe879680ef 0x1e74004879300ee 0xa405040778222 0x243ce802d0f42) (w 0x10340888097020a 0x87c296407780ee 0x163c477831a812f 0x1dc03540a38d66)) (q (w 0x1dc3a6406b8f26 0x2dcc2a487808223 0x12f4404811108ae 0xb43ca879d0f42) (w 0x2ae2035c06b0f26 0x243c9811108ae 0x22035c79d00d6 0x1ac3ce8797019e))))) (q (q (q (q (w 0x2843ad406b8f26 0x13ac20680090f3a 0xb403b87951766 0x207457580c08143) (w 0x1ac05080090f3a 0x1e745fe88088143 0x25d2050c0a104ba 0x1e54004879d15d6)) (q (w 0x1e02035c06b005a 0x20241a0806b040a 0xb403b87950f3a 0x239c088402d8142) (w 0x2401687970cce 0x328c51540098f3a 0x117c059879f0962 0x2412e827f0bce))) (q (q (w 0x1ae200885c805b 0x1da44f8810711d9 0xc9c23f806b0f9a 0x2cc200897d084e) (w 0x109c25887c080d7 0x1004059800900d6 0x14541e2894080d7 0x100403587550eb2)) (q (w 0x9fc059802d0f2a 0x2474471402d84ba 0x1f2453083db027a 0xc9c0048ba10f8a) (w 0x2edc20080b30856 0x1ae12e827f0f92 0xcc45a98b5d0269 0x24428e851b0842)))) (q (q (q (w 0x1eea03bc4010a2a 0x58c14c807700d6 0x97413f80b31166 0x242f3845f0c22) (w 0x2461878b2680ef 0x1d6c050c1fd1935 0x14541e240c18eaa 0x1ae200806b019f)) (q (w 0x27c411d805318b9 0x1ac3da87b90a96 0x22cc0b1870f064e 0x2412e827f0166) (w 0x1eec20080ce80d7 0x12643f0806b0f62 0x97413f80b30e1e 0x22cc0b180c100ee))) (q (q (w 0x33bc3e0402d805a 0x1d9421387cd0faa 0xe41338a5307e6 0x117c150821b188a) (w 0xb421784411022 0x2cc45980170bce 0x2412e827f016a 0x19e40a282a080d7)) (q (w 0x204418786b516c2 0x1de12e812d07b6 0x103401680c110d1 0x1ac00488b302c6) (w 0x440968090805b 0x7dc416879b1022 0x1ae004825d0502 0x2ec1ed88ff00ed))))))) (q (q (q (q (q (q (w 0x1e6c2a58077816a 0x323a035c00900d6 0xe459f40918d1e 0x19e45b082a10183) (w 0x1e82067c6b50dc2 0x23f2035c79700d6 0x88c04d411199b6 0x1ac3a6409b84ba)) (q (w 0x5c33a402d805a 0x22cc13f87a30f5e 0x60a035c25d0fd6 0x204403b80e90136) (w 0x1ed43d1854b07b6 0x24095825d0122 0x1dc01887b880ef 0xc6016812b00d6))) (q (q (w 0x3e01a800f1455 0xc43d281170f62 0x1d42018c009005a 0x1d4c3a7800100aa) (w 0x24016803102ea 0x15d46688abc805b 0x15142c083db025a 0x9fc05a88b3002e)) (q (w 0xc63cd800904ba 0x3941ed812d0451 0x2412e85450b02 0xc6018840d0f36) (w 0x24018812b06b9 0x88c4628c4c8063 0x1e8202ac0090a8a 0x7e418140318062)))) (q (q (q (w 0x9fc00b80b5157a 0x1ae004825d1166 0x9742a2858101b5 0x1de00485751ab6) (w 0x185c4d787f3005d 0x270c29d814f19c2 0x1ac08480770bee 0x1ae434c86b50dc2)) (q (w 0x15142c085751ab6 0x1ad41b8800904ba 0x1514449825d0b02 0x1de00485751ab6) (w 0x1dc04dc1f31aed 0x15d42c08d5b00d6 0x97401887bd0f86 0xc6004802d0a8a))) (q (q (w 0x21a035c0f51385 0x1ad434f801119e6 0x1ac6ad83db19a2 0x33446ad86b90766) (w 0x1d6c1ed857500aa 0x151401887570ea6 0x1f8a016c009005a 0x3372018c27f04c2)) (q (w 0x27c40a58055848a 0xc405a8b611972 0x1af443586430dde 0x1ae41d9867d0d5a) (w 0x11043cf40318d6a 0xffa043c00900d7 0x1a6c28985d7185e 0x5c05a80e582d6))))) (q (q (q (q (w 0x97c3f4827d04fe 0x3a61ed80310bfe 0x3d62bd84bf0c7d 0x21c654848b01d5) (w 0x3d407484bd193e 0x3a61ed80310bfe 0x31740298d6b13e1 0x12e425f85cf0bee)) (q (w 0x15f411782c50e26 0x3a61ed800901d2 0xdcc08386af11d9 0xc441a5886b06d2) (w 0x19dc34086d10dd2 0x12c448e40eb87b6 0x45e3ca812b0f3e 0x21c0758053021a))) (q (q (w 0xa0c2e780bb12de 0x15ec6ce8c0504fa 0x3a40f081df19a2 0x1b9c34d40e987b6) (w 0x16c357816b0696 0xf6c08788ed022a 0x16c00d89f081d7 0x52c02a8c46824b)) (q (w 0x1a7c07586e70d82 0x5ac001869b0d4a 0x1e54095840d01ca 0x4942bd857d07b6) (w 0x21dc1b440038502 0x21ac001405580a6 0x33cc2ff82d105a6 0xf6c07488ff010e)))) (q (q (q (w 0x35a462340038afa 0x1ab4375886b18d2 0xc2fb82f101ce 0x3a447f857d0af6) (w 0x1b9c623400387b6 0x27ec0b583870d36 0x12fc2e78281024a 0x33cc11782c50972)) (q (w 0x1c4c1ed88ff010e 0x1ab2072c0090efa 0x3ae2fb89e5058a 0x23fc001877d01ca) (w 0x912001c3db01d2 0x1845b085b30d82 0x23b408a8cb90712 0x23fc043811707b6))) (q (q (w 0xc05a80bf07b6 0x3962bd857d01d2 0x2d84435830510a9 0x17dc17880e70d5a) (w 0x23fc2be857b01ca 0xc05a83db01d2 0x1b9c1c38c468007 0x1b1c36684bf152e)) (q (w 0x21c67982f9045e 0x1df407583db11fe 0x3a447f80030e26 0xb43cd800907b6) (w 0xe3d08009105a 0x21e1a2805306d1 0x334439582e10061 0x15141ed80870aea)))))) (q (q (q (q (q (w 0x5e467940318012 0x1cac66880310efa 0x242a283db0aea 0xb400187a10f36) (w 0x1fa001c74d0f2e 0x12c4070402d825a 0xc9c3cf87f50356 0x242a8806513e2)) (q (w 0x1934370802e8063 0x17dc182802d01ce 0x15444f8825d0062 0xb600480b900ca) (w 0xb42a888d90f3d 0x4043ca402f8012 0x50418280d50063 0xb43c0802f0bee))) (q (q (w 0x23e4032855113e2 0x1e6c3d080090006 0x1fac6b9891e8007 0xc3cb402d84ba) (w 0x19fc06081c08007 0x187435c827b0dc6 0xbe00485511446 0x21e11e8cbf0e11)) (q (w 0x220c3588695029d 0x21c4b780bf0173 0x242a880650bee 0x316c1d389228183) (w 0x2d401784650112 0x19402c8a5f017e 0x1d3206ac5f70012 0x7c31140038006)))) (q (q (q (w 0x16ea070c40d0012 0x1e7c0048037003e 0x17c3c240e58006 0x12d4308801f0f66) (w 0x69a02fc00911c6 0x120c4718a810a96 0x39402f800911da 0x7c3ca405f8006)) (q (w 0x2ebc07640e78012 0xf6c2a5825d1022 0x13bc3c080091446 0xc072805f0c72) (w 0x122c0e781b280bf 0x17c3c088d10906 0xc072863901ce 0x3a607e880a80bf))) (q (q (w 0xc8c3cc8649101e 0xc00f845f006e 0x12d402f86110bce 0x24476847f11c6) (w 0x47400640eb81ca 0xafc07e80f90b2a 0x179c25a86710a7a 0x3b61918611006e)) (q (w 0x1924042880b101d 0x474425408582ae 0x1cec0df808509d2 0x234423f80f902ae) (w 0xc8c3cc895101da 0xc00f845f006e 0x2407286110bce 0x1e6c075814b00be))))) (q (q (q (q (w 0x2164d287c680bf 0xaec1c9819d19b9 0x204408584ed0542 0xb6c392825d0c62) (w 0x27c41ed87b70f1e 0x3ae00480650aa2 0x2cc2ca81ff129d 0x12dc431810b10c2)) (q (w 0x27c41938037096a 0x3b600480650aa2 0x11fc074c0e90859 0x1edc07580ed11a2) (w 0xdc31c808501c2 0x179c001801f08be 0x1942a889f1064e 0x33a042c00900be))) (q (q (w 0x242a8807f0422 0x26ac511407f84ba 0x4403f40cf9106 0x245ec85510c62) (w 0x50c3c2401187b6 0x4600485510022 0x1f9c4a7880b03fd 0x3a443084e90b2a)) (q (w 0xa640a187b30a2a 0xc9c04280cf0022 0xdc206863913e2 0x179c001801f08be) (w 0x2402f855100ca 0x83c05a8b148023 0x16452f8a8114c6 0x46008879a80bf)))) (q (q (q (w 0x1e5403fc0670f3d 0x12dc5298012810b 0xd0400485450fe2 0x38625d82cc8027) (w 0x3943ca80130f35 0x240088003003e 0x211453486a88007 0x305a008c25d191e)) (q (w 0x10e41e783d507f6 0x86c4118369086e 0x204405a810711fa 0x4e004854b191e) (w 0x48a001c0030f2d 0x300c16d8509016a 0xf3c49140e584ba 0x25bc44440e9867a))) (q (q (w 0x1fc45298ad707f6 0x152c408885f086e 0x1d32075c3410012 0x29445940038006) (w 0x1a1c1d484371622 0x241ed8bd904ba 0x3b624189f8814b 0x1a5406185550d6d)) (q (w 0x18ea061c6930dfe 0x1b7c061836d067a 0x14c1a440c38d2a 0x824084810d016a) (w 0x2e2428c4107879e 0x1e4a08ac5150ec6 0xc4398bf5005a 0xb9c088402d8f2a))))))))) (q (q (q (q (q (q (q (q (w 0x17dc4b788450db6 0x554252862c822f 0x242f38669088e 0x30d4088411d8c22) (w 0x17dc36d823b1106 0xe40278cba8223 0x23f414f8c450d4e 0x1b6c08880bb016a)) (q (w 0x2412e854b0bee 0x44608e8794809f 0x45e016811717e9 0x43c02d803517e9) (w 0x44408b87af017e 0x140a01ac003005a 0xb1402a8b5109fe 0x152c1ef89850132))) (q (q (w 0x2fc44185f712de 0x13c5fa40558012 0xb400184eb006a 0x140201ac7950f42) (w 0x23f414f8041031a 0x974284810b016a 0x2d4480802e8083 0x194104810b0166)) (q (w 0x21c4b78401081a 0xc22380650bee 0x242a5802d006a 0x13c3b787c8809f) (w 0x154060404f8006 0x1940208bf480ab 0x70413c846680b7 0x1c1c59f8039091e)))) (q (q (q (w 0x1ae437086f50cf2 0x194004854b0d6a 0xc144b7802f016a 0x2d4004854b00ca) (w 0x13c02d8d808073 0x13e01a8065005a 0xc9c2db81071979 0x331c0b185530a3e)) (q (w 0x2fc01c8515195a 0x242a5805914be 0x2ec01c40598f66 0x268a02dc96f0172) (w 0x2d442d38033174e 0xcdc2db8cbd001a 0x58c28a851f064e 0xbc412f8cad198e))) (q (q (w 0x2cc05a872100b6 0x1e8c0a480f90172 0x1043c284fb00aa 0x25bc2a5808700b2) (w 0x243d980650bee 0x16402a87a3094a 0x13c3dc85f7010e 0xc275803500ca)) (q (w 0xb601680090a96 0xf3c1ea828910e9 0x152c39586250f52 0x2dd417682828067) (w 0x1f458940358012 0x2cc4f08745094a 0x26c1e583df006a 0x15d4004854b19a2))))) (q (q (q (q (w 0x1ab4320404f888e 0x64413f85cf04be 0x13ac019857500ee 0x278431040338012) (w 0x2fc27580770f26 0xd2019c0330166 0xcc04d804f00ea 0xce2ba80090a96)) (q (w 0x19fc027c345167d 0xc019879480b3 0x26c01a4033805a 0xce01987a0806b) (w 0x1ab4395835f1735 0x152c441810f00ee 0x242fb896f169e 0xe9c424836880b7))) (q (q (w 0x33844e184c50112 0x242a585750bee 0x43203ac0b5017e 0x1ab43958b9b06be) (w 0x1dc03a835b05e2 0x270c5a7854b00b6 0x16e00485f712de 0x1a5434e820902d5)) (q (w 0xf7c2e9814f0502 0x1dc356872b19f2 0x16c2fb896f169e 0x1f600488830a96) (w 0x2e6c1ef83450245 0xd6c17886ad0e56 0x1f405d80b500ea 0x17dc4b7805b00ee)))) (q (q (q (w 0x242a58b4f1386 0xc01984eb0f42 0x15d401a405b805a 0x1e544f08792806b) (w 0x1f644186ac80ef 0x2d403a8465005d 0x35402a807d0176 0x15d44b7808719c2)) (q (w 0x2d3c4e18c750bee 0x1e8400480650a96 0xc275805b0066 0x1ac016c0e7005a) (w 0x364c33c40338012 0xbac3ea40558d56 0x1f5202dc42f0e7a 0x1d62178d8500ce))) (q (q (w 0x1ea4320877d0d59 0xd42e985cb04fe 0x16c03a8575124e 0xb42a580030066) (w 0x337c64d40358012 0xed42a5800110fe 0x2dc40db405b8012 0x1844c282c5060a)) (q (w 0x17dc004854b07be 0x129407e802a80fb 0xbbc03e87810e76 0xed46c3817300b6) (w 0x220c2a5800109d6 0x1e4c64787a10012 0x300c004854b0002 0x361c5cd86ac8057)))))) (q (q (q (q (q (w 0xd043d08883169e 0xac07580090a96 0xb4001803509d6 0x1b8402580548057) (w 0x2ec004854b0002 0xca01ac065016a 0xb40018075190e 0xd9a019c0090a96)) (q (w 0x12e45086f30e4e 0x242a58001060a 0x1ad42aa88b080ab 0x14c5b082e70de6) (w 0x242fb896f0a96 0xed42fb875d00aa 0x97c37c846680b7 0xbc02a8039130e))) (q (q (w 0xed405a80bb0002 0x194182808712de 0x16c004854b0bee 0x4202dc0b50176) (w 0x155408f40118026 0x15402585fb07aa 0x3a4032854b0002 0x16c3d040138012)) (q (w 0xac019800309d6 0x212402a405b805a 0x17dc1da88011426 0x241a0854b0002) (w 0x2d4019805b0f42 0xae016802b0176 0x3e40df897b0e91 0xda019c155094a)))) (q (q (q (w 0x24016802b00fe 0x26bc193811480ab 0x242a5873b07be 0x16e64787990f02) (w 0x323c01b80330f11 0x2c66a40338012 0x14543df88a30ed6 0x16c019878112a2)) (q (w 0xb42178003191e 0x2e004802b006e 0x1efc00687e713a9 0x9dc0ab80f90a2a) (w 0x12943c0879902aa 0x24008803700ce 0x2c05984eb0c72 0x2e016802b0006))) (q (q (w 0x4c1fd835b0869 0x2ec0048b0f04f6 0x3940864011816a 0x1b4c0f1403380ca) (w 0x97c235803505ba 0x17e401c802f05e2 0x152c000801306de 0x2d405d80e900ca)) (q (w 0x90c019823d0482 0x2c0048c030022 0xac31c800309d6 0x316a005c055005a) (w 0xd6c49585771732 0x1fc44e7898314a6 0x241a0854b0002 0x2e6417880ca8023))))) (q (q (q (q (w 0x17541fd85770af2 0x273c4c18a530022 0x241a0854b0002 0x154016800309d6) (w 0x2792001c79b0016 0x2e35687df0f22 0xe140a783d706c9 0x288c38f82d68023)) (q (w 0x300c16d804709da 0x9e40c48ba68027 0x130c58781c304f6 0x242a88bab145a) (w 0xae2fb80b500ca 0xb5c1c489870e39 0x194017800b198e 0x17dc05a80bb0026))) (q (q (w 0x242a881130056 0x2e6c4f2402b80ca 0x284c6c3899b10aa 0xd042a282e91002) (w 0x12a016c0091106 0xb437980bb0516 0x151417488011426 0xb60048c090682)) (q (w 0x1bda001c0030e99 0xfa442688830d0e 0xbe0048a8b076a 0x2cac1fe875d08e1) (w 0x97464d88b30aaa 0x9ec30940338bee 0xed401780330012 0x43c0a5880c805f)))) (q (q (q (w 0xce426816300c2 0x1b2a01ac14b0219 0x7540c28899181a 0x58c019873b04aa) (w 0xce46d884d03ee 0xd603080350f2d 0x281445c812f06f5 0x1cec3ca879f14ea)) (q (w 0xb2401980b3006a 0x2400185e70f32 0x1eec09587b28067 0x1e9409587a2806b) (w 0x4ac5e987b6806f 0x58c01a8003101a 0x1e040198037123e 0xcc43987948067))) (q (q (w 0x1e7c147884c806b 0x2fc0e887ac8073 0x1e5401a87990072 0x1d2a01ac0330006) (w 0xec4094878315c2 0xd43c2878f0f12 0xc2d1803309d6 0xd609387948067)) (q (w 0x1e541bc80330012 0x7b40548be68067 0x145441388af10c2 0x11e3cc8039957e) (w 0xce004806b0065 0x16dc0c2833b1319 0x2bb40b183270382 0x1942a8855d17a6))))))) (q (q (q (q (q (q (w 0x2401980030097 0x1d7a019c79f0f32 0xe43ca40558412 0x361c625813680b7) (w 0x16c01b80bf0912 0x1e5c2fb85a30f32 0x10201bc0330006 0xdc019878100ca)) (q (w 0x28b402881c28083 0x12a40b440518bee 0x144089800b1446 0x16e004855100ca) (w 0x32b4663816303f9 0x19402881130016 0x16c3dd80090aa2 0xcc14c805b8b46))) (q (q (w 0xde01b80410006 0xdc439800f0f25 0x3e01887810f2a 0x1e544398c710f25) (w 0x3e0078065006e 0x6e434c80530021 0x19fc42288230986 0x1d7447e80550d4e)) (q (w 0x204436d80bb016a 0x17dc0488c8f0476 0xcc00185a30f02 0x220c0054011801e) (w 0x254c63f400b9b0e 0x3c14c87990f2e 0x95456040378022 0x134030873b07de)))) (q (q (q (w 0x288a020c0f90216 0x2792029ccc7105e 0x7ea035c6ad14f2 0x14c03582f31a16) (w 0x14e2fb84c10986 0xdcc27683430075 0xdec10d822106fa 0x1d8c2b9858b13ca)) (q (w 0x130c029820b0236 0x55402a84b50982 0x1e6438880410166 0xa6401b84eb033e) (w 0xcc30885e70022 0x168c007842f0012 0x4c02d40118006 0xac00540378b46))) (q (q (w 0x154403280510002 0xdc27580090026 0x168c00780330022 0x2401a800b8006) (w 0x1ec400f87c2801f 0x162428a872c8023 0xac10387808057 0x10bc00187990b12)) (q (w 0xae00587a1001e 0x1cbc045823f1129 0x3e460a8515001a 0x1544001873b1a2e) (w 0x17c0a4814b0012 0x1e843c0879700ca 0x3c009842f0f32 0xcc01585a30016))))) (q (q (q (q (w 0xa43c440378006 0x34443c040298f92 0x4c01b80290f42 0x2c01980030b46) (w 0x23a005c00f0056 0xb3c6068163108e 0x97406d827f109a 0x282c2c985c2801f)) (q (w 0xdac39d83cb04aa 0x10ac049832714c2 0x157408d800f0166 0x1e7c16488b90962) (w 0xc2f3812b0802 0x9742a285810532 0x1e5c3ca80090016 0x34fc299400f8722))) (q (q (w 0x4a43c9401389d6 0x1e54433879f0026 0x2401a8003001e 0x4e12e8ca4801f) (w 0x8ec009820906b1 0x2412e85450b02 0x3c0058391025a 0x162007c009006a)) (q (w 0x204c3e040138dc6 0xb431380088053 0xae00485450002 0xce00486230f3d) (w 0xfec1d780970599 0x1fc44e789830ba2 0x2460483410a8a 0x3c2d1802b006f)))) (q (q (q (w 0x300c007c00b0006 0xee44f81328057 0x149431f846d0bad 0x1afc12381c30a4e) (w 0x2fc1a28a69000a 0x62c01d85ff04be 0x151403280bb016a 0x91c09c40058012)) (q (w 0x1b7437286730d86 0x256c0a58005167e 0x62c05a80bb017e 0x16004854500ca) (w 0x242a280130d71 0x2d405d80bf00ca 0x188403b87968027 0x168c00280bf0166))) (q (q (w 0x1b8c027400598ea 0xb5c38d871d0ce6 0x168c00980051446 0x62c05a80bb017e) (w 0x16004854500ca 0x173c59f852714a1 0x29a413e86e50da2 0x2fe40e081f309da)) (q (w 0x140f08165192a 0x62c63a80bb017e 0xd4004854500ca 0x2c001802b0012) (w 0x32243c94005801e 0x364014814910ce 0x200425e8373005a 0x233425a83cb0002)))))) (q (q (q (q (q (w 0x248c1d181bb06fe 0xdc00483410a8a 0x168c005800f000a 0x17f2001c74d0006) (w 0xd0450982e90656 0x1600485451002 0xf4c2458d5d06c5 0x97452980208017)) (q (w 0x28c116400f8682 0x197c60a83e30836 0x1ed400f87ce8027 0xa66518a288043) (w 0x362c3ca819f0c1d 0xb6245878a8057 0x2c6201bc3f9014d 0x3cc001403b916a))) (q (q (w 0xf8c26b803a8083 0x13e02087948077 0x1e04028c0f10005 0xc3df881880a7) (w 0x197c01d85be80ab 0x67c02a87928077 0x1e64004804f0f2e 0xc0828d5680b3)) (q (w 0x97413f827d002e 0x16e0ab8072802f 0x32741b28b510059 0x2c7c0a683dd00ae) (w 0x1a641d98003020a 0x351411d8cc50d72 0x1e5202fc87d097a 0x2ecc3c9406b81e6)))) (q (q (q (w 0x24039c0270f42 0x15429180590f2a 0x1de0d7879e80eb 0x148c02c812b00e9) (w 0x9c3d0405580aa 0x1f602a879880eb 0xf7437d8b110015 0x1e8412e805b0e76)) (q (w 0x1f41a08003001e 0x19c43bf405b881a 0x1e8427585e700b6 0x24033807d0682) (w 0x21f4418405b896a 0x34d435c88550cfe 0x17441fd819505e2 0x26744cb80170b9a))) (q (q (w 0x33dc007805b0fae 0x2403e805508e6 0x24033879f081a 0x88c5cd8224802f) (w 0x9740ca821d118a 0x97450e829e80b7 0xd6c1c4888a80fb 0xbc46918a23019e)) (q (w 0x3c001845500fa 0x11cc3f8834100b6 0x1e7c02c80550012 0x5c3cb800900ce) (w 0xcaa007c0530f2a 0x2f2c3cc87810476 0x3e00780550012 0x11542528ceb1031))))) (q (q (q (q (w 0x3c3cb8003002f 0x14400480670f3e 0x66c3d7400f8f2a 0x2424f879e80a7) (w 0x1c42f3805280b3 0x14e0048055001e 0x1545ef8bb30f4d 0x1e5a029c053001e)) (q (w 0x242f380530e22 0x3e0208795001e 0xce20680410065 0x12f44cb805f0189) (w 0xc0828a8b009e 0x14e019800f081a 0x1e6c30a818511f9 0x13c3b087990f42))) (q (q (w 0x24019800f00a6 0x13c0018105014a 0x1034019800f00a6 0x16f43cb40338f02) (w 0x179c00181b50066 0x133a019c009001e 0x12f415d843916a2 0xdac04e8a3280a7)) (q (w 0x21f402e8d3909be 0x175c1a380c507f6 0x1ad41d986f5190a 0x17dc545825d025a) (w 0x41400783e9000a 0x10403b40058006 0x229427a40558066 0x1e8c24484a91ab2)))) (q (q (q (w 0x23843cb805507d2 0x2400780410066 0x402987ae80b7 0x9c3cb805500b6) (w 0x24020803311c2 0x13ac015879e80a7 0xae020800900a6 0x238402780010009)) (q (w 0x14c01580271b0a 0x600480330082 0x1641068575005d 0x14c6c2804f0ef6) (w 0xcc01388e10002 0x240078003020a 0xf8c5ab40018082 0x57c56c84270806))) (q (q (w 0xe22a84a501ae 0x164b486f106f5 0x242a880510001 0x2d243cf4001801e) (w 0x37443c83c28013 0x212007c001015e 0x1de43ec402b8012 0x1c64415402f8002)) (q (w 0xb04404879b0f2e 0x1e7422b806d1b12 0x1e7c004802b0f2a 0x40d640098002) (w 0x2da019c1ed0057 0x43a087bf0e62 0x13e230841e8083 0x157459e85d9005d)))))))) (q (q (q (q (q (w 0x1cfa017c00102ee 0xbc000801f0bce 0x1a4031402f8f3e 0x146000824b0342) (w 0x1e7c033802f0f29 0x414c80d2805f 0x12c4071802880a7 0x28a2014c0010552)) (q (w 0x14c5fa4055866e 0xbe3cf802f0012 0x212029c0fb00a9 0xa6404f402f805e) (w 0x404085f080b3 0x40bb802880b7 0x43cf87790f3e 0x1e7c00480588053))) (q (q (w 0x1e32004c0010052 0x2601780090202 0x1004004844906ed 0x1e72004c0010f3e) (w 0x19546984029805e 0xa40408430805f 0x201a02cc0010f3e 0xad4218405d8002)) (q (w 0x18e4003823280bf 0x251c02f878680cf 0x16402e80670f76 0x36240048795000e) (w 0x26000879f0052 0x1e7c004802f0f41 0x17b2004c0010052 0x1e5a014c0010102)))) (q (q (q (w 0x3c3a6402f80f2 0x406440598f2a 0x174050807880bb 0x374429829705de) (w 0x1d3400081770012 0x5c3a6405980b2 0x224202cc0590f2e 0x120c39a885505fa)) (q (w 0xc3c69a8d0908fe 0x31a44d18549061a 0x17dc25e879d0aa2 0x17e00080dd0012) (w 0x143439483e50e75 0x136400186690f36 0xdec3ce855102b2 0x1e5c22a82b715b2))) (q (q (w 0x184406e806b00be 0x402c86390012 0x3dc28e40038e9a 0x5dc004861115d2) (w 0x218410040598002 0x55c02fc59b0fc2 0x125c24e87cf02de 0x214c06e817700ba)) (q (w 0x15c45040678002 0x191400a800b06d2 0x1e641ed83410866 0x10345d0806701da) (w 0x5c3cb82ef0f2a 0x2402e8059001e 0x3740bb8353052e 0x1092007c00110a6))))) (q (q (q (q (w 0x125c24e815700be 0x3c3e9800101ba 0x4001817710a6 0x5661b8b12801f) (w 0xc5c5f185971569 0x55c00287e110c2 0x1bf430c40058002 0x1c8c35b848b0016)) (q (w 0x281c5cd85cb0b0a 0x274425d84b7147e 0x15440c785490682 0x145c14a400b8002) (w 0x186c30c82ef0392 0x17d411385c30aa6 0xedc2948acf0536 0x8b42c4833b077e))) (q (q (w 0x128460a8d490e82 0x168c3d0800b0f32 0xd421780dd0532 0x161a005c0010012) (w 0x13e4274847f107e 0x3740ae814d000a 0x30c000873b09d6 0xf6c39480ed0f32)) (q (w 0x19c43d0879b115a 0x103427585510016 0x3c01a80090c22 0x33b402740058006) (w 0xf1c15683950bc6 0x115456c837b094a 0x428a82b701ba 0x197c39c87988017)))) (q (q (w 0x10bc3d084d70026 0x37422a8ad906f6 0x5e0008551056e 0x1d0a027c341194d) (w 0x1f1426b8729002a 0x1d1a00ac5510f92 0x1ca40ac85ef0432 0x2430887cf0cd2)) (q (w 0x37422a8ad9056e 0x2c3cb40578002 0xdec027801500ae 0xadc06e845515b2) (w 0x143cb80170aa2 0x4001800f006a 0x1c74d0f3a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,136353736482840),(3,2040039),(4,1745020),(8,1008875593884500054),(9,9408924972110761869353),(14,16979255381),(15,17114521721),(16,1080933187922559062),(18,66498447197159077107204240),(19,17114497145),(20,17181909032),(21,124259512541371),(22,1837537373954220110),(23,1080990369439539287),(24,1499222),(25,1017933926738804908),(26,8456708182),(27,382833457862180883),(28,1085494518219448360),(29,140203907670241),(31,56221839806623085169639464),(32,1148550411634516008),(33,1824004581080956953),(34,8892371079507343696007),(35,1085485721991299112),(37,9335137995808942923801),(40,1085463727195611176),(41,14430150853),(42,118211795787922),(44,8855477611153617035304),(45,16711876648),(49,792724803009544232),(53,1253462),(54,139104932995124),(55,79723788017704),(57,116556353511511),(58,14228111481),(61,77380624486819677278044305),(64,136901613223976),(65,6457081081462711713832),(67,38387896287282397079478280),(70,9372026980363782176934),(76,468421095859625989),(85,572013784035156023),(86,572025879736803407),(99,1393950399820045201701611512736938624844898329),(102,9408839364679943987252),(104,117107988783156),(111,10000310324),(112,1405099412452957890651952283650795377183105042),(113,14295408692),(116,4464621020429662101529),(119,136903761068118),(122,572024230469443663),(144,16711868629),(157,103366442139700),(176,8892344050210917417096),(184,69826572509271),(187,11073388584),(189,8117414167029421744180),(190,11611185204),(191,5030592245946530158944267355177092),(192,11074052148),(197,4685941425711475925000),(201,2287671014957313785863),(204,38085000704551694606196761),(207,123703179010133),(209,127005338427432),(210,100616522227752),(212,127004801294376),(215,16980295892),(216,819750800901324841),(220,237713202851774116047855476780),(221,463918594938707993),(222,8522958762590473715752),(223,80274080735272),(226,959370086669647924),(227,140204444491991),(229,1139543211977138216),(230,101716033871912),(233,5132043908648479122925895566794792),(235,792724804889280552),(236,828753601908244520),(238,828759099466383400),(242,220455974060076),(245,846777896961876020),(250,279807698175818431620207411216),(253,68727664771117),(266,8707709969686982205492),(280,1139540462862303411),(282,77077544414117043821928500),(292,97318524297256),(293,132503030849576),(294,123709488275508),(298,132503030603816),(299,1153061708514386092),(308,12282388532),(309,12550823988),(310,12013690932),(312,6051022999119355945012),(313,118761551667348),(314,738659064540209212),(328,1130506872912248884),(329,828760198978109492),(330,846774597487591476),(331,846777896022474804),(338,138553498247253),(340,959370085729984564),(343,138553499222109),(344,101717106917416),(346,136901614297140),(349,6510305367),(350,56630687809591),(354,4686022496006152257583),(355,124257967702056),(357,1116994424628510761),(362,2662693),(373,572023680042459191),(379,17114587340),(381,12685107252),(383,77380661366797579128127543),(386,4612235519711314026504),(395,12685000756),(400,1085498917339742412),(423,7822266265148872368180),(425,1022418281489924148),(429,68725852823612),(450,68727664648261),(461,9445881516150320767028),(462,77380587498732847335899188),(469,4686036006255144476759),(470,4685981958110806728745),(473,224854020571180),(476,1139542110049198132),(480,10000318516),(492,9445881440825787473975),(514,101167016222772),(515,8781690633751414628404),(516,828762946682650664),(520,1148550408010080308),(526,139104395993140),(529,8006846298077017702452),(541,846779546632224820),(543,117110337478708),(545,136903627317300),(552,1017930623573082164),(556,1017911383931650100),(558,132506319167540),(560,97868145918004),(569,15436030057),(571,132506654974148),(573,959367887646138420),(574,72846562344937013403631668),(584,572019281995685929),(586,9335065899184054960180),(588,120411020501140),(592,132506654711860),(595,116556286443604),(610,3542202753600629358668),(614,38388006891177951707627582),(623,572025879132758024),(638,589329282504320495348472946696),(639,37782363340203724858834988),(669,4686036006805437251688),(705,7231862348606625349765),(707,9408830365177337749556),(712,102815344263220),(719,882806693041438772),(738,4686017986907825692713),(761,1121528813467402393),(795,1040455223410860057),(803,1761304),(828,218254266122244),(830,213858904293420),(831,222652312633348),(836,14967038078),(837,27203967239144241109204998),(844,3318049),(847,3252517),(858,217707194990636),(859,216060075294796),(860,222105241501740),(885,3252551),(889,217709342736460),(901,76473708756679523212951740),(904,136354543091924),(916,62129386627089),(918,1071983720074502199),(932,1499268),(942,8523571287),(953,1148555359436914863),(956,16980090932),(991,127007888285736),(997,117661972242536),(1003,56631157776466),(1005,108310284689493),(1007,69827377741886),(1015,468430990793433126),(1016,6912983127),(1017,34155954861285006192615444),(1025,6509764625),(1026,1040401338749927479),(1028,2039910),(1035,468425493705162760),(1037,8486511197877111808041),(1043,132506654711848),(1049,468421095188398085),(1053,572025878461775924),(1054,141295700902008),(1059,132503634845736),(1072,14832804046),(1077,69825498669118),(1087,69827377725500),(1097,495453140528062471),(1101,4132561616001506328620),(1102,6912925781),(1104,3320792278522472734724),(1107,9372081020809457844379),(1111,1085494518957334568),(1116,16980336855),(1123,130300517498972),(1127,69827377856604),(1128,62128917299292),(1131,139103388934184),(1138,508933148923707417),(1140,136901614051380),(1142,62128917282848),(1144,508960090381033489),(1146,833265998501306502),(1147,508960088904769544),(1148,508960088904769561),(1160,4132561614353581309996),(1169,544979540074897433),(1170,124259042361493),(1181,8707709976289488437393),(1187,56630687752233),(1197,2751725593),(1217,495453140528324678),(1222,15503769766),(1233,69827377872990),(1239,508963937061117969),(1245,1085494518957334694),(1246,1040401339421220919),(1247,1824004580007124998),(1255,6912925778),(1266,69827377872958),(1272,508963939007627272),(1278,4161200147),(1282,1318928),(1291,807167736395659412763515887655),(1292,274751466596843564),(1293,4612172457768168833068),(1299,88255421988844984502124548),(1300,14429601924),(1301,1761412),(1306,314470621930798349222781698064),(1318,6567824606745649446964),(1321,8255103046),(1347,463901000940683289),(1356,1783495277937418316),(1358,14967038156),(1375,132506655056079),(1389,990912328840544404),(1396,15839584420),(1397,140204444623032),(1410,52232909922324),(1415,544961945942655001),(1425,27808430148951558582378502),(1436,136905372737751),(1438,139104396001444),(1445,1153060607593439420),(1447,572025879736934462),(1454,1135039063399170237),(1456,218254735982601),(1470,1139548160517439581),(1481,38386715538020300621275180),(1484,4612235519711314026566),(1485,468430990793498671),(1488,131956831363177),(1489,4685756755037546512428),(1497,69825498636373),(1508,140204444491960),(1516,563012081197359145),(1523,1085494518420775118),(1537,2751668244),(1540,6912925715),(1542,33539064520742),(1573,69825498677327),(1576,495453140528062502),(1581,3542193746401240399948),(1583,4686022496006420889679),(1588,572025878663061566),(1589,130857387704455),(1595,4464575966839121977352),(1613,69827377856572),(1623,14647174208971610841094),(1627,46730922057736),(1630,468418346275381273),(1633,68726725271643),(1644,14228693133),(1648,4612235519711716900941),(1661,563017030140862524),(1666,468412297619251205),(1668,4686035995257410584622),(1674,68725584339004),(1678,139644487000149),(1691,3837359663229853573145),(1694,122105344938054601393897476),(1698,69825297080375),(1702,21104030014087648602418576122127507497),(1705,1783494178157273166),(1709,69826370822199),(1713,131956831232041),(1718,15503646772),(1722,1499160),(1729,1035951067718557792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa4408180490469 0x129406685870ee6 0x40ad84db01c6 0xb1c1548054800b) (w 0x1bc2c1400b80b2 0x7b4028800d066e 0x3ec2c8815300f6 0x3e000817701c6)) (q (w 0x19ac40186390e76 0x18e400180090c22 0x9b40688292802b 0x148c00a879a802f) (w 0x1e6c02387950f2e 0x19ac00740158f2a 0xe400f80090c22 0x200c3a380150042))) (q (q (w 0x540088003003e 0x200c0fa400f8f2a 0xb145a78575061a 0x462fb854b07b6) (w 0x443cc85150015 0x42d1800902ee 0xc00787950f2e 0x2ac1d5400b806a)) (q (w 0x460048797001f 0x1fc44c18b9b01c1 0x1e641a08c09057a 0x1e843cd804108e6) (w 0xc00580110576 0x360c0cc87ba802b 0x543e187bd0082 0x4600580030022)))) (q (q (q (w 0xbfa00ac9bd005d 0xbdc3cc85150b2a 0xdec00a87a107b2 0x19c4071849904e6) (w 0x41422f80090c22 0x152c000842f0006 0x1e5c00885a30016 0x4612687948017)) (q (w 0x7b200ac0010016 0x71200fc847008a 0xaa4006801f04d6 0x154c1858c9b05de) (w 0x2ba43df8827100a 0x5dc00482eb0f32 0xf643cc401f8002 0x1e8401d865f08e6))) (q (q (w 0x2c00a879b003e 0x460008010802b 0x15dc0dc8c5b03f5 0x260c5298b9907f6) (w 0xd043f882bd139e 0x6fc39d401f8a96 0x26bc10181a903ae 0xaa4193857108a2)) (q (w 0x2ba402c82c7072e 0x5dc00486110a2a 0x1e62010c0010b46 0x152c010840d003e) (w 0x2c27580150022 0x5a005c0030012 0x2c3ce40118002 0x1f0c2c484068017))))) (q (q (q (q (w 0x7c451a40158002 0x63c5438c770316 0x1e6400bc0650aa2 0x864ad814b003f) (w 0xe1451382d5065d 0x5c04a8cbd0036 0x15440c78a8718ee 0x5e00085f700ca)) (q (w 0x1e5c00b824d0f65 0x1034004895b0042 0x2b6a00bc0350002 0x2f9c02980e310c2) (w 0x6e3ca8001157e 0x5a010c6370f2d 0x1e6200bc79b0036 0x2c00b801b8922))) (q (q (w 0x32bc54c402f8006 0x21fc41d8d090326 0x35141d940398002 0x2f6401c84ef005a) (w 0x137c4ad83db11f2 0x1942fb8305010e 0x2400b80210a9a 0x2c01787950a46)) (q (w 0x205a00bc0350006 0xc3c6848c5b070a 0x242fb840d100a 0xe1465e40218002) (w 0x233c0fd89110706 0x1e62016c5510bee 0x19426f800f0042 0x243ae85c50aa2)))) (q (q (q (w 0x31a41ed8d4c801f 0x53c35b86948043 0x1ca408683050042 0x3c2a680ad00ca) (w 0x5c00585f70eba 0x1cb2007c0090006 0x145413984990642 0x13ac22f87990f36)) (q (w 0x2cc4a3842f020a 0xc00b800b1806 0x5400987a08043 0x251c3cc879b085e) (w 0x3c00b800b0042 0x11fc2aa8a1a8027 0x64216823d1142 0x117c5ec80c7064e))) (q (q (w 0x13ac15d83db13e2 0x15342178105081a 0x2cc074894700ca 0x4c3cb80011806) (w 0x24001800b002e 0x1e84002873a802b 0x543cc85150596 0x3c21781050532)) (q (w 0x4c2a68729128e 0x1e74001800b002e 0x166ba80038f02 0x137c41d84b90059) (w 0x2e000855100ca 0x694158803d03b1 0x38c204400f8002 0xa009c0010562)))))) (q (q (q (q (q (w 0x226c64d40158062 0xfcc3eb401790fe 0x248c19384f10852 0x1e644ad83410376) (w 0x117c0008d6d01c6 0x54217810509d6 0x6600280030026 0xc9c21583f3139d)) (q (w 0x1e643cb81bb094a 0x640008d6d01c6 0x140018013002a 0x1609080038f3a) (w 0x146a009c05b0005 0x167c1a9833116ba 0x38c00080090c22 0x1600287948013))) (q (q (w 0xc5c17d824b007d 0x3400984230002 0x20421f81770022 0x1e62008c0010006) (w 0xc0038011128e 0x242114011800a 0xc0bb80810026 0x12004c0010022)) (q (w 0x1c3cc8009128e 0x1d22002c7810006 0xc15a826908f6 0x852001c001000a) (w 0x17643bc800116fa 0x233a002c55d167a 0x413a800984e2 0x4e0c08a288023)))) (q (q (q (w 0x1e52004c00919f5 0x178423040158c8e 0x1ca00cc00108ba 0x563ce80150006) (w 0x1600081770009 0x37c1bd84e502fd 0x1c2c5a5839d0ad2 0xc07d88b90ef2)) (q (w 0xc3c940218002 0x16002879e805b 0x22017c02d0912 0xbc00280010bee) (w 0x16000802d02ee 0x2600184eb055d 0x1e5416581eb1455 0x242ae87790462))) (q (q (w 0xb45d9810508fe 0x260008005002a 0x242d1800b0f3d 0xa5a004c015000a) (w 0x3ec08480b30026 0x12c00f400b8002 0xb2c3bc800b0296 0x2ecc2d181050f2a)) (q (w 0x240028015005a 0xc01387a10002 0x34140de40058f02 0x16942d48b230cf2) (w 0x27940c986f30f32 0x2e8c4fe886b169e 0x17dc2ab855501ea 0x1e7c3cd887f119e))))) (q (q (q (q (w 0x9c27587a1054a 0xb400280010006 0x19bc0104009802a 0x11fc005c003035e) (w 0xc013810509d6 0x32009c00102ee 0x6fc07f83c103a6 0x23c439d8a0501f6)) (q (w 0xc27581af0f36 0x5fa009c0130002 0x15a40c080fb153a 0x19bc385800b1696) (w 0x43bc8003035e 0x414001802708fe 0x153469b400b89d6 0xb400280130f36))) (q (q (w 0x289a00fc009002a 0x2a6434f86eb142e 0x23dc62584910132 0x7c03283db11a2) (w 0x2c3cd854d003a 0x1401680090026 0x9c3d08001002a 0x852002c7810006)) (q (w 0x261778001118e 0x3472002c0050f39 0x110c3ca802d15d6 0x1d34000800511d2) (w 0x5f42b0893a8017 0x4e12b84110736 0x10ea005c00b0f35 0x167a00ac00105f6)))) (q (q (q (w 0x77400680df0046 0x3ec00a8847007e 0xa5a00ac00102ee 0x1b43cf401d869e) (w 0x116a00fc0050002 0x86040805b002a 0x1cea017c163150d 0x414010403984aa)) (q (w 0x400184eb000a 0xbc2fb80088043 0x13ac15785f70c3a 0xbe00187930c22) (w 0x52c34480130e75 0x62009c0010f42 0x4c12b810f0166 0x1e5401787a10cb6))) (q (q (w 0x1e640108065128e 0x14005801f000e 0x72005c79b0f02 0x5dc04080010006) (w 0x6fc0ee40138002 0xc5c22d824901f6 0x5dc04080130be2 0x1e5200cc0010006)) (q (w 0x202401680f3113a 0x19b200ec74d000a 0x168c27586390ef2 0x4e01480130002) (w 0x23b40a580190e75 0x20f4244810509d6 0xa401685e70026 0x4e00e80050016))))))) (q (q (q (q (q (q (w 0x300c4df80bd1a79 0x1940c788f9068a 0x1c6b1802d0002 0x1c00987990b46) (w 0x1e0400e800b000a 0x2e0008294800b 0x9aa009c00104d1 0x43bc40198002)) (q (w 0x7e0008316803b 0x1012010c0010771 0x420e402f8002 0xf60008a4c8077) (w 0x2e8a01fc0011431 0x422c40418002 0x11e0008d6c808b 0x1252024c00108f9))) (q (q (w 0x4684404b8002 0x14600083c0809f 0xad2029c0010941 0x447440558002) (w 0x16600080de80af 0x20202ec001058d 0x40bb405f8002 0x1a600082b080cf)) (q (w 0x4ea036c0010811 0x40bd406f8002 0x6000806280e3 0x1e5a014c6670051) (w 0x15c2f94063800a 0x18c0cf806a80af 0x2c4453406b805a 0x640388131001a)))) (q (q (q (w 0x26ec1a881ed003e 0x1c60298515131a 0x18c03580570f39 0x5a02bc79b0e9a) (w 0xfa00bc30d0082 0x7041098c0d03ee 0x154c0c281b11936 0xc0248c6b0a6e)) (q (w 0x2d84419403f8a2a 0x1ae435a833f0cfe 0x164006404989fe 0x1ae4c6807106a2) (w 0x2624280091a29 0x2038c4df0d15 0x1c402680610072 0x17dc0048185032e))) (q (q (w 0x60338011091a 0x9946a98b6100e1 0x1fbc150857f068a 0x24239800118a2) (w 0x19c008848d0bee 0x148c0e5879f005a 0x582000c05700c6 0x157c00f802519b2)) (q (w 0x6a40e688f500ba 0x14540298ae9115e 0x3ec0aa879900d6 0x72c0338003002a) (w 0x19c008847f0002 0xc013879f005a 0x10bc01a80630396 0x60318b390f3a))))) (q (q (q (q (w 0x26031803b0f3d 0x62c0f880170545 0x151c0328a8718ee 0x2402b8001031e) (w 0x11dc3ed84c48023 0x7b4015837b06fa 0xfc2b9858d1346 0x2afc032855109be)) (q (w 0x143cc851500a6 0x24008802d085e 0x10bc01a80570002 0x60318b390f3a) (w 0x1c443ca89470051 0x2603180010006 0x463cc80070e21 0x18c00080030012))) (q (q (w 0x33642f0805c8003 0x19c001804b0016 0x113402d4009803a 0x1e04000879a802b) (w 0x2402c8a2a8003 0x26031879f02aa 0x13c380835b091d 0x14ec2ab867d0082)) (q (w 0x33844d18d5b000a 0x2d3c18785750bee 0x99401b40178002 0x2c143f980490232) (w 0x1a3435c8893137e 0x356c29d855703ca 0x2d3c18785751346 0x168c5d08009002e)))) (q (q (q (w 0x263cc86470002 0x2403180150f39 0x7b400c800a8013 0x7b400c803c8017) (w 0x1cec0ad88d70106 0x191c2a589af0f3e 0x8c66c8327124a 0x19c28d83970672)) (q (w 0x17400080630006 0xdea00bc0090a2a 0x14dc1a681a30066 0x68c00540198a6a) (w 0x8ac0eb400b8042 0x235c00c800b011a 0x249400a80170fa2 0x146c1cb83390046))) (q (q (w 0x18c31c800300ce 0x145402e80010b46 0x2e4c14e400b8012 0x1234242854b18be) (w 0x17dc00188cf0f26 0x96c0c2879d0002 0x79c0f78045011a 0xe5c00586110ae2)) (q (w 0x249428d805d0aa6 0x19c00a80090a2a 0x18e400085a30006 0x6c000400980c6) (w 0x3fc037400b8012 0x1a640a78042802f 0x90411e86b88033 0x1a5c0a7810c8037)))))) (q (q (q (q (w 0x61c35c81670cf2 0x6c58788e5031a 0x5a00cc01900ca 0x1c3cf801d0596) (w 0x240058647020a 0x169c2d484fc802f 0x1f7c26685731986 0x15342fb830513ca)) (q (w 0x19465b80188037 0x191c032801b061a 0x2c28a802d0e52 0x2421780050a9a) (w 0x1e72004c001002e 0x26004800b000e 0x2403180030e21 0x5e0b884a68017))) (q (q (w 0x5c1fa89cf0021 0x2c2f3805b01de 0x18c00080050006 0xeb440440178012) (w 0x2400b800b0f2a 0xc03a40018002 0x1f22004c79d0002 0x2f243dc87af113a)) (q (w 0x1c02f8063002a 0x2e00080030012 0x18a000c0010f41 0x60008009038e) (w 0x2400380051035 0x42002c00b0002 0x40028795128e 0x63c080030016)))) (q (q (w 0x1b4033800f00a1 0x32002c00100d2 0x4c07e80f9005e 0x151c3e5400780aa) (w 0xc21787990f3a 0xc40028001008e 0x80070002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h75 h78 h79 h96 h100 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1104 85),(R u121 Z2093 121),(R Z3129 u53 53)⟩,⟨(R u78 Z293 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3327⟩,⟨(R u79 (R u75 Z557 75) 79),(R u78 Z1543 78),Z2474,Z3742⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),Z2824,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1143 21),Z2154,Z3186⟩,⟨Z404,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2366,Z3493⟩,⟨(R u78 Z654 78),Z1597,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3818⟩,⟨Z968,Z1958,(R Z2858 u117 117),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1195,(R u75 Z2205 75),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1436,Z2394,Z3547⟩,⟨(R u79 (R u75 Z761 75) 79),(R u36 Z1773 36),(R u36 Z2653 36),Z3909⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),(R Z2907 u116 116),Z4139⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1245 57),(R Z2275 u100 100),Z3301⟩,⟨(R u78 Z503 78),(R u85 Z1478 85),(R u79 Z2424 79),Z3635⟩,⟨(R u78 Z818 78),(R u36 Z1831 36),(R u114 Z2792 114),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u21 Z1046 21),Z2035,(R u121 Z2943 121),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u79 Z334 79),Z1317,Z2341,Z3417⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R Z1548 u96 96),Z2484,Z3749⟩,⟨Z942,(R u37 Z1913 37),Z2837,Z4058⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),(R Z2167 u122 122),Z3198⟩,⟨(R u75 (R u65 Z434 65) 75),(R u75 Z1375 75),(R u78 Z2370 78),Z3500⟩,⟨(R u78 Z709 78),(R u36 Z1723 36),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨Z972,(R u37 Z1969 37),Z2863,Z4120⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1214,Z2252,Z3246⟩,⟨Z488,(R Z1443 u96 96),(R Z2408 u15 15),Z3601⟩,⟨Z777,Z1785,(R u36 Z2657 36),Z3923⟩,⟨Z1017,Z2009,(R Z2911 u116 116),Z4153⟩⟩,⟨⟨Z173,(R u121 Z1265 121),(R u37 Z2284 37),(R Z3312 u96 96)⟩,⟨(R u79 (R u75 Z539 75) 79),(R u85 Z1490 85),(R u79 Z2428 79),Z3644⟩,⟨Z897,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u114 Z2796 114),Z4027⟩,⟨(R u85 Z1062 85),Z2051,Z3097,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1128,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨(R Z349 u69 69),(R Z1337 u122 122),(R Z2353 u14 14),Z3449⟩,⟨(R u75 Z600 75),(R (R Z1574 u15 15) u32 32),Z2488,Z3757⟩,⟨Z946,(R u101 Z1934 101),Z2841,Z4064⟩⟩,⟨⟨Z87,(R u85 Z1168 85),Z2181,(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),Z1422,(R u78 Z2374 78),Z3517⟩,⟨(R u78 Z720 78),(R u114 Z1755 114),Z2636,Z3866⟩,⟨(R Z983 u81 81),(R u37 Z1973 37),(R (R Z2884 u64 64) u184 184),Z4124⟩⟩,⟨⟨Z149,Z1221,Z2259,(R Z3262 u123 123)⟩,⟨Z495,(R u21 Z1449 21),Z2413,Z3608⟩,⟨(R u79 (R u78 Z804 78) 79),Z1811,(R u36 Z2667 36),Z3930⟩,⟨Z1029,Z2019,(R u57 Z2926 57),Z4165⟩⟩,⟨⟨Z181,(R u121 Z1277 121),(R Z2299 u173 173),(R Z3316 u96 96)⟩,⟨(R u79 (R u75 Z544 75) 79),Z1507,Z2444,Z3663⟩,⟨Z921,(R u37 Z1879 37),(R Z2803 u117 117),Z4033⟩,⟨(R u21 Z1077 21),(R Z2058 u100 100),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),Z2145,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z400,Z1341,(R u78 Z2359 78),Z3473⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1591 79),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3774⟩,⟨(R Z957 u17 17),(R u101 Z1938 101),Z2851,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3211⟩,⟨Z469,Z1429,Z2385,Z3524⟩,⟨(R u79 Z753 79),(R (R Z1760 u97 97) u100 100),(R (R Z2644 u116 116) u123 123),Z3900⟩,⟨Z992,(R u101 Z1986 101),Z2889,Z4132⟩⟩,⟨⟨Z155,(R Z1232 u96 96),Z2268,Z3293⟩,⟨Z499,(R u21 Z1461 21),(R u79 Z2417 79),Z3612⟩,⟨(R u79 Z810 79),(R u36 Z1819 36),(R (R Z2776 u50 50) u53 53),Z3938⟩,⟨(R Z1039 u116 116),Z2025,(R u121 Z2939 121),(R Z1039 u116 116)⟩⟩,⟨⟨Z285,Z1296,(R u101 Z2313 101),Z3321⟩,⟨(R u79 (R u75 Z550 75) 79),(R (R Z1524 u14 14) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u114 Z925 114),(R u101 Z1895 101),Z2813,Z4041⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),(R u57 Z3111 57),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3328⟩,⟨(R u75 Z562 75),Z1544,Z2479,Z3745⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),(R Z2829 u53 53),Z4054⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),Z2158,Z3188⟩,⟨Z405,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2367,Z3495⟩,⟨(R u78 Z705 78),(R u79 Z1598 79),Z2594,Z3820⟩,⟨Z969,(R u37 Z1959 37),Z2859,Z4114⟩⟩,⟨⟨(R u65 Z126 65),Z1201,(R u75 Z2211 75),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u14 14),Z1440,Z2399,Z3551⟩,⟨(R u79 (R u75 Z762 75) 79),(R u36 Z1774 36),Z2654,Z3911⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),(R Z2908 u116 116),Z4140⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1248 57),Z2276,Z3302⟩,⟨(R u78 Z504 78),(R u85 Z1481 85),Z2425,Z3639⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2793,Z4023⟩,⟨(R u21 Z1050 21),Z2045,(R u121 Z2944 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1110 85),(R Z2112 u97 97),(R u121 Z3144 121)⟩,⟨(R u79 Z335 79),Z1325,Z2343,Z3420⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1553,Z2485,Z3752⟩,⟨Z943,(R u37 Z1914 37),Z2838,Z4061⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),(R Z2168 u122 122),Z3199⟩,⟨(R u75 (R u65 Z443 65) 75),(R u75 Z1381 75),(R u78 Z2371 78),Z3501⟩,⟨(R u78 Z713 78),(R u36 Z1725 36),(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨Z980,(R u37 Z1970 37),(R (R Z2880 u64 64) u184 184),Z4121⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2253,(R Z3258 u123 123)⟩,⟨Z489,(R Z1445 u96 96),Z2409,Z3602⟩,⟨Z795,(R Z1791 u33 33),(R u36 Z2664 36),Z3924⟩,⟨Z1020,Z2011,(R u57 Z2923 57),Z4162⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R u37 Z2285 37),(R Z3313 u96 96)⟩,⟨(R u75 Z541 75),(R u85 Z1493 85),Z2435,Z3645⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u114 Z2797 114),Z4030⟩,⟨(R u85 Z1066 85),Z2052,(R (R (R Z3099 u116 116) u122 122) u123 123),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3167⟩,⟨Z370,(R Z1338 u122 122),(R Z2354 u14 14),Z3469⟩,⟨(R u75 Z601 75),(R (R Z1576 u15 15) u32 32),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3765⟩,⟨Z953,(R u101 Z1935 101),Z2842,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z88,(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨Z459,Z1423,(R u78 Z2375 78),Z3519⟩,⟨(R u78 Z721 78),Z1756,Z2639,Z3868⟩,⟨(R Z988 u81 81),(R u37 Z1974 37),(R (R Z2885 u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u36 Z150 36),Z1224,Z2261,(R Z3263 u123 123)⟩,⟨(R u78 Z496 78),(R u21 Z1452 21),Z2414,Z3609⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1813 u97 97) u100 100),Z2753,Z3931⟩,⟨Z1036,(R u36 Z2022 36),(R u57 Z2927 57),Z4166⟩⟩,⟨⟨Z184,(R u121 Z1280 121),(R u101 Z2304 101),Z3317⟩,⟨(R u79 (R u75 Z545 75) 79),Z1518,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u114 Z922 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z4034⟩,⟨(R u21 Z1078 21),Z2064,(R (R Z3104 u116 116) u122 122),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1140 21),Z2147,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,Z1352,Z2361,Z3488⟩,⟨(R u79 (R u78 Z645 78) 79),Z1592,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3810⟩,⟨(R Z959 u17 17),(R u101 Z1939 101),Z2852,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),Z1188,Z2198,Z3227⟩,⟨Z473,Z1430,Z2387,Z3525⟩,⟨(R u79 (R u75 Z755 75) 79),Z1765,(R (R Z2645 u116 116) u123 123),(R (R Z3903 u32 32) u96 96)⟩,⟨Z995,(R u101 Z1987 101),Z2893,Z4134⟩⟩,⟨⟨(R u36 Z156 36),Z1235,(R Z2271 u100 100),Z3295⟩,⟨Z500,(R u21 Z1462 21),(R u79 Z2418 79),Z3613⟩,⟨(R u79 Z812 79),(R u36 Z1821 36),(R (R Z2778 u50 50) u53 53),Z3939⟩,⟨(R Z1040 u116 116),(R u36 Z2028 36),(R u121 Z2940 121),(R Z1040 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z1305,(R u101 Z2320 101),Z3322⟩,⟨(R u79 (R u75 Z551 75) 79),(R u78 Z1532 78),Z2462,Z3690⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2814,Z4043⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),(R u57 Z3112 57),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1107 85),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u79 Z331 79),Z1315,Z2335,Z3352⟩,⟨Z565,(R u78 Z1545 78),Z2482,Z3746⟩,⟨Z936,(R u37 Z1910 37),(R Z2830 u53 53),Z4055⟩⟩,⟨⟨(R u65 Z66 65),(R Z1154 u151 151),(R Z2164 u122 122),Z3192⟩,⟨(R u1 Z414 1),Z1369,(R u78 Z2368 78),Z3496⟩,⟨(R u78 Z706 78),(R u79 Z1599 79),Z2610,Z3821⟩,⟨Z970,(R u37 Z1960 37),Z2860,Z4115⟩⟩,⟨⟨(R u65 Z127 65),(R Z1203 u32 32),(R Z2217 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u14 14),(R Z1441 u96 96),(R Z2404 u15 15),Z3559⟩,⟨(R u79 Z764 79),(R u36 Z1775 36),(R u36 Z2655 36),Z3916⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1998 101),Z2909,Z4150⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1251 57),(R u37 Z2278 37),Z3304⟩,⟨Z505,(R u85 Z1482 85),(R u79 Z2426 79),Z3641⟩,⟨Z894,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2794,Z4024⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1111 85),Z2117,(R u121 Z3150 121)⟩,⟨(R u79 Z344 79),Z1328,Z2346,Z3446⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1566,Z2486,Z3754⟩,⟨Z944,(R u101 Z1932 101),Z2839,Z4062⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1166 85),(R Z2169 u122 122),Z3200⟩,⟨(R u75 (R u65 Z446 65) 75),(R u75 Z1384 75),Z2372,Z3505⟩,⟨(R u78 Z718 78),(R u36 Z1727 36),(R (R Z2618 u59 59) u179 179),Z3825⟩,⟨Z981,(R u37 Z1971 37),(R (R Z2881 u64 64) u184 184),Z4122⟩⟩,⟨⟨Z141,Z1218,Z2255,(R Z3259 u123 123)⟩,⟨(R u78 Z491 78),(R Z1446 u96 96),Z2411,Z3603⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1808,Z2665,(R (R Z3925 u32 32) u96 96)⟩,⟨Z1023,(R u36 Z2016 36),(R u57 Z2924 57),Z4163⟩⟩,⟨⟨Z178,(R u121 Z1271 121),(R u37 Z2287 37),(R Z3314 u96 96)⟩,⟨(R u75 Z542 75),Z1496,Z2437,Z3651⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1873 37),(R u114 Z2798 114),Z4031⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168⟩,⟨Z373,(R Z1339 u122 122),Z2356,Z3470⟩,⟨Z617,(R (R Z1577 u15 15) u32 32),(R u121 (R u114 Z2516 114) 121),Z3769⟩,⟨Z954,(R u101 Z1936 101),Z2849,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1171 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z462,Z1424,Z2382,Z3521⟩,⟨(R u78 Z722 78),(R u114 Z1757 114),(R (R Z2641 u116 116) u123 123),Z3871⟩,⟨Z989,(R Z1983 u167 167),Z2887,Z4129⟩⟩,⟨⟨(R u36 Z151 36),Z1227,Z2262,Z3291⟩,⟨(R u78 Z497 78),(R u21 Z1456 21),(R u79 Z2415 79),Z3610⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1814 u97 97) u100 100),Z2767,Z3933⟩,⟨(R Z1037 u116 116),(R u36 Z2023 36),(R u57 Z2928 57),Z4167⟩⟩,⟨⟨(R Z191 u100 100),(R Z1282 u81 81),(R u101 Z2307 101),Z3318⟩,⟨(R u75 Z546 75),(R (R Z1521 u14 14) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z923,(R u101 Z1889 101),Z2811,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3105,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1141 21),Z2148,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2362 78),Z3489⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1595 79),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3816⟩,⟨(R Z962 u17 17),(R u101 Z1941 101),(R Z2855 u117 117),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1189,(R u75 Z2200 75),Z3231⟩,⟨Z474,Z1434,Z2388,Z3545⟩,⟨(R u79 (R u75 Z756 75) 79),(R u36 Z1770 36),(R Z2646 u123 123),Z3907⟩,⟨Z1001,(R u101 Z1988 101),Z2900,Z4137⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1239 57),(R Z2273 u100 100),Z3296⟩,⟨Z501,(R Z1470 u157 157),Z2420,Z3632⟩,⟨(R u78 Z814 78),(R u36 Z1822 36),(R u114 Z2790 114),Z4017⟩,⟨(R Z1041 u116 116),(R u36 Z2029 36),(R u121 Z2941 121),(R Z1041 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,Z3323⟩,⟨(R u79 (R u75 Z555 75) 79),Z1533,Z2472,Z3697⟩,⟨(R u114 Z927 114),Z1905,Z2815,Z4046⟩,⟨(R Z1102 u150 150),(R u57 Z2080 57),(R u57 Z3117 57),(R Z1102 u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨Z333,Z1316,Z2340,Z3412⟩,⟨Z576,(R u78 Z1546 78),Z2483,Z3747⟩,⟨Z941,(R u37 Z1911 37),(R Z2832 u53 53),Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),(R Z2166 u122 122),Z3193⟩,⟨(R (R Z429 u11 11) u137 137),Z1372,Z2369,Z3498⟩,⟨(R u78 Z707 78),Z1712,Z2613,Z3822⟩,⟨Z971,(R u37 Z1961 37),Z2862,Z4117⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1206 u32 32),Z2250,Z3239⟩,⟨(R Z484 u14 14),(R Z1442 u96 96),(R Z2406 u15 15),Z3598⟩,⟨(R u79 Z774 79),Z1782,Z2656,Z3917⟩,⟨Z1016,(R u101 Z2000 101),(R Z2910 u116 116),Z4152⟩⟩,⟨⟨Z162,(R Z1256 u17 17),(R u37 Z2281 37),Z3307⟩,⟨Z509,(R u85 Z1484 85),(R u79 Z2427 79),Z3642⟩,⟨Z895,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2795,Z4025⟩,⟨(R u85 Z1060 85),Z2047,Z3052,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),Z2135,(R Z3155 u117 117)⟩,⟨(R u79 Z346 79),(R Z1336 u122 122),(R Z2351 u14 14),Z3447⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1571,Z2487,Z3756⟩,⟨Z945,(R u101 Z1933 101),Z2840,Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),Z2170,(R Z3205 u122 122)⟩,⟨(R u65 Z449 65),(R Z1389 u123 123),(R u78 Z2373 78),Z3506⟩,⟨(R u78 Z719 78),(R (R Z1737 u33 33) u50 50),(R (R Z2619 u59 59) u179 179),Z3854⟩,⟨Z982,(R u37 Z1972 37),(R Z2882 u184 184),Z4123⟩⟩,⟨⟨(R u36 Z148 36),Z1220,Z2256,(R Z3260 u123 123)⟩,⟨(R u78 Z492 78),Z1447,(R u79 Z2412 79),Z3604⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1810,(R u36 Z2666 36),Z3929⟩,⟨Z1026,(R u36 Z2017 36),(R u57 Z2925 57),Z4164⟩⟩,⟨⟨Z179,(R u121 Z1274 121),(R u37 Z2290 37),(R Z3315 u96 96)⟩,⟨(R u79 (R u75 Z543 75) 79),Z1500,Z2439,Z3661⟩,⟨Z920,(R u37 Z1875 37),Z2799,Z4032⟩,⟨Z1076,Z2057,(R (R Z3101 u122 122) u123 123),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178⟩,⟨Z382,(R Z1340 u122 122),Z2358,Z3471⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1578 u15 15) u32 32),(R u114 Z2586 114),Z3773⟩,⟨Z956,(R u101 Z1937 101),Z2850,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z92 1),Z1180,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨Z463,Z1428,Z2383,Z3522⟩,⟨(R u78 Z723 78),(R u114 Z1758 114),(R (R Z2642 u116 116) u123 123),Z3872⟩,⟨Z990,(R u101 Z1985 101),Z2888,Z4131⟩⟩,⟨⟨(R u36 Z154 36),(R Z1230 u96 96),Z2265,Z3292⟩,⟨(R u78 Z498 78),(R u21 Z1458 21),Z2416,Z3611⟩,⟨(R u79 Z808 79),(R (R Z1815 u97 97) u100 100),Z2768,Z3936⟩,⟨(R Z1038 u116 116),(R u36 Z2024 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1038 u116 116)⟩⟩,⟨⟨(R u78 Z284 78),Z1288,(R u101 Z2310 101),Z3319⟩,⟨(R u75 Z547 75),(R (R Z1523 u14 14) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u114 Z924 114),(R u101 Z1891 101),Z2812,Z4039⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),(R u57 Z3106 57),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1142 21),Z2152,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z403,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3491⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1596 79),(R (R u114 Z2592 114) u122 122),Z3817⟩,⟨Z967,Z1957,(R Z2856 u117 117),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1194,Z2201,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z475,Z1435,Z2390,Z3546⟩,⟨(R u79 Z759 79),(R u36 Z1771 36),Z2652,Z3908⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1995 101),(R Z2906 u116 116),Z4138⟩⟩,⟨⟨Z158,(R u57 Z1242 57),(R Z2274 u100 100),Z3298⟩,⟨(R u78 Z502 78),(R u85 Z1475 85),(R u79 Z2421 79),Z3633⟩,⟨(R u78 Z816 78),(R u36 Z1825 36),(R u114 Z2791 114),Z4018⟩,⟨(R u21 Z1044 21),(R u36 Z2030 36),(R u121 Z2942 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3325⟩,⟨(R u79 (R u75 Z556 75) 79),(R u78 Z1536 78),Z2473,Z3703⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),Z2823,Z4049⟩,⟨(R u85 Z1103 85),(R Z2086 u33 33),(R u57 Z3118 57),(R u85 Z1103 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
