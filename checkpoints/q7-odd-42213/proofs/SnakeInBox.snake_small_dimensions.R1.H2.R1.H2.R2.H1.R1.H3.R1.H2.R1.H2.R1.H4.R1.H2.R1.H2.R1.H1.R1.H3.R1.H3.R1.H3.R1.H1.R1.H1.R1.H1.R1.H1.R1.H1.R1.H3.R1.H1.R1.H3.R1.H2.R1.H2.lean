import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335403) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 5436465167) (lf 1761463)) (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 1540278906820018198) (lf 3440927)) (node (lf 1677910023) (lf 106115557187741) (lf 6376054863) (lf 3424599)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 132506789388457) (lf 13087408144))) (node (node (node (lf 2483200005) (lf 1925288) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 1712209) (lf 210014908956734)) (node (node (lf 1812111379) (lf 14362173526) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 1117012018962530456) (lf 3178801)) (node (lf 118207768879239) (lf 35738356211759) (lf 141302345490641) (lf 3539297)) (node (lf 6509830161) (lf 118211393151111) (lf 16175177957) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 132506252353741) (lf 3227907)) (node (node (lf 29138736029701) (lf 15772467302) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 12839366271999406604316) (lf 3309885)) (node (lf 119307817394327) (lf 105015844192430) (lf 13134568226422339960868) (lf 3342701)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 132507192058063) (lf 10469531676))) (node (node (node (lf 1677795333) (lf 123158187999296) (lf 1677795333) (lf 1677795333)) (lf 7449485359) (lf 1531270608053633044) (lf 3178773)) (node (lf 99516339658901) (lf 94905178124558541550665754) (lf 14832738461) (lf 3162443)) (node (lf 102265051635858) (lf 9445602264933595480224) (lf 13208364209916567371814) (lf 3219847)) (node (lf 55528894341157) (lf 7315497029) (lf 8892402629997261095088) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 2031651) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 7449862223) (lf 1007675)) (node (node (lf 3154255887) (lf 2031811) (lf 3154255887) (lf 3154255887)) (lf 11216124826914795126800) (lf 123709622509781) (lf 3227941)) (node (lf 47830433718279) (lf 106115557138589) (lf 123710025162959) (lf 3391835)) (node (lf 10551960982613844508686) (lf 954875284410613892) (lf 1117020816129425576) (lf 125353990062096))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 53331750412305) (lf 17249018081)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 6241869851) (lf 3391797)) (node (lf 963870385950048390) (lf 4362592303) (lf 9445746397716005191888) (lf 3457381)) (node (lf 35736342732817) (lf 4765294601) (lf 15906676909) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 1080987069898670284) (lf 3326211)) (node (node (lf 46731190509573) (lf 16108052592) (lf 46731190509573) (lf 46731190509573)) (lf 103366241058964) (lf 15101305051) (lf 3440961)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 130307497435301) (lf 3342703)) (node (lf 123708011454609) (lf 1925325) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 15772155968) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 121510599237781) (lf 3424537)) (node (lf 117110136316053) (lf 104466222637210) (lf 6510338139) (lf 3293515)) (node (lf 51131384569883) (lf 581699) (lf 1908841) (lf 3408255)) (node (lf 99517413531813) (lf 14832771277) (lf 1007715) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 12886278208) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 14966989007) (lf 17181802716)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 123709622509721) (lf 3309863)) (node (lf 47832446984211) (lf 12953559197) (lf 53332690051153) (lf 3342685)) (node (lf 2214830105) (lf 6912860231) (lf 1007723) (lf 16644177936))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 53331750395921) (lf 17248821441)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 53332555817045) (lf 3359031)) (node (lf 10330320810210796666888) (lf 516155) (lf 9445746397715736690848) (lf 3408231)) (node (lf 53328528744465) (lf 7047094281) (lf 62129856897103) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 6107603027) (lf 3514795)) (node (lf 83418980840616371454885892) (lf 1396149973036711974) (lf 123709890928845) (lf 3547567)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 129757741613220) (lf 3457393)) (node (lf 1335331) (lf 1794243) (lf 13577312605488510992432) (lf 15771861020))) (node (node (node (lf 92919001325701) (lf 14228676692) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 120960776315028) (lf 3244315)) (node (lf 117110136283269) (lf 33539064504349) (lf 6510338135) (lf 3375445)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 7584161893) (lf 3539327)) (node (lf 125905424130181) (lf 15906480325) (lf 811059) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 16040714439) (lf 140753327849660)) (node (node (lf 7674638256168252850316) (lf 16644735060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 136903762026649) (lf 3244331)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 12986944728738600452128) (lf 3440993)) (node (lf 2214797329) (lf 56630687948871) (lf 62129722662989) (lf 11275534360))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 62128917192721) (lf 1157561459784024256)) (node (node (lf 46732801122323) (lf 15772450916) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136125460) (lf 53332555767837) (lf 3506487)) (node (lf 1261025489527668744) (lf 516143) (lf 13134568226422340206660) (lf 3539303)) (node (lf 106113677893785) (lf 1477237857751449608) (lf 7449927759) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1744981) (lf 3211529)) (node (lf 99516339626131) (lf 11437260579116744491030) (lf 123709890863261) (lf 3408201)) (node (lf 3959660571) (lf 141300197728417) (lf 57731273252903) (lf 3391859)) (node (lf 811043) (lf 5436448837) (lf 13577312604388730732592) (lf 1376419))) (node (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 1761367) (lf 3440925)) (node (lf 1237015) (lf 33538661785629) (lf 6376087639) (lf 3490133)) (node (lf 86322065875085) (lf 6778691653) (lf 128108608659625) (lf 10939924496)) (node (lf 8412526040113556504708) (lf 1695823) (lf 2040023) (lf 15301640227))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846928735012479320070) (lf 6375989319) (lf 16712016089)) (node (node (lf 918828892453707908) (lf 16107044931) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 1540282755446259734) (lf 3490079)) (node (lf 3691192343) (lf 12953559227) (lf 778327) (lf 3473751)) (node (lf 6375858209) (lf 125908377247941) (lf 136904835899561) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 16107503728) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 6510223439) (lf 210014103650366)) (node (node (lf 1812127763) (lf 15772336214) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 1117015867454570648) (lf 3211569)) (node (lf 118209782161559) (lf 4362592311) (lf 123710025113761) (lf 3375461)) (node (lf 6510092321) (lf 963883583311200390) (lf 16175177933) (lf 13087473688))) (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 123709085556881) (lf 3252619)) (node (node (lf 46730922074117) (lf 131956831289446) (lf 46730922074117) (lf 46730922074117)) (lf 12617949348) (lf 12839352759550854397980) (lf 3350935)) (node (lf 119307817394325) (lf 1581121) (lf 130307766132933) (lf 3211631)) (node (lf 106113677861009) (lf 1695949) (lf 132507192058031) (lf 13087506460))) (node (node (node (lf 1677860873) (lf 125357211287616) (lf 1677860873) (lf 1677860873)) (lf 4228243495) (lf 12544200348022960848916) (lf 3277077)) (node (lf 117108525703317) (lf 12819341499) (lf 8265136760400524181660) (lf 3195211)) (node (lf 119859250946194) (lf 1153027620231053472) (lf 13208337187768711561254) (lf 3416479)) (node (lf 55528894275589) (lf 5167947789) (lf 9445818464107209818288) (lf 12885426211)))) (node (node (node (node (lf 1597573) (lf 2031779) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 7449731087) (lf 17248919741)) (node (node (lf 9961593105863934074886) (lf 117661971955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783081) (lf 136903762043093) (lf 3309861)) (node (lf 47832447000599) (lf 12953559221) (lf 123160269373646) (lf 3178845)) (node (lf 10551960982613844475918) (lf 1026932878448541828) (lf 893035) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 6510223437) (lf 17249018049)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3424565)) (node (lf 1253401) (lf 532543) (lf 8302034753247350751392) (lf 3506533)) (node (lf 53328528777233) (lf 7047094343) (lf 8855504637150434525356) (lf 125354526933016))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 1008921229322190992) (lf 3350935)) (node (node (lf 46732801187861) (lf 2031723) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 123709890977949) (lf 3473729)) (node (lf 7969714099905612644488) (lf 1441187619047702576) (lf 129757943210180) (lf 3375473)) (node (lf 1008894837687255184) (lf 1695939) (lf 62129856946257) (lf 125354795368476))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 119311307415701) (lf 3473689)) (node (lf 99516339626117) (lf 1548349) (lf 6510338139) (lf 3342667)) (node (lf 51129505521685) (lf 680003) (lf 62129454243941) (lf 3441023)) (node (lf 125905692598437) (lf 15906513101) (lf 1007699) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 1376323) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 16040730831) (lf 17181802684)) (node (node (lf 44533509398537) (lf 14227955796) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607919) (lf 136903762043033) (lf 3326247)) (node (lf 3691175943) (lf 12685058221) (lf 1585320401457348688) (lf 3318163)) (node (lf 2214830097) (lf 6912925767) (lf 1941739) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 7584096337) (lf 141303956250849)) (node (node (lf 46730922074131) (lf 16644833376) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 53332555816989) (lf 3408183)) (node (lf 1261025489527685140) (lf 4228309039) (lf 9445746396616225063072) (lf 3424615)) (node (lf 53330676293657) (lf 1477237857751449668) (lf 62129856897071) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 5704933395) (lf 3547567)) (node (lf 86321931657363) (lf 1396149973036711958) (lf 15101305045) (lf 3162439)) (node (lf 972865490711117960) (lf 1441187618913386528) (lf 1892455) (lf 3482023)) (node (lf 303139) (lf 1925339) (lf 111225344864161882050265136) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 14362001475) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 118761551593620) (lf 3326235)) (node (lf 6641530511650192507012) (lf 35738221977645) (lf 6510338127) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 1621357445551800420) (lf 83572547584016)) (node (lf 125906229502117) (lf 13758931085) (lf 679987) (lf 14362632278)))) (node (node (node (node (lf 1409359877) (lf 15033761888) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 13893165199) (lf 7449862207)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 136904298930329) (lf 3260715)) (node (lf 100615582834835) (lf 1564735) (lf 1585320401457250336) (lf 3473761)) (node (lf 4362346521) (lf 56630687883271) (lf 62129722662957) (lf 98966247473176))) (node (node (node (lf 1006706695) (lf 15772057652) (lf 1006706695) (lf 1006706695)) (lf 1925307) (lf 132506252353743) (lf 3162371)) (node (node (lf 15944596496389) (lf 131956697071716) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 53332555702301) (lf 3522871)) (node (lf 88520954929301) (lf 106115691405495) (lf 13134568226422340206628) (lf 3342697)) (node (lf 123705863938201) (lf 1477237857751433224) (lf 7449927727) (lf 98966515908636))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 51132995510293) (lf 3211535)) (node (lf 117108525670547) (lf 104465886920854) (lf 15101304989) (lf 3424585)) (node (lf 6107144219) (lf 869299194305052832) (lf 61029808365607) (lf 3252619)) (node (lf 1351843) (lf 6241787981) (lf 132507057856721) (lf 12080021539))) (node (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 52232641470535) (lf 3490077)) (node (lf 1677910035) (lf 11658630518499585654812) (lf 6376087639) (lf 3539285)) (node (lf 103914654638229) (lf 5704818693) (lf 132506789404841) (lf 100065222246416)) (node (lf 1368103) (lf 5436465223) (lf 2039991) (lf 15302156388))))) (node (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 7449731143) (lf 140754200363224)) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 12617996332616565440534) (lf 3522847)) (node (lf 5838675991) (lf 12685107381) (lf 778319) (lf 3490135)) (node (lf 10551960966120767406094) (lf 125908377182341) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 2031784) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 7583965263) (lf 1720442135247568958)) (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827497320592) (lf 1794139) (lf 3326257)) (node (lf 819738705199775878) (lf 4362592311) (lf 123709890961569) (lf 3391845)) (node (lf 35736342732825) (lf 1035941177349128326) (lf 16175177901) (lf 116558433779736))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (lf 4094009381) (lf 132505178579089) (lf 3260675)) (node (node (lf 46732801155093) (lf 16644882534) (lf 46732801155093) (lf 46732801155093)) (lf 12617949332) (lf 12839366271999003951132) (lf 3375425)) (node (lf 119307280490633) (lf 35738356162593) (lf 130307766132901) (lf 3285391)) (node (lf 123705863905425) (lf 1679555) (lf 132507191861423) (lf 116558702215196))) (node (node (node (lf 9739988966106397196292) (lf 126456722931776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154436111) (lf 1531274456545656852) (lf 3375385)) (node (lf 99516071190661) (lf 12685107355) (lf 1826911) (lf 3244363)) (node (lf 1286173) (lf 1153027620096835744) (lf 13208364209916567142438) (lf 3359103)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 9445818464106941382832) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 12080971828) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 100949364644900102929432590) (lf 17248788669)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 119311441764505) (lf 3211559)) (node (lf 3691175955) (lf 106115557073053) (lf 122610177982670) (lf 3277149)) (node (lf 10551960982613441822734) (lf 1630279) (lf 909419) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 7583965261) (lf 17248952545)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 122060556427418) (lf 3506485)) (node (lf 18143619751945) (lf 4228341815) (lf 9445746397716005191840) (lf 3539301)) (node (lf 53330676293661) (lf 7047012361) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 125356540198966) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1080978823360118928) (lf 3416479)) (node (node (lf 46732801122309) (lf 2031851) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 14832853205) (lf 3506497)) (node (lf 972865490711134356) (lf 1441187619047702560) (lf 129757943210148) (lf 3408241)) (node (lf 1008911880453062808) (lf 1794255) (lf 62129856716849) (lf 126454307012636))) (node (node (node (lf 84122371432581) (lf 16644571200) (lf 84122371432581) (lf 84122371432581)) (lf 7449468943) (lf 121510330671253) (lf 3490073)) (node (lf 117108525670533) (lf 35738222026805) (lf 53332690001999) (lf 3359055)) (node (lf 51131384602653) (lf 811075) (lf 7047274597) (lf 3473791)) (node (lf 99517145063557) (lf 14027432077) (lf 1007667) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 14027448463) (lf 17181671612)) (node (node (lf 6493974569610265067656) (lf 15772319828) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 136904298930389) (lf 3162411)) (node (lf 5838659591) (lf 12685058205) (lf 12986944728738600452128) (lf 3375457)) (node (lf 4362346525) (lf 5839052807) (lf 1958123) (lf 10200834072))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 6510223377) (lf 141303956250817)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 51133398294557) (lf 3424567)) (node (lf 1261021641035644936) (lf 4228309039) (lf 6913040483) (lf 3457383)) (node (lf 53330676293649) (lf 1477224662940811272) (lf 7584211023) (lf 16644243480))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 6107619411) (lf 3383707)) (node (lf 99516071190675) (lf 1396146124410372118) (lf 123709890928797) (lf 3293511)) (node (lf 1269787) (lf 106115691421857) (lf 57731273482279) (lf 3506545)) (node (lf 319523) (lf 1053962173398220994) (lf 13577312605488510795824) (lf 16644276252))) (node (node (node (lf 756683911430455428) (lf 14362894422) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452263) (lf 120960574849172) (lf 3375389)) (node (lf 7822122132367603810436) (lf 35738221977629) (lf 6510338127) (lf 3424597)) (node (lf 88521223397525) (lf 5704884293) (lf 132506789404901) (lf 85771570872336)) (node (lf 125906229436549) (lf 15906611405) (lf 1666398938913718322) (lf 15033172003)))) (node (node (node (node (lf 2483101701) (lf 15302197348) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 16040845519) (lf 210014909087838)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 1117015867454570708) (lf 3309867)) (node (lf 118207768879251) (lf 35738356244535) (lf 1585320401323032608) (lf 3490145)) (node (lf 6509830169) (lf 98531217821735768159698950) (lf 13429734148749316948012) (lf 100065759117336))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 123709085573265) (lf 3187075)) (node (node (lf 29139004497941) (lf 16644866148) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 51132995575837) (lf 3391803)) (node (lf 84122774184073) (lf 106115691372719) (lf 13134550210374361710628) (lf 3178861)) (node (lf 106113677893777) (lf 647245) (lf 7449731119) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1531274456545771588) (lf 3326223)) (node (lf 117110136283283) (lf 4228358203) (lf 14832804045) (lf 3457353)) (node (lf 10404369013426366930962) (lf 1153027620231151792) (lf 61029808136231) (lf 3449251)) (node (lf 1368227) (lf 7315529805) (lf 9445818464107210014928) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1540282755446358086) (lf 3522845)) (node (lf 30238247673875) (lf 11658617006051033448476) (lf 778331) (lf 3359063)) (node (lf 8117288054694580748428) (lf 6778560517) (lf 136904835915945) (lf 105562780467216)) (node (lf 30239724199943) (lf 6376005711) (lf 1892567) (lf 15435874339))))) (node (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 5302181903) (lf 1007707)) (node (node (lf 1140973575) (lf 2031683) (lf 1140973575) (lf 1140973575)) (lf 62126769446929) (lf 999917878962077846) (lf 3178789)) (node (lf 30238247673863) (lf 12685107357) (lf 123710025195735) (lf 3539287)) (node (lf 10551960982613844508694) (lf 1026937276964839618) (lf 1117024664621465828) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 62128917192783) (lf 17249018097)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 6376104027) (lf 3375413)) (node (lf 963853893275631750) (lf 4362592303) (lf 141302345441441) (lf 3424613)) (node (lf 53328528777241) (lf 7047012421) (lf 15906676941) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 3020201997) (lf 132506252353681) (lf 3293443)) (node (node (lf 29139004465157) (lf 16107044971) (lf 29139004465157) (lf 29139004465157)) (lf 12148048020) (lf 123709890978005) (lf 3408193)) (node (lf 119307817394313) (lf 35738221944865) (lf 128108474179749) (lf 3309935)) (node (lf 123708011454617) (lf 1794253) (lf 1076488969238724782) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 12885778496) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 121510599237829) (lf 3408153)) (node (lf 117108257235077) (lf 12819325083) (lf 53332690034775) (lf 3260747)) (node (lf 51129237069845) (lf 565315) (lf 1071984270166769830) (lf 3383707)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 9445818463007429755056) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 12215189558) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 14027448519) (lf 15906611389)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 136904298930391) (lf 3227943)) (node (lf 5838659603) (lf 12953559213) (lf 1843297) (lf 3293533)) (node (lf 1318945) (lf 5839118407) (lf 876643) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 62128917192781) (lf 17248952513)) (node (node (lf 15944596496403) (lf 15772418144) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 1810525) (lf 3522869)) (node (lf 10330320810210796666888) (lf 4228341815) (lf 9445746397716005126304) (lf 3359079)) (node (lf 35736342700049) (lf 5436383241) (lf 7584211047) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 5839167571) (lf 3449251)) (node (node (lf 83417800140907063963435012) (lf 16644964464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307581975) (lf 14832853149) (lf 3522881)) (node (lf 972861642219094152) (lf 11806208975238779502624) (lf 127558718357668) (lf 3441009)) (node (lf 1008911880453062800) (lf 1925327) (lf 13577312605488510992464) (lf 10469859356))) (node (node (node (lf 92918464454789) (lf 14227767363) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 120960776315076) (lf 3522841)) (node (lf 117110136348821) (lf 35738222026781) (lf 6510338135) (lf 3490127)) (node (lf 51131384569877) (lf 1614019) (lf 7584161895) (lf 3506559)) (node (lf 125906229469349) (lf 14832738501) (lf 811091) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 14966972615) (lf 15839494332)) (node (node (lf 7674638247921714299016) (lf 131955623329876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 123709622493337) (lf 3195179)) (node (lf 5838921751) (lf 12684992669) (lf 1585320401457348640) (lf 3408225)) (node (lf 6509830173) (lf 6912794631) (lf 1941613) (lf 10939990040))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 7583965201) (lf 141303956119745)) (node (node (lf 46731190509587) (lf 15301697636) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125476) (lf 53332555767885) (lf 3473719)) (node (lf 1261025489527685128) (lf 516151) (lf 1876069) (lf 3506535)) (node (lf 88521223381137) (lf 1477237857080344584) (lf 7584210991) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 16644489270) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 5839151123) (lf 3178761)) (node (lf 117108257235091) (lf 1396149973036613654) (lf 15101305037) (lf 3375433)) (node (lf 1946378259) (lf 106115557105825) (lf 61029942616103) (lf 3539313)) (node (lf 417827) (lf 1679437) (lf 13577312605488242360368) (lf 1376291))) (node (node (node (lf 24740957921293) (lf 15033172035) (lf 24740957921293) (lf 24740957921293)) (lf 12819226767) (lf 990910679573102740) (lf 3391773)) (node (lf 7822230220957683957892) (lf 35738221912093) (lf 794719) (lf 3473749)) (node (lf 103914654638235) (lf 6778626117) (lf 136904835916005) (lf 9663963152)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 2040039) (lf 15033720928)))) (node (node (node (node (lf 4630585349) (lf 15436415078) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 14966972559) (lf 210014909087806)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 1008925627905638552) (lf 3326251)) (node (lf 100615582834823) (lf 4362592315) (lf 123710025212065) (lf 3514795)) (node (lf 4362346513) (lf 127008023109831) (lf 13429720636300764741676) (lf 105563317338136))) (node (node (node (lf 2617319431) (lf 16644472884) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 132505178595473) (lf 3195139)) (node (node (lf 46731190542357) (lf 15435915366) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 12839366271999406669852) (lf 3277117)) (node (lf 88520954929289) (lf 105565935583406) (lf 13134568224772871192612) (lf 3309933)) (node (lf 123705863938193) (lf 745549) (lf 110620845065368920025317422) (lf 105563585773596))) (node (node (node (lf 1677795335) (lf 117660629778496) (lf 1677795335) (lf 1677795335)) (lf 3288719375) (lf 1531274456545771540) (lf 3522835)) (node (lf 86321931657349) (lf 4094124083) (lf 14832803997) (lf 3490121)) (node (lf 120407060603027) (lf 1153027620231151776) (lf 13208364209916567371846) (lf 3187075)) (node (lf 1351717) (lf 6241755205) (lf 9445818464107210014896) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 1540282755446358038) (lf 3359007)) (node (lf 47830433718291) (lf 106115557187765) (lf 6376054863) (lf 3408215)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 136905372803301) (lf 9664225296)) (node (lf 56628540203047) (lf 7449747535) (lf 1892535) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x654468c3230699 0x23561c9847c91a7 0x235e1cc84ed08f9 0xbd430b84df0fa9) (w 0x7b416548d985d6 0x113c23f48db81d6 0x237e2f5862091bb 0x1d34392c7630e49)) (q (w 0x195437e848291c3 0x239609b88e38cca 0x13c424148e789e2 0xa9c06282b891d3) (w 0x23b63b386fc91d7 0x1d9c35848ef8dae 0x4cc169866511e3 0x23d606288f3854e))) (q (q (w 0x18ec31e868703cd 0x42c09948f78006 0x23ee2d7861e91f3 0xf54041808f012d) (w 0x1684019838a811f 0x25e308846f08e2 0x5d60ba80a902c1 0x5f40c082e502c5)) (q (w 0x23f6476866482fb 0x17b416948ff88fe 0x1dac35c89018c42 0x1c04382864f0ca2) (w 0x24162f9847e9207 0x241e08b82a705a5 0x1d92484c44f08bd 0x45c240490b8ece)))) (q (q (q (w 0x11fa487c44f121b 0x113c08b85031206 0xbd405e82b89223 0x41447449138be6) (w 0x20f42d0883491d3 0x18ac3148860922b 0x246629a855e922f 0x1bc248dc0e908e1)) (q (w 0x247e37e891d8ece 0x19dc490c7630d8d 0x248e3b387148cef 0x249e28d89258eca) (w 0x1aaa494c91f08c1 0x1c5c28c46ab8eba 0x146a496c64d1257 0x1c7428d492f8e2a))) (q (q (w 0xd24498c6cd0ca2 0x24ce3a585d68693 0x24d639a87530e05 0x14f249bc8f10d4d) (w 0x1d8c37949398bde 0x218a49ec7171277 0x24fe408886d0b06 0x250632686a90575)) (q (w 0x1472491c9230df9 0x250e379864d0e2e 0x188a4a2c92308f9 0x251e38a86550eca) (w 0x1b3438ec71f0e39 0x248649086a89293 0x1bd2496c92d0de5 0x1ab415d46f58eba))))) (q (q (q (q (w 0x18724a5c6f90ca2 0x253e23e894d8bd6 0x8f24a8c9270c41 0x76c0f481ef1172) (w 0x2556192862092a7 0xd424abc7670d89 0x1d9432a89598d8a 0x257647886c492b7)) (q (w 0xd924afc2950479 0xa9c15d4961853e 0x25963b3874a92c7 0x53a4b3c95d06a1) (w 0x194433d496981d2 0x25ae0f782c28cf7 0x25b641e80e9112d 0xf0434e87130dd1))) (q (q (w 0x374162496f8456 0x101c205894e92e3 0x253e14f835c880f 0x18524b9c30b0c29) (w 0x1a7a4bac4af05d6 0x11f234fc22b0c96 0x83416d497791be 0x25ee18a861492f3)) (q (w 0x11c24bec5af0c45 0x1d8c354497f89be 0x202c44480169303 0x260e2d186189113) (w 0x1c7c356498589c2 0x252e4a58460930f 0x1d4c37b4989854e 0x14f4230898b8e52)))) (q (q (q (w 0x263e277851a931b 0xb6a4c8c3150589 0x255c3b24993840e 0x256e4ad862292af) (w 0x1be24cac94308c9 0x71c42f46f98e3e 0x77410f49979136 0x165c30c499983b6)) (q (w 0x1cbe3b3872e9337 0x14a24cec6070c41 0x16842ef499f89ae 0x268e2f984609343) (w 0x1d9234ec69d0455 0x136c4bd496592ca 0x57e0af84ac934b 0x1d944d3c8df08fd))) (q (q (w 0x1f824d4c6550dfa 0xc441b249ab8c02 0x25741a649ad8372 0x195435882d4935f) (w 0x26ce19282d09363 0xb424dac6c50699 0x53a4d7c325135e 0x37c0a949b7815a)) (q (w 0x26ee278847c9373 0x19443b5870512ed 0xb4435a86b90c9e 0x1c02327c32509de) (w 0x25de3b586518eba 0x17cc4aa89bd88fa 0x193e277864f0bda 0x26fe0d1832b06a1)))))) (q (q (q (q (q (w 0x1c644e0c75d0db5 0x271628d83b91387 0x1dac35ac75d0d69 0x272631082d1138f) (w 0x1a644e5c75b0c81 0xc4c11e49cd8006 0x272c37249cf860a 0xada4e5c3c10006)) (q (w 0xc941a849d1854e 0x27562d3854c93a7 0xb424ebc5f105a1 0xc5c11e49d9854e) (w 0x24943104317860e 0x68c27b895093b7 0x192c32449518656 0x192e38e85128c93))) (q (q (w 0x26ea4eec3730a95 0x1c124efc6550dfa 0x278e35c89e18e3e 0x27624f2c0d90589) (w 0x32c22f49e7864a 0x10cc28d49e98972 0x25264a4834c93d7 0x251428b49ed8a2e)) (q (w 0x27be1bc8862928b 0x11f24f8c93d0a2d 0x24841a649f3889e 0x14724fbc2b913eb) (w 0x248c28b49f98866 0x27f64f1848293f7 0x120c4ffc9e305a9 0x239a500c10b054e)))) (q (q (q (w 0x1c7c36f48e7820a 0x19be329866e8dbf 0x1172501c4390a35 0x2fc3dd4a0586f2) (w 0x190c32080028f77 0x190e17588ea8c83 0x113c22f891f1375 0x112e22585dc940f)) (q (w 0x1792504c4210bb9 0xde441a4a0b8842 0x283e1bc884c941b 0x8f235dc6530d75) (w 0x3144b14a118416 0x194e32986ae92c7 0xeca357c9cd0455 0x1a6411549cd8866))) (q (q (w 0x1b9637283c08d33 0x1c6c3a8c7530ea1 0xde42b883b29427 0x285e02e8138942b) (w 0x265250cc1030265 0x1d8c3334a1b8866 0x1c9436c46a98d52 0x287e01882c4943b)) (q (w 0xaea127c24f0589 0xcdc47a4a21818a 0x1d4c36e4a238206 0x1eea335c66b0dbb) (w 0x17b44aa47bb818a 0x1ac43b289b3144b 0x6cc28d87150caa 0x289e0ce8a228d63))))) (q (q (q (q (w 0x602514c2eb135d 0x16a42a64a2b80f6 0x28be1b98460945b 0x1efa518c10305ad) (w 0x1882519c1b3034e 0x24ec3334a358bda 0x28e625b845c946f 0x18ee31e863b0005)) (q (w 0x117a31ec3371461 0x1202326c64d0de6 0x113c08588f911fa 0x23f625c851691f3) (w 0xa9c4ffc9ff0901 0x28dc0994a318216 0x28dc22f4a3b88be 0x28fe08182d4947b))) (q (q (w 0x1bc432a86fd0901 0x674473465588be 0x19a63ae866891cf 0x2512520c32305ad) (w 0x113c4dd4a4389de 0x291e0308138948b 0x173428d4a498182 0x292e2f984808b9b)) (q (w 0xe8a526c0c10271 0x261c15c43a386e2 0x146a4c3c1330cda 0x11da527c4831246) (w 0x13bc40c4a51870a 0x32c25c8a0694a7 0x2541f6844894ab 0x189c2f244498136)))) (q (q (q (w 0x296619b891094af 0x117a52dc0711031 0x27d415b4a5d815a 0xb644f1848093eb) (w 0x297e0d1851693c7 0x1812530c4f70a2d 0x24dc15c4a638936 0xd444ae82d6926f)) (q (w 0x2fc0d288f892bb 0x299e3b3872294cb 0x29a6281832b0c41 0x29ae19b811713c5) (w 0x29b62af85e90c49 0x29be1c985030905 0x29c624085ef0abd 0x11ba539c0bf0f79))) (q (q (w 0x29de24a8a7589a6 0x181430985450585 0x29e612686128a8b 0x25ba53dc5af0c39) (w 0x175a53ec15902b6 0x1d743b54a7f92ca 0x23744bb86249503 0x8b4118833e9507)) (q (w 0x1c0028126867f 0x287e50f82c2950b 0x2a1e46e891f08bd 0xc06180830d0479) (w 0x1182186ca3d0261 0x24d424049ef93de 0x7dc1614a3d8aca 0x19ac0984a898462))))))) (q (q (q (q (q (q (w 0x2a2e3b187308cd7 0x2a362dc85bb12dd 0xeda547c5ef0ac5 0x1d743a74a9191de) (w 0x113c1c986548e9f 0x2a4e47085d08cab 0x17c438f87370ac5 0x3e432a47058e0a)) (q (w 0x2a5e2f4855e952b 0x1c16240870513c5 0x14e2393c75d0e4d 0x2a043994a999316) (w 0x1d9648e87649503 0x1bca39ac7530e69 0x142429846f39516 0x132c296491d8876))) (q (q (w 0x22435744cb8a0e 0x62c0ac8157010e 0x1172043c193030e 0x1d4c39446af923e) (w 0x544013814c8e53 0x247e07082ca8ea7 0xd8a36dc74f0db5 0x12bc30a474f84de)) (q (w 0x8f254dc45d1517 0xd9419d833d0536 0xcec11e4a9d86be 0x9c01482ca953f) (w 0x2a8e2d086129543 0x1bf2552c3931149 0xde4240853d14ce 0x11ca533c5350726)))) (q (q (q (w 0x10dc1dd4aa781d2 0x2aae1f585329553 0xa556c3f70105 0x1dc53e46498c92) (w 0x2abe0c9817102e6 0xb1a558c507090d 0x59c0c341f583ea 0x1bc4340846108ba)) (q (w 0x1bf438087670eba 0x1bf6227837908fe 0x16bc2eb86db0771 0x14d42b046db886e) (w 0x93e12782c68e03 0x2ace00380050251 0x2ad60fd831b05b5 0xd3a367c6d10d9d))) (q (q (w 0x9bc16d4ab78656 0xe4c29a85629573 0x16bc1c98a3c9577 0x2af65408622947b) (w 0x26aa399c75d0e65 0x134c238475d859a 0xc3c181823c9357 0xcf455c8362957f)) (q (w 0x2a1e2278a869573 0x1a12560c02b08e5 0xc2c16246858da2 0x2b1608b884e9587) (w 0xe922e3c5950b8d 0xdbc1c3437186e2 0xe261b78388870f 0x84a1c5c36f0715))))) (q (q (q (q (w 0x164c2d5421383ba 0x7de0ed81f6874b 0x2a9a0fcc1db03f1 0x162c2cf45ab891a) (w 0x16762c5859c8b3f 0x812101c1d50405 0xda41ce420583aa 0x7960e981e4873b)) (q (w 0x79a2dfc58d0b7d 0x15b455d41e783a6 0x29be0828a6e9577 0x29e2520c1171481) (w 0x8e45444a798626 0x25e1e880969513 0x28f2203c4ff080d 0x16345464a3d8ade))) (q (q (w 0x1b6e2b786da951b 0x23da047c011011d 0x191c00148f783a6 0x18fe31f80028c8f) (w 0x292001c6450005 0x1a5411540a58cbe 0x197e34b822a8c8b 0xb82115c69b0455)) (q (w 0x1b841e042e18d7a 0x1a5e37183c08d2b 0xf0234dc6e70781 0x1bac1e046bd8dd2) (w 0x1b86376840c8783 0x12aa206c6ef0819 0x1d642fa44ab8e12 0x19fe3b3867e8beb)))) (q (q (q (w 0xb82370c7670dc1 0x1d8c25542e18ec6 0x17d63b185f48957 0x1a0a336c71f0cd9) (w 0x1c7c20646838e3e 0x19f6368867c881b 0x1b4a052c6d10149 0x1d7c32246d18ebe)) (q (w 0x1a563af86948c8b 0x197a31fc7610c7d 0x1d8434b465f8ec2 0x1a263ad86888d2f) (w 0xa347c75b0d1d 0x1d1411540038e8a 0x1a6e3a2869a8457 0x1c3a369c7130da9))) (q (q (w 0x1c4c32346d58e26 0x1af638986bc8c8f 0x19ca32ec6c30cb9 0x1b0c34946738d86) (w 0x1a9636186a48d27 0x5a1e5c3cb002d 0x1f9c00b436f86de 0xf161e280168d87)) (q (w 0x5a1e8c3d1002d 0x21f400b46e3902a 0x1ba643880168dcf 0x5a375c85b002d) (w 0x21d400b46ed910a 0x1c2642280168ddf 0x5a387c881002d 0x21e400b47138f46)))))) (q (q (q (q (q (w 0x1d1641680168e3f 0x5a3acc781002d 0x541ea40178f86 0x1d6e3f583d4802b) (w 0xf52005c00b07a9 0x200c3ad40118022 0x7460e886c287ab 0x1b9a361c7d90dc5)) (q (w 0x1fbc37446e38ff6 0x1ba63f286ea8dcf 0x1bba375c8070dd9 0x1f8438446ed8fe6) (w 0x1c263ff870e8ddf 0x1c7a387c7970e25 0x1f743a247138fee 0x1d163bc87588e3f))) (q (q (w 0x25a00bc7b9002d 0x140474097878e 0x1d662b68a66811f 0x2c00880151111) (w 0x46c444475b919a 0x45c169475f823e 0x1aec16947618646 0x18523b3c7710ec7)) (q (w 0xb1a12ac3a504aa 0xf844b7477983de 0x14ec29e858b0486 0x1e8e1c988368f03) (w 0x120c22b83950c81 0x13ec35e47b988fe 0x7b416344fb8a02 0x95612a86108a03)))) (q (q (q (w 0x9523e1c43b0a51 0x241a3f3c46f07e2 0x2a7a3f5c2a7126e 0xd941af82910532) (w 0x205619e83629007 0x200e4018abf0522 0x27e2416c4af0a31 0x108404e48458366)) (q (w 0x9c413b809490b7 0x2a2401882c290e3 0x29e4138823d10eb 0x21e6561836506be) (w 0x21f622984511395 0xeea440c0bf08c9 0x28dc23248858866 0x14f24e5c139126f))) (q (q (w 0x2b42f782cb03be 0xe92533c46508ba 0x1c945334a8984a2 0xfd45444a679276) (w 0xfd630986150586 0x260449d89a30571 0x21e618588789347 0x8f243ac8750589)) (q (w 0x190214cc2990522 0x13a44ce4a8981fa 0x109c21783c0933b 0x2b1e2cc85ce953f) (w 0x146a275c4eb0a2d 0x1c843ab85d70c36 0x1af439f859e8c37 0x267449285168b3f))))) (q (q (q (q (w 0xb4a564c4b109d2 0x2b3607e8acb855e 0x13aa567c4b108b9 0x3ec0994ad18962) (w 0x237c22f4ad38166 0x1c5c38a893b1216 0x17cc1694ad58a2e 0x24ec478845f15af)) (q (w 0x40c09986670cca 0xbf411586be95b3 0xe001866295b7 0x20a275c4b309d5) (w 0x13dc31143f387e6 0x2bc3234663866e 0x2b7e3b6861c95bb 0x14d4570c5af0abd))) (q (q (w 0x2b962f682d095c7 0x1882573c5970b9d 0x14ec3fc43318662 0x2a22574c1d303b2) (w 0x40c1694a89820e 0x1aec485890095d7 0x187a480c7210e2a 0x1172576c25d04c2)) (q (w 0x188a577c36b06ce 0x4e2578c25d04c2 0x1cf42ce4af3815a 0x2bb239ec58b0d2a) (w 0x97612e825b15ca 0x14ea572c2430b39 0x9d44e74af58b1e 0xf0213ac1dd0b2a)))) (q (q (q (w 0xc06846a58d4a 0x34602485628007 0x2bde130825b0e01 0x117c232837f10f9) (w 0x10242af4aef95de 0x11c06844098806 0x2be629a853881a3 0xb0a57dc4230dc9)) (q (w 0x18bc42a4afd8616 0x163430e4aff9082 0x18243104b018b22 0xf9429c4b03863e) (w 0x2c1e2cb8610960b 0xdba57ac58b15e9 0x16940fb4b09806a 0x2c260ed8b089617))) (q (q (w 0x2c361c684e5090d 0x14e2193c32706a1 0x187a587c58b0b1e 0x1d242df4b118c12) (w 0x2c00886ec8e93 0xd72589c8a3002a 0x270c1dd4b15867a 0x2bcc23a49c38a36)) (q (w 0x270c39083730cde 0x2c0c4b74af38a36 0x19a4364834c9607 0x242c51282d2962f) (w 0x19740454a2591e2 0xfbc1c5465d8316 0x37458cc47108e6 0xff428b4b1b800e)))))))) (q (q (q (q (q (q (q (w 0x2c7e35d8738963b 0x13a435e4b2185a2 0x13a43724b2389e6 0x2fc56a4b2589e6) (w 0x11445674b278972 0x2ca63b88622959f 0x4ba595c725161d 0x1472097c6b90cda)) (q (w 0x8f2218c4b70862 0xb0a14dc29b0526 0xa8c1b24b2d83b6 0x5400886ea8547) (w 0x23c41694b2f9192 0xc945124b318d8a 0x25661928959144b 0x145c599c93d08bd))) (q (q (w 0x13dc195895a966b 0x287c58582c2966f 0x9fc1934b0b8c26 0xc9e57b835084ff) (w 0x40c57bc32305a5 0xe2a59dc5f31673 0x102428d4b3d87e2 0x2c7658e851c8813)) (q (w 0x2cfe19081ff05a1 0x191c544820105a9 0x157a5a0c69d0d32 0x10245a1c3ff07f6) (w 0x1a403786e88813 0xda41b383b2968b 0x2d2627a851a968f 0x11920f2c24903c9)))) (q (q (q (w 0x58a5a5c3810186 0x10d428d41638156 0x23f25a7c1b1169b 0x17ac46a48fd835a) (w 0x2d4e07082c496a3 0x16845aac62d0c21 0x11de269847696af 0x1d25acc5a10c21)) (q (w 0x5340a880f7001a 0xa6c40a40758ea6 0x2a7654e8303157e 0xe8a5adc76f0c45) (w 0xe4c36d4b5d881e 0x77c32982bc8db7 0x2d86476847e96bf 0x17ac23f4b638e2a))) (q (q (w 0x2d8e5b1851696cb 0x2a1a54ec62f1539 0x1b40a94b678972 0x2dae47688dc96d3) (w 0x10cc2788393149d 0x16c41c8855e96db 0xcac27b897c8b63 0x175c509851c96df)) (q (w 0x2c2e58583f496e3 0x7de01a854703ed 0x2dce0a6804f02a5 0x10142db860912dd) (w 0x242c23e86230c42 0x1abc46a4b7591da 0x2a3c46a46af86f2 0x2dde0658a86951f))))) (q (q (q (q (w 0x23542d789e116b5 0x263e0d1898e96b7 0x2d825bcc5770a95 0x146c4a887150bd6) (w 0x2dee2fc881892a3 0x120a440c3791101 0x276c28b4b7d8726 0x2e062da861c96ff)) (q (w 0x1b825c1c2490e79 0x23b42da838f080e 0x24d42af44079216 0x173a5c2c4830dc3) (w 0x93c0fb4b8792ca 0x93e1bc898c83ef 0x2aa25c4c48908e1 0x1cbc5384aa980c6))) (q (q (w 0x2dac3324a7191da 0x2e2e269861896d7 0x11825c6c169030d 0x2e461bc8b8f9532) (w 0x28f2401c1c91005 0xde42324b93889e 0x14d42b5853a972b 0x2e6622a8b62972f)) (q (w 0xae25cdc10b0901 0xcc2384b9d854e 0x24dc0994b9f88de 0x2fc0d384b91743) (w 0x2e9603889b89747 0x18c110829d0efd 0x2f40994ba780ba 0x2eae0d981329753)))) (q (q (q (w 0x2eb605f84b908c9 0x2ebe27783251205 0x220c5d8c5851025 0x15a41d984331767) (w 0x2ed636e836706d2 0x2ede25c81ad1485 0x2ee61b583691735 0x25ca47ec4ef11f9)) (q (w 0x6845014bbb8c56 0x13c40cb8b62977b 0x125c48d4bbf822e 0x23460d688d09783) (w 0x24361b583691219 0x2f0e31684470a5d 0x5f25e2c1ef0595 0xda424040818102))) (q (q (w 0x32c15c4bc786d6 0x2f2e18886149793 0x185a5e6c29f1359 0x6f404d4bcf89be) (w 0x1d8e3b1870697a3 0x29125e9c6530571 0x117443986f111da 0xd9c1b583690926)) (q (w 0x2f5e31489a497ab 0x1cb25ecc43d0a61 0x240428b4bdb8ca6 0x2f760d983230206) (w 0x2eb2575c2a715d5 0x26aa5d6c6c71276 0xfbc2394bdf892a 0x2cc41a64be188e2)))))) (q (q (q (q (q (w 0x2f960ce851697c7 0x18125f3c6dd076d 0x204a5f4c49b0c6e 0x2ec43024beb8afa) (w 0x2fb618d83629763 0x2f1a5f5cbeb10fd 0x21fc08585af0dc2 0xda42fc85f710e6)) (q (w 0xcdc5754bc786da 0x24a25f7c6bb15d7 0x21cc4378bb9018a 0xd9c1b5848f092a) (w 0xd9c1b489cc97e3 0xe861d08486939b 0x61c5f9c6830d71 0x2fd60818b390646))) (q (q (w 0x153a5fbc5a10a99 0x173a5fcc9d50712 0x2a6a5fdc53911c2 0x118405f87c1062a) (w 0xd9c1b58bf11056 0x1e845dc86ff1276 0x21bc31488770936 0x2fc62bf86048f83)) (q (w 0x2ff62d085a30715 0x17925ffc063026d 0x16b43bf88830542 0x157c21084350866) (w 0xdb41b383690766 0x300e08b84849803 0x25fa602c06b0441 0x30262468c0781c6)))) (q (q (q (w 0x1852605c93b1535 0x2fcc1694c0d82ee 0x2aac30c4bf3830e 0x18c40e3852c981f) (w 0x304e15385f49823 0xd3260ac1a50699 0x30661918c178336 0xd8a60dc1ef17ed)) (q (w 0xe8260ec21b04e6 0x307e28483a18242 0x25ca610c5070959 0xf9c2374c238c62) (w 0x17dc570887e984b 0x221c1b683690ad2 0xa9c57b4ae18e5e 0x1812613c10b15ef))) (q (q (w 0x221a570c88715c2 0x10dc2eb4c298c0a 0x1dfc42c8c2b850e 0x300a3bfc1c5038e) (w 0x1e843bf853109ca 0x27842fc8873178e 0xda42d7855f0e6e 0x221c421836d06d6)) (q (w 0x30a42b48ae10e96 0x1dfe4438c2917d6 0x220a097c103025d 0x18a4443877f1762) (w 0x1b7c5a3477f910e 0xda42b7855f0e6e 0x17dc43f85af06da 0x221c3bf842106db))))) (q (q (q (q (w 0x2b862c286048eff 0x221c409877f1106 0x21ca3bfc8870c52 0x1dfc24784950f82) (w 0x1dfe421850f110e 0x1dfc43b843306d9 0x1f0635d8b2886db 0x188a594c5f910e5)) (q (w 0xdb45d94b47924e 0xdb431388829763 0x2f525d8cbb10c0a 0x15b443d8b59095e) (w 0x1b7439a88131802 0x180c43f89bb0e06 0x21cc43786270bee 0xda45d884930932))) (q (q (w 0x220c3bf887706d6 0x127c302460386da 0x11ac1634bb188b2 0x21ec0f78bb38a9e) (w 0x181443f8c010ada 0x63c472487b8bee 0x216414f8ba706c6 0x28c40fd84ef175e)) (q (w 0xb4c18d836906d6 0x20ac38386bb054e 0x11e45d8886f10f6 0x1c0c36e8735176a) (w 0xdb444186271772 0x210c085877f10ee 0x2721b6c6030f42 0x204a301c44500fe)))) (q (q (q (w 0x28dc09a436d86da 0xdb61b68b288eff 0x1e862f384130bbd 0x11c2108c211043d) (w 0x221a409c0e9091a 0x83c10f436d86da 0xdb42fd88869057 0x71405681489087)) (q (w 0x21be2fd836c90b3 0x21de29c84af160d 0x53a43dc0e9058d 0x142a518c02b0066) (w 0x3541634a37878e 0x9242ce4b2983de 0x11ae235854e974f 0x1b9a5d8c90505a9))) (q (q (w 0x2254008800b002a 0x35407286e6976b 0x257e145895e9773 0x2f1e105828f0441) (w 0x12e44f4819713e1 0xf9425383c093e3 0xcbc19a896e97ab 0x21040858bfe97d7)) (q (w 0x99c1014bff8362 0x16c2600c55f0ac6 0xc5c30b45b18ade 0x2e406686489807) (w 0x4400a870e9853 0x3082616c7b10016 0x24141694c218992 0x30be47688f10216))))))) (q (q (q (q (q (q (w 0x2cbe464800b165d 0x862618c1911751 0x146a013c031004e 0x269a619c4350342) (w 0x30de1928c3589de 0x17dc3fe83930c9d 0x113c5cd464f83aa 0x1ae43ca87ed13c2)) (q (w 0x26cc1c9849b092a 0x17dc32787fd0fea 0x2372327c1d703aa 0x241c08b86b913c2) (w 0x74403887d69873 0x1ff20e8c7df0236 0x23543ef8c3b8bfe 0x1c5435d88ed1366))) (q (q (w 0x13bc0eb81d50e42 0x10cc4c787e3089e 0x124c24c87f10fda 0x18ac31388050fc6) (w 0x30fe2fd87de987b 0x75c0ea86bb1366 0x310439089ea9883 0x3106277814d031e)) (q (w 0xa1c3bb80730fad 0x1f8c0568c409887 0x201461e85f90fe2 0x1fd261ec62b0c4e) (w 0x259a61ecc3d0c52 0x7540e88a410646 0x1f7a0e8c1a3009e 0x7444ac87f10246)))) (q (q (q (w 0x18a43fa84f70346 0x189c40241d181f2 0x1f8c0e88c4312cf 0xa1c3bb41d18c56) (w 0x189c3db8805036e 0x1b141a8834d05ea 0x75419182d711e2 0x7440a98c3f031e)) (q (w 0x74631587e301f2 0x189c402843312a1 0x1fc43fa81a309e2 0x1f8c0e884930936) (w 0x1f7a0e8c0f90c56 0x7542fd82c51452 0x18a43fa81a303ae 0x7443ed862b0fc6))) (q (q (w 0x1d620e8c0ad187a 0x24d42414759889e 0x2a1a3bbc3931576 0x2c5c0994a29895e) (w 0x7541c985629483 0x1264553456383b2 0xde455387ec962f 0x7640e9853d06e6)) (q (w 0x31060788500987b 0x1402621c3790a79 0x17ec4044c4581ca 0x25364a6847e988f) (w 0x204a624c5f91011 0x15a42b14c4b89a6 0x160c61e87f8989b 0x313439887250fae))))) (q (q (q (q (w 0x18142fb85690ffa 0x202462487f10c52 0x135c1d28612987b 0x30f424d88089893) (w 0x31363148808987b 0x113c18d839313c5 0x149408587ed06be 0x25cc3f887fd092a)) (q (w 0xc2c2fc85f70c0a 0x311c3ef81d703aa 0x20246268c3d0f2a 0x181432787f093c7) (w 0x193e4f187e30bf2 0x313462387df0ad2 0x193c3ef49e39012 0x193e4048c4d188e))) (q (q (w 0x29da626c10b05a9 0x113c29e87ed06e6 0x1cdc39289e11736 0x1fc455d83930e62) (w 0x15f42fc87f90ffa 0x278c32787d70b06 0x75461e87951012 0x311c3ef81d903a6)) (q (w 0x278e27787768c9f 0x30f60ea85f70ffa 0x7bc3028bb3093d 0x42c61e87f90b06) (w 0x4ac62387df08f2 0x1fc25d9c64f0fea 0x2ece5d98c4f8bf2 0x1fb402e849912d1)))) (q (q (q (w 0x1cdc36f8a150772 0x2aec1c9843301f2 0x1fe43fe8805187a 0x15a42c1857d0b0a) (w 0x1fc432787f503aa 0x25a65d987950bf2 0x15bc0f78bf71009 0x1cd455d85630ff2)) (q (w 0x13bc1c989f30e06 0x17dc24c87fd0fda 0x17e43f889690c0a 0x1fd40ea8bb30f2a) (w 0x193e40487d70c9e 0x20223f8c62b1011 0x1cd42b085af12ce 0x75c0ea89b30d6e))) (q (q (w 0x1fc63f887e303b2 0x1fc43fe85f71011 0x1fc63278c470fbe 0x193c313856f1009) (w 0x193c2fb87fc8c9f 0x1582327c8090fe2 0xfc41c447f1957a 0x75c0ea8c4c92cf)) (q (w 0xbfe17f896a92d3 0x146a55ec4950c09 0x95c1d24bb3833a 0x12740a643f787ee) (w 0x10cc2788512987b 0x1ff41c98a6a989b 0x113c0eb81d50bee 0x311e62387df1012)))))) (q (q (q (q (q (w 0x1e52628c4db0c29 0x279c4b487e317d2 0x2b415f86a711e2 0x185423887df05d6) (w 0x18a424a84d30bf6 0x193c3ed81d303aa 0x28024b4cc470fda 0x1ff43ca84ef0726)) (q (w 0x17ec2fb84990fbe 0x193c3ed81d50c0a 0x25a43fa8c470fda 0x1eda629c62b1403) (w 0x158c61d47b7979e 0x30ea2b1c7150e5e 0x146c3ef85630ade 0x20140ea84330d62))) (q (q (w 0x6cc50084ef0c4e 0x25a43fa8c530fc6 0x26cc4a086b28ac7 0x1f6c0e981d703aa) (w 0x1e540e88c3f0c9e 0x314c3f18a010ac6 0xbac2cb87b683a3 0xaec15b8ae9017a)) (q (w 0x1ce439886530e4a 0x15f43fc87fd1576 0x74c0eb81d50b06 0x311c3f6864f0fb6) (w 0x11ca2b1c1d10ad2 0xaec29e80ad06e6 0x1ce439886530e4a 0x1ff43ca8abb0932)))) (q (q (q (w 0x160c2be85630ff2 0x7640e981d703aa 0x7442b4864f0fb6 0x7463eb8c470fda) (w 0x14ca0e9c4df0c29 0x71c60881d58822 0x76630385f483af 0x2022208c3db0985)) (q (w 0x9341d241d183a2 0x7460e88c4e849b 0x26da2b1c07102a5 0xd41c4464f80ba) (w 0x168c22085e68d63 0x1e5626b8c0e8e73 0x1ede0e284470a61 0x26123ebc4891355))) (q (q (w 0x2a0453d47db8622 0x7460e888088fbf 0x1f6a3f1c0e91771 0xfa461247db8c5e) (w 0x1fb63138b5887d3 0x2f523fac57b178d 0x133404b47f98b16 0x1ff62b58ae2812f)) (q (w 0x181213fc19f04fd 0x162c2cf48058c52 0x20260d18b368b3f 0x200a4a0c28b1839) (w 0x66c5fa48038c62 0x101e27f840692d3 0x25424c2c1a7164d 0x1254402495189de))))) (q (q (q (q (w 0x28062778b5a936f 0xf02203c425080d 0x2b72571c4b1096e 0x25ea56ec1d10176) (w 0xfdc0c04ae989be 0x78c15d4b278c32 0x1e7c0858a86966f 0x136c3df4b5b9082)) (q (w 0x2f1e313897a9773 0x2d6a5eac5851021 0x217c05680e109e2 0xc542fd85f9058a) (w 0x136c26f886110ba 0x21ea5adcbc7095e 0x12640748aa703ee 0x23c44768bb083ef))) (q (q (w 0x7bc55d8862954f 0x2ec6110822303f6 0x2e141dc85ad1415 0x1de443185350ada) (w 0x2ec402e8b4501ba 0x1cd45ff877d0542 0x1c1c381866f0dba 0x17dc43283930906)) (q (w 0x217c278810b1022 0x21044db85f910c2 0x1e7c3138bd50bf6 0x24ec60d89ee8773) (w 0xe4c2278b9b0dfe 0x17dc2fc886510be 0x2fc5ea85fb1082 0x2d6c3df83b910ba)))) (q (q (q (w 0x1ac21dcc8110f3e 0x1fb42a5854d07de 0x2814431877d8b42 0x113c4dd86ff1276) (w 0x218442e83930972 0x17dc24d849910ca 0xee42fc860510be 0x189c5ad87bf17aa)) (q (w 0x115c07f84808773 0x2f6c29e48118726 0x128429649b78576 0x282e5b581328943) (w 0xb425a2c10b0ca9 0x15825adc2dd05be 0x151c1c549d793ae 0xe4c2af4b6b806a))) (q (q (w 0x11fa5e3c5351763 0x1407b4bd581fe 0xe4c2404bdb801a 0xddc2cc853897eb) (w 0x19840674bff8bde 0x2da2067c1d10c76 0x71c0a9466181ca 0xe2c23a4b69892e)) (q (w 0x10cc21a878e981f 0x304649184828f1f 0x269a60dc0e91585 0x307608b8503066e) (w 0xb12612c8ed1216 0x6843ba4c3b81d2 0x2e9c29c4c3f832e 0x1d125d3c5ef0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x1e34008800b002a 0x7560ea852c8f1b 0x42c0888119019d 0x313e26d8616988f) (w 0x29d25c0c5eb1701 0x90c2cf4c538912 0x29ea62ac5cf0bae 0x2cc41a54927924e)) (q (w 0x2c6a598c325054e 0x121a62bc0dd0ef2 0x121a02bc05700b2 0x188a027c04f00a6) (w 0x166c4b7405394fe 0x74429e853b07c2 0x181c27c861c87c3 0x110c21e800a8c3b))) (q (q (w 0x9542d4861094ff 0x31660cd81368b53 0x316e28d83db0a2d 0x29f2043c1d1010d) (w 0x7445574a7d83a2 0x2a360e88a8c955f 0x18ea3c0c1d10f01 0x74431f463b83a2)) (q (w 0x21f60e8887c8c7f 0x1902324c1d10c91 0x744323464183a2 0x1a760e8869c8c8f) (w 0x1a6234fc1d10d3d 0x744322469983a2 0x197e0e8865e8c8b 0x1ee2115c1d10455)))) (q (q (q (w 0x74457747b983a2 0x2c0e0e88b0295df 0x2b6a4b7c1d112dd 0x7440014adb83a2) (w 0x2a260e88a888007 0x2dd25a0c1d11681 0x7445f54b7583a2 0x7460e88c2897d7)) (q (w 0x229a60bc32b182d 0x1e9a614c7b5091a 0x30a6614848b0932 0x22d262ec0d31111) (w 0x213a62fc57d0b06 0x318e2fd8c618bee 0x31963d680730f15 0x319e44584930f49))) (q (q (w 0x225a634c627112d 0x27da635c7b30932 0xcac27b8a350346 0x191c348820498db) (w 0x31c634d870c98df 0x10c3244c738822 0x59c05a81870312 0x10c0c440c7818e)) (q (w 0x2e40e8815d030e 0x19cc38580c70822 0x316c1ff83c10d2a 0x19fc2c685170a36) (w 0x10e366871d0d8a 0x80a063c6470d39 0x27c06886470d22 0x10462fd879c82cf))))) (q (q (q (q (w 0x10a34acc2918cd 0x1824636834d1086 0x188c0d1899d0c42 0x862021c4f70656) (w 0x7ec10c470b80e6 0x171e2e385e098cf 0x17862c08433119d 0x31b63b886cf0699)) (q (w 0x10e0d1832b0086 0x14d42d7856b0fe1 0x1a6434782028fe3 0x31d627f86228d1f) (w 0x175a63bc43300a5 0x13bc56a4c798866 0x139c2588b3498f7 0x2224035815098fb))) (q (q (w 0x93a63fcba50ebe 0x42c505424f8a6a 0x2c00887129903 0xf02641c8af002a) (w 0x1241fd8c858c92 0x144c011837f013e 0x117c22e847d11ba 0x1dbc49d86510e3a)) (q (w 0x13bc22787690ed6 0x108c1c783b28047 0xfee2d085e6813f 0xa611080290435) (w 0x14ca643c1911445 0x2842644c1c70922 0x322e2b38a1183ba 0x32362fe8371090d)))) (q (q (q (w 0xadc15c802111ed 0x324615a8540991f 0x66c649c1051415 0x13b427386e4992b) (w 0x2f2617a8bc8992f 0x54a64cc3751909 0x326e1c4802b0066 0xb4a64ec57d1041)) (q (w 0x184a64fc2a70216 0x1ac42a64ca18b26 0x1ac62c983c90a96 0x812651c6bb120d) (w 0x1b6c4514ca584ce 0x54405381528db7 0x32a62578654994f 0x320c451844f1401))) (q (q (w 0x126424d8493112a 0xc6c1e983cf0792 0x44408c8c849957 0x17c62f88bb0995b) (w 0x31e4219864b0ea9 0x32be3158ca08eab 0x2da2658c30b1941 0x19b46184b6981ce)) (q (w 0x32d626988949967 0x1d5265bc0e702a5 0xf242698c8309de 0x184425783d3079e) (w 0x1d562fc88a30b26 0x126c10b8a9502a1 0x225427180cb17d2 0x12bc1ab83d30792)))))) (q (q (q (q (q (w 0x32c441d85930c22 0x228c65783110fa2 0x2084466862b0bf2 0x23242d7827d0eaa) (w 0x2084466862b053e 0x208414f88c90ade 0x18c2fc86da89c7 0x9f446684e3185a)) (q (w 0xf4c1e7829d0f1a 0x208414f88c90792 0x138e1c983b287a7 0xf4e1e985f71181) (w 0x120a36dc10b154d 0x2f3c3e847558216 0xf4e1e988cc8f1b 0x2a5616a85f31735))) (q (q (w 0x22ba5e7c5930c21 0x37c0a44caf996a 0x47406b814e996b 0x32ee09181509973) (w 0x13bc0d9810b12b1 0x13bc5d7848292b3 0x12d425e86e4997b 0x2332067c641019e)) (q (w 0x254c2a64cbf8bee 0x164c11d82371172 0x8ee2698b9e846f 0x254e195819b06a1) (w 0x164c17582f50f19 0x33060628c948f1b 0x2822661c5fb1199 0xde446483b30c66)))) (q (q (q (w 0x17b411b88fb0ada 0x1dbc64f82d31076 0x1c0c4f086bb0dba 0xc940858b9b0e0e) (w 0x113c1c98cc310a6 0x123c44a87b11146 0x164c2ca84950936 0x230446683d310d2)) (q (w 0x189c2254237997e 0x113c50088c90542 0xf242ca84931146 0x32fc4608593079e) (w 0x17e424f43c9915e 0xf3e11b812b119a 0x112e17682f30d3d 0xf3c3d8832b0791))) (q (q (w 0x23341e98869112a 0x237c46a43c9846e 0x214a1e7c8ed1216 0x1ec44ac8a098bf6) (w 0xf2424584991146 0x21a413e8237115e 0xd2a11bc8cd07a6 0x16bc40443c99242)) (q (w 0x189c31488c9115e 0x32fc460886904fa 0x8dc466860507a6 0xf4e1c98a8e846f) (w 0x2082490c4af179d 0x172c5e34237846e 0x113c5024a8f942a 0x12bc661c4d3112a))))) (q (q (q (q (w 0x31e44578629179e 0x1cc4397893b0e96 0x14d42b4827d1762 0x23242d785831172) (w 0x230411b88210b0a 0x17e44514237997e 0x8de4668237179f 0xf4e476872f07a5)) (q (w 0xe4c1b1818f1485 0x228c6558921089e 0x124c46088af112a 0x23242fb8be90932) (w 0x164c2ca82370bbe 0x69c65749218c0a 0x1994353813311d6 0xe4c2d7810b14e2))) (q (q (w 0x17e405e856f1146 0x17dc17587d11182 0x328430883111076 0x8dc2ef88c91962) (w 0x24843d885930b2a 0x113c50088c09243 0x22bc44a88a30bee 0x232424d84990926)) (q (w 0x164c2ca82370bbe 0x13bc45142378c0a 0xbac25785f913da 0x6cc2c98ca10c22) (w 0x21a419282370f62 0xe4c53244939242 0x17dc26d88c10fa2 0x8dc3d885930c22)))) (q (q (q (w 0x22544908869064a 0x22bc24788a3092a 0x8de50486050926 0x30ec41d44938c56) (w 0x1b3c1a682eb0f1a 0x188c3e88771035a 0x17ec4298325180e 0x16bc24988690932)) (q (w 0x189c46485f71182 0x22bc2fc88a309de 0x28522cac2370c52 0xe4c46a88b911de) (w 0x225422786b10866 0x189c46485f71182 0x22bc2fc88a309de 0x16562ca82370c52))) (q (q (w 0x1c542f4872f1761 0x10cc2b7851b124e 0x188a358c4ef0b5e 0xc945d789050ece) (w 0x23023c6c4ef0216 0x189c46485f70d62 0x21a42ca87b10366 0x8dc31488af0926)) (q (w 0x124e142896e846f 0x279a11bc237179d 0x191c348459583f6 0x15744e447b19802) (w 0x13bc5d78cbd120a 0x248608583250f1a 0x8da497c433125d 0x160c41049c9993a))))))) (q (q (q (q (q (q (w 0x10cc32587369413 0x161446483930ffa 0x192e41084ef046e 0xae435686f91211) (w 0x22bc26988950196 0x23043e884af0c96 0x184418882eb1392 0xa9c2fc88a30b26)) (q (w 0xc2c41d85fb10a6 0x8da325c62b1942 0x192c45c47d19412 0x330c457464b8fa2) (w 0x1cdc49d871d189a 0x16bc2578bc70e62 0x15a42c98611179e 0x160c45c857d1182))) (q (q (w 0x164e11b85851192 0xeca3e8c0c51345 0x188a41dc539143a 0x146c38a890b0656) (w 0x68c21985af09ee 0x18a4457864b10d2 0x23042c288c90b26 0x8de11b88210afa)) (q (w 0x25ba2c9c0f916c1 0x20862cd864b8b32 0x29ea3b3c9050ecd 0x1ccc5d84853937a) (w 0x29ec429876b0bde 0x542429c3930b5e 0x1541b8486980ce 0x228e1bc8460912b)))) (q (q (q (w 0x8823aac4ef0ea9 0x4ca457c1fb00ba 0x79429c48b981fa 0x2c1428e41e58a7a) (w 0x1a8a460c42b06ee 0xa24030805f0c7e 0x232618f8b108d47 0x2a524d1c4b70a39)) (q (w 0xfe0858041007e 0xeca32fc65f0d19 0x8121fec3fd0806 0xc7c34e44038cbe) (w 0x2a5c47d465f8652 0x27262578c4c937b 0x1582504c90b16dd 0x16bc53d8a1d8bd2))) (q (q (w 0x2a560388cb494cb 0x13c408b89050ec1 0x9ac2b04b6191da 0x39c0a7426b84c6) (w 0x32760158388979f 0x32860fd81df0431 0x24e2655c37914cd 0x3343204caf86f2)) (q (w 0x8de11b88cc9963 0x1172466c62d1349 0x13024d2c37f160a 0x1852260c69b0e1a) (w 0x173c463469b8c62 0x2c16192861e8e1b 0x118424083a90269 0xa1c2ec43a9889e))))) (q (q (q (q (w 0xbec11586be996b 0xbee07089908457 0x1afe1bd838f1909 0x32fe185863106c9) (w 0x2ad65328ab512f9 0x32425a84bd1909 0xcc630483309987 0x188420286070781)) (q (w 0xc444204cc58c46 0x2ee44304cc78f7a 0x22b426d87ce9773 0xdd41ca86be9993) (w 0x330e05b8cc28d7f 0xd32565c1111595 0x8f20b5c16f02d6 0x8dc047423d846e))) (q (q (w 0xc5e11b8316811f 0x2afa180c2370601 0x8dc4e74abf846e 0x2e11b800a939f) (w 0xa6243cc23710f1 0x8dc0084299846e 0x5611b80148023 0x2a7214dc2370535)) (q (w 0x8dc4014a9d846e 0x257e11b895e9007 0x29fa601c2371805 0x8dc6454a7f846e) (w 0x8de11b8a109917 0x21e2190c3210d39 0x28461858879965a 0x2c00a80110e11)))) (q (q (q (w 0x2960ab80a49997 0x84a666c93b1409 0xbfc6244ccf80d6 0x258453c895f0c2a) (w 0x257a53cc30b197e 0x31261b2835f0676 0xc0c55f895f1029 0x14d429d48159892)) (q (w 0x209c062879c997f 0x3460688c0099a3 0x153a01bc07b006d 0x8fc1a54cd38af2) (w 0x1a7266ac2b7191e 0x120266bc2ed05e6 0x14d429e4481872a 0x1e4c065879a99b3))) (q (q (w 0x4642404cdb8f76 0x337603981528903 0x25e266fc1ef19a5 0xa5c11e4979823e) (w 0x4146184ce1851e 0x33962ff886499c7 0x3122673c5351801 0x29cc3ce4ce98622)) (q (w 0x29615580a494e7 0xaae17981e1056d 0x33ae01282f311ed 0x54219dc33b0479) (w 0x2afa676c06b093a 0x29e2624cc491572 0x76c57e4a798c62 0xcee19e833a99df)))))) (q (q (q (q (q (w 0x86219ecb2d14f1 0x257c596c20900d6 0x8842c081f899e3 0xdec64c4cf38432) (w 0x81634982049933 0x1a4e05980c30c91 0x86267ac5b70c3d 0x2692138c9cf04e2)) (q (w 0x2696392893b0a6a 0x174267bc6070981 0x2a4423e4cf98b6e 0x2f3442a4a918726) (w 0x188a57fc84115fe 0x33a25e6c9d9194a 0x24d455d4ca58372 0x2fc3da4ce997ea))) (q (q (w 0x17ec41f4cfb8faa 0x33fe50985d699fb 0x1d7a680c0ad1321 0x2c1c29c4c45988a) (w 0x53c39285270a4a 0x11f402e86ff0292 0x14d41c983791522 0x113c62285ff118a)) (q (w 0x3312293c779117a 0x269448586490656 0x1c5c38a89450092 0x63c47e84b916c6) (w 0x23142938c3d1166 0x32405b8c450bfe 0x22f468087d519f6 0x113c23c8459110e)))) (q (q (q (w 0x2de05687790a06 0x2c1e3e480bf0f51 0x2de67e85fb016d 0x21b2622c1a316c5) (w 0x33f42fd80ad1586 0xf7c26040b7816e 0x188c20584a91a07 0x1dbc0c5818708c2)) (q (w 0xcac0cd86851276 0x237438386ff13c2 0x221c22780f9150e 0x1dbc55a88ce9a0b) (w 0x1c0c4f088cd0e6a 0x17fc462810511ba 0x59428785031a0a 0x4c41d784609a0b))) (q (q (w 0x1bfc4a8866f1276 0x113c07c88dd0e0e 0x32fa1d7c1b309de 0x1bfc45e81df0e4a) (w 0x23744b582c30b2e 0x12bc08283150c2e 0xb6c462831b18f6 0x13bc0d983af0bfe)) (q (w 0x22241068d051166 0x38406c80eb0f6a 0x149a1d7c0b71322 0x12e459945278a06) (w 0x1e02599c44f11fa 0xcc4311840b0bd2 0x1dbc1a7818b14d2 0x96436786850e4a))))) (q (q (q (q (w 0x1bfc4f082eb03be 0xb1c4e784b50e0e 0x41454388dd058a 0x1ed40d285030656) (w 0x221c3bc88bd0a4e 0x1f5459988b31016 0x9c616082708a4f 0xb0c45e81df049d)) (q (w 0x25e4106827112d6 0x17fc44488c500d6 0x202c22780e501aa 0x102c01d8c8484e3) (w 0x1184311801f02ae 0x1dbc09881870316 0x278433786851276 0x12f425a87070dfe))) (q (q (w 0xcac0828a8711ba 0x9c43da81a50a06 0x113c1d787d50a4e 0xee2fd8887016e) (w 0x2a120abcc9908c1 0x47c07a427181ca 0x228a1d7c0a7000a 0x102e46e86ff1276)) (q (w 0x22f422780f90a06 0xcea293c30912d6 0x83416d82c303d2 0x149c16280d91112) (w 0x202c436830911b6 0x2de01d80b70bf6 0x29c1d782711111 0x21b4561847908b2)))) (q (q (q (w 0xba4054888884e3 0x264c16d823d041a 0x287c16181e90676 0x21b456182710616) (w 0xec05b85fb1016 0x68c21989508077 0x23744918a028153 0xee01d8cfc816f)) (q (w 0x9c62c2828f0051 0x55a174c62918a1 0x1bcc3fe43af9276 0x236e2fb88368a4f) (w 0x1e420f5c1eb1459 0x2b44c6492380c6 0x25e616182c503be 0x1d6a3bfc77f08c1))) (q (q (w 0x1e424c6c43d0886 0xa3c1114993853a 0x28b62788c449407 0x23143ac8ca119d1) (w 0x1fd6147844f0fea 0x170c6458b5d0bc9 0x77c10a8759118a 0x1ac44480d5058e)) (q (w 0xc1414787f500e2 0x1fd64058479139e 0xbbc27c85b70c95 0x237461585d905ee) (w 0x23b42038751069e 0x1bec37886f70d9e 0x6a42278a05086e 0x178a325c325050e)))))))) (q (q (q (q (q (q (q (w 0x10cc4a14a858b8a 0x1ac4444943940a 0x13bc5d788dc96bb 0x12e44bd87d4988b) (w 0x18b43fa4c51895e 0x244619189108feb 0x18c1864c8b90ae 0x1ed43c88c23095e)) (q (w 0x71c0e48cfb022e 0x22cc53c818f0382 0xc36436880b089e 0x13bc0c78c5116c5) (w 0xc2c227862f12c2 0x2d4e1858b5298a3 0xb64102c20515c5 0x28d44be85b50b6e))) (q (q (w 0x11416c4ca18c46 0x67451a8ca10316 0x1dbc5a987b5066e 0x1c1c4f086bb0d0a) (w 0x12e43ea84ef11ba 0xb12628cc51119e 0xc2c2778a87015a 0xc36186886d18a2)) (q (w 0x215c1b68c8b022e 0x27841d44c518076 0x1acc35c893b0cda 0x2a5e2d78a969917) (w 0x32fe2d085810a99 0xe2248fc315123d 0x71c53c43ef87de 0x9bc4e7896a94f3)))) (q (q (q (w 0x290267ec21f0446 0x23e2682c1a5064a 0x6f41ad4d078726 0x1614319860486b7) (w 0x342e61286f09a13 0x11842408c751985 0x24ec4f0876d140a 0x1ff439887370e6a)) (q (w 0x31d619283930b5e 0x1ac2501c5851405 0x212c4208855035a 0x31d2661c7bd109e) (w 0x22ac43088b106f2 0x250a63ac44f0f92 0x1f3443284b9035a 0x1ff45c149439186))) (q (q (w 0x2b3c29e8539013e 0x1c944d286dd0e6a 0x235437f87031276 0xde44a185350726) (w 0x330c63a84ef089e 0x149c230494386da 0x213c50788550726 0x14342944527889e)) (q (w 0x18441e183c707d6 0x307429349a584aa 0x117c37888ed1216 0x34242fb89a5095e) (w 0x113c23c86290936 0x266450189ce941f 0x16143138605028a 0x17dc161830b1286))))) (q (q (q (q (w 0xb1c0568a0f123e 0x250e3678756828b 0x1e240d48c2b069e 0x16bc596827d051a) (w 0xbac4e78c5f064a 0xfd430288bb10c6 0x18a424d8d0914f2 0x6a648f87cb0ff6)) (q (w 0x84662f82111169 0xc2c52181ad10c5 0x12e410883930586 0x1b8c03581a91152) (w 0x1f2c16380d501ca 0x113c48f8145109a 0xff400d80ce828b 0x1be44f983b7140a))) (q (q (w 0x1c8c39588ed0dbe 0x1d6429e81110232 0x113c29a8393049e 0x12e45df40cf86f2) (w 0x84649e8a048353 0x21ac47ec4b911fa 0x3132501c44f0fa6 0x59c55d493d927a)) (q (w 0x14f406487230e5e 0x1ef429a824f0eb2 0xde41b6844f109e 0x714325878a8193) (w 0x12bc0a7815301f2 0x18144d288c3042a 0x11e4314849b1a12 0x192c47e88aa8c97)))) (q (q (q (w 0x32406788650f9a 0x4ac01d836d089e 0xc2c62885f703be 0xb144e78259062a) (w 0xec628814503b6 0x1f340d488aa8193 0x17dc227824f109e 0x32405680e1141e)) (q (w 0xec628814503be 0x1e243a58c2a8193 0x54c07c81c514e2 0x22ec10a85af029e) (w 0x18a424d8d090c0a 0x2edc454464b8726 0xc5443187cb0c96 0xe4c22782c50616))) (q (q (w 0xfd2325c5f7116a 0x1e26314849b1a12 0x1f2c3c481a91151 0x213432580e10582) (w 0xec22781450192 0x266467e40c998a2 0x1c45fc414583de 0x3242c181ef028a)) (q (w 0x87a064cc5108b2 0x24d45e341a983f6 0x2fd44bb88fa8c97 0x88c3378a168f13) (w 0x33840ef86fb034a 0xc1412784611082 0x25e453987bd0616 0xde4227858517ae)))))) (q (q (q (q (q (w 0x213c29a879d0fc2 0x2644539424f8bee 0x1b745474935815a 0x118437886f70e5e) (w 0x93c42a8935171e 0x17dc42785350726 0x1812127c379089e 0x149a49ac5850c4e)) (q (w 0x154c3588a91025a 0x13bc49a885518c6 0x1e74127849f1096 0xde4227847908b2) (w 0xb1418a87cc825b 0x1182127c0ad017e 0x113c3d6824f1a16 0xb1a127c5f706f2))) (q (q (w 0x1cfc2ce4527815a 0x741ee85cb0c8e 0x2f1c1db83b30222 0x1cbc36e848117ea) (w 0x1bc437b824911da 0x77c2938461171e 0x14d41bc844f019e 0x3144064824f0726)) (q (w 0x1182067c03b06da 0x1bfc0ef893b0a4e 0x33c0858b9b0eb2 0x3144227824f0726) (w 0xec09683790192 0x1742067c0c918a2 0x2f5c3e5412d847e 0xbac6824249817e)))) (q (q (q (w 0x2eec30a87cb10c6 0x12bc085862917ae 0x9242fb88b5168a 0x214c2f48b84849f) (w 0x22d427785af0726 0x22a449a85f71176 0x1eac085824f093e 0x11e422c80cf109a)) (q (w 0x3260648c510076 0x153c2a6803312cd 0x7bc127c2c7019f 0x116406485278b06) (w 0x80438240c998a2 0x2c7c38046b18736 0xfe01f81368e03 0x1582382c10b1889))) (q (q (w 0x6a24b3c5b303fe 0x113c3ac8ce903be 0x25de54c845c8353 0x11724bcc94306a1) (w 0x28343fe84af0de6 0x160c41e89a5106a 0x11e424d8605126a 0x17dc3d18837089e)) (q (w 0x296441346f38c52 0xfba01dc0c90076 0x1fb465f854b03e2 0x160c29b883d122a) (w 0x1e8e43b845c87df 0x278439a876f14d9 0x13fc2dc847d0e06 0x126c68448778732))))) (q (q (q (q (w 0x233a506c855122b 0xc4c3fa4a0f853e 0x237437f893b1536 0x32fa3fac44f0a06) (w 0x2acc5184a7183de 0x2a3e2bc80ce9463 0x341a54cc393118a 0xde44bb4a9b834a)) (q (w 0x2d160a182c492ef 0x24d41dc830b12c2 0xc2c60586fe9707 0x22ec43588d506f2) (w 0x11642938b831186 0x24d25c1c5f7089e 0x17c41694bf9893e 0x1c1c38186bb0e6a))) (q (q (w 0xacc29e45f197ea 0x24ec39285f508c2 0x14f60f189888567 0x33e2605c19b0265) (w 0x17c09a4c518502 0x31d62d6856698bf 0x3352661c9050571 0xea266ac6cf0ca6)) (q (w 0x1ab4476866d0df2 0x17a43c443a98d4e 0x1cd416d8bb10636 0x2fd45c9870303f6) (w 0x297a3c4c5af089e 0x192c46a4a5f89e2 0x2e4e0658b328c97 0x2372357c44f0d5d)))) (q (q (q (w 0x2b8c64b809f11de 0x2e406681d10c82 0x24a446a409f896e 0x84a477c44f06f2) (w 0x88c10f826f84de 0x2ec61918c389253 0x2b8c22e4c3989e2 0x2cfc4ce869f1932)) (q (w 0x24ec3b782f305da 0x1bfc4f08cd50d76 0x21dc08881190e0e 0x113c1928cbd148a) (w 0x325e1c9803b054e 0x1b82415c5791055 0x214c1c988d50bd2 0x33a62d784ef0dc3))) (q (q (w 0x278439a876f1569 0x10d44964cf98e06 0x70c3ea879113d2 0x1f52496c18f0372) (w 0x9dc1b14b7796ee 0x3416220853299fb 0x28ec37d81831945 0x314227845f150e)) (q (w 0x12bc3264183820a 0x328e4c08bc88c9b 0x23d2683c5af178d 0x230a685c19b0646) (w 0x86a686c5850afa 0x7e2687c1db03ba 0x24543d54d118052 0x2fa43d54d139152))))))) (q (q (q (q (q (q (w 0x160c3024d159152 0xe6c1cc8c849a2f 0x341c540897c990b 0x31d61c68c749a0f) (w 0x341c68cc5ff1189 0x21b446785030656 0x341e45986310c5a 0x113c477864f1521)) (q (w 0xaaa327c4ef06f2 0xacc3b78b030bda 0x16ec2dc886d0ca6 0x12c438386ff13c2) (w 0x2354325862f096e 0x23142c385350d5e 0x14dc443803b089e 0x341c27885ff06f2))) (q (q (w 0x17407c81a88567 0xde42278a910c9e 0x143c24e8d1909de 0x341c159845908f2) (w 0x296442b41a98f6a 0x11f20d4c1a90567 0x233c68c839319f2 0x1dbc4be88c48c9f)) (q (w 0x1c40f889e11056 0x193c07c875f11ba 0x21b446785030656 0x1abe22786310c5a) (w 0xe4c4a284af0c2d 0xbac2d085ff118a 0xd0c0d180430c72 0x33e6459844f09de)))) (q (q (q (w 0x6e4327811b18fd 0x1f5467c886d0c5e 0x22cc22784ef13e2 0x11e43da86af093a) (w 0x1a345e646af88b2 0x1a9c31f88f11216 0xa9c4c482bb06f6 0x1abc15949f1864a)) (q (w 0x6a60d4803b117a 0x2c0a357cca30d65 0x62c311840104da 0x1c1c4f086850ede) (w 0x254451688dd07b6 0x68c56484ef089e 0x2a5462e426d8656 0xd42200c1b9187a))) (q (q (w 0x215a516c1b5050e 0x10b41e04b039872 0xaec17981e698bb 0x12c435f4ca38572) (w 0x7660ec87688d7f 0x277a29ec3810a79 0x188c5e686f10aba 0x8e227802308ba)) (q (w 0x1c942ce8c910695 0x1da4112825b0d9e 0x21dc5e68c6f0ee2 0x279c01184b715c6) (w 0x7443a08325089e 0x311408c863f0d1a 0x8e01d80b9019a 0x117452284b71989))))) (q (q (q (q (w 0x1aec49d89e10ee2 0x167622786b30d72 0x8c4ce8765159d 0x4640e883250b3a) (w 0x2372011c03b188a 0x24c4516459d8ec6 0x2f323a0c439036a 0x242c52286230aba)) (q (w 0x18fc4f3868d11da 0x1bec37881e30d76 0xc9422784611312 0x1d8e62281110232) (w 0x21b431884ef1165 0x1184681845e8ecb 0xae46758a2093bf 0x330401d4a21818a))) (q (q (w 0x140c459863110da 0x6cc5054a2d8352 0x6744f54bcd818a 0x233c46e88ed0e2a) (w 0x27ae5e6886d0c5e 0x6a42818a2d020a 0x135c3ad41a98076 0x45c42b4a2d8992)) (q (w 0x8041cd89fe979b 0x17fc54888c48737 0x17a43d149ff80ba 0x113c1bc81a914d2) (w 0x278449d87250ede 0x2a4628188dd0dfe 0x2c9a205c44f0815 0x26b426d8311053e)))) (q (q (q (w 0x71c05680cb0faa 0x237437f893b1146 0xec2278a9110da 0x140c29b87b50352) (w 0x27fc0a44a919166 0x2b4281844f179a 0xde406587d50376 0x1ed44598a9101f2)) (q (w 0xe4c68c49ff8076 0x118437888ed08fa 0x2f34593c44f06f2 0x27fe4ff8a910a06) (w 0x9b602182f304d9 0x30f408d849d18fd 0x2b4287847908b2 0x2a4601d80cb0faa))) (q (q (w 0x27c1dd80410765 0xde45028435013f 0x1c0c49d86dd089e 0x1e4444388dd0dfe) (w 0xec06587d5036e 0xec581840b1522 0x1e445de88ce8817 0x1f544d6829d053e)) (q (w 0x23b449d871513d2 0x281622788dd0dfe 0x6a401d840b10da 0x102e4ff85030f6a) (w 0x574362867f0311 0x1a74338808904fe 0xbb456486470c82 0x10c195811505e6)))))) (q (q (q (q (q (w 0x221c0c781b70f22 0x33405c8b930faa 0x8e1bc80228113 0x2b4044c0891879) (w 0x143c23c845904ff 0x2222338c03b01f2 0x30f454a80d319da 0x1f54287847908b2)) (q (w 0x2b5233fc03b1726 0x10c19582eb1516 0xec338867f031e 0xc82338c0f90352) (w 0x12e4496431d863a 0x215c6528c490faa 0x21b408b880b089e 0x27fc20580f90ce2))) (q (q (w 0x1ed40d4803b0a06 0xcac2d78a6c8643 0x136c1c98b57119e 0x231445980cb0faa) (w 0x25f2205c8571056 0x2d5c46786718656 0x27843b78a87095e 0x1cd43b7840b11ba)) (q (w 0x231446e870313c2 0x1d7c03881f11056 0x7c63da88571166 0x2d644628789119d) (w 0x32c3ea84db0bfe 0x19c468c440b90ae 0x2a1c2578b59119e 0x23744f0876f0816)))) (q (q (q (w 0x32c514440b90ae 0x22cc0f8840a8cff 0x23b446a88c483e3 0x117c2ee86f10b82) (w 0x1f543ad80cb0876 0x12bc26d84c909ae 0x193c2c085a116ae 0x215c0f880f9089e)) (q (w 0xec2818bb11166 0x7c619088bd0352 0x29b2205c16d1719 0x334c46285af190a) (w 0x102c15e81df004a 0x12d41b98b59119e 0x294543846107be 0x113c5e587d50196))) (q (q (w 0xa9c19088bd110e 0x194c34283370076 0x1cd437f893b0e0e 0x23744f0876f0e06) (w 0x6a440a8857022e 0x21b440587b5038e 0x177645981f10a06 0x177425784db16ed)) (q (w 0x71c40a8857022e 0x22cc0f8886d0a06 0x1ed40d4880b0076 0x9fa2eec4f103e3) (w 0x12bc5b18c7b01f2 0x10c19582eb0c2a 0x113c23c84590346 0x7c428781a90076))))) (q (q (q (q (w 0xfea13fc7b50bba 0x178421c88cf053e 0x13c438b85150842 0x27a425c87911276) (w 0x20543ea818f0386 0xfee405844f194a 0x215c27781171409 0x7c413f886d07f6)) (q (w 0xec3da8321117a 0x140c64a41f18352 0xec0f880c504ff 0x4142818a0a8643) (w 0x6a44058815031e 0x21b401d81f1018a 0xbe447543fb8642 0x11640e084a08bbb))) (q (q (w 0x1394459812b08f2 0x177434e44a1895e 0x13ec19683331302 0x30c425e88f50cce) (w 0x60c25087d50322 0x8aa0c1c10b110e 0x98c0b682dd048a 0x194c16a88eb12c6)) (q (w 0x2a1c2ce87070d76 0x42c0c18c8111ba 0x6a41fd8857054e 0x21b401d81f1018a) (w 0xcec1ae41838642 0x233c30c829f0b4a 0x1e4454380b7095e 0x20540c78311037a)))) (q (q (q (w 0x1f5205bc4f11016 0x13c408280b716ce 0x69c51d40b7818a 0x264c1b0422b8972) (w 0x16740c781b10636 0x1f5418884f11902 0x215c153810b0456 0xc844368183016e)) (q (w 0x113c0d481f1018a 0x60e2fd80b78076 0x32620d4c911122d 0x6a442541b18c0e) (w 0x60e05b86290306 0x9b40c141a989e2 0x27a0f8c03b1086 0x21ac2198c4d08b6))) (q (q (w 0x23b436e871503e2 0x189c31588dd0e06 0x210c0d48183016e 0x2a34536409f8076) (w 0x2b441988c5b05e6 0x1dbc0d180430656 0x23b44f087350e2a 0x2152115c47d0e06)) (q (w 0xa0440442458bf6 0xbb4323869d0b6e 0x98e021811505e6 0x60c05b8627048a) (w 0xec06680b91086 0x17ec4204321813e 0x2dc3158321065b 0x33a42fb87ac8643)))))))))) (q (q (q (w 0x21046748ce48667 0x18ac22781f110d6 0x7c60c180b70c4e 0x1a7c1c0859f18a1) (w 0x146c54f84270c92 0x1bc438a874b08c2 0xbcc17684b716ea 0x4540878c7d15aa)) (q (w 0x113c0d180430656 0x9140d481830076 0xc8442180b70c4e 0x2dc315832d03e2) (w 0xc8638a898e83e3 0x114339815d0319 0xb646508ae30002 0x198c19b83310b6a))) (q (w 0x27c54380018962 0x1dbc57b89e910d6 0x278435d86851276 0x113c46e87070dfe) (w 0x60c05b86270c56 0x7c415388430352 0x458076 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,285874656019110991231955634783236109619025186157461526),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,15438360030335785375609018210014544593083938824213),(19,792726454291046533),(20,1044931881915957381),(27,59243416400319521383055493),(29,6235476935654773530676),(31,6937351691901245574968838457573383),(33,53330676514869),(34,77679719387175579248402454),(39,999917878961578119),(41,34156213156235533949059120),(43,999917878961823879),(58,4381525415373278522137955332702352),(64,544759511306622050728527675525),(67,47522051017481406482645613344060481540),(68,12455143119164968473845502400601206454938570888197166422220821),(71,4422080338314117699579800034803847),(75,1153054010456604885),(82,130869245478018421174206483),(84,508960090045816854),(91,9150346227178059522133),(99,262463237744553761983627837444),(100,54710128814497624928985140),(103,1044961021859758229),(104,886453928013460644046087569431),(150,111225344864161882049978405),(151,11474122529420710412296),(162,1044961019779424392),(171,56494339979131811446129343966883233798),(175,999920078253432979),(177,119859250946199),(179,487301631484059928958990654722889727778820),(181,11806335077677747380245),(186,102265387180181),(190,66498963579883003948712076),(216,304565289334721146537453436934),(232,15089819494550180372486),(233,140751784083613),(234,9445746396616225054880),(235,77379554481080115649847449),(236,1724932539460239410),(242,881501563393400308432514744324),(243,1315106069726666756),(245,127558718169257),(248,77679719387175579248402486),(250,125906229297285),(251,9187528004530670469273),(252,1026919682631049348),(257,1324087980348203014),(258,17614339990118186069326309215617474566),(264,1589826199973699666),(265,1035927981531652230),(277,141574580417182622171498048266453050204213),(283,1040433780048076967),(285,123709555384453),(286,102266259734690),(290,136905304703030),(292,616563056637687450445860249621),(294,1080994217999302833),(295,1044961021859897508),(298,1153053461304803532),(302,1720545485649223727),(305,18777495616066587975034585494117826564),(309,13208337187768711503919),(310,262472607989742584118135660566),(311,1035927981732978822),(312,9187564012436163182725),(314,131404324577447),(319,391859901187694612),(332,869296994543485073),(333,1085473625552068770),(337,9445818439364976574609),(341,11363649248705133297709),(345,136351656370261),(368,126035017979635242799349786),(372,136904298692765),(381,12147990681),(383,1031430430090764457),(384,869298643609600157),(390,41209739403926426035159384992174759958),(395,103915527094429),(398,14905446628856175190060),(400,1855536378629718081),(403,7261894951168312449307894763348000),(406,136902083084342),(409,616540082914697321160160985112),(413,869299743725289634),(414,8301904131263621832864),(415,12886466733),(420,240188780329896536974230421536),(429,7121298999746992775313),(438,1491011),(439,887298196832829572),(440,126457663250566),(451,125358554316997),(452,116561924366468),(453,125358017388676),(461,31133049957870936080433159),(462,12027736550504854511622),(464,8191327264457945718919),(465,117661570228358),(466,1080994217999302828),(468,11400479697451006214164),(471,69288159438561626722828486922081550342),(476,1121528811252785216),(480,15053020595190753755202),(482,923326993851793540),(484,1391648023146627120),(485,932334193106534532),(487,1860043277261791294),(488,986377388634980484),(489,15237479035876493942822),(490,119860593524899),(496,3969686470582679748221268326546125840978395172),(500,118761551700173),(503,75264081834658513491460148),(505,887303695062114436),(506,1153053461304541365),(507,131957302001805),(510,1477237858758156356),(512,41210611658986027037979723166907547782),(513,32040297616812779986280454),(515,227056735150159),(516,886471457437845056170932953120),(517,86441664509200697686990870),(518,129661352860747545828704270),(520,136899398647832),(536,12986944723789791100945),(548,594278926303732231058777817224),(549,15089914069593136472110),(565,8560320693827206938773),(571,1013428677709955220),(576,1540278906819895303),(585,18777495598732707710884520403124232238),(597,126035018123768025208995866),(608,262472305979671133941301526556),(613,77379554476576516559077533),(625,12101532543345400348740),(629,1585320401255530525),(640,99517144924293),(659,1121522215525195945),(670,30528513261087326856183813),(674,9445854487955084116149),(689,7969754636150751002757),(713,1860069665540857938),(714,1396207698068299829),(718,28412966877252667945926678),(724,1153053460767801517),(725,968391031027835033),(728,1612350795918622799),(735,13503521126143398363182),(739,596758434119235748101247860910),(742,106389641590200916993515552),(760,272378244514514778272236494870),(762,1878068121400131634),(769,72845344589573134576918664),(781,1069614349934332331267163815968),(782,210014103625815),(797,1751936540138848260),(798,170427993604121),(799,1769950938648330244),(800,1787965337157812228),(801,11364045576467592421401),(802,1751958533056086060),(803,1823994134176776196),(804,1842008532686258180),(805,33249297426095927156465746),(806,1878122546353291284),(808,3449175),(809,3547445),(810,3800443658184345960468),(814,67962582286406772106685810137148555270),(815,1819512527936544812),(816,7969808679346279424133),(817,210014103674935),(820,3449113),(821,12138101729434332725256),(822,3514649),(823,3547417),(824,1720437186975481921),(825,3350811),(827,2629917),(829,3514653),(830,3547421),(831,66796619913454019680641046),(833,3514655),(834,3547423),(836,3252517),(839,32038674285319895036256262),(841,15089819494548301324294),(842,1121515609998917656),(843,14499618272979467206722),(844,1783483730447679532),(845,123709823656124),(846,1819512527466643500),(847,1842030525603495980),(849,2271793298505211346584496205070345),(850,11252991316006586122306),(852,2531609),(853,3449141),(855,11474257655553352679453),(856,257522661221316971963724513287),(858,3449143),(861,3547447),(862,14942340130748496445506),(863,2150175606465433851065698460647442),(865,92368775725188),(871,3547457),(872,3187015),(873,3318087),(874,3318109),(877,15237433991081509568537),(878,3481929),(879,3514697),(880,34156213156240482691113042),(881,1026900988382969956),(882,14610298737421724516418),(883,954843394345042004),(884,864771401797632064),(885,1080944183911415920),(886,963850593599782998),(887,819735405523927094),(889,616562148283061758781783973940),(890,3449173),(892,3514709),(894,250092300902524068196025344022),(896,11474370266987869544486),(898,3579060210200840953881),(900,1035908187637710950),(901,6494015113553259995281),(902,111230030337156604477898832),(903,684627416702812184),(905,1008886589873487968),(910,3514721),(911,810728206269186100),(914,3416421),(915,3449189),(916,3481957),(919,3383655),(921,3449191),(922,3481959),(924,9445818460807936712880),(926,33853944744784538091667500),(928,4169401061503622692881),(930,657604719426961424),(932,15053047628335000698926),(935,9445602264932722991264),(936,3481969),(937,972865490711134341),(938,12618009843414642122777),(940,3800484190580992409622),(941,136354073264332),(942,14429905059),(943,1116993323170717828),(944,1396163717603188786),(945,137490195032269961346437697360122012409876),(946,1157561450052116544),(947,115767265224433358701256726),(955,3800484194429417340950),(956,125906229469332),(958,1121528813937533140),(959,25692699239097478362071048),(960,484579372508127609298420768501293839138852),(966,4058720593213074628633),(967,131951059804241),(970,9445746394416463446176),(976,9445818463007429746864),(977,7221379695501798562533195769331780),(984,59485062437019034444379789088444694532),(987,77380144799411771630887057),(988,119998505593084561080893444),(989,810733700538114069),(992,170981440864318),(993,77380144799411771899838671),(1000,15384967400829514850329),(1003,123709488275604),(1005,132504910045341),(1007,1616859344019447902),(1009,815235655193903188),(1011,77380107959970118544064725),(1013,3210012724991399206932),(1014,136905372770524),(1016,4169428086951623770150),(1018,2854832985567462696439116885927113957378129942),(1020,15053034108739421585474),(1022,1612350795918647366),(1025,1013416031312691345),(1026,136904768757976),(1032,1540287703248216083),(1033,990910129817165977),(1034,9445602261084029599904),(1040,2292182188181463838263381710028846),(1046,12987503176741796053024),(1053,32644834507279763107266628),(1057,67),(1058,12987016787981905698841),(1065,4501514517924541087831),(1068,8301723966385389895701),(1069,6493974569610130817105),(1076,7969714099905612619911),(1079,2039875),(1080,7047444454062500708488),(1082,1026924081684324520),(1083,3837386685927465279550),(1084,77379665039931973060329632),(1085,117110136406169),(1086,262468981064678267941168398340),(1088,12544240884268098887705),(1090,12101573076292473487368),(1092,136349240836228),(1098,126457663250575),(1105,1531279404348096532),(1111,1044931881914916873),(1116,10330424396850718212115),(1120,881519697280694527872081698848),(1124,210014103412795),(1126,132506252124317),(1128,11806353092076122857501),(1129,1441187618913443869),(1130,1540287703718486098),(1131,12618036870511105556559),(1132,9150648027174347972661),(1133,136901278089268),(1134,1540282755446382614),(1135,210013029818430),(1136,3023205),(1137,1265563178176659478),(1138,28412966809682178847457288),(1139,436896997308571656),(1140,1540284404713701401),(1141,11363577188362450542617),(1142,3383639),(1143,3800484194429417725972),(1144,3383607),(1145,18740379584583234373206036),(1146,25691961310803128658108438),(1147,30225580658762184805892100),(1148,26297272838392927807021076),(1149,1720442135448969278),(1150,30528956005479588643217437),(1151,1265563178176757782),(1152,1589822349669490710),(1153,1544786353395785750),(1154,1540282755446104086),(1155,1396163717401862197),(1156,1531274456680013844),(1157,3383679),(1158,188022327369783),(1159,1540278907021344823),(1160,47834460594231),(1161,11363568183911840456729),(1162,1121528813467279513),(1163,141303955062848),(1164,13208364209916567396422),(1165,990910679572979865),(1166,77380144799408473029337248),(1167,99516809453721),(1168,36876037964422370969444377),(1169,136349105725449),(1170,3137889),(1171,36876406926330942429200416),(1172,70126183859670450447646854),(1173,15348127970173423058976),(1174,41209982773048834473994288019505037365),(1175,1855545175393943584),(1176,1445708813008764960),(1177,15200626083974682902576),(1178,136905372663977),(1179,1265562078530797588),(1180,13134550210373355077668),(1181,3416405),(1182,1535789601850622039),(1183,128105990357056),(1184,77379812613877415105822880),(1185,3023169),(1186,29319919527919614859722784),(1187,194071185047614),(1188,1589806406750928928),(1189,25692699239112873404039188),(1190,14094852763866106617878),(1191,9445818439365111021737),(1192,3579060207452061696022),(1193,175926222913561),(1194,1720442134173589559),(1195,3137857),(1196,3579060199205053530137),(1197,4058707070319363227680),(1198,19647332212727234408218646),(1199,869296994543542434),(1200,9445818439364976648352),(1201,11363577185613537116185),(1202,3137905),(1203,108203030288100962167349295),(1204,3468280650073100206105),(1205,125906699329705),(1206,8855126288044705611828),(1207,262470492037476332793191841836),(1208,117110606307475),(1209,140752253886645),(1210,17180631101),(1211,32644834507279763912695890),(1212,1661864000788758560),(1213,140752253788317),(1214,1720437186975481918),(1215,118761551274132),(1216,3416373),(1217,1153054010523623612),(1218,3579091735398031007769),(1219,18135842874288826065534996),(1220,25692699239113973116993556),(1221,2924885),(1222,1117016417277452433),(1223,1585320400987488321),(1224,12147990676),(1226,29319845709414273399390228),(1227,7895931627206777421888),(1228,127554691555464),(1229,140752253845613),(1230,210013231210558),(1231,9445746397715736690893),(1232,9445818464106941554864),(1233,12986944723789992796192),(1234,77380107919436072630288598),(1235,14094852755069543628822),(1236,1860038328989499414),(1237,123709555384468),(1238,1153027619291373721),(1239,2398346975799809458208),(1240,1860016886029533206),(1241,1396151622304153638),(1242,1855518784765788192),(1243,257522057164172478927826354196),(1244,7969714102104837128325),(1245,1540284404713799750),(1246,945894393044345653132953960510),(1247,175928370536496),(1248,3449161),(1249,31435650401713008196976648),(1250,31435650401713008331194376),(1251,3137847),(1252,1585388572453380183),(1253,27808430103891370167140360),(1254,1477242807164608579),(1255,103915996954786),(1256,1387141674270367780),(1257,1441187618577842208),(1258,127558718431396),(1259,886458763938104537795170590758),(1260,1396149973036736550),(1261,194071990353982),(1262,129757943210053),(1263,56494339993988603185526910993064755220),(1264,3514711),(1265,3800484196078684782614),(1266,103366241001619),(1267,1396151622304178214),(1268,12544222866021097578525),(1269,5213193315717884352971308810838038),(1270,29319919527907518889558048),(1271,102767107247278954608328724),(1272,1137465965419734829310546706954667163362934790),(1273,1540282755446382662),(1274,19647332235247982129479712),(1275,19647332235247982129446932),(1276,1585329197751697440),(1277,1544788004811014176),(1278,1400671166997774358),(1280,4169428084752130916414),(1281,594269253052212643839458598997),(1282,348490353709833842461598158379799760248854),(1283,3579082729299831734292),(1284,1860048775423991873),(1285,28412966877236173258014740),(1286,75263934125591886606237750),(1287,1116998822339616880),(1288,9445759892569351061664),(1289,3023201),(1290,12101573074642400837702),(1291,1261083214357930004),(1292,1261038134381191188),(1293,34155733486841473364394004),(1294,13208422760010325221414),(1295,12617949317),(1296,419244493120719170420776521546877722836998),(1297,382836208453287961),(1298,1860038327513047062),(1299,436895896790540313),(1301,66497856775238581375606917),(1302,136354543149262),(1303,1531332180906229780),(1304,7969957318476893986949),(1305,864776896871931929),(1306,210013029646387),(1307,123160269275341),(1308,12544222866021097775172),(1310,4169428079254236872726),(1311,1396146124410372121),(1312,19647332235236435579551764),(1313,3579082729299630407712),(1314,1540284404713824326),(1315,1261025489527668741),(1316,1261037034869563397),(1317,1540278906014556182),(1318,10330415389651463372805),(1319,29319919505397767626555414),(1320,8449599696438547349637),(1321,117659019255903),(1322,3579060210201176481821),(1323,9187564047075007660208),(1324,5839167543),(1325,963854442091814998),(1326,1531305793096949842),(1327,1585320401323089985),(1328,193520556802080),(1329,1153058409375604889),(1330,115465624150917801633890342),(1331,1032498818955718821412696924228),(1332,210014908899393),(1333,3210102802481504731174),(1334,945894392933638166542572634174),(1335,188023401275417),(1336,132506520559785),(1337,6715317487940734992405),(1338,123709555384516),(1339,136904298897604),(1340,8301904127414525771929),(1341,1720442135448969310),(1342,262466865186185465618499870747),(1343,1013429776952729733),(1344,3137895),(1345,36876296205328605363290134),(1346,77380144848943670346776751),(1347,3468402264857574031380),(1348,14647012062339038109700),(1349,17181409373),(1350,33551491928950896100589612),(1351,8523427202928055976085),(1353,13171484235866900856880),(1355,13208422761659592663110),(1356,614087478310902239630046453831),(1357,255041945365604211558688432148),(1358,1085473625350619296),(1360,103366240837765),(1361,140753663467708),(1362,1080981565830127687),(1363,15237433991081509568534),(1364,12101573076290526978065),(1365,77379997225458082443272352),(1366,1067447680156934276),(1367,386578382959305069783817540949021120692241),(1368,8302021240249378193558),(1369,117659959222405),(1370,945894395627069972385255710814),(1371,1441187618913386528),(1372,9445602261084432236694),(1373,1612345298226176038),(1374,1153058409375604949),(1375,106115557081250),(1376,972894627433619589),(1377,12953493652),(1378,1035927976699158551),(1379,111225344864159682825683021),(1380,436899197338763296),(1381,1396163717401862163),(1382,1396149973036507155),(1383,1531277205727518788),(1384,1585320401255964704),(1385,1261054627055607827),(1386,29319919527918514005606420),(1387,1396161518378606614),(1388,27808430076882417256439828),(1389,32038784983802034472189980),(1390,14942159953224739758086),(1391,233104653271134),(1392,1153058409979510953),(1393,123314344747336099095494722),(1394,1639371844329504817),(1395,13577871053491706593360),(1396,140751784026269),(1397,170427993727001),(1398,210014908588079),(1399,6896281739058667973788143892611076),(1400,210013029539887),(1401,4462657506695753466978508090843144),(1402,1603340298196131876),(1403,1396151622304178198),(1404,13134568226422474448964),(1405,119687567288490562035482690),(1406,12953493668),(1407,55012360499111802930987062),(1408,25636462686),(1410,1720442135247331383),(1411,8264843990133075779605),(1412,108312969494662),(1413,1153046861550362792),(1414,972895727079120967),(1415,1603340298196131908),(1416,210014103388219),(1417,981902380337037398),(1418,9445602263833748308143),(1419,1121513418358431897),(1420,1026939476591673476),(1421,1026939476591943827),(1422,1585320401323024416),(1423,2941239),(1424,1616826354777866278),(1425,14942340134597927993410),(1426,14610298741271156064322),(1427,74960152779353231777767444),(1428,1031423831812808851),(1429,1878059875465732164),(1430,6494042136800291659911),(1431,1080983771162443888),(1432,2398346975800010866710),(1433,3579060210200840740884),(1434,29319919527918515347783700),(1435,11363649242107861958661),(1436,1396151622304153625),(1437,1396161518579933209),(1438,130307430326404),(1439,11437445232199360462895),(1440,3456759802610970293228846808983953707041439748),(1441,13208337187768711651407),(1442,977384485380432025),(1443,4058720597062372016160),(1444,1585320400517718048),(1445,12544240884268098854917),(1446,1585320401456857105),(1447,1585320401456799761),(1448,1540298699438800983),(1449,106115020071065),(1450,132506990682332),(1451,132506520920284),(1452,140753663467740),(1453,1396149423549374502),(1454,9150346253019401756804),(1455,15975623494759893843988),(1456,15238406774100727439415),(1457,29319919527919614859411478),(1458,1540298698834763798),(1460,8301994206003068993669),(1461,128106796458149),(1462,4169428084752130506774),(1463,1720437186975506497),(1464,279807698175895011507852148768),(1465,972865490711117959),(1468,1121526065091354820),(1469,16711483478),(1470,1540287703718486038),(1471,4501442454832206561312),(1472,1720437186371412047),(1473,42540346633293994181251907786929512512),(1474,272378244514564324466885181462),(1475,14130714927699797540944),(1476,1013430876867567764),(1477,1153051262080164028),(1479,267426484283635822124312592404),(1480,32644834507279763442909204),(1482,1531279404817883156),(1483,13134590746619634556964),(1484,29319919527921814218211350),(1485,12617964804669589348377),(1486,1387141674270367764),(1487,120960776315013),(1488,27808430103891370167156756),(1489,3579051193653321211926),(1490,7969754636151019479173),(1491,901327947130241644526205239364),(1492,10330415389651731947542),(1493,10330613566177009647636),(1494,11843246591219194896409),(1495,12654903331561725681686),(1496,3468379745758583644213),(1497,1585320401457250329),(1498,981901280825409620),(1499,29319661241974635949989917),(1500,995401077208121372),(1501,136903963189429),(1502,1585329197751713809),(1503,3579082729299630284829),(1504,1013430876733087897),(1505,8892344075504718184593),(1506,1031427680908943508),(1507,13208364209916567396439),(1508,11363577191111095369757),(1509,140752253886621),(1511,7969952790685863182469),(1512,62871263855893024783581320),(1513,1950091627557437460),(1514,12617996332616565071891),(1515,136904298635421),(1516,77379554490087314904318097),(1517,954862087519248519),(1518,3579091739246523244569),(1519,136904298897556),(1520,118761551667348),(1521,19647332235249081641074710),(1522,1585320401457348633),(1523,1914087020935282696),(1524,1121523865665151129),(1525,262470492037476332793527459884),(1526,1153027619291398207),(1527,238047958835225),(1528,1153058409979617496),(1529,28412044404934395033763862),(1530,1540287703248683030),(1531,132506722279588),(1532,75264524610578172632965272),(1533,279807698323500494243930701892),(1534,132507057561732),(1535,13134590744420476936269),(1536,886453928013460644046087569414),(1537,1062970470016762013),(1538,8560081976655523029127),(1539,118761551274137),(1540,118211795460249),(1541,1261043631469543444),(1542,1153042461691715739),(1543,8412706206641256824964),(1544,1589822351347335190),(1545,15385134050509878386741),(1546,11806208975238779346969),(1547,175926223011865),(1548,1441187618913443865),(1549,117110941851801),(1550,210029672849463),(1551,8302007728900203028615),(1552,123709756727450),(1553,123709823656117),(1554,27716673591),(1555,11437373174605322559513),(1556,119311306506264),(1557,13577312605488242237457),(1558,981897982155882520),(1559,15237433991081979469849),(1561,193520556818449),(1562,14094852756718811070486),(1563,115465033783040500491018262),(1564,3579060210200840953909),(1565,117110606307481),(1567,85771571437601),(1568,117110136447109),(1569,13134550210374361849892),(1570,3579060210200840953878),(1571,215421516141055859897210675204),(1573,1013428127954018457),(1574,1585329197751697495),(1575,129757473112221),(1577,123709488275652),(1578,61146779990769587196180854342714753090),(1579,972894629648474259),(1580,1261043631469543432),(1581,1585320401457225760),(1582,123314603042283878139674690),(1583,1261021641035644935),(1584,136901412306998),(1585,16710942774),(1586,8486263457566811160592),(1587,792726454156722215),(1588,1157562007659872340),(1589,9187559531922454118424),(1590,1724914395572043808),(1591,30830043577577798159613956),(1592,12876304794493026664514),(1593,2150165702038314504837535380291612),(1594,1044962118283944007),(1595,34156213156237184156024880),(1596,13577312605488242499632),(1598,29319808824936074953621524),(1600,28412966877248818111520788),(1601,1008926177124515936),(1603,382836208453263385),(1604,77379554481079565961142425),(1605,11474266673745844420628),(1606,8191327264457878585478),(1607,6247229765882061438279230744051718),(1609,3468379745756368805908),(1611,230048494419124196091148273070497654644791),(1612,262470492295739758674184388614),(1613,7969948315126936633497),(1614,116561924366473),(1615,11437373172956055117849),(1617,762659319474267695125717221380),(1619,972865490711109768),(1620,8153924799175701217300),(1621,126037453485805520191979605),(1622,2150158273491163044391432973639684),(1623,13134550210373489418276),(1624,119989023840511190087385094),(1625,1932073379146440726),(1626,111225344855152482161532945),(1627,7969952794534355206277),(1628,7969961830870668173448),(1629,7969961814378463568008),(1630,3579060201954503745558),(1631,132506520461476),(1633,846844077627690166491336065044),(1635,851280389426561052),(1636,121503216304156),(1637,1035947774888738918),(1638,1878056576125411410),(1639,69519950026403262925840521),(1640,6715425574331791884309),(1641,1040457421158686884),(1642,71946493676246669305866396131615981574),(1643,14905446628856040955950),(1644,13134550211474074664996),(1645,810733705034899477),(1646,7969754636150751002769),(1647,1040457421158785193),(1648,1085469776657326242),(1649,1261055727976554521),(1651,886453928013460645695355011078),(1652,4169432591650964299858),(1655,12953493667),(1656,477901076671890490673880834183),(1657,596741507091464576815783280772),(1658,1720442135448633391),(1659,304565289740617075101947936796),(1660,5213193355617232986059901946568757),(1661,1116978479696093205),(1662,9445602257236141539471),(1663,13023910283276955811888),(1664,12147990549),(1666,77380144799410672119685280),(1668,1121528813467664553),(1669,3136239256746529595414),(1670,1121524411662205030),(1671,127555161366691),(1672,574473093641755076055350427813),(1673,75264524628567824614031384),(1674,75264192587187691981635608),(1675,1153058409174204585),(1676,16644497510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c35d8595043d 0x27e23089890df6 0x1120c1c74b0b9d 0x55a022c1f1022e) (w 0x1c5449d84071086 0x31f4219851b0e2e 0x28343ce4157889e 0x126c455418d9096)) (q (w 0x213a0d4c5f70c0a 0x10b426041f18bf6 0x17ec5d8818c8663 0x140c01d80c5016e) (w 0xfee2d786e086c3 0x113c52c842798c6 0xd861b08503016e 0x113c0f883930455))) (q (q (w 0x2b12115c5f71086 0xb346228023192e 0x210c05b85f70456 0x8e1b085030076) (w 0xd846748c63016d 0x3112115c44f0046 0x33a411582cd158a 0x17dc0118361089e)) (q (w 0x34340d44023816e 0x6345d8803a8457 0x9fc28180b70bf6 0x12bc5ac43618046) (w 0x23bc503884d0943 0x13bc2fb81f10726 0x8c02285fb10aa 0x1d8a27dc361016e)))) (q (q (q (w 0x22d22cac4ef06f2 0x230a2cfc5f7197e 0x27c40ef859f0bee 0x4640888595192e) (w 0xec22784fb188a 0x13bc05b886f0046 0x140c213402386c2 0x8e01180b7089e)) (q (w 0xd8649d8717131d 0x632011c9110045 0x1c943d1418d8bf6 0x2fd437f84279276) (w 0x13ee29a8379089e 0x2aec48c85b302cd 0x14d427d84270e62 0x3341c9844f06f2))) (q (q (w 0x28542e5891882cf 0x2e3c21386d90e62 0x302a2cfc3790a6a 0x284c28d45b3820a) (w 0x160c5f445cb8b9e 0x17ec42688411096 0x17720b3c1670bbb 0x210c22781670b3e)) (q (w 0x10446318393031a 0x14d41bc842682cf 0x1ef46748afe831b 0x113c1c98a550bf6) (w 0x59c20885f703e2 0x22ea0b3c03b008a 0x26b414f83371402 0x11720f8c8630f96))))) (q (q (q (q (w 0x156c57185f50362 0x804536887703a2 0x13bc1538a6b066e 0x1c0c39a86ff1276) (w 0x113c4dd89e10ede 0x21aa213c0b90726 0x2a1c25787ed1796 0x13bc4218117084e)) (q (w 0x1bfc0c681f119d2 0xe4c01d8a551376 0x156e227804502ce 0xbac0ef84270579) (w 0x156c3e98aa3197e 0x194c0c681f119d2 0x29544dd87070dfe 0xa9c4218045089e))) (q (q (w 0x109e1c9803b02ce 0x230a27dc11709f5 0xa7414f878b177a 0x1c544f487cd135a) (w 0x11fc37f88ed1276 0x109c4328ac509e2 0x1142fb803b089e 0x1eca213c167059a)) (q (w 0x1eb424f893519d2 0x113c23c8459084e 0xeba213c50f0bee 0x1c1c37f84b5014a) (w 0x243c32a86b110ee 0x336c1d7c117066e 0xec158844f0f26 0x17dc3d683931086)))) (q (q (q (w 0xba618882e88ab7 0x109c3cf87a90ab6 0x13ec689455b82ce 0x45c65489a48bbb) (w 0x22a43e5849b0196 0x13ee23c85dd09f6 0x2fa43e480cb075d 0x11422784fb0b06)) (q (w 0xebe1c988430076 0x21ac302859f127d 0x1efc48a849b0196 0x156c22783af10c2) (w 0x1140b384270726 0x1d442e943af8076 0x16bc30987030b2e 0x1e1c458890f086e))) (q (q (w 0x9f4188839305d2 0x13ee4d6829f053a 0x126c30285831349 0x13ec4308bb9122a) (w 0x109c23c83af02ca 0xebe2ad804502ce 0x1f344d285030cfd 0x126c1748583158a)) (q (w 0x219445581a9122a 0x17dc01d8479075e 0x109c0b382cd008a 0x160c4f741678ab6) (w 0xbac0ef821f06be 0x23ac4b181fb00ba 0x194c49d82d5026a 0x1bfc18d86bb0cde)))))) (q (q (q (q (q (w 0x11fc2ce818f0e0e 0xa9c062844f1416 0x194c32143af8216 0x11fc25787070c2a) (w 0x109e062844f150e 0x1140b38503075d 0x22bc51e43af8076 0x1fb40c888550262)) (q (w 0x17ec4268cc70b06 0x12bc383866f12be 0x11f437f893b08be 0xc0c062844f0726) (w 0x156e2fd87e089f7 0x6342ad810509f5 0x113c1c9847d0dfe 0x24ec22f84af0c2a))) (q (q (w 0x314227847d0dfe 0xec1d785030726 0xebc196804502ce 0xe6a022c3af18c6) (w 0x17dc45541678232 0x117c35f8460831b 0x1ab447686f91376 0x2ad21cdc44f0d4e)) (q (w 0x1cbc485847f01f2 0x84428943af91da 0x113c49e845e8423 0x167e2fd880e89f7) (w 0x2032022ca59008a 0x12e427d45dd9616 0x42c21345e18196 0xd9c64c442789de)))) (q (q (q (w 0x140c0c88a0a8beb 0xc2c5854643820a 0xcdc2ce464f8c56 0x2e4445b46558a06) (w 0x158416786248cff 0x1bfc398876908fe 0x12bc52e82c4859f 0x304c41c830b12e6)) (q (w 0x113c27782cf1276 0x18ac2c7858d0b22 0x17ec42885f7117e 0x304c28182ce8d63) (w 0x163c2c68591089e 0x29e42a28878859f 0xc2c31581c70936 0x140c19b8a828d7f))) (q (q (w 0x20e435f87af0216 0x214435888ad059e 0x219c2fb85fb117e 0x11440085910b1a) (w 0x4d41d68b9a808b 0x1bec378866f11da 0x1bf2167c37908c2 0x26b419b87cd032e)) (q (w 0x207c461829f158a 0x213c3d684ef0ae2 0x1ac631585fb0bee 0x1ac236cc30f03f1) (w 0x1eb2358c0450ada 0x15b4370c8ab17d2 0x17dc02285690d62 0x2f2c38a89c88d63))))) (q (q (q (q (w 0x178446e87cd11da 0x207c2938837158a 0x22d4277877d1186 0x17ec2fb856908b2) (w 0x1df441146fd8c56 0x1d8e2b4881d0ade 0x143c23c8459093d 0x20d23c4c62b0c0a)) (q (w 0xe4c2778b8314aa 0x113c42681f10ade 0x2e40d841f18bf6 0x281c22e83f91826) (w 0x12bc59782010aaa 0x2f2c27084cf14d6 0x295437f87d31276 0xfbc42a89bb054e))) (q (q (w 0x149c3be856f0726 0x1bf43b1878903e2 0x1142b4844f08b2 0x1ac431585fb06da) (w 0x1ecc24d88b08363 0x3454302856f0efa 0x116435881b10dc2 0x18ac2fb80450ad2)) (q (w 0x7c65fc83f48363 0x109c41b830b0c9e 0x18ac23c84590a1e 0x17ec2fb884f0256) (w 0x1f3405f82ce87df 0x42c1f788ab05d2 0x17dc022844f109e 0xb3e29b81b10bf6)))) (q (q (q (w 0x1494315830b03e1 0xc2c5dd83f512c2 0x1142b682ce83e3 0xb0c0f7881e859f) (w 0x18ac21388370616 0xfbe2fb85fb109e 0x207c2938c87106d 0xfbc45582e90f9a)) (q (w 0x17dc22c884f116a 0x63c47c42e98bf6 0xbac18d855906be 0xea415c8c9f05aa) (w 0x31408582a71916 0xea62b7885485ab 0x116416a884d0efa 0x15a431582e90bf6))) (q (q (w 0xb5602281b1059e 0xc2c551856f1045 0xfbe315881d101a 0x18ac30281f11069) (w 0x109e2b7883c83e3 0x1df4213830b12d5 0x11e422c83ef03e2 0xb5409580450ad2)) (q (w 0x6c60d882cf05d2 0x15a43be856f10d5 0x11422c856d10c6 0x6c60d885f710ca) (w 0x231a0f8c3b91051 0x15b42b788b70efa 0x6c42b485f7117e 0x1952022c459008a))))))) (q (q (q (q (q (q (w 0x12e43ea41b1822e 0xb5649681b9059f 0x2b438a85930299 0x6c615381b085d3) (w 0x13ea1f7c5b712dd 0xba62278c4d05d2 0x109e02280b71049 0x2f2a267c81510ad)) (q (w 0x45c26744fb89b6 0x13bc16a8825140a 0x1c1a267c80b089e 0x2374065894116be) (w 0x45c3ea82eb157e 0x140c14f89ad06ca 0x2a7442b82a7104a 0x1ed40e3880b0ad2))) (q (q (w 0x77c6694555808a 0x11842058373057a 0x13ec3ea80cb150e 0x1bfc34286531276) (w 0xcdc15388dd0e0e 0x20542818857022e 0x233c2b88825117a 0x133c45981c70aaa)) (q (w 0x11440587b5089e 0x54403584008817 0x615380008803 0x1dbc000875f10ad) (w 0x1c1c4f086bb0d0a 0x2e9420080f911ba 0x178441287d505d2 0x233c459849d05aa)))) (q (q (q (w 0x102c31786310eca 0x210c227847908b2 0x233a000c0450f6a 0x109a174c8bd0ae2) (w 0x602288c50002 0x12e42ff8bbf10ad 0x22cc5a987d5089e 0x1006405882514f2)) (q (w 0x102e5e281ef019d 0x23140008401107d 0x882000c0450f6a 0x203a200c99912be) (w 0x354162442794b2 0x257c11b821a893b 0x133e17f81ef03d6 0x100227dc1b10f35))) (q (q (w 0x1c5c2894401846e 0x11446580008aab 0x1cbc4858a648003 0x5cc03c8aae8ab3) (w 0x22cc27882d480f3 0x283a16ac44f038e 0x209405b83650ade 0x1ed4465800105aa)) (q (w 0x29c44674593808a 0xec2b6856f117a 0x42c9883f104a 0x26822c9c0451196) (w 0xd8c45e88cf04f2 0x257c2b4856d0ade 0x20fc16a8825016e 0x164c181830b157e))))) (q (q (q (q (w 0x202c3da88cb0002 0x15bc67442d5808a 0x18bc31888cf1166 0x4022844f05aa) (w 0xb56085830c8003 0x2a1a186c18f1925 0x164e062810b1516 0x164c42b830d1029)) (q (w 0x406280451016 0x1eec321430d8a06 0xc2c18887d50002 0xa7c6874593808a) (w 0x20942c9830c8bc3 0x55a186c045107e 0x27ac08480ff033a 0x1d9446788b3018a))) (q (q (w 0x402288cb107e 0x55e18686310c5e 0x55c000888705a9 0x602288cb104a) (w 0x416ac5ff10ad 0x102c45e856d118a 0x116441280b70ad2 0x11446581570616)) (q (w 0x55e15085e68003 0x21b2186c5a30bcd 0x28d2000c0450002 0x26bc1a6804592ae) (w 0x6943e4440b864a 0x179e0fd8c748b27 0x26cc2d681fb0acd 0x26ec51a8623071a)))) (q (q (q (w 0x1bc435d88ed1216 0x190e19284ef0df6 0x153232ac6271545 0x2aac12a45758aea) (w 0x2a4c5cb46b18c22 0x1bf63238cd68dc3 0x184213fc27f0001 0x31823b1c5a709c2)) (q (w 0x6cc64047658b5e 0x9561f582548f13 0xc623cfc3170c29 0x95430842e385c6) (w 0xc6661c885484ab 0x109a3d1c2a71791 0xa0466b44278bf6 0x68c13189508f77))) (q (q (w 0x1efe26d879e84c7 0x27da3f0c0df1455 0x109c4124045808a 0xc941e482b89013) (w 0xbc1f943c9854e 0x8ee244823a805f 0x1ce21f9c57117fd 0x123465c47398c5a)) (q (w 0x20ae1b5887c903b 0x2ef2052c0b50149 0x68c4a840b589ee 0x20862c5882090c7) (w 0x1df2433c1031a15 0x15e4267477d8afe 0x214e2b78852899f 0x1b821fdc56f07f5)))))) (q (q (q (q (q (w 0x2bd41f046e18ad6 0x21be18a89e487c3 0x21e618a80ef0589 0x18142a18b9f0715) (w 0x184424a846f07e2 0x2f1a43ec62909a6 0xc2c19e48af8ada 0x22ac59987cc867b)) (q (w 0x22a45db87ca91bb 0x280c45848ef889e 0x163c33f48f99176 0x8a33fc0230b16) (w 0x2e6c1d6890f961e 0x1bc437b88ed0e52 0x113c1bc88a30efe 0x18c09c43ad8216))) (q (q (w 0x111c0ab477f835e 0x24d41d48c6282af 0x160c33f43a98bf6 0x318a223c44f0ad2) (w 0x17ec426467f8ada 0x212c21983609223 0xd14311436190aa 0x1c543b785d50a36)) (q (w 0x1c0c47689e10ea2 0xe9c5bc8a450b2e 0x213c1b0846106e6 0x15bc3b284ef0866) (w 0x1df42fd88551096 0x422784591222 0x126c20843458cfe 0xd1613f83a9068a)))) (q (q (q (w 0xd1401185fb10a1 0x16543d443458002 0x22c21b0c8430f36 0x236c2ca822b0c4e) (w 0xd84421856d0ae2 0x243c000827f068a 0xde445186f70e52 0x1eca115c001089e)) (q (w 0x17dc49a87ad0ade 0x1df445a4361893e 0xc6445845958bee 0x422c88db0b2a) (w 0x25d466a4319859a 0x1c1c0b38a070222 0x13bc52282a70b3a 0x189c3be8d13106a))) (q (q (w 0xc94421844f08b2 0x155c31141678002 0x278435d876f13ce 0x22c42778a450e0e) (w 0xc641c98167107a 0x8ac0008345064a 0x6c441a416784fe 0x190c5178cd28633)) (q (w 0x1a1c6514557889e 0xe6c04f837b0c76 0x77c2ab88bf18ca 0x1d0408c811113e2) (w 0x210c22782a70b3a 0xc6446d84ef064a 0xac04f4119888e 0x334c4ea83730712))))) (q (q (q (q (w 0x13e42fa402b88b2 0x101c565848113e6 0xe9c35388f111da 0xac0ef89890576) (w 0x22b441988ab054e 0x59c2b781191152 0xc9413f8447089e 0x109c1158001068a)) (q (w 0x13bc3b48b008057 0x163c41c88ad1826 0x113c01580230b22 0xae21383450002) (w 0x31bc3c982590f7d 0xa9c29e81111792 0x1e5c57b89e70902 0x1aec32988ed0f36))) (q (q (w 0x15b437d86f10352 0x4223844f1146 0x143c1a2827f1086 0x6a427d409f8c52) (w 0x2422088c6290a1e 0x1ab437c8b59095e 0xa9c32a82eb0572 0x15bc3cd87ab0f66)) (q (w 0x1ebc011809f0222 0xd14015862914c6 0x4213844704fe 0x247c2fb88dc8057) (w 0x89439e853f03be 0x12dc34b87430b7e 0xe3c1d585e90a26 0x267458089550c46)))) (q (q (q (w 0x242c1bc84ef1376 0x24ec38b86f70e52 0x419285710ada 0x228c37888ed121a) (w 0xeb41b0818d089e 0x116423c867f0ada 0x1bdc394890f0002 0x422783791146)) (q (w 0x4462fb88b4813f 0x4441c982fb11dd 0x8c488878906c2 0x27c45488b709de) (w 0x422c84790a4e 0x15b41d687ac813f 0x1ca448780010cfe 0x113c1bc88a30dee))) (q (q (w 0x2a6c3e541198002 0x46442687ab116a 0x17ec53185f717ae 0xac293809f0c52) (w 0x11640008427088e 0x27e28186708057 0x466309824d06c9 0xac2818b2710ad)) (q (w 0x12bc67c861482cf 0x68c0218ad505d6 0x215c19585031166 0x40d88167117a) (w 0x117a0c6c02b107e 0x235437f893b0942 0x113c31685ff118a 0x59c45e88570a06)))))))) (q (q (q (q (q (q (q (w 0xac41f81b10457 0xfec68c418d831a 0x6c442b818d119e 0xac41f844f0a06) (w 0xbec59987d4831b 0x936000802b031a 0x2a6418a82cf1485 0x22f40f7877912d6)) (q (w 0x13bc2278459164e 0xac12687b50366 0x22cc412818d0002 0x1ed2126c02b10ae) (w 0xac115427f8336 0x2a3c3bc422b849a 0xfec462882503de 0x634281844f08b2))) (q (q (w 0x59c45e822b119e 0x3272015ca590056 0x7bc66f814513aa 0xde408b87f4828b) (w 0x59e3168a71117a 0x19920c6c1a50265 0x514462422b9362 0x15a42b8856f117a)) (q (w 0x93633b8170828b 0x319a022c0450699 0x181c4b7431984fa 0x6b40d98792868b) (w 0x1ef46238c4486c3 0xe2605f80c306da 0xe4c38b8ccd1169 0xe6e22789450a2e)))) (q (q (q (w 0x1eaa0a5c06d0295 0x10f429742498492 0xeae2db895a874f 0x1ada1d6c1c71421) (w 0x19a401f44278ea2 0x1b1436488f111da 0x16ec3e08b3e807f 0x29646684447864a)) (q (w 0x2442240c02b0bf6 0xfec2b688550efa 0x212c42884ef0046 0x113c22c85fb18c6) (w 0x6c4250c8090002 0x98e219826289f7 0x13bc2198b871601 0x162c2c688ad118e))) (q (q (w 0x15b441a452f8046 0x236a29ec77d11b6 0xec29e883d0ade 0x202422c84fb1072) (w 0x8c66489a489f7 0x1bcc2b485830196 0x18a448a849b14c6 0x11e400084fb0a1e)) (q (w 0x120640484810056 0x13ee3d987051161 0x14f645487050f55 0x449a83a90a5d) (w 0x202423c8459093e 0x2c1c1c483328753 0xb1427d83150ae2 0x2b422785270a7a))))) (q (q (q (q (w 0x449a82b10056 0x120423c8459093e 0xcce1d482cd1012 0xe260d684b90735) (w 0x1f2c1cdc56d0075 0x13bc1c487cf0f9a 0x6a41cd88a88713 0x17dc17d8389115a)) (q (w 0x116429382b10c4e 0xd0c17d88f88353 0x422c85270352 0x3242fb88be8713) (w 0xac408883890ae2 0x120419984590a4e 0xe6c45d40c99012 0x113c0648a01118e))) (q (q (w 0x6a425083250562 0x419984590a4e 0xea064c8090902 0x22b445888a90ae2) (w 0x116429381a90192 0x440484810562 0xde441d403b8666 0x22fc45b84330726)) (q (w 0x162c2c788ad118e 0x15f42c185850046 0x4404803b0ad2 0x1eb405f87cc8077) (w 0x8c08587ae8193 0x324124856d0eb2 0x2f5c1638a7303be 0xac0568a630bf6)))) (q (q (q (w 0x17dc22c85270002 0x2024240803b0c52 0xde459587308077 0x163445f88b7115e) (w 0x17dc01d85690046 0x120422c80010a4e 0x3e404440239012 0x232c056845908f2)) (q (w 0x22cc27780c50f6a 0xa0434f403b84da 0x273c1624089850a 0x221c465803a8193) (w 0x8c01580011166 0x264447e87d48077 0x2b42278a71117a 0x22cc40480010056))) (q (q (w 0xee011803b107e 0x22cc44388cb04c5 0xac41f80cd0172 0x8c01d88cf0002) (w 0x116401d88cf028a 0x8c4658809016e 0x15b45ab88bc8003 0xee26d85ff118a)) (q (w 0x2dc01d81b110ad 0x406587d51196 0xee011802b1012 0x233c2b782d51189) (w 0x232c05b803b0362 0xee011883f1012 0x44601d8d010055 0x15b4462816705a9)))))) (q (q (q (q (q (w 0x22f446580b70002 0x44467d880914e2 0x6011803b0056 0xec0008145119d) (w 0x232c4048459016e 0x33437e40018046 0xae1338c6e8047 0x323a01dc9cf0c29)) (q (w 0x2bda05bc22705da 0x189c412411181f2 0x16cc08288fe828b 0x6a6000881682cf) (w 0x1a720d8c8ff0265 0x6c2113c65f0756 0x89a0d8c45701fe 0x4ca113c2ed05e6))) (q (q (w 0x1eec113424991c6 0x98e67f851a844f 0x20ca136c0db12fd 0xd42199c82f10fa) (w 0x197c1c4c34d0f76 0x132426b8bb48737 0xa412881f88753 0x13743ad42518436)) (q (w 0x10b42e743ab899a 0x12061958044889f 0x12862ff85f710ad 0x1f1227dc2850cbd) (w 0x1a72297c4d309b6 0xd4a29ec2ef05ee 0x113a27dc34d09f6 0x113e30e83c10b32)))) (q (q (q (w 0x14fe17882f90d39 0x1ee422a83f30dc9 0x674099455788fe 0x13ec1128cd68afb) (w 0x140c5b2439b8736 0x3e4054458f94d2 0x165622b8c6e8153 0x1d5455385e71299)) (q (w 0x179e2fb886c8b3b 0x2bdc2f345b38b66 0x42c2d9866511e2 0xcd42ca45b38942) (w 0x23b46178aa708fe 0x165608582cd06da 0xbcc15f823f06a5 0x23b4485859c857f))) (q (q (w 0x1a6a2cec4ef0216 0x444c85e789a6 0xc4467187d48beb 0x19922fac5f70bea) (w 0x15f22fac5f5184a 0x15f62fa88b30216 0x12c45e8b370b29 0x167455387550af2)) (q (w 0x199c332898111da 0x154c45984ef0afa 0x17dc2fa82a70216 0x20fa250c4a10b66) (w 0x17dc41284a10bee 0x74e18881d28943 0x15f617982850791 0x120a250c4a10f69))))) (q (q (q (q (w 0x17dc25045b38096 0x17d60df8bc28943 0xf54008801506dd 0x22621c2c3850706) (w 0xdac23e461d8002 0xe54472436986d2 0x163a321c10900be 0x1aec3b886b913c2)) (q (w 0x1956436810b15ee 0x20fa33bc10b186d 0x1a6a32ac2d50caa 0x1a5e26f867f8622) (w 0x240c35d87711869 0xcdc277810b193e 0x444c86971166 0x2f416a86550faa))) (q (q (w 0x16cc2ca44a18942 0x1656476810b154e 0x12862fb84a1107d 0x269a2d9c7711839) (w 0xc9457b8baf138e 0x57c00a465589de 0x13e422a847e82bf 0x146c2758afa89f3)) (q (w 0x12843da469798b6 0x1a7608b86548943 0x163a250c5f70941 0x2afc30a458f81f2) (w 0x1bf61538bd28de7 0xbd437e87070b65 0x1bf60388b5c8b67 0x38c42b85b30fa9)))) (q (q (q (w 0x125c2ff89ab015a 0x23404a45b38942 0x185417587ea811b 0x21b442b8631066e) (w 0x16cc4d584d3015a 0x20fc25084970bfe 0xdbc53a45b39166 0x44005801507aa)) (q (w 0x14cc0ea80970882 0x1bfe316849709a6 0x16ca382c69f0e91 0x444c85b38bee) (w 0x9cc55f47418bee 0x18123a1c36306ca 0x133423741f783ee 0x199c4c089128e93))) (q (q (w 0x59e05e8ce302ce 0x1d6609986a91739 0x42c0d380bd130d 0x23b46614765854e) (w 0x4cc33386651302 0x1e4e08280bd0f13 0x8dc2ef85a104a1 0x32cc35c42378af6)) (q (w 0x241a3d7c117193e 0x1ee619b811713fa 0xd023ddc8f116c1 0x25a2118c22d0462) (w 0x1ee2050c2af0142 0x203c27b881f0726 0x1eba157c5fb0bee 0x1b643094341866e))))))) (q (q (q (q (q (q (w 0x1b66128821b0052 0x16843f684670a95 0x152e24c893488cf 0x193a0fbc49903ed) (w 0x119a2a2c30b0a8a 0xee42a2864f0afe 0x15160e386fe8773 0x320a327c10b0eb1)) (q (w 0x1ee237fc4cd09ba 0xab406347af8a06 0x1d240a18474818f 0x236033808c8287) (w 0x125c0eb47b987a2 0x1f0605380f283af 0x35c148808d06dd 0x11c45cf8abf005e))) (q (q (w 0x1d2430a85a903a6 0x14cc1f4844d0eb6 0x134c24b81c703ae 0x1264302408d9016) (w 0x95626982548b53 0x18523a4c38514e9 0x15bc40f47cb89a6 0x71c54e47cf9046)) (q (w 0x1d842f98bf48fd7 0x161414f86d88ec3 0x1fd61498abe8db3 0x20263e681a70f59) (w 0x203e21584bb0a39 0x45c4818767134d 0xc6c4ed4767866e 0xeba41cc35d0a2e)))) (q (q (q (w 0xfea1d7ca7b0bd6 0xc721fdc8530bd6 0xc761a9834d050a 0x188a41dcc710985) (w 0x9dc55f48538672 0x70c04d836506c6 0x155a454c29d00e6 0x1c2c3a24557871e)) (q (w 0x2400781db03ba 0x1634386470b8026 0x14f418e458b8b16 0x1c360858ba8863b) (w 0x11ee2f7847b0abd 0x14e21d7c90b075d 0x12843d648ad804a 0x29a42818b50916b))) (q (q (w 0x1f7245bc90b11da 0x140c3b347dd99de 0x236e28183fa8ecf 0x1cf246ecad717e9) (w 0xf7657c83b307ba 0x2f5239ec0f10e1d 0x2b7418e48e388ae 0x1ec218ec1a5031a)) (q (w 0x1cbc47683931022 0x20462698b568f63 0x25f2477c2850ba1 0x2da47cc90b0a06) (w 0x155c24140b78552 0x2b7452386468aaf 0x8e411a803a91fb 0xc0c03984008473))))) (q (q (q (q (w 0x14cc34d83e9089a 0x2094157880c8803 0x18bc43648ff9036 0xfec43549078c4e) (w 0x208a484c4ef10ca 0x206c40f8a5307f6 0x7644ce482388f2 0x1ec438a41d988aa)) (q (w 0x271428d805f00c2 0x191435044558726 0x21f441247b18512 0x243e43e87b4921b) (w 0x1e6247fc90d11fd 0x7de47f882503ee 0x206c2cf810b1979 0x7dc41283b90726))) (q (q (w 0x2c7c16941f791fe 0x208a1dcc5f308f6 0x207c411814503ee 0x24845d78b64828b) (w 0x5120fbc4ef0216 0x14f41a64145921a 0x20942fb814488f7 0x167e17a8042828b)) (q (w 0x1e66304832f0c41 0xf7240fc37712dd 0x188c43b8a8d06ee 0x15b41c9879911be) (w 0xf3c39186d707f6 0xddc1be8cac9047 0x1ccc45785b907ba 0x1c8c15588230ed6)))) (q (q (q (w 0xfec1e786a70dae 0x13bc192865503b2 0x15b429a8393054e 0x231c219858a83b3) (w 0xf7607881f48557 0xde45ca898b15f1 0x21442fd88ca8b17 0x1b5e1bc8b0e8cab)) (q (w 0x1d3a411c6cf182d 0x5dc0b0474f84e6 0xdc2055c0ab05ca 0x2ac0b08487001a) (w 0x3082006c61505ca 0x2ae264852d181a 0x3084006c5fd0019 0x14b41e6800c82c3))) (q (q (w 0x360558c210992 0x132430885db0c09 0x173c41187568157 0x217c44f856f0b5e) (w 0x113445281c90bee 0x184417585970156 0x3445387a70c2a 0x108429683c7079a)) (q (w 0x2ae00084c90a52 0x5de45389151031 0x215c15386af15ed 0x11340b081768bb7) (w 0x405581bb038a 0x14a429683c7079a 0xb940ba40ab8992 0x58626489ab095a)))))) (q (q (q (q (q (w 0x19443b788df0909 0xe4c0c386810d06 0x55419b8503022e 0x17dc25688471122) (w 0x58444588990bf6 0x14b40c7800d0c2a 0x20c2006c0ab0992 0x229a055c82f0002)) (q (w 0x5d630081618bf6 0x5de3ea887d0f89 0xb963da887d0f49 0xb943c98333107d) (w 0x185417581770a06 0x18c426489730a1e 0x5d400081c7031e 0x5de00086e682eb))) (q (q (w 0xb963f988151031 0xcce40588151049 0xcca242c815102d 0x5d4199c6310bf6) (w 0x22642a2808c82eb 0xb92046c6310f6a 0x18040ba81c10002 0x1fbc24242e58c62)) (q (w 0x5d40e081d305ca 0xcec1af41758c62 0x7ce57e830b03e6 0xe4c4628c230b65) (w 0x134c0c7806311ca 0x1ed408281c90f22 0xccc43e850f0a06 0xcce2fd889885cb)))) (q (q (q (w 0x180445342e585ca 0x12b643e82e5090b 0x2be22d9c87d114d 0x17e444c46518e4a) (w 0xb94256888b0d03 0x12b61bc8af885cb 0x582357c5f90f69 0x58630082e50002)) (q (w 0x3da172c0011031 0xb9440b4793802a 0x1fcc00087ee9047 0x2ae4091850c905f) (w 0x14cc2268795157e 0x5d4318852d03aa 0x58440187eb038e 0x2c4c0008bb482eb))) (q (q (w 0x1fae00088a68a1b 0x20540ba8491102e 0x5840e385fb0c62 0x1d763ae882e82eb) (w 0x1164046417582ea 0x5842fd812b02ea 0x1d7440a82e4811b 0x71c318808d09a6)) (q (w 0x7cc1d6417582c2 0x234269875d102a 0x7ce0b081c70c62 0x20540d481751115) (w 0x234269875d0c62 0x1d20bac161038e 0x7cc0ba84910246 0x136c3ae88151006))))) (q (q (q (q (w 0x5840e3808d09a6 0x17e441240758c62 0xf541b78c52811b 0x29fc5da8011002a) (w 0x14245ec41618886 0x110c013808282eb 0x2afc454874310e2 0x1c2c4d68153061e)) (q (w 0xa74039836506c6 0x6a60e386310122 0x4f41b88ab10029 0x33cc11b8bdb01ee) (w 0x8b419e84910a8a 0x9e44d6874f046a 0x234318828b06c6 0x13243c940f7838e))) (q (q (w 0x3dc2268c8909a6 0x12440d481c7067a 0x18c4046828b135a 0x32241f5861081ef) (w 0x3de31880f709ae 0x1acc06589811739 0x26ac15382d30dce 0x47437780170e3e)) (q (w 0x3dc0a68b7301f2 0x26b419e849100ea 0xd8c18d836505d6 0x71c04686310516) (w 0x3dc013856281ef 0x71c318828b0e9e 0x32013c08d0922 0x202c55f400d8a0e)))) (q (q (q (w 0x18c42fc84910f2a 0x17e4013875b038e 0x9e2488631001a 0x14fc32384530149) (w 0x174c3ab867d00f2 0x7fc10086130b2e 0x3e42fe88c50b5e 0x64c46788cb090e)) (q (w 0x165c2d785d2814b 0x3de6698613118a 0x29407b842705b1 0x1e443ea88cf054e) (w 0x3e41b6889910ae 0x153c2b4831b090e 0xcf42fc8075107e 0x136c25783f90352))) (q (q (w 0x10840ea84d31936 0x4641b2827d06be 0x103c48e83c3011a 0x9c28481c70a62) (w 0xc405686310922 0x2afc1e580190ac6 0x121c08e8121011a 0x71c3188531081e)) (q (w 0x29624880270a12 0xc4145874f0431 0xf2c05280710ac6 0x121c090811d1016) (w 0x9c2848531081e 0x17e424881c7011a 0x1409240278c62 0x13cc2da8622811b))))))))) (q (q (q (q (q (q (q (q (w 0x4e400f8464814b 0x24ec390866f0186 0x15bc27140f78e2e 0x4dc00d8132827b) (w 0x19a456686490353 0x7ce36286c911e2 0x4cc09c803d15dd 0x7c41542359696)) (q (w 0x4e4232845f007a 0x3bc5c442378266 0x9e6000884681df 0x10bc56342e59092) (w 0xf5627783fa875b 0x27121f5c915102d 0x7ec3bb4427886a 0x14c62478d0889c7))) (q (q (w 0xf9e1e183e70b8d 0x2604476891317e9 0x2f40c686670cca 0x257c17f85868a8b) (w 0xbfe10c821f053e 0x158e43e85f9105d 0x86c49480730549 0x7740ed800f045e)) (q (w 0x84637422f8466 0x24540ec87f68043 0xa9640087e90fb2 0x1f8a2e3c5fb0ddd) (w 0x76c00782c70002 0x156a2e9c5f90fe6 0x17e43f986e9054a 0x2400785d30e3e)))) (q (q (q (w 0x17dc3ff42a58026 0xa9640582a50e17 0xa943fd857f17ed 0x1b8a152c80b03b6) (w 0x158c2c187f703b2 0x1fcc2a98801045e 0x1ba42ad82cd0bf2 0x202c2e9871f0fd2)) (q (w 0xa940098009001e 0x4c004800f0d86 0x766405870b0f2e 0xeca117c5a10ae9) (w 0xe2a152cb430722 0x16842a8455b97c2 0x2e4658455183b6 0x8041cb85648aeb))) (q (q (w 0x174e0d58b4c8acb 0x7621b8c40f06e1 0x16142f046c38fba 0x1bac2a582ae8e3f) (w 0x1fcc00083d50dce 0x3c00480130bf2 0xabe40586c30f2e 0xabc2b1c5630fed)) (q (w 0x3c00480131112 0x1b0e4bc8c78855f 0x3c00980091111 0x1c2e1ea870b0ebb) (w 0x2438585f90dd9 0x1c2e3ae800f0026 0x202a3aec3d50e11 0x2400986ef0bf6))))) (q (q (q (q (w 0x17e44054777801e 0x2c423cac6ed0f27 0x1c2c2b14797865e 0x1c2e4788b388ac7) (w 0x131c29647d98d4e 0x135407744c78a0e 0x1f8e4cd853881df 0x4c00485631111)) (q (w 0x17e44444563801e 0xb4c02f80c68fd3 0x1ad409b81a9159a 0x30c32340c78cd2) (w 0x1b441ce40b38166 0x122e24584728187 0x1d7235ac4d508dd 0xf2c3f48b130bee))) (q (q (w 0x1b462b183d1078a 0xf2c3f480011625 0x1d762b183d1078a 0xf443688a771905) (w 0x158c1e283cb06de 0x1b46444875d0dce 0x1b9e2f585e912ed 0x1d7606a80e50dd9)) (q (w 0x19e03680670dd9 0x1fde03580710dd9 0xc9a3fdc0b10c7d 0x11ca135c53504d6) (w 0x1172193cbe116d6 0x200649d8725195e 0x156e24c855b162d 0x13b62768423149d)))) (q (q (q (w 0x17c100822b026d 0x106420e84869007 0x10762688d048833 0x1f8a268c63317e1) (w 0x1f4423082eb0bde 0xcc23e8c93b0e4a 0x12640a64331884a 0x69405e89f68fc7)) (q (w 0x13dc5a34815854e 0x20be43e80aa902f 0x2061e384d90101 0x1e6a26cc9430ba1) (w 0xf5441e854b03ee 0x11e405585f7106e 0x138c36c480d901a 0x1e6c0858467106a))) (q (q (w 0x20f449a854b0b0a 0x13bc2fb883707aa 0x20a431584790156 0x5142fd8827101a) (w 0x205a055c4790156 0x1172271c4330366 0x2c442f5896f06ea 0x1c5449d890b11f6)) (q (w 0x147414282810e2e 0x13cc564856f16e2 0x1b6621985af168e 0x20c2186c4450619) (w 0x2c92055c0ab0bf2 0x1ccc4eb44458d12 0x6f4151479b8d76 0x1c945d388a28547)))))) (q (q (q (q (q (w 0x17e4417480d9276 0x14ca055c0ab1066 0xe5c1db4817837e 0x1dc43cd876a872f) (w 0x18d4570479b8c3e 0xa4c55f8aa2904f 0x18402f86408527 0x20be27b85129053)) (q (w 0x16bc397890b1379 0xa4e31782929063 0x1a3a419c4f71765 0xf0c51b404b8096) (w 0x20d61ba8a388d1f 0xecc1dd80410739 0x13cc2118512873b 0x94e1298082907b))) (q (q (w 0x1bca43bc337168d 0x39c56046f38c5e 0x1946328874c9153 0x2f9247fcb3d16a9) (w 0x2a24372490d89ee 0x246659286969223 0x2d22490c1bf0a55 0x30a423849298846)) (q (w 0x15ac32885d0925b 0x15c461546518b5e 0x1c06f8080927b 0x15e40f540818376) (w 0x19c454087fc83d7 0x1fee06087fa927f 0x250e3d380bd0f8d 0x120c23e85ef01a1)))) (q (q (q (w 0x1902068c72f11da 0x26da23ec0fb0202 0xefc25f49458bde 0x8bc40343bf898a) (w 0x1baa0edc1db0ac6 0x158c40344bf8da2 0x15e42bb8824898b 0x36407584be8ac7)) (q (w 0x1e9400087a681b3 0x15de0cf878681d7 0xf2a2bcc7eb1131 0x1cf2368c0d701ce) (w 0x7240ba46eb81ba 0x2cc22988a28e7b 0x184343868b0c76 0x154426240b380be))) (q (q (w 0xea626983a88aa3 0x131231dc4d30dfd 0x3a437545e18bc2 0x1afe67786be8d0f) (w 0x1f820edc1db099d 0x13340a144cf836e 0x17d626d85f48287 0x1ad2375c6290f95)) (q (w 0x7743a146b5892a 0x19fe26d867e8dff 0x1c120b0c43d02c1 0x18bc5ac47058b1a) (w 0xf9e1f883e68e87 0x13b21f8c0e90ab5 0xde4400438f871e 0xf6e1ed8c7289db))))) (q (q (q (q (w 0x28822adc1071005 0x64c03c436786ce 0x64e1b4855680f3 0x1f421b4c571089d) (w 0x2c25f444f818a 0x1e1e27b88768aaf 0x1f4644e8001111d 0x4e409b81070d25)) (q (w 0x1fae21589a28fc3 0x17c32486931171 0x14ea3f0c7e100c2 0x442f423f847e) (w 0xb74169480190ba 0x18b45c542dd85be 0xc946368b0485bf 0x110c6654803834a))) (q (q (w 0x123c26581750a66 0x21f44484807837e 0x18a4403889f0002 0x1424295480789b6) (w 0x201c462443d887a 0x67c0568480900f 0x18545ef886505d6 0x136c29684e503a6)) (q (w 0x20dc24a88070f16 0x2244462862915d2 0x1baa240c89f0002 0x23142408bdf02f6) (w 0x17e444f80011122 0x19ac5544481918a 0x20ac41483968cd7 0x114422982a50dca)))) (q (q (q (w 0xc941dc85f0854b 0xee60e28cdc872f 0x6be0d7828713a5 0x324a229c55d1299) (w 0x1d3c180455d818a 0x24aa180c22106ca 0x114419845f189da 0xfe085803e8663)) (q (w 0x23c44768a4b05a5 0x68c27b8b7e8e9f 0x304452f478b8656 0x1f841e0480789e2) (w 0x2cc2f781e4906f 0x2ce09c88a300c2 0x4e409b81010d25 0x2b4c1e086e51052))) (q (q (w 0x21de211851a8bdf 0x2b443f589290bdd 0x52e06f814a8bdf 0x120a45cc1b51699) (w 0x6742f74929820a 0x95e12b8aac8bdf 0x33d2495c10718bd 0x24824a8c96f17d6)) (q (w 0x2ac41f44d589aa 0x106e20d88948157 0x21c404d83ed0105 0xa6a041c22d0522) (w 0xa7c185829310ea 0x229c5a289348523 0x18bc14883651032 0x2aa149c7f30616))))))) (q (q (q (q (q (q (w 0x135c589429b8616 0x122426343ed8992 0xab419782e0898f 0x11ac16542ad8c12) (w 0xb86316899e8597 0x2ebc277890517c5 0x2524422432f8366 0x2e045f5446b8366)) (q (w 0x2a5c53d483f91be 0x8ec06b84be908b 0x444b48759356 0xc2c1488364912b) (w 0x3b406d84be8617 0x3b65448b2481b7 0x2dfa109c2730425 0x9ce2778b630bd6))) (q (q (w 0x79211acb1d0469 0x2a8405541e58d16 0x1f1c00087c48d17 0x227c00088908f8b) (w 0x18a4247800c9243 0x257e4fd8482891f 0x14ca4b0cb230735 0x136c30c49758886)) (q (w 0x208e2fc88228c33 0x26fa4bbc14516f5 0x1552498c4f71262 0xe7c2b3455589da) (w 0x136c40b45c18b82 0x128615884a0902f 0x25e6105828b0435 0xc824bfc10b0319)))) (q (q (q (w 0x2f8a190c4330f76 0x2fa444d47bb8646 0x15c465549878f4e 0x12e417d87c49313) (w 0x13dc2aa498f88b2 0x1d2c4858b048aab 0x26465fd85cf0bd2 0xadc15d81130045)) (q (w 0xdb435d865315ee 0x232011c2a7059a 0x9542994007800e 0x1fa4286408d89a6) (w 0x44e0058011002a 0x24c2162c2c50155 0x13840be450d8346 0x138627a8ae282fb))) (q (q (w 0x173227ac4df0f8d 0xc9413945cd9202 0x155e00885569263 0x24c608581b31261) (w 0x25d22abc0150aad 0x5d42ab4975837e 0x5d60df89750996 0x2d1a265c4d913a5)) (q (w 0x108c5a344d98b6a 0x264e0818c5892eb 0x2e6243cc8790155 0x145a273c4e70966) (w 0x1c5c41486d7164a 0x3f421583b10e52 0x272c4ca86f71276 0xb341b68b951742))))) (q (q (q (q (w 0x5ac099499986f2 0x251c28b416b8cca 0x69c25c8234928f 0x205617a8814846b) (w 0x18452686a9166d 0x25164a2894a8d53 0x108c4a5c5bd168d 0x266e59286e50d32)) (q (w 0x15c415588e10dad 0x12dc544899b118e 0xb341b689990d52 0xbcc1768ac911ea) (w 0x6cc062832513ee 0x78c4a246a9854e 0x23d617689f68daf 0x251626684dd0aad))) (q (q (w 0xcdc4ccc9011065 0x14ca4cdc10309ee 0x72439e81610752 0x7265f7877082c3) (w 0x25e24cfc40313cd 0x8b4105828b1a22 0x25e60c78a18845b 0x2ada097c12f15d5)) (q (w 0x37416349a1850e 0xa9c19289f69347 0x166c0f086e0934b 0x1c044f349a7850a) (w 0xc2618480aa8e03 0x208a4d8cafd0155 0x2a34312482392ee 0xe161c2846e8c4b)))) (q (q (q (w 0x28fa4bbc6bb13b1 0x259e0ff8967163e 0x26de1c081e3136d 0x16bc0e4c1c90cc5) (w 0x1e1e2d787869377 0xd7a4deca1f0155 0x14ea1afc3630fea 0x342096c59b025a)) (q (w 0x2aa068c68d0726 0x110417040ef81de 0x38607080aa85c3 0x20d21b1c3cf1369) (w 0x1d3c362453b9276 0x16dc57685d68e9f 0x7a60f480aa8baf 0x2aa161c2c30155))) (q (q (w 0x3a405542c7858e 0xb2616480aa81d3 0x2aa079c2b101e5 0x37405540d581aa) (w 0x39607280aa81bb 0x2aa078c0f10155 0xc1405541ed83da 0x7be0f780aa860b)) (q (w 0x2aa0fcc2b103f1 0xc5405542c18582 0xc4e18980aa862b 0x2aa3fac91b0155) (w 0x16ac055483592f6 0x246e4e780aa8b57 0x2aa0fac1f50155 0xfd405545018a02)))))) (q (q (q (q (q (w 0x25ee53380aa87eb 0x2aa4dacac30155 0x9d405549bf9636 0x25ce4b980aa84eb) (w 0x2aa4e3cbc10155 0x310405549c99896 0x1de63bc80aa939f 0x2aa409c8130155)) (q (w 0x21ec05549d59652 0x275e60d80aa90f7 0x2aa330c6610155 0x315c05549db95d2) (w 0x27ae1588bda93cb 0x2aa17dc2fb0155 0x25ac05548cd919a 0xcf619e80aa92d7))) (q (q (w 0x2aa4f7cbbb0155 0x247c055424f849e 0x149e29380aa923f 0x2aa35fc6bf0155) (w 0x21bc05541db83b6 0x27c661d80aa90df 0xb8a01dc03b0155 0x32405542e38562)) (q (w 0x1d0615887408193 0x22d2128c2b104a1 0x8e405548b58562 0xbfe17f80aa8473) (w 0x2aa3e0c2b10f81 0x25c405543f187e2 0x1a1e34380aa92e3 0x2aa06cc0d90155)))) (q (q (q (w 0xc2c05543dd87ba 0xa4e14980aa8617 0x2aa3aec75d0155 0xa4405542cb8596) (w 0x127624e80aa8523 0x2aa4c4c9890155 0xac4116498f931e 0x2ae4d180aa845b)) (q (w 0xac644c85f71121 0x229a448c7671115 0x27ac5b942b38566 0xde06f80369347) (w 0x12bc256898b1101 0x262e30986150b2e 0x23ca4f9cc871115 0x250c08183370322))) (q (q (w 0xc024fbc12b0f8e 0x4d609a897900ba 0x4d406281d31115 0x40c57586b90cda) (w 0x27dc40c8585053e 0x4d63f988a50c6a 0x19fc3e3887d13e5 0x17dc4dd889e8603)) (q (w 0xc0444d4135826a 0x9443084135826a 0x2586367896092f3 0x173c5fd875706ee) (w 0xbb423549bb8866 0x26ec2cc88211076 0x10cc5a384f309d2 0x26ee19288150366))))) (q (q (q (q (w 0x1da456687971681 0x226c26d844f0d66 0x3143548379136e 0x14d415388731142) (w 0x20543e3870103fe 0x10dc029444f864a 0x14a43c284e5050e 0x226c24a8255102e)) (q (w 0x113c44589bb09be 0x1c0440a81ff0f8e 0x228429b8535134e 0x16bc2b785c910e6) (w 0x2e1c4be4255864a 0x14b429984e50842 0x16c44ef444f8b5e 0x1a9c356872f0df2))) (q (q (w 0x181c30a82eb11d6 0x1aa606285e90bd6 0x119423083310775 0x2dc1b38b41003a) (w 0x24ec4e08acd12c6 0x1dac10086bb0ca6 0x23ec3cd87710ed2 0x136c3cf82590d52)) (q (w 0x31440a857d0f8e 0x228412a85b31116 0x15bc15388730fe6 0x226c42f83250b5e) (w 0x7644d88a70c52 0xd3428e844b0ff1 0x68c5a384f3168e 0x1d2c63c85cf0502)))) (q (q (q (w 0x21cc45086c50e2a 0xbb44fa40b78866 0xaea12ac8a10806 0x16bc331889b10b2) (w 0x11c10c81df04aa 0x279c57b81fb01f2 0x242c47882a7064a 0x1d444d404780e6)) (q (w 0xcc633f87c684ab 0x261c24a81350a4d 0x17ec2c18d171092 0xe121b3c50f113a) (w 0x39c52843858912 0x2be05781b08807 0x6c648588ed0b1d 0x8fa1f5c3eb1131))) (q (q (w 0x9442ef423f8486 0x90e5c281fb0b5a 0x314a128c11713c5 0xb7e16f823b17fa) (w 0x1fc2230c1c50cc1 0x19a2c7c4f7066e 0x19e0a6815101a6 0x1216000848510ad)) (q (w 0x177e1118ccf0435 0x198648e8a2d0a65 0x2b6a354c62f06bd 0x1aec1a68af705ba) (w 0x200a16ec3250d9e 0x1da61928be30bda 0x2eac33284f71449 0xbd427a47f9815a)))))))) (q (q (q (q (q (q (q (w 0x954559875289eb 0x126c287885f132e 0x153e2c1854e8ea7 0x16bc1e483190e01) (w 0x153c44e85fb1092 0xcc3ae87c705ea 0x1405680df0062 0x2454452856f0ea6)) (q (w 0x2aca019c5f7113e 0x126c019814f0bf6 0xbd430c87c68067 0xcc40c431985d6) (w 0x2b41dc403394b6 0xa1c32987850572 0x15b425686510e5a 0x20ac23143c986f2))) (q (q (w 0x32c35689b70df2 0xfb43e383f90f46 0x166430884af09b6 0x153e15388a10b2e) (w 0xd1c32980470f09 0x1cb4391827d050e 0x153c25686510792 0x1c044d3820103fe)) (q (w 0x18a444583790b5e 0x17ec42482a710fa 0x206448a856d114a 0x227c44e85350936) (w 0xd12023c8a70bee 0x10b448588fb1622 0x1c8c1408285084a 0xde4256865117f6)))) (q (q (q (w 0xa062d7856d0a6a 0x2454175862907e9 0x24f44708c42868b 0xee4163878503be) (w 0x16bc2b685350936 0x245445285f7113e 0x29f40ca824c868f 0xfe41a380ad11a6)) (q (w 0x246c25783ed04b2 0xbec1fa86110f8e 0x165c2cc859b0c52 0x21cc3f988a10502) (w 0x229444e85f7113e 0x9361928345122a 0x2064126887d1115 0xd162fd8848849b))) (q (q (w 0x11e4538047049a 0xaf41f981e31055 0x1aac393856508c6 0x19d433c872f0dea) (w 0x12bc1f683f900f2 0xbac55f82590d62 0x1cc10b878506ca 0xde437680cb194e)) (q (w 0x19fc44589a30662 0x245445285af10fa 0x228435f82a71032 0x17dc44f88730fe6) (w 0x265c44e80330936 0x15a412a88490c6e 0x143c023885f130e 0x2872019c8a70256))))) (q (q (q (q (w 0x16bc35b879b0e6a 0x2012023c32513ce 0x126c01988190b06 0x10c44d4033914e) (w 0x1aec4f342178066 0x12b44bc872d03f6 0x1f1c183859719c2 0x12bc25c86150c22)) (q (w 0x15b42c286270fe6 0x9362fb889f113a 0x184c2cb86e70f15 0x189c126821705d6) (w 0x227c2b680331136 0x11643be889d0bee 0x2b41634217914e 0x24ec276846503be))) (q (q (w 0x12e40d68a610e2e 0xde410b82fb0f8e 0x227c3be889d0ada 0x229c019889b0bee) (w 0xc9436c421788b2 0x227c43988a1035a 0x155444e424d8bee 0x1f1c48f81df03de)) (q (w 0x227c219856f049a 0x85c45288a70bee 0x226c4c780331136 0x282405b424d8066) (w 0xcc44d83250b5e 0x229c2fb889f0ade 0x217c1268217114a 0xa1c0da86c2816f)))) (q (q (q (w 0x6dc07c8066836b 0x1dc417987c705ba 0x68c5b780430b3e 0x11c0ff81b50f0a) (w 0xc94019889b1142 0x152c452856f0b5e 0x11e45385f7113e 0x2acc59681ef1631)) (q (w 0x1fdc0a7828d0252 0x54c0e780e913ca 0x3a44f280c90fee 0xcc3f9804710f2) (w 0x1a5444582cd10be 0x11e453812b016e 0x177a033c8a7068a 0x2f2c3e340b79282))) (q (q (w 0x198a064c4af0972 0x1842094c513124a 0x1f1c2cb8197105a 0x1d4438e89ad0b9e) (w 0x14c3b6876f04fa 0x15bc2d7843312fa 0x226c27b85f7113e 0x19c31583370066)) (q (w 0x6d645385fb1092 0x1bfc05b802903f1 0xa7c2c2877d0462 0x2294149854b06be) (w 0x17dc3f9862b036a 0xa645385fb00ce 0x3240ef856d0be1 0x1a540a38223113a)))))) (q (q (q (q (q (w 0xa7c2c2877d086a 0x6d445289350a96 0x70c3c284f70c56 0x4ac0338029031e) (w 0x226c45385f7113e 0x217a014c8190066 0x40c424406789ea 0x114c2ca40b7820a)) (q (w 0x13bc08586db0eaa 0x215a064c90b11da 0x7ec11541478ece 0x242c4a641b58266) (w 0x13bc2d7821791da 0x93641188248457 0x4da12ac0410c91 0x10cc5a3429388fa))) (q (q (w 0xd2a183c1b305bb 0x92e14285d10496 0x2692198c0c50efd 0x7f44ec434785ea) (w 0x2eb4468435f866a 0x11941ec82368773 0xf262d78662846f 0x192184c3090591)) (q (w 0x1b9432c83fd1172 0x10405c85750c7e 0x2b3c44284b70766 0x6b450d43d98866) (w 0x135c4c143ed8972 0xff6000803287e7 0x1d62212c23106b9 0xb3405b818f05d6)))) (q (q (q (w 0xa2e145824c885b 0x754284842d0c29 0x9ea216c63109a6 0xd541ab8abf036a) (w 0xa9c16680b70bce 0x121a0dac4c5031e 0x103c0da823b0f82 0x14a421d84150826)) (q (w 0x7540e081d7085a 0x6d6056863109a6 0x11c20e0c0bd0fa9 0x23ca0dac4d3036a) (w 0x1d9c453427b866e 0x6d424a848906ab 0xd5e5be88a6836b 0x134c0eb81b5121d))) (q (q (w 0x1abc07541b58c62 0x1a7c1b441d7836a 0x1db412c812d0f2e 0x1cd455f87250e96) (w 0x14d408c87310e5e 0xb341b68537115e 0x4662d783f90786 0x223c1e1cd170499)) (q (w 0xfac2b488970232 0xac44498be90936 0xff401485790fde 0x18c40eb8027038e) (w 0x136c1d34119836a 0x6440cc87d50f22 0x22642848a23031e 0x4640da86310af2))))) (q (q (q (q (w 0x42fc830083af 0x1f141a08118874f 0xe9c2fc867f1116 0x46608c81d7036a) (w 0x332a0dac22d0de5 0x6d20ebc75b0bee 0x132424788c51016 0x1ce408c856d03ae)) (q (w 0x22f20dac569053e 0x6d4126422d8bf2 0x28b430841b5845a 0x18c40da85f90b42) (w 0x17f446241b58232 0x233c1f5c56f045b 0x225a0dac5f9036a 0x1f440758571074e))) (q (q (w 0x15a41748be910fa 0xd043e243a7836a 0xd9c24a867f01d6 0x17dc5f487cf1a2e) (w 0x14dc0da85690c62 0x125c2004367874e 0x231425081eb038e 0x233c41288a70ade)) (q (w 0xe9c1b38579145a 0x6d42b481190c62 0xd9e516874283d7 0xd9e1b388110ef9) (w 0x3ac3e2834113ed 0x2fa443e83418cfe 0x12821d3c1b50ad2 0x15b404b88c5092e)))) (q (q (q (w 0x15e445388bd0eb6 0x18c414f8739074e 0x6d40f583670ad2 0x1e9a0dac24d0232) (w 0xce45380330602 0x7040c885030491 0xca0e0c67f0faa 0x141c3ad40338ece)) (q (w 0x1e443ed85f503d7 0x288c0c881990faa 0x9c3da88990232 0x168c30841998066) (w 0x664244800d0eb6 0xcc08c8631145a 0xc06298824c8333 0x702019c0330332))) (q (q (w 0x1ed4462810b0726 0x66643e85b30942 0x2b43da8923025d 0x2344d5818f10fa) (w 0x1224006874902c2 0x46431884590332 0x288c44c412f8066 0x6445e587d482c3)) (q (w 0x4643188a2d02c2 0x58635785f9025e 0x4be0b0812f0681 0x9c1fe83a90d35) (w 0x2fb20b0c119025e 0x169c226844f0532 0x14cc44b84c50d62 0x18442cb81c70936))))))) (q (q (q (q (q (w 0x18c401383fd0752 0x6d408c82b10af2 0x4bc01383fd0066 0x1ee20c8c1610606) (w 0x155c14c89ab01ae 0x100c1f4844d04a6 0x64424b808d0a66 0x5841818311157e)) (q (w 0x9c0e383fd0752 0x46401984c5025e 0x3a444840338c62 0xcc01383fd136a) (w 0x4be34088908233 0x25ca0b0c33d0499 0xcc318812f09a6 0x40c174866a825f))) (q (q (w 0x1e444918cfb06f2 0x64645e87b5119e 0x666318803312e5 0x664019851f02c1) (w 0x540928c8c82c3 0x2a8c2ee41258022 0x162c3d641b58536 0x17942b48ad90f56)) (q (w 0x6d44a7829f0636 0x106455186130b2e 0x17f44da80ad014e 0x12bc09780330536) (w 0x49448e818f0876 0x340cc84d702c2 0x29e31882cd0232 0xa6c05380f50589)))) (q (q (q (w 0x136c09784590066 0xb22053c1190332 0x84c17f40f583da 0x16244a781ed0d16) (w 0xa442f285e30b42 0x1c2438419073e 0x10ec0538009000a 0xa6c1668161024a)) (q (w 0x3401985f90232 0x1e0cc84d70c62 0xcf40c7896b0321 0x1c2ab873d049a) (w 0x340cc84db09ae 0xcc2fc829b0c62 0x25ca003c119025e 0xcc318833d0a4a))) (q (q (w 0x932003c24d000e 0x116401985790a4e 0x262a053c007025e 0x29c3e881258ada) (w 0x17dc44f867f0f8a 0x400380eb0af2 0xa6c08c812f08b2 0x20d2003c6310066)) (q (w 0x222c09287c709b6 0x17dc490876710fa 0x24541fa403390fa 0x21f43e8803301d6) (w 0xaa019c7cb0af2 0xb5c56583690352 0x101c47c86690ea2 0xfc0f988f11216))))) (w 0xdb436286c90d96 0xae192810b059a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,207993875794555023565875363844),(3,15101075511),(5,119860593524869),(6,1153045214363582679),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,4340911058312497922535578310975513),(16,252559716987517332969924739078),(17,8782545827361573785455010276212754),(19,123709488111769),(20,14362550358),(21,6510933289261325555968662724411417),(23,108313439338637),(25,633894217187831441466300227636),(27,59243416400322270162124933),(29,1153042462564171828),(31,11843201538727830822919),(33,53330676514869),(34,28412155116929533650141204),(35,7896071247595144134711),(37,32039153918684608174850087),(39,999917878961578119),(41,34156213156235533949059120),(43,999917878961823879),(51,66801047699544089108652085),(58,15101075639),(60,47189744013587044282383003896950980625),(64,1013422626637553797),(65,3914977999496187675971710406951044),(67,47522051017481406482645613344060481540),(68,15089945617330784911409),(70,77380107919436072361828512),(71,4422080338314117699579800034803847),(75,1153054010456604885),(79,1720437186975424577),(80,3468280650071422443539),(82,1720437186572705854),(84,680105672650186817),(85,117108995416116),(87,3468379716619109343251),(89,3969995475882552868664083485722939765718982676),(90,193521630584849),(91,117659958190103),(97,14352026303792258015238),(99,69952773377026010453851045877095014422),(100,15237447501880391573508),(103,1044961021859758229),(104,124836053590995242981187638),(106,84122639949876),(108,1080950232232017972),(109,1080981019094589574),(110,117107988783156),(112,86321931657268),(114,84122639835188),(116,117108257234996),(117,117661972496408),(118,2150175607069490846926199471661060),(119,1013428127953821748),(120,117107988668468),(121,5756068780064155664437),(122,846769648611401780),(123,13023815693936053395461),(136,1396198901975277621),(137,119860996194508),(140,123708011388983),(148,4058720597063177470007),(150,911231467481445198121057140781),(151,123708010823735),(154,75263528346716224587472921),(158,12101573075742046683204),(161,986405429537153177),(162,14295564375),(163,16644489303),(165,65287897924442826694860933),(171,77380144848956865694212241),(175,8191345273908451582099),(177,119859250946199),(179,3468379734762661847065),(181,8357145066439554520052684552347670),(186,633897843965317322347839201425),(187,954843394345042007),(190,65894021054729772913016972),(193,15200626083974951534672),(198,10330469431197724491796),(201,7221384604042931439805398318759940),(212,1261025489527685125),(215,11806425149669824995345),(216,227059285286977),(228,495449289016123417),(232,15089819494550180372486),(233,140751784124573),(234,9445746396616225054880),(235,119860593524838),(236,12886237208),(237,1040457420957360180),(242,1000363149977910648889625968644),(243,1315106069726666756),(244,95119098552372),(245,9150598493086072553676),(246,92919806599220),(247,125905424130100),(248,1121528811251826740),(250,125904014581812),(251,3800466176181140906009),(252,1026915284114505781),(257,1324087980348203014),(258,17614339990118186069326309215617474566),(264,30528956037008634526974032),(267,1860047125552488470),(275,1000289707808124493122297569312),(277,15237519568273341603862),(278,16644759654),(279,132506655170724),(280,12819284141),(282,58492928527080002236423593118786592788),(283,56497869158019043824793587025449263124),(284,140752253837364),(285,123709488275589),(286,102266259734690),(287,13134550210374361554989),(289,1569455792651019991569423513249638953937425223349872943126),(290,136905304703030),(292,28412966809682178847457300),(293,911220587149068666456068571181),(294,168),(295,1044961021859758132),(296,3800484196078684921894),(297,918838238302544004),(298,15089756444153048276996),(299,130302598029444),(302,1720545485649223727),(305,279807698175895012607363776544),(309,886461786031288140784654999584),(310,118761551274131),(311,1035927981732978822),(312,9187564012436163182725),(313,3579082729298287919126),(314,131404324462644),(316,116560447070262),(317,2029380556482165260308),(319,136349642924065),(320,2292179712301459104022570941816894),(325,12953460911),(328,1085473624947966004),(329,119996218070688392208777220),(333,12953559092),(337,9445818439364976550033),(338,32704756601788517444756623521200286777454201348100),(341,1657456611449176161),(342,1878034033922203674),(343,10939588632),(344,14227914836),(345,136353804632149),(351,96725429056282854917668884),(352,103914923008052),(353,12617809972),(354,12617678900),(355,11007066164),(356,103365100077108),(357,70126147123832480853164084),(359,1116978476005171285),(362,16644890678),(366,4169459609949992108064),(367,1085491219684565180),(368,1085491220154351821),(369,7084410015748688412725),(370,117661972742198),(372,136355549839465),(381,10537345076),(384,136905372737751),(386,12685107252),(387,34156213124710335550832665),(388,869284898573287476),(389,9445818439363231744052),(390,9445818460806594298001),(393,12684992564),(394,12684861492),(395,103915527094429),(396,633896635039470614642577350709),(398,3568500366793346693032449944603238202729480198),(400,508960090045816887),(403,1049457474728665236),(406,136902083084342),(407,240186664156296377263158665238),(408,10330559522983360274449),(409,14228578388),(413,869299743725289634),(415,12886466733),(418,136903559659574),(419,2398324456700952944660),(420,240188780329896536974230421536),(426,16644751415),(427,12618689956779578343446),(429,7121298999746992775313),(431,1396146124611772423),(432,702645111263600673),(433,31133308234811464514764832),(438,1491011),(439,887298196832829572),(440,126457864577158),(450,69219305198682468769243342),(451,125358554316997),(452,1000352269977598010409617891360),(453,125358017388676),(455,436896997912608790),(459,272378244514550809818235854870),(461,122113314206249757130006560),(462,812187197062890234389511913540),(464,8191327264457945718919),(465,117661570228358),(466,1080994217999302828),(469,136354274648270),(470,111225344864159682825822285),(471,124828342892505379394797655),(476,240186059804080545189710766105),(479,1567305453124878364),(480,15053020595190753755202),(481,140754200338648),(482,923326993851793540),(484,1720437186975506487),(485,932334193106534532),(487,1860043277261791294),(488,986377388634980484),(489,15237479035876493942822),(490,62129319977047),(492,17678402926233532644006181446561602997205967660800647039721476),(493,262471399174598938578800623644),(494,125908376657972),(496,484580867950477526198262923972349360717860),(499,72846340956972236466946222),(501,136353871175785),(502,34155733455306929922613268),(503,2292187139941215097370564656316460),(504,9187505486530654273588),(505,1153054010859167932),(506,1153053461304541236),(507,131957302001805),(509,62129319952471),(515,227056735150159),(516,886471457437845056170932953120),(517,3468280652822214918176),(518,129661352860747545828704270),(520,136899398647832),(525,15436669071),(526,77380144799408472895103136),(530,9445602263833681199277),(531,31435650401707508222795784),(536,12986944723789791100945),(542,68010194893611054184792209),(546,10810269462086988431426),(547,3800452653286959759407),(548,594278926303732231058777817224),(549,15089914069593136472110),(554,141574580437472461531079393264546506604569),(560,8302007694811181654068),(563,9187564043776271524053),(565,34155733486830477845692441),(571,1013428677709955220),(573,1000352269719158944142620622877),(576,126458937974886),(578,16643694646),(581,1121514519011033236),(585,18777495598732707710884520403124232238),(590,103364361871412),(592,127003794268213),(597,126035018123768025208995866),(598,13134568226422474448981),(607,131951194325124),(608,262472305979671133941301526556),(611,9445746396066402181280),(613,279807698323500474449835458592),(615,8117414155484079988869),(616,1121528813736173784),(618,68010268680586249578455185),(620,34155733495845924578508832),(624,123314344747337199144050754),(625,4169459609948045951001),(627,3579078225696647258134),(629,1585320401255530525),(634,66801047699485813583093813),(636,188022595969046),(637,122113314206249757130063904),(640,92918665748532),(646,53331683188784),(659,1121522215525097524),(663,123709889871900),(669,1878054376632369229),(670,14905446628856040898589),(671,14905446626656480772125),(674,31133049881308641494245398),(677,1121528812661973145),(680,15369535651),(684,15237519568823500128294),(685,3800277004653611393031),(686,3468379745757778149401),(689,15638257893),(699,1008885487811174433),(700,16644751572),(702,4169256924874264649748),(711,4169428086951825039398),(713,8264843959344669401113),(718,124830151204845509595815961),(719,53330676457501),(724,1153058409375506585),(725,968391031027605556),(728,1612350795918622799),(729,123709421166678),(735,13503521126143398363182),(736,8892375605649576943782),(739,1121476580557750326),(741,279807698323500492044639010848),(742,2292187137221279505121098638557206),(745,1585320401456832529),(747,115465993126336620340576303),(749,74960115813791545119973398),(752,127556302217379),(759,106395802780203537243062297),(762,1085491220153868433),(769,72845344589573134576918664),(781,1069614349934332331267163815968),(782,16644735063),(786,63473111507745439605254032235312922668),(797,121510330744928),(798,170427993604121),(799,1769950938648330244),(800,1787965337157812228),(801,423386195876323335),(802,1751958533056086060),(803,1823994134176776196),(805,33249297426095927156465746),(806,1878122546353291284),(807,26296350433634148407255060),(809,3547445),(810,876598),(814,67962582286406772106685810137148555270),(815,1819512527936544812),(816,633900262407274879963031535776),(817,210014103674935),(820,3449113),(822,3514649),(823,3547417),(824,1720437186975481921),(825,3350811),(827,115465033783040500491018265),(829,3514653),(830,3547421),(833,3514655),(834,3547423),(835,959348643239198744),(836,3252517),(839,15034212557),(841,15089819494548301324294),(843,980554900497293909559236362269),(844,1783483730447679532),(846,436896996973273141),(847,1842030525603495980),(849,2271793298505211346584496205070345),(850,11252991316006586122306),(852,1085473625820381344),(855,14429650968),(858,1121520016569172125),(861,3547447),(862,14942340130748496445506),(865,279807698175894996663237214240),(871,3547457),(872,7859245309593845407878),(873,3318087),(874,3318109),(875,257522056684557133011377881093),(878,3481929),(879,3514697),(880,34156213174254881670037540),(881,1026900988382969956),(882,14610298737421724516418),(884,864771401797632064),(885,136904298897596),(886,963850593599782998),(887,819735405523927094),(889,1085488469428781218),(892,3514709),(894,1116985626589282441),(895,1153027619291455648),(898,33854018585804027250196524),(900,1035908187637710950),(901,1860022383923314713),(902,84628017354219986402648089),(903,684627416702812184),(905,1008886589873487968),(910,3514721),(911,1121528811319795875),(914,3416421),(916,3481957),(919,3383655),(921,3449191),(922,3481959),(924,1085495068646285488),(928,127000036171829),(930,657604719426961424),(935,11843201546976181542934),(936,3481969),(938,12618009843414642122777),(941,136354073264332),(943,1116993323170717828),(944,103374595022295089096876054),(945,140752857964701),(946,29319661129369800717606937),(947,712759),(948,272366455901209402620680282134),(955,1335350),(956,125905423990836),(958,136905372770516),(960,484579372508127609298420768501293839138852),(963,4169428084751660933152),(964,232759023736076107084845989908),(965,67076719607873),(966,4058720593213074628633),(967,131951059804241),(969,1761443),(970,734167012603887702),(971,210014103363639),(972,210013029621815),(973,36876296250373396186456102),(975,1153042462564171933),(976,9445818463007429746864),(977,11363577191111229612061),(983,47833453879349),(984,33853833920188962826453008),(987,77380144799411771630887057),(989,2398346975799809409046),(991,1153045211343241373),(993,77380144799411771899838671),(994,117661972529180),(997,140752589594812),(1000,125358688600164),(1003,123709488275604),(1004,1391648022676783129),(1006,12953346100),(1007,1616859344019447902),(1008,123622995615119366364069913),(1009,9187437903399185727636),(1011,77380107959970118544064725),(1012,118207298977924),(1013,1585320400853245984),(1014,136905372770524),(1016,4169428086951623770150),(1018,990910679572750388),(1020,5497566618867120414742),(1021,14499438108649850052614),(1022,1612350795918647366),(1024,117661972824128),(1025,36876296074709370749034521),(1027,3579082729298825060374),(1028,8486204919017993150497),(1030,8458666058925106650513375536644116),(1031,1585320400316006429),(1032,132506520920277),(1033,990910129816936500),(1038,968391028141875336),(1039,2150185509078721655943255445323820),(1040,279807395833728110513388732462),(1043,1121528812863496361),(1044,1787965337627672585),(1047,193520556802128),(1048,15237519568823499931710),(1049,193520556703769),(1051,46525130010744942251767831228198420505),(1052,5192774760215999110610611526664224),(1053,262471399174598936929398964252),(1054,193520556802127),(1055,63472928973486646975964029054664237100),(1057,67),(1058,115465624150917801633890374),(1065,210014103650351),(1069,6493974569610130817105),(1073,436896997979987990),(1075,382841706145816601),(1076,7969714099905612619911),(1079,10537295924),(1080,7047444454062500708488),(1082,72543851184606651088052358),(1083,1585320401457242144),(1084,14295474228),(1085,117108995465268),(1086,16711950549),(1088,12544240884268098887705),(1090,12101573076292473487368),(1092,136349240836228),(1098,131955623329879),(1105,1531279404348096532),(1108,972894627769163909),(1110,107598382910851810972704773),(1111,1612349146651205719),(1114,684603224292237336),(1115,227056064061505),(1116,1585320401457127441),(1120,881519697280694527872081698848),(1124,210014103412795),(1126,132506251927604),(1128,11806353092076122857501),(1130,1540287703718486098),(1131,12618036870511105556559),(1132,9150648027174347972661),(1133,7584145495),(1134,103374595022295088895549462),(1135,210013029818430),(1137,1540282755445891091),(1138,28412966809682178847457288),(1139,436896997308571656),(1140,1540284404713701401),(1141,11363577188362450542617),(1142,3383639),(1143,111225344864161882050142253),(1144,3383607),(1145,18740379584583234373206036),(1146,19647332230744382502076436),(1147,30225580658762184805892100),(1148,1860048775423909950),(1149,1720442135448969278),(1150,1002816059063645395572853194758),(1151,8892357587952868040836),(1152,1589822349669490710),(1153,1544786353395785750),(1154,1540282755446104086),(1155,17248952384),(1156,8855473088854506528832),(1157,3383679),(1158,193520556802073),(1159,123709353558040),(1160,2150158270771006118240176891420676),(1161,11363568183911840456729),(1162,1121528813467279513),(1163,141303955062848),(1164,980554900497293899663631712285),(1165,103915527094324),(1166,77380144799408473029337248),(1167,90170490822708),(1168,126458200227942),(1169,136349105725449),(1170,3137889),(1171,36876406926330942429200416),(1172,1540282755446259737),(1173,1261038133911388167),(1174,990909025942683672),(1175,1855545175393943584),(1176,3579082729298489434137),(1177,15200626083974682902576),(1178,136905372663977),(1179,1265562078530797588),(1180,13134550210373355077668),(1181,3416405),(1183,4169428086951623835713),(1185,7895909108658213396501),(1186,131956228137166),(1187,4058720597063177322528),(1188,1589806406750928928),(1189,29319919473872019942400032),(1192,519971729674304447843774417452243689594924),(1193,175926222913561),(1194,1720442134173589559),(1195,3137857),(1196,3579060199205053530137),(1197,4058707070319363227680),(1198,19647332212727234408218646),(1199,29319919527919614054105110),(1200,71946757446616392544526420077911121952),(1202,3137905),(1203,279805884750276584673319968793),(1204,3468280650073100206105),(1205,125906699231284),(1206,8855126288044705611828),(1207,262470492037476332793191841836),(1208,117110606028852),(1209,140752253886516),(1210,4058720597062304907296),(1211,1950092727203307558),(1213,1032498816114906718314271637556),(1214,1720437186975481918),(1215,84628017399257081986621460),(1216,3416373),(1218,3579091735398031007769),(1220,126037453179559095659307060),(1222,1117016417277452433),(1224,2292184664666116048836383899918391),(1225,1261043633482833928),(1226,29319845709414273399390228),(1228,29319919473862673623621654),(1229,53331683106841),(1230,210013231210558),(1231,51509735024642892350943815467968856070),(1232,11806425149670160597009),(1234,2398346975800010735636),(1236,1860038328989499414),(1237,123709555384468),(1238,1153027619291373721),(1239,2398346975799809458208),(1240,12953354292),(1241,1396151622304153638),(1242,12953223220),(1244,7969714102104837128325),(1246,12617556020),(1247,1026939476591665204),(1248,3449161),(1249,31435650401713008196976648),(1250,31435650401713008331194376),(1251,1013430876732858420),(1252,1013428127953788980),(1253,27808430103891370167140360),(1254,1477242807164608579),(1255,117109330845748),(1256,1387141674270367780),(1257,1441187618577842208),(1258,1031417233669251124),(1259,117110941622324),(1261,140751783829556),(1262,129757943210053),(1263,56494339993988603185526910993064755220),(1264,3514711),(1268,12544222866021097578525),(1269,954848892909838389),(1270,29319919527907518889558048),(1271,136903963189300),(1272,117110606078004),(1274,19647332235247982129479712),(1276,1585329197751697440),(1290,12101573074642400837702),(1291,1261083214357930004),(1294,13208422760010325221414),(1297,382836208453287961),(1298,1860038327513047062),(1299,436895896790540313),(1302,136354543149262),(1304,7969957318476893986949),(1305,864776896871931929),(1312,19647332235236435579551764),(1316,1261037034869563397),(1319,29319919505397767626555414),(1323,9187564047075007660208),(1324,5839167543),(1332,210014908899393),(1335,188023401275417),(1338,123709555384516),(1346,77380144848943670346776751),(1348,14647012062339038109700),(1349,17181409373),(1350,33551491928950896100589612),(1362,1080981565830127687),(1363,15237433991081509568534),(1374,1153058409375604949),(1375,106115557081250),(1380,436899197338763296),(1382,1396149973036507155),(1384,1585320401255964704),(1390,14942159953224739758086),(1391,233104653271134),(1393,123314344747336099095494722),(1394,1639371844329504817),(1395,13577871053491706593360),(1397,170427993727001),(1400,210013029539887),(1401,4462657506695753466978508090843144),(1403,1396151622304178198),(1410,1720442135247331383),(1412,108312969494662),(1414,972895727079120967),(1416,210014103388219),(1418,9445602263833748308143),(1420,1026939476591673476),(1424,1616826354777866278),(1425,14942340134597927993410),(1432,2398346975800010866710),(1434,29319919527918515347783700),(1436,1396151622304153625),(1437,1396161518579933209),(1438,130307430326404),(1439,11437445232199360462895),(1440,3456759802610970293228846808983953707041439748),(1443,4058720597062372016160),(1447,1585320401456799761),(1450,132506990682332),(1451,132506520920284),(1452,140753663467740),(1453,1396149423549374502),(1460,8301994206003068993669),(1462,4169428084752130506774),(1464,279807698175895011507852148768),(1465,972865490711117959),(1474,272378244514564324466885181462),(1482,1531279404817883156),(1487,120960776315013),(1488,27808430103891370167156756),(1489,3579051193653321211926),(1511,7969952790685863182469),(1512,62871263855893024783581320),(1518,3579091739246523244569),(1519,136904298897556),(1523,1914087020935282696),(1527,238047958835225),(1529,28412044404934395033763862),(1531,132506722279588),(1532,75264524610578172632965272),(1536,886453928013460644046087569414),(1537,1062970470016762013),(1538,8560081976655523029127),(1539,118761551274137),(1540,118211795460249),(1543,8412706206641256824964),(1546,11806208975238779346969),(1547,175926223011865),(1548,1441187618913443865),(1551,8302007728900203028615),(1552,123709756727450),(1554,27716673591),(1555,11437373174605322559513),(1556,119311306506264),(1557,13577312605488242237457),(1558,981897982155882520),(1561,193520556818449),(1567,85771571437601),(1569,13134550210374361849892),(1574,1585329197751697495),(1575,129757473112221),(1577,123709488275652),(1578,61146779990769587196180854342714753090),(1581,1585320401457225760),(1582,123314603042283878139674690),(1584,136901412306998),(1585,16710942774),(1588,1157562007659872340),(1589,9187559531922454118424),(1595,34156213156237184156024880),(1619,972865490711109768),(1626,111225344855152482161532945),(1627,7969952794534355206277),(1629,7969961814378463568008),(1643,14905446628856040955950),(1644,13134550211474074664996),(1648,1085469776657326242),(1651,886453928013460645695355011078),(1656,477901076671890490673880834183),(1659,304565289740617075101947936796),(1661,1116978479696093205),(1662,9445602257236141539471),(1675,1153058409174204585),(1676,16644497510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce019862906a9 0xc940d2802b1829 0x21b445e88cf0faa 0x3aa015c7b51196) (w 0x13fc2df40a7921e 0xc94512876911ba 0x21f4405891b04b2 0x23c40d2810b05d6)) (q (w 0x1d84158412591da 0x25fc56e8747024a 0xfc47888ed0cd2 0x69460c86c50d92) (w 0x42c17582cd06da 0x21f43e2403f8002 0xaa0b0c7d5024b 0xae2e4800710fa))) (q (q (w 0xe4c191874f1831 0x401f802b0562 0xbac0b080a70216 0x21b2015c033062a) (w 0xac42e803f90fa 0x1c2a015c0070002 0x2cc45186650be6 0xde40d282cd06da)) (q (w 0x17dc44f856d017e 0x18447e81e4814f 0x634495813901fa 0xdb405386fb0cde) (w 0x14d42b681a5059a 0x2fc1bc85f7113e 0x18425e82a4814f 0x1be409c88811146)))) (q (q (q (w 0x1cac337872f0dbe 0x14d42b6872d0e46 0x222c05380bf06f2 0xdb42fb887d113e) (w 0x217c0d288a1059a 0x1f1c3d388a7000e 0xcc18a802b113a 0xae3b38007008e)) (q (w 0x922019c03f1001 0x1d9c2d9403f8216 0x222c43387a6814f 0x29c3b38007008e) (w 0xae01580070066 0xe5c1fd4033849a 0x2312023c10b0b5e 0x95c30b40a791f2))) (q (q (w 0x26c04a844304a6 0x3f63ef87fc8167 0x9ea0b0c0730289 0x22220c8c19d0206) (w 0x254126806f00d2 0x1a44673409584fa 0x6d63bc824c8333 0x1cbc4858a1d11f5)) (q (w 0xf543d941c18b5e 0x7ce2c0824c83cb 0x932109c96b0499 0x15b4256420f841e) (w 0xecc00d825484a7 0x6ac28e401b8776 0x1cc12641ab8872 0x1e0c000878480e7))))) (q (q (q (q (w 0x95e2bf803284ab 0x19b419881570f09 0x149c18c88eb0d5a 0xac2d088111116) (w 0x1c12b885f049a 0xd1431380290f4e 0x230448882d68057 0x13cc47887250e3a)) (q (w 0x1b1436386cd09d2 0xb1417588d10816 0xc940d980ad0176 0x184544891882af) (w 0x1c7409c8133101e 0x16e43c042578cda 0x274c4ce856116b6 0x1cac39b826b11a2))) (q (q (w 0x95c36686b90ede 0x14d419281b302ae 0x11a430a41578ada 0x244409b427b858a) (w 0x267440784090176 0x19a438e825700ba 0x1b34110872f1216 0x234414786c50d92)) (q (w 0x7ec13d82eb1236 0xc9429a856d02ae 0x276c302889d0f8e 0x1fcc43988a103de) (w 0xac44d81b30c4e 0x21242fb889f0b0a 0xa43d3824d0bf6 0x19c30a415783be)))) (q (q (q (w 0x55c1a1862705d6 0x6cc19289f480cf 0xa43d3802b1136 0x19c2fd8849054e) (w 0x2122033c1df02ae 0xa43d385fb0fb2 0xa6649a824c82af 0x13d44a181570571)) (q (w 0xa42fd8849054e 0xa6423482c709be 0x824376415780ce 0xec67089cf0436) (w 0x189c3f980ab0472 0x9c418b40ab8b0a 0x2b44a181fb181e 0x168c17589a5135e))) (q (q (w 0x1fcc3f686110c2a 0xac44d81b30c4e 0x2ac15380290f4e 0x17ec424806702ae) (w 0x2fe41264067849a 0x19e015802900ce 0x29041bf838101d9 0x3b631386148157)) (q (w 0xa6c2fd81351091 0x1e9c033885f01da 0x4d44da40ed8052 0x24d4424849f08d2) (w 0xa43d3802b0bf6 0x934076806710be 0x1c03a88488057 0x149c140889c80cf)))))) (q (q (q (q (q (w 0x17dc44f88731142 0x93401588a51116 0x4d64b583f481db 0x165c363864d0c21) (w 0x3b405f85eb182a 0x217c3e38803064a 0x4d4175829b062a 0x16bc01487a71116)) (q (w 0x17dc44f802b114a 0x3b612685fb1092 0x1b0c27984bb0925 0xc1c303860908d6) (w 0x217c12c8803064a 0x2284175829b1236 0x17ec42485af10e6 0x21e43e381a70fe6))) (q (q (w 0x22942fb889f0ade 0x3b443e889b0056 0xac09a80290f4e 0x1fe416240ed849a) (w 0x1e9c314889b068a 0x3b4315885f0052 0x1d341d6896e826b 0xf843708725050a)) (q (w 0x267458880a51042 0x55e2b585350b5e 0x1b0c4c88285103d 0x4d211cc8210866) (w 0x1e9c1a282cd016e 0x255c0ab41358052 0x22741a28325182a 0x21cc45081df03de)))) (q (q (q (w 0x1e9c42f85f7113e 0x964175889b0052 0x160c2a641578f8e 0x242c052823884e3) (w 0x305430386090d8a 0x6cc2d783251006 0x9c444e42398ad6 0x227c43988a10472)) (q (w 0x55c01487a70bee 0x246c12c83150f8e 0x4d4175860b0fe6 0x18ac42f86291136) (w 0xac452824d01da 0x741a24135868a 0x17ec0e48848803b 0x22942d780290f4e))) (q (q (w 0x4d42fb889f0056 0x8e6033889b02af 0x1e9c09a81570039 0x17dc44f82390052) (w 0x32d200ec02b114a 0x15ec126402b886e 0x11617a8044826b 0x55e072829b0591)) (q (w 0x55c0f6c1ed0499 0x8e6111824c82af 0x93207ac0f50499 0x3544da41e983d2) (w 0x55c01480270e26 0x1ae035824c82af 0x160c126427182a2 0xa962fc88b28503))))) (q (q (q (q (w 0x7bc12642d78052 0x71c248827085ff 0xa40ab812105ae 0x9c615787fe82af) (w 0xb1a16bc0e10611 0x18bc18540d581aa 0xa6c27b88388613 0xc663ee83088617)) (q (w 0xb5c3ea81970f0d 0x10cc0ed81ef118a 0x1c5c41741db919e 0x215c0ed88bd1312) (w 0x226446786010866 0x55c4eb829b0bf2 0xbec3ea41db8052 0x275c2fc88990972))) (q (q (w 0x76e0ab802903b6 0x17e440581b90611 0x160437e822285af 0x8420f7c9d503de) (w 0x1e4427b85eb086a 0xc240c781c30616 0x22f44058343120e 0x275c44c829f03de)) (q (w 0x226416b87d50972 0x275c01481db0bf2 0x484444415782ae 0x55c12641db823a) (w 0x7be10c824c82af 0x21a2105c20b0499 0x39407a42118386 0x88e000815681eb)))) (q (q (q (w 0x223216bc685010d 0xacc44c430b89e2 0x1d408c88468567 0x26d407481570002) (w 0xcf648a824c8233 0x1c521a0c8270499 0xc6c6198345879e 0xa440e1835d0f06)) (q (w 0x25b414d862f0612 0x4ac15783d509de 0x4644da80e9111a 0xac40ab800102ae) (w 0x46611189b501d2 0xa20abc8db1155 0x1842111c0010bf2 0x28c41c542918fce))) (q (q (w 0xe9414a8424855f 0x7e467842958c1e 0x184c1878303157e 0x11cc07386d1052a) (w 0xa444a284dd055e 0x9c408c854b1a2e 0x12642fc812b0bee 0x7e6126862b0bf6)) (q (w 0xac42fc83d50051 0x17ec423812f111a 0x942148c22303f2 0xa7c18581170486) (w 0x14d42b6824d0b0a 0x225c1c9877d111e 0x211c097888d0522 0x18ac0fc82b10bf6))))))) (q (q (q (q (q (q (w 0x88c08c85f90052 0x7e63008856825f 0x241c04b4223825e 0x8642a38c04812f) (w 0x15bc126805304fa 0xcdc04b88cf0b5e 0x10d41a183c70716 0x1e440a881c71166)) (q (w 0x13940908211025e 0xeac237850b00a7 0x71c111841700b2 0x17f4462812102a2) (w 0x14c0a14059825e 0x71c02d841f0a16 0x185a029c12102a2 0x60a02dc61106b2))) (q (q (w 0x233c2d7856f0ab2 0xe2c02d85970b42 0x25dc390409788de 0x46421a83370a32) (w 0x7ec04b84af03f6 0x139402c868f00a6 0x17f4462818f0446 0x5440e388b3086a)) (q (w 0x484108812f0f22 0x16610f824c80a7 0x16c59e85430a92 0x15c1d083ab08de) (w 0x4840a8812f00a6 0x16e16e88ce80a7 0x1ea204bc56f1189 0x1ea20a1c1a30336)))) (q (q (q (w 0x1f120c1c3610b26 0x125c2488211832a 0x5c03687748433 0x54c08d8195033e) (w 0x88e0c7814d16e6 0x88c07486010421 0x1c4a108c2fb0432 0x68c2bb42198346)) (q (w 0x68c280881a8447 0x47c08d821901ca 0x1cc0a442198422 0x68c11187c901c2) (w 0x63c1088219032a 0x3842fd827e81c3 0x836106824c81c3 0x8463ea81a50f69))) (q (q (w 0xfca10cc1e90585 0xf1c0be42238c5a 0x12fc5848bf682fb 0x1d400386ee8487) (w 0x12fc0f982428523 0xe0c01987768487 0x93214ac36f0fd2 0xa541c5421d843a)) (q (w 0xa5426884be852b 0x5dc1b7880b092a 0xdba0bbc7e90dda 0x161412642958f2a) (w 0x7642bd85e0855f 0xdbc25f824d04e2 0x2c2402e821e84e3 0x93425f858503ba))))) (q (q (q (q (w 0x2d3a0eec36f1016 0xa8436e87450e36 0xe2c1c983e7076e 0x1614138823306e6) (w 0x17dc384824d097e 0x13bc0ee836f1016 0x5de14a81770e26 0x1b8c2fb856d0e11)) (q (w 0x5de121888902ee 0x1bbc0fb80330e25 0x202c2fb85fb0e12 0x7643f287930dda) (w 0x22220ecc1770aa2 0x9340ec84bf0e3e 0x12fc31781d283b3 0x257c08585c683bb))) (q (q (w 0x1bb425784ef0726 0x75c0bb848b08ea 0xf141e583d10eb6 0x77400b81a703b2) (w 0x24d200bc2910e26 0x17e4376814504f6 0x77400b80f30536 0xf441e5812b0eb6)) (q (w 0x12fc31781d9078a 0x30b40978888802f 0xf141e883cb002e 0x152c126401783b2) (w 0xf441e584bf0eb6 0x1bba079c1d9078a 0x125438985fb03ee 0x3cc38780170dd2)))) (q (q (q (w 0xf2c1e8875b03ae 0x1bba0a2c1d9078a 0x17ec257863b1262 0x1ba40bb814508de) (w 0x1d6c079870f002e 0x7641e583d1078a 0x5c3f486ec802f 0xf2c1e283d10226)) (q (w 0x4c0ec401783b2 0x3ce0db814a8027 0x49201bc06d006d 0x125c43a406d8bf2) (w 0x4960cd89d28227 0xcba0a2c56d0c95 0x9dc041414b864a 0x5de0cf89a08107))) (q (q (w 0x9320ebc36b107d 0xa7412641d9852e 0x87e14f824c83bb 0x932119c2a10499) (w 0xa341264243851e 0x1c6038824c84e3 0x932037c06f0499 0x81c126406980d2)) (q (w 0x826104824c840f 0x93210ac2150499 0x884126421b8436 0x2fe05f82348443) (w 0x2f7211ac2af0c09 0x138428d424d89ee 0x4bc432427b8a3a 0x8f2146c5f70f5a)))))) (q (q (q (q (q (w 0xe1a0ecc1d90486 0x47403d803702fa 0x211201bc1b703b6 0x24a203dc76f0e6e) (w 0x7aa0bec8a70726 0x13404c41eb8a12 0x51c453404d813a 0xa3e06b814c8133)) (q (w 0x5a148c07116d1 0x47e6538151023e 0x5a147c11b051d 0xa3c148811f00d6) (w 0x14e0358052851f 0x5a148c07302a1 0x1cc0e7429581ae 0x2f3a14bc14f029a))) (q (q (w 0x14029429d80e2 0x25f45868830800b 0x3940fa40539216 0x47e65b811e81cb) (w 0x7d62fd87671095 0x16214fc0011119 0x22ca137c23904de 0xc9c0f741f583ea)) (q (w 0x85406a80168543 0x26b210ac06b00e2 0x3c00942dd843e 0xdec47b40098012) (w 0x8f40f48238801f 0x5a009c20900a2 0x2e0058011002a 0x1f0a008c4d70992)))) (q (q (q (w 0x1d442340158a12 0x178a028c85d000e 0x4c10d41d983b2 0x7a620e800a8027) (w 0x71e24b81c7051d 0x122448e84c703d1 0x1ac038801683d3 0xc0e3238388851f)) (q (w 0x226a10cc3130431 0x2241e0430983ea 0xc2e22d83d88113 0x6e05c845b0035) (w 0xd6a187c1b91371 0x82c110431383ba 0x216a193c1350486 0xcbe2e885cf04fa))) (q (q (w 0x12fa1acc0630d45 0x2a037c06900de 0x6f4224435b899a 0x39e073801686c3) (w 0x30fc039881d02a6 0x5721b3c48d031e 0x28e0c581890146 0x19520aec62f05b9)) (q (w 0x6262c8858d160a 0x2afa16ec3370149 0x214c4b74369840e 0xaa447a436b951a) (w 0x13cc2da83068553 0xdbe27984d8860f 0xe4413d871d00f5 0xa14044869f09e6))))) (q (q (q (q (w 0x258413143838866 0x10cc2d783830c36 0x2732131c329063e 0xbb438c80891382) (w 0x14340d1851b06de 0x10cc27b832b0086 0xb3432a84b70962 0xca62fc88ce863f)) (q (w 0xdbc1f7431f863e 0x1c741854383968e 0x1b24366893b1382 0x1b0a066c0cd0d8e) (w 0x195442780890b5e 0x16dc361430b86da 0x6221c3c08912de 0xc2a0c4c2ab12ca))) (q (q (w 0xe1c2be88570bee 0x6cc1b683070552 0x98c63088568557 0x3140d982ab064a) (w 0x68c5a3426386da 0x17dc42785af09ee 0xaa42be83868557 0xdbc35e839b019a)) (q (w 0x68c21984b70962 0x3341558856819b 0x12dc131843306da 0xc7c0c4832b0962) (w 0x25bc5468974819b 0x68c22382f305da 0x230c19284f70086 0x215446782a70bee)))) (q (q (q (w 0x12dc25880cd118e 0x1ec2066c31f06da 0x2d1c223895b0852 0xafa0c4c32509e6) (w 0x1b5a131c6cf0ca6 0x96c4bb42ab8702 0x16f4311895b0ee2 0x267a12dc32509e6)) (q (w 0x24044e286bb007a 0x9ec54684050e42 0x25bc5918423168e 0xc94154844b19ae) (w 0x300a15fc9a505e6 0x1902185c0090b42 0x1ada18fc887021a 0xd7c01e804917ce))) (q (q (w 0xaac1bc831f007b 0x20343594049854e 0x17241bc804905a6 0x22f2024c325054e) (w 0x1cfc02482ab8616 0x96412d86bd0dca 0x17e444388cb057e 0x12bc25884b7019a)) (q (w 0x108c390827a8093 0xbcc225896f0046 0x1444578402385da 0x257436e87710036) (w 0x7f401e86b70d76 0x96c57181d106be 0x116c02182b50046 0x221c46580490172)))))))) (q (q (q (q (q (q (q (w 0xc9425884b70bf2 0xf654681888037 0x17e442b81a30035 0x97c34280a28037) (w 0x16ec1b5895b0ee2 0x180400d4049844a 0x108c2dc8b468037 0x237c45140a389e6)) (q (w 0x1c5c38a893b1216 0x108c01e851b0ae6 0x335c4b7873b1646 0x269415482f30896) (w 0xc9415388871196 0x10c15a8022807b 0x221c465803d0172 0x13dc024822c8047))) (q (q (w 0x96c114832502ca 0x19cc465888710ae 0x12c4011825b15c6 0x172444388cb096e) (w 0x180442b801b0346 0x233c1f5801a8047 0x25a200dc5f90046 0x8e15384e90952)) (q (w 0x270c17980a106b1 0x13dc02181910a1a 0x112c4a4403d8366 0x108c12d87110a36) (w 0xc9441d84c309e6 0x1434130803c8093 0x1241ef842b0392 0x221c46581650046)))) (q (q (q (w 0x30243da85c90366 0x252a01ec01b1132 0x10c179844b0cbe 0x13cc21187110daa) (w 0x221c465883b0986 0xbcc17687b08093 0x1c741a683511172 0x26743b8876f0d9e)) (q (w 0x10d457940b989d2 0xaaa066c7911246 0x964367873304d6 0x267405c87710ed6) (w 0x23620c4c5c91196 0x83c2e0875b0b46 0x10c0c488c5026a 0x1ed40d984a50656))) (q (q (w 0x1ec20c4c8991812 0xbcc17680910b76 0x10c28680cd168e 0xcac0d988cb09ee) (w 0x22642e48c090f6a 0xbb413087048123 0x10c2868b4705e6 0x244066c4f70656)) (q (w 0x62402483bd0856 0x6cc0b2803d10ae 0x22642e48c090f6a 0x266201ec4af0036) (w 0xc94048c4f70206 0x72646c80428313 0x3342b688bd0b42 0xf42e483bd0856))))) (q (q (q (q (w 0x226460487b50366 0xcac05c40cd8036 0x232c2b682ab04b2 0x30243da81b30b92) (w 0x1d6c2d181c88173 0x2e4462820f0b82 0x124252802310ae 0x12bc01e8569019a)) (q (w 0x30243da81b302ca 0x138a011c01b1132 0xf619588c50b5e 0x1c6436989c10739) (w 0x13dc0218833044e 0x20ec1ef84330366 0x232c0b28479060e 0x233c01e8553110e))) (q (q (w 0xcac44c8c090f6a 0x8b201ec0230036 0xf42748607124e 0x30243da81b30866) (w 0x8c467801b1132 0x17e401188cf07d6 0x8e2cf87d48037 0x8a01ec0bd068d)) (q (w 0x1eea00dc5f90036 0x38c3d640498206 0x120445540b98f9a 0x23c40888052819b) (w 0xf942604111864a 0x18b40bd81e88393 0xe220e8c7d705be 0x44419286c504fe)))) (q (q (q (w 0x25c462860110ae 0xefc46786d50bfa 0x12240b288cb03a2 0x17e400d88b31132) (w 0x180c13f8a1683d3 0x17d40df823303d6 0x1ed406283310f22 0x7f62b6822c837f)) (q (w 0x7a413f8a2303f1 0x7aa0f4c5f90f6a 0x18b4330852d0882 0x7a40dd8491041f) (w 0x17e4257801b1166 0x6ec2488290844b 0x22cc0f5808103b6 0x2062fc81e90036))) (q (q (w 0x16d44858cf712a9 0x215c1a8895b0d8a 0x1e440cf82870c02 0x7ac1eb832b0102) (w 0x59444388cb09ca 0x894467801b1166 0x25449940818bf2 0x1542d7811102f2)) (q (w 0x231404b8487029a 0x233c2fe81db002e 0x14dc0f3405590ae 0x1a640ef8689006e) (w 0xa144c082ad13a2 0x2bdc59882590d66 0x133c07c82eb062e 0x15400c80df01e6)))))) (q (q (q (q (q (w 0x32ec0af815510ae 0x263422180731842 0x108446788cb087a 0x12440dd8c090a56) (w 0x14140e440378012 0x16bc33885d5094e 0x1b2c4858751045a 0x67c14383510d8a)) (q (w 0x232c19580370f22 0x8944678165110e 0x12bc040852b0842 0x6c45984910376) (w 0xb8a02ac5f903d2 0x540054081867e 0x5631682e1001a 0x1ed4108803d03f1))) (q (q (w 0xf62fc80550faa 0x540f585a316a9 0x48c2ed40958922 0x71414840df81f2) (w 0x654272804481e7 0x1f5c44c40458656 0x1e42091c0ad0196 0x30ac0c7827d0166)) (q (w 0x1b143a5834d0696 0xc94088841b0b5e 0x215c24388c5012e 0x8ec090804f0bfa) (w 0xbd444c81130c02 0x48c02288cf0922 0x7e2059c7d5012a 0xdc2089c2f5134a)))) (q (q (q (w 0x14ac2fe814d13d6 0x37c2438113031e 0x48c02280b308b2 0x124402a87d5095e) (w 0x6c2fc88b3007a 0x1564025807a8037 0x1c7430483390b36 0x249c5a385cb0e2a)) (q (w 0x1161458b14807b 0x21b202ac99b10ad 0x15206fc01b03a6 0x233c089c4330c02) (w 0x22cc00d80df120e 0x48e4838b5881bf 0x2fcc4c081690571 0x2bac08183370d66))) (q (q (w 0x69c27b80bd054e 0x37c3ea88b303f2 0x1ed206fc5f90f6a 0x22cc06f8899144e) (w 0x37e2fc81f90bf2 0x15ac2d7803d0a35 0x20a45448136807b 0x1e44491842682ab)) (q (w 0x1c03a885682bf 0x141c284838480eb 0x5e603a886c82d3 0x37e2fc80df0036) (w 0x24b45cf80050529 0x4ac23c88991852 0x10340428448833f 0x1cc62a83f90722))))) (q (q (q (q (w 0x1dbc13e87910ea2 0x198c63b81a10eda 0x10cc42183370f0e 0x22cc27b88cf0b5e) (w 0x17f44628097090a 0x12dc25888cf0a6e 0x67c25c87d50372 0x6c43688b3095e)) (q (w 0x1cc11041c981be 0x6840fd827d0f22 0xcdc3c3858f18ee 0x161c21985af09ee) (w 0xba445e88cf118a 0x180442b81c90bfa 0x67a0e4c8b301be 0x724257815d059e))) (q (q (w 0x22cc00d886d01be 0x6c43680df004e 0x2f40c8401b8bf2 0x2fbc39040df8faa) (w 0x674467801b13f2 0x7263da81f91166 0x7cc2d087a10755 0xd0c483821f0246)) (q (w 0xb6c1b4835c8247 0x169430941e98012 0x22cc06f81f8844b 0x74c44c40df8f6a) (w 0x6441a18907018a 0x1ed445981c901be 0x3ec1ac40df83f2 0xd44099813904c2)))) (q (q (q (w 0x251c39086cf0cde 0xcac27b890d05e6 0x221c00d81b30086 0xa4c34c41918b92) (w 0x19bc4a9826106b2 0xbb44a387210d9e 0xcac27b890d05e6 0x30405881b30086)) (q (w 0x221c465801b0322 0x7242e488b310da 0x1d406fc7b501be 0x2411e419190da) (w 0x89e0048abe8393 0x300a11ec0091235 0x2419d425b8012 0x9ae00487be84bf))) (q (q (w 0xea13dc0090f3d 0x24379403b8012 0xa4600486d08517 0x4a149c0090d51) (w 0x240ec40138012 0x84402487b48013 0xa9c0c887d505ea 0x2b9c46c404983f2)) (q (w 0x9fc26a834d0842 0x1b143a581af0f22 0x231404b85af0222 0x180442b85fd064a) (w 0x64444c848902d2 0x37c26d88cf0f6a 0x64443387b4835f 0x6be02481af03f2))))))) (q (q (q (q (q (q (w 0x1f5c05688d91349 0x9fc0fc819101be 0x37c11d8c53167a 0x18418141d98322) (w 0x272c367810101f6 0x9fc37d832b1742 0x2264062837908ca 0x221c465801b03b2)) (q (w 0x22f446787b50322 0x5a400a40fb835e 0x23fa080c48909a6 0x6be11d8c5309a6) (w 0x3ec06f84db16ad 0x24dc0df41d98092 0x74444c80c506f2 0x64406f87b50036))) (q (q (w 0x3ec02481d9117a 0x215c48583c88093 0x17f43008715118a 0xd9c46784f70a32) (w 0x11e444c8c29000a 0x10cc436812b0036 0x79a062c049119e 0x5cc12381d7088a)) (q (w 0x254206fc2a7057a 0xbe417881d709e6 0x117c2f5845101be 0x194c33e893b1216) (w 0xdd439087170e2a 0x10cc4ca851d06f6 0x6c42b81970196 0x233c3ea88871196)))) (q (q (q (w 0x121206fc5371166 0x31406f80fb859a 0x154c06140df9166 0x8e403285870cae) (w 0x10402e81df03c6 0xbc42eb88208083 0x310c15e85410bd2 0x13a43c881dd0082)) (q (w 0x11e428981ab107a 0xa9c024812b110e 0x1bc448586fb0ca6 0x24ec38b87510e52) (w 0x1b744428433142a 0x32c00d8b950dee 0x233c45e837905d2 0x31407d885701be))) (q (q (w 0x106459886d0faa 0x1043ea859f1165 0x12140e388988083 0x124013886c80cb) (w 0x2ce26980b28187 0x44435387a31132 0x10424888cf0faa 0x231402080c30092)) (q (w 0x17f40fc88cf012e 0x33640f080868083 0x1acc35c87250d06 0x70c0fd879105b2) (w 0xd40a980f903de 0x64454829d06e6 0xa442b68b1908e6 0xeac45e84f7066e))))) (q (q (q (q (w 0x87c002819f0246 0x1043ea88871196 0x226461482a710da 0x22cc23c80490256) (w 0x1892002c8c510ae 0x5641f180770bd6 0x5cc23289e902b6 0x19f449d890b02e2)) (q (w 0x145439087170e2a 0x13dc0cb80cb086a 0x89c0188082806b 0xa4c1b2814903de) (w 0x87c0e180730dfe 0x89c01688708063 0xa4c1b281db03de 0x70c03980310dfe))) (q (q (w 0x434007402d843e 0xaec2328b950402 0x194c49d82d105a6 0xbe439087170d76) (w 0x1e4421a80350a2a 0x65c27b8337005a 0x104443801b120e 0x1f5406582a710da)) (q (w 0x215c00280491166 0x9c30085fd118a 0x8c002c86d0092 0x11640598048801f) (w 0x1edc03c87908047 0x25451683f90a12 0x221c465801b0c5a 0x12443ea82f50082)))) (q (q (q (w 0x23c433d8b3f0092 0x32c3d186a70d5a 0xa9c3ea80231132 0x231400788b3000a) (w 0x3e00788b2804f 0x12013c02703f1 0x252011c00f0046 0x26cc0fd85c1145a)) (q (w 0x22643d186a711e2 0x4d442b82a70046 0x10402480270c02 0x1600787d5000a) (w 0x10cc00d84f70251 0x231446785af1166 0x34c147400f83f2 0xc3a011c151029a))) (q (q (w 0x8c08e81db051e 0x1240ae8004804f 0x140dc8026805b 0xb443640278092) (w 0x16ec29d896e805b 0xbb405185eb0e2e 0x2b2428b894705e6 0x13dc021832b0f16)) (q (w 0x12201ac8990346 0x6c01a80051812 0xb446288cb110e 0x21b2007c8b3001e) (w 0x165c12d401b804e 0x1fc04e832f04e2 0xdc0ba81eb0a42 0x136c615879100e6)))))) (q (q (q (q (q (w 0x6c2d781110e96 0x6ec248860110ae 0x15bc0028049001e 0x307a00dc8c5119e) (w 0x136c10740278922 0x3c0dd84910036 0x17e42fe8049000a 0x3e2fd8846800b)) (q (w 0x22ca00dc00506a9 0x278446b402d80ea 0xe6407e807b0bd6 0x236c462403589de) (w 0x229c46784a1006f 0x241c0f44041800a 0xec40cc4049843e 0x293c27388bd0d7a))) (q (q (w 0x221c091880f071e 0x4c402f83931196 0x21b402080bd0e1a 0x13c43da819d020a) (w 0x1eba03bc005114e 0x1445380798726 0x137c022827a80f7 0x1ec42b89070622)) (q (w 0x21b402080770faa 0x1cd438a80011132 0x1c1c38188ed0cde 0x13c43da88c502fa) (w 0x229c2508005114e 0xb6436802d000a 0x2604476891311a9 0xf3a022c6670cca)))) (q (q (q (w 0x1c8438a82630cbe 0x4e447e88290d2e 0x2f40d984ef008a 0x1162a280ff0212) (w 0x6140c382690115 0x201c62d883b0952 0x13c44658887071e 0x1fec34287150cb6)) (q (w 0x92438388ed00c6 0x23a447386430aba 0xe4c08284f102ce 0x144538887118a) (w 0x1ed401688b30366 0x1de00288a70942 0x229a03dc03310ad 0x305a03fc0050a06))) (q (q (w 0x1b3c323825919ae 0x1c1c03080b104f6 0x190c47282490faa 0x9fc082816702fa) (w 0x1ed401688cb110e 0x1dc316857909a6 0x128446283930082 0xb603f8005114e)) (q (w 0xadc22b8021154d 0x11fc42b85b70572 0x23b42ff8217120a 0xe5439087150ca6) (w 0x13bc4628a4f0a36 0x14453888707aa 0x522010c8cf0866 0x10603984cf0ebe))))) (q (q (q (q (w 0x1e44071831109be 0x65c0d088570faa 0x229c2bc802d0ece 0x21b4010818f000a) (w 0x70c67e809a8043 0xa2c3c8842100e6 0x1c542578c330a36 0x13c410f89a904e6)) (q (w 0x1de0ae87d5032e 0x4fc09d82a10441 0x89c02482070282 0xcdc149835d10ae) (w 0x87c48380770636 0x15e401688a710da 0x860108077800a 0xb540028117114d))) (q (q (w 0x229c46783d5118a 0xf3c462407f800a 0x12438a831b0bfe 0x45c3c888571866) (w 0x1fc483815d0062 0x8407c886d09e2 0x8600288a7005a 0x146c35e84070e29)) (q (w 0x5b429f84bb0966 0xe0a018c43309de 0x5b425d84b3066a 0x13bc17882f90062) (w 0xf341b040318866 0xb9c0e4816304ee 0x774189807d0292 0x2d2024c1b900e6)))) (q (q (q (w 0x45c4d487910e2a 0x6040bf83370092 0xc43ea81b901c6 0xb44658887095e) (w 0x143c01082eb10da 0x233c52c889909de 0x1c52018c005114e 0x233c0188c4d184a)) (q (w 0x1da018c005114e 0xc400288a7022e 0x233c1ea8d188063 0x89412f4049914e) (w 0x21b410f890706ba 0xbac01888570092 0x39a010c0050042 0x167c010403181ae))) (q (q (w 0x1e440db80408093 0xbac38a84df1172 0x22640718043116e 0x229c27780210002) (w 0xb400d8857000a 0x215c68c80490faa 0x1404c401b8036 0x1d0419580a68043)) (q (w 0x1b1400288a70036 0x840e3886d119e 0x5dc016801b1166 0x21b43ea82f5119e) (w 0x840168899038e 0x7143c8801b1166 0xb444c8497023e 0x10600d88b30042))))))))) (q (q (q (q (q (q (q (q (w 0x10e14780d71355 0x22cc44c84970082 0xa3a020c02d0036 0x6ec011811f0236) (w 0x22cc44c84970082 0x401680210036 0xb2011c005114e 0xb3400d88b300ca)) (q (w 0x88c1c540418042 0x88453a808103e6 0x53c018820d05b6 0x125c08f81bb053a) (w 0x6416b87068063 0xc407c875f06ae 0x1b141a7827d0506 0xcac28188c5079e))) (q (q (w 0x229c46588870e82 0x1e440c78023000a 0x6ec3ea82f5038a 0x22cc0108497023e) (w 0x104436802d0036 0x6c45984970086 0x14453861d005a 0x6e26985788033)) (q (w 0x17dc146810b109d 0x1f4c1ea87cc8043 0xb60ab88b08047 0x8c097859f1211) (w 0xa400c85f703ea 0x7c31f80d08063 0x1c5438c89c1027a 0x146c4e2810f022a)))) (q (q (q (w 0x19bc3868c62803f 0x10cc45a851b0e42 0x1400e84ef07aa 0xfc12240418032) (w 0x230c3d98aa5017a 0x7427785f70082 0x202201fc019000a 0x8c01f81a703ca)) (q (w 0x642fb8005003a 0x17dc002801d005a 0xb600280310032 0xc600c80050039) (w 0xfe099822b0cc9 0x1063d2812f10b9 0x4021c87d00a1 0x12600c802d0062))) (q (q (w 0x1eca014c0290f4d 0x2122032c86b025e 0x2f417a8005134a 0x2dc2a24077834a) (w 0x193c427407d800a 0x642fb807700fa 0x1240d280bd05ea 0x1de2fd80188093)) (q (w 0x126c1e140498092 0x21f417280eb0066 0xb400280190c52 0x62024c0770092) (w 0xb6024802d00da 0xc4426f862b0c29 0x1b62fb88650093 0x1b603688db0039))))) (q (q (q (q (w 0xb203bc90910c1 0x1b6002801900da 0x104082819d16d9 0x17dc0368921111a) (w 0x1400c801d0002 0x21ac024889680db 0x74000802d00da 0x191a024c0050032)) (q (w 0x23b41cd88e31492 0x1c8438a86cf0cde 0x6cc27786430a36 0x17dc45f887f0866) (w 0xa3c054814e80db 0x1eb405c849904da 0x5942fb88ab00da 0x9ec138821c80db))) (q (q (w 0x68c5b6407d8502 0x50c07187e280ff 0xe4c00f4081831e 0x13c404084330ade) (w 0x210c03f80f90642 0x64016801d00da 0x7e02480050612 0x1b62fb83d51241)) (q (w 0x22340028019003a 0x6400e8001003e 0x1dbc534401f800a 0x120c1ed89e10c0e) (w 0x594277895f149e 0xe3c00088c71106 0x230c55281050366 0x124458802d0bee)))) (q (q (q (w 0x6400f8005003a 0x3e43c7886280ff 0xa3c0a9814f036e 0x1ecc635826d01c6) (w 0x7c458889700fe 0x74000802d0092 0x23200fc0050032 0x1f2024c7cb02f6)) (q (w 0x1ad4226854900de 0x18440ea85330ec6 0x1bac135817b0412 0x9b431484db0092) (w 0x1265ef80db092a 0x1be00f8019005a 0x17ec2b78047108d 0x143c066889700a2))) (q (q (w 0x1bc00f802d0bee 0x1400c801d0002 0x1814140803280a3 0x3ac007849b0c52) (w 0x400f80510092 0xb400c8005003a 0xb60e987cc803f 0x219463186270eca)) (q (w 0x17dc00288ab1242 0x126018801f0032 0x1e22028c03100f2 0x74c3de81a7016e) (w 0x14425884109de 0xc2028c0510062 0x74c3de406f80f2 0x2f4037884100f3)))))) (q (q (q (q (q (w 0x12400c85fb00a2 0x217424f83408093 0x213c01088f280a3 0x42c47940218bee) (w 0x1fe05b824880fb 0xe4c03e884b09e2 0x6401880050042 0x1bc03c40218636)) (q (w 0x63c01080bd005a 0x17dc10f836506ba 0x189c02482eb0bf6 0x2102010c019003e) (w 0x17dc010886500de 0x2772010c0190bf6 0x270442683b50b42 0x174c4e287190ada))) (q (q (w 0xb60d38063086a 0x7c095802100a1 0x6402180050032 0x22aa010c0310002) (w 0x1dc433b85f714de 0x309c35c89e10d76 0x10e00c80210062 0x13bc0d9800500fd)) (q (w 0x642fb884f0726 0x12601080311096 0x1b14391823f06a5 0x14629a856d07a6) (w 0x197c0288b591099 0x1a3466b820306c6 0x30405887fb0c8e 0x137c13d82590092)))) (q (q (q (w 0x7c32180450f7a 0x21442fb884f06da 0x13bc00c80210366 0x10c42380311096) (w 0x11626986108087 0x24845ac85450a5d 0x1401985a1008a 0x8400c801f0bee)) (q (w 0x8602180310216 0x6400f82af1579 0x17ec0218021108e 0x401840218032) (w 0x6400f86270042 0xc623386048043 0xcb2021c5a90821 0xe4c3d780430c6a))) (q (q (w 0x840148041051a 0x6400f82af000a 0xa434e80428083 0x7c15780050042) (w 0x6400f86270032 0x1d9c00740418082 0x8401480190082 0x1ebc3ce4041800a)) (q (w 0xcf43d683930bf6 0xc2400f80290bee 0x10400c80050042 0x1401080290002) (w 0xdb40d38256800b 0x944424019859a 0x19c42f401f80c2 0x960f98bf68043))))) (q (q (q (q (w 0x1af2020c8290d2d 0x203c2758b2310ee 0x13741ad4045835a 0x1417f80248093) (w 0x1407481b480a3 0x14e07c805280c3 0x1430b846d0591 0x19e29e84fa80c7)) (q (w 0x233a037c0610d5d 0x9600282ff004a 0x62442b40798bf2 0x1e4219886d0c02) (w 0xbfc4d885f900de 0x9f4265407d800a 0xbfc2cb8543043a 0x14c362407f800a))) (q (q (w 0x18c175834d0ed2 0x231404b85af00fe 0x21b40d283250bfa 0x1f540278057119e) (w 0x1c06e888902d2 0x3bc2448c530202 0x22cc3eb823b09a6 0x1bc2fc885700fa)) (q (w 0x13e00282ff0c02 0x37412180131111 0x7cc1ee823d060a 0xf544678213036a) (w 0x24ba009c00505fe 0x158c42b88cf0b3a 0x4c46285ff045e 0x1417f84ef0366)))) (q (q (q (w 0x2d5c01b88ce8027 0x17fc0a3403789a6 0x1ed400988b3006e 0x21b402788a700c2) (w 0x1414d82128027 0x189c01840138026 0xc240f280318502 0x1842fb87ad10fa)) (q (w 0xde009804f003a 0x23b447287150081 0x231c42a87550216 0x2bc1b683fb0726) (w 0x322020c4ef034e 0x1c8438a866f0352 0x230c08584330a36 0x8c0d38041109e))) (q (q (w 0xb2c302402389de 0x11c43089170536 0x22c4455884b0ade 0xc443c85fb0046) (w 0xdc2fb82ff0502 0x4c43e804f003a 0x1c41374013800a 0x8f41614031802e)) (q (w 0x1403580590412 0x164105823c806f 0x5c018807101ea 0xde00280d5006e) (w 0x1c540f781fb0381 0x6b45b8851d04fa 0x16bc19284330972 0x226442b88cf0faa))))))) (q (q (q (q (q (q (w 0x15a42b18215118a 0xbfc009891f006e 0x1063da800500a2 0x21b2023c20900b1) (w 0x1402087b50232 0x13e56888368083 0x152029c0cf0591 0x9602080250866)) (q (w 0x240451286650bdd 0x1fac02740418206 0x1b2436686690e3a 0x17e400e404f8366) (w 0x14009805280ab 0x15e2fc802880a7 0x93a02cc0010039 0x94140801305fe))) (q (q (w 0x1418a4025800a 0x18e00282c680c3 0x3c2037c0050591 0x1417e4071800a) (w 0x1fe002830480fb 0xa6a040c0050581 0x143fa4083800a 0x22e00285aa810f)) (q (w 0xfd2046c0050479 0x144bd4095800a 0x26e00289b48133 0xa04ec005137d) (w 0x1413a4003800a 0x2a600289bc814f 0x25ca058c0050589 0x1440940b3800a)))) (q (q (q (w 0x2e6002887a816f 0x7c205ec00513b5 0x1446640c1800a 0x31600289ee8187) (w 0x21ba064c005049d 0x1401d40cb800a 0x33600288788077 0xfc2067c00513e1)) (q (w 0x144b840d1800a 0x35e002868681a7 0x272206dc0050631 0x1407440dd800a) (w 0x36600280d881bf 0xbea071c00508c1 0x1417f40e7800a 0x3ae002811881d3))) (q (q (w 0x3b2077c0050939 0x140f640ed800a 0x38600280e081e3 0x35207dc005138d) (w 0x1410a40d5800a 0x3d600280f481fb 0x39207fc0050431 0x1ac0234005800a)) (q (w 0x3540298031011a 0x158c01b403181d2 0x94152403781d2 0x4c012829e808f) (w 0x11e01280471136 0x66c31e81ff018d 0x2252029c3250206 0x14403c88a50026))))) (q (q (q (q (w 0x484002801680a3 0x17a42af838d090e 0x16bc4be861f09ca 0x3ca002c72f1216) (w 0x1e63c880e303b6 0x15a4002874b1856 0x12442fc803101aa 0x231402885af01d2)) (q (w 0xc9401b85f90f6a 0x1c2fc87b510da 0x31742e74005808e 0x313c4ef85970d26) (w 0x1f52018c16500c2 0x19b43628031063a 0x1ae4478893b0ea2 0x259c2ad86b30d6e))) (q (q (w 0x40c0cd8b390a0a 0x17b44be85af1196 0x23ec30385eb0bd2 0xc6003886d064a) (w 0x4c44c88c5012e 0xdb40128051000a 0x14a012c0470bf2 0x1b3c35d87510496)) (q (w 0x943b8876b0eda 0xdb4003886d064a 0x23142d780051196 0x11c2fc8051012e) (w 0x2c8450e40058bfa 0xab2012c79b0bda 0x12aa01bc2ef02b2 0x13f425a845102b6)))) (q (q (q (w 0x1642bc40478c0e 0x4c00282b280a3 0x1414080c8800b 0xd42002c01301d2) (w 0x215a029c323032a 0x4c17280050bf2 0x1863008005800a 0x1600983330009)) (q (w 0x14030801300a1 0x1c5411b851c800b 0x22009c6650de2 0x183c0e785c5087e) (w 0x54c046807f0c1a 0x37c58c88a901ea 0x301c00280b70092 0xa446787b5091a))) (q (q (w 0x17c00140099132 0x6a4099816f0142 0x199460c824d1326 0x40c27b8a250d8a) (w 0x21b41b681b310ae 0x2462001c8b30012 0x6440780bb02aa 0x2a400b40098e3a)) (q (w 0x3c4031401981a6 0x1804001405180e2 0x2c240314003914e 0x302414b8121023a) (w 0x30a43da808b01be 0x186219809080bf 0x22031c857064a 0x1b344788669159a)))))) (q (q (q (q (q (w 0x17a004c6c50d92 0x229c44c800300c6 0x229c300886d1166 0x17e07387b48007) (w 0x27b438b82eb0131 0x17c3ea84b90a2e 0x215c19281a309ee 0x17e00288bd06f2)) (q (w 0x17c00281fd1179 0x4da02fc8b30006 0x199428d83510126 0xc9451289010d8a) (w 0xc9402040638366 0x94c2df40419196 0x1c9448582290f2e 0x904333866500fa))) (q (q (w 0xd441a687e115ca 0x2b8c360873f0e8e 0x1042798b23009e 0xc9445e88cb096e) (w 0x93400281650366 0x1e62020c85706da 0x102027c51b124a 0x22cc42b832500c2)) (q (w 0x191c07b84308083 0x6cc177853d12de 0x2ac1dc40618972 0x1c619289850366) (w 0x25bc083837f1745 0x18617b82ef00c2 0x24ec334871d017d 0x1f636386c90d9a)))) (q (q (q (w 0xdfc35083ed0511 0x9744b7864500c2 0xbbc17b807d06a2 0x23c44858acd00e2) (w 0x12e44c284f30026 0x2b2402087d519f6 0xc9402f812b0366 0x215c46588bd1166)) (q (w 0x21b4002836d0006 0xd72001c8a70c02 0x4e041821f0c5e 0x10600b80f100dd) (w 0x10202fc0d301ae 0x7f44e1404181b2 0x248c27b8379086a 0x36c151818f0f22))) (q (q (w 0x1ed445988bd0c5e 0x33444c808301d6 0x6f40264061800a 0x2d4210879103ba) (w 0x1be07587b51066 0x2944be82650409 0x1a1448582d90316 0x1bc39087150d76)) (q (w 0x232c4438103066e 0xfdc01c80eb0f6a 0x215c44c84af0c2e 0x10446780cd0c02) (w 0x142f680830196 0xdfc16e83c080df 0x1a4c49d890b08ba 0x145c59a87170e2a))))) (q (q (q (q (w 0x1ed4465888700de 0x215c45e889901d6 0xe446780cd0c02 0x17ac04180cb0082) (w 0x1ed2020c0050c0e 0x102037c0eb033a 0x184459806f09ee 0x2f42020c003114e)) (q (w 0x214210879103ba 0x1c740c58833016a 0x18843b8876f0d0a 0x3ac3da8103066e) (w 0x1ed40ce89c300ba 0xde4174843301d6 0x215c44c88b3117a 0x18446780cd0c02))) (q (q (w 0x22cc02084f7000a 0x23a020c003114e 0x12426e84cd087e 0x6411880690166) (w 0x18bc10f80830c02 0x261444c40498026 0xc6c0e584f70092 0x1ed4459801301b6)) (q (w 0x1ed2024c7d501d6 0x12446780eb0226 0x10400188a71166 0x1445e400380aa) (w 0xf04342865c8083 0x1c1c5c282670402 0x15b412880a3086a 0x12ec43183570726)))) (q (q (q (w 0xdb427784790966 0x6b44658535059a 0x45c43683250faa 0x10408b82730006) (w 0xc9406687d5035a 0x444c800310da 0x23406740498006 0xfe41d14055864e)) (q (w 0x170c14185670e0a 0x2d1c1a482590416 0x10d4175808d009e 0x584035879100be) (w 0x6b4192813500aa 0x3343ea886d118a 0xc02484ef08f2 0xc00088990f6a))) (q (q (w 0xffc3524049919e 0x146c1448c5b09f2 0x90413089011206 0xc940d9814b00c6) (w 0x232c43689590f1a 0x42c166836d09de 0xd8a024c0030092 0xbac2ff88c50656)) (q (w 0x226442b80e1019e 0x13bc000886d0f6a 0x13202ac0490006 0x5c017815f0466) (w 0x27423783930ada 0x33445e812b0946 0x3fc23c857900a2 0x23400c402f800a)))))))) (q (q (q (q (q (w 0xba00cc207041a 0x218c1398421095e 0xb6c0e6831b020a 0x21b40d9812b09de) (w 0x11e42bc8019019a 0xe460040198006 0x1c0c09386910e6a 0x2741c9856d008a)) (q (w 0x6c438a84a306ae 0x13bc29a801901f2 0x22f446588870256 0x15e406687d510da) (w 0x1442b800308f2 0x12446788571a32 0x20410d401980aa 0xc3452b8c0f014e))) (q (q (w 0x10843b986150466 0x145c28d88b9095e 0x1eb40c183cf0e2a 0x3042d4832500a2) (w 0x17dc27782af0c4e 0xbe00280cd0006 0x21c25783450a2d 0x1f4c6358325035a)) (q (w 0xbc461886b0f66 0x1642fb84ef019a 0xbe00184790032 0x1f3445f800902d5) (w 0x7dc4988325144a 0xdb42fb84ef0182 0x28cc001810b059a 0x7dc4354009819a)))) (q (q (q (w 0xc01780091186 0x1852004c0190bee 0x108452b8221014e 0x146c1198073095e) (w 0x22e40d682550a2e 0xf3c07387150f8a 0x7dc19282af0f4a 0xac442e889718d2)) (q (w 0x6402c84ef0012 0x10a004c00308f2 0x3c12282af0c4e 0x1cd42f58ade805f) (w 0x295c2d688af028a 0xb4210877b0466 0x14d42b6839308aa 0x318c1b6884d0f7a))) (q (q (w 0xabc0668a330bf6 0x914002800309de 0x11e402c8009005e 0x2400780030032) (w 0x64001847900b2 0x2e407880d08013 0x2a2c1394019800a 0x4c0d3831b020a)) (q (w 0x33446787d50c5e 0x2407587b50106 0x187400140138006 0x12bc06240138026) (w 0xc6c1e787150a2e 0x36c10f818f06ba 0x18d414684ef0106 0xb61a180650686))))) (q (q (q (q (w 0x20c06284690161 0x334011402f8682 0xb416685f7005e 0x127c14c88968047) (w 0x296407584790046 0x8e00480130006 0x164007802f0489 0xc004801308f2)) (q (w 0xddc04440098046 0x17a441085d90a72 0x242c3a88955133a 0x1c5c38a871b0e4a) (w 0xdbc28d804f0b6e 0x6b4219857100b6 0x10406688cb0faa 0xdb400485c909de))) (q (q (w 0xc4368325059a 0x25642e6878c801f 0xc27781b30216 0x2262009c3250012) (w 0x3e0018001001e 0x12bc01d825900cd 0x1c5427585170d7a 0xebc01a842f0d8a)) (q (w 0x384277803d0ad6 0x221c46587d51a32 0x242e48639017a 0x3c42b886d0082) (w 0xc00088990006 0x241ea8002801f 0x8c00c87ac8047 0x1da00cc00f0bee)))) (q (q (q (w 0x172400180190026 0x4e00785f70012 0x3c00983d518c5 0xac2009c0030012) (w 0x1b4007401987aa 0x4c00184790012 0x7c1be8938801f 0x23b44e0819308fe)) (q (w 0x1c5c38a87190e4a 0x42c21982e90a36 0x69c46585c909de 0x4e00280cd0faa) (w 0x17fc082803f1189 0x4c42b809b015a 0x10406687d5034e 0x3ac00480030f6a))) (w 0x13801e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,1835094),(2,229),(3,15101075511),(4,15033303137),(5,14631420108),(6,1153045214363582679),(7,15033958497),(8,15101305038),(9,136354475974753),(10,8892344075504718643415),(11,9798992004),(12,954825249919787092),(13,136354543149270),(14,16711860310),(16,123709420126272),(18,4058752127206357917734),(19,1013428127551135879),(20,14362001432),(21,13577312604388730609681),(24,519992667286885271270472531156709870592025),(25,125359426814007),(27,1878036782701273117),(29,17181671598),(32,2031716),(35,229254281994269),(37,32039153918684608174850087),(41,1441187618577842205),(43,16710811672),(58,16644841665),(60,9150598489237781422096),(61,1117018067014697142),(64,12684927125),(65,1581245),(70,1548462),(74,140753596350652),(75,136354877808745),(79,1720437186975424577),(83,16040566951),(87,3468379716619109343251),(94,17181614237),(96,136905372467264),(97,16175079581),(99,69952773377026010453851045877095014422),(102,1745053),(110,123709488275609),(111,14295441557),(112,12281454625),(115,1286297),(118,140754200215638),(119,12617719955),(120,1351813),(122,12617719941),(125,123709823819929),(126,15637618825),(146,1441187618577842201),(150,911231467481445198121057140781),(188,16644841536),(198,10330469431197724491796),(215,1085492869623111893),(237,1117010915356762244),(245,1117016417613045964),(247,96768164659336),(250,15033172055),(252,16644759606),(263,74962293160181413770354848),(264,1116978479695929377),(273,132506252320956),(278,16644759654),(282,140754200436952),(285,123709488275589),(289,16174686383),(316,116560447070262),(344,14227914836),(370,117661972742198),(384,136905372737751),(404,16107888752),(438,1491011),(496,484580867950477526198262923972349360717860),(571,1013428677709955220),(573,1000352269719158944142620622877),(700,16644751572),(728,1612350795918622799),(801,423386195876323335),(834,3547423),(871,3547457),(914,3416421),(919,3383655),(924,1085495068646285488),(936,3481969),(947,712759),(1000,125358688600164),(1016,4169428086951623770150),(1040,279807395833728110513388732462),(1057,67),(1086,16711950549),(1098,131955623329879),(1105,1531279404348096532),(1110,107598382910851810972704773),(1124,210014103412795),(1143,111225344864161882050142253),(1144,3383607),(1149,1720442135448969278),(1150,1002816059063645395572853194758),(1157,3383679),(1181,3416405),(1183,4169428086951623835713),(1236,1860038328989499414),(1346,77380144848943670346776751),(1382,1396149973036507155),(1437,1396161518579933209),(1438,130307430326404),(1440,3456759802610970293228846808983953707041439748),(1487,120960776315013),(1547,175926223011865),(1557,13577312605488242237457),(1577,123709488275652),(1661,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1724041862b0129 0x3c0048013000a 0xc0008018801f 0xa004c00f0012) (w 0x22f2001c00903ea 0x22ec001889d0602 0x21f43e84009800a 0xc00484790082)) (q (w 0x9c00b4009800a 0x88c07a80ef0016 0x2e248862d001a 0x44307843b1509) (w 0x53a006c08d0c5a 0x7bc078808103b6 0x1ce42f180fd014e 0x540f585230b46))) (q (q (w 0x234121800d041e 0x17e4467862d0016 0x1ed2005c0030922 0xa400587b30602) (w 0x140d7400b8006 0x23c459d88a2801b 0x63433386651276 0x226406187d519f6)) (q (w 0x17e40958103001a 0x26001800b0012 0x1c00480c110d9 0x17e40fc40078006) (w 0x3b44534007800e 0x1e001862d000e 0x1e00383291149 0x11dc3088b9f1679)))) (q (q (q (w 0x37c24b862d0036 0x1ed423c8003000a 0x226400080068013 0x1a004c0070012) (w 0x23f423d400b8ece 0x2bc32186c50cca 0x140c082832b1352 0x2f412c87d50422)) (q (w 0x6c2bc886d0076 0x11e4001862d00ea 0x2444388cb0256 0x17ec13c4009800e) (w 0x18cc11a84950016 0x2600180070012 0x2e002803305c9 0xc43e8009119d))) (q (q (w 0x1e0048007112a 0x263da80e70fa9 0x14a006c0050065 0x30ac14387570d9e) (w 0x1c2d78079001f 0x2082008c0030922 0x11c3a8802b006e 0x16dc2da86c70d96)) (q (w 0x1c143800f00a6 0x210c00882b100f2 0x3406e80410922 0x1c02085710006) (w 0x2600488570f6a 0x15c00486010051 0x314c59e86168013 0x3600284d30476))))) (q (q (q (q (w 0x226401880c70ed5 0x305c14282eb001a 0xdb40cd8103024a 0x7fc001850f1196) (w 0x215c19285af004a 0x22b45a0400d800e 0x181c09683e11042 0x16c447d88c90bda)) (q (w 0x242c3928751159a 0x1b1c36588f10e5e 0x940ff800d0d8a 0xdb400385af0a6a) (w 0x215c19288cb117a 0x15c4004822d000a 0x180400288bd000e 0x7445340098bf2))) (q (q (w 0x5e400140098012 0x2401085f90012 0x21f403d40098006 0x14001800908f2) (w 0x11e40058002801b 0xa005c00d0012 0x23bc025400d81f6 0x56c0ac82651042)) (q (w 0x1a143a881870316 0x1fc43b8876d0732 0x25c2d7809f127e 0x232c1668007118a) (w 0x1f5407088bd110e 0x5e41958503019a 0x134c00687b5020a 0xc00088990016)))) (w 0x2c2ff80050012 0xb0bf6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h79 h92 h100 h122 h123 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u37 Z1962 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z291,Z4090,Z291,Z291⟩,Z1191,(R (R Z2194 u44 44) u59 59),Z3463⟩,⟨(R u15 Z517 15),Z1529,(R u15 Z2400 15),Z3719⟩,⟨Z723,Z1732,Z2686,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4029 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),Z2011,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R Z2273 u100 100),Z3545⟩,⟨Z547,Z1558,Z2469,Z3764⟩,⟨(R u15 Z786 15),Z1809,(R u126 Z2790 126),Z3926⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),Z2051,Z3321⟩,⟨⟨Z473,Z4149,Z473,Z473⟩,Z1331,(R Z2353 u62 62),Z3603⟩,⟨Z598,(R (R Z1605 u79 79) u127 127),(R Z2567 u58 58),Z3817⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),Z2838,Z3947⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4070,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3412⟩,⟨Z497,Z1470,(R u126 Z2375 126),Z3661⟩,⟨(R (R Z665 u69 69) u79 79),Z1656,(R Z2616 u59 59),Z3868⟩,⟨Z901,(R u37 Z1911 37),Z2908,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u37 Z1972 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u15 Z308 15),(R Z4098 u60 60),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1205 u20 20),Z2250,Z3491⟩,⟨Z521,Z1538,Z2413,Z3735⟩,⟨(R u15 Z748 15),(R Z1760 u100 100),(R Z2697 u100 100),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),Z2020,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z437 65),Z4133,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3564⟩,⟨(R Z564 u79 79),(R u63 Z1562 63),Z2482,Z3780⟩,⟨Z791,(R u36 Z1822 36),(R u126 Z2797 126),Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R Z2058 u100 100),Z3327⟩,⟨⟨Z477,Z4155,Z477,Z477⟩,(R (R Z1339 u89 89) u122 122),(R u126 Z2358 126),Z3616⟩,⟨(R Z612 u92 92),(R Z1627 u28 28),Z2586,Z3825⟩,⟨Z823,(R u101 Z1892 101),Z2859,Z3952⟩⟩,⟨⟨⟨Z173,Z4074,Z173,Z173⟩,(R u21 Z1143 21),Z2156,Z3434⟩,⟨Z501,(R (R Z1496 u89 89) u125 125),(R u63 Z2385 63),Z3668⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),Z2647,Z3882⟩,⟨Z920,(R u101 Z1933 101),(R u57 Z2923 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u101 Z1986 101),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,Z1216,Z2256,Z3505⟩,⟨Z528,(R u126 Z1542 126),Z2437,Z3749⟩,⟨(R u15 Z778 15),(R u36 Z1771 36),(R u37 (R u21 Z2720 21) 37),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),Z2026,(R u126 Z3306 126)⟩,⟨⟨Z462,Z4137,Z462,Z462⟩,Z1288,Z2330,Z3572⟩,⟨(R Z587 u44 44),(R u63 (R u15 Z1569 15) 63),Z2486,Z3786⟩,⟨Z795,(R u36 Z1837 36),Z2812,Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),Z3337⟩,⟨Z484,(R (R Z1363 u28 28) u59 59),Z2366,Z3620⟩,⟨(R Z616 u92 92),(R (R Z1631 u28 28) u64 64),(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨Z830,(R u101 Z1898 101),(R Z2881 u64 64),Z3956⟩⟩,⟨⟨⟨Z181,Z4082,Z181,Z181⟩,(R u85 Z1157 85),(R (R Z2166 u105 105) u122 122),Z3445⟩,⟨Z505,Z1506,(R u15 Z2389 15),Z3707⟩,⟨Z694,(R u101 (R u65 Z1698 65) 101),(R u36 Z2659 36),Z3886⟩,⟨Z925,(R u101 Z1937 101),(R u57 Z2927 57),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R Z1036 u92 92),(R u101 Z1996 101),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z403,(R Z4121 u60 60),Z403,Z403⟩,Z1222,Z2265,Z3521⟩,⟨Z532,Z1547,(R Z2459 u64 64),Z3760⟩,⟨(R u15 Z782 15),Z1782,Z2765,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u85 Z1069 85),Z2031,(R Z3315 u127 127)⟩,⟨⟨Z469,Z4143,Z469,Z469⟩,(R (R Z1311 u28 28) u58 58),Z2342,Z3578⟩,⟨(R (R Z591 u28 28) u44 44),(R u63 (R u15 Z1573 15) 63),(R Z2562 u58 58),Z3792⟩,⟨Z815,(R (R u36 Z1843 36) u44 44),(R u63 Z2823 63),Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2117,Z3352⟩,⟨Z491,(R Z1367 u59 59),Z2370,Z3653⟩,⟨(R u15 Z621 15),Z1648,Z2604,Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R Z2885 u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z262,Z4086,Z262,Z262⟩,(R u85 Z1170 85),Z2170,Z3454⟩,⟨Z512,Z1517,(R u63 Z2394 63),Z3713⟩,⟨Z702,(R u36 Z1726 36),Z2677,Z3899⟩,⟨Z934,Z1958,(R u123 (R u121 Z3028 121) 123),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z957 u20 20),(R u37 Z1969 37),(R u123 Z3086 123)⟩,⟨⟨(R Z298 u69 69),Z4095,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨(R u15 Z518 15),(R u126 Z1530 126),(R u63 (R u15 Z2401 15) 63),Z3721⟩,⟨(R u15 Z734 15),Z1755,Z2688,Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R u36 Z2016 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,(R Z2274 u100 100),Z3546⟩,⟨Z548,(R u15 Z1559 15),Z2470,Z3775⟩,⟨(R u15 Z787 15),(R Z1813 u100 100),(R u126 Z2793 126),Z3927⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),Z2052,Z3322⟩,⟨⟨Z474,Z4150,Z474,Z474⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2354 u62 62),Z3613⟩,⟨Z604,Z1606,Z2579,Z3820⟩,⟨Z820,(R u101 Z1889 101),Z2839,Z3948⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4071,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1140 21),(R Z2142 u58 58),Z3417⟩,⟨Z498,(R u85 Z1475 85),Z2377,Z3663⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1657 u92 92),(R Z2618 u59 59),Z3875⟩,⟨Z903,(R u37 Z1912 37),Z2909,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u37 Z1974 37),(R u126 Z3199 126)⟩,⟨⟨(R Z323 u5 5),Z4114,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1213,Z2252,Z3495⟩,⟨Z522,(R u126 Z1539 126),(R (R Z2432 u79 79) u127 127),Z3742⟩,⟨(R u15 Z749 15),(R Z1761 u100 100),(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R u126 Z3303 126)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2299,Z3566⟩,⟨Z565,(R u63 (R u15 Z1563 15) 63),Z2483,Z3782⟩,⟨Z792,(R u36 Z1824 36),Z2802,Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R Z2059 u100 100),Z3328⟩,⟨⟨Z478,(R Z4156 u60 60),Z478,Z478⟩,(R (R Z1340 u92 92) u122 122),Z2359,Z3617⟩,⟨Z613,(R (R Z1628 u28 28) u64 64),(R (R Z2588 u113 113) u122 122),Z3826⟩,⟨(R Z825 u79 79),(R u101 Z1894 101),Z2862,Z3953⟩⟩,⟨⟨⟨Z175,Z4075,Z175,Z175⟩,(R u21 Z1144 21),Z2158,Z3436⟩,⟨Z502,Z1500,(R u15 Z2386 15),Z3670⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),Z2648,Z3883⟩,⟨Z922,(R u101 Z1934 101),(R u57 Z2924 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 Z1987 101),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z372,Z4118,Z372,Z372⟩,Z1217,Z2259,Z3506⟩,⟨(R u15 Z529 15),(R u126 Z1544 126),(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨(R u15 Z779 15),(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u36 Z2028 36),Z3307⟩,⟨⟨Z463,(R Z4138 u60 60),Z463,Z463⟩,Z1296,Z2333,Z3574⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1570 15),Z2487,Z3787⟩,⟨Z796,(R (R u36 Z1839 36) u44 44),Z2813,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u57 Z2074 57),Z3339⟩,⟨Z486,(R (R Z1364 u28 28) u59 59),(R u126 Z2367 126),Z3642⟩,⟨(R Z617 u92 92),(R (R Z1632 u28 28) u64 64),Z2594,Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2882,Z3957⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u85 Z1166 85),(R (R Z2167 u105 105) u122 122),Z3449⟩,⟨Z506,Z1511,(R u63 Z2390 63),Z3708⟩,⟨Z697,Z1712,(R (R Z2669 u20 20) u60 60),Z3895⟩,⟨Z927,(R u101 Z1938 101),(R u57 Z2928 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4025 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u101 Z1997 101),(R u63 Z3231 63)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,Z1223,Z2268,Z3522⟩,⟨Z541,Z1553,(R (R Z2460 u44 44) u64 64),Z3761⟩,⟨(R u15 Z783 15),Z1785,Z2766,Z3923⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1073 85),Z2045,Z3317⟩,⟨⟨Z470,Z4144,Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3579⟩,⟨Z592,Z1580,(R Z2563 u58 58),Z3800⟩,⟨Z816,(R (R u36 Z1844 36) u44 44),(R u63 Z2824 63),Z3944⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u21 Z1130 21),Z2135,Z3384⟩,⟨Z492,(R (R Z1388 u89 89) u92 92),(R u126 Z2371 126),Z3654⟩,⟨(R u15 Z622 15),(R Z1653 u92 92),Z2607,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2897,Z3983⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,Z1180,Z2181,Z3456⟩,⟨(R u15 Z513 15),(R Z1524 u62 62),(R u15 Z2395 15),Z3715⟩,⟨Z709,(R u36 Z1727 36),Z2680,Z3902⟩,⟨Z936,(R u37 Z1959 37),(R u123 (R u121 Z3029 121) 123),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u20 20),(R u37 Z1970 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,Z1197,(R Z2196 u59 59),Z3467⟩,⟨(R u15 Z519 15),(R u126 Z1533 126),(R u63 (R u15 Z2402 15) 63),Z3722⟩,⟨(R u15 Z746 15),Z1758,Z2691,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4031 u20 20) u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u36 Z2017 36),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,Z1232,Z2276,Z3551⟩,⟨(R Z559 u79 79),(R u63 Z1560 63),Z2474,Z3776⟩,⟨Z789,(R Z1814 u100 100),(R u126 Z2794 126),Z3929⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1081 21),Z2053,Z3323⟩,⟨⟨Z475,(R Z4151 u60 60),Z475,Z475⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2355 u62 62),Z3614⟩,⟨Z606,Z1614,Z2580,Z3823⟩,⟨Z821,(R u101 Z1890 101),Z2842,Z3950⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨Z499,(R u85 Z1481 85),Z2382,Z3665⟩,⟨Z671,(R Z1658 u92 92),(R Z2619 u59 59),Z3880⟩,⟨(R Z904 u20 20),(R u37 Z1913 37),Z2910,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1983,(R u126 Z3200 126)⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1214,Z2253,Z3500⟩,⟨(R u15 Z524 15),Z1540,(R (R Z2434 u79 79) u127 127),Z3746⟩,⟨(R u15 Z750 15),Z1765,(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u36 Z2023 36),(R u126 Z3304 126)⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3569⟩,⟨Z576,(R u15 Z1565 15),Z2484,Z3783⟩,⟨Z793,(R u36 Z1828 36),Z2806,Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z3331⟩,⟨⟨Z479,(R Z4157 u60 60),Z479,Z479⟩,Z1341,(R u126 Z2361 126),Z3618⟩,⟨(R Z614 u92 92),(R (R Z1629 u28 28) u64 64),(R (R Z2589 u113 113) u122 122),Z3827⟩,⟨(R Z826 u79 79),(R u101 Z1895 101),Z2869,Z3954⟩⟩,⟨⟨⟨Z178,(R Z4076 u60 60),Z178,Z178⟩,(R u21 Z1145 21),Z2161,Z3437⟩,⟨Z503,Z1501,Z2387,Z3680⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),(R u36 Z2650 36),Z3884⟩,⟨Z923,(R u101 Z1935 101),(R u57 Z2925 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1988 101),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z400,Z4119,Z400,Z400⟩,Z1219,Z2261,Z3517⟩,⟨(R u15 Z530 15),(R u126 Z1545 126),(R Z2457 u44 44),Z3758⟩,⟨(R u15 Z780 15),(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u36 Z2029 36),Z3308⟩,⟨⟨Z465,Z4141,Z465,Z465⟩,Z1305,Z2336,Z3575⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 Z1571 63),(R u57 Z2490 57),Z3789⟩,⟨Z797,(R (R u36 Z1840 36) u44 44),(R u63 Z2814 63),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u57 Z2076 57),Z3341⟩,⟨Z488,(R (R Z1365 u28 28) u59 59),Z2368,Z3649⟩,⟨Z618,Z1635,Z2598,Z3831⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4084,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1168 85),(R (R Z2168 u105 105) u122 122),Z3451⟩,⟨Z507,Z1512,(R u15 Z2391 15),Z3710⟩,⟨Z698,(R u36 Z1723 36),Z2674,Z3896⟩,⟨Z929,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u101 Z1998 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,Z1225,(R Z2270 u100 100),Z3524⟩,⟨Z542,Z1554,(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨(R u15 Z784 15),Z1791,(R Z2777 u62 62),Z3924⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3318⟩,⟨⟨Z471,(R Z4145 u60 60),Z471,Z471⟩,(R Z1313 u58 58),Z2347,Z3591⟩,⟨Z593,Z1584,(R Z2565 u58 58),Z3810⟩,⟨Z817,(R u37 Z1873 37),(R u63 Z2826 63),Z3945⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),Z3390⟩,⟨Z495,(R u21 Z1449 21),(R u126 Z2372 126),Z3656⟩,⟨(R Z643 u5 5),(R Z1654 u92 92),Z2613,Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),Z2906,Z3984⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨Z515,(R Z1525 u62 62),(R u63 (R u15 Z2398 15) 63),Z3716⟩,⟨Z719,(R u36 Z1728 36),Z2682,Z3903⟩,⟨Z953,(R u37 Z1960 37),(R u123 (R u121 Z3039 121) 123),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u15 Z305 15),(R Z4097 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1202,(R Z2218 u105 105),Z3488⟩,⟨Z520,(R u126 Z1536 126),Z2409,Z3724⟩,⟨(R u15 Z747 15),(R Z1759 u100 100),(R Z2694 u100 100),Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),Z2019,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3563⟩,⟨(R Z560 u79 79),(R u15 Z1561 15),Z2480,Z3778⟩,⟨Z790,(R u36 Z1821 36),(R u126 Z2796 126),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1082 21),Z2057,Z3325⟩,⟨⟨Z476,Z4154,Z476,Z476⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2356,Z3615⟩,⟨Z609,Z1620,Z2583,Z3824⟩,⟨Z822,(R u101 Z1891 101),(R Z2858 u127 127),Z3951⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R u21 Z1142 21),Z2154,Z3433⟩,⟨Z500,(R u85 Z1487 85),Z2383,Z3666⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),Z3881⟩,⟨(R Z906 u20 20),(R u101 Z1932 101),Z2911,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R u101 Z1985 101),(R u126 Z3204 126)⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,Z1215,Z2255,Z3501⟩,⟨(R u15 Z525 15),(R u126 Z1541 126),Z2435,Z3747⟩,⟨Z777,(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),Z2025,(R u126 Z3305 126)⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,(R u57 Z1251 57),Z2329,Z3570⟩,⟨(R Z586 u28 28),(R u63 Z1566 63),Z2485,Z3784⟩,⟨Z794,(R u36 Z1831 36),(R u63 Z2811 63),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u57 Z2067 57),Z3333⟩,⟨⟨Z480,(R Z4162 u60 60),Z480,Z480⟩,Z1358,(R u126 Z2365 126),Z3619⟩,⟨(R Z615 u92 92),(R Z1630 u64 64),(R (R Z2591 u113 113) u122 122),Z3828⟩,⟨(R Z827 u79 79),(R u101 Z1896 101),(R Z2880 u64 64),Z3955⟩⟩,⟨⟨⟨Z179,Z4081,Z179,Z179⟩,(R u85 Z1156 85),(R (R Z2164 u105 105) u122 122),Z3439⟩,⟨Z504,Z1503,(R u63 Z2388 63),Z3686⟩,⟨Z690,(R u101 (R u65 Z1692 65) 101),(R u36 Z2653 36),Z3885⟩,⟨Z924,(R u101 Z1936 101),(R u57 Z2926 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u101 Z1995 101),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,Z1221,Z2262,Z3519⟩,⟨(R u15 Z531 15),(R u126 Z1546 126),(R (R Z2458 u44 44) u64 64),Z3759⟩,⟨(R u15 Z781 15),(R u36 Z1775 36),Z2753,Z3921⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u85 Z1068 85),(R u36 Z2030 36),Z3309⟩,⟨⟨Z466,Z4142,Z466,Z466⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3577⟩,⟨(R (R Z590 u28 28) u44 44),(R u63 (R u15 Z1572 15) 63),Z2541,Z3791⟩,⟨Z814,(R (R u36 Z1842 36) u44 44),(R u63 Z2815 63),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u57 Z2080 57),Z3351⟩,⟨Z489,(R (R Z1366 u28 28) u59 59),(R u126 Z2369 126),Z3652⟩,⟨(R u15 Z619 15),Z1646,Z2601,Z3832⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R Z2884 u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z261,Z4085,Z261,Z261⟩,(R u85 Z1169 85),(R Z2169 u122 122),Z3452⟩,⟨Z510,Z1514,(R u63 (R u15 Z2392 15) 63),Z3712⟩,⟨Z700,(R u36 Z1724 36),Z2675,Z3898⟩,⟨Z932,(R u101 Z1941 101),(R u123 (R u121 Z3027 121) 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4027 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u92 92),(R u101 Z1999 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,(R Z2271 u100 100),Z3525⟩,⟨Z546,(R u63 Z1557 63),Z2465,Z3763⟩,⟨(R u15 Z785 15),Z1808,(R Z2778 u62 62),Z3925⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4047 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z2047,Z3319⟩,⟨⟨Z472,Z4148,Z472,Z472⟩,(R (R Z1314 u28 28) u58 58),(R Z2352 u62 62),Z3602⟩,⟨Z596,(R (R Z1603 u79 79) u127 127),(R Z2566 u58 58),Z3816⟩,⟨Z818,(R u37 Z1875 37),Z2829,Z3946⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4069,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1132 21),(R (R Z2140 u44 44) u58 58),Z3410⟩,⟨Z496,(R u21 Z1452 21),(R u126 Z2374 126),Z3658⟩,⟨Z651,(R Z1655 u92 92),(R Z2615 u59 59),Z3866⟩,⟨Z883,(R u37 Z1910 37),Z2907,Z3985⟩⟩,⟨⟨⟨Z288,Z4089,Z288,Z288⟩,Z1190,(R (R Z2193 u44 44) u59 59),Z3460⟩,⟨Z516,Z1527,(R u63 Z2399 63),Z3718⟩,⟨Z720,Z1729,Z2684,Z3904⟩,⟨Z954,(R u37 Z1961 37),(R u123 (R u121 Z3040 121) 123),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
