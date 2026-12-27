import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2064491) (lf 155653) (lf 155653)) (lf 1433647) (lf 5302181903) (lf 2056403)) (node (lf 113261375783055) (lf 103366241173652) (lf 51682885648406) (lf 3178789)) (node (lf 100065692762246) (lf 35738356244535) (lf 123710025113761) (lf 98966515908636)) (node (lf 95119098552453) (lf 56630687948871) (lf 1941739) (lf 15772074038))) (node (node (lf 4630585349) (lf 16040452239) (lf 12396644407632502292496) (lf 16980598971)) (node (lf 10403111059) (lf 1107986125593821334) (lf 14564384981) (lf 3326257)) (node (lf 3394345040695296950284) (lf 35738356260913) (lf 468429893160960036) (lf 12214255651)) (node (lf 100617059377319) (lf 13356277897) (lf 139104127590573) (lf 14362001475))) (node (node (lf 4764803079) (lf 97318390276241) (lf 16174948497) (lf 1153058960070918334)) (node (lf 5704425477) (lf 9224227824150620029082) (lf 53332555816989) (lf 3244363)) (node (lf 4362346525) (lf 1153027620231151792) (lf 495453140528414790) (lf 1597608)) (node (lf 1044931881915957412) (lf 876621) (lf 16040911055) (lf 117661971955796))) (node (node (lf 1188959098322862084) (lf 92484965266054652776169490) (lf 51132995625029) (lf 3187075)) (node (lf 1237015) (lf 106115557138605) (lf 15101321435) (lf 3277179)) (node (lf 106113677893777) (lf 46734412128261) (lf 132506789404901) (lf 123157382692916)) (node (lf 3288703013) (lf 6241787981) (lf 132507192107185) (lf 126458870415456)))) (node (node (node (lf 548883) (lf 4228243495) (lf 16040714439) (lf 1728691)) (node (lf 2951695233922430500872) (lf 1499191) (lf 119311441748119) (lf 3162407)) (node (lf 1476558856) (lf 4362592303) (lf 1153045214564843680) (lf 13087506460)) (node (lf 125905424130181) (lf 14430101703) (lf 1941613) (lf 13087801408))) (node (node (lf 10000343173) (lf 62126769446959) (lf 14027448465) (lf 141304224653501)) (node (lf 14161240211) (lf 4228358203) (lf 1794139) (lf 3350935)) (node (lf 103914654638229) (lf 35738289143856) (lf 130307766132933) (lf 14227767331)) (node (lf 127005875314855) (lf 14564253833) (lf 9298226494919463764140) (lf 15301640259))) (node (node (lf 10134560903) (lf 106114751733905) (lf 6107603027) (lf 17249050865)) (node (lf 83418980840616371454885892) (lf 33539064504349) (lf 51132995575837) (lf 3178833)) (node (lf 794657) (lf 1153027620096835744) (lf 495452590436827174) (lf 15302197348)) (node (lf 1044931881915941000) (lf 1695949) (lf 8855513644349823500462) (lf 14227955796))) (node (node (lf 9731907717) (lf 12550856883) (lf 50583239802900) (lf 3260675)) (node (lf 188423) (lf 139101174472877) (lf 14967070935) (lf 98965710602256)) (node (lf 105563922071696) (lf 11953940561512599404548) (lf 132506789404841) (lf 15772057652)) (node (lf 7315234853) (lf 7315497029) (lf 9445818464107209818288) (lf 16913268832)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 16040714383) (lf 2023607)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 118211661586583) (lf 3326247)) (node (lf 10404369013426366930962) (lf 12953575611) (lf 6913040483) (lf 125354795368476)) (node (lf 810742502202318980) (lf 14430036103) (lf 13429720636300764741676) (lf 125357211287616))) (node (node (lf 11074183301) (lf 62126769446929) (lf 15101206733) (lf 139105000063164)) (node (lf 3556941843) (lf 8254906427) (lf 8255168603) (lf 3293509)) (node (lf 6375858209) (lf 35738154827808) (lf 1062977070778040484) (lf 15435874339)) (node (lf 127005338427527) (lf 14564237449) (lf 13503521126143666798638) (lf 876611))) (node (node (lf 13355835527) (lf 8855301943827497320616) (lf 14430150867) (lf 17248952513)) (node (lf 99516339626117) (lf 11658630518499585654812) (lf 53332690034775) (lf 3342685)) (node (lf 2214830097) (lf 680003) (lf 9076843046387410583718) (lf 16107503728)) (node (lf 10994736881380318609442) (lf 1695939) (lf 62129856716849) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 1482805) (lf 117112149942421) (lf 3178761)) (node (lf 5838659591) (lf 139100905971869) (lf 53332690051153) (lf 116557896908816)) (node (lf 417827) (lf 15369674949) (lf 15638241449) (lf 12214362166)) (node (lf 15906250925) (lf 15906480325) (lf 811059) (lf 131956697071716)))) (node (node (node (lf 106662426886276) (lf 11745419407) (lf 62128917192781) (lf 2056315)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 9076770979996205891734) (lf 3260715)) (node (lf 119859250954395) (lf 12819325111) (lf 55531981545509) (lf 131951865233436)) (node (lf 56628540203047) (lf 127008023044231) (lf 139104396091597) (lf 131954281152576))) (node (node (lf 1105927) (lf 132503030849705) (lf 123709085556881) (lf 17248805055)) (node (lf 1946329093) (lf 16845873339) (lf 14698569883) (lf 3293511)) (node (lf 423372451980984342) (lf 141300197744817) (lf 1892455) (lf 12080971828)) (node (lf 1035927981531652230) (lf 1044953874094915720) (lf 132507192058031) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14430134419) (lf 141304224555201)) (node (lf 810733704834072708) (lf 139101174472891) (lf 6510338127) (lf 3342703)) (node (lf 4362346513) (lf 1728707) (lf 62129454243941) (lf 12080144436)) (node (lf 1925295) (lf 1925339) (lf 508967238012370992) (lf 15772336214))) (node (node (lf 918828891648401540) (lf 29140413874196) (lf 117112082825364) (lf 3326217)) (node (lf 5838921751) (lf 9298023808194401632412) (lf 53332622934048) (lf 15771762704)) (node (lf 55528894275589) (lf 125907840311429) (lf 893035) (lf 123157516910646)) (node (lf 12684992653) (lf 5436465223) (lf 2023651) (lf 131956831289446))))) (node (node (node (node (node (lf 548869) (lf 2064619) (lf 548869) (lf 548869)) (lf 3288719399) (lf 7449862223) (lf 2056371)) (node (lf 113261375774854) (lf 99517749035156) (lf 47834259308566) (lf 3195173)) (node (lf 117657878806662) (lf 4362592315) (lf 1153045214564909264) (lf 100066027552796)) (node (lf 125905692598437) (lf 56630687883271) (lf 1958123) (lf 131953610063926))) (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 12396716465226540220432) (lf 2056411)) (node (lf 12013723795) (lf 1107989974220062870) (lf 15101272279) (lf 3277107)) (node (lf 88521223397525) (lf 35738356260897) (lf 486444291670442020) (lf 12885426211)) (node (lf 96218610196615) (lf 14564335815) (lf 139104127393965) (lf 14362894422))) (node (node (lf 2617434119) (lf 132503030833321) (lf 132506252353681) (lf 1153058959534047422)) (node (lf 5704687637) (lf 1548349) (lf 53332555767885) (lf 3260747)) (node (lf 6509830173) (lf 1153027620231151776) (lf 495453140528414758) (lf 14228455508)) (node (lf 8560081976655523119240) (lf 876623) (lf 16040911023) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 12282405043) (lf 46734814781461) (lf 3195139)) (node (lf 188435) (lf 106115557138589) (lf 123710025162959) (lf 85771570872336)) (node (lf 123705863938193) (lf 55530505150469) (lf 15638257893) (lf 125356405981236)) (node (lf 4094042157) (lf 7315529805) (lf 9445818464107210014928) (lf 15033262176)))) (node (node (node (lf 9518817198302440767492) (lf 3154436111) (lf 13893165199) (lf 1126035161941164210)) (node (lf 2951695242168969052168) (lf 34638307581975) (lf 122610110881991) (lf 3211559)) (node (lf 2147663880) (lf 4228341815) (lf 9445746397715736690848) (lf 116558702215196)) (node (lf 99517413499013) (lf 15503843527) (lf 62129722662989) (lf 116561118134336))) (node (node (lf 11074084997) (lf 62125695688721) (lf 132506252353743) (lf 140754468946156)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 6376104027) (lf 3178821)) (node (lf 846764701413228692) (lf 35738289143840) (lf 130307766132901) (lf 14362001443)) (node (lf 127004935774343) (lf 15637995657) (lf 1957999) (lf 15302418532))) (node (node (lf 11208302727) (lf 132504104607913) (lf 5704933395) (lf 17249050849)) (node (lf 99516339626131) (lf 35738221977645) (lf 12839366271999406604316) (lf 3293521)) (node (lf 4362346513) (lf 1597507) (lf 131407143297191) (lf 15436415078)) (node (lf 385069) (lf 1679555) (lf 1974385) (lf 15772319828))) (node (node (lf 11342520453) (lf 12282388627) (lf 46734747664404) (lf 3293443)) (node (lf 450583) (lf 139101174472861) (lf 14967038159) (lf 100065222246416)) (node (lf 123156108116112) (lf 14295867589) (lf 15638257833) (lf 131953475846196)) (node (lf 7315365933) (lf 7315628109) (lf 9445818464106941382832) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 8781650092566125265038) (lf 16577781975)) (node (lf 1204243) (lf 34088551759894) (lf 9076798002144061571270) (lf 3162411)) (node (lf 120407060603027) (lf 106115691372719) (lf 15504023779) (lf 126454307012636)) (node (lf 1026915284316102788) (lf 15503777927) (lf 139104396091621) (lf 126456722931776))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 16174948557) (lf 140754468831420)) (node (lf 5704425491) (lf 12819341499) (lf 6376087579) (lf 3342661)) (node (lf 6375563287) (lf 106115691421873) (lf 1044961022799544484) (lf 1925155)) (node (lf 127005875298439) (lf 1044953874766020804) (lf 13503516619794991923246) (lf 1925187))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 14698586323) (lf 17248821441)) (node (lf 117108525670533) (lf 11658617006051033448476) (lf 6510338139) (lf 3318163)) (node (lf 4362346525) (lf 811075) (lf 9076870068535266164902) (lf 2064552)) (node (lf 1433773) (lf 1794255) (lf 62129722499121) (lf 125358687682646))) (node (node (lf 95118293082253) (lf 33538661720085) (lf 118761551708356) (lf 3211529)) (node (lf 5838921751) (lf 139100905906333) (lf 53332690051105) (lf 117657408552976)) (node (lf 811043) (lf 14295801989) (lf 16175145129) (lf 13087719478)) (node (lf 12684992677) (lf 15906480269) (lf 679987) (lf 16913301604)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 53331750395921) (lf 1702428286225432634)) (node (lf 10134659219) (lf 855784546461073558) (lf 9076798002144061472918) (lf 3309867)) (node (lf 981886983818403986) (lf 12819292335) (lf 57731139018789) (lf 16912711708)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 139104396091565) (lf 16913006656))) (node (node (lf 1006706695) (lf 106114751783057) (lf 132505178579089) (lf 16040845503)) (node (lf 3557007381) (lf 12819325083) (lf 16846119067) (lf 3342663)) (node (lf 423372451980951566) (lf 106115557105825) (lf 57731273252903) (lf 12215189558)) (node (lf 97318121824421) (lf 1044953874766020744) (lf 16175194319) (lf 16107724912))) (node (node (lf 1122313) (lf 3557187603) (lf 14698569875) (lf 141303419248833)) (node (lf 954848892909928580) (lf 103916399665309) (lf 6376087639) (lf 3252619)) (node (lf 6509830161) (lf 1859779) (lf 7047274597) (lf 13087703092)) (node (lf 1925307) (lf 1053962173398220994) (lf 508966138500743216) (lf 131955757547606))) (node (node (lf 918828892453707908) (lf 32988905898004) (lf 118761551593620) (lf 3244301)) (node (lf 47832446984199) (lf 9298010295745849426076) (lf 53332622835744) (lf 16912613392)) (node (lf 10773132750418740527108) (lf 125908377182341) (lf 909419) (lf 125356540198966)) (node (lf 15906349229) (lf 6376005711) (lf 2023635) (lf 16913317990))))) (node (node (node (node (node (lf 155655) (lf 16913399920) (lf 155655) (lf 155655)) (lf 4228259887) (lf 16040730831) (lf 1859795)) (node (lf 1187857) (lf 846776247694688404) (lf 51682885550102) (lf 3227941)) (node (lf 17593662603272) (lf 35738356211759) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 1925347) (lf 16912924726))) (node (node (lf 4630683653) (lf 1450033) (lf 15101206735) (lf 2056379)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 15101272277) (lf 3309875)) (node (lf 88521223397517) (lf 35738221944865) (lf 486445941139210276) (lf 548899)) (node (lf 127005338443943) (lf 15638077639) (lf 8855504637150434525356) (lf 15033172035))) (node (node (lf 4764917767) (lf 106114751766673) (lf 1728595) (lf 1153056760510791870)) (node (lf 46732801187861) (lf 35738222026805) (lf 53332555767837) (lf 3293515)) (node (lf 270353) (lf 9445602264933595480224) (lf 468430992672604198) (lf 14362673238)) (node (lf 1044928033423917192) (lf 745539) (lf 131407143362735) (lf 125358553464916))) (node (node (lf 11342520455) (lf 12550840499) (lf 51132995510293) (lf 3227907)) (node (lf 3691175955) (lf 139101174472885) (lf 15101321431) (lf 9663963152)) (node (lf 123708011454621) (lf 55531042021381) (lf 128108608659625) (lf 126455917625396)) (node (lf 7315267629) (lf 5436448781) (lf 9445818464107210014896) (lf 15772418144)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 16040845519) (lf 2023655)) (node (lf 7674638247921714299016) (lf 34088551858214) (lf 122610110881943) (lf 3227943)) (node (lf 2147647496) (lf 4228309039) (lf 1153045214162190496) (lf 117658213859356)) (node (lf 125906229502117) (lf 13893165191) (lf 62129722662957) (lf 117660629778496))) (node (node (lf 13221568645) (lf 35737416605713) (lf 123709085573265) (lf 1153060609606910140)) (node (lf 1220629) (lf 4094124059) (lf 6241869851) (lf 3195205)) (node (lf 846763051944411276) (lf 292768064666468384) (lf 130307497435301) (lf 15033172003)) (node (lf 100617059360903) (lf 14564335813) (lf 62129856897103) (lf 15435874371))) (node (node (lf 13355786375) (lf 132503030800529) (lf 6107619411) (lf 17249050817)) (node (lf 117108525670547) (lf 35738221977629) (lf 12839352759550854397980) (lf 3178845)) (node (lf 6509830161) (lf 565315) (lf 9076870068535266394310) (lf 1376363)) (node (lf 876591) (lf 1794253) (lf 62129856946257) (lf 131955623329876))) (node (node (lf 11342585993) (lf 12550824083) (lf 50583239688212) (lf 3326211)) (node (lf 712727) (lf 103915996946589) (lf 1008928926708973774) (lf 105562780467216)) (node (lf 303139) (lf 15369609413) (lf 16175145189) (lf 16912908340)) (node (lf 11879686309) (lf 14027432133) (lf 9445818463007429755056) (lf 15301697636)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 1712209) (lf 16577781943)) (node (lf 3422724115) (lf 105015642841239) (lf 8191327264458147414166) (lf 3195179)) (node (lf 120409073885339) (lf 12953575607) (lf 1053968771944571074) (lf 10469859356)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 132507057823949) (lf 12885778496))) (node (node (lf 13221798021) (lf 11216124835161333678124) (lf 14027432081) (lf 17248936159)) (node (lf 29139004465171) (lf 12685107379) (lf 14967070931) (lf 3211591)) (node (lf 279240770828025870) (lf 106115691421857) (lf 1062975421309026468) (lf 16107044899)) (node (lf 819750800968704134) (lf 972891882010476680) (lf 16175194343) (lf 1597547))) (node (node (lf 13355901063) (lf 1466419) (lf 14295916691) (lf 141304224686305)) (node (lf 117110136348821) (lf 106115557187765) (lf 53332690001999) (lf 3178861)) (node (lf 6509830173) (lf 1614019) (lf 9076870067985174806694) (lf 100067638165556)) (node (lf 1532077) (lf 1925327) (lf 508967238281003088) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 32988906012708) (lf 118761551708308) (lf 3227913)) (node (lf 47832446984211) (lf 7084401006900703232156) (lf 53332689952801) (lf 123154966773776)) (node (lf 1351717) (lf 15369543813) (lf 1080992019110461608) (lf 116560447045686)) (node (lf 11611185293) (lf 1062963875027648652) (lf 67076786634802) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 12819226767) (lf 62127843418129) (lf 2072827)) (node (lf 10403094675) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 3326251)) (node (lf 119859250946194) (lf 864796144299327662) (lf 486445941139456068) (lf 1376291)) (node (lf 10846928735012479320070) (lf 14027382981) (lf 132507057627309) (lf 14227767363))) (node (node (lf 1543577607) (lf 132504104607919) (lf 16175079633) (lf 1153058960071049438)) (node (lf 5704491029) (lf 16845889723) (lf 1126021967331868826) (lf 3162443)) (node (lf 1318945) (lf 141300197728433) (lf 56631493189671) (lf 12886278208)) (node (lf 128104447402149) (lf 1044953874766004360) (lf 16175194287) (lf 2064451))) (node (node (lf 1140924423) (lf 3959873587) (lf 8043744303020015894674) (lf 1157563658807279808)) (node (lf 954862087519248530) (lf 139100906021045) (lf 6376054863) (lf 3187075)) (node (lf 6510092321) (lf 1613893) (lf 7584161895) (lf 116560312827956)) (node (lf 128655344124076) (lf 1679437) (lf 132507192107241) (lf 16913186902))) (node (node (lf 113809185431687) (lf 103915996881045) (lf 1761367) (lf 3277077)) (node (lf 118209782145171) (lf 9298023808193998979228) (lf 53332488618016) (lf 10469269532)) (node (lf 10773348923200854310916) (lf 8412670172895966150788) (lf 876643) (lf 126456051843126)) (node (lf 15906218125) (lf 7449747535) (lf 2023603) (lf 16107044971))))) (node (node (node (node (lf 548871) (lf 7449485359) (lf 14966972615) (lf 1859763)) (node (lf 26939175854089) (lf 103366241058964) (lf 119311441748167) (lf 3309861)) (node (lf 2147663892) (lf 4362592311) (lf 1153045214564909216) (lf 10469531676)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 2056427) (lf 12885450816))) (node (node (lf 4630814725) (lf 35737416622097) (lf 16174948559) (lf 16846119099)) (node (lf 12013756563) (lf 1531963) (lf 123159866687700) (lf 3277117)) (node (lf 103914654638235) (lf 292768064666468384) (lf 130307497681061) (lf 1597475)) (node (lf 100616656707719) (lf 15638143175) (lf 9298240007368015970476) (lf 15033983072))) (node (node (lf 4765048839) (lf 132504104607917) (lf 5839167571) (lf 1126035162746568894)) (node (lf 46732801122309) (lf 35738222026781) (lf 53332555702301) (lf 3342667)) (node (lf 532513) (lf 1153027620231053472) (lf 495453140528185382) (lf 15033761888)) (node (lf 1044931881915957384) (lf 12175328519692063703106) (lf 16040714415) (lf 126458065109076))) (node (node (lf 92918464454789) (lf 12148170899) (lf 50583239802948) (lf 3252619)) (node (lf 5838659603) (lf 106115557073053) (lf 15101321423) (lf 11275468816)) (node (lf 123708011454609) (lf 11953868503918561476612) (lf 16175145191) (lf 12080472116)) (node (lf 4094009381) (lf 6241755205) (lf 8892402629997261095088) (lf 131956428636256)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 14966972559) (lf 2023639)) (node (lf 7674638256168252850312) (lf 34088551858198) (lf 122609976631447) (lf 3309863)) (node (lf 1269787) (lf 106115691405495) (lf 1859683) (lf 123155772080156)) (node (lf 125906229436549) (lf 15503909063) (lf 13429734148749316948012) (lf 123158187999296))) (node (node (lf 11074117765) (lf 62126769446957) (lf 132505178595473) (lf 140754468946108)) (node (lf 1946329107) (lf 8254890043) (lf 6376087635) (lf 3227973)) (node (lf 846764701413179532) (lf 35738289045536) (lf 1062977070778040516) (lf 15301640227)) (node (lf 127005875364007) (lf 15638143173) (lf 62129856897071) (lf 15436636262))) (node (node (lf 11208351879) (lf 132504104607889) (lf 5839151123) (lf 17248952545)) (node (lf 117110136283283) (lf 35738221912093) (lf 1826911) (lf 3277149)) (node (lf 6510092321) (lf 581699) (lf 9076870068535266394278) (lf 1925288)) (node (lf 876603) (lf 1925325) (lf 62129856946225) (lf 16913170516))) (node (node (lf 9887797121271134789636) (lf 837769598330101906) (lf 119311307530389) (lf 3350935)) (node (lf 3691175943) (lf 139100905971885) (lf 1843297) (lf 9664225296)) (node (lf 319523) (lf 13758931077) (lf 132506789388457) (lf 105565330604086)) (node (lf 12685025453) (lf 15906513101) (lf 811091) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 62128917192783) (lf 16577650871)) (node (lf 5570207763) (lf 100617327796375) (lf 9076798002144061571222) (lf 3244331)) (node (lf 102265051635858) (lf 12953575599) (lf 1876069) (lf 15771861020)) (node (lf 1368103) (lf 127007486173319) (lf 132507057823917) (lf 15772155968))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 132506252353741) (lf 17248936127)) (node (lf 46732801122323) (lf 12685107355) (lf 14967070875) (lf 3227975)) (node (lf 423355958903881742) (lf 106115691323553) (lf 1062977070777794724) (lf 2064419)) (node (lf 1035923583082487942) (lf 1044949476048404616) (lf 132507192058063) (lf 1925315))) (node (node (lf 13356032135) (lf 3691421747) (lf 14698602707) (lf 141304224686273)) (node (lf 117110136283269) (lf 106115557187741) (lf 6510338135) (lf 3285391)) (node (lf 53330676293661) (lf 1630403) (lf 1908841) (lf 105565196386356)) (node (lf 1532079) (lf 1794243) (lf 508967238281003056) (lf 14362173526))) (node (node (lf 95118293049477) (lf 32988906012692) (lf 972894631594852500) (lf 3293449)) (node (lf 5838659591) (lf 9298023808194401697948) (lf 436900847076114464) (lf 9664552976)) (node (lf 55528894341157) (lf 125908377247941) (lf 1925227) (lf 117659958689846)) (node (lf 15906218149) (lf 1695823) (lf 2056439) (lf 15772467302)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 62128917192721) (lf 16980599003)) (node (lf 14161191059) (lf 1107989974220161174) (lf 123709622509781) (lf 3309873)) (node (lf 1286173) (lf 1581121) (lf 486445941139456036) (lf 12080021539)) (node (lf 10847144907794593103878) (lf 14564253893) (lf 139104127590605) (lf 14228676692))) (node (node (lf 2617319431) (lf 106114751766697) (lf 15101206673) (lf 1153058960071049406)) (node (lf 3556941829) (lf 12550824091) (lf 53332555817045) (lf 3195211)) (node (lf 270365) (lf 869299194305052832) (lf 61029808136231) (lf 1376323)) (node (lf 792726454291169416) (lf 647245) (lf 132507191861423) (lf 2064579))) (node (node (lf 1140924421) (lf 3691405331) (lf 1744981) (lf 3162371)) (node (lf 954862087519248516) (lf 139100906021021) (lf 123710025195735) (lf 3219847)) (node (lf 53330676293649) (lf 55531042086981) (lf 7584161893) (lf 117659824472116)) (node (lf 1417261) (lf 5436448837) (lf 132507192107217) (lf 125359358771296))) (node (node (lf 113811198713999) (lf 103366241173668) (lf 51682885648454) (lf 3293467)) (node (lf 118209782145159) (lf 1564735) (lf 123710025179297) (lf 11275567132)) (node (lf 99517413531813) (lf 1630279) (lf 1007723) (lf 12214689846)) (node (lf 8707709976289488437388) (lf 6375989319) (lf 2056419) (lf 16108052592))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa30dc57f0c35 0x5060a08807860e 0x20261c084d508fd 0x202e3be855d0f05) (w 0xa6e14d85fd0545 0x12d4152848f09d9 0x98c14f42a38c12 0x3440c28286901b)) (q (w 0x20462238480901f 0xc46188831703b9 0x1212409c56b076d 0x30c13b481589ae) (w 0x124a40cc257102f 0x41a40dc60f09d6 0x1a040be481d8186 0x207e005865f0cc2))) (q (q (w 0x20862fe86070a9d 0x232411c0f3020d 0x1ee1ed807b00fa 0x20962fd86010c79) (w 0x11d2413c5f30901 0xa3a414c62b0c02 0x20b607c882b84ae 0x125a417c61d0c55)) (q (w 0x3e424148318c1e 0x12542fd849a9067 0x126e2718389092b 0x20d606b837308ed) (w 0x205241bc0bb04ed 0x14442a0481581da 0x1874326862e9073 0x20f62c9882e9077)))) (q (q (q (w 0x18ba41fc7990f22 0xb9441d48418c3a 0x1874177862e9087 0x15742ec48458c96) (w 0x21262c9852e908f 0x1542425c5710a5d 0x21361c786130352 0x1262427c38f0aa1)) (q (w 0xdac2394851871e 0x2156223846a90a7 0x210242bc61d0c59 0x5fc0ee48598c96) (w 0x21762fe828090b7 0x9e242fc23f03b9 0xdac23d486184ae 0x2196125834890c7))) (q (q (w 0x18c2433c2ff065d 0x164c31948698b12 0x1a6c36986c490d7 0x772436c1d1078e) (w 0x69c150486f8b7a 0x21ce133828090e3 0x92c1a04875819e 0x21e61c8801890ef)) (q (w 0x1a7243dc2e50c5d 0x11d234ec1d10cde 0x184414f487d88a2 0x5fc188834090ff) (w 0xbc4317488185ca 0x221631081dc9107 0xeea443c2630501 0x772444c3b907da))))) (q (q (q (q (w 0x1664319488b83da 0xdac066847a911b 0x22461358018911f 0x224e0d486150aa5) (w 0xa6a44ac2f10501 0xc640ee48978342 0xa1430484789133 0x21e61ab88789137)) (q (w 0x22762fd86090541 0x11aa44fc61f0979 0x1a6c0e848a18be6 0x15ac0d581c68d37) (w 0x22961f885e29147 0x18541c988910541 0x44c25e48918352 0x5fc0e448a788b6))) (q (q (w 0x90c2f648a9847e 0x98c44a48ab8b36 0x15cc12581c6915b 0x22c61b88532915f) (w 0x9da313c6270c15 0x135c23f48b38be6 0x22de30e863c916b 0x1a5c45cc6db0cc9)) (q (w 0xbbc0ee48bb8016 0x22e436042dd85ba 0xa0a45cc3c70016 0x95c13a485b90b6) (w 0x22fe36d86c0917b 0x722460c2630505 0x167c297406780ce 0x9b4310860a9187)))) (q (q (q (w 0x231e12b828c918b 0xb7e16f82f303b9 0x19b2464c2190105 0x17bc28e466d8cde) (w 0x9a4305466f88ce 0x21ce06588729197 0x772466c0cb1159 0x34445648cf84d2)) (q (w 0x234e30f860a91a3 0x235626280c508d1 0x13e246bc30f0685 0x7c42f148d982ba) (w 0x178c2d488db8bd6 0x237e31281dc91bb 0x1c02470c41f09f5 0x199400548e3817a))) (q (q (w 0x111c23446658cce 0x85c10883408ccf 0x9e42f9846891cb 0x17ac1f785a891cf) (w 0x38408348e98bca 0x23b6131827e91d7 0x772477c2bd0c15 0x30c43048f1834a)) (q (w 0x22ee45d81d091e7 0x182a47ac18d11d9 0x1a5c0e848f784da 0x1b0636083c68d2f) (w 0x77247cc2d503b9 0x216a16dc2ed05b6 0x216e2c386030572 0x41a47dc6030509)))))) (q (q (q (q (q (w 0x116446248fd81d6 0x2406450827891ff 0xa02481c0bd0e31 0x30c13c490583e6) (w 0x2426075881c920f 0x9ba471c0c311c5 0x20c046426f814e 0x24360a489089217)) (q (w 0x1c12487c5a10a61 0x2a488c15d02aa 0x11a232fc6610cbe 0x2943054913898a) (w 0x245e161833e922b 0x18fa48cc4c509f1 0x161c46f491b862a 0x5b40b8890691bf))) (q (q (w 0x247e22d860a923b 0x42a490c0eb0521 0x19c4030492381de 0x2b408346618cc2) (w 0x249e1838292924b 0x19861e386610d79 0x1c0a494c61d0c7d 0x95c148492b898a)) (q (w 0x24be1bd8532925b 0x2052498c0bf0219 0x135c27d493386fe 0x24de0588106926b) (w 0x38449cc255053d 0x24f61bd847a9277 0x182a49fc0ad08f1 0x199a4a0c45504d6)))) (q (q (q (w 0x231a4a1c0c5098a 0xb8447c4945860e 0xbdc0ea82fc91f3 0xbf62f8851e85ef) (w 0x251e2f583ef0bc9 0x252624185ef0a81 0x1baa4a5c0bd0e05 0x34081494d828a)) (q (w 0x137c249494f801e 0x116424c495188ae 0x19024a9c61701fa 0x255630b831509ca) (w 0x255e24e84ff0931 0x2566172880311f1 0x256e16b82e703b9 0xa82356c6df0d59))) (q (q (w 0x15124aec05500ae 0x144c2a7495f8bde 0x258e11e834692c3 0xd1c1a4831312b5) (w 0x7744ad88d692cb 0x235e4b28247047a 0xa024b3c4310a19 0x2b431789698c06)) (q (w 0x257c241496b88d6 0x25b632c862e92bf 0xa724b7c30f03b9 0x25524b8c611062a) (w 0x14c0da49558ca6 0x18b24b9c2170532 0x2b414349758b26 0x222e109888a92ef))))) (q (q (q (q (w 0x9fa4bcc04d0aa1 0x18342a8497b8c0e 0x25fe303828292fb 0x26062b6843d0bd5) (w 0x1252336c66d0015 0x6cc150498389ca 0x226618d8898930b 0x18fa4c3c18f0505)) (q (w 0x86c14e49898b56 0x187418d863f1317 0x85c150498d8c22 0x150a4c7c263101a) (w 0x185440649918a22 0x26561c983ba9327 0x20c2482c9050505 0x16ac323499789ca))) (q (q (w 0x2264406499985fe 0x110e22180909337 0x266a4cec5110a89 0x1844406499b8c22) (w 0x263416e499f862a 0x237c31f49a184c6 0x26961b881929347 0x269e17482d903b9)) (q (w 0xbee0e981d705f5 0x26a64d382151251 0x15324d5c6030c7d 0x16f446f49ad8a26) (w 0x1aba4d7c6450c82 0x1abe1b483c7117e 0x22fe17082470691 0x26c631585ff0a69)))) (q (q (q (w 0x190e32185f70c89 0xe6a027c04f1191 0x160c2e4439b86ae 0x14561ad85148b93) (w 0xdf222ec35908b9 0x128c24d437d86aa 0x16962c085a48937 0x16a22d3c5810b4d)) (q (w 0xafc13745a98b02 0xafe2bc859084df 0x6722c7c5790b1d 0x5bc0cf419d82de) (w 0x9860b88260833f 0xe121b4c34d06d1 0xd3c1c34385869e 0x5ee0b6817a870f))) (q (q (w 0xd9a2c8c57b0b61 0x15ec2d94367869a 0x5f60b6817c8b63 0x249a2d9c0651145) (w 0x17ec151464581f2 0x22461ab88908547 0x1ea19ec33d1351 0x5b440f407b802a)) (q (w 0x19ae335800a903f 0x2a331c6630015 0x1a4c0e8400b8cd2 0x1a4e34a81d08cd3) (w 0x9820e8c69903a1 0x1a9413046958d46 0x1a6635e83c684c3 0xf1a351c6bf078d))))))) (q (q (q (q (q (q (w 0x1b141e346a58d86 0xf1e36383c68d7b 0x1a2230dc6e10c35 0x1b7433446898dba) (w 0x1a6636e86988cd3 0x198a341c6df0d05 0x1b7c34946638dbe 0x1a8e36f86a28d27)) (q (w 0x1a1233ac6db0ce9 0x1b6c34646858db6 0x1ade36d86b68d1b 0x742005c6d70015) (w 0x1b5c35241d18dae 0x19de36986768d4b 0x1ac233fc6d30cfd 0x1b4c35c46b18da6))) (q (q (w 0x1afe36986ca8d73 0x1af2335c6d30cd5 0x1aa434846bd8da6 0x19e635486788d23) (w 0x62350c6a90d41 0xf4400c46a98f6e 0xd661ac801887a3 0x621aac3550031)) (q (w 0x1ed400c46c38e4e 0xd2e1a580188d8b 0x621abc3570031 0xf2c00c435b86b6) (w 0xf5e1eb80188797 0x62363c7410031 0x1e7c00c46cb8f56 0x1b5e3c480188da7)))) (q (q (q (w 0x6236dc7bf0031 0x1e8c00c46dd8f76 0x1b863b980188dbf 0x62393c7af0031) (w 0x1d6c00c47418f4e 0x6638480188eb7 0xf6a00bc01707b5 0x541ed40118022)) (q (w 0xcf6199833c802b 0x9e203dc00d00f5 0x441ac43db8be2 0x20942dd8709802a) (w 0xc1c416477388aa 0x1dcc27387088f13 0x115422985810b32 0xd62384c4751052))) (q (q (w 0x11d423d845506e6 0x96c12c88ba8ee7 0xc1c07c828e8f3f 0x1e9e30a85508f47) (w 0x7ec31747ab8352 0x18043dac5a50f5f 0x20a423a847b07e2 0x241417c82808f6f)) (q (w 0x9da17cc6030c4a 0x99c14147bb84ae 0x226443f47bf830e 0x10f42b983ba9053) (w 0x7941f4886c9147 0x232628f85210af2 0x22dc320821f0639 0x8c419749a98c3a))))) (q (q (q (q (w 0x26d60c282829367 0x157c3b149b784c6 0x157c3c149b98ed6 0x157c40249bb8ef6) (w 0x157c3e649bd8fe6 0x157c3fc49bf8f8a 0x69c1ac49c18ab6 0x1ed431549c3913a)) (q (w 0x139c21585028f6b 0x11cc1f887b4938b 0x5024e3c82f0c3a 0x6a42a749c9859a) (w 0xcf418b83469397 0x9144b7433d934e 0x9161a483430476 0x8ec4b7c313068d))) (q (q (w 0xd0a11dc245134e 0xc413f4245867a 0x112c22488b8867b 0x131405e846c9173) (w 0xa1c0ba8520939b 0x11b423380ad0bde 0x27460fb85a4939f 0x9da4e9c5f70c5d)) (q (w 0x7c444249d59142 0x1902442c6330c5e 0x7dc0c949d78c3a 0x180c13f82810062) (w 0x19924ecc6330c5e 0x10641e349db81ca 0x162c2ea49dd882e 0x278643485da93bf)))) (q (q (q (w 0x18f24f1c4d309f1 0x22ea4f2c5ab099e 0x15ec2eb48bb84ba 0x2f423449e78af2) (w 0x18c24f5c4c513d3 0x97c14748fb91f6 0x11aa4f7c0e513db 0x4f447549f1815a)) (q (w 0x27d630789d693e7 0x41a4f1c4bf13c5 0xa3a4fbc0b301c6 0x16342eb49f98be6) (w 0x188431749fb8b56 0xb4c0e886a693fb 0x19f6005867c85a7 0x27fe06780d70695))) (q (q (w 0x19aa500c3891035 0x5c36b4a03815e 0x125a502c011002a 0x19344eb4a0781c2) (w 0x282e20c84fc9413 0x5b40b9851f0e5d 0x276e07789da941b 0x11d2507c0eb051d)) (q (w 0x284e06a8a118942 0x191a50ac25d0be9 0xd342334a178c1e 0x193442b4a1986a2) (w 0x1a6436a858e9437 0x1b222c7c1e50af2 0x124a211c4230d32 0x1aca364c613071e)))))) (q (q (q (q (q (w 0xd3401283670cda 0x114425084968d67 0x287e32488b6943b 0x26ba510c64913e9) (w 0x194418a834105c2 0x28962f885449447 0x289e07f80fd0db5 0x28a610282030525)) (q (w 0x1512064c67d0191 0x80c4c8467d808a 0x144428f4203840e 0x11b41af88b89457) (w 0x1502516ca1908d2 0x1c6a517c3ff0806 0x221a518c2e505c6 0x10c33e4a3385ca))) (q (q (w 0x19f62da85ea8087 0x23b251ac5110a39 0xc541a04a3785ca 0xf9c1f585249473) (w 0x2cc05784cc9477 0x1b0435286650d9e 0x1ee432b8786947b 0x11445084a3f8f7a)) (q (w 0x163e1f5858e9423 0x290640088430f29 0x290e324864d0f31 0x290c40286510f35) (w 0x291e1f5851c948b 0x159c524c38f0a99 0x14440214a4b8b6a 0x293e161832a949b)))) (q (q (q (w 0x11445094a5185fe 0x294e01a83549427 0x4400b80150d95 0x295e1ef846694ab) (w 0x296622884a110a1 0x1b6a52dc6171019 0x16d42a94a5d81ae 0x1e5c5024a5f8c1e)) (q (w 0x29860ba8524940b 0xf8e1ef83e30cdd 0x1472337c309065d 0x22da531c5790afa) (w 0x166c42b4a658b76 0x19244204a6785de 0x29ae00b835694d3 0x25ce32389730939))) (q (q (w 0x26ba536c64914cd 0x184418a8a23048e 0x5436f4a238ca2 0x29be3ec80170022) (w 0x1262538c5ff0c8d 0x29ce30b839101fe 0x192453388990c81 0xf940904a758c3a)) (q (w 0x194418889ae8243 0x8f418889a287cb 0x251a4d1c651048e 0x16d44d185670b6a) (w 0x11443644a778ca2 0xe3c1dd46c98942 0x18843164a798ace 0x29f61fd84f894f7))))) (q (q (q (q (w 0x77416e859b0c59 0x2a0600a8a5294ff 0x2a0e123823d03b9 0x1542542ca670621) (w 0x29aa543c49d0c0a 0x1b72535c3890722 0x2a263ff8017002a 0x20d2545c0cf06ad)) (q (w 0xdbc1de4a8d88a2 0x153410d81b4951f 0x161428a41b58aa2 0xeec01683b28a2b) (w 0x2a4e06784769523 0x172219ec33d0501 0x27d445b8a95843e 0xe4407f849493eb))) (q (q (w 0x2a662dd88dc952f 0x20ba54dc5bd0c7d 0xb6c1404a9d8b32 0xc743234a9f81aa) (w 0x89e113866e9543 0x3ac0b781710521 0x2a96101832e9547 0x5ea553ca190f39)) (q (w 0xa3a554c0230d0a 0x13ea555c0eb060e 0x11c1c24a2f945e 0x29f653e84fc955b) (w 0xa3618281990519 0x276c557c19b0521 0x2ac634d86970cd6 0x2ace1fe83f90a81)))) (q (q (q (w 0xc6c14e4a2f945e 0xc245524ab58342 0x2ade1168330954b 0xa7255cc4d909f5) (w 0x6a452f4abb8342 0x124a52fc573071e 0x7a40bd4abd89d2 0x292e3078a4a957f)) (q (w 0x11b2493c0eb124d 0x2462560c3650182 0x38414d4ac382ae 0x2b1e212850a958b) (w 0x24a2564c4070735 0x19543154acb8c22 0x164c3154acd8b26 0xc543088244959f))) (q (q (w 0x261630a8984848b 0x268e30685b51345 0x17b24bcc04b12f1 0x157c3a84ad18b2a) (w 0x178450d4ad38e92 0x24a42de89a70682 0x91632682448bc3 0x126256ac64d1251)) (q (w 0x107c2ed4ad7913a 0x22fc188834295b3 0x2b7607c881095b7 0x14ca4d2c3731349) (w 0x1aac1b4497f92fe 0x15743a84adf8cbe 0x1bfa571c74b15c3 0x16843184ae585d6)))))))) (q (q (q (q (q (q (q (w 0x2ba6229847895cf 0x14c2575c4cf0c81 0x24d2576c597031a 0x87c4c54aef829e) (w 0x26964d2847a9317 0x25c2578c1610dcd 0x2bce0d785c31356 0x20ea57ac053036d)) (q (w 0x7c41a04af785d6 0x2bee228847295f3 0x190c320898b11bd 0xdc42394afd9132) (w 0x2692580c4a515ff 0x8440db49a5894a 0x17b2582c29b1607 0x59c11d4b07887a))) (q (q (w 0x23d617688f48477 0x147a4c3c0d1130d 0x22ea584c5110ab2 0xa4c14789ef0332) (w 0x128c21e850a9177 0x12ac25784689617 0x1a6c33f8110895f 0xcbc043822d026a)) (q (w 0x59408586ef0f0e 0x1c1c392813d02c6 0xd441a78832810f 0xd44061846a961b) (w 0xaec4454b0f869a 0x1ef2445c3490686 0x2c4e2838b118cb2 0x2c56239803308e9)))) (q (q (q (w 0x2c5e05e8155020d 0x3ac58cc149020d 0xa041338a529637 0x2ec0834b1d850e) (w 0x41a590c155163f 0x2c7423c4b2382ba 0x23860a688e0963b 0x140a592cb0d0f41)) (q (w 0x362593c43d0946 0x11d4239809d0066 0xdcc23d4b298972 0x34c23a4b2b81a6) (w 0x12e4089834b165b 0x1e743d084a11652 0x1dc41388b0f161a 0x1d6442187bc965f))) (q (q (w 0x9741694b2f965e 0x78c1148b0f1556 0xc1c0a7832f0656 0x1c943ce8aa7098a) (w 0x20cc3d04b318f62 0xd441a784a11667 0x2ca259bc475166b 0x27fc1a580d3166a)) (q (w 0x12e45988b37013a 0x9dc16687069653 0xd2c3ac80d304ae 0x2cc6056809d13fe) (w 0x2cda59cc6490c55 0x8e40e14b319662 0xd2c0ee806b034a 0x1eb439f8113022a))))) (q (q (q (q (w 0x155c2ad81750e0e 0x2a9c28e8523098a 0x16242c9859b0f52 0x1ee4598879d1672) (w 0xd4c1a687b31652 0x148e3de84b90976 0x18bc403c2c3100d 0xd342af851c954f)) (q (w 0x201c42c4b2986a6 0x148e3de85230f4a 0x148a403c43f0a09 0x2cbc3c38771028e) (w 0x2cbe1c5854c8a47 0xa1a59dc60d0b82 0x16d431e4b3d830e 0xabc50a4b3f8c1a))) (q (q (w 0x2d061a98351142b 0x190a5a1c6131491 0x2d1e2dd8b4589ce 0x2d2600b80110695) (w 0x31413b4b4b8856 0x2d3e5868770969b 0x18ca5a8c1f70321 0xbac3174b5385d6)) (q (w 0x2146309885096ab 0xa1a5a5c4371695 0x2cf439f488b9116 0x2d661b8847696af) (w 0x2d6e30e82e90c59 0x2d7607582ff051d 0x18ba5adc5a116b5 0x187457b8119056e)))) (q (q (q (w 0x18642fa4b5f8c9a 0x15025b0c35306a2 0x2d7c3de4b638aba 0x95c41b4b5f8a46) (w 0x2d9e30e888296cb 0x2256053809d1129 0x27408c82b70501 0x144c4584119814e)) (q (w 0x148c44a811896d3 0x95c55541198f7a 0x1dc408c8759112b 0x2c5208ccb5f0f0e) (w 0x11445924b6b894a 0x2dae1a58b6b16db 0xbc414082650239 0x11ac05680bd0e0e))) (q (q (w 0xd341a88b0f0eb2 0x1dc42918b6b0f3a 0xa1a291c1190f7a 0x162459487a9031e) (w 0x187453486310f72 0xbc41a8846b015a 0x1d641a689cd0e0e 0x78c1694b6b961e)) (q (w 0x2dc64ff828096df 0x2dac3ce8b6d1661 0x4641a585230f4a 0x1dc45af87870f7a) (w 0x148e12b8a0e8233 0x125a598c7b31695 0x16925a5c49300aa 0x53c1974b5f87e2)))))) (q (q (q (q (q (w 0x18aa5b6c30716d7 0x2a543204b7387e2 0xdc42974b758c7a 0x2de612685ea96ef) (w 0xcbc195820b16dd 0x2aac183813504ba 0x2c3c3d88725124e 0x43c508879d162e)) (q (w 0x2b40ae8b4f0f42 0x214a105c7711646 0x1ef258bc4510942 0x82e10587870c9a) (w 0x46e31084bb0235 0x82e3b880eb0415 0xd445b7c2570be9 0x109c1de4b7b86a6))) (q (q (w 0x2b450887a096fb 0x3ac0a48107161a 0x2c3c4b5875896ff 0x1ef41a6835105d6) (w 0x25ac4e6870692d7 0x25ae5bf879d069a 0x4c31084bb0239 0x18bc15b81168977)) (q (w 0x57425d8aa696ff 0x82c08c896b0f0e 0x2dfa105c7bd0ee2 0xd44235496b8cb2) (w 0x6ac4be4aa7869a 0x18ba4bec3930a26 0x12ee32c82eb0976 0x12ec009811b12d5)))) (q (q (q (w 0x45c15b88588237 0x128c3d044bb8026 0x82c3d2896b969e 0x2e0632587a496ff) (w 0x2e0e2fb86011695 0x141c5c2c1270c5d 0x12ec5bf8b831702 0x82c3d28b4f0f42)) (q (w 0xc1c09c44bb8232 0x12ec26780eb028e 0x464087811b0f0e 0x46610587a50ee2) (w 0x1ef208dc4e51615 0xb8c09541198232 0x51c195413982ca 0xb0c25dc3070417))) (q (q (w 0x1c1a5bfc12b169f 0x2b405e87590272 0xd341a8846b161e 0x92c2f64b818f3a) (w 0x2e260c38282970f 0x1ef25c5c6550f79 0x1cfc0c385310b26 0x2e2e5c5850c971b)) (q (w 0x2e2a598c0151661 0xdc423d4b8f887a 0xc1c5a080869723 0x1bbc07584bb044e) (w 0x1e1c05e870702c6 0x1ec41a88b8108d6 0x4641e2834d0012 0x21e22f813d0ee2))))) (q (q (q (q (w 0x1e721e2c96b171e 0x2e3430283c51602 0xf142b7873e878b 0x2d062728502878b) (w 0x8e433482a703b9 0x5ec2f386810486 0x16240f485ab041a 0x148428e85410a8a)) (q (w 0x1eb42ad873f0ae6 0xd3c58687a114f2 0xc3d887250f66 0x10f41388353069a) (w 0x29e622a84748e4b 0x21c3ce4b8d93fe 0x1945c6c34b171a 0x1c94016843d1716))) (q (q (w 0x1dc44b583c50f52 0x1ac5c643c58e7e 0x1cfc2b983bd00ca 0x25ac21e8b8b078a) (w 0x1c9600a8b48878b 0x2cc253dc59314f5 0x1c92598c42b0f66 0x84c2f447258f66)) (q (w 0x2e360fe85a69693 0x2f43c38b7f0e0d 0xd44043846b1702 0x117c3b88119069a) (w 0x2e06289853296ff 0xd341a889f116fd 0xd3c57d8b3293e3 0x1e741b88b3386a2)))) (q (q (q (w 0x27c64b5877113e2 0x2dfe3de864b0f6d 0x525c7c4df113d 0x1e843de8b8f1402) (w 0x2ccc1b58471161a 0x4643d98b7f13fe 0xf144f8896b0ee2 0xf14553879c878b)) (q (w 0xc1c4d949f1815a 0x4aa377c7870dde 0x1ef4043870705e2 0x1e744f88aa7017a) (w 0x2e2a043c119078a 0x2c3c3ac43c5886e 0x1e824f8c0870f3a 0x2c4c267847f09ca))) (q (q (w 0x1e1a553c351069e 0x1dc44b58aa7112a 0x1bba553c0870eb2 0x2a9c09e816302ca) (w 0x2aac3c346ef8ee2 0x11fc3d04aa782ca 0x186425e84cf09be 0x4641a8834f16f6)) (q (w 0xf145c58b3108a6 0x21c3ac8257154e 0x1bbc3dc877112d6 0x188c25e43c593e2) (w 0xb0c41b46ef89c2 0x186412b87bd0c5e 0x20de4e487868c33 0x20da30cc61916f5))))))) (q (q (q (q (q (q (w 0xf1438386191622 0x21e3b880870eb2 0x1eec1618b610c61 0xe3c2a943c584ae) (w 0x115c5a546198c26 0x25ae070828e906f 0x24621d80750121 0x273438382f114d1)) (q (w 0x21c3d287bd069a 0x17aa21dcb0f0eb2 0x16fc2ab89c9884e 0x1c9454181dd0a3a) (w 0x18842c4859b0b32 0x18bc31987a90c3e 0xd4c1a687b310d6 0x1d645b2870693e3))) (q (q (w 0x27c416182e505d6 0x172c3b887bd147e 0x293c5b849f18f0e 0x1dc41838aab04aa) (w 0x21c3d289f102ba 0x12f251fc43b0f3a 0x13ec39284cf1706 0x22241dd8415084e)) (q (w 0x2cd41c8857300ca 0x1dc404387a50232 0x57421d879d08a2 0x28fc04387a513e2) (w 0x4663b88b250e7e 0x1d6412b8aab13e1 0x2bea08cc7710232 0x1c9659a843b86e2)))) (q (q (q (w 0x2b438382f116ad 0x2c3c23589cd0eb2 0x1ef41a683510f3a 0x1e8439280870f4a) (w 0x13ea392c771161a 0x125420f8889899e 0x43433b80e100c2 0xe440aa8687020e)) (q (w 0x284c4ff870702f6 0xf143ce8759166a 0xc1a880ad08d6 0x2ca42c68589000e) (w 0x14843de8b0d0f42 0xd4c3b880870f4a 0x4643dc855f069a 0x2cda001c7250f52))) (q (q (w 0x1dc458687a108a2 0xbc447d40078006 0x2c3c4e687590e0e 0x162400180070f3a) (w 0x14840ba87bd1652 0xd341a980870f4a 0x1ea408c87b90abe 0x5d429b40038e4a)) (q (w 0x21e2df85e4800f 0x13e208cc1570655 0x156c28e43c589ae 0xcaa1a9c353069a) (w 0x115c24b4677829e 0x1dc630e89548e4b 0x18142998b510a5d 0x27c621e83bc91f7))))) (q (q (q (q (w 0x7124ffc2cd0655 0x16242ed4a138352 0xd441a78482947f 0x18742c98b38954f) (w 0x2c4618a829a95f7 0xa82589c64b105d 0x95413b4b258352 0x2be657c88569653)) (q (w 0x642532c4e714c9 0x3b424141f583ea 0x1e84598c34f06a2 0x61c4604b338942) (w 0xc45687bc9183 0x1c1c0568b0f0eb2 0xd441a6846b017a 0xed2599cb330f3a))) (q (q (w 0x10ac54c4b3580d2 0xa4254cc64f0792 0x5c3694b37904e 0x2ce63e580150022) (w 0x61c5a8c26504fd 0x217e11b885e96af 0x2d860d28239038d 0x120a5b8c6150539)) (q (w 0x1341cd4b7b888e 0x2dfe1d983bd0812 0x29625c1c60d0a99 0x18544654a598c26) (w 0x154e30685529197 0x220c3ab4b8b8b6a 0x2e4e05e80c30e0a 0x6725cac2f10e09)))) (q (q (q (w 0x2e5e2a08545041a 0x2e3a5ccc5130f55 0x10c400a4b8f88ae 0x22645654b9b884a) (w 0x2e76413828e9597 0xacc0ee4b9f81e6 0x2e86317862b03f6 0x2a263ff80111511)) (q (w 0x9da5d1c13f163d 0x115c55e479f8f3e 0x3b42404abd8c1e 0x15945cc4ba5888e) (w 0x88420885c89733 0xa440238482974f 0x145448a4ba981f6 0x2eae1898aba922b))) (q (q (w 0x21c24dac0d71369 0x226414e487181fe 0x1ccc1418905037a 0x2a325d6c61104c6) (w 0x6f44b84a8d8942 0x2ebe1318737146e 0x3842e7886710fd 0x2b439881070a86)) (q (w 0x15c45068bad0ad6 0x98c0b9816f02ba 0x1cd45d787230aae 0x26825d6c71d0ae6) (w 0x1ccc0c3827f0c96 0x2eb4396873704c6 0x192c4d08856975f 0x2eb439687370e66)))))) (q (q (q (q (q (w 0x2ebc397851f0b12 0x1c742ab817302da 0x77428a88ee975b 0x23be399817f030e) (w 0x2ebe13182b304fd 0x7240a9805b0219 0x9fc47c81ef0e46 0x1bf44778baf03ba)) (q (w 0x2eb4399809f0196 0x6a4406898f015a 0xcf2477c2630542 0x7245d781dd03de) (w 0x23bc36181850052 0xa844c7880d034e 0x23be5d682630e66 0x2ebe0c280290389))) (q (q (w 0x1240e2817f1131 0x1ccc14c8baf0d86 0x41a5d7c09b175a 0x28dc39b4bb182a6) (w 0x34437e8bb10e46 0xa7402986c3030a 0x23bc070809b175e 0x13ea477c0ad04c6)) (q (w 0xc4c44b4baf82b6 0x2ed610981c09767 0x40a477c61111dd 0xa7402981a9122a) (w 0x216c19582ff10fe 0x23bc46082630586 0x216e308814708fa 0xb040d380a10205)))) (q (q (q (w 0x216c1404915853a 0x184455a88ef04c6 0x6140e0485b84c6 0xa7407e82130d86) (w 0x21c45d681a1131e 0x1bf24c7c2630c2e 0xa1c16d8107017a 0x51c4da81850e52)) (q (w 0x1ccc07080fd0d86 0x263c131861710e2 0x2ad6477885b0e56 0x7725d6c8ef136d) (w 0x116405582bb120a 0x2ad44068bad0d86 0x1cac30b8871131e 0x23bc131873310b6))) (q (q (w 0x1ccc47c82808577 0xaec39188ef04c6 0x216c0d0897090b7 0xaee13182bb0e46) (w 0x258242dc4cf0901 0xaec38e48ef835e 0x1b0e00886c28577 0xa424b0c2c30281)) (q (w 0x4f447e498f81e6 0x2eb60c6890e956b 0x2ede22884a116b1 0x2ee62da860d1251) (w 0xaee15d8aa30e41 0x1624551c2c30c61 0x107c0af85db0662 0x144c5244bbb8462))))) (q (q (q (q (w 0x2ef60bf81c09493 0x1272410c2151041 0x263a5dfc6470c02 0x2d5a4c7c17102de) (w 0xc444b14bc185aa 0x22fe56d88bf11f2 0xf1247cc37108f1 0x16ec4e443c58292)) (q (w 0x6ac1c9855092c7 0x2b6e0c081c89393 0x1c7a5e1c2690539 0x16925e2c2bb123a) (w 0x282a5e3c3f303fa 0x5c413c4a0b8986 0x2f2615d871f02da 0x13325e5c5bd134d))) (q (q (w 0x12942864bcd87c2 0x23ba5e8c43d179f 0xb0c13a48ef8c2a 0x1cdc0b6817110b2) (w 0x28325e9c2bb0e3e 0x1b0a397c72f0abe 0x114c22a83930716 0x157439888f91732)) (q (w 0x24cc5cc46c38e66 0x133c20a84fa9267 0x1b432383b7141b 0x16ac1bf83710ae2) (w 0x24cc39885430a8a 0x22643618bbb0dca 0x1844397859f0b42 0x1cd44c7871d0e42)))) (q (q (q (w 0x1c8c317815d0c92 0x1bf43188af70b12 0x9d405680bb0586 0x18745e9872d04f2) (w 0x5b4399817102de 0x1cdc5e2872902e6 0x2b520b6c2bb0e3e 0x21320b7c611062a)) (q (w 0x247439441718a26 0x166421b85ec82e7 0x1cac25081728d87 0x5ce15d871f02da) (w 0x2b45e2887d0e51 0x2f240b9816d0e56 0x5ce1f98b8c82db 0x2ee215dc64d16b5))) (q (q (w 0x128421d46e58c92 0x1bf632789c48877 0x264238ec55b1339 0x156c526471f8ab6) (w 0x1c8e30b88708e43 0x5c2394c56916c1 0x12943b941718aca 0xbe630e82f88e57)) (q (w 0x89a396c55b1455 0xf5454c42278296 0x1cc632688808e5f 0x271a384c64f0e11) (w 0x184453a47338c96 0x1cde3068a768e6b 0x22fa3b9c60f13e9 0x1944542484d8ca2))))))))) (q (q (q (q (q (q (q (q (w 0x220630a8af290e3 0x25ca11dc6590475 0x184457e48bf8c1e 0x178632685e0923b) (w 0x37606e800f01bd 0xf8a06fc3cf0e6d 0xc6c44043cf87c2 0x1cde0bf8a3687c7)) (q (w 0x220625f84c3078d 0x24ce0b680b91405 0x220a4b9c0171501 0x263e06a82f112d2) (w 0x26763198bc7025d 0x2b7a4e2c17904f1 0x192c45b49c782da 0x280e1f8863293eb))) (q (q (w 0x120a515c43f0a19 0x1422526c44f01ce 0x3cc0844a75887a 0x29563f78a5494ef) (w 0x2a0630e86110c15 0x16f40fd8ba1135d 0x166452a84e1116e 0x1fbc53288590c56)) (q (w 0x12942814a558c3a 0x19345a94a85887a 0x2b7e01f819c9533 0x1134579c0e70901) (w 0x1aac34c865f09a2 0x1432355c16d06ce 0x196c21e84a502ca 0x2d6e2c5851c95fb)))) (q (q (q (w 0x11d2545c0d71515 0x115c24e4b61873e 0x97c1484b8d8c1e 0x8342d84bb981ea) (w 0x2f162e18552841b 0x11ca5e4c5110a41 0x6a44b84bd3893e 0x2ade0ac8ab697ab)) (q (w 0x2f5e024804d0929 0x2546309838f12a1 0x120259ac3731669 0xe1a5ecc0ed09b6) (w 0x3043368bdb8d76 0x27dc08581070082 0xd842354bdd82da 0x1ad435186630182))) (q (q (w 0xa4c4f78047070e 0x136c4198bdd0262 0x5b407684471022 0x205e12c881686c3) (w 0x2f763da85a10c55 0x42a5efc60508f1 0x13e25f0c0ed028e 0x23225f1c4fb07c2)) (q (w 0x5b432f48c982da 0x2e0b6800a8cbf 0x22e2331c16d0cc5 0x5b433648b982da) (w 0x19960b686648cdb 0x1a6a335c16d0cd5 0x5b434e469b82da 0x1a5e0b686968d3b))))) (q (q (q (q (w 0x1a4a334c16d0cd1 0x5b40e8469382da 0x28b60b68a2c83a3 0xb4a436c16d10d9) (w 0x5b451e42d382da 0x3260b680c8947b 0x276a359c16d0d65 0x5b455849db82da)) (q (w 0x22ee0b688ba9563 0x67a0b6c16d0f3d 0x1df23cfc66b0d1e 0x1b3a5f2c77b0ab6) (w 0x2f365e68be78d4a 0x2da63e98b690fa9 0x1a6a524c5631491 0x1a3c0ce4be98cd6))) (q (q (w 0x1a040be4beb8cd6 0x3de07b848097db 0x179e0fb81ed0bcd 0x19c6030865f0ce1) (w 0x1d025f7c66b0d0d 0x1f9400b8011002a 0x166421985e297e3 0x2fce33683c68bc7)) (q (w 0x150a5fac1610689 0x125a5fbc2910be2 0x2fe622c861701fa 0x7025e5cbcb15a9) (w 0x1c2a5fdc1c70056 0x207a5fec0c30176 0x207e13a82770046 0x51c5ffc0ed020d)))) (q (q (q (w 0x74c0eb82f49803 0x6ac1cc85509807 0x13443604c058c26 0x6844674c0789aa) (w 0x191a467c29b1052 0xb345a64c099132 0x2c9630a8b249817 0xdcc23d80290769)) (q (w 0x16042c3862c981b 0xce41998803181f 0xce630a89ca8667 0x1aa24e5c5610a9d) (w 0xcf4140860b013e 0xe1a608c5850b0e 0x2dda609c6c10d6e 0x4225bbc5850b02))) (q (q (w 0x2c43594c158186 0xa7457a829e982f 0x9dc05d871695eb 0xb0c17582571833) (w 0x2b54308862d0f02 0x160c2c088030c9a 0x303a199c3330b0e 0x76440189590c9a)) (q (w 0xcce1998769181f 0x191a5bbc57116ed 0x56c27e4c1b89da 0x185c3054c1d883e) (w 0x98c2c2858708a2 0x30860798b36983f 0x2f6a611c0f30909 0x18c44014bdb8cda)))))) (q (q (q (q (q (w 0xa442f98832984b 0x1e04614c0f3184f 0x15340cb81a906fe 0x16145a187d90a9e) (w 0x3d42404c2b8b06 0x30be3068ad4985b 0xd5a618c2c30509 0x2fca019c033013a)) (q (w 0x160c19c409d87f6 0x27e441943398b0a 0x11445e949f981e6 0x30ce2288b1497a7) (w 0x309261ac89d092d 0x161c6124c378586 0x1e02612c2c30b02 0xccc3cb8611060e))) (q (q (w 0x30e461b83289873 0x1e5c11285810b0e 0x13943234c378666 0x53c3f285830b0e) (w 0x3094194833105fe 0xccc3cb8c37044a 0x18fc32588029873 0x30ee2c1858705fe)) (q (w 0xb0c401864b0c65 0x8942c08c3b0652 0x2daa194c3330f2e 0x1f941998797044a) (w 0xbfc60d43338652 0x161c61c83290666 0x30dc1ec83d50b06 0xcce131829c8653)))) (q (q (q (w 0xf560f381eb0a3d 0xf6616282cb0d39 0x306e1c2866d0d75 0x30de17f80e10549) (w 0x257e1c180fb12bd 0x30e60bd86850d2d 0x2b1261dc89d0939 0x52c1984ac585fe)) (q (w 0x30fe34e86d8987b 0xcc2620c5af10d9 0x9c3554c43829e 0x3116117886c8d57) (w 0x21b2623c17504f5 0x3062624c58d0b16 0x179260cc2c305d6 0x184448d4c4b8ae6))) (q (q (w 0x2ac248dc5830b0e 0x313e05f8c4d8162 0x1472628c1970e3d 0x19aa55fc521157e) (w 0x19243ff4c538e42 0x1ffc3a78c4b1006 0xca619485810b06 0x18c23ffc69d13b9)) (q (w 0x5543cb871705d6 0x312e2c0858702ba 0x315607380f10cd9 0x155c2ae83390fed) (w 0x1f942c08b128673 0xce419447e59006 0x15ac61543398e9e 0xed41ae88549857))))) (q (q (q (q (w 0x3c4332837f0182 0x129c360847f01ce 0x117c25f84471022 0x1f9427787b30aee) (w 0x11c3554c578fb2 0x14444c8851d0a82 0x1fbc3d985770e5a 0xcc42e885d316ee)) (q (w 0x315c3e586310586 0x2f8c2c085870fb2 0x1b420b841509f2 0x13ec3a7841f0df2) (w 0x1aae3f2832902ba 0x161c1178aa30661 0x2c5435446f98b02 0x1144250894114e6))) (q (q (w 0x1be443689e30f96 0x1fdc35583090606 0x13ec5f184171856 0x184456a879702ba) (w 0x16142bb85830b0e 0x1f94194874f0f66 0xce6401833905fe 0x113420b801d1479)) (q (w 0x13ec5f181070216 0x1214240804709f2 0x1ecc2bb8b371896 0x3cc40187e50652) (w 0x183c326863e8d53 0xc1c3cb85830b0e 0xce43c086a90fb2 0x246a19cc80305fe)))) (q (q (q (w 0x1aae3cb86a98c9a 0x161c0ae8aa30655 0xce440187e50b02 0x1e5c35488028df3) (w 0x148c3b446a98df2 0x1e5c3548781181e 0x304219cc3390df2 0x1aa630b82630e46)) (q (w 0xbc422289eb0e2d 0x161c13186a90c16 0x1f6430b874f0b0a 0x21b2354c33909ae) (w 0x136416582c50452 0x12bc17f832b065e 0x1da430b80c30c8e 0x161c26b86a90fb2))) (q (q (w 0x133c3d985770b06 0xca40ae8a0b0672 0x30402086648d53 0x208c419810b0166) (w 0x15dc2238c0701e6 0x2a822bbc3390f66 0x7642c185870c1e 0xc7c19c84cf03b6)) (q (w 0x1aa43c085770fb2 0x766194815d1416 0x5243f241db8d56 0x303c48487688653) (w 0x1e5c0ed87810652 0x7663f2880303b2 0x3cc020803f184d 0x1f9426b833883b7))))))) (q (q (q (q (q (q (w 0x9544b58a1c8653 0x161c183860f0c16 0x114419c84cf0b0a 0x15dc60787968aef) (w 0xca43ec8c1f0f02 0x1f62194c1d90f96 0x191a2c2c33909ae 0x161c612832b05fe)) (q (w 0x1aac19c84cf0b06 0x18c219ccc4b0c2e 0x15dc12b87971832 0x1da42c283390f02) (w 0x1f940ec87cb0652 0x76640185810b0e 0x19b2194c43f0a11 0x5140304339808e))) (q (q (w 0x176a2bbc3c70cf2 0x19645a9458187c2 0x1616069893c8b07 0x161e40f81e104e9) (w 0x1aa607c88270f45 0x66c4af46ab89ae 0x82410785428df3 0x302c2f988d48e2f)) (q (w 0x1da60ca81c28e9f 0x1e0607084d70901 0x1e5e20183fb0bb1 0x275a3d9c1591365) (w 0xe0c24147cb8c96 0x1f9662a866d0fb3 0x1fea3f7c6551105 0x119a3fbc71316ce)))) (q (q (q (w 0x17d2401c35f148e 0x1a562bf81cf0d2a 0x1f7c3f9861114a9 0x1b3c265491b8ef6) (w 0x1b4426546a58d4a 0x120c23f8c55095e 0x11a423583e7069a 0x19e403046cf888e)) (q (w 0x1a562be86948da3 0x13e41fc84bf0d81 0x111c27d847f17c6 0x22041e784fc927b) (w 0x1a5449e84d5180e 0x3c462a86650016 0x2162005c15d088e 0xf3e3a3875305e2))) (q (q (w 0x300434ac0bd0dfe 0xf1c1af8466927b 0x1354268866d1102 0x42c40884830082) (w 0x1d3449e815d0016 0x300406080b30e7e 0x1982005c271088e 0xf9c1b2815903b6)) (q (w 0x11ac4118a77095e 0x20cc1ff8b0d08d2 0x19860798811088e 0x200c3328c07079d) (w 0x20cc58685110706 0x3040798811088e 0x198405e86ff0166 0x1d341b0800b0e9a))))) (q (q (q (q (w 0x3cc419881107fe 0x2e223800b161a 0x36a1e7c2e51729 0x19865198a370062) (w 0x1b3c36683ff0d31 0x11ac1f384af0996 0x2202265c44708d2 0x13cc26a810718aa)) (q (w 0x276234cc44708d2 0x1d4c366c2e50cb2 0x11ac1b286990e8e 0x1d3439f8517088e) (w 0x1b3e5d2800b0e7a 0x1b3c0568a330ea5 0x1b3e005873d0e76 0xf9c1b281db0aed))) (q (q (w 0x11ac4118a77095e 0x111c41983ff08d2 0x26722bbc0f31022 0x24f60b2865914ea) (w 0x133c49e84d70e8d 0x2f437f82e30ea6 0x3cc4088577015a 0x1cfc3a6873d0d9e)) (q (w 0x1ff2005c5170016 0x24f43f946cf8baa 0x1e124afc7110fbe 0x844e3496b9086) (w 0xffc01086ae93d7 0x432523c4830212 0x1a642798a558042 0x1a66223846b08d2)))) (q (q (q (w 0xf9c40884af148d 0x291e223846908d6 0x1d3439f8aa181da 0x295c27e400b8016) (w 0x2e34a800a94af 0x295a34ac3df09f9 0x2a52bc3c71102 0x2e076881109ae)) (q (w 0x1a9a551c6110541 0x982168c2d103a2 0xbac49e42618cd6 0x10fc00880788d4f) (w 0x7f42cf861f084a 0xbac3178509025e 0x7640b286590b06 0x24f60ae84fc80f3))) (q (q (w 0x2d4e165817704f5 0x30c5b3cc010e79 0x1d4a5bbc00b0e72 0x1cec30883151412) (w 0x30c3a6873f0aee 0x2e94267800b0e72 0x1d3439f8aa116ee 0x2e00587390186)) (q (w 0xeca53ac64f14e9 0x20f25bbc567087a 0x1db43b1876b0c96 0x20f44418710972b) (w 0x220241ec61d0c92 0x6cc2a84c0b8cda 0xc3c18981dc981f 0x220a608c1d9053e)))))) (q (q (q (q (q (w 0x18743bc87030c96 0x15fc2be85f49833 0x30962b38b8a983f 0xa92615c1431231) (w 0xbac3b74c4b8c22 0x7645654c578e06 0x22660ec88989597 0x14da15fc3eb057d)) (q (w 0x1a5a62cc5930ada 0x271a62dc3030612 0x3176234846b07ce 0x317e3b088430fd1) (w 0x1e6a520ca410ecd 0x2bec3b5483f907e 0x1f9a630c7630eda 0x26c2631c64b0c92))) (q (q (w 0x164c43582c3188e 0x22dc159886e988f 0x14bc0f985f9135e 0x25d42c9856d18b2) (w 0x1e3a0f9c1d90c3a 0x1602437c6550cae 0x7d22c0c6a507d6 0x16020fac535005e)) (q (w 0x28222c0c7970956 0x1e3a4bac611062a 0x272a632c64d0c96 0x272e30685130b6a) (w 0x319e30883150c81 0x1daa4b5c96b0ea9 0x319a634c7610caa 0x31ae3aa87570c3a)))) (q (q (q (w 0x31aa636c5ff0a5d 0x28fa635c7570c9a 0x15842974a3f882a 0x3d607a89ec98df) (w 0xc424f6c51318dd 0x7640ee431183b2 0x1ee0ec807a83bb 0x23a2398c1d90e61)) (q (w 0x76416f48e983b2 0xb6e0ec82da85bf 0x23724adc1d912b5 0x7644b248dd83b2) (w 0x269e0ec89a692cb 0x268216ec1d905b9 0x7644cd49a183b2 0x20a60ec88289337))) (q (q (w 0x2212008c1d90021 0x76400a488583b2 0x5e0ec8016802b 0x29fa39ac1d90e69) (w 0x7641f24a7f83b2 0x2a7e0ec8a9e87cb 0x2a0a2f0c1d90bc1 0x7644264a8383b2)) (q (w 0x21c60ec8870909b 0x9124d1c1d91345 0x76446b424583b2 0x29ae0ec8a6a91af) (w 0x222a48ec1d91239 0x76411d488b83b2 0x2e860ec8ba08477 0x2e6a42fc1d910bd))))) (q (q (q (q (w 0x7644b94b9b83b2 0x30260ec8c0892e7 0x2f2a478c1d911e1 0x7644674bcb83b2) (w 0x233e008875a83b3 0x1e3a637c3050d35 0x5c3704c5f98be 0x262c16e4c718022)) (q (w 0x187448282811812 0x1902639c2630c22 0x211463ac6111132 0x1b6a422c64b0c3a) (w 0x2e6c0088c77802e 0x1c9a63cc431084a 0x31ee0088017002a 0x2cc1af87e5078d))) (q (q (w 0x2b0423484671432 0x98c5ea4c7d888e 0x31fe2b583b297ab 0x24740bf82e111d9) (w 0x31f43f04c8184c6 0x1e12641c77917aa 0x2c64186531902 0x2c3463e83609907)) (q (w 0xd84641879a86c3 0x136c26e84d7099e 0x320e061846898fb 0x8dc4ad4c858eae) (w 0x194c1a38343190f 0x1d543b08165062a 0x199c644c0c311c6 0x135c26e84db06c2)))) (q (q (q (w 0x111c0058c7d190a 0x322e056866698fb 0xd1c1a482e10621 0x25641888342991b) (w 0x32366468237047e 0x1fcc59e80bd1461 0x31f60058c7d015a 0x199a647c1a112b1)) (q (w 0x544674c7d98fa 0x8fc18848cf802e 0x1db2648c3430692 0x31f663e8c938186) (w 0x15bc0c185970a61 0x31f663e8666992b 0x14da64bc4d70fd1 0x32662b781830b2e))) (q (q (w 0x322263ecc7d0f35 0x193430e8c671832 0x136c1b04c89817a 0x133c64484dd06c3) (w 0x31f426b86670016 0x1d8403c88e29913 0x326e06180ad0ec6 0x326c1728b3d12bd)) (q (w 0x135c23480ad017a 0x2c63e84cf088e 0x99442f495f9912 0xb9414382810e62) (w 0x21c643888768e63 0x2cf600880170d8d 0x3226188885f068d 0x193464882e905b2)))))))) (q (q (q (q (q (q (q (w 0xb9432688709937 0x327611b888490e3 0xd241a1830f10bd 0x269c42f896e993f) (w 0x301a4b7cc9f05b2 0x2ea433289cf06be 0x1dbc12a81870f22 0xf3c4568281050e)) (q (w 0x2f406080b30e0a 0x321439e8787015a 0x1c123c3c667088e 0x1e1c632888313d2) (w 0x257c30e8447190a 0x2684443478798fa 0x17f413289a892bf 0x27a606187549353))) (q (q (w 0x7640ee82691229 0x10c5cb49158c22 0x31f603880369753 0x321633680410905) (w 0x5740598c550216 0x15c44bf4ca1888e 0x328e3f9897f830e 0x24f465083df078d)) (q (w 0x111c23380251432 0x32145f04a198cce 0x321622380b301da 0x191407a83390905) (w 0xce61e3830701f2 0x1e1c3c284dd09b6 0x111c23380250006 0x2b46514ca18cce)))) (q (q (q (w 0x111c233835f06ba 0x32863338ca10ea6 0x328e14286070a65 0x31da5c0c5651701) (w 0x1a6a63bc011002a 0x1db2652c2c50596 0x1e1c65087850f12 0x329e64283c69943)) (q (w 0x329a654c0c30ec1 0x2b041af84dd09b6 0x1e1c223846908ce 0x322c4604cab8f7a) (w 0x1d4c6508cab0fe6 0x322c641876c9917 0x134450c4c83888e 0xffc1b04a1989aa))) (q (q (w 0x2f46418c191066 0x1e1c50c844708d2 0x15bc2c9853686c3 0xbc42b88ca29917) (w 0x32863ef870f030e 0x14cc2d585f913e9 0x1c642b881870baa 0x328432588830e22)) (q (w 0x133c19c83df07d2 0x11a401280ad0f0e 0x1874223846706ba 0x306426d883d1906) (w 0x2f450c80031906 0xce6223878708d2 0x306419c83ff1065 0xd8450c8469017a))))) (q (q (q (q (w 0x2c6418787088e 0x1c3c325891c8673 0x2b405e88ad120a 0xce41318a1908d2) (w 0x320c3c384cf088e 0x7ce32481f28673 0x21621b0c0c30ed5 0x286465489e9169e)) (q (w 0x111c3c3833908d2 0x16ac32144db9906 0x20f616f86328f0f 0x247632582df1081) (w 0x32a432589d70636 0x199e308866711c6 0x199a50cc573160d 0xce464184cf09ae))) (q (q (w 0x76c51e433989b6 0xa7226dc0c10216 0x169444c83cb034e 0x23b4318817f030e) (w 0xbc446688d114d2 0x199e30e861104c6 0x329a466c4471065 0xce42558c010182)) (q (w 0x19b2468c4dd0006 0x42c4fb80c103b6 0x291a641c0f91046 0x19940608ca18aee) (w 0x4c407a8293008e 0x320e07c88cd1906 0x1fcc19381871861 0x17c445d8803045a)))) (q (q (q (w 0xc1c3d18bdb04aa 0x42c3cd86fb03b6 0x111c09e816502c6 0x4e2193c0f3119a) (w 0x4e651886531116 0x175436c853f0419 0x4e43cd8645190a 0x2cc1938a75100a)) (q (w 0xf9c23580ad0182 0xffc35283eb07c2 0x1e143f4871b119a 0xce425584cf088e) (w 0x41a005c00b0006 0x2f40798139827e 0x2342005c00b0f0a 0x210c60c876f0992))) (q (q (w 0x16c2106c3390016 0x3214103853f0db2 0x318c2ea85810c8a 0xf841f588cd18ca) (w 0xf9c223846b0182 0xce425584dd0d4a 0x2e4c5a7862e840f 0x1a941f3846b040e)) (q (w 0x187426b84ab088e 0x81e26e83391086 0xf1a193c36508d5 0x81c26486c11906) (w 0x12ac00584dd041a 0x2e00184d70672 0x3002103c1871701 0x317c639820d815a)))))) (q (q (q (q (q (w 0x135c00584cf0fd2 0x132644c8aba87d7 0x98c44382ed05b6 0x194c64042ed8c22) (w 0x22ee42287529117 0x1e6c60080ad05d9 0x2162176c6671116 0x234638d864b1342)) (q (w 0x21144458c010f35 0x22ec17688d1017a 0x2e267800b07d6 0x13cc26184db0d31) (w 0x23341ff80f30956 0x17c44018b9485db 0x1d5c1838aab0f66 0x1a940b181650dd2))) (q (q (w 0x4f441180bd11c6 0x23341ff84ab088e 0xce43ac82ed0ec2 0x208c05e858087d7) (w 0x136e17681590462 0x13ce32582eb1081 0x1d5c27988e31941 0x1dac21f86e909b6)) (q (w 0x192c1f58a750a12 0x3cc3b682ed0ec2 0x2c3ac8339099e 0xb5c1738c8885db) (w 0x42a16bc6531922 0xc6c5d042e780ba 0x192c30e864107d7 0x184426b87610eda)))) (q (q (q (w 0x133c00582ed0eaa 0xbb6181886c8017 0x136e11c824303b9 0x15de2bb80f3148d) (w 0xf9c25584dd0d49 0x12ae3d2844708d6 0x12ac26ec0ed1745 0x9c419c84d71952)) (q (w 0x59416b43398016 0x291c19384ca85af 0x111c06180ed154e 0xc9e19c84ef0016) (w 0x31419cc0ed0271 0x1cf2005c00b064e 0x3163a9873b12ea 0x327a193c18711d9))) (q (q (w 0x2452255c16505d6 0xc541a08237047e 0x92c5e583408997 0x13b22c0c611062a) (w 0x1a664eb8929081a 0x20ba0ecc89903b1 0x62352c6490b36 0x660088017002a)) (q (w 0xe6a401c1750a3d 0xed41de80550ad6 0xcb2445c4e70a02 0x181c298432d8406) (w 0x219e11288669177 0x233621e85730bd5 0x6fa468c37f08fd 0x5dc13a4915844a))))) (q (q (q (q (w 0x318c5674a758596 0x2e92553c61d0fce 0x90c2f2400b8016 0x2cf25a7c5690b6a) (w 0x546384b3d802a 0x2e5618781dc9727 0x30661828229065d 0x15ac59286070f55)) (q (w 0x30c6104819e964b 0x1eaa638cbb901ea 0x2dc2639c7270ad6 0x2dfc4664c818352) (w 0x21ea5bfc24b0ae6 0x7724b4c2e512d2 0x19642554c838582 0x15c442f81c88957))) (q (q (w 0x2e52642c1871782 0x1ae41c343138626 0x30433643878d1e 0xd6c6394b958166) (w 0x1fcc456871098e7 0x235e32d88d69913 0x2b3c2b7859318d9 0x2fec0ca81c09923)) (q (w 0x22464488b249943 0x1a9a592c1e702f9 0x150c3fa407980f2 0x15f42bd81970352) (w 0x1f8c42288008d4f 0x2c3b3877f09ae 0x1a9c1504845899e 0x2c3a6881101c2)))) (q (q (q (w 0x184413188451947 0x211600587670efe 0x11ac3f680ad1711 0x200c4e34b8994c6) (w 0x300405680250506 0x97c3d883c10af2 0x17d412a8b89108a 0x111c3a6857d0afe)) (q (w 0x191212fc00b0ece 0x97c07d8483008e 0x2c5208447108a 0x1c52422c0c304bf) (w 0x30043ca84ab0672 0x200442284d70fc6 0x17d412b877f0e9a 0x111c12f857d0afe))) (q (q (w 0x184465144ab8016 0x95c3bf82550956 0x15f4223857f0bea 0x2592005c00b04be) (w 0x154212fcc9f190e 0x5cc01b44ab92ba 0x2116078866a82e7 0x9fa4aecbab12b1)) (q (w 0x5fc44c496582fe 0x2576131895c9713 0x243a643c39b076d 0x16e42a74c9f8306) (w 0x236626b88d89947 0x329e11c81a3038d 0x32ae2c9856f0a61 0x772656c5a103b9))))))) (q (q (q (q (q (q (w 0xb745ab897b121e 0x2d5e0e281c90422 0x2d5a657c161067d 0x2e541e34b57830e) (w 0x32ce0238bda9963 0x77265ac1e10bad 0xa04143826502fe 0x13541c08484996f)) (q (w 0x16bc0cc85429973 0x1c0417587569977 0x32fe01f879e997b 0x27d212fc16504bd) (w 0x2602660c5c10c1a 0x14da661c5bd0472 0x2cfa662c59506da 0x23441dc4cc7899e))) (q (q (w 0x6241ba853691a3 0x6241ba81730ae2 0x275601389d482e7 0x32ca664c5f90a65) (w 0x120c408829107fe 0x14642354cb3888e 0x332e3328c5a8a33 0x2072666c4330bd9)) (q (w 0xe045f94ccf828e 0x66c5f44bf38706 0x26ce0af89b299a3 0x5f24bec57112f9) (w 0x334e13b82790596 0x284a341c6830ce5 0x8c456c4a138ad6 0x31be1808c6e95b3)))) (q (q (q (w 0x32ae56685ff1955 0x167c1b68c6d0c55 0x335600f827a98db 0xd02168c1e705a1) (w 0x335e125859b0626 0x18ba265c61d0995 0x84c4424cd985be 0x337615d831099b7)) (q (w 0x170c31f4cdf8c82 0xbac38989a70622 0x275a670c61d05d2 0x338e30e863f081a) (w 0xa82672c0ed1631 0xb0c13d4ce78136 0x33ae20b8a3c99d3 0xeda676c21b0b91))) (q (q (w 0x166c1884cef86fa 0x33ce30f862e99e3 0x33d6372859b1131 0x244a67bc13d1045) (w 0x179267cc70111c6 0x268c2da86e519e2 0xdd40c7853299f7 0x33fe029855099fb)) (q (w 0x2dc2680c2370681 0x217c0e34d0384d2 0x341e2ab8cfa9a0b 0x269c617c5c3185d) (w 0x20ec6838ad319ba 0x1f9c2af87de9a0f 0x342e2e1854e9a13 0x34361ba81891701))))) (q (q (q (q (w 0x33ea687c2150b91 0xe2c2a94d118ace 0xba41888c2e9a27 0x1cdc1894c2f934e) (w 0x25bc4f988969a2b 0x2c3c12d8c5c9a2f 0x341e683874a98bb 0x39c42a8a55138d)) (q (w 0x156c3a54d1981e2 0x347667d87649a37 0x206268fcd110ef9 0x2152592c8f3164a) (w 0x146e00588610a36 0x32825b7cb6f0ecd 0x34863bd8ca18342 0x345a691c8190ec5))) (q (q (w 0x34744dc4d178626 0x34762ad85170aae 0x347440c8d1f1375 0x156c683885f1942) (w 0x328600585570a2e 0x1d842ae8cc30ed5 0x1c0461789130eca 0x111c69188190e72)) (q (w 0x238c4d38ca10016 0xba416c82e505d6 0x16f43a84d1d8586 0x341c39d855d1596) (w 0x164c2de85e49a0f 0x345c617880a9a3f 0x341c42f8d211a3e 0x155c4d38ca11a3a)))) (q (q (q (w 0xb6417482c30016 0x20ec17282eb11c6 0x1fc42ae87ea9943 0x32863268ca08fd7) (w 0x146a53dca7b1505 0x166c5a7451b8186 0x2b743b78acb169f 0x1e4c59f85b5099e)) (q (w 0x2c30e873d0ab6 0x32842e5883f1942 0x7744788d0a907f 0xdb44614d078c1a) (w 0x182c22d8a051187 0x2cec6838d0b84da 0x144c68686d7193e 0x1e443c9897d0c1a))) (q (q (w 0x20fc3cc855f0aba 0x2c2ab873d0c3a 0x157c522483f9942 0x291268bc83f0016) (w 0x1b5a41fc83f0b96 0x25f459d8d071a16 0x343464f861d0c1a 0x157439e87930a26)) (q (w 0x345c3c8883f0f32 0x20fe650800b0aae 0x2cba650c59b03b9 0x16f45654b2f8b6e) (w 0x345e16f82f31a17 0x2b2a68ec61f0c61 0x17244944d1f8b86 0x32b63108cac9a43)))))) (q (q (q (q (q (w 0x21b2691c59f0c55 0xfbc3da4d2584b2 0x18bc65686329a4f 0x338c6904cad85be) (w 0x34a615982f49a43 0x2f7630e885917ba 0x3292693cd270c55 0x170c4774d2b8452)) (q (w 0x31062d68c4091df 0xdb421a807507e9 0x12e422e4d2d8b3e 0x9a446582c10152) (w 0x117625189508153 0x26d225cc4e91719 0x184c524495184c6 0x2e3624f8c329493))) (q (q (w 0x2992619c56d1989 0x19543614a658c96 0x2cbe2b38b2e8d87 0x2f6245cc3511171) (w 0xd344e34bd9889a 0x30263088c08938f 0x30d2543c613150d 0xd3c5ed4c358c2e)) (q (w 0x27ae1a789ea97b7 0x2a7246bc16511ad 0x1ac0b94cc58c92 0x330e3278cc282e7) (w 0x33ea670c64d19c1 0x192468b4cfb8ca2 0x1abe1a686ae9a2f 0x26a2609c34f1825)))) (q (q (q (w 0x15e462449a984c6 0x2fce1a78bf29893 0x333a66bc65719ad 0x15ec6204ccf81d6) (w 0x31c60028c709883 0x32ca265c64d0995 0xbc44394b0d961a 0xebc65385a49967)) (q (w 0x77423a83f10762 0x340fb819304ca 0x182423c852d163a 0xa1c14086030c62) (w 0x27aa296c2f101aa 0x188465049eb8082 0xb7c58ec62f0c66 0x109c2df85ea9943))) (q (q (w 0x223430f8b928b7f 0x180c1524ca78c5e 0x17fc3184d2f8bee 0x21262b688489a63) (w 0x42699c1eb0bad 0x16c269ac431084a 0x2f437f45b1987e 0x7742b188ee987f)) (q (w 0x2a644c85130152 0x300c69082b30639 0xa4c0238bda9a6f 0x111c06080f31066) (w 0x22b44814d3981ea 0xd52456c0ad0f06 0x1efc5ab837500ca 0x8a434e47bf92fe))))) (q (q (q (q (w 0x346c3a4497f845e 0x23bc16e80a896af 0x1d2c2898bad0c3a 0x2eb62ab8ad315c2) (w 0x346e53688990dc9 0x25ca69dc5930c61 0x1684487852f1a3a 0x187428982df0152)) (q (w 0x2f744eb40a991de 0x1d1c3258b3d09c2 0x2cec05486ff1286 0x20fc18f845f08fa) (w 0x2b4c2ab85131186 0x1ce4570874b0c2a 0x65c32240a98016 0x155c5bd837f0aa2))) (q (q (w 0x191630680f90016 0x2b4c570874b0a26 0x250e39d890f907e 0xdfc61282171741) (w 0x133c372844708fe 0x25ce30e8649167e 0x2d5e57d800b16ae 0x2f762fc8607053d)) (q (w 0x1cec5ab890f0015 0x250a054cb570152 0x11f422f80a9175a 0x2262054c00b16ae) (w 0x243e32486e5169e 0x250e3b1855b0ec9 0x3dc5f183f91825 0x53c57789e308fe)))) (q (q (q (w 0x156c3fa87e109ae 0x1dea07bc00b088e 0x38445581d90d56 0x135c5778481082a) (w 0x155c22380f70fbe 0x2c4b986490152 0x146c3be40f7907e 0x76228dc00b0ab6)) (q (w 0x26bc267848101c2 0x184421e88ab1132 0x19240548557088e 0x1e243bd48ab8016) (w 0x25cc4a188ab0a36 0x2bec07b883f0016 0x22ae3c487788a37 0x31ea5a7cd170e25))) (q (q (w 0x3314565840d096a 0x12d653686490e6a 0x42c26a81db17b5 0x57456e80f31066) (w 0x1cd622380b30182 0x3da5abc55b0e21 0x12d454040f795f6 0x156c48782630a2a)) (q (w 0x13bc32a82891236 0x2a4005851b01ee 0xb744fe81dc896b 0x27f65ab87f69237) (w 0x220c4fe81531045 0x3dc32a851b0c3a 0x25cc25a8be5107e 0x18743f744b58016)))))))))) (q (q (q (q (q (w 0x12d405e865513fa 0x3dc28d800b12e6 0x12d40c38caa896b 0x3de054851b01ee) (w 0x12d6456855f1911 0x30c05e89bb1372 0x14e46008735015a 0x146e07b800b107e)) (q (w 0x20fa39ac9c10fd5 0x17fc31747eb9802 0x2b414484b48fdf 0x12d606189b9017a) (w 0x34e417f860d0f95 0x2b7441984cf07fe 0x34243f584b51376 0x1cd429c84470a36))) (q (q (w 0x341a25ac00b01ee 0x22645b8860704d2 0x111c45a451b8352 0x12d40548b9906fe) (w 0x291c0ae8d18915b 0x11a41f3834d0fea 0x295245ac855088e 0x20243fe86af02ba)) (q (w 0x22b425f88b50aba 0x12d428b80f70016 0x2154223846907ce 0x1f8c5504809907e) (w 0x145c42a834d1012 0x30c3b2434d896a 0xd84654855d115a 0xd3607b800b069a)))) (q (q (q (w 0x20263b5855d0ec9 0x327c00585570a35 0x12d400585570a26 0x116c47b48ad8152) (w 0x341c4be8b930dc2 0x230c30e860d1676 0x2a42898c9f1a1a 0x1aac0058557096a)) (q (w 0x5a45ac83f069a 0x25f43ad826d123e 0x341c68688c31676 0x144c64f861d0c1a) (w 0x2c2ab84b50152 0x23dc45a88aa91ef 0x202a455c83f069a 0x22ac45ac8090f12))) (q (q (w 0x3dc41f800b069a 0x202406187ea869b 0x22ae07b800b115a 0x5d413d82c310b1) (w 0x2a442a835d1702 0xd3606184b5069a 0x144c1a686450ea9 0x22d441f88ab096a)) (q (w 0x20fc45580f70016 0x6845da829c81ef 0x14dc66486291236 0xc9c1778263030e) (w 0x1fac05687be869b 0x3dc054800b0aae 0x5e40b640a9896a 0x11ea07bcb5304f6))))) (q (q (q (q (w 0x33453c44b58062 0x191618a8ce28c53 0x17aa3dfcc2f1075 0x12d449747eb8b72) (w 0x1ebc41744b586f6 0x19b44ee47af8c3a 0x9dc17f8938907f 0x95415248ab8656)) (q (w 0xcac695832e915b 0x23de2528a2a916b 0x247e28985631161 0x2d9a49cc0d908e9) (w 0x336c1a449738f7e 0x84c0ee49fd8686 0x92c66b85ec9457 0x2ec461b832a948f))) (q (q (w 0x29e61668b2902a6 0x2a860fb81f10385 0x2d9e6008ce50f1d 0x2e061ad83570f55) (w 0x192c48e87af1a3d 0x1d5c26e87051727 0x3da5b3cb671802 0xc8c07b4bad994a)) (q (w 0x41c0738844976b 0x211613b89c50646 0xb1e16382cf0d35 0x11f45b38c2f0995) (w 0x8429042cf92e6 0xb3c600876e92e7 0x196447b894c96cf 0x2a43ba8107027a)))) (q (q (q (w 0x2bdc38148f781da 0x1de4076810702aa 0xb3e1678b6711ee 0xc96161832513c1) (w 0x71247bcc010ead 0x29dc0cb805b0ad6 0x95c43081750522 0x23de16788f701e6)) (q (w 0x1a2c2278c1f0d25 0x79c154819f0f3e 0x1eec104801f03b6 0x2184416829114ee) (w 0x3cc144800304ae 0x11545aa80d88d27 0x1294580847b0c02 0x23da4a6c3710cb2))) (q (q (w 0x1a4c39c48f78f7e 0xb3e167853911ee 0xb2c13d81e10661 0xa44023848491ef) (w 0x12945c840fb81f6 0x2d9e118833093c3 0xd525c8c4a50f6d 0xdec1bb8015002e)) (q (w 0x304e020848486ef 0xd3e1a7835108fd 0x26721a8c04117b5 0x10342a68b2f0ac6) (w 0x12dc1f98b39080e 0x1e43f7812b025e 0x1c2c17581650b06 0xf3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,1062977070777794597),(5,6980034645),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(25,896324638145159302),(33,468430992672219143),(39,13825794191),(51,8560081976655388745861),(60,42540427923883354902018627071860441116),(61,4422080338314117699579800034803847),(67,77380144848956864486310063),(72,72845344589573134576918664),(78,2150170653798360943369593620054020),(84,16979255381),(98,122057065496630),(100,207993875794555023565875363844),(110,116560313417877),(111,132506654974145),(122,47832917008403),(123,2150185501824687082370019671310342),(125,423386197420032007),(140,436884902144081949),(141,1153054010859249824),(144,27808282570471177405546516),(156,1946337300),(160,35738154885149),(182,2150098844208105591415719610859524),(183,139104194404535),(184,1040457422433869993),(185,9298240002965606924421),(189,1315079681447600132),(190,1315106069726666756),(206,1324087980348203014),(207,1324114368627269638),(218,609136625549358428175966994566),(232,1806001728584532012),(236,100616858050710),(237,47832446869511),(238,12483674284),(249,1139543212245631172),(250,71335072983970160288530573),(257,468430992873758767),(259,1040457421158785193),(261,4362584124),(262,9999933505),(275,4362461201),(285,1139534413736370321),(290,139101174423712),(303,9445746381770603176093),(304,163425616602537183589726994436),(311,100067639189659),(326,463906499438460975),(333,104465886920854),(337,67708074096648892068585638),(349,139103590424749),(351,1639370194458222636),(355,14905446628856040898589),(359,1139537711398051860),(360,32038895677780574146437148),(361,32038784983802034472189980),(363,123708011520157),(365,103915996954781),(366,139100905971886),(367,139100905914525),(371,17593662578695),(374,2150158270771006118245676999884844),(379,1135012671898681500),(380,1130509071734243476),(381,1135011022027219100),(382,486445941139071012),(392,12953575596),(393,106115691372716),(402,626473221911560912426808877089),(403,1031427681043259561),(404,1153045214564450449),(406,257522661737749244834262409248),(409,1107989974220185766),(412,5838708756),(414,103366241173637),(421,80273342496835),(422,76473118411307575621886121),(423,6308945987),(424,3763487110841554247684),(425,59380540940355),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(432,1080962874132307989),(435,1459212463857246212),(436,1459221259950268420),(443,1031444175731146949),(446,1026937276964839556),(450,1468220762757849094),(451,1328617970402385926),(461,1035945575865442438),(482,6510313559),(483,15053020595190753755202),(485,112709740839044),(487,1139514621720789020),(488,113809252466820),(490,468429893160902701),(491,120406322233476),(492,15089914069593136472110),(493,54429382639636),(497,1153048511153365167),(498,1108018014384038060),(501,1153060609606541495),(529,277330608654923736974124138512),(541,15369691349),(545,72846082459336082153635976),(558,127008694296791),(586,999917878962077846),(589,123709488226454),(597,609136625549358419929361334407),(599,52232909922324),(602,8560320698775210991749),(604,120410953269398),(605,4362567735),(612,9076622340865188528297),(613,9335016377732780449961),(621,132503634845865),(622,5838905373),(633,139103321989277),(650,15436906723),(652,3726688205987186515988),(653,1044962119425294505),(657,4161200181),(662,139102516584605),(681,1071984270166769830),(699,3911101603527679991828),(704,9445872508949119819945),(706,1031443076219117701),(707,247607957346947703477683503110),(711,33853944758301934177763377),(712,1648379043718479918),(722,1080994217999302828),(723,1135039063399170220),(724,1135037413527748780),(728,33551602663459632861003820),(729,127005405552775),(735,9445818460806728515759),(740,1080995317645164718),(752,1139545961829769406),(753,9445872508952140120269),(755,8892402627796626940069),(780,1071984270166909094),(781,219910580682810),(787,9076816018191502762162),(788,118761551274131),(801,140753462083774),(802,9445872511698838495415),(815,1751936540138848260),(816,76472380379407893694480530),(817,1769950938648330244),(818,1787965337157812228),(819,1139511323186765981),(820,1751958533056086060),(821,1823994134176776196),(822,1842008532686258180),(823,35737349513248),(824,2435051291319650533380),(826,3252489),(827,53330676531260),(828,3350793),(830,9445818460808339390640),(831,3318043),(833,2400521),(834,3252517),(836,3186983),(838,3252519),(840,3350823),(841,459414994439020564),(842,436899746557763616),(843,1783483730447679532),(844,77380587615846232481251518),(845,1819512527466643500),(846,1842030525603495980),(848,3350833),(849,14499618272979467206722),(850,16980517037),(851,824251651749404776),(852,51682885509175),(853,53332152950839),(854,3219781),(855,32040223973969267557703684),(856,3318085),(857,3099395315889445421062),(859,3252551),(860,3318087),(862,14942340130748496445506),(863,3318097),(864,14610298737421724516418),(865,9335137996365679403184),(866,80273342496875),(867,92368775725188),(868,127008492937429),(869,1026900988382969956),(870,9335079445720085209256),(871,8854932610720404930640),(872,1841981044291584004),(873,954843394345042004),(875,864771401797632064),(877,138548264091780),(878,1080944183911415920),(879,963850593599782998),(880,819735405523927094),(882,139104396042430),(887,123709756686490),(892,468430991934283783),(894,132506252411087),(900,9335137992516784791700),(907,468430992672546863),(910,56631627399206),(911,60480052568102),(912,56631627014151),(913,968374537145360519),(914,9076798003793396162710),(915,1035908187637710950),(916,1085494515534733448),(917,123709353525382),(918,59380540940324),(919,9298244508218461790415),(920,1139516820744904852),(921,76473413554725100480798930),(922,131956832239721),(923,9334921796642577686697),(928,1008886589873487968),(935,436895897461628957),(941,810728206269186100),(948,4706083583113257583045430704406660),(952,1139534415212847287),(953,77380587588827933520355534),(960,83019638169682),(963,140752388079727),(964,47833118335029),(971,508963938873499696),(975,30830043577577798159613956),(977,47833118335026),(979,8560329705973257527462),(981,8560329705973257527465),(983,17181941933),(985,62126769553425),(986,9445872513900076630220),(987,77380587588826833606058132),(989,32989040254996),(991,16980435137),(997,1139545960756265150),(1004,463918595878076423),(1010,123616465476733269268643844),(1013,77380144830941916288123055),(1019,1153047960591581212),(1023,2292174757820739162940200808988716),(1025,743153319124181090),(1027,1013431976445870225),(1028,1080990366486569012),(1029,1080990366620786742),(1030,1107989974220185750),(1031,846776247090651269),(1032,51682885672982),(1033,8523332619641111781512),(1034,6510272582),(1035,46733271195701),(1036,46733271162933),(1037,972895731106570438),(1038,46732801212438),(1039,247607957346947703477347958790),(1040,8560329680133324923046),(1041,47832447057940),(1042,140753462083795),(1043,51682885394454),(1044,100617260728470),(1045,34088551882774),(1046,47832917008437),(1047,17181941996),(1048,999917878962176150),(1049,47834259308599),(1050,972894631594729605),(1051,9076798003793396162695),(1052,495453140528439366),(1053,16980123836),(1054,1153060608666878109),(1055,2292174757820739162940198124306436),(1056,17181941948),(1057,16980123829),(1058,8214625979663434008118694557138964),(1059,508967237945262128),(1060,1139543212245663940),(1061,1062975421309026473),(1062,132504104640672),(1063,9076843046387410722982),(1064,1040450275608510614),(1065,118761551708365),(1066,47834460618772),(1067,140754468831420),(1068,16980385980),(1069,122601385639958),(1070,135802303979668),(1071,106115355779241),(1072,30240126828564),(1073,118761551667348),(1074,9445818439364976648352),(1075,105015239254048),(1076,139104999669869),(1077,1153060609002873020),(1078,262470492037476332793191841836),(1079,1157564208629153856),(1080,1139543209829376169),(1081,103366241001619),(1082,117110606307475),(1083,9445818439365111021737),(1084,118210855846020),(1085,1153060609606557877),(1086,118761685950612),(1087,104465887019158),(1088,123314344747336099095494722),(1089,1153060609606459549),(1090,1153060605445677230),(1091,103366375415956),(1092,122602056712224),(1093,4564094347369037473442706173911176),(1094,1153060609002676412),(1095,972894631258988691),(1096,1040432130579153028),(1097,8781695141206178586793),(1098,4362526773),(1099,855784546259771542),(1100,12819292332),(1101,7859195784293474664596),(1102,116010759012502),(1103,1139532766213980314),(1104,46733808001044),(1105,8892344072204706979976),(1106,77380144857964063808397509),(1107,1126021967331434643),(1108,8560158544446727987336),(1109,609121813218970453612662358036),(1110,9076653868810755031091),(1111,1085473624411127944),(1112,1044961022799683748),(1113,45633759518740),(1114,122105677222655503794348064),(1115,1153060609338491102),(1116,32039670540121858879045636),(1117,1062977070777655460),(1118,32989040255012),(1119,619041958920279965994392551591),(1120,1031424932129874068),(1121,1139538264443338957),(1122,9335160511064274591891),(1123,34088551882790),(1124,17282012711237326575327518455906025508),(1125,9224412492627606724791),(1126,9445818464106471358633),(1127,981897982156111924),(1128,70125667413868634723508306),(1129,9335160511064878760114),(1130,436895898602479645),(1131,1085491218207924381),(1132,53332488675393),(1133,9445818464106941382829),(1134,633901471333153050184327495884),(1135,16845750444),(1136,62128917299217),(1137,98966516178965),(1138,1153027620096827559),(1139,414377898519330836),(1140,633901471333153050184327233708),(1141,10133700628),(1142,103366375415972),(1143,1044962122512392367),(1144,1040433780048076967),(1145,46732935602212),(1146,1031424932129906845),(1147,292763115857379348),(1148,125908377288852),(1149,70126147096801536703266948),(1150,3691249684),(1151,9335160511064610136211),(1152,382843355278901268),(1153,1080949679992774677),(1154,99517749108884),(1155,46732801359908),(1156,46732935602208),(1157,515045322516465967765447049350),(1158,53332018651189),(1159,1139543212379529385),(1160,105563586043937),(1161,436895898602283028),(1162,761199607497687089),(1163,869299193499615293),(1164,436900846605959197),(1165,1153060604975890604),(1166,139103321833629),(1167,127008962683044),(1168,3691397158),(1169,30238717313031),(1170,9999482902),(1171,4362526758),(1172,1153060609338491070),(1173,6715317457704702353462),(1174,30240126844950),(1175,8560320698775009263749),(1176,29139205685253),(1177,1823994134915096582),(1178,53332153073696),(1179,29139205799955),(1180,65289853518020263967604868),(1181,1107989974219120663),(1182,53332488618049),(1183,117112082825237),(1184,9224480046622218576019),(1185,1035953270701236276),(1186,35737819324454),(1187,9445818464106941358256),(1188,4058752127208035762198),(1189,819740899793092629),(1190,76473007712838081375010948),(1191,14362534021),(1192,959367338091946117),(1193,972895730301067411),(1194,1126023616330735799),(1195,74357239909522245437104278),(1196,106115557138606),(1197,106115557081245),(1198,9076667382909313130665),(1199,1153060605110165652),(1200,103908211351581),(1201,1153054011328946352),(1202,846776247694762153),(1203,1153045214162165920),(1204,1153060605781254292),(1205,106115086336052),(1206,1139548159779283132),(1207,9445872482560169549984),(1208,106115154460838),(1209,3837377684772436910085),(1210,139103120662711),(1211,103366241058837),(1212,9076843046387410083975),(1213,124807187701924),(1214,127008962322567),(1215,15089945617330784911409),(1216,9445818464106740195504),(1217,1013428677844189334),(1218,1040432131183132807),(1219,1031423832416821381),(1220,1153058960070656111),(1221,1108016912255041711),(1222,1153060605110141103),(1223,1153060607123431581),(1224,495453140528439334),(1225,1040435979809628310),(1226,8560329700476370092167),(1227,1013428677844287638),(1228,1126035161671917631),(1229,100617462055062),(1230,633901773527669405504108732564),(1231,106115154485398),(1232,1153060605512835253),(1233,132506654875825),(1234,8301994194459203772564),(1235,139101174472878),(1236,9445872498503692230835),(1237,1153056760510529715),(1238,9076870068535266418886),(1239,9445840983753674440876),(1240,9445872506202756776100),(1241,508960088569397265),(1242,959366238378991749),(1243,824258248953725061),(1244,1080989266974941236),(1245,1080989267109158966),(1246,138554573095017),(1247,1080989269122424916),(1248,131956831232101),(1249,7785350250756039655556),(1250,454892702778163205),(1251,3689691126247949647876),(1252,9076843046387410346119),(1253,132506655170726),(1254,53332018757661),(1255,56826191711672146827321412),(1256,1080994217999302821),(1257,140754468921532),(1258,3136216737647807332357),(1259,1153060609338359998),(1260,9445872501801958678696),(1261,1787965339640979460),(1262,123314603042287727034376258),(1263,4169459613798752714829),(1264,125909182619796),(1265,53332421550112),(1266,1153058960070008927),(1267,62129588469808),(1268,819754093932625941),(1269,3689691127350883926025),(1270,1085497268072390852),(1271,4161200147),(1272,8892375602351109079176),(1273,10805764116),(1274,1139545961628704990),(1275,5704515603),(1276,47833453936695),(1277,8818052631172441571373),(1278,1153060605781311648),(1279,292768064196575261),(1280,118761685926095),(1281,1153060606586691772),(1282,981897982156210240),(1283,9076798002144061571095),(1284,1139545960554700990),(1285,508960089911697440),(1286,122609573044256),(1287,4161200178),(1288,14430150804),(1289,1040432130579267720),(1290,441397847553171511),(1291,1126030763626258622),(1292,9445818463006959730857),(1293,139104060186812),(1294,1108007568553975958),(1295,1139545961830138078),(1296,1139543211775811774),(1297,1085489568940482741),(1298,468430990793400358),(1299,1135025315879510148),(1300,30239858483222),(1301,105015844151468),(1302,262473817100029646078455365636),(1303,3837386691975785865248),(1304,106115557138460),(1305,1139516820879220884),(1306,486445941273698372),(1307,1139516820879220900),(1308,1153027620096893104),(1309,468429892825489444),(1310,2150165702038093121384051967574020),(1311,1067468018236063792),(1312,7181172788),(1313,141304223629376),(1314,17247895616),(1315,5192923329041046888836042277183657),(1316,130857387729111),(1317,132506655146199),(1318,5839044627),(1319,103908211408928),(1320,105016044560416),(1321,108312969494662),(1322,37935298805765),(1323,8275485590897981956027835883208736),(1324,127008023158934),(1325,968378385771700374),(1326,9298118379386046660742),(1327,1085494518219202729),(1328,743153319124181060),(1329,58830852235332),(1330,1139545961830031567),(1331,1153060609002479789),(1332,16980517052),(1333,981902929958592644),(1334,139104395632813),(1335,981902380337037398),(1336,1108016365452378302),(1337,972895731106373767),(1338,454899300049502253),(1339,47832446959624),(1340,74355690162263947768733716),(1341,77380587593330981445533873),(1342,53332488609824),(1343,77380587633869974691815598),(1344,1139534964633034930),(1345,132504104681649),(1346,1153054010859307221),(1347,70126220933327874010955926),(1348,1080983771162443888),(1349,959376134184804486),(1350,118211795656837),(1351,8560262142083711697029),(1352,1044953874766020741),(1353,7969952822025031950483),(1354,1080995317645164735),(1355,999917878961954951),(1356,139104060186781),(1357,9445859000902238060719),(1358,140754468872397),(1359,959366238379032733),(1360,8744801621170975981704),(1361,100617260679318),(1362,3837386693622905561120),(1363,1139536614839418976),(1364,1787957642321502229),(1365,4362526770),(1366,1468220762757849127),(1367,463901001544548359),(1368,17614360195764928077450771906454241284),(1369,468430992672694351),(1370,10804977684),(1371,35738154803217),(1372,53331683303456),(1373,9076653868811560542377),(1374,120411020517574),(1375,88255422209552704338296836),(1376,55531511914501),(1377,436900846606229533),(1378,100616454529047),(1379,9445746397715736682656),(1380,1035950524204638342),(1381,1153060608801169580),(1382,1139548160853319905),(1383,1153060609606951141),(1384,77380144830940816776732848),(1385,131956697530473),(1386,1139545961628442814),(1387,74356907868122320588816534),(1388,4169450606599229415441),(1389,8560081978854747472005),(1390,51682885673015),(1391,1324087980348203017),(1392,131952670482535),(1393,131956831748201),(1394,1139516821281767452),(1395,1139548160047677613),(1396,120410819035284),(1397,1153058960070656095),(1398,8892375604550803300525),(1399,53332153073729),(1400,869287097865052176),(1401,51682885648403),(1402,74357424264358147099312296),(1403,16980123805),(1404,9445872482560639467693),(1405,16980517093),(1406,1085491219550183581),(1407,125908578640082),(1408,125909182619858),(1409,1035925232349929606),(1410,69520245214845237038596230),(1411,9445818463007429894320),(1412,508966138433806372),(1413,9445818456959444770976),(1414,252566065286988412263367589892),(1415,5704802357),(1416,106115154362518),(1417,16980476129),(1418,118761551708293),(1419,14430150861),(1420,6509740052),(1421,6510010388),(1422,1153060609002537134),(1423,29139205857302),(1424,53329870954518),(1425,53330676203540),(1426,10773348945742050795524),(1427,1153054010859307223),(1428,98410317651988),(1429,118761551274117),(1430,972894631594532997),(1431,1108018014988288207),(1432,712771),(1433,1777731),(1434,7969952820925654245509),(1435,423386197419933718),(1436,981901280825409620),(1437,127558852821199),(1438,119860593524904),(1439,1153058959735447774),(1440,1153045214162247888),(1441,1071984270166999255),(1442,1153052361591742654),(1443,1153054010859184318),(1444,77380144857966262831538351),(1445,9076798002144061571207),(1446,382838957232504861),(1447,76473450457200653729841180),(1448,103366643851428),(1449,454899300049461268),(1450,1153060609606557853),(1451,1026906483994714140),(1452,1031443076219551892),(1453,4169432590551519699012),(1454,12818243634),(1455,1080994217999245484),(1456,959382182707110036),(1457,508967237945409606),(1458,32989040255005),(1459,508942496047562769),(1460,70125593703468927250366550),(1461,53330676531248),(1462,53330676473904),(1463,6641377364520427208759),(1464,1040435979809603750),(1465,1153060609606656197),(1466,77380476935390587122335950),(1467,8892371098751481725124),(1468,77380144857964063808102545),(1469,47834460635158),(1470,8892375597402702774408),(1471,42540184495352216104079571086353113257),(1472,70126220757662196286144644),(1473,1071984270166999238),(1474,9445872513894774448283),(1475,77380144848956864553558185),(1476,860288146289795237),(1477,1085495069048881318),(1478,123709488275589),(1479,1139534415481462938),(1480,77380587588826834210037908),(1481,1139537714418737309),(1482,1842018981268070406),(1483,88859885128367218314625030),(1484,1040457421293019305),(1485,123709689569415),(1486,423386197889835030),(1487,51682885484599),(1488,1153060609606541486),(1489,3557007382),(1490,6308946005),(1491,131957436235919),(1492,88859885128367218314625047),(1493,9076667379610442653865),(1494,8194355953691415560143200380420102),(1495,53332622835729),(1496,35736074240020),(1497,869295345141883030),(1498,17614319630947836689455665590504161286),(1499,125908511531156),(1500,47832447107091),(1501,76473781971626089083576337),(1502,8560104498502420471974),(1503,74357719556396108056346774),(1504,1031430430090764457),(1505,1107989974488637606),(1506,1044962120431952038),(1507,131957302001805),(1508,468430992873914404),(1509,9335160519309470974141),(1510,2150165702038314504837535380291612),(1511,1153045213960863904),(1512,1153054010859233440),(1513,123709488275652),(1514,1040437629077069993),(1515,999917878961578119),(1516,745559),(1517,3763487110841554223108),(1518,124807321936022),(1519,124808865546388),(1520,5839003656),(1521,53332622811168),(1522,1035953270835454006),(1523,12876304794493026664514),(1524,262463237744553761983627837444),(1525,19949268479188366558019588),(1526,1747451633954234372),(1527,1319590975911280644),(1528,1008926177124515936),(1529,262474421489161483201370275844),(1530,77378373754336014173970577),(1531,4058752127205888016406),(1532,999917878961954963),(1533,1044931881915957381),(1534,116558701961237),(1535,5838733332),(1536,5839003668),(1537,864795044384989340),(1538,8560329705974398263431),(1539,119687567288493311217205314),(1540,1126030763625996460),(1541,2150175606465360032561454028734468),(1542,972894631460651141),(1543,74357498236005667501957255),(1544,9076667379610442629270),(1545,423386195205103623),(1546,46732801130504),(1547,3099395315891592929286),(1548,508942495712141344),(1549,25994783133581884581265412),(1550,62128917282833),(1551,7181320242),(1552,51682885427238),(1553,51682885550135),(1554,132506654916774),(1555,391851654179504150),(1556,47833453879334),(1557,53332622876701),(1558,423386199232012307),(1559,139103724642493),(1560,1324114369768120326),(1561,132506520756388),(1562,8191327264456335212694),(1564,32038674276312695781498884),(1565,74357129229051205103435926),(1566,35738154827793),(1567,92369446412309),(1568,279808000370424893023302664236),(1569,53330676514864),(1570,18777495598732707710884520403124232238),(1571,77380587593330981645754388),(1572,279807395833728110513388732462),(1573,855784546461073558),(1574,144296838723706290810587421937615167987716),(1575,17614360195764928077464284904494039061),(1576,91816603738213),(1577,122407539720160235898421252),(1578,1842020080779714564),(1579,9334903781686459678748),(1580,1139543212245418148),(1581,1783483730917580844),(1582,247613700556247612757293187076),(1583,123151745286196),(1584,98963563511860),(1585,141304223629408),(1586,141304223498304),(1587,1153058958460068023),(1588,9482765963555997745204),(1589,9335052399374651277364),(1590,1153060608398893261),(1591,14905446628856175190060),(1592,1324114371378864147),(1593,59848580340443732211957862),(1594,1153058958459986092),(1595,138553096519884),(1596,138553566380241),(1597,1035947774888738918),(1598,59243416400319521383055493),(1599,8523368653935823323305),(1600,1040435979809603753),(1601,75564874335436931207626906),(1602,1031430429688012936),(1603,574473699359187614263772512390),(1605,9335137994714465509540),(1606,1153027619627016352),(1607,7121294493398921978023),(1608,9445872508951535845545),(1609,138550545391637),(1610,1085493419445690537),(1611,138553498263639),(1612,1085493417432424617),(1613,139101174309024),(1614,9445872482560505159849),(1615,9335097462319832473769),(1616,1153060609002422429),(1617,74357830281905344559308966),(1618,14905446628856040955950),(1619,77380587593318336726220854),(1620,1008905279020638229),(1622,1153060608197116061),(1623,7121298999746992775313),(1624,262470492295739762522475110406),(1625,139100368904339),(1626,4169459615997977010213),(1627,846776247426293908),(1628,463924093772226582),(1629,4169432591651031146543),(1630,9334903780586948034588),(1631,30830043577577798159638532),(1632,1139537714419056847),(1633,1085493419378598057),(1634,16980517069),(1635,1153058959735447647),(1636,1112516666678870180),(1637,262463238002884740209226858500),(1638,9445818463007429730480),(1639,46733606707253),(1640,17614360195764928077432756408097587204),(1641,88255274473445787856699396),(1642,270245116042616837),(1644,1153060609606402205),(1646,139103590424767),(1647,77380587633872726356902081),(1648,9335160492920922751004),(1649,1153060609338237118),(1651,9076622340864584360083),(1652,103907405889556),(1653,153825244086832351226100066035676909453316),(1654,1080995317645164711),(1655,574473094822490829554969542788),(1656,1139543212782264511),(1657,140754468692156),(1658,1139543212782575799),(1659,88516524957716),(1660,6641530481409327251508),(1661,1139543212447031489),(1662,1044961022799421573),(1663,74357498236005667501695111),(1664,9445602264933595472041),(1665,1040435980078080166),(1666,8560158547195238596744),(1667,8560329705972452130985),(1668,1080989269927731296),(1669,9445872508948448665772),(1670,127008962322565),(1671,1080995317645164721),(1672,1153060609002889409),(1673,1071984270166843558),(1674,9334921801040758481065),(1675,1139543209560957085),(1677,1139543212379529397),(1679,9445872503450890526892),(1680,77380587615855029379383470),(1681,1153060609606852813),(1682,2150158270771006118239079124811820),(1683,9445872513900076630225),(1684,7084410015749225414812),(1686,1139536613564719249),(1687,1130507972356915350),(1688,139104060465340),(1689,4169459613796068098093),(1690,123709689569413),(1691,42540427923886075169490126535310868636),(1693,1139548160853319868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716816,get4 s2716816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202095c1490215 0x27843db412f888a 0x12de3258407894a 0x2b425b45838e1e) (w 0x51c3c747ef859e 0x1ebc68f8cd8986f 0x32941984c898c3a 0x19ac3388231044e)) (q (w 0x335e45380169957 0xdac2a98c730b82 0x11e423a839f06e6 0x120c2428445099e) (w 0x15ac65580390082 0x1d1c30e85390352 0x1de405880bf0216 0x30dc3c787e30f4a))) (q (q (w 0x2b405d85830fde 0x1e7a2c1c0ed059e 0x1e3a3f7c10b03b6 0x160c25b8c37912a) (w 0x101a25bc2cf015a 0x1efc25b87e718c6 0xca2203c2cf015a 0x121437884cf02c6)) (q (w 0x2f84655804100ba 0x1f243ce80ed028e 0x183432580790f16 0x101c38587c30f9a) (w 0x2fc05d80ad0152 0x6203cc2cf0162 0x2cfc532859909c2 0x1c3c30e860d1626)))) (q (q (q (w 0x30dc3bc43298c92 0x1caa203cc8915ee 0x29942cc84e1002a 0x18743068b13167e) (w 0x2ec0568329080e 0xca603c8649059e 0x2ce43ba8d171119 0xbfc26784e1173e)) (q (w 0x18343728b3f14ca 0xca438587c30c3a 0x2ec05480790c92 0x1046554079859e) (w 0x101e5f088150653 0x101a25bc41717b5 0x2fc3df87051222 0x1c6438387150162))) (q (q (w 0x13541a844078176 0x16921a8c4810906 0x2f1416f86311542 0x11d447c839f06d6) (w 0x120e2b5861d08f2 0x13ec25bc041096d 0x52426b88150216 0x120a383c5390b07)) (q (w 0x120e23c84750762 0x3b424184d7025d 0x12dc40a49118352 0x2fc2c144b795de) (w 0x1d442c1c0ed0162 0x101c05685391222 0x19c2488c2cf00f2 0x2eec001873b03b6))))) (q (q (q (q (w 0x111447c8ad30ea2 0x2a860ae810b06a2 0x65c14884b70f05 0xd442f984450906) (w 0x336e0ae85390216 0x2bdc66d87070f31 0x160c3cc470781da 0x244407687071542)) (q (w 0x2c405f80ad0a72 0x1e42038af70c3a 0x253c6254407859e 0x153c1c983570c6e) (w 0x182430284550f56 0x18340d4856b0906 0x12dc5f044839912 0x2f8c0208cea896f))) (q (q (w 0x2f641e2810b09f6 0x3b40a484d7102a 0x1e743e487cd078b 0xb3c05f80a9080e) (w 0xfac372440780f2 0x160e203861d0c92 0x5243178a4f0edd 0xbfc416870315ee)) (q (w 0x160c30e86490dca 0x101c03c82cf0176 0xf241e684ec80f3 0x133c6098932880f) (w 0x2e4c320869b0e02 0xbfc1818309045e 0xcac1988be10eaa 0x18743ac87670976)))) (q (q (q (w 0xb0c32580ed0c1a 0x1efc3ab814710b2 0x1dac252870889db 0x1d7416780ad09da) (w 0x12da276c0790152 0x120c38080af0172 0x1d5c39c86a90eaa 0x2b429c847d0f7e)) (q (w 0x135c054875d059e 0x1e43b584ed0ec2 0x18bc5278756859f 0x1d840a4861d0f7e) (w 0x1b9417f864909da 0x1202167c079059e 0x113c6164483889a 0x13b611886e6896f))) (q (q (w 0x522c1c65913f9 0x1912354c3ed080a 0x101c3da46458c22 0x11ca383c61d12ea) (w 0x137438c491188a6 0x186a527c79915ee 0x137438941d183a2 0x286c67883408c37)) (q (w 0x2b409784749543 0x1eea609c149020e 0x2ec3814c2d815a 0xb0c5e582770c22) (w 0x336e26e87029913 0xc4464480ed104d 0x2bdc41d8c8985d2 0xd7451a4ce589ae)))))) (q (q (q (q (q (w 0x3b46094ceb8b12 0x3b458f4c1389ae 0x17ec304829c99e3 0x15cc2138a469a33) (w 0x5ac03681c6948f 0x1eec6724d1d8342 0x17ec1d68479015a 0xc442de8bcb0bd6)) (q (w 0x339617482c3134e 0x133c23c8c2d1911 0x339432185fb075e 0xc4454185bd1796) (w 0xb0c17482d9134e 0x93c0b54c2d95ee 0x166c1888aa10686 0x13bc57b8c2d1436))) (q (q (w 0xd0e18f8a4f049f 0x17ac50283ad15d1 0x328411c85bd0b7e 0x33c40838705015a) (w 0x1cf42b980ed0292 0x17aa2dfc799153a 0x15cc23c8a1b875a 0x3e40838739015a)) (q (w 0x16f42fd86110eaa 0x2a0c0ee81431796 0xba416c87010622 0xb6641d8af705ca) (w 0x20bc239894319d5 0x2f2c2fd8afb18c2 0xb9417487650622 0xb6616c883b1a22)))) (q (q (q (w 0xeb61d6892508f1 0x17ac1d6892508e9 0x3e449485fb0ae6 0xb7439e82390b7a) (w 0xeb417f8b9c875b 0x263c382814309ae 0x29a43cc875701f2 0x15cc50d43ad8f32)) (q (w 0x1ea50dc47908ea 0xc445e5406380c6 0x114c305407b85d2 0xbd415a860a9543) (w 0x114c57d87af0a2a 0x336430e86e50d32 0x187449485bd0c5e 0xd6406c8478856b))) (q (q (w 0xddc00b8011002a 0x187c1bb4ae98b3e 0x3625e5cacf1922 0x11ca616c011002e) (w 0x2b46234c898c02 0x226415a4c4788f2 0x1e2439d4c918c22 0x1bbc15b82f51a2e)) (q (w 0x2cfa17ac4530e7a 0x166c17a46ef89c2 0x2cf425286fc85eb 0xbd6417859905ea) (w 0x11d42cdc13d1249 0x246a37ec4a517a2 0x2c72650ca671a16 0xdcc3b44b1d934e))))) (q (q (q (q (w 0x286c1d883af0436 0xebe0e9847508f2 0x1da613b82570ef1 0x2d5466cc4dd0e1d) (w 0x2c7412583af0c02 0x2b2c3b443af8ec2 0x74c41d85bd0586 0x1d841d780ad163a)) (q (w 0x10bc0318740875f 0x166406780d717e2 0x18cc4b4861f02d6 0x263c172887b10ca) (w 0x92c58e81d3075e 0x1de444a876080c7 0xebe3d7878f1922 0x286c222885b1049))) (q (q (w 0x1de40798107015a 0x8e42de81531596 0xebc4c7891b0e1e 0xebe3c7847d0f5e) (w 0x327c26d808703b9 0x15bc2c985ff0c42 0x10be18b8b44810f 0xc7c26e8c57194d)) (q (w 0x2fc0ed866a8adf 0x4a461647698162 0x2a7442c870909c2 0x8e42de88cc8e13) (w 0x1a6a412ca671236 0x42c18283010ed2 0x3cc4168a75020e 0xb7c0b4476984ae)))) (q (q (q (w 0x233411c824d110a 0x21965e88a85081a 0x317a043c0871795 0x1e3c57b870f09ba) (w 0x25a626e86fe910b 0x2ba450dc4531601 0x10be2e3842e95d3 0x15525a2c859134e)) (q (w 0x6c62e281b1072e 0x13fc44580490205 0xe5e30881d91282 0x12944b3859b0f6d) (w 0x13fe30e87b501e6 0x1ebc4b7839712e9 0x2c4c30e87b507e2 0x336c1cbc7bf0a2a))) (q (q (w 0x1d5427f8af708fa 0x210c23e84ff072e 0x2bdc4218ae9072f 0x180c13f44ff9626) (w 0x1556172887b030e 0x17ec222885b13ad 0x1eec17f80ad08f2 0xce22e2c0f3105a)) (q (w 0x263c3828b91015a 0x2b413b875690b7 0x1204413844508f2 0x1dbc63a80ed099e) (w 0x1e1a445c7af0c3a 0x3cc4fc894905fe 0x2ba621285028f0f 0x25225aac09b01b1))))))) (q (q (q (q (q (q (w 0x16943194b918b56 0x1ed430182e512ca 0x30b62738cc09797 0x1212533ca671235) (w 0x1e1e0798787099e 0x304a62bc3e906cd 0x131c27e43438686 0x172c1a182d8898f)) (q (w 0xb6262fc73d0687 0x172c1d642d98b96 0x1d1a16cc27105b2 0xfac15a43ad98be) (w 0x184430e831f08fa 0x2a8434c43eb8e76 0x98c68d88990a2a 0xfac30e8a6d0c22))) (q (q (w 0xeb4355847d0e76 0xdc462343ad8e8e 0x11e21f5cacf0c02 0x1ce41b889b104fa) (w 0x21ac56786010b26 0x1bfa1d6c3ad07d6 0xfae39e82eb0286 0x1cf439c82eb12d1)) (q (w 0x25a4172873c92d3 0x29b641d873c92d3 0x305c28e496992d2 0x20e41c1851101ee) (w 0x174c2e882cf0e96 0x1d243a687510e72 0xcc410280a90e7e 0x2b4c27d8be30656)))) (q (q (q (w 0x1af4637873a8ba7 0x1ed432083dd0c22 0x187426784d509a2 0x1d343a885d3045e) (w 0xcac17f83310e7e 0x105c26082ec8ba7 0x1d343a886ff045e 0x2f8c4c782050e7e)) (q (w 0xcc419584f909f6 0xeb44b482c30ba6 0x21044b4814f09ae 0x17ec49f87ba8ba7) (w 0x24fe56589290e76 0x78423c80ad04f5 0x175c59e823308a6 0x1a8449f85ab0b8e))) (q (q (w 0x130420f89dd06e2 0x1d3439f84f909f6 0x1624100873d19ba 0x207a119c82f0b3e) (w 0x16ac13a80b5196a 0x190c12b87bb0df2 0x162411984cf018a 0x1ce43a58ae1105e)) (q (w 0xb9466e8c2f0dfe 0x1cf44d382eb05d2 0xb0c28b873f0ea2 0x31605688f8816b) (w 0xbac670860d0e25 0xf3e1e78cbc8467 0xfac2e983ad0169 0x2e41e240b594da))))) (q (q (q (q (w 0x322431743c597fe 0x6c60d8801487d7 0x2f32350c3ad0ea1 0x2cf460184a9023e) (w 0x1cec3088ce31a42 0x105c41785c50b3e 0x13e427d8be305fe 0x2a439c82cf0656)) (q (w 0x1d3439f82c3063e 0xf1437f481f86e2 0x1d3439f881f131e 0x2d42e983ad09ae) (w 0x210405a814f0d42 0x193439e40b58e8e 0x31ba2e9c4ef016a 0x1a86198832b045e))) (q (q (w 0x207e12a80e110fd 0x55c32483c50ea1 0x1d3439f84ef016a 0x192405a43c58ba6) (w 0x2f645e640b589de 0x13e427d8417127f 0x1d3439f80a917c6 0x2d426b815d0ea2)) (q (w 0x133205ac5d3078a 0x6bc5e243c597ce 0x16b41c08838899b 0x29b632687948ba7) (w 0x2a8621a84291679 0x13ec27c84c113b9 0x2e1e32b8b86959f 0x1b3e2bc857b0d9d)))) (q (q (q (w 0x1a825e2c2c70d41 0x176a5f3c6bd194a 0x93c2df4bff9892 0x93e5228c13149e) (w 0x1c522dfc0f3163d 0xf12609c79515ee 0x2f8c24083f9089a 0x3e461184fb09f2)) (q (w 0x304c144800309ae 0x304e0a480a909ba 0x305e3ca87310ecd 0x12141fc84c11479) (w 0x308e27d84f917c6 0x308c603841b098d 0x1994331867300c2 0x12da263c01d015e))) (q (q (w 0x305c26380c909ae 0x42c056801d03b6 0xa2400180a9020e 0x2d4609814901e6) (w 0x36447c4c138d56 0xeda60bc26b129e 0xb72611c57106e2 0x184413182ef0992)) (q (w 0x311e44c8b708993 0x42c22780bf0ce1 0xe0c1a78481020e 0x107c62fc0ed090a) (w 0x305a63ac4fb049e 0x1c1c44b898b08a6 0x160456a8d210d32 0x18443268af7062a)))))) (q (q (q (q (q (w 0x11f463a87550eae 0xb3c60980b509de 0x20541c08bcc8d33 0x186a5e6c4dd17b2) (w 0x24fa30dc79315ee 0x186c3b2493f89ba 0x2f3230dc2cf0d32 0x1a6660980a90efe)) (q (w 0xb0c33b82ff0569 0x13bc23e864914d2 0x1b7215ac611063e 0x2f3260bc06500d6) (w 0xd3c34c82b50ffa 0x186c27d84f917c6 0x2eec62f46998152 0x1a6630e861b0d32))) (q (q (w 0x104263844f0191 0x41c2408485003a 0x3b45e6c34f0216 0x1a64054876718bf) (w 0x24c40bc89728d33 0x1fe420b893e92e7 0x2f8c1a780a9056a 0x1df430d84f909f6)) (q (w 0x1a643b287f51826 0x25d43bf42b5859e 0x135c15a434f8f2a 0x1dbc4388782856b) (w 0xad41388c5e8c37 0x2e2447646998152 0x13243088263053a 0x2d434c877f0d4e)))) (q (q (q (w 0x21da15ac2b51826 0x1a661728d150cae 0x14740ba835d1135 0x144431885890e5a) (w 0x24fe2b888b09137 0x2b40bf88eb1051 0x98c264888711da 0xad626b82b49713)) (q (w 0x304e00f80210a49 0x5fc6234c758ce2 0x32462648a689913 0xd0a15ac1490569) (w 0x16fc38943438c9a 0x20244058a4f0aba 0xb3c15a8af70686 0x1e4c2ae824e8b7f))) (q (q (w 0xad416785bf0eae 0x3ec2c38330849f 0x2f941618257096e 0x14e40018afb14d2) (w 0x93c15a84d70ab6 0xfbc1f6852e81f7 0x172c07d8c6087db 0xa4207dc2b50ab6)) (q (w 0x2fc05883050fde 0x3cc12b86931056 0x161e001877d0eca 0x2b447c84451065) (w 0x95c1488b230a76 0x1dac3c187f101e6 0x161c2ae855b01f6 0x3ee15a824f059e))))) (q (q (q (q (w 0x2d430d864905b1 0x20ca127c0fb0b96 0x3242278c71070e 0x740ed84d5098e) (w 0x3cc083810b179a 0x2a426b8c5e85b3 0x93c355877f04e2 0x25ec49f424f81f6)) (q (w 0x1e641c3c18705ca 0x131e29c855d0e6a 0x131c3c983870e69 0x1e644928730870f) (w 0x210c3c844c78abe 0x2d415a80f3098e 0x161e0c3891e898f 0x131c4dd4387870e))) (q (q (w 0x3ec15a80b5070e 0x1ff416c4387849e 0x13ea16cc7350a72 0x67c226869113ba) (w 0x12142408305008e 0x67e0798b9f166e 0xad42af87ed0a72 0x2a439a82d909ae)) (q (w 0x121216cc271056a 0x135c0798b370a76 0x135c0cf44c7856a 0x247c26387f50ff2) (w 0x67e05a82d9030e 0x67c40585871375 0x2d407d824f070e 0x1e4207dc003056a)))) (q (q (q (w 0x3ea0cfc7930ab6 0x157438c40fb8292 0xd0c0cf424f8e26 0x1faa0cfcafb056a) (w 0x67a16cca670472 0x67e05a80fb121e 0x29e21a1c01106b1 0x2d5c5a743878176)) (q (w 0xad407d862f1a2e 0x22aa263c6490c3a 0x2ec166810701c2 0x57407d8611098e) (w 0x32440cf82b51286 0x33a20cfc0fb016a 0x17fc5ef8631015a 0x243c57d819e898f))) (q (q (w 0x1e4a0cfc0b501f6 0x2c7a29dc7990aba 0x4f4127858781c2 0x91457b82bb03b2) (w 0x1cd41b8834d1012 0xad407d819f0aae 0x5d426342bb816a 0x186e29785370b7f)) (q (w 0x1a0432f87b10cd1 0x96412d80f102fa 0x41c47b827b040a 0x2ec198832b04ee) (w 0x34c5ef47eb859a 0x62449f87eb049e 0xd3440489c10036 0x155c07d873506e2)))))))) (q (q (q (q (q (q (q (w 0x67c15d853b02ba 0x4323f7c0b5056a 0x2ec3f588ab99aa 0x31413c47eb859a) (w 0x1e02527c2550c12 0x22643058c4b088a 0x70a3c0c61d0c22 0x16c0d382a510ce)) (q (w 0x41c086835b01c2 0x149c5ef80ad019a 0x762293c5f90c0e 0xad439a80fb0b42) (w 0x1e02533c0b5033e 0x23e422a8359034e 0x299c0708107015a 0x149c49f8175149e))) (q (q (w 0x1fac12787ef0b42 0x202415d853b02ba 0x3ec39a8371069a 0x67c05a89c10aae) (w 0xd34404861b056a 0x155c05a873506e2 0x67e0cf80fb056a 0xaee682830f1a05)) (q (w 0xd363cc855f0f21 0x23b40e0821305b9 0x84c0bf851a8427 0x155c167826316e2) (w 0x3ec0cf81a9056a 0x61c16740b5816a 0xbd442c40fb923e 0x84e05a8746833f)))) (q (q (q (w 0x2a14267812f0df9 0xeb415ac0ed025f 0x4ba17ac0b510de 0x1d1c39d865501e6) (w 0x19540cf412f816a 0xbd4650831f0e72 0x4be09782130caa 0x1cec0768b911595)) (q (w 0x6420cfc7af0f0e 0x24cc163402f805e 0xdfc23883b285eb 0x67c39987b71a4e) (w 0x15d4252861d0c96 0x4bc57080b50e8e 0xeb610689e0833f 0x2d43a38969033e))) (q (q (w 0xef402683b2833f 0x67e0cf874a809b 0x17ec4d383351575 0xdac1f544718c12) (w 0x1e3a1f5cbcb05ca 0x2d4437819f00c6 0x2c74217856e80c7 0x21bc15a442f8b02)) (q (w 0x3362031c063016a 0x323228dc0b515ee 0x146c3b087310b36 0x1de228dc0b501e6) (w 0x67c23e851b0e0e 0x2d46328063016a 0x129432c83ea8a37 0x146c32c839687d7))))) (q (q (q (q (w 0x222a28dc063033e 0x216416182710b8a 0x1d5a293c0b50f1e 0x1ed41f8852710b6) (w 0x2d43c7861d1626 0x2d4031851b18ca 0x146e32a882480c7 0x2d418f8649075d)) (q (w 0x15be0a989fe875f 0x1294542870917a1 0x166e32a886504e2 0x18c1d786550569) (w 0x146c38442b5833e 0x2fc335451b90ca 0x29d413b8c6f0162 0x1be43b482570646))) (q (q (w 0x121405883288c37 0x3b46008be112e6 0xe0c5f54329828e 0x2bca37ec9911072) (w 0x2fc5da4707889e 0x1444194470992e6 0x21123b4c7a50fc6 0x1bf23c0c25b0162)) (q (w 0x67434787810e12 0x1c5c4c888390706 0x133c3b447098a22 0x184438485ab0c8e) (w 0x1f8c3d2861b0ef2 0x2f1230dc2ff0c3a 0x1e060a98bb11266 0x1ede17880d51135)))) (q (q (q (w 0x1fae07986f90f01 0x250414e81a70e81 0x1de4308826312a2 0x1d843db870f0fd6) (w 0x144417f87170c36 0x2d430e87e30f4a 0x1d843db870e8c37 0x144465d882d0fd6)) (q (w 0x1ede05a87e30f4a 0x2f823b4c7690fcd 0x7423f7c7a50ce2 0x17d413b82ad0966) (w 0x96c058809914ea 0x1da43f7844f01ce 0x1f9c3d987e30a22 0x1afc21083248133))) (q (q (w 0x14845d680f706c6 0x2640bc8973017e 0x174c3f187a50a22 0x2663f387b30c3a) (w 0xe0c38e803f17c1 0x21a42eb40998132 0x80411485af05be 0x18742b7870f0132)) (q (w 0xa0204cc0b50fce 0x1d8413184c9041a 0x186c3db87790132 0x26605a87e70c3a) (w 0x26220e8c30700c5 0x1e0c384861118c6 0xca2156c2ff0ffa 0x1c242d58643099e)))))) (q (q (q (q (q (w 0x3002192c2ff0a22 0xc942bd86fd0162 0x192c2c48b0902f2 0x18c28887171626) (w 0x2640e882b50e6a 0x145403182b50e6a 0x18741564325833e 0xad439a80b5064a)) (q (w 0x2c4a156c1d100c6 0x1daa192c3530b12 0xcc2194c7830992 0x51c5ec8303188a) (w 0x1d9c4af877e86a7 0x174c6008353015a 0x1ed416183dd0652 0xc9430e864b10b2))) (q (q (w 0x74415685110e2e 0x67c28a8099064a 0x74603182b50e6a 0x82e42c82c30415) (w 0x1cd40cf85150132 0x2660e88063056a 0x25220e8c163100d 0x2c405f85ab17e6)) (q (w 0x3b46008bd91596 0x192c3f685c50ef6 0x21641618b1303f6 0x1dea156c0b50fbe) (w 0x268438882010fd6 0xab43b1898f1236 0x7ec2d283dd07e2 0x1fc4589864b10b2)))) (q (q (q (w 0x2643ef87a90fda 0x18c15a8735016a 0x21e0438acc80c7 0x21a04ccb4509fd) (w 0x19642aa40878caa 0x2c04302893e855b 0x2212192c187056b 0x11143ec4329816a)) (q (w 0x2c405f84791956 0x3b46008be1015a 0x1e945538371028e 0xd8e05a83290fc6) (w 0x2f7a210c4c9064d 0x32ec3c0870f01aa 0x1be41b8893f0a1e 0x1f9c210877901e6))) (q (q (w 0xca43f187a515f6 0x2d41b18761030e 0x61c263876086c7 0xdc42978c8b02ea) (w 0x155c2ae87e70b26 0x149a1b1c0b506c6 0x12ce043809906e2 0x131e4a681890569)) (q (w 0xd8c05a8c650965 0xc9619287568967 0xc94156c2ad098d 0x67c03183630966) (w 0x18c0cf8363075a 0xc965cd83bc80c7 0xb0c1198b65085d 0x210c1cb883b0eca))))) (q (q (q (q (w 0x18c3f08659033e 0x12ec3c94233816a 0x18c3f088590586 0xfe42424363816a) (w 0x175426780ed06a6 0x16ac4eb83dd0612 0x22643fc85a50416 0x1df42cd8acb0c22)) (q (w 0x1fd43d6819f06c6 0x192c3d782330f26 0x21641618b130b12 0x82e05a80630fc2) (w 0x1fdc4d081410ef9 0x2164161820b0eca 0x1e4c05a87e10c96 0x2620a0c0630466))) (q (q (w 0x1f840a080870cb2 0x21e0cf80b500c6 0x50404383ad0f25 0x21e05a80630fc2) (w 0x1f840cf82ad0465 0x67a04cc0b500c6 0x2a1425280990a36 0x21c39a865517a2)) (q (w 0x26605a80630fc2 0x62439380650649 0x2c0415a891108aa 0x155c04c84a506e2) (w 0x67c03187e1010e 0x4fc0854087816a 0x181c0da409981da 0xf5416941418bfa)))) (q (q (q (w 0x82e1678086833f 0x42c60c81db0f01 0x54c1d780f30fce 0x84c19487e30f4a) (w 0x322413f4233816a 0x1de40d482630992 0x84c05a80870466 0x14b438742138416)) (q (w 0x2d605a820b0426 0x18142fd856b1391 0x18c44e882848427 0x1cac0d882dc8467) (w 0x1b3405a41b18466 0x18c2119c20b0e7a 0xdac0d842ad87e2 0x1804304860508a6))) (q (q (w 0x129423a847b0bf6 0x21c097820d0363 0x4be11980b50416 0x15ac32a843d05b1) (w 0x1b5c10987328467 0xfac0d880cf01ae 0x2d404384a50466 0xcca0d8c12f0416)) (q (w 0x1caa119c1a90c2a 0x83425284750426 0x2d4043812f0362 0x2e6c1c983b2825f) (w 0x2c0448880cf06b2 0x63c05a84a5134a 0x14bc07d85a10416 0x144c48f83710ac6))))))) (q (q (q (q (q (q (w 0x1722043c087025e 0x127410d854b0812 0x190432186011a5e 0x297c3eb40b58c22) (w 0x1d343bf87f50ffa 0x1394251849281f7 0x185c4aa8601025f 0x16d44fa88008363)) (q (w 0x82e27287f50c2e 0x2b40618a110f91 0x1542106c147020e 0x154a15ac38f0ad6) (w 0x2c6216cca870c76 0x1d32192c0ad01c2 0x1f5c3fa87ed02e2 0x128c63f41718efe))) (q (q (w 0x82c3678415071e 0x82e531835d0fea 0x1bdc1c7806d1025 0x1ff43678415083e) (w 0x82c3f18801121e 0x1f5c3a68a6306ba 0x82e3fa81710efe 0x82c0b8855f01f5)) (q (w 0x1ff4121889881f7 0x157414e874d17f6 0x15242a081970aae 0xa540b8c57d0af6) (w 0x1ff2105c64f0c82 0x15f42bd820b16c6 0x2d2c362849306fe 0x265c2728bf90c2e)))) (q (q (q (w 0x82c30181708417 0x2d2c362849306fe 0x82e2728bf90c2e 0x124461a81970a91) (w 0x13942be857b06fe 0x30c02082608653 0x17d44fb81070216 0x3fc362801b02e2)) (q (w 0x51c194898301c2 0x11444aa87c90f2a 0x82c3008609088a 0x15f40e7857f17f2) (w 0x13943bf86170f62 0x73e244889c82e3 0x20020b8c4a302e1 0x2452105c48d069e))) (q (q (w 0x22643a6832f0316 0x1d9c131829d05fe 0x15ec2a18197041a 0x3fc36286170afa) (w 0x384085805b01fa 0x5c43f1877f0292 0x82e3eb80fb0416 0x1ff43f68afb1001)) (q (w 0x3ec105855d0ab6 0x23b417788008417 0x33b2130c99b031a 0x2b54322829b0bc2) (w 0xca63ca8a6d062a 0xcce2ae8afb0ff9 0x18e42d082df0c59 0x127444c831b0e2a))))) (q (q (q (q (w 0x65c0e7829b070e 0xccc2a0854306fe 0x1d9c400861d0652 0x185c2be857b04c2) (w 0x38c33141cf8a72 0x6743ca868b041a 0x1c7c35380471622 0x1cb40bc874d1072)) (q (w 0x1ec42bd81cd0af2 0xa820e6c55b0efe 0x7343b3826318a2 0x15ec10581cf0fda) (w 0x1f5c07d877f0c2e 0x1a9c1bf8ad6839b 0x15ec2ad874d1072 0x65c56b41cf8c2e))) (q (q (w 0xccc2a0854306fe 0x15ec0e787ed1002 0x1f220e7c6170afa 0x41c05680c310fa) (w 0x1084400420b8292 0x38410587670e9a 0xc944db874c8417 0x1f5c07e80ff0d8a)) (q (w 0x20e402086b2841b 0x30c058810b14c6 0x156c1068767020e 0x3840a4820b0fda) (w 0x5c43f181cd039e 0x1f5c3bf857b0782 0x16dc4d640fb81f6 0x736459846882e3)))) (q (q (q (w 0x45a0e7c64b0ee5 0x82e05082b7024e 0x2c04693420d8c5e 0x986229861f087a) (w 0x1f6a192c2c30661 0xb0c0938b8f16ce 0x2a409e861f0c5e 0x140c21f8169087a)) (q (w 0x9da194c507063e 0x24243bb8ba31276 0x2a409e82c3066a 0xd3e47e87768667) (w 0x82c1a788970e89 0xcd419985fb097a 0x1d7c3868cf3134e 0x1e3443d816511c6))) (q (q (w 0x2a4283813d0c3e 0x9ec47e87548417 0x349c29982c302ea 0x185c1ce83a50c5e) (w 0x125c24a88e30bf2 0x4f40b4820d10f6 0x140c21f843d0a0e 0x82c22b8b8f170a)) (q (w 0x82e283861f0652 0x82c379845d0ee5 0x140c1e9843d087e 0x21c3c6420b8152) (w 0x2fe43ba420d8f16 0x2ec26e87bb0f82 0x45c0b4887b0eba 0x12f415b81270e16)))))) (q (q (q (q (q (w 0x82c21f82610a0e 0x187c31782c30a06 0x21ec26e875c822f 0x1e2a093c70b02d2) (w 0x4f4093816516ce 0x115c3e082c30de2 0x141c30f862f022e 0x10f421f82610f9a)) (q (w 0x19b208bc20b0a06 0x49e1e380e301d2 0x45a02bc0570549 0x5a632c84df0946) (w 0x82e3ae80a90ebd 0x71c0df852b0329 0x984032810284c3 0x225c14e894f04d6))) (q (q (w 0xcd419d89a70342 0x21ec317862b05d2 0x19640b4874504c3 0x21c3a142b78c3e) (w 0xadc199c0a90653 0x5a432c861f04c2 0xade199874484c3 0x319a130c61104c1)) (q (w 0x2a4369435389c2 0x25bc3a24363810e 0x5a613081690cb2 0xcca1cbc96f0e85) (w 0x1964130816912de 0x986043875c82d3 0xcce0438659072d 0x30421cbc85f0681)))) (q (q (q (w 0x98c172873713a6 0x28cc330809b0e86 0x21c19981650cb2 0xe9458f8260874b) (w 0x3b40b2870b027a 0x25b2130c0870666 0x94c472829d0bee 0x634189834114f6)) (q (w 0x28dc13182e50cb2 0x94e366823b8476 0x74c0db8a590e85 0x185c07e8c110542) (w 0x9843a2826b0026 0xe961c484928667 0x114424f8b8d1271 0x1d0c2798745075b))) (q (q (w 0x94e12982610666 0x18cc4d882e9005d 0x10c41b6859f07ea 0x138c574402f8cb2) (w 0x25bc2388b008667 0xc4c1cb43af8cb2 0x18cc31785a10c42 0xe5e1298659075e)) (q (w 0x225a1d7c4cb04a5 0xebc19a89a70b0e 0x4f412f870d0ebe 0x984129865912de) (w 0x3454680891a875f 0x19641d782e50e6e 0x280c5e543af84a6 0xf0632c82e50d32))))) (q (q (q (q (w 0x138c19a8a03002d 0x9ac07e8bf9053e 0xf0412f896f075a 0xebc30b849f17a6) (w 0x94c0b48659072e 0x18b42c48a34872f 0x284c24987c70c02 0x1ac1c48035137e)) (q (w 0xdf42718a470946 0x19641ae8a031672 0xd63e2861702d2 0xed454b806b07a1) (w 0x138c5fc84250712 0xc4c64e8340875b 0xeb459c86330b46 0x19640b480350946))) (q (q (w 0x2ce42cf8632806b 0x2a5c5fc86d2875f 0x138c25183ad06ea 0x19640b48035075e) (w 0x684594829c806b 0xd41618335134e 0x1c2c30b875d0176 0xd632c896f04be)) (q (w 0x1cdc33080fd1821 0x185c12f803504c6 0x98412983970f82 0x225c4d340358cb2) (w 0x1dc42654253866a 0x984475825284c3 0x25bc386813d017a 0x2a432c877104be)))) (q (q (q (w 0x2a43a24253806a 0xe5e129803504c3 0xe9627184a30749 0xd621d6c33b0c65) (w 0xe9454b8bf91522 0x185c25184250712 0x2e8c37143a589c6 0xcca1d7c107028a)) (q (w 0xbc1e0cb3d0946 0x94c0b486590476 0x28cc471402f872e 0x14445d4423b815a) (w 0xfae1bf838f0e96 0x255c1da860116e5 0x38c335868f07d6 0x16c02e805f01c2))) (q (q (w 0x1d24373810d020e 0x8ec1e084310e7e 0x4f40b38165005e 0x94c0b482890cb2) (w 0xd41cb84a30c2e 0x128c2718ac6805f 0xbc4b38b3d006b 0x128c12981690cb2)) (q (w 0x29ac5bb402f872e 0x445448c7b06aa 0x17e2518015002e 0x2b4c2cc83ad0d85) (w 0xe9459e896718da 0x94c0b486590aae 0xbe01783970946 0x2ce20b4c2610e85))))))))) (q (q (q (q (q (q (q (q (w 0x27d211dca6f0152 0xd545e942538c1e 0xe5e26f811684c3 0x41a097c60f025d) (w 0x27cc24d43ad91c6 0x40424a4035806a 0x5c00884e514d6 0x19641cb802f002a)) (q (w 0x3408043c18946 0x128c32c833287d7 0xe545c143c18782 0x3f41aa44218b82) (w 0x74083442f81fe 0xe0c614401d8216 0x103c04044718336 0x103e4f387fc8103))) (q (q (w 0x124630784e50f95 0x41c086803d1459 0x187431844979582 0x14cc01681c2893f) (w 0x8445c402d8312 0x4342368469007a 0x1042a244b3820e 0x12ee390810b007e)) (q (w 0x116413580fd0155 0x131e514832e8157 0x42c12e803f17d1 0x131c1478293003a) (w 0xd6424944c793de 0x2a43ba44cb86ae 0x2c3c644f38eee 0x146e20c89de89ff)))) (q (q (q (w 0x149e4a489e50909 0x42a295c09b0205 0x21c3e1452d82b2 0x256465b45498152) (w 0x13ac27488ce8a97 0x1d7c043820a8aab 0x94e27282528417 0x14d22b7c5730d8d)) (q (w 0x187469d45358b3e 0x102c2088bbe8b0f 0x112c234440b8c1e 0x16de07584c68b37) (w 0x15022e2c3fb0965 0x30f22f0c543155a 0xd5c09745fd8462 0x28341da461b86b2))) (q (q (w 0x2e2437046218926 0x1b1440e84c70eb6 0x199c3ad462b8696 0x3ac43686e1058a) (w 0x246420b84bf0032 0x127426784fb09f2 0x1b14505862b01c2 0x183c1ac83570696)) (q (w 0x1b1c114822f0656 0x186c5f88147065e 0x18ae1eb83cb07a2 0xd641aa84a108e5) (w 0x18ae31586d30c5b 0xd641ab84a10931 0x18ae31586da8c73 0x98c540463b860e))))) (q (q (q (q (w 0x18ec37086db0cc3 0x132a31dc35906b6 0x1b4a265c60f0942 0x1d6c0a384cb103a) (w 0x11dc36944cb8c76 0x123408380ad0186 0xd641aa80e10996 0x132e31d875b028e)) (q (w 0x23dc27d89e30ffd 0x1b1431c86d30186 0x186c5f881470696 0x1d6c1eb83cb07a2) (w 0xc2418184cf0c76 0xd641ab84cb093a 0x16da265c62b0c1e 0x1adc2f045b7845e))) (q (q (w 0x52440e461b8d82 0x42c02d86208c57 0x18e4250862181c2 0x183c1ac835706aa) (w 0xf5c2728bf10292 0x126231cc3cb07a2 0x2bdc00c46218c42 0x18e436989190db6)) (q (w 0x133c2728bf10292 0xf5c1e884cb140a 0x25d408040198796 0xf442658a050db6) (w 0x6424e83cb07ae 0x66307835906ae 0x6453783630db5 0x661e583d107ae)))) (q (q (q (w 0x2d2a1b1c2ff15d5 0x137c5a544cb89c6 0x45e325811689c7 0x25c2156c5ff0559) (w 0x18e6131899f00a6 0xcb231dc0b10cc5 0x322196c5110e2e 0xa2400180f5105a)) (q (w 0x23240f08c3881eb 0xcb4198832b0562 0x2628880010012 0xabc1ea8aa505a5) (w 0x17d460f84b10012 0x144408380b1012a 0x5ec34180608013 0x62002c0050002))) (q (q (w 0x5c04aca890022 0x21b20bdc4311736 0x208465b432d954a 0xe540b844b18502) (w 0x304413481dc82e3 0x1a0e67f81b48ccf 0x3202353c5130f4d 0x1afe0d48d0504d2)) (q (w 0x1212361c4551525 0x17c455546cd8262 0x11de22a84768dfb 0x702384c4df0e49) (w 0xe3c5bb47118496 0xdee1bd8c7c8e2b 0x1c5e22a80cf08e9 0x3332390c64f0cf9)))))) (q (q (q (q (q (w 0xe24008459d8b3a 0x23fc478472b94d6 0x184c64f82b50eb6 0x20242898d0d180a) (w 0xad62ab89b90e72 0x10b621c842d119d 0x186a21cc2210105 0x1ba230dca0b145e)) (q (w 0x4f4286842d028a 0xccc467442d872e 0x19e12480668a1b 0x1cb631f8d0f0681) (w 0x5c2399c43315a1 0x16544f641718c26 0x1da62aa88308e6f 0x4d2208c4110871))) (q (q (w 0x21b408784398606 0x13ec26784d9113e 0x1d8425484571416 0x10a421a843f119e) (w 0x1c43b6808d082a 0x3a401d810711c6 0x8943b387590ce2 0x1ba40368229045e)) (q (w 0x51c4fb87390462 0xf1a3b8c01b0eba 0x12a450584fb09b2 0x10d421f88cf0ec2) (w 0x19b404684150852 0x42c47180e900e2 0x6c2088771021a 0x8943b38759001a)))) (q (q (q (w 0x1ce411886e900da 0x1dc63ae814713ee 0x2cfa3d3c189127d 0x165c4f647a98ca2) (w 0x1ede2b987388f63 0x1d9c47181530965 0x10c55747cb8e02 0x178c2aa8b3e8087)) (q (w 0x155c30e86490b6a 0x2bec4a1820b056a 0x82a15ac20b056a 0x295435747d98876) (w 0x31b428647df88ca 0x82c2518659072e 0x183c66e8ce28a1b 0x19343ab820b0fdf))) (q (q (w 0x31b23fbc8cf0eae 0x1efc3b947ff8c9a 0x19340a18919099e 0x10ec3ae8afb079e) (w 0x1d5c41d87570416 0x1d843ff87f707a6 0x337a286c7570a1a 0x4aa3fbc64d0c1e)) (q (w 0xeec24a805b01c2 0x3ac1d6412b8416 0x1ffe2b88738875b 0x19343f7450d8a1a) (w 0x5046868018900f 0x182c02980a3052e 0x230c46784570972 0x144c2b185510b82))))) (q (q (q (q (w 0x2bec3b5838f1492 0x50630e820b0c1e 0x12f4305829704dd 0x183c46784570972) (w 0x9be10585550c3a 0x208630482970939 0x6da412c63710fd 0x104c0e98c9f00fa)) (q (w 0x34820dbc61d1812 0x6dc10d88251742 0x183c410860b0912 0x13143e541b78c3a) (w 0x249c3aa47cb8e02 0xdfc1378429036e 0x2eec37481970a8e 0xad425187610c3a))) (q (q (w 0x1d9457d876b0a1a 0x82c46185550282 0x2e540778290836f 0x186c23585f10a7a) (w 0x282c25f88810fbe 0x27ac49189c684df 0x12cc23380250166 0x1502137ca0b04de)) (q (w 0x11141fb826f0dfa 0x1d6425c849d119e 0x57428b847d0ece 0x1d8430784a10eba) (w 0x2bec3b582b50946 0x230c2aa81410eca 0x9be105850d0eaa 0x42c0cd80b30ce1)))) (q (q (q (w 0x3845fb801d020e 0x1d743ac875504de 0x18745dd815d0942 0xad410584a30ec2) (w 0x1d9457d876b0a1a 0x1dc451f426f8282 0xdd432383b70a5e 0x182c00c805b052a)) (q (w 0x122407e80ff0216 0x1d840ae84a101c2 0x1dac28682b50946 0x155430e860f15f6) (w 0x9bc61d820b1186 0x82c46185550c1e 0xb439c426f836e 0x175c053822506ae))) (q (q (w 0x14bc3058589097a 0xe441cf84870e56 0x230c2aa81b704de 0x183c57d876b056a) (w 0x186a016c61d0416 0x1d9c3ac850f13c6 0x574250875d08fa 0xad410584a30ec2)) (q (w 0x1d9457d876b0a1a 0x1ffc01640a78282 0x30243aa402d814e 0xaac3188aab0b42) (w 0x2dac161822f05a6 0x155432382ff0cee 0x1f2c374811f1a5a 0x18742d685af1776))))))) (q (q (q (q (q (q (w 0x16ac52487650c1e 0x1d740ae8a0b005a 0x1d9c25184a10ec2 0x1dac28682b50416) (w 0xaac555402d95f6 0x13f450584bf10da 0x10ec11785d10eba 0x1d5417f832b065e)) (q (w 0x16842aa8c090c8e 0x183c3b387590b3e 0x94c3b085af0b5a 0x16ac52487650c3a) (w 0x2bec3b5850d0416 0x191c5288630814f 0x6de30e84fb099e 0xcc4137c2c3093d))) (q (q (w 0x183c05381b70ba2 0x82c2d582530ec2 0x53c57d876b0a1a 0x82c2d582530ec2) (w 0x34a432340a78a1a 0x55c48c81f9099e 0x10d4318870107ea 0xc7c2cf836d1a5a)) (q (w 0x1d7430e820b0c1e 0x1d520dbc50d0fb2 0x143c147860b052a 0xbfc1bf85410be2) (w 0x1da4323849301c2 0x29c01681b70aaa 0x2eec374820b0c1e 0x2bec3b5850d0c3a)))) (q (q (q (w 0x6de15a81410eca 0x1cac21487ff0255 0x1ba40168555119e 0x1dac286861d1776) (w 0x6dc22b82b515f6 0x212c39c41f98416 0x18140fc859f06da 0x1b439c41b7836e)) (q (w 0x143430e8bbb0dd2 0x7e615a8afb0ed6 0x7e401687ff0779 0x7e420a893c83f3) (w 0x1f643ae846706ba 0xdfc2a042958a1a 0xe7e22285ef0926 0x7e420a87710bb1))) (q (q (w 0x1cac453875b06ea 0x1c040db861d0722 0x15541cf8295098a 0x1d9457d876b0a1a) (w 0xb4053860f0282 0x1f643ae820b056a 0xb7c294849e890f 0x10a42e381f90256)) (q (w 0x1c042438abd119e 0x15541cf8295098a 0x82c30780a7005a 0x18745dd86e90eba) (w 0x2bec3b5850d0fb2 0x6dc15a81410eca 0x17246018630814f 0x29c1e4859f1a5a))))) (q (q (q (q (w 0xc7c5dd86e9036e 0x2bec3b5850d0c3a 0x2a52053c2b50282 0x94c248864b0666) (w 0x82c01680a70ec2 0x1ce2016c14115f6 0x2f7a053cb430ad6 0x70c3b88a530062)) (q (w 0x6a43d58c730aa6 0xe3c29c80fd01fe 0x1b42b582250416 0x4ae11886e90e72) (w 0x1d540e38197124d 0x1b42b582250256 0x4ae11886e90e72 0xc2432389fb05a5))) (q (q (w 0xcbc19882ff0606 0x1b243ae8107017a 0xb43b182b50ece 0x51c30e820b0c1e) (w 0xcbc18387548283 0x1d84310836f085e 0x13942aa848d091e 0x183c09581470282)) (q (w 0x4ae105838f01c2 0x1484356858b06cd 0x144fb86731612 0x7425d867100c2) (w 0x3843ac85110216 0xad409587650ec6 0x51c118822f005a 0x1a6c49982d2800b)))) (q (q (q (w 0x41c25d82a907aa 0x51c1978331154a 0x4ac3b28511000a 0xad43b3875901c2) (w 0x1d92002c02d0ec6 0x143c28885ab014e 0x29e2c683d50bae 0x47c56787970f95)) (q (w 0x1d9c3ac869d05a6 0x1d74184812b9416 0x1d8405382a914b2 0xcc419782ff0922) (w 0xad40168763000a 0x133c50e41418416 0xb4c0958acf0eba 0x5043b28aa50d3a))) (q (q (w 0xaa42488761014e 0x1d64197833105fe 0x82c30787630ece 0x29e15a802d000a) (w 0x11442508b170ed1 0x200c0e1412b8416 0x151441c81970b9e 0xdfc1c787650a22)) (q (w 0x15543b4849d074e 0x183c0168763056a 0x1b411280050416 0x50611886e90e72) (w 0x186c1b285cf1469 0xaac2fa84491172 0x1f2c08f82d3055e 0x1d642888a2f0976)))))) (q (q (q (q (q (w 0x1d8c105847d0ece 0xb4002812b0eba 0x29c114822f056a 0x280c31a8b42836f) (w 0x15ac409849d055a 0x73a0fcc60f071e 0x6dc3b081cf89ca 0x10d40fc8765052b)) (q (w 0x82c0a083c907ba 0x1ce403685cb000a 0xb0c05382310dd2 0x82c29c829483f3) (w 0xa561ee83c90b96 0x84c409836f06b1 0x10d414a8765071e 0x8c4374873900da))) (q (q (w 0x82c0fc8459014e 0x1d942b58420852b 0x126c3b08a0b036e 0x181422b8295119e) (w 0x4ac3ae820b03f2 0x320a0dbc739000a 0x23c16f8073024a 0x102c2e387cb011a)) (q (w 0x115c46783f70852 0x15540a086470c12 0x4ac3ae861d0c1e 0x1ce40368225000a) (w 0x12443b082310dd2 0x84c041408f8416 0x1d40468ba70442 0x49621a83c900da)))) (q (q (q (w 0x13c18382a30ea9 0x1d4092808d0c8e 0xbfc036844519f2 0x1d621a83c90ec2) (w 0x13e420b84bf05d9 0x1d9c3ac84cf09f6 0x20e43b241259416 0x191c1bf838f0b56)) (q (w 0x23c03a8125093a 0xbfc24887611416 0x1ba439c81b70656 0x89411782290462) (w 0xb43b182b5014e 0x1874105860f0b96 0x51c002812b0eba 0x1d742228cf8800b))) (q (q (w 0x1d5c57b820b08a2 0xf3c3174075800a 0x10b40758107017a 0x128c01786590eaa) (w 0x11443ae80750ec2 0x143ab820b0c02 0xccc4b388ce80eb 0x128c32c839702ca)) (q (w 0xeb43ae408f8416 0x128c32c842d162e 0x23c105802f0eaa 0x143ab820b0782) (w 0x82c50088ce811f 0x187c3da40a780ea 0x29e01685cb014e 0x49617485a30c65))))) (q (q (q (q (w 0x16ac30789290622 0xdfc1c787651072 0x1d5c0168763056a 0x1dca095c20b000a) (w 0x1ba20a0c20b099e 0xed42ba806d11c2 0x280c31983ef0766 0x172c0a08c2b079e)) (q (w 0xb409583c9000a 0x82c0538b170eba 0x1ba20a0c08f0ec2 0x175c20f822517ea) (w 0xc4456a85ab0baa 0x1c0431985890b46 0x124c2678c2b185e 0x1d5c15a81410c26))) (q (q (w 0x2c5c3ae8075000a 0x4ac04787610416 0x143ab864d014e 0xc44092855480eb) (w 0x19343078ad5116e 0x5244f1861b0b56 0x1d9c3ac87650a22 0xb43b182b508fa)) (q (w 0x23c3b080050eae 0x82c03a84a10eba 0x4340748c74814f 0x267405689f7020e) (w 0x2a64374858902c2 0x30ac27d8701083e 0x30bc32685cb0eb2 0xad405380050eae)))) (q (q (q (w 0x1d840a4802d0ec6 0x1d4250875d011e 0xfc5ca402d8416 0xbfc08581070526) (w 0x31ac50483c701d6 0x278c01684cf09b2 0x1d5c3b387591416 0x184c250875d000a)) (q (w 0x82c03a8149014e 0x287a002c08f0ec2 0x31a4593402d8c1e 0x143b5820b0ec2) (w 0x1ce42b98b8680eb 0x11042b98b78811f 0x1d842728074814f 0x87c5d040758416))) (q (q (w 0x1874105802d1442 0x496002876b0c92 0x23e002808f0ed5 0x85448c883d0e01) (w 0x10cc32485ed0bc6 0x1d74002876b0b32 0x1edc03a820b162e 0x16640478757029e)) (q (w 0x49426785550866 0x1d4002876b0416 0x16ec275802c800b 0x1d62b08170805b) (w 0xf92002c0050ed9 0x3f4150408f8c1e 0x308a092c61704d6 0x11e2095c065071a)))))))) (q (q (q (q (q (q (w 0x5061b88455019a 0x12f20b8c1e70a49 0xcba019c4730066 0x188c5ba41b783c6) (w 0x78e0f184c683f3 0x19045d0821f116d 0x84e324820b8c3a 0x8561b9842f14b1)) (q (w 0x144410184bb17d1 0x144c2b28c9e8407 0xa5605f863a8443 0x17ac31e862509b5) (w 0xacc0f78a2a8547 0x260c22c810083df 0xad630784e50926 0x24c405f801f10c1))) (q (q (w 0x7d60fa83f485db 0x1d7c199c0bb0e19 0x38c0748cca86cf 0x38c0748664873f) (w 0xc241818668874f 0x18541c98c0e875b 0xf5622d86268783 0x264a159c2b3110d)) (q (w 0x27e04f82b3014a 0xaf4443809b1325 0x185404f860b0572 0x23b204fc2630a26) (w 0x7740c6853103f6 0x29604f8513035e 0x1854052826319cd 0x14c40fd8284835f)))) (q (q (q (w 0x262c0ee42b3831a 0x2942a781af0566 0x98c2898615013e 0x18540d984aa813f) (w 0x1b1a052c2630a26 0x33f404f80a51702 0x6436e409f8a26 0x18541cc8c0e814b)) (q (w 0x6ce22b88d2835f 0x63c00883790a69 0xaf606880368573 0xde63a280870ea5) (w 0x20a21eec0ff1309 0x2921f7c263120a 0x27a065c0cb01a2 0x52c37a409f8ac6))) (q (q (w 0x102e44c8bc287eb 0x341a216c3710f61 0x6222dc5ff0c4a 0xa1c0c7828104ce) (w 0xa3c61882908033 0x121e325820a88f3 0x1912040c21d0101 0x14e4031421d8c9a)) (q (w 0x45e270811680c7 0x214a244c2e112c9 0x188c1a9448d894a 0x123e22b84e286a7) (w 0x1c52255c56d0e65 0x19342c044bd8946 0xdee069837a89c7 0x12ea17bcd3705ed))))) (q (q (q (q (w 0x156c10144bb8ab6 0x1fec2ad87f28407 0xc4c42f8bbc8a1b 0x8ce0d48233061e) (w 0x1d4a187c43d0e41 0xb5c06d45258152 0x341416a84b108be 0x321439a81ab0b66)) (q (w 0x2c2ab80a500ca 0x2c05489bc81b7 0x20142ae87fa8963 0x7740e081a50a6b) (w 0x61c5e0848910be 0x2a406d82670962 0x12c206dc00b0aae 0x36e06d806b190a))) (q (q (w 0xf9c08489eb16f5 0x122642a844708d2 0x36c22f82d701b9 0x15f45b7877e81bb) (w 0x15dc3c244b18afe 0x12c429ec0030152 0x42a258c44701b6 0x11c02082930262)) (q (w 0x2b7441983ff17b6 0x111c06080b301e6 0x27a400583610aba 0x238a098c0db0962) (w 0x307c35742d785ae 0x412d83ff095e 0x3b45bd84891022 0x111c235846907ce)))) (q (q (q (w 0x600588090a2e 0xf041ab80a312e1 0x144c5cc88910352 0x4c416b85570002) (w 0x2a44de800b01b6 0x60418940018016 0x5cc39a8a130d7e 0x2a4098800100d6)) (q (w 0x1d4c06e800b0aae 0x95458640018152 0x2b406080b30566 0x1e1429e85a701e6) (w 0x81c04f853106da 0x15744008557030e 0x26f429a8513100a 0x3002051c00b0152))) (q (q (w 0x2a43cd80a31926 0xb6a000c0010a4a 0x1cda051c71b1986 0x188c37740db86da) (w 0x2bb40ee40dd8c9e 0x61c142860704ca 0x2b405e8c930146 0x28c67b85088147)) (q (w 0x155c05487531986 0x4327843d0016 0x4c6054878509c2 0x1cf4197813d0a11) (w 0x165c58382250486 0x138432082ff1132 0x193c30883530c46 0x10f400585570262)))))) (q (q (q (w 0x22644d741318002 0x16ec63b836d1932 0x102a0b9c6110546 0x12ac64c84db0376) (w 0x139c63b836d1866 0x10f4327861102e6 0x1d4c09880010aae 0x14f2098c0a90016)) (q (w 0x1d4c0988cc30146 0x2c2ab80a91002 0x52c19740a38002 0x28c286413185fe) (w 0x2372051c00b0152 0x268c390414b914a 0x237c108854e82e7 0x2e920ddc60d0bfe))) (q (w 0x1c840dd8b3f099e 0x2c2ab85b50c9e 0x81e0518001087a 0x81c2da864f11b5) (w 0x155c000843d0146 0x18016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,1491011),(2,1474612),(3,1062977070777794597),(4,141574580498314734954767695205386514776083),(5,6980034645),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,8449455562004655816817),(14,2147663877),(22,139104395911375),(23,139103321989303),(25,5071152112487018891551840580837510),(26,1153045214095073300),(33,3837386691972967055367),(38,1044953874766004359),(39,13825794191),(43,74356280566225577106915463),(47,68010121102126211715170406),(49,139102515945559),(51,8560158537849054044293),(58,1085494519158989007),(60,1139537711398051893),(61,1139545961829769405),(64,122608365469839),(67,16980287575),(71,1085489570416959660),(72,72845344589573134576918664),(74,8855419053362740609158),(76,5838708744),(78,2150170653798360943369593620054020),(79,127008962437301),(82,131951194325124),(83,1153054011731288209),(84,16979255381),(85,968374535534575763),(90,77380107892408975294390422),(98,125908377288725),(100,207993875794555023565875363844),(101,1080963426908545158),(109,132506655170765),(110,132506655138011),(111,132506654974145),(122,215426956565512053559178346500),(123,2150185501824687082370019671310342),(125,7181353014),(139,139103322202328),(140,436884902144081949),(141,1153054010859249824),(144,27808282570471177405546516),(146,118209782268051),(147,32039854985043497655132164),(149,8449568166842706763911),(151,123709488251078),(152,105007722922001),(156,1946337300),(160,125908376854675),(165,633901471333153050184327495877),(180,139102583947432),(182,2150098844208105591415719610859524),(183,139104194404535),(184,3984965149812410785837),(185,8892375605650248040641),(189,1080987620258488526),(190,1315106069726666756),(206,1324087980348203014),(207,2150192940044241205894887984447516),(215,8560329705974398378119),(216,1013428126947483831),(217,9335160511064878801074),(218,609136625549358428175966994566),(219,292768064733552672),(221,9261337509272361509036),(230,414377898989232148),(231,9335133491666540486862),(232,1013431976445845649),(236,100616858050710),(237,47832446869511),(238,12483674284),(241,2150098845719594974887376522051606),(247,12819341489),(249,1139543212245631172),(250,584376917884737610024945615016),(252,77380329334410901586665678),(257,17614360282423148789742580150055354372),(261,140754468913374),(262,1139528366354497600),(265,139104731668702),(266,1040449725718372535),(270,139102114029751),(272,1139537714687090857),(275,4362461201),(281,8560329687830309019817),(285,9335034403677772824780),(290,139101174423712),(295,1080990364875956252),(297,139104194666711),(303,9445746381770603176093),(304,8302003224196970233988),(311,16980475965),(326,463906499438460975),(330,1769950940997263366),(333,104465886920854),(342,1139535514053419196),(346,8302007728899599286406),(347,16980295848),(348,76473007717344430653874309),(349,70126220802705890685010056),(350,59244043621148172366184581),(351,1639370194458222636),(355,14905446628856040898589),(359,139103724535895),(360,32038895677780574146437148),(361,32038784983802034472189980),(364,70126220901793330300764310),(365,103915996954781),(366,139100905971886),(367,139100905914525),(371,17593662578695),(374,30240126795781),(378,262463238002875734110222065670),(379,5192905997578191579572448093700252),(380,1130509071734243476),(381,1135011022027219100),(382,486445941139071012),(391,1085495069049102512),(392,12953575596),(393,106115691372716),(402,103908211294240),(403,1031427681043259561),(404,139099495915604),(406,1182081070102621328855738443689696616910258208),(409,963856087936049173),(412,5838708756),(414,103366241173637),(417,8043730788922128744582),(421,80273342496835),(422,1080989267780247616),(423,963870381587038228),(424,252569087675446006927650267140),(425,1153045214363394231),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(432,1080962874132307989),(433,1153058960069877823),(435,963869286773473301),(436,1459221259950268420),(443,1031444175731146949),(444,14363041960),(445,69218862224589580804358277),(446,1026937276964839556),(450,1468220762757849094),(451,9076622334260735811613),(459,9445872500154771898583),(461,1035945575865442438),(463,32038969482774016138862596),(466,1044958823038181559),(467,218257487486980),(470,1751958533525987372),(471,702640710263947284),(480,1044962122311065735),(482,262471399174598936929398964252),(483,15053020595190753755202),(485,112709740839044),(487,1139514613868953628),(488,113809252466820),(490,9076816018189959184531),(491,120406322233476),(492,15089914069593136472110),(493,54429382639636),(494,1040449723704950919),(497,1153048511153365167),(498,1108018014384038060),(501,100065692762245),(502,1044961022799651021),(503,100617461874836),(506,1008885487811174433),(515,123160269340877),(517,1107988324952670374),(519,131948576833584),(520,16040190086),(528,1044962122311327951),(529,277330608654923736974124138512),(534,1085494519158972589),(535,968382234062151812),(540,2398342459554187624462),(541,15369691349),(545,72846082459336082153635976),(557,1130531065322373289),(558,127008694296791),(568,56630687752199),(571,972894630654935187),(572,10847144912743133528070),(577,51683154124822),(579,139104731537630),(582,123709354033357),(583,9076811514592278274183),(584,139103322169534),(586,999917878962077846),(587,32040260876468462656159764),(589,123709488226454),(591,16980476092),(601,32039928803546090067722260),(602,8560320698775210991749),(603,51682885427219),(604,120410953269398),(605,463926293533294599),(606,1085494518890553540),(611,262463238002880242658658484246),(612,1139514621855965353),(613,74357239914028594649227399),(614,1044962120432017583),(622,5838905373),(625,1139543209829392553),(630,756683909819277361),(633,1139528367697477686),(639,963875880353570880),(646,138553902006377),(650,15436906723),(652,3726688205987186515988),(653,4169459613798752854093),(657,4161200181),(658,11275001941),(659,633900867054107130328804540438),(661,117657878831238),(662,35735604437000),(666,138554573111401),(669,1080990367291875392),(676,139103254085719),(677,869294245563146388),(681,1071984270166769830),(695,1085495613099917444),(705,1139534413736411296),(706,1031443076219117701),(707,139104396026044),(711,33853944758301934177763377),(712,1648379043718479918),(717,50583239294995),(718,9445818460806594298029),(722,1080994217999302828),(723,1135039063399170220),(724,1135037413527748780),(728,33551602663459632861003820),(729,127005405552775),(731,279806487847978715594323533856),(735,76473265976262312764678197),(738,262472003711300225787719057428),(740,1080995317645164718),(745,4169432591651232735311),(752,98531513050719486512644174),(755,8892402627796626940069),(766,62126769537041),(780,1071984270166909094),(788,118761551274131),(789,53332018634774),(790,968391027672006788),(796,106115154485383),(801,140753462083774),(815,1751936540138848260),(816,1139534964633034933),(817,1769950938648330244),(818,1787965337157812228),(819,9076667379610174193814),(820,1751958533056086060),(821,1823994134176776196),(822,1842008532686258180),(823,35737349513248),(824,2435051291319650533380),(826,3252489),(827,53330676531260),(828,3350793),(830,9445818460808339390640),(831,3318043),(833,609136625549358428175966994583),(834,3252517),(836,3186983),(838,3252519),(840,3350823),(841,459414994439020564),(842,436899746557763616),(843,1783483730447679532),(844,9335137974922383892649),(845,1819512527466643500),(846,1842030525603495980),(848,122105677222655503660146720),(849,14499618272979467206722),(850,16980517037),(851,8560329707622524969126),(852,1076480171736342663),(853,53332152950839),(855,32040223973969267557703684),(856,3318085),(857,3099395315889445421062),(859,3252551),(860,3318087),(862,14942340130748496445506),(864,14610298737421724516418),(865,972894630655205523),(866,80273342496875),(867,92368775725188),(868,127008492937429),(869,1026900988382969956),(870,391851654716334102),(871,131948576833616),(872,1841981044291584004),(873,954843394345042004),(875,864771401797632064),(877,138548264091780),(879,963850593599782998),(880,819735405523927094),(882,139104396042430),(892,468430991934283783),(899,6308945939),(900,9076811514592278274198),(904,8892375584755768672420),(907,118761551470739),(910,56631627399206),(911,60480052568102),(912,8892375605650248040624),(913,968374537145360519),(914,9076798003793396162710),(915,1035908187637710950),(916,1085494515534733448),(917,119861197504711),(918,5192915902912263698064197666980028),(919,9298244508218461790415),(920,1139516820744904852),(922,131956832239721),(928,1008886589873487968),(935,436895897461628957),(960,2292174748450641606618551853170694),(963,9445201396731224834103),(964,47833118335029),(971,508963938873499696),(975,30830043577577798159613956),(977,47833118335026),(979,1031448573777354885),(980,1126032413497737409),(983,17181941933),(985,62126769553425),(989,32989040254996),(991,16980435137),(1010,123616465476733269268643844),(1013,18777495633402585003076129154050408477),(1015,9445872502353526644929),(1019,9335178527112857051329),(1027,1139536614236217537),(1029,1080990366620786742),(1030,1107989974220185750),(1031,846776247090651269),(1032,51682885672982),(1034,6510272582),(1035,46733271195701),(1036,46733271162933),(1037,972895731106570438),(1038,46732801212438),(1039,104465885978647),(1041,47832447057940),(1043,51682885394454),(1044,100617260728470),(1045,34088551882774),(1046,47832917008437),(1047,17181941996),(1048,999917878962176150),(1050,972894631594729605),(1051,9076798003793396162695),(1052,495453140528439366),(1053,16980123836),(1055,2292174757820739162940198124306436),(1056,17181941948),(1057,16980123829),(1059,508967237945262128),(1060,1139543212245663940),(1062,132504104640672),(1063,9076843046387410722982),(1064,1040450275608510614),(1065,118761551708365),(1066,47834460618772),(1067,140754468831420),(1068,16980385980),(1070,135802303979668),(1071,106115355779241),(1072,30240126828564),(1073,118761551667348),(1075,105015239254048),(1077,1153060609002873020),(1078,262470492037476332793191841836),(1080,1139543209829376169),(1081,103366241001619),(1082,117110606307475),(1083,9445818439365111021737),(1084,118210855846020),(1087,104465887019158),(1088,123314344747336099095494722),(1089,1153060609606459549),(1092,122602056712224),(1094,1153060609002676412),(1095,972894631258988691),(1097,8781695141206178586793),(1098,4362526773),(1099,855784546259771542),(1100,12819292332),(1103,1139532766213980314),(1104,46733808001044),(1105,8892344072204706979976),(1107,1126021967331434643),(1108,8560158544446727987336),(1109,270245116848013317),(1110,9076653868810755031091),(1111,1085473624411127944),(1112,1044961022799683748),(1114,122105677222655503794348064),(1115,1153060609338491102),(1117,1062977070777655460),(1118,32989040255012),(1119,619041958920279965994392551591),(1120,1031424932129874068),(1121,1139538264443338957),(1122,9335160511064274591891),(1123,34088551882790),(1124,17282012711237326575327518455906025508),(1125,9224412492627606724791),(1126,9445818464106471358633),(1128,70125667413868634723508306),(1130,436895898602479645),(1131,1085491218207924381),(1132,53332488675393),(1133,9445818464106941382829),(1135,16845750444),(1136,62128917299217),(1137,98966516178965),(1138,1153027620096827559),(1139,414377898519330836),(1140,633901471333153050184327233708),(1141,10133700628),(1142,103366375415972),(1143,1044962122512392367),(1145,46732935602212),(1146,1031424932129906845),(1147,292763115857379348),(1148,125908377288852),(1149,70126147096801536703266948),(1150,3691249684),(1152,382843355278901268),(1153,1080949679992774677),(1155,46732801359908),(1157,515045322516465967765447049350),(1158,53332018651189),(1161,436895898602283028),(1163,869299193499615293),(1164,436900846605959197),(1166,139103321833629),(1167,127008962683044),(1168,3691397158),(1170,9999482902),(1172,1153060609338491070),(1173,6715317457704702353462),(1174,30240126844950),(1175,8560320698775009263749),(1178,53332153073696),(1179,29139205799955),(1182,53332488618049),(1184,9224480046622218576019),(1186,35737819324454),(1187,9445818464106941358256),(1189,819740899793092629),(1191,14362534021),(1193,972895730301067411),(1194,1126023616330735799),(1196,106115557138606),(1197,106115557081245),(1198,9076667382909313130665),(1200,103908211351581),(1201,1153054011328946352),(1203,1153045214162165920),(1205,106115086336052),(1208,106115154460838),(1209,3837377684773577949189),(1210,139103120662711),(1211,103366241058837),(1212,9076843046387410083975),(1213,124807187701924),(1214,127008962322567),(1215,15089945617330784911409),(1216,9445818464106740195504),(1217,1013428677844189334),(1219,1031423832416821381),(1221,1108016912255041711),(1222,1153060605110141103),(1226,8560329700476370092167),(1227,1013428677844287638),(1228,1126035161671917631),(1231,106115154485398),(1232,1153060605512835253),(1233,132506654875825),(1235,139101174472878),(1236,9445872498503692230835),(1237,1153056760510529715),(1241,508960088569397265),(1242,959366238378991749),(1245,1080989267109158966),(1246,138554573095017),(1247,1080989269122424916),(1249,7785350250756039655556),(1250,454892702778163205),(1253,132506655170726),(1254,53332018757661),(1255,56826191711672146827321412),(1258,3136216737647807332357),(1260,9445872501801958678696),(1261,1787965339640979460),(1262,123314603042287727034376258),(1264,125909182619796),(1265,53332421550112),(1271,4161200147),(1272,8892375602351109079176),(1275,5704515603),(1276,47833453936695),(1278,1153060605781311648),(1280,118761685926095),(1282,981897982156210240),(1283,9076798002144061571095),(1284,1139545960554700990),(1285,508960089911697440),(1287,4161200178),(1288,14430150804),(1290,441397847553171511),(1291,1126030763626258622),(1292,9445818463006959730857),(1293,125909182669013),(1294,1108007568553975958),(1297,1085489568940482741),(1298,468430990793400358),(1299,1135025315879510148),(1302,262473817100029646078455365636),(1303,3837386691975785865248),(1304,106115557138460),(1306,486445941273698372),(1307,1139516820879220900),(1308,1153027620096893104),(1309,468429892825489444),(1310,2150165702038093121384051967574020),(1312,7181172788),(1313,141304223629376),(1314,17247895616),(1316,130857387729111),(1317,132506655146199),(1318,5839044627),(1323,8275485590897981956027835883208736),(1324,127008023158934),(1325,968378385771700374),(1326,9298118379386046660742),(1328,743153319124181060),(1329,58830852235332),(1330,1139545961830031567),(1332,16980517052),(1335,981902380337037398),(1336,1108016365452378302),(1337,972895731106373767),(1338,454899300049502253),(1339,47832446959624),(1342,53332488609824),(1343,77380587633869974691815598),(1345,132504104681649),(1346,1153054010859307221),(1349,959376134184804486),(1350,118211795656837),(1351,8560262142083711697029),(1352,1044953874766020741),(1355,999917878961954951),(1357,9445859000902238060719),(1358,140754468872397),(1359,959366238379032733),(1360,119860794556561),(1361,100617260679318),(1362,3837386693622905561120),(1364,1787957642321502229),(1365,4362526770),(1368,17614360195764928077450771906454241284),(1369,468430992672694351),(1370,10804977684),(1371,35738154803217),(1372,53331683303456),(1374,120411020517574),(1375,88255422209552704338296836),(1377,436900846606229533),(1378,100616454529047),(1380,1035950524204638342),(1385,131956697530473),(1386,1139545961628442814),(1388,4169450606599229415441),(1389,8560081978854747472005),(1391,1324087980348203017),(1393,131956831748201),(1394,1139516821281767452),(1395,1139548160047677613),(1398,8892375604550803300525),(1399,53332153073729),(1400,869287097865052176),(1402,74357424264358147099312296),(1403,16980123805),(1404,9445872482560639467693),(1405,16980517093),(1406,1085491219550183581),(1407,125908578640082),(1408,125909182619858),(1409,1035925232349929606),(1410,69520245214845237038596230),(1411,9445818463007429894320),(1412,508966138433806372),(1413,9445818456959444770976),(1415,5704802357),(1417,16980476129),(1418,118761551708293),(1419,14430150861),(1420,6509740052),(1421,6510010388),(1423,29139205857302),(1424,53329870954518),(1425,53330676203540),(1426,10773348945742050795524),(1427,1153054010859307223),(1428,98410317651988),(1429,118761551274117),(1430,972894631594532997),(1431,1108018014988288207),(1432,712771),(1433,1777731),(1434,7969952820925654245509),(1436,981901280825409620),(1437,127558852821199),(1438,119860593524904),(1439,1153058959735447774),(1440,1153045214162247888),(1441,1071984270166999255),(1443,1153054010859184318),(1444,77380144857966262831538351),(1445,9076798002144061571207),(1446,382838957232504861),(1448,103366643851428),(1449,454899300049461268),(1450,810733704968315012),(1452,1031443076219551892),(1453,4169432590551519699012),(1454,12818243634),(1455,1080994217999245484),(1456,959382182707110036),(1460,70125593703468927250366550),(1461,53330676531248),(1462,53330676473904),(1464,1040435979809603750),(1466,77380476935390587122335950),(1467,8892371098751481725124),(1470,8892375597402702774408),(1471,42540184495352216104079571086353113257),(1477,1085495069048881318),(1478,123709488275589),(1481,1139537714418737309),(1482,1842018981268070406),(1483,88859885128367218314625030),(1485,123709689569415),(1486,423386197889835030),(1489,3557007382),(1492,88859885128367218314625047),(1493,9076667379610442653865),(1494,8194355953691415560143200380420102),(1495,53332622835729),(1497,869295345141883030),(1499,125908511531156),(1500,47832447107091),(1501,76473781971626089083576337),(1504,1031430430090764457),(1507,131957302001805),(1508,468430992873914404),(1511,1153045213960863904),(1514,1040437629077069993),(1515,999917878961578119),(1516,745559),(1518,124807321936022),(1519,124808865546388),(1520,5839003656),(1521,53332622811168),(1523,153825243944818341567565991140744711487520),(1526,1747451633954234372),(1527,1319590975911280644),(1528,1008926177124515936),(1529,262474421489161483201370275844),(1532,999917878961954963),(1534,116558701961237),(1535,18777455061151808196908878778887176238),(1536,5839003668),(1537,864795044384989340),(1539,119687567288493311217205314),(1540,1126030763625996460),(1541,2150175606465360032561454028734468),(1542,972894631460651141),(1545,486445941138726917),(1546,46732801130504),(1547,1080956829100482672),(1548,508942495712141344),(1549,25994783133581884581265412),(1550,62128917282833),(1552,51682885427238),(1554,132506654916774),(1555,391851654179504150),(1558,139103724904655),(1563,1008911876090159157),(1567,92369446412309),(1568,279808000370424893023302664236),(1569,53330676514864),(1571,1040432131183313062),(1572,279807395833728110513388732462),(1573,855784546461073558),(1574,144296838723706290810587421937615167987716),(1575,17614360195764928077464284904494039061),(1577,122407539720160235898421252),(1578,1842020080779714564),(1579,1459226208289464324),(1580,1139543212245418148),(1581,1783483730917580844),(1582,247613700556247612757293187076),(1587,1153058958460068023),(1591,14905446628856175190060),(1595,138553096519884),(1596,138553566380241),(1603,574473699359187614263772512390),(1607,7121294493398921978023),(1610,1085493419445690537),(1611,138553498263639),(1612,1085493417432424617),(1613,139101174309024),(1617,74357830281905344559308966),(1618,14905446628856040955950),(1620,1008905279020638229),(1622,1153060608197116061),(1623,7121298999746992775313),(1624,262470492295739762522475110406),(1625,139100368904339),(1628,463924093772226582),(1629,4169432591651031146543),(1631,30830043577577798159638532),(1634,16980517069),(1635,1153058959735447647),(1636,1112516666678870180),(1639,46733606707253),(1640,17614360195764928077432756408097587204),(1641,88255274473445787856699396),(1643,9224371949235441213587),(1646,139103590424767),(1655,574473094822490829554969542788),(1658,1139543212782575799),(1661,1139543212447031489),(1662,1044961022799421573),(1666,8560158547195238596744),(1667,8560329705972452130985),(1668,1080989269927731296),(1670,127008962322565),(1673,1071984270166843558),(1674,9334921801040758481065),(1675,1139543209560957085),(1676,116011228913830),(1678,574471884826615927517700432028),(1680,77380587615855029379383470),(1681,1153060609606852813),(1682,2150158270771006118239079124811820),(1684,7084410015749225414812),(1686,1139536613564719249),(1688,139104060465340),(1689,4169459613796068098093),(1690,123709689569413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d422e836d00bd 0x17e2e58539097a 0x147a03ac4e5090d 0xc4c14e40a383c2) (w 0x1e2c000878c840f 0x158c1ba85328423 0xaac154828e8547 0x144c2b1884e8567)) (q (w 0x21c3e342d78c26 0x772243c7d50152 0x9a45ee8897192a 0x53449a4489853e) (w 0x75c128414d883e 0x18c38d41d583aa 0xca43a940638e16 0x27bc15885f484a3))) (q (q (w 0x19a432f825d012e 0x8c0f48abf0d02 0x25e2888bc9146a 0x43e780ad13c1) (w 0x15c43a941e98fba 0xdc425283bd0563 0x43e78a1b18f2 0xca402d8a768653)) (q (w 0x1e6a0f4c7dd03d2 0x27e43c38653060e 0xdfc0f483298a1a 0xca20f4c7dd0a72) (w 0x8c45ff43298a72 0x31242ea42318602 0x190c2d5830b0957 0x1e6c17f87bd0ca6)))) (q (q (q (w 0x12aa118c7bd0462 0xa3c149825d0a7e 0x32ec25487bd0462 0x1384118c511100a) (w 0x31e421f843d0df6 0x14343f980f3082a 0x97619483810a72 0x58c3cd87eb0e35)) (q (w 0x32ec3de880102ce 0x14e428687f30a22 0x10740588bf2887f 0x10fc37d8231012e) (w 0x1ef440088051976 0xe0423887f30a22 0xd7400e84e10952 0x4f408380ad08f6))) (q (q (w 0x1f3c07985390a1a 0x15cc3a942318002 0x42c02d83bb0462 0x3cc2708505027a) (w 0xca400087cf094a 0x228c3a9423184ba 0x142c09e810b00b6 0x1f3c25280f30c9e)) (q (w 0x25a20ec25d0002 0x2c7c02d83b506ba 0x25a21fc1070216 0x5941ae879b0f12) (w 0x10fc056871b08f6 0x32ec282813d020e 0x1ef4400841d100a 0x43e784a501e6))))) (q (q (q (q (w 0x143423887f30a22 0x29da04bc25d0a72 0x162c5f9801f0046 0x8e28885210a3a) (w 0x16c53b80ad08f5 0x2004011835d076a 0xca400087cf094a 0x120422684b704ba)) (q (w 0x133c29c850d01e6 0x31da011c7f3012e 0xecc1b5814b081a 0x8c402864f0ae6) (w 0x97411880970ea6 0x8e00087cf094a 0x286c63c82b10765 0x12940f4802306e2))) (q (q (w 0x8e3ee80010f9e 0x61c5e0885f0381 0x52e0ad86fa812f 0x7a602d806d0216) (w 0x13dc51d88f90fe5 0x2b43388bf30836 0x524083810b003a 0x12042428445089a)) (q (w 0x1ef440084d7096e 0x11c4079800b0f9e 0x9760358ada8463 0x130c3328c0711a1) (w 0x39c078805b0042 0xd74083810d08d2 0x111c3de880110aa 0x11f422f84a70aae)))) (q (q (q (w 0x39e00087e90016 0x1141fc84bf1479 0x2f8c27d881109f2 0x111c3de880108fe) (w 0x11606080010fd2 0x31543f283510215 0x13542688a57088e 0x39c06080b3008a)) (q (w 0x1fa422387bd1002 0x43f481490002 0x2ce0c481c8808b 0x19f2073c2fb11c9) (w 0xbfc08c40f18ca2 0xac61c683ba8233 0x2be217dc55b1469 0x6a415d42e985d2))) (q (q (w 0x7f41f985a88577 0xca64c58af483fb 0x3221a8c06b151d 0x237c32343f3949a) (w 0xe3c16c43f98b92 0x77446f88ca85b3 0x106e30e865c881b 0x3b4383801d17e5)) (q (w 0x107626b8149102a 0x19a2059c06b0165 0x12c0dc443f860a 0x7e61e981f8888f) (w 0x17a2226c86b13b1 0x11fe2cc863303de 0x3132240c84d0009 0x256400244a78616)))))) (q (q (q (q (q (w 0x12ae19987ba8953 0xbc3bb82c305d6 0x10f42b38172895f 0x12c621e8b7e82e7) (w 0x2cfc537850108fd 0x1b9406e85b5185a 0xb94002447f8c3a 0x1eea257c4af097b)) (q (w 0x25644ad800506ce 0x139c53743678586 0x15c404b44d589c2 0x33c0d186da89b7) (w 0x9fc14189b512b2 0x136c0cb829104aa 0x68e0c3808701e6 0x25642a5887514b9))) (q (q (w 0xea41d0847689b7 0x1ac2a986db1516 0x136c39481a50b72 0x14344de824b0b66) (w 0x54437d43a18aae 0x341402d806d0216 0x25645a843a98ad6 0x5d40df823710be)) (q (w 0xe843f4823103d2 0x11f407981a30046 0x98c4b841a3810e 0x21c3fd81a30f0a) (w 0x6ac0d284da8347 0x35419c871a83d3 0x356043854b015a 0x4f419f83a91461)))) (q (q (q (w 0xbfc023879f003a 0x2e742428c21096e 0x8c607985390f7a 0x170c323856b08b5) (w 0x8c4267860d062e 0x74c0eb8201046e 0x7a45ea878501aa 0x8c64b40d5810e)) (q (w 0x65c3fd847d1842 0x8e06a81a3010e 0x1e140d081a709b5 0x21c06a81a30046) (w 0x3560678a5c8047 0x520d1c0e51561 0x2bb20f4c48f0996 0x1cb2100c5130ac2))) (q (q (w 0x18743f7860f19ba 0xce626287ce8463 0x2321d0c6550a05 0x8541dc43a980e2) (w 0xc361868cbe842b 0x11217cc2f90009 0x1143e7445b8152 0x116c3ed40458fba)) (q (w 0x12de27481f888ef 0x276a265c1690089 0x2a43e644db85da 0xd40e744f7810e) (w 0x140458c87e68a03 0x1f6c075831f1486 0x28443e6450189ee 0x1404282c0ad0186))))) (q (q (q (q (w 0x21e2280c4f70fb6 0x142631184e9114e 0x2c6a280c5011009 0x201403c87db0a0a) (w 0x1f6a282c50104e2 0x1834138807900ea 0x140428287e7100a 0xacc10482d080eb)) (q (w 0x334203cc291051e 0x95c41582910412 0x183c27487248523 0x1fc439a88388567) (w 0x13dc40242d18ff2 0x249423d44f78fb6 0xe341d9436b86d6 0xf7c077809c871b))) (q (q (w 0x43422584490042 0x273448c810709fa 0x55426280bd1226 0x11261fd84fc813b) (w 0x201224bca7d092d 0x2012280c7511936 0x1cc4402450585ca 0x4f40758107015a)) (q (w 0x1d442808075000a 0x15c4647809680eb 0x347204bc751064e 0xcee17189590676) (w 0x21d43ed800b0f99 0x48c160451d824a 0x81c0b585f710ba 0x341445483370492)))) (q (q (q (w 0x98c28e8c17038e 0x19c0b541238676 0x2012033c185101e 0x185c07e880d1a2a) (w 0x21d43e6800b0fb6 0x48c0d38067014a 0x19e11987350676 0x6f4143809b133d)) (q (w 0x2012091c5570a3a 0x1e0c0028185146e 0x1c8c27b41bd80ea 0x292103c00504c6) (w 0x1d43c18207037a 0x6f42828122837b 0x1e0c002809700ce 0xb42033c75100ea))) (q (q (w 0x1304211843b07fa 0xdfc27c8be309f6 0x296450e8499099e 0x1e0c30b87b90ffa) (w 0x23ac22884a100ea 0x47c05d816b010a 0x29204bc7e7027a 0x44c3954123965a)) (q (w 0x334055895310c6 0x29cc04b87190246 0x1d43c184a108a2 0x3f418a829e812f) (w 0x1272055c61704d6 0xe4402c829b0102 0x185c05289c3034e 0x28bc4f183c680b3))))))) (q (q (q (q (q (q (w 0x3a4288835f0cda 0x41c3f882fb01c6 0x7fc2ab85710b12 0x1fe403b818104ba) (w 0x9a40d4885f03ba 0x6c18a829f0536 0x1ff45d9895b00b2 0x305c06186170f72)) (q (w 0x1660b0813d0156 0x4f402c80e11039 0x3a400f867080b3 0x239c5d189f7021a) (w 0x1c640b584c5010a 0x25c3e680c300b2 0x19c3a8813d0f72 0x13dc3f380750f06))) (q (q (w 0x2b8c00540598a02 0x3fc07e80a480cf 0x206017880480ef 0x1e0a042c56b0575) (w 0x16603a80590102 0x2cc1a8825d0b51 0xbc1258573160e 0x199a03ac43d0cb6)) (q (w 0x185c52d829b01ce 0xe3c54840818626 0x180c19440978ace 0xc5427289550c86) (w 0x1d432d80ab8c2e 0x25e21e84a3012e 0x1d0a073c2470b39 0x321a089c7450002)))) (q (q (q (w 0x342b9806b010a 0x10f4089836f0792 0x37c1cd4085812e 0xf2404284a5181a) (w 0x21604b800d087a 0xe6c014856713e1 0x3421e8c0d08f6 0x2dda06fc373094a)) (q (w 0xcdc58241238716 0x1f7407683ae837b 0xdc05680d7000a 0xeac0fe85a903ee) (w 0x6f42f585e91302 0x10242858167129e 0x3421e865b1592 0x48c03a802f1656))) (q (q (w 0xde252837301be 0x26408581450dc5 0xbc3ee805b01da 0xdcc01b8b35076a) (w 0xde21e84a51656 0x286412e80b30b51 0x196c017824b0ae6 0x25c04280370226)) (q (w 0x4385403780b2 0xbc02240758e1a 0x29bc0008b38810b 0xd542588b3c812f) (w 0x2d1c00a801702e6 0x129432d831506a6 0xbc3ee4085810a 0xdc04280588133))))) (q (q (q (q (w 0x10bc1ab83b2810b 0xeca059c0ff01fa 0x1cac00a801706aa 0x128c1d280b30e12) (w 0x1c2439540df8c2e 0x185c25180fd12a6 0x123c24d80148247 0x59e30b84a301fe)) (q (w 0x10f406f81230add 0xdc02c808502ce 0x39c0598080810b 0x196c017857304be) (w 0x2aa059c4a3087a 0x204123859d0ace 0x2cc32d802f11ae 0x2ae07e83ca8103))) (q (q (w 0x218a040c08101fe 0x18e408140b3894a 0x2bf4059809b16aa 0x762081c02f008a) (w 0x44c32d857301ce 0x115424641138206 0x2bf4059899f01b2 0x21404081030226)) (q (w 0x1201bc059006e 0xb94226408194fe 0x1d4a042c6570d32 0x8e3ee80450046) (w 0xd0443b89a31605 0x101c03480aa8207 0x15b40fe85a9011a 0x5ac22085eb0bd2)))) (q (q (q (w 0x19444268a23133e 0xb5454182e105c6 0x256410d8219035a 0x25c2055c26312e2) (w 0xc5432886390206 0x98c01b80590156 0x1640028085000a 0x40e220816a8157)) (q (w 0xf12089c72b0939 0x15243e8416797c6 0x6f611e8340835b 0x205a0fec3e90d65) (w 0xf5400b4207858a 0x8ce477840c8433 0xba211ec26b10fd 0x13442414247862a))) (q (q (w 0x154c35483ba84bb 0x3c1f5425f8772 0xaee4e78004853f 0x11d2168c45f0995) (w 0x25e44ca42d588a6 0xa06140800485cb 0xd0a174cd351521 0xca621884251736)) (q (w 0x14e024805304bd 0xbf204ac0150129 0x5c04a425f8b1a 0x1e2c054878c812b) (w 0xcee00a834285fb 0xd0e0aa84c5092d 0x2521a8c0eb1745 0x9b410c4353957a)))))) (q (q (q (q (q (w 0x42607581088433 0x140a136c1971715 0xdbe5ba863d080a 0x175c2ed83e11881) (w 0xef422a83288717 0xca61b88a1b1602 0xac604a8b9b0561 0x1cf21d5c301087d)) (q (w 0x183c0fc43af828e 0x187c019847483f3 0x1d1c017873c8777 0x121e2c149028e) (w 0x2b9431942e385c6 0x102445b43d5898a 0xfa630784eb1036 0x1ec274837716bd))) (q (q (w 0x20bc10587af08e6 0x183c22883e90c5e 0x193430e80870e8a 0x281c41543778ea6) (w 0x282446a82ff088a 0x50c3078919099e 0x1d143a98843000a 0xfa61bb87430a4a)) (q (w 0x47c1f5cc3f11f9 0x9443a243fd8286 0xff43a184a107fa 0x2bc41a243e987d2) (w 0x175c2ea8225083e 0xff657b8752868b 0x24da1f4c3e90dfe 0xf1c360866d074e)))) (q (q (q (w 0x1ec317440589b2 0xd12203c61d0c9a 0x16242cf82eb15a6 0x1d0c26283d50dfe) (w 0x19342748b3d162e 0x16ac20382b70ea2 0x184410e897515aa 0xade39d8753062a)) (q (w 0x25d426783c509f1 0xade15b873b0ea6 0xada19ec33d0009 0x23ac05a42b787d2) (w 0x4fc47e873b062a 0xff437f85cb0ca6 0x1d1415b874709ca 0x1d1c1fe8001187e))) (q (q (w 0xddc3a140b5856e 0x2d43a184a5016a 0x1d1205ac2b70e8e 0x2f3c3a180010236) (w 0xfac39d411b887a 0x46c0b2813d006e 0x1d1c32980b50ea2 0x13945934345856e)) (q (w 0x7dc4bb800486ef 0xcd42f4882d11fa 0x16ec17f8311066e 0x4f421e8653168e) (w 0x13841b58b3c866b 0xddc3a28335150a 0x3ac1a28743094a 0xdc39d811b027a))))) (q (q (q (q (w 0x1d1c32980b50ea2 0x1a5425940b5856e 0x1bfc61f89cd098a 0x116c128411b8e9a) (w 0x186215bc74504a3 0x116436343358ace 0x241a19bc0770226 0x30c2f885ef0a32)) (q (w 0xdae06184b2868b 0xdde4ee841f0da1 0x2cf2187c567061d 0x11442508a0110a6) (w 0xe821e2c4a1157a 0x13940168b3d086e 0x16f45a4863e8743 0x99e133800487ab))) (q (q (w 0x81447b8d2504ed 0x1f221f4c32b0662 0x23da1f5c801010e 0x121fec1530176) (w 0x5fc002418b8316 0x9fe13f800482ff 0x12141c2830009 0xb840024407901a)) (q (w 0xa16142800485c3 0x362143c2870009 0x34400240d984e2 0x33e067800481a3) (w 0x1206bc0d70009 0x98c0024185830a 0x996132800484c7 0x120c3c1870009)))) (q (q (q (w 0x63c002418d831a 0x6461388190831f 0x120cac2710329 0xbc4002427d84fa) (w 0xbbe177800485e3 0x12217c8ed0009 0xb7400242db85b6 0x10c64d0800485bb)) (q (w 0x1221fc97b0009 0x20d4002444d94b6 0x123e42180048907 0x12258ca310009) (w 0x220c00244c1953e 0x13de47a800489a3 0x23ea280c9870009 0x2a34002450584e2))) (q (q (w 0x147646080048a33 0x300a292ca8b0009 0x9c4654453d84e2 0x151e4d480048a83) (w 0x238a2a4c95d0009 0x9c41b0455584e2 0xc9e193800486c3 0x122b0c8710009)) (q (w 0x32cc002456790e6 0x15d667e80048adf 0x34a217bc27105ed 0x1324002457784e2) (w 0x152e2a580048993 0x2d52167c271059d 0x1c5c002457f84e2 0x162e36180048b03)))))))) (q (q (q (q (q (q (q (w 0x122c6c6610009 0xaf400243ef87de 0xae615c8004857b 0x120fac27103e9) (w 0x6400240cb8196 0x27e04f80048033 0x12011c0230009 0x21400240d581aa)) (q (w 0x161008004810b 0x8061b288a11389 0x9c6010801f1201 0xd3a1b2c2571699) (w 0xa8a1a7c13f017a 0xd3c03a42a38a26 0x196425e89fc869f 0xbac1b280748b47))) (q (q (w 0x1f042d185830586 0xd3a1b2c02f09e6 0x1f04017836502ca 0x275413d4365808a) (w 0x2f409c4583818e 0x22bc10d854a8273 0x2e8c02d80ad119a 0x92c32d810b020e)) (q (w 0x4f40b2870d01d6 0x26604c87770fb6 0x2641a484af0fb9 0x1d143ed824b0cb6) (w 0x191c20d86428133 0x22fc2a943498c1a 0x170444985ff0c0a 0xe561ca84eb0842)))) (q (q (q (w 0x1fbc42b82f705b9 0xac41da837d0a52 0x139415a800d17ae 0x102421283c9072e) (w 0x183c251891d039e 0x1244129821f0c96 0x1894132860a839f 0x5ee212817a843f)) (q (w 0x7e2129c98b0b91 0x142c585817b08ba 0x128450041f989ca 0x17041a4426588a2) (w 0xad6228848c8563 0x2e3413042f78246 0xbdc251845114e6 0x1254019801684c3))) (q (q (w 0x2c542bf80d90936 0xad422884a30bee 0x1c2439584988067 0x183c25181e90202) (w 0xad4130845103d3 0x137c019872485ef 0x160404d849b002e 0xbdc15a84a30026)) (q (w 0xcc06681e88067 0x11d415a826108a2 0x1e62019c4510946 0x79405141e980b2) (w 0x188c274863c8147 0x13d409041e58c1e 0x91e32682468243 0xdb42ca856d0a5d))))) (q (q (q (q (w 0x92c3288a3884c3 0x15c40c38536856b 0x6f632881bc85ef 0x19dc45e83ab17d9) (w 0x269c3ee43ab818e 0x24a40f785e48837 0x11d62b087dc884b 0x1c441a0817f0621)) (q (w 0x126612586510952 0x21845e480b103f9 0x14442ad89070a3e 0x54403741fd84ae) (w 0x2acc200808b0112 0x1aec11a85e1077e 0x1994336869f0cf6 0x1bcc36f80930cd6))) (q (q (w 0x16c035806d00ca 0x5d40bb81790386 0x66c2b9849903fa 0x1c7c41c81970332) (w 0x1ddc3d0855b0a22 0x16f42d5878d0496 0x1be3ed85b50faa 0x1f6c1b385870fb9)) (q (w 0x16f403787d30eee 0x1f6a037c7db0f1a 0x10545d7408988ea 0x15cc05385eb0de6) (w 0x95c5ae8643099e 0x1bc04c87d10112 0x1f6c3c686510496 0x2eaa037c7450eee)))) (q (q (q (w 0xad420d85bd1356 0x1bc18a86110e8a 0x1be3ed878d0ca2 0x362044c8610f09) (w 0x11ec3028455096a 0x22e2b6837108e6 0x9840328b7d0029 0x1814229850506b2)) (q (w 0xdc423985850c52 0x4aa045c08b0ada 0xcec2828359084e 0x2662b6837108aa) (w 0x29e00a84270719 0x22c2c5835908e5 0x10cc02640d986e2 0x1814241404d814e))) (q (q (w 0x13406c40a78aea 0x15b404580a706e2 0x1342298afe809b 0x1342508378809b) (w 0x21c0ad86f28117 0x16fc29740a78296 0xdc42c98c5905ee 0x135c3ee40d98ada)) (q (w 0x22c20a84fb01b2 0x1342508441014e 0x1154229833a814f 0x4ae0d687e881b3) (w 0x13425284a1014e 0x1294250812a814f 0x124152414b809a 0x15a025c3b70096)))))) (q (q (q (q (q (w 0x99c305405580aa 0x165c0c6853680af 0x6362fc8a7082a3 0x1342508afb0fb9) (w 0x41c0568bde8333 0x6641b880f90292 0x114c04c414b8296 0x5d406288608133)) (q (w 0x15b445881870132 0x52c130808b0f4e 0x31631b8af48117 0x12843bb80870f09) (w 0x632045c04d0116 0x17b20a5cac90b76 0x181c0f685e7018a 0x10b42cb852f0a6e))) (q (q (w 0x15b41b881d31932 0x3160458611014e 0xeda025c0550095 0x684032822300a2) (w 0x7740c885bd0472 0x12c30382691162 0x1844053856d06e2 0x14604580c51132)) (q (w 0x226430884890321 0x144295808b018a 0xe6a02ac04d0942 0x194454d414b8296) (w 0x1545ee88b08323 0x12842b680510a56 0x22c0628899009a 0x22c40a583b680a3)))) (q (q (q (w 0x14400680310052 0x134250856d06e2 0x22c0628899014e 0xa428982328053) (w 0x11bc045856d018a 0x10246044029809a 0x3401583b71592 0x36404c8597165e)) (q (w 0x14bc13085fb0c02 0xa45ef88f91162 0x134250856d06e2 0x1d4a014c08b014e) (w 0x2f7c28e852f0b26 0x22c01483710ada 0x184444c804a809b 0x15b40a880a701aa))) (q (q (w 0x22c014826306e2 0x9f46984051809a 0xdc42c98c590a5e 0x14402680290ada) (w 0x13603b844c8053 0x2edc28c80cf0149 0x2f6420e40518052 0x22e25281d080ab)) (q (w 0xe4439584e90775 0x12843a98853078a 0x266128874508a2 0x140a046c2250119) (w 0x2d439e40a782f6 0x36657d8752818b 0x2b417880390031 0x41c00e881d00c2))))) (q (q (q (q (w 0x2643a180e10216 0x6639e815d0ea2 0x52e2d088990479 0x1cec60c8be70add) (w 0x1cf439f874d0296 0x63c15e414b816a 0x6661d3881d02a3 0x6c1ba807100d2)) (q (w 0x57404c87430e7e 0x52c36341d18e7a 0x44c222846a8297 0x2cf403084eb0042) (w 0xe445ca84b9021a 0x2643a1873f0072 0xfa20e9c6790c1e 0x7b616182f10186))) (q (q (w 0x7b424f81d10295 0x34b433c801903a6 0x105c3a989dd0d82 0x13e427d86e7097e) (w 0x1d140ae88e11416 0x1bfc06c875100ce 0x1d0c39f874d1586 0x2d439e85390132)) (q (w 0x183c272820a80cf 0x2640b481d18c96 0x19e03387470ea6 0x77422b8115113d) (w 0x2cec31a85a1167a 0x32b428988c3093e 0xb5c524821b05be 0x19c3a58563056e)))) (q (q (q (w 0x1d0c3a38ac30dfe 0x5a605a873d0132 0x1b1c0da836d0245 0x5ec17482e50766) (w 0x144c22e84a300be 0x17e1c786130ac6 0xadc02f81690ea5 0x182a02fc0670e96)) (q (w 0x127434182970c46 0x184c28984cf08ae 0x19e1c782d70ac6 0x144c46184211679) (w 0x1d4c02f80670ac6 0xd740ba890080cf 0x48e061852f0a62 0x13bc4d982ff0691))) (q (q (w 0x6d62b786fe82d3 0xcaa111c0ad0501 0xfb439541b7836e 0x14cc01583b9077a) (w 0x8d61ba84570c0a 0x57c4238999065d 0x5ec37384ed0e8e 0x57e3a884151542)) (q (w 0x1d4c2cf81f50571 0xdd430283890e56 0x115c11a856d02be 0x183c05a873d0c02) (w 0x17c26780670e96 0x1a429686e683eb 0x12541da80e100b6 0x8d42b6815f03ea))))))) (q (q (q (q (q (q (w 0x183c02f84cf06ea 0x115c30080b50e7a 0x19c20afc0670e96 0x131c085801d045a) (w 0xc1c1d789f7065e 0x2a5c24a873b01c2 0x57c1ac80390722 0x1d0c39f874d08b2)) (q (w 0x1cf402f84cf0132 0x6d43a9415f816a 0x2fe439d8ccf0272 0x38439e80990e86) (w 0xa1c1788752836b 0x1bfc05680c3031e 0x2d41d78139020e 0x1b1c07080990e86))) (q (q (w 0x2d2c05a8831036a 0x183c02f84cf02be 0x46c262844882bf 0x46e04c87430dfe) (w 0x1c426c81990d81 0x2b8c5dd86e700d2 0x1d4c57d861d0ea2 0x1d3427e84bf0986)) (q (w 0x2643a1811b0e7e 0x2d439e815d00ce 0x17c0af84a30e8e 0x5420c7c3750036) (w 0x1b9c1b5806900e2 0x1d0c3a68c1d1416 0x1d4a0a8c3750132 0x133c0a8875103e6)))) (q (q (q (w 0xdd405a873d02ba 0x46c0c784f107f6 0x1d1c05a873d02ba 0x54602f815f0946) (w 0x36620c80d90ea1 0x167c00c81d30295 0x1d4457186311776 0x19e457d861d03da)) (q (w 0x13f426188810ea6 0x1d0c08d873f0e9a 0x1cf40ae80670132 0x17c0a884d3016a) (w 0x660af84a30e8e 0xfc211855d0a89 0x42c2f7804100ba 0x2e5435783a708ce))) (q (q (w 0xf1c36084b30182 0x6427880d900bb 0x145c39f874d09a6 0x128c3a3815d00be) (w 0x2643a180b50e7a 0x66033874b02be 0x57c25184d90e8d 0x264265801900be)) (q (w 0x11b41ef84b28033 0x22341ea82de80bf 0x2cf4033c4330b32 0x52e2c885e081b3) (w 0xb4324861d01b1 0x1a940ee40d98c1e 0x79444f81150b7a 0x192406c845709d2))))) (q (q (q (q (w 0x192c3a940d98ea6 0x45627284a30a06 0x4540bd81170ea5 0x54606c81158946) (w 0x1e5c10782a91891 0x2dac19885db0bb2 0x16320afc15d09f6 0x4041c7881d0a2a)) (q (w 0xacc41b8abd01c2 0x2a8421a8cd708ae 0x18740af84ed0852 0x2b4c27e84bf0ea6) (w 0x1d4400c87490e7e 0x1cf40ae860f01b2 0x1d0c0a88747016a 0x10e20c7c4150132))) (q (q (w 0x42c4368a3d0076 0x38426c801d020e 0x115c44f84b9021e 0x13b411784fb1542) (w 0x130c3a9815f0452 0x63c27e83a3097e 0x1d2439f874d15a6 0x57406c87510032)) (q (w 0x5443a380b50e7a 0x222420a80990e86 0x2d439e815d082a 0x2c22087c1510e8e) (w 0x1aec0ba85e10b9a 0xdac0568b95050e 0x1cfc3a684fd0966 0x1d0c28884bb1416)))) (q (q (q (w 0x57400c87490132 0x2854169415f8e7a 0xa2c3508445036e 0x3845d4871d0226) (w 0x1ad40838bad070a 0x1a8c35e8691172a 0x12ec0af84bf1102 0x1cfc3a68511154a)) (q (w 0x282c23e80190e92 0x1cf40ae80990e86 0x44e1fb83d30792 0x774143818b066d) (w 0xf6415380cb063a 0x8a44f183c710da 0x2dac373807f00fa 0x5a420981b70656))) (q (q (w 0x1d2c15885c105fe 0x47c39f874d0226 0x2b4c505810f0c1e 0x1d4404c87430032) (w 0x5443a3815d01b2 0xf4c1e480b50e7a 0xdaa03ec38907ee 0x1f417881ed097e)) (q (w 0x282c39f874d07ee 0x3643a880990e86 0x1cf40a8874702ba 0x23dc1cf407d816a) (w 0x19dc2c180c3103a 0x1fe0ae82c305e2 0x12fc1bb840509f5 0x25cc0868497007a)))))) (q (q (q (q (q (w 0x1d340618345103a 0x282c00c87490e7e 0x44e0ae80990e86 0x13ec2ea84030d45) (w 0x12fc03083770ce6 0x43424b803d1826 0x242a0afca0b020e 0xf3408e81d703aa)) (q (w 0x1694007800d00d2 0xa1c09681f70326 0x16245e3815f015a 0x1fc5dd86310dce) (w 0x1cfc3a6861d00fa 0x2643a1815d0e92 0x43c00c8ad30226 0x2d439e81510e8e))) (q (q (w 0xa1a007c0d90ea2 0x57c056846514c2 0x2eec27c86310b12 0x187403f800f099e) (w 0x57456981130ea6 0x2d439e81510e8e 0x643a4873f0e9a 0x3643a880990e86)) (q (w 0x1a60638200801f 0xb4203ec1eb02e1 0x3e04c8743001e 0x128c3a983970741) (w 0x2b0a03fc2510e8a 0x55c04c87430236 0x1d1c05ac00f0dfe 0x1d4a03fc0c500fe)))) (q (q (q (w 0x29a03fc07f0c92 0x1d1a053c64b022e 0x9443a280b5022a 0x1394053407f80fe) (w 0x2ad44b340a78946 0xd41cb873b167a 0x1d1c32c802f0946 0x1cf43a98c3f0686)) (q (w 0x1bfc128874500fe 0x1d0c00c8749001e 0x12aa007c74d0132 0x216457b848f0586) (w 0xb0c5fe87ba8033 0x21c42c848f15ee 0x3a00cc1d10032 0x14f43174035846e))) (q (q (w 0x3a03fc61d1a42 0x60c00740998a3a 0x316193800e816b 0x197a063c1a9001d) (w 0x11e206cc0e501de 0x3644968c15007e 0xfe59286810d12 0x1dd2087c3390e35)) (q (w 0xe3c09741139256 0xfe12b803e822b 0x46e00c802f0eed 0x3a08ec569001d) (w 0x614007412d8ae6 0x55e0e4800e82a3 0x3a0b4c17f001d 0x61c00741718356))))) (q (q (q (q (w 0x61630382808307 0x3a0c3c1bf001d 0x5a4188418b834a 0x64e26b87c2831f) (w 0x2a0ccc549001d 0x71400741a58aba 0x10842ff87a88353 0x34414241ab89d6)) (q (w 0xdfc0cb8c2681a3 0x6d6079854d0a9e 0x27e4149837f04d9 0x3cc0da818d05fe) (w 0x251a0dac60d0b6a 0x1caa0dbc63f10ce 0xe442288b170776 0x3940778670837f))) (q (q (w 0x5b20e2c107021a 0xf419583fd040a 0xb3408681070662 0x53c1fa416d8176) (w 0x98c391800e8393 0x69e0d3800e83a3 0x7620e9c169085d 0x10bc0bf814711d6)) (q (w 0x13241318281015a 0x864370417f801e 0x25f44618b3b1a0e 0x1cec30685130442) (w 0x7562ab880b1376 0x57c232807d05a5 0x1dd447084f91586 0x1de43bf8003162e)))) (q (q (q (w 0x16243c1877b0922 0x175a03ec59f1376 0x1f426786470b56 0xc242c4859f1376) (w 0xc84191861d0606 0x1f617f860f0f06 0x26ec39d8d0d03a9 0x16ac699415f9016)) (q (w 0x133c269864710da 0x13f420b841909f2 0x1ddc04384f283ab 0x13a4275809483af) (w 0x175c2d5864703b3 0x75c307861d00fa 0xc1c3c1832102be 0x2ae203ec58905fe))) (q (q (w 0xf640f5c86d13ba 0x9ba0f6c14f0596 0x130c25f81ed00fa 0xc24001832103aa) (w 0x183c30e877f0606 0x1de40af8783029e 0xc1c17f81d70922 0x8bc34e81ea80fb)) (q (w 0xc26184bf0662 0x1f43bf83030612 0x1de40a787830eea 0xc1c17f81d70922) (w 0xc0c4f1886c83d7 0x13f419584170832 0x7ce1178229029e 0x3a0fac64f1681))))))))) (q (q (q (q (q (q (q (q (w 0x21c36d41c38386 0x80431686de8403 0x1b140a484968403 0xd6c1aa88490d96) (w 0x80405286d30186 0x32941f4420f8db6 0x2c6c3a042218d7a 0x4bc1078740845b)) (q (w 0xf5c11d835706b2 0x80436d83d10796 0xd64097822c841f 0xf5c11d80c306ae) (w 0x1b4c36d83d10796 0x2a94110422d8402 0x138c36b815d145e 0x12fc007822d0dc2))) (q (q (w 0x14442ad820f0986 0x292c09787270e82 0x29442486cb0186 0xd541a5835b0d8a) (w 0xf5c11d835906ae 0x1b4c1e883cb0db6 0x116c1f5412f8402 0x5ee21e817a841f)) (q (w 0x174a110c4e509a9 0x116c031422d8ab2 0x8d630784b680c7 0x7e211bc4a512cd) (w 0xc5c0de41f98946 0x64618b8190837b 0x16c211ec61d0fed 0x192c23f42518af6)))) (q (q (q (w 0x486278812084c3 0x9c2133c6490849 0x144425d40c18182 0x9be131882884db) (w 0x3a11fc23f001d 0x90c00742418482 0x6060c0800e8487 0x3a124c249001d)) (q (w 0x1594007424b8496 0x9f62b8800e84e3 0x3a140c56b001d 0x8e4007424d849a) (w 0x1b6036800e8473 0x3a032c065001d 0x62400741a18342 0x1ae035800e8313))) (q (q (w 0x3a0e0c1c1001d 0x2f41a1400f838e 0x64455586d6838f 0x87c305808104aa) (w 0xd6c307861d0c92 0x8ec1ac812f014a 0xf2c10083d107ae 0x78c19540818db6)) (q (w 0x5fc36d4191865e 0x5fe09780810dc2 0x1b840bf80850dad 0x4bc36d80a50102) (w 0x2160c185328103 0x1542097c24b001d 0x15320bfc615018e 0xd6c05285b506ae))))) (q (q (q (q (w 0x8060d0895a83c7 0x1834052811d03c5 0x9340b18442814b 0x1c7c3f9407180e2) (w 0x31c1c986a682c7 0xa820f1c535137a 0x8e412181dd04d2 0x185c07f8065001e)) (q (w 0x87e0f18029008a 0x143406383931849 0x78e0d3821f03c6 0xac092c1250101) (w 0x11403581248057 0x1c406f421f8052 0x1fa412684410122 0xe1c0ae86fb0e36))) (q (q (w 0x1c609e861702b2 0xda2048c5f318b9 0x112c2cd846b07ce 0x1a04343865f0d62) (w 0x30401e809119a6 0x1ef4038810d020e 0x1c6061812f0f36 0x87c03881830351)) (q (w 0x145c01487cf008a 0x20422a823280e3 0x11448f8189016a 0x1c429a851305ae) (w 0x2041358c4680e3 0x16d45ef854e8123 0xc601883730c2a 0x179c1ce83a308e5)))) (q (q (q (w 0x24422a85b51716 0x14344de80310102 0x2460e0803180e2 0xa9405083250581) (w 0x18540ac889911be 0x1bec125879b044a 0x8e40ee8269049a 0x1ac0d440a18486)) (q (w 0xc404880a10db6 0xc6038850d137a 0x24602285b50669 0x242050c1c90219) (w 0x1c44de850d0062 0x1c609280448063 0x1ac44c81810351 0xe3c2a88607053a))) (q (q (w 0xc4a048c0450c2e 0x37e0d48b710302 0xcb2038c09100e1 0x125c26184bf145e) (w 0xcfa048c51102ba 0x4f41618249062a 0x51437d41258f36 0x22ac0b64125824a)) (q (w 0xc20b6c0bb059a 0x54c0b6403183c6 0x78e3de88010303 0x87e121823903b9) (w 0x121a119c0c712e1 0x1e1211cc47d059e 0x121c3fd423b83ae 0x34c06680808517)))))) (q (q (q (q (q (w 0x2cac2848abc819b 0x1fa441d878e81a7 0x154a149c2c3059a 0x24ba14bc39302e2) (w 0xac613885130312 0x2edc158857f10a1 0x11442ae8d090fc2 0xe3c10a42b58b96)) (q (w 0x10460d42158502 0x6c2a185450b5a 0x38403b8197020a 0x17c412d887f12e2) (w 0x8543f0827704aa 0x1eec3bc8315027e 0x1e9405d8293056a 0x4162e5847d0e1e))) (q (q (w 0x37a026c3150099 0xd40ca81dd04d2 0x31c00781a9047e 0x9340e440df8502) (w 0xa6c0d081dc827f 0x726414889904d2 0x4aa121c24302ad 0x94430425b88fa)) (q (w 0x289413a4025804e 0x9a6308840a804f 0x9d614e81ef0381 0xeda133c2670c65) (w 0x2fc2149c3bd0916 0x384456429b89d2 0x1c3c05d8ba304ee 0x86c42082c305d6)))) (q (q (q (w 0x183c18a816f1a42 0x1ea15ac1ad091e 0x92c1a0407b8c1e 0x13a410542b7862a) (w 0xa6c10542b98c1e 0x6b4307802d198a 0x13a4109429b8fd2 0xb43078a9d140a)) (q (w 0x1ee03d8840857b 0xace15983a30971 0xa4e096806b0525 0x33ba160c90d0f15) (w 0x12e404780490b2e 0x3443c801509d2 0x362ef85dd0026 0x4e09685b5052d))) (q (q (w 0x199a14bc1690381 0x23f41498785144e 0x23c2f683f10292 0x183c125859d0866) (w 0x319c48687848527 0x117c02284e90c46 0x251c2de8292859b 0x11406182cd18ee)) (q (w 0xa4e125896308be 0x328a166c0290a19 0x202168c11d0316 0x460088015002e) (w 0x1e2c00c802f0ee9 0x1c8446d81ba802b 0x10ac00840178b6a 0x47412580f1128e))))) (q (q (q (q (w 0x141a00cc5b501ba 0x1384008402f894a 0xbe11b802f09ce 0x190c1c7860304a5) (w 0x139418a81b112aa 0x6e40e041bb8c1e 0x23c07381f7001a 0x258c583817309ca)) (q (w 0x10f412585eb0b7a 0x9040ff400d825a 0x14c2039c0b500e6 0x55a047c5a1016a) (w 0xa0a073c1f103ee 0x19ac45a417382a2 0x18ac3c541b9873e 0x74e17781d283ef))) (q (q (w 0x18ba0ffc4ff0f15 0x2c3bb42378862 0x187411b42418eea 0x94e4bf83c6846f) (w 0xc18380eb0321 0xc1c2db41918512 0x574144800316da 0xb961ff883885a7)) (q (w 0x68a177ca9d0021 0x6443ba41a391ee 0x1fa4324829a85ef 0xa4662982908537) (w 0x23f20f1c1e30e35 0x51c0c84313828e 0x7440658098862f 0xc7640083168197)))) (q (q (q (w 0x149a192c7f5062d 0xc9e308861d01da 0x187410e82eb0e59 0xad2175c3150c9a) (w 0x1f3a15ac7e90c9a 0x116c0374015802a 0xae40338010865b 0x183c30e8649005a)) (q (w 0xae620b8ab880cf 0xc0c0f682530661 0xae435e88b50612 0x7b64f18b0f1416) (w 0x19ac33882270d35 0x43447b80e90182 0xcde103881d13ee 0x51c58781ed06c2))) (q (q (w 0xe9a19cc47d01f6 0x282c08686c10182 0x7dc0a489e30572 0x1e640fbc0c3161e) (w 0xce623e80fb0672 0xf41cf87b30ce1 0x41c47b89f70182 0x15045878147021a)) (q (w 0x3ec19c878f0fce 0x89c34b433988fa 0x27dc07483a70ce2 0xcda19fc0c10677) (w 0x2c3c23e80fb0186 0x291415e4337828e 0xce419b85cb0f36 0x81c587833e857b))))))) (q (q (q (q (q (q (w 0x43408380c311ee 0x28b219cc1470186 0x14440218a2f1102 0xa24001825719a6) (w 0xcfc60c87f8867f 0x1ff219fc8f70d2e 0x19b419f857915b2 0xf407289db0d02)) (q (w 0x43408381c501b2 0x57406182ed040e 0x1fd219fc2890006 0x31bc1e1857b0bc2) (w 0x89435d8345065e 0x55c336866b19a6 0x16c01e80e50d02 0x41c47b80d902ea))) (q (q (w 0x30c17688f3021a 0x11f419f812d02ba 0xcfe144800304ae 0x156c19787f518dd) (w 0x19ac0ab8cd3044a 0x3bc072805b0d02 0x23dc08680d902ea 0x30c17688f3103a)) (q (w 0x95c19f855702ba 0x5f2197c2890006 0x1a04440840305ca 0x3643368c1d11c2) (w 0xbb401e80e5038a 0xa24001810d020e 0x206447981e70186 0x71619782c081b3)))) (q (q (q (w 0xa2400184db020d 0xaf40e28c368583 0xaf644a8336838b 0x2c9a172c0a70f35) (w 0xaf4172832f8c9e 0x1820e2c1c509ca 0x9ec083801f01d2 0x1040134061821a)) (q (w 0x80c085817d15be 0x2c405f866b074e 0x19d4342868d00c2 0x8141818c5b0d36) (w 0x19dc62185fd045e 0x1e743e387cd0aba 0x2e5a013c7c902ba 0x7c1c2804187b6))) (q (q (w 0x316c1cf868d0d6e 0x1a34020406181d2 0x1ae434b801f070a 0x26cc45a82290ce2) (w 0x38c074806116d6 0xb14165810d020e 0x1062ae815d0572 0x4ec09a84d30221)) (q (w 0x19ac074810b0076 0x4da030c8b50cfe 0xe2c2788111895a 0x9b401d82bf0bb6) (w 0x75433286d50216 0xc2462d83ad073e 0x5742ae82ff0642 0x10405880bf00c2))))) (q (q (q (q (w 0x187401382cb058a 0x5b43e6860f08fa 0x1f240ae879d0f8e 0x7143c587c30f9e) (w 0xc041178c4c804f 0x95c33b8c430f76 0x1060ae82ed1832 0x2ac434b80b10581)) (q (w 0xbb402082cb058a 0x57401382571832 0x1e2c3ce87c90f9a 0x9e0e287c30f8e) (w 0x1063e780670e15 0x102030c2e70cc9 0x1e743e4815d02da 0x7143e180270f16))) (q (q (w 0x71405387ce804f 0x10f40fa4041804e 0x9e01384a30082 0xeaa020c14f03d9) (w 0x2dc5878c6f0522 0x102033c6770602 0x1f6c00580b78fae 0xa2a09ac00b0fa2)) (q (w 0x4d409bc4770aba 0x1ae436c814a826b 0x2a945178ca507b2 0x2a9407b413b8a22) (w 0xf457d87d30276 0x30c40e810d008a 0x1f443ea87d702ba 0x4d42e58b0f0016)))) (q (q (q (w 0x11468b858681ef 0x4ee3e9870d0eee 0x22f40f087d700cd 0xcc422d813b0f76) (w 0x19e0a7874f0b06 0x116c02285870fa5 0xa2c2ad80670586 0x9c09a80f70256)) (q (w 0x43eb833880cf 0x112033c02700ce 0x9c03380f785fa 0x1ce2d0807280cf) (w 0x2bbc46c83e100a9 0x1f043e487c7026b 0x9c033878b0f86 0xcac55b8c5a8277))) (q (q (w 0x19ac1138ca50297 0x7405886710cca 0x51c0768c0117c2 0x1e743e483270706) (w 0xc5c3ba414f8c96 0x1f3c3e4814f02db 0x19c3c587c10f8e 0x1f3a013c13b004e)) (q (w 0x156c3e287cd15f6 0x19c3e380270aba 0xcc40f581f2804f 0x19e00185cb0656) (w 0x85c10d81d9142d 0x70c696807303ba 0x1b430e827d0306 0x9b41c28b968277)))))) (q (q (q (q (q (w 0x4ec3bd814f8a22 0x94c16382a70e06 0x1f45b582250452 0x1a3c35b80670586) (w 0xae437586bd0d82 0x1de45dd8a0b13c6 0x172c00580fb0006 0xb72033c1470c3a)) (q (w 0x1dc14e833d0342 0x98c0e988291132 0x171449e407d8c1e 0x1c0c089894b1586) (w 0x4ee0ae800b01f6 0x172c013807d00cd 0x43c02e84fc80cf 0x1adc0a787f30196))) (q (q (w 0xae435e86c10d1e 0x1e140ae8a0b13c6 0x9c03387e90f7a 0x19e2e5800b01f6) (w 0x19c3be807d0ff5 0x1e0a033c5cb004e 0x6ca0e2c80500fa 0x145400884e90a8e)) (q (w 0xb43248afb153a 0x289c41441b38c1e 0x75613184f70a02 0x232462d8aa90121) (w 0xcac19883030146 0x14445178aa513c6 0x163c23082fa8123 0x125c23182ba83d7)))) (q (q (q (w 0xabc5b585f503d6 0xb0c0cf82ab0552 0x14445528a2f0122 0x1ef408f81d50fe6) (w 0x172048c14713c6 0x13f426c81330242 0x2f40e38ac30272 0x278c048871b021e)) (q (w 0x1fa43de8785028e 0x3ec01381c50366 0x90a02ec0670016 0x16c070826f02d2) (w 0x1fea048c10d020e 0x9c02e87f90366 0x1f43cd405d80ce 0x6cc3cd40678b96))) (q (q (w 0x1dbc03380bd8f32 0xc4a02ec02700ba 0x17840cd86bb172a 0xf0c2bd857d0a86) (w 0xc5c14480030016 0x19e02e832500ba 0x2482090c7fd062d 0x1994142819b04aa)) (q (w 0x27dc00e80ad0d82 0x3ac58d89e30572 0xf3c50582890006 0xc3ca878f013a) (w 0x1e3c0a481830512 0x2c6c4f18cb08267 0x9b451782890006 0x1e543c78a0b0337))))) (q (q (q (q (w 0x4ce09987910a22 0x4ca0cfc35f16b5 0x1e3c3c9879b0292 0x9c02e8067017a) (w 0x41c16e822280bb 0x20a414e80e10342 0x98c30881d31132 0x7fc0138147008a)) (q (w 0x1f5c18b406780ba 0x19c120800b017b 0x73a02ec05d03fe 0x17240c6406780fa) (w 0x139413e8575074a 0x98c307829d0342 0x4cc0f781568267 0x544035827d018a))) (q (q (w 0x6742d681628267 0x198c35d868b029e 0x1fcc1368aa50cda 0x2044fb801b0266) (w 0x1ef40e8814717f2 0x139400587fb0f0a 0x19c18e85cb0946 0x1e6c013805d0b96)) (q (w 0x17401385cb00ce 0x9c0d980668267 0x58e272832e80cf 0x4cc033832f1009) (w 0xd3a099c05d09ca 0x192c30e823709a2 0x68416d418d8016 0x9f40c180c504ea)))) (q (q (q (w 0x39c2d3419d84c6 0x214298836d0762 0x1120e7c18304fa 0x1874268418d831a) (w 0x174099818c83ab 0xc94405405d804e 0x172c39a853b0196 0x1f429a41338aba)) (q (w 0x4cc127809d1016 0x15743f087f50f5a 0x4ce02e80270b96 0x1ff406581911015) (w 0x17a065c73502ba 0x2b0c27e805f87f6 0x32c1278903098a 0x14ec3f387fd02ba))) (q (q (w 0x1e140ae81908197 0x14320c6c7e91002 0x183c0d9818d033a 0x9c02e81330196) (w 0x1e1404e871a831b 0x64600187e91002 0x101a0f5c09d0e25 0x4e416180e10232)) (q (w 0x1fa4286871b018a 0x89402d81568233 0xb0c0568331021a 0x4e60c180c50132) (w 0x183c0c681190321 0x17409980cb0366 0x32c0d9879b004e 0x32e02e80270266)))))))) (q (q (q (q (q (q (w 0x19c02e81630a69 0x18440ce40cb8196 0x32c09b805c8233 0x2bec2ad87d28267) (w 0x4cc02280a9090e 0xb4a02ec0cb00ba 0x1743e6878b0f92 0x2a602e87c30eea)) (q (w 0x2a4065c07d0f9d 0x1f3a054c05d004e 0x19e02e80a900ce 0x9c03381b30f9d) (w 0x4643ba406780ba 0x162445d82848153 0x89419885d70586 0x29340cb853f0386))) (q (q (w 0x2b4064805b1772 0x60c411801d0216 0x2a42ae86f901e6 0x1f343ce827d028e) (w 0x1f2418b40a9823e 0x113c00487068233 0x3b4600801d0192 0x8b40a3800984da)) (q (w 0x9c08f80a90f8a 0x19c3e0879d0f16 0x1743e387cd0aba 0x32632582368153) (w 0x4ce14c81ef030d 0x4d209bc0c90f9d 0x131a0b1c78b0f92 0x1be43c081cb060a)))) (q (q (q (w 0x54e0a9855d01e6 0x1f0c0a981370ee9 0x1f34054870b02c6 0x1e743e4878b004e) (w 0x17403387c10f8e 0x58e35587c08153 0x5b63e4816d0f15 0x4e60a3812d0271)) (q (w 0x2400e838107e5 0x156c3ce811f01da 0x263e287c104da 0xcc419580a318b5) (w 0x2bc05c82f50cca 0x9b455280090e16 0x1f142ad85110122 0x4b40b681470272))) (q (q (w 0x1e743e380670152 0x9c02e878b0f92 0x2464267823c8013 0x1c0c3bc81430f0a) (w 0xd410d800e804f 0x187466e8d210c7e 0x2bdc3c2405d8c9a 0x22f4188891680cf)) (q (w 0x2460ab8175016a 0x201c11a8d230021 0x362051c64d0c3a 0x19c0a480590aba) (w 0x2a600480a31002 0x65c37a82490385 0x9f447e8921028a 0x21840ba800904ae))))) (q (q (q (q (w 0x2be05487790a82 0x1de4057805b0211 0x28c3fd80a90a82 0x193411840a38012) (w 0x5f40218bee8153 0x11a42cd80250bde 0x79c054810f08da 0x95c3dd88610586)) (q (w 0x2402c855d004e 0x28c2aa85170006 0x1fd40f5877c804b 0x960518003004a) (w 0x1eec16180a90fd1 0x28c2aa80250ef2 0x278c09340258012 0x9e0a4881d0572))) (q (q (w 0x1dec1a28069033e 0x28e001877f0ef2 0x1f8c18f80eb00f1 0x15043dd886100f3) (w 0x2be12b811f121a 0x1c3a05cc5551635 0x2bc05cc0b906a2 0x16401287350146)) (q (w 0x202c12040258012 0x366012890d015f 0x4263f081a50fa1 0x2402c802501b2) (w 0x18044758996804b 0x4f40b2855506de 0x183c27284a303f2 0x94329800106ca)))) (q (q (q (w 0x92465740258012 0x434060802681b3 0x11f407d81491416 0x16458780c30512) (w 0x2f740738122804f 0x434070805b0392 0x80400740e7820e 0x3e124806d01b2)) (q (w 0x39c00781450de9 0x9f418a80270a82 0x174036816a801f 0x9e13e8611048a) (w 0x43c0e6812501cd 0x3c2aa80270fd2 0x9413e8315063e 0x28bc605400f8012))) (q (q (w 0x3a4288849700d2 0x1fcc0a48b1913ee 0xbac144847d01f6 0x1cd458780c30c22) (w 0x1fa430882eb0ff6 0x2ca2013c61105d6 0x3484396898d0586 0x1844326861d043a)) (q (w 0x71c38d405d862a 0xad42aa805d0fe6 0x3ec004800f004e 0x3e012828908fa) (w 0x194c0d883890375 0x3e0128009001e 0x94061805d0089 0x1f52007c00f0012)))))) (q (q (q (q (q (w 0xd92012c55d08b6 0x12f405440278002 0x21e4500835281cf 0x15d40e7860906da) (w 0x10fc2b3827f010a 0x2160c1827d05c6 0x43e124806d02ad 0x3c07380850321)) (q (w 0x5240cd41238012 0x1e143f98511033e 0x362092c7fb1002 0x16206cc1690622) (w 0x1fa4092c009024a 0x240078123091e 0x274042824e8247 0x202c3f087f501ce))) (q (q (w 0xc091855d0e6a 0x216004800f00b2 0x98c0cc833d0099 0x183c004800f010a) (w 0x1fec41c87f2809b 0x5ec28140858b56 0x194c27284a3046a 0x8a026c009009a)) (q (w 0x27438682e31076 0x2bc012800b0fae 0x134084800f0006 0x312012c00900b2) (w 0x3c01286110332 0x96004804d004e 0x9c084848f0249 0x134012873500b2)))) (q (q (q (w 0x8a057c009001e 0x65c38f85ab02de 0x184418a8263053a 0x2c3ea87d3015e) (w 0x3c02680250e6a 0x1c45e400b8012 0x254161836d0b3e 0x193440380a9046a)) (q (w 0x1b40b08090800f 0x1f3a007c27d0492 0x2c3ba827d000e 0x53437840078012) (w 0x2c0048059001e 0x1c2c0798b20801f 0x1dd400387c1001e 0x41a003c00b0f86))) (q (q (w 0x182007c277103e 0x56c15c86c1074e 0x184417587ce804b 0x1f3a026c0090016) (w 0x1360268bfd00ba 0x54004800b000e 0x1e0058009063e 0x95c50784a71635)) (q (w 0x10c0fe817702f2 0x1e743e482571976 0x1f0c00387c50a22 0x1f1c00480590aba) (w 0x1343ba40078016 0x540058009000e 0x1e004800b063e 0x2c003848f0f9d))))) (q (q (q (w 0x2f8c02a40078012 0x1f240c9800b8292 0x13e2021c7c10f86 0x44c0aa84fd00be) (w 0x1dfc3bc80670e06 0x111c0e0404d8186 0x92c09681bd02ae 0x17e328807a80ab)) (q (w 0x1e4328812d0526 0x30c4308257023e 0x1c02680b91032 0x2418f832d0012) (w 0x3a026c0070b96 0xd1c161813d0186 0x92c0268315056e 0x3e00480070ca2))) (w 0x3c01380370019 0x2400386510b96 0x1b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,1491011),(2,1085494519158644788),(3,16108011732),(4,15436775616),(5,477438191860432983),(6,126458064969781),(8,14631420108),(9,16175128711),(10,123709285892160),(11,77380513806356338425209040),(12,1153054011261984961),(14,2147663877),(17,138552827977780),(18,2292174757820739140422199987544068),(19,1013427578131193941),(20,16175112405),(21,7932924201697455186054),(22,139104395911375),(23,140752589594784),(24,1135034661728469097),(25,15101255893),(26,12953460911),(31,30831298131830041766961156),(32,4169441595550878670901),(33,1008923978503086164),(34,16913187028),(37,609136624700673088398527185031),(39,13825794191),(40,1031442526463115316),(41,70126220915314025257164935),(42,8892366577557789130916),(43,9224480046622016954420),(44,16107708528),(46,76473413563714705333592084),(47,139104395911361),(49,85768819892252),(50,1122439),(52,55531041890309),(53,1122437),(54,1187977),(55,117655261069376),(56,76170886965419913675849862),(57,9335083928977405091985),(58,1013427578130890780),(59,1080982120351064196),(60,554655471812696380981916246044),(62,1139542661549973556),(63,5192923330552499410338150278725685),(64,9798992004),(66,9298235499919694430278),(67,16980287575),(68,1135007165212557332),(69,1013431976244519057),(70,7674498634683864121393),(71,1139538264443338925),(74,131956026753228),(75,8302016735550037934284),(76,125906363514932),(78,3911146639523953696797),(79,127008962437172),(80,1008885485730430984),(81,564568364475155631356263186485),(82,127003392000132),(83,139104328884439),(85,106115153920052),(89,123709353992340),(90,15369347237),(91,64681700750439767765164085),(94,117653516066871),(96,46732801024005),(98,125906699345972),(99,15503646887),(100,139103321907252),(101,8855405545860983586868),(102,117108525670534),(103,117107988783156),(104,6936777502618954014772),(105,986407080080089245),(106,1135024214086041652),(107,117107988668468),(108,7121289979902079148084),(109,132506655170765),(110,132506655138011),(111,8523422688884007436341),(120,8892375605649107067056),(122,215426956565512053559178346500),(123,117661972824128),(125,7181353014),(129,1085490669525672092),(130,37222765414830632515872016272435445813),(135,127556302176401),(136,3468406770652667887630),(138,127008694264018),(139,139103322202328),(140,116553870221367),(141,1139534415145738326),(142,16175145191),(144,131948912058423),(149,15034138720),(150,1974505),(151,1085495066498482312),(152,105007722922001),(153,7047507517102942773384),(154,477438191860375617),(155,1013426476672516148),(157,4300321493300398332930648154054710),(159,1085490667377401889),(160,125908376854675),(165,14610298723676620849169),(167,6612793470969416155978833913626656),(168,11074052148),(169,279806489213136858440326897693),(171,127555161325704),(175,1139542659334742070),(177,7896161280000642261047),(179,17614238570642527759756376763237924892),(180,11611185204),(184,15503515783),(185,97866468073524),(189,15101280465),(191,1044962122311188663),(192,477417848747499549),(193,15369281588),(194,124807187431476),(195,96768164659336),(196,15369281669),(197,15503581351),(199,106115691225140),(200,1135030263614767189),(202,1026915284114505781),(208,12282355879),(209,9683596925540302181300654338264924093753283739652),(211,12282290311),(212,127554490237064),(213,8892375605649576943809),(214,139103255052384),(215,8560329705974398378119),(218,8892375605650045722679),(219,5192915902912300627595436560490528),(220,153825243458008317686769212919120090152964),(223,9335052419175995318471),(224,127555161342116),(225,1044931881714614408),(226,1080982115585540148),(232,118209782014004),(233,139100503253044),(234,140754468184116),(235,139102583701558),(236,131956362371276),(237,47832446869511),(238,12483674284),(241,138548934615093),(242,140753462059223),(244,16107044928),(251,524944609265784334308493230133),(259,46733606740021),(261,140754468913374),(262,1139528366354497600),(263,876631),(264,1013427578131185728),(265,139104731668702),(266,8523368657785120546952),(268,9076816011044274528403),(271,16174760113),(272,123710025072726),(281,127006546518194),(282,1153053461439013079),(284,139095066730549),(285,14362787894),(287,12953460909),(291,139101174423725),(293,16174817457),(294,16174686353),(296,4095636594410358423596),(301,15033172055),(302,53332421566486),(303,4169432590548365320228),(304,76473450461724046647369814),(305,12282388532),(306,14430150863),(307,77380587615855579672445160),(308,102816619528358),(310,56631627087879),(312,15638257893),(314,74357498046830842310082724),(318,1908965),(319,103366039732276),(320,1908967),(321,97867541938228),(323,103365100077108),(325,15436791910),(326,463906499438460975),(330,1769950940997263366),(331,1044931882184392756),(333,16175071328),(335,12215050373),(337,127008962281605),(342,1139535514053419196),(344,127008962683013),(345,120410953359510),(348,62128917176352),(352,1787959292192882708),(358,1135039612685295721),(359,139103723774005),(360,1108018014988288175),(361,508965038519230519),(362,120411020501140),(363,127008962699430),(364,8560329699925473673366),(366,139100905914420),(367,139100905914525),(368,106115557072948),(369,106115556941876),(372,8560302679978654875781),(374,30240126795781),(375,1153060609002782926),(376,139100905775156),(379,7822239200664785264672),(380,1130509070056456244),(390,252559717614778690169397649412),(391,132506655137968),(392,12953575596),(395,7114072119),(398,16911966263),(404,8560320698225455177864),(409,963856087936049173),(410,1085498367583903910),(413,17613995112394178078220901603489161220),(422,1080989267780247616),(424,3691421725),(428,116008275722372),(433,1153058960069877823),(445,69218862224589580804358277),(446,1026937276964839556),(451,9076622334260735811613),(458,1044962121573064887),(467,218257487486980),(468,62870636581019528467644549),(480,1044962122311065735),(493,54429382639636),(494,1040449723704950919),(497,1153048511153365167),(498,1108018014384038060),(503,100615381483572),(508,609139043364086159286971252908),(518,8523413691030601842860),(519,131948576833584),(520,16040190086),(528,1044962122311327951),(535,103366375276596),(541,15369691349),(543,124807187562548),(557,712789),(558,127008694296791),(568,56630687752199),(571,131955757547605),(576,132504104468532),(582,123709354033357),(583,16980123700),(587,32040260898990309553471508),(591,16980476092),(596,106115557081140),(600,106115556081692),(606,139101174472756),(608,959364588843016244),(614,1044962120432017583),(622,5838905373),(650,15436906723),(652,118211795263540),(653,4169459613798752854093),(657,4161200181),(658,959376132037197876),(666,138554573111401),(672,1008859098793811989),(681,1071984270166769830),(699,7084410015748688412725),(718,9445818460806594298029),(722,1080994217999302828),(818,1787965337157812228),(821,1823994134176776196),(823,35737349513248),(824,2435051291319650533380),(827,53330676531260),(841,459414994439020564),(843,1783483730447679532),(845,1819512527466643500),(853,53332152950839),(856,3318085),(862,14942340130748496445506),(868,127008492937429),(870,391851654716334102),(871,131948576833616),(882,139104396042430),(917,119861197504711),(919,9298244508218461790415),(964,47833118335029),(975,30830043577577798159613956),(977,47833118335026),(989,32989040254996),(991,16980435137),(1036,46733271162933),(1043,51682885394454),(1045,34088551882774),(1046,47832917008437),(1055,2292174757820739162940198124306436),(1068,16980385980),(1072,30240126828564),(1084,118210855846020),(1092,122602056712224),(1095,972894631258988691),(1100,12819292332),(1107,1126021967331434643),(1112,1044961022799683748),(1118,32989040255012),(1121,1139538264443338957),(1122,9335160511064274591891),(1123,34088551882790),(1140,633901471333153050184327233708),(1141,10133700628),(1143,1044962122512392367),(1147,292763115857379348),(1148,125908377288852),(1150,3691249684),(1158,53332018651189),(1167,127008962683044),(1168,3691397158),(1174,30240126844950),(1184,9224480046622218576019),(1186,35737819324454),(1187,9445818464106941358256),(1193,972895730301067411),(1200,103908211351581),(1203,1153045214162165920),(1205,106115086336052),(1216,9445818464106740195504),(1217,1013428677844189334),(1245,1080989267109158966),(1247,1080989269122424916),(1253,132506655170726),(1275,5704515603),(1282,981897982156210240),(1285,508960089911697440),(1294,1108007568553975958),(1312,7181172788),(1314,17247895616),(1329,58830852235332),(1330,1139545961830031567),(1332,16980517052),(1338,454899300049502253),(1358,140754468872397),(1361,100617260679318),(1362,3837386693622905561120),(1368,17614360195764928077450771906454241284),(1378,100616454529047),(1395,1139548160047677613),(1403,16980123805),(1415,5704802357),(1417,16980476129),(1419,14430150861),(1421,6510010388),(1423,29139205857302),(1424,53329870954518),(1425,53330676203540),(1429,118761551274117),(1432,712771),(1433,1777731),(1437,127558852821199),(1439,1153058959735447774),(1441,1071984270166999255),(1445,9076798002144061571207),(1449,454899300049461268),(1452,1031443076219551892),(1456,959382182707110036),(1460,70125593703468927250366550),(1464,1040435979809603750),(1481,1139537714418737309),(1501,76473781971626089083576337),(1507,131957302001805),(1508,468430992873914404),(1516,745559),(1519,124808865546388),(1520,5839003656),(1536,5839003668),(1545,486445941138726917),(1550,62128917282833),(1554,132506654916774),(1569,53330676514864),(1571,1040432131183313062),(1573,855784546461073558),(1575,17614360195764928077464284904494039061),(1579,1459226208289464324),(1591,14905446628856175190060),(1618,14905446628856040955950),(1628,463924093772226582),(1634,16980517069),(1635,1153058959735447647),(1636,1112516666678870180),(1658,1139543212782575799),(1661,1139543212447031489),(1668,1080989269927731296),(1673,1071984270166843558),(1675,1139543209560957085),(1676,116011228913830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x24003805f0f9d 0x343e38043001a 0x34004831f002a 0xd040c78054801b) (w 0x172c05586510496 0x17ac4c08102801f 0x120425485bd11d2 0xb8417184bd0ca2)) (q (w 0x34096824b001e 0x1042003c009000e 0x13c2a785510732 0x3622d80b68013) (w 0x51c086833b020d 0x2940c482a2801f 0x440ee8457118a 0x144c14088c3011e))) (q (q (w 0xde16b818b02e2 0xfc0ae801f0219 0xc3c287e90112 0x144c59d80370186) (w 0xa0430685390a2e 0x1e0c02087788087 0x1b405040418efe 0x103c34b404d80b6)) (q (w 0x231c18283230582 0x6a40ab8197044a 0x21840f38175009a 0xa0410380411032) (w 0x1ff463740418186 0x19ac01f88c70abe 0x39407780c1032e 0x5d4083810d0352)))) (q (q (q (w 0x21840ae804d03ce 0x1044dd8d091032 0x14e400180430186 0xb64152403f8502) (w 0x30c47580418c1a 0x31c0bf8607028e 0xfe1c78281007e 0x1e543cc81f70f1d)) (q (w 0x11da01fc007007e 0x3dc01f812b001a 0x14c1ac400d807e 0x4544c182e908b2) (w 0xfe251845d071e 0x192c46182210415 0x43068513008a 0x10e0038281007e))) (q (q (w 0x43eb87a1001d 0x1f4c1038b5300d2 0xa0401f80c30086 0x8440068001000e) (w 0x1c140800d007e 0x251c09f81b6801b 0xb432481e50022 0x33d4133400f8c3a)) (q (w 0x10e2da860d0c92 0xb454e81e51409 0x16d42e5879b148a 0x25140078784809b) (w 0x31c0cb811d0c1a 0x1c00685b5066a 0x136003800d009a 0xbfc53482c30ced))))) (q (q (q (q (w 0x1143e8804f8dca 0x134006800708b6 0x42026c04d01ee 0x17fc00b8421086e) (w 0x37432784e5167e 0x18fc09886f280a7 0xc3c00b8225049a 0x193c2da860d087a)) (q (w 0x47402680530002 0x14c1088007001a 0x1c006811d009a 0x1efc0bf8784801b) (w 0x181c0bf404d8a26 0x26ec05140558466 0xe3c02a8059009a 0x2434003800d0502))) (q (q (w 0x95c1a88078809b 0x1de42a0881910c2 0xa041c78055009a 0x1032026c00d000e) (w 0xf8c68c8607048e 0x193418a80c70466 0x154486877680ab 0x1c22d80450fa2)) (q (w 0x42026c04d001a 0x16d432881e50356 0x251c67d804500bf 0x92c32885b5023a) (w 0x1360068007009a 0x9c01fc281007d 0x1c006804d004f 0x144c59d8036801b)))) (q (q (q (w 0x23201bc2810c1a 0x17542eb8009082a 0x16ac24f8589178e 0xa043068b431676) (w 0x2601b806d05e2 0x13ec4fb8c13107d 0x127424f84cf0b12 0x125c070803d097e)) (q (w 0x11f407d8107021a 0x1de43b7815d0006 0x1340568184809b 0xdc3bd80090c0a) (w 0x2eec09d86eb05e2 0x1de40af815d1416 0x183430e807d0ede 0x1c1c7800d038a))) (q (q (w 0x31c0e88070809b 0x1c140804d0f0a 0x794008404d801a 0xb60168649153a) (w 0x16d43c280c70669 0x1c02685b5005a 0x1863f682d2809b 0x4040b481710385)) (q (w 0xacc45385a503e2 0x10d404a849f09d2 0xbc430e82810852 0x5d4068406780da) (w 0xd74156852106fa 0x181c2878067076e 0x134144806d0012 0x1c01b838f0502)))))) (q (q (q (q (q (w 0x292004c00d05e2 0x132033c06500d6 0x1b41db4069862e 0x298c37b841506ba) (w 0x2eec03080690d9e 0xdc30e838f0502 0x182034c04d000e 0x1c01b80690abe)) (q (w 0x1860268121009a 0x3ac4fb801d0049 0x56c60e8a0b097e 0x27438280090dda) (w 0x1e543cc8791069a 0x134144800300c2 0x1e3a004c007006e 0x13400487e3062e))) (q (q (w 0x18618e879a8013 0x182004c04d0012 0x2402685b5005a 0x74c6234009800e) (w 0x75a026c263018e 0x1e343eb804d062e 0x34003845b008a 0x86405240098012)) (q (w 0xa8c1688b3b03ba 0x144c002818301b6 0x16009811d0c1a 0x1bea030c2630465) (w 0x2b4012828701b2 0x3ac47e89f7003a 0x2904258871b0292 0x12fc26284c3091e)))) (q (q (q (w 0x3640874025863e 0x123c0c886fb05c6 0xc4b58025183a 0x1c140800d00c2) (w 0x17a012c00900b2 0x19442da811d128e 0x1efc3f4405f8496 0x1c004805f004a)) (q (w 0x242478022804b 0xfc004c025001a 0x25843864025800e 0x3240eb81d510b2) (w 0x24000800d0c96 0x240128211008a 0x193c53282ee801b 0x24013800c804b))) (q (q (w 0xdc0034009800e 0xea2006c0090f9e 0x17542eb8415044a 0x20c24f806d0b12) (w 0xb7c378807701fe 0x16ac3858bbb0082 0x13342a983870c0e 0x1834063839502fe)) (q (w 0x1f3c30e87cd0f86 0xa043c5800d137e 0xbdc0048007071e 0x1e2c3e187c902ba) (w 0xb3c3e0400d8012 0x1140038009001a 0x1543e7400d801a 0xc32013c009000e))))) (q (q (q (q (w 0x248400e810b0162 0x52458d852301d6 0x1c29c803784ae 0x3401387750f3a) (w 0x1f3a006c0090f86 0x1c006811d0086 0x3c3e740278012 0x24306805f0f16)) (q (w 0x1c006811d0b6a 0x3c3d187c0801f 0x24013877504ae 0x1e2c67d87ce801f) (w 0x1c006811d001e 0x29c3e0400d8012 0x3400385390472 0x3e00487cf0012))) (q (q (w 0x76c02386cd0215 0x24b410480278f3e 0x1a4c07980bf0162 0x6dc04b403f905a) (w 0x8e439785ff028e 0x1dd406389cb0a9e 0x16d430685390f12 0x47402987c101ba)) (q (w 0x3c32780190f16 0x360048007001a 0x3e00680090195 0x2400781190ee9) (w 0x3c3df878a801f 0x243e78009000e 0x1aac247878a801f 0x1c006804d0eea)))) (q (q (q (w 0x243e087c30012 0x10600487cf001e 0x104004800d026d 0x21644b08074809b) (w 0x104006864b03aa 0x24007804d0eea 0x10400a80090f9e 0xb43e7400f8012)) (q (w 0x24003800f0b6a 0x226410f8296805b 0x98c0638b710632 0xb40b14041823a) (w 0x3400780410eea 0x13600487c3000e 0xa3c00b8cc7104d 0x25c07c8307086e))) (q (q (w 0x193c00280250e5e 0x474306804d01ba 0x1043ba802d0f82 0x24003800d001e) (w 0x1f0c44481b4800b 0x3c400c813d082a 0x1e2c12586510902 0xb43e0811d000a)) (q (w 0x3400780410eea 0x1e6a002c009000e 0x8842854007862e 0x192c08b896702f6) (w 0x1e1418a879a8013 0xa340d18b22801b 0x124a007c15d04ae 0x183c58b81d9037e))))))) (q (q (q (q (q (q (w 0x25200bc4a108a2 0x38c0dc4019962e 0x62012c8f7020e 0x5c132865d046a) (w 0x183c109402d800a 0x200400387848083 0x1eec162800e809b 0x1e12007c15d05da)) (q (w 0x14e0168041063a 0x8fc01a831107f1 0x1860c4837a806b 0x16c0ef8195030d) (w 0xbb40858ab116b2 0xa7c0a480930136 0x1425084510202 0x65c12b88010006))) (q (q (w 0x20ac185892d0412 0x5c3fd878501c2 0xd422884a11696 0x2874019802d04ca) (w 0x5c3f480050c1e 0x1c6a01ac0050066 0x38400b80699642 0xb402c806b020a)) (q (w 0xd403b8b2b0066 0x14250860f143a 0x188c28a8056802f 0x146400c805110f2) (w 0x9945a58493002e 0x14228860f0942 0x1e6a00bc0050d92 0x6600b804100a6)))) (q (q (q (w 0x34c43c888f0e55 0x792016c4a11656 0x124c395837f010a 0x4b425080290b3a) (w 0x64125865107ca 0x5c02084510c1e 0x1040264019800a 0x6600c801700be)) (q (w 0x6400b80410599 0x6600286c9000a 0x38401680690fd1 0x183c2508a1d0926) (w 0x1400b804108a2 0xfbc292849c802f 0x35c0b9402d88a2 0x74401680fd0102))) (q (q (w 0x1400c801704c6 0x5e00280330c1e 0x4200cc2cd0a69 0x5c27584e9162e) (w 0xbcc0394017800a 0xd611585d8805b 0x8cc135806701bd 0x13605a840c8083)) (q (w 0x2f7a028cd1714d1 0x30942a7860516c2 0x4b430885b5018e 0x15e2e08d1280a7) (w 0x13e202cc4290021 0x194040405f82ce 0x21c386406580d6 0x2bdc3c640678e36))))) (q (q (q (q (w 0x46c3c640698fba 0x1c60d0829c80d7 0x1dda035c06b0fb9 0x181c1ee4073802e) (w 0x4bc0e0802b035e 0xae063811d0496 0x1f7203ac0170fa9 0x5c3c64077802e)) (q (w 0x1ee12b8c4e80f3 0x9da03ec0170fad 0x41a041c2590592 0xf4086408581d2) (w 0x1f4201ec0bb163e 0x107c01a406b80d6 0xde01b8072806b 0x22603b807500aa))) (q (q (w 0x224046c01700d5 0x5c3e9408980f2 0x144c04788988123 0x954152809104e2) (w 0x8413c83db0a42 0x2140708025003e 0x18540638107021a 0x51c03a831700e6)) (q (w 0x504040408f80ee 0x44427c40938562 0x1f4c28d86bd09a6 0xe4085803b0126) (w 0x1a5c128866b074e 0x19da01cc2b90d36 0x57401c82c50606 0x5c3868b930fa2)))) (q (q (q (w 0x23c05f80b1000a 0x1cc0638615070e 0xe603a8077062e 0xe411481470cdd) (w 0xdc04640398112 0x1d403780790056 0x1f6a015c03903d2 0x13c03a4037802e)) (q (w 0x14130802e8077 0xec14d8649002e 0xac03a8077006e 0x1e72015c07d0072) (w 0x254c5878065042a 0x1eb459987a1071e 0xf0404940378006 0x1efc03c40398a26))) (q (q (w 0x2504040403b817a 0x24428982b10782 0x155c02187db0abe 0x10e002861d0c1a) (w 0x1f74021803b00e5 0xdc01580170faa 0xac598803e8057 0x23bc026891e806f)) (q (w 0x31c0208d190a26 0x1e6c01b823b001a 0x11f41458281008a 0x96a006c02b0472) (w 0x57426786fb0116 0x11c085848502b2 0x24b4182879f03b6 0x3cc41680bf0162)))))) (q (q (q (q (q (w 0x2cc40c080670d26 0xde23e8045041e 0x17a01cc2810071 0x20145ec84d70572) (w 0x83c598818108b6 0x334029403b82ba 0xb5400840138026 0x300405680b300ae)) (q (w 0x4c01d825b094a 0x19c01b823b018e 0x114140800d0302 0x83c59882390516) (w 0x1eea006c02b08fa 0x2da2008c86103ce 0xb2c53a88bd02ea 0x30c19987c100d2))) (q (q (w 0xb3c140800d0022 0xae12b80170516 0x1f441c38b930e19 0xb2c11786151886) (w 0x154372878d0fb6 0xac3bb80c71132 0xa2c00681df059e 0x9c496402b802e)) (q (w 0x3cc41680bf0162 0x1f743de81cb0d26 0x9a447781dc804f 0xde06382810082) (w 0x20140bb825f14e9 0x78c01c80130fe6 0x31c01880370f36 0xac02280270476)))) (q (q (q (w 0x77c00b828b0502 0x10d402c400d801a 0x1a5c2d780348027 0xb0407282ed0ce2) (w 0xf40418011021a 0xc05d8b2102aa 0x53a008c55d0512 0x4438640278d6a)) (q (w 0x463eb806f00d2 0x1a42e5833300b9 0x14e4008877700de 0x4600b878d001a) (w 0x4600880870009 0xc16582c500f5 0xae12b828d0512 0x22f40f0830100f5))) (q (q (w 0x3c01583310656 0xa34144800302ba 0x83c3eb400384ae 0x22640d38c4a801f) (w 0xb0c0a08ae70102 0x9e413d809104aa 0x6c00f80211792 0x43404280e1004a)) (q (w 0x21c30e815d020e 0x114c009804a8037 0x23e444c80810c12 0xdc40a0802d00c2) (w 0x4e036861104fa 0x9b414a868b004d 0x2b415c80130fa6 0x5745dd86f30036))))) (q (q (q (q (w 0x1574043861d0006 0x21c03380510fb6 0x3c0c080030476 0x5c00280870f42) (w 0x52001c011001a 0x6b40358001010e 0x423e808c8003 0x2f2462b851e8003)) (q (w 0x144465282730d62 0x129413e83288023 0x17ec2bb807e8027 0x3314059848d0252) (w 0x7ec0bd85030442 0x216408b864b0012 0x6b404384a51626 0x418f8017000a))) (q (q (w 0x600680030a72 0x1dc26b88010015 0x18a001c00d0002 0x194c017816509ba) (w 0x263f480050f36 0x44332814b0ce1 0x4c3f9826d154a 0x300400e805b0162)) (q (w 0x240768be1028e 0x20043de80030fd2 0x14e4002801908b6 0x6006800100ee) (w 0xd8a001c0870f35 0x3d402f8cc90bfe 0x9741b8827d1162 0x32e4083801d02a6)))) (q (q (q (w 0x20043de845f08e2 0xa432e880502ba 0x1dc07984ef063e 0xa2a004c0010306) (w 0x11f40c18009123e 0xa2a004c00100ee 0x2411d809f026a 0x4400807708fa)) (q (w 0x1fa401987dc8013 0x69c56240098012 0x2b406a832b020e 0x51c06280990586) (w 0x2423e831d0476 0x10ec3ee40098002 0x2c23e80228017 0x2600080090f36))) (q (q (w 0xc5a005c07d062d 0x12f421f400d801e 0x9f4458800d041a 0x2421d818308be) (w 0x332413a400d8002 0x98c0c1837104fa 0xb740d08001018a 0x10ec006823b018a)) (q (w 0x2600280010012 0xa0a006c00104fd 0x4067400f8002 0x4e00080d68023) (w 0x10ba00ac00104c5 0x417c40198002 0x76000848e8037 0x8a00fc0010981)))))))) (q (q (q (w 0x40a840218002 0x600081688047 0x4600880130101 0x4e0098023001d) (w 0x8ea005c00b00e5 0x11f4043820f000e 0x1e002831f0016 0x2e040801b1281)) (q (w 0x184400a831b00e1 0x1844008800a8037 0x409980188017 0xa8414e80491132) (w 0x4c00f800b034e 0x1400d8611002a 0x42004c0090a2a 0x3400781330092))) (q (q (w 0x2dc400288990002 0xc7c00480c71546 0x1e32000c007002a 0x5c00280010006) (w 0x5c00e80208003 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h92 h100 h110 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4158 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R (R Z1337 u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488⟩,⟨(R (R Z559 u76 76) u79 79),Z1554,Z2470,Z3944⟩,⟨Z921,Z1782,(R u101 (R u85 Z2736 85) 101),Z4060⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R Z2033 u36 36),(R u121 Z3138 121)⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),(R u100 Z2251 100),Z3551⟩,⟨(R Z693 u142 142),Z1608,(R (R Z2565 u58 58) u178 178),Z3985⟩,⟨Z967,(R u100 Z1848 100),Z2797,Z4083⟩⟩,⟨⟨(R u1 Z92 1),Z1220,(R u100 Z2056 100),(R u127 Z3260 127)⟩,⟨(R u12 Z474 12),Z1496,Z2333,Z3665⟩,⟨(R u15 Z780 15),(R Z1654 u92 92),(R (R Z2615 u59 59) u179 179),(R Z4021 u20 20)⟩,⟨(R Z1037 u92 92),(R u37 Z1876 37),(R u127 Z2849 127),Z4114⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1256,Z2122,Z3318⟩,⟨Z512,Z1537,(R u127 Z2411 127),Z3870⟩,⟨Z817,Z1730,Z2674,Z4041⟩,⟨(R u21 Z1077 21),(R u37 Z1907 37),Z2889,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1140 21),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨(R Z376 u136 136),Z1341,Z2200,Z3498⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u15 Z1561 15),(R Z2485 u110 110),Z3948⟩,⟨Z925,(R u100 Z1796 100),Z2753,Z4066⟩⟩,⟨⟨(R u65 Z63 65),Z1191,(R u100 Z2044 100),Z3199⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2276,Z3613⟩,⟨Z709,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z3995⟩,⟨Z971,(R u100 Z1853 100),Z2804,Z4087⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R u57 Z2070 57),(R u127 Z3292 127)⟩,⟨Z484,Z1506,Z2347,Z3689⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1658 u92 92),(R (R Z2620 u59 59) u179 179),(R Z4026 u20 20)⟩,⟨(R Z1041 u92 92),(R u101 Z1889 101),Z2855,Z4118⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u15 (R u12 Z517 12) 15),Z1541,(R u127 Z2420 127),Z3901⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1735 u36 36),Z2680,Z4045⟩,⟨(R u21 Z1083 21),(R u37 Z1911 37),Z2909,(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u101 Z2000 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z405,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2211,Z3506⟩,⟨(R Z643 u5 5),(R u127 Z1583 127),(R u57 Z2490 57),Z3953⟩,⟨(R Z930 u81 81),(R u100 Z1800 100),(R Z2778 u62 62),Z4071⟩⟩,⟨⟨(R u65 Z69 65),Z1202,(R u100 Z2048 100),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u12 Z462 12),(R u21 Z1462 21),(R u37 Z2290 37),Z3639⟩,⟨(R u15 Z734 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4003⟩,⟨Z981,(R u100 Z1859 100),(R Z2830 u63 63),Z4091⟩⟩,⟨⟨(R u65 Z127 65),Z1230,(R u121 Z2093 121),(R u127 Z3299 127)⟩,⟨Z502,(R Z1524 u62 62),Z2383,Z3749⟩,⟨(R u12 Z788 12),(R u37 (R u1 Z1677 1) 37),Z2644,(R Z4030 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2869,Z4124⟩⟩,⟨⟨Z284,Z1288,Z2152,Z3351⟩,⟨(R u12 Z521 12),Z1545,Z2437,Z3907⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1752 100),(R u100 Z2689 100),Z4051⟩,⟨(R u85 Z1106 85),(R u101 Z1937 101),(R u57 Z2927 57),Z4144⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1167 85),Z2025,Z3105⟩,⟨(R Z429 u137 137),Z1384,Z2220,Z3522⟩,⟨(R (R Z668 u69 69) u79 79),(R u127 Z1592 127),Z2551,Z3957⟩,⟨Z954,Z1811,Z2793,Z4075⟩⟩,⟨⟨Z88,Z1215,Z2052,(R u127 Z3247 127)⟩,⟨(R u12 Z470 12),(R u85 Z1482 85),(R u101 Z2320 101),Z3649⟩,⟨(R (R u15 Z747 15) u143 143),Z1641,Z2594,(R Z4017 u20 20)⟩,⟨(R Z988 u81 81),(R u100 Z1868 100),Z2839,Z4095⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u121 Z2106 121),Z3306⟩,⟨(R Z506 u76 76),Z1530,(R u15 Z2391 15),Z3825⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1703 65) 101),Z2648,Z4036⟩,⟨(R u85 Z1068 85),(R u101 Z1901 101),(R (R Z2884 u64 64) u184 184),Z4128⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2168 u110 110) u122 122),Z3359⟩,⟨(R u15 Z531 15),Z1550,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3913⟩,⟨Z903,Z1757,(R u37 (R u21 Z2710 21) 37),Z4056⟩,⟨(R u85 Z1110 85),(R u37 Z1959 37),(R u121 Z2936 121),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4159 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1338 u92 92) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1556 15),(R Z2482 u110 110),Z3945⟩,⟨Z922,Z1785,(R u101 (R u85 Z2742 85) 101),Z4061⟩⟩,⟨⟨(R u1 Z43 1),Z1180,(R Z2034 u36 36),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z446 65),(R Z1392 u92 92),(R u100 Z2254 100),Z3559⟩,⟨Z698,Z1609,(R (R Z2566 u58 58) u178 178),Z3987⟩,⟨Z968,(R u100 Z1849 100),Z2799,Z4084⟩⟩,⟨⟨(R u1 Z102 1),Z1221,Z2057,(R u127 Z3261 127)⟩,⟨(R u12 Z475 12),Z1500,Z2340,Z3666⟩,⟨(R u15 Z781 15),(R Z1655 u92 92),(R (R Z2616 u59 59) u179 179),(R Z4023 u20 20)⟩,⟨Z1038,(R u37 Z1880 37),(R u127 Z2850 127),Z4115⟩⟩,⟨⟨Z173,(R u121 Z1265 121),Z2126,Z3319⟩,⟨(R u15 (R u12 Z513 12) 15),Z1538,Z2413,Z3896⟩,⟨Z818,Z1731,(R u100 Z2676 100),Z4042⟩,⟨(R u21 Z1078 21),(R u37 Z1908 37),Z2906,Z4135⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1141 21),(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z378 u136 136),Z1358,Z2201,Z3500⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u15 Z1565 15),Z2486,Z3950⟩,⟨Z926,(R u100 Z1797 100),Z2765,Z4068⟩⟩,⟨⟨(R u65 Z64 65),Z1192,Z2045,(R (R Z3205 u110 110) u122 122)⟩,⟨Z455,(R u21 Z1452 21),(R u37 Z2278 37),Z3632⟩,⟨(R Z720 u110 110),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2580,Z3997⟩,⟨Z972,(R u100 Z1854 100),Z2806,Z4088⟩⟩,⟨⟨(R u65 Z117 65),Z1226,(R u57 Z2074 57),(R u127 Z3293 127)⟩,⟨Z491,Z1511,(R Z2353 u62 62),Z3694⟩,⟨(R u15 Z785 15),Z1659,Z2639,(R Z4027 u20 20)⟩,⟨(R u21 Z1044 21),(R u101 Z1890 101),Z2859,Z4119⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u15 (R u12 Z518 12) 15),Z1542,(R u127 Z2425 127),Z3902⟩,⟨(R (R Z825 u76 76) u79 79),(R u100 Z1749 100),(R u100 Z2683 100),Z4046⟩,⟨(R u21 Z1085 21),(R u37 Z1913 37),Z2910,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2009,(R u121 Z3039 121)⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2217,Z3517⟩,⟨Z651,Z1584,(R u121 Z2516 121),Z3954⟩,⟨(R Z932 u81 81),(R u100 Z1801 100),Z2790,Z4072⟩⟩,⟨⟨(R u65 Z70 65),(R Z1203 u20 20),(R u100 Z2049 100),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u12 Z463 12),(R u85 Z1475 85),(R u37 Z2291 37),Z3641⟩,⟨(R u15 Z737 15),Z1634,(R Z2591 u122 122),Z4006⟩,⟨Z982,(R u100 Z1865 100),(R Z2832 u63 63),Z4092⟩⟩,⟨⟨(R u65 Z128 65),Z1231,(R u121 Z2096 121),(R u127 Z3300 127)⟩,⟨Z503,(R Z1525 u62 62),(R u15 Z2386 15),Z3756⟩,⟨(R u12 Z789 12),(R u37 (R u1 Z1678 1) 37),Z2645,(R (R Z4032 u20 20) u62 62)⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2875,Z4125⟩⟩,⟨⟨Z287,Z1305,(R (R Z2164 u110 110) u122 122),Z3352⟩,⟨(R u12 Z522 12),Z1546,Z2439,Z3908⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1753 100),(R u100 Z2692 100),Z4052⟩,⟨(R u85 Z1107 85),(R u101 Z1941 101),(R u57 Z2928 57),(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),Z2026,(R (R Z3129 u62 62) u63 63)⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),Z2221,Z3524⟩,⟨(R Z669 u69 69),(R u127 Z1597 127),Z2557,(R Z3959 u62 62)⟩,⟨Z956,Z1817,Z2794,(R Z4077 u62 62)⟩⟩,⟨⟨(R u1 Z89 1),Z1216,Z2053,(R u127 Z3257 127)⟩,⟨(R u12 Z471 12),(R u85 Z1487 85),(R u101 Z2322 101),Z3651⟩,⟨(R (R u15 Z749 15) u143 143),Z1646,Z2604,(R Z4018 u20 20)⟩,⟨Z1016,(R u100 Z1869 100),(R u127 Z2840 127),Z4096⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u121 Z2109 121),Z3310⟩,⟨(R Z507 u76 76),Z1532,(R u15 Z2395 15),Z3854⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z4037⟩,⟨(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R (R Z2885 u64 64) u184 184),Z4129⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2169 u110 110) u122 122),Z3375⟩,⟨Z532,Z1551,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3916 u62 62)⟩,⟨(R Z904 u20 20),Z1758,(R u37 (R u21 Z2716 21) 37),Z4057⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),(R u121 Z2937 121),(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4163 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨Z353,(R Z1339 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1558,(R Z2483 u110 110),Z3946⟩,⟨Z923,(R Z1787 u36 36),(R u101 (R u85 Z2745 85) 101),(R Z4063 u62 62)⟩⟩,⟨⟨(R u1 Z44 1),Z1182,(R u100 Z2042 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u65 Z447 65),Z1393,(R u100 Z2260 100),Z3560⟩,⟨Z699,Z1620,(R (R Z2567 u58 58) u178 178),Z3989⟩,⟨Z969,(R u100 Z1850 100),Z2802,Z4085⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2064,(R u127 Z3262 127)⟩,⟨Z478,Z1501,Z2342,Z3668⟩,⟨(R u15 (R u12 Z782 12) 15),Z1656,(R (R Z2618 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨(R Z1039 u92 92),(R u37 Z1882 37),Z2851,Z4116⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1268 121),Z2135,Z3321⟩,⟨(R u12 Z515 12),Z1539,(R u127 Z2414 127),Z3898⟩,⟨Z819,Z1732,Z2677,Z4043⟩,⟨(R u21 Z1080 21),(R u37 Z1909 37),Z2907,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u101 Z1998 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z402,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2203,Z3501⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u15 Z1570 15),(R Z2487 u110 110),Z3951⟩,⟨Z927,(R u100 Z1798 100),Z2766,Z4069⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2046,(R Z3206 u122 122)⟩,⟨Z459,(R u21 Z1455 21),(R u37 Z2285 37),Z3633⟩,⟨(R Z722 u110 110),(R (R Z1630 u64 64) u160 160),Z2586,Z3999⟩,⟨Z979,(R u100 Z1855 100),Z2812,Z4089⟩⟩,⟨⟨(R u65 Z118 65),Z1227,(R u57 Z2076 57),(R u127 Z3294 127)⟩,⟨Z492,Z1512,(R Z2354 u62 62),Z3742⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1666 1) 37),Z2641,(R Z4028 u20 20)⟩,⟨(R u21 Z1052 21),(R u101 Z1891 101),Z2862,Z4120⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u15 (R u12 Z519 12) 15),Z1543,(R Z2430 u79 79),Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1750 100),(R u100 Z2685 100),(R Z4048 u62 62)⟩,⟨(R u85 Z1103 85),(R u101 Z1932 101),Z2911,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),Z2011,(R u121 Z3040 121)⟩,⟨(R u1 Z414 1),Z1379,Z2218,Z3519⟩,⟨Z654,(R u127 Z1586 127),(R Z2537 u81 81),Z3955⟩,⟨(R Z934 u81 81),Z1808,Z2791,Z4073⟩⟩,⟨⟨(R u65 Z71 65),(R Z1204 u20 20),(R u100 Z2050 100),(R u127 Z3245 127)⟩,⟨Z465,(R u85 Z1478 85),(R u101 Z2313 101),Z3644⟩,⟨(R (R u15 Z745 15) u143 143),Z1635,(R Z2592 u122 122),Z4009⟩,⟨(R Z983 u81 81),(R u100 Z1866 100),(R u127 Z2837 127),Z4093⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u121 Z2100 121),Z3304⟩,⟨Z504,Z1527,Z2387,Z3810⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1692 65) 101),Z2646,Z4034⟩,⟨(R u85 Z1062 85),(R u101 Z1896 101),(R (R Z2880 u64 64) u184 184),Z4126⟩⟩,⟨⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2166 u110 110) u122 122),Z3353⟩,⟨Z528,Z1547,Z2444,Z3909⟩,⟨Z883,(R u100 Z1754 100),(R Z2695 u124 124),Z4054⟩,⟨(R u85 Z1108 85),(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1169 85),Z2027,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u65 Z437 65),(R Z1389 u92 92),Z2222,Z3525⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1600 u79 79),(R (R Z2562 u58 58) u178 178),(R Z3981 u20 20)⟩,⟨(R Z957 u20 20),(R u100 Z1845 100),Z2795,Z4081⟩⟩,⟨⟨(R u1 Z90 1),Z1217,(R u100 Z2054 100),(R u127 Z3258 127)⟩,⟨(R u12 Z472 12),(R u85 Z1488 85),(R Z2325 u110 110),Z3661⟩,⟨Z777,Z1647,Z2610,(R Z4019 u20 20)⟩,⟨Z1019,(R u100 Z1870 100),(R u127 Z2841 127),(R Z4099 u62 62)⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1248 57),Z2112,(R Z3316 u124 124)⟩,⟨(R Z508 u76 76),Z1533,(R u15 Z2400 15),Z3866⟩,⟨(R u12 Z796 12),Z1712,(R u60 Z2652 60),Z4039⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,Z2886,(R Z4131 u62 62)⟩⟩,⟨⟨Z333,Z1331,Z2170,Z3417⟩,⟨Z554,Z1552,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3941⟩,⟨(R Z906 u20 20),Z1763,(R u37 (R u21 Z2719 21) 37),Z4058⟩,⟨(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z2938 121),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1133 21),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨Z359,(R (R Z1340 u92 92) u122 122),Z2198,Z3495⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u15 Z1559 15),(R Z2484 u110 110),Z3947⟩,⟨Z924,(R Z1788 u36 36),(R u101 (R u85 Z2746 85) 101),Z4065⟩⟩,⟨⟨(R u1 Z45 1),Z1190,(R u100 Z2043 100),(R u121 Z3150 121)⟩,⟨(R u65 Z449 65),Z1447,(R (R Z2272 u76 76) u124 124),Z3602⟩,⟨Z700,(R (R Z1627 u28 28) u160 160),Z2574,Z3990⟩,⟨Z970,(R u100 Z1852 100),Z2803,Z4086⟩⟩,⟨⟨(R u1 Z104 1),Z1223,(R u57 Z2067 57),(R u127 Z3263 127)⟩,⟨Z479,Z1503,Z2344,Z3670⟩,⟨(R u15 (R u12 Z783 12) 15),(R Z1657 u92 92),(R (R Z2619 u59 59) u179 179),(R Z4025 u20 20)⟩,⟨(R Z1040 u92 92),(R u37 (R Z1888 u5 5) 37),(R u127 Z2852 127),Z4117⟩⟩,⟨⟨Z179,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u12 Z516 12),Z1540,(R u127 Z2416 127),(R Z3900 u20 20)⟩,⟨Z823,(R Z1734 u36 36),(R u100 Z2679 100),Z4044⟩,⟨(R u21 Z1081 21),(R u37 Z1910 37),Z2908,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R u101 Z1999 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z404,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2209,Z3505⟩,⟨Z618,Z1580,Z2488,Z3952⟩,⟨Z929,(R u100 Z1799 100),(R Z2777 u62 62),Z4070⟩⟩,⟨⟨(R u65 Z67 65),Z1197,Z2047,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u12 Z460 12),(R u21 Z1456 21),(R u37 Z2287 37),Z3635⟩,⟨(R Z723 u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z4001⟩,⟨Z980,(R u100 Z1858 100),Z2813,Z4090⟩⟩,⟨⟨(R u65 Z126 65),Z1228,(R u57 Z2080 57),(R u127 Z3298 127)⟩,⟨Z495,Z1514,Z2382,Z3746⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1672 1) 37),Z2642,(R Z4029 u20 20)⟩,⟨(R u21 Z1057 21),(R u101 Z1892 101),Z2863,(R Z4122 u62 62)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1282 u81 81),Z2147,Z3328⟩,⟨(R u12 Z520 12),Z1544,Z2435,Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1751 100),Z2686,Z4050⟩,⟨(R u85 Z1104 85),(R u101 Z1934 101),(R u57 Z2926 57),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),Z2019,(R u121 Z3041 121)⟩,⟨(R u1 Z415 1),Z1381,Z2219,Z3521⟩,⟨(R (R Z665 u69 69) u79 79),(R u127 Z1588 127),Z2541,Z3956⟩,⟨Z936,Z1810,Z2792,Z4074⟩⟩,⟨⟨Z87,Z1213,Z2051,(R u127 Z3246 127)⟩,⟨Z469,(R u85 Z1481 85),(R u101 Z2317 101),Z3645⟩,⟨(R (R u15 Z746 15) u143 143),Z1640,(R Z2593 u122 122),(R Z4013 u62 62)⟩,⟨(R Z985 u81 81),(R u100 Z1867 100),Z2838,Z4094⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R u121 Z2102 121),Z3305⟩,⟨Z505,Z1529,(R u15 Z2389 15),Z3823⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),Z2647,Z4035⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),(R (R Z2881 u64 64) u184 184),Z4127⟩⟩,⟨⟨Z290,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3357⟩,⟨(R u15 Z530 15),Z1549,(R (R Z2457 u44 44) u176 176),Z3912⟩,⟨Z901,Z1755,Z2700,Z4055⟩,⟨(R u85 Z1109 85),Z1958,(R u121 Z2935 121),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),Z2031,(R u121 Z3137 121)⟩,⟨(R u65 Z441 65),(R Z1390 u92 92),Z2250,Z3550⟩,⟨Z671,Z1606,(R (R Z2563 u58 58) u178 178),Z3983⟩,⟨(R Z959 u20 20),(R u100 Z1846 100),Z2796,Z4082⟩⟩,⟨⟨(R u1 Z91 1),Z1219,(R u100 Z2055 100),(R u127 Z3259 127)⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),Z2330,Z3663⟩,⟨(R u15 (R u12 Z778 12) 15),(R Z1653 u92 92),Z2613,(R Z4020 u20 20)⟩,⟨(R Z1036 u92 92),(R u37 Z1873 37),Z2842,(R Z4100 u62 62)⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1251 57),Z2117,Z3317⟩,⟨(R Z511 u76 76),Z1536,Z2409,Z3868⟩,⟨Z797,Z1729,(R u60 Z2658 60),Z4040⟩,⟨Z1076,(R u37 Z1906 37),Z2888,Z4133⟩⟩,⟨⟨Z336,(R (R Z1336 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3447⟩,⟨Z558,Z1553,Z2468,(R Z3943 u20 20)⟩,⟨Z920,Z1765,(R u37 (R u21 Z2720 21) 37),Z4059⟩,⟨Z1128,(R u37 Z1969 37),(R u121 Z2939 121),Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
