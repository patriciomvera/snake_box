import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (lf 1532079) (lf 6510223377) (lf 3187075)) (node (lf 918828892453707908) (lf 12282388627) (lf 15101305051) (lf 3211583)) (node (lf 118209782145171) (lf 139101174472861) (lf 128108608413863) (lf 3359091)) (node (lf 88521223381137) (lf 118211393151111) (lf 2023635) (lf 16644276252))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 1777875) (lf 3293453)) (node (lf 7674566190327676371080) (lf 11437260579116744491030) (lf 53332690034775) (lf 3408201)) (node (lf 10537361555) (lf 106115691405495) (lf 136355080077480) (lf 3408255)) (node (lf 1351717) (lf 1794255) (lf 141303956185305) (lf 15033720928))) (node (node (node (lf 4765048839) (lf 14362329174) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 9076770979996205891734) (lf 3211553)) (node (lf 12147957907) (lf 16845889723) (lf 1843297) (lf 3473751)) (node (lf 10805764239) (lf 106115691421857) (lf 68726792429613) (lf 9664552976)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 2072701) (lf 1376323))) (node (node (node (lf 84122371432583) (lf 1884286) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 8255135771) (lf 3178801)) (node (lf 47830433718291) (lf 68723839311901) (lf 9445746396616225063072) (lf 3228003)) (node (lf 53330676293661) (lf 1614019) (lf 7449976881) (lf 15436283928)) (node (lf 97318121808009) (lf 16040714439) (lf 1139548160517701820) (lf 123157382692916)))) (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 114912791199888) (lf 3252619)) (node (lf 113809185431687) (lf 33538661834789) (lf 14832853149) (lf 3408193)) (node (lf 118209782145159) (lf 7084401006900703232156) (lf 8781695141208057757862) (lf 3449251)) (node (lf 123708011454621) (lf 1035941177349128326) (lf 2056371) (lf 1376419))) (node (node (node (lf 13221568645) (lf 2031811) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 1777861) (lf 3211543)) (node (lf 7674638256168252833928) (lf 1107989974220161174) (lf 69825498701903) (lf 3539273)) (node (lf 981886983818403986) (lf 12953575599) (lf 1007723) (lf 3539327)) (node (lf 10773132750418740527108) (lf 6241787981) (lf 136905708339416) (lf 876579))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 16711885015) (lf 3211559)) (node (lf 10537345157) (lf 1548349) (lf 1585320401457250336) (lf 3178845)) (node (lf 855771900466610318) (lf 141300197728417) (lf 130307497500845) (lf 85772107743256)) (node (lf 96218610196615) (lf 1695823) (lf 1711436586065559612) (lf 15302197348))) (node (node (node (lf 92919001325701) (lf 1925246) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 14967070875) (lf 3424565)) (node (lf 47832446984211) (lf 68723570745373) (lf 8634112179769926238370) (lf 3457381)) (node (lf 53330676293649) (lf 1613893) (lf 1657385143260282928) (lf 138548666662936)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 1720444884832075838) (lf 16644472884)))) (node (node (node (node (lf 1335431) (lf 12885778496) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 6107619411) (lf 3350935)) (node (lf 13892706439) (lf 1387141674136125476) (lf 15101304989) (lf 3522881)) (node (lf 153933775577110) (lf 69823350956091) (lf 1908841) (lf 3391869)) (node (lf 303139) (lf 1477224662940811272) (lf 1126035161941164210) (lf 12885426211))) (node (node (node (lf 1351813) (lf 1597566) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1540282755446358086) (lf 3473689)) (node (lf 1237139) (lf 1531963) (lf 123710025195735) (lf 3260747)) (node (lf 10478164998020239958042) (lf 1581121) (lf 2056427) (lf 11275468816)) (node (lf 125905692598437) (lf 7315628109) (lf 8389615707) (lf 2031779))) (node (node (node (lf 13356032135) (lf 15436906596) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 136903762043033) (lf 3195179)) (node (lf 1482905) (lf 33539064504349) (lf 141302345490641) (lf 3318163)) (node (lf 999903581619536014) (lf 1153027620231151776) (lf 1957999) (lf 98966247473176)) (node (lf 127004935774343) (lf 5302181903) (lf 141304224768189) (lf 2031784))) (node (node (lf 1155085) (lf 3959857203) (lf 53332555816989) (lf 3359031)) (node (lf 118207768879251) (lf 139101174472891) (lf 13134550210374361710628) (lf 3285391)) (node (lf 12953329821) (lf 15369609413) (lf 1007699) (lf 98966515908636)) (node (lf 385069) (lf 663631) (lf 141304224751809) (lf 12214362166)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1728659) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 1396149973036711974) (lf 14832738461) (lf 3227975)) (node (lf 972865490711134344) (lf 69823216705591) (lf 136904835915945) (lf 3506557)) (node (lf 1351843) (lf 12175328519692063703106) (lf 16577781975) (lf 1597603))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 119311441649815) (lf 3277083)) (node (lf 10403111059) (lf 8254873627) (lf 15101321423) (lf 3359055)) (node (lf 12684894365) (lf 1441187619047702560) (lf 7315693613) (lf 117657408552976)) (node (lf 125906229502117) (lf 15906513101) (lf 16980599003) (lf 1335422))) (node (node (node (lf 1677795335) (lf 1884267) (lf 1677795335) (lf 1677795335)) (lf 3288702993) (lf 136904298930329) (lf 3326251)) (node (lf 1482885) (lf 35738221977629) (lf 8302034753247350751392) (lf 3473761)) (node (lf 35736342732825) (lf 565315) (lf 131407143362735) (lf 13087473688)) (node (lf 8486322024707295297670) (lf 14966989007) (lf 139104127525053) (lf 105565196386356))) (node (node (lf 86321394720901) (lf 12282405043) (lf 68725987057693) (lf 3506487)) (node (lf 118207768879239) (lf 106115557138589) (lf 1062977070778040516) (lf 3457393)) (node (lf 15100813465) (lf 5839118407) (lf 679987) (lf 123155772080156)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 141304157634752) (lf 15436529718))))) (node (node (node (node (node (lf 155655) (lf 12214845494) (lf 155655) (lf 155655)) (lf 1925295) (lf 123709085573265) (lf 3195139)) (node (lf 1171471) (lf 12550824083) (lf 139103322218715) (lf 3277119)) (node (lf 12282159239) (lf 139100905971885) (lf 127008828350631) (lf 3391859)) (node (lf 123705863938201) (lf 127007486173319) (lf 2023603) (lf 138548935098396))) (node (node (node (lf 9592613182895642705925) (lf 1884227) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 15906218149) (lf 14832787653) (lf 3293455)) (node (lf 7674638247921714299016) (lf 105015642742935) (lf 69825498701915) (lf 3424585)) (node (lf 12550643867) (lf 12953575611) (lf 893035) (lf 3441023)) (node (lf 29140078338053) (lf 1925327) (lf 1153058410315186392) (lf 15301640227))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 9076798002144061472918) (lf 3326241)) (node (lf 1253523) (lf 12550824091) (lf 53332690051105) (lf 3490135)) (node (lf 14966595735) (lf 141300197744817) (lf 110016824868412175078228012) (lf 16644177936)) (node (lf 1368103) (lf 15906611405) (lf 68726792364093) (lf 1597608))) (node (node (node (lf 92918464454791) (lf 2031723) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783057) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 30238247673863) (lf 33538661785629) (lf 1859683) (lf 3375461)) (node (lf 35736342700049) (lf 1630403) (lf 7449747505) (lf 10201423896)) (node (lf 128104984289445) (lf 13893165199) (lf 1153060608667254972) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 123159329751184) (lf 3260675)) (node (lf 11745239183) (lf 1387141674136125476) (lf 139103053766813) (lf 3440961)) (node (lf 7896026202252887867526) (lf 9298023808194401632412) (lf 9076843046387410583718) (lf 3187075)) (node (lf 123708011454617) (lf 1035945575395639430) (lf 1859795) (lf 12080021539))) (node (node (node (lf 1155205) (lf 16912449603) (lf 1155205) (lf 1155205)) (lf 1433647) (lf 120960776290500) (lf 3375385)) (node (lf 1204243) (lf 1107986125593821334) (lf 69825364451415) (lf 3162443)) (node (lf 1286173) (lf 12819325111) (lf 1941739) (lf 83572547584016)) (node (lf 10773348923200854310916) (lf 7315529805) (lf 140754200363224) (lf 1925155))) (node (node (node (lf 13355835527) (lf 16644833376) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 14564384921) (lf 3227943)) (node (lf 12147990681) (lf 35738222026805) (lf 1585320401323032608) (lf 3277149)) (node (lf 999887088542466190) (lf 141300197630113) (lf 139104127393965) (lf 10200834072)) (node (lf 127005338443943) (lf 7449747535) (lf 1711436585126035516) (lf 1884328))) (node (node (node (lf 92919001391241) (lf 16913465468) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 9224371956933029675162) (lf 3473717)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 1876069) (lf 3506533)) (node (lf 10625612834976674545680) (lf 6778626117) (lf 1657385142991847472) (lf 10201579544)) (node (lf 1044928033423917192) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 16644571200) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 5839151123) (lf 3391749)) (node (lf 13892968591) (lf 169328817643556) (lf 139103322218701) (lf 3547567)) (node (lf 153933305790472) (lf 35738356211759) (lf 860261) (lf 3416479)) (node (lf 319523) (lf 1477237857080344584) (lf 16712130791) (lf 12886237248))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 1540282755446358038) (lf 3490073)) (node (lf 1269907) (lf 4228358203) (lf 15101321435) (lf 3293515)) (node (lf 10478164998020239958028) (lf 35738356260897) (lf 1941613) (lf 98965710602256)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 8389615675) (lf 16912449571))) (node (node (node (lf 7305658333200028598407) (lf 15301697636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362477615) (lf 16711950553) (lf 3244331)) (node (lf 12147990661) (lf 68723570860085) (lf 141302345490593) (lf 3375457)) (node (lf 999903581216882830) (lf 9445602264933595480224) (lf 8523735119) (lf 100065759117336)) (node (lf 127005875364007) (lf 7449731087) (lf 139105067180221) (lf 16912810108))) (node (node (lf 15944059559941) (lf 3557187603) (lf 68725718605853) (lf 3408183)) (node (lf 10268893319) (lf 139100906021045) (lf 13134568226422339960868) (lf 3375473)) (node (lf 15100813469) (lf 15369543813) (lf 1007667) (lf 100066027552796)) (node (lf 368675) (lf 6510223439) (lf 141304224555201) (lf 117659958689846)))) (node (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (lf 12685025453) (lf 14698602707) (lf 3547567)) (node (lf 114908697059469) (lf 1396149973036711958) (lf 16980353181) (lf 3293511)) (node (lf 1269787) (lf 69823216672815) (lf 136904835899561) (lf 3539325)) (node (lf 1368227) (lf 1695949) (lf 16577781943) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 9076798002144061571270) (lf 3391773)) (node (lf 12013723795) (lf 12819341499) (lf 14967070935) (lf 3359063)) (node (lf 8117414157133615939724) (lf 11806208975238779502624) (lf 8389501005) (lf 123154966773776)) (node (lf 125906229436549) (lf 14027432077) (lf 16980598971) (lf 12080971828))) (node (node (node (lf 1140924421) (lf 1925350) (lf 1140924421) (lf 1140924421)) (lf 4362477585) (lf 1794139) (lf 3457325)) (node (lf 810733705035399300) (lf 68723839311925) (lf 9445746397716005191840) (lf 3490145)) (node (lf 53328528777241) (lf 581699) (lf 131407344877774) (lf 117657945423896)) (node (lf 97318121824421) (lf 16040730831) (lf 1153060609606910172) (lf 12080144436))) (node (node (lf 95118293082253) (lf 12550840499) (lf 68725718491165) (lf 3522871)) (node (lf 118209782161559) (lf 139101174472885) (lf 1062977070778040484) (lf 3482023)) (node (lf 12953329809) (lf 5839052807) (lf 1666398938913718322) (lf 125354795368476)) (node (lf 1433773) (lf 794705) (lf 141304157438144) (lf 12214689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 123709085556881) (lf 3219847)) (node (lf 1216014783430647814) (lf 6863008549520194945170) (lf 123709890977949) (lf 3350935)) (node (lf 14429642887) (lf 139100905971869) (lf 9076870068535266394310) (lf 3473779)) (node (lf 106113677893777) (lf 127008023044231) (lf 2056419) (lf 10470015004))) (node (node (node (lf 1122437) (lf 1884355) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 14832836805) (lf 3457297)) (node (lf 7674638256168252850316) (lf 855784546461073558) (lf 53332690001999) (lf 3457353)) (node (lf 14698127515) (lf 106115691372719) (lf 909419) (lf 3473791)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 140754200477928) (lf 1884195))) (node (node (node (lf 10134560903) (lf 15436873824) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 9076798001593970114710) (lf 3178789)) (node (lf 1286291) (lf 16845856923) (lf 1585320401457348688) (lf 3539287)) (node (lf 14966841505) (lf 106115557105825) (lf 139104127590605) (lf 138548129792016)) (node (lf 1324083581831888902) (lf 15906480269) (lf 1711436586065690716) (lf 14362673238))) (node (node (node (lf 92919001325703) (lf 2031851) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 16846135515) (lf 3375413)) (node (lf 47830433718279) (lf 68723570810925) (lf 13060772240729089523746) (lf 3391845)) (node (lf 53328528744465) (lf 1728707) (lf 1657385143260479568) (lf 15771828248)) (node (lf 792726454291169416) (lf 16040845519) (lf 69826438225983) (lf 15436513332)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 123159329734800) (lf 3293443)) (node (lf 13892722831) (lf 169328817643570) (lf 15101305037) (lf 3473729)) (node (lf 1253401) (lf 1564735) (lf 9076870068535266164902) (lf 3219847)) (node (lf 8265006124671490523280) (lf 7047012361) (lf 1859763) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 1761367) (lf 3408153)) (node (lf 1812127763) (lf 1107989974220062870) (lf 69825364418639) (lf 3195211)) (node (lf 51131384602653) (lf 12819292335) (lf 1958123) (lf 85771570872336)) (node (lf 99517413531813) (lf 6241755205) (lf 2056315) (lf 1925283))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 136904298930391) (lf 3309863)) (node (lf 1286297) (lf 35738222026781) (lf 141302345490653) (lf 3342685)) (node (lf 999903581619568790) (lf 869299194305052832) (lf 1067481769849749676) (lf 10939990040)) (node (lf 100616656707719) (lf 6375989319) (lf 141304224768237) (lf 1376363))) (node (node (node (lf 684626317392527492) (lf 2031742) (lf 684626317392527492) (lf 684626317392527492)) (lf 1466419) (lf 1810525) (lf 3506485)) (node (lf 10256777044238822162438) (lf 106115557187765) (lf 13134568226422340206660) (lf 3539301)) (node (lf 10805813401) (lf 6778560517) (lf 1657384043480219696) (lf 10469269532)) (node (lf 1044931881915957384) (lf 1712209) (lf 1720444884026638398) (lf 12080627764)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 1761491) (lf 3416479)) (node (lf 26940249612297) (lf 103366241173668) (lf 139103322218653) (lf 3178821)) (node (lf 1261025489527685128) (lf 69823350956087) (lf 136904835916005) (lf 3441021)) (node (lf 417827) (lf 1477237857751449608) (lf 16712130775) (lf 548899))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 1540278906820018198) (lf 3522841)) (node (lf 1466515) (lf 4094124083) (lf 123710025162959) (lf 3342667)) (node (lf 10805813403) (lf 11806208975238779502624) (lf 8389501029) (lf 100065222246416)) (node (lf 125906229469349) (lf 14027432133) (lf 8523833435) (lf 16912769148))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 3288719377) (lf 15101272217) (lf 3260715)) (node (lf 1286277) (lf 68723570860061) (lf 141302345474209) (lf 3408225)) (node (lf 1318945) (lf 1153027620231053472) (lf 8523735087) (lf 105563317338136)) (node (lf 127005875298439) (lf 100949364644900102929432590) (lf 141304224653533) (lf 1376382))) (node (node (lf 24740152582149) (lf 3959873587) (lf 68725987057741) (lf 3424567)) (node (lf 12282175639) (lf 139100906021021) (lf 130307766132933) (lf 3408241)) (node (lf 10805780625) (lf 1026932878448541828) (lf 811091) (lf 105563585773596)) (node (lf 385059) (lf 6510223437) (lf 141303956119745) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 14430134419) (lf 3383707)) (node (lf 114910844559503) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3342663)) (node (lf 1270046982634954770) (lf 11732417495893935570990) (lf 136355080093924) (lf 3359103)) (node (lf 1466531) (lf 1794253) (lf 16577650871) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 16644751446) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 8191327264458147414166) (lf 3490077)) (node (lf 12013756563) (lf 12685107355) (lf 14967038159) (lf 3408215)) (node (lf 10805797015) (lf 1441187619047604256) (lf 8389500973) (lf 125353990062096)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 16846119099) (lf 12215189558))) (node (node (node (lf 1677795333) (lf 2031846) (lf 1677795333) (lf 1677795333)) (lf 11215908654132681342992) (lf 6376104027) (lf 3457327)) (node (lf 1237015) (lf 35738221912093) (lf 9445746397716005126304) (lf 3514795)) (node (lf 35736342732817) (lf 680003) (lf 131407344877742) (lf 123155503644696)) (node (lf 128104984289447) (lf 14027448463) (lf 1153060609606910140) (lf 13087703092))) (node (node (lf 112710479126669) (lf 12148170899) (lf 12839366271999406604316) (lf 3277117)) (node (lf 12282159251) (lf 106115557073053) (lf 1044961022799544484) (lf 3506545)) (node (lf 15100813457) (lf 12027664488512300269574) (lf 2056439) (lf 15436316700)) (node (lf 1532077) (lf 6510223377) (lf 141303889002688) (lf 15772074038))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 123159329751244) (lf 3227907)) (node (lf 9731956871) (lf 1482805) (lf 16980353243) (lf 3375425)) (node (lf 14429905047) (lf 139100905906333) (lf 9076870068535266394278) (lf 3252619)) (node (lf 123705863938193) (lf 963883583311200390) (lf 2056403) (lf 1376291))) (node (node (node (lf 11074084997) (lf 2031683) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 1810649) (lf 3490067)) (node (lf 7674638256168252850312) (lf 1107989974220161190) (lf 69825498701911) (lf 3490121)) (node (lf 12550627475) (lf 12953575607) (lf 876643) (lf 3506559)) (node (lf 55528894275589) (lf 1679437) (lf 140754200477912) (lf 1884323))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 15101272279) (lf 3227941)) (node (lf 1482899) (lf 9224227824150620029082) (lf 1585320401457348640) (lf 3359067)) (node (lf 12819062927) (lf 141300197728433) (lf 139104127590573) (lf 9664708624)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1711436586065690684) (lf 15033761888))) (node (node (node (lf 92918464454789) (lf 1032299) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 16846151899) (lf 3391797)) (node (lf 47832447000599) (lf 68723570810909) (lf 15504023779) (lf 3424613)) (node (lf 53330676293657) (lf 1859779) (lf 1657385143260479536) (lf 16644243480)) (node (lf 1044931881915957412) (lf 14966972559) (lf 1720444884832075870) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 15436611648) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 1728595) (lf 3326211)) (node (lf 11745222791) (lf 169328347856932) (lf 16980386013) (lf 3506497)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 9076870067985174806694) (lf 3375485)) (node (lf 1335331) (lf 1477237857751449668) (lf 1728691) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 1032259) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 52232641372183) (lf 3424537)) (node (lf 10109185075051814371347) (lf 9076653868811560468630) (lf 12913288357932669026382) (lf 3244363)) (node (lf 10478020867438799962124) (lf 864796144299327662) (lf 1925347) (lf 9663963152)) (node (lf 95119098552453) (lf 7315497029) (lf 8523849851) (lf 2031651))) (node (node (node (lf 13355901063) (lf 15033417824) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 123709622509721) (lf 3162411)) (node (lf 1253509) (lf 68723839311931) (lf 141302345490649) (lf 3211615)) (node (lf 999903581619568782) (lf 1153027620231151792) (lf 1135037413930401964) (lf 11275534360)) (node (lf 127005875314855) (lf 7449731143) (lf 141304224768221) (lf 1925288))) (node (node (node (lf 756683911430455428) (lf 16912466044) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 68725987057755) (lf 3522869)) (node (lf 10268893331) (lf 106115557187741) (lf 13134568226422340206628) (lf 3309933)) (node (lf 10805813393) (lf 11953940561512599404548) (lf 1007715) (lf 11275567132)) (node (lf 1044931881915941000) (lf 6510223439) (lf 141304224751841) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 12885934144) (lf 1597587) (lf 1597587)) (lf 90673421238059478307602444) (lf 1794259) (lf 3449251)) (node (lf 44533509398537) (lf 1499191) (lf 16980353229) (lf 3227973)) (node (lf 153933775577096) (lf 69823350956079) (lf 128108608659625) (lf 3473789)) (node (lf 811043) (lf 1477237857751433224) (lf 16712130743) (lf 1597475))) (node (node (node (lf 1105927) (lf 15436791894) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 1540282755446259734) (lf 3195163)) (node (lf 1728659) (lf 4228341787) (lf 15101321431) (lf 3490125)) (node (lf 103914386186381) (lf 1441187619047702576) (lf 7315693645) (lf 105562780467216)) (node (lf 125905424130181) (lf 14832771277) (lf 8523833403) (lf 1032227))) (node (node (node (lf 1140924423) (lf 15301853284) (lf 1140924423) (lf 1140924423)) (lf 4362477613) (lf 16711884953) (lf 3309867)) (node (lf 1482909) (lf 35738221977645) (lf 141302345441489) (lf 3440993)) (node (lf 18143888220177) (lf 1153027620096835744) (lf 69826438094895) (lf 10201096216)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 141304224653501) (lf 100067638165556))) (node (node (lf 9887797121270329483268) (lf 3691405331) (lf 53332555702301) (lf 3473719)) (node (lf 14429659287) (lf 106115557138605) (lf 130307766132901) (lf 3441009)) (node (lf 12953329817) (lf 1630279) (lf 811059) (lf 117658213859356)) (node (lf 483363) (lf 663629) (lf 141304157634784) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 14564352197) (lf 3178765)) (node (lf 6493974569610265067656) (lf 1396149973036613654) (lf 1826911) (lf 3375433)) (node (lf 1270064576834265106) (lf 11732696719620923932718) (lf 128108541542568) (lf 3383707)) (node (lf 1859747) (lf 1695939) (lf 136905775456473) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 9076798002144061571222) (lf 3522845)) (node (lf 10537345171) (lf 12819325083) (lf 1008928926708973774) (lf 3424599)) (node (lf 10805797007) (lf 1441187618913386528) (lf 68726792429645) (lf 15436218384)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 1135045110511911098) (lf 12886278208))) (node (node (node (lf 1677860873) (lf 16913318012) (lf 1677860873) (lf 1677860873)) (lf 106114751783081) (lf 6241869907) (lf 3506479)) (node (lf 30238247673875) (lf 68723839311917) (lf 9445746397715736690848) (lf 3539297)) (node (lf 53328528777233) (lf 811075) (lf 131407344681134) (lf 125354526933016)) (node (lf 128104447402121) (lf 14966972615) (lf 1153060609606779068) (lf 117659824472116))) (node (node (lf 774704907479523460) (lf 12550856883) (lf 12839492372788972978204) (lf 3309885)) (node (lf 14429642899) (lf 139101174472877) (lf 1062977070777794724) (lf 3539313)) (node (lf 15101075617) (lf 127008023109831) (lf 2023651) (lf 10469859356)) (node (lf 1433763) (lf 663569) (lf 3162371) (lf 16644489270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb642f0849b0f01 0x160c15648718592 0x1c2436b42a5854a 0x9e415442ad8c5e) (w 0x21d62d785ea90e7 0x1b9243bc5710bd5 0x1aec21b46e58e26 0x21e608a862b0c3a)) (q (w 0x1aea43dc26f0519 0x1c7c338487d8e3e 0xa6c440c62b10ff 0x1c42441c26f0222) (w 0x221e36a88858e26 0x222e26388898b8a 0x141a29fc53f08ea 0x442446c5830b1a))) (q (q (w 0x21f4315488f81ce 0x15cc14d48918866 0x1c8c33c88938bd6 0x1afc36186170c32) (w 0x225e2bc8432912b 0x10ac01980c50031 0x226e137829a9133 0x1c3c44ec71f0e39)) (q (w 0x10f42c08442913f 0x110e44286f4887b 0x15e4450c2d90519 0x17c42f7880a9147) (w 0x21342fa8814914b 0x15f42ed4815914a 0x229e0bc8118914b 0x22a61918329040d)))) (q (q (q (w 0x204a455c1770231 0x15ea456c84b02fe 0x1a22380c61d0e02 0x17c440b48af8e26) (w 0x1c7c36948b190de 0x132445ac71d1167 0x19a63848668916f 0x187445cc6d30991)) (q (w 0x186436d84c89177 0xcd619a88bd8d1e 0x4640bc88ab1015 0x2306458886c917f) (w 0x200a461c87f0cc9 0x15d427848c5864e 0x1854333828e918f 0x22ce45986ba9193))) (q (q (w 0x232e30e86d30995 0x1b6a466c8b30861 0x234634788cf8dba 0x47a469c8af0ccd) (w 0xaa208fc4610572 0x16bc2f342b98b3a 0x235625b843e88c3 0x10c446bc5710bcd)) (q (w 0x236e38986d491b3 0xcfa46ec5af0bd1 0xc542f548df917a 0x14a471c5af11c3) (w 0x1c7c34348e583a2 0x18de386863691cf 0x1874474c6870679 0x21fc34348eb8e3a))))) (q (q (q (q (w 0x23be068877091db 0xa62478c265040d 0xa3a11ac239046a 0x165442048f384de) (w 0x23de38f86f291eb 0x18f247cc8ed0679 0xb440fc463d8c32 0x1b4435948fb85c6)) (q (w 0x23f60fc83990cae 0xaaa47fc5950b4d 0x165c2d34901839a 0x241606380189207) (w 0xf461e883d311b1 0xf4e0fc86110cb1 0xa9232cc8770861 0xaa246cc327039a))) (q (q (w 0x15dc27849078502 0x242e2dd82069213 0xe92477c0cd11dd 0x81a486c4890932) (w 0x1c4c33342198432 0x1ec44148018921f 0x244636e866c9053 0x244e0e7859b0a19)) (q (w 0x17b2473c8e70e39 0xc9c15448eb91d6 0x6640cd81ea922b 0x246625b843c922f) (w 0xaaa48dc5b50bd5 0x7e22c7c5810b1e 0x23dc38e46578cae 0x7b248ec5e911ef)))) (q (q (q (w 0x6b40f7491f83a2 0x21dc219492184ca 0x187435d871d1247 0x249e12f81ec924b) (w 0xce2099c4790265 0x19c414e48ed91da 0x19a438a49298c3a 0xb9c2e4828d0cd3)) (q (w 0x243444c492b88f2 0x24b63848714921b 0x2412497c6690b91 0x11e42e4490581b2) (w 0x20fc2f888089263 0xa32499c2e705b2 0x29c39c493591a6 0x80423385be926f))) (q (q (w 0x227c2e342038406 0x227e43f870e88cf 0xa6249cc3150531 0x1c42476c31511da) (w 0x11a425f48af915e 0x5440a483df097f 0x24f649a833e9277 0xa3249fc61b0e35)) (q (w 0x105448649418af2 0x1440cd8363070e 0x1c8c3618658921b 0x19d433c86170c32) (w 0x196618a84a70532 0x1c8c35fc7090d7d 0x15e447084311287 0x196625386590ae6)))))) (q (q (q (q (q (w 0x14044a2c5930b51 0x252638486a2928f 0x25361ca894b8dae 0x24fe33d893f0b8d) (w 0x19d639187090ce9 0x181a4a7c5eb0532 0x254600286530e0e 0x14d41b484f90ebd)) (q (w 0x1a8c2e2838f0a66 0x11e430a86170e22 0x13243a486d50dae 0xc340a8815502e2) (w 0x1c7421b85eb01ba 0x16bc1fd84a70d76 0x1554106825c8d47 0x15b42b285c7012a))) (q (q (w 0x198434a836f0a6a 0x11bc1cc86ab0c02 0x1324262801f08ea 0x1bcc3878395071e) (w 0x1a8c30e869f0da6 0xfec25387570ec6 0x153a00fc5af0eaa 0x25627c84fd0446)) (q (w 0x153c10e822303dd 0x1a5621480948cc3 0x1da400f85130ebe 0xe6c3b287550be2) (w 0xf8c1ef85a50792 0x1442818363070e 0x1d6c280859306ee 0x13f200fc9470892)))) (q (q (q (w 0x1d960da86a38852 0x1d4a4a9c303040d 0x70c1bb81cf0cb2 0x254e179895292ab) (w 0x1d6c00f89550e9d 0x131200fc9470892 0x1c442e448899112 0x221c2e449558c2a)) (q (w 0xa724acc4cb12af 0xdcc04a495b913e 0x257e137828a92bb 0x1daa4b0c56f09dd) (w 0x129c218401f803e 0x259603381ee92c7 0x122e092848b08d5 0xa624b3c3150679))) (q (q (w 0xc1c103496984de 0x22d42f542f585ea 0x52c15f832e92d7 0x1844307432f82a2) (w 0x184636e86c28c1f 0x2e408546c38cf2 0x25be13f820692db 0x253a4b8c31512d1)) (q (w 0x164c2d2494f862a 0x17224bac50112e7 0x236c33349778b5e 0x25e61fd84c891b7) (w 0x1d224bdc8870995 0x234419c497d82e2 0x131a4bfc4c711a3 0xd8c1c348cd919a))))) (q (q (q (q (w 0x236e46d828c9303 0xce24c1c5350fed 0x261e146898591a6 0x59c4c4c3fb0995) (w 0x26364ab84c69317 0x168a4c7c8b3098d 0x22bc2e349918892 0x264e16d833f115f)) (q (w 0x9bc0b382db11d9 0x1b0e361829c932b 0x265e073826f086e 0x94419f4999894e) (w 0x1a9e36e86a69337 0x26763f789970fb1 0x22a231ac61b0c69 0x5c41ab835505fa))) (q (q (w 0x268606e8114933f 0x124d1c4010991 0x132a4d2c6090c0e 0x48c0a649a782ca) (w 0x26ae06e81109353 0x66c0e9896f0551 0x26be13c8294935b 0x81a33dc61b0cf5)) (q (w 0xcc42fd49b18396 0x14d43e449b38982 0x186e30d866e936b 0x7e2337c26b0699) (w 0x252c265495192a2 0x269e1fd89a6936f 0xe3a4dcc4c10bf5 0x194c0fc49bb87f6)))) (q (q (q (w 0x26fe2b784ec937b 0x81a357c6af0731 0x1b544c449c185da 0x1be24e2c6151387) (w 0x271e36c86f98df6 0x11aa4e4c94b071d 0x1c4c31649cb824a 0x230c49c49cd8cce)) (q (w 0x17c42d249cf91e6 0xc5447c893893a3 0x1a9637d86a491f3 0x2f414249d38c62) (w 0x27562b988e0817b 0x1874338871d1272 0x275e0b384c90da6 0xcf209ac13502a5))) (q (q (w 0x48c16349d98d16 0x277602f873093b7 0x277e08b82ad0995 0x1dd24f0c54709f5) (w 0x17aa4f1c16702b6 0x17fc00249e58ae6 0x17ec2d245ff8c02 0x27a643e866493cf)) (q (w 0x10d24f5c15b098d 0x27b6073826f0d86 0xa3a4f7c9c50e21 0xd324f8c191032a) (w 0x73c3ea49f382f6 0x27de384862e93eb 0x27ee08889f98d16 0x1544d049fd867a))))))) (q (q (q (q (q (q (w 0x129c4c789629343 0x27fe3698978931f 0x1f12500c05d022d 0x26840534a038892) (w 0x1ce4315816f065e 0x94412d861d0eee 0x23e40e586711266 0x9bc3e2896911da)) (q (w 0x59c1f183d7062a 0x20241c387df0fe6 0x127c02881c306c6 0x8141d24933894e) (w 0x125c2438591050a 0x64019842b0b9e 0x112420a843f0162 0x66c2c9836306fe))) (q (q (w 0x24cc102c50300a2 0x251a499c49f0be2 0x129c49981cf1406 0x24ec09a876e9267) (w 0x21dc45180dd061a 0x1c743338963086e 0x1b5430e86150d76 0xfec3dd84c90da6)) (q (w 0x73c0b384c106ee 0xd8c1c383df07c6 0x17c43df494780a2 0x11243e289471343) (w 0x73c00f89751266 0x281624d8898928f 0x144c4e4c9c90991 0x251c2d44a0787f6)))) (q (q (q (w 0x13224a3c5010b26 0x1b5419f85638ac6 0x179c33386150d12 0x1c744b185711146) (w 0x275a504c2d90d76 0x1dcc3ba89d787f6 0x3b4056812e9417 0xe9c30f862900ee)) (q (w 0x19441d286010c0a 0x95c0fc84bb0c9e 0xe402f8311062e 0x45c19c833f003a) (w 0x18bc34782930222 0x185c30c863b0cce 0x1b5436b86db0c2a 0x81416c83fb0992))) (q (q (w 0x1fec3fe87d706fe 0xd8c4eb87f30f1e 0x17c44998a0b13c6 0x23ec14640ed8386) (w 0x1430386090ca6 0x37c071831b00ba 0x18bc14e8299022e 0x185430b86710cce)) (q (w 0x1b4c36a86d70c3a 0x1f6413783fb0992 0x1e4440288110fde 0x70c4f18a0b01da) (w 0x2022300c5f11266 0x226420a87f313ae 0x66c1b186010936 0x24cc2f880510386))))) (q (q (q (q (w 0x1dcc2078a048c03 0x187435d8a0912c6 0x1f5c1fd84c90da6 0x18044ce81670cb2) (w 0x70c0cd837706c6 0x17c44a3893300a2 0x24ea300c01f12ea 0x21dc06e830d026a)) (q (w 0x1aec38e8963086e 0xfec26486d30c3a 0x4d626083770fe6 0x2022302c16713ae) (w 0x181e3f787d91332 0x1f5c1fd88bb1411 0x181450580ed13ae 0xf8c1ef860702ce))) (q (q (w 0x251c3008449070e 0x70c1bb83631266 0x25d42f8801f00a2 0xfec46d84c881db) (w 0x1e1416c826f02ce 0x21041bf8449121a 0x21a40e18377132e 0x187431581108c03)) (q (w 0xa74303c6710c0b 0x81442080e70c13 0x200c1378601093e 0x22c40b387ed0386) (w 0x7c4ba85c101da 0xd8c48280ed13ea 0x2412076c0510336 0x8161b1819b00a2)))) (q (q (q (w 0x180621a85790539 0x10d230bc37309f9 0x1aec30046198af2 0x11242d446018ce2) (w 0x18a628085930c3f 0x18be41f89991001 0x24ea31dc0511301 0xa6414e830d01ba)) (q (w 0x15402f89368c9f 0x144c2b6839504a2 0x1a5441a46538a6a 0x187434f86f30ca6) (w 0xfec2d4864f0ce2 0x18ec1cd83e307ae 0x20ec404877702e2 0x9bc4cc89951256))) (q (q (w 0x140c28084c10b26 0x3b4314862f0b5e 0x193e1bb81c3003e 0x1ef439a826b014d) (w 0x132402a805f02aa 0x2541b483fb0722 0xddc1cd83e307ae 0xe1c369869f0ffa)) (q (w 0x140c280805106c6 0xe1a329c0ed003e 0x1dcc0b8893b07c6 0x15e406e830d1256) (w 0x1c744b1843710ea 0x13041bb83630d76 0x19663f984a70b5e 0x1cd41288055014d)))))) (q (q (q (q (q (w 0x5540b2856d072a 0xf7c09a83fb0a26 0x1dcc31d83e307ae 0x1fdc4c185c705ce) (w 0x1a7c379870f0ca6 0x13042fd86590c3a 0x3b431785af00a2 0x129c1bb81c3003e)) (q (w 0x4d6314864f0fe6 0x1722314c07b0149 0x199c388828d0ae6 0x112448646158c2a) (w 0x4d4401462f8c76 0xd8c30f83868c9f 0x196607689b88ca7 0x44431989110519))) (q (q (w 0xa344e286668ce3 0x1802333c26f05ce 0x210407383fb1196 0x199c3c2862f06fe) (w 0x21a400f81c306ee 0x39c30286008ccf 0x1e14317837f1082 0x70c1bb866708f2)) (q (w 0xa3a302c869003e 0x14d442b84fb0342 0x199438785c50a66 0x15c426186010c3a) (w 0x21044f6899701ce 0x56c3c2862f06fe 0xcc445888690c0a 0x4d4327826f0cb2)))) (q (q (q (w 0x140c28081c306ee 0x35400c4135803e 0x66c1b1876f01fa 0xc9c49d44c380a2) (w 0x5540ad84c30a07 0x1441b1838707c6 0x22cc26444c38982 0x18162538601886e)) (q (w 0xddc1fd87d50f8a 0x73c260850301ba 0x1441b1838707c6 0x140e4e98114870f) (w 0x263c2bc892b0edd 0x11e43b7461d8b5e 0x1f543e2861d0c5f 0x1124261838702e2))) (q (q (w 0x14042c983770b52 0x1efc09a81cf003e 0x3b43e98135039e 0x1f521c3c135039e) (w 0x1642261c7c5094e 0x26ca30ec4190502 0xe1c3dd40ed81da 0x542076c20501da)) (q (w 0x554186814f12da 0xfec21b8605112a 0x1f5c07387ed094e 0x3b40e781350fbe) (w 0x81400f805106ee 0x16941bf83e307be 0x140432985010b26 0x16a200fc59300a2))))) (q (q (q (q (w 0x11442d440ed88ae 0xeec20341358b26 0xa2a102c0a7013e 0x14d42e24387930a) (w 0x193e20a843e8c0b 0xb1616282c30b21 0x194e29e82e50b8d 0xcfa19dc25b0675)) (q (w 0x132c36d86dd0d1e 0x1404076801e8cb3 0xbdc4e0401f8b26 0x1a5623c88888ccf) (w 0x13ea35dc8c30519 0x16a236dc4fd077e 0xf5c26c471188b2 0x1ff64fd833e8e3b))) (q (q (w 0x159a41dc57709dd 0x98c3334899923a 0xa5245dc35506a2 0x15f42c185dd09ee) (w 0x23fa27bc5ab0b4e 0x22c05348c3889a 0x179c47b856a9197 0x23ee22985a691b7)) (q (w 0x139c28548ff8bea 0x230a482c5930a2a 0x24b437348c38bea 0x26bc15d830a921b) (w 0x10ea488c03101a6 0xc44d7491d896a 0x106c258843a925b 0x24de20e84409267)))) (q (q (q (w 0x21b24a3c1011051 0xbf4103496d8b5e 0x140c1ca497585de 0x13c02882aa8a07) (w 0x26161f0855e9307 0x141a4cac2f90699 0xc944ba499789ce 0x1b9a4ccc35506ae)) (q (w 0x1b7437546e78e12 0x236e2d788da8e13 0x136a360c6c10861 0x171a4cec4b1090a) (w 0xddc28749b38a6a 0xaaa4e0c5511373 0x1ba2280c4410a02 0x9408c46e98df6))) (q (q (w 0x164c28a85a8938b 0x22a411f835493af 0x22a24f6c2f70cce 0x27d61a8835704d2) (w 0x22a4131808b049d 0x27d417b866713da 0x70c1bb850a93db 0x28260e982a6940b)) (q (w 0x193a505c321040d 0x90410c464f888e 0x2836024850a8433 0x110e2e284430ad9) (w 0x232a507c02909f9 0x163414a4a11868e 0xe5a50ac4fb1427 0xee42704a1787fe)))))))) (q (q (q (q (q (q (q (w 0x183e30780049433 0xaaa221c5af0885 0x22c0a84a1b83aa 0xc2e100830a943b) (w 0x1a42504c59b1411 0x8fc15246918d26 0x14cc2d685e0847f 0x240e2fa8902943f)) (q (w 0x1c2627987090c65 0xd5205bc0b70b21 0xa9a510c17f1152 0xbc41034a23809a) (w 0x8fc1aa4a2585fe 0xc9c152423f864a 0x119e2338874944f 0x28a642f82e10ef9))) (q (q (w 0x16fa142c19d0509 0x14b42ad45318a62 0x1576296855c8ab7 0x13a21c4c3630711) (w 0xd841ba44e986ce 0x75e0cd81d686eb 0xe2a0ecc19b03b1 0x14b42af438b86c6)) (q (w 0x1536295854c8abf 0x6fa2a7c52b0a9d 0x6640de41bf8332 0x7060cc81c0837b) (w 0x26422dfc59710e5 0xb0c05e48738b2a 0xb0e2cb85a4817b 0x8624c8c5950c3d)))) (q (q (q (w 0x14b44c242198332 0x150e2918542930b 0xdba0e2c1930389 0xd6c1be436f86b2) (w 0x6a60c881a886fb 0x6aa272c52709c9 0x40c46c41ab8322 0x26b62cd89ac91b3)) (q (w 0x27d2295c52b0cc1 0x12b41e8466182f6 0x27b60bd89ec87a3 0x12306c60d0009) (w 0x182c00246038c06 0x8e3098022800b 0x7e2057c627015d 0x19540fc460b8ca2))) (q (q (w 0x85e32d821683f3 0x8f2309c65d0479 0x1aac1cc423d8cbe 0x194635683988c4f) (w 0xe6232ac6b10731 0x1ad41cc465b8d66 0xece35b83b28733 0x118a1eac6b907a9)) (q (w 0x1b8427244638d8e 0x1976381857a89cb 0xf522bdc7050af5 0x1c7c23143d58e3e) (w 0x8e389802288c7 0x189232ec7130cb9 0x1bec10b46258df6 0x184e37d8612842f))))) (q (q (q (q (w 0x2ba319c6dd0c65 0x1b741d940af8dba 0x18fe349863e8767 0x180a313c70b0c4d) (w 0x1c3430546038e1a 0x194638686508c17 0x192a323c7070c8d 0x1c1c34b464b8e0e)) (q (w 0x1a4e38386988cbf 0x12272c70709c9 0x1bc40fc40058de2 0x1956378865483f3) (w 0x188a310c6d10c41 0x1b4434d46238da2 0x1836368860c8d2f 0x190a32dc6d10cb5))) (q (q (w 0xe7c00c46438d0a 0xd961b28018873f 0x621b0c3610031 0xd8c00c46858f2e) (w 0xd9e1b3801886c7 0x6234cc7c30031 0x20b400c469b900e 0x1ab641880188d57)) (q (w 0x62358c81b0031 0x1d6400c46b3904a 0x1ade40f80188d6b 0xe9200cc7dd0031) (w 0x1e641d24017802e 0x3600683a48d73 0x1ae2009c0130749 0x67c27443a58f5a)))) (q (q (q (w 0x2f60ce80bc89d3 0xd9a0cec18f0d09 0x65c2724367833e 0x1a163c4869889cb) (w 0x1aaa34cc7930d35 0x1ee4356469b8f6a 0x1ab63ce86b08d57 0x1ad2358c7a70d65)) (q (w 0x1e8435b46b38e9a 0x663c680188d6b 0x254235bc9ad0549 0x20a235cc27304e2) (w 0x21940068013002e 0x1b462cd850a8d8f 0x19ec14d46dd839e 0x8942ef46e18e52))) (q (q (w 0x33c34246f18a9a 0xdec4d246fb8186 0x1c0e21984370826 0x282a378c6f10bb5) (w 0xd5c1a8826304d2 0x13bc2b785c48e0b 0xe5a383c6e5110a 0x26dc1cb470b87f6)) (q (w 0xf0c111854c8e1b 0x160c2ee85df052a 0x87448545dd8afa 0x169a389c5e30bbe) (w 0x6fa38fc5950892 0x162414a80310446 0x81a0dfc5e30bbe 0x26923acc26904c6)))))) (q (q (q (q (q (w 0x128c48d479781be 0xfcc1fc83988f33 0xfe62c485e087e7 0x16e425d841b0915) (w 0x1eb631a86fe8917 0x150e32d86ef0a85 0x37c377c2770535 0x1f0e25184c68f6b)) (q (w 0x19f617581f90cf9 0x2023e1c4710f85 0x12ec36347dd8782 0x287c2f34807897a) (w 0xa6240dc5530aca 0x4c355481f8ae6 0x27a412c869001a 0x1e8a416c08700f6))) (q (q (w 0x20c60c8819709de 0x224a3cbc0e30f2d 0x1b7c369867b113a 0x20ac29a84ec9127) (w 0x242e1ac835f1042 0x1a0a48dc5af1365 0x7e6159831f03f2 0x172218fc4bd0879)) (q (w 0x20a24a8c2d50b66 0x251a4d6c0ff020a 0x8c42f449478212 0x8b440f89b7845e) (w 0x149c277481f845e 0x8bc116829e8a4f 0x282e4df85c493eb 0x1aba50fc5770535)))) (q (q (q (w 0xec42794a2b87de 0x148c29344f3875a 0x150410685c68a4f 0x26fe4df85c6945b) (w 0x15062a089611459 0x1a6a4b0c6330221 0xc342f5469b81b2 0x28be2db85e8945b)) (q (w 0x252e264894b072d 0x251e2ce8947087d 0x45a4a6c94d0995 0x132436f8a318c6a) (w 0x27dc34583389467 0x27e64fc8116946b 0x10f251bc5bb0bc1 0xa6a51cc9ad100e))) (q (q (w 0x275643f889d13aa 0x28ee31886a5072d 0x1b1a1c9c36d0725 0x11b409d4a3d874e) (w 0x29060068374947f 0x196a457c8af0671 0x1aba521c4a90946 0x2092522c4a90946)) (q (w 0x199a412c869002e 0x19844f688bb0496 0x21fc14d486982f6 0x31c1b149ed8d0e) (w 0x292625e843a948f 0x75a4eac31513a9 0x292e28585050492 0x13224ecc9f713b1))))) (q (q (q (q (w 0x110424f80dd1126 0x14bc2744a4d8876 0xc544ea88e889d3 0x1196232853091d3) (w 0x2924eac41d06c9 0x21c04f4a4f8116 0x294e1ed855e94a3 0xdf252ac3bf06e9)) (q (w 0xdf61cb838f00b2 0x171a52bc1c7054d 0x341b14a5985b6 0x10ac24684810162) (w 0x11442d34a5b809e 0xfec2624a5d8b2a 0x222e23c888a94bf 0x5944d14a6182b6))) (q (q (w 0x29962f785a694c7 0x226629a85af1131 0xe2250dc59b1435 0x11c5064a678092) (w 0x1b4c43e8432941b 0x29ae2b8843294d3 0x1c82534ca69098d 0xb9c43a85af12aa)) (q (w 0x17c42d3495588f2 0x29be200856c94db 0x110421f83df0711 0x10762ca841d14e3) (w 0x1840ba80f30231 0x29d607c811894e7 0x17824bdc97b0b95 0x16dc47e4a778a8e)))) (q (q (q (w 0x17b42f583cf0aaa 0xf3e43e889d0862 0xd3253cc2690699 0x7c2834a7b85fa) (w 0x139c27c4a7d8a0a 0x40c3424a7f8a2a 0x10542204a8181fa 0x36406386849507)) (q (w 0x2a1e0ea8904950b 0x9e42cb8a230b7d 0xbbc3ac899e9447 0x2c402686849513) (w 0x131a545c2a9054e 0x139c53e496b92d6 0x1692546c5930a2a 0x1c7a547c5930a2a))) (q (q (w 0x154c2f34a918be2 0x384072860e9527 0x2a5635783990e06 0x154c1bc83d107a9) (w 0x15921e8c89d10fa 0x22742f343d591ee 0x1986544866091ef 0x2a26013802d013d)) (q (w 0xe5250bc05f142d 0x123c2f14a978d3e 0x2a6e2088a689533 0x10d254ec46f0942) (w 0x139c2c84a9f81ce 0x25864b0866c9543 0x442019c0330855 0xc5444a4aa382ce))))))) (q (q (q (q (q (q (w 0x20144178aa5894e 0xd7454f80e70be2 0x14444dd480586b6 0xd66352835906b6) (w 0x223a4ddc5511519 0x9340a84aa782b2 0x1c7625a871c9553 0xaf615e82f90251)) (q (w 0x178a17cc5990881 0x186c1464aab8602 0x2abe20184de955b 0x1102558c17706a1) (w 0x10fa1efc43f07be 0xa32559c5950892 0x164c2d14ab58cca 0x2ae64f68338956f))) (q (q (w 0x208a55dc5f50b4d 0x16aa55ec5a90b26 0x1f0255fc4590bea 0x2b0e4118ac18a32) (w 0x208a55bc515156d 0x186c1474ac592e6 0x10ec027843e958f 0x2b2e28c88229593)) (q (w 0x165420a84491591 0x2b3e0828444959b 0x242a568c04d0881 0x2b044a2490b8a26) (w 0xd6c1ac86c0928b 0x164c2d3435986ba 0x2b0603288a68d83 0x542569c05f0229)))) (q (q (q (w 0x1112041c30d0106 0x161c5644ad58702 0x28642f14ad78afa 0x2b660ac83389433) (w 0x13f256dc2270a9d 0xed42704add89ce 0x10ac2c385da95bf 0x4ea570c3b50772)) (q (w 0xc5414d4ae380fa 0x2b9e0738ae584de 0x208a574c2250a9d 0x16a24a2c827128a) (w 0x114c4a24aeb8a32 0x2b0c5624945904e 0x2a3448588209587 0x1c9c2f388230aa2))) (q (q (w 0x10c435e86110dca 0x2074253835d06b6 0x20ac41785af128a 0x15a2410cac30be2) (w 0xd6455e482b8df2 0x17ec402875708ae 0x2b0c4a2881d094e 0xd6641788210fe2)) (q (w 0x187e2ca85190c3d 0x1f0441183591032 0x1fc645b85ec86b3 0xce2402c5111321) (w 0xe2421d481982c2 0xd661ac8826903b 0xaaa410c41b087d 0x73c0f548b78502))))) (q (q (q (q (w 0x25162cb85a89217 0x10aa55ec4570b4d 0x73c1554ac3891e 0x2bb62cb80ec958b) (w 0x3b2577c26d0519 0x209c1ac85971596 0x49c1634acb8f82 0x2bc616d8338824f)) (q (w 0x2752579c8970539 0x166421e843f070a 0xe1404388e493ab 0x2bd6121855e91cb) (w 0xa9a478c25f11e1 0xc6c47e4af78b36 0x114c2d14af98632 0x2bf601a81bc95f7))) (q (q (w 0x28da57fc4e70db9 0x4a251bc20705ea 0x225c14d42bf857e 0x2c0643e887f01ce) (w 0x2c0e018802503c9 0x52a35cc6b90519 0xb9c49842bf857e 0x99c0f449318b5e)) (q (w 0x2bfa582c067035e 0x129c4914aff8a2e 0x164c3d24b07862a 0x2c2e28d87869613) (w 0xc5443f8687066d 0x2c360ca81931272 0x2c3e23c82e11319 0x254c49680b10339)))) (q (q (q (w 0x16fc51182a7038e 0x165c13c87ab031e 0x2c4e28c87a49623 0x24b405881030339) (w 0x1eac1968953162b 0xb0405b4b17831e 0x73c103819d09d2 0x1eac0c781ad039a)) (q (w 0xaac3c3859704f2 0xa544968597162e 0x63c3d5832d12a6 0x6d43c340b784f2) (w 0xcb44a98295016e 0x2de13c87ab031e 0x2de05b8b110f0d 0x34e08180d30339))) (q (q (w 0xb0605881590eda 0x442069c0b101a5 0xb0406e8a35946a 0x1ecc069876d05c2) (w 0x34e511830d016e 0xa8c488821b1605 0xb060e787a48547 0x165c13c82a3054e)) (q (w 0x34c0ce892d0662 0x34e3c380b70162 0x25320cec5190f0d 0xc9452b42a387f6) (w 0x1e443c38b150cce 0x9e43d5818f01a6 0xb0415540d38b2e 0x1e1c2cb827901a6)))))) (q (q (q (q (q (w 0x63e0ce87a481a7 0x34c3a585970e22 0x34c576874a833b 0x1db423c85c48583) (w 0x20c437480cb0e2e 0x144428a87a30a6a 0x6743cf87a50582 0x34c3a587b70b5e)) (q (w 0x171205bc0b70f66 0x1e8c29a8831121a 0x34e08489008197 0x6760e3832d0549) (w 0x265a05bc0b70f5d 0x235c21942c183a6 0x1eae2f787ae8e23 0x1eac46bcb090b49))) (q (q (w 0x39c14e47ab8f5e 0x1ebc0c787aa9203 0x2c2458985a48f57 0x1b0e3618432921b) (w 0x1e1a0dcc1b913c1 0x2392486c7af121a 0x17c43d748e580c6 0x1e6c30f87869223)) (q (w 0x19ec39485ed094e 0x1e7c0ca81931272 0x17c43c883150f56 0x187e05b878f121a) (w 0x58432d867f05d5 0x1a1c394833d0f32 0x24e4586887f0cf6 0x7dc0f981950326)))) (q (q (q (w 0x170414387a90f2a 0x1e3c18a87ab0f3e 0x20c42b08537016e 0x24342a985f10f22) (w 0x187c2a88a8d0f46 0x24e20f9c7ab0f3e 0x1e440f986ed0cf6 0x1e3c0ca81930be2)) (q (w 0x268a0f9c90d016e 0x268c39742eb82be 0x1eba30fc15502f6 0x7ce3db87a503e6) (w 0x115c58380e70e95 0x1e7c2d488050f36 0x19e430885110f56 0x19ec39487a50b26))) (q (q (w 0x1e3c0c981951272 0x1edc3d781f3016e 0x19fe488890c83e7 0x7ce33f81f30f21) (w 0x19fe18a86750bd1 0x7cc2ca85fb0b4d 0x1eae19884490982 0x1e7c226818f0b51)) (q (w 0x28523d5c5950f56 0x17242e282c90a66 0x11e406b876c9063 0x32a486c1f30f66) (w 0x1edc2d7890d1616 0x16a428881f30f66 0x1e7a486c5950892 0x1eac3c8890d1186))))) (q (q (q (q (w 0x2436480874a8f57 0x164c488c4530b51 0x265e0c787a5129b 0x1e942c980ed1219) (w 0x2dc3c781950326 0x19ec0c787ab0f36 0x65c29a84ef0dda 0x65e0f987b30322)) (q (w 0x24060ca81931201 0x24362f389bb0f49 0xa74253867b0e52 0x6540c987b70b5e) (w 0x265c3cf81f30f66 0x1e3c3d5879b01ce 0x1e8c068874b016e 0x129c2f34197832e))) (q (q (w 0x1db250ac5af1347 0x1cbc23c826b132a 0x6d430f8a631062 0x233c150830d0f0e) (w 0x1c84393867b110a 0x144c3d1890d0e52 0x16a422b874b01ce 0x2dc3c781950326)) (q (w 0x1ecc2d78197031e 0x1eac3cd84a703e6 0x1e420cbc9970f3e 0x6540c98197129e) (w 0x1ecc2d780b70f1e 0x1eac3cd84a703e6 0x1edc58489970f3e 0x3dc4e289d4816f)))) (q (q (q (w 0x55c08b419782f2 0x2de05b87ae83e7 0x141c150c3e11301 0x131445a890c8c3f) (w 0x64414740cb8196 0x65405b878b121e 0x1db630f86dc8e5f 0x1eae05b89f10f15)) (q (w 0x3b2418c3b909f1 0x24363d78b09031e 0x1a0c18e80e715e5 0x11bc23a83310caa) (w 0x32c2fd88750aa6 0x64c2d784a7142a 0x1ea43ca81f703ea 0x1c8435e86730b82))) (q (q (w 0xfec2d2890d0e96 0x2c242d484530f3e 0x63c3db87af0e5e 0x28543db40cb8f5e) (w 0x144c3d18a8d0aa2 0x164c2d484530f3e 0x14443d7872f0e42 0xa9a065c7a50196)) (q (w 0x186c145418f84fe 0x7de24a85de83eb 0x24043c88abf0e95 0xa4c332887f12e2) (w 0x177c3c787b70592 0x123c57d857d0b2e 0x1e2c0c881930bde 0x1a0e06587b3016e))))))))) (q (q (q (q (q (q (q (q (w 0x32c3d985f111ad 0x1b7c30d87aa8197 0x1edc25383fb0992 0x1e7c065879102ce) (w 0x64c4e746838d06 0x2dc3c58191032a 0x2dc576878e816f 0x1e443db86830e96)) (q (w 0x2de3c38b130196 0x1382065c2611195 0x166c160419187b2 0x65613f89da8327) (w 0x1c4205bc0b70f5d 0x1e6a160c4371382 0x1e1c58980b71322 0x124c50c40b78f5e))) (q (q (w 0x49429885908927 0x1d5a05ec2c5017a 0xd7c27242c59596 0x13961e28ada86bf) (w 0x29f2341c4151565 0xedc57047218b26 0x1cbe2c98aa0876f 0x2392069c59d01a5)) (q (w 0x3c20e474b820a 0x150e2918542883b 0x1502280c59b0a01 0x12b41e845418416) (w 0x10341cd840a87a3 0x14242bf850c8817 0xf461f883d0881b 0xa3a284c0b1126d)))) (q (q (q (w 0xefc2f1450d834e 0x21fc43e8af28eaf 0xacc15a82988f0f 0xfec29a897a8533) (w 0x1e3e07084328f17 0x14d44c487070da9 0x194436784ae8f23 0xdac29b84ec895f)) (q (w 0x36452346cf8aea 0x3a413b829c8f2b 0x6460c884da8f37 0x15aa3cfc4950bc1) (w 0x2a4a3d1c22d046e 0x83c2a147a58ae2 0xcda2a1c5650ad6 0x1ea618a826f13da))) (q (q (w 0x13bc1d7853911f9 0x179a1d7c0b709e2 0x52a278c5b50956 0x12b447e414b82fa) (w 0xa322dac0b70956 0xea426347ab84e2 0x2dc2ff47af8992 0x1605b80048bff)) (q (w 0x183a301c0b70c05 0x2dc4d2460f816e 0x183605b860c8f67 0xf4a32bc0b70cad) (w 0x2dc4de43d3816e 0x182e05b860a8f6f 0x23f2381c0b70e05 0x2dc33e48cb816e))))) (q (q (q (q (w 0x7e605b81f88cfb 0xf3a3cbc0b70f2d 0x2dc54a43cf816e 0x239605b8af891af) (w 0x25da05bc0b70d71 0x146c4a246b985b6 0x1d9c225883c91fb 0x112422b875a9203)) (q (w 0x164c3fc49019202 0x24de4a285a9121b 0x232c4a7c36b09d9 0x2fc064882892f7) (w 0x183432681c4817f 0x195632a86ca932b 0xaaa365c5191289 0x145c2834997911a))) (q (q (w 0xce24d2c4e7039e 0x4624dec7290d22 0x29920c0c18100d6 0xfec2b549c1889a) (w 0x27b63078398939f 0x79a1dec3bd0ead 0x176a3abc1ed004e 0x66c4d849f18b12)) (q (w 0x189c364847c9363 0x27541c4843c88fb 0x7ec10083088c4f 0x7441c2850a8d93) (w 0x12843574a198b32 0x71c4b74a47894a 0x25be2cb82a50552 0xa6a52bc59b1589)))) (q (q (q (w 0x269253ec26f01ce 0x1244c04a938b36 0x141c0288504952b 0x2ace297852d1543) (w 0x143a562c385159d 0x2c408c4acb9302 0x2b3420a881c959f 0x14f4465481d8b2a)) (q (w 0x2b86073878695b7 0x13ea579c0e7086d 0x15e454f4af98342 0x2bf427c4b09853a) (w 0xd7c32e4afd89f6 0x1976074843286bf 0x129c0b380e711d1 0x2c2e24884dc91d3))) (q (q (w 0x14bc296872110c9 0x2c3428c8864961b 0x2602424c8490f9e 0x2acc28285a9089a) (w 0x14b443285930a32 0x21243e7852f0746 0x123c20a80328747 0x10fe2c7843e8a5b)) (q (w 0x846108821509dd 0x14be16582d707a5 0x216a3e7c8d3066d 0x37415743a38746) (w 0x59c19e4849861a 0x6a432387b690b7 0x191e136828a8353 0x2b42432c5830529)))))) (q (q (q (q (q (w 0x1441c44ab380a2 0x225c37085ec95a3 0x129c0738315154a 0x2c3622985fa954b) (w 0x1312588c3750855 0x232a589c3fb094e 0xcfa58ac5390a6e 0x225c37049f993f2)) (q (w 0x39c47186e1912a 0xb241464895862a 0x2bce2538af291c7 0x171258bc311145d) (w 0xfca58cc5b108ba 0x2c6e26384c908de 0x2c7607080e50c1d 0x16ce2d982d30b8d))) (q (q (w 0xcda58fc5550f6d 0x2bc216fc2df04ae 0x11e44f54af182ce 0xf401d8b0893d7) (w 0x182c324403b81ce 0x2c26083864e807b 0x2c2201ec03d0389 0xc4432b4b098b3a)) (q (w 0xc442da4b21862e 0x2c9607587b29647 0x7a210ac2150ad9 0xc542f44b278382) (w 0xe641bd860e9653 0xb5c0d282929657 0x2cbe0ea850a965b 0x15f42d68a2d0551)))) (q (q (q (w 0x2cce2aa85ec9663 0x21259ac08700a5 0x3a405740858472 0x1de03b812e815f) (w 0x81a097c0e90ddd 0xe8c45442078746 0x1bbe1d1895c8473 0x267a35bc3a30d6d)) (q (w 0xe8c17a48a98746 0x2561d1809485eb 0x25d2333c3a30ccd 0xe8c4cc495d8746) (w 0x8661d1821892eb 0x28924ccc3a31441 0xe8c4a9499f8746 0x22ee1d188ba92a7))) (q (q (w 0x1c12006c3a30019 0xe8c38947058746 0x1d661d187588e27 0x5a009c3a30025) (w 0xe8c52040178746 0x21a61d188689443 0x1982512c3a314b5 0xe8c47846618746)) (q (w 0x28de1d18a3691e3 0x26c24b7c3a312dd 0x3400c43a38746 0x290608182a49363) (w 0x12ba52dc3130cad 0x4c35844af91ca 0x26c259bc00d002e 0xe524d8c0170026))))) (q (q (q (q (w 0x9540b5405780ae 0x3400b868484ab 0x2cee47883549673 0x3cc04882bf02a1) (w 0x2cf616d85ca857f 0x2b7259fc5730515 0xb5c32b4add8a2e 0xb843b74b418596)) (q (w 0x2d161bd84349687 0x6d456e4b4781d6 0x2d26091820695bb 0x81a5a5c1b5135d) (w 0x29ea195c32d0656 0xbfc1a74a7b84ca 0x2ce60098b38969b 0x712190c321040d))) (q (q (w 0x1e6c0978b4f8466 0x2d4613282388f37 0x2662558cab106ae 0x2d4e17f82f111e2) (w 0x1ad2190c3250641 0xe3a5aac0fd0206 0x15542f44b578752 0x2bfc4c289a496b3)) (q (w 0x84c14549a58b36 0xcac4d482068427 0x26a64db83368517 0x2aa25adc5550acd) (w 0x1b742838985065a 0x182c340831c9553 0x40c07e882896bb 0x187e30f850a96bf)))) (q (q (q (w 0x26142834b618a32 0x16a25b2c50b16c7 0x271c2b54b678a36 0x2da61258984938f) (w 0x7da5b5c1030d55 0x2a540f641f78bde 0x22345b486dc96db 0xaac2c682a50a32)) (q (w 0x14644b94b698b2e 0x179c4dd87e492e7 0x2dbe0d889e09377 0x20a25b8c05f0e85) (w 0x2dd60778b7381e6 0x2dde20184050d8d 0x21b25bcc4b90d8d 0x18c4164b7b894e))) (q (q (w 0xf441bc8a96905b 0x2df62a38206952f 0x229a5bfc1850699 0x153a453c06501e6) (w 0x29925c0c225077e 0x1a4437f4b8388b2 0x2c4c45989628dff 0x72c13081e69167)) (q (w 0x26de4db8b5a970b 0x2baa49bc519126d 0x99c4164aeb8b26 0x2b6e29d8ada905b) (w 0xcf25c3ca0d16c1 0x8dc2f44b898dfe 0x2e363d189949717 0x159a5c7c1250d8d))))))) (q (q (q (q (q (q (w 0x4521e5c56d0796 0x2e4602f825b13b2 0x4525c9c2530679 0x1a941ca4a3b9476) (w 0x2e460b18b90972b 0x2d6a4d4c3171351 0x1640894b5b84a6 0x10325ccc0e5172f)) (q (w 0x73c5b44b9b8aa2 0x2e7e2b08a58973b 0x1a2438d85e9066e 0x1994487861b113a) (w 0x2e861378315051a 0xa325d1c1630e85 0x73c5b04897912e 0x25be195896e974b))) (q (q (w 0x2e862d782db1741 0x1aaa5d3c57f09f9 0xd8a077c0f301de 0x9fc47840f39306) (w 0x29ec4b749839606 0x8cc0fc4a7b864e 0x5c453d41f9853a 0x23c41a1818e94f7)) (q (w 0x17c12d89f8831f 0x2ea63a18b0382c6 0x2e925d5c32d055d 0x22825d2c1030b2e) (w 0x14642d548a1921e 0x2ebe28d85a4975b 0x702523c64b148d 0x164c5b04bb18eae)))) (q (q (q (w 0x2ece4b9886096c3 0x19ca5cdc3771735 0xb5c0d548a19142 0x15b25dac28d051e) (w 0x9841034bb78df2 0x18345904bb984ce 0x2ef612b833e9777 0x296a537c25b14dd)) (q (w 0x8e459d4a5b861e 0x5dc55882ff05e2 0x2cee12f87129563 0x2efe581817d0e85) (w 0x15925e0c9cd111d 0x2bac4304bc38de6 0x137e22c84de978b 0xd423d3c7a71561))) (q (q (w 0x5c44548ab196a2 0xd5e558835696a3 0xd5a558c17f16a6 0x164c5c1435782fe) (w 0x2e0e025898096a7 0x15641f283e9065d 0x93449d8904865f 0x2f1e2af82490496)) (q (w 0x2f1a5e4c533176d 0xa845254bc7865e 0xd5417887588543 0x1d66193817b0e0a) (w 0x2f2e2f882fb0bb9 0x232a5e6c9db040d 0x144c42a4bcf8aaa 0x2f4e026850a97a3))))) (q (q (q (q (w 0x245e48b88f103d9 0x2f325eac2430325 0x2f362cd82af03a6 0x2f3259dcb3b06a5) (w 0x166c4cb4bcd8656 0x6560ca8206932f 0x1de24f2c8e713c9 0x70c5cd4bd782b2)) (q (w 0x23de2a888f697b3 0x4625edc32b0d6d 0x18345a04bdd81ea 0x2df62dd8b7c97bf) (w 0x17842a3832b0329 0x15445468760832b 0x2f1e5e38a8c97c3 0x2f8e2a88a8d0ff1))) (q (q (w 0x178a5f2c3b90de1 0x2df617a85df16fa 0x178a5f2cbe50bb5 0x2f9e17a82070a96) (w 0x26025d5c1d31755 0x157c283850503aa 0x2fae1298b4097d3 0x237a5bec49516f9)) (q (w 0x27944c348df82d2 0x2eae2cd8baa93cb 0x9bc18a87cf0519 0x23c1268aca8f9f) (w 0xbc3ee408f8126 0x1f762ca89c0805f 0x1b3a296c4470a59 0x112440e46cf8a26)))) (q (q (q (w 0x10fe2ce843e903b 0x65a057c277015d 0x3c15f4197896e 0xafe2918ada84ef) (w 0x23a4e0c5231629 0x1624598408f848e 0x1e6e001879a9597 0x1e4254bc3f1152d)) (q (w 0x149c1d747918a26 0x13d40198374875f 0x160421583bf0b56 0x15f424785db08a6) (w 0x2ba293c5ef11f6 0x5bc41640af8826 0x65e2278196905b 0x2ac213bc3a104ed))) (q (q (w 0xbd40ca4ab18be6 0x2b6e1eb8504832b 0x16142dd8b6f040d 0x17c08b4195832a) (w 0x7dc3b74b1582c6 0x2aa20fbc2c905b2 0xaba554c1cf0b36 0x2de2598c57d0b12)) (q (w 0x24c5c74b798966 0x15145bc8151029a 0x71c1968b310f3e 0x1e0424a8173032a) (w 0x6563d882c905b2 0xa2e1958a1d0515 0xce2196c1590221 0x59c3a4479f93ca)))))) (q (q (q (q (q (w 0x100c26e49e582c2 0x2e3e2aa88ea943b 0x2fb60b98b7909b9 0xf4a5f7c4030d8d) (w 0x2fce12b8bf184a6 0x120e24184b309b5 0x2fd62bf858d0551 0x17b25fbc3150f79)) (q (w 0x16342a882af061a 0xddc06e850b081a 0x21f444e89630866 0x295a5fcc4a70b36) (w 0x16142ef4bfb81ba 0x2ffe12589a497fb 0x374448c8910221 0x2c845c786569803))) (q (q (w 0x104c0708890971f 0xb2c16b8b8e9123 0x7540628684971f 0x300e540859b055e) (w 0x2cb414981a7016d 0x2e3e5f58b8e816f 0x18345c78b210671 0x45c59680e500ba)) (q (w 0x1a4431a861b0222 0x130c44884c90dbe 0x1f040b3842d0faa 0x1eec3e483fb0f9a) (w 0x301e2b98b58980b 0x1f1c57dc5ef15f5 0x124c1ba4c098fa2 0x161c0c380d50856)))) (q (q (q (w 0xb2416c81f70ede 0x124e24785ef08a6 0x2dc1468b21180d 0x2274487860d165a) (w 0x1ff4343868901c2 0x1643988493067e 0x1f343e0805f00ba 0x3546014c078f92)) (q (w 0xb640fb876f0b12 0x1a3c19e833f061a 0x7de60381170c66 0x44419c80e11775) (w 0x19b448786330d12 0x300e02e8059016e 0xa341bd80e50c31 0x18ac487887d016e))) (q (q (w 0x124c60181170c5a 0x95c129825b0e62 0x1f243e687c103ee 0xedc2418b3883ef) (w 0x554241c4e10322 0x7dc3ea4493891e 0x1f1c22985ef0926 0x7de3dd8c050fa2)) (q (w 0x1d3a249c5b90de1 0xa320fbc7bd03ee 0x15cc18b860d1682 0x179c2f680e500ba) (w 0x186c44e8111022e 0x224436f86d30c6a 0x10b43ea84c30992 0x300e0b387cd0f82))))) (q (q (q (q (w 0x2ce624384971671 0x1c842a883fb1805 0x1f442c985151812 0x1d3c3dd81f709ce) (w 0x271e4e384c883ef 0x1324601c2ad0221 0x1d663ac8730980b 0x130c3c48a3300be)) (q (w 0x5943ac4c07885a 0x149c3e383fb180e 0x1e243de87bf0be2 0x126c55541f783ee) (w 0x7de0fb874e8eb3 0x1c4a555c0310c2d 0x1f42603c35304c6 0x9b415741f783ee))) (q (q (w 0xce45f5833c9813 0x2d62605cb2117d7 0x2340a84c0d862e 0xf640534c0f8972) (w 0x3022608c08d02a2 0x25fc1468c09861a 0x204c3c08b7b05b2 0xb0e28c82c29827)) (q (w 0x304e0e7859b1826 0x21c41468c090671 0x166c3488b9d1026 0x2e744364c09839e) (w 0x302436f84c7094e 0x37460985cf0baa 0x173e24d89e308da 0x23022eac2c316f5)))) (q (q (q (w 0x131c25385d51316 0x173c08886350dbe 0x1704236849b13c6 0x2fee2c48bfa8b9f) (w 0x18ac43e889d0581 0x204c43681670222 0x177c2ea8bfb0586 0xb060e7859b17fa)) (q (w 0x79c3ab82230381 0x1d5c10e832a8eaf 0x67c27385e1054e 0x2e745d285850b1a) (w 0x73c2cd842d0a32 0x1d5c2fe82c08eaf 0x21b22e7c1f70b9e 0x1d5e157830d0f3e))) (q (q (w 0xa3413685791802 0x90612082068f3f 0x16340cf8af70576 0x2e740f38ba50436) (w 0x1e7a5fdc1cf0a32 0x59c0e7859b16f6 0xa4c0d08bfb1026 0x7dc21685cf0592)) (q (w 0xc240b780ca8b9f 0x9fc4f88225040e 0x25c1868743055e 0xb04164833f0672) (w 0x15406e846d07da 0x45c08884c70992 0xb0c3d8881302ce 0x25e0e7859b0baa)))))))) (q (q (q (q (q (q (q (w 0xc34253887717f1 0x16340b382a71182 0x2e7406e8ba50222 0x73c2cd842d0a32) (w 0x2dec4bc4225913a 0x25c112881302ce 0x243c31988cf0d12 0x17042e786650cda)) (q (w 0x2c14195409783ee 0x2e4439d87a116aa 0x3742c682a7061a 0x202c28c8b69174a) (w 0x166c21680971096 0x301204bc1f7039e 0x374112c3fb094e 0x1f840b38b690fda))) (q (q (w 0x73c04b87e90fb2 0x1544388409783ee 0x1b4c206887d113a 0x129c30084c906ee) (w 0x302c5c78bbc8583 0x1b7c02e86910c1a 0x59c1fd84c91466 0x22443fd835901ca)) (q (w 0x89440184a702ce 0x1fd43f781671006 0xb0a04bc0970fae 0x2eac4c242258bde) (w 0x2ff42c485070dba 0xc260e7859b0bbe 0x8940e7859b0f3d 0x17412b8bba8b9f)))) (q (q (q (w 0x1a2408b833f0672 0x1756336890f0c66 0x161427384050de1 0x27c60be8aa909ba) (w 0x209c43185d50b9d 0x89443680e501c2 0x1f41308a4e8b9f 0x2d560ac878105ea)) (q (w 0x127c5bc84050b9e 0x2c0c3a1817d13e2 0x123c3d883090592 0x89406e87e91026) (w 0x1ca402e8a3096d3 0xc345c785eb0c1a 0x16242d68b310eae 0x1e7a3abc82710c6))) (q (q (w 0x1d5c2ef82c90baa 0x143a518c82710c6 0x2ea25ddca5307ae 0x13743c0817d05b2) (w 0x152c3638bbb17da 0x16e45988bab0656 0x177c5fe85e30b12 0x2d625ddc7b10b36)) (q (w 0xc5c2b9833f11ce 0x175405b828d04a6 0x127c5dd82c9177b 0x209c431859b1462) (w 0x2f9a518c86d091e 0x16242dd8b791756 0x2eae3d885df1776 0x1e045d5830717b5))))) (q (q (q (q (w 0x145c42a8a3102b2 0x37407080e516d2 0x204c3f487b1039e 0x2d12518c225091e) (w 0x1e7a451c0b71146 0x1e7e088862d121e 0x127c5bc840516aa 0x2c0c3a1817d13e2)) (q (w 0x73c2cd83090592 0xc26112848f0f62 0x1db60e7859b0ed9 0x28d43cf8b5b1645) (w 0x18c448786f9165a 0x209c43181110c5a 0x2c8e0ac878093e3 0xe9c28989f101aa))) (q (q (w 0x1bc442a82c90a66 0x16142738bfd0bb6 0xc240818b5f0eda 0x73c2cd842d10da) (w 0x89424788130fd2 0x127c51643099462 0x16b44368bbb1662 0xb6445145db8bbe)) (q (w 0x176c5af80d50f02 0x21f444e86f916b6 0x18b43158631121e 0x2154436882710c6) (w 0x176e24785e30a66 0x2eac451c0d516bd 0x123c2ed832d0f02 0x27c61fb85648bb7)))) (q (q (q (w 0x17942da86f91382 0xc4412b84ab095a 0x1ff43cf8631062e 0x209c4318111146a) (w 0x1e4033809e8ffb 0x984045819d16be 0x1ff40ac878105ea 0xb24581874302fa)) (q (w 0x144428b88550bb6 0x166c518830910da 0x1fa440987b1039e 0xdb4384419d844a) (w 0x14cc02e81a7022e 0x1d5c5c788710c1a 0xc26289882710c6 0x96c1ff8bb70c61))) (q (q (w 0x14cc4168743162a 0x16142c68871179a 0x176e16c87810f62 0x261457a81fb164d) (w 0x141c36e8a0d0706 0x144c06a88290bb6 0x6543c08855018a 0x1fa40e7859b05b2)) (q (w 0x32c5f44195844a 0xabc60784d10b1a 0x20b4031832b0516 0x166c06280d51052) (w 0x13460be87b1039e 0x2dc19c86ff16b5 0x2154299830d0a26 0x163427385e1055e)))))) (q (q (q (q (q (w 0x173c24f8aa90b0a 0x13443c081590baa 0x654581874302fa 0x10b406e80e101ca) (w 0x209c43181cf0b36 0x8943f4886d091e 0x65445187808b9f 0x65611287e905b2)) (q (w 0x127c157858d1551 0x56451a879f061a 0x166c21684d10f02 0x2c0c3a1817d039e) (w 0x260420645db844a 0x135c1cd80cb0abe 0x139c2f080330a9a 0x2c1403385850b16))) (q (q (w 0x176c0818b5f0eda 0x654581874302fa 0x123c0e7842d0b9e 0x2d620cac2250fd2) (w 0x302418b85730e52 0x175442a80b7051a 0x1e043648159134a 0x176c26880e101ca)) (q (w 0x21b44138863085a 0x2c0c3a185d10bae 0x204c0ca82c90fd2 0xbd45914317844a) (w 0x135c28980cb0ffa 0x162c273803310aa 0x40c5af876d00ce 0x1d0c0be831701ba)))) (q (q (q (w 0x10b40ca82c91606 0x123c3d881cf0b36 0x89443687e91026 0xffc5ca86308197) (w 0xa2a0cacb1500be 0x10bc0ca8743105a 0x2f6a0cac7b1093e 0x58c3a18317905a)) (q (w 0x20a40ca8309085f 0x166c07080e501aa 0x144443687b1039e 0x3140b9851710aa) (w 0x65611282d90f02 0xe9c30685b51121 0x14cc2a6850d16b6 0x2cc4157887104da))) (q (q (w 0x1ec441388630656 0xc2616582d710aa 0x2e441ff80850131 0x20b43a1825b00be) (w 0x1a3c60586230612 0x243c1e886250df2 0x18b431586310c66 0x1e0416b88630222)) (q (w 0x20a4217803705b2 0x1e04062819501aa 0x1ec40e7859b05b2 0x89428b851110da) (w 0x35418b8828810b 0x65611287b1018a 0x1ff407080e51779 0x1d0c0ca878102b2))))) (q (q (q (q (w 0x73c2cd80851606 0x1444436882710c6 0x216112851710aa 0x1e040ac82d90ff9) (w 0x21406e8b5f01aa 0x144443681cf0b36 0x32c112851710aa 0x67411287e91026)) (q (w 0x164c28c8afa810b 0x25c04287ff0197 0x17c4161408583ee 0xa9c4c18b5e812f) (w 0x73c2cd8327144e 0x25ca0cac0970f62 0x6543ff819d8be2 0xce2042c1f7010a))) (q (q (w 0x6560ac832d1092 0x652161c2571641 0x185a0cac2d915de 0x1b72184c4e7036e) (w 0x242a18bc36706c6 0x3f418b832b035e 0x2ffc54943178206 0xb3416e8656885f)) (q (w 0xce4161833e89a3 0xdac1fb83b28587 0x14dc4f843b38a6e 0x195a29bc4f10732) (w 0x24222e7c2d105c6 0x17460d3850d06da 0x1c0c20886cf0d5d 0xed41ba45d58866)))) (q (q (q (w 0x9cc5ac8bde8bb7 0xa4c14783330ae6 0x173418689da8667 0x2df410382f5066e) (w 0x2e14136828904ae 0x6845da81ab09f6 0x13ac2ff83330c8a 0x2d020d5c4e716de)) (q (w 0x7c660582c303e2 0xc34287858d15ed 0x1c4443b83770aa2 0x21f444e8433086e) (w 0x26e421842898b36 0xb0e2f688770aa2 0x3f439580670d65 0xa9c0b483170206))) (q (q (w 0x3741fd858d0582 0x1d745d2876b0eaa 0x14641128097173a 0x1d342cd81cf0ece) (w 0x10b40fb80850ea6 0x25e2098994810b 0x1e1c0fbcbd90e21 0x31400c422595e6)) (q (w 0x48c571854c8667 0x99c1308207146e 0x7440628828866f 0x68406a833703ca) (w 0x1e04146828f0592 0x146428b87b10e86 0x164c57d454d891e 0x20a405581aa8bff))))))) (q (q (q (q (q (q (w 0x7ac0f781d1066e 0xa3c16481a101aa 0x123c4318155051a 0x1d0c3c085ff0f62) (w 0x1a1c394854d0bfe 0x19cc43f867b121e 0xa5c1ac8ae5065a 0x554089805504de)) (q (w 0x6ae04280e70222 0x6ac065c0cb1025 0x44c02c805d00be 0x32a0d5c08501ce) (w 0x6ac315887f15ca 0x2412065c08501ce 0x98419b84e716c6 0x74428c859303d2))) (q (q (w 0x35406286b50357 0xa3414782c90342 0x1de4487849b0f42 0xcb4339884b0e76) (w 0x1541378ae51546 0x39c08881550226 0x3140d58698866f 0xa3c16481a101aa)) (q (w 0x6ae24d8793051a 0x1e1c219831b012d 0xa5c1ac887d1602 0x19940d5409781ce) (w 0x1cdc25389e3012e 0x9bc19b88131016 0x4440aa811300aa 0x16402e805f01ce)))) (q (q (q (w 0x1c420d5c0e70226 0x14642538af31736 0x2b940e188131016 0x21fc43e889d053a) (w 0x39c06581ab0c56 0x21b2065c08504de 0x17fc43641ab8a32 0x2a8c42741ab8356)) (q (w 0xeb41c8433781ce 0xfd40e284cb06f6 0x12943db88cb0c96 0x82c19f454d8942) (w 0x1c0a2ffc2d70526 0x714000803b0a9a 0xa5c1ac87b70c96 0x59c2ff886701ce))) (q (q (w 0xc3c13780e7053a 0x64278a7d0626 0x21f4352868f0dbe 0x18cc31a890f10fe) (w 0xcdc316862b0c62 0x205c04280cb0356 0x2274112403b8196 0x32e25380e710fa)) (q (w 0x89c2a58bef0151 0x2a642ef82390b72 0x123c3d885f3180e 0x19ec39485ea8357) (w 0x53c08d80ae844b 0x127c11c808b132a 0x19b443f8097053a 0x267c471822b0cca))))) (q (q (q (q (w 0x1d0c13581ab05fe 0x9bc14b83590f62 0x4440aa811300aa 0x16402e805f01ce) (w 0x17cc4b980e70226 0x22b44718b3a815f 0x243c43f8a7d061a 0x9bc057862d0c56)) (q (w 0x123c3d884c10662 0x53a057c5f312e6 0xf6c1ec824f1692 0x27c053807d080e) (w 0x74441680870472 0x354062826b1052 0x56c0b287810e86 0x44c088805502aa))) (q (q (w 0x2bc42587b101ce 0x215428680968357 0x1e1c57985170082 0x18ac487887d0196) (w 0x212c25381ab0c5a 0x21b4057826f01ce 0xee042803b033a 0x2a8c31580cb0fd9)) (q (w 0x67457d87d90fc2 0xec3f485930a32 0x201dc08501ce 0x1a9443e862d121e) (w 0x1b7c319868f0c62 0x18ac43f8ae50c6a 0x149c3e380e71546 0x1efc01d80850fa2)))) (q (q (q (w 0xec3e840018076 0x123c0bf8482815f 0x2bc00085f108a6 0x89453e41ab8076) (w 0x177c60385ad061a 0x1cc43b783010936 0x44402f815502b6 0x129c3c480e70226)) (q (w 0x1f242e88096844f 0x2bcc28885150082 0x1b9443e80cb0f0e 0x89c316862b121e) (w 0x89e2f880e7094e 0x1f5219bc2ad1311 0x21401d87c7044e 0x1eec0d580af0002))) (q (q (w 0x95c3e740018076 0x10421b403b85ae 0x6ae0008766815f 0x164c57d85190e9d) (w 0x14344f48962844f 0x8dc206899506ee 0x25c409780eb0386 0x9bc14b835915ca)) (q (w 0x1832241c551062a 0x143458380eb01d2 0x19cc33c890f0c22 0xec32b875f0906) (w 0x17b42db855517c2 0xa5c1ac88e110ee 0xc54253826f0ec6 0x144c5c644838a32)))))) (q (q (q (q (q (w 0x5545e3875f0a1a 0x1d741ac83fb0992 0x25c409780dd01d6 0x186c37c88cf15ca) (w 0x1ca439287270cf6 0x9bc14b842d0906 0x1d5418a875d094e 0x6ac11387510e9e)) (q (w 0x1d3a042c001010a 0x40d58085033a 0xd82000c0010ed6 0xdc41d28013002e) (w 0xdac595408586e6 0x10c2097c397072a 0xa920d5c35b06ba 0xdec43c4227809e))) (q (q (w 0x25a1adc0e500b2 0x21f40738787015e 0x2be4b987d4812f 0xd7624384971361) (w 0x10ca02bc3ff00ad 0x120e25583958822 0x28aa2a6c4130cb9 0x16e63d784c90f86)) (q (w 0x30322e8c1a50f6d 0x21c05045f38ae6 0x20a456087d08c47 0x422a80c3019e) (w 0x30c0678b728c8b 0xf6c009465d8002 0x197432246b3876a 0xdd456146459096)))) (q (q (q (w 0x149c57587c68cbb 0x1916000864508ae 0x21ea35ac4170855 0x19c2364c111139a) (w 0x1bfe13780e702b6 0x18ac487887d112d 0x542384c1110c5a 0x22c6088149097e)) (q (w 0x1cae1b689ec897f 0xa1239bc45714d9 0x243205ac591016a 0x9ac3a342858b2e) (w 0x169c27b8bca8b23 0x109c0df474d85f6 0x10aa3a6c74d05f6 0x39c36447578b0e))) (q (q (w 0x1e260ab8ad28edb 0x197624780330cb9 0x29f23c9c0b101b5 0x161c32e46bb8d76) (w 0x161e2c38ac28cbb 0x123c5f283b70cb9 0x1e7e2be8afa8cbb 0x2a642ef84f50b0d)) (q (w 0xe941b244f5891e 0x177c27a879e874b 0x1d8227ac453091e 0x132a2c3c77d02b6) (w 0x6fa1fac3f508ee 0x56c44741bf85f6 0x1ebe07a8a268f3f 0x296a3abc7570bbd))))) (q (q (q (q (w 0x1ff619f833904ae 0xfca32ac65508fd 0x212626484c708e2 0x1ff426883131725) (w 0x1752438c65b0627 0x3a459245d586f2 0x1ff626887fc90f3 0x1fb2448c3f510e1)) (q (w 0x2daa44bc78501ae 0x231433748a381fa 0x43b0466f8e8e 0xee41da84f891c7) (w 0x134630684d0876b 0xb6405b85f30519 0xe4e02e83928be7 0x2cda209c4130f1d))) (q (q (w 0x9ac4f9478f8966 0x141431d85069213 0x17562ea84368c77 0x1bec3b780370be5) (w 0x43416287cd0f92 0x280430645f3819a 0x24361ff85029217 0x1d3a121c24303d1)) (q (w 0x288c542496381a2 0x2fdc3ea49838002 0x1f2c1868983134b 0x104c12984d09307) (w 0x1a4443e833d0672 0x16402e86df0da6 0x130c1fd8a330992 0x1f343e0876f0e9e)))) (q (q (q (w 0x35c4c189e5085a 0x17ca4c1c7cb0002 0x1b7c369861b113a 0x10b426181610992) (w 0x1dba2f9c7d507f6 0x1eec2f989b9819a 0x1f443e3898301a2 0x17cc4d087d08be7)) (q (w 0x43a687be9307 0x1f2c3e889830be6 0x1d3439b87be8e9b 0x17cc3e587d10b26) (w 0x8a2f9c7d10a4e 0x69c1b6807300b6 0x16dc18c85ea8047 0x1ce56882a480b7))) (q (q (w 0x16de20a84470875 0x1cde24f81070d05 0x56c23c82e71319 0x1c6c5cf85e88e9b) (w 0x1f3c332861b113a 0x1f3e2d7826f051a 0x260e259848109b1 0x75a3c5c4790f15)) (q (w 0x75e283850500a2 0x26362be858313b5 0x26861ce83a10811 0x1ffc13788a115c9) (w 0x14602882ae9143 0x143a17fc2ff0bc5 0x4c1c445e38b16 0x12d455749e987ae)))))))))) (q (q (q (q (w 0x12a42a985ec93db 0x27ce17386fe93e3 0x442513c4390715 0xc9c15c4a2b93ee) (w 0x16ec17881268573 0x214246842a824f 0xd8c1b2843a945b 0x28c628a84fc86cb)) (q (w 0x265a51bc4790885 0x7ec0e986b70496 0x2a8e4ae83509527 0xa42954aa98312) (w 0x14ae13786ba8053 0x187a35dc5190d09 0x187e0cf819b0022 0x11f2557c3ad16ad))) (q (q (w 0xf5c1c44ac18762 0x67c0cc86da9587 0x1b6e5c489ce8333 0x10da4e7ca431641) (w 0x198c12e4ad186f2 0xc64517425d8c16 0x1b9441d850c8cc7 0x2d9241dc1a7121e)) (q (w 0x164c0ff819f0336 0x4400580150d76 0x4400580150d62 0x67e24084da8337) (w 0x7fe12d8163067d 0x2c008819b1051 0x41c145400b802a 0x113c07b89188023)))) (q (q (w 0x66e2ca8828802b 0x142c28282490abd 0xa2c35d88288517 0xe7c1b3819b06c6) (w 0x25720cdc6b10016 0x111c21546bb8116 0x28be248842a9233 0x194c17281a5167d)) (w 0x164c28c828a95c7 0x2c1cf836306ce 0x3b2358c6850d62 0x2bbe2c980010a32))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398584407),(2,1805979735667294212),(5,163),(6,119860593524869),(8,549710363957796167558135783569),(9,119860593524871),(10,123709488152729),(11,119860593524883),(12,810728206269186100),(15,1121523314164293729),(17,15385039450175134900229),(20,76171071437359853291774085),(23,108313439338637),(25,120960776290437),(29,571992890495377453),(30,3910970977696532979718),(40,74356280566225577106915463),(43,1477237857079926791),(45,1720444882952609847),(57,8486430124843791212694),(59,47193029724323313617888399344764321796),(65,999887088273317903),(66,125908712800453),(71,9076838540038198648975),(74,9298203974172413624516),(75,124826276771591381934350340),(87,140754200354942),(90,75566940541927565508919476),(91,6247244631740855199448113017634822),(94,623996137076612135549507182747),(95,136349979189382),(101,1022608598670229528097451335705),(105,968374537145360519),(118,136905708339353),(119,84122774044798),(121,74356280534697629862477956),(143,155039394127890),(147,9334921800491271078035),(151,3657466509564609364549745593785629328673931268),(153,85838345315539250143535116),(154,1121523866067984537),(165,8302034716959037333646),(192,7969754634501483577489),(199,636375536251859229494211821730),(200,9445746396616225054880),(201,8781695141208258961583),(202,53175367506875337320618076055888175129),(203,1040455223410442393),(204,127558718431395),(205,118207298977924),(206,1139547610426122409),(207,9445746397715938082976),(212,32038674276312695781498884),(213,188022797295683),(220,9335097462319832539309),(222,810742502202318980),(223,77380587534779238487335080),(224,1026919682631049348),(226,161631296610310),(235,609138438975003871658447847592),(236,1035927981531652230),(248,122113314269300151913193504),(249,1261023840260202504),(250,1950091627557437476),(251,63477573957288180182837350397078986774),(252,51510140682738183651674896389533696022),(255,1441187618913198097),(257,138555311251631),(258,67707446749699107198189704),(259,102266259734690),(264,13134550210374361653293),(265,11363685274753373192237),(266,13577272056596035665965),(267,128452353101016640017170444),(268,105015844151461),(274,1400689311288639550),(275,896320791733649543),(282,1396146124410445839),(284,106115691282594),(286,129359121261711106125381646),(287,9445602261084432236694),(288,860289795288826018),(289,72241877799447149084442760),(298,87045020416196957880680472),(302,32038895664264827462058000),(315,8191286701821307068551),(322,16712130614),(324,1022608294668062850242652594198),(325,9076843046387410649286),(332,1396149423549374502),(336,4990064567963310287404147288637574),(337,3837359667077674434568),(338,104465886920854),(342,2892057),(348,968380035039117462),(350,8043649714781443809426),(351,37782953658532082238308398),(352,4706091006520444807941596649881622),(353,63477573991950504935607605853692813374),(354,548888),(367,1441220604597878829),(373,1585320401456832529),(378,1139514621251829917),(380,8523368657784919343254),(383,9445872506202152771757),(388,1044962122512277637),(389,9298023808193663434908),(393,122113314174702019078783005),(395,574474000741979680196495859848),(399,972895730905170070),(400,869299743725289634),(405,105015642783906),(406,1261043631738003478),(407,72241841050086835198623894),(409,810734253583138868),(410,240188780329896536974230421536),(411,154487894016032),(413,11806208975238779371537),(427,9445746381770938720418),(428,1491011),(429,423386195876323335),(430,1139532215585505332),(431,15386372553602752987186),(432,887298196832829572),(433,896305396087570564),(434,609133602681357510002217107588),(435,124804368744580),(439,1459221259950268420),(442,125358017388676),(446,812187197062818173496804802585),(451,19647332235247982129479712),(452,126457663250566),(453,126458200121478),(457,12101532542244747419653),(458,1540282755714834454),(460,15053020595190753755202),(463,932334193106534532),(465,1040433780048076967),(466,65894242622850078675615876),(471,59152755433121046056936128967443071012),(473,1932099771653791756),(474,1044961022799651021),(475,1153060607324987597),(478,1153060606586691772),(485,1657384043480211504),(487,562167573797991605099480959979389916266540),(488,227057674674255),(489,1842030525603495980),(490,1724939137671037008),(495,9076770979996205965462),(505,15053020599039849799746),(506,1585320400316006429),(508,1139540462862303411),(517,15034097808),(518,1071984270166769830),(521,1540282755445891091),(526,9187514495383337353363),(535,1040457420823257257),(542,999917878962077846),(543,8191327264456335212694),(545,38388006945228844220153904),(560,1720444885033402462),(561,124826092304153396034289690),(562,138555311235258),(563,38388007008281438160666684),(574,262472305979671133941301526556),(577,1540300897656692758),(581,139102919516317),(585,9445872501804106473676),(599,17614218290707897049534109230584750124),(607,4543789646985258791548578461524104),(609,117659019255903),(616,2150098845719558013830938960642052),(623,77380439947316950446899353),(626,16913375373),(628,15436906723),(632,1720444884026613847),(633,13134550210374026240036),(634,9445872513349582594236),(635,77380587629359780008001717),(640,576949881743031782161245421718),(641,31435023104301719850500104),(644,1108004270018969747),(646,1387164214124494853),(659,16980582625),(661,3210012724991399206937),(662,139103322169477),(663,15089914069593136472110),(664,138555311210682),(667,555404300916011506268322936294008110563394),(671,37783433323428041827393568),(672,114861087508177387602190381),(673,61147003097275227364555517762478899266),(678,1540282755446136851),(679,138554371571884),(685,16040902862),(686,16040902830),(687,16040706222),(689,12987007780782785044512),(701,1909593318791725106),(707,1035913686403522593),(711,116010759012502),(712,869292046203994128),(729,1711436585125765173),(730,2576128491667288936085707345477676),(731,1108009218291196102),(732,8032705751221024315005588545470493),(735,1121500773102297238),(743,14905446626656480772125),(744,119687567306487366479626277),(746,7221384601927126756510013075931140),(749,125358352932996),(750,9445872512250003554485),(753,9076870067984168173734),(761,139103523110999),(767,11807303351597028188192),(768,29319919505397767626555414),(769,1769950938648330244),(770,1711436586065633372),(771,170976205807638),(772,2029367048982287818774),(773,1769972931565568044),(774,1823994134176776196),(775,1842008532686258180),(776,3514711),(777,128452426897000134244352014),(778,1878069770264739893),(779,1044961022799282309),(780,1540278906014556182),(781,3547445),(782,1126035161940942995),(783,1108013067185864867),(784,3318029),(785,7674566190327542120583),(786,3481873),(787,549710667369995814319500083332),(788,62870636653085369849487502),(791,756690507694612573),(793,3514649),(794,3547417),(795,3219739),(797,74357719601440902302318798),(798,3514653),(799,3547421),(801,3350817),(802,1139537711398125655),(803,1387207095547764772),(805,3252519),(807,1108009218291196054),(808,14499618272979467206722),(809,1711436586065240109),(810,307041169708493860410606764060),(811,1819512527466643500),(812,29319845686888028388589600),(813,14942340130748496445506),(814,9445872501804441993425),(815,3252549),(816,1153027618351849617),(817,1720444884026351671),(819,869298644079460514),(820,3121461),(823,58337607533373878882975760),(824,2213848007115335213078),(826,3137847),(829,3547447),(830,307041168527758110209454997532),(831,11474446838077608960055),(833,136904097587350),(834,92368775725188),(840,3547457),(841,3252551),(842,37783433354953239219011613),(843,3318087),(844,864771401797632064),(845,1135006621698670716),(849,1044961022799716516),(850,3481929),(851,3514697),(853,80273342496894),(854,963850593599782998),(855,14610298737421724516418),(856,136898996650116),(857,1076480171736342663),(858,120960977666244),(859,1040435979809554582),(860,14020097521897586565173),(861,7121294481852439077007),(863,3449175),(864,140754200355032),(865,28412966863738020437475350),(867,136354073264332),(868,2213857015963857395734),(869,1121523315305275561),(871,195719848419405),(872,8560329705973257527462),(877,33249297399054536035139616),(878,8560329705973257527465),(880,115759333124481663594061846),(882,3416421),(883,3449189),(884,3481957),(887,9298203974172413624453),(888,9445872513899271258316),(892,3481969),(893,11275542662),(895,29319661129369800717606937),(896,1860053722890649650),(897,119998505593084561080893444),(898,77378373745326065200660625),(899,126035128867289459990429732),(900,28412966764657727915630614),(901,1477237858892283912),(902,31435650392705808942235656),(904,115465033918161135642271766),(905,77380587498732848208527522),(910,68010194893611054185111712),(911,17181909207),(912,9187550532977523703905),(917,2150185509078721687470102641000454),(919,9224493560170953719986),(923,136903627563103),(933,1040449722765156487),(934,37783433305411991298613273),(939,9445872497405791338684),(940,1153060608667033757),(946,8560320698775277838505),(950,3210003715043231006745),(963,15237433991081509568534),(964,1261023840260243473),(965,4612140935320093065245),(967,1035951624320303308),(968,4612140935322240581664),(969,810733705035440260),(970,109413554995334),(971,14647012062339038109700),(972,1720444883154198590),(973,1396277518533058579),(975,10330613578273650876441),(977,1657381842846081063),(978,1720444882952806479),(979,9445872502901805752473),(980,38385793119740276307787798),(981,169328817692725),(982,3023129),(983,106115154362521),(985,1787965337157812228),(986,1396149973036507155),(987,1783483730447679532),(993,12987079838376621506589),(999,38388006751550968351350837),(1006,139104932864215),(1016,38387453493361538668937248),(1022,1000352269719158940294329925661),(1026,16711868521),(1027,136354408882380),(1034,1157562001754161216),(1036,11806353092076257116189),(1037,63478101351928034480901809468806398031),(1038,1121522765952377038),(1039,14094708658021262041135),(1040,9076798003793396162710),(1042,119860593524862),(1044,136349240836228),(1045,1914090322020401200),(1046,779215654804922503),(1048,8560320698774741164228),(1053,15385071003414905135109),(1060,1010265461440143036156815343645),(1069,11806353092076257017881),(1074,135802303979684),(1076,1153027619626958993),(1080,53171269989667405922270528087676682269),(1081,140754200363223),(1082,1720444885033271358),(1083,1720444882952806462),(1084,14647106643980540108804),(1085,169328817659957),(1086,3383639),(1087,3383607),(1088,2547993),(1089,2287643992258695602198),(1090,3416445),(1091,3121505),(1092,37783433354953239219109968),(1093,37783433354953239218618397),(1094,1071984270166614182),(1095,1261055728110796825),(1096,479170743894688358749754958936048268476445),(1097,13023973324872827199510),(1098,38388006882169101775986713),(1099,8456142876),(1100,38388006954236044078727216),(1101,1396149973036736534),(1102,3383679),(1103,3121463),(1104,74960116002942729469534230),(1105,100615448461438),(1106,1153060609405583580),(1107,1013428674756812935),(1108,1153027619291414685),(1109,972883632652992648),(1110,136350247157824),(1111,37783433354935644885319712),(1112,1157562001888608320),(1113,4685909894469455069254),(1114,3137889),(1115,1107986124788383891),(1116,1855536379099480096),(1117,77378373754332164943773841),(1118,1445708813008764960),(1119,7969682573058013659200),(1120,141295700901952),(1121,136904298913985),(1122,106115690905654),(1123,13134550210373355077668),(1124,229251731570724),(1125,262470492037476332793191841836),(1126,29319919527919614859722784),(1127,3514721),(1128,1589806406750928928),(1129,2629941),(1130,9076811512942943682710),(1131,56826646987983072070380302455355416580),(1132,106115154387079),(1133,38388006954236043609112624),(1134,1720444885033402430),(1135,29319919473864323226796049),(1136,14093884496543291547703),(1137,1139509671972495384),(1138,2576128490155799620174094440783916),(1139,3137857),(1140,38386973832963681350451225),(1141,38387453479834795660148768),(1142,38385793119740276106379296),(1143,10268082204),(1144,869296994543542434),(1145,169328482099236),(1146,136905774579798),(1147,1860118046267359326),(1148,38385793097219529056239648),(1149,140754200477921),(1150,1121522215793647785),(1151,136905708282049),(1152,14563328024),(1153,1121520016770474167),(1154,1121523316177813670),(1155,1107989974219931795),(1156,869299194304995473),(1157,122414069709917650558271494),(1158,31434653998279611327324168),(1159,3416373),(1160,136905708339425),(1161,8781695141206178586793),(1162,1107991623487602838),(1163,8560158547195238596744),(1164,1013430876867543236),(1165,1711437685778587708),(1166,74357239914028594649227462),(1167,8560329678483520290951),(1168,8560158544446727987336),(1169,115465033918152339079282710),(1170,15237582613719651172374),(1171,8560158541147924643976),(1172,1860016886029533206),(1173,4612235510911798231069),(1174,103366375415941),(1175,1391681012522254396),(1176,14020097521897922011165),(1177,9076811514592278274246),(1178,176475643224114),(1179,1121523315305160758),(1180,11437553318590417354790),(1181,67707742001203571661652110),(1182,2398346974700297912352),(1183,1400688211777126460),(1184,169330361204789),(1185,3137879),(1186,136904768684215),(1187,74961592143371466979074180),(1188,3449161),(1189,31435650401713008196976648),(1190,136904768807137),(1191,13134568226422340206669),(1192,1711436584052023325),(1193,1139514621721690274),(1194,38388006895683748747452445),(1195,1589839396126556220),(1196,37783433305410893599178784),(1197,1715901697953677334),(1198,869298643609600157),(1199,1387141674270367780),(1200,169876694179862),(1201,12148080664),(1202,8560081976655388745861),(1203,11806488200064608370720),(1204,1396149973036736550),(1205,38387896215219308503482400),(1206,16644022395),(1207,9187302802008508219542),(1208,11437553318590417379366),(1209,140754200354985),(1210,77378373722804218773110941),(1211,1711437685778513980),(1212,193520556818464),(1213,3969679664935341329451999059053977205614166060),(1214,869283248969318424),(1215,29319919527907518889558048),(1216,117661570228358),(1217,1013430327178821792),(1218,16040648878),(1219,2398355985748044693536),(1220,193520556802080),(1221,1585320401322909721),(1222,1112493574183149725),(1223,38386973855493775927328800),(1224,16712007895),(1225,37783433354935644281241632),(1226,2435177404754204606468),(1227,8781695141205171814550),(1228,9445746381770133438626),(1229,1441249191900184608),(1230,77379554476576516559077533),(1231,1139516821281816738),(1232,14698553488),(1233,14093884496544365551703),(1234,100066832949311),(1235,1585320401322582033),(1236,115464222261428487545389103),(1237,153941761589273),(1238,136353871487108),(1239,103366375415972),(1240,981897982156111924),(1241,1711436586065633340),(1242,125355600879725),(1243,115465993148859566548385839),(1244,11275542556),(1245,7748497031952146794153034841309236),(1246,1724914395572043808),(1247,940942028867007175288410374204),(1248,32946955232168386186657838),(1249,228704928890912),(1250,972865490711134341),(1251,33249297399070480161701920),(1252,31435650401713008331489312),(1253,9224371956933029675165),(1254,2531609),(1255,2576128492272046993798201755557932),(1256,1139547611433074881),(1257,2695449),(1258,69823657410009289765077124),(1259,136904701681880),(1260,1265547233580154912),(1261,9224227824150620029085),(1262,92368640614409),(1263,3579082725447983898632),(1264,9335097462319832473764),(1265,864776896871931929),(1266,702645111263600673),(1267,9298280544712330576064),(1268,1035947775090065607),(1269,12987070831177568067609),(1270,77379554463065167384281233),(1271,209463475404832),(1272,1720444883154100286),(1273,37782510923150869070585881),(1274,1396146124343336982),(1275,3449113),(1276,2398346971950310694920),(1277,176473763946518),(1278,2398355979149565435926),(1279,226505905651744),(1280,153933775577093),(1281,136903761657942),(1282,9076843046387409543207),(1283,3726679203734929047584),(1284,1040435979809603759),(1285,940942028867007175288410570820),(1286,9076843046387410083975),(1287,8560320698771720708229),(1288,636364051456599911014700556424),(1289,124807187701924),(1290,14093884498193632993367),(1291,1477237856945774609),(1292,8560329705974398263431),(1293,1040432131183132807),(1294,77379554490089513927573649),(1295,1396170314471628822),(1296,1026940575633998021),(1297,1121500773102297223),(1298,557138307421240675575851663511),(1299,1035947224662728838),(1300,1135033560404074557),(1301,231449345335318),(1302,69219305189674169667272909),(1303,1013428677508628637),(1304,9187519006130528878756),(1305,3579091732647238639624),(1306,2398355985746635202582),(1307,314474552895314694600279851037),(1308,9150557956290641444996),(1309,31435023095294520595759112),(1310,136354073264205),(1311,6936696433977169379421),(1312,104465886920839),(1313,122408425186410819356295234),(1314,119688342092277903713206338),(1315,89162190343223924555874370),(1316,9076770979996205965510),(1317,609136625549358428175966994566),(1318,334873742567327700224651998179619003359264),(1319,7674638264415596716172),(1320,6493974569610130817159),(1321,16040730798),(1322,130307430326404),(1323,1040432131183288470),(1324,14020088513050138124341),(1325,14905446628856175190060),(1326,140754200223897),(1327,193520556818524),(1328,37783433354953239218593817),(1329,1585320401456799761),(1330,1139547611433017560),(1331,126457663250569),(1332,29319919527919614859411478),(1333,1540298698834763798),(1334,1139547611432943809),(1335,13577290084191100739601),(1336,74357424381469331744276614),(1337,118757524643975),(1338,7969961801733609947271),(1339,9335178527112722612397),(1340,7121298999746791473297),(1341,75262753538474769426653334),(1342,11437373172956055117849),(1343,1121526065091354820),(1344,100616589467780),(1345,1108004270018969750),(1346,12148080774),(1347,9187519006128649724039),(1348,6493997095854940471429),(1349,9076653868811560484996),(1350,1121527164602982497),(1351,140754200355045),(1352,139104932782273),(1353,1044962119425319062),(1354,117661570228361),(1355,572014333119815688),(1356,1153060608667295932),(1357,29319919527921814218211350),(1358,4612122917624860639254),(1359,12617964804669589348377),(1360,9076870068535266394247),(1361,77378373754328316653076637),(1362,38387453493357689371549721),(1363,10330568530182749265945),(1364,77379554359468629844836509),(1365,127558718603397),(1366,238048294379570),(1367,1477237858623922246),(1368,1139534413736255650),(1369,9076770979996205637767),(1370,226503422287922),(1371,1153058409308528856),(1372,19647332235249081641074710),(1373,1121531562246734017),(1374,140754200477849),(1375,1121523865665151129),(1376,269902968640626434001976442908),(1377,126457864577158),(1378,9076838537839242788999),(1379,238047824592932),(1380,9076798002144061571207),(1381,14094442976435948740702),(1382,136904097587335),(1383,972865490711109768),(1384,1540282755446333462),(1385,1261025489527685137),(1386,74357129229057803783684231),(1387,1130525566757953671),(1388,11806208975238779346969),(1389,74357719601440902302277839),(1390,1040457421158785193),(1391,77379554481080115515662496),(1392,15237433991081509568537),(1393,14020912673430744506413),(1394,11437553318590417379350),(1395,93696436884977388666396697),(1396,138554371571901),(1397,136904701575337),(1398,136904768413849),(1399,9335174024609922359383),(1400,96718677692073663508422681),(1401,103367843486942513972305945),(1402,16040706225),(1403,1040435979809603750),(1404,1062977070778040357),(1406,71335183677961894102401192),(1407,1040457421293019305),(1409,35738154639377),(1412,123709958054071),(1413,9445746397715199426717),(1414,1157563659411202240),(1415,37783433305411992103944221),(1416,8412706208290927378564),(1417,1585336894333091927),(1418,153935990169617),(1419,1720444884026400827),(1420,1711436585126060123),(1421,1010265462141159845005571407904),(1422,15089828501747556081668),(1423,14610393324560650289196),(1424,14905541226988472623148),(1428,14093884496544365289527),(1430,1387164214929825837),(1431,74357498236005667501957255),(1433,1720444882952634415),(1434,7305658333200229924999),(1436,139103053660328),(1438,14020088505352482988085),(1441,756690507694350397),(1443,1540278906819895303),(1445,1031427681043259561),(1446,9445872482560639369389),(1447,161632437460998),(1448,9445602263832808669341),(1449,1139547610426384537),(1452,1720444884831682607),(1453,13577375654783513796655),(1454,32038895686787773938122796),(1455,136351724003460),(1456,75264155684703894810968198),(1458,9076843046387410387110),(1459,1121531562515169449),(1462,70125593671962976278880422),(1463,9335097462319832473769),(1464,136349105725449),(1466,136349710737540),(1467,1117016417277452433),(1468,136354543165644),(1469,136345952182359),(1471,7121298999746992775313),(1472,138554371514557),(1473,117661570228367),(1474,8560329677933764706449),(1475,5050929127934815293999836757803145),(1477,14093884496541143916583),(1478,911155303937126173494917251076),(1480,292768062317445137),(1483,153933305790471),(1484,153937466564615),(1486,1121523313090568342),(1488,572025876515315765),(1489,1116971876787429401),(1490,75264155684703895750516887),(1491,1112516666678870180),(1492,1116971876787650585),(1494,1153058409308422313),(1495,1153058410315161769),(1496,574473093641755076055350427813),(1497,140754199847038),(1500,837766848812695697),(1503,9150598458991144566809),(1504,1391660117304541209),(1505,1855543526864781392),(1506,136903694557310),(1508,1914160140740329520),(1511,2576140874392338483305826174320684),(1512,16644866153),(1513,74357498236005667501695111),(1514,8560329707621518287023),(1515,8264843959344669401113),(1518,972878135564640392),(1521,9187509973085032554550),(1525,122113314174702019548717088),(1526,77380403053827703516528797),(1528,15089914069592935112748),(1529,1842030526073356337),(1530,124807321936022),(1537,194065949990934),(1538,3579091732647238639638),(1544,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148257dc9b71195 0x14862878505039e 0x2b22580c6b11051 0x12c45644b05896a) (w 0x10d62b88434960f 0x252591c6350659 0x2ccc32b48319062 0x3143554b259642)) (q (w 0x2b342248033164f 0x11b423c8785082a 0x100c20288249657 0x1e6c523854c9663) (w 0x115c5e287d4948f 0x11cc23d88ca9667 0x37c48587fc966f 0xb541748b368ffb))) (q (q (w 0x2cee23c8790966f 0x25be3dc88a312dd 0x2f243184b3f9006 0x278c21381110bc2) (w 0x144c1fd82f30b76 0x2ee413585fb01ae 0x213c3dc81ed04a2 0x112442080e708a6)) (q (w 0x109e0ad889685e7 0xbca2f0c063123d 0x31c355806303a2 0x6d442b81b30e8e) (w 0x14644b9876b178a 0x224445842f390da 0x132c25084a508f2 0x18d434786df14c6)))) (q (q (q (w 0x35c08787850c66 0xff4073882f10ce 0x2cfc21382f300be 0x213c420886112e6) (w 0x6b45e284530892 0x2ccc3b587ed0366 0x11d426542f390da 0xbce17987d4912f)) (q (w 0xf7605483dd013d 0x39c4af89cd0229 0x98e131895c9163 0x1f5443684571789) (w 0x12941f78600923f 0x21fc0fc889a8c03 0x22c408a82e50c56 0x200c02f826f01ce))) (q (q (w 0x1d1c4c68841031e 0xd1c47883431322 0x1ee40f1826b03b6 0x205c3b581a110ce) (w 0x28fc3c8418f9766 0x105457584e9017a 0x29f442088f50892 0x9bc42b88c90ce6)) (q (w 0x8e446281b10442 0x1ee41a6830d064e 0x17c43b582870342 0x5c45d985f5109e) (w 0x2cac4478840817b 0xfec4c484c9093e 0x257c33688cf0c66 0x200c018896e83f3))))) (q (q (q (q (w 0x2f4164821f03f2 0x213c3b581a1031e 0x2f65d988170bea 0x25bc0db879110ad) (w 0xb9c0fc418f8342 0x17d40c7884e83f3 0x1aac1408914831f 0x23640c781af1146)) (q (w 0x11e40fc88030b2e 0x1dac0d080bd0f0a 0x2ecc40b85f5109e 0x228c0458a88817b) (w 0x200c3378a7b12ba 0x63e3a3826b0f72 0x8e4045895d1211 0x9c01681af013e))) (q (q (w 0x20b4593402784d6 0x80c397855a805b 0x5240a780bb07ca 0x18c35584190242) (w 0xa740e18917049e 0x210433280e710fe 0x25744c8895f0116 0x242428d82c905de)) (q (w 0x9c01682390382 0x1d1c135818f04de 0x5540ad81650f0a 0x17d42f8884f017a) (w 0x6843dc88171182 0x247c5d9876b050e 0x2f12016c86d0faa 0x59c05dc84f08a6)))) (q (q (q (w 0x63e0008860817b 0xa1c0c741af9082 0x1a0c24f8848831f 0x31407f83d30f0a) (w 0x1d2c40186ab061e 0x20bc43388610d96 0x95c129866d119e 0xc40c788410892)) (q (w 0xcfc19c81ff0e8e 0x243c344876b017a 0x2ec26083310bf6 0x1f5448f8bb3005a) (w 0x1d1a05dc86d05e6 0x704355882d162a 0xb643c28031018a 0xb43b582870176))) (q (q (w 0x18cc17987d5123e 0x41435540bb8cda 0x734593418f81fe 0x9b416c82ab0f0a) (w 0x6842cb828f0526 0x68447988031146 0x1f5401680bb0062 0x257a05dc86d05e6)) (q (w 0x7e63b580dd12c2 0x80e3b58bc112bd 0xf0c06d8a7f0839 0x2094042842b0932) (w 0x105434184bd0976 0x7e410188410892 0x1dac05e82870342 0x25bc401891f005a)))))) (q (q (q (q (q (w 0x1f5405d81b70362 0x21205ec86d05e6 0x1a0c245842b097a 0x126c2248415031e) (w 0xb644378785035e 0x2ec0db80bd05b6 0x1f54143886d005a 0x10ea016c2f3123e)) (q (w 0x2ee2cc850507ca 0xfe02c803f0229 0x3205ecbd31495 0x24720c7c4990912) (w 0x1b420d7c59906fe 0xb9c14941f989ce 0x87e25888208407 0x212110c4e71461))) (q (q (w 0x5644c342ef8976 0x9bc4c342f384de 0xd0e170830f862a 0x13fa1e1c4b70c4d) (w 0xbe040802f078a 0x2061cd83a10939 0x1fc424f80ff0d05 0x643f687d7062a)) (q (w 0x59c2248a19128a 0x42a887d90fbe 0x2a342738309033a 0x1f8c3dd87e90fca) (w 0x14443a883fb0a26 0x7c54a89268033 0x164c14585fb0abe 0x281421b401f87ca)))) (q (q (q (w 0xc26073887d15c2 0xf1620284031361 0x1f9422c8aeb0f75 0x22bc2b98ab88933) (w 0x1fac57787e4893b 0x2c8c36f44ff8f76 0x11b424d89890ee2 0x37407f83630066)) (q (w 0x127c56486830876 0x1fac3c681670fe2 0x105422485950fda 0x19be1fd84ff0fbe) (w 0x1ccc22880f70301 0x59c0b487710ea2 0xdfc524416982c2 0x16543f5842b06ba))) (q (q (w 0x22420c0c4150892 0x1a4444e86d90f32 0xe3c354869f0d4a 0x6041b48a4d06ee) (w 0x1f5c18a866f0aa6 0x112420a80190d96 0x16543f387db021a 0x6743ec81690fda)) (q (w 0x13fc3ef87eb0fca 0x2baa00cc77107f6 0x643a8418188a2 0x13fc3ef87e50302) (w 0x2a4c4c289968033 0x94c33e435d8872 0x216c19c829904ae 0x265214cc6910cf6))))) (q (q (q (q (w 0x1ed401f82531402 0x11243ef403f90b6 0xfc14c466f89fe 0x1f6c348867b0c6a) (w 0x6043a881690fce 0x13fc3ef80190256 0x19bc36587d7062a 0x1fac3f2819d0fb2)) (q (w 0xcc0cd403f8fda 0x60620a80c5159a 0x275408280ff06c9 0x127c236818081ff) (w 0xfc36f84c90996 0x1f640b480190cde 0x1f7c3f287eb033a 0x36a00cc3fb09fe))) (q (q (w 0xc543eb403f800e 0x6600c87ba82d3 0x643f085270fd5 0x60613589648033) (w 0x13ec27e83bf0051 0x26ec3f14029836e 0x1b4c442889d0c0a 0x642d78b130daa)) (q (w 0x17428983968337 0x26ec46b87e306da 0x21f444e83d11292 0x1f9c3ed86d30dae) (w 0x11bc23a83fb0b5e 0x1ac214cc0190336 0x1ccc13585e1018a 0x11e43b8829914c6)))) (q (q (q (w 0x3b43ef87510336 0x643f285931322 0xe5e4ab84c486cb 0x1fa427fcaeb0fc9) (w 0x1b8443a466f8f76 0x1aa6092814e8cfb 0x1eec1b280270301 0x1ccc0b886610b42)) (q (w 0xa6423c8a630ee2 0x1f7c3a884a70336 0x19bc3c6844908ae 0x9e3f687e90032) (w 0x19f20c0c37915e5 0x19ba0cdc4a701ce 0x19863f483658892 0x98e4ba82630e09))) (q (q (w 0x1f843f2859311fd 0x132a013c7e9004e 0x1674222466f9806 0x1643d946b1820e) (w 0x1aec0a746e180ba 0x3dc41046bb869a 0x10ea382c59508a2 0x10ee2ca8449082a)) (q (w 0x1ada3a5c16f029d 0x5bc008478d94f2 0xbe61c282f88023 0x167414081010555) (w 0x1c7e2fd871e8f23 0xd8a199c0d50665 0x10ec56686830162 0x1ee608282f88163))))))) (q (q (q (q (q (q (w 0x12244e547e3882a 0x3e007803e8913 0x16e201fc16515a5 0x21c05245b9948a) (w 0x112401980b0814b 0x41456a47eb882a 0x209637086ae9043 0x20b63728885137d)) (q (w 0x2dba417c24b0abd 0x196a424c4e70a2e 0x17242568b210762 0x13c423085e90b8e) (w 0x199430d889d0e36 0x3dc45545e98b5e 0xaec10d82409147 0xf7c53384408437))) (q (q (w 0xaee4ee81128483 0xaba220c161161d 0x166c0e981930496 0x13f430b83608327) (w 0x7541b181bb1163 0x31c27385070a0a 0x2c021b1c59b0c3e 0x26120ddc8b10376)) (q (w 0x754368804f0326 0x31c13c84e70376 0x64e1b1859b0c3e 0x2c27380c70375) (w 0x166c1c28b2e86c7 0x139c0c983630c3f 0x145c28a87d08327 0x52a0c9c19306c7)))) (q (q (q (w 0x157a28bc1250966 0x13e2368c5310742 0x43e248b1810a 0x26141008530918b) (w 0x30c067839e8a63 0x86613f82189193 0x236606180cf1051 0xa7217fc54b05fd)) (q (w 0x1182479c29b169e 0x1b1a11dc8750476 0x53a47ac481091a 0x165c53649158246) (w 0x247e2f88a5c923b 0x2c22493c04f144d 0x12ec3824957896e 0xcce06b83328e0b))) (q (q (w 0xae227ac5ef09e9 0xc8c09342b9820e 0xc8e20d8b06824f 0x122220dc453145d) (w 0xdfc05d4489882e 0x3fe2cc80fe8177 0x1c0a300c3790c01 0x166c29047038356)) (q (w 0x6ae0d585d48a43 0x224229bc5130a6d 0x3458045d582c2 0xc2e0fd830a9123) (w 0x1b9c2b6820b09dd 0x15d438b86f90e2a 0x258619082a68417 0xa324b2c5af0c09))))) (q (q (q (q (w 0xacc14d496f85ce 0x1ec09d42b3856a 0xca411c895d056b 0xc544de8b2892eb) (w 0xf34257498d82b2 0x21f454f8a7d0866 0xf0a1e6c0e710fe 0x5e44e281190092)) (q (w 0xf0e07b8015089e 0x15724d8c6e10f6d 0xe040a883eb0496 0x4840a54381820a) (w 0x6443c784da8297 0x21742f78453092a 0x197409c84f48abb 0x114c2f783b70aba))) (q (q (w 0xef41ba455d90ba 0x35409c875709ea 0x12542f7855d09c2 0x67a09cc85d08a6) (w 0x274c089419f8966 0x217a27ac05f142e 0x15763e9845315d6 0x259a32ec0f70231)) (q (w 0x53a3c7c16304b6 0x11aa05cc1510172 0xe8a0a7c125090a 0x2a52235c1ed1242) (w 0x1b7448b83e106ba 0x163413f888d128a 0x15744354485839e 0x2604027893a922f)))) (q (q (q (w 0x26141f0808f0496 0x245e48b884c811f 0x12841cc83f3112d 0x8ea1f9cb1b094a) (w 0x9d455c44a5894e 0x27ec42d4275859e 0xb3e0b380e704a6 0xfca42dc0e713f5)) (q (w 0x9d416f83d31806 0x1f5c16780e702ce 0x1f6c00c80270fb2 0x1f640b3885b0fce) (w 0x1862167c7d7004e 0x21f414f829b0082 0x39c447862b10fe 0xcf4129803c8c33))) (q (q (w 0x21fc347829f05be 0x9d43f3862b0c66 0x44400c80270fb2 0x9d63eb80e70c32) (w 0x1343f2890506e9 0xf1428b86b5009e 0x114c24884d9080a 0x1361998087000e)) (q (w 0x1fb4026849f1129 0x58c0ac87330ee2 0xb3c3f0827502aa 0x9c3ec80190fae) (w 0x1eec36587e48033 0x12643a884530032 0x1b2c0b487ec8033 0x1f9400c80270fb2)))))) (q (q (q (q (q (w 0x1f7a00cc7bb08a6 0x1e2a00cc0190cc2 0x1eea026c16105c2 0x11e432c416989fe) (w 0x5a213ac16105c2 0xa644bc416988ae 0x129c01387d902ce 0x2e7200cc0190fc2)) (q (w 0x643f64027974a 0x5a43a883650fbe 0x128420888cc8033 0xa661f784c882d3) (w 0x1712039c3df00e5 0xa7e23a84c50756 0x2e5a167c04703b1 0x23945ac42df81c6))) (q (q (w 0x83c12e43339196 0x1fa2107c5650ad6 0x284433340198032 0x101c1ec827686cb) (w 0x184053809f0776 0x199c00c4061810e 0xeee17d80188757 0xf160e880c70d35)) (q (w 0xd9a1ecc3e31705 0x2c1400943e3818e 0x2b7c21544998646 0x21f40d544ff891a) (w 0x284c35145178dca 0x1866194895c8ad7 0x196643b87a511c9 0x1986196815913b1)))) (q (q (q (w 0x10be0e7842f15ed 0x2c0234dc2f91601 0x3e417c46a38186 0x17c427b85dc8d6b) (w 0x2c0217dca6d05f6 0x119a27bc0d5018a 0x9140ec44678b5e 0x29a42b8896a8d97)) (q (w 0x12cc0a74733894e 0x184e40f8612829f 0x1d460c4849109b5 0xf9e0a683e70291) (w 0x40608481011601 0xa923b8c0fd1601 0x232a3c5c047008a 0x35c00c47a58b66))) (q (q (w 0x1f5e06887688f77 0x108439085310e5d 0x275c2fa87f50516 0xb6c13687ef175e) (w 0x139c2c98293051e 0x10a404a839b073a 0x14640d081b50032 0x882298c80109ce)) (q (w 0x186c29887d98852 0x16bc5f189a30e52 0x17d440087f51006 0x275c54787f30be2) (w 0x1f663ec89d68a63 0x14c45478b0d13ad 0x14c422b80008a63 0x1fcc4eb87d9036a))))) (q (q (q (q (w 0x13ec1b8854e8a63 0x6f428a84e70442 0x157c1f48628837b 0x27423ecc1fb14a6) (w 0x13c0a847db8b26 0x275c22485308fbf 0x89c54345318f7a 0x139c55541d583aa)) (q (w 0x2a3a3f0c515044f 0x1f9619884c10bf6 0x139c2c986d10c39 0x64c0de81fd03f6) (w 0x2bfc1ae802683fb 0x145427381cf11fa 0x2c02368c7c506bb 0x2bf42e6861d1556))) (q (q (w 0x105405d855f03f6 0xd7422488730c3e 0x164c27385150326 0x1f9400086d08177) (w 0x1c8457680bb0326 0x14c43f2851509ce 0x14c41ae87be8177 0x7f41cf40bb8176)) (q (w 0x26141cd8a870dde 0x2c28a84e70abe 0x26020feca8f0be2 0x1564125890503aa) (w 0x275c22481fd03a6 0x1454242842e83a7 0x1454273872103a6 0x17ea05dc5310176)))) (q (q (q (w 0x15cc52c41d38002 0x42f7883283ab 0x10be22987c683fb 0x1574426448593ae) (w 0x2ee05d84848ae7 0x2ea2e6c66914b1 0x9a05dc53106ba 0xa942c686dd0872)) (q (w 0x25140e78593054e 0x941b340278a32 0x295c08180fd062e 0x1464013800b0b1a) (w 0x9c12589850dba 0x94079424b8a32 0x9c00580fd062e 0xa8a013c5930a32))) (q (q (w 0x223401340f38a26 0x73c1258913132e 0x35c3b940278a32 0x129c1fd888908f2) (w 0x200c2d784490fe6 0x200405d87f70a6a 0x195a07ec0270fea 0x227432985b3094a)) (q (w 0x196c36a86d3110a 0x129c2d786010992 0x178427b424b87f6 0xa8e28c85fb04d6) (w 0x59439a831792e6 0x222423784750496 0x1d4c3a683fb0ee6 0xd6428c859301da)))))))) (q (q (q (q (q (q (q (w 0x2ec3fb85350ff6 0x20042d780fd0032 0x9c40187f5094e 0x92e22487f281fb) (w 0x1c2a07ec02701fa 0x1741b6883b0d42 0x164c4f3435d8a26 0x252a21cc51906cf)) (q (w 0x17c0b28a970e56 0x11d43b982a30e6a 0x129c444847908de 0x3942d288030b5e) (w 0x14d43fd835901c2 0x2004076875301fa 0x1fdc28985930a32 0x9c3fa83fb0176))) (q (q (w 0xf8a07ec0270496 0x178428283e381b2 0x15b439a855104a2 0xf4a252ca6f0aca) (w 0x94c2b08537162e 0x7441f145318a72 0x271c2a88505081a 0x1fec1ac84a50a62)) (q (w 0x1b4c1e8889d0a26 0x129c26486d90df2 0x1b3c41243e387f6 0x1b9445980f302d2) (w 0x21f420983d10daa 0x129c1fd84c90da6 0xe6458e843681e7 0xe3c079836b08e2)))) (q (q (q (w 0x25241f183770726 0x1b4c36b887d07a2 0x200c3b984a70992 0x14642c9800101ae) (w 0x1fdc28987fb06b2 0x1d4c0b383fb0176 0x3ce013819d0fde 0x92a0b4ca4303e1)) (q (w 0x1fd407e80ed01e6 0x114c01385190b26 0x18d44d54027926e 0x3f65cc80b681e7) (w 0x2852125c40509c1 0x9c3de439387aa 0x1296013896287c7 0x14c647d85f50f7d))) (q (q (w 0x2d6c37d8037016d 0x1c6c38b861b0df2 0x251428887d51236 0x14c416d87cd0e9e) (w 0xf8c2c984a50032 0x2de29a82c5004e 0x1f220cbc00b032d 0x2de01380bb016e)) (q (w 0x2dc162c4590e9d 0x173414640b7804e 0x116616d85790ae2 0x3f20eac1d50519) (w 0x14d416d851316b6 0x1f143ea87c10f9a 0x18d430d86f912ae 0x1f52252c71b0e2e))))) (q (q (q (q (w 0x1f2416d84a51236 0x9c05d85930a62 0x286a05bc0b707c6 0xf8c54282790206) (w 0x94c07e44a5804e 0x173622989028a63 0x2de25280b70031 0x15742f987dd0f89)) (q (w 0x2de01380bb016e 0x1a6a192c3251411 0xa0428044a58202 0xfca140c101094a) (w 0x1b7c2d9856d17e2 0x18c431a88850df2 0xcfa280c1670c5a 0x1b7c348861b0a62))) (q (q (w 0x59c0888b1d07e6 0x14c629a835d05b6 0xfcc19f85b317e5 0x186c46786890e36) (w 0xb6c0b3866d121e 0x1a6e25e844487e7 0x2222350c04d0edd 0x16bc019846d0e6e)) (q (w 0x26443ea828107f6 0x1f4c29a8449082a 0x41c1ef46d18f92 0x264414080331672) (w 0x1b442c98449082a 0xa061f180270176 0x9e449683250ccd 0xf7e1938a40864b)))) (q (q (q (w 0x554265847912f9 0x1b7629a8a368da3 0x26e2377c5f30f89 0x1f542d7888908f2) (w 0x1bee1fd85350986 0xfcc2988b2d0a01 0xfce1fd85130a6a 0x11bc43e83d111ad)) (q (w 0x222438784750a03 0x130c3ea85af1236 0xfec29a87c10f9a 0x2a02298c74f0f8a) (w 0x1cc4193878d01aa 0x1cae3a7815502ca 0x1b4c444853f0a01 0x130c3ea84c90b5e))) (q (q (w 0xfec29a87c10f9a 0xb9c3b7872b0f8a 0xfcc3df85310592 0xf8c37d874f06ba) (w 0x14d43e287c10f9a 0x1f2414086ef0fa6 0x1dba1f9c0270176 0x1f4c026850181ae)) (q (w 0x14c63e287c90be6 0x1efc19283271515 0x9e400585930a62 0x2ec14083f30032) (w 0x2dc3e383e3004e 0x63c0194027804e 0x2ee2fa8bac816f 0x10a40c7caeb0fa9)))))) (q (q (q (q (q (w 0x74e14381d28503 0x1d1a192c4a10729 0x3b43b581650546 0xe5642785930a32) (w 0x15402f859103dd 0x72c12f81e687c7 0x14c6224818e87e7 0x10ee1bf84bd0875)) (q (w 0x14d437288851415 0x1054224842a8a7f 0x262c23885d48b23 0x18cc31a868f0dbe) (w 0x6406b8785154e 0xcc40b381d30c02 0x2bc433829706b2 0x1dac0738453109e))) (q (q (w 0x14c4420818f08ae 0x11e419b41d3804e 0x35c2138785022a 0x291c0974427850e) (w 0xdac43f887d0d4a 0x45451d862b0c62 0xa5c1ac8601153a 0xe543c2412f81ce)) (q (w 0x641ae812f02b6 0x21040738867084e 0xf8c2f880270a62 0x1f542d084570ed6) (w 0x114c42783fb0a26 0x230440b8535031e 0x88442b80af03a6 0x15aa057c02d0502)))) (q (q (q (w 0x13ec110837115d2 0x15445e1418f89ce 0x9c2c987210612 0x1bd428b86f283a7) (w 0xc2656888d68503 0x22142a085b304b9 0x8c418486bd0dca 0xd74140856d0aca)) (q (w 0x23ca118c5350a26 0x196c32681111102 0x1804137829706b2 0x63a140c05901ce) (w 0x25745a8418f836a 0xf8e12d88de872b 0x109e075837b086d 0xe5e23785b1072d))) (q (q (w 0x14642e084c106cd 0x179c0fa872886cf 0x2a3427d85510342 0x14cc29a875f09ce) (w 0x129c013826f0b5e 0x1d412c821683eb 0x190c307816b0346 0x15341cc88e50992)) (q (w 0x21f41e888cf084e 0x1c5c38c847908ea 0x119c2e388890e1e 0xa5c1ac839703ea) (w 0x16bc2538763004e 0x9442b4407587f6 0x154c0b886f3069a 0xd6418688e507a2))))) (q (q (q (q (w 0x2a320fac763052e 0x9443af834d105e 0x154c2b285690a26 0x85e1fd80af0792) (w 0x190c2aa82550ad1 0x132410b83991196 0x1c9c37c88cf0da2 0x11d40fa88750e4a)) (q (w 0xa5c1ac888908de 0x16bc2538763004e 0x1d2419883fb015e 0x2a3447b86d283eb) (w 0x14d42e1875f098a 0xb9416982e703ea 0x16bc25380750592 0x1d619883fb015e))) (q (q (w 0x179c39388cf1625 0x170c3af8a8d0aa2 0x7d62d784a70a6a 0x1d2210bc1b50ad5) (w 0x956444847901ae 0xfec1b380750032 0x16bc253851903ea 0x14d412a41f5815e)) (q (w 0x1f5c25385af07f6 0x26443ad819d015e 0x2bac229875d0a32 0x114c1b3875c84ab) (w 0x253c1e7436795d6 0x1c843cc887709c6 0x15442b086e5113a 0x1fc436a86d304ae)))) (q (q (q (w 0x129c18a84c9066a 0x144c06b89e5015e 0x9c14b835907f6 0x14644c8875b0ec6) (w 0x1d5457584530eba 0x175c574425584aa 0x6d410b837109f6 0x9543af84e715ba)) (q (w 0x95657589730a32 0x26443ad807506cd 0x2bac229875d0a32 0x95400c80010ed2) (w 0x1d628c89910eb6 0x13da12ac0d51601 0x3b41b343358f72 0xd9e19885190b26))) (q (q (w 0x284c3cc81a1075d 0x1c84372889d09c6 0x15542a986d50da6 0xb343f884c90aa2) (w 0xfec289874913ca 0x35c18a84a70ebe 0x4057875d042e 0x1da43ad84530592)) (q (w 0x3b44c88aeb00ea 0x9c14b83590b26 0x1e9210bc3670a32 0x82c32c43678ca6) (w 0xd9c387889d0e02 0x15542a9872109c6 0x11bc23a83930aa2 0xd641fd85131112))))))) (q (q (q (q (q (q (w 0x16bc013826f052e 0x1da2105c535094e 0x17d40ce875d03ea 0x25cc03a87550eb6) (w 0x164c10b80ed1322 0xc543e740758a32 0x7d616d8027015e 0x85e2dd82830e5d)) (q (w 0xe8c10382430a0d 0xf2607c8b008487 0x1b021e7c0750f8d 0xf3c16283cf0bea) (w 0x2adc3e442c580ea 0x145e03a874e88cf 0x9c05783150f7d 0x17ca298c2c500ea))) (q (q (w 0x8444bd45418a2a 0xf261e489d48423 0x1f3a2b4c0d10a2d 0x15a400c85c385b6) (w 0xf3c5a98573004e 0x1efc05785170a62 0x2752162c075058a 0x1efa1e4c3c901e2)) (q (w 0x10c0a443cf80ea 0x228c06082bd1602 0x10e0bb80f7138a 0xaf630d871b1235) (w 0x10c00c826f051a 0x5dc382834d0592 0x26e2021c451004e 0x11c2f1453192aa)))) (q (q (q (w 0x30458083850f72 0xf2424f85310032 0x5dc07b88a3138a 0xc3441785318016) (w 0xb1422880750b26 0x11d444283668ad3 0x1bd4292855308de 0x15b446d844311de)) (q (w 0xfec29a85af0dba 0xc6c1e4849f04a2 0x5dc07b8531138a 0x164c2b4804315ea) (w 0x2c03a829706b2 0x1444162802708a2 0x3dc18f4043826a 0x1f24228804306fe))) (q (q (w 0x2bc22889d700ea 0x10e03a891f0fa6 0x1d42c98a6d0fa5 0x5aa09ac457079e) (w 0x15b426488e504b2 0x227437c88cf10ea 0xd9c38787170e32 0x19042aa84a70b5e)) (q (w 0xe4c29285530ca2 0x11d4477829706b2 0x129c444847908de 0xfec05785af004e) (w 0x4d42898535058a 0xf3c02180750f8a 0x115c4eb80750f92 0x4d62f881be8087))))) (q (q (q (q (w 0x10e03a80430e9d 0x10a0b5c0750f91 0x1f242e082c50fca 0x1344dc41bf80ea) (w 0x145c02182c500ea 0x164c0764043837e 0x1360b585150a2e 0x10e02180750fa5)) (q (w 0x33c06186b51601 0x13ac37740ed882a 0x10c026807501da 0x10e03a874f08ae) (w 0xe92026c8930ac5 0xc54399400d801a 0x3b65a187d280eb 0x31c06c8aeb0d09))) (q (q (w 0x1f4c35087c882d7 0x1a520dfc6ef0f7e 0x129c4da876f07f6 0x1f4c05785af0f8a) (w 0x145457581bf026a 0x1f8c06b8aeb0f8e 0x4d62c985a902d6 0x1dbc29a8159115d)) (q (w 0x5ae3df87c9134a 0x3b60b580ed0f7d 0x2bc2fa85af01ae 0x275c53285a70ae6) (w 0xa5c2c981350982 0x645758043004e 0x9c14b80ec826b 0x16bc2488aeb0086)))) (q (q (q (w 0x13042478573015e 0x1cbc100846482d7 0x2c04150827d03ae 0x139c01382970b26) (w 0x2f419741bf8a2a 0x6bc0df8aa10706 0x1f8404a8423010a 0x13540b584e70a2a)) (q (w 0x2bac01382970b26 0x2f6247848d0902 0xa5c05785af01d9 0x15cc5758043004e) (w 0x123c2488ab70982 0x4c44840bd817a 0x164c55d80bc81db 0x5ae57587c7017b))) (q (q (w 0x1dbc4b2815b13dd 0x2bc06b816b0f92 0x10c17d87d313ae 0x2c20b5c46d15d6) (w 0x1f1407680d9097a 0x17ec2f98487092e 0x31c575816b017a 0x164c00585a713ae)) (q (w 0x1d205ec019026a 0x3b203ac0e702ce 0x61c1254017802e 0x26744f6801681db) (w 0x15ea076c18701da 0x1fc209ac4ed0dd2 0x2914357816b8aa6 0x75e21780bc837f)))))) (q (q (q (q (q (w 0x2d92125c4e70ec9 0x31c5098b0103a2 0x2e144a9825981b2 0xb16128866084fb) (w 0xb142f080c71601 0x2e4439d827d0366 0x75c28c80af062a 0x642c980d70ef2)) (q (w 0x20cc073880b0f42 0x10c05e84530892 0x18b419641b3804e 0x2f4229843883af) (w 0x2f422987c70366 0x9f628c87c68367 0x23e285808f0a0d 0x63e00c818f0179))) (q (q (w 0x36406381d11601 0x199c12c42c596ca 0xcca12cc00b07e6 0x2594174847b08e6) (w 0x22741e887171366 0xac427786e30dd2 0xd64162820709c6 0x144c2d7800b052e)) (q (w 0x2cdc4b242c58a6a 0x2e1a17dc5af1366 0x1c5437384ef09c6 0x11ac02a8a9705f6) (w 0x80411581cb04be 0x9640d081ad058a 0x63c42185130a6a 0x1f6c40a80af0f8e)))) (q (q (q (w 0x1eec3bc827d0b4a 0x9c14b83590b26 0x640d988470662 0x112441941b3885a) (w 0x6ce05e81b304fb 0x6ce0d984530179 0x23c2162ca030179 0x5c411c834d13b6)) (q (w 0x1ddc0ad8b3a85f7 0x20fc41a81a101ae 0x674224818f04b2 0x10c2c982c50a32) (w 0xb1600c81b3017a 0x138c27780cb0dc5 0x14d41c985510e42 0x9c02183fb0a26))) (q (q (w 0x9640d080af0366 0x164c00c82c50a32 0xfec0ad82c084b3 0x2222160c3c50f06) (w 0x1ccc18d8319057e 0x56c23c8a9d0c02 0x16bc12c877b07f6 0x63c06b84a70582)) (q (w 0xd6428c819d015e 0x9c0738019052e 0x63e0d98043058a 0x32c36989eb0a01) (w 0x1f6c05787d3094e 0x63c0d982c50032 0x1cb212cc0270086 0x5540ad81651176))))) (q (q (q (q (w 0x39c19b803e8583 0x6cc02182c5004e 0xc7c4348730863f 0x2f412c85a10016) (w 0xb043178019031e 0x15043e985a10016 0x2f402182c504b2 0xb0600c818f0366)) (q (w 0x2ba18fc18f0edd 0xc3401380e70e66 0xc7c23c815b0582 0xb1412c85410fa6) (w 0x35c0c781b30086 0x16c444440d78032 0x7120c7c4a108de 0x4c00641c581c6))) (q (q (w 0xa5c1ac85d4801b 0x18cc34787cd0f7e 0x1b8408a86350dbe 0xa5c1ac887f0f36) (w 0x10c07381b313c6 0x1eec3b780d7004e 0x18ac55340138c96 0xa5c1ac86af0026)) (q (w 0x35c3df80270086 0x4e3dd876f0f9a 0x96625084711535 0x4c23b8075015d) (w 0x1efc3b7860104b2 0x1eec4f1802701ce 0x1f140d9804301ae 0x27fa009c0bd0892)))) (q (q (q (w 0x202403ac0cb094e 0x1f0c25488708583 0x1a1c36983f50992 0x1c32162c29706b2) (w 0x11dc1b587b70dc2 0x21c412b8253059a 0xa5c1ac89671032 0x27c443f87b50a26)) (q (w 0xfec162889d0f32 0xdb43cb431f862a 0x1a4c370837d022a 0x27dc46783f50d5e) (w 0xc7c345868f1292 0x22743da89f10f32 0x144c1fd82c510fe 0xd6403a88351072))) (q (q (w 0x1dda162c315052e 0x278c16082c500ea 0x2f402180270892 0x14643dd80d70366) (w 0x2f412580af0026 0x4e00985190032 0x15440138663015d 0x2f60ce87c480eb)) (q (w 0x40138ae51012 0x10c0868013050e 0xa1c00080bc81af 0x676021810d0026) (w 0x2e320d9c2d905e5 0xe1c34681a70df2 0x8dc36d424b8672 0x8de165803d045a))))))))) (q (q (q (q (q (q (q (q (w 0xfec289824b05ae 0x20240b383151272 0x35c06f80e3033a 0x20e4137829706b2) (w 0xa1c0008027106a 0x35e021810d0026 0x35c0cec4531065 0x10c08682870002)) (q (w 0x40ce40d78026 0x10c0868013050e 0x92e1d6837c833b 0x262c4f886970caa) (w 0x1e641fd851303e2 0x20240b383150366 0x20e42e0829706b2 0x9c00982870002))) (q (q (w 0x67405e8043021a 0x1a9446786870e52 0x19dc33c887f0cf6 0xa1c000883501ae) (w 0x2bc021810d0026 0xa2c1248b6c817b 0x85a06bc55f15ea 0x81c0e8839f0832)) (q (w 0x35c1f08559120a 0x164c3e28849036e 0x2a3428a84e70f3a 0x405e84531066) (w 0x10c0868013050e 0xd840e887c4833b 0x15644828207042e 0x20cc546879d07c2)))) (q (q (q (w 0x4c143800108a6 0x278430b8043021a 0x88420f84e70a2a 0x231210bc0bd033a) (w 0x10c0868013050e 0xb06100855e8443 0xb041d18b870485 0x6744f082170442)) (q (w 0x14542298833151a 0x164c3ce80bd09ce 0x43400982870002 0x92a05ec4490086) (w 0x13240b489f10d3a 0x1a1c39483d31312 0xb5c12986a5119e 0x19e443f867b0596))) (q (q (w 0x25c447688f90cee 0xfec137829706b2 0x14320cec31502ce 0x85e02e8117139a) (w 0x164401987b906c1 0x88605e800b082a 0x88441c85130339 0xa1c0008027015e)) (q (w 0x314021810d0026 0x2f4360419d8936 0x202420a83348443 0xa1c000819d0497) (w 0x2f4021810d0026 0x1d5c06a8a54833b 0x2f42f883010eb2 0x8dc4c342c18936))))) (q (q (q (q (w 0x202401d83150a26 0x2c0401b87e31072 0xa1c000802704de 0x3140098043021a) (w 0xb040ce80af017a 0x2d843e2403b89d6 0x1c019858b082a 0x43400982870002)) (q (w 0x261a11bc0bd0086 0x8dc01d42c5862a 0xb040ce81c30936 0x59c125403b89d6) (w 0xa1c00082c10076 0x2f4021810d0026 0x2bac3b7403b89d6 0x67605e804302b6))) (q (q (w 0x8de2438497002d 0x92e05e859314d9 0x20243bb83150365 0x14241bb8a068583) (w 0xcc24f83691602 0x10ec11b87eb0b22 0x2bc16084150f72 0x9c2c9819d0496)) (q (w 0x10c08682870002 0xec00980bd0016 0x6cc19a87788077 0x7f40578415062a) (w 0xec11085ef102a 0xa1c021810d004e 0xee05e85c10026 0x8842f789d71085)))) (q (q (q (w 0x17c4233419d817a 0x4a0fec0bd15d6 0x10c01383150366 0xbe406e88828367) (w 0x2f40d9877b09ee 0xa1c0008835082a 0x6740b3810d0026 0x9c40683150086)) (q (w 0x2f44eb81fd015e 0x5641a1403b8076 0x67657587d2817b 0x6ce2d7867f15c9) (w 0x1431c811f1255 0x4c406f80e30036 0x18f408b81110266 0xb9c23c866d0c66))) (q (q (w 0x9bc14b835912de 0x10c0ad8013004e 0x12340428a20800b 0x193c3f58a250902) (w 0x6bc00585930b6e 0x239200dc4b7082a 0x2f4404411f8aa6 0x246c41a8ab70bea)) (q (w 0x25bc30d871b0036 0xb9c021802704de 0x164200dc0af0026 0x172c4df836908da) (w 0x1ba417385350a26 0x25bc30d871b0cd6 0x4c137803b0ae6 0x12ec45840bd804e)))))) (q (q (q (q (q (w 0x14543f0853301fe 0x2f442185c709ce 0x1e8430d871b05ce 0x25bc057843b0b5e) (w 0x9c137803b0ae6 0x15cc00d88330026 0x114c13e401b8076 0x1441f401b8036)) (q (w 0x67205ec01b0076 0x2f401d80050892 0x10ec05b40058036 0x1dba00dc4150892) (w 0x11243dc8b01018a 0x6c3b740b7882a 0x6e2248aeb016e 0x72c12f8bb107e5))) (q (q (w 0x1400d40b783f6 0x2f65d080ae8037 0x1f1428c80b70729 0x143bb879d050e) (w 0x2a3c00d80130bea 0x2f441f41338bea 0x202400980270076 0x4a05ec01b0266)) (q (w 0x239c578413383ea 0x2bc2d783151652 0xec41f8a8d0aa2 0x20cc01380430026) (w 0x1f120cec01b017a 0x31435641af8036 0x164c014808f03a2 0x2f428a84e70076)))) (q (q (q (w 0x2024002877702e2 0x6760d7801b033a 0x6be0b382db061d 0x143bb83170f89) (w 0x20cc0b287390076 0x1600d8043017a 0x7d62e3866910f5 0xc6c2aa83d516b1)) (q (w 0xf43cb860883fb 0x7d417282d30f6e 0xd74137829706b2 0x144c29a85af03fa) (w 0x104494422187f6 0x16408a85030c56 0x14110804181c6 0x9c009826f015e))) (q (q (w 0x10c41c803b107e 0x144c05e883307f6 0x1600d819d106a 0x9bc10b8281025d) (w 0x2ba00dc0e7153a 0x2f600285250726 0xdac4c4853f0da9 0x6a097c51308ea)) (q (w 0x140098027017a 0x4bc1fd85130a6a 0x17d41ab401b8086 0xb2416d8811025f) (w 0x1f340cec1f50026 0x4c0138529108e 0x92e2d883cc8443 0x2b8c4d9836b0ae2))))) (q (q (q (q (w 0x18ac4878885105a 0x14d414b83590c5a 0x9f607381110a26 0x21fc14e82330079) (w 0xc44181110c56 0xfc41b3400384de 0x2d1c02084350d9e 0x8cc58c899506f6)) (q (w 0x21f453e829d0356 0x18ac372888510fe 0x39c14b83590c5a 0x9bc10b85130a6a) (w 0xb9416980030222 0x39c00d822104fa 0x2c0138043000a 0x275a001c5350026))) (q (q (w 0x7ec5b2401b88a6 0xa1c01d8007037a 0x10b428a82a10026 0xa5c2c984e7000a) (w 0x129c45c4041804e 0x9c28c80af0196 0x18220dec0050086 0x1f2454680410386)) (q (w 0x4c13783fb037a 0x14001802701ce 0x12143e440418086 0x1d4172860a842f) (w 0x18ac487889d10f6 0x23cc32481110c5a 0x8cc5b08507006e 0x164c53e829d0386)))) (q (q (q (w 0x39c216801304de 0x14640138043000a 0x9c073860709ce 0x10410b8043000a) (w 0x148c11040758006 0x39c36480128443 0x8ce0138043000a 0xb2416d812f1019)) (q (w 0x88403a88430466 0x4c0058041042e 0x67401340038006 0x10629485230026) (w 0x1f641d183e91229 0x23c06b830d003e 0x1d040cd8baf04d6 0x2a34057877f1022))) (q (q (w 0x211c0ad816702ca 0x1f3427385150082 0x10c013859310a6 0x2c002842d0076) (w 0x1afc0c0401f82aa 0x1c8c329846f1196 0x1b4c262829f0632 0x66c18d8a150e1e)) (q (w 0xd642d780cb094e 0x154405783fb052e 0x4c00f8515151a 0x10c0018005004e) (w 0x25741868908803f 0x146405780b70336 0x1f243bd880d0e7a 0x56c0b38165003e))))))) (q (q (q (q (q (q (w 0x2c0138013050e 0x7e02180050006 0x2b9c0d98561127d 0x16bc07382db0f52) (w 0x10447f880c8083 0x10c01380130b26 0x7c42180af000a 0x6e00d880a80eb)) (q (w 0x243c4b780c50ef1 0x74414e8b010ce6 0x17d4014808f0386 0x4c1378593175e) (w 0x14073842d0076 0x145427380270086 0x1040574029890a 0x1d4014801b011f))) (q (q (w 0x5540098027003e 0x6e02180050006 0x21ec0fa824b0cc9 0x7e14b835908b2) (w 0x2d9448d81c312b5 0x4cc40580b7015e 0x4c13782870b26 0x9c021800501ce)) (q (w 0x44a014c01b09d6 0x18cc151873b00be 0x2d940e1829d0cf2 0x202c3bc8973016e) (w 0x164c01482db05ce 0xec009826f050e 0x10c002802701ce 0x2ba014c01b09d6)))) (q (q (q (w 0xfec05e80758416 0x144c29a80050026 0x6c29a81f4816f 0x9c00980af0b5e) (w 0x1c0e08242817b 0x7ec1008559152a 0x2d94285850716c2 0x10b400982870b26)) (q (w 0x1a6206bc00b000a 0x31406b81d101aa 0x10405e82e70eea 0xa422980bb015e) (w 0x140138013016e 0xa600d84eb0086 0x1f1c1fd84c303a5 0x10b40218029129a))) (q (q (w 0x6c2898535000a 0x2f623a82308053 0x6c00280750025 0x24443e340758f9a) (w 0x2aba03ac59300ea 0xc6c01e88cb06f6 0xa7457185b312ca 0xf44353871714fa)) (q (w 0x1ba4208867b0c36 0x4d437686e30dd6 0x9bc14b835909da 0x16bc289853501ce) (w 0x4be17381f481af 0x35c1b4841b0eea 0x2bc2d780411022 0x10c01384530176))))) (q (q (q (q (w 0x6c29a80050026 0x1d401484e30b16 0x1be439489b68083 0x19f433b867b0b6a) (w 0x9941a6830d14fa 0xb94169877905f6 0xa5c1ac82c905ce 0x16bc423800b01ce)) (q (w 0x10440d284ae8177 0x1c0404b8a7d12be 0x1c3c33d861b07a2 0xdb405d891b0e36) (w 0x2bc2d780d706d6 0x9c137829706b2 0x1400181550026 0x161428985350086))) (q (q (w 0x211c01484e30b1a 0x6c03a80b70082 0xa4047880a8053 0x10c01380b70082) (w 0xa600d8013000a 0x13d4315836d012d 0x5c20287310576 0x67c2708191093e)) (q (w 0x144c07384910ea2 0x2bc2d7812f0ede 0x9c00985f508a6 0x10c002800302aa) (w 0x4cc3df801b0a6a 0x2222020c0290a32 0x63c2d784a7017a 0x594057853507f6)))) (q (q (q (w 0x1f3409980410f8e 0xa5c1ac80290a32 0xc009802701ce 0xe00d8043000a) (w 0x5943c182a30e89 0x15740de897302b6 0xc2b983fb0086 0xec00187d30076)) (q (w 0xb9410985c68007 0x4e2d78992800b 0x1f2a00dc5951265 0x1bc56740278006) (w 0x21421540299602 0x1061ce84928077 0x2592021c67b12d1 0x121c020406f910a))) (q (q (w 0x1d602e81128083 0x62042c3e5105d 0x5642ff408f8b7e 0x18a40a38974815f) (w 0x6205bc23904d2 0xa5400c40bb835a 0x35e1768018817b 0x62099c2f70031)) (q (w 0xa1c06d40d181a2 0x306060801881b7 0x62063c0c70031 0x9e400c40d981b2) (w 0x51e13d8018826b 0x7020c0c1b50031 0xc1400c418f850e 0x6b61818018833b)))))) (q (q (q (q (q (w 0x620d9c9af0031 0x284c00c41b592a6 0x7062ee8018837b 0x620e9c8690031) (w 0x219400c42019446 0x84e5a580188417 0x2d20dcc1b90031 0xa1c32240b5850e)) (q (w 0x88614388e2842f 0x2118c7950031 0xa1c3c94001850e 0x6ee0dd80188467) (w 0x62007c287001d 0xd9400c41938326 0x662b580188487 0x7ca11fc23f1545))) (q (q (w 0x105401d424b80be 0x20c19e403b888e 0x22140ea40838132 0x7dc21b4099921e) (w 0x75644e887d0f0e 0x12ac2f28a1f0421 0x840d441f78566 0x2214383853f12a2)) (q (w 0x9fc15441a98a6a 0xc4094211840e 0x9bc16c8ab884d3 0x9ee001883684f3) (w 0x11e430a427d907a 0x41c3ff428185ce 0x106420b800c850f 0x1460278050801b)))) (q (q (q (w 0xa5643e889d0e21 0x227443e84a70e21 0x183402d8656853f 0xa8e1fd87f08543) (w 0x186c2f4871b0ca5 0xc8c1c442b38b5e 0xe842ca844d0036 0xb64187401b8006)) (q (w 0xb0618a88188577 0x97c013c0270fa1 0xb2e25c8a1c84bf 0xb5e3d88ab1004d) (w 0xbb6013800b1561 0x2b6a0f9cb7103e5 0x3443b342f387b6 0x27d426842f78a4e))) (q (q (w 0x20a43308a35006e 0x13b401080c701b2 0x1ed414d857709de 0x564431829706b2) (w 0x2a9a14dc7bb0f02 0x2a9a17cc6790c66 0xa6a17dc6ed0c6a 0xc5417c82fb17a2)) (q (w 0x204c42a886d0f02 0x14cc41e87bb01ce 0xbdc29382ed1532 0x14dc17c81f68537) (w 0x248c25684ab1382 0x1c8c3728b230d8a 0x28ac1e981d70dee 0x259c16e82cd04a6))))) (q (q (q (q (w 0x39c14b835915b2 0x56442d8159062a 0x21b45e887bb0f02 0x1d9c431881310aa) (w 0xa6c2f780d1107a 0x216c56c41d785da 0x21b43c0831502b2 0xbb429387671026)) (q (w 0x9f40eb819d0592 0x85c42e419d81a2 0x21720fbc4c103af 0x149c0fb42178002) (w 0x1820cec19d04fa 0x2e2c4b4406182ea 0x7de18d887f113a 0x9c03380631051))) (q (q (w 0xb36128809f0537 0x9a0d8c1b1004d 0x73c01342138426 0x1ae0358026839f) (w 0xfd402e87970b71 0x18cc46781170222 0x8043b8808e85bb 0x7be0f78026811f)) (q (w 0x9a05dc0bb004d 0x3e408c820180ca 0xbde28d802685db 0x9a176c17705d9) (w 0x60401341d183a2 0x7960f280268303 0x9a0e5c1cb004d 0xc43042f996ce)))) (q (q (q (w 0xc0e001884485f7 0x1072182c0030ef9 0x3c6228800301e2 0xc07b82411145) (w 0x90620a859508a2 0x1e9a18bc00310bd 0x9c18b85f10006 0xc8e487887a863f)) (q (w 0x233c589824104f9 0x34449884790e32 0x3343be4241863e 0x1a8a120c0030482) (w 0xc7e22b80cf114e 0xa2197ca2d002d 0x124426f82770806 0x147c19781910972))) (q (q (w 0x1604067819f063e 0x62c55f85f511f6 0x115c0018241108a 0x22ac06780ee8053) (w 0x1aaa077c02908ae 0x3bc03280690186 0x9a014c029004e 0xa8c436406583d6)) (q (w 0x11e40ad895881df 0x7ae112889a8317 0x1d72112c37f002d 0x9a120c9e517ae) (w 0x9a069c13501a6 0x9de58081cd839a 0xa8e3c081590ecd 0x1d820d9c0bb0365)))))))) (q (q (q (q (q (q (w 0x7a4013431f8006 0x49e141812683d3 0xb2a141c0031039 0x61413142cb82fa) (w 0xcbe09a896084c7 0x6ea199c0030a41 0xb6c04c41bb8016 0xcd62d789a88133)) (q (w 0xf8a121c3490485 0x5ec35d43378802 0x24604883808673 0x9a132c265004d) (w 0x9ac013426784ce 0x76e0ed802684d7 0x9a130c261004d 0x77401341e383c6))) (q (q (w 0x7860f0802683bb 0x9a034c069004d 0x18c013406780ce 0x77e0ef802680c7) (w 0x9a0e3c1c7004d 0x6dc01341c98392 0x79e0f38026836f 0x13f2013c1ed004d)) (q (w 0x73c28541ed8302 0x73c152433d8b36 0x741474349864e 0x21c12a401d8226) (w 0x187413b409f813e 0x9de2cb8bf5054a 0x203a1abc08b0e95 0xd7600187610052)))) (q (q (q (w 0x8040ef88b71601 0x105448c41df80d2 0x2dc413580a886c3 0x444089815500aa) (w 0x39c147866d0c66 0x13c35b436584de 0x13e19e83211302 0xc8602783650ffd)) (q (w 0xd8441e81990736 0xed422a8767091a 0x6040d0854909ca 0x139c27c854509fa) (w 0x66622983710a22 0x44c52c838d0869 0x186c43e86330e36 0x39c4af86650cda))) (q (q (w 0xd9e43582db0ece 0x20bc159864700a1 0x18ec4c0855110da 0xd9c3ff859b067a) (w 0x21ac0cc826905b6 0x14cc2a281a10302 0xe6c27384f909fa 0xd8441e88630a22)) (q (w 0x1154413848d06e2 0x146229885d08a6 0x21720ccc3ff0e85 0x984527426988a6) (w 0x21b412d801286cf 0x12402580a30e86 0x139c1cd833d1302 0x1db43b340a386c6))))) (q (q (q (q (w 0x18ea1bec86b05b6 0x1ffc2cd80a315ea 0x1514272886b06fa 0x22c41da81ed0a66) (w 0x139c41e839b06c6 0x9a41ce848d06c2 0x28e1b8845308aa 0x13942a481a10641)) (q (w 0xed40f684fd0a8a 0x28c40983631162 0xd8441e87b10736 0x11543b3848d06e2) (w 0x9a4273839d08a6 0x2cf41e5847c8147 0x1be438d82570b62 0x56416d801f03ea))) (q (q (w 0xa3c409866b0c36 0x20f4431826f06ca 0x2845d1401f904e 0x2604024804b1026) (w 0x7c3ff833d009e 0x13942a481a110d6 0x7b427e85330a8a 0xe6c1b188b1076a)) (q (w 0xe743d88371074e 0x9a4051815509ce 0xdc41b084c10ece 0x1442298455091a) (w 0xd8c57c8290803f 0x171c42a853309ce 0x13ea025c5af1236 0xb0a028c4e706c6)))) (q (q (q (w 0xa94155830d0b1a 0x166c0e7828901ba 0xa92051c89d10fa 0x2a0a084c1cd0212) (w 0x1ce2ce841500e6 0x2642058c0d50161 0x3ec039425785ee 0x89e1b1822680e7)) (q (w 0x168a134c0330465 0x80445f428985ee 0xb0e17b89448523 0x2a0a190c41514e1) (w 0x9a022c0450092 0x86615282ab0432 0x1eba19ec1c7040d 0xc0c4254365839e))) (q (q (w 0xe0616987aa86fb 0x1921c3c06314a1 0x86c0f342198432 0x24c0a94389854e) (w 0x81c05d81ee871b 0x1b2023c1c9008e 0x11c0f341c9804a 0x151c0d884fa808f)) (q (w 0x8040348b008363 0x87411181ee80d3 0x3d40ef81188447 0x6b60d681b283bf) (w 0x8520d9cbf30731 0x19c050420d841a 0x22400b40a180f2 0x22605280a700fa)))))) (q (q (q (q (q (w 0x2962028403002d 0x32458040898112 0x19e0338b00814f 0x2aa2064c26b16fd) (w 0x8560c4835504be 0xf7411483b9080d 0x462114c07b0152 0x99c054439380d2)) (q (w 0x2cd21cac16f00f6 0xe140e88063020a 0x15e1bd80568733 0xdee325879b0f65) (w 0x1ca031c06300cd 0x1f41c340678896 0x1ce06a80171602 0xcb21cfc39909ed))) (q (q (w 0x241c580432d8ffa 0xc9c08441018202 0xe860e3899e8213 0xa94104827f0679) (w 0xbec43642a98552 0x5ae254816a867b 0x1fe21d1c7f1179e 0x5b432e43a58006)) (q (w 0x1a4430d85fe82db 0x1ca411680428773 0x12a42ab85ed11d6 0x14bc4684043862a) (w 0xfbc02186cd0992 0xc5432a847f0952 0x2dc41fe8a328087 0x2b1427b422d8e86)))) (q (q (q (w 0x10c1d38807078b 0x209c431812b0b82 0x1d9c4368167082a 0x1ac2021c599019a) (w 0xe641164225844a 0x35432a8b010952 0x218c09585c1074e 0xf260668767104e)) (q (w 0x3141e488070449 0x217402187ff0916 0x3343b38167082a 0xe7c42e404390da) (w 0x10c251822d044b 0x21b4066876702ce 0xf261fd89c88087 0xddc36f80f31505))) (q (q (w 0x3ce1fd83c90992 0xda424f84490b2a 0xc7c0b380cd063e 0x1fac2c883c9819a) (w 0x2014005846d0086 0xb7434740438086 0x6521e5c1610582 0x65634886350c36)) (q (w 0x9c437081b313f1 0x1da138c6af04e6 0x4444858621015a 0x18d431f83b903e2) (w 0x1b7c02c805d0d22 0x2c0c0b084c91466 0x24d202cc3fb05b2 0x12a40b4807784e2))))) (q (q (w 0x218c216890100b2 0x5a60b082d9104e 0x30c58086b510b9 0x251c3ff4273882a) (w 0x218c02c83cb093e 0x9cc3b382d9104e 0x1e0443681690066 0x1e0423b8471082a)) (w 0xb4c04308da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537709519003701),(1,2040039),(2,114859316620756203868667949),(5,163),(6,14161658060),(7,85772108619829),(8,67103315912816914985099409),(9,38388006945207401125904416),(10,123709488152729),(11,14631420108),(12,8560320693825529217076),(13,136904298946775),(14,93097618525725993520513029),(15,125909182652621),(17,15385039450175134900229),(19,127555161342088),(20,16711688345),(22,1351806),(23,70126146921143557438939268),(25,120960776290437),(29,8449622216636043550926),(30,3910970977696532979718),(31,1261061223655587857),(32,140754468765915),(33,76472490897695464460132405),(34,1108004270018470023),(35,70124560519167617329586228),(37,7708078295413758339244232173592626),(38,2576140871672402891056360156561430),(39,4706091024657542326580500145471650),(40,129757876101284),(43,1477237858220777479),(44,21103644608692306741739965123565690905),(45,1720444882952609847),(48,8264934064328472141959),(49,9799082121),(50,127554490237064),(51,1035946124547383449),(52,10268852361),(53,10268844169),(55,1878070871991296092),(57,65894058020277164241469585),(58,153933305790469),(59,436940173223039143169093664526724642373657),(64,1135030266232430748),(65,435606627913749038533710390117724133138440),(66,16040845503),(68,557138910629564697202163515527),(71,1121500773101895732),(72,69521425950598187573313671),(74,9298203974172413624516),(75,124826276771591381934350340),(76,1878069771338522677),(79,53198639728292686321516680),(80,7674566196924947480709),(81,15238051037011849756759),(82,123709689569425),(83,86321931632774),(87,96725429056282854917644313),(88,1121518367435669661),(90,75566940541927565508919349),(91,544756488549490770724594622609),(92,999903581619511438),(93,11611185204),(94,103366039732276),(95,136349979189382),(96,10268860468),(99,1204276),(100,869299194304897169),(101,1022608598670229528097451335705),(104,1253428),(105,118209782014004),(107,106115557187636),(108,1089588),(109,702645114552483893),(118,77379554481080116186423441),(119,9150080509851571044384),(120,136903627317395),(121,4990007617578882372524275430326297),(126,419274401176634167214013700959865403719705),(127,8523395679932774629508),(128,9076766462650870710404),(132,118210453495943),(143,2576140874392338474293129160089644),(147,139101174456467),(151,4612235516959246426141),(153,106115557072948),(154,12282388532),(156,139103657795741),(163,12550823988),(165,68010268414839232853581966),(167,1126023616599310493),(180,76473708644013107678027829),(181,4685909887871848267808),(182,972895727549358216),(192,15369281588),(197,37783433305404295186980889),(199,1026915284114505781),(200,9445746396616225054880),(201,127008962437172),(202,1072130429711301582010410311705),(203,127008694263961),(204,16644178001),(205,38388006895679900456771609),(206,1139536065151549495),(207,1153045214363582624),(212,69288544843963920460381197706117611549),(213,881516675039932465394288345092),(214,139100503253044),(215,38388006895667805359087641),(216,1139538264443338925),(217,262470492037476332793661702193),(218,1139514621251829812),(219,15369281669),(220,9335097462319832473652),(221,8560320698770512724020),(222,124807187562548),(223,65799361919845607571282826844671819808),(224,9445872512250003554356),(226,10846933238612106616855),(227,12282355879),(228,83572548509830),(229,15503581351),(230,12282290311),(231,15503646887),(232,15503515783),(233,1153027618351751220),(234,1022608598670229526448183894038),(235,1139547051609743413),(236,1035927981531652230),(237,11879637157),(238,15637815463),(239,9076847541737814753433),(240,11879620745),(241,15637815461),(242,96768164659336),(243,127555161342116),(244,1044931881714614408),(245,38387896201690914952224790),(246,1044961022799544372),(247,127555161325704),(248,122113314269300151913193504),(249,10331293653151720349713),(250,4612235516959581986869),(251,15237582629110666403887),(252,8560329707622524969126),(254,38387896264764401157333039),(255,1441187618913198097),(256,10268778631),(257,1387177408263913501),(258,67707446749699107198189704),(259,102266259734690),(261,135802303840308),(262,1657381842846195757),(263,7464199112992829002551229451452432),(264,74355948493302104738513046),(265,125906699345972),(266,9445746381771072880797),(267,1139547055367839797),(268,9076843019995104592008),(269,105016045478050),(271,9076811514592278274198),(272,1139494274447351832),(273,130307698565256),(274,136353871536273),(275,15504023685),(276,4543725269871864853119043906969736),(278,9150233632238901395481),(280,109412279697460),(281,702645114888028213),(282,1396146124410445839),(283,16980353230),(284,106115691282594),(285,1720444885033271343),(286,129359121261711106125381646),(287,633883637795498102418650144918),(288,1008892088639037473),(289,636364051456599903866868269108),(293,153933574250513),(298,10537287814),(299,16711983319),(300,3579078225696647258134),(302,32038895664264827462058000),(303,12953460911),(304,11879702673),(305,9445602261083559796881),(306,12953460909),(307,11879686289),(308,66498890018086140991692853),(309,12953460881),(312,144294678971646624732517042866249890267161),(314,4612122911576070422557),(315,9224493537627877851268),(316,19647332212729982784610326),(317,16711860310),(318,1753174),(320,1878069770600226845),(321,136904097587406),(322,16712130614),(323,136353871487030),(324,1153058410315161816),(325,9076843046387410649286),(328,7969682573057946550336),(330,15237582622516214161430),(332,1585320401457242144),(333,136349240926345),(335,15237582622516415488022),(336,519972560299795228375286837202176205438980),(337,1116978479695929377),(338,104465886920854),(340,9076653868810486595629),(342,2892057),(345,51344007512730298545539453113579569205),(346,66497856833787026402918545),(348,118210453495986),(349,4685765758938131988509),(350,1391682112235282492),(351,37782953658532082238308398),(352,96718751479049958212427805),(353,136904567357623),(354,38385793119740276307804192),(357,1153045214430617745),(358,74959304431815865608011825),(359,1035927981531652233),(363,139104865755329),(366,8701468188776658283868982085918745),(367,153935319080967),(373,1585320401456832529),(374,972895729965277319),(375,1031446924644434117),(377,9076843046387410673871),(378,1139514621251829917),(379,16712016101),(380,136905708314840),(381,2039934),(383,9445872497405053116589),(385,16711942240),(386,16711385116),(388,56826646987983072070371289755791048708),(389,1135012671898640540),(391,4685765761687045447712),(393,122113314174702019078783005),(395,16913473660),(399,16711352344),(400,9076834030941080043654),(401,229252201373749),(402,1540284404982276118),(405,105015642783906),(406,435607954788752551008007783663477574541318),(407,74356059173765447081541684),(409,8781690635959162945719),(410,115464222261430136812830767),(411,436900845264011281),(412,549703715124060718527916753041),(413,11806208975238779371537),(414,126),(417,38388006751547119590703133),(420,127006546518166),(427,8191210148874046095505),(428,1491011),(429,423386195876323335),(430,16710631448),(431,15386372553602752987186),(432,123709823836356),(433,15638257893),(434,127006546518169),(435,936844940499099788),(439,1459221259950268420),(442,125358017388676),(445,119997324969927100667576324),(446,1835104),(448,169333179768885),(451,792721505079361671),(452,609136623999638260204197675170),(453,126458200121478),(454,8191286718315256561814),(457,972865490711134354),(458,936843840786145416),(459,4612122919274396909628),(460,127008022601863),(463,127008022700177),(464,9334921799941246738594),(465,1416241615949065265644263189088346606219395104),(466,16711598134),(469,869298643609600052),(471,59152755433121046056936128967443071012),(473,1932099771653791756),(474,1044961022799651021),(475,1153060607324987597),(476,1950094376336465952),(477,139101174472756),(478,1153060606586691772),(481,1013428127484100761),(482,9076838537839242789021),(484,616561545111550139616595812417),(488,227057674674255),(492,14362927247),(494,7637744768020833730696),(495,106115154362503),(499,932349587209011350),(506,1585320400316006429),(508,1139540462862303411),(517,15034097808),(518,1071984270166769830),(521,1540282755445891091),(531,1540282755446136839),(542,999917878962077846),(543,8191327264456335212694),(544,4612235510914549817373),(545,38388006945228844220153904),(560,1720444885033402462),(561,124826092304153396034289690),(574,262472305979671133941301526556),(577,1540300897656692758),(580,137453853434013),(581,139102919516317),(588,74357239914028594649202823),(590,309517653216830649460676886550),(594,69823436044574058253271172),(607,4543789646985258791548578461524104),(628,15436906723),(632,1720444884026613847),(633,13134550210374026240036),(634,468411746319777809),(635,1286278),(639,9445746394416799129760),(646,1387164214124494853),(659,16980582625),(661,3210012724991399206937),(662,139103322169477),(673,61147003097275227364555517762478899266),(678,1540282755446136851),(679,138554371571884),(685,16040902862),(686,138555177050236),(687,16040706222),(697,138555176222816),(707,1035913686403522593),(711,116010759012502),(712,136903963369668),(730,2576128491667288936085707345477676),(737,4686035980413936525365),(742,136904298733751),(743,14905446626656480772125),(744,119687567306487366479626277),(749,125358352932996),(768,436896997912608790),(769,1769950938648330244),(770,1711436586065633372),(774,1823994134176776196),(776,3514711),(777,70622985924103462496388182473861021710),(778,1878069770264739893),(780,869299744127860893),(781,3547445),(783,8560329705974398378119),(785,7674566190327542120583),(786,3481873),(787,549710667369995814319500083332),(793,3514649),(794,3547417),(795,3219739),(797,74357719601440902302318798),(799,3547421),(805,3252519),(809,1711436586065240109),(810,307041169708493860410606764060),(811,1819512527466643500),(813,14942340130748496445506),(815,3252549),(823,3579082725447983898646),(824,2213848007115335213078),(826,3137847),(829,3547447),(830,38388006882169101574660118),(833,136904097587350),(840,3547457),(845,9076766473647598125206),(849,10268754052),(850,3481929),(852,8191340761509778399374),(855,14610298737421724516418),(857,1076480171736342663),(860,14020097521897586565173),(863,3449175),(865,28412966863738020437475350),(867,136354073264332),(869,1035932929870848134),(880,1787965337627672585),(882,3416421),(884,3481957),(888,9445872513899271258316),(892,3481969),(895,29319661129369800717606937),(897,14648255077280829849604),(900,28412966764657727915630614),(901,1477237858892283912),(905,77380587498732848208527522),(910,68010194893611054185111712),(911,1135044010329170112),(964,1261023840260243473),(965,104465886683271),(967,11806488200064608182289),(968,118209782268051),(971,14647012062339038109700),(972,1720444883154198590),(975,10330613578273650876441),(977,1657381842846081063),(982,3023129),(987,1783483730447679532),(988,1040450275608510599),(989,1286196),(993,12987079838376621506589),(1006,139104932864215),(1007,8191250689517230866567),(1013,1121518367771648162),(1016,38387453493361538668937248),(1036,11806353092076257116189),(1037,63478101351928034480901809468806398031),(1039,14094708658021262041135),(1040,9076798001593970188423),(1044,136349240836228),(1045,1914090322020401200),(1047,16040706239),(1048,9298203974172413665476),(1082,1720444885033271358),(1084,14647106643980540108804),(1085,169328817659957),(1086,3383639),(1090,3416445),(1091,3121505),(1092,37783433354953239219109968),(1093,37783433354953239218618397),(1095,1261055728110796825),(1098,38388006882169101775986713),(1100,38388006954236044078727216),(1101,1396149973036736534),(1102,3383679),(1103,3121463),(1104,74960116002942729469534230),(1106,1153060609405583580),(1108,1153027619291414685),(1110,136350247157824),(1111,37783433354935644885319712),(1112,8707908163813708087502),(1114,3137889),(1118,1445708813008764960),(1121,136904298913985),(1123,13134550210373355077668),(1124,113810326364294),(1125,262470492037476332793191841836),(1127,3514721),(1129,2629941),(1130,9076811512942943682710),(1132,16644251782),(1134,1720444885033402430),(1136,14093884496543291547703),(1138,2576128490155799620174094440783916),(1140,38386973832963681350451225),(1146,136354543149262),(1149,140754200477921),(1152,14563328024),(1157,122414069709917650558271494),(1158,31434653998279611327324168),(1159,3416373),(1163,16912449632),(1165,1711437685778587708),(1166,1139547609419489463),(1170,15237582613719651172374),(1171,126458401448087),(1175,1391681012522254396),(1176,14020097521897922011165),(1181,67707742001203571661652110),(1182,2398346974700297912352),(1184,169330361204789),(1185,3137879),(1187,74961592143371466979074180),(1188,3449161),(1195,15101255863),(1196,37783433305410893599178784),(1198,869298643609600157),(1199,1387141674270367780),(1202,1711437685778587740),(1203,11806488200064608370720),(1204,1396149973036736550),(1206,16644022395),(1207,1387177408264028189),(1211,1711437685778513980),(1215,29319919527907518889558048),(1216,117661570228358),(1217,1013430327178821792),(1220,193520556802080),(1221,1585320401322909721),(1222,314473646274561299195126587417),(1223,38386973855493775927328800),(1224,16712007895),(1228,9445746381770133438626),(1229,1441249191900184608),(1231,1139516821281816738),(1232,14698553488),(1235,1585320401322582033),(1238,136353871487108),(1240,262463237744553761984097697801),(1243,115465993148859566548385839),(1248,32946955232168386186657838),(1249,228704928890912),(1251,33249297399070480161701920),(1255,2576128492272046993798201755557932),(1256,1139547611433074881),(1263,3579082725447983898632),(1264,9335097462319832473764),(1268,1035947775090065607),(1271,209463475404832),(1273,37782510923150869070585881),(1278,2398355979149565435926),(1279,226505905651744),(1286,9076843046387410083975),(1287,8560320698771720708229),(1291,1477237856945774609),(1300,1135033560404074557),(1301,231449345335318),(1305,3579091732647238639624),(1308,9150557956290641444996),(1310,136354073264205),(1313,122408425186410819356295234),(1314,119688342092277903713206338),(1324,14020088513050138124341),(1325,14905446628856175190060),(1327,193520556818524),(1328,37783433354953239218593817),(1329,1585320401456799761),(1330,1139547611433017560),(1333,1540298698834763798),(1334,1139547611432943809),(1337,118757524643975),(1338,7969961801733609947271),(1339,9335178527112722612397),(1342,11437373172956055117849),(1352,139104932782273),(1355,572014333119815688),(1360,9076870068535266394247),(1362,38387453493357689371549721),(1366,238048294379570),(1369,9076770979996205637767),(1370,226503422287922),(1374,140754200477849),(1376,269902968640626434001976442908),(1377,126457864577158),(1378,9076838537839242788999),(1379,238047824592932),(1380,9076798002144061571207),(1381,14094442976435948740702),(1382,136904097587335),(1385,1261025489527685137),(1387,1130525566757953671),(1395,93696436884977388666396697),(1396,138554371571901),(1398,136904768413849),(1402,16040706225),(1403,1040435979809603750),(1405,34897455101275552120306189277820489666574837825580),(1408,9798992004),(1413,9445746397715199426717),(1416,8412706208290927378564),(1417,1585336894333091927),(1418,153935990169617),(1423,14610393324560650289196),(1424,14905541226988472623148),(1426,1000371008844310887168813252652),(1430,1387164214929825837),(1432,1013429776952729726),(1438,14020088505352482988085),(1446,9445872482560639369389),(1447,161632437460998),(1454,32038895686787773938122796),(1455,136351724003460),(1458,9076843046387410387110),(1464,136349105725449),(1466,136349710737540),(1467,1117016417277452433),(1468,136354543165644),(1469,136345952182359),(1472,138554371514557),(1480,292768062317445137),(1488,572025876515315765),(1491,1112516666678870180),(1492,1116971876787650585),(1503,9150598458991144566809),(1512,16644866153),(1514,8560329707621518287023),(1518,972878135564640392),(1525,122113314174702019548717088),(1526,77380403053827703516528797),(1538,3579091732647238639638),(1544,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce119800f0641 0x200c12d826f1279 0xaec3fc43218e8e 0xc1416c83210577) (w 0x29cc0aa814500ce 0x1a458080f90232 0x112401982730186 0xc2ca84150fd6)) (q (w 0x2c236804302d2 0x5a606687668087 0x3543a183991601 0x952190c49f066e) (w 0x167420a8321158a 0x6bc3ff885d018a 0x1e0416d816910da 0x5a6021886b08f2))) (q (q (w 0x6be19884c10e3d 0x5a212ac2f70b49 0x2c82021c043035e 0x5a6005830d0552) (w 0x6be005832b0421 0x1df4108c0cd0ec1 0xbbe25e82ee8553 0x1054224803304e5)) (q (w 0x2112139c5950006 0xc8602180030272 0x136421e81cd1585 0x8a219bc107087e) (w 0x4840318b010062 0xc1c0b7813b070e 0xc0a03dc07b04ce 0xc19b42298086)))) (q (q (q (w 0x1fe2133c44d096e 0xc0b982671742 0x1d1c00d8b30860f 0x21ec487868903fe) (w 0x1dac13384d91006 0x113416d84b702e6 0x3e4053401b860e 0x60c07880690232)) (q (w 0x15cc114844d0036 0x6e021846d0642 0x6e00d846d04e5 0x2c04269806914e9) (w 0x1fac0198abd0186 0x2c2288595082a 0x11b400d8303014f 0x1ee4580401b8086))) (q (q (w 0x111c20a852d018a 0x2174021801b1096 0x167424c40f98036 0xc8c58083710ffe) (w 0x215406a80c506c2 0x7fc00986890a6a 0x3b43a1816304b6 0x1d9c198846d0bf2)) (q (w 0x10c4258447082a 0x6c07c886b05b6 0x20a07cc01b10da 0x1894347878f050e) (w 0x7a2041c6310c66 0x2c045ea81b7141e 0xd8c273861f16ca 0x2c02114c1cf0b3a))))) (q (q (q (q (w 0x28605089ad0296 0xf7404480791601 0x5a03cc063030e 0x2ddc03c80a900fa) (w 0x28203cc063030e 0x81a044c173096e 0x4840918063072a 0xbd400b807d0276)) (q (w 0x2ddc044808b011a 0x2c24581730732 0x2c541ff808280fb 0x1d0c5b8816304b6) (w 0x1f625b817300fa 0x54041c71d0785 0x3e40058183089e 0x10c00d884b08da))) (q (q (w 0x2260e782ae802b 0x2ea2046c9570ffd 0x87c5df84d916ee 0xc3c3ff859d020e) (w 0x1e043b382a305b2 0x10c4258015096e 0x212c223801b08da 0x6c436801b0086)) (q (w 0x37407d88a08143 0x113c0bc80828153 0x2a4227843d0016 0x543c0846d096e) (w 0x10c00d884b0142 0x203a00ac01b10da 0x54407401b8006 0x59407940438006)))) (q (q (q (w 0x11242ca80030e7e 0x188c42280030ec2 0xdd428883c102e2 0x1144c882f90bb6) (w 0x9cc24f836909ee 0x1fac2c884490066 0x1654001846d082a 0x8fa021c00b0086)) (q (w 0x2c193810702e2 0x2863d685648107 0x2a611481cf0f21 0x12a44108a3d0ca9) (w 0x209c431849f0946 0xe6442e40f3882a 0x3e61fd8a3316e2 0x1ec11c8c1100e5))) (q (q (w 0x314245826b00c6 0x1b1a090c00b02e2 0x19542cc83a70122 0x127c25184a901e6) (w 0x8b2048c82710c6 0x1d0c205809102ca 0x212c23681050242 0x122c0b8812b0b82)) (q (w 0x24600a881309ee 0x226a079c02106dd 0x19342f28969038a 0x4162548a430a86) (w 0x12a408285550a85 0xc6c2a9820e820b 0x4443cb81bf0d5e 0x1b7c02e805f0c6a)))))) (q (q (q (q (q (w 0x4142648a3300b6 0x3cc1c8410587f6 0x18c42e786a50526 0x1b8410381170456) (w 0x2c041bb80ab024e 0x291456284450cbe 0x56c20a849f1486 0x81a079c00b0b32)) (q (w 0x814580808b024e 0x5ec13583991822 0x3cc519805516e2 0x139c4d681b10472) (w 0x414288885d044e 0x19e437e87270cda 0x209c431881305ba 0xfec275815b0b82))) (q (q (w 0x29da079c00b1096 0x9fc0e38207133e 0x41c15c82a50b12 0x1ffa082c00b064e) (w 0x11c423b810501e6 0x204c42580910f02 0x8f2079c46d002a 0x155440f82350f46)) (q (w 0x1bf433c88cb11ca 0x12a440d41058e4e 0x69416482d1020a 0x1c9c336828f051a) (w 0x2f441fd82dd0dfa 0x21540ad882710c6 0x94111410584de 0x14744cf81af07f2)))) (q (q (q (w 0xa9408081cf038e 0xc9c08382b90212 0x4143ff80258b3a 0x54409846d0016) (w 0x2443c0847108ee 0x10c425876701e6 0x9600580248123 0x21b2079c1cf10b9)) (q (w 0xf12048c0430122 0x1e0442e84150b32 0x1ffa080c49f08f2 0x47c43a40838106) (w 0x221444e865308c2 0x4162d786d50da6 0x1d0c23c82250f01 0x11d4237810514c6))) (q (q (w 0x4040418863104e 0x11e43c080151026 0x2443b385f710d6 0xad2041c0431096) (w 0x2b12048c2fd030a 0x20c43641018b32 0x22b438e40438086 0x9a4007843d0c4e)) (q (w 0x1054260846d0066 0x2c0218015088e 0x12c425a803a8107 0x10c25b80828077) (w 0x28e40a789e88107 0xdc45648ad70b32 0x105406a836109ee 0x35407f4107888e))))) (q (q (q (q (w 0x12dc005844710ba 0x251a041c0430106 0x3fe20a844701aa 0x41e223810709b1) (w 0x6c02188c30105 0x1a8a021c083002a 0x1054480803305da 0x2fa019c10d085a)) (q (w 0xca041c16d0402 0x54409804308da 0x2fe06687808067 0xbb4084c0cf0d45) (w 0x4341ae8032823f 0x7ca00ac0150086 0x1d0c4d386df0c6a 0x1d9c3c0801502f6))) (q (q (w 0x81c04582048067 0x2c0411c81271822 0xd8c27382270362 0x184a021c00b04d6) (w 0x155418d82350f46 0x10c5e8828d0b9e 0x37406f860d0732 0xb7c3a1805500ba)) (q (w 0x18d412581170222 0x19e437e87270cda 0x262416e86df0db2 0x209c431801507f6) (w 0x21b4019826f02b6 0xce42587670f02 0xcc43582811385 0x1e04425815b002a)))) (q (q (q (w 0x2a401240338ece 0x24c2012c0330ffe 0x21b40ad801513de 0x1e04425802510d6) (w 0x1a6a012c85d0ece 0x541fd866f01ba 0xdfc20a859902b6 0x1e04425885d046e)) (q (w 0x270a012c0250ece 0x21ac173815b0c2a 0x1d9c00a8781004a 0x127c07c40259096) (w 0x166420a84f7158a 0x5941cf87428067 0x94425885d0066 0xe841a740258ece))) (q (q (w 0x21ea019c00b054a 0xff44ef4043925e 0x1eda054c74316e2 0x2faa090c2d305ca) (w 0x37c02e860d14b6 0x19bc1dc811705be 0x18d434883fb02ce 0x204c06fc98b0dbe)) (q (w 0x5443188271096 0x26c2091c0250ece 0x45c11782b7015a 0x2bc098833f0cde) (w 0x2b60b382d91032 0x1cc13082f50e25 0x122c03d8011097a 0x46005816f0936))))))) (q (q (q (q (q (q (w 0x2ac00886b910d5 0x218c0f885fd0c1a 0x1b7c3488167104e 0x212c4c586d5110a) (w 0x17443680151026 0x2a433781170072 0x18fc056878102ce 0x1b7c34886350c36)) (q (w 0x212c40983fb1316 0x1ffc00a8863104e 0x463b380250246 0x206426383f5139d) (w 0x243c34786df015e 0x59c31686330c6a 0x10c046402585b2 0x5401cc86d0b5e))) (q (q (w 0x4416b886b05ce 0xec08340738f02 0xa7401b8b4e80f7 0x192c3cb84f71136) (w 0x10c0fb850d0242 0x16bc413886304de 0x1c6c30d867b0e1e 0x1d9c03d885512ca)) (q (w 0x1ee00a80110922 0x3543c884a510b9 0x236223841501e6 0x21ac046807b0ffd) (w 0x1cc008818905ae 0x81a039c81310da 0x2c11c407b8016 0x2a600588a8811b)))) (q (q (q (w 0x2572055c00b0755 0x2c4cc40af8016 0x41e005899e81e7 0x1c4a08bc00b0369) (w 0x2c19541238016 0x4ee00582308263 0xce20a5c00b04c5 0x2c46441638016)) (q (w 0x5b6005821a82cb 0xcba0b7c00b0fd5 0x2c12141838016 0x61e0058618830b) (w 0x74a05bc00b016d 0x2c02741898016 0x6960058214809f 0x11a058c00b0161))) (q (q (w 0x2c1c440478016 0xb6415182c48017 0x6be13780730f02 0x111c296823311a9) (w 0x1ffc2ce8011082a 0x21aa0d7c86d035e 0x1e0416c81af0072 0xe60398011002a)) (q (w 0x12543b3807d10b9 0x21b403980110072 0x1ffc4b6804280fb 0xb6c00a803b01fe) (w 0xee008849100e6 0x7fc3a185f901d9 0x14d459e871b0d22 0x111c248803b10aa))))) (q (q (q (q (w 0xe403e886b05b6 0x1cc1988011002a 0x30c03440118ece 0x10b4480811e8073) (w 0xee4098011021a 0x21b416c8161061d 0xee425803b0f02 0x1ce1c280cf1601)) (q (w 0x1cc22280850a1d 0xa94155858f0b1a 0x1ffc07d81cf0f22 0x21742cc80110076) (w 0x440cb885c8077 0x2341a8403b8076 0x44041803a80e7 0xa92008c0110896))) (q (q (w 0x994039403b83ba 0x17c4039c0a902e2 0x4203ec80f0602 0xb9c0c540838892) (w 0x1df424f80b0810b 0x16bc29a80851112 0x218442f885107f6 0x29b417c80858006)) (q (w 0x5400880830b2a 0x3b600880030ec2 0x1fe406e85110431 0x2acc06f866f0792) (w 0x13dc058842b008a 0x10540b385950936 0x208c34880ad0efa 0x186c31f83fb0c6a)))) (q (q (q (w 0xc42c898b0dbe 0x17ec1448084808b 0x1654001880f008a 0x20c00880150982) (w 0x44001876101da 0x21618787f8808b 0x16540018a651089 0x20e0088083008a)) (q (w 0x218416d85af0085 0xc42288c3101e 0x21144ab87f8815b 0x20c2b98003015a) (w 0x560088015008a 0x1a0c0a280670109 0x58416c80f70232 0xc1ae88610efa))) (q (q (w 0x3c40348451021a 0x21140088015019a 0xa0a022c0110006 0x29c2668acd02ca) (w 0x44022859511f6 0xb641604011802a 0x79c16781ee802b 0x1c3c332804a808b)) (q (w 0x22c1278551052a 0xd4c16480af0396 0x298c0b8874304d6 0x39c33e8105061a) (w 0x129c431882704de 0x12e008883d10ba 0x28c3a186d314c5 0x1e0402587ff0296)))))) (q (q (q (q (q (w 0x17dc237847508f2 0x129c42e800110d6 0x4441e886d0982 0xf4447240018ece) (w 0x4bc29586650a7a 0x16bc239847b12de 0x1f7c4c0404b84de 0xa2c417855f049a)) (q (w 0x12a033c2f30c76 0x10a404a404b85ce 0xb5c2738363003e 0x1cc0c381a480d3) (w 0x2341ab807a8107 0x53c09280910b7a 0x2de45f686c70812 0xd4c16481f4810b))) (q (q (w 0x39c2d7867d061a 0x13d43a140918a6a 0x256008883d01ce 0x1a7c00280570079) (w 0x1b0c18c870f0cca 0x12ac22f867d012e 0xeb41b681fd08fa 0x16bc3a1809507fe)) (q (w 0x20f402580e704de 0x14d441388630022 0x4441e8b71152e 0x101420b8084800b) (w 0x24424f84dd014a 0xb5c435883d0596 0x1aa202bc26b0022 0x31427b8079010e)))) (q (q (q (w 0x24609b8162810b 0x133c26b80b70109 0x2f44002826b00ae 0x11b442e806910aa) (w 0xb5c435804b0f02 0x1d9c43680011096 0x209c4318011107a 0x136c1da8b7880af)) (q (w 0xf5c206406989c2 0xed44d084090d66 0x44a042c4e71062 0x136424f81d50c56) (w 0x2c040738b71010a 0x19a042c0d5018a 0x260c20b814f0afa 0x21413580790966))) (q (q (w 0x139c1b18b0103a2 0x11b406a885d018a 0xb5c435804b0f02 0x4441e886d1096) (w 0x1e2042c82710c6 0x105c5884079818a 0x9ac06a8079073a 0x12c3c0846d000a)) (q (w 0x20f442582d710d6 0x215441388630022 0x22b402b808517a2 0x21b440980010ece) (w 0x7ec2ac804e800b 0x166c0e78b650a0e 0x2174027c4e706c6 0xaf44b740578022))))) (q (q (q (q (w 0x13dc3c0407985ce 0xf7c153826d00f2 0x21b416b886b064e 0x1e60e7859b10aa) (w 0x1d0c5b88157021d 0x15c03c885c810b 0x442580050ffe 0x19d446e40019026)) (q (w 0x85c435400594fa 0x25ba02bc011107a 0x25616d815904e2 0x56404a88d303e1) (w 0xcca04ac65b08fa 0x15941c7855106ee 0x1614033851106c6 0x2ddc2cd800d029e))) (q (q (w 0x2b9c3a187ff0596 0x19ec4a486f903fe 0x1c5c0b98bed0d22 0x29643c0871b0e2a) (w 0xec41d6847b0752 0x129c4258095074e 0x218c413849f08ba 0x17042fc85af08da)) (q (w 0x20f443682db0662 0x22f40f8400d8022 0x196c04a83fb02ce 0x27404d809e812b) (w 0xc345bb80630d52 0x22740ff88750e86 0x5cc0628bed0d22 0x1e0438d870f16f2)))) (q (q (q (w 0x11d423d8a591096 0x16bc23683a70762 0x7c363409785b6 0x7e441480690706) (w 0x73c273822706c6 0x246c051870e80d3 0x17042fc806910aa 0x1ffc06281730662)) (q (w 0x212c3c0886d112a 0x25422d846f08e6 0x218c413800d012e 0x4441e82db08da) (w 0x17042fc885d0ece 0x21b400080570662 0xde44a08430801b 0x1c8c35f8011107a))) (q (q (w 0x154c25682b308c2 0x402b82db001a 0x20f44368863104e 0x1dc0f840018022) (w 0x1ffa006c65b02b2 0x10c3ff4069809e 0x16bc008804f00ef 0x75204ac85510da)) (q (w 0xd8c02787ff01ce 0x204a04bc86d107a 0x1e403b4095812a 0x2174409809509d6) (w 0x1c644678b131096 0x21b402b85af0b92 0x1de008883d0002 0x16d447285550009)))))))) (q (q (q (q (q (q (q (w 0x1617282d3095a 0x484381894308c1 0x239418d80750aa6 0x1404b81eb0c56) (w 0x209c02787ff01ce 0x21b42d7883d10c6 0xb94008885d1026 0x1dc02b876710aa)) (q (w 0xf4437c8afa800b 0x18143878717113a 0x209c00285130a6a 0x16bc000883d10c6) (w 0xb94169801110da 0x13da002c05700ee 0x7dc14e803d006e 0x13c3ff826f01ce))) (q (q (w 0x16bc008883d10c6 0x1e0417282d310da 0x19ec387885d05ce 0x16bc29d85c50e36) (w 0x15c000876710da 0x26dc50b825c806f 0x21545e8836b0886 0x22744a486f9006e)) (q (w 0x171438787150e2e 0x218c002853b07ee 0x204c43685af0002 0x1dc17282d30ece) (w 0x68c101400580ae 0x1a0431b8603023a 0x39c072831d16ba 0x104c43a823b056e)))) (q (q (q (w 0x21f444e84630906 0x209c38d870f0c36 0x104425585af10c6 0x48201bc011107a) (w 0x120c18d86bd06be 0x16bc13780e703d6 0x215403484110956 0x218c01b89650b92)) (q (w 0x15c2d780010ece 0x14436885d1026 0x110a002c011107a 0x14441c081b3057e) (w 0x294244858500ce 0x343c08b0b07da 0xcc42fc8863104e 0x227419a861b0b82))) (q (q (w 0x19ec57387ff0b36 0x212c0be870f07a2 0x1d0c38c88cf1316 0x25dc38d869103fe) (w 0x21b4008883d05b6 0xecc038809e801b 0xd8c221885504a2 0x12242c280670a22)) (q (w 0x3145858063014a 0x17e40e781950f02 0x1ffc2cd85c10662 0x212c0be867b15ce) (w 0x1d0c38c88cf1316 0x25dc38d869103fe 0x21b4008883d05b6 0x3600683f70a76))))) (q (q (q (q (w 0x2c9400f8b2d10a9 0xe9c18884e10cb6 0x2de443a8b7711ea 0x3424f84b30972) (w 0xcc42fc8863104e 0xf4444e861b0b82 0x262c425817d0e1e 0x7fc3a18719119e)) (q (w 0xb6c4bb871b0d22 0x364368011107a 0x7c199858d0111 0xf9c5bc88f509c2) (w 0x3741868377029a 0x21d421885510236 0x13c4231848316ee 0x3422d84ab0822))) (q (q (w 0x16bc4c5884b02fa 0x21f42e083310bf2 0x1c64467870f113a 0x166c34881ff0e86) (w 0x1c6c33d8ae70ffe 0x20f443682db12ee 0x15c000885d0022 0xc22000c0050ece)) (q (w 0x243c3198611003a 0x1c22002c6730cf2 0x298a006c16705b2 0xd3200ec03f055a) (w 0x171a00fc171015e 0xde2d789771582 0x74403d81271601 0x139c20689e10396)))) (q (q (q (w 0x6aa01ec363044e 0x68401e8855034e 0xf6008883d10c6 0xfe42a8bd1075d) (w 0x9bc1b181d51569 0x15d401e83ae809f 0x10cc02d85510aaa 0x227414a86e90906)) (q (w 0xa34332866b10fa 0x209c027885517a2 0xddc137886d10ba 0x2dec008883d06f2) (w 0x13e008883d10d6 0x13c21b8aad0d89 0x4441e8b7b04de 0x13c1b287fe809f))) (q (q (w 0x2c02027c85d0002 0xd8c20680c303a2 0xf6449d4057844e 0x13e027881280cf) (w 0xd2c12f83450245 0x24c44438a5e80d3 0x97c057407188f2 0x1c43c080a900e6)) (q (w 0x20f42e084a70bee 0x1ea038c4c10022 0x1c4436407384ca 0x13e409804f00e3) (w 0x221443e8a6b0b91 0x1d652f86d50da6 0xd441aa825f020d 0x52423488b080ef)))))) (q (q (q (q (q (w 0x175c126855902a2 0x54203cc4e7020e 0xd3457a83e907ca 0x19c02b807700f2) (w 0x139c1b181b1011a 0x16c2e8406782ee 0x8c44e895f06f6 0x1b54369867b0c36)) (q (w 0x12fa03cc2eb0dbe 0x1e43a1406b80d6 0xd34083822b00d6 0x130406e8863104e) (w 0x3ac436886b16f6 0x4008883d02ee 0x15b429c865680d7 0x8c37c85550c1a))) (q (q (w 0xac436a86d9138e 0x1d0c03d82eb02be 0x944135825f04ca 0x1e61fd8863104e) (w 0xa82030c06111b1 0x1fc4011889d0aaa 0xbac0af86d50da6 0x23410480610e86)) (q (w 0x1e0403c806b061a 0xfec5bd8863104e 0x2f4442a80eb01d2 0x20f4436885d00ce) (w 0x426080dd10d6 0x1ae00080cd0022 0x217403583490ffd 0x1c4027881301ba)))) (q (q (q (w 0xf44369404f9026 0x11dc23884c90cb6 0xfec253812d0b9e 0x11c418d83a280d7) (w 0xb8c035812d08ee 0x2fc1fd84a705a2 0x13c0008863104e 0x1ae4368011107a)) (q (w 0xddc01e8057007d 0x10dc18d85510aea 0x249414f83250866 0xf4442e8001104e) (w 0x20f444e84a700b6 0x2c7a01ec87d0022 0xc3401185ed10f2 0x1e4030834d0e86))) (q (q (w 0xb2443188270f02 0x129c02d84270a9a 0x2f44106885502ee 0x1b9401e80dd00ce) (w 0x1b4c43e889d0daa 0x4260881310ba 0x1b6437c804f07f6 0x20f4436806b1626)) (q (w 0x8e00080cd0022 0x204c011807110d5 0x132409680be8047 0x217405186d31626) (w 0x20f443684a707f6 0x13c00080230ffe 0x22f400a40238022 0xfec05f801582c2))))) (q (q (q (q (w 0x20f443684a70002 0x1b4a01ec0230022 0x129c0b084c90146 0x442e80bf07f6) (w 0xf43ff886d0046 0x422011c011107a 0xa44084403d94e6 0x212c067845516ea)) (q (w 0x102201fc0230002 0x13840c883b716ee 0x170c435404f891e 0xc540bc819f009e) (w 0x4011884b08aa 0x13c0eb85f8809f 0x8c0088331107a 0xfe3ff803f10da))) (q (q (w 0x11540bc803917b9 0x8c425803f0073 0xb5c40940018002 0x5741a1402390d6) (w 0x9c1238152807f 0x8cc06d806d0166 0x3c2148ba70062 0x15f42ef81070682)) (q (w 0xbdc2f880690b4a 0x13ec132854e804f 0x11e44ac404f83de 0xc5c2d7877d05ce) (w 0x15e000800307f6 0x200a030c15506fa 0x21043c2884f13e6 0x44030876b10de)))) (q (q (q (w 0x1b7c2bc8ac680c3 0xdf41fd84cb131e 0x4f409f805306ee 0x1ec09382c71602) (w 0xd3c12f81e103b6 0x6840db802d011a 0x13e45d381b10bb2 0x10942be857f0b06)) (q (w 0xbdc013825508da 0x17c4008827b02aa 0x9e000818d00c2 0x174c1e3802b00fd) (w 0xd3c1788421016a 0xfaa015c2ff011a 0xe2c0ec80930492 0x440158017001e))) (q (q (w 0x17c4020800309d2 0x2d340c7402b8002 0x16b42f58031061a 0xd7407387f880a7) (w 0x2d420784330006 0x227402985df05e2 0x129c26486d310fa 0xcc401581e5005a)) (q (w 0x13a4008827b0be2 0x42cf83fb0006 0x764365838c8057 0x2400381290216) (w 0x1bc400b83750b76 0xd7444787f8800f 0x2636f86350006 0xcc4016c4a70992))))))) (q (q (q (q (q (q (w 0x200c37f876a80a7 0x1c1de82c900a6 0x4413d81550006 0x63a003c0010be2) (w 0x79401a837505fe 0x1040aa802b000e 0xfec00080690be2 0x152c018818e800f)) (q (w 0x7bc2be88a50de2 0x1a42f880070b4a 0x1e00080030efa 0x1e003800f0391) (w 0x1a004c0090995 0x24236840b004e 0x18413d837d07f6 0x5540c683310022))) (q (q (w 0xe6c37840078002 0x93c153855b0b12 0xcc0838141038e 0x261938069069e) (w 0x1daa007c03b0065 0xfac2a8829f15a6 0x3c06e89270282 0x132c36f86d30c6a)) (q (w 0x954004846d046e 0x169419381550006 0x4413d85970be2 0x2182004c3fb0002) (w 0xc004802780ae 0x1c1be81550002 0xc39f840b031a 0x17c51940078002)))) (q (q (q (w 0xdf41fd802d0ed6 0x634198815504f6 0x4400080030e7e 0x1692004c007093e) (w 0x42cb85f1001e 0x40018026801f 0x2400788450057 0x6340038143028a)) (q (w 0x1e0aa80010006 0xaec407400982f6 0x4001877d10c2 0x260aa8009001f) (w 0x944bf890b02d1 0x208c42c805908ee 0x37416c85970006 0x129c00680e501c2))) (q (q (w 0xc407800d8ec2 0x1df40bd802590c2 0x2400381550006 0xc0c000801104f6) (w 0xfec01640078002 0xcc4008827b02aa 0x21840038001123a 0x32003c0010006)) (q (w 0x9400740098006 0x554001877d000e 0xc0c000801104f6 0xac1be40078002) (w 0x9da003c155000e 0xcec565830d019e 0x1cfc07a8691113a 0x5d43fc86df0da6))))) (q (q (q (q (w 0x5541fd80150992 0xa440782d9094e 0x9f41be80030efa 0x1e00080070022) (w 0x1e00382fb0001 0x203c2f8832700ed 0x18d444787f90012 0xfec11084c90dbe)) (q (w 0x4413d84a70006 0x1df400385870002 0xc43080010006 0xc0c00040098002) (w 0x9c004837c801b 0xc2c380010006 0x12c02140098002 0xdf2007c5af05ce))) (q (q (w 0x77c57640098012 0xfec00a87f9050a 0x9f425380010006 0xc22b880f0022) (w 0x1df417d80010052 0x241be80010006 0x115c01e4007800e 0xc00888368013)) (q (w 0x149c2b940158002 0x400380258982 0x1d1c3a0800e804f 0x19c40aa835504d6) (w 0x39c13785f50496 0x19b4319852b061a 0xc40782e710f6 0x40138359074a)))) (q (q (q (w 0x2007c007002a 0x6c00040278b9a 0x3e003800f004e 0x3e007835d0001) (w 0x39c13c831510c1 0x400181590ff2 0x200dc00f002a 0x186c07e4025804a)) (q (w 0x26438d82530c5a 0x218429a891b0026 0x216422982c310a2 0x56416c80031046) (w 0x6c01280150002 0x2182009c00f000e 0x1fe4004873f007e 0x401280030ec2))) (q (q (w 0x26009800f000e 0x400180390ec1 0x1e00980070012 0x1e00383050001) (w 0x1c001807d10bd 0x104c48540098002 0x1a4431a887d03e2 0xd6c26486df0da6)) (q (w 0x21841fd8167094e 0x3e00188591046 0x4ac00188450552 0x44000827b000e) (w 0xc09c40098012 0x4004855d000e 0xf9404883668013 0x70c127855b07b6)))))) (q (q (q (q (q (w 0x1d423a8005053a 0x7c164808b072e 0x1cfc0b8826b0192 0x39c0cd801d061a) (w 0x129c42c882304de 0x7341ef400587f6 0x3540628b010023 0x211440780050ff2)) (q (w 0x5400380010006 0x1600082fb0012 0x2009c1031601 0x340028015001e) (w 0x4ac00182a8800b 0x1600380050002 0xc40785f50105 0x360008007000a))) (q (q (w 0x12b4573889f006d 0x216443088950956 0xb6c260812b0006 0x1400a829706b2) (w 0x240068001000e 0x227419a80fc801f 0x1c3c34886350c36 0x2144430891b0e36)) (q (w 0x208c42c87f90586 0x5416d84530006 0x4002800f001a 0x400182110012) (w 0x56c16e4001800e 0x1c2a002c29706b2 0x1ca003c05d0042 0x404580400984be)))) (q (q (q (w 0x290c14c865a801b 0x3e0b083f50f86 0x34200ac575075d 0x2834580401b8002) (w 0x7b41df804f018e 0x139c1b18051044e 0x7600081810b32 0x1eea00fc001018d)) (q (w 0xbbc00640218002 0x2172006c41506e6 0x7c006402584ae 0x94273836303da) (w 0x32c4ff400d8002 0x21740c983630ffe 0x9600084a702ce 0xbc41480870599))) (q (q (w 0x6043dd80c713fa 0x139c1b181b9044e 0xc545c8874302fa 0x9e00081930ffe) (w 0x39c01387bb0545 0x212c42e81930ffe 0x20f400d8767004a 0x21b4000886b001a)) (q (w 0x2dec26440259026 0x56c3cf86350dbe 0x843ff878107f6 0xb5c42583bb0426) (w 0x21ac41e80250002 0x96006801b0ece 0x6c18f4027862e 0x2a015c0250053))))) (q (q (q (q (w 0x84c0478117048a 0xbdc0c08597026a 0xfec602400b8002 0x1df40ad87f901ce) (w 0x2c422802d894e 0xac00187bb01b2 0x94293800d04f6 0xc4308001004e)) (q (w 0x6c3b3400b804a 0x1445c084fc804b 0x60400585c106c6 0x7442e40278002) (w 0x4ec282401d9026 0x139c1b185991542 0x16bc4c6855110ba 0x1e0400582e1004a))) (q (q (w 0x20f443680010f76 0x2c2e0883d003a 0x96c2a8882a803b 0x1d0c206863107fe) (w 0x1540318049022a 0x8740dd81d103d2 0x14cc1df854f018e 0x139c1b1805103da)) (q (w 0x60400585c110ba 0x400e802501ce 0x7401082a2803b 0x13a00ec025021a) (w 0x6ec1df820b141a 0xd8c028802703da 0x7c00585c109ce 0x204c42e80010302)))) (q (q (q (w 0x5b43c5401d803a 0x9e0e681e700ca 0x743ff819310b9 0xdc4574401d8002) (w 0x82c2bf8ba709f6 0x17040c082f705f2 0xae000801d0016 0xc2c13a82510089)) (q (w 0xfec3dd8777005f 0x17040c082f70032 0x20cc19880030016 0x3400e802b08a6) (w 0x35c023400d8002 0x16a42d5820b068e 0x97c02340318002 0x64019c0d70156))) (q (q (w 0x202406c8b010062 0x60412b82f7003e 0x360068001003a 0xfec3dd802f0e91) (w 0xc00585c106fa 0xbdc0c080190036 0x74198802b08a6 0x1eec120402f8002)) (q (w 0x266a018c0010036 0xc2c31980450d1e 0x170407387bb0222 0xb2400680030016) (w 0x642298031005e 0xbdc198802b0302 0xc3fc8001003a 0xd7400e400b803a))))))))) (q (q (q (q (q (q (w 0xb417d402f8016 0xbc00e80030f76 0x202a006c001001a 0x3642298b010066) (w 0xbdc015801f0032 0x34000801d0302 0x9c580400b8016 0x3640c08213003e)) (q (w 0x2c00e82f70002 0x3600080bc8017 0x36200cc0010265 0x409a401d8002) (w 0xae0008146804f 0x2aa016c0010775 0x40de402f8002 0xce00081c08063))) (q (q (w 0x82a01ac0010181 0x40c140378002 0xee00081848073 0x6a201ec0010311) (w 0x405d403f8002 0x10e00081ac8083 0x2172000c00101a5 0x2c02022c80f1186)) (q (w 0x4023c01f003a 0xcb4156800e8003 0x1a3a025c1670626 0x38c5154005800a) (w 0x94c007804b0dae 0x59c00289670626 0x3e0108780800b 0x12e26488b500b5)))) (q (q (q (w 0x13e132804103c9 0x146023815b01f1 0x14424f810110b9 0x6c3b38415008e) (w 0x843c0883d1096 0x14e0e6804680a3 0x143be40558556 0x84001802910b2)) (q (w 0x1441ac80030ff2 0x9ec0018001101e 0xc428400580a2 0x211202cc00b00af) (w 0x160288003000a 0x16e0b780810505 0x161c2d785351115 0x127c428885f0efa))) (q (q (w 0x14400d800300b6 0xc422800b0042 0x140288a9100a2 0x2152002c05104f6) (w 0x4c457b40518016 0x4c4153405b90ba 0x214202ec0530086 0xdac0d9405f8016)) (q (w 0x15bc4e0856d09da 0x227437c88e10f32 0x1b5436986d90dca 0x5ac264804b0aaa) (w 0x5841fd851301de 0x14401088630f02 0xc5414b8359094e 0x2a92030c0051026))))) (q (q (q (q (w 0x59c07388e9009a 0x13618a8005094e 0x21ac029804300b5 0x16e03087ff004e) (w 0x129c4098441001d 0x3e02d85af000a 0x134407405b8052 0x136007800300b6)) (q (w 0xa143fc802700b9 0x3c02683170006 0x16e010877c809b 0xc253880f0882) (w 0x3c002804d0b5e 0x1c1b688c6801f 0x21f44a481ab0866 0x1b5436986d70dca))) (q (q (w 0x39c1fd8bd10992 0x1e040ad8863094e 0x1ffa026c00b0042 0x144023804d0022) (w 0x3c00d80050ece 0xc6c00380148023 0x24944a481ab0866 0x1b4c36b86e510fa)) (q (w 0x1804264804b0daa 0x274412c851107f6 0x84019877d0b0e 0x214442c802d0be2) (w 0xa5c1ac80e710be 0xa4001801b094e 0x10c01c40078016 0xa1442f87f900a6)))) (q (q (q (w 0x140088003000e 0x298402d4007801e 0x16bc25380590a6a 0x44198835d0006) (w 0xdf40078005000e 0x1e0138054800b 0x5e407b80350725 0x11a007c005089e)) (q (w 0x4620a84b70202 0x4a00ac19d0ffd 0x165c00e8007003e 0x3e007827c8027) (w 0x3c3b0401b8ece 0x12007c01b0006 0x6e42e80118022 0x9e00287dd0ab9))) (q (q (w 0x1fe2016c0210609 0x56417088af062a 0xc02f8535005a 0x6c00780270b5e) (w 0x9ec41e80018002 0x4402240018002 0x613e80050002 0x3e005805710a9)) (q (w 0x10b400285270029 0x92008c00b0002 0xb8445740158052 0xc5401087810546) (w 0x245c29a85af0ffe 0x3c00284c10022 0x127200dc015021a 0x39c3be8a2902b2)))))) (q (q (q (q (w 0x245c29a8001062a 0x843fc80050982 0x4400a801b0006 0x149c011400f801e) (w 0x4600284c1122e 0xffc04285510141 0x12414d850f0e86 0x1040278031006e)) (q (w 0x2dc4486401583a2 0x1d0c0e8840d06ee 0x13cc2da85e68037 0x1bcc372803f113a) (w 0x22642b3831b0dea 0x6840f1801b0aa2 0x1d0c0158157001a 0xd34128826b0012))) (q (q (w 0x218c2d78015011a 0x215429a800101ce 0x7c45685130016 0xb2416a82e9008e) (w 0x9400883590982 0x1e0442e88550ffe 0x1400788130042 0x5404640098016)) (q (w 0x1e04023801f069a 0x22c042400d8042 0xa6a00ac551049e 0x1d0c01d808b0172) (w 0x159424f83ed07fe 0xca407980150bce 0x3401780190396 0x1e0442a85350b5e)))) (q (q (q (w 0x3600580050042 0x94413581990ad9 0x2c42a8535001a 0x227437c88ad0a26) (w 0x1c6c38787170c6a 0x130442e80091236 0x39c42a8011000a 0x204c00087ff004a)) (q (w 0x1ba004c00b001e 0x1e240c8862d08da 0x67c27f873f002e 0x23ec2c0817f007a) (w 0x203c01085f50efa 0x41ae80e710a2 0x114c001800f0022 0xe9400580050012))) (w 0x2d7c00340018012 0x400e885d0b36 0x19e80010026 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h106 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4063,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u56 Z2031 56),Z3318⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),(R u106 Z2356 106),Z3608⟩,⟨Z554,Z1542,Z2630,Z3833⟩,⟨Z814,Z1809,(R u121 Z2937 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u106 (R u74 Z2147 74) 106),Z3378⟩,⟨Z401,(R Z1367 u59 59),Z2383,Z3653⟩,⟨(R u79 Z645 79),Z1580,(R (R Z2699 u100 100) u120 120),Z3882⟩,⟨Z883,(R u101 Z1895 101),Z3095,Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4132 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2220,Z3470⟩,⟨(R u74 Z488 74),(R u85 Z1488 85),Z2435,Z3721⟩,⟨(R u79 Z755 79),Z1635,Z2771,Z3912⟩,⟨Z934,(R u101 Z1938 101),Z3158,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z172,(R (R Z4153 u51 51) u127 127),Z172,Z172⟩,Z1214,(R u37 Z2296 37),Z3545⟩,⟨Z516,Z1516,Z2487,Z3769⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),(R u56 Z2863 56),(R Z3933 u51 51)⟩,⟨Z1027,(R u101 Z1996 101),(R Z3209 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R (R Z2060 u100 100) u120 120),Z3322⟩,⟨Z333,Z1293,(R u106 Z2362 106),Z3615⟩,⟨Z558,Z1547,Z2643,Z3861⟩,⟨Z819,(R Z1814 u100 100),(R u121 Z2941 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4098 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R u106 (R u74 Z2158 74) 106),Z3424⟩,⟨Z405,(R Z1390 u92 92),Z2390,Z3660⟩,⟨(R Z669 u69 69),(R u79 Z1587 79),(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨(R Z904 u20 20),(R u37 Z1907 37),(R (R Z3102 u92 92) u122 122),Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u106 Z2252 106),Z3500⟩,⟨(R u74 Z496 74),Z1500,(R (R Z2460 u44 44) u64 64),Z3742⟩,⟨(R u79 Z771 79),Z1648,Z2798,Z3918⟩,⟨Z968,Z1958,(R (R Z3181 u58 58) u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4161 u127 127),Z181,Z181⟩,Z1222,(R u101 Z2317 101),Z3566⟩,⟨Z528,Z1520,Z2537,Z3780⟩,⟨Z797,Z1712,(R (R u56 Z2883 56) u64 64),Z3938⟩,⟨Z1038,(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1081 21),(R u57 Z2076 57),Z3328⟩,⟨(R u79 Z344 79),(R (R Z1313 u10 10) u58 58),(R u106 Z2368 106),Z3619⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1557,Z2647,Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1840 36) u44 44),(R (R u121 Z2945 121) u122 122),Z3987⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4102 u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨(R u74 (R u65 Z434 65) 74),Z1447,Z2409,Z3666⟩,⟨(R Z694 u10 10),Z1606,(R u101 (R u85 Z2746 85) 101),(R Z3900 u20 20)⟩,⟨Z922,(R u37 Z1913 37),(R u57 Z3111 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4141 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2259,Z3519⟩,⟨(R u106 (R u74 Z501 74) 106),Z1506,Z2469,Z3756⟩,⟨(R u79 Z775 79),(R Z1655 u92 92),Z2806,Z3923⟩,⟨Z972,(R u37 Z1971 37),Z3188,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨Z247,(R u57 Z1242 57),Z2333,Z3572⟩,⟨Z542,Z1530,(R Z2565 u58 58),Z3823⟩,⟨(R u79 Z806 79),(R u106 Z1755 106),(R u57 Z2924 57),Z3944⟩,⟨(R u21 Z1044 21),(R u56 (R u36 Z2017 36) 56),Z3303,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),Z3337⟩,⟨Z378,(R (R Z1363 u28 28) u59 59),(R u106 Z2373 106),Z3645⟩,⟨(R Z616 u92 92),Z1566,Z2682,Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),Z2205,Z3446⟩,⟨(R u65 Z443 65),(R u21 Z1467 21),(R u79 Z2417 79),Z3680⟩,⟨(R u74 Z709 74),(R (R Z1629 u28 28) u64 64),(R u56 Z2766 56),Z3908⟩,⟨Z927,(R u101 Z1934 101),(R u121 Z3137 121),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4148 u51 51),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u56 Z1198 56),Z2268,Z3525⟩,⟨(R u106 (R u74 Z505 74) 106),Z1512,Z2483,Z3761⟩,⟨Z789,(R u37 (R u1 Z1666 1) 37),Z2851,Z3927⟩,⟨Z988,(R u101 Z1986 101),Z3204,Z4035⟩⟩,⟨⟨Z284,(R u121 Z1265 121),Z2345,Z3578⟩,⟨Z547,Z1538,(R Z2588 u122 122),Z3829⟩,⟨(R u79 Z810 79),(R u36 Z1770 36),(R u57 Z2928 57),Z3952⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),(R (R Z3312 u120 120) u127 127),(R Z4058 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4064 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),Z2046,Z3319⟩,⟨Z300,(R u121 Z1280 121),Z2358,Z3610⟩,⟨(R u79 Z555 79),Z1544,Z2636,Z3835⟩,⟨Z816,Z1810,(R u121 Z2938 121),Z3959⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z4089 u51 51),(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1109 85),(R u106 Z2148 106),Z3388⟩,⟨Z402,Z1384,Z2385,Z3654⟩,⟨(R u79 Z647 79),(R u79 Z1582 79),(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨Z900,(R u101 Z1896 101),(R Z3099 u122 122),Z4001⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),Z2221,Z3475⟩,⟨(R u106 (R u74 Z489 74) 106),(R u85 Z1490 85),Z2439,Z3722⟩,⟨(R u79 Z757 79),Z1641,Z2778,(R Z3915 u60 60)⟩,⟨Z936,(R u101 Z1939 101),Z3178,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z173,(R Z4156 u60 60),Z173,Z173⟩,Z1216,Z2299,Z3546⟩,⟨Z520,Z1517,Z2488,Z3775⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u56 Z2869 56),Z3934⟩,⟨Z1028,(R u101 Z1997 101),(R Z3210 u122 122),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R (R Z2062 u100 100) u120 120),Z3323⟩,⟨(R u79 Z334 79),(R (R Z1310 u28 28) u58 58),Z2365,Z3616⟩,⟨Z562,Z1550,Z2644,Z3866⟩,⟨Z822,(R Z1815 u100 100),(R u121 Z2942 121),Z3983⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4099,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1129,(R (R u106 Z2164 106) u122 122),Z3432⟩,⟨Z406,(R Z1391 u92 92),Z2394,Z3661⟩,⟨Z671,(R u79 Z1591 79),(R u101 (R u85 Z2736 85) 101),Z3895⟩,⟨(R Z906 u20 20),(R u37 Z1908 37),(R (R Z3104 u92 92) u122 122),Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u106 Z2253 106),Z3501⟩,⟨(R u74 Z497 74),Z1501,(R (R Z2461 u44 44) u64 64),Z3746⟩,⟨(R u79 Z772 79),Z1652,Z2799,Z3920⟩,⟨Z969,(R u37 Z1961 37),(R (R Z3184 u58 58) u64 64),(R (R Z4027 u20 20) u51 51)⟩⟩,⟨⟨⟨Z184,(R Z4165 u60 60),Z184,Z184⟩,Z1225,Z2325,Z3568⟩,⟨Z532,Z1525,Z2541,Z3782⟩,⟨(R Z798 u15 15),(R u36 Z1724 36),(R (R u56 Z2884 56) u64 64),(R Z3939 u127 127)⟩,⟨(R Z1039 u92 92),Z2009,(R (R Z3234 u59 59) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u57 Z2080 57),Z3330⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2369,Z3620⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1558,(R u56 (R u36 Z2659 36) 56),Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1842 36) u44 44),(R u121 Z3027 121),Z3988⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4124,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨(R u74 (R u65 Z437 65) 74),(R u21 Z1449 21),(R u79 Z2412 79),Z3668⟩,⟨(R Z697 u10 10),Z1609,Z2753,Z3901⟩,⟨Z923,Z1931,(R u57 Z3112 57),Z4013⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,(R u56 Z1191 56),(R u106 Z2261 106),Z3521⟩,⟨(R u74 Z502 74),Z1507,Z2471,Z3758⟩,⟨(R u79 Z776 79),Z1656,(R u56 Z2814 56),Z3924⟩,⟨Z980,(R u37 Z1974 37),Z3193,(R Z4032 u20 20)⟩⟩,⟨⟨Z258,(R u57 Z1245 57),Z2339,Z3574⟩,⟨(R u79 Z543 79),Z1533,(R Z2567 u58 58),Z3826⟩,⟨(R u79 Z807 79),(R u106 Z1758 106),(R u57 Z2925 57),Z3945⟩,⟨(R u21 Z1045 21),(R u56 Z2019 56),Z3306,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1104 85),(R u121 Z2102 121),Z3339⟩,⟨Z383,(R (R Z1364 u28 28) u59 59),(R u106 Z2374 106),Z3649⟩,⟨Z618,Z1571,Z2688,Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u121 Z3040 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z2217,Z3452⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),(R u79 Z2421 79),Z3716⟩,⟨Z721,(R Z1630 u64 64),(R u56 Z2767 56),Z3909⟩,⟨Z929,(R u101 Z1935 101),(R u121 Z3138 121),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4149 u51 51),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u56 Z1202 56),Z2276,Z3531⟩,⟨(R u74 Z506 74),Z1513,Z2484,Z3762⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R (R Z2853 u120 120) u127 127),Z3930⟩,⟨Z1016,(R u101 Z1987 101),(R Z3205 u122 122),Z4036⟩⟩,⟨⟨Z287,(R u121 Z1268 121),Z2349,Z3579⟩,⟨Z548,Z1539,(R Z2589 u122 122),Z3830⟩,⟨(R u79 Z811 79),(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2028 36) 56),(R (R Z3314 u120 120) u127 127),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),Z2052,Z3320⟩,⟨(R (R Z326 u5 5) u15 15),Z1282,Z2359,Z3613⟩,⟨(R u79 Z556 79),Z1545,Z2641,Z3839⟩,⟨Z817,Z1811,(R u121 Z2939 121),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4090 u51 51),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1111 85),(R u106 Z2154 106),Z3395⟩,⟨Z403,(R Z1388 u92 92),Z2387,Z3656⟩,⟨(R u79 Z648 79),Z1584,(R u37 (R u21 Z2716 21) 37),Z3884⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R (R Z3100 u92 92) u122 122),(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4134 u51 51),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2222,Z3488⟩,⟨(R u106 (R u74 Z492 74) 106),(R u85 Z1493 85),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R u79 Z760 79),Z1646,Z2796,Z3916⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z4157 u60 60),Z175,Z175⟩,Z1219,(R u101 Z2310 101),Z3563⟩,⟨Z521,Z1518,(R Z2511 u51 51),Z3776⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2880 56) u64 64),Z3935⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),Z3231,(R Z4043 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),(R (R Z2063 u100 100) u120 120),Z3325⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u10 10) u28 28) u58 58),(R u106 Z2366 106),Z3617⟩,⟨Z565,Z1553,Z2645,Z3868⟩,⟨Z829,(R u36 Z1828 36),(R u121 Z2943 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z2170,Z3433⟩,⟨(R u1 Z417 1),(R Z1392 u92 92),Z2399,Z3663⟩,⟨Z687,(R u79 Z1596 79),(R u101 (R u85 Z2742 85) 101),Z3896⟩,⟨Z920,(R u37 Z1910 37),Z3105,Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2255,Z3505⟩,⟨(R u106 (R u74 Z498 74) 106),Z1503,Z2464,Z3749⟩,⟨(R u79 Z773 79),(R Z1653 u92 92),(R Z2802 u120 120),Z3921⟩,⟨Z970,(R u37 Z1969 37),Z3186,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4166 u60 60) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1235,Z2329,Z3569⟩,⟨(R Z538 u15 15),Z1527,(R Z2562 u58 58),Z3783⟩,⟨(R u79 Z804 79),(R u36 Z1728 36),(R (R u56 Z2885 56) u64 64),Z3941⟩,⟨(R Z1040 u92 92),Z2011,(R (R Z3236 u59 59) u64 64),(R Z4049 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),(R u121 (R u106 Z2093 106) 121),Z3331⟩,⟨Z370,(R (R Z1336 u92 92) u122 122),Z2371,Z3632⟩,⟨(R (R Z590 u28 28) u44 44),Z1560,Z2675,Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1843 36) u44 44),(R u121 Z3028 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨(R u74 (R u65 Z440 65) 74),(R u21 Z1452 21),Z2413,Z3670⟩,⟨(R u74 Z698 74),(R Z1627 u28 28),(R u56 Z2764 56),Z3902⟩,⟨Z924,(R u101 Z1932 101),(R u57 Z3117 57),Z4014⟩⟩,⟨⟨⟨Z141,(R Z4145 u60 60),Z141,Z141⟩,(R u56 Z1192 56),(R u106 Z2262 106),Z3522⟩,⟨(R u106 (R u74 Z503 74) 106),Z1510,Z2477,Z3759⟩,⟨Z777,(R Z1657 u92 92),(R u56 Z2815 56),Z3925⟩,⟨Z982,Z1983,Z3198,(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨Z259,(R u57 Z1248 57),Z2343,Z3575⟩,⟨(R u79 Z544 79),Z1536,Z2579,Z3827⟩,⟨(R u79 Z808 79),(R Z1761 u100 100),(R u57 Z2926 57),Z3946⟩,⟨(R u21 Z1049 21),(R u36 Z2022 36),Z3309,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4085,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3341⟩,⟨Z389,(R (R Z1365 u28 28) u59 59),Z2379,Z3651⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1574 u15 15),(R (R Z2694 u100 100) u120 120),Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u121 Z3041 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,Z2218,Z3456⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),(R u79 Z2426 79),Z3718⟩,⟨(R u79 Z751 79),(R (R Z1631 u28 28) u64 64),(R u56 Z2768 56),Z3910⟩,⟨Z930,(R u101 Z1936 101),(R u121 Z3150 121),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4151 u51 51) u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1203 u20 20),(R u37 Z2278 37),Z3540⟩,⟨Z512,Z1514,Z2485,Z3763⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R (R Z2854 u120 120) u127 127),Z3931⟩,⟨Z1022,(R u101 Z1988 101),(R Z3206 u122 122),Z4037⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R Z2351 u42 42),Z3602⟩,⟨(R u79 Z550 79),Z1540,(R Z2591 u122 122),Z3831⟩,⟨(R u79 Z812 79),(R Z1791 u51 51),(R u121 Z2935 121),(R Z3954 u51 51)⟩,⟨(R u85 Z1062 85),(R u36 Z2029 36),(R (R Z3315 u120 120) u127 127),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2058 u100 100) u120 120),Z3321⟩,⟨(R u79 Z331 79),Z1288,(R u106 Z2361 106),Z3614⟩,⟨(R u79 Z557 79),Z1546,Z2642,Z3854⟩,⟨Z818,(R Z1813 u100 100),(R u121 Z2940 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4097 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u106 (R u74 Z2156 74) 106),Z3408⟩,⟨Z404,(R Z1389 u92 92),Z2388,Z3658⟩,⟨(R u79 Z656 79),(R u79 Z1585 79),(R u37 (R u21 Z2719 21) 37),Z3885⟩,⟨Z903,Z1905,(R (R Z3101 u92 92) u122 122),(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u106 Z2250 106),Z3491⟩,⟨(R u106 (R u74 Z495 74) 106),Z1496,(R (R Z2458 u44 44) u64 64),Z3733⟩,⟨(R u79 Z764 79),Z1647,Z2797,(R Z3917 u127 127)⟩,⟨Z967,Z1957,(R (R Z3180 u58 58) u64 64),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4160 u127 127),Z179,Z179⟩,Z1220,(R u101 Z2316 101),Z3564⟩,⟨Z522,Z1519,(R u121 Z2516 121),Z3778⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2881 56) u64 64),(R Z3937 u60 60)⟩,⟨(R Z1037 u92 92),(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4072 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2064,Z3327⟩,⟨(R u79 Z343 79),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u106 Z2367 106),Z3618⟩,⟨(R (R Z587 u10 10) u44 44),Z1554,Z2646,Z3873⟩,⟨Z830,(R (R u36 Z1839 36) u44 44),(R u121 Z2944 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4101 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2188,Z3434⟩,⟨(R Z429 u10 10),Z1393,(R Z2406 u15 15),Z3665⟩,⟨(R Z692 u10 10),(R Z1601 u127 127),(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨Z921,(R u37 Z1911 37),(R u57 Z3106 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4140 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2256,Z3517⟩,⟨(R u106 (R u74 Z500 74) 106),Z1504,Z2467,Z3752⟩,⟨(R u79 Z774 79),(R Z1654 u92 92),(R Z2803 u120 120),(R Z3922 u20 20)⟩,⟨Z971,(R u37 Z1970 37),Z3187,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4167 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1239 57),Z2332,Z3570⟩,⟨(R u79 Z539 79),Z1529,(R Z2563 u58 58),Z3816⟩,⟨(R u79 Z805 79),(R Z1737 u42 42),(R u57 Z2923 57),(R Z3943 u20 20)⟩,⟨(R Z1041 u92 92),(R u36 Z2016 36),Z3302,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4078 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1102,(R u121 (R u106 Z2096 106) 121),Z3333⟩,⟨Z372,Z1341,(R u106 Z2372 106),Z3635⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1562,Z2677,Z3877⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1844 36) u44 44),(R u121 Z3029 121),Z3990⟩⟩,⟨⟨⟨Z88,(R Z4126 u51 51),Z88,Z88⟩,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3443⟩,⟨(R u74 (R u65 Z441 65) 74),(R u21 Z1461 21),(R u79 Z2415 79),Z3677⟩,⟨Z705,(R (R Z1628 u28 28) u64 64),(R u56 Z2765 56),Z3903⟩,⟨Z925,(R u101 Z1933 101),(R u57 Z3118 57),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4147 u127 127),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u56 Z1197 56),(R u106 Z2265 106),Z3524⟩,⟨(R u106 (R u74 Z504 74) 106),Z1511,Z2478,Z3760⟩,⟨Z788,(R Z1658 u92 92),Z2826,Z3926⟩,⟨Z983,(R u101 Z1985 101),Z3199,Z4034⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1251 57),Z2344,Z3577⟩,⟨(R u79 Z545 79),Z1537,Z2580,Z3828⟩,⟨(R u79 Z809 79),Z1765,(R u57 Z2927 57),Z3951⟩,⟨(R u21 Z1053 21),(R u56 (R u36 Z2023 36) 56),(R (R Z3311 u120 120) u127 127),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u106 Z2145 106),Z3372⟩,⟨Z400,(R (R Z1366 u28 28) u59 59),Z2382,Z3652⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1577 u15 15),(R (R Z2696 u100 100) u120 120),Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z3086,Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2219,Z3458⟩,⟨(R u74 Z486 74),(R u85 Z1487 85),(R Z2429 u127 127),Z3719⟩,⟨(R u79 Z752 79),(R (R Z1632 u28 28) u64 64),Z2770,(R Z3911 u51 51)⟩,⟨Z932,(R u101 Z1937 101),(R Z3155 u127 127),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4152 u51 51),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1213,(R u37 Z2281 37),Z3542⟩,⟨Z515,Z1515,Z2486,Z3764⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),(R (R Z2856 u120 120) u127 127),Z3932⟩,⟨Z1025,(R u101 Z1995 101),(R Z3207 u122 122),Z4040⟩⟩,⟨⟨(R Z294 u69 69),(R u121 Z1274 121),(R Z2354 u42 42),Z3603⟩,⟨(R u79 Z551 79),Z1541,(R Z2593 u122 122),Z3832⟩,⟨(R u79 Z813 79),Z1808,(R u121 Z2936 121),Z3955⟩,⟨(R u85 Z1065 85),(R u56 (R u36 Z2030 36) 56),Z3317,(R Z4062 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
